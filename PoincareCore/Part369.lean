/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecificLimits.Basic
import PoincareCore.Part361
import PoincareCore.Part362
import PoincareCore.Part363
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => IsCompact
local notation:max "Qg" => PartialDiffeomorph
local notation:max "Qh" => TendstoUniformlyOn
local notation:max "Qi" => ContDiffAt
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => NormedAddCommGroup
local notation:max "Ql" => ContinuousOn
local notation:max "Qm" => MeasurableSpace
local notation:max "Qn" => OpenPartialHomeomorph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
set_option maxSynthPendingDepth 8
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
open RiemannianMetric
variable {M : Type u} [Qb M] [T3Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [Qm M] [BorelSpace M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
def RiemannianMetric.j3M (g : RiemannianMetric 3 M)
    (D : aO g) : Prop :=
  ∃ (f : M → ℝ) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (_hz : aIC D f),
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) 2 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    CompactSpace (aty f) ∧ aC7 h h.abj
namespace bY
theorem zeR
    (hP : byO.{u})
    (F : bY 3 M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ 0, ∀ x,
      (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : ∀ t ≤ 0,
      a9p (F.metric t) (F.connection t) κ)
    (hpos : ∀ t ≤ 0, ∀ x, 0 < (F.connection t).aF x)
    (w8 : ∃ γ : ℝ → M, ∀ s t : ℝ,
      (F.metric 0).edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    (F.metric 0).j3M (F.connection 0) := by
  obtain ⟨γ, hγ⟩ := w8
  have m5 : (F.connection 0).bKS := by
    intro x v
    exact ((F.connection 0).aH9
      (hP.curvature.acO 3 M (F.metric 0) (F.connection 0)) x
      (hop 0 le_rfl x) v).1
  obtain ⟨hf, hu, _, hz, _⟩ := (F.metric 0).gnN
    (F.connection 0) (hc 0 le_rfl) m5 hγ
  let f := (F.metric 0).aiH γ
  refine ⟨f, hf, hu, hz, ?_⟩
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  let := alx hf (⊤ : Opens M)
    (fun x _ => awM hu x) 2 0
  have hp := F.ij7 hP.curvature
    (by norm_num) hc hop hb f hf hu hz
  let hu' := fun t ht => (hp t ht).2.1
  let hz' := fun t ht => (hp t ht).2.2
  let H := F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp) hu' hz'
  obtain ⟨K, hK, hbound⟩ := hb
  have hg := F.ij8 hf (show (0 : ℝ) ∈ Iic 0 by simp)
    hu' hz' hc hop hbound
  let : ConnectedSpace (aty f) := hg.2.1
  have hk := F.zea hf
    (show (0 : ℝ) ∈ Iic 0 by simp) hu' hz' hc hκ
  let A : oz 2 (aty f) := {
    flow := H
    kappa := κ / 2
    aqS := div_pos (hκ 0 le_rfl).1 (by norm_num)
    complete := hg.2.2.1
    au2 := hg.2.2.2.1
    a72 := by
      intro t ht
      refine ⟨K, hK, fun y => ?_⟩
      rw [abs_of_nonneg (show 0 ≤ (H.connection t).iQ y
        from Real.sqrt_nonneg _)]
      exact hg.2.2.2.2.1 t ht y
    a6N := by
      intro t ht
      obtain ⟨y, hy⟩ := hg.2.2.2.2.2 t ht (γ 0) (hpos t ht (γ 0))
      refine ⟨y, fun hzero => ?_⟩
      have cAc := (H.connection t).b82 y
      rw [hzero, mul_zero] at cAc
      exact (not_le_of_gt hy) cAc
    asd := by
      intro r₀ hr₀ t ht y r hr cru kq
      apply (hk t ht).2 y r hr
      exact kq t ⟨by nlinarith [sq_pos_of_pos hr], le_rfl⟩ }
  obtain ⟨C⟩ := hP.jQc.eT6 A
  exact ⟨C.compact, C.cSs 0 le_rfl⟩
theorem zeS
    (hP : byO.{u})
    (F : bY 3 M (Iio 1))
    (hc : ∀ t < 1, mC (F.metric t))
    (hop : ∀ t < 1, ∀ x, (F.connection t).aaO x)
    (hb : ∀ T < 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ T, ∀ x,
      (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : ∀ t < 1,
      a9p (F.metric t) (F.connection t) κ)
    (hpos : ∀ t < 1, ∀ x, 0 < (F.connection t).aF x)
    (w8 : ∀ t < 1, ∃ γ : ℝ → M, ∀ s r : ℝ,
      (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r|)
    (t : ℝ) (ht : t < 1) :
    (F.metric t).j3M (F.connection t) := by
  have hmap : (fun s : ℝ => s + t) '' Iic 0 ⊆ Iio 1 := by
    rintro _ ⟨s, hs, rfl⟩
    exact lt_of_le_of_lt (by linarith [show s ≤ 0 from hs]) ht
  let G := F.translate t hmap ordConnected_Iic
    ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
  have aBC (s : ℝ) (hs : s ≤ 0) : s + t < 1 := by linarith
  have hGb : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ 0, ∀ x,
      (G.connection s).iQ x ≤ K := by
    obtain ⟨K, hK, hbound⟩ := hb t ht
    exact ⟨K, hK, fun s hs x => hbound (s + t) (by linarith) x⟩
  have h := G.zeR hP
    (fun s hs => hc (s + t) (aBC s hs))
    (fun s hs => hop (s + t) (aBC s hs)) hGb
    (fun s hs => hκ (s + t) (aBC s hs))
    (fun s hs => hpos (s + t) (aBC s hs))
    (by simpa only [G, ffB, zero_add] using w8 t ht)
  change (F.metric (0 + t)).j3M (F.connection (0 + t)) at h
  exact (congrArg (fun s => (F.metric s).j3M (F.connection s))
    (zero_add t)).mp h
theorem zeO
    (hP : byO.{u})
    (F : bY 3 M (Iio 1))
    (hc : ∀ t < 1, mC (F.metric t))
    (hop : ∀ t < 1, ∀ x, (F.connection t).aaO x)
    (hb : ∀ T < 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ t ≤ T, ∀ x,
      (F.connection t).iQ x ≤ K)
    {κ : ℝ} (hκ : ∀ t < 1,
      a9p (F.metric t) (F.connection t) κ)
    (hpos : ∀ t < 1, ∀ x, 0 < (F.connection t).aF x)
    (w8 : ∀ t < 1, ∃ γ : ℝ → M, ∀ s r : ℝ,
      (F.metric t).edist (γ s) (γ r) = ENNReal.ofReal |s - r|)
    (t : ℝ) (ht : t < 1) (x y : M) :
    (F.connection t).aF x = (F.connection t).aF y := by
  obtain ⟨f, hf, hu, hz, _, aeV⟩ :=
    F.zeS hP hc hop hb hκ hpos w8 t ht
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf (⊤ : Opens M)
    (fun z _ => awM hu z) 2 0
  let := alx hf (⊤ : Opens M)
    (fun z _ => awM hu z) 2 0
  obtain ⟨_, _, _, Φ, e, _, _, _, _, _, hscalar, _⟩ :=
    dNc (hc t ht) hf hu hz
  obtain ⟨R, _, hR⟩ :=
    (bXu _).mp aeV
  exact (hscalar x).symm.trans ((hR (e.symm x).1).trans
    ((hR (e.symm y).1).symm.trans (hscalar y)))
end bY
end PoincareMT
end
end
section
noncomputable section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.bY
open RiemannianMetric
theorem lyv
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    (F : bY (n + 1) M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : ∀ t ≤ 0, aJ6 (F.connection t) f)
    (hz : ∀ t ≤ 0, aIC (F.connection t) f)
    (hp : ∀ t ≤ 0, (F.connection t).gradient f = (F.connection 0).gradient f)
    {κ : ℝ} (hκ : aBl F κ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM (hu 0 le_rfl) x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM (hu 0 le_rfl) x) n 0
    aBl
      (F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp) hu hz) (κ / 2) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM (hu 0 le_rfl) x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let H := F.dSr hf (show (0 : ℝ) ∈ Iic 0 by simp) hu hz
  intro r₀ hr₀ t ht y r hr hrr kq
  obtain ⟨hne, hconn, _, Φ, e, h0, hΦ, he, _, d7, _, hnorm, _⟩ :=
    dNc (hc t ht) hf (hu t ht) (hz t ht)
  let : ConnectedSpace (aty f) := hconn
  let : SecondCountableTopology (aty f) := (H.metric t).secondCountableTopology
  rw [auP]
  apply kNM (H.metric t) (F.metric t) e d7 y r κ hr
  rw [← auP]
  apply hκ r₀ hr₀ t ht (e (y, 0)) r hr hrr
  intro s hs x hx
  have hs0 : s ≤ 0 := hs.2.trans ht
  obtain ⟨_, _, _, Ψ, d, hΨ0, hΨ, hd, _, _, _, hdnorm, _⟩ :=
    dNc (hc s hs0) hf (hu s hs0) (hz s hs0)
  have oR : (F.connection s).gradient f = (F.connection t).gradient f :=
    (hp s hs0).trans (hp t ht).symm
  have hde : d = e := by
    apply Diffeomorph.ext
    intro z
    rw [hd, he]
    have aak := hΨ (aFs f z.1)
    rw [oR] at aak
    have aap := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless
      ((F.connection t).bp1 hf |>.of_le (by simp)) aak
      (hΦ (aFs f z.1)) (show Ψ 0 (aFs f z.1) = Φ 0 (aFs f z.1) by
        rw [hΨ0, h0])
    exact congrFun aap z.2
  have r8 : (e.symm x).1 ∈ (H.metric t).ball y r := by
    have hi := nXC (F.metric t) (H.metric t)
      e d7 y r hr
    exact (hi (show e.symm x ∈ e ⁻¹' (F.metric t).ball (e (y, 0)) r by
      simpa only [mem_preimage, e.apply_symm_apply] using hx)).1
  rw [← hdnorm x, hde]
  exact kq s hs (e.symm x).1 r8
theorem vNk
    {n : ℕ} {M : Type u} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    (hC : kD.{u}) (F : bY (n + 1) M (Iic 0))
    (hc : ∀ t ≤ 0, mC (F.metric t))
    (hop : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ t ≤ 0, ∀ x, (F.connection t).iQ x ≤ K)
    {f : M → ℝ} (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 (F.connection 0) f)
    (hzero : aIC (F.connection 0) f)
    {κ : ℝ} (hκ : aBl F κ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    aBl
      (F.ij6 hC hc hop hK hbound hf hunit hzero) (κ / 2) := by
  have hp := F.ij7 hC (by omega)
    hc hop ⟨K, hK, hbound⟩ f hf hunit hzero
  exact F.lyv hc hf
    (fun t ht => (hp t ht).2.1) (fun t ht => (hp t ht).2.2)
    (fun t ht => (hp t ht).1) hκ
end PoincareMT.bY
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI aaI.Bootstrap Proofs.wI
local notation "E" => cZ
noncomputable local instance afe1 :
    Qk (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afe2 :
    NormedSpace ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem pHk {g0 : k5}
    (standard : agj g0) {theta A nu : ℝ}
    (lX : theta < 1) (hA : 0 < A) (hnu : 0 < nu) :
    ∃ adu : ℝ, 0 < adu ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart →
      0 < F.parameters.h t →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
      let h := F.parameters.h t
      let D := F.connection (t + s / (h⁻¹ ^ 2))
      let p := e.forward s hs (initial.chart x)
      ‖(h ^ 2 * D.aF p,
          h ^ 3 * aje (F.metric (t + s / (h⁻¹ ^ 2))) D p,
          h ^ 4 * (D.laplacian D.aF p + 2 * D.z6 p)) -
        ((S.connection s).aF x,
          aje (S.metric s) (S.connection s) x,
          (S.connection s).laplacian (S.connection s).aF x +
            2 * (S.connection s).z6 x)‖ ≤ nu := by
  obtain ⟨C, hC, apV⟩ :=
    lXl standard lX hA 4
  obtain ⟨delta, hdelta, aVy⟩ := xFW standard.flow
    (by simpa only [standard.aNY] using lX)
    (M36.byJ g0 hA.le) hnu
  refine ⟨min (1 / 5) (delta / C), lt_min (by norm_num) (div_pos hdelta hC), ?_⟩
  intro F z5 S hS t hT hn i J U e initial eta jh aqQ comparison hh s hs hst x hx
  have eVc : eta ≤ 1 / ((4 : ℝ) + 1) := by
    norm_num
    exact aqQ.trans (min_le_left _ _)
  have hcoeff := apV F z5 S hS t hT hn i J U e initial eta jh eVc
    comparison s hs hst x hx
  have nQ : ‖ah6 4
      (fun z : ℝ × E => a6Z e initial.chart s hs z.2) (0, x) -
      ah6 4 (fun z : ℝ × E => (S.metric z.1).jd z.2)
        (s, x)‖ ≤ C * eta := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le jh.le)).mpr
    intro j
    exact hcoeff j (Nat.le_of_lt_succ j.isLt)
  have cQ : C * eta ≤ delta := by
    simpa only [mul_comm] using (le_div_iff₀ hC).mp (aqQ.trans (min_le_right _ _))
  have iJ := nQ.trans cQ
  have htime : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have hclosed : x ∈ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal A} := by
    rw [← z5]
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 x < ENNReal.ofReal A at hx
    exact hx.le
  have yA := pJD e initial comparison hh s hs hx
  cases z5
  cases hS
  have h := (aVy s htime x hclosed _ iJ).2
  rw [yA] at h
  exact h
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
namespace PoincareMT.je
theorem xy9 {m b C : ℝ}
    (hm : 0 < m) (hb : 1 ≤ b) (hbC : b < C) :
    ∃ nu : ℝ, 0 < nu ∧ ∃ b' : ℝ, b' < C ∧
      ∀ R S R' S' : ℝ, m ≤ R → S ≤ b * R →
      |R' - R| ≤ nu → |S' - S| ≤ nu → 0 < R' ∧ S' ≤ b' * R' := by
  let nu := min (m / 2) ((C - b) * m / (4 * (b + 1)))
  have o8 : 0 < C - b := sub_pos.mpr hbC
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hnu : 0 < nu :=
    lt_min (half_pos hm) (div_pos (mul_pos o8 hm) (by positivity))
  have hnum : nu ≤ m / 2 := min_le_left _ _
  have hnub : (b + 1) * nu ≤ (C - b) * m / 4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4 * (b + 1))).mp
      (min_le_right (m / 2) ((C - b) * m / (4 * (b + 1))))
    change nu * (4 * (b + 1)) ≤ (C - b) * m at h
    nlinarith
  refine ⟨nu, hnu, (C + b) / 2, by linarith, ?_⟩
  intro R S R' S' hR hratio jT2 xzW
  have fXO := (abs_le.mp jT2).1
  have hSup := (abs_le.mp xzW).2
  have hfloor : m / 2 ≤ R' := by linarith
  have bsp := mul_le_mul_of_nonneg_left hfloor o8.le
  have aJy := mul_le_mul_of_nonneg_left fXO hbpos.le
  exact ⟨(half_pos hm).trans_le hfloor, by nlinarith⟩
theorem pIL {m M b C p : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hbC : b < C) (hp : 0 ≤ p) :
    ∃ nu : ℝ, 0 < nu ∧ ∃ b' : ℝ, 0 < b' ∧ b' < C ∧
      ∀ R ∈ Icc m M, ∀ A R' A' : ℝ, A ≤ b * R ^ p →
      |R' - R| ≤ nu → |A' - A| ≤ nu → 0 < R' ∧ A' ≤ b' * R' ^ p := by
  let b' := (b + C) / 2
  have hb' : 0 < b' := by dsimp [b']; linarith
  have lX4 : b' < C := by dsimp [b']; linarith
  have o8 : 0 < b' - b := by dsimp [b']; linarith
  let c := (b' - b) * m ^ p
  have hc : 0 < c := mul_pos o8 (Real.rpow_pos_of_pos hm p)
  have hu : UniformContinuousOn (fun r : ℝ => r ^ p) (Icc (m / 2) (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (Real.continuous_rpow_const hp).continuousOn
  obtain ⟨delta, hdelta, aoK⟩ := Metric.uniformContinuousOn_iff_le.mp hu
    (c / (4 * b')) (div_pos hc (by positivity))
  let nu := min (m / 2) (min 1 (min delta (c / 4)))
  have hnu : 0 < nu := lt_min (half_pos hm)
    (lt_min zero_lt_one (lt_min hdelta (by positivity)))
  have hnum : nu ≤ m / 2 := min_le_left _ _
  have oR8 : nu ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have xzX : nu ≤ delta := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hnuc : nu ≤ c / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨nu, hnu, b', hb', lX4, ?_⟩
  intro R hR A R' A' hbound jT2 gtq
  have pI5 := abs_le.mp jT2
  have lYv : R ∈ Icc (m / 2) (M + 1) := by
    constructor <;> linarith [hR.1, hR.2]
  have jR7 : R' ∈ Icc (m / 2) (M + 1) := by
    constructor <;> linarith [hR.1, hR.2, pI5.1, pI5.2]
  have hpow : |R' ^ p - R ^ p| ≤ c / (4 * b') := by
    simpa only [Real.dist_eq] using aoK R' jR7 R lYv
      (by simpa only [Real.dist_eq] using jT2.trans xzX)
  have abK := mul_le_mul_of_nonneg_left (abs_le.mp hpow).1 hb'.le
  have hcancel : b' * (c / (4 * b')) = c / 4 := by
    field_simp [hb'.ne']
  have bsp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hR.1 hp) o8.le
  change c ≤ (b' - b) * R ^ p at bsp
  have hAup := (abs_le.mp gtq).2
  exact ⟨(half_pos hm).trans_le jR7.1, by nlinarith⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u v
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qm M] [BorelSpace M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
theorem xFq {g : RiemannianMetric 3 M}
    (N : nJ g) (hcomplete : mC g)
    (m5 : ∀ x, ∀ w : Qc (𝓡 3) x, 0 ≤ N.connection.e4 x w w) :
    ∃ Lambda : ℝ, 1 < Lambda ∧ ∃ nu : ℝ, 0 < nu ∧
      ∃ b' : ℝ, N.aan⁻¹ < b' ∧
      ∀ {X : Type v} [Qb X]
        [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
        [Qm X] [BorelSpace X] [T3Space X] [SecondCountableTopology X]
        (h : RiemannianMetric 3 X) (D : aO h)
        (e : Qn M X),
      Qj (𝓡 3) (𝓡 3) 1 e e.source →
      Qj (𝓡 3) (𝓡 3) 1 e.symm e.target → N.carrier ⊆ e.source →
      (∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
          Lambda * g.cV x w) →
      (∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
        g.cV x w ≤
          Lambda * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w)) →
      (∀ x ∈ N.carrier, N.connection.aF x ≤ D.aF (e x) + nu) →
      ∀ y ∈ N.core, ∀ r : ℝ, 0 < r →
        BddAbove (D.aF '' h.ball (e y) r) →
        aem h D (h.ball (e y) r) = r⁻¹ ^ 2 →
        ENNReal.ofReal (b' * r ^ 3) ≤ m7 h (h.ball (e y) r) := by
  obtain ⟨b0, hb0, hbase⟩ := N.bkV
  have fXp : 0 < b0 := (inv_pos.mpr N.axN).trans hb0
  let b' := (N.aan⁻¹ + b0) / 2
  have hb' : N.aan⁻¹ < b' := by dsimp [b']; linarith
  have lXh : 0 < b' := (inv_pos.mpr N.axN).trans hb'
  have lXi : b' < b0 := by dsimp [b']; linarith
  have iJ : ∀ᶠ L : ℝ in 𝓝 1, b' * L ^ 6 < b0 :=
    (continuousAt_const.mul (continuousAt_id.pow 6)).eventually_lt continuousAt_const
      (by simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, one_pow, mul_one] using lXi)
  obtain ⟨delta, hdelta, hball⟩ := Metric.mem_nhds_iff.mp iJ
  let Lambda := 1 + delta / 2
  have aA9 : 1 < Lambda := by dsimp [Lambda]; linarith
  have alq : 0 < Lambda := zero_lt_one.trans aA9
  have hcoeff : b' * Lambda ^ 6 ≤ b0 := by
    refine (hball ?_).le
    change dist Lambda 1 < delta
    rw [Real.dist_eq]
    dsimp only [Lambda]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hdelta)]
    linarith
  obtain ⟨nu, hnu, aao⟩ := xyp N aA9
  refine ⟨Lambda, aA9, nu, hnu, b', hb', ?_⟩
  intro X _ _ _ _ _ _ _ h D e hf hi hsource j4 jG hscalar y hy r hr hb hnorm
  have hrr := aao h D e hf hsource j4 hscalar y hy r hr hb hnorm
  let r0 := N.ajj y
  let s := r / Lambda
  have hr0 : 0 < r0 := N.aOC y hy
  have hs : 0 < s := div_pos hr alq
  have h6h : s ≤ r0 := (div_le_iff₀ alq).mpr (by simpa only [mul_comm] using hrr)
  have xFr : g.ball y s ⊆ e.source := by
    intro z hz
    have hz0 : z ∈ g.ball y r0 :=
      (show g.edist y z < ENNReal.ofReal s from hz).trans_le
        (ENNReal.ofReal_le_ofReal h6h)
    exact hsource (N.aZP y hy (subset_closure hz0))
  have aYT : ENNReal.ofReal b0 * ENNReal.ofReal r0 ^ 3 ≤
      m7 g (g.ball y r0) := by
    rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul fXp.le]
    exact hbase y hy
  have cQ : ENNReal.ofReal (b0 * s ^ 3) ≤
      m7 g (g.ball y s) := by
    have hBG := g.pun
      N.connection (by norm_num : 1 ≤ 3) hcomplete m5 y hs hr0 h6h aYT
    simpa only [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_mul fXp.le] using hBG
  have z9 : m7 g (g.ball y s) ≤
      ENNReal.ofReal Lambda ^ 3 * m7 h (h.ball (e y) r) :=
    nD.jPO g h e hf hi alq alq
      j4 jG xFr (by dsimp [s]; rw [mul_div_cancel₀ _ alq.ne'])
  have aqO := cQ.trans z9
  rw [← ENNReal.ofReal_pow alq.le] at aqO
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos alq 3)).ne'
    ENNReal.ofReal_ne_top).mp
  have hreal : Lambda ^ 3 * (b' * r ^ 3) ≤ b0 * s ^ 3 := by
    calc
      _ = (b' * Lambda ^ 6) * s ^ 3 := by
        dsimp [s]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hs.le 3)
  calc
    ENNReal.ofReal (Lambda ^ 3) * ENNReal.ofReal (b' * r ^ 3) =
        ENNReal.ofReal (Lambda ^ 3 * (b' * r ^ 3)) :=
      (ENNReal.ofReal_mul (pow_nonneg alq.le 3)).symm
    _ ≤ ENNReal.ofReal (b0 * s ^ 3) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ _ := aqO
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem gHO (g : RiemannianMetric n V) (L : V →L[ℝ] V) :
    ContDiff ℝ ∞ (fun y : V => M04.aSO g y L) := by
  apply contDiff_clm_apply_iff.mpr
  intro v
  apply (contDiff_piLp 2).mpr
  intro i
  have heq : (fun y : V => (M04.aSO g y L v) i) =
      fun y : V => g.inner y (L v) (L (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
    funext y
    have h := fng g y L v (EuclideanSpace.basisFun (Fin n) ℝ i)
    convert! h using 1
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  rw [heq]
  exact ((contDiff_iff_contDiffAt.mpr g.afL).clm_apply
    contDiff_const).clm_apply contDiff_const
theorem pJV (g : RiemannianMetric n V) (e : V ≃L[ℝ] V) :
    ContDiff ℝ ∞ (fun y : V => (M04.aSO g y e.toContinuousLinearMap).inverse) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (M04.c0v g x e).contDiffAt_map_inverse.comp x
    (gHO g e.toContinuousLinearMap).contDiffAt
theorem pIg
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0)
    (e : V ≃L[ℝ] V) (x : V)
    (hzero : ∀ u v : V, D0.aeZ u v x = 0) (u v w : V) :
    let H : r6 n V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    inner ℝ (fderiv ℝ (fun y => M04.aSO g1 y e.toContinuousLinearMap) x u v) w =
      D0.j7 H x ![u, e v, e w] := by
  let A : V → V →L[ℝ] V := fun y => M04.aSO g1 y e.toContinuousLinearMap
  have hA : DifferentiableAt ℝ A x :=
    (gHO g1 e.toContinuousLinearMap).differentiable (by simp) x
  have hd := HasFDerivAt.inner ℝ (hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
    (hasFDerivAt_const w x)
  have heq : (fun y => inner ℝ (A y v) w) = fun y => g1.inner y (e v) (e w) := by
    funext y
    exact fng g1 y e.toContinuousLinearMap v w
  have h := congrArg (fun L : V →L[ℝ] ℝ => L u) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, add_apply, zero_apply, map_zero, zero_add,
    ContinuousLinearMap.flip_apply, inner_zero_right] at h
  rw [heq] at h
  exact h.symm.trans (xCi D0 x hzero u (e v) (e w))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "Idx" => Fin 4 → I
theorem xzb (f : Idx → ℝ) :
    (∑ a : Idx, f a) = ∑ i : I, ∑ j : I, ∑ k : I, ∑ l : I, f ![i, j, k, l] := by
  let e : (I × (I × (I × I))) ≃ Idx :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun a => (a 0, a 1, a 2, a 3)
      left_inv := fun _ => rfl
      right_inv := by intro a; funext j; fin_cases j <;> rfl }
  have h := e.sum_comp f
  calc
    _ = ∑ p : I × (I × (I × I)), f (e p) := h.symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl
theorem xzc
    (A : I → I → ℝ) (hA : ∀ i j, A i j = A j i)
    (H : I → I → I → I → ℝ) (hH : ∀ i j k l, H i j l k = H i j k l) :
    |∑ i, ∑ j, ∑ k, ∑ l, (A i j * A k l / 2) *
      (H k i j l + H k j i l - H k l i j - H i k j l - H i j k l + H i l k j)| ≤
      ‖cnH
        (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))‖ *
        ‖(WithLp.toLp 2 (fun a : Idx => H (a 0) (a 1) (a 2) (a 3)) :
          Qa ℝ Idx)‖ := by
  let K := fun a : Idx => H (a 0) (a 1) (a 2) (a 3)
  have hs (a : Idx) : K (fun j => a ((Equiv.swap 2 3) j)) = K a := by
    change H (a 0) (a 1) (a 3) (a 2) = H (a 0) (a 1) (a 2) (a 3)
    exact hH _ _ _ _
  have hc := xzd A hA K hs
  rw [xzb] at hc
  have hb := jTY
    (cnH (WithLp.toLp 2 (fun p : I × I => A p.1 p.2))) K
  rw [← hc] at hb
  exact hb
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem lXT
    (P : aqZ.{u})
    {g0 : k5} (standard : agj g0)
    {theta : ℝ} (aWv : 0 ≤ theta) (lX : theta < 1) (A0 : ℝ) :
    ∃ A adu aeY : ℝ, 0 < A ∧ A0 < A ∧ 0 < adu ∧ adu ≤ 1 / 2 ∧ 0 < aeY ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S standard.flow → ai7 F →
      ∀ (O : adG F) {constants : agd}
        (setup : a76 constants) {start nO aKn : ℝ},
      cbR setup F O start nO aKn → aKn ≤ aeY →
      ∀ (t : ℝ) (ahL : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t ahL).w6) (c : ℝ) (hc : 0 < c), c ≤ theta →
      ∀ (U V : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 c) U)
        (awG : rJ F (F.slice t) t
          ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 c) V)
        (initial : asT F t ahL i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart → (F.parameters.h t) ^ 2 ≤ 1 →
      t + c / ((F.parameters.h t)⁻¹ ^ 2) ∈ abg O ∩ Ici start →
      (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) →
      (∀ hs x, x ∈ V → HEq (awG.forward 0 hs x) x) →
      ∀ y : (F.slice t).carrier, y ∈ U → y ∈ V →
      ∃ closed : rJ F (F.slice t) t
          ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 c) U,
        atT F S A eta closed initial.chart ∧
        (∀ hs x, x ∈ U → HEq (closed.forward 0 hs x) x) ∧
        (∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Icc 0 c) x,
          closed.forward s hs' x = e.forward s hs x) ∧
        closed.forward c ⟨hc.le, le_rfl⟩ y =
          awG.forward c ⟨hc.le, le_rfl⟩ y := by
  obtain ⟨A, adu, aeY, hA, hA0, aqQ, a5R, aPB, abT⟩ :=
    xDA.{u} P standard aWv lX A0
  refine ⟨A, adu, aeY, hA, hA0, aqQ, a5R, aPB, ?_⟩
  intro F z5 S hS ab5 O constants setup start nO aKn aSb hdelta
    t ahL hn i c hc bBR U V e awG initial eta jh auU comparison cQ
    htime based gH4 y hyU hyV
  let q := aVT initial
  have htarget : q.target = U := comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := htarget ▸ q.open_target
  have extended : ∃ d : ℝ, c < d ∧
      ∃ e' : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 d) U,
        ∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
          e'.forward s hs' x = e.forward s hs x := by
    by_cases hT : t + c / ((F.parameters.h t)⁻¹ ^ 2) ∈ F.lG
    · let pKj : Nonempty (F.slice (t + c / ((F.parameters.h t)⁻¹ ^ 2))).carrier :=
        ⟨awG.forward c ⟨hc.le, le_rfl⟩ y⟩
      obtain ⟨r, hr, hr'⟩ := rH.gEF e.iO hc
        (F.event (t + c / ((F.parameters.h t)⁻¹ ^ 2)) hT).ag9
      have ana := abT F z5 S hS ab5 O setup aSb hdelta
        t ahL hn i c hc bBR U V e awG initial eta jh auU comparison cQ
        hT pKj htime r hr hr' based gH4 y hyU hyV
      obtain ⟨d, hcd, _hdH, e', same, _endpoint⟩ :=
        xDB P ab5 e hU hc O hT htime.1.2
          r hr hr' ana
      exact ⟨d, hcd, e', same⟩
    · obtain ⟨d, hcd, _hdH, e', same⟩ :=
        xBB e hU hc O htime.1.2 hT
      exact ⟨d, hcd, e', same⟩
  obtain ⟨d, hcd, e', same⟩ := extended
  obtain ⟨closed, xDC, xDD⟩ :=
    xDE P ab5 S hA hc hcd
      (bBR.trans_lt lX) e e' initial same comparison
  have pKk (s : ℝ) (hs : s ∈ Ico 0 c) (hs' : s ∈ Icc 0 c) (x) :
      closed.forward s hs' x = e.forward s hs x :=
    (xDC s hs' ⟨hs.1, hs.2.trans hcd⟩ x).trans
      (same s hs ⟨hs.1, hs.2.trans hcd⟩ x)
  have pKl (hs : (0 : ℝ) ∈ Icc 0 c) (x) (hx : x ∈ U) :
      HEq (closed.forward 0 hs x) x :=
    (heq_of_eq (pKk 0 ⟨le_rfl, hc⟩ hs x)).trans (based _ x hx)
  refine ⟨closed, xDD, pKl, pKk, ?_⟩
  apply rH.ebb closed awG hc.le Subset.rfl Subset.rfl y hyU hyV
  exact eq_of_heq ((pKl _ y hyU).trans (gH4 _ y hyV).symm)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
private theorem xF4 (v : V) :
    Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x : V => Bundle.TotalSpace.mk' V x (E := Qc (𝓡 n)) v) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
private theorem pK6
    {g : RiemannianMetric n V} (D : aO g)
    (T : r6 n V 2) (hT : vX T)
    (x u v w : V) :
    D.j7 T x ![u, v, w] =
      fderiv ℝ (fun y => T y ![v, w]) x u -
        (T x ![D.aeZ u v x, w] +
          T x ![v, D.aeZ u w x]) := by
  let X : Fin 3 → (y : V) → Qc (𝓡 n) y := fun i _ => ![u, v, w] i
  have h := M04.bWh D hT isOpen_univ
    (fun i => xF4 (![u, v, w] i)) (mem_univ x)
  change M04.aHm D T X x =
    D.j7 T x ![u, v, w] at h
  rw [← h]
  unfold M04.aHm
  simp only [X, mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
    Fin.sum_univ_two]
  change fderiv ℝ (fun y => T y ![v, w]) x u -
      (T x (Function.update ![v, w] 0 (D.aeZ u v x)) +
        T x (Function.update ![v, w] 1 (D.aeZ u w x))) = _
  have h0 : Function.update ![v, w] 0 (D.aeZ u v x) =
      ![D.aeZ u v x, w] := by
    ext i
    fin_cases i <;> simp
  have h1 : Function.update ![v, w] 1 (D.aeZ u w x) =
      ![v, D.aeZ u w x] := by
    ext i
    fin_cases i <;> simp
  rw [h0, h1]
theorem pJ6
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0)
    (x u v w : V) :
    let H : r6 n V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    D0.j7 H x ![u, v, w] =
      D0.j7 H x ![u, w, v] := by
  let H : r6 n V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  have hs (y a b : V) : H y ![a, b] = H y ![b, a] := by
    exact congrArg₂ (fun p q : ℝ => p - q) (g1.symm y a b) (g0.symm y a b)
  change D0.j7 H x ![u, v, w] = _
  rw [pK6 D0 H (cCk g0 g1),
    pK6 D0 H (cCk g0 g1)]
  have heq : (fun y => H y ![v, w]) = fun y => H y ![w, v] :=
    funext fun y => hs y v w
  rw [heq, hs x (D0.aeZ u v x) w,
    hs x v (D0.aeZ u w x)]
  ring
theorem xBp
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0)
    (x : V) (hzero : ∀ a b : V, D0.aeZ a b x = 0)
    (u v w z : V) :
    let H : r6 n V 2 :=
      fun y a => g1.inner y (a 0) (a 1) - g0.inner y (a 0) (a 1)
    D0.j7 (D0.j7 H) x ![u, v, w, z] =
      D0.j7 (D0.j7 H) x ![u, v, z, w] := by
  let H : r6 n V 2 :=
    fun y a => g1.inner y (a 0) (a 1) - g0.inner y (a 0) (a 1)
  have heq : (fun y => D0.j7 H y ![v, w, z]) =
      fun y => D0.j7 H y ![v, z, w] := by
    funext y
    exact pJ6 D0 y v w z
  have h := congrArg (fun f : V → ℝ => fderiv ℝ f x u) heq
  calc
    _ = fderiv ℝ (fun y => D0.j7 H y ![v, w, z]) x u :=
      (iwF D0 H
        (cCk g0 g1) x hzero ![v, w, z] u).symm
    _ = fderiv ℝ (fun y => D0.j7 H y ![v, z, w]) x u := h
    _ = _ := iwF D0 H
      (cCk g0 g1) x hzero ![v, z, w] u
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem xEh (u : ℝ) (hu : u < 1)
    (q : aZ) (s : ℝ) (i j : Fin 3) :
    M04.aXd (lN.ayN u hu)
      (lN.wP.symm (0, s)) (ContinuousLinearMap.id ℝ E₃) i j =
      (ab6 u (chartAt E₂ q) (chartAt E₂ q q, s))⁻¹ i j := by
  let g := lN.ayN u hu
  let x := lN.wP.symm ((0, s) : n6)
  let A := M04.aSO g x (ContinuousLinearMap.id ℝ E₃)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi : A.IsInvertible :=
    M04.c0v g x (ContinuousLinearEquiv.refl ℝ E₃)
  have hpair := fng g x (ContinuousLinearMap.id ℝ E₃)
    (A.inverse (b j)) (b i)
  change inner ℝ (A (A.inverse (b j))) (b i) = g.inner x (A.inverse (b j)) (b i) at hpair
  rw [hi.self_apply_inverse] at hpair
  have d7 := lN.itO u hu x (A.inverse (b j)) i
  dsimp only [x] at d7
  rw [lN.wP.apply_symm_apply] at d7
  have hdiag : (32 : ℝ) * (1 - u) / (‖(0 : E₂)‖ ^ 2 + 4) ^ 2 = 2 * (1 - u) := by
    norm_num
    ring
  rw [hdiag] at d7
  change inner ℝ (b i) (A.inverse (b j)) = _
  rw [lN.jRf hu]
  have hp : inner ℝ (b j) (b i) =
      (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ) * (A.inverse (b j)) i :=
    hpair.trans (by simpa only [g, x, b, EuclideanSpace.basisFun_apply] using d7)
  have hd : (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ) ≠ 0 := by
    fin_cases i <;> norm_num <;> linarith
  have hc : (A.inverse (b j)) i =
      inner ℝ (b j) (b i) / (![2 * (1 - u), 2 * (1 - u), 1] i : ℝ) :=
    (eq_div_iff hd).mpr (by nlinarith only [hp])
  rw [EuclideanSpace.basisFun_inner, hc]
  fin_cases i <;> fin_cases j <;>
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, Matrix.diagonal]
theorem pKx (u : ℝ) (hu : u < 1)
    (q : aZ) (s : ℝ) {r : ℕ} (T : r6 3 E₃ r)
    (hT : ∃ A : MultilinearMap ℝ (fun _ : Fin r => E₃) ℝ,
      ∀ v, T (lN.wP.symm (0, s)) v = A v) :
    ((lN.ayN u hu).acp T
      (lN.wP.symm (0, s))) ^ 2 =
      akP u (chartAt E₂ q) (chartAt E₂ q q, s)
        (fun a => T (lN.wP.symm (0, s))
          (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) := by
  have h := M04.fMm (lN.ayN u hu) T
    (lN.wP.symm (0, s)) hT (ContinuousLinearEquiv.refl ℝ E₃)
  dsimp only at h
  rw [h]
  unfold akP
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  change T _ (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) *
    T _ (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (b j)) *
      (∏ j, M04.aXd (lN.ayN u hu)
        (lN.wP.symm (0, s)) (ContinuousLinearMap.id ℝ E₃) (a j) (b j)) = _
  simp only [xEh u hu q s]
  ring
theorem pKz
    (u : ℝ) (hu : u < 1) (g1 : RiemannianMetric 3 E₃)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) (B : abl) {U : Set E₃} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E₂ q) (lN.wP x) i j)
    (s : ℝ) (hx : lN.wP.symm (0, s) ∈ U) (k : ℕ) :
    let H : r6 3 E₃ 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
    ((lN.ayN u hu).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s))) ^ 2 =
      akP u (chartAt E₂ q) (chartAt E₂ q q, s)
        (abt u (chartAt E₂ q) B k (chartAt E₂ q q, s)) := by
  dsimp only
  let H : r6 3 E₃ 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
  have hT := lZw D0 H
    (cCk _ _) k
  rw [pKx u hu q s _ (hT.1 _)]
  congr 1
  funext a
  have h := pKA u hu g1 D0 q B hU hcoeff k hx a
  simpa only [ContinuousLinearEquiv.apply_symm_apply, lN.aLa] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def xGi
    {g : RiemannianMetric 3 E₃} (D : aO g) (x : E₃) :
    E₃ →ₗ[ℝ] E₃ →ₗ[ℝ] E₃ :=
  LinearMap.mk₂ ℝ (fun u v => D.aeZ u v x)
    (fun u v w => congrFun (D.g7K u v w) x)
    (fun c u v => congrFun (D.g7L c u v) x)
    (fun u v w => congrFun (D.g7J u v w) x)
    (fun c u v => congrFun (D.glB c u v) x)
theorem iu3 (t : ℝ) (ht : t < 1)
    (D : aO (lN.ayN t ht))
    (q : aZ) (s : ℝ) (u v : E₃) :
    D.aeZ u v (lN.wP.symm (0, s)) = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let p := lN.wP.symm ((0, s) : n6)
  have hz : xGi D p = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    exact lN.lRW t ht D q s i j
  exact congrArg (fun L : E₃ →ₗ[ℝ] E₃ →ₗ[ℝ] E₃ => L u v) hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.je
open Proofs.je
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem pIF
    (u : ℝ) (q : aZ) {r : ℕ}
    (T S : V → (Fin r → Fin 3) → ℝ) (alpha beta : ℝ) (p : V)
    (hT : ∀ a, DifferentiableAt ℝ (fun y => T y a) p)
    (hS : ∀ a, DifferentiableAt ℝ (fun y => S y a) p)
    (a : Fin (r + 1) → Fin 3) :
    awk u (chartAt E2 q)
        (fun y b => alpha * T y b + beta * S y b) p a =
      alpha * awk u (chartAt E2 q) T p a +
        beta * awk u (chartAt E2 q) S p a := by
  unfold awk
  rw [fderiv_fun_add ((hT _).const_mul alpha) ((hS _).const_mul beta),
    fderiv_const_mul (hT _) alpha, fderiv_const_mul (hS _) beta]
  simp only [add_apply, smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hα (c v : ℝ) : c * (alpha * v) = alpha * (c * v) := by ring
  have hβ (c v : ℝ) : c * (beta * v) = beta * (c * v) := by ring
  simp_rw [hα, hβ, ← Finset.mul_sum]
  ring
theorem xyM
    (beta u : ℝ) (hu : u < 1) (B : abl)
    (q : aZ) {U : Set V} (hU : IsOpen U)
    (hB : ∀ i j : Fin 3, ContDiffOn ℝ ∞
      (fun y => vh B (chartAt E2 q) y i j) U)
    (k : ℕ) (p : V) (hp : p ∈ U) (a : Fin (2 + (k + 1)) → Fin 3) :
    abt u (chartAt E2 q)
        (fun z v w => beta * B z v w) (k + 1) p a =
      beta * abt u (chartAt E2 q) B (k + 1) p a := by
  have hsmooth (j : ℕ) (b : Fin (2 + j) → Fin 3) (y : V) (hy : y ∈ U) :
      Qi ℝ ∞ (fun z => abt u (chartAt E2 q) B j z b) y :=
    nD.irp hu q
      (fun i l => ((hB i l).contDiffAt (hU.mem_nhds hy)).sub
        (lN.a22 u q i l).contDiffAt) j b
  induction k generalizing p with
  | zero =>
    have heq : abt u (chartAt E2 q)
        (fun z v w => beta * B z v w) 0 = fun y b =>
      beta * abt u (chartAt E2 q) B 0 y b +
        (beta - 1) * ab6 u (chartAt E2 q) y (b 0) (b 1) := by
      funext y b
      simp only [abt, vh]
      ring
    change awk u (chartAt E2 q)
      (abt u (chartAt E2 q)
        (fun z v w => beta * B z v w) 0) p a = _
    rw [heq, pIF u q _ _ beta (beta - 1) p
      (fun b => (hsmooth 0 b p hp).differentiableAt (by simp))
      (fun b => (lN.a22 u q (b 0) (b 1)).differentiable
        (by simp) p) a, xyN u hu q p a]
    simp only [mul_zero, add_zero]
    rfl
  | succ k ih =>
    have heq (b : Fin (2 + (k + 1)) → Fin 3) :
        (fun y => abt u (chartAt E2 q)
          (fun z v w => beta * B z v w) (k + 1) y b) =ᶠ[𝓝 p]
        fun y => beta * abt u (chartAt E2 q) B (k + 1) y b := by
      filter_upwards [hU.mem_nhds hp] with y hy
      exact ih y hy b
    change awk u (chartAt E2 q)
        (abt u (chartAt E2 q)
          (fun z v w => beta * B z v w) (k + 1)) p a = _
    rw [pH0 u q heq]
    have h := pIF u q
      (abt u (chartAt E2 q) B (k + 1)) (fun _ _ => 0)
      beta 0 p (fun b => (hsmooth (k + 1) b p hp).differentiableAt (by simp))
      (fun _ => differentiableAt_const (0 : ℝ)) a
    simpa only [mul_zero, zero_mul, add_zero, abt] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
local notation "E" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
  [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
  {S : anL F.n5} {eta : ℝ}
  {J : Set ℝ} {U : Set (F.slice t).carrier}
  (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
  (initial : asT F t hT i A)
  (comparison : atT F S A eta e initial.chart)
  (s : ℝ) (hs : s ∈ J)
noncomputable def aXu :
    Qg (𝓡 3) (𝓡 3) E
      (F.slice (t + s / ((F.parameters.h t)⁻¹ ^ 2))).carrier ∞ :=
  (aVT initial).trans
    (rH.aWD e
      (comparison.choose_spec.2.2.2.1 ▸ (aVT initial).open_target) s hs)
theorem ddz :
    (aXu e initial comparison s hs).source =
      F.n5.metric.ball 0 A := by
  ext x
  change (x ∈ F.n5.metric.ball 0 A ∧ initial.chart x ∈ U) ↔ _
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  exact comparison.choose_spec.2.2.2.1 ▸ mem_image_of_mem initial.chart hx
theorem iwp (x : E) :
    aXu e initial comparison s hs x =
      e.forward s hs (initial.chart x) := rfl
theorem jTE (hh : 0 < F.parameters.h t)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) (v w : E) :
    (aEY (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
      ((F.parameters.h t)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hh))).inner
      (aXu e initial comparison s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (aXu e initial comparison s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aXu e initial comparison s hs) x w) =
        a6Z e initial.chart s hs x v w := by
  have hV : IsOpen (F.n5.metric.ball 0 A) :=
    (aVT initial).open_source
  have himage := comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U :=
    fun _ hy => himage ▸ mem_image_of_mem initial.chart hy
  exact (rH.gFd e hU hV initial.a4n
    hmap s hs hx v w).trans (ect e initial.chart s hs x v w).symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "I" => Fin 3
local notation "Triple" => I × (I × I)
local notation "Tensor" => I → I → I → ℝ
noncomputable def aSV (T : Tensor) : Qa ℝ Triple :=
  WithLp.toLp 2 (fun p => T p.1 p.2.1 p.2.2)
theorem pJ7 (T : Tensor) :
    ‖aSV T‖ ^ 2 = ∑ i, ∑ j, ∑ k, T i j k ^ 2 := by
  simp only [aSV, dqG, Fintype.sum_prod_type]
theorem lZe (T : Tensor) :
    ‖aSV (fun i j k => T j k i)‖ = ‖aSV T‖ := by
  let e : Triple ≃ Triple :=
    { toFun := fun p => (p.2.1, p.2.2, p.1)
      invFun := fun p => (p.2.2, p.1, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact fm9 e (fun p => T p.1 p.2.1 p.2.2)
theorem lZf (T : Tensor) :
    ‖aSV (fun i j k => T j i k)‖ = ‖aSV T‖ := by
  let e : Triple ≃ Triple :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact fm9 e (fun p => T p.1 p.2.1 p.2.2)
theorem xCW (T : Tensor) :
    ‖(WithLp.toLp 2 (fun p : (I × I) × I => T p.1.1 p.1.2 p.2) :
      Qa ℝ ((I × I) × I))‖ = ‖aSV T‖ := by
  exact fm9 (Equiv.prodAssoc I I I) (fun p => T p.1 p.2.1 p.2.2)
theorem xCX (T : Tensor) :
    ‖(WithLp.toLp 2 (fun j => ∑ i, T i i j) : Qa ℝ I)‖ ≤
      Real.sqrt 3 * ‖aSV T‖ := by
  have h := xCY (fun j i k => T i k j)
  change _ ≤ Real.sqrt 3 * ‖aSV (fun j i k => T i k j)‖ at h
  rwa [lZe] at h
theorem pKc
    (A : I → I → ℝ) (U S : Tensor) :
    |∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j| ≤
      Real.sqrt 3 *
        ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) : Qa ℝ (I × I))‖ *
        ‖aSV U‖ * ‖aSV S‖ := by
  let t := fun l => ∑ k, U k k l
  have h := jTY (fun p : I × I => A p.1 p.2)
    (fun p : I × I => ∑ l, t l * S l p.1 p.2)
  have heq : (∑ p : I × I, A p.1 p.2 * ∑ l, t l * S l p.1 p.2) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * U k k l * S l i j := by
    simp only [Fintype.sum_prod_type, t, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [heq] at h
  refine h.trans ?_
  have hc := xAS t (fun l (p : I × I) => S l p.1 p.2)
  have ht := xCX U
  calc
    _ ≤ ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) : Qa ℝ (I × I))‖ *
        (‖(WithLp.toLp 2 t : Qa ℝ I)‖ * ‖aSV S‖) :=
      mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ ≤ ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) : Qa ℝ (I × I))‖ *
        ((Real.sqrt 3 * ‖aSV U‖) * ‖aSV S‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring
theorem pKd
    (A : I → I → ℝ) (U S : Tensor) :
    |∑ i, ∑ j, ∑ k, ∑ l, A i j * U i k l * S l k j| ≤
      ‖(WithLp.toLp 2 (fun p : I × I => A p.1 p.2) : Qa ℝ (I × I))‖ *
        ‖aSV U‖ * ‖aSV S‖ := by
  have h := xAR A (fun i (p : I × I) => U i p.1 p.2)
    (fun (p : I × I) j => S p.2 p.1 j)
  simp only [Fintype.sum_prod_type] at h
  have hs : ‖(WithLp.toLp 2 (fun p : (I × I) × I => S p.1.2 p.1.1 p.2) :
      Qa ℝ ((I × I) × I))‖ = ‖aSV S‖ := by
    exact (xCW (fun i j k => S j i k)).trans
      (lZf S)
  rw [hs] at h
  exact h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {G : uO.{u}} {C : l5.{u}}
  {origin scale c A L : ℝ} {U : Set C.carrier}
theorem xAN
    (h04 : kD.{u})
    (e : abI G C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) (hc : c ≤ 0) (hA : 0 ≤ A) (hL : 0 < L)
    (yP : bee e x 0 ≤ L)
    (iwA : ∀ s (hs : s ∈ Ioo c 0), L < bee e x s →
      let p := e.aaF s (Ioo_subset_Icc_self hs) x
      bhI (G.metric p.1) (G.connection p.1) p.2 A)
    (tO : A * L * (-c) ≤ 1 / 4) :
    ∀ s ∈ Icc c 0, bee e x s ≤ 4 * L / 3 := by
  have hcont : ContinuousOn (bee e x) (Icc c 0) := by
    intro s hs
    exact (jT7 h04 e hx s hs).continuousWithinAt
  apply lYR hc hA hL hcont yP ?_ (by
    simpa only [zero_sub] using tO)
  intro s hs tW
  let p := e.aaF s (Ioo_subset_Icc_self hs) x
  have h := iwA s hs tW
  have hd := jT7 h04 e hx s (Ioo_subset_Icc_self hs)
  refine ⟨_, hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2), ?_⟩
  have hvalue : bee e x s = G.scalar p / scale := by
    classical
    simp only [bee, dif_pos (Ioo_subset_Icc_self hs), p]
  rw [hvalue, abs_div, abs_of_pos (pow_pos e.iO 2)]
  calc
    _ ≤ (A * G.scalar p ^ 2) / scale ^ 2 :=
      div_le_div_of_nonneg_right h.2.2 (sq_nonneg scale)
    _ = _ := by rw [div_pow]; ring
theorem xAO
    (P : aBn.{u}) (awX : eOJ G)
    (e : abI G C origin scale (Icc c 0) U)
    {x : C.carrier} (hx : x ∈ U) (hc : c ≤ 0) (hA : 0 ≤ A) (hL : 0 < L)
    (yP : bee e x 0 ≤ L)
    (iwA : ∀ s (hs : s ∈ Ioo c 0), L < bee e x s →
      let p := e.aaF s (Ioo_subset_Icc_self hs) x
      bhI (G.metric p.1) (G.connection p.1) p.2 A)
    (tO : A * L * (-c) ≤ 1 / 4) {eta : ℝ} (jh : 0 < eta)
    (aN1 : bP8 (4 * L / 3) eta ≤ scale) :
    ∀ s (hs : s ∈ Icc c 0),
      let p := e.aaF s hs x
      |G.aPX p| ≤ (13 * max (4 * L / 3) 1) * scale ∧
        (G.connection p.1).agn p.2 ≤ eta * scale := by
  have hscalar := xAN P.m04 e hx hc hA hL yP iwA tO
  intro s hs
  let p := e.aaF s hs x
  have ht : p.1 ∈ G.interval := (G.aXf p.1).mp ⟨p.2⟩
  have hvalue : G.scalar p / scale ≤ 4 * L / 3 := by
    classical
    simpa only [bee, dif_pos hs, p] using hscalar s hs
  exact xAP P G awX ht (by positivity) jh aN1
    ((div_le_iff₀ e.iO).mp hvalue)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
private theorem ivC {F : kW.{u}} {s t : ℝ}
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
  (aGp : ∀ u ∈ abg O ∩
      Ico (wO (p.i - 1)) O.H,
    F.parameters.delta u ≤ B.delta S.setup.n5 S.constants)
include awR aPY hC hBase hT aN1 aAE aCi awX auz aGp
theorem lW3
    (P : aqZ.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {a L : ℝ}
    (e : rJ F Z base Q (Icc a 0) U)
    (ha : a ≤ 0) (haT : -T ≤ a) {x : Z.carrier} (hx : x ∈ U)
    (hL : 1 ≤ L)
    (bGm : (F.connection (base + 0 / Q)).aF
      (e.forward 0 ⟨ha, le_rfl⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1) :
    ∀ s (hs : s ∈ Icc a 0),
      (F.connection (base + s / Q)).aF (e.forward s hs x) ≤ 4 * L * Q := by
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
      base + z / 1 = base + (Q * z) / Q := by
    rw [div_one, mul_div_cancel_left₀ z hQ.ne']
  let f : rJ F Z base 1 (Icc (a / Q) 0) U :=
    Proofs.je.bm9 e (by norm_num) ordConnected_Icc
      (fun z => Q * z) hmem hmono lB
  have yA (z : ℝ) (hz : z ∈ Icc (a / Q) 0) :
      aUQ f x z = aUQ e x (Q * z) := by
    rw [byR f x z hz, byR e x (Q * z) (hmem hz)]
    have he := Proofs.je.bo7 e
      (by norm_num) ordConnected_Icc (fun z => Q * z) hmem hmono lB z hz x
    change HEq (f.forward z hz x) (e.forward (Q * z) (hmem hz) x) at he
    exact ivC (lB z hz) he
  let rho := (Real.sqrt (L * Q))⁻¹
  have jD : 0 < rho := inv_pos.mpr (Real.sqrt_pos.mpr hLQ)
  have dqJ : rho⁻¹ ^ 2 = L * Q := by
    dsimp only [rho]
    rw [inv_inv, Real.sq_sqrt hLQ.le]
  have hzero : (0 : ℝ) ∈ Icc (a / Q) 0 :=
    ⟨div_nonpos_of_nonpos_of_nonneg ha hQ.le, le_rfl⟩
  have hstart : aUQ f x 0 ≤ 2 * rho⁻¹ ^ 2 := by
    rw [yA 0 hzero, mul_zero, byR e x 0 ⟨ha, le_rfl⟩, dqJ]
    exact bGm.trans (by linarith only [hLQ])
  have apU : ∀ z ∈ Ioo (a / Q) 0, base + z / 1 ∉ F.lG →
      rho⁻¹ ^ 2 ≤ aUQ f x z →
        |cvb f x z| ≤ aTJ S B * aUQ f x z ^ 2 := by
    intro z hz _hnot tW
    have hzI := Ioo_subset_Icc_self hz
    have b1n : Q ≤ (F.connection (base + z / 1)).aF (f.forward z hzI x) := by
      rw [dqJ, byR f x z hzI] at tW
      exact (by nlinarith only [hL, hQ] : Q ≤ L * Q).trans tW
    have htime : base + z / 1 ∈ Ico (base - T / Q) base := by
      have hleft := div_le_div_of_nonneg_right haT hQ.le
      rw [neg_div] at hleft
      simp only [mem_Ico, div_one]
      constructor <;> linarith only [hleft, hz.1, hz.2]
    have h := iwN S B p O awR aPY hC
      hBase hT aN1 aAE aCi awX auz aGp htime
      (f.forward z hzI x) b1n
    classical
    simpa only [aUQ, cvb, dif_pos hzI] using h.2.2
  have tO : 64 * aTJ S B * rho⁻¹ ^ 2 * (-(a / Q)) ≤ 1 := by
    rw [dqJ]
    have heq : 64 * aTJ S B * (L * Q) * (-(a / Q)) =
        64 * aTJ S B * L * (-a) := by
      field_simp [hQ.ne']
    rw [heq]
    exact bCI
  have hbound := gH2 P awX f hx hzero.1
    (dqy S B) jD hstart apU tO
  intro s hs
  have hs' : s / Q ∈ Icc (a / Q) 0 :=
    ⟨div_le_div_of_nonneg_right hs.1 hQ.le, div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le⟩
  have h := hbound (s / Q) hs'
  have hcancel : Q * (s / Q) = s := by field_simp
  rw [yA (s / Q) hs', hcancel, byR e x s hs, dqJ] at h
  simpa only [mul_assoc] using h
theorem xtx
    (P : aBn.{u})
    {Z : l5.{u}} {U : Set Z.carrier} {a L eta : ℝ}
    (e : rJ F Z base Q (Icc a 0) U)
    (ha : a ≤ 0) (haT : -T ≤ a) {x : Z.carrier} (hx : x ∈ U)
    (hL : 1 ≤ L)
    (bGm : (F.connection (base + 0 / Q)).aF
      (e.forward 0 ⟨ha, le_rfl⟩ x) ≤ L * Q)
    (bCI : 64 * aTJ S B * L * (-a) ≤ 1)
    (jh : 0 < eta) (bT5 : bP8 (4 * L) eta ≤ Q) :
    ∀ s (hs : s ∈ Icc a 0),
      |(F.connection (base + s / Q)).iQ (e.forward s hs x)| ≤
          (13 * max (4 * L) 1) * Q ∧
        (F.connection (base + s / Q)).agn (e.forward s hs x) ≤ eta * Q := by
  have hscalar := lW3 S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp
    ⟨P.m04, P.m13.a4h⟩ e ha haT hx hL bGm bCI
  intro s hs
  apply gHW P
    (awX _ (e.afN (mem_image_of_mem _ hs))) (by linarith only [hL])
    jh bT5 (mem_univ _)
  exact hscalar s hs
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open PoincareMT.Proofs.je
theorem pKT {B B' : abl}
    {c : Qn aZ (Qa ℝ (Fin 2))}
    {p : n6}
    (h : ∀ v w, B' (c.symm p.1, p.2) v w = B (c.symm p.1, p.2) v w) (a b : Fin 3) :
    vh B' c p a b = vh B c p a b := by
  unfold vh
  exact h _ _
theorem xFw {t : ℝ}
    {c : Qn aZ (Qa ℝ (Fin 2))}
    {B B' : abl} {O : Set n6} (hO : IsOpen O)
    (hcoef : ∀ p ∈ O, ∀ a b : Fin 3,
      vh B' c p a b = vh B c p a b) :
    ∀ k : ℕ, ∀ p ∈ O,
      abt t c B' k p = abt t c B k p := by
  intro k
  induction k with
  | zero =>
    intro p hp
    funext a
    simp only [abt, hcoef p hp]
  | succ k ih =>
    intro p hp
    funext a
    simp only [abt, awk]
    have hev : (fun q => abt t c B' k q (fun i => a i.succ)) =ᶠ[𝓝 p]
        (fun q => abt t c B k q (fun i => a i.succ)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      rw [ih q hq]
    have hfd := hev.fderiv_eq (𝕜 := ℝ)
    rw [ih p hp]
    congr 1
    exact congrArg (fun L => L (oK (a 0))) hfd
theorem xFx {epsilon : ℝ} {I : Set ℝ}
    {B B' : ℝ → abl} (h : aiP epsilon I B)
    (heq : ∀ s ∈ I, ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w, B' s z v w = B s z v w) :
    aiP epsilon I B' := by
  obtain ⟨hsmooth, bound, hbound, yJ⟩ := h
  refine ⟨fun s hs q a b => ?_, bound, hbound, fun s hs z hz => ?_⟩
  · refine (hsmooth s hs q a b).congr ?_
    intro p hp
    exact pKT (fun v w => heq s hs _ hp.2 v w) a b
  · have hO : IsOpen ((chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
        Ioo (-epsilon⁻¹) epsilon⁻¹) :=
      (chartAt (Qa ℝ (Fin 2)) z.1).open_target.prod isOpen_Ioo
    have hcoef : ∀ p ∈ (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ
        Ioo (-epsilon⁻¹) epsilon⁻¹, ∀ a b : Fin 3,
        vh (B' s) (chartAt (Qa ℝ (Fin 2)) z.1) p a b =
          vh (B s) (chartAt (Qa ℝ (Fin 2)) z.1) p a b :=
      fun p hp a b => pKT
        (fun v w => heq s hs _ hp.2 v w) a b
    have hp : (((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2) : n6) ∈
        (chartAt (Qa ℝ (Fin 2)) z.1).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
      ⟨(chartAt (Qa ℝ (Fin 2)) z.1).map_source (mem_chart_source _ z.1), hz⟩
    have key : ah1 s (B' s) ⌊epsilon⁻¹⌋₊ z =
        ah1 s (B s) ⌊epsilon⁻¹⌋₊ z := by
      simp only [ah1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [xFw hO hcoef k _ hp]
    rw [key]
    exact yJ s hs z hz
theorem xAz {epsilon beta : ℝ}
    (a7D : fXQ.{u} epsilon beta) (I : a1Y.{u} epsilon beta)
    {F : kW.{u}} {C : l5.{u}} {origin Cc : ℝ}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g) (bFc : N.epsilon = epsilon)
    (e : rJ F C origin (N.scale⁻¹ ^ 2) (Ioc (-1 : ℝ) 0) N.carrier)
    (hscalar : (F.connection (origin + 0 / (N.scale⁻¹ ^ 2))).aF
      (e.forward 0 (by constructor <;> norm_num) N.center) =
        N.connection.aF N.center)
    (hpull : ∀ s ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ v w,
        azP e N.cO s z v w =
          I.chO I.aG7.coordinate s z v w) :
    ajR F (origin + 0 / (N.scale⁻¹ ^ 2))
      (e.forward 0 (by constructor <;> norm_num) N.center) epsilon Cc := by
  obtain ⟨G⟩ := a7D I
  have lZ := G.comparison
  rw [G.aLn] at lZ
  have acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP e N.cO) := by
    rw [bFc]
    exact xFx lZ hpull
  obtain ⟨S, hS⟩ := iv8 N e hscalar acg
  rw [← bFc]
  exact ajR.b9 S hS
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xFl
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {origin scale : ℝ} {I : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier)
    (D : rJ F C origin scale I U)
    (s : ℝ) (hs : s ∈ I) (gU : RiemannianMetric 3 U)
    (d7 : ∀ x : U, ∀ v w : Qc (𝓡 3) x,
      gU.inner x v w = D.abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (theta : aZ) (c : ℝ)
    (dQ : Qg (𝓡 3) (𝓡 3) E U ∞)
    (hsource : dQ.source = Metric.ball 0 (1 / 2))
    (hmap : ∀ p ∈ Metric.ball (0 : E) (1 / 2),
      (dQ p).val = aku N theta c p)
    (hdomain : Metric.ball (0 : E) (1 / 2) ⊆ aL0 N c)
    {p : E} (hp : p ∈ Metric.ball 0 (1 / 2)) :
    gU.c7 dQ p =
      amj (azP D N.cO s) theta c p := by
  obtain ⟨L, hL⟩ := lZb D N.cO s hs
    (aw9 theta c p)
  have hd := pJP N U theta c dQ hsource hmap hp
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change gU.inner (dQ p) (mfderiv (𝓡 3) (𝓡 3) dQ p v)
    (mfderiv (𝓡 3) (𝓡 3) dQ p w) = _
  rw [d7]
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (dQ p)
    (mfderiv (𝓡 3) (𝓡 3) dQ p v) =
      mfderiv (𝓡 3) (𝓡 3) (aku N theta c) p v at hv
  change mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (dQ p)
    (mfderiv (𝓡 3) (𝓡 3) dQ p w) =
      mfderiv (𝓡 3) (𝓡 3) (aku N theta c) p w at hw
  rw [hv, hw, hmap p hp]
  rw [lZK _ theta c p L hL v w]
  simp only [azP, dif_pos hs]
  rw [cJh, cJh,
    ← dpN N theta c (hdomain hp),
    ← dpN N theta c (hdomain hp)]
  rfl
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
namespace PoincareMT.je
theorem xHp {A m : ℝ} (hA : 0 < A) (hm : 0 < m) :
    ∃ L d : ℝ, 1 ≤ L ∧ 2 / m ≤ L ∧ 0 < d ∧ d ≤ m ∧ d ≤ 1 ∧
      64 * A * L * (2 * d) ≤ 1 := by
  let L := max 1 (2 / m)
  let d := min m (min 1 (128 * A * L)⁻¹)
  have hL : 1 ≤ L := le_max_left _ _
  have alq : 0 < L := zero_lt_one.trans_le hL
  have hcoef : 0 < 128 * A * L := by positivity
  have hd : 0 < d := lt_min hm (lt_min zero_lt_one (inv_pos.mpr hcoef))
  have tO : (128 * A * L) * d ≤ 1 := by
    calc
      _ ≤ (128 * A * L) * (128 * A * L)⁻¹ :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hcoef.le
      _ = 1 := mul_inv_cancel₀ hcoef.ne'
  exact ⟨L, d, hL, le_max_right _ _, hd, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), by nlinarith only [tO]⟩
theorem pJU
    {m M d H age : ℝ} (hm : 0 < m) (hd : 0 < d) (hdm : d ≤ m) (dE8 : d ≤ 1)
    (hmH : m ≤ H) (hHM : H ≤ M) (aoM : age ∈ Icc (0 : ℝ) 1) :
    let u := -1 + d / (4 * H)
    let shift := -age + H * u
    u ∈ Ioo (-1 : ℝ) 0 ∧ u ≤ -3 / 4 ∧ shift < 0 ∧
      -(M + 3) ≤ shift - 2 * d ∧
      ∀ a : ℝ, a < -d → u + a / H < -1 - 3 * d / (4 * M) := by
  dsimp only
  have hH : 0 < H := hm.trans_le hmH
  have hM : 0 < M := hH.trans_le hHM
  have hdH : d ≤ H := hdm.trans hmH
  have hpos : 0 < d / (4 * H) := div_pos hd (by positivity)
  have aiw : d / (4 * H) ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * H)).mpr
    linarith only [hdH]
  have heq : H * (-1 + d / (4 * H)) = -H + d / 4 := by
    field_simp [hH.ne']
  refine ⟨⟨by linarith only [hpos], by linarith only [aiw]⟩,
    by linarith only [aiw], ?_, ?_, ?_⟩
  · rw [heq]
    linarith only [aoM.1, hdH, hH]
  · rw [heq]
    linarith only [aoM.2, hHM, dE8]
  · intro a ha
    have z8 : -1 + d / (4 * H) + a / H < -1 - 3 * d / (4 * H) := by
      have hdiv := (div_lt_div_iff_of_pos_right hH).mpr ha
      have hsum : -1 + d / (4 * H) + (-d) / H = -1 - 3 * d / (4 * H) := by
        field_simp [hH.ne']
        ring
      rw [← hsum]
      linarith only [hdiv]
    have hratio : 3 * d / (4 * M) ≤ 3 * d / (4 * H) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hHM])
    exact z8.trans_le (sub_le_sub_left hratio _)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xyD
    {F : kW.{u}} {C : l5.{u}}
    {origin Q dr eta epsilon Cc : ℝ}
    (E : rJ F C origin Q (Icc (-dr) 0) univ)
    (G : bY 3 C.carrier (Icc (-dr) 0)) (x : C.carrier)
    (patch : cTq C eta⁻¹ x)
    (jh : 0 < eta) (iwe : eta ≤ epsilon) (dnS : epsilon < 1 / 2)
    (hdr : 1 ≤ dr)
    (d7 : ∀ s (hs : s ∈ Icc (-dr) 0), ∀ y : C.carrier,
      ∀ v w : Qc (𝓡 3) y,
        E.abL s hs y v w = (G.metric s).inner y v w)
    (hfinal : (G.connection 0).aF x = 1)
    (acg : aiP eta (Icc (-dr) 0)
      (fun s => oP (G.metric s) patch.coordinate))
    (hscalar : (F.connection (origin + 0 / Q)).aF
      (E.forward 0 ⟨by linarith only [hdr], le_rfl⟩ x) = Q) :
    ajR F (origin + 0 / Q)
      (E.forward 0 ⟨by linarith only [hdr], le_rfl⟩ x) epsilon Cc := by
  have hQ := E.iO
  have hz : (0 : ℝ) ∈ Icc (-dr) 0 := ⟨by linarith only [hdr], le_rfl⟩
  have eLH : acF eta 0
      (oP (G.metric 0) patch.coordinate) :=
    ⟨acg.1 0 hz, acg.2.choose, acg.2.choose_spec.1,
      acg.2.choose_spec.2 0 hz⟩
  obtain ⟨N, bFc, _hNscale, baI, cb2, _hNcarrier, eU2⟩ :=
    xwS (G.connection 0) patch jh
      (iwe.trans_lt dnS) hfinal eLH
  let short := N.restrict (bFc.trans_le iwe) dnS
  have xyE : short.connection.aF short.center = 1 := by
    change N.connection.aF N.center = 1
    rw [cb2, baI]
    exact hfinal
  let physical := short.cJC Q⁻¹ (inv_pos.mpr hQ)
  obtain ⟨iwf, fXJ, iwg, _hc, _hcarrier, _hmap⟩ :=
    pHK short xyE hQ
  change physical.epsilon = epsilon at iwf
  have hunit : Ioc (-1 : ℝ) 0 ⊆ Icc (-dr) 0 := by
    intro s hs
    exact ⟨by linarith only [hdr, hs.1], hs.2⟩
  let unit := E.restrict hunit ordConnected_Ioc (subset_univ physical.carrier)
  have lYb : 0 < physical.scale⁻¹ ^ 2 := by rw [fXJ]; exact hQ
  have lB : ∀ s ∈ Ioc (-1 : ℝ) 0,
      origin + s / (physical.scale⁻¹ ^ 2) = origin + id s / Q := by
    intro s _
    rw [fXJ]
    rfl
  let e := bm9 unit lYb ordConnected_Ioc id
    (fun _ hs => hs) (fun _ _ _ _ h => h) lB
  have hpoint : (⟨origin + 0 / (physical.scale⁻¹ ^ 2),
      e.forward 0 (by constructor <;> norm_num) physical.center⟩ : Σ t, (F.slice t).carrier) =
        ⟨origin + 0 / Q, E.forward 0 hz x⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    have yI := bo7 unit lYb ordConnected_Ioc id
      (fun _ hs => hs) (fun _ _ _ _ h => h) lB
        0 (by constructor <;> norm_num) physical.center
    exact yI.trans (heq_of_eq (congrArg (E.forward 0 hz) baI))
  have lYc : (F.connection (origin + 0 / (physical.scale⁻¹ ^ 2))).aF
      (e.forward 0 (by constructor <;> norm_num) physical.center) =
        physical.connection.aF physical.center := by
    rw [iwg]
    exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hpoint).trans hscalar
  have kL := (acg.wSI hunit).dT6 jh iwe
    (fun _ hs => hs.2.trans_lt zero_lt_one)
  have lZ : aiP physical.epsilon (Ioc (-1 : ℝ) 0)
      (azP e physical.cO) := by
    rw [iwf]
    apply kL.congr_cylinder
    intro s hs z _hz v w
    have hr := lXP unit lYb ordConnected_Ioc id
      (fun _ ht => ht) (fun _ _ _ _ h => h) lB physical.cO s hs z v w
    have hratio : physical.scale⁻¹ ^ 2 / Q = 1 := by rw [fXJ, div_self hQ.ne']
    rw [hratio, one_mul] at hr
    rw [hr]
    simp only [id_eq, azP, dif_pos hs]
    change oP (G.metric s) patch.coordinate z v w =
      E.abL s (hunit hs) (N.cO z)
        (mfderiv Ic (𝓡 3) N.cO z v) (mfderiv Ic (𝓡 3) N.cO z w)
    rw [d7, eU2]
    rfl
  obtain ⟨b9, hcenter⟩ := iv8 physical e lYc lZ
  have ae8 : ajR F (origin + 0 / (physical.scale⁻¹ ^ 2))
      (e.forward 0 (by constructor <;> norm_num) physical.center) epsilon Cc := by
    rw [← iwf]
    exact ajR.b9 b9 hcenter
  exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
    ajR F p.1 p.2 epsilon Cc) hpoint).mp ae8
theorem xyF
    {F : kW.{u}} {T q Q s epsilon eta Cc : ℝ}
    {J : Set ℝ} {V : Set (F.slice T).carrier}
    (recent : rJ F (F.slice T) T q J V)
    (hQ : 0 < Q) (hs : 0 < s) (hJ : Icc (0 : ℝ) s ⊆ J)
    (Up : TopologicalSpace.Opens (F.slice T).carrier) (dE4 : (Up : Set _) ⊆ V)
    (center : Up) (cnF : bY 3 Up (Icc (-(Q / q * s)) 0))
    (patch : cTq (cJW Up) eta⁻¹ center)
    (jh : 0 < eta) (iwe : eta ≤ epsilon) (dnS : epsilon < 1 / 2)
    (cJY : MapsTo (fun u : ℝ => s + u / (Q / q)) (Icc (-(Q / q * s)) 0) J)
    (lYd : ∀ u (hu : u ∈ Icc (-(Q / q * s)) 0),
      ∀ x : Up, ∀ v w : Qc (𝓡 3) x,
        (cnF.metric u).inner x v w = (Q / q) *
          recent.abL (s + u / (Q / q)) (cJY hu) x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x w))
    (hfinal : (cnF.connection 0).aF center = 1)
    (acg : aiP eta (Icc (-(Q / q * s)) 0)
      (fun u => oP (cnF.metric u) patch.coordinate))
    (aoM : 1 ≤ Q / q * s)
    (hscalar : (F.connection (T + s / q)).aF
      (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) = Q) :
    ajR F (T + s / q)
      (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) epsilon Cc := by
  let H := Q / q
  let dr := H * s
  let phi := fun u : ℝ => s + u / H
  have hq := recent.iO
  have hH : 0 < H := div_pos hQ hq
  have hmono : StrictMonoOn phi (Icc (-dr) 0) := by
    intro u _ v _ huv
    have h := (div_lt_div_iff_of_pos_right hH).mpr huv
    change s + u / H < s + v / H
    linarith only [h]
  have lB : ∀ u ∈ Icc (-dr) 0, (T + s / q) + u / Q = T + phi u / q := by
    intro u _
    dsimp only [phi, H]
    field_simp
    ring
  let raw := bm9 recent hQ ordConnected_Icc phi cJY hmono lB
  let restricted := raw.restrict Subset.rfl ordConnected_Icc dE4
  let E := jTQ Up center restricted
  have d7 (u : ℝ) (hu : u ∈ Icc (-dr) 0) (x : Up)
      (v w : Qc (𝓡 3) x) :
      E.abL u hu x v w = (cnF.metric u).inner x v w := by
    have hm := pHX restricted (jTR Up center)
      univ (Subset.refl _) (fun y _ => y.property) Up.isOpen u hu (mem_univ x) v w
    change E.abL u hu x v w = restricted.abL u hu x.val
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x v)
      (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x w) at hm
    rw [hm]
    have hr := eUY recent hQ ordConnected_Icc phi
      cJY hmono lB u hu x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x w)
    exact hr.trans (lYd u hu x v w).symm
  have hz : (0 : ℝ) ∈ Icc (-dr) 0 := ⟨by dsimp only [dr, H]; linarith only [aoM], le_rfl⟩
  have hpoint : (⟨(T + s / q) + 0 / Q, E.forward 0 hz center⟩ : Σ t, (F.slice t).carrier) =
      ⟨T + s / q, recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    have yI := bo7 recent hQ ordConnected_Icc phi
      cJY hmono lB 0 hz center.val
    have aap (r : ℝ) (hr : r ∈ J) (hrs : r = s) :
        HEq (recent.forward r hr center.val)
          (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) := by
      subst r
      rfl
    exact yI.trans (aap _ _ (by simp only [phi, zero_div, add_zero]))
  have iwh : (F.connection ((T + s / q) + 0 / Q)).aF
      (E.forward 0 hz center) = Q :=
    (congrArg (fun p : Σ t, (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hpoint).trans hscalar
  have ae8 := xyD E cnF center patch jh
    iwe dnS aoM d7 hfinal acg iwh (Cc := Cc)
  exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
    ajR F p.1 p.2 epsilon Cc) hpoint).mp ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem pGR
    (F : kW.{u}) {origin Q a : ℝ} (hQ : 0 < Q) (ha : a ≤ 0)
    (hJ : Icc (origin + a / Q) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (b : ℝ) (hb : b ∈ Icc a 0),
      ∃ e : rJ F (F.slice origin) origin Q (Icc b 0) U,
        (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) ∧
        (b = a ∨ ∃ hT : origin + b / Q ∈ F.lG,
          ∀ [Nonempty (F.slice (origin + b / Q)).carrier],
            ∃ i : Fin (F.event (origin + b / Q) hT).w6,
              (e.forward b ⟨le_rfl, hb.2⟩ '' U ∩
                ((F.event (origin + b / Q) hT).caps i).carrier).Nonempty) := by
  obtain ⟨c, hc, f, agZ, hstop⟩ := Proofs.je.jTV F
    (div_nonpos_of_nonpos_of_nonneg ha hQ.le) hJ U hU hne
  let b := Q * c
  have hb : b ∈ Icc a 0 := by
    constructor
    · have h := (div_le_iff₀ hQ).mp hc.1
      simpa only [b, mul_comm] using h
    · exact mul_nonpos_of_nonneg_of_nonpos hQ.le hc.2
  have hmem : MapsTo (fun s : ℝ => s / Q) (Icc b 0) (Icc c 0) := by
    intro s hs
    constructor
    · apply (le_div_iff₀ hQ).mpr
      simpa only [b, mul_comm] using hs.1
    · exact div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
  have hmono : StrictMonoOn (fun s : ℝ => s / Q) (Icc b 0) :=
    fun _ _ _ _ hst => (div_lt_div_iff_of_pos_right hQ).mpr hst
  have lB : ∀ s ∈ Icc b 0, origin + s / Q = origin + (s / Q) / 1 :=
    fun _ _ => by rw [div_one]
  let e := Proofs.je.bm9 f hQ ordConnected_Icc
    (fun s : ℝ => s / Q) hmem hmono lB
  refine ⟨b, hb, e, ?_, ?_⟩
  · intro hs x hx
    have h := Proofs.je.bo7 f hQ ordConnected_Icc
      (fun s : ℝ => s / Q) hmem hmono lB 0 hs x
    have hzero : ∀ r (hr : r ∈ Icc c 0), r = 0 → HEq (f.forward r hr x) x := by
      intro r hr hr0
      subst r
      exact agZ hr x hx
    exact h.trans (hzero _ _ (zero_div Q))
  · rcases hstop with hstart | hstop
    · left
      dsimp only [b]
      rw [hstart, mul_div_cancel₀ _ hQ.ne']
    · right
      have u7 : b / Q = c := mul_div_cancel_left₀ c hQ.ne'
      have xyr : origin + b / Q = origin + c / 1 := by
        rw [u7, div_one]
      have acR :
          (⟨origin + b / Q, e.forward b ⟨le_rfl, hb.2⟩⟩ :
            (t : ℝ) × ((F.slice origin).carrier → (F.slice t).carrier)) =
          ⟨origin + c / 1, f.forward c ⟨le_rfl, hc.2⟩⟩ := by
        apply Sigma.ext xyr
        apply Function.hfunext rfl
        intro x y hxy
        cases hxy
        have h := Proofs.je.bo7 f hQ ordConnected_Icc
          (fun s : ℝ => s / Q) hmem hmono lB b ⟨le_rfl, hb.2⟩ x
        have hpoint : ∀ r (hr : r ∈ Icc c 0), r = c →
            HEq (f.forward r hr x) (f.forward c ⟨le_rfl, hc.2⟩ x) := by
          intro r hr hrc
          subst r
          rfl
        exact h.trans (hpoint _ _ u7)
      let cnC (p : (t : ℝ) × ((F.slice origin).carrier → (F.slice t).carrier)) : Prop :=
        ∃ hT : p.1 ∈ F.lG, ∀ [Nonempty (F.slice p.1).carrier],
          ∃ i : Fin (F.event p.1 hT).w6,
            (p.2 '' U ∩ ((F.event p.1 hT).caps i).carrier).Nonempty
      exact (congrArg cnC acR).mpr hstop
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {a b : ℝ}
theorem xvi
    (hC : kD.{u}) (S : az4 F.slice F.metric a b)
    (ha : a ∈ F.vO) (t : Icc a b)
    (N : nJ (S.flow.metric t.val))
    (aeS : N.connection = S.flow.connection t.val)
    (hepsilon : N.epsilon = F.parameters.epsilon)
    (hconstant : N.aan ≤ F.parameters.C) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ x ∈ N.core,
      ajR F s.val (S.identify s x)
        F.parameters.epsilon F.parameters.C := by
  let : CompactSpace (F.slice a).carrier := isCompact_univ_iff.mp (F.aLV a ha)
  filter_upwards [xuW hC S.ordered S.flow t N aeS]
    with s hs
  obtain ⟨P, hPe, hPC, _, _, lXw, _, _⟩ := hs
  obtain ⟨H, hHe, hHC, xvj, bk8, _⟩ :=
    P.gFo (S.identify s) (rH.ebh F S s)
      (F.connection s.val)
  intro x hx
  apply ajR.cap H (hHe.trans (hPe.trans hepsilon))
    (hHC.le.trans (hPC.le.trans hconstant)) xvj
  rw [bk8, lXw]
  exact mem_image_of_mem _ hx
theorem xlW
    (hC : kD.{u}) (S : az4 F.slice F.metric a b)
    (ha : a ∈ F.vO) (t : Icc a b)
    (times : ℕ → Icc a b) (points : ℕ → (F.slice a).carrier)
    (x : (F.slice a).carrier)
    (avE : Tendsto (fun n => (times n).val) atTop (𝓝 t.val))
    (aAW : Tendsto points atTop (𝓝 x))
    (hbad : ∀ n, ¬ ajR F (times n).val
      (S.identify (times n) (points n)) F.parameters.epsilon F.parameters.C)
    (N : nJ (F.metric t.val))
    (hepsilon : N.epsilon = F.parameters.epsilon)
    (hconstant : N.aan ≤ F.parameters.C) :
    S.identify t x ∉ N.core := by
  intro hx
  obtain ⟨P, hPe, hPC, xvk, lXw, _⟩ :=
    N.gFo (S.identify t).symm
      (PoincareMT.je.gG7 (S.identify t)
        (rH.ebh F S t)) (S.flow.connection t.val)
  have hxP : x ∈ P.core := by
    rw [lXw]
    exact ⟨S.identify t x, hx, (S.identify t).symm_apply_apply x⟩
  have hopen : IsOpen P.core := by
    rw [P.ar6]
    exact isOpen_interior
  have htime : Tendsto times atTop (𝓝 t) := tendsto_subtype_rng.mpr avE
  have ae8 := htime.eventually (xvi hC S ha t P
    xvk (hPe.trans hepsilon) (hPC.le.trans hconstant))
  have lP := aAW.eventually (hopen.mem_nhds hxP)
  have adX : ∀ᶠ n in atTop, ajR F (times n).val
      (S.identify (times n) (points n)) F.parameters.epsilon F.parameters.C := by
    filter_upwards [ae8, lP] with n hn hpoint
    exact hn (points n) hpoint
  obtain ⟨n, hn⟩ := adX.exists
  exact hbad n hn
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem iuQ
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : d9 g) :
    N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
  rw [N.aye, inv_pow,
    ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
  norm_num [Real.rpow_neg_one]
theorem xvC
    {F : kW.{u}} {C : l5.{u}}
    {origin a b t : ℝ}
    (e : rJ F C origin 1 (Icc a b) univ)
    (G : bY 3 C.carrier (Icc (origin + a) (origin + b)))
    (d7 : ∀ (s : ℝ) (hs : s ∈ Icc a b) (x : C.carrier)
      (v w : Qc (𝓡 3) x),
      e.abL s hs x v w = (G.metric (origin + s / 1)).inner x v w)
    (N : d9 (G.metric t)) (aeS : N.connection = G.connection t)
    (avE : ∀ u ∈ Ioc (-1 : ℝ) 0,
      t + u / (N.scale⁻¹ ^ 2) ∈ Icc (origin + a) (origin + b))
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => N.scale⁻¹ ^ 2 *
        oP (G.metric (t + u / (N.scale⁻¹ ^ 2)))
          N.cO z v w)) :
    ∃ S : bfY F t N.epsilon, ∃ ht : t - origin ∈ Icc a b,
      HEq S.b9.center (e.forward (t - origin) ht N.center) := by
  let Q := N.scale⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr N.iO)
  let phi : ℝ → ℝ := fun u => t - origin + u / Q
  have hmem : MapsTo phi (Ioc (-1 : ℝ) 0) (Icc a b) := by
    intro u hu
    have ht := avE u hu
    change t + u / Q ∈ Icc (origin + a) (origin + b) at ht
    dsimp only [phi]
    constructor <;> linarith only [ht.1, ht.2]
  have hmono : StrictMonoOn phi (Ioc (-1 : ℝ) 0) := by
    intro s _hs r _hr hsr
    have hdiv := div_lt_div_of_pos_right hsr hQ
    dsimp only [phi]
    linarith only [hdiv]
  have lB : ∀ u ∈ Ioc (-1 : ℝ) 0, t + u / Q = origin + phi u / 1 := by
    intro u _hu
    simp only [phi, div_one]
    ring
  let shifted := bm9 e hQ ordConnected_Ioc phi hmem hmono lB
  let d := shifted.restrict (Subset.refl _) ordConnected_Ioc (subset_univ N.carrier)
  have yA (u : ℝ) (hu : u ∈ Ioc (-1 : ℝ) 0) (x : C.carrier)
      (v w : Qc (𝓡 3) x) :
      shifted.abL u hu x v w = Q * (G.metric (t + u / Q)).inner x v w := by
    rw [eUY, div_one, d7, ← lB u hu]
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have b88 (x : C.carrier) (v w : Qc (𝓡 3) x) :
      (G.metric t).inner x v w = (F.metric (t + 0 / Q)).inner (shifted.forward 0 hzero x)
        (mfderiv (𝓡 3) (𝓡 3) (shifted.forward 0 hzero) x v)
        (mfderiv (𝓡 3) (𝓡 3) (shifted.forward 0 hzero) x w) := by
    have hm := yA 0 hzero x v w
    change Q * (F.metric (t + 0 / Q)).inner (shifted.forward 0 hzero x)
      (mfderiv (𝓡 3) (𝓡 3) (shifted.forward 0 hzero) x v)
      (mfderiv (𝓡 3) (𝓡 3) (shifted.forward 0 hzero) x w) =
        Q * (G.metric (t + 0 / Q)).inner x v w at hm
    have hcancel := (mul_left_cancel₀ hQ.ne') hm
    have ht0 : (G.metric (t + 0 / Q)).inner x v w = (G.metric t).inner x v w := by simp
    exact (hcancel.trans ht0).symm
  have hscalar : (F.connection (t + 0 / (N.scale⁻¹ ^ 2))).aF
      (d.forward 0 hzero N.center) = N.connection.aF N.center := by
    rw [aeS]
    exact ((G.connection t).av9
      (F.connection (t + 0 / Q)) isOpen_univ (shifted.aa6 0 hzero)
      (fun x _hx v w => b88 x v w) (mem_univ N.center)).symm
  have mK : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP d N.cO) := by
    apply acg.congr_cylinder
    intro u hu z _hz v w
    simp only [azP, dif_pos hu]
    exact (yA u hu (N.cO z)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z v)
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z w)).symm
  obtain ⟨S, hcenter⟩ := iv8 N d hscalar mK
  have aW0 : phi 0 = t - origin := by simp only [phi, zero_div, add_zero]
  have ht : t - origin ∈ Icc a b := aW0 ▸ hmem hzero
  have he := bo7 e hQ ordConnected_Ioc phi
    hmem hmono lB 0 hzero N.center
  have hold : HEq (e.forward (phi 0) (hmem hzero) N.center)
      (e.forward (t - origin) ht N.center) := by
    have u7 : ∀ s (hs : s ∈ Icc a b), s = t - origin →
        HEq (e.forward s hs N.center) (e.forward (t - origin) ht N.center) := by
      intro s hs hst
      subst s
      rfl
    exact u7 _ _ aW0
  have hout : ∃ S : bfY F (t + 0 / Q) N.epsilon,
      ∃ ht : t - origin ∈ Icc a b,
        HEq S.b9.center (e.forward (t - origin) ht N.center) :=
    ⟨S, ht, (heq_of_eq hcenter).trans (he.trans hold)⟩
  have aeF : ∀ t' : ℝ, t' = t →
      (∃ S : bfY F t' N.epsilon, ∃ ht : t - origin ∈ Icc a b,
        HEq S.b9.center (e.forward (t - origin) ht N.center)) →
      ∃ S : bfY F t N.epsilon, ∃ ht : t - origin ∈ Icc a b,
        HEq S.b9.center (e.forward (t - origin) ht N.center) := by
    intro t' ht' h
    subst t'
    exact h
  exact aeF _ (by simp only [zero_div, add_zero]) hout
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {T epsilon : ℝ}
  (N : bfY F T epsilon)
private theorem lXQ :
    MapsTo (fun s : ℝ => (N.b9.scale⁻¹ ^ 2) * s)
      (Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) (Ioc (-1 : ℝ) 0) := by
  intro s hs
  have hQ := N.cylinder.iO
  constructor
  · have h := mul_lt_mul_of_pos_left hs.1 hQ
    simpa only [mul_neg, mul_inv_cancel₀ hQ.ne'] using h
  · exact mul_nonpos_of_nonneg_of_nonpos hQ.le hs.2
private theorem lXR :
    StrictMonoOn (fun s : ℝ => (N.b9.scale⁻¹ ^ 2) * s)
      (Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) :=
  fun _ _ _ _ hst => mul_lt_mul_of_pos_left hst N.cylinder.iO
private theorem lXS (s : ℝ)
    (_hs : s ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) :
    T + s / 1 = T + ((N.b9.scale⁻¹ ^ 2) * s) / (N.b9.scale⁻¹ ^ 2) := by
  simp only [div_one, mul_div_cancel_left₀ s N.cylinder.iO.ne']
noncomputable def lXM :
    rJ F (F.slice T) T 1
      (Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0) N.b9.carrier :=
  bm9 N.cylinder (by norm_num : (0 : ℝ) < 1) ordConnected_Ioc
    (fun s : ℝ => (N.b9.scale⁻¹ ^ 2) * s)
    (lXQ N) (lXR N) (lXS N)
theorem gHH {s : ℝ} (hs : s ∈ Ioc (-1 : ℝ) 0) :
    s / (N.b9.scale⁻¹ ^ 2) ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0 := by
  constructor
  · simpa only [neg_div, one_div] using
      (div_lt_div_iff_of_pos_right N.cylinder.iO).mpr hs.1
  · exact div_nonpos_of_nonpos_of_nonneg hs.2 N.cylinder.iO.le
theorem xww (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0)
    (hs' : s / (N.b9.scale⁻¹ ^ 2) ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0)
    (x : (F.slice T).carrier) :
    HEq ((lXM N).forward (s / (N.b9.scale⁻¹ ^ 2)) hs' x)
      (N.cylinder.forward s hs x) := by
  have hf := bo7 N.cylinder
    (by norm_num : (0 : ℝ) < 1) ordConnected_Ioc
    (fun t : ℝ => (N.b9.scale⁻¹ ^ 2) * t)
    (lXQ N) (lXR N) (lXS N)
    (s / (N.b9.scale⁻¹ ^ 2)) hs' x
  have heq : ∀ t (ht : t ∈ Ioc (-1 : ℝ) 0), t = s →
      HEq (N.cylinder.forward t ht x) (N.cylinder.forward s hs x) := by
    intro t ht hts
    subst t
    rfl
  exact hf.trans (heq _ _ (mul_div_cancel₀ s N.cylinder.iO.ne'))
theorem xwx
    (hs : (0 : ℝ) ∈ Ioc (-(N.b9.scale⁻¹ ^ 2)⁻¹) 0)
    (x : (F.slice T).carrier) (hx : x ∈ N.b9.carrier) :
    HEq ((lXM N).forward 0 hs x) x := by
  have hf := bo7 N.cylinder
    (by norm_num : (0 : ℝ) < 1) ordConnected_Ioc
    (fun t : ℝ => (N.b9.scale⁻¹ ^ 2) * t)
    (lXQ N) (lXR N) (lXS N) 0 hs x
  have heq : ∀ t (ht : t ∈ Ioc (-1 : ℝ) 0), t = 0 →
      HEq (N.cylinder.forward t ht x) x := by
    intro t ht ht0
    subst t
    exact N.dpx ht x hx
  exact hf.trans (heq _ _ (mul_zero _))
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem gHG
    {C : l5.{u}} {g : RiemannianMetric 3 C.carrier}
    (N : d9 g) (U : TopologicalSpace.Opens C.carrier)
    (hU : (U : Set C.carrier) = N.carrier)
    (gU : RiemannianMetric 3 (cJW U).carrier) (D : aO gU)
    (d7 : ∀ x : U, ∀ v w : Qc (𝓡 3) x,
      gU.inner x v w = g.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w)) :
    ∃ N0 : d9 gU, N0.epsilon = N.epsilon ∧ N0.scale = N.scale ∧
      N0.connection = D ∧ N0.center.val = N.center ∧ N0.carrier = univ ∧
      ∀ z : e8, z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        (N0.cO z).val = N.cO z := by
  have hcenter : N.center ∈ (U : Set C.carrier) := by
    rw [hU]
    exact N.abQ N.aay
  let q : U := ⟨N.center, hcenter⟩
  let inclusion := jTR U q
  have htarget : inclusion.target = (U : Set C.carrier) :=
    U.openPartialHomeomorphSubtypeCoe_target ⟨q⟩
  have hm : ∀ x ∈ inclusion.source, ∀ v w : Qc (𝓡 3) x,
      gU.inner x v w = g.inner (inclusion x)
        (mfderiv (𝓡 3) (𝓡 3) inclusion x v)
        (mfderiv (𝓡 3) (𝓡 3) inclusion x w) := fun x _hx v w => d7 x v w
  have hsource : N.carrier ⊆ inclusion.symm.source := by
    change N.carrier ⊆ inclusion.target
    rw [htarget, hU]
  obtain ⟨N0, hepsilon, jg, c1c, aeS, o7, _hsphere,
    apV, _hregions⟩ := xwQ N inclusion.symm
      hsource (pIb inclusion hm) D
  refine ⟨N0, hepsilon, jg, aeS, ?_, ?_, ?_⟩
  · rw [c1c]
    exact inclusion.right_inv (htarget.symm ▸ hcenter)
  · rw [o7]
    apply Subset.antisymm (subset_univ _)
    intro y _hy
    refine ⟨y.val, ?_, ?_⟩
    · rw [← hU]
      exact y.property
    · exact inclusion.left_inv (mem_univ y)
  · intro z hz
    rw [apV]
    apply inclusion.right_inv
    rw [htarget, hU]
    exact N.cCb.map_source ⟨mem_univ _, hz⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {a b : ℝ}
theorem xt3 (S : az4 F.slice F.metric a b)
    (t : Icc a b)
    (N : amn (S.flow.metric t.val) F.parameters.epsilon) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ x ∈ N.carrier,
      ajR F s.val (S.identify s x)
        F.parameters.epsilon F.parameters.C := by
  filter_upwards [xt4 S.flow t N] with s hs
  obtain ⟨P, ign, _⟩ := hs
  let H := PoincareMT.je.lVx (S.identify s).symm
    (PoincareMT.je.gG7 (S.identify s)
      (rH.ebh F S s)) P
  intro x hx
  apply ajR.round H
  change S.identify s x ∈ S.identify s '' P.carrier
  refine ⟨x, ?_, rfl⟩
  rwa [ign]
theorem xlY (S : az4 F.slice F.metric a b)
    (t : Icc a b) (times : ℕ → Icc a b) (points : ℕ → (F.slice a).carrier)
    (x : (F.slice a).carrier)
    (avE : Tendsto (fun n ↦ (times n).val) atTop (𝓝 t.val))
    (aAW : Tendsto points atTop (𝓝 x))
    (hbad : ∀ n, ¬ ajR F (times n).val
      (S.identify (times n) (points n)) F.parameters.epsilon F.parameters.C)
    (N : amn (F.metric t.val) F.parameters.epsilon) :
    S.identify t x ∉ N.carrier := by
  intro hx
  let : LocallyConnectedSpace (F.slice a).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (F.slice a).carrier
  let P := PoincareMT.je.lVx (S.identify t)
    (rH.ebh F S t) N
  have hxP : x ∈ P.carrier :=
    ⟨S.identify t x, hx, (S.identify t).symm_apply_apply x⟩
  have hopen : IsOpen P.carrier := by
    rw [P.arX]
    exact isOpen_connectedComponent
  have htime : Tendsto times atTop (𝓝 t) := tendsto_subtype_rng.mpr avE
  have ae8 := htime.eventually (xt3 S t P)
  have lP := aAW.eventually (hopen.mem_nhds hxP)
  have adX : ∀ᶠ n in atTop, ajR F (times n).val
      (S.identify (times n) (points n)) F.parameters.epsilon F.parameters.C := by
    filter_upwards [ae8, lP] with n hn hpoint
    exact hn (points n) hpoint
  obtain ⟨n, hn⟩ := adX.exists
  exact hbad n hn
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.je
open aaI aaI.Bootstrap
local notation "E" => cZ
local notation "J4" => Jet E (aaT 3) 4
noncomputable local instance afd6 :
    Qk (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afd7 : NormedSpace ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
theorem xuu {g0 : k5}
    (S : anL g0) {theta : ℝ} (lX : theta < S.base.lifetime)
    {K : Set E} (hK : Qf K) (m : ℕ) {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc 0 theta, ∀ v ∈ Icc 0 theta,
      |s - v| < delta → ∀ x ∈ K, ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (S.metric s).jd x -
          iteratedFDeriv ℝ j (S.metric v).jd x‖ < nu := by
  classical
  have hsub : Icc (0 : ℝ) theta ×ˢ K ⊆ Ico 0 S.base.lifetime ×ˢ (univ : Set E) :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt lX⟩, mem_univ _⟩
  have hc (j : Fin (m + 1)) : Ql
      (fun p : ℝ × E => iteratedFDeriv ℝ j.val (S.metric p.1).jd p.2)
      (Icc 0 theta ×ˢ K) := (rH.jOt S.base j).mono hsub
  choose d hd hmod using fun j : Fin (m + 1) =>
    (hc j).iqB isCompact_Icc hK hnu
  let delta := Finset.univ.inf' Finset.univ_nonempty d
  have hdelta : 0 < delta := (Finset.lt_inf'_iff _).mpr (fun j _ => hd j)
  refine ⟨delta, hdelta, ?_⟩
  intro s hs v hv iJ x hx j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have cQ : |s - v| < d i := iJ.trans_le (Finset.inf'_le d (Finset.mem_univ i))
  simpa only [dist_eq_norm] using hmod i s hs v hv cQ x hx
theorem xuv {g0 : k5}
    (S : anL g0) {theta : ℝ} (lX : theta < S.base.lifetime)
    {K : Set E} (hK : Qf K) {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc 0 theta, ∀ v ∈ Icc 0 theta,
      |s - v| < delta → ∀ x ∈ K,
        ‖((S.connection s).aF x,
            aje (S.metric s) (S.connection s) x,
            (S.connection s).laplacian (S.connection s).aF x +
              2 * (S.connection s).z6 x) -
          ((S.connection v).aF x,
            aje (S.metric v) (S.connection v) x,
            (S.connection v).laplacian (S.connection v).aF x +
              2 * (S.connection v).z6 x)‖ < nu := by
  let jet : ℝ × E → J4 :=
    ah6 4 (fun p : ℝ × E => (S.metric p.1).jd p.2)
  have hsub : Icc (0 : ℝ) theta ×ˢ K ⊆ Ico 0 S.base.lifetime ×ˢ (univ : Set E) :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt lX⟩, mem_univ _⟩
  have nQ : Ql jet (Icc 0 theta ×ˢ K) := by
    apply continuousOn_pi.mpr
    intro j
    exact (rH.jOt S.base j).mono hsub
  have hcont : Ql (fun p => nD.cbV 3 (jet p))
      (Icc 0 theta ×ˢ K) :=
    (nD.lMS 3).comp nQ
      (fun p _ => nD.fU3 (S.metric p.1) 2 p.2)
  have yA (s : ℝ) (x : E) : nD.cbV 3 (jet (s, x)) =
      ((S.connection s).aF x,
        aje (S.metric s) (S.connection s) x,
        (S.connection s).laplacian (S.connection s).aF x +
          2 * (S.connection s).z6 x) := by
    change nD.cbV 3 (ah6 4
      (fun p : ℝ × E => (S.metric s).jd p.2) (0, x)) = _
    simpa only [dEm]
      using nD.ire (S.connection s) x
  obtain ⟨delta, hdelta, hmod⟩ := hcont.iqB isCompact_Icc hK hnu
  refine ⟨delta, hdelta, ?_⟩
  intro s hs v hv iJ x hx
  have h := hmod s hs v hv iJ x hx
  simpa only [dist_eq_norm, yA] using h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xuG {g0 : k5}
    (standard : agj g0) {theta : ℝ}
    (aWv : 0 < theta) (lX : theta < 1) :
    Ql (fun p : ℝ × cZ =>
      ((standard.flow.metric p.1).edist 0 p.2).toReal *
        Real.sqrt ((standard.flow.connection p.1).aF p.2))
      (Icc 0 theta ×ˢ univ) := by
  have htime : theta < standard.flow.base.lifetime := by
    rwa [standard.aNY]
  have hdist := lN.Uniqueness.pBh
    standard.flow.base aWv htime (0 : cZ)
  have hscalar : Ql (fun p : ℝ × cZ =>
      (standard.flow.connection p.1).aF p.2) (Icc 0 theta ×ˢ univ) :=
    standard.flow.base.flow.bAa.continuousOn.mono
      (fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt htime⟩, mem_univ _⟩)
  exact hdist.mul (Real.continuous_sqrt.comp_continuousOn hscalar)
theorem xuH {g0 : k5}
    (P : bTO.{u} g0) {theta L : ℝ}
    (aWv : 0 < theta) (lX : theta < 1) (hL : 0 ≤ L) :
    ∃ R : ℝ, 0 ≤ R ∧
      Qf {p : ℝ × cZ | p.1 ∈ Icc 0 theta ∧
        ((P.agW.flow.metric p.1).edist 0 p.2).toReal *
          Real.sqrt ((P.agW.flow.connection p.1).aF p.2) ≤ L} ∧
      {p : ℝ × cZ | p.1 ∈ Icc 0 theta ∧
        ((P.agW.flow.metric p.1).edist 0 p.2).toReal *
          Real.sqrt ((P.agW.flow.connection p.1).aF p.2) ≤ L} ⊆
        Icc 0 theta ×ˢ {x | g0.metric.edist 0 x ≤ ENNReal.ofReal R} := by
  obtain ⟨c, hc, apU⟩ := (Classical.choice P.eba).clO
  obtain ⟨Lambda, aA9, d7⟩ :=
    pHb P.agW aWv.le lX
  let R := Lambda * (L / Real.sqrt c)
  have yT : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hR : 0 ≤ R := mul_nonneg aA9.le (div_nonneg hL yT.le)
  let K : Set (ℝ × cZ) := {p | p.1 ∈ Icc 0 theta ∧
    ((P.agW.flow.metric p.1).edist 0 p.2).toReal *
      Real.sqrt ((P.agW.flow.connection p.1).aF p.2) ≤ L}
  have hclosed : IsClosed K := by
    have h := (isClosed_Icc.prod isClosed_univ).isClosed_le
      (xuG P.agW aWv lX)
      (continuousOn_const (c := L))
    simpa only [K, mem_prod, mem_univ, and_true] using h
  have hsub : K ⊆ Icc 0 theta ×ˢ {x | g0.metric.edist 0 x ≤ ENNReal.ofReal R} := by
    intro p hp
    have htime : p.1 ∈ Ico 0 P.agW.flow.base.lifetime := by
      rw [P.agW.aNY]
      exact ⟨hp.1.1, hp.1.2.trans_lt lX⟩
    have hden : 0 < 1 - p.1 := by linarith [hp.1.2]
    have hfloor : c ≤ (P.agW.flow.connection p.1).aF p.2 := by
      apply le_trans _ (apU p.1 htime p.2)
      apply (le_div_iff₀ hden).mpr
      nlinarith [hc, hp.1.1]
    have hroot := Real.sqrt_le_sqrt hfloor
    have hdist : ((P.agW.flow.metric p.1).edist 0 p.2).toReal ≤
        L / Real.sqrt c := by
      apply (le_div_iff₀ yT).mpr
      exact (mul_le_mul_of_nonneg_left hroot ENNReal.toReal_nonneg).trans hp.2
    have be0 : (P.agW.flow.metric p.1).edist 0 p.2 ≤
        ENNReal.ofReal (L / Real.sqrt c) := by
      rw [← ENNReal.ofReal_toReal ((P.agW.flow.metric p.1).edist_ne_top 0 p.2)]
      exact ENNReal.ofReal_le_ofReal hdist
    refine ⟨hp.1, ?_⟩
    calc
      g0.metric.edist 0 p.2 ≤ ENNReal.ofReal Lambda *
          (P.agW.flow.metric p.1).edist 0 p.2 := d7 p.1 hp.1 0 p.2
      _ ≤ ENNReal.ofReal Lambda * ENNReal.ofReal (L / Real.sqrt c) :=
        mul_le_mul' le_rfl be0
      _ = ENNReal.ofReal R := (ENNReal.ofReal_mul aA9.le).symm
  exact ⟨R, hR, (isCompact_Icc.prod (M36.byJ g0 hR)).of_isClosed_subset
    hclosed hsub, hsub⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
private theorem bcI
    {F : kW.{u}} {origin : ℝ}
    {U : Set (F.slice origin).carrier} {I : Set ℝ}
    (e : rJ F (F.slice origin) origin 1 I U) (hzero : 0 ∈ I)
    (he : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    {y : (F.slice origin).carrier} (hy : y ∈ U) :
    (F.connection (origin + 0 / 1)).aF (e.forward 0 hzero y) =
      (F.connection origin).aF y := by
  have hp : (⟨origin + 0 / 1, e.forward 0 hzero y⟩ :
      (t : ℝ) × (F.slice t).carrier) = ⟨origin, y⟩ := by
    apply Sigma.ext (by simp)
    exact he y hy
  have hvalue := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
    (F.connection p.1).aF p.2) hp
  exact hvalue
private theorem xmj
    {F : kW.{u}} {origin : ℝ}
    {U : Set (F.slice origin).carrier} {I : Set ℝ}
    (e : rJ F (F.slice origin) origin 1 I U) (hzero : 0 ∈ I)
    (he : ∀ y ∈ U, HEq (e.forward 0 hzero y) y) :
    aog (F.metric (origin + 0 / 1)) (e.forward 0 hzero '' U) =
      aog (F.metric origin) U := by
  have bDo :
      (⟨origin + 0 / 1, fun y : U => e.forward 0 hzero y.val⟩ :
        (t : ℝ) × (U → (F.slice t).carrier)) =
          ⟨origin, (Subtype.val : U → (F.slice origin).carrier)⟩ := by
    apply Sigma.ext (by simp)
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact he y.val y.property
  have hdiam := congrArg (fun p : (t : ℝ) × (U → (F.slice t).carrier) =>
    aog (F.metric p.1) (range p.2)) bDo
  simpa only [← image_eq_range, Subtype.range_val_subtype, ofPred_mem_eq] using hdiam
theorem xmk
    (P : alX.{u}) (PA : ecb.{u})
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∃ delta : k5 → agd → ℝ,
        (∀ g₀ K, 0 < delta g₀ K) ∧
        ∀ (F : kW.{u}) (origin Q : ℝ) (x : (F.slice origin).carrier),
          (F.connection origin).aF x = Q → 6 ≤ Q → Real.exp 4 ≤ Q →
          Icc (origin - d / Q) origin ⊆ F.vO →
          (∀ t ∈ Icc (origin - d / Q) origin, aUJ (F.connection t) t) →
          (∀ t ∈ Ico (origin - d / Q) origin, ∀ y : (F.slice t).carrier,
            Q ≤ (F.connection t).aF y →
              ajR F t y F.parameters.epsilon C) →
          (∀ T ∈ Icc (origin - d / Q) origin, T ∈ F.lG →
            F.parameters.delta T ≤ delta F.n5 F.aj5) →
          ∀ N : aBD (F.metric origin) (F.connection origin) (2 * C),
            x ∈ N.carrier →
          ∀ U : TopologicalSpace.Opens (F.slice origin).carrier,
            (U : Set (F.slice origin).carrier) = N.carrier →
            ∃ e : rJ F (F.slice origin) origin 1 (Icc (-d / Q) 0) U,
              (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) ∧
              ∀ s : ℝ, ∀ hs : s ∈ Ioc (-d / Q) 0, ∀ y : U,
                (F.connection (origin + s / 1)).aF
                  (e.forward s ⟨hs.1.le, hs.2⟩ y.val) < 4 * (C + 1) * Q := by
  classical
  obtain ⟨d, hd, hd1, lVF, hscalar⟩ :=
    xmm P PA.tocnA C hC
  let L := 4 * (C + 1)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have alq : 0 < L := zero_lt_one.trans_le hL
  let Db := 4 * C * Real.sqrt L
  have hDb : 0 < Db := by dsimp only [Db]; positivity
  choose delta hdelta hcap using fun g₀ K =>
    xmn.{u} g₀ K Db hDb
  refine ⟨d, hd, hd1, delta, hdelta, ?_⟩
  intro F origin Q x hxQ hQ6 dES htime ab5 ae8 aix N hx U hU
  have hQ : 0 < Q := by linarith
  have ha : -d / Q < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hd) hQ
  have hxU : x ∈ U := by change x ∈ (U : Set _); rw [hU]; exact hx
  have hcompact : Qf (U : Set (F.slice origin).carrier) := hU.symm ▸ N.compact
  have hconnected : IsConnected (U : Set (F.slice origin).carrier) := by
    rw [hU, N.arX]
    exact isConnected_connectedComponent
  have bvo : origin ∈ F.vO := htime ⟨by linarith [div_pos hd hQ], le_rfl⟩
  obtain ⟨initial, z5⟩ := iuR F origin bvo U
  have afW : ∀ c (hc : c ∈ Ioc (-d / Q) 0)
      (e : rJ F (F.slice origin) origin 1 (Icc c 0) U),
      (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
      ∀ (hT : origin + c / 1 ∈ F.lG)
        [Nonempty (F.slice (origin + c / 1)).carrier],
        e.forward c ⟨le_rfl, hc.2⟩ '' (U : Set _) ⊆
          interior (F.event (origin + c / 1) hT).at5 := by
    intro c hc e he hT _
    have jSR : -(d / Q) < c := by simpa only [neg_div] using hc.1
    let H := L * Q
    have hH : 0 < H := mul_pos alq hQ
    have lB : origin + c / 1 ∈ Icc (origin - d / Q) origin := by
      simp only [div_one]
      constructor <;> linarith [jSR, hc.2]
    have himage := dUF e U.isOpen hcompact hconnected
      c ⟨le_rfl, hc.2⟩ hxU
    have hbounds :
        (∀ y ∈ U, (F.connection (origin + c / 1)).aF
          (e.forward c ⟨le_rfl, hc.2⟩ y) ≤ H) ∧
        aog (F.metric (origin + c / 1))
          (e.forward c ⟨le_rfl, hc.2⟩ '' (U : Set _)) <
            ENNReal.ofReal (4 * C / Real.sqrt Q) := by
      rcases lt_or_eq_of_le hc.2 with hc0 | rfl
      · have ca2 := hscalar F origin Q x hxQ hQ6 dES N hx U hU c hc.1.le hc0
          e he ab5 ae8
        have acn : ∀ s : ℝ, ∀ hs : s ∈ Ioc c 0, ∀ y ∈ U,
            (F.connection (origin + s / 1)).iQ
              (e.forward s ⟨hs.1.le, hs.2⟩ y) ≤ 13 * H := by
          intro s hs y hy
          have ko : origin + s / 1 ∈ Icc (origin - d / Q) origin := by
            simp only [div_one]
            constructor <;> linarith [jSR, hs.1, hs.2]
          exact lVG P (ab5 _ ko) dES hL
            (mem_univ _) (ca2 s hs ⟨y, hy⟩).le
        have tO : 6 * (13 * H) * (-c) ≤ 1 / 2 := by
          have hcQ : Q * (-c) ≤ d := by
            have h := (div_le_iff₀ hQ).1 hc.1.le
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left hcQ (by positivity : 0 ≤ 78 * L)
          dsimp only [H]
          change 156 * L * d ≤ 1 at lVF
          nlinarith
        have baf := xl4 P PA hc0
          (by positivity : 0 ≤ 13 * H) U ⟨x, hxU⟩ e he tO acn
        refine ⟨?_, xl2 N hx hxQ U hU e c
          ⟨le_rfl, hc.2⟩ (baf c ⟨le_rfl, hc.2⟩)⟩
        intro y hy
        exact xmg P e hc0 hy
          (fun s hs => (ca2 s hs ⟨y, hy⟩).le)
      · have xmo := xmj e ⟨le_rfl, le_rfl⟩ (he _)
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [bcI e ⟨le_rfl, le_rfl⟩ (he _) hy]
          have hyN : y ∈ N.carrier := by rw [← hU]; exact hy
          have j4 := pEp N hx hxQ hyN
          dsimp only [H, L]
          nlinarith
        · rw [xmo]
          have hdiam := lVC N hx
          rw [← hU, hxQ] at hdiam
          have aao : (2 * C) * Q ^ (-1 / 2 : ℝ) = 2 * C / Real.sqrt Q := by
            rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hQ.le,
              ← Real.sqrt_eq_rpow, div_eq_mul_inv]
          rw [aao] at hdiam
          apply hdiam.trans_le
          apply ENNReal.ofReal_le_ofReal
          apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg Q)
          linarith
    have j4 : ∀ z ∈ connectedComponent (e.forward c ⟨le_rfl, hc.2⟩ x),
        (F.connection (origin + c / 1)).aF z ≤ H := by
      rw [← himage]
      rintro z ⟨y, hy, rfl⟩
      exact hbounds.1 y hy
    have aao : Db / Real.sqrt H = 4 * C / Real.sqrt Q := by
      dsimp only [Db, H]
      rw [Real.sqrt_mul alq.le]
      field_simp [ne_of_gt (Real.sqrt_pos.mpr alq), ne_of_gt (Real.sqrt_pos.mpr hQ)]
    have hdiam : aog (F.metric (origin + c / 1))
        (connectedComponent (e.forward c ⟨le_rfl, hc.2⟩ x)) <
          ENNReal.ofReal (Db / Real.sqrt H) := by
      rw [← himage, aao]
      exact hbounds.2
    have hfree := hcap F.n5 F.aj5 F.parameters F.slice F.metric
      (origin + c / 1) (F.event _ hT) (F.connection _) (aix _ lB hT)
      H hH (e.forward c ⟨le_rfl, hc.2⟩ x) j4 hdiam
    rw [himage]
    exact pEy (F.event _ hT) hfree
  obtain ⟨e, he⟩ := pEz ha.le
    (by simpa only [div_neg, neg_div, sub_eq_add_neg] using htime)
    (U : Set _) U.isOpen ⟨x, hxU⟩ initial z5 afW
  exact ⟨e, he, hscalar F origin Q x hxQ hQ6 dES N hx U hU (-d / Q) le_rfl ha
    e he ab5 ae8⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.je
theorem xlr
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
    (l7 : t ∉ F.lG) {epsilon C : ℝ}
    (x : (H.generalized.slice t).carrier)
    (ae8 : ajR F t (H.history.forward t ht x) epsilon C) :
    Nonempty (aRg (F := H.generalized) t x epsilon C) := by
  cases ae8 with
  | b9 N hcenter => exact xls H ht x N hcenter
  | cap N he hC _ hx => exact xlu H ht l7 x N he hC hx
  | component N hx => exact xlv H ht l7 x N hx
  | round N hx => exact xlw H ht l7 x N hx
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
open nD aaI aaI.Bootstrap
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "J4" => Jet E (aaT 3) 4
noncomputable local instance afjH :
    Qk (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjI :
    NormedSpace ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem pOw
    {M : Type u} [Qb M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qg (𝓡 3) (𝓡 3) E M ∞)
    {x : E} (hx : x ∈ f.source) :
    cbV 3 (ah6 4
      (fun z : ℝ × E => g.c7 f z.2) (0, x)) =
        (D.aF (f x), aje g D (f x),
          D.laplacian D.aF (f x) + 2 * D.z6 (f x)) := by
  have hinj (y : E) (hy : y ∈ f.source) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) := by
    have hlocal := f.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy
    exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  simpa only [one_smul, Real.one_rpow, one_pow, div_one] using
    pJC g D f.open_source f.contMDiffOn_toFun hinj
      (by norm_num : (0 : ℝ) < 1) hx
theorem xP5
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T2Space X]
    {g : ∀ k, RiemannianMetric 3 (M k)} (D : ∀ k, aO (g k))
    {h : RiemannianMetric 3 X} (D0 : aO h)
    (f : ∀ k, Qg (𝓡 3) (𝓡 3) E (M k) ∞)
    (f0 : Qg (𝓡 3) (𝓡 3) E X ∞)
    {K : Set E} (hK : Qf K) (hK0 : K ⊆ f0.source)
    (hsource : ∀ᶠ k in atTop, K ⊆ (f k).source)
    (nQ : ∀ j ≤ 4, Qh
      (fun k => iteratedFDeriv ℝ j ((g k).c7 (f k)))
      (iteratedFDeriv ℝ j (h.c7 f0)) atTop K)
    {eta : ℝ} (jh : 0 < eta) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      ‖((D k).aF (f k x), aje (g k) (D k) (f k x),
          (D k).laplacian (D k).aF (f k x) + 2 * (D k).z6 (f k x)) -
        (D0.aF (f0 x), aje h D0 (f0 x),
          D0.laplacian D0.aF (f0 x) + 2 * D0.z6 (f0 x))‖ ≤ eta := by
  let B0 := h.c7 f0
  have hB0 : ContDiffOn ℝ ∞ B0 f0.source := by
    intro x hx
    exact (h.aii
      (f0.contMDiffOn_toFun.contMDiffAt (f0.open_source.mem_nhds hx))).contDiffWithinAt
  let J0 : E → J4 := fun x => ah6 4 (fun z : ℝ × E => B0 z.2) (0, x)
  have hJ0 : Ql J0 K := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hB0.contDiffAt (f0.open_source.mem_nhds (hK0 hx))).continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)
  have hcompact : Qf (J0 '' K) := hK.image_of_continuousOn hJ0
  have hinv : J0 '' K ⊆ bTS 3 2 := by
    rintro _ ⟨x, hx, rfl⟩
    change ((aEy 3 (aR2 2 2
      (ah6 4 (fun z : ℝ × E => B0 z.2) (0, x)))).1).IsInvertible
    rw [dAb, aRi]
    have hlocal := f0.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (hK0 hx)
    exact h.aVi
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨delta, hdelta, hbound⟩ := pLc
    hcompact hinv jh
  have htail : ∀ᶠ k in atTop, ∀ j : Fin 5, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (j : ℕ) ((g k).c7 (f k)) x -
        iteratedFDeriv ℝ (j : ℕ) B0 x‖ ≤ delta := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (nQ j (by omega))) delta hdelta]
      with k hk x hx
    have hh := hk x hx
    rw [dist_comm, dist_eq_norm] at hh
    exact hh.le
  filter_upwards [hsource, htail] with k hs hk x hx
  have iJ : ‖ah6 4
      (fun z : ℝ × E => (g k).c7 (f k) z.2) (0, x) - J0 x‖ ≤ delta := by
    apply (pi_norm_le_iff_of_nonneg hdelta.le).mpr
    intro j
    exact hk j x hx
  have yA := (hbound (J0 x) (mem_image_of_mem J0 hx)
    (ah6 4 (fun z : ℝ × E => (g k).c7 (f k) z.2) (0, x)) iJ).2
  dsimp only [J0, B0] at yA
  rwa [pOw (D k) (f k) (hs hx),
    pOw D0 f0 (hK0 hx)] at yA
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
open M04 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xQX
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T2Space X]
    {g : ∀ k, RiemannianMetric 3 (M k)} (D : ∀ k, aO (g k))
    {g0 : RiemannianMetric 3 X} (D0 : aO g0)
    (f : ∀ k, Qg (𝓡 3) (𝓡 3) E (M k) ∞)
    (f0 : Qg (𝓡 3) (𝓡 3) E X ∞)
    {K : Set E} (hK : Qf K) (hK0 : K ⊆ f0.source)
    (hsource : ∀ᶠ k in atTop, K ⊆ (f k).source)
    (nQ : ∀ j ≤ 2, Qh
      (fun k => iteratedFDeriv ℝ j ((g k).c7 (f k)))
      (iteratedFDeriv ℝ j (g0.c7 f0)) atTop K)
    (a : ℝ) (hsec : ∀ x ∈ K, ∀ u v : Qc (𝓡 3) (f0 x),
      aO.afl g0 (f0 x) u v → a < D0.oH (f0 x) u v) :
    ∀ᶠ k in atTop, ∀ x ∈ K,
      (∀ u v : Qc (𝓡 3) (f k x),
        a * aj1 (g k) (f k x) u v ≤ (D k).jW (f k x) u v u v) ∧
      (∀ u v : Qc (𝓡 3) (f k x),
        aO.afl (g k) (f k x) u v →
          a ≤ (D k).oH (f k x) u v) ∧
      6 * a ≤ (D k).aF (f k x) := by
  obtain ⟨delta, hdelta, hbound⟩ :=
    xQj D0 f0 hK hK0 a hsec
  have htail : ∀ᶠ k in atTop, ∀ j : Fin 3, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ (j : ℕ) ((g k).c7 (f k)) x -
        iteratedFDeriv ℝ (j : ℕ) (g0.c7 f0) x‖ ≤ delta := by
    apply eventually_all.mpr
    intro j
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (nQ j (by omega)) delta hdelta] with k hk x hx
    simpa only [dist_eq_norm, norm_sub_rev] using (hk x hx).le
  filter_upwards [hsource, htail] with k hk hkj x hx
  have htwo := flf ((g k).c7 (f k))
    (g0.c7 f0) x (fun j hj => hkj ⟨j, by omega⟩ x hx)
  have hJ := hbound x hx _ htwo
  exact ⟨pOG (D k) (f k) (hk hx) a hJ,
    xQ2 (D k) (f k) (hk hx) a hJ⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {C : l5.{u}}
  {origin Q : ℝ} {g : RiemannianMetric 3 C.carrier}
private theorem xRf
    (N : d9 g) (jg : N.scale⁻¹ ^ 2 = Q)
    (e : rJ F C origin Q (Ioc (-1 : ℝ) 0) N.carrier)
    (hscalar : (F.connection (origin + 0 / Q)).aF
      (e.forward 0 (by constructor <;> norm_num) N.center) =
        N.connection.aF N.center)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP e N.cO)) :
    ∃ S : bfY F (origin + 0 / Q) N.epsilon,
      S.b9.center = e.forward 0 (by constructor <;> norm_num) N.center := by
  subst Q
  exact Proofs.je.iv8 N e hscalar acg
theorem xQ7
    (N : d9 g) (bSY : N.scale = 1)
    (e : rJ F C origin Q (Ioc (-1 : ℝ) 0) N.carrier)
    (aar : (F.connection (origin + 0 / Q)).aF
      (e.forward 0 (by constructor <;> norm_num) N.center) = Q)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP e N.cO)) :
    ∃ S : bfY F (origin + 0 / Q) N.epsilon,
      S.b9.center = e.forward 0 (by constructor <;> norm_num) N.center := by
  let N' := N.cJC Q⁻¹ (inv_pos.mpr e.iO)
  have jg : N'.scale⁻¹ ^ 2 = Q := by
    change (Real.sqrt Q⁻¹ * N.scale)⁻¹ ^ 2 = Q
    rw [bSY, mul_one, inv_pow, Real.sq_sqrt (inv_pos.mpr e.iO).le, inv_inv]
  have hnorm : N.scale⁻¹ ^ 2 = N.connection.aF N.center := by
    rw [N.aye, inv_pow,
      ← Real.rpow_mul_natCast N.aiy.le (-1 / 2 : ℝ) 2]
    norm_num [Real.rpow_neg_one]
  have dnX : N.connection.aF N.center = 1 := by
    simpa only [bSY, inv_one, one_pow] using hnorm.symm
  have abK : N'.connection.aF N'.center = Q := by
    change (M13.aol N.connection Q⁻¹
      (inv_pos.mpr e.iO)).aF N.center = Q
    rw [M13.dEp, dnX, one_div, inv_inv]
  exact xRf N' jg e (aar.trans abK.symm) acg
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
private theorem xOe
    {M : Type u} [Qb M] [Qm M] [BorelSpace M] [T3Space M]
    [Qd E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {C H : ℝ} (hC : N.aan ≤ C) (hH : 0 < H)
    {x : M} (hx : x ∈ N.core) (hscalar : H ≤ N.connection.aF x) :
    aog g N.carrier < ENNReal.ofReal (C * H ^ (-1 / 2 : ℝ)) := by
  have hxN := N.ebs hx
  obtain ⟨b, _, hratio⟩ := N.aKj
  have hbounded : BddAbove (range (fun z : N.carrier => N.connection.aF z)) :=
    ⟨b * N.connection.aF x, by
      rintro _ ⟨z, rfl⟩
      exact hratio x hxN z z.2⟩
  have hsup : H ≤ aem g N.connection N.carrier :=
    hscalar.trans (le_csSup hbounded ⟨⟨x, hxN⟩, rfl⟩)
  have hpow := Real.rpow_le_rpow_of_nonpos hH hsup (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  apply N.aPT.trans_le
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_left hpow N.axN.le).trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hH.le _))
theorem xOf
    {M : Type u} [Qb M] [Qm M] [BorelSpace M] [T3Space M]
    [Qd E M] [Qe (𝓡 3) ∞ M]
    {X : Type v} [Qb X] [Qd E X] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 M} (h : RiemannianMetric 3 X)
    (N : nJ g) (phi : Qg (𝓡 3) (𝓡 3) X M ∞)
    {Q C H : ℝ} (hQ : 0 < Q) (hC : N.aan ≤ C) (hH : 0 < H)
    {x : X} (ax7 : x ∈ phi.source) (hx : phi x ∈ N.core)
    (hscalar : Q * H ≤ N.connection.aF (phi x))
    (w7 : N.carrier ⊆ phi.target)
    (hbound : ∀ z ∈ N.carrier, ∀ w : Qc (𝓡 3) (phi.symm z),
      h.cV (phi.symm z) w ≤
        2 * (ac3 g Q hQ).cV (phi (phi.symm z))
          (mfderiv (𝓡 3) (𝓡 3) phi (phi.symm z) w)) :
    h.edist x (phi.symm N.j9.center) <
      ENNReal.ofReal (2 * C * H ^ (-1 / 2 : ℝ)) := by
  have xg : 0 < 2 * Real.sqrt Q := mul_pos two_pos (Real.sqrt_pos.mpr hQ)
  have yQ (z : M) (hz : z ∈ N.carrier) (w : Qc (𝓡 3) z) :
      h.cV (phi.symm z) (mfderiv (𝓡 3) (𝓡 3) phi.symm z w) ≤
        (2 * Real.sqrt Q) * g.cV z w := by
    have hb := h.flU
      (ac3 g Q hQ) phi.toOpenPartialHomeomorph
      (phi.contMDiffOn_toFun.of_le (by simp))
      (phi.contMDiffOn_invFun.of_le (by simp)) (w7 hz) (hbound z hz) w
    change h.cV (phi.symm z) (mfderiv (𝓡 3) (𝓡 3) phi.symm z w) ≤
      2 * (ac3 g Q hQ).cV z w at hb
    simpa only [jgo, mul_assoc] using hb
  have uj := g.lOL h phi.symm N.carrier
    (fun z hz => (phi.contMDiffOn_invFun z (w7 hz)).contMDiffAt
      (phi.open_target.mem_nhds (w7 hz)) |>.of_le (by simp))
    xg yQ (phi x) N.j9.center
  have j6 : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  have hdiam := xOe N hC (mul_pos hQ hH) hx hscalar
  have hpair := gFt (g := g) (N.ebs hx) j6
  have hdist := (bqQ (g := h) (phi.symm '' N.carrier)
    (phi.symm (phi x)) (phi.symm N.j9.center)).trans uj
  have hleft : phi.symm (phi x) = x := phi.left_inv ax7
  rw [hleft] at hdist
  calc
    _ ≤ ENNReal.ofReal (2 * Real.sqrt Q) * aog g N.carrier :=
      hdist.trans (mul_le_mul_right hpair _)
    _ < ENNReal.ofReal (2 * Real.sqrt Q) *
        ENNReal.ofReal (C * (Q * H) ^ (-1 / 2 : ℝ)) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr xg).ne'
        ENNReal.ofReal_ne_top hdiam
    _ = _ := by
      rw [← ENNReal.ofReal_mul xg.le]
      congr 1
      calc
        (2 * Real.sqrt Q) * (C * (Q * H) ^ (-1 / 2 : ℝ)) =
            (2 * C) * (Real.sqrt Q * (Q * H) ^ (-1 / 2 : ℝ)) := by ring
        _ = _ := by rw [lWr hQ hH]
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xOZ
    {F : kW.{u}} {C : l5.{u}}
    {origin scale a c : ℝ} {U : Set C.carrier}
    (e0 : rJ F C origin scale (Icc c 0) U)
    (hc : c ≤ 0) (hac : a ≤ c)
    (hJ : Icc (origin + a / scale) (origin + c / scale) ⊆ F.vO)
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (b : ℝ) (hb : b ∈ Icc a c),
      ∃ E : rJ F C origin scale (Icc b 0) U,
        (∀ s (hs : s ∈ Icc c 0) (hs' : s ∈ Icc b 0) x,
          E.forward s hs' x = e0.forward s hs x) ∧
        (b = a ∨ ∃ hT : origin + b / scale ∈ F.lG,
          ∀ [Nonempty (F.slice (origin + b / scale)).carrier],
            ∃ i : Fin (F.event (origin + b / scale) hT).w6,
              (E.forward b ⟨le_rfl, hb.2.trans hc⟩ '' U ∩
                ((F.event (origin + b / scale) hT).caps i).carrier).Nonempty) := by
  classical
  let x0 := hne.choose
  let Stop (b : ℝ) (hb : b ≤ 0)
      (e : rJ F C origin scale (Icc b 0) U) : Prop :=
    ∃ hT : origin + b / scale ∈ F.lG,
      ∀ [Nonempty (F.slice (origin + b / scale)).carrier],
        ∃ i : Fin (F.event (origin + b / scale) hT).w6,
          (e.forward b ⟨le_rfl, hb⟩ '' U ∩
            ((F.event (origin + b / scale) hT).caps i).carrier).Nonempty
  let Q (s : ℝ) : Prop := ∃ (b : ℝ) (hb : b ∈ Icc s c),
    ∃ e : rJ F C origin scale (Icc b 0) U,
      (∀ t (ht : t ∈ Icc c 0) (ht' : t ∈ Icc b 0) x,
        e.forward t ht' x = e0.forward t ht x) ∧
      (b = s ∨ Stop b (hb.2.trans hc) e)
  have hQc : Q c := ⟨c, ⟨le_rfl, le_rfl⟩, e0, fun _ _ _ _ => rfl, Or.inl rfl⟩
  have jg := e0.iO
  let events : Set ℝ := (fun s : ℝ => origin + s / scale) ⁻¹' F.lG
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    simpa only [add_comm] using
      add_lt_add_left ((div_lt_div_iff_of_pos_right jg).mpr hst) origin
  have hfinite : (events ∩ Ioc a c).Finite := by
    have hf := F.chl isCompact_Icc hJ
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  have hord : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c, s ≤ t →
      Disjoint events (Ioc s t) → Q t → Q s := by
    intro s hs t ht hst hfree hQt
    obtain ⟨b, hb, e, he, hstop⟩ := hQt
    rcases hstop with hstart | hstop
    · subst b
      rcases lt_or_eq_of_le hst with hst | heq
      · have cQ : Icc (origin + s / scale) (origin + t / scale) ⊆
            F.vO := by
          intro z hz
          exact hJ ⟨(lB.monotone hs.1).trans hz.1,
            hz.2.trans (lB.monotone ht.2)⟩
        have aGM : Disjoint F.lG
            (Ioc (origin + s / scale) (origin + t / scale)) := by
          apply Set.disjoint_left.mpr
          intro z hz hzI
          have hinv : origin + (scale * (z - origin)) / scale = z := by
            rw [mul_div_cancel_left₀ _ jg.ne', add_sub_cancel]
          have hze : scale * (z - origin) ∈ events := by
            change origin + (scale * (z - origin)) / scale ∈ F.lG
            rwa [hinv]
          apply Set.disjoint_left.mp hfree hze
          constructor
          · apply lB.lt_iff_lt.mp
            rw [hinv]
            exact hzI.1
          · apply lB.le_iff_le.mp
            rw [hinv]
            exact hzI.2
        obtain ⟨E, hE⟩ := Proofs.wI.fmO
          e hU (ht.2.trans hc) hst cQ aGM
        refine ⟨s, ⟨le_rfl, hs.2⟩, E, ?_, Or.inl rfl⟩
        intro r hr hr' x
        rw [hE r ⟨ht.2.trans hr.1, hr.2⟩ hr' x]
        exact he r hr _ x
      · subst s
        exact ⟨t, ⟨le_rfl, ht.2⟩, e, he, Or.inl rfl⟩
    · exact ⟨b, ⟨hst.trans hb.1, hb.2⟩, e, he, Or.inr hstop⟩
  have ae3 : ∀ t ∈ events ∩ Ioc a c, Q t →
      ∃ d ∈ Icc a t, d < t ∧ Q d := by
    intro t ht hQt
    obtain ⟨b, hb, e, he, hstop⟩ := hQt
    have dqu (hstop : Stop b (hb.2.trans hc) e) :
        ∃ d ∈ Icc a t, d < t ∧ Q d := by
      obtain ⟨d, had, hdt⟩ := exists_between ht.2.1
      exact ⟨d, ⟨had.le, hdt.le⟩, hdt, b, ⟨hdt.le.trans hb.1, hb.2⟩,
        e, he, Or.inr hstop⟩
    rcases hstop with hstart | hstop
    · subst b
      have ht0 : t ≤ 0 := ht.2.2.trans hc
      let : Nonempty (F.slice (origin + t / scale)).carrier :=
        ⟨e.forward t ⟨le_rfl, ht0⟩ x0⟩
      have hT : origin + t / scale ∈ F.lG := ht.1
      let event := F.event (origin + t / scale) hT
      by_cases kS : ∃ i : Fin event.w6,
          (e.forward t ⟨le_rfl, ht0⟩ '' U ∩ (event.caps i).carrier).Nonempty
      · exact dqu ⟨hT, fun [_] => kS⟩
      · let chart := (rH.aWD e hU t ⟨le_rfl, ht0⟩).toOpenPartialHomeomorph
        have hopen : IsOpen (e.forward t ⟨le_rfl, ht0⟩ '' U) :=
          chart.isOpen_image_of_subset_source hU (Subset.refl U)
        have hret : e.forward t ⟨le_rfl, ht0⟩ '' U ⊆ interior event.at5 := by
          apply hopen.subset_interior_iff.mpr
          intro z hz
          have hcover : z ∈ event.at5 ∪ (⋃ i, (event.caps i).carrier) := by
            rw [event.b13]
            exact mem_univ z
          apply hcover.resolve_right
          intro hcap
          obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
          exact kS ⟨i, z, hz, hi⟩
        let d := max a (scale * (event.kQ - origin))
        have had : a ≤ d := le_max_left _ _
        have hdt : d < t := by
          apply max_lt ht.2.1
          have hpre : event.kQ - origin < t / scale := by
            linarith [event.ag9]
          simpa only [mul_comm] using (lt_div_iff₀ jg).mp hpre
        have hd : event.kQ ≤ origin + d / scale := by
          have hmul : (event.kQ - origin) * scale ≤ d := by
            simpa only [mul_comm] using le_max_right a (scale * (event.kQ - origin))
          have hdiv := (le_div_iff₀ jg).mpr hmul
          linarith
        obtain ⟨E, hE⟩ := gHc
          e hU ht0 hdt hT hd hret
        refine ⟨d, ⟨had, hdt.le⟩, hdt, d, ⟨le_rfl, hdt.le.trans ht.2.2⟩, E,
          ?_, Or.inl rfl⟩
        intro r hr hr' x
        rw [hE r ⟨ht.2.2.trans hr.1, hr.2⟩ hr' x]
        exact he r hr _ x
    · exact dqu hstop
  exact Proofs.wI.fWW hac hfinite Q hQc hord ae3
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Finset
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT.je
private theorem xNl {Q T : ℝ} (hQ : 0 < Q) (m : ℕ) :
    (12 * (Real.sqrt Q * (3 / 2) ^ m) +
      8 * (Q * 2 ^ m) / (Real.sqrt Q * (3 / 2) ^ m)) * (T * (1 / 2) ^ m) =
        12 * T * Real.sqrt Q * (3 / 4) ^ m +
          8 * T * Real.sqrt Q * (2 / 3) ^ m := by
  have hroot : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hp : (3 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hdiv : Q * 2 ^ m / (Real.sqrt Q * (3 / 2) ^ m) =
      Real.sqrt Q * (4 / 3) ^ m := by
    calc
      _ = (Real.sqrt Q * Real.sqrt Q) * 2 ^ m /
          (Real.sqrt Q * (3 / 2) ^ m) := by rw [Real.mul_self_sqrt hQ.le]
      _ = Real.sqrt Q * (2 ^ m / (3 / 2) ^ m) := by field_simp
      _ = Real.sqrt Q * (4 / 3) ^ m := by rw [← div_pow]; norm_num
  rw [show 8 * (Q * 2 ^ m) / (Real.sqrt Q * (3 / 2) ^ m) =
    8 * (Q * 2 ^ m / (Real.sqrt Q * (3 / 2) ^ m)) by ring, hdiv]
  calc
    _ = 12 * T * Real.sqrt Q * ((3 / 2) ^ m * (1 / 2) ^ m) +
        8 * T * Real.sqrt Q * ((4 / 3) ^ m * (1 / 2) ^ m) := by ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
private theorem xNm {Q T : ℝ} (hQ : 0 < Q) (hT : 0 < T) (j : ℕ) :
    (12 * (Real.sqrt Q * (3 / 2) ^ (j + 1)) +
      8 * (Q * 2 ^ (j + 1)) / (Real.sqrt Q * (3 / 2) ^ (j + 1))) *
        (T * (1 / 2) ^ (j + 1)) ≤ 20 * T * Real.sqrt Q * (3 / 4) ^ j := by
  rw [xNl hQ]
  have hp : (2 / 3 : ℝ) ^ (j + 1) ≤ (3 / 4 : ℝ) ^ (j + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hlast : (3 / 4 : ℝ) ^ (j + 1) ≤ (3 / 4 : ℝ) ^ j := by
    rw [pow_succ]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) j]
  calc
    _ ≤ 12 * T * Real.sqrt Q * (3 / 4) ^ (j + 1) +
        8 * T * Real.sqrt Q * (3 / 4) ^ (j + 1) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))
    _ = 20 * T * Real.sqrt Q * (3 / 4) ^ (j + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlast (by positivity)
private theorem xNn {T Q : ℝ} (hT : 0 < T) (hQ : 0 < Q)
    (f : ℝ → ℝ) (hmono : AntitoneOn f (Ioc (-T) 0))
    (abC : ∀ a b scale : ℝ, -T < a → a ≤ b → b ≤ 0 → 0 < scale →
      f a ≤ f b + (12 * scale + 8 * (Q * T / (a + T)) / scale) * (b - a))
    {t : ℝ} (ht : t ∈ Ioc (-T) 0) : f t ≤ f 0 + 80 * T * Real.sqrt Q := by
  let a : ℕ → ℝ := fun j => -T + T * (1 / 2) ^ j
  have ha (j : ℕ) : a j ∈ Ioc (-T) 0 := by
    dsimp only [a]
    constructor
    · have := mul_pos hT (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j)
      linarith
    · have := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := j)) hT.le
      linarith
  have hstep (j : ℕ) : f (a (j + 1)) ≤ f (a j) +
      20 * T * Real.sqrt Q * (3 / 4) ^ j := by
    have o8 : a j - a (j + 1) = T * (1 / 2) ^ (j + 1) := by
      dsimp only [a]
      rw [pow_succ]
      ring
    have htime : a (j + 1) ≤ a j := by
      have : 0 ≤ T * (1 / 2) ^ (j + 1) := by positivity
      linarith
    have hcoef : Q * T / (a (j + 1) + T) = Q * 2 ^ (j + 1) := by
      have hp : (1 / 2 : ℝ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hden : a (j + 1) + T = T * (1 / 2) ^ (j + 1) := by dsimp [a]; ring
      rw [hden]
      apply (div_eq_iff (mul_ne_zero hT.ne' hp)).mpr
      have hcancel : (2 : ℝ) ^ (j + 1) * (1 / 2) ^ (j + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        Q * T = Q * T * (2 ^ (j + 1) * (1 / 2) ^ (j + 1)) := by rw [hcancel, mul_one]
        _ = _ := by ring
    have h := abC (a (j + 1)) (a j) (Real.sqrt Q * (3 / 2) ^ (j + 1))
      (ha _).1 htime (ha _).2 (by positivity)
    rw [hcoef, o8] at h
    exact h.trans (add_le_add le_rfl (xNm hQ hT j))
  have hchain (N : ℕ) : f (a N) ≤ f 0 +
      20 * T * Real.sqrt Q * ∑ j ∈ range N, (3 / 4 : ℝ) ^ j := by
    induction N with
    | zero => simp [a]
    | succ N ih =>
      have h := (hstep N).trans (add_le_add ih le_rfl)
      simpa only [sum_range_succ, mul_add, add_assoc] using h
  have hsum (N : ℕ) : (∑ j ∈ range N, (3 / 4 : ℝ) ^ j) ≤ 4 := by
    have h := geom_sum_mul_neg (3 / 4 : ℝ) N
    have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) N
    nlinarith
  have hlim : Tendsto a atTop (𝓝 (-T)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hp.const_mul T)
  obtain ⟨N, hN⟩ := (hlim.eventually (eventually_lt_nhds ht.1)).exists
  calc
    f t ≤ f (a N) := hmono (ha N) ht hN.le
    _ ≤ f 0 + 20 * T * Real.sqrt Q * ∑ j ∈ range N, (3 / 4 : ℝ) ^ j := hchain N
    _ ≤ f 0 + 20 * T * Real.sqrt Q * 4 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsum N) (by positivity))
    _ = _ := by ring
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem xNo (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    (t : ℝ) (ht : t ∈ acV H) (x y : L.carrier.carrier) :
    ((L.flow.metric 0).edist x y).toReal ≤ ((L.flow.metric t).edist x y).toReal ∧
      ((L.flow.metric t).edist x y).toReal ≤ ((L.flow.metric 0).edist x y).toReal +
        80 * H.toReal * Real.sqrt Q := by
  refine ⟨pNM h04 hH hfinite L hQ hQ0 ht L.zero_mem ht.1 x y, ?_⟩
  apply xNn (ecM hH hfinite) hQ
    (fun τ => ((L.flow.metric τ).edist x y).toReal) ?_ ?_
    (by rwa [← chS hfinite])
  · intro a ha b hb hab
    exact pNM h04 hH hfinite L hQ hQ0
      (by rwa [chS hfinite])
      (by rwa [chS hfinite]) hab x y
  · intro a b scale ha hab hb jg
    exact xMR h04 hH hfinite L hQ hQ0 ha hab hb jg x y
theorem pNV (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {B0 : ℝ}
    (yP : ∀ x : L.carrier.carrier,
      (L.flow.connection 0).iQ x ≤ B0)
    (t : ℝ) (ht : t ∈ acV H) (x y : L.carrier.carrier) :
    ((L.flow.metric 0).edist x y).toReal ≤ ((L.flow.metric t).edist x y).toReal ∧
      ((L.flow.metric t).edist x y).toReal ≤ ((L.flow.metric 0).edist x y).toReal +
        80 * H.toReal * Real.sqrt (max 1 (3 * B0)) := by
  apply xNo h04 hH hfinite L
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) ?_ t ht x y
  intro z
  exact ((L.flow.connection 0).b82 z).trans
    ((mul_le_mul_of_nonneg_left (yP z) (by norm_num)).trans (le_max_right _ _))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xxR
    {K : agd} {p : afC K}
    {F : kW.{u}} {O : adG F}
    (old : apF p F O)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (i : Fin (F.event T hT).w6) {z : (F.slice T).carrier}
    (hz : z ∈ ((F.event T hT).caps i).carrier) :
    (F.metric T).edist z
      ((F.event T hT).atJ i
        (((F.event T hT).ah7 i).collapse ((F.event T hT).vP i).b9.center)) <
      ENNReal.ofReal (2 * p.setup.epsilon *
        (p.setup.n5.s9.radius + 5) + 1) := by
  let E := F.event T hT
  have ht0 : 0 ≤ T := F.ao7 (F.aiI hT)
  have hd : 0 < F.parameters.delta T := F.parameters.avI T ht0
  have a8Z : F.parameters.delta T < 1 / 2 := by
    rw [← E.bTL i]
    exact (E.vP i).b9.aiJ
  have c7G : F.parameters.delta T ^ 2 ≤ 1 := by nlinarith
  have ju : (E.vP i).b9.scale ≤ p.setup.epsilon := by
    calc
      _ = F.parameters.h T := E.chg i
      _ ≤ F.parameters.delta T ^ 2 * F.parameters.r T := F.parameters.h_le T ht0
      _ ≤ F.parameters.r T := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right c7G (F.parameters.r_pos T ht0).le
      _ ≤ F.parameters.epsilon := F.parameters.bd5 T ht0
      _ = p.setup.epsilon := old.aaX
  have aao : F.n5.s9.radius =
      p.setup.n5.s9.radius :=
    congrArg (fun g : k5 => g.s9.radius) old.alW
  have hA : 0 < p.setup.n5.s9.radius + 5 := by
    linarith [p.setup.n5.s9.radius_pos]
  have hL : 0 < 2 * p.setup.epsilon *
      (p.setup.n5.s9.radius + 5) + 1 := by
    have he := p.setup.epsilon_pos
    positivity
  have azo := lX6 E i hz
  apply azo.trans_lt
  apply (ENNReal.ofReal_lt_ofReal_iff hL).mpr
  rw [aao]
  have hbound := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ju (by norm_num : (0 : ℝ) ≤ 2)) hA.le
  linarith
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators NNReal
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem xnK (D : aO g) (x : M) {c : ℝ}
    (hunit : ∀ v : Qc (𝓡 n) x, g.inner x v v = 1 → c ≤ D.e4 x v v)
    (v : Qc (𝓡 n) x) : c * g.inner x v v ≤ D.e4 x v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  let B := ∑ i, D.a3N x (b i) (b i)
  have hB (u w : Qc (𝓡 n) x) : B u w = D.e4 x u w := by
    simp only [B, LinearMap.sum_apply,
      aO.bEt, aO.e4, b]
  by_cases hv : v = 0
  · subst v
    rw [← hB]
    simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : g.inner x w w = 1 := by
    change inner ℝ w w = 1
    rw [real_inner_self_eq_norm_sq]
    simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v)]
    rw [inv_mul_cancel₀ hn.ne', one_pow]
  have h := hunit w hw
  rw [← hB] at h
  change c ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg ‖v‖)
  have hid : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) = B v v := by
    field_simp [hn.ne']
  rw [hid] at hmul
  rw [← hB]
  change c * inner ℝ v v ≤ B v v
  rw [real_inner_self_eq_norm_sq]
  nlinarith only [hmul]
theorem xnM [T3Space M] [PreconnectedSpace M]
    (D : aO g) {f : M → ℝ}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {A : ℝ} (hA : 0 < A)
    (zQ : ∀ y, g.inner y (D.gradient f y) (D.gradient f y) ≤ A ^ 2)
    (p y : M) : |f p - f y| ≤ A * (g.edist p y).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K : ℝ≥0 := ⟨A, hA.le⟩
  have hnorm (z : M) : g.cV z (D.gradient f z) ≤ A := by
    change Real.sqrt (g.inner z (D.gradient f z) (D.gradient f z)) ≤ A
    exact (Real.sqrt_le_left hA.le).mpr (zQ z)
  have hderiv (z : M) (v : Qc (𝓡 n) z) :
      |mvfderiv (𝓡 n) f z v| ≤ K * g.cV z v := by
    have hcs : |mvfderiv (𝓡 n) f z v| ≤
        g.cV z (D.gradient f z) * g.cV z v := by
      rw [← D.aha]
      exact abs_real_inner_le_norm (D.gradient f z) v
    exact hcs.trans (mul_le_mul_of_nonneg_right (hnorm z) (Real.sqrt_nonneg _))
  exact g.dyE (hf.of_le (by simp))
    (show 0 < K from hA) hderiv p y
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem xKH
    (E : amG g0 K P slice metric T) (D : aO (metric T))
    (i : Fin E.w6) (q z : (slice T).carrier) {r H : ℝ}
    (hr : 0 < r) (hH : 0 < H) (aed : H * r ^ 2 ≤ 1)
    (hz : z ∈ (E.caps i).carrier) (lZ : (metric T).edist q z < ENNReal.ofReal r)
    (hscalar : ∀ y ∈ (metric T).ball q (2 * r), D.aF y ≤ H) :
    r / (4 * (g0.s9.radius + 5) + 2) ≤ (E.vP i).b9.scale := by
  let d := g0.s9.radius + 5
  let B := 4 * d + 2
  let h := (E.vP i).b9.scale
  let c := E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)
  have hd : 0 < d := by dsimp only [d]; linarith [g0.s9.radius_pos]
  have hB : 1 < B := by dsimp only [B]; linarith
  have hh : 0 < h := (E.vP i).b9.iO
  by_contra cQ
  have aEn : h < r / B := lt_of_not_ge cQ
  have hmul : h * B < r := (lt_div_iff₀ (zero_lt_one.trans hB)).mp aEn
  have tO : r + 2 * h * d < 2 * r := by dsimp only [B] at hmul; nlinarith
  have hdist : (metric T).edist z c ≤ ENNReal.ofReal (2 * h * d) :=
    lX6 E i hz
  have hcenter : c ∈ (metric T).ball q (2 * r) := by
    calc
      (metric T).edist q c ≤ (metric T).edist q z + (metric T).edist z c :=
        M36.cuN (metric T) q z c
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2 * h * d) := add_le_add lZ.le hdist
      _ = ENNReal.ofReal (r + 2 * h * d) :=
        (ENNReal.ofReal_add hr.le (by positivity)).symm
      _ < ENNReal.ofReal (2 * r) := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr tO
  have aR9 : h⁻¹ ^ 2 ≤ H := by
    have h := hscalar c hcenter
    rwa [pIo E D i] at h
  have hunit : 1 ≤ H * h ^ 2 := by
    have ad7 := mul_le_mul_of_nonneg_right aR9 (sq_nonneg h)
    have hcancel : h⁻¹ ^ 2 * h ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hh.ne', one_pow]
    rwa [hcancel] at ad7
  have hhr : h < r := by nlinarith
  have aek : h ^ 2 < r ^ 2 := (sq_lt_sq₀ hh.le hr.le).mpr hhr
  have hcontradiction := (mul_lt_mul_of_pos_left aek hH).trans_le aed
  exact not_lt_of_ge hunit hcontradiction
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
open wI
theorem xLD (g0 : k5)
    {bhH aZH : ℝ} (htip : 0 < bhH) (hmax : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (F : kW.{u}), F.n5 = g0 →
      ∀ (S : anL F.n5) (t : ℝ)
        (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (A eta : ℝ),
        2 * bhH + aZH ≤ A → 0 < eta → eta ≤ 1 / 2 →
      ∀ (J : Set ℝ)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
          ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
        (initial : asT F t hT i A),
        atT F S A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          ∀ z ∈ (F.metric t).ball ((F.event t hT).caps i).tip (bhH * F.parameters.h t),
            ∀ r : ℝ, 0 < r → r ≤ aZH * F.parameters.h t →
              ENNReal.ofReal (k * r ^ 3) ≤
                m7 (F.metric t) ((F.metric t).ball z r) := by
  obtain ⟨k, hk, hdensity⟩ := xLE g0 htip hmax
  refine ⟨k, hk, ?_⟩
  intro F z5 S t hT hn i A eta hA jh dnW J e initial comparison hzero hbase
    z hz r hr ck0
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let q := aVT initial
  let gQ : RiemannianMetric 3 (F.slice t).carrier := M13.ado (F.metric t) Q hQ
  have yT : Real.sqrt Q = (F.parameters.h t)⁻¹ := Real.sqrt_sq (inv_pos.mpr hh).le
  have hball : gQ.ball (q 0) bhH =
      (F.metric t).ball ((F.event t hT).caps i).tip (bhH * F.parameters.h t) := by
    have hrad : Real.sqrt Q * (bhH * F.parameters.h t) = bhH := by
      rw [yT]
      field_simp
    have h := M13.flW (F.metric t) Q hQ (q 0)
      (bhH * F.parameters.h t)
    rw [hrad] at h
    exact h.trans (congrArg (fun x => (F.metric t).ball x (bhH * F.parameters.h t)) initial.dEb)
  have hsource : q.source = g0.metric.ball 0 A := by
    change F.n5.metric.ball 0 A = _
    rw [z5]
  have azZ (x : cZ) (hx : x ∈ q.source)
      (v : Qc (𝓡 3) x) :
      gQ.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) ≤
          2 * g0.metric.cV x v ∧
        g0.metric.cV x v ≤
          2 * gQ.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) := by
    rw [← z5]
    exact xLC e initial comparison hzero hbase hh jh dnW hx v
  have hcover : gQ.ball (q 0) bhH ⊆ q.target := by
    rw [hball]
    change (F.metric t).ball _ _ ⊆ initial.chart '' F.n5.metric.ball 0 A
    rw [comparison.choose_spec.2.2.2.1]
    intro y hy
    exact hy.trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith only [hA, htip, hmax]) hh.le))
  have gIt : Real.sqrt Q * r ≤ aZH := by
    rw [yT]
    have h := mul_le_mul_of_nonneg_left ck0 (inv_pos.mpr hh).le
    have hc : (F.parameters.h t)⁻¹ * (aZH * F.parameters.h t) = aZH := by field_simp
    rwa [hc] at h
  exact hdensity (F.slice t).carrier (F.metric t) Q hQ q.toOpenPartialHomeomorph
    (q.contMDiffOn_toFun.of_le (by simp)) (q.contMDiffOn_invFun.of_le (by simp))
    A hA hsource (fun x hx v => (azZ x hx v).1)
    (fun x hx v => (azZ x hx v).2) hcover z (hball.symm ▸ hz) r hr gIt
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
theorem jUR
    (F : kW.{u}) {T : ℝ} (hT : T ∈ F.vO)
    (x : (F.slice T).carrier) :
    ∃ U : TopologicalSpace.Opens (F.slice T).carrier,
      (U : Set (F.slice T).carrier) = connectedComponent x ∧
      Qf (U : Set (F.slice T).carrier) ∧
      IsConnected (U : Set (F.slice T).carrier) ∧ x ∈ U ∧
      ∃ (b : ℝ) (hb : b ∈ Icc (-T) 0),
        ∃ e : rJ F (F.slice T) T 1 (Icc b 0) U,
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) ∧
          (T + b / 1 = 0 ∨ ∃ ahL : T + b / 1 ∈ F.lG,
            ∀ [Nonempty (F.slice (T + b / 1)).carrier],
              ∃ i : Fin (F.event (T + b / 1) ahL).w6,
                (e.forward b ⟨le_rfl, hb.2⟩ ''
                  (U : Set (F.slice T).carrier) ∩
                    ((F.event (T + b / 1) ahL).caps i).carrier).Nonempty) := by
  let : CompactSpace (F.slice T).carrier := isCompact_univ_iff.mp (F.aLV T hT)
  let : LocallyConnectedSpace (F.slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  let U : TopologicalSpace.Opens (F.slice T).carrier :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hcompact : Qf (U : Set (F.slice T).carrier) := isClosed_connectedComponent.isCompact
  have hconnected : IsConnected (U : Set (F.slice T).carrier) := isConnected_connectedComponent
  have aKe : 0 ≤ T := F.ao7 hT
  have htime : Icc (T + -T) T ⊆ F.vO := by
    simpa only [add_neg_cancel] using F.aJc.out F.zero_mem hT
  obtain ⟨b, hb, e, agZ, hstop⟩ := aKp.xnN F
    (neg_nonpos.mpr aKe) htime U U.isOpen hcompact hconnected
  refine ⟨U, rfl, hcompact, hconnected, mem_connectedComponent, b, hb, e, agZ, ?_⟩
  rcases hstop with hzero | hcap
  · exact Or.inl (by simp only [hzero, div_one, add_neg_cancel])
  · exact Or.inr hcap
theorem xIX
    {F : kW.{u}} {T : ℝ} (hT : 0 < T)
    (U : TopologicalSpace.Opens (F.slice T).carrier)
    (e : rJ F (F.slice T) T 1 (Icc 0 0) U)
    (based : ∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y)
    (ahL : T + 0 / 1 = 0 ∨ ∃ ahL : T + 0 / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (T + 0 / 1)).carrier],
        ∃ i : Fin (F.event (T + 0 / 1) ahL).w6,
          (e.forward 0 ⟨le_rfl, le_rfl⟩ '' (U : Set (F.slice T).carrier) ∩
            ((F.event (T + 0 / 1) ahL).caps i).carrier).Nonempty) :
    ∃ ahL : T ∈ F.lG,
      ∀ [Nonempty (F.slice T).carrier],
        ∃ i : Fin (F.event T ahL).w6,
          ((U : Set (F.slice T).carrier) ∩ ((F.event T ahL).caps i).carrier).Nonempty := by
  have eN5 : T + 0 / 1 ≠ 0 := by simpa only [zero_div, add_zero] using hT.ne'
  have hcap := ahL.resolve_left eN5
  have transfer (s : ℝ) (hs : s = T)
      (f : (F.slice T).carrier → (F.slice s).carrier)
      (hf : ∀ y ∈ U, HEq (f y) y)
      (hc : ∃ h : s ∈ F.lG,
        ∀ [Nonempty (F.slice s).carrier], ∃ i : Fin (F.event s h).w6,
          (f '' (U : Set (F.slice T).carrier) ∩ ((F.event s h).caps i).carrier).Nonempty) :
      ∃ h : T ∈ F.lG,
        ∀ [Nonempty (F.slice T).carrier], ∃ i : Fin (F.event T h).w6,
          ((U : Set (F.slice T).carrier) ∩ ((F.event T h).caps i).carrier).Nonempty := by
    subst s
    obtain ⟨h, hc⟩ := hc
    refine ⟨h, ?_⟩
    intro hn
    obtain ⟨i, z, ⟨y, hy, hzy⟩, bCD⟩ := hc
    refine ⟨i, y, hy, ?_⟩
    have hyz : y = z := (eq_of_heq (hf y hy)).symm.trans hzy
    exact hyz.symm ▸ bCD
  exact transfer _ (by simp only [zero_div, add_zero])
    (e.forward 0 ⟨le_rfl, le_rfl⟩) (based _) hcap
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.wI Proofs.M12
structure fYb {F : kW.{u}} {T : ℝ}
    {hT : 0 < T} {hTF : T ∈ F.vO} {x : (F.slice T).carrier} {r : ℝ}
    (H : cJ5 T hT hTF x r) (rho a : ℝ) (ha : 0 < a) where
  source : TopologicalSpace.Opens (F.slice T).carrier
  source_eq : (source : Set (F.slice T).carrier) = (F.metric T).ball x (rho / 2)
  aCc : x ∈ source
  cylinder : abI H.e9.history.generalized (F.slice T)
    T 1 (cJ6 a ha).domain source
  afN : (ap5 T 1 cylinder.iO
    (cJ6 a ha)).domain ⊆ H.e9.history.generalized.interval
  dUQ : (ap5 T 1 cylinder.iO
    (cJ6 a ha)).domain = Icc (T - a) T
  based : ∀ hzero, cylinder.aaF 0 hzero x =
    ((H.e9.geometry.ag2 T).identification H.center).val
  exo : ∀ s hs (z : source) (v : Qc (𝓡 3) z.val),
    (1 / 2 : ℝ) * (F.metric T).inner z.val v v ≤ cylinder.abL s hs z.val v v
  iw9 : ∀ w : (H.e9.geometry.realization.oZ.interval
      (ap5 T 1 cylinder.iO (cJ6 a ha))).Point ×
        source,
    afA H.e9.geometry.toacL.wC
      (ato H.e9.geometry.realization cylinder w) ≤ 9 * rho⁻¹ ^ 2
private theorem ixc {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem xIC (P : aBn.{u})
    {F : kW.{u}} {T r : ℝ} {hT : 0 < T} {hTF : T ∈ F.vO}
    {x : (F.slice T).carrier} (H : cJ5 T hT hTF x r)
    (ab5 : ai7 F) (hr : 0 < r)
    (test : rJ F (F.slice T) T 1
      (Icc (-r ^ 2) 0) ((F.metric T).ball x r))
    (agZ : ∀ h y, y ∈ (F.metric T).ball x r → HEq (test.forward 0 h y) y)
    (kq : ∀ s hs y, y ∈ (F.metric T).ball x r →
      (F.connection (T + s / 1)).iQ (test.forward s hs y) ≤ r⁻¹ ^ 2)
    {rho a : ℝ} (jD : 0 < rho) (aao : rho ≤ r) (ha : 0 < a)
    (dOG : a ≤ rho ^ 2 / 4) (l0m : a ≤ rho ^ 2 / 12) :
    Nonempty (fYb H rho a ha) := by
  let P44 : aqZ.{u} :=
    { curvature := P.m04, a4h := P.m13.a4h }
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : (F.slice T).carrier → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : EMetricSpace (F.slice T).carrier :=
    .ofRiemannianMetric (𝓡 3) (F.slice T).carrier
  have hUopen : IsOpen ((F.metric T).ball x (rho / 2)) := by
    change IsOpen {z | edist x z < ENNReal.ofReal (rho / 2)}
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let U : TopologicalSpace.Opens (F.slice T).carrier :=
    ⟨(F.metric T).ball x (rho / 2), hUopen⟩
  have hcenter : x ∈ U := by
    change edist x x < ENNReal.ofReal (rho / 2)
    simpa only [edist_self] using ENNReal.ofReal_pos.mpr (half_pos jD)
  have dzO : (U : Set (F.slice T).carrier) ⊆ (F.metric T).ball x r := by
    intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal ((half_le_self jD.le).trans aao))
  have l0n : Icc (-a) 0 ⊆ Icc (-(rho / 2) ^ 2) 0 := by
    intro s hs
    exact ⟨by nlinarith only [hs.1, dOG], hs.2⟩
  have fYe : Icc (-a) 0 ⊆ Icc (-r ^ 2) 0 := by
    intro s hs
    exact ⟨by nlinarith [hs.1, sq_nonneg (r - rho)], hs.2⟩
  let e := test.restrict fYe ordConnected_Icc dzO
  have htime : ∀ s ∈ Icc (-a) 0,
      T + s / 1 ∈ H.e9.history.generalized.interval := by
    intro s hs
    rw [H.e9.history.aPg]
    change T + s / 1 ∈ Icc 0 T
    exact ⟨F.ao7 (e.afN (mem_image_of_mem _ hs)),
      by simpa only [div_one] using add_le_of_nonpos_right hs.2⟩
  have hreg : ∀ s hs, e.forward s hs '' U ⊆ aUP F (T + s / 1) := by
    intro s hs
    rintro z ⟨y, hy, rfl⟩
    exact (test.jUC (half_pos jD)
      ((half_lt_self jD).trans_le aao) (l0n hs)).choose_spec
      ⟨y, dzO hy, rfl⟩
  obtain ⟨d, forward, metric⟩ := H.e9.history.cJP
    (F.slice T) T 1 (Icc (-a) 0) U hUopen htime e hreg
  have acn : ∀ s hs z, z ∈ U →
      (F.connection (T + s / 1)).iQ (e.forward s hs z) ≤ rho⁻¹ ^ 2 := by
    intro s hs z hz
    apply (kq s (fYe hs) z (dzO hz)).trans
    exact pow_le_pow_left₀ (inv_nonneg.mpr hr.le)
      ((inv_le_inv₀ hr jD).mpr aao) 2
  have hbase : ∀ hzero z, z ∈ U → HEq (e.forward 0 hzero z) z :=
    fun hzero z hz => agZ (fYe hzero) z (dzO hz)
  refine ⟨{
    source := U
    source_eq := rfl
    aCc := hcenter
    cylinder := d
    afN := ?_
    dUQ := ?_
    based := ?_
    exo := ?_
    iw9 := ?_ }⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  · ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change T + s / 1 ∈ Icc (T - a) T
      constructor <;> simp only [div_one] <;> linarith [hs.1, hs.2]
    · intro ht
      refine ⟨t - T, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      simp only [am6, div_one, add_sub_cancel]
  · intro hzero
    rw [(H.e9.geometry.ag2 T).b5T]
    change d.aaF 0 hzero x = (⟨T, H.center⟩ : H.e9.history.generalized.point)
    apply Sigma.ext (by simp [abI.aaF])
    apply ixc H.e9.history.history (htime 0 hzero) H.agF (by simp)
    exact (heq_of_eq (forward 0 hzero x hcenter)).trans
      ((hbase hzero x hcenter).trans (heq_of_eq H.bfG.symm))
  · intro s hs z v
    rw [metric s hs z.val z.property v v]
    have tO : 6 * rho⁻¹ ^ 2 * (-s) ≤ 1 / 2 := by
      have h := mul_le_mul_of_nonneg_left (show -s ≤ rho ^ 2 / 12 by linarith [hs.1])
        (by positivity : 0 ≤ 6 * rho⁻¹ ^ 2)
      have hcancel : 6 * rho⁻¹ ^ 2 * (rho ^ 2 / 12) = 1 / 2 := by
        field_simp [jD.ne']
        ring
      rwa [hcancel] at h
    have h := (gHY P44 ab5 e hUopen hbase z.property v
      hs tO (fun s hs => acn s hs z.val z.property)).1
    change (1 / 2 : ℝ) * (F.metric T).inner z.val v v ≤
      1 * (F.metric (T + s / 1)).inner (e.forward s hs z.val)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) z.val v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) z.val v)
    linarith
  · intro w
    let s := bCH T 1 d.iO (cJ6 a ha) w.1
    change afA H.e9.geometry.toacL.wC
      (d.aaF s.val s.property w.2.val) ≤ 9 * rho⁻¹ ^ 2
    rw [jUD H.e9.history H.e9.geometry P.m13
      e d Subset.rfl htime forward s.property w.2.property]
    have h := rH.iqZ
      (F.connection (T + s.val / 1)) (e.forward s.val s.property w.2.val)
    norm_num only [Nat.cast_ofNat, Nat.reducePow] at h
    exact (le_abs_self _).trans (h.trans
      (mul_le_mul_of_nonneg_left (acn s.val s.property w.2.val w.2.property)
        (by norm_num)))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem pM7
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (compatible : S.avL p) :
    ∃ A : ℝ, 1 ≤ A ∧ S.setup.C ≤ A ∧
      ∀ (F : kW.{u}) (O : adG F),
        apF p F O →
        ∀ (C : l5.{u}) (origin scale : ℝ) (I J : Set ℝ)
          (U : TopologicalSpace.Opens C.carrier),
          Qf (U : Set C.carrier) → IsConnected (U : Set C.carrier) →
          ∀ (e : rJ F C origin scale I U) (s : ℝ) (hs : s ∈ I),
            origin + s / scale ∈ abg O ∩ cu7 p →
            ∀ (G : bY 3 U J) (t L : ℝ),
              origin + s / scale ≤ t → Icc (origin + s / scale) t ⊆ J →
              (∀ y : U, ∀ v w : Qc (𝓡 3) y,
                (F.metric (origin + s / scale)).inner (e.forward s hs y.val)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y v)
                  (mfderiv (𝓡 3) (𝓡 3) (fun z : U => e.forward s hs z.val) y w) =
                    (G.metric (origin + s / scale)).inner y v w) →
              (∀ y : U, (G.connection (origin + s / scale)).aF y =
                (F.connection (origin + s / scale)).aF (e.forward s hs y.val)) →
              (∀ y : U, 0 ≤ (G.connection (origin + s / scale)).aF y) →
              ∀ q z : U, S.setup.C * (G.connection t).aF q ≤ L →
                (p.r (Fin.last p.i))⁻¹ ^ 2 ≤ L →
                L < (G.connection (origin + s / scale)).aF z →
                bhI (G.metric (origin + s / scale))
                  (G.connection (origin + s / scale)) z A := by
  obtain ⟨A, hA, hCA, oq⟩ := je.l01.{u} S.setup.C
  let PS : cnA.{u} := {
    acO := fun M _ _ _ => P.m04.acO 3 M
    azp := fun M _ _ _ => P.m04.azp 3 M
    ay4 := fun M _ _ _ => P.m04.ay4 3 M }
  refine ⟨A, hA, hCA, ?_⟩
  intro F O old C origin scale I J U hcompact hconnected e s hs htime G t L hst hJ
    d7 yA aKe q z yP oW tW
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  have himage := je.dUF e U.isOpen hcompact hconnected s hs z.property
  have xO (y : U) : e.forward s hs y.val ∈ connectedComponent (e.forward s hs z.val) := by
    rw [← himage]
    exact mem_image_of_mem _ y.property
  obtain ⟨y, hy, o8⟩ := je.pMF PS G F q z
    (fun y : U => e.forward s hs y.val) xO yA hst hJ S.setup.eca
    aKe yP tW
  have hscalar : (p.r (Fin.last p.i))⁻¹ ^ 2 ≤
      (F.connection (origin + s / scale)).aF (e.forward s hs z.val) := by
    rw [← yA]
    exact oW.trans tW.le
  have ae8 := iwc S p compatible old htime (e.forward s hs z.val)
    hscalar
  have aVy := oq F _ y (e.forward s hs z.val) hy o8 ae8
  exact aKp.pET U e s hs
    (G.metric (origin + s / scale)) (G.connection (origin + s / scale))
    (P.m04.acO 3 _ (F.metric (origin + s / scale))
      (F.connection (origin + s / scale))) d7 aVy
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKm
    (P : alX.{u}) {K0 : agd}
    {p : afC K0} {F : kW.{u}} {O : adG F}
    (old : apF p F O) (ab5 : ai7 F)
    {origin c K : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hU : IsOpen U) (hK : 0 ≤ K)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ K)
    (tO : 6 * K * (-c) ≤ 1 / 2)
    (q : (F.slice origin).carrier) {R r a : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hcompact : Qf (closure ((F.metric origin).ball q R)))
    (hsource : closure ((F.metric origin).ball q R) ⊆ U)
    (ha : a ∈ Icc c 0) (aEm : c ≤ a - r ^ 2)
    (hrR : r ≤ R / 2) (byH : r ≤ p.setup.epsilon) (af3 : K ≤ r⁻¹ ^ 2)
    (ht : origin + a / 1 ∈ abg O ∩ cu7 p)
    (mo : ¬ auT F (origin + a / 1) (e.forward a ha q)) :
    ENNReal.ofReal (p.kappa (Fin.last p.i) * r ^ 3) ≤
      m7 (F.metric (origin + a / 1))
        ((F.metric (origin + a / 1)).ball (e.forward a ha q) r) := by
  have ahJ := xKa P ab5 e hU hK hbase hRm tO
    q hR hcompact hsource a ha
  let V := (F.metric (origin + a / 1)).ball (e.forward a ha q) r
  have hV : V ⊆ e.forward a ha '' U := by
    intro x hx
    apply (image_mono (subset_closure.trans hsource))
    apply ahJ.1
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hrR)
  have hrange : ∀ s ∈ Icc (-r ^ 2) 0, a + 1 * s ∈ Icc c 0 := by
    intro s hs
    constructor <;> nlinarith [hs.1, hs.2, ha.2]
  obtain ⟨d, hd, kq⟩ := jSL e hU a ha hrange V hV hRm
  apply wI.ixv old le_rfl (origin + a / 1) ht (O.adn ht.1)
    (e.forward a ha q) mo r hr (by rwa [old.aaX]) d hd
  intro s hs x hx
  exact (kq s hs x hx).trans af3
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xpV
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (B : abl)
    (lZ : acF epsilon 0 B)
    (g1 : RiemannianMetric 3 E)
    (D0 : aO (lN.ayN 0 (by norm_num)))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U)
    (k : ℕ) (hk : k ≤ ⌊epsilon⁻¹⌋₊) :
    let H : r6 3 E 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
    (lN.ayN 0 (by norm_num)).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s)) ≤ epsilon := by
  let H : r6 3 E 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
  let f : ℕ → ℝ := fun j => akP 0 (chartAt E2 q)
    (chartAt E2 q q, s)
    (abt 0 (chartAt E2 q) B j (chartAt E2 q q, s))
  have hnorm (j : ℕ) :
      ((lN.ayN 0 (by norm_num)).acp
        (D0.aaC H j)
        (lN.wP.symm (0, s))) ^ 2 = f j :=
    xpW g1 D0 q B hU hcoeff s hx j
  have hnonneg (j : ℕ) : 0 ≤ f j := by rw [← hnorm j]; exact sq_nonneg _
  have hterm : f k ≤ ah1 0 B ⌊epsilon⁻¹⌋₊ (q, s) := by
    change f k ≤ ∑ j ∈ Finset.range (⌊epsilon⁻¹⌋₊ + 1), f j
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_range.mpr (by omega))
  obtain ⟨bound, hbound, nQ⟩ := lZ.2
  have hsq :
      ((lN.ayN 0 (by norm_num)).acp
        (D0.aaC H k)
        (lN.wP.symm (0, s))) ^ 2 ≤ epsilon ^ 2 := by
    rw [hnorm]
    exact hterm.trans ((nQ (q, s) hs).trans hbound.le)
  have hn : 0 ≤ (lN.ayN 0 (by norm_num)).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s)) := Real.sqrt_nonneg _
  exact (sq_le_sq₀ hn hepsilon.le).mp hsq
theorem pFN
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 2)
    (B : abl) (lZ : acF epsilon 0 B)
    (g1 : RiemannianMetric 3 E)
    (D0 : aO (lN.ayN 0 (by norm_num)))
    (q : aZ) {U : Set E} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E2 q) (lN.wP x) i j)
    (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (hx : lN.wP.symm (0, s) ∈ U) :
    let H : r6 3 E 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
    let g0 := lN.ayN 0 (by norm_num)
    let x := lN.wP.symm (0, s)
    g0.acp H x ≤ epsilon ∧
      g0.acp (D0.j7 H) x ≤ epsilon ∧
      g0.acp (D0.j7 (D0.j7 H)) x ≤
        epsilon := by
  have horder : 2 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply Nat.le_floor
    change (2 : ℝ) ≤ epsilon⁻¹
    rw [← one_div, le_div_iff₀ hepsilon]
    linarith only [cQ]
  have hbound := xpV
    hepsilon B lZ g1 D0 q hU hcoeff s hs hx
  exact ⟨hbound 0 (by omega), hbound 1 (by omega), hbound 2 horder⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
namespace PoincareMT.je
theorem xow {C H r s a b : ℝ}
    (hs : 0 < s) (acM : r ≤ C * s) (hfloor : H ≤ r)
    (ha : |a - r| ≤ H / (4 * max 1 C))
    (hb : |b - s| ≤ H / (4 * max 1 C)) :
    0 < b ∧ a ≤ (4 * max 1 C) * b := by
  let A := max 1 C
  have hA1 : (1 : ℝ) ≤ A := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA1
  have pFb : r ≤ A * s :=
    acM.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)
  have hHA := hfloor.trans pFb
  have yJ : H / (4 * A) ≤ s / 4 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4 * A) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith only [hHA]
  have htarget : (3 / 4 : ℝ) * s ≤ b := by
    have he := (abs_le.mp (hb.trans yJ)).1
    linarith only [he]
  refine ⟨(mul_pos (by norm_num) hs).trans_le htarget, ?_⟩
  have hsource : a ≤ A * s + s / 4 := by
    have he := (abs_le.mp (ha.trans yJ)).2
    linarith only [he, pFb]
  have hAs : s ≤ A * s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hA1 hs.le
  have abK := mul_le_mul_of_nonneg_left htarget (by positivity : 0 ≤ 4 * A)
  change a ≤ (4 * A) * b
  nlinarith only [hsource, hAs, abK, hs.le]
theorem xox
    {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {Q C H J : ℝ} (hQ : 0 < Q) (hC : N.aan ≤ C)
    {x : M} (hx : x ∈ N.core)
    (hlo : H ≤ (asA g N.connection Q hQ).aF x)
    (hhi : (asA g N.connection Q hQ).aF x ≤ J) :
    let DQ := asA g N.connection Q hQ
    0 < DQ.aF N.j9.center ∧
      H / C ≤ DQ.aF N.j9.center ∧
      DQ.aF N.j9.center ≤ C * J ∧
      DQ.aF x ≤ C * DQ.aF N.j9.center := by
  dsimp only
  simp only [bnW] at hlo hhi ⊢
  have xoy : Q * H ≤ N.connection.aF x := by
    have hh := (le_div_iff₀ hQ).mp (show H ≤ N.connection.aF x / Q by
      simpa only [div_eq_mul_inv, mul_comm] using hlo)
    simpa only [mul_comm] using hh
  have xoz : N.connection.aF x ≤ Q * J := by
    have hh := (div_le_iff₀ hQ).mp (show N.connection.aF x / Q ≤ J by
      simpa only [div_eq_mul_inv, mul_comm] using hhi)
    simpa only [mul_comm] using hh
  have hbounds := xou N hC hx xoy xoz
  have hCpos := N.axN.trans_le hC
  have j6 : N.j9.center ∈ N.carrier :=
    N.aoh (N.j9.abQ N.j9.aay)
  have iu2 := N.ahx _ j6
  have acM := pE9 N hx
  rw [N.baK] at acM
  refine ⟨mul_pos (inv_pos.mpr hQ) iu2, ?_, ?_, ?_⟩
  · calc
      H / C = Q⁻¹ * ((Q * H) / C) := by field_simp [hQ.ne', hCpos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hbounds.1 (inv_nonneg.mpr hQ.le)
  · calc
      _ ≤ Q⁻¹ * (C * (Q * J)) :=
        mul_le_mul_of_nonneg_left hbounds.2 (inv_nonneg.mpr hQ.le)
      _ = C * J := by field_simp [hQ.ne']
  · have hc := acM.trans (mul_le_mul_of_nonneg_right hC iu2.le)
    have hh := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hQ.le)
    simpa only [mul_left_comm] using hh
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xoJ
    {M : Type*} [Qb M] [Qd E M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g)
    {epsilon : ℝ} (N : amn g epsilon) (cQ : epsilon ≤ 1 / 200)
    {Q H : ℝ} (hQ : 0 < Q) (hH : 0 < H) {x : M} (hx : x ∈ N.carrier)
    (hscalar : H ≤ (asA g D Q hQ).aF x) :
    N.carrier ⊆ (ac3 g Q hQ).ball x
      (Real.sqrt (144 / H) * Real.sqrt 15 + 1) := by
  rw [bnW] at hscalar
  have aar : Q * H ≤ D.aF x := by
    have hh := (le_div_iff₀ hQ).mp (show H ≤ D.aF x / Q by
      simpa only [div_eq_mul_inv, mul_comm] using hscalar)
    simpa only [mul_comm] using hh
  have jg : Q * H ≤ 72 * N.scale :=
    aar.trans (xpa D N cQ hx)
  have xg : 0 < Real.sqrt (144 / H) := Real.sqrt_pos.2 (div_pos (by norm_num) hH)
  have baf (y : N.model.carrier) (v : Qc (𝓡 3) y) :
      (ac3 g Q hQ).inner (N.forward y)
        (mfderiv (𝓡 3) (𝓡 3) N.forward y v)
        (mfderiv (𝓡 3) (𝓡 3) N.forward y v) ≤
          Real.sqrt (144 / H) ^ 2 * N.afY.inner y v v := by
    have hq := (rH.pph N y v).2
    have oq : 0 ≤ N.afY.inner y v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (N.afY.pos y v hv).le
    have adD : 0 ≤ g.inner (N.forward y) (mfderiv (𝓡 3) (𝓡 3) N.forward y v)
        (mfderiv (𝓡 3) (𝓡 3) N.forward y v) := by
      by_cases hv : mfderiv (𝓡 3) (𝓡 3) N.forward y v = 0
      · simp [hv]
      · exact (g.pos _ _ hv).le
    have j4 : (1 + epsilon) * N.afY.inner y v v ≤
        2 * N.afY.inner y v v :=
      mul_le_mul_of_nonneg_right (by linarith) oq
    have abK := mul_le_mul_of_nonneg_right jg adD
    have cra : (144 / H) * N.afY.inner y v v =
        (144 * N.afY.inner y v v) / H := by ring
    rw [a0l, Real.sq_sqrt (div_nonneg (by norm_num) hH.le), cra]
    apply (le_div_iff₀ hH).mpr
    nlinarith only [abK, hq, j4]
  intro y hy
  have hd := N.afY.bSm (ac3 g Q hQ)
    (N.aa6.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))) xg baf
      (N.inverse x) (N.inverse y)
  rw [N.z7 hx, N.z7 hy] at hd
  have hb := hd.trans (mul_le_mul_of_nonneg_left
    (xpO N (N.inverse x) (N.inverse y)) zero_le)
  rw [← ENNReal.ofReal_mul xg.le] at hb
  apply hb.trans_lt
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem pFp
    {ι : Type*}
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, T3Space (M k)]
    [∀ k, Qm (M k)] [∀ k, BorelSpace (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T2Space X] [T3Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (D : aO h)
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (bjv : (⋃ k, U k) = univ) (hcompact : ∀ j, Qf (closure (U j)))
    (p : X) (hp : ∀ j, p ∈ U j)
    (phi : ∀ k, Qg (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : ι → Qg (𝓡 3) (𝓡 3) X E ∞)
    (aJM : ∀ x : X, ∃ i, x ∈ (c i).source)
    (nQ : ∀ i j K, Qf K → K ⊆ (c i).target → Qh
      (fun k => iteratedFDeriv ℝ j ((g k).c7 (phi k ∘ (c i).symm)))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop K)
    (x : X) (bIW : 0 < D.aF x)
    (ahJ : ∀ R : ℝ, 0 < R → ∃ j, ∀ᶠ k in atTop,
      (g k).ball (phi k x) R ⊆ phi k '' U j)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2) :
    ∀ᶠ k in atTop, ∀ N : d9 (g k), N.epsilon = epsilon →
      N.center = phi k x →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.connection = D ∧ W.center = x ∧
        W.cO = (phi k).symm ∘ N.cO := by
  classical
  let H := D.aF x / 2
  have hH : 0 < H := half_pos bIW
  let R := H ^ (-1 / 2 : ℝ) * Real.sqrt (1 + epsilon) *
    (2 * epsilon⁻¹ + Real.sqrt 2 * (Real.pi + 1)) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨j, hj⟩ := ahJ R hR
  obtain ⟨s, hsne, index, K, hK, aWm, eHc⟩ :=
    iu8 c (hcompact j)
      ⟨p, subset_closure (hp j)⟩ (fun y _ => aJM y)
  obtain ⟨z, hzs⟩ := hsne
  let : Nonempty s := ⟨⟨z, hzs⟩⟩
  have dqt (i : s) : ∀ᶠ k in atTop,
      K i ⊆ ((phi k).symm.trans (c (index i))).target :=
    (gHk U hU hmono bjv phi hsource
      (c (index i)) (hK i) (aWm i)).2
  have lWi (i : s) (m : ℕ) : Qh
      (fun k => iteratedFDeriv ℝ m ((g k).c7
        ((phi k).symm.trans (c (index i))).symm))
      (iteratedFDeriv ℝ m (h.c7 (c (index i)).symm)) atTop (K i) :=
    nQ (index i) m (K i) (hK i) (aWm i)
  have ach := pE5 g h D
    (fun k => (phi k).symm) (fun i : s => c (index i)) K hK aWm dqt lWi
      hepsilon cQ hH (H := D.aF x + 1)
  have jh : 0 < min H 1 := lt_min hH zero_lt_one
  have hscalar := gHl
    g h D U hU hmono bjv phi hsource c aJM nQ x jh
  obtain ⟨jx, hjx⟩ := (isCompact_singleton (x := x)).elim_directed_cover U hU
    (by rw [bjv]; exact subset_univ _) hmono.directed_le
  filter_upwards [ach, hscalar, hj, eventually_ge_atTop j, eventually_ge_atTop jx]
    with k ecf b2h ddt hjk fW7 N hN hcenter
  have zL := abs_lt.mp (b2h N.connection)
  have kF := min_le_left H (1 : ℝ)
  have hone := min_le_right H (1 : ℝ)
  have hlo : H ≤ N.connection.aF N.center := by
    rw [hcenter]
    dsimp [H] at kF ⊢
    linarith [zL.1]
  have hhi : N.connection.aF N.center ≤ D.aF x + 1 := by
    rw [hcenter]
    linarith [zL.2]
  have bJy : N.carrier ⊆ (g k).ball (phi k x) R := by
    simpa only [hN, hcenter] using xot N hH hlo
  have hUj : U j ⊆ (phi k).source := by
    rw [hsource k]
    exact hmono hjk
  obtain ⟨gHn, iu9, _⟩ := lWa
    (phi k) hUj (hcompact j) (bJy.trans ddt)
  have dqw (y : M k) (hy : y ∈ N.carrier) :
      ∃ i : s, (phi k).symm y ∈ (c (index i)).source ∧
        c (index i) ((phi k).symm y) ∈ K i :=
    eHc _ (subset_closure (iu9 (mem_image_of_mem (phi k).symm hy)))
  obtain ⟨W, dET, bkS, dEU, _, fW8⟩ :=
    ecf N hN hlo hhi gHn dqw
  have ax7 : x ∈ (phi k).source := by
    rw [hsource k]
    exact hmono fW7 (hjx (mem_singleton x))
  have hleft : (phi k).symm (phi k x) = x := (phi k).left_inv ax7
  rw [hcenter, hleft] at bkS
  exact ⟨W, dET, dEU, bkS, fW8⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter Poincare.Analysis.Calculus
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bTN
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "Bil3" => V3 →L[ℝ] V3 →L[ℝ] ℝ
local instance : Qk (V3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (V3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : Qk (Bil3) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Bil3) := ContinuousLinearMap.toNormedSpace
theorem wEd
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hlim : a6T A B g gT f U T)
    {h : V3 → A.carrier} {W : Set V3} (hW : IsOpen W)
    (hh : Qj (𝓡 3) (𝓡 3) ∞ h W) (hhU : MapsTo h W U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[<] T))
    (m : ℕ) {K : Set V3} (hK : Qf K) (hKW : K ⊆ W)
    (a b : Fin 3) :
    Qh
      (fun i => iteratedFDeriv ℝ m (bd6 (g (t i)) h a b))
      (iteratedFDeriv ℝ m (bd6 gT (f ∘ h) a b)) atTop K := by
  let L : (Bil3) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (V3 →L[ℝ] ℝ)
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
  have hfh : Qj (𝓡 3) (𝓡 3) ∞ (f ∘ h) W := hf.comp hh hhU
  have hB₀ : ContDiffOn ℝ ∞ (gT.c7 (f ∘ h)) W := by
    intro x hx
    exact (gT.aii
      (hfh.contMDiffAt (hW.mem_nhds hx))).contDiffWithinAt
  have bfK : ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ i in atTop, ContDiffOn ℝ ∞ ((g (t i)).c7 h) V := by
    intro x hx
    refine ⟨W, hW, hx, Eventually.of_forall fun i y hy => ?_⟩
    exact ((g (t i)).aii
      (hh.contMDiffAt (hW.mem_nhds hy))).contDiffWithinAt
  have nQ := (eSh L hW hB₀ bfK
    (fun j C hC hCW => wEe hU hf hlim hW hh hhU ht
      j hC hCW)).2 m K hK hKW
  exact nQ
private theorem wEf
    {X Y : Type*} [Qk Y]
    {F : ℝ → X → Y} {F₀ : X → Y} {K : Set X} {T eta : ℝ}
    (hconv : Qh F F₀ (𝓝[<] T) K) (jh : 0 < eta) :
    ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, T - d < t → t < T → ∀ x ∈ K,
      ‖F t x - F₀ x‖ < eta := by
  have hbound := Metric.tendstoUniformlyOn_iff.mp hconv eta jh
  obtain ⟨s, hs, ca2⟩ := (nhdsLT_basis T).mem_iff.mp hbound
  refine ⟨T - s, sub_pos.mpr hs, ?_⟩
  intro t ht hT x hx
  have ht' : t ∈ Ioo s T := ⟨by linarith, hT⟩
  simpa only [dist_eq_norm, norm_sub_rev] using ca2 ht' x hx
theorem wEg
    {A B C : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (hU : IsOpen U) (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hlim : a6T A B g gT f U T)
    (e : Diffeomorph (𝓡 3) (𝓡 3) C.carrier A.carrier ∞) :
    a6T C B
      (fun t => (g t).atF e e.isLocalDiffeomorph)
      gT (f ∘ e) (e ⁻¹' U) T := by
  intro q hq K hK htarget hKU m a b eta jh
  let c := extChartAt (𝓡 3) q
  let W := ip3 C q (e ⁻¹' U)
  let h := e ∘ c.symm
  have hW : IsOpen W := lKv C q (hU.preimage e.continuous)
  have hh : Qj (𝓡 3) (𝓡 3) ∞ h W :=
    e.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm q).mono inter_subset_left)
  have hhU : MapsTo h W U := fun _ hx => hx.2
  have hKW : K ⊆ W := by
    intro x hx
    exact ⟨htarget hx, hKU ⟨x, hx, rfl⟩⟩
  have hconv : Qh
      (fun t => iteratedFDeriv ℝ m (bmZ
        ((g t).atF e e.isLocalDiffeomorph) q a b))
      (iteratedFDeriv ℝ m
        (bd6 gT (fun z => f (e (c.symm z))) a b)) (𝓝[<] T) K := by
    apply tendstoUniformlyOn_of_seq_tendstoUniformlyOn
    intro t ht
    have hseq := wEd hU hf hlim hW hh hhU ht m hK hKW a b
    apply hseq.congr
    refine Eventually.of_forall fun i x hx => ?_
    have heq : EqOn (bd6 (g (t i)) h a b)
        (bmZ
          ((g (t i)).atF e e.isLocalDiffeomorph) q a b) W := by
      intro y hy
      exact (M51.pnT (g (t i)) e q a b hy.1).symm
    exact baA hW heq m (hKW hx)
  exact wEf hconv jh
theorem ipQ.wCW
    {g₀ : k5} {K : agd}
    {P : aEX} {slice a0T : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T)
    (p : Diffeomorph (𝓡 3) (𝓡 3)
      (slice E.kQ).carrier (a0T E.kQ).carrier ∞) :
    ipQ E p where
  cm7 := wEg E.aBF_open
    E.aaA.agA E.cm7 p.symm
end PoincareMT.bTN
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped ENNReal
universe u
namespace PoincareMT.M51
theorem jNp (F : kW.{u}) :
    m7 (F.metric 0) Set.univ ≠ ⊤ :=
  F.pnr.sEL.ne
theorem wCf
    {K : agd} (S : byd K)
    (H13 : avd.{u} 3)
    (V50 : d7H.{u})
    (d : ℝ) (hd : S.Delta 0 ≤ d)
    (chk : ∀ (F : kW.{u}) (C : cBK F),
      F.n5 = S.setup.n5 → F.aj5 = K →
      (∀ t ∈ F.lG, F.parameters.delta t ≤ d) →
      Nonempty (cbQ F C))
    {delta : ℝ → ℝ}
    (hdelta : ∀ j t, t ∈ auk j → 0 ≤ t → delta t ≤ S.Delta j)
    {F : kW.{u}} {H : ℝ}
    (P : dpE S delta F H) :
    ∃ V : cbQ F (P.jNq H13),
      Nonempty (jNr F (P.jNq H13) V) ∧
        F.lG.Finite := by
  obtain ⟨V⟩ := chk F (P.jNq H13) P.alW
    P.aZ0 (fun _ ht => P.wCL d hd hdelta ht)
  obtain ⟨Q⟩ := V50.pns F (P.jNq H13) V
  refine ⟨V, ⟨Q⟩, (Q.cRf (Set.Icc 0 H) isCompact_Icc).subset ?_⟩
  intro t ht
  have htime : t ∈ Set.Ico 0 H := P.azJ ▸ F.aiI ht
  exact ⟨ht, htime.1, htime.2.le⟩
end PoincareMT.M51
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M51
private theorem wCC {K : agd}
    (schedule : byd K) (F : kW.{u})
    (hK : F.aj5 = K)
    (hepsilon : F.parameters.epsilon = schedule.setup.epsilon)
    (hC : F.parameters.C = schedule.setup.C)
    (aPF : schedule.setup.n5 = F.n5)
    (bId : ∀ j t, t ∈ auk j → t ∈ F.vO →
      F.parameters.r t = schedule.r j ∧
      F.parameters.kappa t = schedule.kappa j ∧
      F.parameters.delta t ≤ schedule.Delta j ∧
      F.parameters.h t = schedule.setup.selector.h
        (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t)) :
    ∃ target : byd F.aj5,
      HEq target schedule ∧ F.parameters.epsilon = target.setup.epsilon ∧
      F.parameters.C = target.setup.C ∧
      target.setup.n5 = F.n5 ∧
      ∀ j t, t ∈ auk j → t ∈ F.vO →
        F.parameters.r t = target.r j ∧
        F.parameters.kappa t = target.kappa j ∧
        F.parameters.delta t ≤ target.Delta j ∧
        F.parameters.h t = target.setup.selector.h
          (F.parameters.delta t * F.parameters.r t) (F.parameters.delta t) := by
  cases hK
  exact ⟨schedule, HEq.rfl, hepsilon, hC, aPF, bId⟩
theorem wCD
    (S : afB.{u})
    (N : aKm S)
    (C : a0R S N)
    (H13 : avd.{u} 3)
    (F50 : d7H.{u})
    (d : ℝ) (hd : (auj.schedule S N C).Delta 0 ≤ d)
    (chk : ∀ (F : kW.{u}) (V : cBK F),
      F.n5 = S.n5 → F.aj5 = S.constants →
      (∀ t ∈ F.lG, F.parameters.delta t ≤ d) →
      Nonempty (cbQ F V))
    {M : Type u} [Qb M] [Qm M] [BorelSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    (I : aPs (M := M)) {F₀ : kW.{u}}
    (R : fT8 (auj.schedule S N C) F₀)
    (wCE : F₀.n5 = S.setup.n5)
    (wCF : F₀.aj5 = S.constants)
    (aIk : F₀.parameters.epsilon = S.setup.epsilon)
    (hC₀ : F₀.parameters.C = S.setup.C)
    (e₀ : Diffeomorph (𝓡 3) (𝓡 3) M (F₀.slice 0).carrier ∞)
    (ib5 : ∀ x v w,
      (F₀.metric 0).inner (e₀ x)
        (mfderiv (𝓡 3) (𝓡 3) e₀ x v) (mfderiv (𝓡 3) (𝓡 3) e₀ x w) =
          I.metric.inner x v w)
    (delta : ℝ → ℝ) (hmono : AntitoneOn delta (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < delta t)
    (hdelta : ∀ t, 0 ≤ t → F₀.parameters.delta t = delta t) :
    ∃ G : gEn I,
      G.flow = R.extension.extended ∧ G.flow.aj5 = S.constants ∧
      HEq G.schedule (auj.schedule S N C) ∧ G.cH1 = delta := by
  let F := R.extension.extended
  have bsQ : F.aj5 = S.constants :=
    R.extension.aZ0.trans wCF
  have aPF : F.n5 = S.setup.n5 :=
    R.extension.alW.trans wCE
  have hepsilon : F.parameters.epsilon = S.setup.epsilon :=
    (congrArg (fun p : aEX => p.epsilon) R.extension.a1T).trans
      aIk
  have hC : F.parameters.C = S.setup.C :=
    (congrArg (fun p : aEX => p.C) R.extension.a1T).trans hC₀
  obtain ⟨V, ⟨finite⟩⟩ := pnl S N C H13 F50 d hd chk F
    (aPF.trans S.brb) bsQ R.admissible R.amQ
    (fun j t hj ht => (R.cBH j t hj ht).2.2.1)
  obtain ⟨target, htarget, bSG, hC', wCG, bId⟩ :=
    wCC (auj.schedule S N C) F bsQ hepsilon hC
      aPF.symm R.cBH
  let e₁ := R.extension.identify 0 F₀.zero_mem
  have d7 : ∀ x v w,
      (F.metric 0).inner ((e₀.trans e₁) x)
        (mfderiv (𝓡 3) (𝓡 3) (e₀.trans e₁) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e₀.trans e₁) x w) = I.metric.inner x v w := by
    intro x v w
    change (F.metric 0).inner (e₁ (e₀ x))
      (mfderiv (𝓡 3) (𝓡 3) (e₁ ∘ e₀) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e₁ ∘ e₀) x w) = _
    rw [mfderiv_comp x (e₁.contMDiff.mdifferentiable (by simp) (e₀ x))
      (e₀.contMDiff.mdifferentiable (by simp) x)]
    change (F.metric 0).inner (e₁ (e₀ x))
      (mfderiv (𝓡 3) (𝓡 3) e₁ (e₀ x) (mfderiv (𝓡 3) (𝓡 3) e₀ x v))
      (mfderiv (𝓡 3) (𝓡 3) e₁ (e₀ x) (mfderiv (𝓡 3) (𝓡 3) e₀ x w)) = _
    rw [R.extension.amg]
    exact ib5 x v w
  let G : gEn I := {
    flow := F
    schedule := target
    wCH := wCI target
    cH1 := delta
    jNk := hmono
    jNl := fun t ht => hpos t (F.ao7 ht)
    ipO := fun t ht =>
      (congrArg (fun p : aEX => p.delta t) R.extension.a1T).trans
        (hdelta t (F.ao7 ht))
    ae7A_eq := bSG
    ae7B_eq := hC'
    admissible := R.admissible
    a6U := R.a6U
    amQ := R.amQ
    canonical := R.canonical
    asd := R.asd
    jNm := wCG
    pnm := F.dpI
    pnn := F.fUg
    pnp := F.jM2 H13
    fUh := V
    azJ := R.azJ
    cH0 := e₀.trans e₁
    aPW_pullback := d7
    cBH := bId
    cRf := finite.cRf }
  exact ⟨G, rfl, bsQ, htarget, rfl⟩
end PoincareMT.M51
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M08
export PoincareMT.acL (ii2)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ymm {a b : ℝ} (hab : a < b)
    (gamma : ℝ → G.Point) (kN : Continuous gamma) (paths : ℕ → ℝ → G.Point)
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn paths gamma atTop (Icc a b)) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (e : Fin m → cvp G)
      (l r : Fin m → ℝ) (K : Fin m → Set G.Point) (N : ℕ),
      0 < m ∧ Monotone t ∧ t 0 = a ∧ t (Fin.last m) = b ∧
      (∀ i, a ≤ l i ∧ l i < r i ∧ r i ≤ b ∧ l i ≤ t i.castSucc ∧ t i.succ ≤ r i ∧
        IsCompact (K i) ∧ gamma '' Icc (l i) (r i) ⊆ interior (K i) ∧
        K i ⊆ (e i).source ∧
        ∀ s ∈ Icc (t i.castSucc) (t i.succ), Icc (l i) (r i) ∈ 𝓝[Icc a b] s) ∧
      ∀ k ≥ N, ∀ i, MapsTo (paths k) (Icc (l i) (r i)) (K i) := by
  classical
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  let metric : MetricSpace G.Point := UniformSpace.metricSpace G.Point
  let : EMetricSpace G.Point := metric.toEMetricSpace
  let : LocallyCompactSpace G.Point :=
    Manifold.locallyCompact_of_finiteDimensional (M := G.Point) (gI 3)
  have hlim' : TendstoUniformlyOn paths gamma atTop (Icc a b) := by
    with_reducible_and_instances exact hlim
  let U : cvp G → Set ℝ := fun e => gamma ⁻¹' e.source
  have hU : ∀ e, IsOpen (U e) := fun e => e.c3k.preimage kN
  have hcover : Icc a b ⊆ ⋃ e, U e := by
    intro s _
    obtain ⟨e, he⟩ := pZ6 (gamma s)
    exact mem_iUnion.mpr ⟨e, he⟩
  obtain ⟨m, t, e, l, r, hm, ht, hta, htb, hp⟩ :=
    M08.ii2 U hU hab hcover
  have hsrc (i : Fin m) : gamma '' Icc (l i) (r i) ⊆ (e i).source := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hp i).2.2.2.2.2.1 hs
  have hcompact (i : Fin m) : IsCompact (gamma '' Icc (l i) (r i)) :=
    isCompact_Icc.image kN
  choose K hK ccd hKU using fun i =>
    exists_compact_between (hcompact i) (e i).c3k (hsrc i)
  have htail (i : Fin m) : ∀ᶠ k in atTop, MapsTo (paths k) (Icc (l i) (r i)) (K i) := by
    obtain ⟨delta, hdelta, aby⟩ := (hcompact i).exists_cthickening_subset_open
      isOpen_interior (ccd i)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim' delta hdelta] with k hk
    intro s hs
    have hsab : s ∈ Icc a b := ⟨(hp i).1.trans hs.1, hs.2.trans (hp i).2.2.1⟩
    have iJ : paths k s ∈ Metric.cthickening delta (gamma '' Icc (l i) (r i)) := by
      exact Metric.mem_cthickening_of_dist_le (paths k s) (gamma s) delta _
        (mem_image_of_mem gamma hs) (by simpa only [dist_comm] using (hk s hsab).le)
    exact interior_subset (aby iJ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_all.mpr htail)
  refine ⟨m, t, e, l, r, K, N, hm, ht, hta, htb, ?_, hN⟩
  intro i
  obtain ⟨hal, hlr, hrb, hlt, htr, _, iJ⟩ := hp i
  exact ⟨hal, hlr, hrb, hlt, htr, hK i, ccd i, hKU i, iJ⟩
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
namespace PoincareMT.M08
export PoincareMT.acL (f0f)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynO (e : cvp G) {a b : ℝ} (hab : a ≤ b)
    (gamma : ℝ → G.Point) (kN : Ql gamma (Icc a b))
    (hsrc : MapsTo gamma (Icc a b) e.source)
    (w : M08.axc (Qa ℝ (Fin 3)) a b)
    (anz : ∀ s ∈ Icc a b,
      (e.lift (gamma s)).2.val = (e.lift (gamma a)).2.val + ∫ r in a..s, w r) :
    ∃ (alpha : ℕ → ℝ → G.jN.wA e.index)
      (d : ℕ → ℝ → Qa ℝ (Fin 3))
      (hd : ∀ k, MemLp (d k) 2 (volume.restrict (Icc a b)))
      (K : Set (G.jN.wA e.index)),
      Qf K ∧ MapsTo (fun s => (e.lift (gamma s)).2) (Icc a b) K ∧
      (∀ k, ContMDiff (𝓘(ℝ, ℝ)) (𝓡 3) ∞ (alpha k) ∧
        alpha k a = (e.lift (gamma a)).2 ∧ alpha k b = (e.lift (gamma b)).2 ∧
        (alpha k =ᶠ[𝓝 a] fun _ => (e.lift (gamma a)).2) ∧
        (alpha k =ᶠ[𝓝 b] fun _ => (e.lift (gamma b)).2) ∧
        (∀ s, s ≤ a → alpha k s = (e.lift (gamma a)).2) ∧
        (∀ s, b ≤ s → alpha k s = (e.lift (gamma b)).2) ∧
        MapsTo (alpha k) (Icc a b) K ∧
        ∀ s, HasDerivAt (fun r => (alpha k r).val) (d k s) s) ∧
      Qh alpha (fun s => (e.lift (gamma s)).2) atTop (Icc a b) ∧
      Tendsto (fun k => (hd k).toLp (d k)) atTop (𝓝 w) := by
  have ag1 : Ql (fun s => (e.lift (gamma s)).2) (Icc a b) :=
    e.smooth.continuousOn.snd.comp kN hsrc
  have lC : MapsTo (fun s => (e.lift (gamma s)).2) (Icc a b)
      (chartAt (Qa ℝ (Fin 3)) e.center).source := by
    rw [(G.jN.wA e.index).bAE]
    exact mapsTo_univ _ _
  have jU (s : ℝ) :
      extChartAt (𝓡 3) e.center (e.lift (gamma s)).2 = (e.lift (gamma s)).2.val := by
    rw [extChartAt_coe]
    rfl
  obtain ⟨alpha, d, hd, K, hK, _, ccd, aal, hlim, a6o⟩ :=
    M08.f0f hab e.center (fun s => (e.lift (gamma s)).2)
      ag1 lC w (by simpa only [jU] using anz)
  refine ⟨alpha, d, hd, K, hK, ccd, ?_, hlim, a6o⟩
  intro k
  obtain ⟨hsmooth, ha, hb, hga, hgb, hleft, hright, hmap, hderiv⟩ := aal k
  refine ⟨hsmooth, ha, hb, hga, hgb, hleft, hright, hmap, ?_⟩
  intro s
  convert hderiv s using 1
  ext r
  rw [Function.comp_apply, extChartAt_coe]
  rfl
theorem iBe (e : cvp G) (gamma : ℝ → G.Point)
    (T : ℝ) {C : Set ℝ} (hsrc : MapsTo gamma C e.source)
    (lB : ∀ s ∈ C, G.e9.rW (gamma s) = T - s ^ 2) :
    Qj (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (fun s => (e.lift (gamma s)).1) C := by
  apply k6.eQR (𝓘(ℝ, ℝ))
    (G.oZ.interval (G.jN.interval e.index))
  have heq (s : ℝ) (hs : s ∈ C) : (e.lift (gamma s)).1.val = T - s ^ 2 :=
    (e.clock (gamma s) (hsrc hs)).trans (lB s hs)
  exact ((contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn).congr heq
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT.M08
export PoincareMT.acL (axc)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (iBf)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (l97)
end PoincareMT.M08
namespace PoincareMT.M08
export PoincareMT.acL (jYL)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
  {T tau : ℝ} {x y : G.Point}
theorem ynJ {iota : Type*} [Finite iota]
    (e : iota → cvp G) (a b : iota → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, b i ≤ Real.sqrt tau) (hab : ∀ i, a i ≤ b i)
    (K : iota → Set G.Point) (hK : ∀ i, Qf (K i))
    (hKU : ∀ i, K i ⊆ (e i).source)
    (p : ℕ → zH G T 0 tau x y) (gamma : ℝ → G.Point)
    (arf : ∀ i k, MapsTo (fun s => (p k).curve (s ^ 2)) (Icc (a i) (b i)) (K i))
    (kN : ∀ i, MapsTo gamma (Icc (a i) (b i)) (K i))
    (hpoint : ∀ i s, s ∈ Icc (a i) (b i) →
      Tendsto (fun k => (p k).curve (s ^ 2)) atTop (𝓝 (gamma s)))
    {D : ℝ} (zQ : ∀ k,
      IntervalIntegrable (k6.aFz (p k)) volume 0 (Real.sqrt tau) ∧
      (∫ s in 0..Real.sqrt tau, k6.aFz (p k) s) ≤ D) :
    ∃ (v : ∀ i, ℕ → M08.axc (Qa ℝ (Fin 3)) (a i) (b i))
      (w : ∀ i, M08.axc (Qa ℝ (Fin 3)) (a i) (b i))
      (B : iota → ℝ) (phi : ℕ → ℕ), StrictMono phi ∧
      (∀ i k, ‖v i k‖ ≤ B i ∧
        (v i k : ℝ → Qa ℝ (Fin 3)) =ᵐ[volume.restrict (Icc (a i) (b i))]
          deriv (fun s => ((e i).lift ((p k).curve (s ^ 2))).2.val)) ∧
      (∀ i, ‖w i‖ ≤ B i) ∧
      (∀ i s, s ∈ Icc (a i) (b i) →
        ((e i).lift (gamma s)).2.val = ((e i).lift (gamma (a i))).2.val +
          ∫ r in a i..s, w i r) ∧
      ∀ i, ∀ l : M08.axc (Qa ℝ (Fin 3)) (a i) (b i) →L[ℝ] ℝ,
        Tendsto (fun k => l (v i (phi k))) atTop (𝓝 (l (w i))) := by
  classical
  let : Fintype iota := Fintype.ofFinite iota
  choose c hc dzW using fun i => ynK
    (e i).index (e i).lift (e i).center (e i).smooth (e i).right_inv (hK i) (hKU i)
  choose hLp ckJ using fun i k => dzW i (p k) (ha i) (hb i) (hab i)
    (zQ k).1 (zQ k).2 (fun s hs => arf i k hs)
  let v : ∀ i, ℕ → M08.axc (Qa ℝ (Fin 3)) (a i) (b i) :=
    fun i k => (hLp i k).toLp (deriv (fun s => ((e i).lift ((p k).curve (s ^ 2))).2.val))
  let : Fact ((2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) := ⟨by norm_num⟩
  let (i : iota) : TopologicalSpace.SeparableSpace
      (M08.axc (Qa ℝ (Fin 3)) (a i) (b i)) := inferInstance
  obtain ⟨phi, jw, w, aaj⟩ := M08.iBf v
    (fun i => Real.sqrt ((c i)⁻¹ * D)) ckJ
  refine ⟨v, w, (fun i => Real.sqrt ((c i)⁻¹ * D)), phi, jw,
    (fun i k => ⟨ckJ i k, (hLp i k).coeFn_toLp⟩),
    (fun i => (aaj i).1), ?_, fun i => (aaj i).2⟩
  intro i s hs
  apply M08.l97
    (fun k r => ((e i).lift ((p (phi k)).curve (r ^ 2))).2.val)
    (fun r => ((e i).lift (gamma r)).2.val) (fun k => v i (phi k)) (w i)
    _ _ (aaj i).2 hs
  · intro k r hr
    have l7 := ynL (e i).index (e i).lift
      (p (phi k)) (e i).smooth (ha i) (hb i)
      (fun t ht => hKU i (arf i (phi k) ht))
    exact M08.jYL l7.1 l7.2 (hLp i (phi k)) hr
  · intro r hr
    have jU : Ql (fun q : G.Point => ((e i).lift q).2.val) (e i).source :=
      continuous_subtype_val.comp_continuousOn (e i).smooth.continuousOn.snd
    exact ((jU.continuousAt ((e i).c3k.mem_nhds
      (hKU i (kN i hr)))).tendsto.comp (hpoint i r hr)).comp jw.tendsto_atTop
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO} {G : wN 3 X time I}
theorem ynE {iota : Type*} [Finite iota] [Nonempty iota]
    (A : Set ℝ) (C : iota → Set ℝ) (hC : ∀ i, IsClosed (C i))
    (hcover : ∀ s ∈ A, ∃ i, s ∈ C i) (f : iota → ℝ → G.Point)
    (hf : ∀ i s, s ∈ A → s ∈ C i →
      ContMDiffWithinAt (𝓘(ℝ, ℝ)) (gI 3) ∞ (f i) A s)
    (lV : ∀ i j s, s ∈ A → s ∈ C i → s ∈ C j →
      f i =ᶠ[𝓝[A] s] f j) :
    ∃ g : ℝ → G.Point, Qj (𝓘(ℝ, ℝ)) (gI 3) ∞ g A ∧
      (∀ i, EqOn g (f i) (A ∩ C i)) ∧
      ∀ i s, s ∈ A → s ∈ C i → g =ᶠ[𝓝[A] s] f i := by
  classical
  let pick (s : ℝ) : iota := if hs : s ∈ A then Classical.choose (hcover s hs)
    else Classical.choice inferInstance
  have bmn (s : ℝ) (hs : s ∈ A) : s ∈ C (pick s) := by
    simpa only [pick, dif_pos hs] using Classical.choose_spec (hcover s hs)
  let g := fun s => f (pick s) s
  have acP (i : iota) (s : ℝ) (hs : s ∈ A) (hsi : s ∈ C i) :
      g =ᶠ[𝓝[A] s] f i := by
    have aqP (j : iota) : ∀ᶠ r in 𝓝[A] s, r ∈ C j → f j r = f i r := by
      by_cases hsj : s ∈ C j
      · filter_upwards [lV j i s hs hsj hsi] with r hr
        exact fun _ => hr
      · filter_upwards [nhdsWithin_le_nhds ((hC j).isOpen_compl.mem_nhds hsj)] with r hr
        exact fun hmem => False.elim (hr hmem)
    filter_upwards [Filter.eventually_all.mpr aqP, self_mem_nhdsWithin] with r hr hra
    exact hr (pick r) (bmn r hra)
  refine ⟨g, ?_, ?_, acP⟩
  · intro s hs
    exact (hf (pick s) s hs (bmn s hs)).congr_of_eventuallyEq_of_mem
      (acP (pick s) s hs (bmn s hs)) hs
  · intro i s hs
    exact (acP i s hs.1 hs.2).eq_of_nhdsWithin hs.1
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
theorem yi0
    (P : aBn.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {nO cutoff rho : ℝ} (akr : nO ≤ p.r (Fin.last p.i)) (jD : 0 < rho)
    (params : dqM S p rho)
    (aix : cutoff ≤ bwj p.setup.epsilon params.c (rho / 2))
    {F : kW.{u}} {O : adG F}
    (inputs : a4C p nO cutoff F O)
    (D : bcN F O) (H : ccb D) (aao : rho ≤ D.radius)
    (caps : cCv p O inputs.old params.A params.eta params.theta)
    (mo : ∀ tau, 0 < tau → tau ≤ D.time - wO (p.i - 1) →
      ∀ y, ∀ path : zH H.e9.geometry.toacL D.time 0 tau
        ((H.e9.geometry.ag2 D.time).identification H.center).val y,
      ag5 H.e9.geometry.toacL path < aPZ p →
        (∫ s in 0..tau, Real.sqrt s * bwk path s) ≤ ddE p) :
    ∀ t ∈ Ico (wO (p.i - 1)) D.time, t ∈ F.lG →
      ∃ K : Set H.e9.history.generalized.point, Qf K ∧
        (∀ v ∈ dFe H.e9.geometry.toacL D.time
          (wO (p.i - 1))
          ((H.e9.geometry.ag2 D.time).identification H.center).val
          (aPZ p), v.1 = t → v ∈ K) ∧
        ∃ N : Set H.e9.history.generalized.point, Qf N ∧
          ∃ delta : ℝ, 0 < delta ∧
            ∀ v ∈ dFe H.e9.geometry.toacL D.time
              (wO (p.i - 1))
              ((H.e9.geometry.ag2 D.time).identification H.center).val
              (aPZ p), v.1 ∈ Icc t (t + delta) → v ∈ N := by
  classical
  let P44 : aqZ.{u} :=
    { curvature := P.m04, a4h := P.m13.a4h }
  obtain ⟨safe⟩ := yiz P P44 D H inputs.amQ jD aao
    params.cvc params.jUU params.l0S
  have ko : Icc 0 D.time ⊆ H.e9.history.generalized.interval := by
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
  intro t ht hT
  have ht0 : 0 ≤ t := F.ao7 (F.aiI hT)
  have htime : t ∈ H.e9.history.generalized.interval := ko ⟨ht0, ht.2.le⟩
  have cnO : t ∈ abg O := ⟨ht0, ht.2.trans D.agF.2⟩
  have hn : Nonempty (F.slice t).carrier := D.window.cm9 t ⟨ht0, ht.2.le⟩
  let : CompactSpace (F.slice t).carrier :=
    isCompact_univ_iff.mp (F.aLV t (F.aiI hT))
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
  have ixh (i : Fin (F.event t hT).w6) :
      ∃ Q : cvd H.e9.geometry (F.slice t) (F.metric t)
        ((F.event t hT).caps i).tip t D.time params.A (F.parameters.h t)
        params.c params.mu params.theta,
          Nonempty (ddF H.e9.history Q) := by
    apply yi1 H.e9.history H.e9.geometry
      P.m13 (O.aUS inputs.old.alW) hT i ht.2 D.agF.2
      lX ko
    · intro J U e initial comparison hzero s hs hst x hx v
      exact params.jUH F z5 _ oq t J U e initial.chart comparison
        hzero s hs hst x hx v
    · intro J U e initial comparison s hs hst x hx
      exact params.gIg F z5 _ oq t hT hn i J U e initial comparison
        hh s hs hst x hx
    · exact caps t hT cnO ht.1 i
  choose Q hQ using ixh
  let origin := fun i => Classical.choice (hQ i)
  let Z := dFe H.e9.geometry.toacL D.time
    (wO (p.i - 1))
    ((H.e9.geometry.ag2 D.time).identification H.center).val
    (aPZ p)
  have kO : ∀ v ∈ Z, ∀ i, v ∉ (Q i).gIj := by
    rintro v ⟨tau, kB, hbound, y, path, afT, b, hb, rfl⟩ i ⟨w, hi, aBW, heq⟩
    have aed := mo tau kB hbound y path afT
    have hscalar := safe.iw8 P.m12 jD params.ixi path aed
    exact (Q i).l0s P.m12 params.cJD params.A_pos hh
      params.c_pos params.theta_one (exv p).le params.cvc
      params.fYg params.fYh bCO path hscalar aed hb
      w hi aBW heq.symm
  have ahL : ∀ y : (H.e9.history.generalized.slice t).carrier,
      (⟨t, y⟩ : H.e9.history.generalized.point) ∈ Z →
        H.e9.history.history.forward t htime y ∈
          fYi F t hT (params.A / 2) := by
    intro y hy hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    obtain ⟨tau, kB, hbound, z, path, afT, b, hb, heq⟩ := hy
    have aed := mo tau kB hbound z path afT
    have hscalar := safe.iw8 P.m12 jD params.ixi path aed
    have lB : D.time - b = t := by
      have abf := path.ay6 b hb
      change (path.curve b).1 = D.time - b at abf
      exact abf.symm.trans (congrArg Sigma.fst heq)
    have hbpos : 0 < b := by linarith [ht.2]
    have hi' : H.e9.history.history.forward t htime y ∈
        (F.metric t).ball ((F.event t hT).caps i).tip (params.A * F.parameters.h t / 2) := by
      have hrad : params.A / 2 * F.parameters.h t = params.A * F.parameters.h t / 2 := by
        ring
      simpa only [hrad] using hi
    exact (origin i).pLU H.e9.history (Q i) P.m12
      params.cJD params.A_pos hh params.c_pos params.theta_one
      (exv p).le params.cvc params.fYg
      params.fYh bCO path hscalar aed ⟨hbpos, hb.2⟩ lB htime y hi' heq
  obtain ⟨hK, l7⟩ := jUI F t hT adr
  obtain ⟨hcompact, w7⟩ :=
    l0t H.e9.history htime hK l7
  refine ⟨_, hcompact, ?_, ?_⟩
  · rintro ⟨s, y⟩ hv lB
    change s = t at lB
    subst s
    exact w7 y (ahL y hv)
  · exact l0u H.e9.history H.e9.geometry
      hT ht.2 ko adr Q origin kO ahL
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w5p {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (hzero : (0 : ℝ) ∈ I) (htime : a + 0 / Q ∈ J)
    (q : C.carrier) {p : V}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) :
    let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
    let y := f ((extChartAt (𝓡 3) q).symm p)
    ∃ (g : RiemannianMetric 3 V) (D : aO g),
      (∀ᶠ z in 𝓝 p, ∀ i j : Fin 3,
        g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
            bGk F C a Q f q i j (0, z)) ∧
      D.aF p = (F.connection a).aF y / Q ∧
      aje g D p =
        aje (F.metric a) (F.connection a) y / (Q * Real.sqrt Q) ∧
      D.laplacian D.aF p + 2 * D.z6 p =
        ((F.connection a).laplacian (F.connection a).aF y +
          2 * (F.connection a).z6 y) / Q ^ 2 := by
  let c := extChartAt (𝓡 3) q
  let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
  let phi := dqj F e hU 0 hzero htime
  let W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hf (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
    phi.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hz.2)
  have hc (z : V) (hz : z ∈ W) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz.1)
  have hi (z : V) (hz : z ∈ W) :
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z).IsInvertible := by
    have hfi : (mfderiv (𝓡 3) (𝓡 3) f (c.symm z)).IsInvertible :=
      let hlocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
        ⟨phi, hz.2, fun _ _ => rfl⟩
      ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hci : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hz.1
    rw [mfderiv_comp z ((hf z hz).mdifferentiableAt (by simp))
      ((hc z hz).mdifferentiableAt (by simp))]
    exact hfi.comp hci
  obtain ⟨g, D, hcoeff, hscalar, oR, aoC⟩ := w5q
    (F.metric a) (F.connection a) Q e.iO (f ∘ c.symm) hW ⟨hp, hpU⟩
    (fun z hz => (hf z hz).comp z (hc z hz)) hi
  refine ⟨g, D, ?_, hscalar, oR, aoC⟩
  filter_upwards [hcoeff, hW.mem_nhds ⟨hp, hpU⟩] with z hz hzW i j
  have heq := congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ =>
    B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) hz
  have nT := ewH F C a Q f q i j
    (0, z) hzW.1 (hf z hzW)
  simp only [zero_div, add_zero] at nT
  exact heq.trans nT.symm
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem w6T
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (q : M) {p : Qa ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    {v : Qa ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < g.c7 (extChartAt (𝓡 3) q).symm p v v := by
  apply g.pos
  intro hzero
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hp
  have hleft := congrArg
    (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => A v) hcomp
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hleft
  have hmap := congrArg (fun w : Qa ℝ (Fin 3) =>
    mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q)
      ((extChartAt (𝓡 3) q).symm p) w) hzero
  exact hv (hleft.symm.trans (hmap.trans (map_zero _)))
theorem w6U (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ p ∈ K, ∀ v : EuclideanSpace ℝ (Fin 3),
      |(afJ P E t x ht hR).scale (L.subsequence k) *
        (E.flow.metric (t (L.subsequence k))).c7
          ((fun y => ((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) ∘
            (extChartAt (𝓡 3) q).symm) p v v -
        (L.limit.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm p v v| ≤
      eta * (L.limit.flow.metric 0).c7
        (extChartAt (𝓡 3) q).symm p v v := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let G := (L.limit.flow.metric 0).c7 (extChartAt (𝓡 3) q).symm
  have w6V : ContinuousOn G K :=
    ((L.limit.flow.metric 0).apf q).continuousOn.mono
      (fun _ hp => (hKU hp).1)
  obtain ⟨c, _, hc, _, hG⟩ := Proofs.M03.fI5 hK w6V
    (fun p hp _ hv => w6T (L.limit.flow.metric 0) q (hKU hp).1 hv)
  have hdelta : 0 < eta * c / 3 := div_pos (mul_pos jh hc) (by norm_num)
  obtain ⟨N, hjN, hN⟩ := gGx P E t x ht hR L q j 0
    K hK hKU (eta * c / 3) hdelta
  refine ⟨N, hjN, ?_⟩
  intro k hk p hp v
  let Q := (afJ P E t x ht hR).scale (L.subsequence k)
  have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let f : L.limit.rS.carrier → cZ :=
    fun y => ((L.embedding k).forward 0 hzero y).val
  let B := Q • (E.flow.metric (t (L.subsequence k))).c7
    (f ∘ (extChartAt (𝓡 3) q).symm) p
  have hpoint := L.exhaustion.avu (hjN.trans hk) (hKU hp).2
  have htime := ((L.embedding k).forward 0 hzero L.limit.base).property
  have hf : ContMDiffAt (𝓡 3) (𝓡 3) ∞ f ((extChartAt (𝓡 3) q).symm p) :=
    ((ase htime).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)).contMDiffAt
        ((L.exhaustion.ak0 k).mem_nhds hpoint)
  have hcomp (a b : Fin 3) :
      |(B - G p) (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)| ≤ eta * c / 3 := by
    have he := hN k hk a b p hp
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at he
    have hco := ewH E.flow.base.flow
      L.limit.rS (t (L.subsequence k)) Q f q a b (0, p) (hKU hp).1 hf
    simp only [zero_div, add_zero] at hco
    exact (congrArg (fun z => |z - G p (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b)|) hco).symm.trans_le he.le
  have zL := lN.itS (B - G p) hdelta.le hcomp v
  have oq := mul_le_mul_of_nonneg_left (hG p hp v).1 jh.le
  change |B v v - G p v v| ≤ eta * G p v v
  change |B v v - G p v v| ≤ 3 * (eta * c / 3) * ‖v‖ ^ 2 at zL
  nlinarith
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem jRo
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] (g : RiemannianMetric 3 M) (D : aO g)
    (Q : ℝ) (hQ : 0 < Q) (f : Qa ℝ (Fin 3) → M)
    {U : Set (Qa ℝ (Fin 3))} (hU : IsOpen U)
    {p : Qa ℝ (Fin 3)} (hp : p ∈ U)
    (hf : ∀ z ∈ U, ContMDiffAt (𝓡 3) (𝓡 3) ∞ f z)
    (hi : ∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible) :
    ∃ (g' : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D' : aO g'),
      (∀ᶠ z in 𝓝 p, g'.jd z = Q • g.c7 f z) ∧
      D'.aF p = D.aF (f p) / Q := by
  let G : RiemannianMetric 3 M := M13.ado g Q hQ
  let DG := M13.aol D Q hQ
  obtain ⟨g', D', V, hVo, hpV, _, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp (G.c7 f)
      (fun z hz => (G.aii (hf z hz)).contDiffWithinAt)
      (fun z _ v w => G.symm (f z) _ _)
      (fun z hz v hv => by
        apply G.pos (f z)
        intro heq
        apply hv
        apply (hi z hz).injective
        exact heq.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) f z)).symm)
  have d7 : ∀ᶠ z in 𝓝 p, ∀ v w : Qa ℝ (Fin 3),
      g'.inner z v w = G.inner (f z) (mfderiv (𝓡 3) (𝓡 3) f z v)
        (mfderiv (𝓡 3) (𝓡 3) f z w) := by
    filter_upwards [hVo.mem_nhds hpV] with z hz v w
    exact congrArg (fun B : Qa ℝ (Fin 3) →L[ℝ]
      Qa ℝ (Fin 3) →L[ℝ] ℝ => B v w) (hcoeff z hz)
  refine ⟨g', D', ?_, ?_⟩
  · filter_upwards [hVo.mem_nhds hpV] with z hz
    exact hcoeff z hz
  · have hscalar := jQ7 D' DG (hf p hp)
      (Filter.mem_of_superset (hU.mem_nhds hp) (fun z hz => hi z hz)) d7
    have jg := M13.bgV g G
      (Diffeomorph.refl (𝓡 3) M ∞) Q hQ (M13.aNS g Q hQ) D DG (f p)
    exact hscalar.trans jg
private theorem pzl {J : Set ℝ}
    (F : bY 3 cZ J)
    {C : l5} {a Q : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : abI (aNe F) C a Q I U)
    (hU : IsOpen U) (hzero : (0 : ℝ) ∈ I) (htime : a + 0 / Q ∈ J)
    (q : C.carrier) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (hpU : (extChartAt (𝓡 3) q).symm p ∈ U) :
    let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
    ∃ (g : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) (D : aO g),
      (∀ᶠ z in 𝓝 p, ∀ i j : Fin 3,
        g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) =
            bGk F C a Q f q i j (0, z)) ∧
      D.aF p = (F.connection a).aF
        (f ((extChartAt (𝓡 3) q).symm p)) / Q := by
  let c := extChartAt (𝓡 3) q
  let f : C.carrier → cZ := fun z => (e.forward 0 hzero z).val
  let phi := dqj F e hU 0 hzero htime
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm q).isOpen_inter_preimage
    (isOpen_extChartAt_target q) hU
  have hf (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ V) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
    phi.contMDiffOn_toFun.contMDiffAt (hU.mem_nhds hz.2)
  have hc (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ V) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds hz.1)
  have hi (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ V) :
      (mfderiv (𝓡 3) (𝓡 3) (f ∘ c.symm) z).IsInvertible := by
    have hfi : (mfderiv (𝓡 3) (𝓡 3) f (c.symm z)).IsInvertible :=
      let hlocal : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (c.symm z) :=
        ⟨phi, hz.2, fun _ _ => rfl⟩
      ⟨hlocal.mfderivToContinuousLinearEquiv (by simp), rfl⟩
    have hci : (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm hz.1
    rw [mfderiv_comp z ((hf z hz).mdifferentiableAt (by simp))
      ((hc z hz).mdifferentiableAt (by simp))]
    exact hfi.comp hci
  obtain ⟨g, D, hcoeff, hscalar⟩ := jRo
    (F.metric a) (F.connection a) Q e.iO (f ∘ c.symm) hV ⟨hp, hpU⟩
    (fun z hz => (hf z hz).comp z (hc z hz)) hi
  refine ⟨g, D, ?_, hscalar⟩
  filter_upwards [hcoeff, hV.mem_nhds ⟨hp, hpU⟩] with z hz hzV i j
  have heq := congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => B (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) hz
  have nT := ewH F C a Q f q i j
    (0, z) hzV.1 (hf z hzV)
  simp only [zero_div, add_zero] at nT
  exact heq.trans nT.symm
private theorem pzm
    (g : RiemannianMetric 3 (Qa ℝ (Fin 3))) (D : aO g)
    (p : Qa ℝ (Fin 3)) :
    ∃ gd : Σ g' : RiemannianMetric 3 (Qa ℝ (Fin 3)), aO g',
      gd.2.aF 0 = D.aF p ∧
      ∀ (r : ℕ) (a b : Fin 3),
        iteratedFDeriv ℝ r (fun z => gd.1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0 =
        iteratedFDeriv ℝ r (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) p := by
  let f : Qa ℝ (Fin 3) → Qa ℝ (Fin 3) := fun z => z + p
  have hd (z : Qa ℝ (Fin 3)) :
      mfderiv (𝓡 3) (𝓡 3) f z = ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id z).add_const p).fderiv
  obtain ⟨g', D', hcoeff, hscalar⟩ := jRo g D 1 zero_lt_one f
    isOpen_univ (mem_univ (0 : Qa ℝ (Fin 3)))
    (fun z _ => (contDiffAt_id.add contDiffAt_const).contMDiffAt)
    (fun z _ => by rw [hd]; exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩)
  refine ⟨⟨g', D'⟩, ?_, ?_⟩
  · simpa only [f, zero_add, div_one] using hscalar
  · intro r a b
    have heq : (fun z => g'.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 0]
        (fun z => g.inner (z + p) (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
      filter_upwards [hcoeff] with z hz
      have he := congrArg (fun B : Qa ℝ (Fin 3) →L[ℝ]
        Qa ℝ (Fin 3) →L[ℝ] ℝ => B (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
      change g'.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b) = 1 * g.inner (f z)
          (mfderiv (𝓡 3) (𝓡 3) f z (EuclideanSpace.basisFun (Fin 3) ℝ a))
          (mfderiv (𝓡 3) (𝓡 3) f z (EuclideanSpace.basisFun (Fin 3) ℝ b)) at he
      rw [one_mul] at he
      exact he.trans (congrArg₂ (fun v w : Qa ℝ (Fin 3) => g.inner (z + p) v w)
        (congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) =>
          A (EuclideanSpace.basisFun (Fin 3) ℝ a)) (hd z))
        (congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) =>
          A (EuclideanSpace.basisFun (Fin 3) ℝ b)) (hd z)))
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).trans
      (by simpa only [zero_add] using (iteratedFDeriv_comp_add_right (𝕜 := ℝ)
        (f := fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) r p 0))
private theorem w6Y
    {aa1 : ℕ → RiemannianMetric 3 (Qa ℝ (Fin 3))}
    {g : RiemannianMetric 3 (Qa ℝ (Fin 3))}
    (aiq : ∀ k, aO (aa1 k)) (D : aO g)
    (adQ : ℕ → Qa ℝ (Fin 3)) (p : Qa ℝ (Fin 3))
    (nQ : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ r
        (fun z => (aa1 k).inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r (fun z => g.inner z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) p))) :
    Tendsto (fun k => (aiq k).aF (adQ k)) atTop (𝓝 (D.aF p)) := by
  choose gs hgs hjs using fun k => pzm (aa1 k) (aiq k) (adQ k)
  obtain ⟨gd, hgd, hjd⟩ := pzm g D p
  have h := lSc (fun k => (gs k).2) gd.2 0
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (by
      intro r hr a b
      simp only [OrthonormalBasis.coe_toBasis, hjs, hjd]
      exact nQ r hr a b)
  simpa only [hgs, hgd] using h
theorem pzn (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) (y : L.limit.rS.carrier) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    Tendsto (fun k => (E.flow.connection (t (L.subsequence k))).aF
      (((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) /
          (afJ P E t x ht hR).scale (L.subsequence k))
      atTop (𝓝 ((L.limit.flow.connection 0).aF y)) := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from y)
  let p := c y
  have hp : p ∈ c.target := mem_extChartAt_target y
  have hcp : c.symm p = y := c.left_inv (mem_extChartAt_source y)
  have hc (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞)
      (show L.limit.carrier.carrier from y)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from y)).mem_nhds hz)
  obtain ⟨g, D, hcoeff, hscalar⟩ := jRo
    (L.limit.flow.metric 0) (L.limit.flow.connection 0) 1 zero_lt_one c.symm
    (isOpen_extChartAt_target y) hp hc (fun z hz => by
      have hi := isInvertible_mfderivWithin_extChartAt_symm
        (x := (show L.limit.carrier.carrier from y)) hz
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using hi)
  have hcover : y ∈ ⋃ j, L.exhaustion.space j :=
    (congrArg (fun U : Set L.limit.rS.carrier => y ∈ U)
      L.exhaustion.bDj).mpr (mem_univ y)
  obtain ⟨j, hyj⟩ := mem_iUnion.mp hcover
  let B (k : ℕ) (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      (fun w => ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ w).val) y a b (0, z)
  let H (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :=
    d5.ahT L.limit.carrier y
      (fun s w v u => (L.limit.flow.metric s).inner w v u) a b (0, z)
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g' : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), aO g',
        (∀ᶠ z in 𝓝 p, ∀ a b : Fin 3,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) = B k a b z) ∧
        gd.2.aF p = (E.flow.connection (t (L.subsequence k))).aF
          (((L.embedding k).forward 0
            ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) /
              (afJ P E t x ht hR).scale (L.subsequence k) := by
    filter_upwards [eventually_ge_atTop j] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time k) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
    obtain ⟨gk, Dk, hco, hsc⟩ := pzl E.flow.base.flow
      (L.embedding k) (L.exhaustion.ak0 k) hzero
      ((L.embedding k).forward 0 hzero L.limit.base).property y hp
      (hcp.symm ▸ L.exhaustion.avu hk hyj)
    refine ⟨⟨gk, Dk⟩, hco, ?_⟩
    exact hsc.trans (congrArg (fun z : L.limit.rS.carrier =>
      (E.flow.connection (t (L.subsequence k))).aF
        (((L.embedding k).forward 0 hzero z).val) /
          (afJ P E t x ht hR).scale (L.subsequence k)) hcp)
  obtain ⟨gd, hgd⟩ := hreal.choice
  have eUt (a b : Fin 3) :
      (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] H a b := by
    filter_upwards [hcoeff] with z hz
    have heq := congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => B (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
    change g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b) =
        (L.limit.flow.metric 0).c7 c.symm z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
    simpa only [one_smul] using heq
  have hsc := lSc (fun k => (gd k).2) D p
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (by
      intro r _ a b
      simp only [OrthonormalBasis.coe_toBasis]
      rw [(eUt a b).iteratedFDeriv ℝ r |>.self_of_nhds]
      have nQ : Tendsto (fun k => iteratedFDeriv ℝ r (B k a b) p) atTop
          (𝓝 (iteratedFDeriv ℝ r (H a b) p)) := by
        apply Metric.tendsto_atTop.mpr
        intro eta jh
        obtain ⟨N, _, hN⟩ := gGx P E t x ht hR L y
          j r {p} isCompact_singleton (fun z hz => by
            have hzp : z = p := hz
            subst z
            exact ⟨hp, hcp.symm ▸ hyj⟩) eta jh
        exact ⟨N, fun k hk => by
          simpa only [dist_eq_norm] using hN k hk a b p (mem_singleton p)⟩
      apply nQ.congr'
      filter_upwards [hgd] with k hk
      have heq : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] B k a b :=
        hk.1.mono (fun z hz => hz a b)
      exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm)
  have bFM : D.aF p = (L.limit.flow.connection 0).aF y := by
    simpa only [div_one, hcp] using hscalar
  rw [bFM] at hsc
  exact hsc.congr' (hgd.mono (fun _ hk => hk.2))
theorem w6k (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (adQ : ℕ → EuclideanSpace ℝ (Fin 3)) (cfy : ∀ k, adQ k ∈ K)
    (p : EuclideanSpace ℝ (Fin 3)) (hp : p ∈ K) (dlV : Tendsto adQ atTop (𝓝 p)) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    Tendsto (fun k => (E.flow.connection (t (L.subsequence (sigma k)))).aF
      (((L.embedding (sigma k)).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
          ((extChartAt (𝓡 3) q).symm (adQ k))).val) /
            (afJ P E t x ht hR).scale (L.subsequence (sigma k)))
      atTop (𝓝 ((L.limit.flow.connection 0).aF
        ((extChartAt (𝓡 3) q).symm p))) := by
  classical
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  let c := extChartAt (𝓡 3) (show L.limit.carrier.carrier from q)
  have hc (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ c.target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ c.symm z :=
    (contMDiffOn_extChartAt_symm (n := ∞)
      (show L.limit.carrier.carrier from q)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds hz)
  have ewL : p ∈ c.target := (hKU hp).1
  have hci (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ c.target) :
      (mfderiv (𝓡 3) (𝓡 3) c.symm z).IsInvertible := by
      have hi := isInvertible_mfderivWithin_extChartAt_symm
        (I := 𝓡 3) (x := (show L.limit.carrier.carrier from q)) hz
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using hi
  obtain ⟨g, D, hcoeff, hscalar⟩ := jRo
    (L.limit.flow.metric 0) (L.limit.flow.connection 0) 1 zero_lt_one c.symm
    (isOpen_extChartAt_target (show L.limit.carrier.carrier from q)) ewL hc hci
  let B (k : ℕ) (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      (fun w => ((L.embedding k).forward 0
        ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ w).val) q a b (0, z)
  let H (a b : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :=
    (L.limit.flow.metric 0).c7 c.symm z
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
  have hreal : ∀ᶠ k : ℕ in atTop,
      ∃ gd : Σ g' : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3)), aO g',
        (∀ᶠ z in 𝓝 (adQ k), ∀ a b : Fin 3,
          gd.1.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
            (EuclideanSpace.basisFun (Fin 3) ℝ b) = B (sigma k) a b z) ∧
        gd.2.aF (adQ k) =
          (E.flow.connection (t (L.subsequence (sigma k)))).aF
            (((L.embedding (sigma k)).forward 0
              ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
                (c.symm (adQ k))).val) /
                  (afJ P E t x ht hR).scale (L.subsequence (sigma k)) := by
    filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
    obtain ⟨gk, Dk, hco, hsc⟩ := pzl E.flow.base.flow
      (L.embedding (sigma k)) (L.exhaustion.ak0 (sigma k)) hzero
      ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property q (hKU (cfy k)).1
      (L.exhaustion.avu hk (hKU (cfy k)).2)
    exact ⟨⟨gk, Dk⟩, hco, hsc⟩
  obtain ⟨gd, hgd⟩ := hreal.choice
  have eUt (a b : Fin 3) :
      (fun z => g.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 p] H a b := by
    filter_upwards [hcoeff] with z hz
    have heq := congrArg (fun B : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => B (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) hz
    change g.jd z (EuclideanSpace.basisFun (Fin 3) ℝ a)
      (EuclideanSpace.basisFun (Fin 3) ℝ b) =
        (L.limit.flow.metric 0).c7 c.symm z
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)
    simpa only [one_smul] using heq
  have hsc := w6Y (fun k => (gd k).2) D adQ p (by
    intro r _ a b
    rw [(eUt a b).iteratedFDeriv ℝ r |>.self_of_nhds]
    have zL : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro eta jh
      obtain ⟨N, _, hN⟩ := gGx P E t x ht hR L q
        j r K hK hKU eta jh
      filter_upwards [oO.eventually (eventually_ge_atTop N)] with k hk
      have hnk := hN (sigma k) hk a b (adQ k) (cfy k)
      change ‖iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k) -
        iteratedFDeriv ℝ r (H a b) (adQ k)‖ < eta at hnk
      simpa only [dist_zero_right] using hnk
    have d7 := ((L.limit.flow.metric 0).apf
      (show L.limit.carrier.carrier from q)).contDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3)
          (show L.limit.carrier.carrier from q)).mem_nhds (hKU hp).1)
    have fO := d7.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))
    have kJ : ContDiffAt ℝ ∞ (H a b) p := fO.clm_apply
      (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
    have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    have oq := (kJ.continuousAt_iteratedFDeriv hr).tendsto.comp dlV
    have nQ : Tendsto (fun k => iteratedFDeriv ℝ r (B (sigma k) a b) (adQ k)) atTop
        (𝓝 (iteratedFDeriv ℝ r (H a b) p)) := by
      simpa only [Function.comp_apply, sub_add_cancel, zero_add] using zL.add oq
    apply nQ.congr'
    filter_upwards [hgd] with k hk
    have heq : (fun z => (gd k).1.inner z (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) =ᶠ[𝓝 (adQ k)] B (sigma k) a b :=
      hk.1.mono (fun z hz => hz a b)
    exact ((heq.iteratedFDeriv ℝ r).self_of_nhds).symm)
  have bFM : D.aF p =
      (L.limit.flow.connection 0).aF (c.symm p) := by
    simpa only [div_one] using hscalar
  rw [bFM] at hsc
  exact hsc.congr' (hgd.mono (fun _ hk => hk.2))
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.ah5
theorem lSr {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    (gamma : ℝ → cZ)
    (kN : Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Icc 0 1))
    (himage : MapsTo gamma (Icc 0 1) N.carrier) :
    edist (N.inverse (gamma 0)).2 (N.inverse (gamma 1)).2 ≤
      2 * g.pathELength gamma 0 1 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : cZ → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hnorm (z : cZ) (v : Qc (𝓡 3) z) :
      ‖v‖ = g.cV z v := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  have hbound (z : cZ) (hz : z ∈ N.carrier) :
      ‖mvfderiv (𝓡 3) (fun y => (N.inverse y).2) z‖ₑ ≤ (2 : ℝ≥0∞) := by
    apply ContinuousLinearMap.opENorm_le_bound
    intro v
    have hb := ENNReal.ofReal_le_ofReal (N.w7E g he aZV hu lZ hz v)
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hb
    simpa only [← ofReal_norm, hnorm, Real.norm_eq_abs, ENNReal.ofReal_ofNat] using hb
  exact Poincare.eKT
    (M := cZ) (E := Qa ℝ (Fin 3)) (F := ℝ)
    (I := 𝓡 3) (f := fun y => (N.inverse y).2) (s := N.carrier) (K := (2 : ℝ≥0))
    (fun z hz => (N.itZ hz).of_le (by simp))
    (fun z hz => by exact hbound z hz) kN himage
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ah5
variable {length : ℝ} {center : cZ}
theorem fWq (N : ah5 length center)
    {a : ℝ} (ha : a < length) :
    N.coordinate '' (univ ×ˢ Icc (-a) a) ⊆ N.carrier := by
  rintro _ ⟨z, hz, rfl⟩
  rw [← N.baW]
  exact ⟨z, ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩, rfl⟩
theorem lSv (N : ah5 length center)
    {a : ℝ} (ha : a < length) :
    Qf (N.coordinate '' (univ ×ˢ Icc (-a) a)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.av5.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
theorem gGE (N : ah5 length center)
    {a : ℝ} (ha : a ≤ length) :
    IsOpen (N.coordinate '' (univ ×ˢ Ioo (-a) a)) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hdom : z ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  have hmem : N.coordinate z ∈ N.carrier :=
    N.baW ▸ mem_image_of_mem N.coordinate hdom
  have hinv := N.aZ1 hdom
  have hax : (N.inverse (N.coordinate z)).2 ∈ Ioo (-a) a := by
    simpa only [hinv] using hz.2
  have hcont := (N.itZ hmem).continuousAt
  filter_upwards [N.rO.mem_nhds hmem,
    hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds hax)] with y hy hiy
  exact ⟨N.inverse y, ⟨mem_univ _, hiy⟩, N.aZ2 hy⟩
theorem lSw (N : ah5 length center)
    {a : ℝ} (ha : a < length) {y : cZ}
    (hy : y ∈ N.coordinate '' (univ ×ˢ Icc (-a) a))
    (hout : y ∉ N.coordinate '' (univ ×ˢ Ioo (-a) a)) :
    |(N.inverse y).2| = a := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hdom : z ∈ univ ×ˢ Ioo (-length) length :=
    ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  rw [N.aZ1 hdom]
  apply le_antisymm (abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩)
  by_contra h
  have habs : |z.2| < a := lt_of_not_ge h
  have fLZ : z ∈ univ ×ˢ Ioo (-a) a := ⟨mem_univ _, abs_lt.mp habs⟩
  exact hout ⟨z, fLZ, rfl⟩
end PoincareMT.ah5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w77 {ι : Type*} {n : ℕ}
    (g : ι → RiemannianMetric 3 V) (p : ι → V)
    (hcomp : ∀ a b : Fin 3, akd n
      (fun i y => (g i).inner y (EuclideanSpace.basisFun (Fin 3) ℝ a)
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) p) :
    akd n (fun i => (g i).jd) p := by
  classical
  intro r hr
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let G := V →L[ℝ] V →L[ℝ] ℝ
  let ev (a b' : Fin 3) : G →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (b b')).comp
      (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (b a))
  let L : (V [×r]→L[ℝ] G) →ₗ[ℝ] (Fin 3 → Fin 3 → V [×r]→L[ℝ] ℝ) :=
    LinearMap.pi fun a => LinearMap.pi fun b' =>
      (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin r => V) G ℝ (ev a b')).toLinearMap
  have hL : Function.Injective L := by
    intro A B hAB
    apply ContinuousMultilinearMap.ext
    intro v
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro a
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro b'
    exact congrArg (fun f => f a b' v) hAB
  let : FiniteDimensional ℝ (V [×r]→L[ℝ] G) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨K, _, hanti⟩ := L.injective_iff_antilipschitz.mp hL
  choose C hC using fun ab : Fin 3 × Fin 3 => hcomp ab.1 ab.2 r hr
  let D := ∑ ab, max (C ab) 0
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  refine ⟨K * D, fun i => ?_⟩
  apply (hanti.le_mul_norm (map_zero L)
    (iteratedFDeriv ℝ r (g i).jd (p i))).trans
  apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hD).mpr
  intro b'
  have heq : L (iteratedFDeriv ℝ r (g i).jd (p i)) a b' =
      iteratedFDeriv ℝ r (fun y => (g i).inner y (b a) (b b')) (p i) := by
    ext v
    exact ((g i).eJF (p i) (b a) (b b') r v).symm
  rw [heq]
  exact (hC (a, b') i).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (a, b'))))
end PoincareMT.lN
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem w78 (N : d9 g) {ι : Type*}
    (q : ι → aZ) (s : ι → ℝ)
    (hs : ∀ i, s i ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (g' : ι → RiemannianMetric 3 V)
    (d7 : ∀ i, ∀ᶠ y in 𝓝 (lN.wP.symm (0, s i)),
      (g' i).jd y = N.scale⁻¹ ^ 2 •
        g.c7 (N.cO ∘ lN.ak1 (q i)) y) :
    lN.akd ⌊N.epsilon⁻¹⌋₊ (fun i => (g' i).jd)
      (fun i => lN.wP.symm (0, s i)) := by
  let p (i : ι) := lN.wP.symm (0, s i)
  let K : Set n6 := {0} ×ˢ Icc (-N.epsilon⁻¹) N.epsilon⁻¹
  have hK : Qf K := isCompact_singleton.prod isCompact_Icc
  have himage : Qf (lN.wP.symm '' K) :=
    hK.image lN.wP.symm.continuous
  have hp (i : ι) : p i ∈ lN.wP.symm '' K :=
    ⟨(0, s i), ⟨mem_singleton _, (hs i).1.le, (hs i).2.le⟩, rfl⟩
  have aj7 : lN.akd ⌊N.epsilon⁻¹⌋₊
      (fun _ : ι => lN.wP) p := by
    intro r _
    obtain ⟨C, hC⟩ := himage.exists_bound_of_continuousOn
      ((lN.wP.contDiff (n := ∞)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top (a := (r : ℕ∞)))).continuousOn
    exact ⟨C, fun i => hC (p i) (hp i)⟩
  apply lN.w77 g' p
  intro a b
  let B := fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w
  let A (i : ι) (y : n6) :=
    vh B (chartAt (Qa ℝ (Fin 2)) (q i)) y a b
  have hA : ∀ i, Qi ℝ ∞ (A i) (lN.wP (p i)) := by
    intro i
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using
      N.aj0.close.cGb (q i) (0, s i) (hs i) a b
  have hj : lN.akd ⌊N.epsilon⁻¹⌋₊ A
      (fun i => lN.wP (p i)) := by
    intro r hr
    obtain ⟨C, _, hC⟩ := lN.pzH
      N.aj0.close N.epsilon_pos r hr
    refine ⟨C, fun i => ?_⟩
    simpa only [p, ContinuousLinearEquiv.apply_symm_apply] using hC (q i) (s i) (hs i) a b
  apply (aj7.comp hj (fun _ => lN.wP.contDiff.contDiffAt) hA).congr
  intro i
  have hdom : ∀ᶠ y in 𝓝 (p i), (lN.wP y).2 ∈
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (isOpen_Ioo.preimage (continuous_snd.comp lN.wP.continuous)).mem_nhds
      (by simpa only [mem_preimage, Function.comp_apply, p,
        ContinuousLinearEquiv.apply_symm_apply] using hs i)
  filter_upwards [d7 i, hdom] with y hy hdy
  exact (N.pzE (q i) hdy a b).symm.trans
    (congrArg (fun C : V →L[ℝ] V →L[ℝ] ℝ =>
      C (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) hy.symm)
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.lN
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem w8a
    {M N : Type*} [Qb M] [Qd E3 M] [Qe (𝓡 3) ∞ M]
    [Qb N] [Qd E3 N] [Qe (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (F : M → N) (f : n6 → M) (q : M)
    (p v w : n6)
    (hp : f p ∈ (extChartAt (𝓡 3) q).source)
    (hF : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F (f p))
    (hf : ContMDiffAt 𝓘(ℝ, n6) (𝓡 3) ∞ f p) :
    g.inner (F (f p)) (mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ f) p v)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ f) p w) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        g.c7 (F ∘ (extChartAt (𝓡 3) q).symm) (extChartAt (𝓡 3) q (f p))
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) *
        (fderiv ℝ (extChartAt (𝓡 3) q ∘ f) p v) a *
        (fderiv ℝ (extChartAt (𝓡 3) q ∘ f) p w) b := by
  have hFd := mfderiv_comp p (hF.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hFv (z : n6) :
      mfderiv 𝓘(ℝ, n6) (𝓡 3) (F ∘ f) p z =
        mfderiv (𝓡 3) (𝓡 3) F (f p)
          (mfderiv 𝓘(ℝ, n6) (𝓡 3) f p z) :=
    congrArg (fun L : n6 →L[ℝ] E3 => L z) hFd
  let c := extChartAt (𝓡 3) q
  have hsource : f p ∈ (chartAt E3 q).source := by
    rwa [← extChartAt_source (I := 𝓡 3)]
  have hc := contMDiffAt_extChartAt' (I := 𝓡 3) (n := ∞) hsource
  have hd := mfderiv_comp p (hc.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  have d7 := g.jRn F q hp hF
    (mfderiv 𝓘(ℝ, n6) (𝓡 3) f p v)
    (mfderiv 𝓘(ℝ, n6) (𝓡 3) f p w)
  let A := g.c7 (F ∘ c.symm) (c (f p))
  let V := fderiv ℝ (c ∘ f) p v
  let W := fderiv ℝ (c ∘ f) p w
  have hv : mfderiv (𝓡 3) (𝓡 3) c (f p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) f p v) = V :=
    (congrArg (fun L : n6 →L[ℝ] E3 => L v) hd).symm
  have hw : mfderiv (𝓡 3) (𝓡 3) c (f p)
      (mfderiv 𝓘(ℝ, n6) (𝓡 3) f p w) = W :=
    (congrArg (fun L : n6 →L[ℝ] E3 => L w) hd).symm
  rw [hv, hw] at d7
  refine (congrArg₂ (fun v w : E3 => g.inner (F (f p)) v w) (hFv v) (hFv w)).trans
    (d7.symm.trans ?_)
  have he (z : E3) : ∑ a : Fin 3, z a • EuclideanSpace.basisFun (Fin 3) ℝ a = z := by
    simpa only [EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z
  change A V W = ∑ a : Fin 3, ∑ b : Fin 3,
    A (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) * V a * W b
  calc
    A V W = A (∑ a : Fin 3, V a • EuclideanSpace.basisFun (Fin 3) ℝ a)
      (∑ b : Fin 3, W b • EuclideanSpace.basisFun (Fin 3) ℝ b) := by rw [he, he]
    _ = _ := by
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
theorem jRs
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (g : RiemannianMetric 3 N) (F : M → N) (coordinate : e8 → M)
    (q : aZ) (c : M) (p : n6) (a b : Fin 3)
    (hp : coordinate ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm p.1, p.2) ∈
      (extChartAt (𝓡 3) c).source)
    (hF : ContMDiffAt (𝓡 3) (𝓡 3) ∞ F
      (coordinate ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm p.1, p.2)))
    (hc : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm p.1, p.2)) :
    let H : n6 → E3 := fun y =>
      extChartAt (𝓡 3) c (coordinate ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2))
    vh (oP g (F ∘ coordinate))
      (chartAt (EuclideanSpace ℝ (Fin 2)) q) p a b =
      ∑ i : Fin 3, ∑ j : Fin 3,
        g.c7 (F ∘ (extChartAt (𝓡 3) c).symm) (H p)
          (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) *
        (fderiv ℝ H p (oK a)) i *
        (fderiv ℝ H p (oK b)) j := by
  let K : n6 → e8 := fun y =>
    ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm y.1, y.2)
  have it4 : K = ak1 q ∘ wP.symm := by
    funext y
    simp only [K, ak1, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hK : ContMDiff 𝓘(ℝ, n6) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ K := by
    rw [it4]
    exact (chE q).comp wP.symm.contDiff.contMDiff
  have hKD (v : n6) :
      mfderiv 𝓘(ℝ, n6) ((𝓡 2).prod 𝓘(ℝ, ℝ)) K p v =
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm p.1 v.1, v.2) := by
    rw [it4, mfderiv_comp p ((chE q _).mdifferentiableAt (by simp))
      ((wP.symm.contDiff (n := ∞)).contDiffAt.contMDiffAt.mdifferentiableAt
        (by simp)),
      mfderiv_eq_fderiv, wP.symm.hasFDerivAt.fderiv]
    change mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (ak1 q)
      (wP.symm p) (wP.symm v) = _
    rw [dEI, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  have hcomp := mfderiv_comp p ((hF.comp (K p) hc).mdifferentiableAt (by simp))
    ((hK p).mdifferentiableAt (by simp))
  have hv (v : n6) :
      mfderiv 𝓘(ℝ, n6) (𝓡 3) ((F ∘ coordinate) ∘ K) p v =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (F ∘ coordinate) (K p)
          (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) q).symm p.1 v.1, v.2) :=
    (congrArg (fun L : n6 →L[ℝ] E3 => L v) hcomp).trans
      (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (F ∘ coordinate) (K p)) (hKD v))
  have hpair := congrArg₂ (fun v w : E3 => g.inner (F (coordinate (K p))) v w)
    (hv (oK a)).symm (hv (oK b)).symm
  exact hpair.trans (w8a g F (coordinate ∘ K) c p
    (oK a) (oK b) hp hF (hc.comp p (hK p)))
theorem w76
    (f : ℕ → n6 → E3) (f₀ : n6 → E3)
    (p : ℕ → n6) (p₀ v w : n6)
    (A : ℕ → E3 → Fin 3 → Fin 3 → ℝ) (r : ℕ)
    (hf₀ : Qi ℝ ∞ f₀ p₀)
    (hf : ∀ᶠ k in atTop, Qi ℝ ∞ (f k) (p k))
    (hA : ∀ a b : Fin 3, ∀ᶠ k in atTop,
      Qi ℝ ∞ (fun y => A k y a b) (f k (p k)))
    (aO6 : ∀ m ≤ r + 1, Tendsto (fun k => iteratedFDeriv ℝ m (f k) (p k)) atTop
      (𝓝 (iteratedFDeriv ℝ m f₀ p₀)))
    (dEK : ∀ m ≤ r, ∀ a b : Fin 3,
      Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k y a b) (f k (p k))) atTop (𝓝 0)) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
      ∑ a : Fin 3, ∑ b : Fin 3,
        A k (f k y) a b * (fderiv ℝ (f k) y v) a * (fderiv ℝ (f k) y w) b) (p k))
      atTop (𝓝 0) := by
  let V (f : n6 → E3) (v : n6) (a : Fin 3)
      (y : n6) := (fderiv ℝ f y v) a
  have hV (f : n6 → E3) (y : n6)
      (hf : Qi ℝ ∞ f y) (v : n6) (a : Fin 3) :
      Qi ℝ ∞ (V f v a) y :=
    (EuclideanSpace.proj a).contDiff.contDiffAt.comp y
      ((hf.fderiv_right (by simp)).clm_apply contDiffAt_const)
  have bE9 (m : ℕ) (hm : m ≤ r) (v : n6) (a : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ m (V (f k) v a) (p k)) atTop
        (𝓝 (iteratedFDeriv ℝ m (V f₀ v a) p₀)) := by
    apply pxA m (EuclideanSpace.proj a)
      ((hf₀.fderiv_right (by simp)).clm_apply contDiffAt_const)
      (hf.mono fun k hk => (hk.fderiv_right (by simp)).clm_apply contDiffAt_const)
    exact lQ8 m v hf₀ hf (aO6 (m + 1) (by omega))
  let H (k : ℕ) (a b : Fin 3) (y : n6) :=
    A k (f k y) a b * V (f k) v a y * V (f k) w b y
  have hH (a b : Fin 3) : ∀ᶠ k in atTop, Qi ℝ ∞ (H k a b) (p k) := by
    filter_upwards [hf, hA a b] with k hfk hAk
    exact ((hAk.comp (p k) hfk).mul (hV (f k) (p k) hfk v a)).mul
      (hV (f k) (p k) hfk w b)
  have hlim (a b : Fin 3) :
      Tendsto (fun k => iteratedFDeriv ℝ r (H k a b) (p k)) atTop (𝓝 0) := by
    have hcomp (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m (fun y => A k (f k y) a b) (p k))
          atTop (𝓝 0) := by
      have h := itu m hf₀
        (contDiffAt_const (c := (0 : ℝ))) hf (hA a b)
        (fun n hn => aO6 n (by omega))
        (fun n hn => by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using dEK n (by omega) a b)
      simpa only [Function.comp_def, iteratedFDeriv_fun_zero, Pi.zero_apply] using h
    have fO (m : ℕ) (hm : m ≤ r) :
        Tendsto (fun k => iteratedFDeriv ℝ m
          (fun y => A k (f k y) a b * V (f k) v a y) (p k)) atTop (𝓝 0) := by
      have h := fmc
        (f₀ := fun _ => (0 : ℝ)) (g₀ := V f₀ v a) m contDiffAt_const (hV f₀ p₀ hf₀ v a)
        ((hf.and (hA a b)).mono fun k hk => hk.2.comp (p k) hk.1)
        (hf.mono fun k hk => hV (f k) (p k) hk v a)
        (fun n hn => by
          simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using
            hcomp n (hn.trans hm))
        (fun n hn => bE9 n (hn.trans hm) v a)
      simpa only [zero_mul, iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using h
    have h := fmc
      (f₀ := fun _ => (0 : ℝ)) (g₀ := V f₀ w b) r contDiffAt_const (hV f₀ p₀ hf₀ w b)
      ((hf.and (hA a b)).mono fun k hk =>
        (hk.2.comp (p k) hk.1).mul (hV (f k) (p k) hk.1 v a))
      (hf.mono fun k hk => hV (f k) (p k) hk w b)
      (fun m hm => by
        simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using fO m hm)
      (fun m hm => bE9 m hm w b)
    simpa only [H, zero_mul, iteratedFDeriv_fun_zero, Pi.zero_apply, Function.comp_def] using h
  have hsum := tendsto_finsetSum Finset.univ (fun a _ =>
    tendsto_finsetSum Finset.univ (fun b _ => hlim a b))
  simp only [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  have bFk : ∀ᶠ k in atTop, ∀ a b : Fin 3, Qi ℝ ∞ (H k a b) (p k) :=
    eventually_all.mpr (fun a => eventually_all.mpr (fun b => hH a b))
  filter_upwards [bFk] with k hk
  symm
  change iteratedFDeriv ℝ r (fun y => ∑ a : Fin 3, ∑ b : Fin 3, H k a b y) (p k) = _
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  rw [iteratedFDeriv_fun_sum_apply (fun a _ =>
    (ContDiffAt.sum (fun b _ => hk a b)).of_le hr)]
  exact Finset.sum_congr rfl (fun a _ =>
    iteratedFDeriv_fun_sum_apply (fun b _ => (hk a b).of_le hr))
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.RiemannianMetric
theorem w9I
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (Q : ℝ) (hQ : 0 < Q) (c : M) :
    ∃ (gB : RiemannianMetric 3 (Qa ℝ (Fin 3)))
      (V : Set (Qa ℝ (Fin 3))),
      IsOpen V ∧ extChartAt (𝓡 3) c c ∈ V ∧ V ⊆ (extChartAt (𝓡 3) c).target ∧
        ∀ y ∈ V, gB.jd y =
          Q • g.c7 (extChartAt (𝓡 3) c).symm y := by
  let phi := (extChartAt (𝓡 3) c).symm
  have l7 (y : Qa ℝ (Fin 3))
      (hy : y ∈ (extChartAt (𝓡 3) c).target) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ phi y :=
    (contMDiffOn_extChartAt_symm (n := ∞) c).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) c).mem_nhds hy)
  have bEO (y : Qa ℝ (Fin 3))
      (hy : y ∈ (extChartAt (𝓡 3) c).target) :
      (mfderiv (𝓡 3) (𝓡 3) phi y).IsInvertible := by
    have h := isInvertible_mfderivWithin_extChartAt_symm hy
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using h
  obtain ⟨gB, _D, V, hV, hcV, hVU, d7⟩ := RiemannianMetric.aIZ
    (isOpen_extChartAt_target (I := 𝓡 3) c) (mem_extChartAt_target c)
    (fun y => Q • g.c7 phi y)
    (fun y hy =>
      ((g.aii (l7 y hy)).const_smul Q).contDiffWithinAt)
    (fun y _ v w => congrArg (fun a : ℝ => Q * a) (g.symm (phi y) _ _))
    (fun y hy v hv => mul_pos hQ (g.pos (phi y) _ (fun hz => hv
      ((bEO y hy).injective
        (hz.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) phi y)).symm)))))
  exact ⟨gB, V, hV, hcV, hVU, d7⟩
end PoincareMT.RiemannianMetric
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => n6
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem w9e
    (delta u v Q c s : ℕ → ℝ) (g : ℕ → RiemannianMetric 3 cZ)
    (x : ℕ → cZ) (N : ∀ k, ah5 (delta k)⁻¹ (x k))
    (epsilon : ℝ) (he : 0 < epsilon) (hc : ∀ k, 0 < c k)
    (hcl : ∀ k, c k * epsilon⁻¹ ≤ (delta k)⁻¹)
    (q : ℕ → aZ) (order : ℕ)
    (hd : ∀ k, 0 < delta k) (d5F : ∀ k, -1 ≤ v k) (jRy : ∀ k, v k < 1)
    (hs : ∀ k, s k ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (lZ : ∀ k, acF (delta k) (v k)
      (oP (g k) (N k).coordinate))
    (hdegree : ∀ k, order ≤ ⌊(delta k)⁻¹⌋₊)
    (hunit : ∀ k, Q k * c k ^ 2 = 1)
    {u₀ Q₀ c₀ s₀ : ℝ} (hu : ∀ k, u k < 1) (hu₀ : u₀ < 1)
    (a6o : Tendsto delta atTop (𝓝 0)) (itT : Tendsto u atTop (𝓝 u₀))
    (dAl : Tendsto Q atTop (𝓝 Q₀)) (csA : Tendsto c atTop (𝓝 c₀))
    (btU : Tendsto s atTop (𝓝 s₀))
    (hnormal : Tendsto (fun k => Q k * (1 - v k) - (1 - u k)) atTop (𝓝 0)) :
    Tendsto (fun k => ah1 (u k)
      (fun z a b => Q k * oP (g k)
        ((N k).dqm (c k) epsilon⁻¹ (hc k) (inv_pos.mpr he) (hcl k)).coordinate
          z a b) order (q k, s k)) atTop (𝓝 0) := by
  let p (k : ℕ) : V := (0, s k)
  let p₀ : V := (0, s₀)
  let T (k : ℕ) (y : V) : V := (y.1, c k * y.2)
  let M k := (N k).dqm (c k) epsilon⁻¹ (hc k) (inv_pos.mpr he) (hcl k)
  let B (k : ℕ) : abl := oP (g k) (N k).coordinate
  let C (k : ℕ) : abl :=
    fun z a b => Q k * oP (g k) (M k).coordinate z a b
  have hp : Tendsto p atTop (𝓝 p₀) := tendsto_const_nhds.prodMk_nhds btU
  have hT (k : ℕ) : ContDiff ℝ ∞ (T k) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hid : akd order (fun _ : ℕ => (id : V → V)) p := by
    intro j _hj
    have hdiff : Qi ℝ ∞ (id : V → V) p₀ := contDiffAt_id
    have nQ := (hdiff.continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top (a := (j : ℕ∞)))).tendsto.comp hp
    obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _ nQ).exists_norm_le
    exact ⟨D, fun k => hD _ (mem_range_self k)⟩
  have fVT : akd order (fun k (_ : V) => c k) p := by
    intro j _hj
    cases j with
    | zero =>
      obtain ⟨D, hD⟩ := (Metric.isBounded_range_of_tendsto _ csA).exists_norm_le
      exact ⟨D, fun k => by
        simpa only [norm_iteratedFDeriv_zero] using hD _ (mem_range_self k)⟩
    | succ j =>
      exact ⟨0, fun k => by
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, le_refl]⟩
  have hfst := hid.clm (fun _ => contDiffAt_id) (ContinuousLinearMap.fst ℝ E2 ℝ)
  have hsnd := hid.clm (fun _ => contDiffAt_id) (ContinuousLinearMap.snd ℝ E2 ℝ)
  have hcs := fVT.bilinear hsnd (fun _ => contDiffAt_const) (fun _ => contDiffAt_snd)
    (ContinuousLinearMap.mul ℝ ℝ)
  have cnu : akd order T p :=
    hfst.prodMk hcs (fun _ => contDiffAt_fst)
      (fun _ => contDiffAt_const.mul contDiffAt_snd)
  have hsource (k : ℕ) : c k * s k ∈ Ioo (-(delta k)⁻¹) (delta k)⁻¹ := by
    have hlo := mul_lt_mul_of_pos_left (hs k).1 (hc k)
    have hhi := mul_lt_mul_of_pos_left (hs k).2 (hc k)
    constructor <;> nlinarith only [hlo, hhi, hcl k]
  have bPr (k : ℕ) (i j : Fin 3) : Qi ℝ ∞
      (fun y => vh (C k) (chartAt E2 (q k)) y i j) (p k) := by
    have h := ewM (g k) (M k).coordinate epsilon
      (Q k) (M k).av5
    apply (h (q k) i j).contDiffAt
    apply ((chartAt E2 (q k)).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial, hs k⟩
  have zL (r : ℕ) (hr : r ≤ order) (i j : Fin 3) : Tendsto
      (fun k => iteratedFDeriv ℝ r (fun y =>
        vh (C k) (chartAt E2 (q k)) y i j -
          ab6 (u k) (chartAt E2 (q k)) y i j) (p k)) atTop (𝓝 0) := by
    let F (k : ℕ) (y : V) :=
      vh (B k) (chartAt E2 (q k)) y i j -
        ab6 (v k) (chartAt E2 (q k)) y i j
    let w (k : ℕ) (a : Fin 3) := if a = 2 then c k else 1
    let alpha (k : ℕ) := Q k * w k i * w k j
    let mu (k : ℕ) := Q k * (1 - v k) - (1 - u k)
    let H (y : V) := ab6 0 (chartAt E2 (q 0)) y i j -
      (oK i).2 * (oK j).2
    have hH : ContDiff ℝ ∞ H := (a22 0 (q 0) i j).sub contDiff_const
    have hF (k : ℕ) : Qi ℝ ∞ (F k) (T k (p k)) :=
      ((lZ k).cGb (q k) (0, c k * s k) (hsource k) i j).sub
        (a22 (v k) (q k) i j).contDiffAt
    have fb1 (k : ℕ) : Qi ℝ ∞ (F k ∘ T k) (p k) :=
      (hF k).comp (p k) (hT k).contDiffAt
    have cBT : Tendsto (fun k => iteratedFDeriv ℝ r (F k ∘ T k) (p k))
        atTop (𝓝 0) := by
      apply lSO (cnu.b4F hr)
        (Eventually.of_forall fun k => (hT k).contDiffAt) (Eventually.of_forall hF)
      intro m hm
      exact w9f delta v (fun k => c k * s k) B q
        (c₀ * s₀) order hd d5F jRy hsource lZ hdegree a6o (csA.mul btU)
        m (hm.trans hr) i j
    have hw (a : Fin 3) : Tendsto (fun k => w k a) atTop
        (𝓝 (if a = 2 then c₀ else 1)) := by
      by_cases ha : a = 2
      · simpa only [w, if_pos ha] using csA
      · simpa only [w, if_neg ha] using tendsto_const_nhds
    have aal := (dAl.mul (hw i)).mul (hw j)
    have jRz : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    have fO : Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => alpha k * F k (T k y)) (p k)) atTop (𝓝 0) := by
      have h := aal.smul cBT
      simp only [smul_zero] at h
      apply h.congr'
      apply Eventually.of_forall
      intro k
      exact (iteratedFDeriv_const_smul_apply' ((fb1 k).of_le jRz)).symm
    have w9g := (hH.contDiffAt.continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top (a := (r : ℕ∞)))).tendsto.comp hp
    have kJ : Tendsto (fun k => iteratedFDeriv ℝ r
        (fun y => mu k * H y) (p k)) atTop (𝓝 0) := by
      have h := hnormal.smul w9g
      simp only [zero_smul] at h
      apply h.congr'
      apply Eventually.of_forall
      intro k
      exact (iteratedFDeriv_const_smul_apply' (hH.contDiffAt.of_le jRz)).symm
    have hsum := fO.add kJ
    simp only [add_zero] at hsum
    apply hsum.congr'
    apply Eventually.of_forall
    intro k
    have heq : (fun y : V => vh (C k)
        (chartAt E2 (q k)) y i j - ab6 (u k) (chartAt E2 (q k)) y i j)
        =ᶠ[𝓝 (p k)] (fun y => alpha k * F k (T k y) + mu k * H y) := by
      have iJ : ∀ᶠ y : V in 𝓝 (p k), y.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
        (isOpen_Ioo.preimage continuous_snd).mem_nhds (hs k)
      filter_upwards [iJ] with y hy
      change Q k * vh
        (oP (g k) (M k).coordinate) (chartAt E2 (q k)) y i j - _ = _
      rw [w9h (g k) (N k) (c k) epsilon⁻¹
        (hc k) (inv_pos.mpr he) (hcl k) (q k) y hy i j]
      have hm := w9i (Q k) (c k) (u k) (v k) (hunit k) (q k) y i j
      have hang : ab6 0 (chartAt E2 (q k)) y i j =
          ab6 0 (chartAt E2 (q 0)) y i j := by
        rw [dUl, dUl]
      rw [hang] at hm
      dsimp only [alpha, w, F, T, mu, H, B]
      linear_combination hm
    have hadd := fun_iteratedFDeriv_add_apply
      (((contDiffAt_const (c := alpha k)).mul (fb1 k)).of_le jRz)
      (((contDiffAt_const (c := mu k)).mul hH.contDiffAt).of_le jRz)
    exact hadd.symm.trans ((heq.iteratedFDeriv ℝ r).eq_of_nhds).symm
  have h := jRj order u hu u₀ hu₀ itT q C
    (fun k => ada (u k)) s s₀ btU bPr
    (fun k i j => (a22 (u k) (q k) i j).contDiffAt) zL
  simpa only [pzX] using h
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => cZ
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private theorem xbn
    (g : RiemannianMetric 3 V) (D : aO g)
    {length : ℝ} (uj : 0 < length) {x : V}
    (N : ah5 length x) (q : aZ) :
    ∃ (G : RiemannianMetric 3 V) (DG : aO G),
      (∀ i j : Fin 3,
        (fun p : V => G.inner p (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
          (fun p => vh (oP g N.coordinate)
            (chartAt (Qa ℝ (Fin 2)) q) (wP p) i j)) ∧
      DG.aF 0 = D.aF (N.coordinate (q, 0)) := by
  have hp : (wP (0 : V)).2 ∈ Ioo (-length) length := by
    simp only [map_zero, Prod.snd_zero, mem_Ioo]
    exact ⟨neg_neg_of_pos uj, uj⟩
  obtain ⟨G, DG, hG⟩ := N.pzz g q hp
  let U : Set V := {p | (wP p).2 ∈ Ioo (-length) length}
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp wP.continuous)
  have hi : ∀ᶠ p in 𝓝 (0 : V),
      (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ ak1 q) p).IsInvertible :=
    Filter.mem_of_superset (hU.mem_nhds hp) fun p hp =>
      N.fmu q hp
  have hm : ∀ᶠ p in 𝓝 (0 : V), ∀ v w : V, G.inner p v w =
      g.inner (N.coordinate (ak1 q p))
        (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ ak1 q) p v)
        (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ ak1 q) p w) := by
    filter_upwards [hG] with p hp v w
    exact congrArg (fun B : V →L[ℝ] V →L[ℝ] ℝ => B v w) hp
  have hscalar := jQ7 DG D
    (N.fWo q hp) hi hm
  have hcenter : ak1 q 0 = (q, 0) := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm (wP 0).1,
      (wP 0).2) = _
    rw [map_zero]
    apply Prod.ext
    · have h := (chartAt (Qa ℝ (Fin 2)) q).left_inv
        (mem_chart_source (Qa ℝ (Fin 2)) q)
      simpa only [aLa, Prod.fst_zero] using h
    · rfl
  refine ⟨G, DG, fun i j => N.jQT g q hp G hG i j, ?_⟩
  exact hscalar.trans (congrArg D.aF (congrArg N.coordinate hcenter))
theorem lSW {theta eta : ℝ}
    (lX : theta < 1) (jh : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ u ∈ Icc (0 : ℝ) theta,
        ∀ (g : RiemannianMetric 3 V) (D : aO g)
          (x : V) (N : ah5 epsilon⁻¹ x) (q : aZ),
          acF epsilon u (oP g N.coordinate) →
            |(1 - u) * D.aF (N.coordinate (q, 0)) - 1| < eta := by
  classical
  by_contra h
  push Not at h
  have hbad (n : ℕ) := h (min (1 / 4) (1 / ((n : ℝ) + 1))) (by positivity)
  choose epsilon he dqf u hu g D x N q lZ abo using hbad
  have hk (n : ℕ) : 2 ≤ ⌊(epsilon n)⁻¹⌋₊ := by
    apply Nat.le_floor
    rw [inv_eq_one_div, le_div_iff₀ (he n)]
    norm_num
    linarith [(dqf n).trans (min_le_left (1 / 4) (1 / ((n : ℝ) + 1)))]
  have as4 : Tendsto epsilon atTop (𝓝 0) :=
    squeeze_zero (fun n => (he n).le)
      (fun n => (dqf n).trans (min_le_right _ _))
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨u', hu', phi, jw, htime⟩ := isCompact_Icc.tendsto_subseq hu
  have bL1 : u' < 1 := hu'.2.trans_lt lX
  choose G DG hG hscalar using fun n =>
    xbn (g n) (D n) (inv_pos.mpr (he n)) (N n) (q n)
  have abE := w9P
    (fun n => G (phi n)) (fun n => DG (phi n)) (fun n => epsilon (phi n))
    (fun n => oP (g (phi n)) (N (phi n)).coordinate)
    (fun n => q (phi n)) (fun _ => 0) (fun n => u (phi n)) u' bL1
    (fun n => ⟨neg_neg_of_pos (inv_pos.mpr (he (phi n))), inv_pos.mpr (he (phi n))⟩)
    (fun n => (by norm_num : (-1 : ℝ) ≤ 0).trans (hu (phi n)).1)
    (fun n => (hu (phi n)).2.trans_lt lX)
    (fun n => he (phi n)) (fun n => hk (phi n)) (fun n => lZ (phi n))
    (as4.comp jw.tendsto_atTop) htime (fun n i j => by
      simpa only [← Prod.zero_eq_mk, add_zero] using hG (phi n) i j)
  have aiA : Tendsto (fun n => (1 - u (phi n)) * (DG (phi n)).aF 0)
      atTop (𝓝 1) := by
    simpa only [one_div, mul_inv_cancel₀ (sub_pos.mpr bL1).ne', Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htime).mul abE
  have yJ : Tendsto (fun n => |(1 - u (phi n)) *
      (DG (phi n)).aF 0 - 1|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (aiA.sub_const 1).abs
  obtain ⟨n, hn⟩ := (yJ.eventually (eventually_lt_nhds jh)).exists
  rw [hscalar] at hn
  exact (not_lt_of_ge (abo (phi n))) hn
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
private theorem xel
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (N : d9 g)
    (heq : g = h) (D : aO h) :
    ∃ N' : d9 h, N'.epsilon = N.epsilon ∧
      N'.connection = D ∧ N'.carrier = N.carrier := by
  subst h
  exact ⟨N.iuh D, rfl, rfl, rfl⟩
theorem xdX (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ {g₀ : k5} (E : agj g₀)
        (t : ℕ → ℝ) (x : ℕ → cZ)
        (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
        (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
        (L : ab9 (afJ P E t x ht hR)
          (acV ⊤)) {kappa : ℝ}
        (_A : bPZ L.limit kappa),
        letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
        letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
        letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
          L.limit.carrier.chartedSpace
        letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
        letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
        letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
        letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
        letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
        ∃ N : d9 (L.limit.flow.metric 0), N.epsilon = epsilon ∧
          N.connection = L.limit.flow.connection 0 ∧ IsCompact (closure N.carrier) ∧
          ∃ j : ℕ, closure N.carrier ⊆ L.exhaustion.space j := by
  obtain ⟨delta, hdelta, ayf⟩ := pyY P
  refine ⟨delta, hdelta, ?_⟩
  intro epsilon he cQ g₀ E t x ht hR L kappa A
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  obtain ⟨C, _hC, ae8⟩ := ayf epsilon he cQ
  obtain ⟨N, hNe, hNc, j, hNj⟩ :
      ∃ N : d9 (A.solution.flow.metric 0), N.epsilon = epsilon ∧
        IsCompact (closure N.carrier) ∧ ∃ j : ℕ,
          closure N.carrier ⊆ L.exhaustion.space j := by
    rcases ae8 g₀ E t x ht hR L kappa A 0 le_rfl L.limit.base with
      ⟨N, _hcenter, j, agz⟩ | ⟨N, j, agz⟩
    · exact ⟨N.adU, N.aZU,
        N.adU.isCompact_closure (A.solution.complete 0 le_rfl), j, agz⟩
    · exact ⟨N.cap.j9, N.cap.afa.trans N.aaX,
        N.cap.j9.isCompact_closure (A.solution.complete 0 le_rfl), j,
        (closure_mono N.cap.aoh).trans agz⟩
  obtain ⟨N', he', hD, hU⟩ := xel N (A.ahN 0 le_rfl)
    (L.limit.flow.connection 0)
  refine ⟨N', he'.trans hNe, hD, ?_, j, ?_⟩
  · rwa [hU]
  · rwa [hU]
private theorem xem
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g h : RiemannianMetric 3 M} (heq : g = h)
    (D : aO g) (D' : aO h) (y : M) :
    D.aF y = D'.aF y := by
  subst h
  exact D.aMm D' y
theorem xdW (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤)) {kappa : ℝ}
    (A : bPZ L.limit kappa) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
    letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
    letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
    letI : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ∃ B : ℝ, 0 < B ∧ ∀ y : L.limit.carrier.carrier,
      (L.limit.flow.connection 0).aF y ≤ B := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
  have : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
  have : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
  have : SecondCountableTopology L.limit.carrier.carrier := L.limit.carrier.abd
  have : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
  obtain ⟨K, hK, hbound⟩ := A.solution.a72 0 le_rfl
  refine ⟨9 * K + 1, by positivity, ?_⟩
  intro y
  rw [← xem (A.ahN 0 le_rfl)
    (A.solution.flow.connection 0) (L.limit.flow.connection 0) y]
  have hs := Proofs.M09.jCN P.curvature
    (A.solution.flow.metric 0) (A.solution.flow.connection 0) y
  have hn := (le_abs_self _).trans (hbound y)
  have ha := le_abs_self ((A.solution.flow.connection 0).aF y)
  norm_num only [Nat.cast_ofNat, OfNat.ofNat, sq] at hs
  linarith only [hs, hn, ha]
end PoincareMT.lN.aiF
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {M : ama f} {g : S2 → E3}
  {P : amr (M.v : E3) (fun q => M.D (f q)) g}
  {p : S2} {e : Qn E2 S2}
theorem zzy
    (d : alJ M P p e) (hg : g ∈ M.tree.leaves)
    (a : c3S d d.eta) (b : j6g d d.eta a)
    (Φ : Real → Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : ContDiff Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦi : ContDiff Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    (apm : ∀ z ∈ d.I, Φ 1 z '' d.A z = d.B z) :
    ∃ E : Fin 3 ≃ Fin 3,
      ∃ aqD : ∀ i, inner Real (M.v : E3) (d.aa7 (b.seed (E i))) ∉ d.I,
      ∃ data : ayn M P p e,
        data.toalJ = d.mq7 (b.seed ∘ E) aqD ∧
        data.am9 = b.chart ∘ E ∧
        ∀ i, ayP Φ 1 ''
          (data.toalJ.C i ∩ data.toalJ.aKX) =
          data.toalJ.awq i ∩ data.toalJ.aqh := by
  obtain ⟨E, hE⟩ := zBe d hg Φ hΦ hΦi apm
    (f3d d a) (zBf d a)
    (zBg d a b)
    (zBh d a)
  have zBi (i : Fin 3) : inner Real (M.v : E3) (d.aa7 (b.seed i)) ∉ d.I := by
    change inner Real (M.v : E3) (d.aa7 (b.seed i)) ∉
      Icc d.ends.adT d.ends.adM
    rw [d.bYi, d.bYj]
    intro hi
    fin_cases i
    · exact (b.mq8 0).not_ge hi.1
    · exact (b.mq8 1).not_ge hi.1
    · exact b.qqT.not_ge hi.2
  let aqD := fun i => zBi (E i)
  have hopen (i) : (b.chart ∘ E) i '' ball 0 1 = connectedComponentIn
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} ((b.seed ∘ E) i) := by
    simpa only [alJ.I, d.bYi, d.bYj, comp_apply]
      using b.qqU (E i)
  have hdis : Pairwise (fun i j => Disjoint
      ((b.chart ∘ E) i '' closedBall 0 1) ((b.chart ∘ E) j '' closedBall 0 1)) := by
    intro i j hij
    exact b.disjoint (E i) (E j) (E.injective.ne hij)
  have hcover : (⋃ i, (b.chart ∘ E) i '' ball 0 1) =
      {q : S2 | inner Real (M.v : E3) (d.aa7 q) ∉ d.I} := by
    rw [show (⋃ i, (b.chart ∘ E) i '' ball 0 1) = ⋃ j, b.chart j '' ball 0 1 from
      E.surjective.iUnion_comp (fun j => b.chart j '' ball 0 1)]
    simpa only [alJ.I, d.bYi, d.bYj] using b.cover
  obtain ⟨data, ad5, aj9⟩ := zBj d hg
    (b.seed ∘ E) aqD (b.chart ∘ E) (fun i => b.source (E i))
    (fun i => b.smooth (E i)) (fun i => b.yF (E i)) hopen hdis hcover
  refine ⟨E, aqD, data, ad5, aj9, fun i => ?_⟩
  rw [data.cUq i, ad5, aj9]
  exact (hE i).trans (mq9 d a b (E i))
end Poincare.Manifold.kG.akl.Terminal
end
end
