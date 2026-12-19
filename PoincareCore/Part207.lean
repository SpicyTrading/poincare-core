/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.LinearAlgebra.Dimension.Constructions
import PoincareCore.Part203
import PoincareCore.Part202
import PoincareCore.Part204
import PoincareCore.Part205
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => TangentSpace
local notation:max "Qf" => IsCompact
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContDiffAt
local notation:max "Ql" => ContinuousAt
local notation:max "Qm" => Continuous
local notation:max "Qn" => MeasurableSpace
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => ConnectedSpace
local notation:max "Qq" => DifferentiableAt
local notation:max "Qr" => PreconnectedSpace
local notation:max "Qs" => AffineIndependent
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => IsContinuousRiemannianBundle
local notation:max "Qv" => BorelSpace
local notation:max "Qw" => AffineBasis
local notation:max "Qx" => ContMDiff
local notation:max "Qy" => MDifferentiableAt
local notation:max "Qz" => TendstoUniformlyOn
local notation:max "Ja" => HasDerivAt
local notation:max "Jb" => ContDiff
local notation:max "Jc" => Diffeomorph
local notation:max "Jd" => FundamentalGroup
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU
section
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.zX
variable {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [Qn M] [Qv M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x02
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) :
    (extChartAt (𝓡 3) q).target ⊆ H.jWz q := by
  intro z hz
  refine ⟨H.jWx g9 q hz, ?_⟩
  change (extChartAt (𝓡 3) (q : M)).symm z ∈ H.reference.anV
  rw [H.izs g9 q hz]
  exact ((extChartAt (𝓡 3) q).symm z).property
theorem l41
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) (m : ℕ)
    {K : Set (Qa ℝ (Fin 3))} (hK : Qf K)
    (hsub : K ⊆ (extChartAt (𝓡 3) q).target) :
    Qz
      (fun t => iteratedFDeriv ℝ m ((H.reference.flow.metric t).c7
        (extChartAt (𝓡 3) (q : M)).symm))
      (iteratedFDeriv ℝ m ((H.awp g9).c7
        (extChartAt (𝓡 3) q).symm)) (𝓝[<] T) K := by
  have h := (H.x03 g9 (q : M)).2 m K hK
    (hsub.trans (H.x02 g9 q))
  apply h.congr_right
  intro z hz
  have iJ := Filter.eventuallyEq_of_mem
    ((isOpen_extChartAt_target q).mem_nhds (hsub hz))
    (H.l4Z g9 q)
  exact ((iJ.iteratedFDeriv ℝ m).self_of_nhds).symm
private theorem x04
    (H : zX F T M) (g9 : kD.{u})
    (q : H.aej g9) (t : ℝ) (a b : Fin 3)
    {z : Qa ℝ (Fin 3)} (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    ea7
      (bax (H.reference.flow.metric t) (Subtype.val : H.aej g9 → M))
      q a b z =
    (H.reference.flow.metric t).c7 (extChartAt (𝓡 3) (q : M)).symm z
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  dsimp only [ea7, bax]
  rw [Poincare.Geometry.Manifold.ahV.a6g]
  change (H.reference.flow.metric t).inner ((extChartAt (𝓡 3) q).symm z : M)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ b)) = _
  change _ = (H.reference.flow.metric t).inner ((extChartAt (𝓡 3) (q : M)).symm z)
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : M)).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ a))
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) (q : M)).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [H.izs g9 q hz, H.jWy g9 q hz]
  rfl
theorem x05
    (H : zX F T M) (g9 : kD.{u}) :
    ecP H.reference (H.awp g9)
      (Subtype.val : H.aej g9 → M) := by
  intro q a b m K hK hsub ε hε
  let E := Qa ℝ (Fin 3)
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ a))
  let J := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin m => E)
    (E →L[ℝ] E →L[ℝ] ℝ) ℝ ev
  have h := J.uniformContinuous.comp_tendstoUniformlyOn
    (H.l41 g9 q m hK hsub)
  have hm : (m : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hsource (t : ℝ) (z : E) (hz : z ∈ K) :
      J (iteratedFDeriv ℝ m ((H.reference.flow.metric t).c7
        (extChartAt (𝓡 3) (q : M)).symm) z) =
      iteratedFDeriv ℝ m (ea7
        (bax (H.reference.flow.metric t)
          (Subtype.val : H.aej g9 → M)) q a b) z := by
    have hsm := ((H.reference.flow.metric t).apf (q : M)).contDiffAt
      ((isOpen_extChartAt_target (q : M)).mem_nhds
        (H.jWx g9 q (hsub hz)))
    rw [show J (iteratedFDeriv ℝ m _ z) =
      iteratedFDeriv ℝ m (ev ∘ (H.reference.flow.metric t).c7
        (extChartAt (𝓡 3) (q : M)).symm) z from
      (ev.iteratedFDeriv_comp_left hsm hm).symm]
    have heq := Filter.eventuallyEq_of_mem
      ((isOpen_extChartAt_target q).mem_nhds (hsub hz))
      (fun y hy => (H.x04 g9 q t a b hy).symm)
    exact (heq.iteratedFDeriv ℝ m).self_of_nhds
  have yP (z : E) (hz : z ∈ K) :
      J (iteratedFDeriv ℝ m ((H.awp g9).c7
        (extChartAt (𝓡 3) q).symm) z) =
      iteratedFDeriv ℝ m (bmZ (H.awp g9) q a b) z :=
    (ev.iteratedFDeriv_comp_left
      (((H.awp g9).apf q).contDiffAt
        ((isOpen_extChartAt_target q).mem_nhds (hsub hz))) hm).symm
  have hscalar := (h.congr (Eventually.of_forall fun t z hz => hsource t z hz)).congr_right yP
  obtain ⟨s, hsT, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Metric.tendstoUniformlyOn_iff.mp hscalar ε hε)
  refine ⟨max s H.reference.kQ, le_max_right _ _, max_lt hsT H.reference.ag9, ?_⟩
  intro t ht htT z hz
  have hd := hs ⟨(le_max_left _ _).trans_lt ht, htT⟩ z hz
  simpa only [dist_eq_norm, norm_sub_rev] using hd
end PoincareMT.zX
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.brj
open aaI
variable {g0 : k5} (A : brj g0)
def dc6 (i : ℕ) : Set (ℝ × cZ) :=
  Ioo 0 A.time ×ˢ Metric.ball 0 ((i : ℝ) + 1)
theorem iti (i : ℕ) : IsOpen (A.dc6 i) :=
  isOpen_Ioo.prod Metric.isOpen_ball
set_option synthInstance.maxHeartbeats 400000 in
theorem lQD (P : kD.{0}) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ F : ℕ → ℝ × cZ → aaT 3,
        (∀ i, Qo ℝ ∞ (F i) (A.dc6 i)) ∧
          ∀ i m K, Qf K → K ⊆ A.dc6 i →
            Qz
              (fun k => iteratedFDeriv ℝ m
                (fun p : ℝ × cZ => A.coefficients (σ k) p.1 p.2))
              (iteratedFDeriv ℝ m (F i)) atTop K := by
  classical
  have htail (i : ℕ) : ∃ N : ℕ, ∀ k ≥ N,
      Metric.closedBall (0 : cZ) ((i : ℝ) + 1) ⊆ bGe g0 k :=
    eventually_atTop.mp (eUe g0 (isCompact_closedBall _ _))
  choose N hN using htail
  let f : ℕ → ℕ → ℝ × cZ → aaT 3 :=
    fun i k p => A.coefficients (max k (N i)) p.1 p.2
  have hsource (i k : ℕ) {x : cZ}
      (hx : x ∈ Metric.ball 0 ((i : ℝ) + 1)) :
      x ∈ bGe g0 (max k (N i)) :=
    hN i _ (le_max_right _ _) (Metric.ball_subset_closedBall hx)
  have hf (i k : ℕ) : Qo ℝ ∞ (f i k) (A.dc6 i) :=
    (A.ebO (max k (N i))).mono
      (fun _ hp => ⟨hp.1, hsource i k hp.2⟩)
  have hb (i : ℕ) (K : Set (ℝ × cZ)) (hK : Qf K)
      (hKU : K ⊆ A.dc6 i) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ k : ℕ in atTop, ∀ p ∈ K, ‖iteratedFDeriv ℝ m (f i k) p‖ ≤ B := by
    obtain ⟨B, _hB, hbound⟩ := A.lQx P
      (hK.image continuous_snd) m
    refine ⟨B, ?_⟩
    filter_upwards [hbound, eventually_ge_atTop (N i)] with k hk hki p hp
    have hs : p.2 ∈ bGe g0 k :=
      hN i k hki (Metric.ball_subset_closedBall (hKU hp).2)
    simpa only [f, max_eq_left hki] using
      hk p.1 (hKU hp).1 p.2 (mem_image_of_mem Prod.snd hp) hs
  obtain ⟨σ, hσ, F, hF, hconv⟩ :=
    Poincare.Analysis.Calculus.dPG
      (E := fun _ => ℝ × cZ) (F := fun _ => aaT 3)
      (A.iti) f hf hb
  refine ⟨σ, hσ, F, hF, ?_⟩
  intro i m K hK hKU
  apply (hconv i m K hK hKU).congr
  filter_upwards [hσ.tendsto_atTop.eventually (eventually_ge_atTop (N i))] with k hk
  intro p _hp
  simp only [f, max_eq_left hk]
end PoincareMT.nD.brj
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.nD
open aaI
structure byP {g0 : k5}
    (F : ao0 g0) (S : ℝ) where
  jet : (m : ℕ) → cZ → cZ [×m]→L[ℝ] aaT 3
  pw6 : ∀ m x,
    Tendsto (fun t => iteratedFDeriv ℝ m (F.flow.metric t).jd x)
      (𝓝[<] S) (𝓝 (jet m x))
theorem wZG (P : kD.{0})
    {g0 : k5} (E0 : aHV g0)
    (F : ao0 g0) {S B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) :
    Nonempty (byP F S) := by
  classical
  choose J hJ using w05 P E0 F hS hSF hB kL
  exact ⟨⟨J, hJ⟩⟩
namespace byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S)
theorem pw3 (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    {K : Set cZ} (hK : Qf K) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Ico 0 S, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (F.flow.metric t).jd x - L.jet m x‖ ≤
        D * (S - t) := by
  obtain ⟨D, hD⟩ := pxc
    P E0 F hS hSF hB kL hK m
  refine ⟨D, D.coe_nonneg, ?_⟩
  intro t ht x hx
  obtain ⟨z, hz, hmod⟩ := (hD x hx).pwe hS
  have heq : z = L.jet m x := tendsto_nhds_unique hz (L.pw6 m x)
  simpa only [heq] using hmod t ht
theorem w08 (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    (m : ℕ) {K : Set cZ} (hK : Qf K) :
    Qz (fun t => iteratedFDeriv ℝ m (F.flow.metric t).jd)
      (L.jet m) (𝓝[<] S) K := by
  obtain ⟨D, _hD, hmod⟩ := L.pw3 P E0 hS hSF hB kL hK m
  exact wYt hS hmod
noncomputable def coefficients (x : cZ) : aaT 3 :=
  (L.jet 0 x).curry0
theorem pxd (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) :
    HasFTaylorSeriesUpTo ∞ L.coefficients (fun x m => L.jet m x) := by
  apply wYV (𝕜 := ℝ)
    (f := fun t => (F.flow.metric t).jd)
    (p := fun x m => L.jet m x) (l := 𝓝[<] S)
  · intro t
    exact contDiff_iff_contDiffAt.mpr (F.flow.metric t).afL
  · exact fun m _K hK => L.w08 P E0 hS hSF hB kL m hK
theorem pw4 (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B) :
    Jb ℝ ∞ L.coefficients :=
  (L.pxd P E0 hS hSF hB kL).contDiff
theorem w0J (P : kD.{0})
    (E0 : aHV g0) {B : ℝ} (hS : 0 < S)
    (hSF : S ≤ F.lifetime) (hB : 0 < B)
    (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
      (F.flow.connection t).iQ x ≤ B)
    (m : ℕ) (x : cZ) :
    L.jet m x = iteratedFDeriv ℝ m L.coefficients x :=
  (L.pxd P E0 hS hSF hB kL).eq_iteratedFDeriv
    (by exact_mod_cast le_top) x
end byP
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI
structure bGf
    {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qg cZ (aCD k)]
  [∀ k, Qi (𝓡 3) ∞ (aCD k)]
    (A : brk aEB aCD) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  coefficients : ℝ × cZ → aaT 3
  smooth : Qo ℝ ∞ coefficients (Ioo 0 A.time ×ˢ univ)
  eUf : ∀ m K, Qf K → K ⊆ Ioo 0 A.time ×ˢ univ →
    Qz
      (fun k => iteratedFDeriv ℝ m
        (fun p : ℝ × cZ => A.coefficients (subsequence k) p.1 p.2))
      (iteratedFDeriv ℝ m coefficients) atTop K
theorem w0Y
    {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qg cZ (aCD k)]
  [∀ k, Qi (𝓡 3) ∞ (aCD k)]
    (A : brk aEB aCD) (P : kD.{0}) :
    Nonempty (bGf A) := by
  obtain ⟨σ, hσ, F, hF, hconv⟩ := A.lQD P
  have hcompact (K : Set (ℝ × cZ)) (hK : Qf K)
      (hKΩ : K ⊆ Ioo 0 A.time ×ˢ univ) : ∃ i, K ⊆ A.dc6 i := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd)
      continuous_snd.continuousOn
    obtain ⟨i, hi⟩ := exists_nat_gt B
    refine ⟨i, ?_⟩
    intro p hp
    refine ⟨(hKΩ hp).1, ?_⟩
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hB p hp]
  have hcover (p : ℝ × cZ) (hp : p ∈ Ioo 0 A.time ×ˢ univ) :
      ∃ i, p ∈ A.dc6 i := by
    obtain ⟨i, hi⟩ := hcompact {p} isCompact_singleton (singleton_subset_iff.mpr hp)
    exact ⟨i, hi (mem_singleton p)⟩
  obtain ⟨G, hG, lQO⟩ := pwm
    (Ω := Ioo 0 A.time ×ˢ (univ : Set cZ))
    (A.iti) (fun _ _ hp => ⟨hp.1, mem_univ _⟩)
    hcover hcompact hF hconv
  exact ⟨{
    subsequence := σ
    strictMono := hσ
    coefficients := G
    smooth := hG
    eUf := lQO }⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M X : Type u} [Qb M] [Qb X]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qg (Qa ℝ (Fin 3)) X]
  [Qi (𝓡 3) ∞ M] [Qi (𝓡 3) ∞ X]
  [Qn M] [Qn X] [Qv M] [Qv X]
  [T3Space M] [T3Space X] [SecondCountableTopology M] [SecondCountableTopology X]
  [Qp M] [Qp X]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wPn
    {C : ℝ} (hC1 : 1 ≤ C) (hC : N.aan ≤ C)
    (hcomplete : mC g)
    (m5 : ∀ x, ∀ v : Qe (𝓡 3) x, 0 ≤ N.connection.e4 x v v)
    {o : M} (ho : o ∈ N.carrier) (hnormal : N.connection.aF o = 1)
    (h : RiemannianMetric 3 X) (D : aO h) (fCu : mC h)
    (e : Qc M X)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ e e.source)
    (hi : Qj (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200)
    (aHs : N.epsilon < epsilon)
    (hsource : N.carrier ⊆ e.source)
    (w7 : closure (N.awn (2 / epsilon - N.epsilon⁻¹)) ⊆ e.source)
    (j4 : ∀ x ∈ e.source, ∀ v : Qe (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g.cV x v)
    (jG : ∀ x ∈ e.source, ∀ v : Qe (𝓡 3) x,
      g.cV x v ≤ 2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v))
    (hscalar : ∀ x ∈ N.awn (2 / epsilon - N.epsilon⁻¹),
      |D.aF (e x) - N.connection.aF x| ≤ (2 * C)⁻¹)
    (awQ : ∀ x ∈ N.awn (2 / epsilon - N.epsilon⁻¹),
      |aje h D (e x) - aje g N.connection x| ≤ 1)
    (ay2 : ∀ x ∈ N.awn (2 / epsilon - N.epsilon⁻¹),
      |(D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
        (N.connection.laplacian N.connection.aF x +
          2 * N.connection.z6 x)| ≤ 1)
    (fq : ∀ x ∈ N.aa4,
      (2 * N.j9.scale ^ 2)⁻¹ ≤ D.aF (e x))
    (jg : N.tZ.scale ≤ (9 / 8 : ℝ) * N.j9.scale)
    (bAV bP0 : d9 h)
    (lOB : bAV.epsilon = epsilon)
    (lOC : bP0.epsilon = epsilon)
    (lOD : bAV.connection = D)
    (lOE : bP0.connection = D)
    (fVG : bAV.carrier =
      e '' N.j9.region (-N.epsilon⁻¹) (2 / epsilon - N.epsilon⁻¹))
    (lOF : bP0.carrier =
      e '' N.tZ.region (-epsilon⁻¹) epsilon⁻¹)
    (lOG : bP0.lK = e '' N.aa4)
    (lOH : bAV.region (-epsilon⁻¹) (-epsilon⁻¹ / 2) =
      e '' N.j9.region (-N.epsilon⁻¹) (1 / (2 * epsilon) - N.epsilon⁻¹)) :
    ∃ H : nJ h, H.epsilon = epsilon ∧
      H.aan = nD.dEq C (nD.dpZ C) ∧
      H.connection = D ∧ H.core = e '' N.core ∧
      H.carrier = e '' N.awn (2 / epsilon - N.epsilon⁻¹) ∧
      H.aqJ = N.aqJ := by
  classical
  let b := 2 / epsilon - N.epsilon⁻¹
  let K := nD.dEq C (nD.dpZ C)
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have hK := nD.psH hCpos.le
    (nD.lNk hCpos)
  have he8 : epsilon ≤ 1 / 8 := cQ.trans (by norm_num)
  have hd8 : N.epsilon ≤ 1 / 8 := aHs.le.trans he8
  have hinv : epsilon⁻¹ < N.epsilon⁻¹ :=
    (inv_lt_inv₀ hepsilon N.epsilon_pos).mpr aHs
  have hb : -N.epsilon⁻¹ < b := by
    dsimp [b]
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hepsilon]
  have hb' : b < N.epsilon⁻¹ := by
    dsimp [b]
    rw [div_eq_mul_inv]
    linarith
  have b1e : N.awn b ⊆ e.source :=
    (N.dpX b).trans hsource
  have hclosed : N.vQ ⊆ e.source := fun x hx => b1e (Or.inl hx)
  have hf1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source := hf.of_le (by simp)
  have hi1 : ContMDiffOn (𝓡 3) (𝓡 3) 1 e.symm e.target := hi.of_le (by simp)
  obtain ⟨mo, bs4, hratio, z9, oR, lLp⟩ :=
    N.wS0 hC1 hC hK.2.1 ho hnormal h D e hb hb'
      b1e hf1 j4 hscalar awQ ay2
  obtain ⟨r, hr⟩ := N.wTy hC1 hC hcomplete m5 ho hnormal
    h D fCu e hf1 hi1 hepsilon he8 aHs hsource w7 j4 jG
    hscalar fq
  obtain ⟨model⟩ := N.wTx e hf hi hb hb' b1e
  have lP := N.puo e hclosed
  have wTQ : e '' N.aa4 ⊆ e '' N.awn b := by
    apply image_mono
    exact fun _ hx => Or.inl ((PoincareMT.nJ.brh.boX N) hx)
  have wTR : bP0.carrier ⊆ e '' N.awn b := by
    rw [lOF]
    exact image_mono (N.wTl
      hepsilon aHs hd8 jg)
  have wTS : bAV.carrier ⊆ e '' N.awn b := by
    rw [fVG]
    exact image_mono (fun _ hx => Or.inr hx)
  have abH : e '' N.aa4 ⊆
      closure (bAV.region (-epsilon⁻¹) (-epsilon⁻¹ / 2)) := by
    rw [lOH]
    apply N.wSO e (b := b)
    · linarith [div_pos (by norm_num : (0 : ℝ) < 1)
        (by positivity : 0 < 2 * epsilon)]
    · dsimp [b]
      have hid : 2 / epsilon = 4 * (1 / (2 * epsilon)) := by ring
      linarith [div_pos (by norm_num : (0 : ℝ) < 1)
        (by positivity : 0 < 2 * epsilon)]
    · exact b1e
  let H : nJ h := {
    epsilon := epsilon
    epsilon_pos := hepsilon
    aBZ := cQ
    aan := K
    axN := hK.1
    carrier := e '' N.awn b
    rO := e.isOpen_image_of_subset_source (N.cuR hb hb') b1e
    vQ := e '' N.vQ
    aCB := lP.1
    core := e '' N.core
    aA1 := N.aA1.image e
    ar6 := lP.2
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := model
    connection := D
    j9 := bAV
    afa := lOB
    aoh := wTS
    baK := lOD
    al8 := by
      rw [fVG]
      exact N.wSM e b1e
    aa4 := e '' N.aa4
    tZ := bP0
    aA0 := lOC
    aEz := wTR
    bq1 := lOE
    ar5 := lOG.symm
    a87 := by
      rw [fVG]
      exact N.wSN e hb b1e
    aUy := abH
    aoY := wTQ
    aFw := N.pup e hclosed
    bdR :=
      (PoincareMT.nJ.brh.inN N) e hf hi hb hb' b1e
    ahx := mo
    aPT := bs4
    aKj := hratio
    aUB := z9
    ajj := r
    aOC := fun y hy => (hr y hy).1
    a28 := fun y hy => (hr y hy).2.1
    aZP := fun y hy => (hr y hy).2.2.2.1
    boL := fun y hy => (hr y hy).2.2.1
    bkV := ⟨nD.dpZ C, hK.2.2,
      fun y hy => (hr y hy).2.2.2.2⟩
    aND := oR
    aUC := lLp
  }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.nJ
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option synthInstance.maxHeartbeats 400000 in
theorem prY
    (n m : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {M : Type*} [Qb M]
      [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
      {g : RiemannianMetric n M} (D : aO g)
      {U : Set (Qa ℝ (Fin n))}, IsOpen U →
      ∀ {e : Qa ℝ (Fin n) → M}, Qj (𝓡 n) (𝓡 n) ∞ e U →
      (∀ y ∈ U, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible) →
      ∀ {x : Qa ℝ (Fin n)}, x ∈ U →
      (∀ j ≤ 2 + m, ‖iteratedFDeriv ℝ j (g.c7 e) x‖ ≤ H) →
      (∀ v, a * ‖v‖ ^ 2 ≤ g.c7 e x v v) →
      D.aah m (e x) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wRp n m ha H
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g D U hU e he hinv x hx qO hell
  have hcoeff : Qo ℝ ∞ (g.c7 e) U := fun y hy =>
    (g.aii (he.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  obtain ⟨gE, DE, V, hV, hxV, hVU, heq⟩ := RiemannianMetric.aIZ
    hU hx (g.c7 e) hcoeff (fun y _ u v => g.symm (e y) _ _)
    (fun y hy w hw => by
      apply g.pos (e y)
      intro hz
      apply hw
      apply (hinv y hy).injective
      rw [map_zero]
      convert! hz using 1)
  have d7 (y : Qa ℝ (Fin n)) (hy : y ∈ V) (u v) :
      gE.inner y u v = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y u) (mfderiv (𝓡 n) (𝓡 n) e y v) :=
    congrArg (fun B => B u v) (heq y hy)
  have hB : gE.jd =ᶠ[𝓝 x] g.c7 e := by
    filter_upwards [hV.mem_nhds hxV] with y hy
    exact heq y hy
  rw [← DE.ckG D hV (he.mono hVU)
    (fun y hy => hinv y (hVU hy)) d7 m hxV]
  apply hbound gE DE x
  · intro j hj
    rw [(hB.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact qO j hj
  · intro v
    rw [heq x hxV]
    exact hell v
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT
theorem aO.wRs
    {n : ℕ} {M : Type*} [Qb M]
    [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (x : M) :
    (g.acp D.v9 x) ^ 2 = D.z6 x := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qe (𝓡 n) x)
  let f := fun a : Fin 2 → Fin d => (D.e4 x (b (a 0)) (b (a 1))) ^ 2
  change (Real.sqrt (∑ a, f a)) ^ 2 = _
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  let e : (Fin d × Fin d) ≃ (Fin 2 → Fin d) := (finTwoArrowEquiv (Fin d)).symm
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  rfl
namespace nD
open aaI aaI.Bootstrap
noncomputable def irT {n : ℕ} (J : afh n) : ℝ :=
  (cqX
    (Matrix.of (fun i j => J.1 (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)))
    (fun I : Fin 2 → Fin n => byo J (EuclideanSpace.basisFun (Fin n) ℝ (I 0))
      (EuclideanSpace.basisFun (Fin n) ℝ (I 1)))) ^ 2
theorem wRt {n : ℕ} {J : afh n}
    (hJ : J.1.IsInvertible) : Ql irT J := by
  have h := g7M
    (fun i j => ((continuous_fst.clm_apply
      (continuous_const (y := EuclideanSpace.basisFun (Fin n) ℝ i))).clm_apply
        (continuous_const (y := EuclideanSpace.basisFun (Fin n) ℝ j))).tendsto J)
    (fun I : Fin 2 → Fin n => (etz hJ
      (EuclideanSpace.basisFun (Fin n) ℝ (I 0))
      (EuclideanSpace.basisFun (Fin n) ℝ (I 1))).continuousAt.tendsto)
    (hJ.ptA (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
  exact h.pow 2
theorem wRu {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    irT (aax g.jd x) = D.z6 x := by
  unfold irT
  simp only [ePR D]
  have h := g.ptB D.v9 x
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    ((M04.isSmoothCovariantTensor_ricciEvaluation D).1 x)
  change (cqX
    (Matrix.of (fun i j => g.inner x (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)))
    (fun I : Fin 2 → Fin n => D.v9 x
      (fun i => EuclideanSpace.basisFun (Fin n) ℝ (I i)))) ^ 2 = _
  have hsq := congrArg (fun r : ℝ => r ^ 2) h
  rw [D.wRs] at hsq
  convert! hsq using 1
end nD
end PoincareMT
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def jPB (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 3) : ℝ :=
  let L := continuousMultilinearCurryFin1 ℝ (Qa ℝ (Fin n)) ℝ
    (irV n 1 J)
  Real.sqrt (L ((aEy n (aR2 2 1 J)).1.inverse L))
theorem ptG (n : ℕ) :
    Qt (jPB n) (bTS n 1) := by
  intro J hJ
  apply ContinuousAt.continuousWithinAt
  have hS := ((lN7 n 1).contDiffAt
    ((dEk n 1).mem_nhds hJ)).continuousAt
  have hL := (continuousMultilinearCurryFin1 ℝ (Qa ℝ (Fin n)) ℝ).continuous
    |>.continuousAt.comp hS
  have hB : Jb ℝ ∞ (fun A => (aEy n (aR2 2 1 A)).1) :=
    ((aEy n).comp (aR2 2 1)).contDiff.fst
  have hinv : ((aEy n (aR2 2 1 J)).1).IsInvertible := hJ
  have hI : Ql
      (fun A : Jet (Qa ℝ (Fin n)) (aaT n) 3 =>
        (aEy n (aR2 2 1 A)).1.inverse) J := by
    convert! (hinv.contDiffAt_map_inverse.comp J hB.contDiffAt).continuousAt using 1
  exact (hL.clm_apply (hI.clm_apply hL)).sqrt
theorem lN6 {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    jPB n (ah6 3
      (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)) =
      g.cV x (D.gradient D.aF x) := by
  have hK := congrArg (aEy n) (dAb 2 1
    (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x))
  rw [aRi] at hK
  have hL : continuousMultilinearCurryFin1 ℝ (Qa ℝ (Fin n)) ℝ
      (iteratedFDeriv ℝ 1 D.aF x) = fderiv ℝ D.aF x := by
    ext v
    simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  simp only [jPB, ptH D, hK, hL]
  unfold RiemannianMetric.cV
  rw [D.aha]
  simp +instances only [aO.gradient, mvfderiv, mfderiv_eq_fderiv,
    NormedSpace.fromTangentSpace]
  rfl
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aaI aaI.Bootstrap
noncomputable def irU (n : ℕ)
    (J : Jet (Qa ℝ (Fin n)) (aaT n) 4) : ℝ :=
  let K := aEy n (aR2 2 2 J)
  ∑ i : Fin n, (
    irV n 2 J ![EuclideanSpace.basisFun (Fin n) ℝ i,
      K.1.inverse (EuclideanSpace.proj i)] -
    irV n 1 (truncate 3 J) ![aKk K
      (EuclideanSpace.basisFun (Fin n) ℝ i) (K.1.inverse (EuclideanSpace.proj i))])
theorem wRw (n : ℕ) :
    Qt (irU n) (bTS n 2) := by
  intro J hJ
  apply ContinuousAt.continuousWithinAt
  have hK : Jb ℝ ∞ (fun A => aEy n (aR2 2 2 A)) :=
    ((aEy n).comp (aR2 2 2)).contDiff
  have hinv : ((aEy n (aR2 2 2 J)).1).IsInvertible := hJ
  have hI : Qk ℝ ∞
      (fun A : Jet (Qa ℝ (Fin n)) (aaT n) 4 =>
        (aEy n (aR2 2 2 A)).1.inverse) J := by
    convert! hinv.contDiffAt_map_inverse.comp J hK.contDiffAt.fst using 1
  have h2 := ((lN7 n 2).contDiffAt
    ((dEk n 2).mem_nhds hJ)).continuousAt
  have h1 := (((lN7 n 1).contDiffAt
    ((dEk n 1).mem_nhds hJ)).comp J
      (truncate (E := Qa ℝ (Fin n))
        (V := aaT n) 3).contDiff.contDiffAt).continuousAt
  unfold irU
  apply tendsto_finsetSum
  intro i _
  have hi := hI.clm_apply (contDiffAt_const (c := EuclideanSpace.proj (𝕜 := ℝ) i))
  have hΓ := (fUK hinv
    (u := fun _ => EuclideanSpace.basisFun (Fin n) ℝ i)
    (v := fun A => A.1.inverse (EuclideanSpace.proj i))
    contDiffAt_const (hinv.contDiffAt_map_inverse.comp _ contDiffAt_fst |>.clm_apply
      contDiffAt_const)).comp J hK.contDiffAt
  apply (h2.eval ?_).sub (h1.eval ?_)
  · apply continuousAt_pi.mpr
    intro j
    fin_cases j
    · exact continuousAt_const
    · exact hi.continuousAt
  · exact continuousAt_pi.mpr (fun j => by fin_cases j; exact hΓ.continuousAt)
theorem wRx {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) :
    irU n (ah6 4
      (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x)) =
      D.laplacian D.aF x := by
  have hR : Qk ℝ ∞ D.aF x :=
    contMDiffAt_iff_contDiffAt.mp (atH D x)
  have hK := congrArg (aEy n) (dAb 2 2
    (fun z : ℝ × Qa ℝ (Fin n) => g.jd z.2) (0, x))
  rw [aRi] at hK
  rw [D.jgP hR]
  simp only [irU, ptH D,
    jPm, hK]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.cOA hR, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply]
  rfl
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aDt aaI aaI.Bootstrap
variable {n : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
noncomputable def bXM :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (_D : aO g) (_p : U) (_x : V n),
      ((Fin n → Fin n → ℝ) × Gamma n) × (Raw n × (V n →L[ℝ] Raw n)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x
  let r := (extChartAt (𝓡 n) p).symm
  exact ((fun i j => EuclideanSpace.proj i
      ((g.c7 r x).inverse (EuclideanSpace.proj j)),
    fun i j l => EuclideanSpace.proj l
      (D.connection (fun _ : U => EuclideanSpace.single j 1) (r x)
        (EuclideanSpace.single i 1))),
    (fun l j k m => EuclideanSpace.proj l
      (D.curvature (r x) (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)),
      fderiv ℝ (fun y l j k m => EuclideanSpace.proj l
        (D.curvature (r y) (EuclideanSpace.single j 1)
          (EuclideanSpace.single k 1) (EuclideanSpace.single m 1))) x))
theorem pti :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      ∃ (gE : RiemannianMetric n (V n)) (DE : aO gE),
        (gE.jd =ᶠ[𝓝 x]
          g.c7 (extChartAt (𝓡 n) p).symm) ∧
        jPr DE x =
          bXM U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  obtain ⟨gE, DE, W, hW, hxW, _hWU, hcoeff, hconn, kq⟩ :=
    ps8 U hU g D p x hx
  have hB : gE.jd =ᶠ[𝓝 x]
      g.c7 (extChartAt (𝓡 n) p).symm := by
    filter_upwards [hW.mem_nhds hxW] with y hy
    exact hcoeff y hy
  refine ⟨gE, DE, hB, ?_⟩
  apply Prod.ext
  · apply Prod.ext
    · funext i j
      change EuclideanSpace.proj i ((gE.jd x).inverse
        (EuclideanSpace.proj j)) = _
      rw [hcoeff x hxW]
      rfl
    · funext i j l
      change EuclideanSpace.proj l (DE.aeZ
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x) = _
      rw [hconn x hxW]
      rfl
  · apply Prod.ext
    · funext l j k m
      change EuclideanSpace.proj l (DE.curvature x (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)) = _
      rw [kq x hxW]
      rfl
    · apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [hW.mem_nhds hxW] with y hy
      funext l j k m
      change EuclideanSpace.proj l (DE.curvature y (EuclideanSpace.single j 1)
        (EuclideanSpace.single k 1) (EuclideanSpace.single m 1)) = _
      rw [kq y hy]
theorem lNJ :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
      gFB n (ah6 3 (fun z : ℝ × V n =>
        g.c7 (extChartAt (𝓡 n) p).symm z.2) (0, x)) =
          bXM U hU g D p x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx
  obtain ⟨gE, DE, hB, wL⟩ :=
    pti U hU g D p x hx
  rw [← wL, ← ptj DE x]
  congr 1
  funext j
  exact ((hB.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds).symm
theorem lNU
    (n : ℕ) {a : ℝ} (ha : 0 < a) (H : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set (V n)) (hU : IsOpen U) (hNE : Nonempty U),
      letI := hNE
      letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
      ∀ (g : RiemannianMetric n U) (D : aO g) (p : U) (x : V n), x ∈ U →
        (∀ j ≤ 3, ‖iteratedFDeriv ℝ j
          (g.c7 (extChartAt (𝓡 n) p).symm) x‖ ≤ H) →
        (∀ v, a * ‖v‖ ^ 2 ≤ g.c7 (extChartAt (𝓡 n) p).symm x v v) →
        ‖bXM U hU g D p x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wQU n ha H
  refine ⟨C, hC, ?_⟩
  intro U hU hNE
  let := hNE
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g D p x hx qO hell
  obtain ⟨gE, DE, hB, wL⟩ :=
    pti U hU g D p x hx
  rw [← wL]
  apply hbound gE DE x
  · intro j hj
    rw [(hB.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
    exact qO j hj
  · intro v
    rw [hB.eq_of_nhds]
    exact hell v
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set
open scoped ContDiff BigOperators
namespace PoincareMT.nD.aDt
open aaI aaI.Bootstrap
noncomputable def ebv (n : ℕ)
    (J : Jet (V n) (aaT n) 3) : Inverse n :=
  (aEy n (truncate 2 J)).1.inverse
noncomputable def fVk (n : ℕ)
    (J : Jet (V n) (aaT n) 3) : Gamma n :=
  irQ n (truncate 2 J)
noncomputable def fVl (n : ℕ)
    (J : Jet (V n) (aaT n) 3) : Raw n :=
  ewn n (truncate 2 J)
noncomputable def fVm (n : ℕ)
    (J : Jet (V n) (aaT n) 3) : bdU n :=
  fun d l j k m =>
    bdv 2 (ewn n) J (EuclideanSpace.single d 1) l j k m +
      b2i (fVk n J) d (fVl n J) l j k m
noncomputable def jPn (n : ℕ)
    (J : Jet (V n) (aaT n) 3) : bdU n :=
  fun i l j k m => ∑ d : Fin n,
    EuclideanSpace.proj i (ebv n J (EuclideanSpace.proj d)) *
      fVm n J d l j k m
theorem gFE (n : ℕ) :
    Qo ℝ ∞ (ebv n) (bTS n 1) := by
  intro J hJ
  have ht : Qk ℝ ∞ (truncate (E := V n) (V := aaT n) 2) J :=
    (truncate (E := V n) (V := aaT n) 2).contDiff.contDiffAt
  have hc := contDiffAt_fst.comp J ((aEy n).contDiff.contDiffAt.comp J ht)
  exact (hJ.contDiffAt_map_inverse.comp J hc).contDiffWithinAt
theorem lNN (n : ℕ) :
    Qt (fVk n) (bTS n 1) :=
  (jPq n).continuousOn.fst.snd
theorem lNO (n : ℕ) :
    Qt (fVl n) (bTS n 1) :=
  (jPq n).continuousOn.snd.fst
theorem lNP (n : ℕ) :
    Qt (fVm n) (bTS n 1) := by
  have hg := lNN n
  have hR := lNO n
  have hd : Qt (bdv 2 (ewn n)) (bTS n 1) :=
    (jPq n).continuousOn.snd.snd
  apply continuousOn_pi.mpr
  intro d
  apply continuousOn_pi.mpr
  intro l
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_pi.mpr
  intro m
  have heval := hd.clm_apply (continuousOn_const (c := EuclideanSpace.single d 1))
  exact (continuousOn_pi.mp (continuousOn_pi.mp
    (continuousOn_pi.mp (continuousOn_pi.mp heval l) j) k) m).add
    (jPo
      (fun i j l => continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp hg i) j) l)
      (fun l j k m => continuousOn_pi.mp (continuousOn_pi.mp
        (continuousOn_pi.mp (continuousOn_pi.mp hR l) j) k) m)
      d l j k m)
theorem wQR (n : ℕ) :
    Qt (jPn n) (bTS n 1) := by
  have hI := (gFE n).continuousOn
  have hk := lNP n
  apply continuousOn_pi.mpr
  intro i
  apply continuousOn_pi.mpr
  intro l
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_pi.mpr
  intro m
  exact continuousOn_finsetSum _ (fun d _ =>
    ((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hI.clm_apply continuousOn_const)).mul
        (continuousOn_pi.mp (continuousOn_pi.mp (continuousOn_pi.mp
          (continuousOn_pi.mp (continuousOn_pi.mp hk d) l) j) k) m))
end PoincareMT.nD.aDt
end
section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
open aaI aaI.Bootstrap
variable {n : ℕ} {J : Set ℝ} (F : bY n (Qa ℝ (Fin n)) J)
theorem jPv :
    Qo ℝ ∞ (fun p : ℝ × Qa ℝ (Fin n) =>
      (F.metric p.1).jd p.2) (J ×ˢ univ) := by
  simpa only [RiemannianMetric.irS] using
    F.smooth.eTW
      isOpen_univ (contMDiffOn_id (I := 𝓡 n))
set_option synthInstance.maxHeartbeats 400000 in
theorem pto (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (x : Qa ℝ (Fin n)) :
    Ja (fun s => (F.metric s).jd x)
      (a0J n (ah6 2
        (fun p : ℝ × Qa ℝ (Fin n) =>
          (F.metric p.1).jd p.2) (t, x))) t := by
  have hinv (y : Qa ℝ (Fin n)) (_hy : y ∈ (univ : Set _)) :
      (mfderiv (𝓡 n) (𝓡 n) id y).IsInvertible := by
    rw [mfderiv_id]
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have heq := dRe F hJ isOpen_univ
    contMDiffOn_id hinv ht (mem_univ x)
  simp only [RiemannianMetric.irS] at heq
  have hpoint := F.jPv.contDiffAt (x := (t, x))
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hd := (hpoint.comp t (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
    (by simp)
  rw [a0J, Function.comp_apply, aRi]
  convert! hd.hasDerivAt using 1
  exact heq.symm
set_option synthInstance.maxHeartbeats 400000 in
theorem ptp (t : ℝ) (x : Qa ℝ (Fin n)) :
    ah6 2 (fun p : ℝ × Qa ℝ (Fin n) =>
      (F.metric p.1).jd p.2) (t, x) ∈ boI n := by
  change ((aEy n (ah6 2
    (fun p : ℝ × Qa ℝ (Fin n) =>
      (F.metric p.1).jd p.2) (t, x))).1).IsInvertible
  rw [aRi]
  convert! (F.metric t).akx x
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
  (P : byI)
  (R : asF F.flow.metric (aST F))
local notation "G" => aza
  (I := aST F) (F := F.flow) R
include P
theorem lMQ (p : (G).point) (r : ℝ) :
    m7 ((G).metric p.1) (((G).metric p.1).ball p.2 r) =
      m7 (F.flow.metric p.1)
        ((F.flow.metric p.1).ball (bwa R p) r) := by
  let t : (aST F).domain :=
    ⟨p.1, bPX R p⟩
  have h := lM5 R.product t (flF F P R t)
    (bwa R p) r
  change m7 (R.product.slices (t : ℝ)).abN
      ((R.product.slices (t : ℝ)).abN.ball
        (R.product.ag2 t p.2.val.2) r) = _ at h
  rw [ebq R t p.2] at h
  exact h
theorem wNG (E0 : aHV g0) (p : (G).point) :
    flB ((G).metric p.1) p.2 := by
  have hp := bPX R p
  have hm := wOc
    (F.flow.metric p.1) (F.flow.connection p.1) (by norm_num)
    (eTQ F P.curvature hp)
    (fun x v => M04.c0D (F.flow.connection p.1) x
      (fU0 P.curvature E0 F p.1 hp x) v)
    (bwa R p)
  intro r s hrs
  change m7 ((G).metric p.1) (((G).metric p.1).ball p.2 s) /
      ENNReal.ofReal (s : ℝ) ^ 3 ≤
    m7 ((G).metric p.1) (((G).metric p.1).ball p.2 r) /
      ENNReal.ofReal (r : ℝ) ^ 3
  rw [lMQ F P R p s, lMQ F P R p r]
  exact hm hrs
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
theorem prN {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    (x : Qa ℝ (Fin n)) {eta : ℝ} (jh : 0 < eta) :
    ∃ zeta : ℝ, 0 < zeta ∧
      ∀ (h : RiemannianMetric n (Qa ℝ (Fin n))) (Dh : aO h),
        (∀ j ≤ 2, ∀ a b : Fin n, ‖iteratedFDeriv ℝ j (fun y =>
          h.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b) -
            g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
              (EuclideanSpace.basisFun (Fin n) ℝ b)) x‖ ≤ zeta) →
        |Dh.aF x - D.aF x| < eta := by
  let E := Qa ℝ (Fin n)
  let J := ah6 2 (fun z : ℝ × E => g.jd z.2) (0, x)
  have hJ : (aEy n J).1.IsInvertible := by
    rw [aRi]
    exact g.akx x
  have hc : Ql (bJf ∘ aEy n) J :=
    (ira hJ).continuousAt.comp
      (aEy n).continuous.continuousAt
  obtain ⟨rho, jD, lZ⟩ := Metric.continuousAt_iff.mp hc eta jh
  obtain ⟨C, hC, hCb⟩ := irb
    (p := 2) (q := 2) (𝕜 := ℝ) (I := Fin n) (J := Fin n) (E := E) (F := ℝ)
  let zeta := rho / (2 * (C + 1))
  have axi : 0 < zeta := div_pos jD (by positivity)
  have cQ : C * zeta < rho := by
    have heq : zeta * (2 * (C + 1)) = rho :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨zeta, axi, ?_⟩
  intro h Dh hb
  let f : E → Fin n → Fin n → ℝ := fun y a b =>
    h.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) -
      g.jd y (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b)
  have hs (a b : Fin n) : Qk ℝ ∞ (fun y => f y a b) x :=
    (((h.afL x).clm_apply contDiffAt_const).clm_apply
      contDiffAt_const).sub
      (((g.afL x).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const)
  have heq : (fun y => ContinuousLinearMap.a77
      (p := 2) (q := 2) (𝕜 := ℝ) (f y)) =
      (fun y => h.jd y - g.jd y) := by
    funext y
    simpa only [f, EuclideanSpace.basisFun_apply, sub_apply] using
      ContinuousLinearMap.fU2
        (h.jd y - g.jd y)
  have nQ (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j h.jd x -
        iteratedFDeriv ℝ j g.jd x‖ ≤ C * zeta := by
    have hbound := hCb j f x (fun a b => (hs a b).of_le
      (by exact_mod_cast le_top)) zeta (hb j hj)
    rw [heq] at hbound
    change ‖iteratedFDeriv ℝ j
      (h.jd - g.jd) x‖ ≤ _ at hbound
    rwa [iteratedFDeriv_sub_apply
      ((h.afL x).of_le (by exact_mod_cast le_top))
      ((g.afL x).of_le (by exact_mod_cast le_top))] at hbound
  let Jh := ah6 2 (fun z : ℝ × E => h.jd z.2) (0, x)
  have hdist : dist Jh J < rho := by
    apply lt_of_le_of_lt _ cQ
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC axi.le)).mpr
    intro j
    exact nQ j (by omega)
  have hvalue := lZ hdist
  change dist (bJf (aEy n Jh))
    (bJf (aEy n J)) < eta at hvalue
  have hh : bJf (aEy n Jh) = Dh.aF x := by
    rw [aRi]
    exact fTh Dh x
  have hg : bJf (aEy n J) = D.aF x := by
    rw [aRi]
    exact fTh D x
  rwa [hh, hg, Real.dist_eq] at hvalue
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
variable {g0 : k5} (F : ao0 g0)
  (P : byI)
  (R : asF F.flow.metric (aST F))
local notation "G" => aza
  (I := aST F) (F := F.flow) R
include P
theorem prP {b : ℝ} (hb : b ∈ Ico 0 F.lifetime) :
    ∃ B : ℝ, ∀ p : (G).point, p.1 ≤ b → (G).scalar p ≤ B := by
  obtain ⟨B, _, hbound⟩ := M10.iq9 F.flow
    (I := Icc 0 b) ⟨fun t ht => eTQ F P.curvature
      ⟨ht.1, ht.2.trans_lt hb.2⟩, F.bf1 b hb.1 hb.2⟩
  refine ⟨B, ?_⟩
  intro p hp
  exact (lMV (I := aST F) (F := F.flow)
    R (flF F P R) p).le.trans
    ((le_abs_self _).trans (hbound p.1
      ⟨(bPX R p).1, hp⟩ (bwa R p)))
theorem prQ (p : ℕ → (G).point)
    (hscalar : Tendsto (fun k => (G).scalar (p k)) atTop atTop) :
    Tendsto (fun k => (p k).1) atTop (𝓝 F.lifetime) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · exact Eventually.of_forall fun k =>
        hneg.trans_le (bPX R (p k)).1
    · obtain ⟨B, hbound⟩ := prP F P R
        ⟨le_of_not_gt hneg, ha⟩
      filter_upwards [hscalar.eventually_gt_atTop B] with k hk
      by_contra h
      exact (not_le_of_gt hk) (hbound (p k) (le_of_not_gt h))
  · intro b hb
    exact Eventually.of_forall fun k =>
      (bPX R (p k)).2.trans hb
theorem prR (p : ℕ → (G).point)
    (hscalar : Tendsto (fun k => (G).scalar (p k)) atTop atTop) :
    Tendsto (fun k => (G).scalar (p k) * (p k).1) atTop atTop :=
  Filter.Tendsto.atTop_mul_pos F.ayl hscalar
    (prQ F P R p hscalar)
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 16
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open M36 aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
noncomputable local instance wKd :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance wKe :
    Qh ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbl :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbm :
    Qh ℝ (afh 3) := Prod.normedSpace
noncomputable def apG (t : ℝ) (x : E) : aaT 3 :=
  (1 - t) • asv x +
    t • ahr.smulRight ahr
theorem b2f (t : ℝ) :
    Jb ℝ ∞ (apG t) := by
  have h : Jb ℝ ∞ (fun x : E => (1 - t) • asv x) :=
    cmW.const_smul (1 - t)
  exact h.add contDiff_const
theorem pqG (t : ℝ) (theta : aZ) (s : ℝ) :
    eTE (ab6 t (chartAt E₂ theta)) s =
      apG t := by
  funext p
  apply cg4
  intro i j
  rw [bMn, jOB]
  simp only [apG, asv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, dcP,
    bXy]
  simp only [bv8, Prod.fst_add, add_zero]
  ring
theorem gE8 (t : ℝ) (x : E) :
    fderiv ℝ (apG t) x =
      (1 - t) • fderiv ℝ asv x := by
  exact (((cmW.differentiable (by simp) x).hasFDerivAt.const_smul
    (1 - t)).add_const (t • ahr.smulRight ahr)).fderiv
theorem lMj (t : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (apG t)) x =
      (1 - t) • fderiv ℝ (fderiv ℝ asv) x := by
  have heq : fderiv ℝ (apG t) =
      fun y => (1 - t) • fderiv ℝ asv y :=
    funext (gE8 t)
  rw [heq]
  exact (((cmW.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) x).hasFDerivAt.const_smul (1 - t)).fderiv
noncomputable def bv9 (t : ℝ) : afh 3 :=
  aax (apG t) 0
theorem wKf (t : ℝ) :
    bv9 t = (1 - t) • b19 +
      (t • ahr.smulRight ahr, 0, 0) := by
  simp only [bv9, b19, aax,
    gE8, lMj]
  simp only [apG, Prod.smul_mk, Prod.mk_add_mk, add_zero]
theorem lLN : Qm bv9 := by
  rw [show bv9 = fun t : ℝ => (1 - t) • b19 +
      (t • ahr.smulRight ahr, 0, 0) from
    funext wKf]
  fun_prop
theorem jOG (t : ℝ) (B : abl)
    (theta : aZ) (s : ℝ) :
    (fun p => amj (b2e t B) theta s p -
      asv p) =
        fun p => amj B theta s p - apG t p := by
  rw [← jN8 theta s, ← pqG t theta s]
  funext p
  apply cg4
  intro i j
  simp only [amj, sub_apply, bMn,
    gE6]
  ring
theorem gFb {epsilon t : ℝ}
    {B : abl} (hB : acF epsilon t B)
    (z : e8) (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    Qk ℝ ∞ (amj B z.1 z.2) 0 := by
  apply fTd
  intro i j
  have hzero : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
    rw [← aVm z.1]
    exact (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  exact (hB.1 z.1 i j).contDiffAt
    (((chartAt E₂ z.1).open_target.prod isOpen_Ioo).mem_nhds ⟨hzero, hz⟩)
theorem jOh {epsilon t : ℝ}
    (hepsilon : 0 < epsilon) (ht0 : 0 ≤ t) (ht : t < 1)
    {B : abl} (hB : acF epsilon t B)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ‖aax (amj B z.1 z.2) 0 - bv9 t‖ ≤
      810 * epsilon := by
  have hflat := wJ1 ht0 ht hB
  have h := lLI hepsilon hflat horder z hz
  rw [b19, ← ewb
    (jN9 hflat z hz) cmW.contDiffAt,
    jOG, ewb
      (gFb hB z hz)
      (b2f t).contDiffAt] at h
  exact h
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afbB :
    Qd (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbC :
    Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem wKD (m : ℕ) {a : ℝ}
    (ha : 0 < a) (Z : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g) (x : E),
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ Z) →
      ∀ j ≤ m, D.aah j x ≤ C := by
  classical
  obtain ⟨G, hG, bTP⟩ := lLB m ha Z
  obtain ⟨R, hR, kq⟩ := wKA m ha Z
  choose C hC hbound using fun i : Fin (m + 1) =>
    pql 4 i.val ha hG
  let B := 1 + ∑ i : Fin (m + 1), C i * R
  have hsum : 0 ≤ ∑ i : Fin (m + 1), C i * R :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hC i).le hR)
  refine ⟨B, by dsimp [B]; linarith only [hsum], ?_⟩
  intro g D x hell qO j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h := hbound i g D D.wX D.cYF
    x R hR hell
    (fun l hl b c d => bTP g x hell (fun q hq => qO q (by omega))
      l (hl.trans hj) b c d)
    (fun l hl b => kq g D x hell qO l (hl.trans hj) b)
  change D.aah j x ≤ C i * R at h
  exact h.trans ((Finset.single_le_sum
    (fun k _ => mul_nonneg (hC k).le hR) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))
theorem wKE (m : ℕ) {a : ℝ}
    (ha : 0 < a) (Z : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {M : Type*} [Qb M]
      [Qg E M] [Qi (𝓡 3) ∞ M],
      ∀ (g : RiemannianMetric 3 M) (D : aO g)
        {f : E → M} {U : Set E}, IsOpen U →
      Qj (𝓡 3) (𝓡 3) ∞ f U →
      (∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible) →
      ∀ x ∈ U,
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.c7 f x v v) →
      (∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j (g.c7 f) x‖ ≤ Z) →
      ∀ j ≤ m, D.aah j (f x) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := wKD m ha Z
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ g D f U hU hf hinv x hx hell qO j hj
  obtain ⟨gE, DE, V, hV, hxV, hVU, d7⟩ :=
    RiemannianMetric.aIZ hU hx (g.c7 f)
      (fun y hy => (g.aii
        (hf.contMDiffAt (hU.mem_nhds hy))).contDiffWithinAt)
      (fun y _ v w => g.symm (f y) _ _)
      (fun y hy v hv => by
        apply g.pos (f y)
        intro hz
        apply hv
        apply (hinv y hy).injective
        rw [map_zero]
        exact hz)
  have heq : gE.jd =ᶠ[𝓝 x] g.c7 f :=
    eventually_of_mem (hV.mem_nhds hxV) d7
  have jyy : ∀ v : E, a * ‖v‖ ^ 2 ≤ gE.inner x v v := by
    intro v
    change a * ‖v‖ ^ 2 ≤ gE.jd x v v
    rw [heq.eq_of_nhds]
    exact hell v
  have wKF : ∀ l ≤ m + 2, ‖iteratedFDeriv ℝ l gE.jd x‖ ≤ Z := by
    intro l hl
    rw [(heq.iteratedFDeriv ℝ l).eq_of_nhds]
    exact qO l hl
  have hnorm := DE.ckG D hV (hf.mono hVU)
    (fun y hy => hinv y (hVU hy))
    (fun y hy v w => congrArg (fun B => B v w) (d7 y hy)) j hxV
  rw [← hnorm]
  exact hbound gE DE x jyy wKF j hj
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afa1 :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afa2 :
    Qh ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afa3 :
    Qd (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afa4 :
    Qh ℝ (afh 3) := Prod.normedSpace
theorem jOy
    {M : Type*} [Qb M] [Qg E M]
    [Qi (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    {x : E} (hx : x ∈ U) (C : ℝ) (u v : E)
    (hJ : aax (g.c7 f) x ∈ bk6 C u v) :
    ∃ p q : Qe (𝓡 3) (f x), aO.afl g (f x) p q ∧
      D.oH (f x) p q < C⁻¹ * D.aF (f x) := by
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
  have htwo : aax gE.jd x =
      aax (g.c7 f) x := by
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  obtain ⟨p, q, horth, aby⟩ := wJQ DE x C u v (htwo ▸ hJ)
  have ad5 (y : E) (hy : y ∈ V) (a b : E) :
      gE.inner y a b = g.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y a)
        (mfderiv (𝓡 3) (𝓡 3) f y b) :=
    congrArg (fun B => B a b) (d7 y hy)
  let L := mfderiv (𝓡 3) (𝓡 3) f x
  have hscalar := (iqF DE D
    (hf.contMDiffAt (hU.mem_nhds hx))
    (eventually_of_mem (hV.mem_nhds hxV) (fun y hy => hinv y (hVU hy)))
    (eventually_of_mem (hV.mem_nhds hxV) ad5)).1
  have b1Q : DE.oH x p q = D.oH (f x) (L p) (L q) := by
    unfold aO.oH
    rw [DE.bdj D hV (hf.mono hVU) ad5 hxV,
      ad5 x hxV p p, ad5 x hxV q q, ad5 x hxV p q]
  refine ⟨L p, L q, ?_, ?_⟩
  · exact ⟨(ad5 x hxV p p).symm.trans horth.1,
      (ad5 x hxV q q).symm.trans horth.2.1,
      (ad5 x hxV p q).symm.trans horth.2.2⟩
  · rw [← b1Q, hscalar]
    exact aby
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open M36
local notation "E" => cZ
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable local instance afal : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afam : Qh ℝ V :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 800000 in
theorem wJc
    (m : ℕ) {a : ℝ} (ha : 0 < a) (B0 : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : RiemannianMetric 3 E) (D : aO g)
      (U : Set E), IsOpen U → ∀ (B : E → V), Qo ℝ ∞ B U →
      ∀ (x : E), x ∈ U → ∀ rho : ℝ, 0 ≤ rho →
      (∀ v : E, a * ‖v‖ ^ 2 ≤ g.inner x v v) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j g.jd x‖ ≤ B0) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (B - g.jd) x‖ ≤ rho) →
      aYV g D (fun y v => B y (v 0) (v 1)) m x ≤
        C * rho ^ 2 := by
  classical
  obtain ⟨G, hG, bTP⟩ := lLB m ha B0
  choose A hA aUl using fun j : Fin (m + 1) =>
    pql 2 j ha hG
  let C := 1 + ∑ j : Fin (m + 1), (A j) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro g D U hU B hB x hx rho jD hell qO hbase
  have hg : Jb ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨F, hF, heq⟩ := flp hU (hB.sub hg.contDiffOn) hx
  let T : r6 3 E 2 := fun y v => F y (v 0) (v 1)
  have hT : vX T := ebg hF
  have hcoeff (j : ℕ) (hj : j ≤ m) (b : Fin 2 → Fin 3) :
      ‖iteratedFDeriv ℝ j (aXp T b) x‖ ≤ rho := by
    have h1 := norm_iteratedFDeriv_clm_apply_const (hF.contDiffAt (x := x))
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := e (b 0))
    have h2 := norm_iteratedFDeriv_clm_apply_const
      (((hF.contDiffAt (x := x)).clm_apply (contDiffAt_const (c := e (b 0)))))
      (show (j : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top) (c := e (b 1))
    simp only [(e).norm_eq_one, one_mul] at h1 h2
    apply (h2.trans h1).trans
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    exact hbase j hj
  have hTeq : ∀ᶠ y in nhds x,
      T y = (fun v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) := by
    filter_upwards [heq] with y hy
    funext v
    change F y (v 0) (v 1) = _
    rw [hy]
    rfl
  have hbound (j : Fin (m + 1)) :
      g.acp (D.aaC (k := 2)
        (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x ≤ A j * rho := by
    have hn : g.acp (D.aaC T j) x =
        g.acp (D.aaC (k := 2)
          (fun y v => B y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x := by
      unfold RiemannianMetric.acp
      rw [(eTz D hTeq j).self_of_nhds]
    rw [← hn]
    exact aUl j g D T hT x rho jD hell
      (fun l hl => bTP g x hell qO l (by omega))
      (fun l hl b => hcoeff l (by omega) b)
  unfold aYV
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ j : Fin (m + 1), (A j * rho) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (by unfold RiemannianMetric.acp; positivity)
        (mul_nonneg (hA j).le jD)).mpr
      exact hbound j
    _ = (∑ j : Fin (m + 1), (A j) ^ 2) * rho ^ 2 := by
      simp only [mul_pow, Finset.sum_mul]
    _ ≤ C * rho ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg rho)
      dsimp [C]
      linarith
theorem lL7 {J : Set ℝ}
    (F : bY 3 E J) :
    Qo ℝ ∞ (fun p : ℝ × E => (F.metric p.1).jd p.2)
      (J ×ˢ univ) := by
  have h := bdY F isOpen_univ
    (contMDiff_id.contMDiffOn : Qj (𝓡 3) (𝓡 3) ∞ id univ)
  apply h.congr
  intro p _
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change (F.metric p.1).inner p.2 v w =
    (F.metric p.1).inner p.2 (mfderiv (𝓡 3) (𝓡 3) id p.2 v)
      (mfderiv (𝓡 3) (𝓡 3) id p.2 w)
  rw [mfderiv_id]
  rfl
theorem jOt {g0 : k5}
    (S : ao0 g0) (m : ℕ) :
    Qt (fun p : ℝ × E =>
      iteratedFDeriv ℝ m (S.flow.metric p.1).jd p.2)
      (Ico 0 S.lifetime ×ˢ univ) :=
  (cSA (lL7 S.flow)
    (uniqueDiffOn_Ico _ _) isOpen_univ m).continuousOn
theorem iq0 {g0 : k5}
    (S : ao0 g0) {H : ℝ} (hH : H < S.lifetime)
    {K : Set E} (hK : Qf K) (m : ℕ) :
    ∃ a : ℝ, 0 < a ∧ ∃ B : ℝ, ∀ t ∈ Icc 0 H, ∀ x ∈ K,
      (∀ v : E, a * ‖v‖ ^ 2 ≤ (S.flow.metric t).inner x v v) ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (S.flow.metric t).jd x‖ ≤ B) := by
  classical
  have hsub : Icc (0 : ℝ) H ×ˢ K ⊆ Ico 0 S.lifetime ×ˢ (univ : Set E) :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt hH⟩, mem_univ _⟩
  have hcompact : Qf (Icc (0 : ℝ) H ×ˢ K) := isCompact_Icc.prod hK
  have hc := (lL7 S.flow).continuousOn.mono hsub
  obtain ⟨a, ha, hell⟩ := b4G hcompact hc
    (fun p _ v hv => (S.flow.metric p.1).pos p.2 v hv)
  choose B hB using fun j : Fin (m + 1) => hcompact.exists_bound_of_continuousOn
    ((jOt S j).mono hsub)
  let B0 := ∑ j : Fin (m + 1), |B j|
  refine ⟨a, ha, B0, ?_⟩
  intro t ht x hx
  refine ⟨hell (t, x) ⟨ht, hx⟩, ?_⟩
  intro j hj
  have hbound := hB ⟨j, by omega⟩ (t, x) ⟨ht, hx⟩
  apply hbound.trans
  apply (le_abs_self _).trans
  dsimp only [B0]
  exact Finset.single_le_sum (fun q _ => abs_nonneg (B q))
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (m + 1)))
theorem wFZ {g0 : k5}
    (S : anL g0) {H : ℝ} (hH : H < S.base.lifetime)
    {K : Set E} (hK : Qf K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 H,
      ∀ (g : RiemannianMetric 3 E), g = S.metric t → ∀ (D : aO g),
      ∀ (U : Set E), IsOpen U →
      ∀ (B : E → V), Qo ℝ ∞ B U → ∀ x ∈ K, x ∈ U →
      ∀ rho : ℝ, 0 ≤ rho →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j (B - g.jd) x‖ ≤ rho) →
      aYV g D
        (fun y v => B y (v 0) (v 1)) m x ≤ C * rho ^ 2 := by
  obtain ⟨a, ha, B0, dSX⟩ :=
    iq0 S.base hH hK (m + 1)
  obtain ⟨C, hC, hbound⟩ := wJc m ha B0
  refine ⟨C, hC, ?_⟩
  intro t ht g d7 D U hU B hB x hx hxU rho jD hdiff
  subst g
  obtain ⟨hell, qO⟩ := dSX t ht x hx
  exact hbound (S.metric t) D U hU B hB x hxU rho jD hell qO hdiff
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.rH
local notation "E" => cZ
noncomputable local instance : Qd (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qh ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem flw (g₀ : k5)
    {K : Set E} (hK : Qf K) (j : ℕ) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ eta : ℝ, 0 < eta → eta ≤ delta →
      j ≤ ⌊eta⁻¹⌋₊ ∧ K ⊆ g₀.metric.ball 0 eta⁻¹ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (((M36.bGb g₀).continuous.comp continuous_norm).continuousOn)
  have hden : 0 < |B| + (j : ℝ) + 1 := by positivity
  refine ⟨(|B| + (j : ℝ) + 1)⁻¹, inv_pos.mpr hden, ?_⟩
  intro eta jh cQ
  have hinv := one_div_le_one_div_of_le jh cQ
  simp only [one_div, inv_inv] at hinv
  refine ⟨(Nat.le_floor_iff (inv_pos.mpr jh).le).mpr (by linarith [abs_nonneg B]), ?_⟩
  intro x hx
  change g₀.metric.edist 0 x < ENNReal.ofReal eta⁻¹
  rw [M36.cht, ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr jh)]
  have hb : M36.acJ g₀ ‖x‖ ≤ |B| :=
    (le_abs_self _).trans ((hB x hx).trans (le_abs_self B))
  linarith [Nat.cast_nonneg (α := ℝ) j]
theorem gE2
    (g₀ : k5)
    (S : ℕ → l5.{u})
    (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
    (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ)
    (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
    (jh : Tendsto eta atTop (𝓝 0))
    (j : ℕ) {K : Set E} (hK : Qf K) :
    Qz (fun n => iteratedFDeriv ℝ j (Q n).a0U)
      (iteratedFDeriv ℝ j g₀.metric.jd) atTop K := by
  obtain ⟨C, hC, hbound⟩ := azy.jOv
    g₀ hK j
  obtain ⟨delta, hdelta, hdomain⟩ := flw g₀ hK j
  have aSS : ∀ᶠ n in atTop, j ≤ ⌊(eta n)⁻¹⌋₊ ∧ K ⊆ g₀.metric.ball 0 (eta n)⁻¹ := by
    filter_upwards [jh.eventually (gt_mem_nhds hdelta)] with n hn
    exact hdomain (eta n) (Q n).aIP hn.le
  have yJ : Tendsto (fun n => C * eta n) atTop (𝓝 0) := by
    simpa only [mul_zero] using jh.const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  filter_upwards [aSS, yJ.eventually (gt_mem_nhds hepsilon)] with n hn zL
  intro x hx
  have hB : Qk ℝ ∞ (Q n).a0U x :=
    (Q n).flx.contDiffAt
      ((Q n).toPartialDiffeomorph.open_source.mem_nhds (hn.2 hx))
  have hg := g₀.metric.afL x
  have hb := hbound (S n) (g n) (tip n) (scale n) (eta n) (Q n) hn.1 hn.2 x hx
  rw [iteratedFDeriv_sub_apply
    (hB.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))] at hb
  simpa only [dist_eq_norm, norm_sub_rev] using hb.trans_lt zL
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c d : ℝ} {U : Set C.carrier}
theorem pob
    (e : rJ F C origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hc : 0 < c) (hcd : c < d)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (hpre : Disjoint F.lG
      (Ioo (F.event (origin + c / scale) hT).kQ (origin + c / scale)))
    (hJ : Ico (origin + c / scale) (origin + d / scale) ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioo (origin + c / scale) (origin + d / scale)))
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    (hret : ∀ x ∈ U, ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).acu) :
    ∃ e' : rJ F C origin scale (Ico 0 d) U,
      (∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
        e'.forward s hs' x = e.forward s hs x) ∧
      ∀ x, e'.forward c ⟨hc.le, hcd⟩ x =
        (F.event (origin + c / scale) hT).abT.map
          (((F.event (origin + c / scale) hT).abr
            ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) := by
  classical
  let bridge := lKJ e hU hT r hr hr'
  have bix : bridge.source = U := wEP e hU hT r hr hr' hret
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    dsimp only
    linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hst]
  have chs (s : ℝ) (hs : s < d) (hcs : c ≤ s) :
      origin + s / scale ∈ Ico (origin + c / scale) (origin + d / scale) :=
    ⟨lB.monotone hcs, lB hs⟩
  let post (s : ℝ) (hs : s < d) (hcs : c ≤ s) :=
    F.c2v hJ hNo ⟨origin + s / scale, chs s hs hcs⟩
  let chart (s : ℝ) (hs : s ∈ Ico 0 d) :
      PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hsc : s < c then aWD e hU s ⟨hs.1, hsc⟩
    else bridge.trans (post s hs.2 (le_of_not_gt hsc)).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Ico 0 d) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change bridge.source ∩ bridge ⁻¹' (univ : Set (F.slice (origin + c / scale)).carrier) = U
      simp only [preimage_univ, inter_univ, bix]
  have aeP (s : ℝ) (hs : s ∈ Ico 0 d) (hsc : s < c) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hs.1, hsc⟩ x := by
    dsimp only [chart]
    rw [dif_pos hsc]
    rfl
  have aw7 (s : ℝ) (hs : s ∈ Ico 0 d) (hcs : c ≤ s) (x : C.carrier) :
      chart s hs x = post s hs.2 hcs (bridge x) := by
    dsimp only [chart]
    rw [dif_neg (not_lt_of_ge hcs)]
    rfl
  have lKK (hs : c < d) (y : (F.slice (origin + c / scale)).carrier) :
      post c hs le_rfl y = y := by
    dsimp only [post, kW.c2v]
    exact az4.bqI _ y
  have lKL (s : ℝ) (hs : s ∈ Ico 0 d) (hcs : c ≤ s)
      (bd8 : origin + s / scale ∈ F.lG) : s = c := by
    apply le_antisymm _ hcs
    by_contra hsc
    exact Set.disjoint_left.mp hNo bd8 ⟨lB (lt_of_not_ge hsc), lB hs.2⟩
  let e' : rJ F C origin scale (Ico 0 d) U := {
    iO := e.iO
    aJd := ordConnected_Ico
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsc : s < c
      · exact e.afN (mem_image_of_mem _ ⟨hs.1, hsc⟩)
      · exact hJ (chs s hs.2 (le_of_not_gt hsc))
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := by
      intro s hs x hx
      exact (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      intro s hs y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro a b hab hK hfree s hs t ht hs' ht' x hx
      by_cases hsc : s < c
      · by_cases htc : t < c
        · rw [aeP s hs hsc x, aeP t ht htc x]
          exact e.aNd a b hab hK hfree
            s ⟨hs.1, hsc⟩ t ⟨ht.1, htc⟩ hs' ht' x hx
        · exact (Set.disjoint_left.mp hfree hT
            ⟨hs'.1.trans_lt (lB hsc),
              (lB.monotone (le_of_not_gt htc)).trans ht'.2⟩).elim
      · by_cases htc : t < c
        · exact (Set.disjoint_left.mp hfree hT
            ⟨ht'.1.trans_lt (lB htc),
              (lB.monotone (le_of_not_gt hsc)).trans hs'.2⟩).elim
        · rw [aw7 s hs (le_of_not_gt hsc) x, aw7 t ht (le_of_not_gt htc) x]
          exact F.jNG hJ hNo hab hK hfree
            ⟨origin + s / scale, chs s hs.2 (le_of_not_gt hsc)⟩
            ⟨origin + t / scale, chs t ht.2 (le_of_not_gt htc)⟩ hs' ht' (bridge x)
    bcA := by
      intro s hs bd8 _ aXo
      rintro _ ⟨x, hx, rfl⟩
      by_cases hsc : s < c
      · rw [aeP s hs hsc x]
        obtain ⟨t, ht, hts⟩ := aXo
        exact e.bcA s ⟨hs.1, hsc⟩ bd8
          ⟨t, ⟨ht.1, hts.trans hsc⟩, hts⟩ (mem_image_of_mem _ hx)
      · have hseq := lKL s hs (le_of_not_gt hsc) bd8
        subst s
        rw [aw7 c hs le_rfl x, lKK hs.2]
        exact wEQ e hU hT r hr hr' hret hx
    aVR := by
      intro s hs bd8 _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hsc : s < c
      · rw [aeP t ht (hts.trans hsc) x]
        exact e.aVR s ⟨hs.1, hsc⟩ bd8
          t ⟨ht.1, hts.trans hsc⟩ ht' x hx
      · have hseq := lKL s hs (le_of_not_gt hsc) bd8
        subst s
        rw [aeP t ht hts x]
        rw [iqi e hT hpre
          t ⟨ht.1, hts⟩ r hr ht' hr' x hx]
        exact hret x hx
    aY5 := by
      intro s hs bd8 _ t ht ht' x hx
      have hts : t < s := lB.lt_iff_lt.mp ht'.2
      by_cases hsc : s < c
      · rw [aeP t ht (hts.trans hsc) x, aeP s hs hsc x]
        exact e.aY5 s ⟨hs.1, hsc⟩ bd8
          t ⟨ht.1, hts.trans hsc⟩ ht' x hx
      · have hseq := lKL s hs (le_of_not_gt hsc) bd8
        subst s
        rw [aeP t ht hts x, aw7 c hs le_rfl x, lKK hs.2]
        rw [iqi e hT hpre
          t ⟨ht.1, hts⟩ r hr ht' hr' x hx]
        rfl
  }
  refine ⟨e', ?_, ?_⟩
  · intro s hs hs' x
    exact aeP s hs' hs.2 x
  · intro x
    change chart c ⟨hc.le, hcd⟩ x = _
    rw [aw7 c ⟨hc.le, hcd⟩ le_rfl x, lKK hcd]
    rfl
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
local notation "V" => aaT 3
noncomputable local instance afcb : Qd V :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afcc : Qh ℝ V :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance afcd :
    Qd (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance afce : Qh ℝ (afh 3) :=
  Prod.normedSpace
theorem pru
    {fseq : ℕ → E → V} {f : E → V} {x : E}
    (h : ∀ m : ℕ, m ≤ 2 → Tendsto
      (fun k => iteratedFDeriv ℝ m (fseq k) x) atTop
      (𝓝 (iteratedFDeriv ℝ m f x))) :
    Tendsto (fun k => aax (fseq k) x) atTop
      (𝓝 (aax f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro eta jh
  have hj (m : ℕ) (hm : m ≤ 2) := Metric.tendsto_nhds.mp
    (h m hm) (eta / 2) (half_pos jh)
  filter_upwards [hj 0 (by omega), hj 1 (by omega), hj 2 le_rfl] with k h0 h1 h2
  simp only [dist_eq_norm] at h0 h1 h2 ⊢
  apply (flf _ _ x ?_).trans_lt (half_lt_self jh)
  intro m hm
  interval_cases m
  · exact h0.le
  · exact h1.le
  · exact h2.le
theorem prw
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    {p : ℝ × E} (hp : p ∈ U) :
    Tendsto (fun k => aax (fun x => fseq k (p.1, x)) p.2) atTop
      (𝓝 (aax (fun x => f (p.1, x)) p.2)) :=
  pru (fun m _ => lMJ h hp m)
theorem wMC
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    (hsymm : ∀ p ∈ U, ∀ᶠ k in atTop, ∀ v w, fseq k p v w = fseq k p w v)
    {p : ℝ × E} (hp : p ∈ U) (v w : E) : f p v w = f p w v := by
  have hpoint := (h.fln isCompact_singleton (singleton_subset_iff.mpr hp)).tendsto_at
    (mem_singleton p)
  have heval (u z : E) : Continuous (fun A : V => A u z) := by fun_prop
  have hleft := (heval v w).continuousAt.tendsto.comp hpoint
  have hright := (heval w v).continuousAt.tendsto.comp hpoint
  apply tendsto_nhds_unique hleft
  exact hright.congr' ((hsymm p hp).mono fun k hk => hk w v)
theorem prx
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    {p : ℝ × E} (hp : p ∈ U) {a : ℝ}
    (hell : ∀ᶠ k in atTop, ∀ v : E, a * ‖v‖ ^ 2 ≤ fseq k p v v)
    (v : E) : a * ‖v‖ ^ 2 ≤ f p v v := by
  have hpoint := (h.fln isCompact_singleton (singleton_subset_iff.mpr hp)).tendsto_at
    (mem_singleton p)
  have heval : Continuous (fun A : V => A v v) := by fun_prop
  exact ge_of_tendsto (heval.continuousAt.tendsto.comp hpoint)
    (hell.mono fun k hk => hk v)
theorem wMD
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    {p : ℝ × E} (hp : p ∈ U) {a : ℝ} (ha : 0 < a)
    (hell : ∀ᶠ k in atTop, ∀ v : E, a * ‖v‖ ^ 2 ≤ fseq k p v v)
    (v : E) (hv : v ≠ 0) : 0 < f p v v :=
  (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
    (prx h hp hell v)
theorem wME
    {fseq : ℕ → ℝ × E → V} {f : ℝ × E → V} {U : Set (ℝ × E)}
    (h : aCh fseq f atTop U)
    (hinv : ∀ p ∈ U, (f p).IsInvertible)
    (aoC : ∀ p ∈ U, ∀ᶠ k in atTop,
      Ja (fun t => fseq k (t, p.2))
        (a5C 3 (aax (fun x => fseq k (p.1, x)) p.2)) p.1)
    {p : ℝ × E} (hp : p ∈ U) :
    Ja (fun t => f (t, p.2))
      (a5C 3 (aax (fun x => f (p.1, x)) p.2)) p.1 := by
  have oq := (h.smooth.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have htime : Ja (fun t => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have wMF : Ja (fun t => f (t, p.2))
      (fderiv ℝ f p (1, 0)) p.1 := oq.hasFDerivAt.comp_hasDerivAt p.1 htime
  have fO := (h.fderiv.fln isCompact_singleton
    (singleton_subset_iff.mpr hp)).tendsto_at (mem_singleton p)
  have heval : Continuous (fun A : (ℝ × E) →L[ℝ] V => A (1, 0)) := by fun_prop
  have wMG : Tendsto (fun k => fderiv ℝ (fseq k) p (1, 0)) atTop
      (𝓝 (fderiv ℝ f p (1, 0))) := heval.continuousAt.tendsto.comp fO
  have nQ := prw h hp
  have asQ := ((pry 3).contDiffAt
    ((ebl 3).mem_nhds (hinv p hp))).continuousAt.tendsto.comp nQ
  have heq : ∀ᶠ k in atTop,
      fderiv ℝ (fseq k) p (1, 0) =
        a5C 3 (aax (fun x => fseq k (p.1, x)) p.2) := by
    filter_upwards [h.bMy {p} isCompact_singleton
      (singleton_subset_iff.mpr hp), aoC p hp] with k hk hke
    have fUZ := (hk p (mem_singleton p)).differentiableAt (by simp)
    have wMH := fUZ.hasFDerivAt.comp_hasDerivAt p.1 htime
    exact wMH.unique hke
  have hop : fderiv ℝ f p (1, 0) =
      a5C 3 (aax (fun x => f (p.1, x)) p.2) :=
    tendsto_nhds_unique wMG (asQ.congr' (heq.mono fun _ hk => hk.symm))
  exact wMF.congr_deriv hop
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance afch :
    Qd (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afci :
    Qh ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem wMO
    (B : E → aaT 3) (hsmooth : Jb ℝ ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v) :
    ∃ g : RiemannianMetric 3 E, g.jd = B := by
  obtain ⟨g, hg⟩ := RiemannianMetric.kOi
    (M := E) (fun _ _ => rfl) (fun _ => B) B hsmooth.contMDiff
    (fun _ => hsymm) (fun _ _ _ => tendsto_const_nhds) (fun x => by
      obtain ⟨c, hc, hbound⟩ := bVW
        (isCompact_singleton (x := x)) hsmooth.continuous.continuousOn
        (fun y _ => hpos y)
      exact ⟨c, hc, Eventually.of_forall fun _ => hbound x (mem_singleton x)⟩)
  refine ⟨g, ?_⟩
  funext x
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => hg x v w
theorem wMP
    {g : RiemannianMetric 3 E} (D : aO g) (x v w : E) :
    a5C 3 (aax g.jd x) v w =
      -2 * D.e4 x v w := by
  let R := (show E →ₗ[ℝ] E →ₗ[ℝ] ℝ from M13.a9V D x).toContinuousBilinearMap
  have hR := eTD (EuclideanSpace.basisFun (Fin 3) ℝ) ((-2 : ℝ) • R)
  have hop : a5C 3 (aax g.jd x) =
      (-2 : ℝ) • R := by
    rw [hR]
    unfold a5C
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ePR D]
    rfl
  rw [hop]
  rfl
theorem wMQ
    (g0 : k5) {lifetime : ℝ} (bcr : 0 < lifetime)
    (B : ℝ × E → aaT 3)
    (oD : ∀ t ∈ Ico 0 lifetime, Jb ℝ ∞ (fun x => B (t, x)))
    (hsymm : ∀ t ∈ Ico 0 lifetime, ∀ x v w, B (t, x) v w = B (t, x) w v)
    (hpos : ∀ t ∈ Ico 0 lifetime, ∀ x v, v ≠ 0 → 0 < B (t, x) v v)
    (hsmooth : Qo ℝ ∞ B (Ico 0 lifetime ×ˢ univ))
    (ahL : ∀ x, B (0, x) = g0.metric.jd x)
    (aoC : ∀ t ∈ Ico 0 lifetime, ∀ x : E,
      HasDerivWithinAt (fun s => B (s, x))
        (a5C 3 (aax (fun y => B (t, y)) x))
        (Ico 0 lifetime) t) :
    ∃ F : bY 3 E (Ico 0 lifetime),
      F.metric 0 = g0.metric ∧ HEq (F.connection 0) g0.connection ∧
      ∀ t ∈ Ico 0 lifetime, (F.metric t).jd = fun x => B (t, x) := by
  classical
  choose g hg using fun t (ht : t ∈ Ico 0 lifetime) =>
    wMO (fun x => B (t, x))
      (oD t ht) (hsymm t ht) (hpos t ht)
  let G (t : ℝ) : RiemannianMetric 3 E :=
    if t = 0 then g0.metric else if ht : t ∈ Ico 0 lifetime then g t ht else g0.metric
  have hG0 : G 0 = g0.metric := by simp only [G, if_pos rfl]
  have hcoeff (t : ℝ) (ht : t ∈ Ico 0 lifetime) :
      (G t).jd = fun x => B (t, x) := by
    by_cases ht0 : t = 0
    · subst t
      rw [hG0]
      exact funext fun x => (ahL x).symm
    · simpa only [G, if_neg ht0, dif_pos ht] using hg t ht
  let D0 : aO (G 0) := hG0.symm ▸ g0.connection
  let D (t : ℝ) : aO (G t) :=
    if ht0 : t = 0 then ht0.symm ▸ D0 else (G t).a6k
  have hD0 : HEq (D 0) g0.connection := by
    simp only [D, dif_pos rfl]
    exact eqRec_heq _ _
  have wMR : RiemannianMetric.ahF G (Ico 0 lifetime) := by
    apply RiemannianMetric.evC
      (fun _ _ : E => rfl) G B _ (fun t ht x v w =>
        congrArg (fun C => C x v w) (hcoeff t ht))
    have hid : Qx (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × E => (p.1, p.2)) := contMDiff_fst.prodMk_space contMDiff_snd
    exact hsmooth.contMDiffOn.comp hid.contMDiffOn (fun _ hp => hp)
  refine ⟨{
    metric := G
    connection := D
    interval := ordConnected_Ico
    nontrivial := (Ico_infinite bcr).nontrivial
    smooth := wMR
    equation := ?_ }, hG0, hD0, hcoeff⟩
  intro t ht x v w
  have hd : HasDerivWithinAt (fun s => B (s, x) v w)
      (a5C 3 (aax (fun y => B (t, y)) x) v w)
      (Ico 0 lifetime) t := by
    simpa using ((aoC t ht x).clm_apply
      (hasDerivWithinAt_const t (Ico 0 lifetime) (show E from v))).clm_apply
        (hasDerivWithinAt_const t (Ico 0 lifetime) (show E from w))
  rw [← hcoeff t ht, wMP (D t)] at hd
  apply hd.congr_of_mem _ ht
  intro s hs
  exact congrArg (fun C => C x v w) (hcoeff s hs)
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.azy
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
noncomputable def aOH (Q : azy g₀ S g tip scale eta) :
    RiemannianMetric 3 S.carrier :=
  aEY g (scale⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr Q.iO))
theorem lMa (Q : azy g₀ S g tip scale eta)
    (p : S.carrier) (r : ℝ) : Q.aOH.ball p r = g.ball p (scale * r) := by
  rw [aOH, ppH,
    Real.sqrt_sq (inv_pos.mpr Q.iO).le, div_inv_eq_mul, mul_comm r scale]
noncomputable def pqW (Q : azy g₀ S g tip scale eta) :
    azy g₀ S Q.aOH tip 1 eta where
  aIP := Q.aIP
  iO := by norm_num
  map := Q.map
  inverse := Q.inverse
  cuI := Q.cuI
  agA := Q.agA
  yF := Q.yF
  gE3 := by
    rw [one_mul, Q.lMa]
    exact Q.gE3
  tA := Q.tA
  z7 := Q.z7
  eRy a b := by
    change ContDiffOn ℝ ∞ (fun x => scale⁻¹ ^ 2 * bd6 g Q.map a b x) _
    exact contDiffOn_const.mul (Q.eRy a b)
  aX1 := by
    simpa only [inv_one, one_pow, one_mul, dcU, aOH,
      dpM] using Q.aX1
theorem pqy
    (Q : azy g₀ S g tip scale eta) (jh : eta < 1)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    Qf (closure (Q.aOH.ball tip (Real.sqrt (1 - eta) * r))) := by
  simpa only [one_pow, one_mul] using
    Q.pqW.pqX jh hr boA
end PoincareMT.azy
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem lLV
    (e : rJ F C origin scale I U)
    {f : E → C.carrier} {V : Set E} (hV : IsOpen V)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f V) (hmap : MapsTo f V U)
    {T : ℝ} (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier]
    (hfree : Disjoint F.lG (Ioo (F.event T hT).kQ T))
    (r : ℝ) (hr : r ∈ I) (hr' : origin + r / scale ∈ Ico (F.event T hT).kQ T)
    (s : ℝ) (hs : s ∈ I) (hs' : origin + s / scale ∈ Ico (F.event T hT).kQ T)
    {x : E} (hx : x ∈ V) :
    dcS e f s hs x =
      ((F.event T hT).aiO.metric (origin + s / scale)).c7
        (((F.event T hT).abr ⟨origin + r / scale, hr'⟩).symm ∘
          e.forward r hr ∘ f) x := by
  let event := F.event T hT
  let A := (event.abr ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have hA : Qj (𝓡 3) (𝓡 3) ∞ A V :=
    (event.abr ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp hf hmap)
  have heq : e.forward s hs ∘ f =ᶠ[𝓝 x]
      (event.abr ⟨origin + s / scale, hs'⟩) ∘ A := by
    filter_upwards [hV.mem_nhds hx] with y hy
    have h := iqi e hT hfree s hs r hr hs' hr' (f y) (hmap hy)
    have hh := congrArg (event.abr ⟨origin + s / scale, hs'⟩) h
    simpa only [A, event, Function.comp_def, Diffeomorph.apply_symm_apply] using hh
  exact fUR _ _
    ((event.abr ⟨origin + s / scale, hs'⟩).contMDiff.mdifferentiable (by simp) (A x))
    ((hA.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)) heq
    (event.bhk ⟨origin + s / scale, hs'⟩ (A x))
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
open M36 RiemannianMetric
theorem pq9 (g₀ : k5) :
    Qm (fun v : cZ => g₀.metric.cV 0 v) := by
  unfold cV
  exact Real.continuous_sqrt.comp
    ((continuous_const.clm_apply continuous_id).clm_apply continuous_id)
theorem prb (g₀ : k5) :
    Jb ℝ ∞ (cbU g₀) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  let R := g₀.metric.cV 0 v + 1
  have hR : 0 < R := by
    dsimp only [R, cV]
    linarith [Real.sqrt_nonneg (g₀.metric.inner 0 v v)]
  have hcompact : Qf (closure (g₀.metric.ball 0 R)) := by
    rw [dcR g₀ hR]
    exact byJ g₀ hR.le
  obtain ⟨e, he, _, _, hexp, _, _⟩ :=
    g₀.metric.lMy 0 hR hcompact
  have heq := lMz g₀ hexp
  have hV : IsOpen {w : cZ | g₀.metric.cV 0 w < R} :=
    isOpen_lt (pq9 g₀) continuous_const
  have hv : g₀.metric.cV 0 v < R := by dsimp only [R]; linarith
  have hs : Qk ℝ ∞ e v :=
    contMDiffAt_iff_contDiffAt.mp ((he v hv).contMDiffAt (hV.mem_nhds hv))
  apply hs.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hv] with w hw
  exact (heq hw).symm
theorem prc (g₀ : k5) :
    HasFDerivAt (cbU g₀)
      (ContinuousLinearMap.id ℝ cZ) 0 := by
  have hcompact : Qf (closure (g₀.metric.ball 0 1)) := by
    rw [dcR g₀ zero_lt_one]
    exact byJ g₀ zero_le_one
  obtain ⟨e, _, _, hd, hexp, _, _⟩ :=
    g₀.metric.lMy 0 zero_lt_one hcompact
  have heq := lMz g₀ hexp
  have hV : IsOpen {w : cZ | g₀.metric.cV 0 w < 1} :=
    isOpen_lt (pq9 g₀) continuous_const
  have hzero : g₀.metric.cV 0 0 < 1 := by simp [cV]
  have hd' : HasFDerivAt e (ContinuousLinearMap.id ℝ cZ) 0 := by
    simpa only [cZ, extChartAt_self_eq, modelWithCornersSelf_coe, id_eq]
      using hd
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hzero] with w hw
  exact (heq hw).symm
theorem wLe (g₀ : k5) :
    Jb ℝ ∞ (dEh g₀) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hf := (prb g₀).contDiffAt (x := 0)
    have hd : HasFDerivAt (cbU g₀)
        (ContinuousLinearEquiv.refl ℝ cZ).toContinuousLinearMap 0 :=
      prc g₀
    have hstrict := hf.hasStrictFDerivAt' hd (by simp)
    have hi := hf.to_localInverse hd (by simp)
    have heq := hstrict.localInverse_unique
      (Eventually.of_forall (jOM g₀))
    simpa only [gFf] using hi.congr_of_eventuallyEq heq
  · have hn : Qk ℝ ∞ (fun y : cZ => ‖y‖) x := contDiffAt_norm ℝ hx
    exact (((bGb g₀).contDiffAt.comp x hn).div_const
      (aEe g₀ 0)).smul ((hn.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id)
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology NNReal
universe u
namespace PoincareMT.azy
local notation "E" => cZ
variable {g₀ : k5} {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
theorem wLz (Q : azy g₀ S g tip scale eta)
    {x : E} (hx : x ∈ g₀.metric.ball 0 eta⁻¹) :
    (Q.a0U x).IsInvertible := by
  let h := aEY g (scale⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr Q.iO))
  have hD := Poincare.lLM
    Q.toPartialDiffeomorph.open_source Q.agA Q.yF Q.tA hx
  have heq : Q.a0U x = h.c7 Q.map x := by
    ext v w
    rfl
  rw [heq]
  exact h.aVi hD.1
theorem pqp
    (g₀ : k5) {K : Set E} (hK : Qf K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : l5.{u})
      (g : RiemannianMetric 3 S.carrier) (tip : S.carrier) (scale eta : ℝ)
      (Q : azy g₀ S g tip scale eta),
      eta ≤ 1 / 2 → K ⊆ g₀.metric.ball 0 eta⁻¹ → ∀ x ∈ K, ∀ v : E,
        c * ‖v‖ ^ 2 ≤ Q.a0U x v v := by
  have hg : Qm g₀.metric.jd :=
    (contDiff_iff_contDiffAt.mpr g₀.metric.afL).continuous
  obtain ⟨c, hc, hbound⟩ := bVW hK hg.continuousOn
    (fun x _ v hv => g₀.metric.pos x v hv)
  refine ⟨c / 2, half_pos hc, ?_⟩
  intro S g tip scale eta Q jh hKU x hx v
  have cRw : 0 ≤ g₀.metric.inner x v v :=
    (mul_nonneg hc.le (sq_nonneg ‖v‖)).trans (hbound x hx v)
  calc
    c / 2 * ‖v‖ ^ 2 = (1 / 2) * (c * ‖v‖ ^ 2) := by ring
    _ ≤ (1 / 2) * g₀.metric.inner x v v :=
      mul_le_mul_of_nonneg_left (hbound x hx v) (by norm_num)
    _ ≤ (1 - eta) * g₀.metric.inner x v v :=
      mul_le_mul_of_nonneg_right (by linarith) cRw
    _ ≤ Q.a0U x v v := (Q.lMt (hKU hx) v).1
end PoincareMT.azy
namespace PoincareMT.rH
end PoincareMT.rH
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type*} [Qb M] [Qg E M]
  [Qi (𝓡 3) ∞ M] [T2Space M] {g : RiemannianMetric 3 M}
theorem wIY (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 12) {b : ℝ} (hb0 : 0 < b) (hb : b < N.epsilon⁻¹)
    {p : M} (hp : p ∈ N.lK) :
    g.ball p (Real.sqrt ((1 - 6 * N.epsilon) / N.connection.aF N.center) * b) ⊆
      N.region (-b) b := by
  let c := (1 - 6 * N.epsilon) / N.connection.aF N.center
  have hc : 0 < c := div_pos (by linarith) N.aiy
  let k := aEY (RiemannianMetric.aFI 3) c hc
  obtain ⟨hpN, hpH⟩ := (b2a N).mp hp
  have hpU : p ∈ N.region (-b) b := ⟨hpN, by rw [hpH]; exact ⟨neg_neg_of_pos hb0, hb0⟩⟩
  have hcl := pqh N hb0 hb
  apply g.fUQ k (ebn N)
    (bXK N (-b) b) hpU
  · intro x hx
    exact wIZ N (hcl hx)
  · intro x hx w
    exact wI0 N cQ (hcl hx) w
  · intro x hx
    obtain ⟨_hxN, hxH⟩ := wI1 N hb0 hb hx
    have he (v w : E) : (RiemannianMetric.aFI 3).edist v w = edist v w :=
      (IsRiemannianManifold.out (I := 𝓡 3) v w).symm
    have hdist : (RiemannianMetric.aFI 3).edist
        (ebn N p) (ebn N x) = ENNReal.ofReal b := by
      rw [he]
      simp only [ebn, hpH, zero_smul, edist_dist, dist_zero_left,
        norm_smul, Real.norm_eq_abs, OrthonormalBasis.norm_eq_one, mul_one, hxH]
    change ENNReal.ofReal (Real.sqrt c * b) ≤
      (aEY (RiemannianMetric.aFI 3) c hc).edist
        (ebn N p) (ebn N x)
    rw [iqQ, hdist, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
theorem wIX (N : d9 g)
    (cQ : N.epsilon ≤ 1 / 12) {p : M} (hp : p ∈ N.lK) :
    g.ball p (Real.sqrt ((1 - 6 * N.epsilon) / N.connection.aF N.center) *
      (N.epsilon⁻¹ / 2)) ⊆ N.carrier :=
  (wIY N cQ (half_pos (inv_pos.mpr N.epsilon_pos))
    (half_lt_self (inv_pos.mpr N.epsilon_pos)) hp).trans (jOe N _ _)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem jOn
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 c) U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale)) {x : C.carrier} (hx : x ∈ U)
    (hbound : ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K) :
    ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        (F.event (origin + c / scale) hT).aBF := by
  let event := F.event (origin + c / scale) hT
  rw [event.aBF_eq]
  obtain ⟨K, hK⟩ := hbound
  refine ⟨K, ?_⟩
  intro t0 ht0
  have jG : scale * (t0 - origin) < c := by
    have ht : t0 - origin < c / scale := by linarith
    simpa only [mul_comm] using (lt_div_iff₀ e.iO).mp ht
  obtain ⟨s, hs0, hsc⟩ := exists_between (max_lt hr.2 jG)
  have hrs : r < s := (le_max_left _ _).trans_lt hs0
  have hs : s ∈ Ico (0 : ℝ) c := ⟨hr.1.trans hrs.le, hsc⟩
  have hs' : origin + s / scale ∈ Ico event.kQ (origin + c / scale) := by
    refine ⟨hr'.1.trans ?_, ?_⟩
    · linarith [(div_le_div_iff_of_pos_right e.iO).mpr hrs.le]
    · linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hsc]
  have ig3 : t0 < origin + s / scale := by
    have hmul := (le_max_right _ _).trans_lt hs0
    have hdiv : t0 - origin < s / scale :=
      (lt_div_iff₀ e.iO).mpr (by simpa only [mul_comm] using hmul)
    linarith
  refine ⟨origin + s / scale, hs', ig3, ?_⟩
  have hp := iqn P ab5 e hT
    s hs r hr hs' hr' x hx
  let y := (event.abr ⟨origin + s / scale, hs'⟩).symm (e.forward s hs x)
  have hhom : ame (event.aiO.metric (origin + s / scale))
      (F.metric (origin + s / scale)) (event.abr ⟨origin + s / scale, hs'⟩) 1 := by
    intro z v w
    simpa only [one_mul] using event.bhk ⟨origin + s / scale, hs'⟩ z v w
  have heq := M13.bgV _ _ _ 1 zero_lt_one hhom
    (event.aiO.connection (origin + s / scale)) (F.connection (origin + s / scale)) y
  dsimp only [y] at heq
  rw [Diffeomorph.apply_symm_apply, div_one, hp] at heq
  exact heq.symm.trans_le (hK s hs)
noncomputable def b6L
    (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale)) :
    PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier
      (F.event (origin + c / scale) hT).terminal.carrier ∞ :=
  ((aWD e hU r hr).trans
    ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm.toPartialDiffeomorph).trans
      (dTQ (F.event (origin + c / scale) hT).aaA)
theorem wIu
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (hbound : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K) :
    (b6L e hU hT r hr hr').source = U := by
  ext x
  change ((x ∈ U ∧ e.forward r hr x ∈
    (univ : Set (F.slice (origin + r / scale)).carrier)) ∧
    ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).aBF) ↔ x ∈ U
  rw [(F.event (origin + c / scale) hT).aBF_open.interior_eq]
  exact ⟨fun hx => hx.1.1, fun hx => ⟨⟨hx, mem_univ _⟩,
    jOn P ab5 e hT r hr hr' hx (hbound x hx)⟩⟩
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.rH
open abq
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wHw (h : RiemannianMetric 3 E) (x d u v : E) :
    fderiv ℝ (fun y => h.jd y u v) x d =
      fderiv ℝ h.jd x d u v := by
  have hh := ((h.afL x).differentiableAt (by simp)).hasFDerivAt
  have he := (hh.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    add_apply, zero_apply, map_zero, add_zero, zero_add] using
      congrArg (fun L => L d) he.fderiv
theorem wHx (g h : RiemannianMetric 3 E)
    (x d u v w : E) :
    fderiv ℝ (fun y => h.jd y (a5P g h y u v) w) x d =
      fderiv ℝ h.jd x d (a5P g h x u v) w +
      h.inner x (fderiv ℝ (a5P g h) x d u v) w := by
  exact wGA
    ((h.afL x).differentiableAt (by simp))
    ((ppu g h).differentiable (by simp) x) d u v w
set_option maxHeartbeats 800000 in
theorem wHy {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x d u v w : E) :
    D.j7
      (flq (D.j7 (aUL g h))) x ![d, u, v, w] =
      2 * h.inner x (dEe g h x d u v) w +
      2 * D.j7 (aUL g h) x
        ![d, a5P g h x u v, w] := by
  let A := D.j7 (aUL g h)
  let Q := flq A
  have hA : vX A :=
    D.a3P (gEP g h)
  have hQ : vX Q := wHr hA
  have ffP (y a b c : E) : Q y ![a, b, c] =
      2 * h.inner y (a5P g h y a b) c := by
    change flq A y ![a, b, c] = _
    erw [wHq]
    exact (ppy D D' y a b c).symm
  have hc := D.dNo hQ
    (q := id) (V := fun i (_ : E) => (![u, v, w] : Fin 3 → E) i) (p := x)
    differentiableAt_id (fun i => differentiableAt_const ((![u, v, w] : Fin 3 → E) i)) d
  have hc' : fderiv ℝ (fun y => Q y ![u, v, w]) x d =
      D.j7 Q x ![d, u, v, w] +
        Q x ![aaZ g.jd x d u, v, w] +
        Q x ![u, aaZ g.jd x d v, w] +
        Q x ![u, v, aaZ g.jd x d w] := by
    have h0 (a : E) : Function.update (![u, v, w] : Fin 3 → E) 0 a = ![a, v, w] := by
      ext i
      fin_cases i <;> rfl
    have h1 (a : E) : Function.update (![u, v, w] : Fin 3 → E) 1 a = ![u, a, w] := by
      ext i
      fin_cases i <;> rfl
    have h2 (a : E) : Function.update (![u, v, w] : Fin 3 → E) 2 a = ![u, v, a] := by
      ext i
      fin_cases i <;> rfl
    simpa! [id_eq, aO.c76,
      ah8.bp4, Fin.sum_univ_three, h0, h1, h2,
      add_assoc] using hc
  have hh := (h.afL x).differentiableAt (by simp)
  have hC := (ppu g h).differentiable (by simp) x
  have hinner := ((hh.clm_apply
    ((hC.clm_apply (differentiableAt_const u)).clm_apply (differentiableAt_const v))).clm_apply
      (differentiableAt_const w))
  have hder : fderiv ℝ (fun y => Q y ![u, v, w]) x d =
      2 * (fderiv ℝ h.jd x d (a5P g h x u v) w +
        h.inner x (fderiv ℝ (a5P g h) x d u v) w) := by
    simp_rw [ffP]
    change fderiv ℝ (fun y => 2 *
      h.jd y (a5P g h y u v) w) x d = _
    rw [fderiv_const_mul hinner, smul_apply, smul_eq_mul, wHx]
  have hm := jN7 D
    (contDiff_iff_contDiffAt.mpr h.afL)
    x d (a5P g h x u v) w
  rw [wHw] at hm
  change fderiv ℝ h.jd x d (a5P g h x u v) w =
    D.j7 (fun y z => h.inner y (z 0) (z 1)) x
      ![d, a5P g h x u v, w] +
    h.inner x (aaZ g.jd x d
      (a5P g h x u v)) w +
    h.inner x (a5P g h x u v)
      (aaZ g.jd x d w) at hm
  rw [ppF D h] at hm
  rw [hder, hm, ffP, ffP, ffP] at hc'
  change D.j7 Q x ![d, u, v, w] = _
  simp only [dEe, map_sub, map_add, sub_apply, add_apply]
  linarith! only [hc']
theorem wHt {g h : RiemannianMetric 3 E}
    (D : aO g) (D' : aO h) (x d u v w : E) :
    2 * h.inner x (dEe g h x d u v) w =
      D.aaC (aUL g h) 2 x ![d, u, v, w] +
      D.aaC (aUL g h) 2 x ![d, v, w, u] -
      D.aaC (aUL g h) 2 x ![d, w, u, v] -
      2 * D.j7 (aUL g h) x
        ![d, a5P g h x u v, w] := by
  have hh := wHy D D' x d u v w
  rw [wHs D
    (D.a3P (gEP g h))] at hh
  change _ = _ at hh
  dsimp only [aO.aaC]
  linarith only [hh]
end PoincareMT.rH
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.rH
open M36
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wHc
    {M : Type*} [Qb M] [Qg E M] [Qi (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 E} {h : RiemannianMetric 3 M}
    (D : aO g) (D' : aO h)
    {f : E → M} {U : Set E} (hU : IsOpen U)
    (hf : Qj (𝓡 3) (𝓡 3) ∞ f U)
    (hinv : ∀ y ∈ U, (mfderiv (𝓡 3) (𝓡 3) f y).IsInvertible)
    (d7 : ∀ y ∈ U, ∀ u v : E,
      g.inner y u v = h.inner (f y) (mfderiv (𝓡 3) (𝓡 3) f y u)
        (mfderiv (𝓡 3) (𝓡 3) f y v))
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} (hA : Qo ℝ ∞ A U)
    {T : r6 3 M 2} (hT : vX T)
    (hAT : ∀ y ∈ U, ∀ v : Fin 2 → E,
      A y (v 0) (v 1) - g.inner y (v 0) (v 1) =
        T (f y) (fun i => mfderiv (𝓡 3) (𝓡 3) f y (v i)))
    (j : ℕ) {x : E} (hx : x ∈ U) :
    g.acp (D.aaC (k := 2)
      (fun y v => A y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x =
      h.acp (D'.aaC T j) (f x) := by
  have hg : Jb ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  obtain ⟨B, hB, heq⟩ := flp hU (hA.sub hg.contDiffOn) hx
  let S : r6 3 E 2 := fun y v => B y (v 0) (v 1)
  have hS : vX S := ebg hB
  have ev8 : S =ᶠ[𝓝 x]
      (fun (y : E) (v : Fin 2 → E) => A y (v 0) (v 1) - g.inner y (v 0) (v 1)) := by
    filter_upwards [heq] with y hy
    funext v
    change B y (v 0) (v 1) = _
    rw [hy]
    rfl
  have nQ := (eTz D ev8 j).self_of_nhds
  have hnorm : g.acp (D.aaC S j) x =
      g.acp (D.aaC (k := 2)
        (fun y v => A y (v 0) (v 1) - g.inner y (v 0) (v 1)) j) x := by
    unfold RiemannianMetric.acp
    rw [nQ]
    rfl
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) ev8)
  have hsub : V ⊆ U := fun y hy => (hV hy).1
  rw [← hnorm]
  apply ppi D D' hVo (hf.mono hsub)
    (fun y hy => hinv y (hsub hy)) (fun y hy => d7 y (hsub hy)) hS hT
    (fun y hy v => ?_) j hxV
  rw [(hV hy).2]
  exact hAT y (hsub hy) v
end PoincareMT.rH
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.dOi
open aOe ah8 aRH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {γ η₀ η₁ : ℝ → M}
  {V : ℝ → Qa ℝ (Fin n)} {a b : ℝ}
theorem tuh
    (D : aO g) {t : ℝ}
    (hsec : ∀ u v, g.inner (γ t) u u = 1 → g.inner (γ t) v v = 1 →
      g.inner (γ t) u v = 0 → 0 < D.oH (γ t) u v)
    (aum : afs g γ V 1 t = 0)
    (hind : LinearIndependent ℝ ![V t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1]) :
    a7s g D γ V t < 0 := by
  have h := D.sEq (γ t) hsec hind
  simpa only [a7s, aum, map_zero, zero_apply, zero_sub,
    aO.jW, neg_lt_zero] using h
theorem crq.tui [T2Space M]
    (R : crq g γ V a b η₀ η₁) (D : aO g)
    {I : Set ℝ} (hsub : Icc a b ⊆ I) (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qk ℝ ∞ (af5 γ (γ t) V) t)
    (hsec : ∀ t ∈ Icc a b, ∀ u v,
      g.inner (γ t) u u = 1 → g.inner (γ t) v v = 1 →
      g.inner (γ t) u v = 0 → 0 < D.oH (γ t) u v)
    (aum : ∀ t ∈ Icc a b, afs g γ V 1 t = 0)
    (hind : ∀ t ∈ Icc a b,
      LinearIndependent ℝ ![V t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1]) :
    (∑ i ∈ Finset.range R.N, ∫ t in (R.τ i)..(R.τ (i + 1)),
      a7s g D γ V t) < 0 := by
  have hneg (i : ℕ) (hi : i ∈ Finset.range R.N) :
      (∫ t in (R.τ i)..(R.τ (i + 1)), a7s g D γ V t) < 0 := by
    have hi' := Finset.mem_range.mp hi
    have hpos := intervalIntegral.intervalIntegral_pos_of_pos_on
      (R.jnL D hsub ow hV i hi').neg
      (fun t ht => neg_pos.mpr (tuh D
        (hsec t (R.afN hi' (Ioo_subset_Icc_self ht)))
        (aum t (R.afN hi' (Ioo_subset_Icc_self ht)))
        (hind t (R.afN hi' (Ioo_subset_Icc_self ht))))) (R.strict i)
    simpa only [Pi.neg_apply, intervalIntegral.integral_neg, neg_pos] using hpos
  exact Finset.sum_neg (fun i hi => hneg i hi)
    ⟨0, Finset.mem_range.mpr R.N_pos⟩
theorem tt0 [T2Space M]
    (D : aO g) {I : Set ℝ}
    (hab : a < b) (hI : IsOpen I) (hsub : Icc a b ⊆ I)
    (ow : g.og γ I)
    (hV : ∀ t ∈ I, Qk ℝ ∞ (af5 γ (γ t) V) t)
    (hsec : ∀ t ∈ Icc a b, ∀ u v,
      g.inner (γ t) u u = 1 → g.inner (γ t) v v = 1 →
      g.inner (γ t) u v = 0 → 0 < D.oH (γ t) u v)
    (aum : ∀ t ∈ Icc a b, afs g γ V 1 t = 0)
    (hind : ∀ t ∈ Icc a b,
      LinearIndependent ℝ ![V t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1])
    {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hη₀ : g.og η₀ (Ioo (-δ₀) δ₀))
    (hη₁ : g.og η₁ (Ioo (-δ₁) δ₁))
    (dlu : η₀ 0 = γ a) (dyW : η₁ 0 = γ b)
    (epg : Ja (fun s => extChartAt (𝓡 n) (γ a) (η₀ s)) (V a) 0)
    (fG5 : Ja (fun s => extChartAt (𝓡 n) (γ b) (η₁ s)) (V b) 0)
    {C : ℝ} (hC : 0 < C)
    (oM : ∀ t ∈ Icc a b, g.cV (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C) :
    ¬ ∀ᶠ s in 𝓝 (0 : ℝ),
      ENNReal.ofReal ((b - a) * C) ≤ g.edist (η₀ s) (η₁ s) := by
  intro hmin
  obtain ⟨R⟩ := tug g hab hI hsub ow hV
    hδ₀ hδ₁ hη₀ hη₁ dlu dyW epg fG5
  exact (not_lt_of_ge (R.kUN D hsub ow hV hC oM hmin))
    (R.tui D hsub ow hV hsec aum hind)
end PoincareMT.dOi
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qn M] [Qv M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem oci
    (g : RiemannianMetric n M) (p : M) :
    Tendsto (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      (𝓝[>] 0) (𝓝 (axf n)) := by
  have h := (ENNReal.continuousAt_toReal (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
    (g.obv p)
  have h' := h.mul_const (axf n)
  simp only [ENNReal.toReal_one, one_mul] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal
    (mul_nonneg (cF1 n) (pow_nonneg (le_of_lt hr) n))]
  have hω := (bzK n).ne'
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp
private theorem txG {f : ℝ → ℝ} {V C : ℝ}
    (h : Tendsto (fun r => f r / r ^ n) atTop (𝓝 V)) :
    Tendsto (fun r => f (r + C) / r ^ n) atTop (𝓝 V) := by
  have hshift : Tendsto (fun r => f (r + C) / (r + C) ^ n) atTop (𝓝 V) :=
    h.comp (tendsto_atTop_add_const_right atTop C tendsto_id)
  have xg : Tendsto (fun r : ℝ => ((r + C) / r) ^ n) atTop (𝓝 1) := by
    have hz : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have haux : Tendsto (fun r : ℝ => (1 + C / r) ^ n) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add hz).pow n
    apply haux.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp only [add_div, div_self hr.ne']
  have hprod : Tendsto
      (fun r => (f (r + C) / (r + C) ^ n) * ((r + C) / r) ^ n)
      atTop (𝓝 V) := by simpa only [mul_one] using hshift.mul xg
  apply hprod.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-C))] with r hr
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hsum : 0 < r + C := by
    have := (le_max_right 0 (-C)).trans_lt hr
    linarith
  rw [div_pow]
  field_simp
variable [SecondCountableTopology M]
theorem ocj
    [Qr M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qe (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p q : M) : g.aEt p = g.aEt q := by
  have hle (x y : M) : g.aEt x ≤ g.aEt y := by
    apply le_of_tendsto_of_tendsto
      (g.dlz D hn hc m5 x)
      (txG (C := (g.edist y x).toReal)
        (g.dlz D hn hc m5 y))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    apply div_le_div_of_nonneg_right _ (pow_nonneg hr.le n)
    apply ENNReal.toReal_mono (g.b44 hc y _)
    apply measure_mono
    intro z hz
    change g.edist y z < ENNReal.ofReal (r + (g.edist y x).toReal)
    apply (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top y z)).mpr
    have hz' : (g.edist x z).toReal < r :=
      (ENNReal.lt_ofReal_iff_toReal_lt (g.edist_ne_top x z)).mp hz
    have := g.toReal_edist_triangle y x z
    linarith
  exact le_antisymm (hle p q) (hle q p)
theorem gqz
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qe (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M) {r : ℝ} (hr : 0 < r) :
    (g.e6 (g.ball p r)).toReal / r ^ n ≤ axf n := by
  apply ge_of_tendsto (g.oci p)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with s hs hsr
  exact g.fHe D hn hc m5 p hs hr hsr.le
theorem txH
    [Qr M]
    (g : RiemannianMetric n M) (D : aO g) (hn : 1 ≤ n)
    (hc : mC g)
    (m5 : ∀ x : M, ∀ v : Qe (𝓡 n) x, 0 ≤ D.e4 x v v)
    (p : M)
    (hmax : Tendsto
      (fun r : ℝ => (g.e6 (g.ball p r)).toReal / r ^ n)
      atTop (𝓝 (axf n)))
    (q : M) {r : ℝ} (hr : 0 < r) :
    g.e6 (g.ball q r) = ENNReal.ofReal (axf n * r ^ n) := by
  have hp : g.aEt p = axf n :=
    tendsto_nhds_unique (g.dlz D hn hc m5 p) hmax
  have hq : Tendsto
      (fun s : ℝ => (g.e6 (g.ball q s)).toReal / s ^ n)
      atTop (𝓝 (axf n)) := by
    rw [← hp, g.ocj D hn hc m5 p q]
    exact g.dlz D hn hc m5 q
  have jG : axf n ≤
      (g.e6 (g.ball q r)).toReal / r ^ n := by
    apply le_of_tendsto hq
    filter_upwards [eventually_ge_atTop r] with s hs
    exact g.fHe D hn hc m5 q hr (hr.trans_le hs) hs
  have heq := le_antisymm
    (g.gqz D hn hc m5 q hr) jG
  have hreal := (div_eq_iff (pow_ne_zero n hr.ne')).mp heq
  rw [← ENNReal.ofReal_toReal (g.b44 hc q r), hreal]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem svk
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qp M]
    [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x (v w : Qe (𝓡 n) x), -K ≤ D.oH x v w)
    (p : M) {ι : Type*} [Finite ι] (f h : ι → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hf : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f i) U)
    (hh : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (h i) U)
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (hpair : ∀ i x, x ∈ U →
      g.cV x (D.gradient (f i) x) ≤ 1 ∧
      g.cV x (D.gradient (h i) x) ≤ 1 ∧
      g.inner x (D.gradient (f i) x) (D.gradient (h i) x) ≤ -1 + 2 * δ)
    (agQ : ∀ i x, x ∈ U → ∀ v : Qe (𝓡 n) x,
      D.k8 (f i) x v v ≤ C * g.inner x v v ∧
      D.k8 (h i) x v v ≤ C * g.inner x v v)
    {S T : Set M} (hT : Qf T) (hS : IsClosed S) (hST : S ⊆ T)
    {r₀ R : ℝ} (hr₀ : 0 < r₀)
    (hrad : ∀ x ∈ T, r₀ ≤ (g.edist p x).toReal ∧ (g.edist p x).toReal < R)
    (hball : ∀ x, g.edist p x ≤ ENNReal.ofReal R → x ∈ U)
    {q : ℝ} (o8 : ∀ i x, x ∈ S → |f i x - f i p| / (g.edist p x).toReal ≤ q)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ rho : M → ℝ, Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho ∧
      (∀ x ∈ T, |rho x - (g.edist p x).toReal| ≤ ε) ∧
      (∀ x ∈ T, g.cV x (D.gradient rho x) ≤ 1 + η) ∧
      (∀ x ∈ T, ∀ v : Qe (𝓡 n) x,
        D.k8 rho x v v ≤ (4 / (3 * r₀) + K * R / 4 + η) * g.inner x v v) ∧
      ∀ i x, x ∈ S →
        |g.inner x (D.gradient rho x) (D.gradient (f i) x)| ≤
          4 * Real.sqrt δ + q + C * R / 2 + η ∧
        |g.inner x (D.gradient rho x) (D.gradient (h i) x)| ≤
          4 * Real.sqrt δ + q + C * R / 2 + η := by
  have hgn (x : M) (v : Qe (𝓡 n) x) : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  let F : ι ⊕ ι → M → ℝ := Sum.elim f h
  let d := fun x => (g.edist p x).toReal
  let H := 4 / (3 * r₀) + K * R / 4
  let B := 4 * Real.sqrt δ + q + C * R / 2
  have hTU : T ⊆ U := by
    intro x hx
    apply hball
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p x)]
    exact ENNReal.ofReal_le_ofReal (hrad x hx).2.le
  have bEy : ∀ i x, x ∈ S → g.cV x (D.gradient (F i) x) ≤ (1 : ℝ) := by
    intro i x hx
    cases i with
    | inl i => exact (hpair i x (hTU (hST hx))).1
    | inr i => exact (hpair i x (hTU (hST hx))).2.1
  have hlocal : ∀ x ∈ T, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
      ∀ e : ℝ, 0 < e → ∃ rho : M → ℝ,
        Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ rho V ∧
        (∀ y ∈ V, |rho y - d y| ≤ e) ∧
        (∀ y ∈ V, g.cV y (D.gradient rho y) ≤ 1 + η / 4) ∧
        (∀ y ∈ V, ∀ v : Qe (𝓡 n) y,
          D.k8 rho y v v ≤ (H + η / 4) * g.inner y v v) ∧
        ∀ i y, y ∈ V → y ∈ S →
          -(B + η / 2) ≤ mvfderiv (𝓡 n) rho y (D.gradient (F i) y) ∧
            mvfderiv (𝓡 n) rho y (D.gradient (F i) y) ≤ B + η / 2 := by
    intro x hx
    have hdx : 0 < d x := hr₀.trans_le (hrad x hx).1
    have hpx : p ≠ x := by
      intro hp
      subst x
      simp only [d, edist, Manifold.riemannianEDist_self, ENNReal.toReal_zero,
        lt_self_iff_false] at hdx
    have hH : 4 / (3 * d x) + K * d x / 4 ≤ H := by
      have hden : 4 / (3 * d x) ≤ 4 / (3 * r₀) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left (hrad x hx).1 (by norm_num))
      have n95 := mul_le_mul_of_nonneg_left (hrad x hx).2.le hK
      dsimp only [H]
      linarith
    by_cases hxS : x ∈ S
    · obtain ⟨W, hW, hxW, hWU, jnj⟩ :=
        g.tqe D hc hpx hU hf hh
          (hrad x hx).2 hball hδ hC hpair agQ (fun i => o8 i x hxS)
          (show 0 < η / 4 by positivity)
      let Bx := 4 * Real.sqrt δ + q + C * d x / 2 + η / 4
      have bbI : ∀ i, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F i) W := by
        intro i
        cases i with
        | inl i => exact (hf i).mono hWU
        | inr i => exact (hh i).mono hWU
      have hsupp : ∀ y ∈ W, ∃ (V : Set M) (q : M → ℝ),
          IsOpen V ∧ y ∈ V ∧ Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ q V ∧
          q y = d y ∧ (∀ z ∈ V, d z ≤ q z) ∧
          g.inner y (D.gradient q y) (D.gradient q y) = 1 ∧
          ∀ i, |g.inner y (D.gradient q y) (D.gradient (F i) y)| ≤ Bx := by
        intro y hy
        obtain ⟨_, V, q, hV, hyV, hq, hvalue, j4, hunit, hbounds⟩ := jnj y hy
        refine ⟨V, q, hV, hyV, hq, hvalue, j4, hunit, ?_⟩
        intro i
        cases i with
        | inl i => exact (hbounds i).1
        | inr i => exact (hbounds i).2
      obtain ⟨V, hV, hxV, _, _, akM⟩ :=
        g.tqf
          D hc hK hsec p x hpx F (fun _ => Bx) hW hxW bbI hsupp
          (show 0 < η / 4 by positivity)
      refine ⟨V, hV, hxV, ?_⟩
      intro e he
      obtain ⟨rho, jD, zL, oR, aze, hdir⟩ := akM e he
      have hB : Bx + η / 4 ≤ B + η / 2 := by
        have aeZN := mul_le_mul_of_nonneg_left (hrad x hx).2.le hC
        dsimp only [Bx, B]
        linarith
      refine ⟨rho, jD, zL, oR, ?_, ?_⟩
      · intro y hy v
        exact (aze y hy v).trans (mul_le_mul_of_nonneg_right
          (add_le_add hH le_rfl) (hgn y v))
      · intro i y hy _
        rw [← D.aha rho]
        exact abs_le.mp ((hdir i y hy).trans hB)
    · obtain ⟨V, hV, hxV, _, akM⟩ :=
        g.n9P D hc hK hsec p x hpx
          (show 0 < η / 4 by positivity)
      refine ⟨V ∩ Sᶜ, hV.inter hS.isOpen_compl, ⟨hxV, hxS⟩, ?_⟩
      intro e he
      obtain ⟨rho, jD, zL, oR, aze⟩ := akM e he
      refine ⟨rho, jD.mono inter_subset_left,
        fun y hy => zL y hy.1, fun y hy => oR y hy.1, ?_, ?_⟩
      · intro y hy v
        exact (aze y hy.1 v).trans (mul_le_mul_of_nonneg_right
          (add_le_add hH le_rfl) (hgn y v))
      · intro i y hy hyS
        exact False.elim (hy.2 hyS)
  obtain ⟨rho, jD, zL, oR, aze, hdir⟩ :=
    D.tp8 hT hST
      (g.aSv p).continuousOn
      (show 0 ≤ 1 + η / 4 by positivity) (by norm_num : (0 : ℝ) ≤ 1)
      (fun i x => D.gradient (F i) x)
      (fun _ _ => -(B + η / 2)) (fun _ _ => B + η / 2) bEy hlocal
      hε (show 0 < η / 2 by positivity)
  refine ⟨rho, jD, zL, ?_, ?_, ?_⟩
  · intro x hx
    exact (oR x hx).trans (by linarith)
  · intro x hx v
    apply (aze x hx v).trans
    exact mul_le_mul_of_nonneg_right (show H + η / 4 + η / 2 ≤ H + η by linarith)
      (hgn x v)
  · intro i x hx
    have hbound (j : ι ⊕ ι) :
        |g.inner x (D.gradient rho x) (D.gradient (F j) x)| ≤ B + η := by
      rw [D.aha]
      have hj := hdir j x hx
      apply abs_le.mpr
      constructor <;> linarith [hj.1, hj.2]
    exact ⟨hbound (.inl i), hbound (.inr i)⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
universe u
namespace PoincareMT.aO
set_option backward.isDefEq.respectTransparency false in
theorem tlC
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qn M] [Qv M]
    [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    [Qr M] {g : RiemannianMetric n M}
    (D : aO g) (hn : 0 < n) (hcomplete : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qe (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set M, IsOpen Ω →
      {z | (g.edist O z).toReal ≤ 15 * R} ⊆ Ω →
      ∀ K : ℝ → M → M → ℝ, Dirichlet.ckS D Ω K →
        ∀ t, 0 < t → ∀ x, (g.edist O x).toReal ≤ R → ∀ y,
          K t x y ≤ Real.exp (2 * (n : ℝ) * Real.log 2 + C * t +
            (2 * R) ^ 2 / (2 * t)) / g.e6.real (g.ball O 1) := by
  obtain ⟨C, hC, hH⟩ :=
    D.n8w hn hcomplete hk m5 O hR
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ an4 K hK t ht x hx y
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let E := Real.exp (2 * (n : ℝ) * Real.log 2 + C * t + (2 * R) ^ 2 / (2 * t))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hfinite := g.cF4 hcomplete O 1
  have hvol : 0 < g.e6.real (g.ball O 1) :=
    ENNReal.toReal_pos (g.d4J O zero_lt_one).ne' hfinite.ne
  change K t x y ≤ E / g.e6.real (g.ball O 1)
  by_cases hy : y ∈ Ω
  · have hu : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => K p.1 p.2 y) (Ioi 0 ×ˢ Ω) := by
      intro p hp
      have hs := hK.smooth.contMDiffAt (x := ((p.2, y), p.1))
        (((hΩ.prod hΩ).prod isOpen_Ioi).mem_nhds ⟨⟨hp.2, hy⟩, hp.1⟩)
      have hc := hs.comp p
        ((contMDiffAt_snd.prodMk contMDiffAt_const).prodMk contMDiffAt_fst)
      exact hc.contMDiffWithinAt
    have ht2 : 0 < 2 * t := by positivity
    have hsym : (fun z => K (2 * t) z y) = K (2 * t) y := by
      funext z
      exact hK.symmetric (2 * t) ht2 z y
    have hi : Integrable (fun z => K (2 * t) z y) g.e6 := by
      rw [hsym]
      exact hK.fbR ht2 y
    have al5 : (∫ z, K (2 * t) z y ∂g.e6) ≤ 1 := by
      rw [hsym]
      exact hK.jmZ ht2 y
    have hmeas : MeasurableSet (g.ball O 1) :=
      (isOpen_lt (continuous_const.edist continuous_id) continuous_const).measurableSet
    have hpoint (z : M) (hz : z ∈ g.ball O 1) : K t x y ≤ K (2 * t) z y * E := by
      have hOz : (g.edist O z).toReal < 1 :=
        ENNReal.toReal_lt_of_lt_ofReal (show g.edist O z < ENNReal.ofReal 1 from hz)
      have hxz : (g.edist x z).toReal ≤ 2 * R := by
        have htri := g.toReal_edist_triangle x O z
        have tlE : g.edist x O = g.edist O x := edist_comm x O
        rw [tlE] at htri
        linarith
      have hh := hH Ω hΩ an4 (fun p : ℝ × M => K p.1 p.2 y) hu
        (fun s hs w hw => hK.positive s hs w hw y hy)
        (fun s hs w hw => hK.aKK_equation s hs w hw y)
        t (2 * t) ht (by linarith) x z hx (hOz.le.trans hR)
      have htime : 2 * t - t = t := by ring
      have hratio : 2 * t / t = 2 := by field_simp
      rw [htime, hratio] at hh
      apply hh.trans (mul_le_mul_of_nonneg_left ?_ (hK.nonneg (2 * t) ht2 z y))
      apply Real.exp_le_exp.mpr
      gcongr
    have havg := setIntegral_mono_on (integrableOn_const hfinite.ne)
      (hi.mul_const E).integrableOn hmeas hpoint
    have tlF : (∫ z in g.ball O 1, K (2 * t) z y ∂g.e6) ≤ 1 :=
      (setIntegral_le_integral hi (Filter.Eventually.of_forall
        (fun z => hK.nonneg (2 * t) ht2 z y))).trans al5
    rw [setIntegral_const, integral_mul_const, smul_eq_mul] at havg
    apply (le_div_iff₀ hvol).mpr
    calc
      K t x y * g.e6.real (g.ball O 1) ≤
          (∫ z in g.ball O 1, K (2 * t) z y ∂g.e6) * E := by
        simpa only [mul_comm] using havg
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right tlF hE
      _ = E := one_mul E
  · rw [hK.d4F t ht x y (Or.inr hy)]
    exact div_nonneg hE hvol.le
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qn M] [Qv M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
private theorem tlL
    {Ω : Set M} {K : ℝ → M → M → ℝ}
    (hK : Dirichlet.ckS D Ω K)
    {x : M} (hx : x ∈ Ω) {H : ℝ → M → ℝ}
    (hHi : ∀ t, 0 < t → Integrable (H t) g.e6)
    (hHm : ∀ t, 0 < t → (∫ y, H t y ∂g.e6) ≤ 1)
    (hdom : ∀ t, 0 < t → ∀ y, K t x y ≤ H t y)
    {φ : M → ℝ} (hφ : Qm φ) {B : ℝ}
    (hB : ∀ y, ‖φ y‖ ≤ B) :
    Tendsto (fun t => ∫ y, H t y * φ y ∂g.e6)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  have hB0 : 0 ≤ B := (norm_nonneg (φ x)).trans (hB x)
  have n8z (y : M) : ‖B + φ y‖ ≤ 2 * B := by
    calc
      _ ≤ ‖B‖ + ‖φ y‖ := norm_add_le _ _
      _ ≤ 2 * B := by rw [Real.norm_of_nonneg hB0]; linarith [hB y]
  have n8A (y : M) : ‖B - φ y‖ ≤ 2 * B := by
    calc
      _ ≤ ‖B‖ + ‖φ y‖ := norm_sub_le _ _
      _ ≤ 2 * B := by rw [Real.norm_of_nonneg hB0]; linarith [hB y]
  have n8B (t : ℝ) (ht : 0 < t) :
      Integrable (fun y => H t y * φ y) g.e6 :=
    (hHi t ht).mul_bdd hφ.aestronglyMeasurable (ae_of_all _ hB)
  have hbounds (t : ℝ) (ht : 0 < t) :
      (∫ y, K t x y * (B + φ y) ∂g.e6) - B ≤
          (∫ y, H t y * φ y ∂g.e6) ∧
        (∫ y, H t y * φ y ∂g.e6) ≤
          B - (∫ y, K t x y * (B - φ y) ∂g.e6) := by
    have hKi := hK.fbR ht x
    have gp4 := hHi t ht
    have aeB : (∫ y, K t x y * (B + φ y) ∂g.e6) ≤
        B + (∫ y, H t y * φ y ∂g.e6) := by
      calc
        _ ≤ ∫ y, H t y * (B + φ y) ∂g.e6 := by
          apply integral_mono
            (hKi.mul_bdd (continuous_const.add hφ).aestronglyMeasurable
              (ae_of_all _ n8z))
            (gp4.mul_bdd (continuous_const.add hφ).aestronglyMeasurable
              (ae_of_all _ n8z))
          intro y
          have hy : -B ≤ φ y := (abs_le.mp (hB y)).1
          exact mul_le_mul_of_nonneg_right (hdom t ht y)
            (by change 0 ≤ B + φ y; linarith)
        _ = (∫ y, H t y ∂g.e6) * B +
            (∫ y, H t y * φ y ∂g.e6) := by
          simp_rw [mul_add]
          rw [integral_add (gp4.mul_const B) (n8B t ht), integral_mul_const]
        _ ≤ _ := by nlinarith [hHm t ht]
    have aec : (∫ y, K t x y * (B - φ y) ∂g.e6) ≤
        B - (∫ y, H t y * φ y ∂g.e6) := by
      calc
        _ ≤ ∫ y, H t y * (B - φ y) ∂g.e6 := by
          apply integral_mono
            (hKi.mul_bdd (continuous_const.sub hφ).aestronglyMeasurable
              (ae_of_all _ n8A))
            (gp4.mul_bdd (continuous_const.sub hφ).aestronglyMeasurable
              (ae_of_all _ n8A))
          intro y
          have hy : φ y ≤ B := (abs_le.mp (hB y)).2
          exact mul_le_mul_of_nonneg_right (hdom t ht y) (sub_nonneg.mpr hy)
        _ = (∫ y, H t y ∂g.e6) * B -
            (∫ y, H t y * φ y ∂g.e6) := by
          simp_rw [mul_sub]
          rw [integral_sub (gp4.mul_const B) (n8B t ht), integral_mul_const]
        _ ≤ _ := by nlinarith [hHm t ht]
    constructor <;> linarith
  have aeB := hK.n8y (φ := fun y => B + φ y)
    (continuous_const.add hφ).continuousOn hx
  have aec := hK.n8y (φ := fun y => B - φ y)
    (continuous_const.sub hφ).continuousOn hx
  have jG : Tendsto
      (fun t => (∫ y, K t x y * (B + φ y) ∂g.e6) - B)
      (𝓝[>] 0) (𝓝 (φ x)) := by
    simpa using aeB.sub_const B
  have j4 : Tendsto
      (fun t => B - (∫ y, K t x y * (B - φ y) ∂g.e6))
      (𝓝[>] 0) (𝓝 (φ x)) := by
    simpa using aec.const_sub B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' jG j4
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbounds t ht).1
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hbounds t ht).2
theorem tlM
    {Ω : ℕ → Set M} {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hcover : (⋃ j, Ω j) = univ)
    (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
    (hbdd : ∀ t, 0 < t → ∀ x y, BddAbove (range (fun j => K j t x y)))
    {φ : M → ℝ} (hφ : Qm φ) {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) (x : M) :
    Tendsto (fun t => ∫ y, (⨆ j, K j t x y) * φ y ∂g.e6)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  have hx : x ∈ ⋃ j, Ω j := by rw [hcover]; trivial
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
  have al5 (t : ℝ) (ht : 0 < t) :=
    g.n78
      (fun j => (hK j).fbR ht x)
      (fun j y => (hK j).nonneg t ht x y) (hmono t ht x) (hbdd t ht x)
      (fun j => (hK j).jmZ ht x)
  exact tlL (hK j) hxj
    (fun t ht => (al5 t ht).1) (fun t ht => (al5 t ht).2)
    (fun t ht y => le_ciSup (hbdd t ht x y) j) hφ hB
theorem tim
    {Ω : ℕ → Set M} {K : ℕ → ℝ → M → M → ℝ}
    (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
    (hcover : (⋃ j, Ω j) = univ)
    (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
    (hbdd : ∀ t, 0 < t → ∀ x y, BddAbove (range (fun j => K j t x y)))
    {φ : M → ℝ} (hφ : Qm φ) (hc : HasCompactSupport φ) (x : M) :
    Tendsto (fun t => ∫ y, (⨆ j, K j t x y) * φ y ∂g.e6)
      (𝓝[>] 0) (𝓝 (φ x)) := by
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hφ
  exact tlM
    hK hcover hmono hbdd hφ hB x
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
noncomputable def aDy {M : Type u}
    (K : ℕ → ℝ → M → M → ℝ) (t : ℝ) (x y : M) : ℝ := ⨆ j, K j t x y
namespace b40
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qn M] [Qv M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g}
  {Ω : ℕ → Set M} {K : ℕ → ℝ → M → M → ℝ}
  (hK : ∀ j, Dirichlet.ckS D (Ω j) (K j))
  (hmono : ∀ t, 0 < t → ∀ x y, Monotone (fun j => K j t x y))
  (hbdd : ∀ t, 0 < t → ∀ x y, BddAbove (range (fun j => K j t x y)))
include hbdd in
omit [Qb M] [T3Space M] [Qn M] [Qv M] in
theorem hy7 (j : ℕ) {t : ℝ} (ht : 0 < t) (x y : M) :
    K j t x y ≤ aDy K t x y :=
  le_ciSup (hbdd t ht x y) j
include hmono hbdd in
omit [Qb M] [T3Space M] [Qn M] [Qv M] in
theorem eo0 {t : ℝ} (ht : 0 < t) (x y : M) :
    Tendsto (fun j => K j t x y) atTop (𝓝 (aDy K t x y)) :=
  tendsto_atTop_ciSup (hmono t ht x y) (hbdd t ht x y)
include hK hbdd in
theorem nonneg {t : ℝ} (ht : 0 < t) (x y : M) :
    0 ≤ aDy K t x y :=
  ((hK 0).nonneg t ht x y).trans (hy7 hbdd 0 ht x y)
include hK in
theorem symmetric {t : ℝ} (ht : 0 < t) (x y : M) :
    aDy K t x y = aDy K t y x := by
  unfold aDy
  congr 1
  funext j
  exact (hK j).symmetric t ht x y
include hK hbdd in
theorem lowerSemicontinuous :
    LowerSemicontinuous (fun p : (M × M) × Ioi (0 : ℝ) =>
      aDy K p.2 p.1.1 p.1.2) :=
  lowerSemicontinuous_ciSup (fun p => hbdd p.2 p.2.property p.1.1 p.1.2)
    (fun j => (hK j).continuous.lowerSemicontinuous)
include hK hmono hbdd in
theorem mass {t : ℝ} (ht : 0 < t) (x : M) :
    Integrable (aDy K t x) g.e6 ∧
      (∫ y, aDy K t x y ∂g.e6) ≤ 1 :=
  g.n78
    (fun j => (hK j).fbR ht x)
    (fun j y => (hK j).nonneg t ht x y)
    (hmono t ht x) (hbdd t ht x)
    (fun j => (hK j).jmZ ht x)
include hK hbdd in
theorem positive (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {t : ℝ} (ht : 0 < t) (x y : M) :
    0 < aDy K t x y := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ y)
  exact ((hK (max i j)).positive t ht x (amW (le_max_left i j) hi)
    y (amW (le_max_right i j) hj)).trans_le
      (hy7 hbdd (max i j) ht x y)
include hK hmono hbdd in
theorem semigroup {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : M) :
    Integrable (fun z => aDy K s x z *
      aDy K t z y) g.e6 ∧
    aDy K (s + t) x y =
      ∫ z, aDy K s x z *
        aDy K t z y ∂g.e6 := by
  have hst : 0 < s + t := add_pos hs ht
  have hi (j : ℕ) := ((hK j).kS5 hs ht x y).1
  have hpos (j : ℕ) (z : M) : 0 ≤ K j s x z * K j t z y :=
    mul_nonneg ((hK j).nonneg s hs x z) ((hK j).nonneg t ht z y)
  have hm (z : M) : Monotone (fun j => K j s x z * K j t z y) := by
    intro i j hij
    exact mul_le_mul (hmono s hs x z hij) (hmono t ht z y hij)
      ((hK i).nonneg t ht z y) ((hK j).nonneg s hs x z)
  have hl (z : M) := (eo0 hmono hbdd hs x z).mul
    (eo0 hmono hbdd ht z y)
  have hbound (j : ℕ) : (∫ z, K j s x z * K j t z y ∂g.e6) ≤
      aDy K (s + t) x y := by
    rw [← ((hK j).kS5 hs ht x y).2]
    exact hy7 hbdd j hst x y
  have hlim := g.n77 hi hpos hm hl hbound
  refine ⟨hlim.1, ?_⟩
  have hint := integral_tendsto_of_tendsto_of_monotone hi hlim.1
    (ae_of_all _ hm) (ae_of_all _ hl)
  have heq : (fun j => ∫ z, K j s x z * K j t z y ∂g.e6) =
      (fun j => K j (s + t) x y) := by
    funext j
    exact ((hK j).kS5 hs ht x y).2.symm
  rw [heq] at hint
  exact tendsto_nhds_unique (eo0 hmono hbdd hst x y) hint
end b40
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u
noncomputable section
namespace PoincareMT
open abq ah8 aRH q6
theorem jhe (p : aZ) :
    Qx (𝓡 2) (𝓡 2) ∞ (chartAt aW p).symm := by
  have ht : (chartAt aW p).target = univ := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    change (stereographic' 2 (-p)).target = univ
    simp
  exact contMDiffOn_univ.mp (ht ▸ contMDiffOn_chart_symm (I := 𝓡 2))
theorem kK0 (p : aZ) (z : aW)
    (hz : (chartAt aW p).symm z ∈ arU.source) :
    let t := arU ∘ (chartAt aW p).symm
    ContDiffAt ℝ ∞ t z ∧ (fderiv ℝ t z).IsInvertible ∧
      ∃ a : ℝ, 0 < a ∧ ∀ v w : aW,
        inner ℝ (fderiv ℝ t z v) (fderiv ℝ t z w) = a * inner ℝ v w := by
  let c := chartAt aW p
  let t := arU ∘ c.symm
  have sIY : c.target = univ := by
    let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
    change (stereographic' 2 (-p)).target = univ
    simp
  have hc : c.symm.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
  have hs : arU.MDifferentiable (𝓡 2) (𝓡 2) := by
    rw [cOB]
    exact ⟨(contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp),
      (contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp)⟩
  have hcz : z ∈ c.symm.source := by simpa only [c.symm_source, sIY] using mem_univ z
  have dxn := jhe p
  have nS0 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ arU (c.symm z) := by
    rw [cOB] at hz ⊢
    exact (contMDiffOn_chart (I := 𝓡 2) (n := ∞)).contMDiffAt
      ((chartAt aW (-aF6)).open_source.mem_nhds hz)
  have nS1 : ContDiffAt ℝ ∞ t z :=
    contMDiffAt_iff_contDiffAt.mp (nS0.comp z (dxn z))
  refine ⟨nS1, ?_, ?_⟩
  · change (fderiv ℝ (arU ∘ c.symm) z).IsInvertible
    rw [← mfderiv_eq_fderiv, mfderiv_comp z
      (nS0.mdifferentiableAt (by simp)) ((dxn z).mdifferentiableAt (by simp))]
    exact (show (mfderiv (𝓡 2) (𝓡 2) arU (c.symm z)).IsInvertible from
      ⟨hs.mfderiv hz, rfl⟩).comp ⟨hc.mfderiv hcz, rfl⟩
  · let a : ℝ := (16 / (‖z‖ ^ 2 + 4) ^ 2) / (16 / (‖t z‖ ^ 2 + 4) ^ 2)
    have ha : 0 < a := by dsimp only [a]; positivity
    refine ⟨a, ha, ?_⟩
    intro v w
    have he : (aeJ ∘ t) =ᶠ[𝓝 z] c.symm := by
      filter_upwards [dxn.continuous.continuousAt.preimage_mem_nhds
        (arU.open_source.mem_nhds hz)] with y hy
      exact arU.left_inv hy
    have hi : ContDiffAt ℝ ∞ (fun q => (aeJ q).1) (t z) := by
      let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
      exact contMDiffAt_iff_contDiffAt.mp
        ((contMDiff_coe_sphere (E := lQ) (n := 2) (m := ∞)
          (aeJ (t z))).comp _ (bds (t z)))
    have he' : (fun q => (aeJ (t q)).1) =ᶠ[𝓝 z]
        (fun q => (c.symm q).1) := he.mono fun _ h => congrArg Subtype.val h
    have hderiv (v : aW) :
        fderiv ℝ (fun q => (aeJ q).1) (t z) (fderiv ℝ t z v) =
          fderiv ℝ (fun q => (c.symm q).1) z v := by
      have h := he'.fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ ((fun q => (aeJ q).1) ∘ t) z = _ at h
      rw [fderiv_comp z (hi.differentiableAt (by simp))
        (nS1.differentiableAt (by simp))] at h
      exact congrArg (fun L => L v) h
    have h : inner ℝ
        (fderiv ℝ (fun q => (aeJ q).1) (t z) (fderiv ℝ t z v))
        (fderiv ℝ (fun q => (aeJ q).1) (t z) (fderiv ℝ t z w)) =
        (16 / (‖t z‖ ^ 2 + 4) ^ 2) * inner ℝ (fderiv ℝ t z v) (fderiv ℝ t z w) := by
      simpa only [aeJ, cOB] using
        M36.gmv (-aF6) (t z)
          (fderiv ℝ t z v) (fderiv ℝ t z w)
    rw [hderiv v, hderiv w, M36.gmv] at h
    have hσ : (16 / (‖t z‖ ^ 2 + 4) ^ 2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
    change inner ℝ (fderiv ℝ t z v) (fderiv ℝ t z w) = a * inner ℝ v w
    dsimp only [a]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hσ).2
    exact (mul_comm _ _).trans h.symm
private noncomputable def d3y {n : ℕ}
    (Γ : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n)) (u : aW → Qa ℝ (Fin n)) (z : aW) :
    Qa ℝ (Fin n) :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  fderiv ℝ (fderiv ℝ u) z (e 0) (e 0) + fderiv ℝ (fderiv ℝ u) z (e 1) (e 1) +
    Γ (u z) (fderiv ℝ u z (e 0)) (fderiv ℝ u z (e 0)) +
    Γ (u z) (fderiv ℝ u z (e 1)) (fderiv ℝ u z (e 1))
private theorem sIZ {n : ℕ}
    (Γ : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n))
    {u v : aW → Qa ℝ (Fin n)} {z : aW} (h : u =ᶠ[𝓝 z] v) :
    d3y Γ u z = d3y Γ v z := by
  simp only [d3y, h.eq_of_nhds, h.fderiv_eq, h.fderiv.fderiv_eq]
private theorem sI0 {n : ℕ}
    {Γ : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n)}
    {u : aW → Qa ℝ (Fin n)} {z : aW}
    (hu : Qk ℝ ∞ u z) (hΓ : Qk ℝ ∞ Γ (u z)) :
    Ql (d3y Γ u) z := by
  have hd := hu.fderiv_right (m := ∞) (by simp)
  have hdd := hd.fderiv_right (m := ∞) (by simp)
  have hcol (i : Fin 2) := hd.clm_apply
    (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i))
  have hdiag (i : Fin 2) := (hdd.clm_apply
    (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i))).clm_apply
      (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 2) ℝ i))
  exact (((hdiag 0).add (hdiag 1)).add
    (((hΓ.comp z hu).clm_apply (hcol 0)).clm_apply (hcol 0))).add
      (((hΓ.comp z hu).clm_apply (hcol 1)).clm_apply (hcol 1)) |>.continuousAt
variable {n : ℕ} {M : Type u} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
theorem sI1 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : ContMDiff (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (p : aZ) (b : M) (z : aW)
    (hz : f ((chartAt aW p).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    let u := (extChartAt (𝓡 n) b) ∘ (f ∘ (chartAt aW p).symm)
    let Γ := aaZ (g.c7 (extChartAt (𝓡 n) b).symm)
    d3y Γ u z = 0 := by
  let c := extChartAt (𝓡 n) b
  let ψ := (chartAt aW p).symm
  let u := c ∘ (f ∘ ψ)
  let Γ := aaZ (g.c7 c.symm)
  let O := (f ∘ ψ) ⁻¹' c.source
  have hψ := jhe p
  have hφ : ContMDiff (𝓡 2) (𝓡 n) ∞ (f ∘ ψ) := hf.comp hψ
  have hO : IsOpen O := hφ.continuous.isOpen_preimage _ (isOpen_extChartAt_source b)
  have hu (w : aW) (hw : w ∈ O) : ContDiffAt ℝ ∞ u w :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := b) (n := ∞)
        (by simpa only [O, c, mem_preimage, Function.comp_apply, extChartAt_source]
          using hw)).comp w (hφ w))
  have hΓ (w : aW) (hw : w ∈ O) : ContDiffAt ℝ ∞ Γ (u w) :=
    aOg
      ((g.apf b).contDiffAt
        ((isOpen_extChartAt_target b).mem_nhds (c.map_source hw)))
      (g.aDh b (c.map_source hw))
  have hoff (w : aW) (hw : w ∈ O) (hwp : ψ w ∈ arU.source) :
      d3y Γ u w = 0 := by
    let t := arU ∘ ψ
    let v := c ∘ (f ∘ aeJ)
    have he : (v ∘ t) =ᶠ[𝓝 w] u := by
      filter_upwards [hψ.continuous.continuousAt.preimage_mem_nhds
        (arU.open_source.mem_nhds hwp)] with q hq
      exact congrArg (fun x => c (f x)) (arU.left_inv hq)
    have sI2 : aeJ (t w) = ψ w := arU.left_inv hwp
    have hw' : f (aeJ (t w)) ∈ c.source := by rw [sI2]; exact hw
    have hv : ContDiffAt ℝ ∞ v (t w) := contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (x := b) (n := ∞)
        (by simpa only [c, extChartAt_source, Function.comp_apply] using hw')).comp _
          ((hf.comp bds) (t w)))
    obtain ⟨ht, g8K, a, ha, acN⟩ := kK0 p w hwp
    have ht2 : ContDiffAt ℝ 2 t w := ht.of_le (WithTop.coe_le_coe.mpr le_top)
    have hv2 : ContDiffAt ℝ 2 v (t w) := hv.of_le (WithTop.coe_le_coe.mpr le_top)
    have hsurj : Function.Surjective (fderiv ℝ t w) := by
      obtain ⟨L, hL⟩ := g8K
      rw [← hL]
      exact L.surjective
    have hlocal := hψ.continuous.continuousAt.preimage_mem_nhds
      (arU.open_source.mem_nhds hwp)
    have hself : (fun q => inner ℝ (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 0))) =ᶠ[𝓝 w]
        (fun q => inner ℝ (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 1))
          (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 1))) := by
      filter_upwards [hlocal] with q hq
      obtain ⟨_, _, a, _, hg⟩ := kK0 p q hq
      rw [hg, hg]
      simp
    have horth : (fun q => inner ℝ (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (fderiv ℝ t q (EuclideanSpace.basisFun (Fin 2) ℝ 1))) =ᶠ[𝓝 w] (fun _ => 0) := by
      filter_upwards [hlocal] with q hq
      obtain ⟨_, _, a, _, hg⟩ := kK0 p q hq
      rw [hg]
      simp [EuclideanSpace.inner_single_left, EuclideanSpace.basisFun]
    have ab7 := jhf ht2 hsurj hself horth
    have hτ : d3y Γ v (t w) = 0 := by
      have h := ai3 b (t w) hw'
      change aco Γ v
        (fun r => fderiv ℝ v r (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) (t w) + aco Γ v
        (fun r => fderiv ℝ v r (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) (t w) = 0 at h
      simp only [aco, ckt hv2] at h
      unfold d3y
      convert h using 1
      abel
    rw [← sIZ Γ he]
    exact kK1 Γ hv2 ht2 ha
      (fun i j => by
        simpa [EuclideanSpace.basisFun, EuclideanSpace.inner_single_left] using
          (acN (EuclideanSpace.basisFun (Fin 2) ℝ i)
          (EuclideanSpace.basisFun (Fin 2) ℝ j))) ab7 hτ
  by_cases hzp : ψ z ∈ arU.source
  · exact hoff z hz hzp
  · have bdt : ψ z = aF6 := by simpa [arU] using hzp
    have htarget : (chartAt aW p).target = univ := by
      let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
      change (stereographic' 2 (-p)).target = univ
      simp
    have g8L : Function.Injective ψ := by
      intro x y h
      exact (chartAt aW p).symm.injOn
        (by simpa only [OpenPartialHomeomorph.symm_source, htarget] using mem_univ x)
        (by simpa only [OpenPartialHomeomorph.symm_source, htarget] using mem_univ y) h
    have he : d3y Γ u =ᶠ[𝓝[≠] z] (fun _ => 0) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hO.mem_nhds hz)]
        with w hw hwO
      apply hoff w hwO
      have hne : ψ w ≠ aF6 := fun h => hw (g8L (h.trans bdt.symm))
      simpa [arU] using hne
    exact tendsto_nhds_unique
      ((sI0 (hu z hz) (hΓ z hz)).tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' he.symm)
private theorem sI3
    {Γ : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n)}
    {u : aW → Qa ℝ (Fin n)} {O : Set aW}
    (hO : IsOpen O) (hu : Qo ℝ 2 u O)
    (hΓ : ∀ z ∈ O, Qk ℝ 1 Γ (u z))
    (hsym : ∀ z ∈ O, ∀ a b, Γ (u z) a b = Γ (u z) b a)
    (hτ : ∀ z ∈ O, d3y Γ u z = 0) {z : aW} (hz : z ∈ O) :
    (∀ᶠ w in 𝓝 z, fderiv ℝ u w = 0) ∨ ∀ᶠ w in 𝓝[≠] z, fderiv ℝ u w ≠ 0 := by
  let C := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let L := C.toContinuousLinearMap
  let v := u ∘ L
  let V := L ⁻¹' O
  have hL1 : L 1 = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    ext i
    fin_cases i <;> simp [L, C, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hLI : L Complex.I = EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i
    fin_cases i <;> simp [L, C, Complex.orthonormalBasisOneI_repr_apply,
      EuclideanSpace.basisFun_apply]
  have hV : IsOpen V := L.continuous.isOpen_preimage _ hO
  have fDQ (w : ℂ) (hw : w ∈ V) := hu.contDiffAt (hO.mem_nhds hw)
  have hL2 (w : ℂ) : Qk ℝ 2 L w := L.contDiff.contDiffAt
  have g8M (w : ℂ) (hw : w ∈ V) : Qk ℝ 2 v w :=
    (fDQ w hw).comp w (hL2 w)
  have hD (w : ℂ) (hw : w ∈ V) : fderiv ℝ v w = (fderiv ℝ u (L w)).comp L := by
    rw [fderiv_comp w ((fDQ w hw).differentiableAt (by simp)) L.differentiableAt,
      L.fderiv]
  have hDD (w : ℂ) (hw : w ∈ V) (d : ℂ) :
      fderiv ℝ (fderiv ℝ v) w d d = fderiv ℝ (fderiv ℝ u) (L w) (L d) (L d) := by
    rw [dj9 (fDQ w hw) (hL2 w)]
    have heqL : fderiv ℝ (L : ℂ → aW) = fun _ => L := by
      funext w
      exact L.fderiv
    simp only [heqL, fderiv_const_apply, zero_apply, map_zero, add_zero]
  have hvτ (w : ℂ) (hw : w ∈ V) :
      aco Γ v (fun q => fderiv ℝ v q 1) 1 w +
        aco Γ v (fun q => fderiv ℝ v q Complex.I) Complex.I w = 0 := by
    simp only [aco, ckt (g8M w hw), hDD w hw,
      hD w hw, ContinuousLinearMap.comp_apply, hL1, hLI]
    have h := hτ (L w) hw
    unfold d3y at h
    change _ + _ + _ + _ = 0 at h
    dsimp only [v, Function.comp_apply]
    convert h using 1
    abel
  have hzV : C.symm z ∈ V := by simpa only [V, mem_preimage, L,
    ContinuousLinearEquiv.coe_coe, C.apply_symm_apply] using hz
  have ha := sI5 hV
    (fun w hw => (g8M w hw).contDiffWithinAt)
    (fun w hw => hΓ (L w) hw) (fun w hw => hsym (L w) hw) hvτ hzV
  have hzero (w : ℂ) (hw : w ∈ V) : fderiv ℝ v w = 0 ↔ fderiv ℝ u (L w) = 0 := by
    rw [hD w hw]
    constructor
    · intro h
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨x, hx⟩ := C.surjective y
      have he := congrArg (fun D : ℂ →L[ℝ] Qa ℝ (Fin n) => D x) h
      change fderiv ℝ u (L w) (C x) = 0 at he
      simpa only [hx, zero_apply] using he
    · intro h
      rw [h, ContinuousLinearMap.zero_comp]
  have hzero' (w : aW) (hw : w ∈ O) :
      fderiv ℝ v (C.symm w) = 0 ↔ fderiv ℝ u w = 0 := by
    have hwV : C.symm w ∈ V := by simpa only [V, mem_preimage, L,
      ContinuousLinearEquiv.coe_coe, C.apply_symm_apply] using hw
    simpa only [L, ContinuousLinearEquiv.coe_coe, C.apply_symm_apply] using hzero _ hwV
  rcases ha with ha | ha
  · left
    filter_upwards [C.symm.continuous.continuousAt.eventually ha, hO.mem_nhds hz] with w hw hwO
    exact (hzero' w hwO).mp hw
  · right
    rw [eventually_nhdsWithin_iff] at ha ⊢
    filter_upwards [C.symm.continuous.continuousAt.eventually ha, hO.mem_nhds hz] with w hw hwO
    intro hwz hzero
    exact hw (fun h => hwz (C.symm.injective h)) ((hzero' w hwO).mpr hzero)
private theorem sI6
    (f : aZ → M) (hf : Qx (𝓡 2) (𝓡 n) ∞ f)
    (p : aZ) (b : M) (z : aW)
    (hz : f ((chartAt aW p).symm z) ∈ (extChartAt (𝓡 n) b).source) :
    fderiv ℝ ((extChartAt (𝓡 n) b) ∘ (f ∘ (chartAt aW p).symm)) z = 0 ↔
      mfderiv (𝓡 2) (𝓡 n) f ((chartAt aW p).symm z) = 0 := by
  let c := extChartAt (𝓡 n) b
  let ψ := (chartAt aW p).symm
  have hψ := jhe p
  have hcd : Qy (𝓡 n) (𝓡 n) c (f (ψ z)) :=
    (contMDiffAt_extChartAt' (x := b) (n := ∞)
      (by simpa only [extChartAt_source] using hz)).mdifferentiableAt (by simp)
  have hA := isInvertible_mfderiv_extChartAt (I := 𝓡 n) hz
  have hB : (mfderiv (𝓡 2) (𝓡 2) ψ z).IsInvertible := by
    have hψd : ψ.MDifferentiable (𝓡 2) (𝓡 2) :=
      ⟨(contMDiffOn_chart_symm (n := ∞)).mdifferentiableOn (by simp),
        (contMDiffOn_chart (n := ∞)).mdifferentiableOn (by simp)⟩
    have hzs : z ∈ ψ.source := by
      let : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
      change z ∈ (stereographic' 2 (-p)).target
      simp
    exact ⟨hψd.mfderiv hzs, rfl⟩
  rw [← mfderiv_eq_fderiv, mfderiv_comp z hcd
    ((hf.comp hψ).mdifferentiable (by simp) z), mfderiv_comp z
      (hf.mdifferentiable (by simp) _) (hψ.mdifferentiable (by simp) z)]
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have he := congrArg (fun D => D ((mfderiv (𝓡 2) (𝓡 2) ψ z).inverse v)) h
    change mfderiv (𝓡 n) (𝓡 n) c (f (ψ z))
      (mfderiv (𝓡 2) (𝓡 n) f (ψ z) (mfderiv (𝓡 2) (𝓡 2) ψ z
        ((mfderiv (𝓡 2) (𝓡 2) ψ z).inverse v))) = 0 at he
    rw [hB.self_apply_inverse] at he
    change mfderiv (𝓡 2) (𝓡 n) f (ψ z) v = 0
    exact hA.injective (he.trans (map_zero (mfderiv (𝓡 n) (𝓡 n) c (f (ψ z)))).symm)
  · intro h
    rw [h, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
theorem sI7 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qx (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (p : aZ) :
    dka (n := n) f ∈ 𝓝 p ∨
      ∀ᶠ q in 𝓝[≠] p, q ∉ dka (n := n) f := by
  let c := chartAt aW p
  let b := f p
  let d := extChartAt (𝓡 n) b
  let u := d ∘ (f ∘ c.symm)
  let Γ := aaZ (g.c7 d.symm)
  let O := (f ∘ c.symm) ⁻¹' d.source
  have hψ := jhe p
  have hφ : Qx (𝓡 2) (𝓡 n) ∞ (f ∘ c.symm) := hf.comp hψ
  have hO : IsOpen O := hφ.continuous.isOpen_preimage _ (isOpen_extChartAt_source b)
  have hu (w : aW) (hw : w ∈ O) : Qk ℝ ∞ u w :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_extChartAt' (x := b) (n := ∞)
      (by simpa only [O, d, mem_preimage, Function.comp_apply, extChartAt_source]
        using hw)).comp w (hφ w))
  have hΓ (w : aW) (hw : w ∈ O) : Qk ℝ ∞ Γ (u w) :=
    aOg
      ((g.apf b).contDiffAt
        ((isOpen_extChartAt_target b).mem_nhds (d.map_source hw)))
      (g.aDh b (d.map_source hw))
  have hcp : p ∈ c.source := mem_chart_source _ _
  have hzp : c.symm (c p) = p := c.left_inv hcp
  have hzO : c p ∈ O := by
    change f (c.symm (c p)) ∈ d.source
    rw [hzp]
    exact mem_extChartAt_source _
  have ha := sI3 hO
    (fun w hw => ((hu w hw).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt)
    (fun w hw => (hΓ w hw).of_le (by simp))
    (fun w _ => c7E g b (u w))
    (fun w hw => sI1 g f hf ai3 p b w hw) hzO
  have hloc : ∀ᶠ q in 𝓝 p, q ∈ c.source ∧ f q ∈ d.source := by
    filter_upwards [c.open_source.mem_nhds hcp,
      hf.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source (I := 𝓡 n) (f p)))]
      with q hq hqf
    exact ⟨hq, hqf⟩
  have cGo (q : aZ) (hq : q ∈ c.source) (hqf : f q ∈ d.source) :
      fderiv ℝ u (c q) = 0 ↔ q ∈ dka (n := n) f := by
    have hqz : c.symm (c q) = q := c.left_inv hq
    have hq' : f (c.symm (c q)) ∈ d.source := by rw [hqz]; exact hqf
    have h := sI6 f hf p b (c q) hq'
    change fderiv ℝ u (c q) = 0 ↔ mfderiv (𝓡 2) (𝓡 n) f (c.symm (c q)) = 0 at h
    rw [hqz] at h
    exact h
  have hcc : Ql c p := c.continuousAt hcp
  rcases ha with ha | ha
  · left
    filter_upwards [hcc.eventually ha, hloc] with q hq hqO
    exact (cGo q hqO.1 hqO.2).mp hq
  · right
    rw [eventually_nhdsWithin_iff] at ha ⊢
    filter_upwards [hcc.eventually ha, hloc] with q hq hqO
    intro hqp hqS
    exact hq (fun h => hqp (c.injOn hqO.1 hcp h)) ((cGo q hqO.1 hqO.2).mpr hqS)
variable [T2Space M]
theorem nS2 (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qx (𝓡 2) (𝓡 n) ∞ f)
    (ai3 : ceB g f) (jhh : ∃ p q, f p ≠ f q) :
    (dka (n := n) f).Finite := by
  let : Qr aZ := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num [lQ]) (0 : lQ) 1)
  apply sI8 _ (sI7 g f hf ai3)
  intro kL
  have hd (p : aZ) : mfderiv (𝓡 2) (𝓡 n) f p = 0 := by
    exact (show p ∈ dka (n := n) f from kL ▸ mem_univ p)
  have he (z : aW) : bBX g f z = 0 := by
    unfold bBX agl xZ
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _), hd]
    rw [Matrix.trace_fin_two]
    simp only [ContinuousLinearMap.zero_comp, zero_apply, map_zero, zero_add, mul_zero]
  obtain ⟨c, hc⟩ := sI9 g f (hf.of_le (by simp)) he
  obtain ⟨p, q, hpq⟩ := jhh
  exact hpq ((hc p).trans (hc q).symm)
omit [T2Space M] in
theorem nS3 (g : RiemannianMetric n M)
    (f : aZ → M) (hc : bEF g f) (p : aZ)
    (hp : p ∉ dka (n := n) f) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 n) f p) := by
  let : Qd (Qe (𝓡 2) p) :=
    inferInstanceAs (Qd aW)
  let : InnerProductSpace ℝ (Qe (𝓡 2) p) :=
    inferInstanceAs (InnerProductSpace ℝ aW)
  obtain ⟨s, _, hpair⟩ := hc p
  have hs : s ≠ 0 := by
    intro hs
    apply hp
    change mfderiv (𝓡 2) (𝓡 n) f p = 0
    apply ContinuousLinearMap.ext
    intro v
    change mfderiv (𝓡 2) (𝓡 n) f p v = 0
    by_contra hv
    have hpos := g.pos (f p) _ hv
    rw [hpair, hs, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  have hzero (v : Qe (𝓡 2) p) (hv : mfderiv (𝓡 2) (𝓡 n) f p v = 0) : v = 0 := by
    have h := hpair v v
    simp only [hv, map_zero] at h
    have hr := (mul_eq_zero.mp h.symm).resolve_left hs
    rw [eIh] at hr
    exact inner_self_eq_zero.mp hr
  intro v w hvw
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub, hvw, sub_self]
theorem sJa (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qx (𝓡 2) (𝓡 n) ∞ f)
    (jhh : ∃ p q, f p ≠ f q) (a8G : gmw g f) :
    eHZ g f := by
  have ai3 := nS4 g f hf a8G
  have hc := kK2 g f hf ai3
  exact ⟨hf, jhh, hc, a8G,
    nS2 g f hf ai3 jhh,
    nS3 g f hc⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Manifold
namespace PoincareMT.q6
open ah8
variable {P E : Type*}
  [Qd P] [Qh ℝ P]
  [Qd E] [Qh ℝ E]
private theorem nVy
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (u Y : P → E) (w : P → ℝ)
    {p : P} (hw : Qq ℝ w p) (hY : Qq ℝ Y p)
    (d : P) :
    aco Γ u (fun q => w q • Y q) d p =
      fderiv ℝ w p d • Y p + w p • aco Γ u Y d p := by
  rw [aco, fderiv_fun_smul hw hY]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_smul,
    aco, smul_add]
  abel
theorem nVz {e : P → ℝ} {p : P} {rho c : ℝ}
    (he : Qq ℝ e p) (hpos : 0 < rho ^ 2 + e p) (d : P) :
    fderiv ℝ (fun q => (rho ^ 2 + e q) ^ c) p d =
      (rho ^ 2 + e p) ^ c * (c / (rho ^ 2 + e p)) * fderiv ℝ e p d := by
  have hd := ((hasFDerivAt_const (rho ^ 2) p).add he.hasFDerivAt).rpow_const
    (p := c) (Or.inl hpos.ne')
  change HasFDerivAt (fun q => (rho ^ 2 + e q) ^ c)
    ((c * (rho ^ 2 + e p) ^ (c - 1)) • (0 + fderiv ℝ e p)) p at hd
  rw [hd.fderiv]
  simp only [zero_add, smul_apply, smul_eq_mul]
  rw [Real.rpow_sub hpos]
  simp only [Real.rpow_one]
  ring
theorem nUx
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E)
    {e : P → ℝ} {p : P} {rho c : ℝ} (d₀ d₁ : P)
    (he : Qq ℝ e p) (hu : Qk ℝ 2 u p)
    (hpos : 0 < rho ^ 2 + e p)
    (heq :
      aco Γ u
        (fun q => (rho ^ 2 + e q) ^ c • fderiv ℝ u q d₀) d₀ p +
      aco Γ u
        (fun q => (rho ^ 2 + e q) ^ c • fderiv ℝ u q d₁) d₁ p = 0) :
    aco Γ u (fun q => fderiv ℝ u q d₀) d₀ p +
      aco Γ u (fun q => fderiv ℝ u q d₁) d₁ p =
        -(c / (rho ^ 2 + e p)) •
          (fderiv ℝ e p d₀ • fderiv ℝ u p d₀ +
            fderiv ℝ e p d₁ • fderiv ℝ u p d₁) := by
  have hw : Qq ℝ (fun q => (rho ^ 2 + e q) ^ c) p :=
    (differentiableAt_const (rho ^ 2) |>.add he).rpow_const (Or.inl hpos.ne')
  have hdu (d : P) : Qq ℝ (fun q => fderiv ℝ u q d) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [nVy Γ u _ _ hw (hdu d₀),
    nVy Γ u _ _ hw (hdu d₁),
    nVz he hpos, nVz he hpos] at heq
  have ar3 : 0 < (rho ^ 2 + e p) ^ c := Real.rpow_pos_of_pos hpos c
  apply smul_right_injective E ar3.ne'
  dsimp only
  rw [smul_add]
  have hleft :
      (rho ^ 2 + e p) ^ c •
        aco Γ u (fun q => fderiv ℝ u q d₀) d₀ p +
      (rho ^ 2 + e p) ^ c •
        aco Γ u (fun q => fderiv ℝ u q d₁) d₁ p =
      -(((rho ^ 2 + e p) ^ c * (c / (rho ^ 2 + e p)) * fderiv ℝ e p d₀) •
          fderiv ℝ u p d₀ +
        ((rho ^ 2 + e p) ^ c * (c / (rho ^ 2 + e p)) * fderiv ℝ e p d₁) •
          fderiv ℝ u p d₁) := by
    apply eq_neg_iff_add_eq_zero.mpr
    convert heq using 1
    abel
  rw [hleft]; module
def g9x (G : E →L[ℝ] E →L[ℝ] ℝ)
    (a b : E) (rho c x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2 + 2 * c / (rho ^ 2 + G a a + G b b) *
    G (x • a + y • b) (x • a + y • b)
theorem sQW
    (G : E →L[ℝ] E →L[ℝ] ℝ) (a b : E) {rho c : ℝ}
    (hG : ∀ v : E, 0 ≤ G v v) (hsym : ∀ v w : E, G v w = G w v)
    (jD : 0 < rho) (hc : 0 ≤ c) (x y : ℝ) :
    x ^ 2 + y ^ 2 ≤ g9x G a b rho c x y ∧
      g9x G a b rho c x y ≤ (1 + 2 * c) * (x ^ 2 + y ^ 2) := by
  have hden : 0 < rho ^ 2 + G a a + G b b := by
    have ha := hG a; have hb := hG b; positivity
  have afR : G (x • a + y • b) (x • a + y • b) ≤
      (G a a + G b b) * (x ^ 2 + y ^ 2) := by
    have hnonneg := hG (y • a - x • b)
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      smul_eq_mul] at hnonneg ⊢
    rw [hsym b a] at hnonneg ⊢
    nlinarith only [hnonneg]
  have hquot : G (x • a + y • b) (x • a + y • b) /
      (rho ^ 2 + G a a + G b b) ≤ x ^ 2 + y ^ 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg (sq_nonneg rho) (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have hm := mul_le_mul_of_nonneg_left hquot
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc)
  unfold g9x
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (div_nonneg (by positivity) hden.le) (hG _))
  · calc
      _ = x ^ 2 + y ^ 2 + 2 * c *
          (G (x • a + y • b) (x • a + y • b) /
            (rho ^ 2 + G a a + G b b)) := by ring
      _ ≤ x ^ 2 + y ^ 2 + 2 * c * (x ^ 2 + y ^ 2) := add_le_add le_rfl hm
      _ = _ := by ring
private def cyA (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E)
    (d e : P) (p : P) : E :=
  aco Γ u (fun q => fderiv ℝ u q d) d p +
    aco Γ u (fun q => fderiv ℝ u q e) e p
private theorem sQ1
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E} {p : P}
    (hΓ : Qk ℝ ∞ Γ (u p)) (hu : Qk ℝ ∞ u p) (d e : P) :
    Qk ℝ ∞ (cyA Γ u d e) p :=
  (dxL hΓ hu
    ((hu.fderiv_right (by simp)).clm_apply contDiffAt_const) d).add
  (dxL hΓ hu
    ((hu.fderiv_right (by simp)).clm_apply contDiffAt_const) e)
private theorem sQ2
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E} {p : P} (d e : P)
    (hu : Qk ℝ ∞ u p) (hΓ : Qk ℝ ∞ Γ (u p))
    (hsymm : ∀ᶠ q in 𝓝 p, ∀ a b, Γ (u q) a b = Γ (u q) b a) :
    aco Γ u (aco Γ u (fun r => fderiv ℝ u r d) d) d p +
      aco Γ u (aco Γ u (fun r => fderiv ℝ u r d) e) e p =
      aco Γ u (cyA Γ u d e) d p +
      aWd Γ (u p) (fderiv ℝ u p e) (fderiv ℝ u p d)
        (fderiv ℝ u p e) := by
  have hu2 : Qk ℝ 2 u p := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdu (v : P) : Qk ℝ ∞ (fun r => fderiv ℝ u r v) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hH (v w : P) : Qk ℝ ∞
      (aco Γ u (fun r => fderiv ℝ u r v) w) p :=
    dxL hΓ hu (hdu v) w
  have hswap : aco Γ u (fun r => fderiv ℝ u r d) e =ᶠ[𝓝 p]
      aco Γ u (fun r => fderiv ℝ u r e) d := by
    filter_upwards [hu2.eventually (by norm_num), hsymm] with q hq hsq
    exact d3N hq hsq e d
  have hcomm := fEj hu2 ((hdu e).of_le (WithTop.coe_le_coe.mpr le_top))
    (hΓ.differentiableAt (by simp)) e d
  rw [b4D Γ u hswap e]
  unfold cyA
  rw [nUW Γ u ((hH d d).differentiableAt (by simp))
    ((hH e e).differentiableAt (by simp))]
  rw [sub_eq_iff_eq_add.mp hcomm]
  abel
def c7R (G : P → E →L[ℝ] E →L[ℝ] ℝ)
    (u : P → E) (d e p : P) : ℝ :=
  G p (fderiv ℝ u p d) (fderiv ℝ u p d) +
    G p (fderiv ℝ u p e) (fderiv ℝ u p e)
def gng (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (G : P → E →L[ℝ] E →L[ℝ] ℝ) (u : P → E) (d e v p : P) : ℝ :=
  fderiv ℝ (c7R G u d e) p v -
    2 * G p (cyA Γ u d e p) (fderiv ℝ u p v)
private theorem nVA
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {O : Set P} {p : P}
    (hO : IsOpen O) (hp : p ∈ O) (d e : P)
    (hu : Qo ℝ ∞ u O) (hG : Qo ℝ ∞ G O)
    (hΓ : ∀ q ∈ O, Qk ℝ ∞ Γ (u q))
    (lV : ∀ q ∈ O, ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun r => G r b c) q v =
        G q (Γ (u q) (fderiv ℝ u q v) b) c +
          G q b (Γ (u q) (fderiv ℝ u q v) c))
    (bK2 : ∀ b c : E, G p b c = G p c b)
    (bHS : ∀ q ∈ O, ∀ b c, Γ (u q) b c = Γ (u q) c b) :
    (fderiv ℝ (fun q => fderiv ℝ
      (fun r => G r (fderiv ℝ u r d) (fderiv ℝ u r d)) q d) p d +
    fderiv ℝ (fun q => fderiv ℝ
      (fun r => G r (fderiv ℝ u r d) (fderiv ℝ u r d)) q e) p e) =
      2 * (G p (aco Γ u (fun r => fderiv ℝ u r d) d p)
          (aco Γ u (fun r => fderiv ℝ u r d) d p) +
        G p (aco Γ u (fun r => fderiv ℝ u r d) e p)
          (aco Γ u (fun r => fderiv ℝ u r d) e p)) +
      2 * G p (aco Γ u (cyA Γ u d e) d p) (fderiv ℝ u p d) +
      2 * G p (aWd Γ (u p) (fderiv ℝ u p e)
        (fderiv ℝ u p d) (fderiv ℝ u p e)) (fderiv ℝ u p d) := by
  have hA : Qo ℝ ∞ (dkg Γ u) O := by
    intro q hq
    exact (jhM (hΓ q hq)
      (hu.contDiffAt (hO.mem_nhds hq))).contDiffWithinAt
  have hY : Qo ℝ ∞ (fun q => fderiv ℝ u q d) O :=
    (hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have kJ (v : P) := nU1 hO hp hA hG hY lV bK2 v
  have ht := sQ2 d e (hu.contDiffAt (hO.mem_nhds hp))
    (hΓ p hp) (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => bHS q hq)
  have hpair := congrArg (fun v => G p v (fderiv ℝ u p d)) ht
  simp only [map_add, add_apply] at hpair
  change ∀ v : P,
    fderiv ℝ (fun q => fderiv ℝ
      (fun r => G r (fderiv ℝ u r d) (fderiv ℝ u r d)) q v) p v =
    2 * G p (aco Γ u
      (aco Γ u (fun r => fderiv ℝ u r d) v) v p) (fderiv ℝ u p d) +
    2 * G p (aco Γ u (fun r => fderiv ℝ u r d) v p)
      (aco Γ u (fun r => fderiv ℝ u r d) v p) at kJ
  rw [kJ d, kJ e]
  linarith only [hpair]
theorem sQT
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {O : Set P} {p : P}
    (hO : IsOpen O) (hp : p ∈ O) (d e : P)
    (hu : ContDiffOn ℝ ∞ u O) (hG : ContDiffOn ℝ ∞ G O)
    (hΓ : ∀ q ∈ O, ContDiffAt ℝ ∞ Γ (u q))
    (lV : ∀ q ∈ O, ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun r => G r b c) q v =
        G q (Γ (u q) (fderiv ℝ u q v) b) c +
          G q b (Γ (u q) (fderiv ℝ u q v) c))
    (bK2 : ∀ b c : E, G p b c = G p c b)
    (bHS : ∀ q ∈ O, ∀ b c, Γ (u q) b c = Γ (u q) c b) :
    let H := fun v w => aco Γ u (fun r => fderiv ℝ u r v) w p
    let τ := cyA Γ u d e p
    fderiv ℝ (gng Γ G u d e d) p d +
      fderiv ℝ (gng Γ G u d e e) p e =
      2 * (G p (H d d) (H d d) + G p (H d e) (H d e) +
        G p (H e d) (H e d) + G p (H e e) (H e e)) +
      2 * (G p (aWd Γ (u p) (fderiv ℝ u p e)
          (fderiv ℝ u p d) (fderiv ℝ u p e)) (fderiv ℝ u p d) +
        G p (aWd Γ (u p) (fderiv ℝ u p d)
          (fderiv ℝ u p e) (fderiv ℝ u p d)) (fderiv ℝ u p e)) -
      2 * G p τ τ := by
  dsimp only
  let N : P → P → ℝ := fun v q => G q (fderiv ℝ u q v) (fderiv ℝ u q v)
  have hdu (v : P) {q : P} (hq : q ∈ O) :
      ContDiffAt ℝ ∞ (fun r => fderiv ℝ u r v) q :=
    ((hu.contDiffAt (hO.mem_nhds hq)).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hN (v : P) {q : P} (hq : q ∈ O) : ContDiffAt ℝ ∞ (N v) q :=
    ((hG.contDiffAt (hO.mem_nhds hq)).clm_apply (hdu v hq)).clm_apply (hdu v hq)
  have zQ {q : P} (hq : q ∈ O) :
      ContDiffAt ℝ ∞ (c7R G u d e) q := (hN d hq).add (hN e hq)
  have kJ (v : P) :
      fderiv ℝ (fun q => fderiv ℝ (c7R G u d e) q v) p v =
      fderiv ℝ (fun q => fderiv ℝ (N d) q v) p v +
        fderiv ℝ (fun q => fderiv ℝ (N e) q v) p v := by
    have heq : (fun q => fderiv ℝ (c7R G u d e) q v) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ (N d) q v + fderiv ℝ (N e) q v) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      exact congrArg (fun L => L v)
        (fderiv_fun_add ((hN d hq).differentiableAt (by simp))
          ((hN e hq).differentiableAt (by simp)))
    have hdn (w : P) : DifferentiableAt ℝ (fun q => fderiv ℝ (N w) q v) p :=
      (((hN w hp).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := v))).differentiableAt (by simp)
    rw [heq.fderiv_eq, fderiv_fun_add (hdn d) (hdn e)]
    rfl
  have hτ := sQ1 (hΓ p hp) (hu.contDiffAt (hO.mem_nhds hp)) d e
  have hpair (v : P) :
      fderiv ℝ (fun q => G q (cyA Γ u d e q) (fderiv ℝ u q v)) p v =
      G p (aco Γ u (cyA Γ u d e) v p) (fderiv ℝ u p v) +
        G p (cyA Γ u d e p)
          (aco Γ u (fun q => fderiv ℝ u q v) v p) := by
    exact Poincare.Riemannian.aVo.d3M
      (Γ := dkg Γ u)
      ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      (hτ.differentiableAt (by simp)) ((hdu v hp).differentiableAt (by simp))
      (lV p hp) v
  have aqc (v : P) : fderiv ℝ (gng Γ G u d e v) p v =
      fderiv ℝ (fun q => fderiv ℝ (N d) q v) p v +
      fderiv ℝ (fun q => fderiv ℝ (N e) q v) p v -
      2 * (G p (aco Γ u (cyA Γ u d e) v p) (fderiv ℝ u p v) +
        G p (cyA Γ u d e p)
          (aco Γ u (fun q => fderiv ℝ u q v) v p)) := by
    have hs := (((zQ hp).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := v))).differentiableAt (by simp)
    have ht := (((hG.contDiffAt (hO.mem_nhds hp)).clm_apply hτ).clm_apply
      (hdu v hp)).differentiableAt (by simp)
    have htt : DifferentiableAt ℝ
        (fun q => 2 * G q (cyA Γ u d e q) (fderiv ℝ u q v)) p :=
      (differentiableAt_const (2 : ℝ)).mul ht
    unfold gng
    rw [fderiv_fun_sub hs htt, fderiv_const_mul ht]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [kJ, hpair]
  have hswap : cyA Γ u e d = cyA Γ u d e := by
    funext q
    simp only [cyA, add_comm]
  have hcd := nVA hO hp d e hu hG hΓ lV bK2 bHS
  have hce := nVA hO hp e d hu hG hΓ lV bK2 bHS
  rw [hswap] at hce
  have hsum :
      G p (cyA Γ u d e p)
        (aco Γ u (fun q => fderiv ℝ u q d) d p) +
      G p (cyA Γ u d e p)
        (aco Γ u (fun q => fderiv ℝ u q e) e p) =
      G p (cyA Γ u d e p) (cyA Γ u d e p) := by
    rw [← map_add]
    rfl
  rw [aqc d, aqc e]
  dsimp only [N]
  linarith only [hcd, hce, hsum]
theorem kMC
    (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ v : E, 0 ≤ G v v) (hsym : ∀ v w : E, G v w = G w v)
    (a b v w : E) :
    (G a v + G b w) ^ 2 ≤ (G a a + G b b) * (G v v + G w w) := by
  have am5 (t : ℝ) : 0 ≤ (G a a + G b b) * (t * t) +
      (2 * (G a v + G b w)) * t + (G v v + G w w) := by
    have h := add_nonneg (hG (t • a + v)) (hG (t • b + w))
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    rw [hsym v a, hsym w b] at h
    nlinarith only [h]
  have h := discrim_le_zero am5
  unfold discrim at h
  nlinarith only [h]
theorem nVw
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {p : P} (d e v : P)
    (hu : Qk ℝ ∞ u p) (hG : Qq ℝ G p)
    (lV : ∀ w : P, ∀ b c : E,
      fderiv ℝ (fun r => G r b c) p w =
        G p (Γ (u p) (fderiv ℝ u p w) b) c +
          G p b (Γ (u p) (fderiv ℝ u p w) c))
    (hsym : ∀ b c : E, G p b c = G p c b) :
    fderiv ℝ (c7R G u d e) p v =
      2 * (G p (fderiv ℝ u p d)
        (aco Γ u (fun q => fderiv ℝ u q d) v p) +
        G p (fderiv ℝ u p e)
          (aco Γ u (fun q => fderiv ℝ u q e) v p)) := by
  have hdu (w : P) : Qq ℝ (fun q => fderiv ℝ u q w) p :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiffAt_const (c := w))).differentiableAt (by simp)
  have hcol (w : P) := Poincare.Riemannian.aVo.d3M
    (Γ := dkg Γ u) hG (hdu w) (hdu w) lV v
  unfold c7R
  rw [fderiv_fun_add ((hG.clm_apply (hdu d)).clm_apply (hdu d))
    ((hG.clm_apply (hdu e)).clm_apply (hdu e))]
  simp only [add_apply]
  rw [hcol d, hcol e]
  change G p (aco Γ u (fun q => fderiv ℝ u q d) v p) (fderiv ℝ u p d) +
      G p (fderiv ℝ u p d) (aco Γ u (fun q => fderiv ℝ u q d) v p) +
      (G p (aco Γ u (fun q => fderiv ℝ u q e) v p) (fderiv ℝ u p e) +
      G p (fderiv ℝ u p e) (aco Γ u (fun q => fderiv ℝ u q e) v p)) = _
  rw [hsym (aco Γ u (fun q => fderiv ℝ u q d) v p),
    hsym (aco Γ u (fun q => fderiv ℝ u q e) v p)]
  ring
theorem sQS
    (G : E →L[ℝ] E →L[ℝ] ℝ) (a b τ : E)
    (hG : ∀ v : E, 0 ≤ G v v) (hsym : ∀ v w : E, G v w = G w v)
    {lambda q H X Y x y l₀ l₁ rho c : ℝ}
    (aaY : 1 / 4 ≤ lambda) (g9y : lambda ≤ 4) (hq : 0 ≤ q) (hH : 0 ≤ H)
    (htrace : G a a + G b b = lambda * q)
    (oR : X ^ 2 + Y ^ 2 ≤ 4 * lambda * q * H)
    (hx : lambda * x = X - q * l₀) (hy : lambda * y = Y - q * l₁)
    (hl : l₀ ^ 2 + l₁ ^ 2 ≤ 256) (jD : 0 < rho)
    (hc : 0 ≤ c) (hc' : c ≤ 1 / 32)
    (hτ : τ = -(c / (rho ^ 2 + q)) • (x • a + y • b)) :
    2 * G τ τ + (2 * (l₀ * x + l₁ * y) +
      2 * c / (lambda * (rho ^ 2 + q)) *
        G (l₀ • a + l₁ • b) (x • a + y • b)) ≤ 2 * H + 41000 * q := by
  let s := rho ^ 2 + q
  let V := x ^ 2 + y ^ 2
  let L := l₀ ^ 2 + l₁ ^ 2
  have jil : 0 < lambda := by linarith
  have hs : 0 < s := by dsimp only [s]; positivity
  have hqs : q ≤ s := by dsimp only [s]; nlinarith only [sq_nonneg rho]
  have hVs : 0 ≤ V := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hLs : 0 ≤ L := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hc2 : c ^ 2 ≤ 1 / 1024 := by nlinarith only [hc, hc']
  have hv : V ≤ 32 * q * H + 8192 * q ^ 2 := by
    have hx2 := congrArg (fun t : ℝ => t ^ 2) hx
    have hy2 := congrArg (fun t : ℝ => t ^ 2) hy
    have fO : lambda ^ 2 * V ≤ 2 * (X ^ 2 + Y ^ 2) + 2 * q ^ 2 * L := by
      dsimp only [V, L]
      nlinarith only [hx2, hy2, sq_nonneg (X + q * l₀), sq_nonneg (Y + q * l₁)]
    have kJ := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * q ^ 2)
    have apq := mul_le_mul_of_nonneg_right
      (show 8 * lambda ≤ 32 * lambda ^ 2 by nlinarith only [aaY]) (mul_nonneg hq hH)
    have g9z := mul_le_mul_of_nonneg_right
      (show (512 : ℝ) ≤ 8192 * lambda ^ 2 by nlinarith only [aaY]) (sq_nonneg q)
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos jil)).mp
    dsimp only [L] at fO
    nlinarith only [fO, kJ, apq, g9z, oR]
  have acN (v w : ℝ) : G (v • a + w • b) (v • a + w • b) ≤
      lambda * q * (v ^ 2 + w ^ 2) := by
    have h := hG (w • a - v • b)
    rw [← htrace]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      smul_eq_mul] at h ⊢
    rw [hsym b a] at h ⊢
    nlinarith only [h]
  have d3Q : s ^ 2 * G τ τ = c ^ 2 * G (x • a + y • b) (x • a + y • b) := by
    rw [hτ]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change s ^ 2 * (-(c / s) * (-(c / s) * _)) = _
    field_simp
  have fEt : G τ τ ≤ H / 8 + 32 * q := by
    have h0 := mul_le_mul_of_nonneg_left (acN x y) (sq_nonneg c)
    have h1 := mul_le_mul_of_nonneg_left hv
      (mul_nonneg (sq_nonneg c) (mul_nonneg jil.le hq))
    have hsq := mul_self_le_mul_self hq hqs
    have h2 := mul_le_mul_of_nonneg_right hsq
      (mul_nonneg (mul_nonneg (sq_nonneg c) jil.le) (by positivity : 0 ≤ 32 * H + 8192 * q))
    have h3 := mul_le_mul_of_nonneg_left g9y
      (mul_nonneg (sq_nonneg c) (mul_nonneg (sq_nonneg s)
        (by positivity : 0 ≤ 32 * H + 8192 * q)))
    have h4 := mul_le_mul_of_nonneg_right hc2
      (by positivity : 0 ≤ 4 * s ^ 2 * (32 * H + 8192 * q))
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
    dsimp only [V] at h1
    nlinarith only [d3Q, h0, h1, h2, h3, h4]
  let z := 2 * c / (lambda * s) * G (l₀ • a + l₁ • b) (x • a + y • b)
  have hz : z ^ 2 ≤ L * V := by
    have hcs := kMC G hG hsym
      (l₀ • a + l₁ • b) 0 (x • a + y • b) 0
    simp only [map_zero, add_zero] at hcs
    have hprod := mul_le_mul (acN l₀ l₁) (acN x y) (hG _)
      (mul_nonneg (mul_nonneg jil.le hq) hLs)
    have h := mul_le_mul_of_nonneg_left (hcs.trans hprod)
      (sq_nonneg (2 * c / (lambda * s)))
    have heq : (2 * c / (lambda * s)) ^ 2 *
        ((lambda * q * L) * (lambda * q * V)) = (4 * c ^ 2 * q ^ 2 / s ^ 2) * (L * V) := by
      field_simp; ring
    have xg : 4 * c ^ 2 * q ^ 2 / s ^ 2 ≤ 1 := by
      apply (div_le_iff₀ (sq_pos_of_pos hs)).mpr
      have hsq := mul_self_le_mul_self hq hqs
      have hh := mul_le_mul_of_nonneg_right
        (show 4 * c ^ 2 ≤ 1 by linarith only [hc2]) (sq_nonneg q)
      nlinarith only [hsq, hh]
    have hlast := mul_le_mul_of_nonneg_right xg (mul_nonneg hLs hVs)
    change _ ≤ (2 * c / (lambda * s)) ^ 2 * ((lambda * q * L) * (lambda * q * V)) at h
    rw [heq] at h
    dsimp only [z]
    nlinarith only [h, hlast]
  have aFr : (l₀ * x + l₁ * y) ^ 2 ≤ L * V := by
    dsimp only [L, V]
    nlinarith only [sq_nonneg (l₀ * y - l₁ * x)]
  have mD : 2 * (l₀ * x + l₁ * y) + z ≤ H + 40000 * q := by
    have hsq : (2 * (l₀ * x + l₁ * y) + z) ^ 2 ≤ 9 * L * V := by
      nlinarith only [aFr, hz, sq_nonneg (l₀ * x + l₁ * y - z)]
    have hL := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 9 * V)
    have hV := mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2304)
    have hqH := mul_nonneg hq hH
    have hbound : (2 * (l₀ * x + l₁ * y) + z) ^ 2 ≤ (H + 40000 * q) ^ 2 := by
      dsimp only [L] at hsq
      nlinarith only [hsq, hL, hV, hqH, sq_nonneg H, sq_nonneg q]
    exact le_of_sq_le_sq hbound (by positivity)
  change 2 * G τ τ + (2 * (l₀ * x + l₁ * y) + z) ≤ _
  nlinarith only [fEt, mD, hH, hq]
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem sC5
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    (hsec : D.ahW)
    {K C : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (hC : 0 < C) (hCK : 2 * C ≤ Poincare.ODE.Jacobi.a5b K) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : M, r ≤ g.aVj hc C x := by
  classical
  let p : M := Classical.arbitrary M
  obtain ⟨f, hf, hfp, bZQ, _, dwX, sC6⟩ :=
    g.sC7 D hc hsec p
  have nQt : C ≤ Poincare.ODE.Jacobi.a5b K := by linarith
  obtain ⟨m, hm, lP⟩ := g.sC8
    D hc hK kq hC nQt (dwX 0)
  have hzero : ∀ x, f x = 0 → m ≤ g.aVj hc C x := by
    intro x hx
    exact lP x (show f x ≤ 0 from hx.le)
  refine ⟨min m C, lt_min hm hC, ?_⟩
  apply Poincare.sC9
    (g.nQu D hc hK kq hC nQt)
    hf bZQ dwX hzero
  intro x hx _
  exact g.sDa D hc f p hfp bZQ sC6
    hK hC hCK kq hzero x hx
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem sDG
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p}) :
    ∃ (f : M → ℝ) (Y : (y : M) → TangentSpace (𝓡 n) y) (Φ : ℝ → M → M),
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ᶠ y in 𝓝 p, f y = (g.edist y p).toReal ^ 2) ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) ∧ Y p = 0 ∧
      (∀ᶠ y in 𝓝 p, Y y = (1 / 2 : ℝ) • g.gradient f y) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ y, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t y) Y) ∧
      (∀ s t y, Φ (s + t) y = Φ s (Φ t y)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) ∧
      (∀ t, Φ t p = p) ∧
      (∀ y, y ≠ p → StrictMono (fun t => (g.edist p (Φ t y)).toReal)) ∧
      (∀ y, y ≠ p → ∀ r : ℝ, 0 < r → ∃ t : ℝ,
        (g.edist p (Φ t y)).toReal = r) := by
  let := g.toMetricSpace
  let := g.a0j hc
  obtain ⟨f, hf, hcenter, R, hR, heq, hderiv⟩ :=
    g.nQJ p
  obtain ⟨X, a, hXs, ha, hXp, _, iJ, hapos, hpair⟩ :=
    g.nQK D hc hsec oW
      hf hcenter hR hderiv
  let g7Y : (y : M) → TangentSpace (𝓡 n) y := fun y => (1 / 2 : ℝ) • X y
  have kF : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% g7Y) :=
    hXs.const_smul_section (a := (1 / 2 : ℝ))
  obtain ⟨b, C, Φ, hb, hbpos, cX8, _, _, hzero, amZ, hadd, hs⟩ :=
    g.sB9 hc kF
      (isCompact_singleton (x := p))
  let Y : (y : M) → TangentSpace (𝓡 n) y := fun y => b y • g7Y y
  let margin : M → ℝ := fun y => b y * a y / 2
  have hYs : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) :=
    hb.smul_section kF
  have hYp : Y p = 0 := by simp only [Y, g7Y, hXp, smul_zero]
  have aby : Continuous margin := (hb.continuous.mul ha).div_const 2
  have sDK (y : M) (hyp : y ≠ p) : 0 < margin y :=
    div_pos (mul_pos (hbpos y) (hapos y hyp)) (by norm_num)
  have g7Z : ∀ y : M, y ≠ p → ∀ γ : ℝ → M,
      g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
      γ (g.edist y p).toReal = p →
      (∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
      (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
      g.inner y (Y y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -margin y := by
    intro y _ γ hγ hγ0 hγL oM hmin
    have h := mul_le_mul_of_nonneg_left (hpair y γ hγ hγ0 hγL oM hmin)
      (div_nonneg (hbpos y).le (by norm_num : (0 : ℝ) ≤ 2))
    simp only [Y, g7Y, margin, map_smul, smul_apply, smul_eq_mul]
    nlinarith only [h]
  have hfix (t : ℝ) : Φ t p = p := by
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hYs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      (amZ p) (isMIntegralCurve_const hYp) (hzero p)
    exact congrFun he t
  have hmono (y : M) (hyp : y ≠ p) :
      StrictMono (fun t => (g.edist p (Φ t y)).toReal) :=
    g.nQL D hc hYs hYp aby sDK g7Z
      hzero amZ hadd hs hyp
  have aao (y : M) (hyp : y ≠ p) (r : ℝ) (hr : 0 < r) :
      ∃ t : ℝ, (g.edist p (Φ t y)).toReal = r := by
    apply Poincare.Topology.nQM
      (f := fun z => dist p z) (continuous_const.dist continuous_id) (dist_self p)
      (fun z hzp => dist_pos.mpr (Ne.symm hzp)) ?_ hs.continuous hzero hadd hmono hyp hr
    intro S
    simpa only [Metric.closedBall, dist_comm] using (isCompact_closedBall p S)
  refine ⟨f, Y, Φ, hf, ?_, hYs, hYp, ?_, hzero, amZ, hadd, hs,
    hfix, hmono, aao⟩
  · filter_upwards [Metric.ball_mem_nhds p hR] with y hy
    exact heq y hy
  · have sDL : 0 < R / 4 := by positivity
    filter_upwards [cX8 p (mem_singleton p), Metric.ball_mem_nhds p sDL] with y hy hyR
    change b y = 1 at hy
    simp only [Y, g7Y, hy, one_smul, iJ y (le_of_lt hyR)]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qg (Qa ℝ (Fin n)) M]
  [Qi (𝓡 n) ∞ M]
theorem sDM
    (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) (hsec : D.ahW)
    {o p : M} {c : ℝ}
    (oW : letI := g.toMetricSpace;
      Poincare.Riemannian.ayY.aDP o c = {p}) :
    ∃ (f : M → ℝ) (R : ℝ) (X Y : (y : M) → TangentSpace (𝓡 n) y)
      (Φ : ℝ → M → M),
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ 0 < R ∧
      (∀ y, (g.edist y p).toReal < R → f y = (g.edist y p).toReal ^ 2) ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X) ∧ X p = 0 ∧
      (∀ y, (g.edist y p).toReal ≤ R / 4 → X y = g.gradient f y) ∧
      (∀ y, Y y = g.dMt X y • X y) ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) ∧ Y p = 0 ∧
      (∀ y, g.cV y (Y y) ≤ 1) ∧
      (∀ y, (g.edist y p).toReal ≤ R / 4 →
        Y y = g.dMt (g.gradient f) y • g.gradient f y) ∧
      (∀ y, Φ 0 y = y) ∧
      (∀ y, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t y) Y) ∧
      (∀ s t y, Φ (s + t) y = Φ s (Φ t y)) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) ∧
      (∀ t, Φ t p = p) ∧
      (∀ y, y ≠ p → StrictMono (fun t => (g.edist p (Φ t y)).toReal)) ∧
      (∀ y, y ≠ p → ∀ r : ℝ, 0 < r → ∃ t : ℝ, (g.edist p (Φ t y)).toReal = r) := by
  let := g.toMetricSpace
  let := g.a0j hc
  obtain ⟨f, hf, hcenter, R, hR, heq, hderiv⟩ :=
    g.nQJ p
  obtain ⟨X, a, hXs, ha, hXp, _, iJ, hapos, hpair⟩ :=
    g.nQK D hc hsec oW
      hf hcenter hR hderiv
  let Y : (y : M) → TangentSpace (𝓡 n) y :=
    fun y => g.dMt X y • X y
  let b : M → ℝ := fun y => g.dMt X y * a y
  have jg := g.kIA hXs
  have hYs : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% Y) :=
    jg.smul_section hXs
  have hYp : Y p = 0 := by simp only [Y, hXp, smul_zero]
  have hb : Continuous b := jg.continuous.mul ha
  have hbpos (y : M) (hyp : y ≠ p) : 0 < b y :=
    mul_pos (g.g7H X y) (hapos y hyp)
  have g7Z : ∀ y : M, y ≠ p → ∀ γ : ℝ → M,
      g.og γ (Icc 0 (g.edist y p).toReal) → γ 0 = y →
      γ (g.edist y p).toReal = p →
      (∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = 1) →
      (∀ s ∈ Icc 0 (g.edist y p).toReal, ∀ t ∈ Icc 0 (g.edist y p).toReal,
        g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) →
      g.inner y (Y y) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) ≤ -b y := by
    intro y _ γ hγ hγ0 hγL oM hmin
    have h := mul_le_mul_of_nonneg_left (hpair y γ hγ hγ0 hγL oM hmin)
      (g.g7H X y).le
    simpa only [Y, b, map_smul, smul_apply, smul_eq_mul, mul_neg] using h
  obtain ⟨Φ, hzero, amZ, hadd, hs⟩ :=
    g.sB7 hc hXs
  have hfix (t : ℝ) : Φ t p = p := by
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hYs.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      (amZ p) (isMIntegralCurve_const hYp) (hzero p)
    exact congrFun he t
  have hmono (y : M) (hyp : y ≠ p) :
      StrictMono (fun t => (g.edist p (Φ t y)).toReal) :=
    g.nQL D hc hYs hYp hb hbpos g7Z
      hzero amZ hadd hs hyp
  have aao (y : M) (hyp : y ≠ p) (r : ℝ) (hr : 0 < r) :
      ∃ t : ℝ, (g.edist p (Φ t y)).toReal = r := by
    apply Poincare.Topology.nQM
      (f := fun z => dist p z) (continuous_const.dist continuous_id) (dist_self p)
      (fun z hzp => dist_pos.mpr (Ne.symm hzp)) ?_ hs.continuous hzero hadd hmono hyp hr
    intro S
    simpa only [Metric.closedBall, dist_comm] using (isCompact_closedBall p S)
  refine ⟨f, R, X, Y, Φ, hf, hR, heq, hXs, hXp, iJ, fun _ => rfl,
    hYs, hYp, g.kIB X, ?_, hzero, amZ, hadd, hs,
    hfix, hmono, aao⟩
  intro y hy
  simp only [Y, dMt, iJ y hy]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology BigOperators
private theorem sEh
    {X V ι κ : Type*} [Qb X]
    [Qd V] [InnerProductSpace ℝ V]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (b : OrthonormalBasis ι ℝ V)
    (A : X → MultilinearMap ℝ (fun _ : κ => V) ℝ)
    {x : X} {v : X → κ → V}
    (hA : ∀ p : κ → ι, Ql (fun y => A y (fun j => b (p j))) x)
    (hv : Ql v x) : Ql (fun y => A y (v y)) x := by
  classical
  have heq (y : X) : A y (v y) = ∑ p : κ → ι,
      (∏ j, b.repr (v y j) (p j)) * A y (fun j => b (p j)) := by
    conv_lhs => rw [show v y = (fun j => ∑ i, b.repr (v y j) i • b i) by
      funext j
      exact (b.sum_repr (v y j)).symm]
    rw [(A y).map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  simp_rw [heq]
  apply tendsto_finsetSum
  intro p _
  apply ContinuousAt.mul _ (hA p)
  apply tendsto_finsetProd
  intro j _
  simp only [b.repr_apply_apply]
  exact continuousAt_const.inner ((continuous_apply j).continuousAt.comp hv)
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem sEi
    (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ∀ u v, g.inner y u u = 1 →
      g.inner y v v = 1 → g.inner y u v = 0 →
      κ ≤ D.jW y u v u v := by
  classical
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : FiniteDimensional ℝ (Qe (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) x
  let e := trivializationAt (Qa ℝ (Fin n)) (Qe (𝓡 n)) x
  let L (y : M) : Qe (𝓡 n) y →L[ℝ] Qe (𝓡 n) x :=
    (e.symmL ℝ x).comp (e.continuousLinearMapAt ℝ y)
  let K (y : M) : Qe (𝓡 n) x →L[ℝ] Qe (𝓡 n) y :=
    (e.symmL ℝ y).comp (e.continuousLinearMapAt ℝ x)
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  have hKx (u : Qe (𝓡 n) x) : K x u = u := by
    simp only [K, ContinuousLinearMap.comp_apply, e.symmL_continuousLinearMapAt hx]
  have hKL (y : M) (hy : y ∈ e.baseSet) (u : Qe (𝓡 n) y) :
      K y (L y u) = u := by
    simp only [K, L, ContinuousLinearMap.comp_apply,
      e.continuousLinearMapAt_symmL hx, e.symmL_continuousLinearMapAt hy]
  have hKe (y : M) (hy : y ∈ e.baseSet) (u : Qe (𝓡 n) x) :
      K y u = FiberBundle.extend (Qa ℝ (Fin n)) u y := by
    simp only [K, ContinuousLinearMap.comp_apply, FiberBundle.extend]
    rw [e.symmL_apply hy, e.continuousLinearMapAt_apply_of_mem ℝ hx]
  have hKc (u : Qe (𝓡 n) x) : Ql
      (fun z : M × Qe (𝓡 n) x =>
        TotalSpace.mk' (Qa ℝ (Fin n)) z.1 (K z.1 z.2)) (x, u) := by
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuousAt_fst, ?_⟩
    have heq : (fun z : M × Qe (𝓡 n) x =>
        (e (TotalSpace.mk' (Qa ℝ (Fin n)) z.1 (K z.1 z.2))).2) =ᶠ[𝓝 (x, u)]
        (fun z => e.continuousLinearMapAt ℝ x z.2) := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds (e.open_baseSet.mem_nhds hx)] with z hz
      rw [← e.continuousLinearMapAt_apply_of_mem ℝ hz]
      simp only [K, ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hz]
    exact ((e.continuousLinearMapAt ℝ x).continuous.continuousAt.comp
      continuousAt_snd).congr_of_eventuallyEq heq
  let T := Qe (𝓡 n) x × Qe (𝓡 n) x
  let r (y : M) (z : T) := D.jW y (K y z.1) (K y z.2) (K y z.1) (K y z.2)
  have hrc (z : T) : Ql (fun w : M × T => r w.1 w.2) (x, z) := by
    choose A hA using D.ene
    let B (y : M) := (A y).compLinearMap (fun _ : Fin 4 => (K y).toLinearMap)
    have hcoeff (p : Fin 4 → Fin (Module.finrank ℝ (Qe (𝓡 n) x))) :
        Ql (fun y => B y (fun j => g.orthonormalBasis x (p j))) x := by
      have heq : (fun y => B y (fun j => g.orthonormalBasis x (p j))) =ᶠ[𝓝 x]
          (fun y => D.wX y (fun j =>
            FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x (p j)) y)) := by
        filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
        simp only [B, MultilinearMap.compLinearMap_apply, ContinuousLinearMap.coe_coe,
          ← hA, hKe y hy]
      exact (nQT D x
        (fun j => g.orthonormalBasis x (p j))).congr_of_eventuallyEq heq
    have aWX : Qm (fun w : M × T => ![w.2.1, w.2.2, w.2.1, w.2.2]) := by
      dsimp only [T]
      apply continuous_pi
      intro i
      fin_cases i <;> fun_prop
    have glT (p : Fin 4 → Fin (Module.finrank ℝ (Qe (𝓡 n) x))) :
        Ql (fun w : M × T => B w.1 (fun j => g.orthonormalBasis x (p j))) (x, z) :=
      (hcoeff p).comp_of_eq
        (show ContinuousAt (fun w : M × T => w.1) (x, z) from continuousAt_fst) rfl
    have hc := sEh (g.orthonormalBasis x)
      (fun w : M × T => B w.1) glT
      (aWX.continuousAt (x := (x, z)))
    simpa [r, B, ← hA, wX] using hc
  let F (y : M) (z : T) := r y z +
    (g.inner y (K y z.1) (K y z.1) - 1) ^ 2 +
    (g.inner y (K y z.2) (K y z.2) - 1) ^ 2 +
    (g.inner y (K y z.1) (K y z.2)) ^ 2
  have hFc (z : T) : Ql (fun w : M × T => F w.1 w.2) (x, z) := by
    have hpu : Ql (fun w : M × T => (w.1, w.2.1)) (x, z) :=
      continuousAt_fst.prodMk continuousAt_snd.fst
    have hpv : Ql (fun w : M × T => (w.1, w.2.2)) (x, z) :=
      continuousAt_fst.prodMk continuousAt_snd.snd
    have hu := (hKc z.1).comp_of_eq hpu rfl
    have hv := (hKc z.2).comp_of_eq hpv rfl
    exact (((hrc z).add (((hu.inner_bundle hu).sub continuousAt_const).pow 2)).add
      (((hv.inner_bundle hv).sub continuousAt_const).pow 2)).add ((hu.inner_bundle hv).pow 2)
  have hpos (z : T) : 0 < F x z := by
    have hnonneg := D.jf6 x
      (fun u v hu hv huv => (hsec u v hu hv huv).le) z.1 z.2
    dsimp only [F, r]
    simp only [hKx]
    by_cases hu : g.inner x z.1 z.1 = 1
    · by_cases hv : g.inner x z.2 z.2 = 1
      · by_cases huv : g.inner x z.1 z.2 = 0
        · have hp := hsec z.1 z.2 hu hv huv
          have hp' : 0 < D.jW x z.1 z.2 z.1 z.2 := by
            simpa [oH, hu, hv, huv] using hp
          positivity
        · nlinarith [sq_pos_of_ne_zero huv,
            sq_nonneg (g.inner x z.1 z.1 - 1), sq_nonneg (g.inner x z.2 z.2 - 1)]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hv), sq_nonneg (g.inner x z.1 z.2),
          sq_nonneg (g.inner x z.1 z.1 - 1)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hu), sq_nonneg (g.inner x z.1 z.2),
        sq_nonneg (g.inner x z.2 z.2 - 1)]
  let C : Set T := Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 2
  have hcompact : Qf C := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont : Qm (F x) := continuous_iff_continuousAt.mpr fun z =>
    (hFc z).comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨c, hc, hbound⟩ := hcompact.exists_forall_le' hcont.continuousOn (fun z _ => hpos z)
  have ae3 : ∀ᶠ y in 𝓝 x, ∀ z ∈ C, c / 2 < F y z := by
    apply hcompact.eventually_forall_of_forall_eventually
    intro z hz
    exact (hFc z).eventually (Ioi_mem_nhds (lt_of_lt_of_le (half_lt_self hc) (hbound z hz)))
  have hL : ∀ᶠ y in 𝓝 x, ‖L y‖ < 2 :=
    eventually_norm_symmL_trivializationAt_self_comp_lt (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) x one_lt_two
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [ae3, hL, e.open_baseSet.mem_nhds hx] with y hy hyL bOe
  intro u v hu hv huv
  have hnorm {w : Qe (𝓡 n) y} (hw : g.inner y w w = 1) : ‖L y w‖ ≤ 2 := by
    have hw' : ‖w‖ = 1 := by
      have hh : ‖w‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq w).symm.trans hw
      nlinarith [norm_nonneg w]
    calc
      ‖L y w‖ ≤ ‖L y‖ * ‖w‖ := (L y).le_opNorm w
      _ ≤ 2 := by rw [hw', mul_one]; exact hyL.le
  have hmem : (L y u, L y v) ∈ C := by
    change dist (L y u) 0 ≤ 2 ∧ dist (L y v) 0 ≤ 2
    simpa only [dist_zero_right] using And.intro (hnorm hu) (hnorm hv)
  have hb := hy (L y u, L y v) hmem
  simpa [F, r, hKL y bOe, hu, hv, huv] using hb.le
theorem nQU
    (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ κ > 0, ∀ᶠ y in 𝓝 x, ∀ u v,
      κ * (g.inner y u u * g.inner y v v - (g.inner y u v) ^ 2) ≤
        D.jW y u v u v := by
  obtain ⟨κ, hκ, iJ⟩ := D.sEi x hsec
  refine ⟨κ, hκ, iJ.mono ?_⟩
  intro y hy u v
  apply D.kJi y ?_ u v
  intro a b ha hb hab
  simpa [oH, ha, hb, hab] using hy a b ha hb hab
variable [T3Space M] [Qr M]
theorem sEj
    (D : aO g) (x : M)
    (hsec : ∀ u v, g.inner x u u = 1 → g.inner x v v = 1 →
      g.inner x u v = 0 → 0 < D.oH x u v) :
    ∃ κ > 0, ∃ ρ > 0, ∀ y, (g.edist y x).toReal ≤ ρ → ∀ u v,
      κ * (g.inner y u u * g.inner y v v - (g.inner y u v) ^ 2) ≤
        D.jW y u v u v := by
  let : Bundle.RiemannianBundle (Qe (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin n))
      (Qe (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : MetricSpace M := EMetricSpace.toMetricSpace g.edist_ne_top
  obtain ⟨κ, hκ, iJ⟩ := D.nQU x hsec
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  refine ⟨κ, hκ, r / 2, half_pos hr, ?_⟩
  intro y hy u v
  exact hball (show y ∈ Metric.ball x r from hy.trans_lt (half_lt_self hr)) u v
end PoincareMT.aO
end
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.RiemannianMetric.bpZ
variable {M : Type*} [Qb M] [T3Space M] [Qr M]
  [Qg (Qa ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {p : M}
theorem sDc
    (H : bpZ g p) (hc : mC g) {A : Set M}
    (hA : IsOpen A) (hcompact : Qf (closure A)) (hp : p ∉ A)
    {D : ℝ} (hdiam : ∀ y ∈ frontier A, ∀ z ∈ frontier A,
      (g.edist y z).toReal ≤ D) {x : M} (hx : x ∈ A) :
    ∃ y ∈ frontier A, (g.edist x y).toReal ≤ D := by
  obtain ⟨z, hz, hmax⟩ := H.sDd hcompact
    (fun h => hp (interior_subset h)) (subset_closure hx)
  obtain ⟨ε, hε, γ, ow, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc p x
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ (ow.contMDiffOn.continuousOn.mono hI)
  have mD : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier A := by
    by_contra h
    push Not at h
    have hdisj : Disjoint (γ '' Icc (0 : ℝ) 1) (frontier A) := by
      apply disjoint_left.mpr
      rintro y ⟨t, ht, rfl⟩ hy
      exact h t ht hy
    have hsub := Poincare.Topology.beV
      hconn hdisj ⟨x, ⟨1, by simp, hγ1⟩, hA.interior_eq.symm ▸ hx⟩
    exact hp (interior_subset (hsub ⟨0, by simp, hγ0⟩))
  obtain ⟨t, ht, hty⟩ := mD
  have sDe : (g.edist p (γ t)).toReal = t * (g.edist p x).toReal := by
    have h := hmin 0 (by simp) t ht
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1]
  have sDf : (g.edist x (γ t)).toReal = (1 - t) * (g.edist p x).toReal := by
    have h := hmin 1 (by simp) t ht
    rw [hγ1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
    rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
  refine ⟨γ t, hty, ?_⟩
  have adp := g.toReal_edist_triangle p (γ t) z
  have hbound := hdiam (γ t) hty z hz
  rw [sDe] at adp
  rw [sDf]
  nlinarith
end PoincareMT.RiemannianMetric.bpZ
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M]
namespace bpZ
variable {g : RiemannianMetric 3 M} {p : M}
private instance : Qp aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
private theorem glO : (g.edist p p).toReal = 0 := by
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have he : g.edist p p = 0 := Manifold.riemannianEDist_self
  rw [he, ENNReal.toReal_zero]
theorem nQx (H : bpZ g p)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    {x | (g.edist p x).toReal ∈ S} =
      Set.range (fun z : aZ × S =>
        (H.toHomeomorph (z.1, ⟨z.2, hS z.2.property⟩) : M)) := by
  ext x
  constructor
  · intro hx
    have hxp : x ≠ p := by
      intro heq
      subst x
      have hpos := hS hx
      simp only [mem_Ioi, glO, lt_self_iff_false] at hpos
    let z := H.toHomeomorph.symm ⟨x, hxp⟩
    have hz : (H.toHomeomorph z : M) = x :=
      congrArg Subtype.val (H.toHomeomorph.apply_symm_apply ⟨x, hxp⟩)
    have hrz : (z.2 : ℝ) = (g.edist p x).toReal := by
      rw [← H.djX z, hz]
    refine ⟨(z.1, ⟨z.2, hrz ▸ hx⟩), ?_⟩
    exact hz
  · rintro ⟨z, rfl⟩
    change (g.edist p (H.toHomeomorph (z.1, ⟨z.2, hS z.2.property⟩) : M)).toReal ∈ S
    rw [H.djX]
    exact z.2.property
private theorem nQy (H : bpZ g p)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) :
    Qm (fun z : aZ × S =>
      (H.toHomeomorph (z.1, ⟨z.2, hS z.2.property⟩) : M)) := by
  exact continuous_subtype_val.comp (H.toHomeomorph.continuous.comp
    (continuous_fst.prodMk (continuous_snd.subtype_val.subtype_mk _)))
theorem nQz (H : bpZ g p)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) (hconn : IsConnected S) :
    IsConnected {x | (g.edist p x).toReal ∈ S} := by
  let : Qp S := isConnected_iff_connectedSpace.mp hconn
  rw [H.nQx hS]
  exact isConnected_range (H.nQy hS)
theorem sDg (H : bpZ g p)
    {S : Set ℝ} (hS : S ⊆ Ioi 0) (hcomp : Qf S) :
    Qf {x | (g.edist p x).toReal ∈ S} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
  rw [H.nQx hS]
  exact isCompact_range (H.nQy hS)
theorem sDh (H : bpZ g p)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IsConnected (jgb g p a b) := by
  exact H.nQz
    (S := Icc a b) (fun _ hx => ha.trans_le hx.1) (isConnected_Icc hab)
theorem sDi (H : bpZ g p)
    {a b : ℝ} (ha : 0 < a) : Qf (jgb g p a b) := by
  exact H.sDg
    (S := Icc a b) (fun _ hx => ha.trans_le hx.1) isCompact_Icc
theorem sDj (H : bpZ g p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected {x | a < (g.edist p x).toReal ∧ (g.edist p x).toReal < b} := by
  exact H.nQz
    (S := Ioo a b) (fun _ hx => ha.trans_lt hx.1) (isConnected_Ioo hab)
theorem sDk
    [T3Space M] [Qr M]
    (H : bpZ g p) {r : ℝ} (hr : 0 < r) :
    p ∈ closure {x | 0 < (g.edist p x).toReal ∧ (g.edist p x).toReal < r} := by
  let : Bundle.RiemannianBundle (Qe (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qu (Qa ℝ (Fin 3))
      (Qe (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  apply mem_closure_iff.mpr
  intro U hU hpU
  obtain ⟨δ, hδ, hδU⟩ :=
    setOfPred_riemannianEDist_lt_subset_nhds (𝓡 3) (hU.mem_nhds hpU)
  have sDl : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let s : ℝ := min r (δ : ℝ) / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hsr : s < r := by dsimp [s]; linarith [min_le_left r (δ : ℝ)]
  have hsδ : s < (δ : ℝ) := by dsimp [s]; linarith [min_le_right r (δ : ℝ)]
  obtain ⟨q⟩ := (inferInstance : Nonempty aZ)
  let y : M := H.toHomeomorph (q, ⟨s, hs⟩)
  have hdy : (g.edist p y).toReal = s := H.djX (q, ⟨s, hs⟩)
  refine ⟨y, ?_, ?_⟩
  · apply hδU
    change g.edist p y < (δ : ℝ≥0∞)
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top p y), hdy,
      ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff sDl).mpr hsδ
  · change 0 < (g.edist p y).toReal ∧ (g.edist p y).toReal < r
    rw [hdy]
    exact ⟨hs, hsr⟩
theorem sDm
    [T3Space M] [Qr M]
    (H : bpZ g p) {r : ℝ} (hr : 0 < r) :
    IsConnected {x | (g.edist p x).toReal < r} := by
  apply (H.sDj le_rfl hr).subset_closure
    (fun _ hx => hx.2)
  intro x hx
  by_cases hxp : x = p
  · subst x
    exact H.sDk hr
  · apply subset_closure
    refine ⟨?_, hx⟩
    let z := H.toHomeomorph.symm ⟨x, hxp⟩
    have hz : (H.toHomeomorph z : M) = x :=
      congrArg Subtype.val (H.toHomeomorph.apply_symm_apply ⟨x, hxp⟩)
    rw [← hz, H.djX]
    exact z.2.property
end bpZ
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem nXp
    {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qp M]
    [Qn M] [Qv M]
    [Qg (Qa ℝ (Fin (m + 1))) M]
    [Qi (𝓡 (m + 1)) ∞ M]
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : D.bKS) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    (φ : M → ℝ) (hφ : Qx (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, g.aiH γ x * D.laplacian φ x ∂g.e6 :=
  g.sVe D hγ
    (D.nQq hm hcomplete m5) φ hφ hc hφ0
theorem sVf
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qp M]
    [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g)
    (m5 : ∀ x : M, ∀ v : Qe (𝓡 n) x, 0 ≤ D.e4 x v v)
    (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    (∀ x : M, Tendsto (fun t => g.aQY γ t x) atTop
      (𝓝 (g.aiH γ x))) ∧
    (∀ x : M, Tendsto (fun t => g.aQY (fun s => γ (-s)) t x) atTop
      (𝓝 (g.aiH (fun s => γ (-s)) x))) ∧
    Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧
    Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH (fun s => γ (-s))) ∧
    (∀ x : M, g.aiH (fun s => γ (-s)) x = -g.aiH γ x) ∧
    (∀ s : ℝ, g.aiH γ (γ s) = s) ∧
    (∀ x : M, D.laplacian (g.aiH γ) x = 0) ∧
    (∀ x : M, g.inner x (D.gradient (g.aiH γ) x)
      (D.gradient (g.aiH γ) x) = 1) ∧
    (∀ x : M, ∀ v w : Qe (𝓡 n) x,
      D.k8 (g.aiH γ) x v w = 0) := by
  cases n with
  | zero => exact (g.sU3 γ hγ).elim
  | succ m =>
    cases m with
    | zero =>
      obtain ⟨hs, hr, hn, hh, hu, aze⟩ := g.sU8 D hcomplete hγ
      have heq : g.aiH (fun t => γ (-t)) = fun x => -g.aiH γ x := funext hr
      refine ⟨g.ckk hγ,
        g.ckk (g.eoa hγ), hs, ?_,
        hr, hn, hh, hu, aze⟩
      rw [heq]
      exact hs.neg
    | succ k =>
      let : Qn M := borel M
      let : Qv M := ⟨rfl⟩
      obtain ⟨hl, hlr, hs, hsr, hr, hn, hh, hu, _, aze⟩ :=
        g.sVg D (by omega) hcomplete m5 hγ
          (g.nXp D (by omega) hcomplete m5 hγ)
          (g.nXp D (by omega) hcomplete m5
            (g.eoa hγ))
      exact ⟨hl, hlr, hs, hsr, hr, hn, hh, hu, aze⟩
theorem gnN
    {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qp M]
    [Qg (Qa ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (m5 : D.bKS)
    {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧
    (∀ x, g.inner x (D.gradient (g.aiH γ) x) (D.gradient (g.aiH γ) x) = 1) ∧
    (∀ x v, D.connection (D.gradient (g.aiH γ)) x v = 0) ∧
    (∀ x v w, D.k8 (g.aiH γ) x v w = 0) ∧
    g.aiH γ (γ 0) = 0 := by
  obtain ⟨_, _, hs, _, _, hn, hh, hu, aze⟩ :=
    g.sVf D hcomplete m5 γ hγ
  exact ⟨hs, hu, g.nXq D hcomplete m5 hγ hs hh,
    aze, hn 0⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.ajc
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
  {F : Qc (Qa ℝ (Fin 2)) S}
  {lo : ℝ → ℝ} {a b ua wa ub wb ra rb : ℝ}
  (B : ajc F lo a b ua wa ub wb ra rb)
  (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
  (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
private theorem fFR (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 0) (B.aa5 (i, false) 1) t) =
      B.coordinates (m8.symm
        (B.cut i.castSucc + t * (B.cut i.succ - B.cut i.castSucc), 0)) := by
  have h := (B.pair i).n2Z
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe
      B.ajT) t
  rw [fbl, (B.pair i).fFS] at h
  exact h
private theorem te9 (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, true)
      (AffineMap.lineMap (B.aa5 (i, true) 0) (B.aa5 (i, true) 1) t) =
      B.coordinates (m8.symm
        (B.cut i.castSucc, t * B.interface.height i.castSucc)) := by
  have h := (B.pair i).kRd
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe
      B.ajT) t
  rw [fbl, (B.pair i).left_edge] at h
  change B.adI (i, true)
      (AffineMap.lineMap (B.aa5 (i, true) 0) (B.aa5 (i, true) 1) t) =
    B.coordinates (m8.symm
      (B.cut i.castSucc, 0 + t * (B.aur i (B.cut i.castSucc) - 0))) at h
  simpa only [sub_zero, zero_add, (B.a1s i).1] using h
private theorem tfb (i : Fin B.interface.count) (t : ℝ) :
    B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 2) t) =
      B.coordinates (m8.symm
        (B.cut i.succ, t * B.interface.height i.succ)) := by
  have h := (B.pair i).kRe
    (B.interface.aKJ B.acq B.ajT i).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT i).cPe
      B.ajT) t
  rw [hn9, (B.pair i).right_edge] at h
  change B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 2) t) =
    B.coordinates (m8.symm
      (B.cut i.succ, 0 + t * (B.aur i (B.cut i.succ) - 0))) at h
  simpa only [sub_zero, zero_add, (B.a1s i).2] using h
private theorem tfc (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    m8.symm (t, 0) ∈ B.coordinates.source := by
  apply (B.pair i).a2C
  change (m8 (m8.symm (t, 0))).1 ∈
      Icc (B.cut i.castSucc) (B.cut i.succ) ∧
    0 ≤ (m8 (m8.symm (t, 0))).2 ∧
    (m8 (m8.symm (t, 0))).2 ≤ B.aur i
      (m8 (m8.symm (t, 0))).1
  simpa only [m8.apply_symm_apply] using
    And.intro ht (And.intro (le_refl (0 : ℝ)) ((B.pair i).gap t ht).le)
include hF in
private theorem n6N (i : Fin B.interface.count) {t : ℝ}
    (ht : t ∈ Icc (B.cut i.castSucc) (B.cut i.succ)) :
    Qy 𝓘(ℝ, ℝ) (𝓡 2)
      (fun s : ℝ => B.coordinates (m8.symm (s, 0))) t := by
  have hC := fGl F hF B.cuts B.acq B.ajT
  have w8 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞
      (fun s : ℝ => m8.symm (s, 0)) t :=
    (m8.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt
  exact ((hC.contMDiffAt (B.coordinates.open_source.mem_nhds (B.tfc i ht))).comp t
    w8).mdifferentiableAt (by simp)
include hF in
private theorem tfd (i : Fin B.interface.count) :
    anp (B.adI (i, false)) (B.aa5 (i, false)) 0 1 =
      (B.cut i.succ - B.cut i.castSucc) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (fun s : ℝ => B.coordinates (m8.symm (s, 0))) (B.cut i.castSucc) 1 := by
  let φ := fun t : ℝ => B.cut i.castSucc + t * (B.cut i.succ - B.cut i.castSucc)
  have hφ : Ja φ (B.cut i.succ - B.cut i.castSucc) 0 := by
    simpa only [φ, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const
      (B.cut i.succ - B.cut i.castSucc)).const_add (B.cut i.castSucc)
  have hγ := B.n6N hF i (left_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le)
  have hγ' : Qy 𝓘(ℝ, ℝ) (𝓡 2)
      (fun s : ℝ => B.coordinates (m8.symm (s, 0))) (φ 0) := by
    simpa only [φ, zero_mul, add_zero] using hγ
  unfold anp
  rw [funext (B.fFR i)]
  have h := aO.dym hγ' hφ
  dsimp only [TangentSpace] at h ⊢
  rw [show φ 0 = B.cut i.castSucc by simp [φ]] at h
  exact h
include hF in
private theorem tfe (i : Fin B.interface.count) :
    anp (B.adI (i, false)) (B.aa5 (i, false)) 1 0 =
      (B.cut i.castSucc - B.cut i.succ) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (fun s : ℝ => B.coordinates (m8.symm (s, 0))) (B.cut i.succ) 1 := by
  let φ := fun t : ℝ => B.cut i.succ + t * (B.cut i.castSucc - B.cut i.succ)
  have hφ : Ja φ (B.cut i.castSucc - B.cut i.succ) 0 := by
    simpa only [φ, id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const
      (B.cut i.castSucc - B.cut i.succ)).const_add (B.cut i.succ)
  have hγ := B.n6N hF i (right_mem_Icc.mpr (B.aof Fin.castSucc_lt_succ).le)
  have hγ' : Qy 𝓘(ℝ, ℝ) (𝓡 2)
      (fun s : ℝ => B.coordinates (m8.symm (s, 0))) (φ 0) := by
    simpa only [φ, zero_mul, add_zero] using hγ
  have hmap (t : ℝ) : B.adI (i, false)
      (AffineMap.lineMap (B.aa5 (i, false) 1) (B.aa5 (i, false) 0) t) =
      B.coordinates (m8.symm (φ t, 0)) := by
    rw [← AffineMap.lineMap_apply_one_sub, B.fFR]
    congr 3
    dsimp only [φ]
    ring
  unfold anp
  rw [funext hmap]
  have h := aO.dym hγ' hφ
  dsimp only [TangentSpace] at h ⊢
  rw [show φ 0 = B.cut i.succ by simp [φ]] at h
  exact h
theorem tff
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    anp (B.adI (i, false)) (B.aa5 (i, false)) 1 2 =
      anp (B.adI (j, true)) (B.aa5 (j, true)) 0 1 := by
  unfold anp
  rw [funext (B.tfb i), funext (B.te9 j), hij]
  rfl
include hF hFi in
theorem teG (g : RiemannianMetric 2 S)
    (i j : Fin B.interface.count) (hij : i.succ = j.castSucc) :
    au8 g (B.adI (i, false)) (B.aa5 (i, false)) 1 +
      au8 g (B.adI (j, false)) (B.aa5 (j, false)) 0 +
      au8 g (B.adI (j, true)) (B.aa5 (j, true)) 0 =
      Real.pi := by
  have hsplit := (B.pair j).n6r
    (B.interface.aKJ B.acq B.ajT j).parameter.open_target
    contDiffOn_const
    ((B.interface.aKJ B.acq B.ajT j).cPe B.ajT)
    (fGl F hF B.cuts B.acq B.ajT)
    (gpM F hFi B.cuts B.acq B.ajT)
    (fun _ ht => (B.interface.aKJ B.acq B.ajT j).dk4 ht) g
  change au8 g (B.adI (j, false)) (B.aa5 (j, false)) 0 +
      au8 g (B.adI (j, true)) (B.aa5 (j, true)) 0 =
    g.agT (B.adI (j, false) (B.aa5 (j, false) 0))
      (anp (B.adI (j, false)) (B.aa5 (j, false)) 0 1)
      (anp (B.adI (j, true)) (B.aa5 (j, true)) 0 1) at hsplit
  have hp (k : Fin B.interface.count) :
      B.adI (k, false) (B.aa5 (k, false) 0) =
        B.coordinates (m8.symm (B.cut k.castSucc, 0)) := by
    simpa only [AffineMap.lineMap_apply_zero, zero_mul, add_zero] using B.fFR k 0
  have hq : B.adI (i, false) (B.aa5 (i, false) 1) =
      B.coordinates (m8.symm (B.cut i.succ, 0)) := by
    simpa only [AffineMap.lineMap_apply_one, one_mul, add_sub_cancel] using B.fFR i 1
  have tfg : 0 < B.cut i.succ - B.cut i.castSucc := sub_pos.mpr (B.aof Fin.castSucc_lt_succ)
  have tfh : 0 < B.cut j.succ - B.cut j.castSucc := sub_pos.mpr (B.aof Fin.castSucc_lt_succ)
  rw [add_assoc, hsplit]
  change g.agT _
      (anp (B.adI (i, false)) (B.aa5 (i, false)) 1 0)
      (anp (B.adI (i, false)) (B.aa5 (i, false)) 1 2) + _ = _
  rw [B.tfe hF, B.tfd hF, B.tff i j hij,
    hq, hij]
  rw [hp j]
  rw [show B.cut i.castSucc - B.cut j.castSucc = -(B.cut i.succ - B.cut i.castSucc) by rw [hij]; ring]
  rw [neg_smul, ← smul_neg, g.b9u _ _ _ tfg,
    g.b9u _ _ _ tfh, g.cPh]
  ring
end PoincareMT.Topology.Surface.ajc
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
omit [Qi (𝓡 2) ∞ S] in
theorem jk7
    {γ η : ℝ → S} {φ : ℝ → ℝ}
    (hγ : Qy 𝓘(ℝ, ℝ) (𝓡 2) γ 0)
    (hη : Qy 𝓘(ℝ, ℝ) (𝓡 2) η 0)
    (hφ : Qq ℝ φ 0) (hzero : φ 0 = 0)
    (heq : EqOn η (γ ∘ φ) (Icc (0 : ℝ) 1)) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) η 0 1 =
      deriv φ 0 • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ 0 1 := by
  have hγ' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ (φ 0) := by simpa only [hzero] using hγ
  have hu := (uniqueDiffOn_Icc zero_lt_one 0 (by simp)).uniqueMDiffWithinAt
  have he := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)
    heq (by simp : (0 : ℝ) ∈ Icc 0 1)
  rw [mfderivWithin_eq_mfderiv hu hη,
    mfderivWithin_eq_mfderiv hu (hγ'.comp 0 hφ.mdifferentiableAt)] at he
  have hv := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) => L 1) he
  have hc := aO.dym hγ' hφ.hasDerivAt
  dsimp only [TangentSpace] at hc ⊢
  rw [hzero] at hc
  exact hv.trans hc
omit [Qi (𝓡 2) ∞ S] in
theorem s70
    (F G : Qc (Qa ℝ (Fin 2)) S)
    (b c : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hG : Qj (𝓡 2) (𝓡 2) ∞ G G.source)
    (hGi : Qj (𝓡 2) (𝓡 2) ∞ G.symm G.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (hc : convexHull ℝ (range c) ⊆ G.source)
    {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
    (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 =
      (fun t : ℝ => G (AffineMap.lineMap (c k) (c l) t)) '' Icc (0 : ℝ) 1)
    (hpoint : F (b i) = G (c k)) :
    ∃ a : ℝ, 0 < a ∧
      anp G c k l = a • anp F b i j := by
  let γ := fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)
  let η := fun t : ℝ => G (AffineMap.lineMap (c k) (c l) t)
  let e := awf F b
  let p := aAu i
  let v := aAu j - aAu i
  have hmap (t : ℝ) : e.symm (p + t • v) = γ t := by
    have h := fbq F b i j t
    simpa only [e, p, v, γ, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm] using h
  have hv : v ≠ 0 := by
    intro hz
    have aeu := sub_eq_zero.mp hz
    have h := congrArg (bEV b) aeu
    rw [cGJ, cGJ] at h
    exact hij (b.ind.injective h).symm
  have htarget (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p + t • v ∈ e.target := by
    change p + t • v ∈ ((bEV b).toHomeomorph.toOpenPartialHomeomorph.trans F).source
    refine ⟨mem_univ _, hb ?_⟩
    change bEV b (p + t • v) ∈ convexHull ℝ (range b)
    have heq : p + t • v = AffineMap.lineMap (aAu i) (aAu j) t := by
      simp [p, v, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
    rw [heq, hoC]
    exact (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self i)) (subset_convexHull ℝ _ (mem_range_self j)) ht
  have hη (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ η t :=
    (dkR G c hG hGi hc k l ht).1
  obtain ⟨φ, hφ, hmaps, heq, huniq⟩ := aO.jk6
    e (ce0 F b hFi) p v hv htarget hη
    (show MapsTo η (Icc (0 : ℝ) 1) ((fun t : ℝ => e.symm (p + t • v)) '' Icc (0 : ℝ) 1) from by
      simpa only [hmap] using (show MapsTo η (Icc (0 : ℝ) 1) (γ '' Icc (0 : ℝ) 1) from
        fun t ht => himage.symm ▸ mem_image_of_mem η ht))
  have heq' : EqOn η (γ ∘ φ) (Icc (0 : ℝ) 1) := by
    intro t ht
    simpa only [Function.comp_apply, hmap] using heq t ht
  have hzero : φ 0 = 0 := by
    apply huniq 0 (by simp) 0 (by simp)
    rw [hmap]
    simpa only [η, γ, AffineMap.lineMap_apply_zero] using hpoint.symm
  have fFP : InjOn η (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply AffineMap.lineMap_injective ℝ (c.ind.injective.ne hkl)
    apply G.injOn
      (hc ((convex_convexHull ℝ (range c)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self k)) (subset_convexHull ℝ _ (mem_range_self l)) hs))
      (hc ((convex_convexHull ℝ (range c)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self k)) (subset_convexHull ℝ _ (mem_range_self l)) ht)) he
  have eJN : InjOn φ (Icc (0 : ℝ) 1) := by
    intro s hs t ht he
    apply fFP hs ht
    rw [heq' hs, heq' ht, Function.comp_apply, Function.comp_apply, he]
  have hcont : Qt φ (Icc (0 : ℝ) 1) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn φ (Icc (0 : ℝ) 1) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' zero_le_one eJN with hm | hm
    · exact hm
    · have hn := hm (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1) zero_lt_one
      have hp := (hmaps (by simp : (1 : ℝ) ∈ Icc 0 1)).1
      rw [hzero] at hn
      exact (not_lt_of_ge hp hn).elim
  have hdiff : DifferentiableAt ℝ φ 0 := (hφ 0 (by simp)).differentiableAt (by simp)
  have hnonneg : 0 ≤ deriv φ 0 := by
    have h := hmono.monotoneOn.derivWithin_nonneg (x := 0)
    rwa [hdiff.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (by simp))] at h
  have aev : anp G c k l =
      deriv φ 0 • anp F b i j :=
    jk7
      ((dkR F b hF hFi hb i j (by simp : (0 : ℝ) ∈ Icc 0 1)).1.mdifferentiableAt (by simp))
      ((hη 0 (by simp)).mdifferentiableAt (by simp)) hdiff hzero heq'
  have hne : deriv φ 0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at aev
    exact cPg G c hG hGi hc hkl aev
  exact ⟨deriv φ 0, lt_of_le_of_ne hnonneg hne.symm, aev⟩
section Metric
variable (g : RiemannianMetric 2 S)
  (F G : Qc (Qa ℝ (Fin 2)) S)
  (b c : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
  (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
  (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
  (hG : Qj (𝓡 2) (𝓡 2) ∞ G G.source)
  (hGi : Qj (𝓡 2) (𝓡 2) ∞ G.symm G.target)
  (hb : convexHull ℝ (range b) ⊆ F.source)
  (hc : convexHull ℝ (range c) ⊆ G.source)
  {i j k l : Fin 3} (hij : i ≠ j) (hkl : k ≠ l)
  (himage : (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) '' Icc (0 : ℝ) 1 =
    (fun t : ℝ => G (AffineMap.lineMap (c k) (c l) t)) '' Icc (0 : ℝ) 1)
  (hpoint : F (b i) = G (c k))
include hF hFi hG hGi hb hc hij hkl himage hpoint
end Metric
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Manifold ContDiff Bundle Matrix
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem tei
    (b c : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hrange : range b = range c) : ∃ e : Fin 3 ≃ Fin 3, b.reindex e = c := by
  have hmatch (i : Fin 3) : ∃ j, b j = c i := by
    have h : c i ∈ range b := by rw [hrange]; exact mem_range_self i
    exact h
  choose p hp using hmatch
  have hinj : Function.Injective p := by
    intro i j hij
    apply c.ind.injective
    exact (hp i).symm.trans ((congrArg b hij).trans (hp j))
  have hsurj : Function.Surjective p := by
    intro j
    have h : b j ∈ range c := by rw [← hrange]; exact mem_range_self j
    obtain ⟨i, hi⟩ := h
    exact ⟨i, b.ind.injective ((hp i).trans hi)⟩
  let e := Equiv.ofBijective p ⟨hinj, hsurj⟩
  refine ⟨e.symm, ?_⟩
  apply AffineBasis.ext
  funext i
  exact hp i
private theorem n6i
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    range b = {b 0, b 1, b 2} := by
  rw [show (b : Fin 3 → EuclideanSpace ℝ (Fin 2)) = ![b 0, b 1, b 2] by
    funext i; fin_cases i <;> rfl]
  ext x
  simp only [Matrix.range_cons, Matrix.range_empty, mem_union, mem_singleton_iff,
    mem_empty_iff_false, mem_insert_iff, Matrix.cons_val]
  tauto
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
theorem d4v (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b c : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hrange : range b = range c) (x : S) :
    (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) =
      ∑ k : Fin 3, if F (c k) = x then au8 g F c k else 0 := by
  obtain ⟨e, rfl⟩ := tei b c hrange
  exact (kRg g F b e x).symm
def hu7 (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (i : Bool) : (M.ce6 f v hv h0 h1).Triangle :=
  ⟨{M.aq4 f v h0 h1 (if i then 1 else 0), M.aq4 f v h0 h1 2,
      M.aq4 f v h0 h1 3}, tdx M f v hv h0 h1 i⟩
theorem tej (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) (i : Bool) :
    range (acE (M.ce6 f v hv h0 h1)
      (hu7 M f v hv h0 h1 i)) =
      range (ckP (a9Z (M.position ∘ v) hv) f h0 h1 i) := by
  rw [aJD, n6i]
  simp only [hu7, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, tdw]
  rfl
def jmg (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 3) :
    (M.b9y f v hv h0 h1 h2).Triangle :=
  ⟨{M.bSg f v h0 h1 h2 (crI i 0),
      M.bSg f v h0 h1 h2 (crI i 1),
      M.bSg f v h0 h1 h2 (crI i 2)},
    tdf M f v hv h0 h1 h2 i⟩
theorem tek (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (i : Fin 3) :
    range (acE (M.b9y f v hv h0 h1 h2)
      (jmg M f v hv h0 h1 h2 i)) =
      range (eJZ (a9Z (M.position ∘ v) hv) f h0 h1 h2 i) := by
  rw [aJD, n6i]
  simp only [jmg, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton, tde]
  rfl
theorem tel (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Function.Bijective (hu7 M f v hv h0 h1) := by
  constructor
  · intro i j hij
    have hinj : Function.Injective (fun i : Bool =>
        ({if i then 1 else 0, 2, 3} : Finset (Fin 4))) := by decide
    apply hinj
    apply Finset.map_injective (M.eJ4 f v hv h0 h1)
    have hval := congrArg Subtype.val hij
    simpa only [hu7, Finset.map_insert, Finset.map_singleton,
      vE.eJ4, Function.Embedding.coeFn_mk] using hval
  · rintro ⟨t, ht'⟩
    have ht := ht'
    rw [M.fGj] at ht
    simp only [vE.fbH, Finset.mem_insert,
      Finset.mem_singleton] at ht
    rcases ht with ht | ht
    · exact ⟨false, Subtype.ext ht.symm⟩
    · exact ⟨true, Subtype.ext ht.symm⟩
def n6j (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) :
    Bool ≃ (M.ce6 f v hv h0 h1).Triangle :=
  Equiv.ofBijective (hu7 M f v hv h0 h1)
    (tel M f v hv h0 h1)
theorem tem (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    Function.Bijective (jmg M f v hv h0 h1 h2) := by
  constructor
  · intro i j hij
    exact tdh M f v hv h0 h1 h2
      (congrArg Subtype.val hij)
  · rintro ⟨t, ht'⟩
    have ht := ht'
    rw [tdg] at ht
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    exact ⟨i, Subtype.ext hi⟩
def n6k (M : vE)
    (f : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ) (v : Fin 3 → M.Vertex)
    (hv : Qs ℝ (M.position ∘ v))
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) :
    Fin 3 ≃ (M.b9y f v hv h0 h1 h2).Triangle :=
  Equiv.ofBijective (jmg M f v hv h0 h1 h2)
    (tem M f v hv h0 h1 h2)
theorem n56 (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (M : vE) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (v : Fin 3 → M.Vertex) (hv : AffineIndependent ℝ (M.position ∘ v))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range (M.position ∘ v)) ⊆ F.source)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0) (x : S) :
    let N := M.ce6 f v hv h0 h1
    let b := a9Z (M.position ∘ v) hv
    (∑ t : N.Triangle, ∑ k : Fin 3, if F (acE N t k) = x then
      au8 g F (acE N t) k else 0) =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        if F (auZ f (M.position (v 0)) (M.position (v 1))) = x then Real.pi else 0 := by
  dsimp only
  let N := M.ce6 f v hv h0 h1
  let b := a9Z (M.position ∘ v) hv
  let A (c : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ∑ k : Fin 3, if F (c k) = x then au8 g F c k else 0
  change (∑ t : N.Triangle, A (acE N t)) = _
  rw [← (n6j M f v hv h0 h1).sum_comp
    (fun t => A (acE N t))]
  have h (i : Bool) : A (acE N
      (n6j M f v hv h0 h1 i)) =
        A (ckP b f h0 h1 i) :=
    d4v g F _ _
      (tej M f v hv h0 h1 i) x
  simp_rw [h]
  exact kRD g F b f hF hFi hb h0 h1 x
theorem n55 (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (M : vE) (f : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (v : Fin 3 → M.Vertex) (hv : AffineIndependent ℝ (M.position ∘ v))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range (M.position ∘ v)) ⊆ F.source)
    (h0 : 0 < f (M.position (v 0))) (h1 : f (M.position (v 1)) < 0)
    (h2 : f (M.position (v 2)) < 0) (x : S) :
    let N := M.b9y f v hv h0 h1 h2
    let b := a9Z (M.position ∘ v) hv
    (∑ t : N.Triangle, ∑ k : Fin 3, if F (acE N t k) = x then
      au8 g F (acE N t) k else 0) =
      (∑ k : Fin 3, if F (b k) = x then au8 g F b k else 0) +
        (if F (auZ f (M.position (v 0)) (M.position (v 1))) = x then Real.pi else 0) +
        (if F (auZ f (M.position (v 0)) (M.position (v 2))) = x then Real.pi else 0) := by
  dsimp only
  let N := M.b9y f v hv h0 h1 h2
  let b := a9Z (M.position ∘ v) hv
  let A (c : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ∑ k : Fin 3, if F (c k) = x then au8 g F c k else 0
  change (∑ t : N.Triangle, A (acE N t)) = _
  rw [← (n6k M f v hv h0 h1 h2).sum_comp
    (fun t => A (acE N t))]
  have h (i : Fin 3) : A (acE N
      (n6k M f v hv h0 h1 h2 i)) =
        A (eJZ b f h0 h1 h2 i) :=
    d4v g F _ _
      (tek M f v hv h0 h1 h2 i) x
  simp_rw [h]
  exact tdi g F b f hF hFi hb h0 h1 h2 x
end PoincareMT.Topology.Surface
end
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
omit [Qi (𝓡 2) ∞ S] in
theorem s9M
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source) (i j : Fin 3)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let x := F (AffineMap.lineMap (b (r.symm i)) (b (r.symm j)) t)
    bsG F (b.reindex r) i j x =
      bsG F b (r.symm i) (r.symm j) x := by
  have hbr : convexHull ℝ (range (b.reindex r)) ⊆ F.source := by
    simpa only [AffineBasis.coe_reindex, EquivLike.range_comp] using hb
  exact (dkR F (b.reindex r) hF hFi hbr i j ht).2.symm.trans
    (dkR F b hF hFi hb (r.symm i) (r.symm j) ht).2
theorem s9N
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r)))
    {i j : Fin 3} (hij : i ≠ j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let x := F (AffineMap.lineMap (b (r.symm i)) (b (r.symm j)) t)
    D.aLc R.first R.second
        (bCd g F (b.reindex r) i j)
        (bsG F (b.reindex r) i j) x =
      c8j r * D.aLc Q.first Q.second
        (bCd g F b (r.symm i) (r.symm j))
        (bsG F b (r.symm i) (r.symm j)) x := by
  let γ := fun s : ℝ => F (AffineMap.lineMap (b (r.symm i)) (b (r.symm j)) s)
  have hbr : convexHull ℝ (range (b.reindex r)) ⊆ F.source := by
    simpa only [AffineBasis.coe_reindex, EquivLike.range_comp] using hb
  have hz : AffineMap.lineMap (b (r.symm i)) (b (r.symm j)) t ∈
      convexHull ℝ (range b) :=
    (convex_convexHull ℝ (range b)).lineMap_mem
      (subset_convexHull ℝ _ (mem_range_self _))
      (subset_convexHull ℝ _ (mem_range_self _)) (Ioo_subset_Icc_self ht)
  have hx : γ t ∈ F.target := F.map_source (hb hz)
  have hγ := dkR F b hF hFi hb (r.symm i) (r.symm j)
    (Ioo_subset_Icc_self ht)
  have hγ' := dkR F (b.reindex r) hF hFi hbr i j
    (Ioo_subset_Icc_self ht)
  have hlocal : ∀ᶠ s in 𝓝 t,
      bCd g F (b.reindex r) i j (γ s) =
        bCd g F b (r.symm i) (r.symm j) (γ s) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have aaL := s9M F b r hF hFi hb i j
      (Ioo_subset_Icc_self hs)
    change bsG F (b.reindex r) i j (γ s) =
      bsG F b (r.symm i) (r.symm j) (γ s) at aaL
    simp only [bCd, aaL]
  have aqn := D.jk1
    (hγ.1.mdifferentiableAt (by simp)) Q.first Q.second
    (((fFM g F (b.reindex r) hF hFi hij).contMDiffAt
      (F.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
    (((fFM g F b hF hFi (r.symm.injective.ne hij)).contMDiffAt
      (F.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
    hlocal hγ'.2.symm hγ.2.symm
  have hframe := s9m D F b r hF hFi hb Q R
    (bCd g F (b.reindex r) i j)
    (bsG F (b.reindex r) i j) hz
  exact hframe.trans (congrArg (c8j r * ·) aqn)
theorem s7i
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2))) (r : Equiv.Perm (Fin 3))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (Q : RiemannianMetric.a5j g (awf F b))
    (R : RiemannianMetric.a5j g (awf F (b.reindex r)))
    {i j : Fin 3} (hij : i ≠ j) :
    (∫ t in (0 : ℝ)..1, D.aLc R.first R.second
      (bCd g F (b.reindex r) i j)
      (bsG F (b.reindex r) i j)
      (F (AffineMap.lineMap ((b.reindex r) i) ((b.reindex r) j) t))) =
    c8j r *
      ∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second
        (bCd g F b (r.symm i) (r.symm j))
        (bsG F b (r.symm i) (r.symm j))
        (F (AffineMap.lineMap (b (r.symm i)) (b (r.symm j)) t)) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact s9N D F b r hF hFi hb Q R hij ht
end PoincareMT.Topology.Surface
end
section
open Set VectorField
open scoped Manifold ContDiff Bundle Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qg (Qa ℝ (Fin 2)) S] [Qi (𝓡 2) ∞ S]
omit [Qi (𝓡 2) ∞ S] in
theorem n3r
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2))) (i j : Fin 3) :
    bsG F b j i = -bsG F b i j := by
  funext x
  have hv : aAu i - aAu j =
      -(aAu j - aAu i) := (neg_sub _ _).symm
  simp only [bsG, mpullback, Pi.neg_apply]
  rw [hv, map_neg]
theorem s8N (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2))) (i j : Fin 3) :
    bCd g F b j i = -bCd g F b i j := by
  funext x
  simp only [bCd, n3r F b i j,
    Pi.neg_apply, map_neg, neg_apply, neg_neg, smul_neg]
theorem s8O
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (e₁ e₂ : (x : S) → Qe (𝓡 2) x)
    {i j : Fin 3} (hij : i ≠ j) {x : S} (hx : x ∈ F.target) :
    D.aLc e₁ e₂ (bCd g F b j i)
      (bsG F b j i) x =
    -D.aLc e₁ e₂ (bCd g F b i j)
      (bsG F b i j) x := by
  rw [s8N g F b i j, n3r F b i j]
  rw [D.n3s e₁ e₂ (bCd g F b i j)
    (-bsG F b i j) x
    (((fFM g F b hF hFi hij).contMDiffAt
      (F.open_target.mem_nhds hx)).mdifferentiableAt (by simp))]
  simp only [aO.aLc, Pi.neg_apply, map_neg, neg_apply]
theorem s7j
    {g : RiemannianMetric 2 S} (D : aO g)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : Qw (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (e₁ e₂ : (x : S) → Qe (𝓡 2) x) {i j : Fin 3} (hij : i ≠ j) :
    (∫ t in (0 : ℝ)..1, D.aLc e₁ e₂
      (bCd g F b j i) (bsG F b j i)
      (F (AffineMap.lineMap (b j) (b i) t))) =
    -(∫ t in (0 : ℝ)..1, D.aLc e₁ e₂
      (bCd g F b i j) (bsG F b i j)
      (F (AffineMap.lineMap (b i) (b j) t))) := by
  let k := fun t : ℝ => D.aLc e₁ e₂
    (bCd g F b i j) (bsG F b i j)
    (F (AffineMap.lineMap (b i) (b j) t))
  calc
    _ = -(∫ t in (0 : ℝ)..1, k (1 - t)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
      intro t ht
      dsimp only [k]
      rw [AffineMap.lineMap_apply_one_sub]
      apply s8O D F b hF hFi e₁ e₂ hij
      exact F.map_source (hb ((convex_convexHull ℝ (range b)).lineMap_mem
        (subset_convexHull ℝ _ (mem_range_self j))
        (subset_convexHull ℝ _ (mem_range_self i)) (Ioo_subset_Icc_self ht)))
    _ = _ := congrArg Neg.neg (by
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_left k (a := (0 : ℝ)) (b := 1) 1))
end PoincareMT.Topology.Surface
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qxw {v : E3} (c r : Real)
    (J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v) (f : S2 → E3)
    (e : Qc E2 S2) (D : Jc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (aDT : ∀ x ∈ closedBall (0 : E2) (7 * r / 8),
      D (f (e x)) =
        ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • J x : Hemisphere.Plane v) +
          (c + ‖x‖ ^ 2) • v) :
    D '' (f '' (e '' closedBall (0 : E2) (7 * r / 8))) = bYn v c r := by
  have hball : J '' closedBall (0 : E2) (7 * r / 8) =
      closedBall (0 : Hemisphere.Plane v) (7 * r / 8) := by
    rw [J.image_closedBall, map_zero]
  unfold bYn
  rw [← hball, image_image, image_image, image_image]
  apply image_congr
  intro x hx
  simpa only [dsk, J.norm_map] using aDT x hx
theorem qyT {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {r : Real} (hr : 0 < r) {y : E3} (hy : y ∈ bYn v c r) :
    inner Real v y ≤ c + (7 * r / 8) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [iIL hv]
  have hn : ‖x‖ ≤ 7 * r / 8 := mem_closedBall_zero_iff.mp hx
  nlinarith [norm_nonneg x]
theorem qxj (d : E2 → S2) (h : S2 → Real) (b : Real)
    (fq : ∀ x ∈ sphere (0 : E2) 1, h (d x) = b)
    (hinterior : ∀ p ∈ d '' ball (0 : E2) 1, h p < b) :
    (d '' closedBall (0 : E2) 1) ∩ h ⁻¹' {b} = d '' sphere (0 : E2) 1 := by
  ext p
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hh⟩
    have hn := mem_closedBall_zero_iff.mp hx
    have heq : ‖x‖ = 1 := by
      by_contra he
      have apn : x ∈ ball (0 : E2) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne hn he)
      have hlt := hinterior (d x) ⟨x, apn, rfl⟩
      exact (ne_of_lt hlt) hh
    exact ⟨x, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, sphere_subset_closedBall hx, rfl⟩, fq x hx⟩
theorem qxk {v : E3} (hv : ‖v‖ = 1)
    {c r b : Real} (hr : 0 < r) (hab : c + (7 * r / 8) ^ 2 < b)
    (f : S2 → E3) (K C : Set S2)
    (hC : K ∩ (fun p => inner Real v (f p)) ⁻¹' {b} = C)
    (D : Jc (𝓡 3) (𝓡 3) E3 E3 ∞)
    (axY : ∀ y, inner Real v (D y) = inner Real v y)
    (himage : D '' (f '' K) = bYn v c r ∪
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r)) :
    D '' (f '' C) = (fun q : Hemisphere.Plane v => b • v + (q : E3)) ''
      sphere (0 : Hemisphere.Plane v) r := by
  have hh (t : Real) (q : Hemisphere.Plane v) : inner Real v (t • v + (q : E3)) = t :=
    congrArg Prod.fst ((Poincare.Geometry.Euclidean.aDg hv).symm_apply_apply (t, q))
  apply Subset.antisymm
  · rintro y ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hC] at hp
    have hmem : D (f p) ∈ bYn v c r ∪
        (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
          (Icc (c + (7 * r / 8) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) r) := by
      rw [← himage]
      exact ⟨f p, ⟨p, hp.1, rfl⟩, rfl⟩
    have eQp : inner Real v (D (f p)) = b := (axY _).trans hp.2
    rcases hmem with hcap | ⟨⟨t, q⟩, ⟨ht, hq⟩, he⟩
    · have aq1 := qyT hv c hr hcap
      rw [eQp] at aq1
      exact (not_le_of_gt hab aq1).elim
    · have ht' : t = b := by rw [← he, hh] at eQp; exact eQp
      exact ⟨q, hq, by simpa only [ht'] using he⟩
  · rintro y ⟨q, hq, rfl⟩
    have hmem : b • v + (q : E3) ∈ D '' (f '' K) := by
      rw [himage]
      exact Or.inr ⟨(b, q), ⟨⟨hab.le, le_rfl⟩, hq⟩, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hmem
    refine ⟨f p, ⟨p, ?_, rfl⟩, he⟩
    rw [← hC]
    refine ⟨hp, ?_⟩
    change inner Real v (f p) = b
    rw [← axY, he, hh]
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
def aYk {v : E3} (Q : Set (Hemisphere.Plane v)) (a b : Real) : Set E3 :=
  (fun z : Hemisphere.Plane v × Real => z.2 • v + (z.1 : E3)) '' (Q ×ˢ Icc a b)
theorem zOm {v : E3} {Q : Set (Hemisphere.Plane v)}
    (hQ : Qf Q) (a b : Real) : Qf (aYk Q a b) :=
  (hQ.prod isCompact_Icc).image (by fun_prop)
theorem qxe (v : E3) :
    Qf (ah3 v) := by
  apply IsCompact.image
  · exact (isClosed_le continuous_const (by fun_prop)).isCompact
  · exact (gOv v).continuous.smul continuous_subtype_val
theorem zOn
    {v : E3} (hv : ‖v‖ = 1)
    (A : Jc 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    {Q : Set (Hemisphere.Plane v)} (hQ : Qf Q)
    {a d b s t : Real} (hab : a < b) (hdb : d < b) (hs : s < 0) (ht : t < 0) :
    ∃ c : Real, max a d < c ∧ c < b ∧
      ∃ S : Set E3, Qf S ∧ S ⊆ {y | inner Real v y < c} ∧
      ∃ F : Jc (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ S, F y = y) ∧
        (∀ y, c ≤ inner Real v y → F y = y) ∧
        F '' (agE hv a s hs.ne A '' ah3 v ∪
          aYk Q a b) =
          agE hv d t ht.ne A '' ah3 v ∪
            aYk Q d b := by
  let H := ((ContinuousLinearEquiv.prodComm Real (Hemisphere.Plane v) Real).trans
    (aDg hv)).toDiffeomorph
  have bqD (z : Hemisphere.Plane v × Real) : inner Real v (H z) = z.2 :=
    congrArg Prod.snd (H.symm_apply_apply z)
  let L := agE hv a s hs.ne A
  let C := H.symm '' (L '' ah3 v)
  have hC : Qf C := ((qxe v).image L.continuous).image
    H.symm.continuous
  have hbelow (z : Hemisphere.Plane v × Real) (hz : z ∈ C) : z.2 ≤ a := by
    rcases hz with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change inner Real v (L y) ≤ a
    rw [bKP]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hs.le
      (cUy hy))
  obtain ⟨c, hmc, hcb, S, hS, hSc, F, hfix, nT, _, himage⟩ :=
    zNO hC hQ hab hdb (div_pos_of_neg_of_neg ht hs)
      hbelow
  let G := (H.symm.trans F).trans H
  have hG (z : Hemisphere.Plane v × Real) : G (H z) = H (F z) := by
    change H (F (H.symm (H z))) = _
    rw [H.symm_apply_apply]
  have hHC : H '' C = L '' ah3 v := by
    rw [image_image]
    simp only [H.apply_symm_apply, image_id']
  have hHQ (a' : Real) : H '' (Q ×ˢ Icc a' b) = aYk Q a' b := rfl
  have hcap : H '' ((fun z : Hemisphere.Plane v × Real =>
      (z.1, d + (t / s) * (z.2 - a))) '' C) =
        agE hv d t ht.ne A '' ah3 v := by
    dsimp [C]
    rw [image_image, image_image, image_image]
    apply image_congr
    intro y _
    change (d + (t / s) * (inner Real v (L y) - a)) • v +
      (((Hemisphere.Plane v).orthogonalProjectionOnto (L y)) : E3) = _
    rw [bKP, dxg,
      bgG]
    congr 2
    field_simp [hs.ne]
    ring
  refine ⟨c, hmc, hcb, H '' S, hS.image H.continuous, ?_, G, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    change inner Real v (H z) < c
    rw [bqD]
    exact hSc hz
  · intro y hy
    have hn : H.symm y ∉ S := fun h => hy ⟨H.symm y, h, H.apply_symm_apply y⟩
    change H (F (H.symm y)) = y
    rw [hfix _ hn, H.apply_symm_apply]
  · intro y hy
    change H (F (H.symm y)) = y
    rw [nT _ hy, H.apply_symm_apply]
  · change G '' (L '' ah3 v ∪ aYk Q a b) = _
    rw [← hHC, ← hHQ a, ← image_union, image_image]
    have heq : (fun z => G (H z)) = fun z => H (F z) := funext hG
    rw [heq, ← image_image, himage, image_union, hcap, hHQ]
theorem zOo
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A B : Jc 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    {d c s : Real} (hdc : d < c) (hs : s < 0) :
    ∃ D : Jc (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, c ≤ inner Real v y → D y = y) ∧
      (∀ (t : Real) (p : S1), D (t • v + (γ p : E3)) = t • v + (γ p : E3)) ∧
      D '' (agE hv d s hs.ne B '' ah3 v) =
        agE hv d s hs.ne A '' ah3 v := by
  obtain ⟨F, nT, agL, hcap⟩ := mvg
    hv γ hγ A B hA hB (neg_lt_neg hdc) (neg_pos.mpr hs)
  let R := arS hv
  let D := (R.trans F).trans R
  refine ⟨D, ?_, ?_, ?_⟩
  · intro y hy
    change R (F (R y)) = y
    rw [nT _ (by simpa only [R, aWU] using neg_le_neg hy)]
    exact cF9 hv y
  · intro t p
    change R (F (R (t • v + (γ p : E3)))) = _
    rw [emV, agL,
      emV, neg_neg]
  · change (R ∘ F ∘ R) '' _ = _
    rw [image_comp, image_comp, fC4,
      hcap, fC4]
    simp only [neg_neg]
theorem qxd
    {v : E3} (hv : ‖v‖ = 1)
    (γ : S1 → Hemisphere.Plane v)
    (hγ : _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ γ)
    (A B : Jc 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (hA : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (hB : B '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    {d₁ d₂ b s₁ s₂ : Real} (hd₁ : d₁ < b) (hd₂ : d₂ < b)
    (hs₁ : s₁ < 0) (hs₂ : s₂ < 0) :
    ∃ c : Real, max d₁ d₂ < c ∧ c < b ∧
      ∃ S : Set E3, Qf S ∧
      ∃ F : Jc (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ S, F y = y) ∧
        (∀ y, c ≤ inner Real v y → F y = y) ∧
        F '' (agE hv d₁ s₁ hs₁.ne A '' ah3 v ∪
          aYk (range γ) d₁ b) =
          agE hv d₂ s₂ hs₂.ne B '' ah3 v ∪
            aYk (range γ) d₂ b := by
  have qxf : Qf (range γ) := isCompact_range hγ.contMDiff.continuous
  obtain ⟨c, hmc, hcb, S₁, hS₁, _, F₁, eIR, l2V, b58⟩ :=
    zOn hv A qxf hd₁ hd₂ hs₁ hs₂
  have zOp : d₂ < c := (le_max_right _ _).trans_lt hmc
  obtain ⟨D, b2u, iII, fjV⟩ :=
    zOo hv γ hγ B A hB hA zOp hs₂
  let K := agE hv d₂ s₂ hs₂.ne A '' ah3 v ∪
    aYk (range γ) d₂ b
  have hK : Qf K :=
    ((qxe v).image
      (agE hv d₂ s₂ hs₂.ne A).continuous).union
        (zOm qxf d₂ b)
  have aUU : EqOn D id {y | c ≤ inner Real v y} := fun y hy => b2u y hy
  obtain ⟨S₂, hS₂, F₂, fEA, zOq, hagree⟩ :=
    j63 (innerSL Real v) v
      (by simp [hv]) c D aUU hK
  have a6w : D '' aYk (range γ) d₂ b =
      aYk (range γ) d₂ b := by
    have heq : EqOn D id (aYk (range γ) d₂ b) := by
      rintro y ⟨⟨x, t⟩, ⟨⟨p, rfl⟩, ht⟩, rfl⟩
      exact iII t p
    rw [image_congr heq, image_id]
  have frv : F₂ '' K =
      agE hv d₂ s₂ hs₂.ne B '' ah3 v ∪
        aYk (range γ) d₂ b := by
    rw [image_congr hagree]
    change D '' (_ ∪ _) = _
    rw [image_union, fjV, a6w]
  refine ⟨c, hmc, hcb, S₁ ∪ S₂, hS₁.union hS₂, F₁.trans F₂, ?_, ?_, ?_⟩
  · intro y hy
    change F₂ (F₁ y) = y
    rw [eIR y (fun h => hy (Or.inl h)), fEA y (fun h => hy (Or.inr h))]
  · intro y hy
    change F₂ (F₁ y) = y
    rw [l2V y hy]
    exact zOq hy
  · change (F₂ ∘ F₁) '' _ = _
    rw [image_comp, b58]
    exact frv
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qa Real (Fin 2)
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
local notation "IR2" => 𝓘(Real, Real × Real)
private theorem zMd {K : Set S2} {x y : K}
    (hxy : ConnectedComponents.mk x = ConnectedComponents.mk y) :
    connectedComponentIn K x = connectedComponentIn K y := by
  rw [connectedComponentIn_eq_image x.property, connectedComponentIn_eq_image y.property,
    ConnectedComponents.coe_eq_coe.mp hxy]
private theorem zMe {K : Set S2} {x y : K}
    (hxy : connectedComponentIn K x = connectedComponentIn K y) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  apply ConnectedComponents.coe_eq_coe'.mpr
  have hx : (x : S2) ∈ connectedComponentIn K y := hxy ▸ mem_connectedComponentIn x.property
  rw [connectedComponentIn_eq_image y.property] at hx
  obtain ⟨z, hz, heq⟩ := hx
  have hzx : z = x := Subtype.ext heq
  exact hzx ▸ hz
theorem mpG
    {h : S2 -> Real} (hh : ContMDiff (𝓡 2) 𝓘(Real, Real) ∞ h)
    {p : S2} (hunique : ∀ q, h q = h p ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0 -> q = p)
    (e : OpenPartialHomeomorph E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, h (e x) = h p - x 0 ^ 2 + x 1 ^ 2)
    {r : Real} (hr : 0 < r) (hrs : agC r ⊆ e.source) :
    let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
    ∃ (a b : Fin 2 -> Real) (w : Real)
        (F : Fin 2 -> OpenPartialHomeomorph (Real × Real) S2),
      0 < w ∧ (∀ i, a i < b i) ∧
      (∀ i, (F i).source = Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w) ∧
      (∀ i, ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source) ∧
      (∀ i, ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target) ∧
      (∀ i z, z ∈ (F i).source -> h (F i z) = h p + z.2) ∧
      (⋃ i, F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) = K ∧
      Pairwise (fun i j => Disjoint (F i).target (F j).target) ∧
      (∀ i, range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
          (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) =
        {F i (a i, 0), F i (b i, 0)}) ∧
      ∀ i, ∃ q ∈ K, F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)) =
        connectedComponentIn K q := by
  classical
  dsimp only
  let K := connectedComponentIn (h ⁻¹' {h p}) p \ e '' aiU r
  have hcard : Nat.card (ConnectedComponents K) = 2 :=
    zLk hh hunique e he0 hep he hei zF hr hrs
  have hn : Nat.card (ConnectedComponents K) ≠ 0 := by rw [hcard]; decide
  let E : ConnectedComponents K ≃ Fin 2 :=
    (Nat.equivFinOfCardPos hn).trans (finCongr hcard)
  choose q hq using fun i : Fin 2 => ConnectedComponents.surjective_coe (E.symm i)
  choose γ a b η δ F z4 using fun i : Fin 2 =>
    zMb hh hunique e he0 hep he hei zF hr hrs
      (q i) (q i).property
  have hab (i : Fin 2) : a i < b i := (z4 i).2.2.2.1
  have xO (i : Fin 2) : γ i '' Icc (a i) (b i) =
      connectedComponentIn K (q i) := (z4 i).2.2.2.2.1
  have rP (i : Fin 2) : range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      connectedComponentIn K (q i) = {γ i (a i), γ i (b i)} :=
    (z4 i).2.2.2.2.2.1
  have hη (i : Fin 2) : 0 < η i := (z4 i).2.2.2.2.2.2.1
  have hδ (i : Fin 2) : 0 < δ i := (z4 i).2.2.2.2.2.2.2.1
  have hFs (i : Fin 2) : (F i).source =
      Ioo (a i - η i) (b i + η i) ×ˢ Ioo (-δ i) (δ i) :=
    (z4 i).2.2.2.2.2.2.2.2.1
  have hF (i : Fin 2) : ContMDiffOn IR2 (𝓡 2) ∞ (F i) (F i).source :=
    (z4 i).2.2.2.2.2.2.2.2.2.1
  have hFi (i : Fin 2) : ContMDiffOn (𝓡 2) IR2 ∞ (F i).symm (F i).target :=
    (z4 i).2.2.2.2.2.2.2.2.2.2.1
  have agO (i : Fin 2) (s : Real) : F i (s, 0) = γ i s :=
    (z4 i).2.2.2.2.2.2.2.2.2.2.2.1 s
  have ju (i : Fin 2) : ∀ z ∈ (F i).source, h (F i z) = h p + z.2 :=
    (z4 i).2.2.2.2.2.2.2.2.2.2.2.2
  have gOP (i : Fin 2) :
      F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)) = connectedComponentIn K (q i) := by
    rw [← xO i]
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, hx⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨s, hs, (agO i s).symm.trans hx⟩
    · rintro ⟨s, hs, hx⟩
      exact ⟨(s, 0), ⟨hs, rfl⟩, (agO i s).trans hx⟩
  have zMf (i : Fin 2) :
      Icc (a i) (b i) ×ˢ ({0} : Set Real) ⊆ (F i).source := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have ht0 : t = 0 := ht
    subst t
    rw [hFs i]
    constructor
    · constructor <;> linarith [hη i, hs.1, hs.2]
    · constructor <;> linarith [hδ i]
  have hdisj : Pairwise (fun i j =>
      Disjoint (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)))
        (F j '' (Icc (a j) (b j) ×ˢ ({0} : Set Real)))) := by
    intro i j hij
    rw [gOP i, gOP j]
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have heq := (connectedComponentIn_eq hxi).trans (connectedComponentIn_eq hxj).symm
    have hc := zMe heq
    rw [hq i, hq j] at hc
    exact hij (E.symm.injective hc)
  obtain ⟨w, hw, U, _, eeC, afm⟩ :=
    Poincare.Topology.mpD
      (fun i => F i) a b (fun i => (hab i).le) (fun i => (F i).source)
      (fun i => (F i).open_source) (fun i => (hF i).continuousOn) zMf hdisj
      (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let B (i : Fin 2) : Set (Real × Real) := Ioo (a i - w) (b i + w) ×ˢ Ioo (-w) w
  have hB (i : Fin 2) : IsOpen (B i) := isOpen_Ioo.prod isOpen_Ioo
  have iIW (i : Fin 2) : B i ⊆ Icc (a i - w) (b i + w) ×ˢ Icc (-w) w :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  let G (i : Fin 2) := (F i).restrOpen (B i) (hB i)
  have hGs (i : Fin 2) : (G i).source = B i := by
    rw [(F i).restrOpen_source (B i) (hB i)]
    exact inter_eq_right.mpr ((iIW i).trans (afm i).1)
  have hGU (i : Fin 2) : (G i).target ⊆ U i := by
    intro x hx
    have hy : (G i).symm x ∈ B i := hGs i ▸ (G i).map_target hx
    have hxy : F i ((G i).symm x) = x := (G i).right_inv hx
    exact hxy ▸ (afm i).2 (mem_image_of_mem (F i) (iIW i hy))
  refine ⟨a, b, w, G, hw, hab, hGs,
    (fun i => (hF i).mono inter_subset_left),
    (fun i => (hFi i).mono inter_subset_left),
    (fun i z hz => ju i z hz.1), ?_, ?_, ?_, ?_⟩
  · apply subset_antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      change x ∈ F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real)) at hi
      rw [gOP i] at hi
      exact connectedComponentIn_subset K (q i) hi
    · intro x hx
      let y : K := ⟨x, hx⟩
      let i : Fin 2 := E (ConnectedComponents.mk y)
      have heq : ConnectedComponents.mk (q i) = ConnectedComponents.mk y := by
        rw [hq i]
        exact E.symm_apply_apply _
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change x ∈ F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))
      rw [gOP i, zMd heq]
      exact mem_connectedComponentIn hx
  · intro i j hij
    exact (eeC hij).mono (hGU i) (hGU j)
  · intro i
    change range (fun j : Fin 2 × Fin 2 => e (contact r j)) ∩
      (F i '' (Icc (a i) (b i) ×ˢ ({0} : Set Real))) = {F i (a i, 0), F i (b i, 0)}
    rw [gOP i, agO i, agO i]
    exact rP i
  · intro i
    exact ⟨q i, (q i).property, gOP i⟩
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def dsn : Real := (3 / 5 + bt6) / 2
def eYT : Set S2 := {p | height p < 1 ∧ (p : E3) 2 < dsn}
def eYU : Set S2 := {p | height p < 1 ∧ dsn < (p : E3) 2}
def bYk : Set S2 := {p | 13 / 10 < height p}
theorem gOH : (3 / 5 : Real) < dsn ∧
    dsn < bt6 := by
  dsimp [dsn]
  constructor <;> linarith [eAe.1]
theorem zKF {p : S2} (hp : height p ≤ 1) :
    (p : E3) 2 ≤ 3 / 5 ∨ bt6 ≤ (p : E3) 2 := by
  by_cases hz0 : (p : E3) 2 ≤ 0
  · exact Or.inl (by linarith)
  have hn : ((p : E3) 0)^2+((p : E3) 1)^2+((p : E3) 2)^2=1 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    exact hn.symm
  have hz1 : (p : E3) 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p : E3) 0), sq_nonneg ((p : E3) 1)]
  have hx : (p : E3) 0 ≤ bUA ((p : E3) 2) := by
    rw [bga] at hp
    dsimp [bUA]
    nlinarith
  have hL : bUA ((p : E3) 2) ≤ 0 := by
    dsimp [bUA]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (lt_of_not_ge hz0).le) (by linarith)
  have hr : 0 ≤ bjH ((p : E3) 2) := by
    dsimp [bjH]
    nlinarith [sq_nonneg ((p : E3) 1)]
  exact ((ee8 _).mp hr).elim (fun h => Or.inl h.2) (fun h => Or.inr h.1)
theorem mub {p : S2} (hp : height p ≤ 1) :
    (p : E3) 2 ≠ dsn := by
  intro heq
  rcases zKF hp with h | h
  · linarith [gOH.1]
  · linarith [gOH.2]
theorem mq0 : IsOpen eYT :=
  (isOpen_lt bYb.continuous continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous (fun p : S2 => (p : E3) 2)) continuous_const)
theorem mq1 : IsOpen eYU :=
  (isOpen_lt bYb.continuous continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : S2 => (p : E3) 2)))
theorem mq2 : IsOpen bYk := isOpen_lt continuous_const bYb.continuous
theorem zKG : fq3ᶜ = eYT ∪ eYU ∪ bYk := by
  rw [union_assoc]
  ext p
  change ¬(1 ≤ height p ∧ height p ≤ 13 / 10) ↔
    (height p < 1 ∧ (p : E3) 2 < dsn) ∨
      (height p < 1 ∧ dsn < (p : E3) 2) ∨ 13 / 10 < height p
  constructor
  · intro hp
    by_cases hh : height p < 1
    · rcases lt_or_gt_of_ne (mub hh.le) with hz | hz
      · exact Or.inl ⟨hh, hz⟩
      · exact Or.inr (Or.inl ⟨hh, hz⟩)
    · exact Or.inr (Or.inr (lt_of_not_ge (fun h => hp ⟨le_of_not_gt hh, h⟩)))
  · rintro (h | h | h) <;> intro hh
    · exact (not_lt_of_ge hh.1) h.1
    · exact (not_lt_of_ge hh.1) h.1
    · exact (not_lt_of_ge hh.2) h
theorem qqF : frontier eYT ⊆ dr2 := by
  have hcl : closure eYT ⊆ {p : S2 | height p ≤ 1 ∧ (p : E3) 2 ≤ dsn} :=
    closure_minimal (fun p hp => ⟨hp.1.le, hp.2.le⟩)
      ((isClosed_le bYb.continuous continuous_const).inter
        (isClosed_le (by fun_prop : Continuous (fun p : S2 => (p : E3) 2)) continuous_const))
  intro p hp
  have a4g := hcl hp.1
  have aKQ : p ∉ eYT := by
    simpa only [mq0.interior_eq] using hp.2
  have hz : (p : E3) 2 < dsn :=
    lt_of_le_of_ne a4g.2 (mub a4g.1)
  have hh : height p=1 := by
    apply le_antisymm a4g.1
    exact le_of_not_gt (fun h => aKQ ⟨h, hz⟩)
  have hm : p ∈ height ⁻¹' {(1 : Real)} := hh
  rw [ezD] at hm
  rcases hm with hm | hm
  · exact hm
  · have hi := qvc hm
    linarith [hi.1, gOH.2]
theorem qqH : frontier eYU ⊆ dr3 := by
  have hcl : closure eYU ⊆ {p : S2 | height p ≤ 1 ∧ dsn ≤ (p : E3) 2} :=
    closure_minimal (fun p hp => ⟨hp.1.le, hp.2.le⟩)
      ((isClosed_le bYb.continuous continuous_const).inter
        (isClosed_le continuous_const (by fun_prop : Continuous (fun p : S2 => (p : E3) 2))))
  intro p hp
  have a4g := hcl hp.1
  have aKQ : p ∉ eYU := by
    simpa only [mq1.interior_eq] using hp.2
  have hz : dsn < (p : E3) 2 :=
    lt_of_le_of_ne a4g.2 (Ne.symm (mub a4g.1))
  have hh : height p=1 := by
    apply le_antisymm a4g.1
    exact le_of_not_gt (fun h => aKQ ⟨h, hz⟩)
  have hm : p ∈ height ⁻¹' {(1 : Real)} := hh
  rw [ezD] at hm
  rcases hm with hm | hm
  · have hi := qva hm
    linarith [hi.2, gOH.1]
  · exact hm
theorem qqJ : frontier bYk ⊆ height ⁻¹' {(13 / 10 : Real)} := by
  have hcl : closure bYk ⊆ {p : S2 | 13 / 10 ≤ height p} :=
    closure_minimal (fun p hp => (show 13 / 10 < height p from hp).le)
      (isClosed_le continuous_const bYb.continuous)
  intro p hp
  have aKQ : p ∉ bYk := by simpa only [mq2.interior_eq] using hp.2
  exact le_antisymm (le_of_not_gt aKQ) (hcl hp.1)
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace PoincareMT.aY
attribute [local instance] Classical.propDecidable
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem abwr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {D W : Set X}
    (hD : Qf D) (heD : j3 e D)
    (hW : Qf W) (heW : j3 e W) (hne : (D ∪ W).Nonempty)
    (mD : ∀ x ∈ frontier D ∩ frontier W,
      ∃ B : Qc X V3,
        x ∈ B.source ∧ B x = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (∀ y ∈ B.source, y ∈ frontier D ↔ B y 0 = 0) ∧
        ∀ y ∈ B.source, y ∈ frontier W ↔ B y 1 = 0) :
    ∃ (s : Finset (D ∪ W : Set X)) (F : X → (s → ℝ × V3)) (C : Set X)
      (T : SimplicialComplex.azB (s → ℝ × V3))
      (H : C ≃ₜ T.ambient.space) (g : (s → ℝ × V3) → C)
      (B : (T.marked 2).vertices → Qc X C3),
      Qf C ∧ D ∪ W ⊆ interior C ∧ Qm F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      T.ambient.space = F '' C ∧
      (T.marked 0).space = F '' W ∧
      (T.marked 1).space = F '' frontier W ∧
      (T.marked 2).space = F '' (frontier D ∩ W) ∧
      (T.marked 3).space = F '' (frontier D ∩ frontier W) ∧
      (∀ x : C, (H x : s → ℝ × V3) = F x) ∧
      Qt g T.ambient.space ∧
      (∀ z : T.ambient.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z ↦ (g z : X)) T.ambient.space ∧
      (∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : (s → ℝ × V3) →ᴬ[ℝ] V3),
        IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) ∧
      ∀ p : (T.marked 2).vertices,
        (∀ z, T.chart p z = B p (g z)) ∧
        (∀ i, k7 ((e i).symm.trans (B p))
          ((e i).symm.trans (B p)).source) ∧
        MapsTo (fun z ↦ (g z : X)) (T.ambient.jZ p).space (B p).source ∧
        (∀ z ∈ (T.ambient.jZ p).space, (g z : X) ∈ D ↔ 0 ≤ (T.chart p z).2) ∧
        ∀ z ∈ (T.ambient.jZ p).space,
          (g z : X) ∈ frontier D ↔ (T.chart p z).2 = 0 := by
  classical
  obtain ⟨s, F, C, K, A, H0, g, hC, hDC, hFc, hF, hK, hA,
    hKs, hA0, hA1, hA2, hA3, nZ, hHF, hgc, hg, abw, r8⟩ :=
    abwo hD heD hW heW hne
  have awv : InjOn F C := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H0.injective (Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))))
  have hgF (z) (hz : z ∈ K.space) : F (g z) = z := by
    rw [hg ⟨z, hz⟩]
    exact (hHF (H0.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (H0.apply_symm_apply ⟨z, hz⟩))
  have hmem (S : Set X) (hSC : S ⊆ C) (z) (hz : z ∈ K.space) :
      z ∈ F '' S ↔ (g z : X) ∈ S := by
    constructor
    · rintro ⟨y, hy, heq⟩
      have hyz : y = (g z : X) :=
        awv (hSC hy) (g z).property (heq.trans (hgF z hz).symm)
      exact hyz ▸ hy
    · intro hzS
      exact ⟨g z, hzS, hgF z hz⟩
  have hWC : W ⊆ C := fun _ hx ↦ interior_subset (hDC (Or.inr hx))
  have kmj : frontier W ⊆ C := heW.closed.frontier_subset.trans hWC
  have reI : frontier D ∩ W ⊆ C := inter_subset_right.trans hWC
  have m1j (q : (A 2).space) : (g q : X) ∈ frontier D ∩ W :=
    (hmem _ reI q (SimplicialComplex.zV (hA 2).1 q.property)).mp
      (hA2.subset q.property)
  choose G c9N aoQ hGe hGD hGf hGW using fun q : (A 2).space ↦
    heD.abws heW mD (m1j q)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    abw.mEB K hK
      ((A 2).adC (hA 2).2.1)
      (SimplicialComplex.zV (hA 2).1)
      G hGe c9N (fun _ ↦ univ) (fun _ ↦ isOpen_univ) (fun _ ↦ mem_univ _)
      A (fun i ↦ (hA i).2.1)
      (fun i ↦ SimplicialComplex.zV (hA i).1)
  let H : C ≃ₜ R.space := H0.trans (Homeomorph.setCongr hRK.aaN.symm)
  have hg' (z : R.space) : (g z : X) = (H.symm z : X) :=
    hg ⟨z, hRK.aaN.subset z.property⟩
  have hL0 : (L 0).space = F '' W := (hL 0).2.1.trans hA0
  have hL1 : (L 1).space = F '' frontier W := (hL 1).2.1.trans hA1
  have hL2 : (L 2).space = F '' (frontier D ∩ W) := (hL 2).2.1.trans hA2
  have hL3 : (L 3).space = F '' (frontier D ∩ frontier W) := (hL 3).2.1.trans hA3
  have cMg (p : (L 2).vertices) : (R.jZ p).space ⊆ K.space := by
    have hs : R.jZ p ≤ R := fun _ hs ↦ hs.1
    exact (SimplicialComplex.zV hs).trans hRK.aaN.subset
  have hchoose (p : (L 2).vertices) : ∃ q : (A 2).space,
      MapsTo (fun z ↦ (g z : X)) (R.jZ p).space (G q).source ∧
      (R.jZ p).n9 (G q ∘ fun z ↦ (g z : X)) := by
    have hpR : (p : s → ℝ × V3) ∈ R.vertices := (hL 2).1 p.property
    have hpA : (p : s → ℝ × V3) ∈ (A 2).space :=
      (hL 2).2.1.subset ((L 2).vertices_subset_space p.property)
    obtain ⟨q, _, hsource, n8⟩ := ac6 p hpR hpA
    exact ⟨q, hsource, n8⟩
  choose q hsource n8 using hchoose
  let B (p : (L 2).vertices) := G (q p)
  let c (p : (L 2).vertices) : (s → ℝ × V3) → C3 := fun z ↦ B p (g z)
  have hnormal (p : (L 2).vertices) (z) (hz : z ∈ (R.jZ p).space) :
      (g z : X) ∈ D ↔ 0 ≤ (c p z).2 := hGD (q p) _ (hsource p hz)
  have hzero (p : (L 2).vertices) (z) (hz : z ∈ (R.jZ p).space) :
      (g z : X) ∈ frontier D ↔ (c p z).2 = 0 := hGf (q p) _ (hsource p hz)
  have m1k (p : (L 2).vertices) (z) (hz : z ∈ (R.jZ p).space) :
      z ∈ (L 0).space ↔ (g z : X) ∈ W := by
    rw [hL0]
    exact hmem W hWC z (cMg p hz)
  have reJ (p : (L 2).vertices) (z) (hz : z ∈ (R.jZ p).space) :
      z ∈ (L 1).space ↔ (g z : X) ∈ frontier W := by
    rw [hL1]
    exact hmem _ kmj z (cMg p hz)
  have abwu (p : (L 2).vertices) (z) (hz : z ∈ (R.jZ p).space) :
      z ∈ (L 2).space ↔ (g z : X) ∈ frontier D ∩ W := by
    rw [hL2]
    exact hmem _ reI z (cMg p hz)
  have hlocal (p : (L 2).vertices) :
      InjOn (c p) (R.jZ p).space ∧
      c p p ∈ interior (c p '' (R.jZ p).space) := by
    have hpR : (p : s → ℝ × V3) ∈ R.vertices := (hL 2).1 p.property
    have hpA : (p : s → ℝ × V3) ∈ (A 2).space :=
      (hL 2).2.1.subset ((L 2).vertices_subset_space p.property)
    have hpC : (g p : X) ∈ interior C := hDC (Or.inr (m1j ⟨p, hpA⟩).2)
    obtain ⟨hinj, _, hint⟩ := R.dgd
      hR H g hg' hpR hpC (B p) (hsource p)
    exact ⟨hinj, hint⟩
  let T : SimplicialComplex.azB (s → ℝ × V3) :=
    { ambient := R
      marked := L
      finite := hR
      arG := fun i ↦ (hL i).1
      cWv := fun i ↦ (hL i).2.2
      aoY_region := by
        rw [hL1, hL0]
        exact image_mono heW.closed.frontier_subset
      eD1 := by
        rw [hL2, hL0]
        exact image_mono inter_subset_right
      iWG := by
        rw [(hL 2).2.1, (hL 1).2.1, (hL 3).2.1]
        exact nZ
      chart := c
      bBx := n8
      star_injective := fun p ↦ (hlocal p).1
      dJG := fun p ↦ (hlocal p).2
      duS := by
        intro p
        rcases hGW (q p) with hi | hb
        · left
          refine ⟨fun z hz ↦ (m1k p z hz).mpr (interior_subset (hi.2 (hsource p hz))), ?_⟩
          apply disjoint_left.mpr
          intro z hz hzb
          exact (reJ p z hz).mp hzb |>.2 (hi.2 (hsource p hz))
        · right
          exact ⟨fun z hz ↦ (m1k p z hz).trans (hb.2.1 _ (hsource p hz)),
            fun z hz ↦ (reJ p z hz).trans (hb.2.2 _ (hsource p hz))⟩
      e3X := by
        intro p z hz
        rw [abwu p z hz, m1k p z hz]
        exact and_comm.trans (and_congr_right fun _ ↦ hzero p z hz)
      iWy := fun p q z hp hq ↦ (hnormal p z hp).symm.trans (hnormal q z hq)
      reK := fun p q z hp hq ↦ (hzero p z hp).symm.trans (hzero q z hq) }
  refine ⟨s, F, C, T, H, g, B, hC, hDC, hFc, hF,
    hRK.aaN.trans hKs, hL0, hL1, hL2, hL3, hHF,
    hRK.aaN.symm ▸ hgc, hg', hRK.aaN.symm ▸ abw, r8, ?_⟩
  intro p
  exact ⟨fun _ ↦ rfl, hGe (q p), hsource p, hnormal p, hzero p⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
  (T : azB E)
local notation "I" => Icc (-1 : ℝ) 1
theorem abwN {g : E × ℝ → E}
    (hg : fF g ((T.marked 2).space ×ˢ I))
    (hinj : InjOn g ((T.marked 2).space ×ˢ I))
    (himage : g '' ((T.marked 2).space ×ˢ I) =
      ⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)}) :
    ∃ H : ((T.marked 2).space ×ˢ I) ≃ₜ
        (⋃ p : (T.marked 2).vertices, T.ad3 {(p : E)}),
      H.f8 ∧ H.symm.f8 ∧
      ∀ x : ((T.marked 2).space ×ˢ I), (H x : E) = g x := by
  have hex := hg.akI hinj
  rw [himage] at hex
  obtain ⟨H, hH, hval⟩ := hex
  exact ⟨H, hH, hH.symm, hval⟩
end Geometry.SimplicialComplex.azB
end
section
set_option backward.isDefEq.respectTransparency true
open Set amA
namespace amA.cMM
variable {X : Type*} [Qb X] {S : Set X} (C : cMM S)
theorem iWn (z : S × Ioo (-1 : ℝ) 1) :
    (C.cMN z : X) ∈ S ↔ (z.2 : ℝ) = 0 := by
  constructor
  · intro hz
    let s : S := ⟨C.cMN z, hz⟩
    have heq : C.cMN z = C.cMN (aT1 s) :=
      Subtype.ext (C.ga5 s).symm
    exact congrArg (fun w : S × Ioo (-1 : ℝ) 1 => (w.2 : ℝ))
      (C.cMN.injective heq)
  · intro hz
    have heq : z = aT1 z.1 := Prod.ext rfl (Subtype.ext hz)
    rw [heq, C.ga5]
    exact z.1.property
private theorem rd8 (z : S × Ioo (-1 : ℝ) 1)
    (hz : 0 ≤ (z.2 : ℝ)) : (C.cMN z : X) ∈ C.positive := by
  change (C.cpO z : X) ∈ C.positive
  rw [cpO, if_pos hz]
  exact C.gWc (C.fwE (dZJ z)).property
private theorem rd9 (z : S × Ioo (-1 : ℝ) 1)
    (hz : (z.2 : ℝ) ≤ 0) : (C.cMN z : X) ∈ C.negative := by
  have heq : C.cpO z = C.eDT (dhx z) := by
    rw [← C.m0i,
      iV1 z hz]
  change (C.cpO z : X) ∈ C.negative
  rw [heq]
  exact C.gWd (C.fwF (dhx z)).property
theorem kl9 (z : S × Ioo (-1 : ℝ) 1) :
    (C.cMN z : X) ∈ C.positive ↔ 0 ≤ (z.2 : ℝ) := by
  refine ⟨?_, C.rd8 z⟩
  intro hp
  by_contra hz
  have hm := C.rd9 z (le_of_lt (lt_of_not_ge hz))
  have hbase : (C.cMN z : X) ∈ S := C.inter_eq.subset ⟨hp, hm⟩
  have ht := (C.iWn z).mp hbase
  rw [ht] at hz
  exact hz le_rfl
theorem rea (z : S × Ioo (-1 : ℝ) 1) :
    (C.cMN z : X) ∈ C.negative ↔ (z.2 : ℝ) ≤ 0 := by
  refine ⟨?_, C.rd9 z⟩
  intro hm
  by_contra hz
  have hp := C.rd8 z (le_of_lt (lt_of_not_ge hz))
  have hbase : (C.cMN z : X) ∈ S := C.inter_eq.subset ⟨hp, hm⟩
  have ht := (C.iWn z).mp hbase
  rw [ht] at hz
  exact hz le_rfl
end amA.cMM
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry unitInterval
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem abvo
    {S : Set (Set V2)} (hS : S.Finite) (hne : S.Nonempty)
    (am5 : ∀ s ∈ S, ∃ n : ℕ, ∃ p : Polygon V2 (n + 3),
      Function.Injective p ∧ p.vH ∧ p.boundary ℝ = s)
    (hdisj : S.PairwiseDisjoint id) (hsub : ∀ s ∈ S, s ⊆ interior D) :
    ∃ (s : Set V2) (B : Set V2) (a : D ≃ₜ B) (d : V2 → V2),
      s ∈ S ∧ c8 (ℝ × ℝ) B s ∧ B ⊆ interior D ∧
      frontier B = s ∧ a.f8 ∧ fF d D ∧
      (∀ x : D, d x = (a x : V2)) ∧
      Topology.IsEmbedding (fun x : D => d x.val) ∧ d '' D = B ∧
      d '' frontier D = s ∧ (∀ x : D, d x ∈ s ↔ (x : V2) ∈ frontier D) ∧
      B ∩ (⋃ t ∈ S, t) = s ∧ Disjoint (interior B) (⋃ t ∈ S, t) ∧
      ∀ W : Set V2, IsOpen W → s ⊆ W →
        ∃ k : C(s × I, V2), Topology.IsEmbedding k ∧
          (∀ z : s, k (z, 0) = z) ∧ (∀ z, k z ∈ W) ∧
          (∀ (z : s) (t : I), 0 < (t : ℝ) → k (z, t) ∉ B) ∧
          Qf (B ∪ range k) ∧ B ⊆ interior (B ∪ range k) ∧
          frontier (B ∪ range k) ⊆ range (fun z : s => k (z, 1)) := by
  classical
  let : Finite S := hS.to_subtype
  let : Nonempty S := hne.to_subtype
  choose n P hPi hPe hPb using fun s : S => am5 s s.property
  let c : V2 ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Module.finrank_prod])
  let R (i : S) : Polygon (ℝ × ℝ) (n i + 3) :=
    (P i).aUZ c.toLinearEquiv.toAffineEquiv.toAffineMap
  have hRi (i : S) : Function.Injective (R i) := c.injective.comp (hPi i)
  have hRe (i : S) : (R i).vH :=
    (P i).dXC (hPe i) _ c.injective
  have hRb (i : S) : (R i).boundary ℝ = c '' (i : Set V2) := by
    change ((P i).aUZ _).boundary ℝ = _
    rw [Polygon.bYD, hPb]
    rfl
  have hRd : Pairwise (fun i j : S =>
      Disjoint ((R i).boundary ℝ) ((R j).boundary ℝ)) := by
    intro i j hij
    rw [hRb, hRb]
    exact (hdisj i.property j.property (fun h => hij (Subtype.ext h))).image
      c.injective.injOn (subset_univ _) (subset_univ _)
  obtain ⟨i, hball, hinter, kO⟩ :=
    Polygon.iNo n R hRe hRi hRd
  let B : Set V2 := c.symm '' closure (R i).inside
  have fq : c.symm '' (R i).boundary ℝ = (i : Set V2) := by
    rw [hRb]
    simp only [image_image, c.symm_apply_apply, image_id']
  have dlm : c8 (ℝ × ℝ) B (i : Set V2) := by
    have h := hball.affine_image c.symm.toContinuousLinearMap.toContinuousAffineMap
      c.symm.injective.injOn
    exact fq ▸ h
  have aCk : frontier B = (i : Set V2) := by
    rw [show B = c.symm.toHomeomorph '' closure (R i).inside from rfl,
      ← c.symm.toHomeomorph.image_frontier, (R i).bJb (hRe i) (hRi i)]
    exact fq
  have hBint : interior B = c.symm '' (R i).inside := by
    rw [show B = c.symm.toHomeomorph '' closure (R i).inside from rfl,
      ← c.symm.toHomeomorph.image_interior, (R i).bF3 (hRe i) (hRi i)]
    rfl
  have hBsub : B ⊆ interior D := by
    have hc : closure (R i).inside ⊆ c '' interior D :=
      (R i).c4B (hRe i) (hRi i)
        ((convex_closedBall (0 : V2) 1).interior.linear_image c.toLinearMap) (by
          rintro _ ⟨v, rfl⟩
          exact ⟨P i v, hsub i i.property (hPb i ▸
            mem_iUnion.mpr ⟨v, left_mem_affineSegment ℝ _ _⟩), rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hc hx
    simpa only [c.symm_apply_apply] using hy
  have acg : (⋃ j : S, (R j).boundary ℝ) = c '' (⋃ t ∈ S, t) := by
    simp only [hRb, image_iUnion]
    exact iUnion_subtype _ _
  have fLp : B ∩ (⋃ t ∈ S, t) = (i : Set V2) := by
    apply Subset.antisymm
    · rintro x ⟨⟨y, hy, hyx⟩, hx⟩
      have hcy : c x = y := by rw [← hyx, c.apply_symm_apply]
      have hmem : c x ∈ closure (R i).inside ∩ (⋃ j : S, (R j).boundary ℝ) :=
        ⟨hcy ▸ hy, acg ▸ mem_image_of_mem c hx⟩
      have lW := hinter.subset hmem
      rw [hRb] at lW
      exact c.injective.mem_set_image.mp lW
    · intro x hx
      exact ⟨dlm.1 hx, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i.property, hx⟩⟩⟩
  have cAb : Disjoint (interior B) (⋃ t ∈ S, t) := by
    apply Set.disjoint_left.mpr
    rintro x hx hs
    rw [hBint] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    apply Set.disjoint_left.mp kO hy
    rw [acg]
    exact ⟨c.symm y, hs, c.apply_symm_apply y⟩
  obtain ⟨e, he, heb⟩ := dlm.aXz c.symm
  let a : D ≃ₜ B := e.symm
  have ha : a.f8 := he.symm
  obtain ⟨d, hd, had⟩ := ha
  have hval (x : D) : d x = (a x : V2) := (had x).symm
  have lW (x : D) : d x ∈ (i : Set V2) ↔ (x : V2) ∈ frontier D := by
    rw [hval]
    simpa only [a, e.apply_symm_apply] using heb (a x)
  have himage : d '' D = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hval ⟨x, hx⟩]
      exact (a ⟨x, hx⟩).property
    · intro hy
      refine ⟨a.symm ⟨y, hy⟩, (a.symm ⟨y, hy⟩).property, ?_⟩
      rw [hval, a.apply_symm_apply]
  have eCM : d '' frontier D = (i : Set V2) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (lW ⟨x, isClosed_closedBall.frontier_subset hx⟩).mpr hx
    · intro hy
      obtain ⟨x, hx, hxy⟩ := himage.superset (dlm.1 hy)
      exact ⟨x, (lW ⟨x, hx⟩).mp (hxy ▸ hy), hxy⟩
  refine ⟨i, B, a, d, i.property, dlm, hBsub, aCk, ⟨d, hd, had⟩,
    hd, hval, ?_, himage, eCM, lW, fLp, cAb, ?_⟩
  · have hfun : (fun x : D => d x.val) = (Subtype.val : B → V2) ∘ a :=
      funext hval
    rw [hfun]
    exact Topology.IsEmbedding.subtypeVal.comp a.isEmbedding
  · intro W hW hiW
    exact (R i).abvp (hRe i) (hRi i)
      c.toHomeomorph (hRb i) rfl hW hiW
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem j3.abxf
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {L : Set X}
    (he : j3 e L) (hL : Qf L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (S : Fin 2 → Set X) (aaW : ∀ i, oG e (S i))
    (hSL : ∀ i, S i ⊆ frontier L)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hzero : q 0 ∈ S 0) (hone : q 1 ∈ S 1)
    {B W : Set X} (cW : frontier L = B ∪ (S 0 ∪ S 1))
    (hBS : ∀ i, Disjoint B (S i)) (hW : IsOpen W) (hqW : MapsTo q I W)
    (hBW : Disjoint B W) (hout : ∀ i, (S i \ W).Nonempty)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1)
    (hUS : ∀ i, U i ∩ frontier L ⊆ S i) :
    ∃ R bnq : Set X, Qf R ∧ IsConnected R ∧ R ⊆ W ∧
      j3 e R ∧ j3 e (L ∪ R) ∧
      Nonempty (oG e bnq) ∧
      frontier (L ∪ R) = B ∪ bnq ∧ Disjoint B bnq ∧ (L ∩ R).Nonempty := by
  classical
  obtain ⟨s, F, C, K, A, H, g, N, b3G, v, n, p, hN, hD, oq⟩ :=
    he.abxp hL hq hqi (hSL 0 hzero) (hSL 1 hone)
      kZ hW hqW U hU hU0 hU1 S aaW hSL
  let E := s → ℝ × V3
  have j0W (d : DecidableEq E) (z : E) :
      @jZ ℝ E _ _ _ _ d K z =
        @jZ ℝ E _ _ _ _ (Classical.decEq E) K z := by
    cases Subsingleton.elim d (Classical.decEq E)
    rfl
  let : Fintype N.faces := hN.fintype
  let : Fintype (A 1).faces := hD.fintype
  obtain ⟨hC, lP, hFc, akw, hK, hA, hKs, hA0, hA1, hA2, _, _,
    hHF, hgc, hg, abw, hNK, hNs, hDN, hAN, _, _, _, _, _, _, _,
    hdim, ac6, hpi, hp0, hp1, u6, hcover, am4, kS,
    a5d, hchain, _, _, _⟩ := oq
  let : Fintype K.faces := hK.fintype
  have hLC : L ⊆ C := fun _ hx => interior_subset (lP (Or.inl hx))
  have dXI (i : Fin 2) : S i ⊆ C := (hSL i).trans (he.closed.frontier_subset.trans hLC)
  have hBC : B ⊆ C := fun _ hx =>
    hLC (he.closed.frontier_subset (cW.symm.subset (Or.inl hx)))
  have hFi : InjOn F C := by
    intro x hx y hy hxy
    have heq : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective heq)
  let gx : E → X := fun z => g z
  have hgF (x : X) (hx : x ∈ C) : gx (F x) = x := by
    have heq := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at heq
    simpa only [hHF] using heq
  have hFg (z : E) (hz : z ∈ K.space) : F (gx z) = z := by
    calc
      F (gx z) = F (H.symm ⟨z, hz⟩) := congrArg F (hg ⟨z, hz⟩)
      _ = (H (H.symm ⟨z, hz⟩) : E) := (hHF (H.symm ⟨z, hz⟩)).symm
      _ = z := by rw [H.apply_symm_apply]
  have hgi : InjOn gx K.space := by
    intro z hz w hw hzw
    exact (hFg z hz).symm.trans ((congrArg F hzw).trans (hFg w hw))
  obtain ⟨h, c, _, hh, ae5, _, _, _, apZ, hci, _, _, _, hmarks,
    _, _, hball, bnG, apy⟩ :=
    K.abxq N (A 2) (A 1) hNK hAN hDN
      (fun t ht => (hA 2).2.2 t (hNK ht))
      (fun t ht => (hA 1).2.2 t (hNK ht)) hdim p hpi am4 u6 hcover kS hchain
  let body : Set E := N.space ∩ {z | (1 / 2 : ℝ) ≤ h z}
  let level : Set E := N.space ∩ {z | h z = (1 / 2 : ℝ)}
  let R : Set X := gx '' body
  have ehq : ∀ z ∈ (A 2).vertices,
      ∃ G : Qc X V3,
        MapsTo (fun y => (g y : X)) (K.jZ z).space G.source ∧
        (K.jZ z).n9 (fun y => G (g y)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧
        G.source ⊆ interior C ∩ W ∧
        (G.source ⊆ Lᶜ ∨ ∃ (ell : V3 →L[ℝ] ℝ) (w : V3), ell w = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ ell (G y)) ∧
          ∀ y ∈ G.source, y ∈ frontier L ↔ ell (G y) = 0) := by
    intro z hz
    obtain ⟨G, hsource, aWW, lV, lU, ajQ⟩ := ac6 z hz
    refine ⟨G, hsource, aWW, lV, lU, ?_⟩
    rcases ajQ with aHg | ⟨i, ell, w, _, hw, kF, hfr⟩
    · exact Or.inl aHg
    · exact Or.inr ⟨ell, w, hw, kF, hfr⟩
  obtain ⟨hRc, hRW, aZc, abxr, _, efX⟩ :=
    he.abud (W := W) hLC K N (A 1) hK hNK (hA 1).1
      H g hgc hg F hFc hHF hNs hA1 (A 2).vertices hh ae5
      (by simpa only [j0W] using ehq)
  let ep : Fin 2 → Fin (n + 2) := Fin.cases 0 (fun _ => Fin.last (n + 1))
  let endpoint : Fin 2 → X := Fin.cases (q 0) (fun _ => q 1)
  have hep (i : Fin 2) : p (ep i) = F (endpoint i) := by
    fin_cases i
    · exact hp0
    · exact hp1
  have j6 (i : Fin 2) : endpoint i ∈ S i := by
    fin_cases i
    · exact hzero
    · exact hone
  have hpA (i : Fin 2) : p (ep i) ∈ (A 2).vertices :=
    am4.symm.subset ⟨ep i, rfl⟩
  have hfinite : ((A 2).space ∩ (A 1).space).Finite := by
    rw [kS]
    exact (finite_singleton _).insert _
  have hpD (i : Fin 2) : p (ep i) ∈ (A 1).vertices := by
    have hpDs : p (ep i) ∈ (A 1).space := by
      rw [hep]
      exact hA1.symm.subset ⟨endpoint i, hSL i (j6 i), rfl⟩
    exact (dZA (hA 2).1 (hA 1).1 hfinite
      ((A 2).vertices_subset_space (hpA i)) hpDs).2
  let foot (i : Fin 2) : Set E := c '' ((A 1).m6 {p (ep i)}).space
  let rim (i : Fin 2) : Set E := c ''
    (((N.m6 {p (ep i)}).link (p (ep i))).space ∩
      ((A 1).m6 {p (ep i)}).space)
  let sphere (i : Fin 2) : Set E := F '' S i
  have kmv (i : Fin 2) : foot i ⊆ sphere i := by
    apply (abug he.closed hLC K (A 1) (hA 1).1
      H g hg F hHF hA1 U S hUS hdisjoint (hSL i (j6 i)) (j6 i)
      (hpD i) (hep i) ?_ hmarks).1
    obtain ⟨G, hsource, _, _, _, ajQ⟩ := ac6 _ (hpA i)
    refine ⟨G, ?_, ?_⟩
    · simpa only [j0W] using hsource
    · rcases ajQ with aHg | ⟨j, ell, w, hGU, _, _, _⟩
      · exact Or.inl aHg
      · exact Or.inr ⟨j, hGU⟩
  have aj9 (i : Fin 2) : c8 (ℝ × ℝ) (foot i) (rim i) := by
    apply (a5d _ (hpA i) (hpD i)).2.aqT apZ ?_ hci
    intro z hz
    apply zV (hA 1).1
    exact (A 1).azA.aaN.subset
      (zV ((A 1).bbp {p (ep i)}) hz)
  have lW (i : Fin 2) : rim i = foot i ∩ {z | h z = (1 / 2 : ℝ)} :=
    apy _ (hpA i) (hpD i)
  have kmw : foot 0 ∪ foot 1 = (A 1).space ∩ {z | (1 / 2 : ℝ) ≤ h z} := bnG
  have dfZ (i : Fin 2) : sphere i ⊆ (A 1).space :=
    (image_mono (hSL i)).trans hA1.symm.subset
  have fhj : Disjoint (sphere 0) (sphere 1) := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hFx⟩ ⟨y, hy, hFy⟩
    have hxy := hFi (dXI 0 hx) (dXI 1 hy) (hFx.trans hFy.symm)
    subst y
    exact disjoint_left.mp (hdisjoint (by decide : (0 : Fin 2) ≠ 1)) hx hy
  have m1K (i : Fin 2) : foot i ⊆ body := by
    intro z hz
    have hzD : z ∈ (A 1).space ∩ {z | (1 / 2 : ℝ) ≤ h z} := by
      apply kmw.subset
      fin_cases i
      · exact Or.inl hz
      · exact Or.inr hz
    exact ⟨zV hDN hzD.1, hzD.2⟩
  have cQX : body ∩ sphere 0 = foot 0 := by
    apply Subset.antisymm
    · intro z hz
      rcases kmw.symm.subset ⟨dfZ 0 hz.2, hz.1.2⟩ with hf | hf
      · exact hf
      · exact False.elim (disjoint_left.mp fhj hz.2 (kmv 1 hf))
    · exact fun _ hz => ⟨m1K 0 hz, kmv 0 hz⟩
  have cQY : body ∩ sphere 1 = foot 1 := by
    apply Subset.antisymm
    · intro z hz
      rcases kmw.symm.subset ⟨dfZ 1 hz.2, hz.1.2⟩ with hf | hf
      · exact False.elim (disjoint_left.mp fhj (kmv 0 hf) hz.2)
      · exact hf
    · exact fun _ hz => ⟨m1K 1 hz, kmv 1 hz⟩
  have abY (i : Fin 2) : (sphere i \ foot i).Nonempty := by
    obtain ⟨x, hxS, hxW⟩ := hout i
    refine ⟨F x, mem_image_of_mem F hxS, ?_⟩
    intro eiJ
    have hxR : x ∈ R := ⟨F x, m1K i eiJ, hgF x (dXI i hxS)⟩
    exact hxW (hRW hxR).2
  have reX (i : Fin 2) :
      ∃ b : sphere i ≃ₜ frontier (aqr 1), b.f8 := by
    obtain ⟨b, hb, _⟩ := (aaW i).rd1 F hFc
      (hFi.mono (dXI i)) akw
    have fq : frontier (Metric.closedBall (0 : V3) 1) = Metric.sphere (0 : V3) 1 :=
      frontier_closedBall _ one_ne_zero
    let d := b.symm.trans (Homeomorph.setCongr fq.symm)
    have hd : d.f8 := by
      obtain ⟨f, hf, aeh⟩ := hb.symm
      exact ⟨f, hf, fun x => aeh x⟩
    exact hd.reY (isCompact_closedBall _ _)
      (convex_closedBall _ _) ⟨0, Metric.ball_subset_interior_closedBall
        (Metric.mem_ball_self zero_lt_one)⟩ (by simp)
  obtain ⟨b0, hb0⟩ := reX 0
  obtain ⟨b1, hb1⟩ := reX 1
  let replacement : Set E :=
    ((sphere 0 ∪ sphere 1) ∩ {z | h z ≤ (1 / 2 : ℝ)}) ∪ level
  let bnq : Set X := gx '' replacement
  have abxt : Nonempty (oG e bnq) :=
    abxu K abw hgi (zV hNK)
      (zV hDN) (dfZ 0) (dfZ 1) b0 hb0 b1 hb1 hball
      (aj9 0) (aj9 1) cQX cQY kmw (lW 0) (lW 1)
      fhj (abY 0) (abY 1)
  have bp7 (x : X) (hx : x ∈ B) : h (F x) < (1 / 2 : ℝ) := by
    apply lt_of_not_ge
    intro tW
    have ag8 := cW.symm.subset (Or.inl hx)
    have hxD : F x ∈ (A 1).space := hA1.symm.subset (mem_image_of_mem F ag8)
    have hxR : x ∈ R :=
      ⟨F x, ⟨zV hDN hxD, tW⟩, hgF x (hBC hx)⟩
    exact disjoint_left.mp hBW hx (hRW hxR).2
  have hsplit : ((A 1).space ∩ {z | h z ≤ (1 / 2 : ℝ)}) ∪ level =
      (F '' B) ∪ replacement := by
    apply Subset.antisymm
    · rintro z (⟨hzD, eiW⟩ | fw4)
      · obtain ⟨x, hx, rfl⟩ := hA1.subset hzD
        rcases cW.subset hx with hxB | hxS
        · exact Or.inl (mem_image_of_mem F hxB)
        · apply Or.inr
          apply Or.inl
          refine ⟨?_, eiW⟩
          rcases hxS with hx0 | hx1
          · exact Or.inl (mem_image_of_mem F hx0)
          · exact Or.inr (mem_image_of_mem F hx1)
      · exact Or.inr (Or.inr fw4)
    · rintro z (⟨x, hxB, rfl⟩ | (⟨hzS, eiW⟩ | fw4))
      · exact Or.inl ⟨hA1.symm.subset
          (mem_image_of_mem F (cW.symm.subset (Or.inl hxB))), (bp7 x hxB).le⟩
      · refine Or.inl ⟨?_, eiW⟩
        exact hzS.elim (fun hz => dfZ 0 hz) (fun hz => dfZ 1 hz)
      · exact Or.inr fw4
  have hgB : gx '' (F '' B) = B := by
    apply Subset.antisymm
    · rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hgF x (hBC hx)]
    · intro x hx
      exact ⟨F x, mem_image_of_mem F hx, hgF x (hBC hx)⟩
  have abxv : frontier (L ∪ R) = B ∪ bnq := by
    change frontier (L ∪ R) = B ∪ (gx '' replacement)
    rw [efX, hsplit, image_union, hgB]
  have iVE : Disjoint B bnq := by
    apply disjoint_left.mpr
    rintro x hxB ⟨z, hz, hgz⟩
    rcases hz with ⟨hzS, _⟩ | fw4
    · rcases hzS with hz0 | hz1
      · obtain ⟨y, hy, rfl⟩ := hz0
        have hyx : y = x := (hgF y (dXI 0 hy)).symm.trans hgz
        exact disjoint_left.mp (hBS 0) hxB (hyx ▸ hy)
      · obtain ⟨y, hy, rfl⟩ := hz1
        have hyx : y = x := (hgF y (dXI 1 hy)).symm.trans hgz
        exact disjoint_left.mp (hBS 1) hxB (hyx ▸ hy)
    · have hxR : x ∈ R := ⟨z, ⟨fw4.1, fw4.2.ge⟩, hgz⟩
      exact disjoint_left.mp hBW hxB (hRW hxR).2
  have abxw : body ⊆ K.space := fun _ hz => zV hNK hz.1
  have beF : IsConnected R := hball.isConnected.image gx
    ((continuous_subtype_val.comp_continuousOn hgc).mono abxw)
  have aph : (L ∩ R).Nonempty := by
    refine ⟨q 0, he.closed.frontier_subset (hSL 0 hzero), ?_⟩
    have aVM : h (p 0) = 1 := (ae5 _ ((hA 2).1 (hpA 0))).1 (hpA 0)
    refine ⟨p 0, ⟨N.vertices_subset_space (hAN (hpA 0)), ?_⟩, ?_⟩
    · change (1 / 2 : ℝ) ≤ h (p 0)
      rw [aVM]
      norm_num
    · rw [hp0]
      exact hgF (q 0) (dXI 0 hzero)
  exact ⟨R, bnq, hRc, beF, fun x hx => (hRW hx).2,
    aZc, abxr, abxt, abxv, iVE, aph⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology unitInterval
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qd U] [Qh ℝ U]
  [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
  [Qd V] [Qh ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qc M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abeZ (step : Step s t)
    (K K₀ K₁ : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    (hK₀ : K₀ ≤ K₁) (hK₁ : K₁ ≤ K)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (face : Finset V) (hsource : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V))
    (Q : Qc t.Carrier E) (B : Qc s.Carrier E)
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz E)
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz E)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hcv : Convex ℝ J.space)
    (hJQ : J.space ⊆ Q.target) (hJB : J.space ⊆ B.target)
    (hfree : ∀ x ∈ convexHull ℝ (face : Set V),
      x ∉ K₀.space → Q (j x) ∈ interior J.space)
    (R wS : Set M) (hF : wS ⊆ frontier R)
    (lU : Q.source ⊆ interior (t.projection ⁻¹' R))
    (A : Set V) (kO : Disjoint Q.source (j '' A))
    (N : K.faces → Set t.Carrier) (hN : ∀ a, IsOpen (N a))
    (alI : ∀ a : K.faces, MapsTo j (convexHull ℝ (a.val : Set V)) (N a)) :
    ∃ (P P₀ : SimplicialComplex ℝ E) (L : K₀.faces → SimplicialComplex ℝ E) (ε : ℝ),
      P.faces.Finite ∧ P₀.faces.Finite ∧ 0 < ε ∧
      P.space = Q '' (j '' K₁.space ∩ Q.source) ∩ J.space ∧
      P₀.space = Q '' (j '' K₀.space ∩ Q.source) ∩ J.space ∧
      (∀ a : K₀.faces, (L a).faces.Finite ∧
        (L a).space = B '' (((step.projection ∘ step.inclusion) ∘ j) ''
          convexHull ℝ (a.val : Set V) ∩ B.source) ∩ J.space ∧
        ∀ b ∈ (L a).faces, b.card ≤ a.val.card) ∧
      ∃ (K' T T₀ : SimplicialComplex ℝ E) (H : aCl J.space P₀.space ε),
        K'.faces.Finite ∧ K'.aqi J ∧ T ≤ K' ∧ T.space = P.space ∧
        T₀ ≤ T ∧ T₀.space = P₀.space ∧
        (∀ a ∈ T.faces, (∀ v ∈ a, v ∈ T₀.vertices) → a ∈ T₀.faces) ∧
        K'.n9 (H.map 1) ∧
        (∃ J' : SimplicialComplex ℝ E, J'.faces.Finite ∧ J'.space = H.map 1 '' P.space) ∧
        (∀ a b, b ∈ T.faces → b ∉ T₀.faces → ∀ c, c ∈ (L a).faces →
          affineSpan ℝ (H.map 1 '' (b : Set E) ∪ (c : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (b : Set E))))
              (convexHull ℝ (c : Set E))) ∧
        ∃ G : I → t.Carrier ≃ₜ t.Carrier,
          Qm (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
          Qm (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u) (Q.symm ∘ H.map u ∘ Q) Q.source) ∧
          (∀ u, EqOn (G u) id (Q.symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id (j '' K₀.space)) ∧
          (∀ u, EqOn (G u) id (j '' A)) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R ∧
            (G u) ⁻¹' (t.projection ⁻¹' wS) = t.projection ⁻¹' wS) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz E) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).symm.toOpenPartialHomeomorph.trans (t.charts l)) ∈
              jz E) ∧
          ∀ u a, MapsTo (G u ∘ j) (convexHull ℝ (a.val : Set V)) (N a) := by
  classical
  let : Finite K.faces := hK.to_subtype
  let D (a : K.faces) := j '' convexHull ℝ (a.val : Set V)
  have hD (a : K.faces) : Qf (D a) :=
    (a.val.finite_toSet.isCompact_convexHull ℝ).image_of_continuousOn
      (hj.continuousOn.mono (K.convexHull_subset_space a.property))
  obtain ⟨ε, hε, aby⟩ := Q.symm.mV4
    (J.adC hJ) hJQ D N hD hN
    (fun a ↦ by rintro _ ⟨x, hx, rfl⟩; exact alI a hx)
  have hp : e5 s.charts
      ((step.projection ∘ step.inclusion) ∘ j) K.space :=
    hj.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ ↦ congrFun (step.ci8 k) x)
  obtain ⟨P, P₀, L, hP, hP₀, hPs, a55, aGq, hPJ, _, hL,
    K', T, T₀, hK', mV5, hT, hTs, hT₀, cK7, kL, H, a18, bUh, bUM⟩ :=
    q7k K K₀ K₁ hK hK₀ hK₁ hj hp face hsource
      Q B hQ hB J hJ hcv hJQ hJB hfree hε
  have eia : t.projection ⁻¹' wS ⊆ frontier (t.projection ⁻¹' R) := by
    rw [t.bNu R]
    exact preimage_mono hF
  obtain ⟨G, hG, apS, hzero, oA, hout, auI, _, _,
    cW, wD, anu, eib⟩ :=
    H.iTO J hJ Q.symm hJQ
      (aGq.trans (hPJ.trans hJQ)) t.charts t.compatible hQ eia (Or.inl lU)
  have hprefix (u : I) : EqOn (G u) id (j '' K₀.space) :=
    Q.symm.mV6 hJQ a55 (auI u) (hout u)
  have ad6 (u : I) : EqOn (G u) id (j '' A) := by
    intro x hx
    apply hout u
    rintro ⟨z, hz, rfl⟩
    exact disjoint_left.mp kO (Q.map_target (hJQ hz)) hx
  refine ⟨P, P₀, L, ε, hP, hP₀, hε, hPs, a55, hL,
    K', T, T₀, H, hK', mV5, hT, hTs, hT₀, cK7, kL, a18, bUh, bUM,
    G, hG, apS, hzero, oA, hout, hprefix, ad6, cW, wD, anu, eib, ?_⟩
  intro u a x hx
  exact aby (H.map u) (G u) (oA u) (hout u)
    (fun z _ ↦ H.small u z) a (mem_image_of_mem j hx)
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod Q I
variable {E : Type*} [Qd E] [Qh ℝ E]
theorem q7g {A S : Set E} (a : Cyl ≃ₜ A) (ha : a.f8)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (haS : ∀ x : Cyl, (a x : E) ∈ S ↔ x.val.2 = σ) :
    ∃ (Z : Set E) (H : Cyl ≃ₜ Z), H.f8 ∧ Z ⊆ A ∧
      (∀ x : Cyl, (H x : E) ∈ S ↔ x.val.2 = 1) ∧
      (∀ y ∈ S, y ∈ Z ↔ y ∈ A) ∧
      (∀ u : Q, (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
        a ⟨(u, 0), u.property, by norm_num, by norm_num⟩) ∧
      ∀ u : Q, (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
        a ⟨(u, σ), u.property, by rcases hσ with rfl | rfl <;> norm_num⟩ := by
  obtain ⟨Z, hZA, H, hH, jU, kF, acR, htop⟩ :=
    abeL a ha σ hσ
  refine ⟨Z, H, hH, hZA, ?_, ?_, acR, htop⟩
  · intro x
    let y := a.symm ⟨H x, hZA (H x).property⟩
    have hy : (a y : E) = H x := congrArg Subtype.val (a.apply_symm_apply _)
    have ht : y.val.2 = σ * (x.val.2 + 1) / 2 := congrArg Prod.snd (jU x)
    rw [← hy, haS, ht]
    rcases hσ with rfl | rfl <;> constructor <;> intro h <;> linarith
  · intro y hy
    refine ⟨fun hz ↦ hZA hz, ?_⟩
    intro hyA
    let x := a.symm ⟨y, hyA⟩
    have hx : (a x : E) = y := congrArg Subtype.val (a.apply_symm_apply _)
    have ht : x.val.2 = σ := (haS x).mp (hx.symm ▸ hy)
    exact hx ▸ (kF x).mpr (by rw [ht]; rcases hσ with rfl | rfl <;> norm_num)
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "Cyl" => Set.prod Q I
variable {E : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
theorem abeM {A S B : Set E}
    (a : Cyl ≃ₜ A) (c : Cyl ≃ₜ S) (b : Cyl ≃ₜ B)
    (ha : a.f8) (hc : c.f8) (hb : b.f8)
    (hdis : Disjoint A B)
    (hac : ∀ x : Cyl, (a x : E) ∈ S ↔ x.val.2 = 1)
    (hca : ∀ x : Cyl, (c x : E) ∈ A ↔ x.val.2 = -1)
    (hcb : ∀ x : Cyl, (c x : E) ∈ B ↔ x.val.2 = 1)
    (hbc : ∀ x : Cyl, (b x : E) ∈ S ↔ x.val.2 = -1) :
    ∃ (H : Cyl ≃ₜ ((A ∪ S) ∪ B : Set E)) (q : Q ≃ₜ Q),
      H.f8 ∧ q.f8 ∧
      (∀ u : Q, (H ⟨(u, -1), u.property, le_rfl, by norm_num⟩ : E) =
        a ⟨(u, -1), u.property, le_rfl, by norm_num⟩) ∧
      ∀ u : Q, (H ⟨(u, 1), u.property, by norm_num, le_rfl⟩ : E) =
        b ⟨(q u, 1), (q u).property, by norm_num, le_rfl⟩ := by
  obtain ⟨G, q, hG, _, hGa, hGc⟩ := q7e a c ha hc hac hca
  obtain ⟨R, g, _, hRS, hgv, hgmem⟩ :=
    kj2 c hc ⟨1, by norm_num⟩
  have dGK (y : E) (hy : y ∈ A ∪ S) : y ∈ B ↔ y ∈ R := by
    constructor
    · intro hyB
      have hyS : y ∈ S := hy.resolve_left (fun hyA ↦ Set.disjoint_left.mp hdis hyA hyB)
      let x := c.symm ⟨y, hyS⟩
      have hx : (c x : E) = y := congrArg Subtype.val (c.apply_symm_apply _)
      exact hx ▸ (hgmem x).mpr ((hcb x).mp (hx.symm ▸ hyB))
    · intro hyR
      let x := c.symm ⟨y, hRS hyR⟩
      have hx : (c x : E) = y := congrArg Subtype.val (c.apply_symm_apply _)
      exact hx ▸ (hcb x).mpr ((hgmem x).mp (hx.symm ▸ hyR))
  have duu (u : Q) :
      (G ⟨(u, (1 : ℝ)), u.property, by norm_num, le_rfl⟩ : E) = (q.trans g) u :=
    (hGc                                u).trans (hgv (q u)).symm
  have hGB (x : Cyl) : (G x : E) ∈ B ↔ x.val.2 = 1 :=
    (dGK (G x) (G x).property).trans
      (mV0 G (q.trans g) ⟨1, by norm_num⟩ duu x)
  have hBG (x : Cyl) : (b x : E) ∈ A ∪ S ↔ x.val.2 = -1 := by
    constructor
    · intro hx
      apply (hbc x).mp
      exact hx.resolve_left (fun hA ↦ Set.disjoint_left.mp hdis hA (b x).property)
    · intro hx
      exact Or.inr ((hbc x).mpr hx)
  obtain ⟨H, r, hH, hr, hHG, hHb⟩ := q7e G b hG hb hGB hBG
  exact ⟨H, r, hH, hr, fun u ↦ (hHG u).trans (hGa u), hHb⟩
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Cyl" => Set.prod (sphere (0 : V2) 1) (Icc (-1 : ℝ) 1)
theorem mT1 {L d : ℝ}
    (hd : 0 < d) (oT : 2 * d < L) :
    ∃ H : Cyl ≃ₜ m9 L d, H.f8 ∧
      (∀ z : Cyl, (z : V2 × ℝ).2 = -1 ↔ depth L (H z : P2) = -d) ∧
      (∀ z : Cyl, (z : V2 × ℝ).2 = 1 ↔ depth L (H z : P2) = d) := by
  have hsub : aeD L d ⊆ interior (aeD L (-d)) := by
    intro p hp
    rw [bgn]
    have hh := (a0d L d p).mp hp
    linarith
  have hset : aeD L (-d) \ interior (aeD L d) =
      m9 L d := by
    ext p
    rw [mem_sdiff, a0d, bgn,
      arO, mem_Icc]
    exact and_congr_right (fun _ ↦ not_lt)
  obtain ⟨A, hA, hAo, hAi⟩ := dYu
    (brN oT)
    (brN (L := L) (u := -d) (by linarith))
    hsub (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨C, hC, hCv⟩ := egG
  let H := C.symm.trans (A.trans (Homeomorph.setCongr hset))
  have ju (z : Cyl) : (z : V2 × ℝ).2 = depth 8 (C.symm z : P2) := by
    simpa only [C.apply_symm_apply] using hCv (C.symm z)
  refine ⟨H, hC.symm.trans (hA.setCongr rfl hset), ?_, ?_⟩
  · intro z
    rw [ju]
    exact (hAo (C.symm z)).trans (bey L (-d) _)
  · intro z
    rw [ju]
    exact (hAi (C.symm z)).trans (bey L d _)
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.Annuli
local notation "V2" => (Fin 2 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Cyl" => (Set.prod Q J : Set E)
local notation "Left" => (Set.prod Q (Icc (-1 : ℝ) (-(1 / 2 : ℝ))) : Set E)
local notation "Middle" => (Set.prod Q (Icc (-(1 / 2 : ℝ)) 0) : Set E)
local notation "Right" => (Set.prod Q (Icc (0 : ℝ) 1) : Set E)
theorem abb9
    {F X ι : Type*} [Qd F] [Qh ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qc X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (f₀ f₁ f₂ : E → X)
    (hf₀ : e5 e f₀ Cyl)
    (hf₁ : e5 e f₁ Cyl)
    (hf₂ : e5 e f₂ Cyl)
    (q₀ q₁ : Q ≃ₜ Q) (hq₀ : q₀.f8) (hq₁ : q₁.f8)
    (dI1 : ∀ u : Q, f₀ (u, 1) = f₁ (q₀ u, -1))
    (dI2 : ∀ u : Q, f₁ (u, 1) = f₂ (q₁ u, -1)) :
    ∃ (g : E → X) (j₀ : Cyl ≃ₜ Left) (j₁ : Cyl ≃ₜ Middle)
      (j₂ : Cyl ≃ₜ Right),
      e5 e g Cyl ∧ j₀.f8 ∧ j₁.f8 ∧ j₂.f8 ∧
      (∀ x : Cyl, (j₀ x).val = (x.val.1, (x.val.2 - 3) / 4)) ∧
      (∀ x : Cyl, (j₁ x).val =
        ((q₀.symm ⟨x.val.1, x.property.1⟩ : V2), (x.val.2 - 1) / 4)) ∧
      (∀ x : Cyl, (j₂ x).val =
        (((q₀.trans q₁).symm ⟨x.val.1, x.property.1⟩ : V2), (x.val.2 + 1) / 2)) ∧
      (∀ x : Cyl, g (j₀ x) = f₀ x) ∧
      (∀ x : Cyl, g (j₁ x) = f₁ x) ∧
      (∀ x : Cyl, g (j₂ x) = f₂ x) ∧
      (∀ u : Q, g (u, -1) = f₀ (u, -1)) ∧
      (∀ u : Q, g (u, 1) = f₂ (q₁ (q₀ u), 1)) ∧
      g '' Cyl = (f₀ '' Cyl ∪ f₁ '' Cyl) ∪ f₂ '' Cyl := by
  obtain ⟨a, l₀, r₀, ha, _, _, hl₀, hr₀, hal, har, ha0, ha1, aM5, _⟩ :=
    q5A e lV f₀ f₁ hf₀ hf₁ q₀ hq₀ dI1
  have ajN (u : Q) : a (u, 1) = f₂ ((q₀.trans q₁) u, -1) :=
    (ha1 u).trans (dI2 (q₀ u))
  obtain ⟨g, l₁, r₁, hg, _, abca, hl₁, hr₁, hgl, hgr,
    hg0, hg1, ax9, _⟩ :=
    q5A e lV a f₂ ha hf₂
      (q₀.trans q₁) (hq₀.trans hq₁) ajN
  obtain ⟨j₀, hj₀, hj₀v⟩ := kjn (Homeomorph.refl Q)
    q5B (-1) (-(1 / 2 : ℝ)) (by norm_num)
  obtain ⟨j₁, hj₁, hj₁v⟩ := kjn q₀.symm hq₀.symm
    (-(1 / 2 : ℝ)) 0 (by norm_num)
  have hv₀ (x : Cyl) : (j₀ x).val = (x.val.1, (x.val.2 - 3) / 4) := by
    rw [hj₀v]
    apply Prod.ext
    · rfl
    · dsimp
      ring
  have hv₁ (x : Cyl) : (j₁ x).val =
      ((q₀.symm ⟨x.val.1, x.property.1⟩ : V2), (x.val.2 - 1) / 4) := by
    rw [hj₁v]
    apply Prod.ext
    · rfl
    · dsimp
      ring
  have hleft (x : Cyl) : (l₀ x : E) ∈ Cyl :=
    ⟨(l₀ x).property.1, (l₀ x).property.2.1, le_trans (l₀ x).property.2.2 (by norm_num)⟩
  have hright (x : Cyl) : (r₀ x : E) ∈ Cyl :=
    ⟨(r₀ x).property.1, le_trans (by norm_num) (r₀ x).property.2.1, (r₀ x).property.2.2⟩
  have abce (x : Cyl) : (j₀ x : E) = l₁ ⟨l₀ x, hleft x⟩ := by
    rw [hv₀, hl₁, hl₀]
    apply Prod.ext
    · rfl
    · dsimp
      ring
  have abcf (x : Cyl) : (j₁ x : E) = l₁ ⟨r₀ x, hright x⟩ := by
    rw [hv₁, hl₁, hr₀]
    apply Prod.ext
    · rfl
    · dsimp
      ring
  refine ⟨g, j₀, j₁, r₁, hg, hj₀, hj₁, abca, hv₀, hv₁, hr₁, ?_, ?_, hgr,
    ?_, hg1, ?_⟩
  · intro x
    rw [abce, hgl]
    exact hal x
  · intro x
    rw [abcf, hgl]
    exact har x
  · intro u
    exact (hg0 u).trans (ha0 u)
  · exact ax9.trans (congrArg (fun T : Set X ↦ T ∪ f₂ '' Cyl) aM5)
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex AbstractSimplicialComplex
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aa8e
    {E : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] (A L : SimplicialComplex ℝ E) [Fintype A.faces] [Fintype L.faces]
    (hLA : L ≤ A)
    (hpure : ∀ s ∈ A.faces, ∃ t ∈ A.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (kL : ∀ t ∈ A.faces, (∀ v ∈ t, v ∈ L.vertices) → t ∈ L.faces)
    (aIs : ∀ s ∈ L.faces, s.card ≤ 2)
    (number : E → ℕ) (sign : Finset E → ZMod 2) (aBt : InjOn number A.vertices)
    (hcancel : ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    (v : E) (p : Bool → E) (hvp : ∀ j, v ≠ p j) (hpne : p false ≠ p true)
    (u6 : ∀ j, ({v, p j} : Finset E) ∈ L.faces)
    (ace : IsConnected (A.link v).space)
    (aJ2 : ∀ s ∈ L.faces, v ∈ s → s.card = 2 →
      s = {v, p false} ∨ s = {v, p true})
    (t : Bool → Bool → Finset E)
    (ht : ∀ j b, t j b ∈ A.faces ∧ (t j b).card = 3 ∧ ({v, p j} : Finset E) ⊆ t j b)
    (eDa : ∀ j u, u ∈ A.faces → u.card = 3 → ({v, p j} : Finset E) ⊆ u →
      u = t j false ∨ u = t j true)
    (gUn : ∀ j b, sign (t j b) + aSr number (t j b)
      (if j then v else p false) (if j then p true else v) = if b then 1 else 0)
    (J : ∀ j, alP 0 ≃ₜ (A.m6 {v, p j}).space)
    (r : ∀ j b, afy 0 b ≃ₜ
      segment ℝ (({v, p j} : Finset E).centroid ℝ id) ((t j b).centroid ℝ id))
    (hr : ∀ j b, (r j b).f8)
    (hJr : ∀ j b (x : afy 0 b),
      (J j ⟨x, by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = r j b x)
    (hrm : ∀ j b, (r j b ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) =
      ({v, p j} : Finset E).centroid ℝ id)
    (hrc : ∀ j b, (r j b ⟨aoj 0 b, right_mem_segment ℝ _ _⟩ : E) =
      (t j b).centroid ℝ id) :
    ∃ H : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ (A.m6 {v}).space,
      H.f8 ∧
      (∀ j (x : alP 0),
        (H ⟨(x, if j then 1 else 0), x.property, by cases j <;> simp⟩ : E) = J j x) ∧
      ∀ x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1),
        (H x : E) ∈ L.space ↔ x.val.1 = (0, 0) := by
  classical
  let s := fun j => ({v, p j} : Finset E)
  let V := (A.m6 {v}).space
  let Z := V ∩ L.space
  let m := fun j => (s j).centroid ℝ id
  let c := fun j b => (t j b).centroid ℝ id
  let D := fun j b => segment ℝ (m j) (c j b)
  obtain ⟨hm, hZ, U, F, hU, hF, hZU, _, _, hFU, hFI, hDU⟩ :=
    aa8f A L hLA hpure k9 kL aIs
      number sign aBt hcancel v p hvp hpne u6 ace aJ2 t ht eDa gUn
  obtain ⟨z, hz, hz0, hz1⟩ := hZ.aDH hm
  have hmc (j b : Bool) : m j ≠ c j b := by
    intro h
    have he := congrArg Subtype.val (A.aGt
      (a₁ := ⟨s j, hLA (u6 j)⟩) (a₂ := ⟨t j b, (ht j b).1⟩) h)
    have hsize := congrArg Finset.card he
    rw [Finset.card_pair (hvp j), (ht j b).2.1] at hsize
    omega
  have hD (j b : Bool) : c8 ℝ (D j b) {m j, c j b} := by
    have h := bNe (show (0 : ℝ) < 1 from zero_lt_one)
      (ContinuousAffineMap.lineMap (m j) (c j b)) (AffineMap.lineMap_injective ℝ (hmc j b)).injOn
    simpa only [D, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero,
      AffineMap.lineMap_apply_one, ← segment_eq_image_lineMap] using h
  have hDJ (j b : Bool) : D j b ⊆ (A.m6 (s j)).space := by
    intro y hy
    let x := (r j b).symm ⟨y, hy⟩
    have hx : (J j ⟨x, by cases b; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = y :=
      (hJr                 j b x).trans (congrArg Subtype.val ((r j b).apply_symm_apply _))
    exact hx ▸ (J j ⟨x, by cases b; exact Or.inl x.property; exact Or.inr x.property⟩).property
  have hsne : s false ≠ s true := by
    intro he
    have hp : p false ∈ s true := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hp with h | h
    · exact hvp false h.symm
    · exact hpne (Finset.mem_singleton.mp h)
  have hdis := q3y A L kL aIs
    (u6 false) (u6 true) (Finset.card_pair (hvp false)) (Finset.card_pair (hvp true)) hsne
  have bc2 (b : Bool) : Disjoint (D false b) (D true b) := hdis.mono (hDJ false b) (hDJ true b)
  obtain ⟨H, hH, _, hHE, hHZ, _⟩ := aa8g
    V Z F U D m c hF hZ hU hZU hD hDU hm hmc bc2 hFU hFI z hz hz0 hz1 r hr hrm hrc
  refine ⟨H, hH, ?_, ?_⟩
  · intro j x
    rcases x.property with hx | hx
    · exact (hHE j false ⟨x, hx⟩).trans (hJr j false ⟨x, hx⟩).symm
    · exact (hHE j true ⟨x, hx⟩).trans (hJr j true ⟨x, hx⟩).symm
  · intro x
    exact (show (H x : E) ∈ L.space ↔ (H x : E) ∈ Z from
      (and_iff_right (H x).property).symm).trans (hHZ x)
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
theorem bG8.aa4W
    {F X ι I : Type*} [Qd F] [Qh ℝ F]
    [Qb X] [Finite I] {e : ι → Qc X F}
    {f : V2 → X} {Z : Set X} {base : Z} {H : Subgroup (Jd Z base)}
    {c : Bool → P2 → V2} {τ : C3 → X}
    {D : cEH f Z base H c τ (1 / 4)}
    (P : bG8 e D)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hcQ : ∀ i p, p ∈ source → (c i p ∈ Q2 ↔ p.1 = 0 ∨ p.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (U : I → Set V2) (mate : I → I)
    (ae4 : aac f D2 → aac f D2)
    (hcover : ⋃ i, U i = aac f D2)
    (hcompact : ∀ i, Qf (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (bYS : ∀ x : aac f D2, f x = f (ae4 x))
    (hne : ∀ x : aac f D2, (x : V2) ≠ ae4 x)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (avi : ∀ (i : I) (x : aac f D2),
      (x : V2) ∈ U i → (ae4 x : V2) ∈ U (mate i))
    (a b : I) (ha : U a = c false '' arm 0) (hb : U b = c true '' arm 0) :
    (aQS P.gU D2 Q2 < aQS f D2 Q2 ∧
      aTY P.gU D2 Q2 ≤ aTY f D2 Q2) ∧
    (aQS P.gV D2 Q2 < aQS f D2 Q2 ∧
      aTY P.gV D2 Q2 ≤ aTY f D2 Q2) := by
  obtain ⟨iRD, iRE, hiQ, eB8, fu6⟩ := D.q16
    hci hcS hcQ hdisj hτ kL h0 h1 U a b hcover hconn hpairwise ha hb
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  have hcount (g : V2 → X) (K : Set V2) (j : K → V2)
      (facts : bnA f g K j)
      (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) (hnot : ¬ U a ⊆ K) :
      aQS g D2 Q2 < aQS f D2 Q2 ∧
        aTY g D2 Q2 ≤ aTY f D2 Q2 := by
    exact mRu U mate ae4 rfl hcover
      hcompact hconn hpairwise bYS hne hunique avi facts.bur oL j
      facts.injective facts.continuous facts.fu7 facts.boundary a hiQ hnot
  exact ⟨hcount P.gU _ P.fu8 c5i iRD eB8,
    hcount P.gV _ P.fu9 cVW iRE fu6⟩
end PoincareMT.aY.dO.aef
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
variable {F X ι : Type*} [Qd F] [Qh ℝ F] [Qb X]
  {e : ι → Qc X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (Jd Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : cEH f Z base G c τ (1 / 4)}
theorem bG8.kh2
    (P : bG8 e D) :
    P.gU '' D2 ⊆ f '' D2 ∪ τ '' iG ∧ P.gV '' D2 ⊆ f '' D2 ∪ τ '' iG := by
  have hAS : D.A ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inl hx)))
  have hMS : D.M ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inl (Or.inr hx)))
  have hCS : D.C ⊆ D2 := fun x hx ↦ D.cover.subset (Or.inl (Or.inr hx))
  have bxN (a9D positive : Bool) :
      (τ ∘ aBL D.s0 D.s1) ''
        (resolutionMap (1 / 4) a9D positive '' source) ⊆ f '' D2 ∪ τ '' iG := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    apply Or.inr
    exact ⟨aBL D.s0 D.s1 (resolutionMap (1 / 4) a9D positive x),
      (brR D.s0 D.s1 _).mpr
        (gTY (by norm_num) a9D positive hx), rfl⟩
  constructor
  · rw [P.q17]
    exact union_subset (union_subset ((image_mono hAS).trans subset_union_left)
      (bxN false true)) ((image_mono hCS).trans subset_union_left)
  · rw [P.q18]
    exact union_subset (union_subset (union_subset (union_subset
      ((image_mono hAS).trans subset_union_left) (bxN true false))
      ((image_mono hMS).trans subset_union_left)) (bxN true true))
      ((image_mono hCS).trans subset_union_left)
theorem bG8.aa4X
    (P : bG8 e D) {R : Set X}
    (hfR : MapsTo f D2 R) (hτR : MapsTo τ iG R)
    (f8S : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (iRF : ∀ z ∈ iG, τ z ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1)
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (hτZ : ∀ z ∈ iG, τ z ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) :
    MapsTo P.gU D2 R ∧ MapsTo P.gV D2 R ∧
      (∀ x ∈ D2, P.gU x ∈ frontier R ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, P.gV x ∈ frontier R ↔ x ∈ Q2) := by
  have agh (y : X) (hy : y ∈ f '' D2 ∪ τ '' iG) :
      y ∈ R ∧ (y ∈ frontier R ↔ y ∈ Z) := by
    rcases hy with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨hfR hx, (f8S x hx).trans (hfZ x hx).symm⟩
    · exact ⟨hτR hz, (iRF z hz).trans (hτZ z hz).symm⟩
  have hU (x : V2) (hx : x ∈ D2) :=
    agh (P.gU x) (P.kh2.1 ⟨x, hx, rfl⟩)
  have hV (x : V2) (hx : x ∈ D2) :=
    agh (P.gV x) (P.kh2.2 ⟨x, hx, rfl⟩)
  exact ⟨fun x hx ↦ (hU x hx).1, fun x hx ↦ (hV x hx).1,
    fun x hx ↦ (hU x hx).2.trans (P.kh3 x hx),
    fun x hx ↦ (hV x hx).2.trans (P.kh4 x hx)⟩
theorem bnA.mRv
    {Y : Type*} {f g : V2 → Y} {S : Set V2} {j : S → V2}
    (facts : bnA f g S j)
    (hold : ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      f x = f y → f x = f z → x ≠ y → x ≠ z → y = z) :
    ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      g x = g y → g x = g z → x ≠ y → x ≠ z → y = z := by
  intro x hx y hy z hz hxy hxz gvd mRw
  have hxy' : (x, y) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hy, hxy, gvd⟩
  have hxz' : (x, z) ∈
      {v : V2 × V2 | v.1 ∈ D2 ∧ v.2 ∈ D2 ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} :=
    ⟨hx, hz, hxz, mRw⟩
  rw [facts.fva] at hxy' hxz'
  obtain ⟨⟨a, b⟩, ⟨hab, hnab⟩, q19⟩ := hxy'
  obtain ⟨⟨a', d⟩, ⟨had, e2u⟩, q2a⟩ := hxz'
  have hja : j a = x := congrArg Prod.fst q19
  have hjb : j b = y := congrArg Prod.snd q19
  have hja' : j a' = x := congrArg Prod.fst q2a
  have hjd : j d = z := congrArg Prod.snd q2a
  have haa : a' = a := facts.injective (hja'.trans hja.symm)
  subst a'
  have hbd : (b : V2) = d := hold a (facts.bur a.property)
    b (facts.bur b.property) d (facts.bur d.property) hab had hnab e2u
  exact hjb.symm.trans ((congrArg j (Subtype.ext hbd)).trans hjd)
theorem bG8.aa4Z
    (P : bG8 e D)
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2)
    (ae4 : aac f D2 → aac f D2)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2)) :
    (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      P.gU x = P.gU y → P.gU x = P.gU z → x ≠ y → x ≠ z → y = z) ∧
    (∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      P.gV x = P.gV y → P.gV x = P.gV z → x ≠ y → x ≠ z → y = z) := by
  have hold : ∀ x ∈ D2, ∀ y ∈ D2, ∀ z ∈ D2,
      f x = f y → f x = f z → x ≠ y → x ≠ z → y = z := by
    intro x hx y hy z hz hxy hxz gvd mRw
    let x' : aac f D2 := ⟨x, hx, y, hy, hxy, gvd⟩
    exact (hunique x' y hy hxy gvd).trans (hunique x' z hz hxz mRw).symm
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  exact ⟨c5i.mRv hold, cVW.mRv hold⟩
end PoincareMT.aY.dO.aef
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aa3r
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {N : Set X} {j : V2 → X}
    (hN : Qf N) (he : j3 e N)
    (hj : e5 e j D)
    (bQV : Topology.IsEmbedding (fun x : D => j x))
    (hjB : MapsTo j D (frontier N)) :
    ∃ k : V2 → X, e5 e k D ∧
      Topology.IsEmbedding (fun x : D => k x) ∧ MapsTo k D N ∧
      EqOn k j Q ∧ ∀ x : D, k x ∈ frontier N ↔ (x : V2) ∈ Q := by
  have bg0 : N.Nonempty :=
    ⟨j 0, he.closed.frontier_subset (hjB (mem_closedBall_self zero_le_one))⟩
  have hne : (interior N).Nonempty := closure_nonempty_iff.mp
    (he.aJn.symm ▸ bg0)
  obtain ⟨B, _, hBN, ⟨b⟩⟩ := he.iRl hne
  obtain ⟨s, L, HB, c, hL, hc, hi, lU, hbase, kZ, _⟩ :=
    gQ6 hN he (hBN.trans interior_subset) b
      isOpen_univ (fun _ _ => mem_univ _)
  exact aa3s he.compatible hj bQV hjB
    L hL HB c hc hi lU hbase kZ
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abls
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (v : (M arc).vertices) (bc5 : (g v : X) ∉ frontier R)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (s : Bool → Finset E) (hs : ∀ j, s j ∈ (M arc).faces)
    (hcard : ∀ j, (s j).card = 2) (hvs : ∀ j, (v : E) ∈ s j)
    (hdisj : Disjoint (K.m6 (s false)).space
      (K.m6 (s true)).space)
    (G : ∀ j, oN ≃ₜ (K.m6 (s j)).space)
    (hG : ∀ j, (G j).f8) (eta : Bool → Fin 2 → Bool)
    (hQ : ∀ j eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G j x : E) ∈ a8p (K.m6 (s j)).space
          (fun i z => B v (g z) i.castSucc) (eta j) eps delta)
    (hcenter : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) =
        (s j).centroid ℝ id)
    {eiG : Set E} (aGs : Icc (0 : ℝ) 1 ≃ₜ eiG) (bNg : aGs.f8)
    (gaE : (K.m6 {(v : E)}).space ∩ (M arc).space ⊆ eiG) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let face := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
    let aligned := fun j => (azU (eta j)).trans (G j)
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (a06 : Bool),
      let index := fun j : Bool => if a06 then !j else j
      ∃ aQT : ∀ i sign,
          ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        (∀ i sign, (aQT i sign).f8) ∧
        (∀ i sign (t : Icc (α : ℝ) (β : ℝ)),
          (aQT i sign ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            aGs ⟨t, hsub t.property⟩) ∧
        ∀ signs : Fin 2 → Bool,
          let ab0 := D.space ∩ {z | ∀ i : Fin 2,
            if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
          let boundary := {z | z ∈ ab0 ∧
            (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
          ∃ map : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ ab0,
            map.f8 ∧
            (∀ i (x : ↥(afy i (signs i.rev) ×ˢ Icc (α : ℝ) (β : ℝ))),
              (map ⟨x, c5u signs i x.property.1, x.property.2⟩ : E) =
                aQT i (signs i.rev) x) ∧
            (∀ j (x : ahI (signs 0) (signs 1)),
              (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
                by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
                  aligned (index j) ⟨x, mem_iUnion.mpr
                    ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩) ∧
            (∀ t : Icc (α : ℝ) (β : ℝ),
              (map ⟨((0, 0), t), c5u signs 0
                (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
            ∀ x : ↥(ahI (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)),
              (x : P2 × ℝ) ∈
                (bU5 (signs 0) (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ)) ∪
                  cMx (signs 0) (signs 1) α β ↔ (map x : E) ∈ boundary := by
  classical
  dsimp only
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  let Z := V.space ∩ (M arc).space
  let J := fun j => (K.m6 (s j)).space
  let c := fun (i : Fin 2) z => B v (g z) i.castSucc
  let face := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B v (g z) i.rev.castSucc else B v (g z) i.rev.castSucc ≤ 0}
  let aligned := fun j => (azU (eta j)).trans (G j)
  obtain ⟨α, β, hlt, hsub, axis, a06, mFN, eDL, horder, dBV⟩ :=
    ablt hAC hAR S K H g hg abw M hMK
      reg fr arc sheet hreg hfr afn aer v (B v) (hB v).1 (hB v).2.1 (hB v).2.2.1
      (hB v).2.2.2 wD bc5 s hs hcard hvs hdisj G hG eta hQ hcenter aGs bNg gaE
  let index := fun j : Bool => if a06 then !j else j
  choose aQT dhc aIK aFL cV8 dJd using dBV
  have gVN (j : Bool) : (aligned j).f8 :=
    kkW (hG j) (eta j)
  have kkX (j : Bool) := mYs (J j) c (eta j) (G j) (hQ j)
  obtain ⟨jU, afzN⟩ := gaF S K
    (fun z => (g z : X)) M hMK reg arc sheet hreg afn aer v (B v)
    (hB v).1 (hB v).2.2.1 (hB v).2.2.2
  obtain ⟨hD, _, _⟩ := kkV hAC hAR K H g hg abw M hMK
    reg fr arc hreg hfr afn v (B v) (hB v).1 (hB v).2.1 bc5
  have hJD (j : Bool) : J j ⊆ D.space := by
    rw [hD]
    exact zV (K.a04
      (Finset.singleton_subset_iff.mpr (hvs j)))
  refine ⟨α, β, hlt, hsub, a06, aQT, dhc, aIK, ?_⟩
  intro signs
  let cuts := {z | ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  let faces := fun i => face i (signs i.rev)
  let quarters := fun j => J j ∩ cuts
  let boundary := {z | z ∈ D.space ∧ z ∈ cuts ∧
    (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
  have bpD (j : Bool) : ∃ bU6 : ahI (signs 0) (signs 1) ≃ₜ quarters j,
      bU6.f8 ∧ ∀ x : ahI (signs 0) (signs 1),
        (bU6 x : E) = aligned j ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩ := by
    apply iTg (aligned j) (gVN j)
      (signs 0) (signs 1) inter_subset_left
    intro x
    simpa [aligned, a8p, bU7, aCH, quarters,
      cuts, c, Fin.forall_fin_two] using kkX j (signs 0) (signs 1) x
  choose bU6 aMB abR using bpD
  obtain ⟨rim, aSZ, hSub, hOut, dqb, _, aDG, _, eh0⟩ :=
    ablu hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB v bc5 wD s hs hcard hvs hdisj signs
  have hUnion : quarters (index false) ∪ quarters (index true) = quarters false ∪ quarters true := by
    cases a06 <;> simp [index, union_comm]
  have mYt : c8 P2 ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true))) rim := by
    rw [hUnion]
    exact aSZ
  have ablv : (faces 0 ∪ faces 1) ∪ (quarters (index false) ∪ quarters (index true)) ⊆ boundary := by
    rw [hUnion]
    exact hSub
  have ablw : (boundary \ ((faces 0 ∪ faces 1) ∪
      (quarters (index false) ∪ quarters (index true)))).Nonempty := by
    rw [hUnion]
    exact hOut
  have hd : Disjoint (quarters (index false)) (quarters (index true)) := by
    cases a06
    · exact eh0
    · exact eh0.symm
  have hA (x : ↥(afy 0 (signs 1) ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (x : P2 × ℝ).1 = (0, 0) ↔ (aQT 0 (signs 1) x : E) ∈ Z := by
    simpa only [cpF, mem_prod, mem_singleton_iff, x.property.2, and_true]
      using cV8 0 (signs 1) x
  have cJ4 (j : Bool) (i : Fin 2) (x : ahI (signs 0) (signs 1)) :
      (bU6 (index j) x : E) ∈ faces i ↔ (x : P2) ∈ afy i (signs i.rev) := by
    rw [abR]
    let xd : oN := ⟨x, mem_iUnion.mpr ⟨signs 0, mem_iUnion.mpr ⟨signs 1, x.property⟩⟩⟩
    have hzJ := (aligned (index j) xd).property
    have hzD := hJD (index j) hzJ
    have hi : (aligned (index j) xd : E) ∈ faces i ↔
        (aligned (index j) xd : E) ∈ cw3 (J (index j)) c (fun _ => true) i (signs i.rev) := by
      exact ⟨fun h => ⟨hzJ, (jU i _ hzD).mp h.2.1, h.2.2⟩,
        fun h => ⟨hzD, (jU i _ hzD).mpr h.2.1, h.2.2⟩⟩
    exact hi.trans (gUU (J (index j)) c
      (aligned (index j)) (kkX (index j)) i (signs i.rev) xd).symm
  have br1 (i : Fin 2) (j : Bool) (x : afy i (signs i.rev)) :
      (aQT i (signs i.rev) ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
        bU6 (index j) ⟨x, c5u signs i x.property⟩ := by
    rw [abR]
    exact aFL i (signs i.rev) j x
  obtain ⟨map, hmap, bzd, f9q, ecY⟩ := kjy
    signs α β hlt faces (fun j => quarters (index j)) Z _ _ rim dqb mYt ablv ablw
      (fun i => aQT i (signs i.rev)) (fun j => bU6 (index j))
      (fun i => dhc i (signs i.rev)) (fun j => aMB (index j)) aDG hd
      (fun t => (aGs ⟨t, hsub t.property⟩ : E)) hA
      (fun i => aIK i (signs i.rev)) cJ4 br1
  refine ⟨map, hmap, bzd, ?_, ?_, ?_⟩
  · intro j x
    exact (f9q j x).trans (abR (index j) x)
  · intro t
    exact (bzd 0 ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans (aIK 0 (signs 1) t)
  · intro x
    simpa only [mem_setOf_eq, mem_inter_iff, and_assoc] using ecY x
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abmi
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s)
    (wD : (B v).source ⊆ interior R ∨
      (∀ y ∈ (B v).source, y ∈ R ↔ 0 ≤ B v y 2) ∧
      ∀ y ∈ (B v).source, y ∈ frontier R ↔ B v y 2 = 0)
    (bc5 : (g v : X) ∈ frontier R)
    (G : oN ≃ₜ (K.m6 s).space)
    (hG : G.f8) (eta : Fin 2 → Bool)
    (hQ : ∀ eps delta (x : oN),
      (x : P2) ∈ ahI eps delta ↔
        (G x : E) ∈ a8p (K.m6 s).space
          (fun i z => B v (g z) i.castSucc) eta eps delta)
    (hcenter : (G ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = s.centroid ℝ id)
    (aGs : Icc (0 : ℝ) 1 ≃ₜ (M arc).space) (bNg : aGs.f8) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let aligned := (azU eta).trans G
    ∃ (foot : oN ≃ₜ ↥(V.space ∩ (M fr).space))
      (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1) (a06 : Bool),
      let index := fun j : Bool => if a06 then !j else j
      ∃ map : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ D.space,
        foot.f8 ∧ map.f8 ∧
        (∀ j (x : oN),
          (map ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              if index j then (aligned x : E) else (foot x : E)) ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (map ⟨((0, 0), t), axu 0 false
            (left_mem_segment ℝ _ _), t.property⟩ : E) = aGs ⟨t, hsub t.property⟩) ∧
        ∀ eps delta (x : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ))),
          (x : P2 × ℝ).1 ∈ ahI eps delta ↔
            (map x : E) ∈ D.space ∩ {z | ∀ i : Fin 2,
              if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc
                else B v (g z) i.castSucc ≤ 0} := by
  classical
  dsimp only
  let D := (M reg).m6 {(v : E)}
  let J := (K.m6 s).space
  let aligned := (azU eta).trans G
  let zero : oN := ⟨(0, 0),
    axu 0 false (left_mem_segment ℝ _ _)⟩
  have gVN : aligned.f8 := kkW hG eta
  have gaG : (aligned zero : E) = s.centroid ℝ id := by
    have hz : azU eta zero = zero := Subtype.ext (e0i eta)
    change (G (azU eta zero) : E) = _
    rw [hz]
    exact hcenter
  obtain ⟨p, fwr, kk5, abmj, α, β, hlt, hsub, a06,
    aQT, gVS, abmk, abml, abmm, dBV, afzO, aFL, aIK, dJA⟩ :=
    abl6 hAC hAR hAF S K F hF H hH g hg abw M hMK kL
      reg fr arc sheet hreg hfr afn aer B hB s hs hcard v hvs wD bc5 aGs bNg
  let index := fun j : Bool => if a06 then !j else j
  let raH := (azU kk5).trans abmj
  let duG : Bool := !a06
  have gHs : index duG = true := by cases a06 <;> rfl
  let jt : Icc (α : ℝ) (β : ℝ) := ⟨if duG then (β : ℝ) else (α : ℝ),
    by cases duG <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩
  have iVn (x : oN) :
      (gVS ⟨(x, jt), x.property, jt.property⟩ : E) = fwr x := by
    have h := aFL duG x
    change _ = if index duG then _ else _ at h
    simpa only [gHs, ↓reduceIte] using h
  obtain ⟨_, _, _, _, _, _, _, cUm, _⟩ := raI
    hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB s hs hcard
  have lZk : (fwr zero : E) = s.centroid ℝ id := by
    apply cUm.subset
    refine ⟨(fwr zero).property, ?_⟩
    rw [← iVn zero, aIK jt]
    exact (aGs ⟨jt, hsub jt.property⟩).property
  let d : oN ≃ₜ oN := aligned.trans fwr.symm
  have hd : d.f8 := gVN.trans abmk.symm
  have kk6 (x : oN) : fwr (d x) = aligned x := fwr.apply_symm_apply _
  have abmn : d zero = zero := fwr.injective
    ((kk6 zero).trans (Subtype.ext (gaG.trans lZk.symm)))
  let foot := d.trans raH
  let map := (dJz d α β).trans gVS
  have hmap : map.f8 := (gUT hd hlt).trans abmm
  have bSu : foot.f8 := hd.trans abml
  have dQI (x : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ))) :
      (map x : E) = gVS ⟨(d ⟨(x : P2 × ℝ).1, x.property.1⟩, (x : P2 × ℝ).2),
        (d _).property, x.property.2⟩ := rfl
  refine ⟨foot, α, β, hlt, hsub, a06, map, bSu, hmap, ?_, ?_, ?_⟩
  · intro j x
    rw [dQI, aFL]
    change (if index j then (fwr (d x) : E) else (raH (d x) : E)) = _
    rw [kk6]
    rfl
  · intro t
    have hp := raJ d α β abmn t
    change (gVS (dJz d α β _) : E) = _
    rw [hp]
    exact aIK t
  · intro eps delta x
    let gVT := aCH (kk5 0) eps
    let gVU := aCH (kk5 1) delta
    let cuts := {z | ∀ i : Fin 2,
      if (![eps, delta] i) then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    have abmo : {z | ∀ i : Fin 2,
        if aCH (kk5 i) (![gVT, gVU] i) then
          0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0} = cuts := by
      ext z
      simp [cuts, Fin.forall_fin_two, gVT, gVU]
      intro _
      rfl
    have raK (y : ↥(oN ×ˢ Icc (α : ℝ) (β : ℝ))) :
        (y : P2 × ℝ).1 ∈ ahI gVT gVU ↔ (gVS y : E) ∈ D.space ∩ cuts := by
      have h := dJA gVT gVU y
      rw [abmo] at h
      exact h
    let xd : oN := ⟨(x : P2 × ℝ).1, x.property.1⟩
    have h6e : (aligned xd : E) ∈ D.space := by
      rw [← kk6, ← iVn]
      exact (gVS _).property
    have raL := raK ⟨(d xd, jt), (d xd).property, jt.property⟩
    rw [iVn, kk6] at raL
    have raM := mYs J
      (fun i z => B v (g z) i.castSucc) eta G hQ eps delta xd
    have abmp : (xd : P2) ∈ ahI eps delta ↔
        (d xd : P2) ∈ ahI gVT gVU := by
      have hNew : (xd : P2) ∈ ahI eps delta ↔ (aligned xd : E) ∈ cuts := by
        constructor
        · intro hx
          have ht := raM.mp hx
          intro i
          fin_cases i
          · exact ht.2.1
          · exact ht.2.2
        · intro hx
          exact raM.mpr ⟨(aligned xd).property, hx 0, hx 1⟩
      have aFd : (d xd : P2) ∈ ahI gVT gVU ↔ (aligned xd : E) ∈ cuts := by
        simpa only [mem_inter_iff, h6e, true_and] using raL
      exact hNew.trans aFd.symm
    exact abmp.trans (raK
      ⟨(d xd, (x : P2 × ℝ).2), (d xd).property, x.property.2⟩)
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
private theorem ablB
    {X : Type*} [Qb X] [T2Space X]
    (Q : Qc X V3) (hzero : (0 : V3) ∈ Q.target) :
    ∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ Convex ℝ J.space ∧
      J.space ⊆ Q.target ∧ (0 : V3) ∈ interior J.space := by
  obtain ⟨a, T, ha, _, hTs, hTQ, _, _⟩ :=
    SimplicialComplex.ef5 Q.open_target hzero
  let p : V3 := fun _ => -a
  let q : V3 := fun _ => a
  have hp : p ∈ closedBall (0 : V3) (3 * a) := by
    simp only [mem_closedBall, dist_zero_right, p, pi_norm_const, Real.norm_eq_abs, abs_neg]
    rw [abs_of_pos ha]
    linarith
  have hq : q ∈ closedBall (0 : V3) (3 * a) := by
    simpa only [p, q, mem_closedBall, dist_zero_right, pi_norm_const,
      Real.norm_eq_abs, abs_neg] using hp
  have w8 (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
      AffineMap.lineMap p q v ∈ Q.target := by
    apply hTQ
    rw [hTs]
    exact (convex_closedBall (0 : V3) (3 * a)).segment_subset hp hq
      (lineMap_mem_segment ℝ p q hv)
  have hpq : p ≠ q := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change -a = a at he
    linarith
  have hp0 : p ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change -a = 0 at he
    linarith
  have hq0 : q ≠ 0 := by
    intro h
    have he := congrFun h (0 : Fin 3)
    change a = 0 at he
    exact ha.ne' he
  have hpQ : p ∈ Q.target := by simpa using w8 0 (by simp)
  have hqQ : q ∈ Q.target := by simpa using w8 1 (by simp)
  have ablC : Q.symm p ∉ ({Q.symm 0} : Set X) :=
    fun h => hp0 (Q.symm.injOn hpQ hzero h)
  have ablD : Q.symm q ∉ ({Q.symm 0} : Set X) :=
    fun h => hq0 (Q.symm.injOn hqQ hzero h)
  obtain ⟨_, _, _, _, J, _, _, _, _, _, hJ, _, hcv, hJQ, _, kS, _, _, _⟩ :=
    PoincareMT.aY.kdc (by simp) Q
      isClosed_singleton Q.open_source p q hpq w8 ablC ablD
      (fun v hv => Q.map_target (w8 v ⟨hv.1.le, hv.2.le⟩))
  have hmid : AffineMap.lineMap p q (1 / 2 : ℝ) = 0 := by
    rw [AffineMap.lineMap_apply_module]
    ext i
    change (1 - (1 / 2 : ℝ)) * (-a) + (1 / 2 : ℝ) * a = 0
    ring
  refine ⟨J, hJ, hcv, hJQ, ?_⟩
  have h := (kS (1 / 2) (by norm_num) (by rw [hmid]; rfl)).2
  simpa only [hmid] using h
private theorem ablE
    (J P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (hzero : (0 : V3) ∈ interior J.space) :
    ∃ (ρ : ℝ) (P₀ : SimplicialComplex ℝ V3), 0 < ρ ∧
      ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧ P₀.faces.Finite ∧
      P₀.space = P.space \ ball (0 : V3) ρ ∧
      P.space ∩ frontier J.space ⊆ P₀.space := by
  classical
  obtain ⟨r₀, hr₀, dUq⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hzero
  let ρ := r₀ / 2
  have hρ : 0 < ρ := half_pos hr₀
  have hclosed : closedBall (0 : V3) ρ ⊆ interior J.space :=
    (closedBall_subset_ball (half_lt_self hr₀)).trans dUq
  have hball : ball (0 : V3) ρ ⊆ interior J.space := ball_subset_closedBall.trans hclosed
  let A (i : Fin 3 × Bool) : V3 →ᵃ[ℝ] ℝ :=
    if i.2 then AffineMap.const ℝ V3 ρ - (LinearMap.proj i.1).toAffineMap
    else AffineMap.const ℝ V3 ρ + (LinearMap.proj i.1).toAffineMap
  choose L hL hLs using fun i : Fin 3 × Bool =>
    P.bKa hP {A i}
  obtain ⟨P₀, hP₀, a55, _⟩ := SimplicialComplex.bcW L hL
  have oD : P₀.space = P.space \ ball (0 : V3) ρ := by
    rw [a55]
    ext x
    simp only [mem_iUnion, hLs, mem_inter_iff, mem_ofPred_eq,
      Finset.mem_singleton, forall_eq, mem_sdiff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨i, b⟩, hxP, hxA⟩
      refine ⟨hxP, fun hxnorm => ?_⟩
      have hi := (pi_norm_lt_iff hρ).mp hxnorm i
      rw [Real.norm_eq_abs, abs_lt] at hi
      cases b with
      | false =>
        have hxa : ρ + x i ≤ 0 := by
          simpa only [A, Bool.false_eq_true, if_false, AffineMap.coe_add, Pi.add_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
      | true =>
        have hxa : ρ - x i ≤ 0 := by
          simpa only [A, if_true, AffineMap.coe_sub, Pi.sub_apply,
            AffineMap.const_apply, LinearMap.coe_toAffineMap, LinearMap.proj_apply] using hxA
        linarith
    · rintro ⟨hxP, hxnorm⟩
      have hn : ¬ ∀ i : Fin 3, ‖x i‖ < ρ :=
        fun h => hxnorm ((pi_norm_lt_iff hρ).mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : ¬ (-ρ < x i ∧ x i < ρ) := by
        simpa only [Real.norm_eq_abs, abs_lt] using hi
      by_cases hn : x i ≤ -ρ
      · refine ⟨(i, false), hxP, ?_⟩
        change ρ + x i ≤ 0
        linarith
      · refine ⟨(i, true), hxP, ?_⟩
        change ρ - x i ≤ 0
        have hp : ρ ≤ x i := le_of_not_gt (fun h => hi' ⟨lt_of_not_ge hn, h⟩)
        linarith
  refine ⟨ρ, P₀, hρ, hball, hclosed, hP₀, oD, ?_⟩
  intro x hx
  rw [oD]
  exact ⟨hx.1, fun h => hx.2.2 (hball h)⟩
private theorem ablF
    {X Y : Type*} [Qb X] [Qb Y]
    {p : X → Y} (w : a3z p) (Q : Qc Y V3)
    (hQw : Q.source ⊆ w.target) {A : Set V3} (hA : A ⊆ Q.target) :
    p ⁻¹' (Q.symm '' A) = (w.left.trans Q).symm '' A ∪
      (w.right.trans Q).symm '' A := by
  have yQ (B : Qc X Y) (hB : (B : X → Y) = p)
      (htarget : B.target = w.target) (z : V3) (hz : z ∈ A) :
      (B.trans Q).symm z ∈ B.source ∧
        p ((B.trans Q).symm z) = Q.symm z := by
    have hzQ := Q.map_target (hA hz)
    have hzB : Q.symm z ∈ B.target := htarget.symm.subset (hQw hzQ)
    refine ⟨B.map_target hzB, ?_⟩
    change p (B.symm (Q.symm z)) = Q.symm z
    exact (congrFun hB _).symm.trans (B.right_inv hzB)
  ext x
  constructor
  · rintro ⟨z, hz, heq⟩
    have hxw : p x ∈ w.target := heq ▸ hQw (Q.map_target (hA hz))
    have hx : x ∈ w.left.source ∪ w.right.source := w.aS1.subset hxw
    have kH (B : Qc X Y) (hB : (B : X → Y) = p)
        (hxB : x ∈ B.source) : x ∈ (B.trans Q).symm '' A := by
      refine ⟨z, hz, ?_⟩
      change B.symm (Q.symm z) = x
      rw [heq, ← congrFun hB x]
      exact B.left_inv hxB
    exact hx.elim (fun h => Or.inl (kH w.left w.aU2 h))
      (fun h => Or.inr (kH w.right w.arF h))
  · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, hz, (yQ w.left w.aU2 w.dIL z hz).2.symm⟩
    · exact ⟨z, hz, (yQ w.right w.arF w.bG6 z hz).2.symm⟩
variable {M ι : Type*} [Qb M]
  {e : ι → Qc M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
open Classical in
theorem Step.aa1d
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    {base : wS} {aEH : Subgroup (Jd wS base)}
    (old : aSq t R wS base aEH)
    (a b : D) (hab : a ≠ b) (aRV : (a : V2) ∉ Rim)
    (hpair : step.projection (step.inclusion (old.map a)) =
      step.projection (step.inclusion (old.map b)))
    {W : Set s.Carrier} (hW : IsOpen W)
    (haW : step.projection (step.inclusion (old.map a)) ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (c : V3 ≃L[ℝ] C3) (Q : Qc s.Carrier V3)
      (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
      (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
      old.map a ∈ w.left.source ∧ old.map b ∈ w.right.source ∧
      step.projection (step.inclusion (old.map a)) ∈ Q.source ∧
      Q (step.projection (step.inclusion (old.map a))) = 0 ∧
      Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
      (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
      (∀ y ∈ Q.source,
        y ∈ (step.projection ∘ step.inclusion) '' (old.map '' D ∩ w.left.source) ↔
          (c (Q y)).2 = 0) ∧
      J.faces.Finite ∧ Convex ℝ J.space ∧ J.space ⊆ Q.target ∧
      (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
      closedBall (0 : V3) ρ ⊆ interior J.space ∧
      P.faces.Finite ∧ P₀.faces.Finite ∧
      P.space = (w.right.trans Q) '' (old.map '' D ∩ (w.right.trans Q).source) ∩
        J.space ∧ P₀.space = P.space \ ball (0 : V3) ρ ∧
      old.map b ∈ (w.right.trans Q).source ∧ (0 : V3) ∈ P.space ∧
      fF q P.space ∧ InjOn q P.space ∧
      (∀ z ∈ P.space, z ∈ interior J.space → q z ∈ interior (q '' P.space)) ∧
      R₀.faces.Finite ∧ R₀.aqi J ∧ K ≤ R₀ ∧ K.space = P.space ∧
      K.n9 q ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
      L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
      (∀ v ∈ K.vertices, v ∈ interior J.space →
        ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
          T.vH ∧ T.boundary ℝ = (K.link v).space) ∧
      (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
        (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
      0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
      ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
        R₀.n9 (H.map 1) ∧
        (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → ∀ u,
          (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
          ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
        (∀ v ∈ K.vertices,
          (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
        (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
          face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
        (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
          affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
              (convexHull ℝ (other : Set V3))) ∧
        ∃ brX aFk : SimplicialComplex ℝ V3,
          brX.faces.Finite ∧ brX.space = J.space ∧ aFk ≤ brX ∧
          aFk.space = H.map 1 '' P.space ∧ K₀ ≤ aFk ∧
          aFk.n9 (q ∘ (H.map 1).symm) ∧
          InjOn (q ∘ (H.map 1).symm) aFk.space ∧
          (∀ v ∈ K.vertices,
            (aFk.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
            (aFk.jZ (H.map 1 v)).space = H.map 1 '' (K.jZ v).space) ∧
          (∀ v ∈ K.vertices, v ∈ interior J.space →
            ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
              T.vH ∧ T.boundary ℝ = (aFk.link (H.map 1 v)).space) ∧
        ∃ (G : I → t.Carrier ≃ₜ t.Carrier) (new : aSq t R wS base aEH),
          Qm (fun z : I × t.Carrier => G z.1 z.2) ∧
          Qm (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
          (∀ x, new.map x = G 1 (old.map x)) ∧ new.rim = old.rim ∧
          HEq new.aFh old.aFh ∧
          (∀ x : Rim, new.map x = old.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' P.space ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.f8 ∧ first.symm.f8 ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  let p := step.projection ∘ step.inclusion
  have hp : Qm p := step.projection.continuous.comp step.inclusion.continuous
  have aMn : t.projection ⁻¹' R = p ⁻¹' (s.projection ⁻¹' R) :=
    step.c5z R
  have hay : p (old.map a) ∈ interior (s.projection ⁻¹' R) := by
    have haR : p (old.map a) ∈ s.projection ⁻¹' R :=
      aMn.subset (old.inside a.property)
    by_contra hn
    have hf : p (old.map a) ∈ frontier (s.projection ⁻¹' R) := ⟨subset_closure haR, hn⟩
    have hu : old.map a ∈ frontier (t.projection ⁻¹' R) :=
      (step.frontier_preimage R).symm.subset hf
    exact aRV ((old.bYU a).mp hu)
  obtain ⟨w, c, Q, ha, hb, haQ, hQW, hQzero, akn, bfn, _, oq, _, aKo⟩ :=
    step.rah he old.afd old.embedding
      old.inside old.bYU a b hab hpair
      (hW.inter isOpen_interior) ⟨haW, hay⟩
  have ccC : Q.source ⊆ W ∩ interior (s.projection ⁻¹' R) := fun _ hx => (hQW hx).1
  have hQw : Q.source ⊆ w.target := fun _ hx => (hQW hx).2
  have adH : ∀ y ∈ Q.source,
      y ∈ p '' (old.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0 := by
    rcases oq with ⟨_, adH⟩ | ⟨_, cW, _⟩
    · exact adH
    · have hf : p (old.map a) ∈ frontier (s.projection ⁻¹' R) :=
        (cW _ haQ).mpr (by rw [hQzero, map_zero]; rfl)
      exact (hf.2 hay).elim
  have bPz : (0 : V3) ∈ Q.target := hQzero ▸ Q.map_source haQ
  obtain ⟨J, hJ, hcv, hJQ, bQY⟩ := ablB Q bPz
  obtain ⟨P, q₀, hP, hPs, hq₀, f9R, kht, hright, _, apA⟩ :=
    aKo J hJ hJQ
  obtain ⟨ρ, P₀, hρ, hball, hclosed, hP₀, a55, cW⟩ :=
    ablE J P hP bQY
  have aGq : P₀.space ⊆ P.space := a55.subset.trans sdiff_subset
  have hPJ : P.space ⊆ J.space := hPs.subset.trans inter_subset_right
  let q : V3 → ℝ × ℝ := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ∘ q₀
  have hq : fF q P.space :=
    (adV
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearMap.toContinuousAffineMap
        isOpen_univ).afH hq₀ (mapsTo_univ _ _)
  have hqi : InjOn q P.space := fun x hx y hy h =>
    f9R hx hy ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).injective h)
  let B := w.right.trans Q
  have hBQ : B.target = Q.target := by
    apply inter_eq_left.mpr
    intro z hz
    exact w.bG6.symm.subset (hQw (Q.map_target hz))
  have hJB : J.space ⊆ B.target := fun z hz => hBQ.symm.subset (hJQ hz)
  have ablG : MapsTo p B.source Q.source := by
    intro x hx
    have heq : w.right x = p x := congrFun w.arF x
    exact (congrArg (fun y => y ∈ Q.source) heq).mp hx.2
  have hbB : old.map b ∈ B.source := by
    refine ⟨hb, ?_⟩
    have heq : w.right (old.map b) = p (old.map b) := congrFun w.arF (old.map b)
    apply (congrArg (fun y => y ∈ Q.source) heq).mpr
    change step.projection (step.inclusion (old.map b)) ∈ Q.source
    rw [← hpair]
    exact haQ
  have dIO : (0 : V3) ∈ P.space := by
    rw [hPs]
    refine ⟨⟨old.map b, ⟨mem_image_of_mem old.map b.property, hbB⟩, ?_⟩,
      interior_subset bQY⟩
    change Q (w.right (old.map b)) = 0
    rw [congrFun w.arF (old.map b)]
    change Q (step.projection (step.inclusion (old.map b))) = 0
    rw [← hpair]
    exact hQzero
  have dH1 : B.source ⊆ interior (t.projection ⁻¹' R) := by
    intro x hx
    have h := preimage_interior_subset_interior_preimage hp ((ccC (ablG hx)).2)
    exact interior_mono aMn.symm.subset h
  have aEo (z : V3) (hz : z ∈ P.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' P.space) := by
    have hzD := kht hz
    have hn : q₀ z ∉ Rim := fun hr =>
      ((old.bYU ⟨q₀ z, hzD⟩).mpr hr).2 (dH1 (hright z hz).1)
    have hint : q₀ z ∈ interior D := by
      apply ball_subset_interior_closedBall
      apply mem_ball.mpr
      by_contra hlt
      exact hn (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hzD) (le_of_not_gt hlt)))
    let A := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).toHomeomorph
    change A (q₀ z) ∈ interior ((A ∘ q₀) '' P.space)
    have himage : A '' (q₀ '' P.space) = (A ∘ q₀) '' P.space := image_image A q₀ P.space
    exact interior_mono himage.subset
      ((A.image_interior _).subset (mem_image_of_mem A (apA z hz hzJ hint)))
  let ell : V3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have hell : ell ≠ 0 := by
    intro h
    have hv : ell (c.symm ((0, 0), 1)) = 1 := by
      change (c (c.symm ((0, 0), 1))).2 = 1
      rw [c.apply_symm_apply]
    rw [h, zero_apply] at hv
    exact zero_ne_one hv
  obtain ⟨R₀, K, K₀, L, hR₀, dtQ, hKR, hKs, hqK, brl, aw5, _,
      hL, hLs, abz, δ, hδ, aby, cpz⟩ :=
    mWu J P P₀ hJ hP hP₀ hcv aGq hPJ
      cW q hq hqi ell hell
  have eia : t.projection ⁻¹' wS ⊆ frontier (t.projection ⁻¹' R) := by
    rw [t.bNu R]
    exact preimage_mono hF
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, ccC, hQw, akn, bfn, adH,
    hJ, hcv, hJQ, bQY, hρ, hball, hclosed, hP, hP₀, hPs, a55, hbB, dIO, hq, hqi, aEo,
    hR₀, dtQ, hKR, hKs, hqK, brl, aw5, hL, hLs,
    fun v hv hi => abz v hv (aEo v (hKs.subset (K.vertices_subset_space hv)) hi),
    ablF w Q hQw hJQ, hδ, aby, ?_⟩
  intro ε hε
  obtain ⟨H, a18, hsign, hzero, q7, arx,
    brX, aFk, eCJ, gTC, f8g, fuL, ablH,
    mYv, mYw, ablI, mYx⟩ := cpz ε hε
  obtain ⟨G, hG, apS, aoQ, hGB, anQ, dgq, _, _, bpx,
      bEa, anu, _⟩ :=
    H.iTO J hJ B.symm hJB (aGq.trans (hPJ.trans hJB))
      t.charts t.compatible (fun k => (bfn k).2) eia (Or.inl dH1)
  have oA (u : I) : EqOn (G u) (B.symm ∘ H.map u ∘ B) B.source := hGB u
  have bU0 (u : I) : EqOn (G u) id w.left.source := by
    intro x hx
    apply anQ u
    rintro ⟨z, hz, rfl⟩
    exact Set.disjoint_left.mp w.disjoint hx (B.map_target (hJB hz)).1
  obtain ⟨_, _, bwL, mYy, df0, eiw, _, _⟩ :=
    t.q1B G hG aoQ (anu 1)
      (fun u => (bEa u).1) (fun u => (bEa u).2)
      old.afd old.embedding old.inside old.bYU
      old.rim old.brW old.aFh aEH old.outside
  have rai (x : Rim) : G 1 (old.map x) = old.map x := by
    apply bpx 1
    exact (old.bYU ⟨x, sphere_subset_closedBall x.property⟩).mpr x.property
  let new : aSq t R wS base aEH := {
    map := G 1 ∘ old.map
    rim := old.rim
    afd := bwL
    embedding := mYy
    inside := df0
    brW := fun x => by
      change t.projection (G 1 (old.map x)) = (old.rim x : M)
      rw [rai x, old.brW x]
    bYU := eiw
    aFh := old.aFh
    outside := old.outside }
  have hsource (u : I) (x : t.Carrier) : G u x ∈ B.source ↔ x ∈ B.source := by
    have hout (y : t.Carrier) (hy : y ∉ B.source) : G u y = y := by
      apply anQ u
      rintro ⟨z, hz, rfl⟩
      exact hy (B.map_target (hJB hz))
    constructor
    · intro hx
      by_contra hn
      exact hn (hout x hn ▸ hx)
    · intro hx
      by_contra hn
      have hfix := hout (G u x) hn
      have heq : G u x = x := (G u).injective hfix
      exact hn (heq.symm ▸ hx)
  have jU (u : I) (x : t.Carrier) (hx : x ∈ B.source) :
      B (G u x) = H.map u (B x) := by
    rw [oA u hx]
    change B (B.symm (H.map u (B x))) = H.map u (B x)
    apply B.right_inv
    by_cases hz : B x ∈ J.space
    · exact hJB ((H.carrier u).subset (mem_image_of_mem (H.map u) hz))
    · rw [H.outside u (B x) (fun h => hz (interior_subset h))]
      exact B.map_source hx
  have duz (u : I) (z : V3) : H.map u z ∈ J.space ↔ z ∈ J.space := by
    constructor
    · intro hz
      obtain ⟨y, hy, heq⟩ := (H.carrier u).symm.subset hz
      exact (H.map u).injective heq ▸ hy
    · intro hz
      exact (H.carrier u).subset (mem_image_of_mem (H.map u) hz)
  have himage : B '' (new.map '' D ∩ B.source) ∩ J.space = H.map 1 '' P.space := by
    apply Subset.antisymm
    · rintro z ⟨⟨y, ⟨⟨x, hx, hxy⟩, hyB⟩, hyz⟩, hzJ⟩
      have hxy' : G 1 (old.map x) = y := hxy
      have hxB : old.map x ∈ B.source :=
        (hsource 1 _).mp ((congrArg (fun v => v ∈ B.source) hxy').mpr hyB)
      have heq : H.map 1 (B (old.map x)) = z :=
        (jU 1 _ hxB).symm.trans ((congrArg B hxy).trans hyz)
      refine ⟨B (old.map x), ?_, heq⟩
      rw [hPs]
      exact ⟨⟨old.map x, ⟨mem_image_of_mem old.map hx, hxB⟩, rfl⟩,
        (duz 1 _).mp (heq.symm ▸ hzJ)⟩
    · rintro z ⟨y, hy, rfl⟩
      obtain ⟨⟨v, ⟨⟨x, hx, hxv⟩, hvB⟩, hvy⟩, hyJ⟩ := hPs.subset hy
      have hxB : old.map x ∈ B.source := hxv.symm ▸ hvB
      have hxy : B (old.map x) = y := (congrArg B hxv).trans hvy
      refine ⟨⟨G 1 (old.map x), ⟨⟨x, hx, rfl⟩, (hsource 1 _).mpr hxB⟩, ?_⟩,
        (duz 1 _).mpr hyJ⟩
      rw [jU 1 _ hxB, hxy]
  obtain ⟨_, _, _, _, _, _, iVl, _⟩ := arl (ι := Fin 2)
  obtain ⟨_, ⟨T, hT, hTD, _⟩, _⟩ := iVl
  have mFU : e5 t.charts new.map T.space := by
    rw [hTD]
    exact new.afd
  have ablJ : IsEmbedding (fun x : T.space => new.map x) :=
    new.embedding.comp (Homeomorph.setCongr hTD).isEmbedding
  obtain ⟨Z, E, first, hZ, hE, hZs, hEs, fO, eCN, dt2⟩ :=
    step.kkZ T hT mFU ablJ
  refine ⟨H, a18, fun v hv hn u => (hsign v hv hn u).2,
    hzero, q7, arx, brX, aFk, eCJ, gTC, f8g, fuL,
    ablH, mYv, mYw, ablI,
    fun v hv hi => mYx v hv (aEo v (hKs.subset (K.vertices_subset_space hv)) hi),
    G, new, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bpx, fun u => (bEa u).1,
    anu, fun _ => rfl, rfl, HEq.rfl, rai, himage,
    Z, E, first, hZ, hE, ?_, ?_, fO, eCN, dt2⟩
  · simpa only [hTD] using hZs
  · simpa only [hTD] using hEs
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem dY5
    {E F : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qh ℝ F]
    {A B : Set E} (hAB : Disjoint A B) (jA : A → F) (jB : B → F)
    (hA : ∃ J : E → F, fF J A ∧ ∀ x : A, J x = jA x)
    (hB : ∃ J : E → F, fF J B ∧ ∀ x : B, J x = jB x) :
    ∃ J : E → F, fF J (A ∪ B) ∧
      ∀ x : (A ∪ B : Set E), J x = bBt hAB jA jB x := by
  classical
  obtain ⟨JA, hJA, abp0⟩ := hA
  obtain ⟨JB, hJB, abp1⟩ := hB
  let J : E → F := fun x ↦ if x ∈ A then JA x else JB x
  have hJA' : fF J A :=
    hJA.congr (fun x hx ↦ by simp [J, hx])
  have hJB' : fF J B := hJB.congr (fun x hx ↦ by
    have hxA : x ∉ A := fun ha ↦ disjoint_left.mp hAB ha hx
    simp [J, hxA])
  refine ⟨J, bJZ hJA' hJB', ?_⟩
  intro x
  rcases x.property with hx | hx
  · rw [cja hAB jA jB x hx]
    simpa [J, hx] using abp0 ⟨x, hx⟩
  · rw [cwS hAB jA jB x hx]
    have hxA : (x : E) ∉ A := fun ha ↦ disjoint_left.mp hAB ha hx
    simpa [J, hxA] using abp1 ⟨x, hx⟩
def fwy (U : Set V2) : Prop :=
  c8 ℝ U (U ∩ Q2) ∨
    ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = U ∧ Disjoint U Q2
theorem abp4
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, fF J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (fq : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) (hU : c8 ℝ U (U ∩ Q2)) :
    c8 ℝ (j '' (Subtype.val ⁻¹' U))
      ((j '' (Subtype.val ⁻¹' U)) ∩ Q2) := by
  have hbd : j '' (Subtype.val ⁻¹' (U ∩ Q2)) =
      (j '' (Subtype.val ⁻¹' U)) ∩ Q2 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (fq x).mpr hq⟩
    · rintro ⟨⟨x, hx, rfl⟩, hq⟩
      exact ⟨x, ⟨hx, (fq x).mp hq⟩, rfl⟩
  exact hbd ▸ aa3S hPL hj hU hUS
theorem abp5
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, fF J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (fq : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) {n : ℕ} (P : Polygon V2 (n + 3))
    (hPi : Function.Injective P) (hPe : P.vH)
    (hPU : P.boundary ℝ = U) (hdisj : Disjoint U Q2) :
    ∃ (m : ℕ) (R : Polygon V2 (m + 3)), Function.Injective R ∧
      R.vH ∧ R.boundary ℝ = j '' (Subtype.val ⁻¹' U) ∧
      Disjoint (j '' (Subtype.val ⁻¹' U)) Q2 := by
  obtain ⟨J, hJ, aPL⟩ := hPL
  have hJP : InjOn J (P.boundary ℝ) := by
    rw [hPU]
    intro x hx y hy heq
    exact congrArg Subtype.val (hj ((aPL ⟨x, hUS hx⟩).symm.trans
      (heq.trans (aPL ⟨y, hUS hy⟩))))
  obtain ⟨m, R, hRi, hRe, hRb⟩ := P.brO hPe hPi hJ
    (hPU ▸ hUS) hJP
  have himage : J '' U = j '' (Subtype.val ⁻¹' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hUS hx⟩, hx, (aPL ⟨x, hUS hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, aPL x⟩
  refine ⟨m, R, hRi, hRe, hRb.trans (by rw [hPU, himage]), ?_⟩
  apply disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hq
  exact disjoint_left.mp hdisj hx ((fq x).mp hq)
theorem abp6
    {S U : Set V2} {j : S → V2}
    (hPL : ∃ J : V2 → V2, fF J S ∧ ∀ x : S, J x = j x)
    (hj : Function.Injective j) (fq : ∀ x : S, j x ∈ Q2 ↔ (x : V2) ∈ Q2)
    (hUS : U ⊆ S) (hU : fwy U) :
    fwy (j '' (Subtype.val ⁻¹' U)) := by
  rcases hU with ahM | ⟨n, P, hPi, hPe, hPU, hdisj⟩
  · exact Or.inl (abp4 hPL hj fq hUS ahM)
  · exact Or.inr (abp5 hPL hj fq hUS P hPi hPe hPU hdisj)
namespace aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {F X ι : Type*} [Qd F] [Qh ℝ F] [Qb X]
  {e : ι → Qc X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (Jd Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : cEH f Z base G c τ (1 / 4)}
theorem bG8.abp7
    (P : bG8 e D) :
    (∃ J : V2 → V2, fF J (D.A ∪ D.C) ∧
      ∀ x : (D.A ∪ D.C : Set V2), J x = P.fu8 x) ∧
    (∃ J : V2 → V2, fF J ((D.A ∪ D.M) ∪ D.C) ∧
      ∀ x : ((D.A ∪ D.M) ∪ D.C : Set V2), J x = P.fu9 x) := by
  obtain ⟨jA, _, jC, hA, _, hC, a53, _, aMK⟩ :=
    P.dg5.mQE
  obtain ⟨kA, _, kM, _, kC, hkA, _, hkM, _, hkC, abqb, _, abqc, _, abqd⟩ :=
    P.cjb.mQE
  exact ⟨dY5 D.dYS _ _
      ⟨jA, hA, a53⟩ ⟨jC, hC, aMK⟩,
    dY5
      (disjoint_union_left.mpr ⟨D.dYS, D.e2v⟩) _ _
      (dY5 D.e2w _ _
        ⟨kA, hkA, abqb⟩ ⟨kM, hkM, abqc⟩) ⟨kC, hkC, abqd⟩⟩
omit [Qb X] in
theorem bnA.abqe
    {I : Type*} {g : V2 → X} {K : Set V2} {j : K → V2}
    (facts : bnA f g K j)
    (hPL : ∃ J : V2 → V2, fF J K ∧ ∀ x : K, J x = j x)
    (U : I → Set V2) (mate : I → I)
    (ae4 : aac f D2 → aac f D2)
    (hcover : ⋃ i, U i = aac f D2)
    (hcompact : ∀ i, IsCompact (U i)) (hconn : ∀ i, IsConnected (U i))
    (hpairwise : Pairwise (fun i k ↦ Disjoint (U i) (U k)))
    (oq : ∀ i, fwy (U i))
    (bYS : ∀ x : aac f D2, f x = f (ae4 x))
    (hne : ∀ x : aac f D2, (x : V2) ≠ ae4 x)
    (hunique : ∀ (x : aac f D2) (y : V2), y ∈ D2 →
      f x = f y → (x : V2) ≠ y → y = (ae4 x : V2))
    (avi : ∀ (i : I) (x : aac f D2),
      (x : V2) ∈ U i → (ae4 x : V2) ∈ U (mate i))
    (oL : ∀ i, U i ⊆ K ∨ Disjoint (U i) K) :
    let V (i : {i // U i ⊆ K ∧ U (mate i) ⊆ K}) :=
      j '' (Subtype.val ⁻¹' U i.val)
    (⋃ i, V i) = aac g D2 ∧
      (∀ i, fwy (V i)) ∧
      (∀ i, IsCompact (V i) ∧ IsConnected (V i)) ∧
      Pairwise (fun i k ↦ Disjoint (V i) (V k)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show aac g D2 = _ from facts.fu7,
      mZL U mate ae4 rfl hcover
        bYS hne hunique avi facts.bur oL]
    simp only [preimage_iUnion, image_iUnion]
  · intro i
    exact abp6 hPL facts.injective facts.boundary
      i.property.1 (oq i.val)
  · obtain ⟨bBP, hdisj', _, _⟩ := rcz
      U (fun i ↦ U i ⊆ K ∧ U (mate i) ⊆ K) j facts.injective facts.continuous
      hcompact hconn hpairwise (fun _ h ↦ h.1) facts.boundary
    exact ⟨bBP, hdisj'⟩
end aef
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Topology Geometry
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
structure dhr {X : Type*} (f g : V2 → X)
    (K : Set V2) (j : K → V2) where
  source : Set V2
  target : Set V2
  ayI : source ⊆ K
  cKm : target ⊆ D2
  c3k : IsOpen ((Subtype.val : D2 → V2) ⁻¹' source)
  dFM : IsOpen ((Subtype.val : D2 → V2) ⁻¹' target)
  homeomorph : source ≃ₜ target
  value : ∀ x : source, (homeomorph x : V2) = j ⟨x, ayI x.property⟩
  keep : ∀ x : source, g (homeomorph x) = f x
  boundary : ∀ x : source, (homeomorph x : V2) ∈ Q2 ↔ (x : V2) ∈ Q2
  contains : ∀ x : K, (x : V2) ∈ aac f D2 → (x : V2) ∈ source
theorem bnA.iVg
    {X : Type*} {f g : V2 → X} {K B C : Set V2} {j : K → V2}
    (facts : bnA f g K j)
    (hK : Qf K) (hB : IsClosed B) (hC : IsClosed C)
    (e2R : D2 ⊆ K ∪ B) (dgM : D2 ⊆ range j ∪ C)
    (kS : ∀ x : K, j x ∈ C → (x : V2) ∈ B)
    (kO : ∀ x : K, (x : V2) ∈ aac f D2 → (x : V2) ∉ B) :
    Nonempty (dhr f g K j) := by
  let U : Set V2 := D2 \ B
  have hUK : U ⊆ K := fun x hx ↦ (e2R hx.1).resolve_right hx.2
  let J : U → V2 := fun x ↦ j ⟨x, hUK x.property⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hj : IsClosedEmbedding j := facts.continuous.isClosedEmbedding facts.injective
  have hJ : IsEmbedding J := hj.isEmbedding.comp (IsEmbedding.inclusion hUK)
  have ajN : IsClosed (j '' ((Subtype.val : K → V2) ⁻¹' B)) :=
    hj.isClosedMap _ (hB.preimage continuous_subtype_val)
  have hrange : range J = D2 \ (C ∪ j '' ((Subtype.val : K → V2) ⁻¹' B)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨facts.mapsTo _, ?_⟩
      rintro (hc | ⟨z, hz, heq⟩)
      · exact x.property.2 (kS _ hc)
      · have heq' : z = ⟨x, hUK x.property⟩ := facts.injective heq
        exact x.property.2 ((congrArg (fun t : K ↦ (t : V2) ∈ B) heq').mp hz)
    · rintro ⟨hy, hoff⟩
      rcases dgM hy with ⟨x, rfl⟩ | hc
      · have hxB : (x : V2) ∉ B := fun hx ↦ hoff (Or.inr ⟨x, hx, rfl⟩)
        exact ⟨⟨x, facts.bur x.property, hxB⟩, rfl⟩
      · exact False.elim (hoff (Or.inl hc))
  refine ⟨⟨U, range J, hUK, ?_, ?_, ?_, hJ.toHomeomorph, ?_, ?_, ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact facts.mapsTo _
  · have heq : (Subtype.val : D2 → V2) ⁻¹' U =
        ((Subtype.val : D2 → V2) ⁻¹' B)ᶜ := by
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact (hB.preimage continuous_subtype_val).isOpen_compl
  · have heq : (Subtype.val : D2 → V2) ⁻¹' range J =
        ((Subtype.val : D2 → V2) ⁻¹' (C ∪ j '' ((Subtype.val : K → V2) ⁻¹' B)))ᶜ := by
      rw [hrange]
      ext x
      exact and_iff_right x.property
    rw [heq]
    exact ((hC.union ajN).preimage continuous_subtype_val).isOpen_compl
  · intro x
    rfl
  · intro x
    exact facts.keep _
  · intro x
    exact facts.boundary _
  · intro x hx
    exact ⟨facts.bur x.property, kO x hx⟩
theorem dhr.abpP
    {X : Type*} {f g : V2 → X} {K : Set V2} {j : K → V2}
    (H : dhr f g K j)
    (facts : bnA f g K j) :
    aac g D2 ⊆ H.target := by
  intro y hy
  obtain ⟨x, ⟨z, hxz, hne⟩, rfl⟩ := facts.fu7.subset hy
  have hx : (x : V2) ∈ H.source := H.contains x
    ⟨facts.bur x.property, z, facts.bur z.property, hxz, hne⟩
  rw [← H.value ⟨x, hx⟩]
  exact (H.homeomorph ⟨x, hx⟩).property
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
variable {F X ι : Type*} [Qd F] [Qh ℝ F] [Qb X]
  {e : ι → Qc X F}
  {f : V2 → X} {Z : Set X} {base : Z} {G : Subgroup (Jd Z base)}
  {c : Bool → P2 → V2} {τ : C3 → X}
  {D : cEH f Z base G c τ (1 / 4)}
theorem bG8.abpR
    (P : bG8 e D)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source D2)
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hτ : InjOn τ iG)
    (kL : D2 ∩ f ⁻¹' (τ '' iG) = (c false '' source) ∪ (c true '' source))
    (h0 : ∀ p ∈ source, f (c false p) = τ ((p.2, p.2), p.1))
    (h1 : ∀ p ∈ source, f (c true p) = τ ((p.2, -p.2), p.1))
    (hfZ : ∀ x ∈ D2, f x ∈ Z ↔ x ∈ Q2) :
    Nonempty (dhr f P.gU (D.A ∪ D.C) P.fu8) ∧
    Nonempty (dhr f P.gV ((D.A ∪ D.M) ∪ D.C)
      P.fu9) := by
  obtain ⟨c5i, cVW⟩ := P.f8R hτ kL h0 h1 hfZ
  have hsource : Qf source := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace source := isCompact_iff_compactSpace.mp hsource
  let B : Set V2 := (c false '' source) ∪ (c true '' source)
  have hB : IsClosed B := ((hsource.image_of_continuousOn (apZ false).continuousOn).union
    (hsource.image_of_continuousOn (apZ true).continuousOn)).isClosed
  have akf := mZp c hci D.s0 D.s1
    (by simpa only [inter_comm] using D.gT4) D.gT5.inter_eq
    (by simpa only [inter_comm] using D.gT6)
    (by simpa only [inter_comm] using D.gT7) D.gT8.inter_eq
    (by simpa only [inter_comm] using D.gT9)
  have kO (x : ((D.A ∪ D.M) ∪ D.C : Set V2))
      (hx : (x : V2) ∈ aac f D2) : (x : V2) ∉ B := by
    intro hxB
    rcases (mZo c hcS hdisj hτ kL h0 h1).subset
        ⟨hx, hxB⟩ with hfalse | aRU
    · exact disjoint_left.mp akf.1 hfalse x.property
    · exact disjoint_left.mp akf.2 aRU x.property
  have cQ : D.A ∪ D.C ⊆ (D.A ∪ D.M) ∪ D.C :=
    union_subset (subset_union_left.trans subset_union_left) subset_union_right
  have bxN (a9D positive : Bool) (x : source) :
      (τ ∘ aBL D.s0 D.s1) (resolutionMap (1 / 4) a9D positive x)
        ∈ τ '' iG := by
    exact ⟨_, (brR D.s0 D.s1 _).mpr
      (gTY (by norm_num) a9D positive x.property), rfl⟩
  have hrU : range P.fu8 = range P.dg5.jA ∪ range P.dg5.jC :=
    c5d D.dYS _ _
  have hrV : range P.fu9 =
      (range P.cjb.jA ∪ range P.cjb.jM) ∪ range P.cjb.jC := by
    change range (bBt _ _ _) = _
    rw [c5d, c5d]
  constructor
  · apply c5i.iVg
      (hK := D.ehF.isCompact.union D.ehG.isCompact)
      (B := B ∪ D.M) (C := range P.dg5.jS)
      (hB := hB.union D.eC0.isCompact.isClosed)
      (hC := (isCompact_range P.dg5.embeddings.2.1.continuous).isClosed)
    · intro x hx
      rcases D.cover.symm.subset hx with ((ha | hm) | hc) | hs
      · exact Or.inl (Or.inl ha)
      · exact Or.inr (Or.inr hm)
      · exact Or.inl (Or.inr hc)
      · exact Or.inr (Or.inl hs)
    · rw [hrU]
      intro x hx
      rcases P.dg5.cover.symm.subset hx with (ha | hs) | hc
      · exact Or.inl (Or.inl ha)
      · exact Or.inr hs
      · exact Or.inl (Or.inr hc)
    · rintro x ⟨y, hy⟩
      apply Or.inl
      apply kL.subset
      refine ⟨c5i.bur x.property, ?_⟩
      change f x ∈ τ '' iG
      rw [← c5i.keep x, ← hy]
      have hk := P.dg5.q2K y
      change P.gU (P.dg5.jS y) = _ at hk
      rw [hk]
      exact bxN false true y
    · intro x hx
      rintro (hxB | hxM)
      · exact kO ⟨x, cQ x.property⟩ hx hxB
      · exact disjoint_left.mp
          (disjoint_union_left.mpr ⟨D.e2w, D.e2v.symm⟩) x.property hxM
  · apply cVW.iVg
      (hK := (D.ehF.isCompact.union D.eC0.isCompact).union D.ehG.isCompact)
      (B := B) (C := range P.cjb.jL ∪ range P.cjb.jR) (hB := hB)
      (hC := ((isCompact_range P.cjb.embeddings.2.1.continuous).union
        (isCompact_range P.cjb.embeddings.2.2.2.1.continuous)).isClosed)
    · exact D.cover.symm.subset
    · rw [hrV]
      intro x hx
      rcases P.cjb.cover.symm.subset hx with (((ha | hl) | hm) | hr) | hc
      · exact Or.inl (Or.inl (Or.inl ha))
      · exact Or.inr (Or.inl hl)
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inr (Or.inr hr)
      · exact Or.inl (Or.inr hc)
    · rintro x (⟨y, hy⟩ | ⟨y, hy⟩)
      · apply kL.subset
        refine ⟨cVW.bur x.property, ?_⟩
        change f x ∈ τ '' iG
        rw [← cVW.keep x, ← hy]
        have hk := P.cjb.q1T y
        change P.gV (P.cjb.jL y) = _ at hk
        rw [hk]
        exact bxN true false y
      · apply kL.subset
        refine ⟨cVW.bur x.property, ?_⟩
        change f x ∈ τ '' iG
        rw [← cVW.keep x, ← hy]
        have hk := P.cjb.q1V y
        change P.gV (P.cjb.jR y) = _ at hk
        rw [hk]
        exact bxN true true y
    · exact kO
end PoincareMT.aY.dO.aef
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace dKA
variable {E F D X Y C ι κ nu : Type*}
  [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
  [Qd F] [Qh ℝ F] [FiniteDimensional ℝ F]
  [Qd D] [Qh ℝ D] [FiniteDimensional ℝ D]
  [Qb X] [Qb Y] [Qb C]
theorem rNp
    {Q : ι → Qc E X} {S : nu → Qc D C}
    (hQ : aCq Q Q id univ) (hS : aCq S S id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hSc : ∀ z, ∃ k, z ∈ (S k).target)
    (L : (C × ℝ) ≃ₜ (C × ℝ))
    (hL : aCq (aAJ S (aNo ℝ))
      (aAJ S (aNo ℝ)) L univ) :
    aCq (aAJ (aAJ Q S) (aNo ℝ))
      (aAJ (aAJ Q S) (aNo ℝ)) (gfF X L) univ := by
  have hreal := i4h (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  have hmid := (hQ.prodMap hL).mono isOpen_univ
    (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
  have hcover := cjE Q (aAJ S (aNo ℝ)) hQc
    (cjE S (aNo ℝ) hSc (dKz ℝ))
  have fO := hmid.comp_mapsTo (rME hQ hS hreal)
    hcover (fun _ _ => mem_univ _)
  exact (rMF hQ hS hreal).comp_mapsTo fO
    hcover (fun _ _ => mem_univ _)
theorem ac2F
    {Q : ι → Qc E X} {R : κ → Qc F Y}
    {S : nu → Qc D C}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hS : aCq S S id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hRc : ∀ y, ∃ j, y ∈ (R j).target)
    (hSc : ∀ z, ∃ k, z ∈ (S k).target)
    (f : X × ℝ → Y × ℝ)
    (hf : aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
      f (univ ×ˢ Ioo (-1) 1)) :
    aCq (aAJ (aAJ Q S) (aNo ℝ))
      (aAJ (aAJ R S) (aNo ℝ)) (kv0 (C := C) f)
        (univ ×ˢ Ioo (-1) 1) := by
  have hreal := i4h (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  have hswap := (Geometry.rMG hQ hS hreal hQc hSc (dKz ℝ)).mono
    (U' := (univ : Set (X × C)) ×ˢ Ioo (-1 : ℝ) 1)
    (isOpen_univ.prod isOpen_Ioo) (subset_univ _)
  have hprod := hf.prodMap hS
  have fO := hprod.comp_mapsTo hswap
    (cjE (aAJ Q (aNo ℝ)) S
      (cjE Q (aNo ℝ) hQc (dKz ℝ)) hSc)
    (fun _ hz => ⟨⟨mem_univ _, hz.2⟩, mem_univ _⟩)
  exact (Geometry.rMG hR hreal hS hRc (dKz ℝ) hSc).comp_mapsTo
    fO (cjE (aAJ R (aNo ℝ)) S
      (cjE R (aNo ℝ) hRc (dKz ℝ)) hSc)
    (fun _ _ => mem_univ _)
theorem acZo
    {Q : ι → Qc E X} {R : κ → Qc F Y}
    {S : nu → Qc D C}
    (hQ : aCq Q Q id univ) (hR : aCq R R id univ)
    (hS : aCq S S id univ)
    (hQc : ∀ x, ∃ i, x ∈ (Q i).target) (hRc : ∀ y, ∃ j, y ∈ (R j).target)
    (hSc : ∀ z, ∃ k, z ∈ (S k).target)
    (L : (C × ℝ) ≃ₜ (C × ℝ))
    (hL : MapsTo L (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1))
    (ccQ : aCq (aAJ S (aNo ℝ))
      (aAJ S (aNo ℝ)) L univ)
    (ac2G : aCq (aAJ S (aNo ℝ))
      (aAJ S (aNo ℝ)) L.symm univ)
    (f : X × ℝ → Y × ℝ)
    (hf : aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
      f (univ ×ˢ Ioo (-1) 1)) :
    aCq (aAJ (aAJ Q S) (aNo ℝ))
      (aAJ (aAJ R S) (aNo ℝ)) (conjugation L f)
        (univ ×ˢ Ioo (-1) 1) := by
  have hpre := (rNp hQ hS hQc hSc L ccQ).mono
    (U' := (univ : Set (X × C)) ×ˢ Ioo (-1 : ℝ) 1)
    (isOpen_univ.prod isOpen_Ioo) (subset_univ _)
  have hmid := ac2F hQ hR hS hQc hRc hSc f hf
  have fO := hmid.comp_mapsTo hpre
    (cjE (aAJ Q S) (aNo ℝ)
      (cjE Q S hQc hSc) (dKz ℝ))
    (fun _ hz => ⟨mem_univ _, (hL ⟨mem_univ _, hz.2⟩).2⟩)
  exact (rNp hR hS hRc hSc L.symm ac2G).comp_mapsTo fO
    (cjE (aAJ R S) (aNo ℝ)
      (cjE R S hRc hSc) (dKz ℝ))
    (fun _ _ => mem_univ _)
end dKA
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace aPj
theorem acZq
    {E F X Y ι κ : Type*}
    [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qh ℝ F] [FiniteDimensional ℝ F]
    [Qb X] [Qb Y]
    (Q : ι → Qc E X) (R : κ → Qc F Y)
    (hQ : aCq Q Q id univ) (hcover : ∀ x, ∃ i, x ∈ (Q i).target)
    (U K : Set X) (hU : IsOpen U) (delta : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (h : X × ℝ → Y × ℝ) (g : X → Y)
    (hh : IsLocalHomeomorphOn h (univ ×ˢ Ioo (-delta) delta))
    (hg : IsLocalHomeomorphOn g U)
    (ju : MapsTo h (univ ×ˢ Ioo (-delta) delta) (univ ×ˢ Ioo (-1) 1))
    (hprod : EqOn h (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-delta) delta))
    (dZO : aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
      h (univ ×ˢ Ioo (-delta) delta))
    (abw : aCq Q R g U)
    (w : X → ℝ) (hc : Qm w) (hw : ∀ x, w x ∈ Icc 0 1)
    (hout : ∀ x, x ∉ U → w x = 0) (lP : ∀ x ∈ K, w x = 1)
    (blT : ∀ i, k7 (w ∘ Q i) (Q i).source) :
    ∃ F : X × ℝ → Y × ℝ,
      IsLocalHomeomorphOn F (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo F (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      EqOn F (fun z => (g z.1, z.2)) (K ×ˢ Ioo (-1) 1) ∧
      aCq (aAJ Q (aNo ℝ)) (aAJ R (aNo ℝ))
        F (univ ×ˢ Ioo (-1) 1) ∧
      ∀ z ∈ univ ×ˢ Ioo (-1) 1,
        (∃ t ∈ Ioo (-delta) delta, (F z).1 = (h (z.1, t)).1) ∨
          (z.1 ∈ U ∧ (F z).1 = g z.1) := by
  obtain ⟨F, B, hF, himage, d2O, oA, hBh, hBg, bvz⟩ :=
    ac2n U K hU delta hd hd1
      h g hh hg ju hprod w hc hw hout lP
  let C := homeomorph delta hd w (fun x => (hw x).1) hc
  let A := aAJ Q (aNo ℝ)
  let D := aAJ R (aNo ℝ)
  have ac2o : aCq A D B (univ ×ˢ Ioo (-delta) delta) := dZO.congr hBh.symm
  have hid := i4h (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
  have eJa : aCq A D B (U ×ˢ Ioo (-1) 1) :=
    ((abw.prodMap hid).mono (hU.prod isOpen_Ioo)
      (fun _ hz => ⟨hz.1, mem_univ _⟩)).congr hBg.symm
  have aXD := ac2o.union eJa
  have aXy : aCq A A C (univ ×ˢ Ioo (-1) 1) :=
    (kvU Q hQ delta hd w (fun x => (hw x).1) hc blT).mono
      (isOpen_univ.prod isOpen_Ioo) (subset_univ _)
  have akw : aCq A D F (univ ×ˢ Ioo (-1) 1) := by
    rw [oA]
    exact aXD.comp_mapsTo aXy (cjE Q (aNo ℝ)
      hcover (dKz ℝ)) bvz
  refine ⟨F, hF, himage, d2O, akw, ?_⟩
  intro z hz
  rcases bvz hz with ht | hp
  · refine Or.inl ⟨(C z).2, ht.2, ?_⟩
    rw [oA]
    exact congrArg Prod.fst (hBh ht)
  · refine Or.inr ⟨hp.1, ?_⟩
    rw [oA]
    exact congrArg Prod.fst (hBg hp)
end aPj
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
private theorem aaLX
    {X : Type*} [Qb X] {P D A C : Set X}
    (hP : IsClosed P) (hD : IsClosed D)
    (hAC : A ∩ D = C ∩ P)
    (hA : IsOpen ((Subtype.val : P → X) ⁻¹' A))
    (hC : IsOpen ((Subtype.val : D → X) ⁻¹' C)) :
    IsOpen ((Subtype.val : ↥(P ∪ D) → X) ⁻¹' (A ∪ C)) := by
  have hPA : IsClosed (P \ A) := by
    have h := hP.isClosedMap_subtype_val _ hA.isClosed_compl
    convert h using 1
    ext x
    simp
  have hDC : IsClosed (D \ C) := by
    have h := hD.isClosedMap_subtype_val _ hC.isClosed_compl
    convert h using 1
    ext x
    simp
  have heq : (P ∪ D) \ (A ∪ C) = (P \ A) ∪ (D \ C) := by
    ext x
    constructor
    · rintro ⟨hP | hD, hn⟩
      · exact Or.inl ⟨hP, fun ha => hn (Or.inl ha)⟩
      · exact Or.inr ⟨hD, fun hc => hn (Or.inr hc)⟩
    · rintro (⟨hp, hn⟩ | ⟨hd, hn⟩)
      · refine ⟨Or.inl hp, ?_⟩
        rintro (ha | hc)
        · exact hn ha
        · exact hn (hAC.symm.subset ⟨hc, hp⟩).1
      · refine ⟨Or.inr hd, ?_⟩
        rintro (ha | hc)
        · exact hn (hAC.subset ⟨ha, hd⟩).1
        · exact hn hc
  have hclosed : IsClosed ((P ∪ D) \ (A ∪ C)) := heq ▸ hPA.union hDC
  have h := (hclosed.preimage (continuous_subtype_val :
    Qm (Subtype.val : ↥(P ∪ D) → X))).isOpen_compl
  convert h using 1
  ext x
  change (x : X) ∈ A ∪ C ↔ ¬((x : X) ∈ P ∪ D ∧ (x : X) ∉ A ∪ C)
  simp only [x.property, true_and, not_not]
namespace Set.c8
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
theorem aaLY
    {E : Type*} [Qd E] [Qh ℝ E] [FiniteDimensional ℝ E]
    {P D B : Set E} (hD : c8 V3 D B) (hP : IsClosed P)
    (hPD : P ∩ D = B) (f : E × ℝ → E)
    (F : (B ×ˢ I : Set (E × ℝ)) ≃ₜ f '' (B ×ˢ I))
    (hF : F.f8) (aos : ∀ z, (F z : E) = f z)
    (hfP : MapsTo f (B ×ˢ I) P)
    (hf0 : ∀ x ∈ B, f (x, 0) = x)
    (hfB : ∀ z ∈ B ×ˢ I, f z ∈ B ↔ z.2 = 0)
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ 1 / 2)
    (hopen : ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      IsOpen ((Subtype.val : P → E) ⁻¹' (f '' (B ×ˢ Ico 0 ε)))) :
    ∃ (g σ : E × ℝ → E)
      (H : (B ×ˢ J : Set (E × ℝ)) ≃ₜ ↥((f '' (B ×ˢ I)) ∪ g '' (B ×ˢ I))),
      H.f8 ∧ (∀ z, (H z : E) = σ z) ∧
      fF g (B ×ˢ I) ∧ MapsTo g (B ×ˢ I) D ∧
      (∀ x ∈ B, g (x, 0) = x) ∧
      (∀ z ∈ B ×ˢ I, g z ∈ B ↔ z.2 = 0) ∧
      (∀ z ∈ B ×ˢ I, σ z = f z) ∧
      (∀ z ∈ B ×ˢ Icc (-1 : ℝ) 0, σ z = g (z.1, -z.2)) ∧
      (∀ x ∈ B, σ (x, 0) = x) ∧
      (∀ z ∈ B ×ˢ J, σ z ∈ B ↔ z.2 = 0) ∧
      ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ η →
          IsOpen ((Subtype.val : ↥(P ∪ D) → E) ⁻¹' (σ '' (B ×ˢ Ioo (-ε) ε))) := by
  classical
  obtain ⟨g, G, hG, axV, hgD, hg0, hgB, γ, hγ, lnV, edc⟩ :=
    hD.qUI
  have abw : fF g (B ×ˢ I) := by
    obtain ⟨g', hg', hG'⟩ := hG
    exact hg'.congr (fun z hz => (hG' ⟨z, hz⟩).symm.trans (axV ⟨z, hz⟩))
  let U : Bool → Set E := fun b => if b then f '' (B ×ˢ I) else g '' (B ×ˢ I)
  let C : ∀ b, (B ×ˢ I : Set (E × ℝ)) ≃ₜ U b := fun b => Bool.rec G F b
  have hC (b : Bool) : (C b).f8 := by cases b <;> assumption
  have hbase (b : Bool) (x : E) (hx : x ∈ B) :
      (C b ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x := by
    cases b
    · exact (axV _).trans (hg0 x hx)
    · exact (aos _).trans (hf0 x hx)
  have hzero (b : Bool) (z : (B ×ˢ I : Set (E × ℝ))) :
      (C b z : E) ∈ B ↔ (z : E × ℝ).2 = 0 := by
    cases b
    · rw [show (C false z : E) = g z from axV z]
      exact hgB z z.property
    · rw [show (C true z : E) = f z from aos z]
      exact hfB z z.property
  have hinter : U true ∩ U false = B := by
    apply Subset.antisymm
    · rintro x ⟨⟨z, hz, rfl⟩, hxg⟩
      exact hPD.subset ⟨hfP hz, by obtain ⟨w, hw, hwz⟩ := hxg; exact hwz ▸ hgD hw⟩
    · intro x hx
      exact ⟨⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hf0 x hx⟩,
        ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩, hg0 x hx⟩⟩
  obtain ⟨H, hH, hpos, hneg, hH0, hHB⟩ :=
    Homeomorph.qOa B U C hC hbase hzero hinter
  have cVx := hH
  obtain ⟨σ, hσ, aBp⟩ := cVx
  have mo (z : E × ℝ) (hz : z ∈ B ×ˢ I) : σ z = f z :=
    (aBp ⟨z, ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩⟩).symm.trans
      ((hpos ⟨z, hz⟩).trans (aos ⟨z, hz⟩))
  have abH (z : E × ℝ) (hz : z ∈ B ×ˢ Icc (-1 : ℝ) 0) :
      σ z = g (z.1, -z.2) :=
    (aBp ⟨z, ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩⟩).symm.trans
      ((hneg ⟨z, hz⟩).trans (axV _))
  refine ⟨g, σ, H, hH, aBp, abw, hgD, hg0, hgB, mo, abH,
    ?_, ?_, min δ γ, lt_min hδ hγ, min_le_left _ _, ?_⟩
  · intro x hx
    exact (mo (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (hf0 x hx)
  · intro z hz
    rw [← aBp ⟨z, hz⟩]
    exact hHB ⟨z, hz⟩
  · intro ε hε au7
    have hεδ : ε ≤ δ := au7.trans (min_le_left _ _)
    have hεγ : ε ≤ γ := au7.trans (min_le_right _ _)
    have a1J : ε ≤ 1 := by linarith
    have heq : σ '' (B ×ˢ Ioo (-ε) ε) =
        (f '' (B ×ˢ Ico 0 ε)) ∪ g '' (B ×ˢ Ico 0 ε) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        by_cases ht : 0 ≤ z.2
        · exact Or.inl ⟨z, ⟨hz.1, ht, hz.2.2⟩,
            (mo z ⟨hz.1, ht, by linarith [hz.2.2]⟩).symm⟩
        · refine Or.inr ⟨(z.1, -z.2), ⟨hz.1, by linarith, by linarith [hz.2.1]⟩, ?_⟩
          exact (abH z ⟨hz.1, by linarith [hz.2.1], by linarith⟩).symm
      · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
        · exact ⟨z, ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩,
            mo z ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩⟩
        · refine ⟨(z.1, -z.2), ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩, ?_⟩
          simpa only [neg_neg, Prod.eta] using
            abH (z.1, -z.2) ⟨hz.1, by linarith [hz.2.2], by linarith [hz.2.1]⟩
    rw [heq]
    have hsub : B ×ˢ Ico 0 ε ⊆ B ×ˢ I :=
      fun z hz => ⟨hz.1, hz.2.1, hz.2.2.le.trans a1J⟩
    apply aaLX hP hD.isCompact.isClosed
      ?_
      (hopen ε hε hεδ) (edc ε hε hεγ)
    have myS : (f '' (B ×ˢ Ico 0 ε)) ∩ D = B := by
      apply Subset.antisymm
      · rintro x ⟨⟨z, hz, rfl⟩, hxd⟩
        exact hPD.subset ⟨hfP (hsub hz), hxd⟩
      · intro x hx
        exact ⟨⟨(x, 0), ⟨hx, le_rfl, hε⟩, hf0 x hx⟩, hD.1 hx⟩
    have erp : (g '' (B ×ˢ Ico 0 ε)) ∩ P = B := by
      apply Subset.antisymm
      · rintro x ⟨⟨z, hz, rfl⟩, hxp⟩
        exact hPD.subset ⟨hxp, hgD (hsub hz)⟩
      · intro x hx
        exact ⟨⟨(x, 0), ⟨hx, le_rfl, hε⟩, hg0 x hx⟩, (hPD.symm.subset hx).1⟩
    exact myS.trans erp.symm
end Set.c8
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry Module
namespace PoincareMT.aY
theorem iMq
    {E X ι : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (hdim : finrank ℝ E = 3)
    (e : ι → Qc X E)
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (B : Qc X E)
    (hB : ∀ i, (e i).symm.trans B ∈ jz E)
    (J P P₀ T : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite)
    (hP₀ : P₀.faces.Finite) (hT : T.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space) (hJB : J.space ⊆ B.target)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (hcard : ∀ s ∈ P.faces, s.card ≤ 3)
    (aeu : Disjoint P₀.space T.vertices)
    (alO : ∀ t ∈ T.faces, t.card = 2 →
      (P₀.space ∩ convexHull ℝ (t : Set E)).Finite)
    (S : Set X) (hlocal : ∀ x ∈ J.space, B.symm x ∈ S ↔ x ∈ P.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : aCl J.space P₀.space ε)
      (A : SimplicialComplex ℝ E) (dQ : X ≃ₜ X),
      A.faces.Finite ∧ A.space = H.map 1 '' P.space ∧
      (∀ s ∈ A.faces, s.card ≤ 3) ∧
      (∀ s ∈ A.faces,
        convexHull ℝ (s : Set E) ⊆ P₀.space ∨
          ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
              (convexHull ℝ (t : Set E))) ∧
      Disjoint A.space T.vertices ∧
      (∀ t ∈ T.faces, t.card ≤ 2 →
        (A.space ∩ convexHull ℝ (t : Set E)).Finite) ∧
      {x | x ∈ A.space ∧ ∃ t ∈ T.faces, t.card ≤ 2 ∧
        x ∈ convexHull ℝ (t : Set E)}.Finite ∧
      (∀ x ∈ B.target, dQ (B.symm x) = B.symm (H.map 1 x)) ∧
      EqOn dQ id (B.symm '' J.space)ᶜ ∧ EqOn dQ id (B.symm '' P₀.space) ∧
      (∀ i j, (e i).symm.trans (dQ.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ i j, (e i).symm.trans (dQ.symm.toOpenPartialHomeomorph.trans (e j)) ∈
        jz E) ∧
      (∀ x ∈ J.space, B.symm x ∈ dQ '' S ↔ x ∈ A.space) ∧
      ∀ t ∈ T.faces, t.card = 2 →
        ∀ p ∈ A.space ∩ convexHull ℝ (t : Set E),
          p ∈ interior J.space → p ∉ P₀.space →
          ∃ (U : Set E) (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
            IsOpen U ∧ p ∈ U ∧ U ⊆ B.target ∧ U ⊆ interior J.space ∧ F 0 = p ∧
              (∀ z, F z ∈ U → (B.symm (F z) ∈ dQ '' S ↔ z.2 = 0)) ∧
              ∀ z, F z ∈ U → (F z ∈ convexHull ℝ (t : Set E) ↔ z.1 = 0) := by
  obtain ⟨H, A, hA, hAs, hAc, hpos, hAv, hAe, hfinite, abp⟩ :=
    SimplicialComplex.aayY hdim J P P₀ T
      hJ hP hP₀ hT hcv aGq hPJ cW hcard aeu alO hε
  obtain ⟨dQ, gr6, dHN, mDV, b28, bYB, ciI⟩ :=
    mDW e he B hB J hJ hJB
      (aGq.trans hPJ) H S P.space hlocal
  have oL (x : E) (hx : x ∈ J.space) :
      B.symm x ∈ dQ '' S ↔ x ∈ A.space := by
    simpa only [hAs] using ciI x hx
  refine ⟨H, A, dQ, hA, hAs, hAc, hpos, hAv, hAe, hfinite,
    gr6, dHN, mDV, b28, bYB, oL, ?_⟩
  intro t ht htc p hp hpJ hpP₀
  obtain ⟨U, F, hU, hpU, hF, hFA, hFt⟩ := abp t ht htc p hp hpP₀
  refine ⟨(U ∩ interior J.space) ∩ B.target, F,
    (hU.inter isOpen_interior).inter B.open_target,
    ⟨⟨hpU, hpJ⟩, hJB (interior_subset hpJ)⟩,
    (fun _ hx => hx.2), (fun _ hx => hx.1.2), hF, ?_, ?_⟩
  · intro z hz
    exact (oL (F z) (interior_subset hz.1.2)).trans (hFA z hz.1.1)
  · intro z hz
    exact hFt z hz.1.1
end PoincareMT.aY
end
section
noncomputable section
open Set Topology CategoryTheory Limits HomologicalComplex
open scoped DirectSum BigOperators Classical
universe u v
namespace PoincareMT.aY.kdU
variable {X V : Type u} [Qb X] [T2Space X] [Finite V]
  (Q : Set X) (D : V → Set X) (hD : ∀ v, Qf (D v))
  (hdis : Pairwise fun v w => Disjoint (D v) (D w)) (hcover : (⋃ v, D v) = Q)
def ftu (v : V) : C(D v, Q) :=
  ⟨fun x => ⟨x, hcover ▸ mem_iUnion.mpr ⟨v, x.property⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
def aaAv : (Σ v, D v) ≃ₜ Q := by
  let : ∀ v, CompactSpace (D v) := fun v => isCompact_iff_compactSpace.mp (hD v)
  let f : (Σ v, D v) → Q := fun z => ftu Q D hcover z.1 z.2
  have hf : Qm f := continuous_sigma (fun v => (ftu Q D hcover v).continuous)
  have hinj : Function.Injective f := by
    rintro ⟨v, x⟩ ⟨w, y⟩ he
    have hxy : (x : X) = y := congrArg Subtype.val he
    have hvw : v = w := by
      by_contra hn
      exact disjoint_left.mp (hdis hn) x.property (hxy ▸ y.property)
    subst w
    exact congrArg (Sigma.mk v) (Subtype.ext hxy)
  have hsurj : Function.Surjective f := by
    intro x
    have hx : (x : X) ∈ ⋃ v, D v := by rw [hcover]; exact x.property
    obtain ⟨v, hv⟩ := mem_iUnion.mp hx
    exact ⟨⟨v, ⟨x, hv⟩⟩, rfl⟩
  exact (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hinj, hsurj⟩).homeomorph f
def aaAw (n : ℕ) :
    ModuleCat.of (ZMod 2) (⨁ v, a3x.homology (D v) n) ≅
      a3x.homology Q n :=
  (ModuleCat.coprodIsoDirectSum (fun v => a3x.homology (D v) n)).symm ≪≫
    aazZ (fun v => D v) n ≪≫
    (homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) n).mapIso
      (((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
        a3x.coefficient).mapIso
          (TopCat.toSSet.mapIso
            (TopCat.isoOfHomeo (X := TopCat.of (Σ v, D v)) (Y := TopCat.of Q)
              (aaAv Q D hD hdis hcover))))
include hD hdis hcover in
theorem aaAx [Fintype V] (n : ℕ)
    [∀ v, Module.Finite (ZMod 2) (a3x.homology (D v) n)] :
    Module.finrank (ZMod 2) (a3x.homology Q n) =
      ∑ v, Module.finrank (ZMod 2) (a3x.homology (D v) n) := by
  classical
  rw [← (aaAw Q D hD hdis hcover n).toLinearEquiv.finrank_eq,
    Module.finrank_directSum]
end PoincareMT.aY.kdU
namespace PoincareMT.aY
theorem j3.aaAp
    {X V : Type u} {ι : Type v} [Qb X] [T2Space X] [Fintype V]
    {e : ι → Qc X (Fin 3 → ℝ)}
    (Q : Set X) (D : V → Set X) (hD : ∀ v, Qf (D v))
    (hPL : ∀ v, j3 e (D v))
    (hdis : Pairwise fun v w => Disjoint (D v) (D w)) (hcover : (⋃ v, D v) = Q)
    (n : ℕ) :
    Module.finrank (ZMod 2) (a3x.homology Q n) =
      ∑ v, Module.finrank (ZMod 2) (a3x.homology (D v) n) := by
  let : ∀ v, Module.Finite (ZMod 2) (a3x.homology (D v) n) :=
    fun v => (hPL v).iN9 (hD v) n
  exact kdU.aaAx Q D hD hdis hcover n
end PoincareMT.aY
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (-1 : ℝ) 1
theorem oG.mCZ
    {X E ι : Type*} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {e : ι → OpenPartialHomeomorph X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (F : X → E) (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set E} (hN : N = F '' S) (hNc : IsCompact N)
    (c : E × ℝ → X) (hc : e5 e c (N ×ˢ I))
    (hci : Topology.IsEmbedding (fun z : (N ×ˢ I : Set (E × ℝ)) => c z))
    {a b : ℝ} (ha : -1 < a) (hab : a < b) (hb : b < 1)
    (hopen : IsOpen (c '' (N ×ˢ Ioo a b))) :
    let K := c '' (N ×ˢ Icc a b)
    let B : Bool → Set X := fun side => c '' (N ×ˢ {if side then b else a})
    IsCompact K ∧ j3 e K ∧ interior K = c '' (N ×ˢ Ioo a b) ∧
      (∀ side, Nonempty (oG e (B side))) ∧
      Disjoint (B false) (B true) ∧ frontier K = B false ∪ B true := by
  let K := c '' (N ×ˢ Icc a b)
  let B : Bool → Set X := fun side => c '' (N ×ˢ {if side then b else a})
  have hinj : InjOn c (N ×ˢ I) := by
    intro z hz w hw hzw
    exact congrArg Subtype.val (hci.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) hzw)
  obtain ⟨hK,hKi,hreg,cW⟩ := qLZ hNc c hc.continuousOn
    hinj ha hab hb hopen
  have hB (side : Bool) : Nonempty (oG e (B side)) := by
    obtain ⟨sB,_⟩ := s.gQG F hF hFi hN c hc hci
      (show (if side then b else a) ∈ I by
        cases side <;> simp only [Bool.false_eq_true,reduceIte] <;> constructor <;> linarith)
    exact ⟨sB⟩
  have hdis : Disjoint (B false) (B true) := by
    apply disjoint_left.mpr
    rintro x ⟨z,hz,hzx⟩ ⟨w,hw,hwx⟩
    have hza : z.2 = a := hz.2
    have hwb : w.2 = b := hw.2
    have heq := congrArg Prod.snd (hinj
      ⟨hz.1,by rw [hza]; exact ⟨ha.le,hab.le.trans hb.le⟩⟩
      ⟨hw.1,by rw [hwb]; exact ⟨ha.le.trans hab.le,hb.le⟩⟩
      (hzx.trans hwx.symm))
    linarith
  have arA : frontier K = B false ∪ B true := cW
  refine ⟨hK,?_,hKi,hB,hdis,arA⟩
  obtain ⟨s0⟩ := hB false
  obtain ⟨s1⟩ := hB true
  refine ⟨hcover,lV,hK.isClosed,?_⟩
  intro x hx
  rcases arA.subset hx with hx0 | hx1
  · exact s0.eBt hK.isClosed hreg s1.isCompact.isClosed
      lV hcover (arA.trans (union_comm _ _)) hx0
      (fun hx1 => disjoint_left.mp hdis hx0 hx1)
  · exact s1.eBt hK.isClosed hreg s0.isCompact.isClosed
      lV hcover arA hx1 (fun hx0 => disjoint_left.mp hdis hx0 hx1)
theorem qLt
    {E X : Type*} [Qb E] [Qb X]
    {N : Set E} {c : E × ℝ → X}
    (hci : Topology.IsEmbedding (fun z : (N ×ˢ I : Set (E × ℝ)) => c z))
    {a b ε : ℝ} (au7 : ε ≤ 1)
    (hsub : Ioo a b ⊆ Ioo (-ε) ε)
    (hopen : IsOpen (c '' (N ×ˢ Ioo (-ε) ε))) :
    IsOpen (c '' (N ×ˢ Ioo a b)) := by
  let V : Set (N ×ˢ I : Set (E × ℝ)) := {z | z.1.2 ∈ Ioo a b}
  have hV : IsOpen V := isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
  have hVe : (fun z : (N ×ˢ I : Set (E × ℝ)) => c z) '' V = c '' (N ×ˢ Ioo a b) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨z,⟨z.property.1,hz⟩,rfl⟩
    · rintro _ ⟨z,hz,rfl⟩
      have ht := hsub hz.2
      exact ⟨⟨z,hz.1,by linarith [ht.1],by linarith [ht.2]⟩,hz.2,rfl⟩
  rw [←hVe]
  apply hci.isInducing.df1 hV hopen
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,⟨z.property.1,hsub hz⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qb X]
  {e : ι → Qc X V3} {R P : Set X}
theorem mDO (hR : IsClosed R) (hP : IsClosed P) :
    frontier (R ∩ P) = (frontier R ∩ P) ∪ (R ∩ frontier P) := by
  rw [(hR.inter hP).frontier_eq, hR.frontier_eq, hP.frontier_eq, interior_inter]
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_union]
  tauto
theorem j3.qMx (he : j3 e R)
    {x : X} (hx : x ∈ frontier R) (hxP : x ∈ interior P) :
    ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : Qc X V3),
      ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      ∀ y ∈ B.source, y ∈ R ∩ P ↔ 0 ≤ ell (B y) := by
  obtain ⟨ell, v, B, hv, hxB, hzero, hPL, kF⟩ := he.halfspace x hx
  let C := B.restrOpen (interior P) isOpen_interior
  refine ⟨ell, v, C, hv, ?_, hzero, ?_, ?_⟩
  · exact ⟨hxB, hxP⟩
  · intro i
    exact (e i).blG B (hPL i) isOpen_interior
  · intro y hy
    change y ∈ R ∩ P ↔ 0 ≤ ell (B y)
    constructor
    · exact fun h => (kF y hy.1).mp h.1
    · exact fun h => ⟨(kF y hy.1).mpr h, interior_subset hy.2⟩
theorem j3.mDq (he : j3 e R)
    (hP : j3 e P) (hdisj : Disjoint (frontier R) (frontier P)) :
    j3 e (R ∩ P) := by
  refine ⟨he.cover, he.compatible, he.closed.inter hP.closed, ?_⟩
  intro x hx
  rw [mDO he.closed hP.closed] at hx
  rcases hx with hx | hx
  · have hxP : x ∈ interior P := by
      by_contra h
      exact disjoint_left.mp hdisj hx.1 ((mem_frontier_iff_notMem_interior hx.2).mpr h)
    exact he.qMx hx.1 hxP
  · have hxR : x ∈ interior R := by
      by_contra h
      exact disjoint_left.mp hdisj ((mem_frontier_iff_notMem_interior hx.1).mpr h) hx.2
    simpa only [inter_comm P R] using hP.qMx hx.2 hxR
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
namespace PoincareMT.aY.bh0
local notation "V3" => (Fin 3 → ℝ)
theorem rcM {S : Set V3} (hS : bh0 S) :
    ∃ O : Set V3, IsOpen O ∧ S ⊆ O ∧
      ∃ H : (S × Ioo (-1 : ℝ) 1) ≃ₜ O,
        ∀ s, (H (amA.aT1 s) : V3) = (s : V3) := by
  obtain ⟨C⟩ := hS.mZ0
  exact ⟨C.cxb, C.klF,
    C.iVT.trans subset_union_left,
    C.cMN, C.ga5⟩
end PoincareMT.aY.bh0
end
