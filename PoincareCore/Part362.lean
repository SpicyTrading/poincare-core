/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.TangentCone.Real
import PoincareCore.Part354
import PoincareCore.Part355
import PoincareCore.Part356
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => ContMDiffAt
local notation:max "Qj" => PartialDiffeomorph
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => NormedSpace
local notation:max "Qm" => ConnectedSpace
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => BorelSpace
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => ContDiffAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
noncomputable section
open Set TopologicalSpace Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M] [Qm M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem zh6
    (D : aO g) (hc : mC g)
    {r φ : M → ℝ} (hr : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ r)
    (hu : aJ6 D r) (hz : aIC D r)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) 2 φ)
    {lambda : ℝ} (aaY : 0 < lambda)
    (adR : ∀ x, ∀ v w : Qc (𝓡 3) x,
      D.e4 x v w + D.k8 φ x v w = lambda * g.inner x v w)
    (hop : ∀ x, D.aaO x)
    (aBm : ∃ x, D.iQ x ≠ 0) :
    ∀ x, D.aF x = 2 * lambda := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 3) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun y (_ : y ∈ (⊤ : Opens M)) => awM hu y
  let := ahu hr (⊤ : Opens M) hreg 2 0
  let := alx hr (⊤ : Opens M) hreg 2 0
  let h := arI hr (⊤ : Opens M) hreg 0 g
  obtain ⟨hne, hconn, hcomplete, Φ, e, _, _, _, _, _, hscalar, hnorm, j37, _⟩ :=
    dNc hc hr hu hz
  let : Qm (aty r) := hconn
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 (φ ∘ aFs r) :=
    hφ.comp ((aTb hr (⊤ : Opens M) hreg 2 0).of_le
      (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
  have mm6 := qjf hr hu hz hφ adR
  have qjt : ∃ y, h.abj.iQ y ≠ 0 := by
    obtain ⟨x, hx⟩ := aBm
    exact ⟨(e.symm x).1, by rw [hnorm]; exact hx⟩
  let : CompactSpace (aty r) :=
    h.abj.j4a hcomplete hf aaY mm6
      (j37 hop) qjt
  have aeV := h.abj.qju
    hcomplete hf aaY mm6 (j37 hop) qjt
  intro x
  exact (hscalar x).symm.trans
    (h.abj.j38
      hf mm6 aeV (e.symm x).1)
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qk M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
  {K : oz 2 M} {S : afq K}
theorem round (L : awI S) {t : ℝ} (ht : t < 0) :
    let C := L.convergence.limit.carrier
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
    aC7
      (L.convergence.limit.flow.metric t) (L.convergence.limit.flow.connection t) := by
  let C := L.convergence.limit.carrier
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
  let : T3Space C.carrier := C.t3Space
  let : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  let : ConnectedSpace C.carrier := ⟨⟨L.convergence.limit.base⟩⟩
  let : CompactSpace C.carrier := L.compactSpace
  let D := L.convergence.limit.flow.connection t
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 (fun x => L.potential (x, t)) :=
    (L.mnb ht).of_le (by decide)
  apply D.qjN
    (lambda := -(1 / (2 * t))) (neg_pos.mpr (one_div_neg.mpr (by linarith))) hf
  · intro x v w
    have h := L.bMT t ht x v w
    dsimp [D] at *
    linarith
  · intro x
    exact D.ezb x
      (L.convergence.limit.au2 t ht x)
theorem qjO (L : awI S)
    {t : ℝ} (ht : t < 0)
    (aeV :
      let C := L.convergence.limit.carrier
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
      aC7
        (L.convergence.limit.flow.metric t) (L.convergence.limit.flow.connection t)) :
    let C := L.convergence.limit.carrier
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
    ∀ x : C.carrier, (L.convergence.limit.flow.connection t).aF x = -1 / t := by
  let C := L.convergence.limit.carrier
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
  let : CompactSpace C.carrier := L.compactSpace
  change ∀ x : C.carrier, _
  intro x
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 (fun y => L.potential (y, t)) :=
    (L.mnb ht).of_le (by decide)
  have heq := (L.convergence.limit.flow.connection t).j38
    hf (lambda := -(1 / (2 * t))) (fun y v w => by
      have h := L.bMT t ht y v w
      linarith) aeV x
  convert heq using 1
  ring
theorem zjP (L : awI S)
    (aeV : ∀ t : ℝ, t < 0 →
      let C := L.convergence.limit.carrier
      letI : TopologicalSpace C.carrier := C.topologicalSpace
      letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
      letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
      aC7
        (L.convergence.limit.flow.metric t) (L.convergence.limit.flow.connection t)) :
    mna S L where
  a72 := L.a72
  compact := L.compactSpace
  cSs := aeV
  ccu := by
    let C := L.convergence.limit.carrier
    let : TopologicalSpace C.carrier := C.topologicalSpace
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
    let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
    exact L.convergence.limit.flow.zjO
      (fun t ht => L.qjO ht (aeV t ht))
theorem zjQ (L : awI S) :
    mna S L :=
  L.zjP (fun _ ht => L.round ht)
end PoincareMT.awI
namespace PoincareMT.fl3
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qk M] [Qo M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qm M]
theorem zcM (P : fl3 (M := M))
    (K : oz 2 M) : Nonempty (qjM K) := by
  refine ⟨⟨fun S => ?_⟩⟩
  obtain ⟨L⟩ := P.m18 K S
  exact ⟨L, L.zjQ⟩
end PoincareMT.fl3
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 8
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open aaI aaI.Bootstrap
local notation "E" => cZ
local notation "J4" => Jet E (aaT 3) 4
noncomputable local instance affb :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affc :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem pLc {K : Set J4} (hK : Qg K)
    (hinv : K ⊆ nD.bTS 3 2) {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ J ∈ K, ∀ J' : J4, ‖J' - J‖ ≤ delta →
      J' ∈ nD.bTS 3 2 ∧
      ‖nD.cbV 3 J' - nD.cbV 3 J‖ ≤ nu := by
  have hfd (j : ℕ) : FiniteDimensional ℝ (E [×j]→L[ℝ] aaT 3) := by
    induction j with
    | zero =>
        exact FiniteDimensional.of_injective
          (continuousMultilinearCurryFin0 ℝ E (aaT 3)).toLinearMap
          (continuousMultilinearCurryFin0 ℝ E (aaT 3)).injective
    | succ j ih =>
        let := ih
        exact FiniteDimensional.of_injective
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
            (aaT 3)).toLinearMap
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E)
            (aaT 3)).injective
  let : ∀ j : Fin 5, FiniteDimensional ℝ (E [×(j : ℕ)]→L[ℝ] aaT 3) :=
    fun j => hfd j
  let : ProperSpace J4 := FiniteDimensional.proper ℝ J4
  obtain ⟨radius, aao, lU⟩ := hK.exists_cthickening_subset_open
    (nD.dEk 3 2) hinv
  have hcompact : Qg (Metric.cthickening radius K) := hK.cthickening
  have huniform := hcompact.uniformContinuousOn_of_continuous
    ((nD.lMS 3).mono lU)
  obtain ⟨delta, hdelta, lZ⟩ := Metric.uniformContinuousOn_iff_le.mp huniform nu hnu
  refine ⟨min radius delta, lt_min aao hdelta, ?_⟩
  intro J hJ J' iJ
  have hdist : dist J' J ≤ min radius delta := by simpa only [dist_eq_norm] using iJ
  have hJ' : J' ∈ Metric.cthickening radius K :=
    Metric.mem_cthickening_of_dist_le J' J radius K hJ (hdist.trans (min_le_left _ _))
  have hJK : J ∈ Metric.cthickening radius K :=
    Metric.mem_cthickening_of_dist_le J J radius K hJ (by simpa only [dist_self] using aao.le)
  refine ⟨lU hJ', ?_⟩
  simpa only [dist_eq_norm] using lZ J' hJ' J hJK (hdist.trans (min_le_right _ _))
theorem xFW {g0 : k5}
    (S : anL g0) {theta : ℝ} (lX : theta < S.base.lifetime)
    {K : Set E} (hK : Qg K) {nu : ℝ} (hnu : 0 < nu) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ t ∈ Icc 0 theta, ∀ x ∈ K, ∀ J : J4,
      ‖J - ah6 4 (fun z : ℝ × E => (S.metric z.1).jd z.2)
        (t, x)‖ ≤ delta →
      J ∈ nD.bTS 3 2 ∧
      ‖nD.cbV 3 J -
        ((S.connection t).aF x, aje (S.metric t) (S.connection t) x,
          (S.connection t).laplacian (S.connection t).aF x +
            2 * (S.connection t).z6 x)‖ ≤ nu := by
  let jet : ℝ × E → J4 :=
    ah6 4 (fun z : ℝ × E => (S.metric z.1).jd z.2)
  have hsub : Icc (0 : ℝ) theta ×ˢ K ⊆ Ico 0 S.base.lifetime ×ˢ (univ : Set E) :=
    fun _ hp => ⟨⟨hp.1.1, hp.1.2.trans_lt lX⟩, mem_univ _⟩
  have hcont : Qn jet (Icc 0 theta ×ˢ K) := by
    apply continuousOn_pi.mpr
    intro j
    exact (rH.jOt S.base j).mono hsub
  have hcompact := (isCompact_Icc.prod hK).image_of_continuousOn hcont
  have hinv : jet '' (Icc 0 theta ×ˢ K) ⊆ nD.bTS 3 2 := by
    rintro _ ⟨p, _hp, rfl⟩
    exact nD.fU3 (S.metric p.1) 2 p.2
  obtain ⟨delta, hdelta, hbound⟩ := pLc hcompact hinv hnu
  refine ⟨delta, hdelta, ?_⟩
  intro t ht x hx J iJ
  have h := hbound (jet (t, x)) (mem_image_of_mem jet ⟨ht, hx⟩) J iJ
  have yA : nD.cbV 3 (jet (t, x)) =
      ((S.connection t).aF x, aje (S.metric t) (S.connection t) x,
        (S.connection t).laplacian (S.connection t).aF x +
          2 * (S.connection t).z6 x) := by
    change nD.cbV 3 (ah6 4
      (fun z : ℝ × E => (S.metric t).jd z.2) (0, x)) = _
    simpa only [dEm]
      using nD.ire (S.connection t) x
  rwa [yA] at h
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
theorem xAQ (T : ι → κ → ℝ) (S : κ → μ → ℝ) :
    ‖(WithLp.toLp 2 (fun p : ι × μ => ∑ k, T p.1 k * S k p.2) :
      Qa ℝ (ι × μ))‖ ≤
      ‖(WithLp.toLp 2 (fun p : ι × κ => T p.1 p.2) : Qa ℝ (ι × κ))‖ *
        ‖(WithLp.toLp 2 (fun p : κ × μ => S p.1 p.2) : Qa ℝ (κ × μ))‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, dqG, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, (∑ k, T i k ^ 2) * ∑ k, S k j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (T i) (fun k => S k j)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      exact Finset.sum_comm
theorem xAR (A : ι → κ → ℝ)
    (U : ι → μ → ℝ) (S : μ → κ → ℝ) :
    |∑ i, ∑ j, ∑ k, A i j * U i k * S k j| ≤
      ‖(WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : Qa ℝ (ι × κ))‖ *
        ‖(WithLp.toLp 2 (fun p : ι × μ => U p.1 p.2) : Qa ℝ (ι × μ))‖ *
        ‖(WithLp.toLp 2 (fun p : μ × κ => S p.1 p.2) : Qa ℝ (μ × κ))‖ := by
  have h := jTY (fun p : ι × κ => A p.1 p.2)
    (fun p : ι × κ => ∑ k, U p.1 k * S k p.2)
  simp only [Fintype.sum_prod_type, Finset.mul_sum, ← mul_assoc] at h
  refine h.trans ?_
  calc
    _ ≤ ‖(WithLp.toLp 2 (fun p : ι × κ => A p.1 p.2) : Qa ℝ (ι × κ))‖ *
        (‖(WithLp.toLp 2 (fun p : ι × μ => U p.1 p.2) : Qa ℝ (ι × μ))‖ *
        ‖(WithLp.toLp 2 (fun p : μ × κ => S p.1 p.2) : Qa ℝ (μ × κ))‖) :=
      mul_le_mul_of_nonneg_left (xAQ U S) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm
theorem xAS (c : κ → ℝ) (T : κ → ι → ℝ) :
    ‖(WithLp.toLp 2 (fun i => ∑ k, c k * T k i) : Qa ℝ ι)‖ ≤
      ‖(WithLp.toLp 2 c : Qa ℝ κ)‖ *
        ‖(WithLp.toLp 2 (fun p : κ × ι => T p.1 p.2) : Qa ℝ (κ × ι))‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow, dqG, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, (∑ k, c k ^ 2) * ∑ k, T k i ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun k => T k i)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qo M] [T3Space M]
theorem xyp {g : RiemannianMetric 3 M}
    (N : nJ g) {Lambda : ℝ} (aA9 : 1 < Lambda) :
    ∃ nu : ℝ, 0 < nu ∧
      ∀ {X : Type v} [Qb X]
        [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
        (h : RiemannianMetric 3 X) (D : aO h)
        (e : OpenPartialHomeomorph M X),
      Qh (𝓡 3) (𝓡 3) 1 e e.source → N.carrier ⊆ e.source →
      (∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
        h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
          Lambda * g.cV x w) →
      (∀ x ∈ N.carrier, N.connection.aF x ≤ D.aF (e x) + nu) →
      ∀ y ∈ N.core, ∀ r : ℝ, 0 < r →
        BddAbove (D.aF '' h.ball (e y) r) →
        aem h D (h.ball (e y) r) = r⁻¹ ^ 2 →
        r ≤ Lambda * N.ajj y := by
  obtain ⟨B, hB1, hB⟩ := Proofs.je.pHh N
  have am1 : 0 < B := zero_lt_one.trans_le hB1
  have alq : 0 < Lambda := zero_lt_one.trans aA9
  have lP1 : 0 < Lambda⁻¹ := inv_pos.mpr alq
  have afen : Lambda⁻¹ < 1 := (inv_lt_one₀ alq).mpr aA9
  have xg : 0 < 1 - Lambda⁻¹ ^ 2 := by nlinarith
  let nu := (1 - Lambda⁻¹ ^ 2) * B⁻¹ ^ 2 / 2
  have hnu : 0 < nu := half_pos (mul_pos xg (sq_pos_of_pos (inv_pos.mpr am1)))
  refine ⟨nu, hnu, ?_⟩
  intro X _ _ _ h D e hf hsource j4 hscalar y hy r hr hb hnorm
  let r0 := N.ajj y
  have hr0 : 0 < r0 := N.aOC y hy
  have chN : g.ball y r0 ⊆ e.source :=
    fun _ hz => hsource (N.aZP y hy (subset_closure hz))
  have azk : y ∈ g.ball y r0 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 3) y y < ENNReal.ofReal r0
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hr0
  by_contra hnot
  have abo : Lambda * r0 < r := lt_of_not_ge hnot
  have himage : e '' g.ball y r0 ⊆ h.ball (e y) r :=
    g.ir7 h e e.open_source hf alq
      j4 chN abo.le
  have hsup : r0⁻¹ ^ 2 ≤ r⁻¹ ^ 2 + nu := by
    rw [← N.a28 y hy, aem, ← image_eq_range]
    apply csSup_le ⟨N.connection.aF y,
      mem_image_of_mem N.connection.aF azk⟩
    rintro _ ⟨z, hz, rfl⟩
    have ca6 := N.aZP y hy (subset_closure hz)
    have hnew := le_csSup hb (mem_image_of_mem D.aF
      (himage (mem_image_of_mem e hz)))
    have dUJ : D.aF (e z) ≤ r⁻¹ ^ 2 := by
      simpa only [← hnorm, aem, image_eq_range] using hnew
    exact (hscalar z ca6).trans (add_le_add dUJ le_rfl)
  have b9g : B⁻¹ ^ 2 ≤ r0⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_pos.mpr am1).le
      ((inv_le_inv₀ am1 hr0).mpr (hB y hy).2) 2
  have o8 : nu < (1 - Lambda⁻¹ ^ 2) * r0⁻¹ ^ 2 := by
    have hle := mul_le_mul_of_nonneg_left b9g xg.le
    dsimp [nu] at *
    nlinarith [mul_pos xg (sq_pos_of_pos (inv_pos.mpr am1))]
  have hrinv : r⁻¹ ^ 2 ≤ Lambda⁻¹ ^ 2 * r0⁻¹ ^ 2 := by
    have h := pow_le_pow_left₀ (inv_pos.mpr hr).le
      ((inv_le_inv₀ hr (mul_pos alq hr0)).mpr abo.le) 2
    simpa only [mul_inv, mul_pow] using h
  nlinarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem pFA
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (x : V) (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    (u v w : V) :
    let B := fun a b y => D1.aeZ a b y - D0.aeZ a b y
    D1.curvature x u v w - D0.curvature x u v w =
      fderiv ℝ (B v w) x u - fderiv ℝ (B u w) x v +
        B u (B v w x) x - B v (B u w x) x := by
  dsimp only
  rw [D1.bZJ, D0.bZJ]
  rw [fderiv_fun_sub ((D1.bZO x v w).differentiableAt (by simp))
      ((D0.bZO x v w).differentiableAt (by simp)),
    fderiv_fun_sub ((D1.bZO x u w).differentiableAt (by simp))
      ((D0.bZO x u w).differentiableAt (by simp))]
  simp only [sub_apply, hzero, sub_zero]
  abel
theorem xCg
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0) (D1 : aO g1)
    (x : V) (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    (b : Module.Basis (Fin n) ℝ V) (u v : V) :
    let B := fun a c y => D1.aeZ a c y - D0.aeZ a c y
    D1.e4 x u v - D0.e4 x u v =
      ∑ i, b.repr (fderiv ℝ (B u v) x (b i) - fderiv ℝ (B (b i) v) x u +
        B (b i) (B u v x) x - B u (B (b i) v x) x) i := by
  dsimp only
  rw [Proofs.M03.cR3 D1 x u v b,
    Proofs.M03.cR3 D0 x u v b, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = b.repr ((D1.curvature x (b i) u v : V) - (D0.curvature x (b i) u v : V)) i := by
      rw [map_sub, Finsupp.sub_apply]
      rfl
    _ = _ := congrArg (fun z : V => b.repr z i)
      (pFA D0 D1 x hzero (b i) u v)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open scoped BigOperators
namespace PoincareMT.je
local notation "Idx" => Fin 4 → Fin 3
local notation "Mat" => Fin 3 → Fin 3 → ℝ
private theorem iwS (A : Mat) (H : Idx → ℝ)
    (sigma : Equiv.Perm (Fin 4)) :
    (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H (fun j => a (sigma j))) =
      ∑ a : Idx, A (a (sigma.symm 0)) (a (sigma.symm 1)) *
        A (a (sigma.symm 2)) (a (sigma.symm 3)) * H a := by
  let e : Idx ≃ Idx := Equiv.arrowCongr sigma.symm (Equiv.refl (Fin 3))
  apply Fintype.sum_equiv e
  intro a
  simp only [e, Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_def, Equiv.refl_apply,
    Equiv.apply_symm_apply]
  rfl
private def xDM : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)
private def xDN : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 2).trans (Equiv.swap 1 3)
theorem xzd
    (A : Mat) (hA : ∀ i j, A i j = A j i) (H : Idx → ℝ)
    (hH : ∀ a : Idx, H (fun j => a ((Equiv.swap 2 3) j)) = H a) :
    (∑ a : Idx, (A (a 0) (a 1) * A (a 2) (a 3) / 2) *
      (H ![a 2, a 0, a 1, a 3] + H ![a 2, a 1, a 0, a 3] -
        H ![a 2, a 3, a 0, a 1] - H ![a 0, a 2, a 1, a 3] -
        H ![a 0, a 1, a 2, a 3] + H ![a 0, a 3, a 2, a 1])) =
      ∑ a : Idx, cnH
        (WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => A p.1 p.2)) a * H a := by
  let X := ∑ a : Idx, A (a 0) (a 3) * A (a 1) (a 2) * H a
  let Y := ∑ a : Idx, A (a 0) (a 2) * A (a 1) (a 3) * H a
  let Z := ∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H a
  have hXY : X = Y := by
    let e : Idx ≃ Idx := Equiv.arrowCongr (Equiv.swap 2 3) (Equiv.refl (Fin 3))
    apply Fintype.sum_equiv e
    intro a
    change A (a 0) (a 3) * A (a 1) (a 2) * H a =
      A (a 0) (a 3) * A (a 1) (a 2) * H (fun j => a ((Equiv.swap 2 3) j))
    rw [hH a]
  have h1 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 2, a 0, a 1, a 3]) = X := by
    have h := iwS A H xDM
    convert h using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply congrArg H
      funext j
      fin_cases j <;> rfl
    · dsimp only [X]
      apply Finset.sum_congr rfl
      intro a _
      change A (a 0) (a 3) * A (a 1) (a 2) * H a =
        A (a 1) (a 2) * A (a 0) (a 3) * H a
      ring
  have h2 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 2, a 1, a 0, a 3]) = X := by
    have h := iwS A H (Equiv.swap 0 2)
    convert h using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply congrArg H
      funext j
      fin_cases j <;> rfl
    · dsimp only [X]
      apply Finset.sum_congr rfl
      intro a _
      change A (a 0) (a 3) * A (a 1) (a 2) * H a =
        A (a 2) (a 1) * A (a 0) (a 3) * H a
      rw [hA (a 2) (a 1)]
      ring
  have h3 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 2, a 3, a 0, a 1]) = Z := by
    have h := iwS A H xDN
    convert h using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply congrArg H
      funext j
      fin_cases j <;> rfl
    · dsimp only [Z]
      apply Finset.sum_congr rfl
      intro a _
      change A (a 0) (a 1) * A (a 2) (a 3) * H a =
        A (a 2) (a 3) * A (a 0) (a 1) * H a
      ring
  have h4 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 0, a 2, a 1, a 3]) = Y := by
    have h := iwS A H (Equiv.swap 1 2)
    convert h using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply congrArg H
      funext j
      fin_cases j <;> rfl
    · dsimp only [Y]
      apply Finset.sum_congr rfl
      intro a _
      rfl
  have h5 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 0, a 1, a 2, a 3]) = Z := by
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    congr 1
    funext j
    fin_cases j <;> rfl
  have h6 : (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) *
      H ![a 0, a 3, a 2, a 1]) = X := by
    have h := iwS A H (Equiv.swap 1 3)
    convert h using 1
    · apply Finset.sum_congr rfl
      intro a _
      congr 1
      apply congrArg H
      funext j
      fin_cases j <;> rfl
    · dsimp only [X]
      apply Finset.sum_congr rfl
      intro a _
      change A (a 0) (a 3) * A (a 1) (a 2) * H a =
        A (a 0) (a 3) * A (a 2) (a 1) * H a
      rw [hA (a 2) (a 1)]
  have hleft : (∑ a : Idx, (A (a 0) (a 1) * A (a 2) (a 3) / 2) *
      (H ![a 2, a 0, a 1, a 3] + H ![a 2, a 1, a 0, a 3] -
        H ![a 2, a 3, a 0, a 1] - H ![a 0, a 2, a 1, a 3] -
        H ![a 0, a 1, a 2, a 3] + H ![a 0, a 3, a 2, a 1])) =
      (X + X - Z - Y - Z + X) / 2 := by
    calc
      _ = (1 / 2 : ℝ) *
          ((∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 2, a 0, a 1, a 3]) +
          (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 2, a 1, a 0, a 3]) -
          (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 2, a 3, a 0, a 1]) -
          (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 0, a 2, a 1, a 3]) -
          (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 0, a 1, a 2, a 3]) +
          (∑ a : Idx, A (a 0) (a 1) * A (a 2) (a 3) * H ![a 0, a 3, a 2, a 1])) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [h1, h2, h3, h4, h5, h6]; ring
  have hright : (∑ a : Idx, cnH
      (WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => A p.1 p.2)) a * H a) =
      (X + Y) / 2 - Z := by
    have heq : (X + Y) / 2 - Z = (1 / 2 : ℝ) * X + (1 / 2 : ℝ) * Y - Z := by ring
    rw [heq]
    dsimp only [X, Y, Z, cnH]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hleft, hright, hXY]
  ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem xCu (g : RiemannianMetric n M) :
    vX (fun x (v : Fin 2 → Qc (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) := by
  classical
  constructor
  · intro x
    refine ⟨MultilinearMap.mk' (R := ℝ)
      (fun v : Fin 2 → Qc (𝓡 n) x => g.inner x (v 0) (v 1)) ?_ ?_,
      fun _ => rfl⟩
    · intro v i a b
      fin_cases i <;> simp [Function.update, map_add, add_apply]
    · intro v i r a
      fin_cases i <;> simp [Function.update, map_smul, smul_apply, smul_eq_mul]
  · intro U _ X hX
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact (hX 0).inner_bundle (hX 1)
theorem xCv {g : RiemannianMetric n M}
    (D : aO g) :
    D.j7 (fun x (v : Fin 2 → Qc (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) = 0 := by
  classical
  funext x v
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n) : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let X : Fin 2 → (y : M) → Qc (𝓡 n) y :=
    fun i => FiberBundle.extend E (v i.succ)
  have hX (i : Fin 2) : Qi (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (X i)) x :=
    (M04.avC (v i.succ)).contMDiffAt (e.open_baseSet.mem_nhds hx)
  have d7 := M04.bFF D (FiberBundle.extend E (v 0))
    ((hX 0).mdifferentiableAt (by simp)) ((hX 1).mdifferentiableAt (by simp))
  change mvfderiv (𝓡 n) (fun y => g.inner y (X 0 y) (X 1 y)) x (v 0) -
    ∑ i : Fin 2, g.inner x
      ((Function.update (fun j : Fin 2 => v j.succ) i (D.connection (X i) x (v 0))) 0)
      ((Function.update (fun j : Fin 2 => v j.succ) i (D.connection (X i) x (v 0))) 1) = 0
  simp only [X, FiberBundle.extend_apply_self] at d7
  dsimp only [X]
  rw [d7]
  simp [Fin.sum_univ_succ, Function.update]
theorem xyN
    (u : ℝ) (hu : u < 1) (q : aZ) (p : n6)
    (a : Fin 3 → Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
      (fun y (b : Fin 2 → Fin 3) =>
        ab6 u (chartAt (Qa ℝ (Fin 2)) q) y (b 0) (b 1)) p a = 0 := by
  let g := lN.ayN u hu
  let D := lN.eUl u hu
  let G : r6 3 (Qa ℝ (Fin 3)) 2 :=
    fun x v => g.inner x (v 0) (v 1)
  have h := pJ0 u hu D q G (xCu g)
    (lN.wP.symm p) a
  have hG : (fun y (b : Fin 2 → Fin 3) => G (lN.wP.symm y)
      (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (b j))) =
      fun y b => ab6 u (chartAt (Qa ℝ (Fin 2)) q) y
        (b 0) (b 1) := by
    funext y b
    exact (lN.eUr u hu q _ (b 0) (b 1)).trans
      (congrArg (fun z => ab6 u (chartAt (Qa ℝ (Fin 2)) q) z
        (b 0) (b 1)) (lN.wP.apply_symm_apply y))
  rw [hG, lN.wP.apply_symm_apply] at h
  have hz := congrArg (fun T => T (lN.wP.symm p)
    (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j))) (xCv D)
  exact h.symm.trans hz
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem pKA
    (u : ℝ) (hu : u < 1) (g1 : RiemannianMetric 3 E₃)
    (D0 : aO (lN.ayN u hu))
    (q : aZ) (B : abl) {U : Set E₃} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E₂ q) (lN.wP x) i j)
    (k : ℕ) {x : E₃} (hx : x ∈ U) (a : Fin (2 + k) → Fin 3) :
    D0.aaC
      (fun y (v : Fin 2 → Qc (𝓡 3) y) =>
        g1.inner y (v 0) (v 1) -
          (lN.ayN u hu).inner y (v 0) (v 1)) k x
      (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) =
      abt u (chartAt E₂ q) B k (lN.wP x) a := by
  let H : r6 3 E₃ 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN u hu).inner y (v 0) (v 1)
  change D0.aaC H k x
    (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (a j)) = _
  have hH : vX H := cCk _ _
  induction k generalizing x with
  | zero =>
    change g1.inner x _ _ - (lN.ayN u hu).inner x _ _ = _
    rw [hcoeff x hx, lN.eUr u hu q]
    rfl
  | succ k ih =>
    let T := D0.aaC H k
    have hT : vX T := lZw D0 H hH k
    change D0.j7 T x _ = _
    refine (pJ0 u hu D0 q T hT x a).trans ?_
    have heq (b : Fin (2 + k) → Fin 3) :
        (fun p : n6 => T (lN.wP.symm p)
          (fun j => EuclideanSpace.basisFun (Fin 3) ℝ (b j))) =ᶠ[𝓝 (lN.wP x)]
        (fun p => abt u (chartAt E₂ q) B k p b) := by
      have hV : IsOpen (lN.wP.symm ⁻¹' U) :=
        hU.preimage lN.wP.symm.continuous
      have hxV : lN.wP x ∈ lN.wP.symm ⁻¹' U := by
        simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hx
      filter_upwards [hV.mem_nhds hxV] with p hp
      have h := ih hp b
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    change awk u (chartAt E₂ q) _ (lN.wP x) a =
      awk u (chartAt E₂ q)
        (abt u (chartAt E₂ q) B k) (lN.wP x) a
    unfold awk
    congr 1
    · exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (a 0))) (heq (fun j => a j.succ)).fderiv_eq
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact (heq (Function.update (fun l => a l.succ) i j)).self_of_nhds
theorem xpW
    (g1 : RiemannianMetric 3 E₃)
    (D0 : aO (lN.ayN 0 (by norm_num)))
    (q : aZ) (B : abl) {U : Set E₃} (hU : IsOpen U)
    (hcoeff : ∀ x ∈ U, ∀ i j : Fin 3,
      g1.inner x (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j) =
      vh B (chartAt E₂ q) (lN.wP x) i j)
    (s : ℝ) (hx : lN.wP.symm (0, s) ∈ U) (k : ℕ) :
    let H : r6 3 E₃ 2 := fun y v =>
      g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
    ((lN.ayN 0 (by norm_num)).acp
      (D0.aaC H k)
      (lN.wP.symm (0, s))) ^ 2 =
      akP 0 (chartAt E₂ q) (chartAt E₂ q q, s)
        (abt 0 (chartAt E₂ q) B k (chartAt E₂ q q, s)) := by
  dsimp only
  let H : r6 3 E₃ 2 := fun y v =>
    g1.inner y (v 0) (v 1) - (lN.ayN 0 (by norm_num)).inner y (v 0) (v 1)
  have hH : vX H := cCk _ _
  have hT := lZw D0 H hH k
  rw [xA5 q s _ (hT.1 _)]
  congr 1
  funext a
  have h := pKA 0 (by norm_num) g1 D0 q B hU hcoeff k hx a
  simpa only [ContinuousLinearEquiv.apply_symm_apply, lN.aLa] using h
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.je
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
private theorem gH3 (v : V) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x : V => Bundle.TotalSpace.mk' V x (E := Qc (𝓡 n)) v) univ := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
theorem xBg {r : ℕ}
    (T : r6 n V r) (hT : vX T)
    (v : Fin r → V) : ContDiff ℝ ∞ (fun y => T y v) := by
  have h := hT.2 univ isOpen_univ (fun i _ => v i)
    (fun i => gH3 (v i))
  exact contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp h)
theorem pKa
    {g : RiemannianMetric n V} (D : aO g) {r : ℕ}
    (T : r6 n V r) (hT : vX T)
    (x : V) (hzero : ∀ u v : V, D.aeZ u v x = 0)
    (v : Fin (r + 1) → V) :
    D.j7 T x v =
      fderiv ℝ (fun y => T y (fun i => v i.succ)) x (v 0) := by
  let X : Fin (r + 1) → (y : V) → Qc (𝓡 n) y := fun i _ => v i
  have h := M04.bWh D hT isOpen_univ
    (fun i => gH3 (v i)) (mem_univ x)
  change M04.aHm D T X x =
    D.j7 T x v at h
  rw [← h]
  unfold M04.aHm
  simp only [X, mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
  have hz (i : Fin r) : D.connection (fun _ : V => v i.succ) x (v 0) = 0 :=
    hzero (v 0) (v i.succ)
  simp only [hz]
  obtain ⟨A, hA⟩ := hT.1 x
  simp only [hA, A.map_update_zero, Finset.sum_const_zero, sub_zero]
  rfl
theorem xCi
    {g0 g1 : RiemannianMetric n V} (D0 : aO g0)
    (x : V) (hzero : ∀ u v : V, D0.aeZ u v x = 0)
    (u v w : V) :
    let H : r6 n V 2 :=
      fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
    fderiv ℝ (fun y => g1.inner y v w) x u =
      D0.j7 H x ![u, v, w] := by
  let H : r6 n V 2 :=
    fun y z => g1.inner y (z 0) (z 1) - g0.inner y (z 0) (z 1)
  have d7 (g : RiemannianMetric n V) :
      DifferentiableAt ℝ (fun y => g.inner y v w) x := by
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : V → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have h := (gH3 v).inner_bundle
      (gH3 w)
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((h.contMDiffAt (by simp)).mdifferentiableAt (by simp))
  have hpair := M04.bFF D0 (fun _ : V => u) (x := x)
    (((gH3 v).contMDiffAt (by simp)).mdifferentiableAt (by simp))
    (((gH3 w).contMDiffAt (by simp)).mdifferentiableAt (by simp))
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at hpair
  change fderiv ℝ (fun y => g0.inner y v w) x u =
    g0.inner x (D0.aeZ u v x) w +
      g0.inner x v (D0.aeZ u w x) at hpair
  simp only [hzero, map_zero, zero_apply, zero_add] at hpair
  change _ = D0.j7 H x ![u, v, w]
  rw [pKa D0 H (cCk g0 g1)
    x hzero]
  change _ = fderiv ℝ (fun y => g1.inner y v w - g0.inner y v w) x u
  rw [fderiv_fun_sub (d7 g1) (d7 g0), sub_apply, hpair, sub_zero]
theorem iwF
    {g : RiemannianMetric n V} (D : aO g) {r : ℕ}
    (T : r6 n V r) (hT : vX T)
    (x : V) (hzero : ∀ u v : V, D.aeZ u v x = 0)
    (v : Fin (r + 1) → V) (u : V) :
    fderiv ℝ (fun y => D.j7 T y v) x u =
      D.j7 (D.j7 T) x (Fin.cons u v) := by
  symm
  exact pKa D (D.j7 T)
    (M04.aBA D hT) x hzero (Fin.cons u v)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI aaI.Bootstrap Proofs.wI
local notation "E" => cZ
noncomputable local instance afeB :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afeC :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
theorem pJB
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (ju : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) :
    nD.cbV 3 (ah6 4
      (fun z : ℝ × E => a6Z e initial.chart s hs z.2) (0, x)) =
      ((F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs (initial.chart x)) / ((F.parameters.h t)⁻¹ ^ 2),
        aje (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2)))
          (e.forward s hs (initial.chart x)) /
            ((F.parameters.h t)⁻¹ ^ 2) ^ (3 / 2 : ℝ),
        ((F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).laplacian
            (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)) +
          2 * (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).z6
            (e.forward s hs (initial.chart x))) / ((F.parameters.h t)⁻¹ ^ 2) ^ 2) := by
  let f := aVT initial
  have hV : IsOpen (F.n5.metric.ball 0 A) := f.open_source
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ f.open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U := by
    intro y hy
    exact himage ▸ mem_image_of_mem initial.chart hy
  have hcomp : Qh (𝓡 3) (𝓡 3) ∞ (e.forward s hs ∘ initial.chart)
      (F.n5.metric.ball 0 A) :=
    (e.aa6 s hs).comp initial.a4n hmap
  have hinv (y : E) (hy : y ∈ F.n5.metric.ball 0 A) :
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs ∘ initial.chart) y).IsInvertible :=
    rH.lMs e hU f (by
      change initial.chart '' F.n5.metric.ball 0 A ⊆ U
      rw [himage]) s hs hy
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
  have nQ : ah6 4
      (fun z : ℝ × E => a6Z e initial.chart s hs z.2) (0, x) =
      ah6 4 (fun z : ℝ × E => ((F.parameters.h t)⁻¹ ^ 2) •
        (F.metric (t + s / ((F.parameters.h t)⁻¹ ^ 2))).c7
          (e.forward s hs ∘ initial.chart) z.2) (0, x) := by
    funext j
    exact (heq.iteratedFDeriv ℝ j).self_of_nhds
  rw [nQ]
  exact pJC _
    (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))) hV hcomp
    (fun y hy => (hinv y hy).injective) (sq_pos_of_pos (inv_pos.mpr ju)) hx
theorem pJD
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6} {A : ℝ}
    {S : anL F.n5} {eta : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (ju : 0 < F.parameters.h t) (s : ℝ) (hs : s ∈ J)
    {x : E} (hx : x ∈ F.n5.metric.ball 0 A) :
    let h := F.parameters.h t
    let D := F.connection (t + s / (h⁻¹ ^ 2))
    let p := e.forward s hs (initial.chart x)
    nD.cbV 3 (ah6 4
      (fun z : ℝ × E => a6Z e initial.chart s hs z.2) (0, x)) =
      (h ^ 2 * D.aF p,
        h ^ 3 * aje (F.metric (t + s / (h⁻¹ ^ 2))) D p,
        h ^ 4 * (D.laplacian D.aF p + 2 * D.z6 p)) := by
  dsimp only
  rw [pJB e initial comparison ju s hs hx]
  have aoK : ((F.parameters.h t)⁻¹ ^ 2) ^ (3 / 2 : ℝ) =
      ((F.parameters.h t) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast (F.parameters.h t)⁻¹ 2,
      ← Real.rpow_mul (inv_nonneg.mpr ju.le)]
    norm_num
  rw [aoK]
  simp only [inv_pow, div_inv_eq_mul]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 16
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open aaI Proofs.wI
noncomputable local instance affh : Qf (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance affi : Ql ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance affj : Qf (afh 3) :=
  Prod.normedAddCommGroup
noncomputable local instance affk : Ql ℝ (afh 3) :=
  Prod.normedSpace
theorem xDA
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
        (i : Fin (F.event t ahL).w6) (c : ℝ), 0 < c → c ≤ theta →
      ∀ (U V : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) (Ico 0 c) U)
        (awG : rJ F (F.slice t) t
          ((F.parameters.h t)⁻¹ ^ 2) (Icc 0 c) V)
        (initial : asT F t ahL i A)
        (eta : ℝ), 0 < eta → eta ≤ adu →
      atT F S A eta e initial.chart → (F.parameters.h t) ^ 2 ≤ 1 →
      ∀ (hT : t + c / ((F.parameters.h t)⁻¹ ^ 2) ∈ F.lG)
        (_hnTop : Nonempty (F.slice (t + c / ((F.parameters.h t)⁻¹ ^ 2))).carrier),
      t + c / ((F.parameters.h t)⁻¹ ^ 2) ∈ abg O ∩ Ici start →
      ∀ (r : ℝ) (hr : r ∈ Ico 0 c)
        (hr' : t + r / ((F.parameters.h t)⁻¹ ^ 2) ∈
          Ico (F.event (t + c / ((F.parameters.h t)⁻¹ ^ 2)) hT).kQ
            (t + c / ((F.parameters.h t)⁻¹ ^ 2))),
      (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) →
      (∀ hs x, x ∈ V → HEq (awG.forward 0 hs x) x) →
      ∀ y : (F.slice t).carrier, y ∈ U → y ∈ V →
      ∀ x ∈ U, ((F.event (t + c / ((F.parameters.h t)⁻¹ ^ 2)) hT).abr
        ⟨t + r / ((F.parameters.h t)⁻¹ ^ 2), hr'⟩).symm (e.forward r hr x) ∈
          interior (F.event (t + c / ((F.parameters.h t)⁻¹ ^ 2)) hT).acu := by
  obtain ⟨K0, hK0, xGs⟩ := pKs.{u} standard aWv lX
  obtain ⟨A, hA, hA0, length, center, N, tolerance, a2B, hball, aby⟩ :=
    xGt standard aWv lX A0
  obtain ⟨fm4, fKd, _hetaSHalf, hscalar⟩ := xGs A hA
  obtain ⟨Z, ivO, hZ, fmZ, _hetaBHalf, xGu⟩ :=
    xGv.{u} standard aWv lX hA
  obtain ⟨pLe, fUC, _hetaNHalf, aaW⟩ :=
    xGw.{u} standard lX hA N hball a2B
  let K1 : ℝ := 13 * max K0 (Real.exp 4)
  have hK1 : 0 < K1 := mul_pos (by norm_num)
    ((Real.exp_pos 4).trans_le (le_max_right _ _))
  have hk : (0 : ℝ) < 1 / 4 := by norm_num
  let aeY := rH.flv.{u} hK0
    (rH.gE1 g0 (K := K1) (H := theta) hA hZ) hk
  let adu := min (1 / 2) (min fm4 (min ivO pLe))
  have aqQ : 0 < adu := lt_min (by norm_num) (lt_min fKd (lt_min fmZ fUC))
  refine ⟨A, adu, aeY, hA, hA0, aqQ, min_le_left _ _,
    rH.pqa.{u} _ _ _, ?_⟩
  intro F z5 S hS ab5 O constants setup start nO aKn aSb hdelta
    t ahL hn i c hc bBR U V e awG initial eta jh auU comparison cQ
    hT pKj htime r hr hr' based gH4 y hyU hyV
  have iv0 : eta ≤ fm4 :=
    auU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have lXn : eta ≤ ivO :=
    auU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have xGx : eta ≤ pLe :=
    auU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let q := aVT initial
  have htarget : q.target = U := comparison.choose_spec.2.2.2.1
  have hsource : q.source = g0.metric.ball 0 A := by
    change F.n5.metric.ball 0 A = g0.metric.ball 0 A
    rw [z5]
  have hU : IsOpen U := htarget ▸ q.open_target
  have hh := F.parameters.h_pos t (F.ao7 (F.aiI ahL))
  obtain ⟨G⟩ := rH.jNH P ab5 e hU hc q (le_of_eq htarget)
  let p : (⟨q.target, q.open_target⟩ : Opens (F.slice t).carrier) :=
    ⟨y, htarget.symm ▸ hyU⟩
  have fX5 (s : ℝ) (hs : s ∈ Ico 0 c) (x) (hx : x ∈ U) :
      (F.parameters.h t) ^ 2 *
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs x) ≤ K0 :=
    hscalar F z5 S hS t ahL hn i (Ico 0 c) U e initial eta jh iv0 comparison
      hh s hs (hs.2.le.trans bBR) x hx
  have kq := xGy P ab5 e hU q (le_of_eq htarget) G
    cQ fX5
  have xGz (x : cZ) (hx : x ∈ q.source) :
      ‖(G.flow.metric 0).c7 (rH.atK q p) x‖ ≤ Z :=
    xGu F z5 S hS t ahL hn i (Ico 0 c) U e initial eta jh lXn
      comparison G p ⟨le_rfl, hc⟩ x hx
  obtain ⟨s0, hs0, iJ⟩ := aaW F z5 S hS t ahL hn i c hc bBR U e
    initial eta jh xGx comparison G p
  have fTE : ∀ z J', ‖J' - aax (S.metric c).jd
      (rH.ah5.azv N z)‖ ≤ tolerance →
      (z, J') ∈ rH.dpQ
        (rH.ah5.azv N) (1 / 4) := by
    cases z5
    cases hS
    exact aby c ⟨hc.le, bBR⟩
  exact xF3 P hA hK0 hK1.le hZ hk ab5
    O setup aSb hdelta hh e awG hc bBR q hsource htarget G p fX5 kq
    xGz N hball (fun z => aax (S.metric c).jd
      (rH.ah5.azv N z)) hs0 fTE iJ hT htime r hr hr'
    based gH4 y hyU hyV
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {G : uO.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
noncomputable def bee
    (e : abI G C origin scale I U) (x : C.carrier) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ I then G.scalar (e.aaF s hs x) / scale else 0
theorem jT7
    (h04 : kD.{u})
    (e : abI G C origin scale I U) {x : C.carrier} (hx : x ∈ U)
    (s : ℝ) (hs : s ∈ I) :
    let p := e.aaF s hs x
    HasDerivWithinAt (bee e x)
      (((G.connection p.1).laplacian (G.connection p.1).aF p.2 +
        2 * (G.connection p.1).z6 p.2) / scale ^ 2) I s := by
  classical
  obtain ⟨b, y, delta, hdelta, aJ1⟩ := e.aAZ s hs x hx
  obtain ⟨hb, himage⟩ := aJ1 s hs (by simpa using hdelta)
  let J := I ∩ Metric.ball s delta
  let clock := fun u : ℝ => origin + u / scale
  have hsJ : s ∈ J := ⟨hs, Metric.mem_ball_self hdelta⟩
  have htime : MapsTo clock J (G.box b).interval := by
    intro u hu
    obtain ⟨hbu, _⟩ := aJ1 u hu.1 (by
      simpa only [Metric.mem_ball, Real.dist_eq] using hu.2)
    exact hbu
  have lB : HasDerivWithinAt clock (1 / scale) J s :=
    (((hasDerivAt_id s).div_const scale).const_add origin).hasDerivWithinAt
  have hderiv := ((h04.ay4 3 (G.box b).carrier.carrier (G.box b).interval
    (G.box b).flow (origin + s / scale) hb y).comp s lB htime).div_const scale
  have heq : ∀ u ∈ J, bee e x u =
      ((G.box b).flow.connection (clock u)).aF y / scale := by
    intro u hu
    obtain ⟨hbu, himage⟩ := aJ1 u hu.1 (by
      simpa only [Metric.mem_ball, Real.dist_eq] using hu.2)
    rw [bee, dif_pos hu.1]
    change G.scalar ⟨origin + u / scale, e.forward u hu.1 x⟩ / scale = _
    rw [himage, ← xBE G b (origin + u / scale) hbu y]
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ((G.box b).forward (clock s) hb) := by
    intro z
    exact (xBD G b (clock s) hb).isLocalDiffeomorphAt
      (𝓡 3) (𝓡 3) ∞ (mem_univ z)
  have ay2 := aKp.pER
    ((G.box b).flow.connection (clock s)) (G.connection (clock s))
    (h04.acO 3 (G.slice (clock s)).carrier
      (G.metric (clock s)) (G.connection (clock s))) hf
    (fun z v w => ((G.box b).amg (clock s) hb z v w).symm) y
  have akj := hderiv.congr_of_mem heq hsJ
  have apU :
      ((((G.box b).flow.connection (clock s)).laplacian
          ((G.box b).flow.connection (clock s)).aF y +
        2 * ((G.box b).flow.connection (clock s)).z6 y) * (1 / scale)) / scale =
      ((G.connection (clock s)).laplacian (G.connection (clock s)).aF
          (e.forward s hs x) +
        2 * (G.connection (clock s)).z6 (e.forward s hs x)) / scale ^ 2 := by
    rw [ay2, himage]
    simp only [div_eq_mul_inv]
    ring
  rw [apU] at akj
  apply akj.mono_of_mem_nhdsWithin
  exact inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hdelta))
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.je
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
theorem iwN
    {s : ℝ} (hs : s ∈ Ico (base - T / Q) base) (x : (F.slice s).carrier)
    (bau : Q ≤ (F.connection s).aF x) :
    bhI (F.metric s) (F.connection s) x
      (aTJ S B) := by
  let R := (F.connection s).aF x
  have a3W : 0 < Q := by linarith
  have aja : 0 < R := a3W.trans_le bau
  have gIe := iwL p hBase hT aN1 bau
    B.lVL hs
  have cho : Icc (s - B.duration / R) s ⊆ F.vO :=
    fun _ hu => O.adn (gIe hu).1
  have pLy : s ∈ Icc (s - B.duration / R) s :=
    ⟨sub_le_self _ (div_nonneg B.cRJ.le aja.le), le_rfl⟩
  have dUM := auz s ⟨(gIe pLy).1, hs.2⟩ (cho pLy) x
    (aCi.trans bau)
  rw [hC] at dUM
  apply xEJ S B F awR aPY hC s R x rfl
    (aAE.trans bau) cho (fun u hu => awX u (cho hu)) ?_
    (fun u hu _ => aGp u (gIe hu)) F.parameters.a3g
    (by linarith [S.setup.C_pos]) dUM
  intro u hu y hy
  have pLz : u ∈ Icc (s - B.duration / R) s := Ico_subset_Icc_self hu
  have h := auz u ⟨(gIe pLz).1, hu.2.trans hs.2⟩ (cho pLz) y
    ((aCi.trans bau).trans hy)
  simpa only [hC] using h
theorem xDI
    (h04 : kD.{u}) {W : al9 F}
    (H : apc W) {s : ℝ} (ht : s ∈ H.generalized.interval)
    (hs : s ∈ Ico (base - T / Q) base) (x : (H.generalized.slice s).carrier)
    (bau : Q ≤ H.generalized.scalar ⟨s, x⟩) :
    bhI (H.generalized.metric s) (H.generalized.connection s) x
      (aTJ S B) := by
  apply xBC h04 H ht
  apply iwN S B p O awR aPY hC
    hBase hT aN1 aAE aCi awX auz aGp hs
  simpa only [uO.scalar, H.aBH s ht] using bau
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem iwE
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {R A eta : ℝ}
    (hR : 0 < R) (hRA : R ≤ A) (jh : 0 < eta) (auU : eta ≤ 1 / 1000)
    {J : Set ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
      ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (based : ∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip
      (A * F.parameters.h t), HEq (e.forward 0 hzero y) y)
    {p : (F.slice t).carrier}
    (hp : p ∈ (F.metric t).ball ((F.event t hT).caps i).tip (R * F.parameters.h t)) :
    ∃ z ∈ F.n5.metric.ball 0 A,
      initial.chart z = p ∧ F.n5.metric.edist 0 z ≤ ENNReal.ofReal (2 * R) := by
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  have hA : 0 < A := hR.trans_le hRA
  have hpA : p ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) :=
    hp.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hRA hh.le))
  obtain ⟨z, hz, hzp⟩ := comparison.choose_spec.2.2.2.1.symm ▸ hpA
  have hd := Proofs.je.lXI hA e initial comparison hzero based
    hh jh auU hz
  rw [hzp] at hd
  have xFV : ((F.metric t).edist ((F.event t hT).caps i).tip p).toReal <
      R * F.parameters.h t := ENNReal.toReal_lt_of_lt_ofReal hp
  have abK : (F.parameters.h t)⁻¹ *
      ((F.metric t).edist ((F.event t hT).caps i).tip p).toReal < R := by
    have h := mul_lt_mul_of_pos_left xFV (inv_pos.mpr hh)
    have hid : (F.parameters.h t)⁻¹ * (R * F.parameters.h t) = R := by field_simp
    rwa [hid] at h
  have hreal : (F.n5.metric.edist 0 z).toReal ≤ 2 * R := by
    nlinarith only [hd, abK, hR]
  refine ⟨z, hz, hzp, ?_⟩
  rw [← ENNReal.ofReal_toReal (F.n5.metric.edist_ne_top 0 z)]
  exact ENNReal.ofReal_le_ofReal hreal
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.je
open Proofs.wI
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem xFU
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta Lambda : ℝ}
    {J : Set ℝ} {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J) (hbase : ∀ y ∈ U, HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (aA9 : 0 < Lambda)
    (aed : 1 ≤ (1 - eta) * Lambda ^ 2)
    {x : cZ} (hx : x ∈ F.n5.metric.ball 0 A)
    (v : Qc (𝓡 3) x) :
    F.n5.metric.cV x v ≤ Lambda *
      RiemannianMetric.cV
        (M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
          (sq_pos_of_pos (inv_pos.mpr hh)))
        (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
  let gQ : RiemannianMetric 3 (F.slice t).carrier :=
    M13.ado (F.metric t) ((F.parameters.h t)⁻¹ ^ 2)
      (sq_pos_of_pos (inv_pos.mpr hh))
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hU : IsOpen U := himage ▸ (aVT initial).open_target
  have hxU : initial.chart x ∈ U := himage ▸ mem_image_of_mem initial.chart hx
  have hcoeff : a6Z e initial.chart 0 hzero x v v =
      gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
        (mfderiv (𝓡 3) (𝓡 3) initial.chart x v) := by
    rw [ect,
      fXA hU e hzero hbase hxU]
    rfl
  have hl := (fXB e initial.chart comparison jh 0 hzero hx v).1
  have oq : S.metric 0 = F.n5.metric := S.base.aPW
  rw [oq, hcoeff] at hl
  let B := F.n5.metric.inner x v v
  let V := gQ.inner (initial.chart x) (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
    (mfderiv (𝓡 3) (𝓡 3) initial.chart x v)
  have hB : 0 ≤ B := by
    by_cases hv : v = 0
    · simp [B, hv]
    · exact (F.n5.metric.pos x v hv).le
  have hV : 0 ≤ V := by
    dsimp only [V]
    by_cases hv : mfderiv (𝓡 3) (𝓡 3) initial.chart x v = 0
    · simp [hv]
    · exact (gQ.pos _ _ hv).le
  change (1 - eta) * B ≤ V at hl
  have hbound : B ≤ Lambda ^ 2 * V := by
    calc
      B ≤ ((1 - eta) * Lambda ^ 2) * B := by nlinarith [mul_le_mul_of_nonneg_right aed hB]
      _ = Lambda ^ 2 * ((1 - eta) * B) := by ring
      _ ≤ Lambda ^ 2 * V := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  change Real.sqrt B ≤ Lambda * Real.sqrt V
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg aA9.le (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt hV]
  exact hbound
theorem pKJ
    {F : kW.{u}} {t : ℝ} {hT : t ∈ F.lG}
    [Nonempty (F.slice t).carrier] {i : Fin (F.event t hT).w6}
    {S : anL F.n5} {A eta Lambda : ℝ}
    (hA : 0 < A) {J : Set ℝ}
    (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
      ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
    (initial : asT F t hT i A)
    (comparison : atT F S A eta e initial.chart)
    (hzero : (0 : ℝ) ∈ J)
    (hbase : ∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
      HEq (e.forward 0 hzero y) y)
    (hh : 0 < F.parameters.h t) (jh : 0 < eta) (aA9 : 0 < Lambda)
    (aed : 1 ≤ (1 - eta) * Lambda ^ 2)
    {z : cZ} (hz : z ∈ F.n5.metric.ball 0 A) :
    (F.n5.metric.edist 0 z).toReal ≤ Lambda * (F.parameters.h t)⁻¹ *
      ((F.metric t).edist ((F.event t hT).caps i).tip (initial.chart z)).toReal := by
  let Q := (F.parameters.h t)⁻¹ ^ 2
  have hQ : 0 < Q := sq_pos_of_pos (inv_pos.mpr hh)
  let gQ : RiemannianMetric 3 (F.slice t).carrier := M13.ado (F.metric t) Q hQ
  let q := aVT initial
  have yT : Real.sqrt Q = (F.parameters.h t)⁻¹ := Real.sqrt_sq (inv_pos.mpr hh).le
  have hball : gQ.ball (q 0) A =
      (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t) := by
    have hrad : Real.sqrt Q * (A * F.parameters.h t) = A := by
      rw [yT]
      field_simp
    have h := M13.flW (F.metric t) Q hQ (q 0) (A * F.parameters.h t)
    rw [hrad] at h
    exact h.trans (congrArg (fun x => (F.metric t).ball x (A * F.parameters.h t))
      initial.dEb)
  have bmh : (0 : cZ) ∈ q.source := by
    change F.n5.metric.edist 0 0 < ENNReal.ofReal A
    rw [M36.baX]
    exact ENNReal.ofReal_pos.mpr hA
  have hcover : gQ.ball (q 0) A ⊆ q.target := by
    rw [hball]
    change (F.metric t).ball _ _ ⊆ initial.chart '' F.n5.metric.ball 0 A
    rw [comparison.choose_spec.2.2.2.1]
  have himage : q z ∈ gQ.ball (q 0) A := by
    rw [hball, ← comparison.choose_spec.2.2.2.1]
    exact mem_image_of_mem initial.chart hz
  have hbound (x : cZ) (hx : x ∈ q.source)
      (v : Qc (𝓡 3) x) :
      F.n5.metric.cV x v ≤ Lambda *
        gQ.cV (q x) (mfderiv (𝓡 3) (𝓡 3) q x v) :=
    xFU e initial comparison hzero hbase hh jh
      aA9 aed hx v
  have hd := pHJ F.n5.metric gQ
    q.toOpenPartialHomeomorph (q.contMDiffOn_toFun.of_le (by simp))
    (q.contMDiffOn_invFun.of_le (by simp)) bmh aA9 hcover hbound hz himage
  have jg := M13.b0d (F.metric t) gQ
    (Diffeomorph.refl (𝓡 3) (F.slice t).carrier ∞) Q hQ
    (M13.aNS (F.metric t) Q hQ) (q 0) (q z)
  change gQ.edist (q.toOpenPartialHomeomorph 0) (q.toOpenPartialHomeomorph z) = _ at jg
  rw [jg, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), yT] at hd
  have htip : q 0 = ((F.event t hT).caps i).tip := initial.dEb
  rw [htip] at hd
  have hqz : q z = initial.chart z := rfl
  rw [hqz] at hd
  simpa only [mul_assoc] using hd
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
local notation "V" => n6
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem lZb
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale I U)
    (coordinate : e8 → C.carrier) (s : ℝ) (hs : s ∈ I)
    (z : e8) :
    ∃ L : V →L[ℝ] V →L[ℝ] ℝ,
      ∀ v w, L v w = azP e coordinate s z v w := by
  let A : V →L[ℝ] E := (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) (coordinate z)).comp
    (mfderiv IC (𝓡 3) coordinate z)
  let H : E →L[ℝ] E →L[ℝ] ℝ := (F.metric (origin + s / scale)).inner
    (e.forward s hs (coordinate z))
  refine ⟨scale • H.bilinearComp A A, ?_⟩
  intro v w
  simp only [azP, dif_pos hs]
  rfl
private theorem xGn
    {F : kW.{u}} {C : l5.{u}}
    {origin scale : ℝ} {I J : Set ℝ} {U W : Set C.carrier}
    (e : rJ F C origin scale I U)
    (f : rJ F C origin scale J W) (hU : IsOpen U)
    {s : ℝ} (hs : s ∈ I) (ht : s ∈ J)
    (hmap : EqOn (e.forward s hs) (f.forward s ht) U)
    {x : C.carrier} (hx : x ∈ U) (v w : Qc (𝓡 3) x) :
    e.abL s hs x v w = f.abL s ht x v w := by
  have heq : e.forward s hs =ᶠ[𝓝 x] f.forward s ht := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hmap hy
  simp only [rJ.abL, heq.mfderiv_eq]
  exact congrArg (fun y : (F.slice (origin + s / scale)).carrier =>
    scale * (F.metric (origin + s / scale)).inner y
      (mfderiv (𝓡 3) (𝓡 3) (f.forward s ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (f.forward s ht) x w)) (hmap hx)
theorem xCq
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {origin scale : ℝ} {I J : Set ℝ}
    (U : TopologicalSpace.Opens C.carrier)
    (D : rJ F C origin scale I U)
    (old : rJ F C origin scale J N.carrier)
    (s : ℝ) (hs : s ∈ I) (hold : s ∈ J)
    (bId : ∀ x ∈ U, D.forward s hs x = old.forward s hold x)
    (gU : RiemannianMetric 3 U)
    (d7 : ∀ x : U, ∀ v w : Qc (𝓡 3) x,
      gU.inner x v w = D.abL s hs x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w))
    (theta : aZ) (c : ℝ)
    (dQ : Qj (𝓡 3) (𝓡 3) E U ∞)
    (hsource : dQ.source = Metric.ball 0 (1 / 2))
    (hmap : ∀ p ∈ Metric.ball (0 : E) (1 / 2),
      (dQ p).val = aku N theta c p)
    (hdomain : Metric.ball (0 : E) (1 / 2) ⊆ aL0 N c)
    {p : E} (hp : p ∈ Metric.ball 0 (1 / 2)) :
    gU.c7 dQ p =
      amj (azP old N.cO s) theta c p := by
  obtain ⟨L, hL⟩ := lZb old N.cO s hold
    (aw9 theta c p)
  have hd := pJP N U theta c dQ hsource hmap hp
  have hpoint : aku N theta c p ∈ U :=
    (hmap p hp) ▸ (dQ p).property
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
  rw [hv, hw, hmap p hp,
    xGn D old U.isOpen hs hold bId hpoint]
  rw [lZK _ theta c p L hL v w]
  simp only [azP, dif_pos hold]
  rw [cJh, cJh,
    ← dpN N theta c (hdomain hp),
    ← dpN N theta c (hdomain hp)]
  rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qo M] [T3Space M]
  [CompactSpace M] [SecondCountableTopology M]
theorem xuW
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b)) (t : Icc a b)
    (N : nJ (F.metric t.val)) (aeS : N.connection = F.connection t.val) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∃ N' : nJ (F.metric s.val),
      N'.epsilon = N.epsilon ∧ N'.aan = N.aan ∧
      N'.carrier = N.carrier ∧ N'.vQ = N.vQ ∧ N'.core = N.core ∧
      N'.aa4 = N.aa4 ∧ N'.connection = F.connection s.val := by
  classical
  obtain ⟨bR, hbR, hratio⟩ := xuU hC F t N aeS
  obtain ⟨bG, hbG, awQ⟩ := xuX hC F t N aeS
  obtain ⟨bE, hbE, ay2⟩ := xuY hC F t N aeS
  obtain ⟨bV, hbV, eUw⟩ := xuN hC F t N aeS
  have j6 := pHl hC hab F t N.j9
    (N.baK.trans aeS) isCompact_univ (subset_univ _)
  have fq := pHl hC hab F t N.tZ
    (N.bq1.trans aeS) isCompact_univ (subset_univ _)
  filter_upwards [hratio, awQ, ay2, eUw,
    xuK hC F t N aeS,
    xuL hC F t N aeS, j6, fq]
    with s hratio awQ ay2 eUw bs4 z9 j6 fq
  obtain ⟨E, hEe, _, bXv, _, ew5, _, ivN, _⟩ := j6
  obtain ⟨B, hBe, _, dmW, _, _, cBq, xuZ, _⟩ := fq
  have hbounded : BddAbove (range (F.connection s.val).aF) :=
    (isCompact_range (nD.atH (F.connection s.val)).continuous).bddAbove
  have ahJ (y : N.core) : ∃ r : ℝ, 0 < r ∧
      aem (F.metric s.val) (F.connection s.val)
        ((F.metric s.val).ball y.val r) = r⁻¹ ^ 2 ∧
      Qg (closure ((F.metric s.val).ball y.val r)) ∧
      closure ((F.metric s.val).ball y.val r) ⊆ N.carrier := by
    have gx9 := N.ebs y.property
    have fXr : y.val ∈ N.vQ := by
      have hsub : N.core ⊆ N.vQ := by
        rw [N.ar6]
        exact interior_subset
      exact hsub y.property
    obtain ⟨r, hr, _, hnorm, _⟩ := pG2
      (F.metric s.val) (F.connection s.val) y.val (hratio.1 y.val gx9)
    have hbdd : BddAbove ((F.connection s.val).aF ''
        (F.metric s.val).ball y.val r) := hbounded.mono (image_subset_range _ _)
    have w7 := pHi N E (F.connection s.val)
      ivN bXv ew5 fXr hr hbdd hnorm
    exact ⟨r, hr, hnorm, w7⟩
  choose radius aao hnormal hcompact hsubset using ahJ
  let rho : M → ℝ := fun y => if hy : y ∈ N.core then radius ⟨y, hy⟩ else 1
  have jD (y : M) (hy : y ∈ N.core) :
      0 < rho y ∧ aem (F.metric s.val) (F.connection s.val)
        ((F.metric s.val).ball y (rho y)) = (rho y)⁻¹ ^ 2 ∧
      Qg (closure ((F.metric s.val).ball y (rho y))) ∧
      closure ((F.metric s.val).ball y (rho y)) ⊆ N.carrier := by
    simp only [rho, dif_pos hy]
    exact ⟨aao ⟨y, hy⟩, hnormal ⟨y, hy⟩, hcompact ⟨y, hy⟩, hsubset ⟨y, hy⟩⟩
  have abH : E.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) =
      N.j9.region (-N.epsilon⁻¹) (-N.epsilon⁻¹ / 2) := by
    ext x
    simp only [d9.region, bXv, ew5]
  let H : nJ (F.metric s.val) := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aBZ := N.aBZ
    aan := N.aan
    axN := N.axN
    carrier := N.carrier
    rO := N.rO
    vQ := N.vQ
    aCB := N.aCB
    core := N.core
    aA1 := N.aA1
    ar6 := N.ar6
    puncture := N.puncture
    aqJ := N.aqJ
    aIN := N.aIN
    connection := F.connection s.val
    j9 := E
    afa := hEe.trans N.afa
    aoh := by rw [bXv]; exact N.aoh
    baK := ivN
    al8 := by rw [bXv]; exact N.al8
    aa4 := N.aa4
    tZ := B
    aA0 := hBe.trans N.aA0
    aEz := by rw [dmW]; exact N.aEz
    bq1 := xuZ
    ar5 := N.ar5.trans cBq.symm
    a87 := by rw [bXv]; exact N.a87
    aUy := by
      rw [abH]
      exact N.aUy
    aoY := N.aoY
    aFw := N.aFw
    bdR := N.bdR
    ahx := hratio.1
    aPT := bs4
    aKj := ⟨bR, hbR, hratio.2⟩
    aUB := z9
    ajj := rho
    aOC := fun y hy => (jD y hy).1
    a28 := fun y hy => (jD y hy).2.1
    aZP := fun y hy => (jD y hy).2.2.2
    boL := fun y hy => (jD y hy).2.2.1
    bkV := ⟨bV, hbV, fun y hy =>
      eUw y hy (rho y) (jD y hy).1 (jD y hy).2.1⟩
    aND := ⟨bG, hbG, awQ⟩
    aUC := ⟨bE, hbE, ay2⟩ }
  exact ⟨H, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {F : kW.{u}} {a b : ℝ}
theorem xuf
    (hC : kD.{u}) (S : az4 F.slice F.metric a b)
    (ha : a ∈ F.vO) (t : Icc a b)
    (N : aBD (S.flow.metric t.val) (S.flow.connection t.val) F.parameters.C) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ x ∈ N.carrier,
      ajR F s.val (S.identify s x)
        F.parameters.epsilon F.parameters.C := by
  let : CompactSpace (F.slice a).carrier := isCompact_univ_iff.mp (F.aLV a ha)
  filter_upwards [xud hC S.flow t N] with s hs
  obtain ⟨P, ign, _⟩ := hs
  let H := PoincareMT.je.lVr (S.identify s).symm
    (PoincareMT.je.gG7 (S.identify s)
      (rH.ebh F S s)) (F.connection s.val) (S.flow.connection s.val) P
  intro x hx
  apply ajR.component H
  change (S.identify s).symm (S.identify s x) ∈ P.carrier
  rw [(S.identify s).symm_apply_apply, ign]
  exact hx
theorem xlX
    (hC : kD.{u}) (S : az4 F.slice F.metric a b)
    (ha : a ∈ F.vO) (t : Icc a b)
    (times : ℕ → Icc a b) (points : ℕ → (F.slice a).carrier)
    (x : (F.slice a).carrier)
    (avE : Tendsto (fun n => (times n).val) atTop (𝓝 t.val))
    (aAW : Tendsto points atTop (𝓝 x))
    (hbad : ∀ n, ¬ ajR F (times n).val
      (S.identify (times n) (points n)) F.parameters.epsilon F.parameters.C)
    (N : aBD (F.metric t.val) (F.connection t.val) F.parameters.C) :
    S.identify t x ∉ N.carrier := by
  intro hx
  let : LocallyConnectedSpace (F.slice a).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) (F.slice a).carrier
  let P := PoincareMT.je.lVr (S.identify t)
    (rH.ebh F S t) (S.flow.connection t.val) (F.connection t.val) N
  have hxP : x ∈ P.carrier := hx
  have hopen : IsOpen P.carrier := by
    rw [P.arX]
    exact isOpen_connectedComponent
  have htime : Tendsto times atTop (𝓝 t) := tendsto_subtype_rng.mpr avE
  have ae8 := htime.eventually (xuf hC S ha t P)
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
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem xwy
    {F : kW.{u}} {C : l5.{u}}
    {origin a l H : ℝ} {U : Set C.carrier}
    (e : rJ F C origin 1 (Ioc a 0) U)
    (ha : a < 0) (hU : IsOpen U) (hne : U.Nonempty)
    (hl : l < origin + a) (hH : origin < H)
    (hJ : Ico l H ⊆ F.vO) :
    (∃ d b : ℝ, d < a ∧ 0 < b ∧ l ≤ origin + d ∧ origin + b < H ∧
      ∃ E : rJ F C origin 1 (Icc d b) U,
        ∀ s (hs : s ∈ Ioc a 0) (hs' : s ∈ Icc d b), ∀ x ∈ U,
          E.forward s hs' x = e.forward s hs x) ∨
    (∃ E : rJ F C origin 1 (Icc a 0) U,
      (∀ s (hs : s ∈ Ioc a 0) (hs' : s ∈ Icc a 0), ∀ x ∈ U,
        E.forward s hs' x = e.forward s hs x) ∧
      ∃ hT : origin + a / 1 ∈ F.lG,
        ∀ [Nonempty (F.slice (origin + a / 1)).carrier],
          ∃ i : Fin (F.event (origin + a / 1) hT).w6,
            (E.forward a ⟨le_rfl, ha.le⟩ '' U ∩
              ((F.event (origin + a / 1) hT).caps i).carrier).Nonempty) := by
  have acR : origin + a ∈ F.vO :=
    hJ ⟨hl.le, (show origin + a < origin by linarith only [ha]).trans hH⟩
  obtain ⟨E0, hE0⟩ := xw0 e ha hU acR
  have hJ0 : Icc l origin ⊆ F.vO :=
    fun _ ht => hJ ⟨ht.1, ht.2.trans_lt hH⟩
  rcases xw1 E0 ha hU hne hl hJ0 with
    bLA | hcap
  · obtain ⟨d, hda, hld, E1, hE1⟩ := bLA
    have pH6 : l < origin := hl.trans (by linarith only [ha])
    have horigin : origin ∈ F.vO := hJ ⟨pH6.le, hH⟩
    obtain ⟨t, hot, htH, hfree⟩ := rH.dpK F horigin hH
    let b := t - origin
    have hb : 0 < b := by dsimp only [b]; linarith only [hot]
    have hbH : origin + b < H := by simpa only [b, add_sub_cancel] using htH
    have hright : Icc origin (origin + b / 1) ⊆ F.vO := by
      intro s hs
      exact hJ ⟨pH6.le.trans hs.1, hs.2.trans_lt (by simpa only [div_one] using hbH)⟩
    have xw2 : Disjoint F.lG (Ioc origin (origin + b / 1)) := by
      simpa only [div_one, b, add_sub_cancel] using hfree
    obtain ⟨E, hE⟩ := xvX E1 hU
      (hda.trans ha).le hb hright xw2
    refine Or.inl ⟨d, b, hda, hb, hld, hbH, E, ?_⟩
    intro s hs hs' x hx
    have hs0 : s ∈ Icc a 0 := Ioc_subset_Icc_self hs
    have hs1 : s ∈ Icc d 0 := ⟨hda.le.trans hs0.1, hs0.2⟩
    exact (hE s hs1 hs' x).trans ((hE1 s hs0 hs1 x).trans (hE0 s hs hs0 x hx))
  · exact Or.inr ⟨E0, hE0, hcap⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.Proofs.je
theorem pIb
    {M : Type u} {X : Type v} [Qb M] [Qb X]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) X]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
    {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
    (D : Qj (𝓡 3) (𝓡 3) M X ∞)
    (d7 : ∀ x ∈ D.source, ∀ v w : Qc (𝓡 3) x,
      g.inner x v w = h.inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x v)
        (mfderiv (𝓡 3) (𝓡 3) D x w)) :
    ∀ y ∈ D.symm.source, ∀ v w : Qc (𝓡 3) y,
      h.inner y v w = g.inner (D.symm y) (mfderiv (𝓡 3) (𝓡 3) D.symm y v)
        (mfderiv (𝓡 3) (𝓡 3) D.symm y w) := by
  intro y hy v w
  have he : D.toOpenPartialHomeomorph.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨D.mdifferentiableOn (by simp), D.symm.mdifferentiableOn (by simp)⟩
  have hd : (mfderiv (𝓡 3) (𝓡 3) D (D.symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) D.symm y) =
        ContinuousLinearMap.id ℝ (Qc (𝓡 3) y) := he.comp_symm_deriv hy
  have hv : mfderiv (𝓡 3) (𝓡 3) D (D.symm y)
      (mfderiv (𝓡 3) (𝓡 3) D.symm y v) = v := congrArg (fun A => A v) hd
  have hw : mfderiv (𝓡 3) (𝓡 3) D (D.symm y)
      (mfderiv (𝓡 3) (𝓡 3) D.symm y w) = w := congrArg (fun A => A w) hd
  have hm := d7 (D.symm y) (D.map_target hy)
    (mfderiv (𝓡 3) (𝓡 3) D.symm y v) (mfderiv (𝓡 3) (𝓡 3) D.symm y w)
  rw [hv, hw] at hm
  have hright : D.toPartialEquiv (D.symm.toPartialEquiv y) = y := D.right_inv hy
  exact (hm.trans (congrArg (fun z : X => h.inner z v w) hright)).symm
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.Proofs.je
theorem iv8
    {F : kW.{u}} {C : l5.{u}} {origin : ℝ}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    (e : rJ F C origin (N.scale⁻¹ ^ 2)
      (Ioc (-1 : ℝ) 0) N.carrier)
    (hscalar : (F.connection (origin + 0 / (N.scale⁻¹ ^ 2))).aF
      (e.forward 0 (by constructor <;> norm_num) N.center) =
        N.connection.aF N.center)
    (acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP e N.cO)) :
    ∃ S : bfY F (origin + 0 / (N.scale⁻¹ ^ 2)) N.epsilon,
      S.b9.center = e.forward 0 (by constructor <;> norm_num) N.center := by
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  let chart := rH.aWD e N.rO 0 hzero
  let ep := chart.toOpenPartialHomeomorph
  have hep : (ep : C.carrier → (F.slice (origin + 0 / (N.scale⁻¹ ^ 2))).carrier) =
      e.forward 0 hzero := rfl
  have eLH : acF N.epsilon 0
      (azP e N.cO 0) :=
    ⟨acg.1 0 hzero, acg.2.choose, acg.2.choose_spec.1,
      acg.2.choose_spec.2 0 hzero⟩
  have lZ : acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP (F.metric (origin + 0 / (N.scale⁻¹ ^ 2)))
        (e.forward 0 hzero ∘ N.cO) z v w) := by
    apply eLH.congr_cylinder
    intro z hz v w
    have hzN : N.cO z ∈ N.carrier :=
      N.cCb.map_source ⟨mem_univ _, hz⟩
    have hNd := (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hed := ((e.aa6 0 hzero).contMDiffAt
      (N.rO.mem_nhds hzN)).mdifferentiableAt (by simp)
    have hchain := mfderiv_comp z hed hNd
    simp only [azP, dif_pos hzero, rJ.abL,
      oP, Function.comp_apply, hchain, ContinuousLinearMap.comp_apply]
  have hc : N.center ∈ N.cO '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [← N.amF]
    exact N.aay
  obtain ⟨⟨q, s⟩, ⟨_hq, hs⟩, hpoint⟩ := hc
  have hs0 : s = 0 := hs
  subst s
  have hdom : Ioo (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by simp only [add_zero, Subset.rfl]
  have wD : N.region (-N.epsilon⁻¹ + (0 : ℝ)) (N.epsilon⁻¹ + 0) ⊆ ep.source :=
    fun _ hx => hx.1
  let D := F.connection (origin + 0 / (N.scale⁻¹ ^ 2))
  have mo : 0 < D.aF (ep (N.cO (q, 0))) := by
    change 0 < (F.connection (origin + 0 / (N.scale⁻¹ ^ 2))).aF
      (e.forward 0 hzero (N.cO (q, 0)))
    rw [hpoint, hscalar]
    exact N.aiy
  have jg : N.scale = D.aF (ep (N.cO (q, 0))) ^
      (-1 / 2 : ℝ) := by
    change N.scale = (F.connection (origin + 0 / (N.scale⁻¹ ^ 2))).aF
      (e.forward 0 hzero (N.cO (q, 0))) ^ (-1 / 2 : ℝ)
    rw [hpoint, hscalar]
    exact N.aye
  have cmT : acF N.epsilon 0 (fun z v w => N.scale⁻¹ ^ 2 *
      oP (F.metric (origin + 0 / (N.scale⁻¹ ^ 2)))
        (fun z => ep (N.cO (z.1, z.2 + 0))) z v w) := by
    simpa only [hep, add_zero, Prod.mk.eta, Function.comp_def] using lZ
  let N' := N.flX ep chart.contMDiffOn chart.symm.contMDiffOn
    N.epsilon_pos N.aiJ hdom wD D q N.iO mo jg cmT
  have aKF := N.jPR ep chart.contMDiffOn chart.symm.contMDiffOn
    N.epsilon_pos N.aiJ hdom wD D q N.iO mo jg cmT rfl rfl
  have o7 : N'.carrier ⊆ e.forward 0 hzero '' N.carrier := by
    change (N.flX ep chart.contMDiffOn chart.symm.contMDiffOn
      N.epsilon_pos N.aiJ hdom wD D q N.iO mo jg cmT).carrier
        ⊆ e.forward 0 hzero '' N.carrier
    rw [aKF.1, hep]
  have apV : N'.cO = e.forward 0 hzero ∘ N.cO := by
    funext z
    change ep (N.cO (z.1, z.2 + 0)) =
      (e.forward 0 hzero ∘ N.cO) z
    simp only [hep, add_zero, Prod.mk.eta, Function.comp_apply]
  let pushed := iwa e N.rO hzero N.carrier (Subset.refl N.carrier)
  let d : rJ F (F.slice (origin + 0 / (N.scale⁻¹ ^ 2)))
      (origin + 0 / (N.scale⁻¹ ^ 2)) (N'.scale⁻¹ ^ 2) (Ioc (-1 : ℝ) 0) N'.carrier :=
    pushed.restrict (Subset.refl _) ordConnected_Ioc o7
  have mK : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (azP d N'.cO) := by
    apply acg.congr_cylinder
    intro s hs z hz v w
    rw [apV]
    have hNd := (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hzN : N.cO z ∈ N.carrier :=
      N.cCb.map_source ⟨mem_univ _, hz⟩
    exact (xxv e N.rO hzero N.carrier
      (Subset.refl N.carrier) s hs hNd hzN v w).symm
  refine ⟨{
    b9 := N'
    aaX := rfl
    a9U := rfl
    cylinder := d
    dpx := fun h x hx =>
      xxw e N.rO hzero N.carrier
        (Subset.refl N.carrier) h x (o7 hx)
    aj0 := mK }, ?_⟩
  exact congrArg (e.forward 0 hzero) hpoint
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {J : Set ℝ} {epsilon : ℝ}
theorem xt5 (F : bY 3 M J) (t : J)
    (N : amn (F.metric t.val) epsilon) :
    Qn (fun p : ℝ × N.model.carrier ↦
      aYV N.afY N.aCP
        (fun y v ↦ N.scale * bax (F.metric p.1) N.forward y v)
        ⌊epsilon⁻¹⌋₊ p.2) (J ×ˢ univ) := by
  let T : ℝ → r6 3 N.model.carrier 2 := fun s y v ↦
    N.scale * bax (F.metric s) N.forward y v -
      N.afY.inner y (v 0) (v 1)
  have hT (s : ℝ) : vX (T s) :=
    ((rH.fUG (F.metric s) N.aa6).const_mul
      N.scale).sub (rH.ev7 N.afY)
  have aLS (U : Set N.model.carrier) (hU : IsOpen U)
      (Y : Fin 2 → (y : N.model.carrier) → Qc (𝓡 3) y)
      (hY : ∀ i, Qh (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Qa ℝ (Fin 3)))
        ∞ (T% (Y i)) U) :
      Qh (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N.model.carrier ↦ T p.1 p.2 (fun i ↦ Y i p.2)) (J ×ˢ U) := by
    have an1 := (contMDiffOn_const (c := N.scale)).mul
      (xt6 F N.aa6 hU Y hY)
    have oq : Qh (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × N.model.carrier ↦ N.afY.inner p.2 (Y 0 p.2) (Y 1 p.2))
        (J ×ˢ U) :=
      ((rH.ev7 N.afY).2 U hU Y hY).comp
        contMDiffOn_snd (fun _ hp ↦ hp.2)
    exact an1.sub oq
  exact xt7 N.afY N.aCP T hT aLS
    ⌊epsilon⁻¹⌋₊
theorem xt4 (F : bY 3 M J) (t : J)
    (N : amn (F.metric t.val) epsilon) :
    ∀ᶠ s : J in 𝓝 t, ∃ P : amn (F.metric s.val) epsilon,
      P.carrier = N.carrier ∧ P.basepoint = N.basepoint ∧
        P.model = N.model ∧ P.scale = N.scale := by
  let error : J × N.model.carrier → ℝ := fun p ↦
    aYV N.afY N.aCP
      (fun y v ↦ N.scale * bax (F.metric p.1.val) N.forward y v)
      ⌊epsilon⁻¹⌋₊ p.2
  have yJ : Continuous error := by
    have hmap : Continuous (fun p : J × N.model.carrier ↦ (p.1.val, p.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have h := (xt5 F t N).comp_continuous hmap
      (fun p ↦ ⟨p.1.property, mem_univ p.2⟩)
    exact h
  obtain ⟨b, hb, hbound⟩ := N.aj0
  let b' := (b + epsilon ^ 2) / 2
  have hbb' : b < b' := by dsimp only [b']; linarith
  have hb' : b' < epsilon ^ 2 := by dsimp only [b']; linarith
  have iJ : ∀ᶠ s : J in 𝓝 t, ∀ x ∈ (univ : Set N.model.carrier), error (s, x) < b' := by
    apply N.bSX.eventually_forall_of_forall_eventually
    intro x _
    have hold : error (t, x) ≤ b := hbound x
    exact (yJ.continuousAt (x := (t, x))).eventually
      (Iio_mem_nhds (hold.trans_lt hbb'))
  filter_upwards [iJ] with s hs
  refine ⟨{
    epsilon_pos := N.epsilon_pos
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
    aj0 := ⟨b', hb', fun x ↦ (hs x (mem_univ x)).le⟩
  }, rfl, rfl, rfl, rfl⟩
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xuF {g0 : k5}
    (standard : agj g0) {theta C c R : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1)
    (hC : 0 < C) (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ R < A ∧ ∀ s ∈ Icc 0 theta,
      ∀ N : nJ (standard.flow.metric s),
        N.connection = standard.flow.connection s → N.aan ≤ C →
      ∀ x ∈ N.core,
        c ≤ (standard.flow.connection s).aF x →
        g0.metric.edist 0 x ≤ ENNReal.ofReal R →
        Qg (closure N.carrier) ∧ closure N.carrier ⊆ g0.metric.ball 0 A := by
  obtain ⟨Lambda, aA9, d7⟩ :=
    pHb standard aWv lX
  let d := C * c ^ (-1 / 2 : ℝ)
  have hd : 0 < d := mul_pos hC (Real.rpow_pos_of_pos hc _)
  let r := R + Lambda * d
  have hr : 0 < r := add_pos_of_nonneg_of_pos hR (mul_pos aA9 hd)
  refine ⟨r + 1, by linarith, ?_, ?_⟩
  · dsimp only [r]
    linarith [mul_pos aA9 hd]
  intro s hs N aeS hconstant x hx hscalar hxR
  have bFM : c ≤ N.connection.aF x := by
    simpa only [aeS] using hscalar
  have hball := PoincareMT.je.pE8
    N hconstant hc hx bFM
  have o7 : N.carrier ⊆ {y | g0.metric.edist 0 y ≤ ENNReal.ofReal r} := by
    intro y hy
    have azk : (standard.flow.metric s).edist x y < ENNReal.ofReal d := hball hy
    calc
      g0.metric.edist 0 y ≤ g0.metric.edist 0 x + g0.metric.edist x y :=
        M36.cuN g0.metric 0 x y
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal Lambda * (standard.flow.metric s).edist x y :=
        add_le_add hxR (d7 s hs x y)
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal Lambda * ENNReal.ofReal d :=
        add_le_add le_rfl (mul_le_mul' le_rfl azk.le)
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul aA9.le, ← ENNReal.ofReal_add hR
          (mul_pos aA9 hd).le]
  have hclosed : IsClosed {y | g0.metric.edist 0 y ≤ ENNReal.ofReal r} :=
    isClosed_le ((M36.cnk g0.metric).comp
      (continuous_const.prodMk continuous_id)) continuous_const
  have hclosure := closure_minimal o7 hclosed
  refine ⟨(M36.byJ g0 hr.le).of_isClosed_subset
    isClosed_closure hclosure, ?_⟩
  intro y hy
  exact (hclosure hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < r + 1)).mpr
    (by linarith))
theorem pHc {g0 : k5}
    (P : bTO.{u} g0) {theta C R : ℝ}
    (aWv : 0 ≤ theta) (lX : theta < 1) (hC : 0 < C) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ R < A ∧ ∀ s ∈ Icc 0 theta,
      ∀ N : nJ (P.agW.flow.metric s),
        N.connection = P.agW.flow.connection s → N.aan ≤ C →
      ∀ x ∈ N.core, g0.metric.edist 0 x ≤ ENNReal.ofReal R →
        Qg (closure N.carrier) ∧ closure N.carrier ⊆ g0.metric.ball 0 A := by
  obtain ⟨c, hc, apU⟩ := (Classical.choice P.eba).clO
  obtain ⟨A, hA, hRA, adJ⟩ := xuF
    P.agW aWv lX hC hc hR
  refine ⟨A, hA, hRA, ?_⟩
  intro s hs N aeS hconstant x hx hxR
  have htime : s ∈ Ico 0 P.agW.flow.base.lifetime := by
    rw [P.agW.aNY]
    exact ⟨hs.1, hs.2.trans_lt lX⟩
  have hden : 0 < 1 - s := by linarith [hs.2]
  have hfloor : c ≤ (P.agW.flow.connection s).aF x := by
    apply le_trans _ (apU s htime x)
    apply (le_div_iff₀ hden).mpr
    nlinarith [hc, hs.1]
  exact adJ s hs N aeS hconstant x hx hfloor hxR
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
private theorem lVO
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [CompactSpace M] [Nonempty M] (g : RiemannianMetric 3 M) (D : aO g) :
    ∃ p : M, aem g D univ = D.aF p ∧
      ∀ y : M, D.aF y ≤ D.aF p := by
  obtain ⟨p, _hp, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (nD.atH D).continuous.continuousOn
  have hbound (y : M) := hmax (mem_univ y)
  refine ⟨p, ?_, hbound⟩
  change sSup (range (fun y : (univ : Set M) => D.aF y.val)) = _
  have hb : BddAbove (range (fun y : (univ : Set M) => D.aF y.val)) := by
    refine ⟨D.aF p, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hbound y.val
  apply le_antisymm
  · apply csSup_le (s := range (fun y : (univ : Set M) => D.aF y.val))
      ⟨D.aF p, ⟨⟨p, mem_univ p⟩, rfl⟩⟩
    rintro _ ⟨y, rfl⟩
    exact hbound y.val
  · exact le_csSup hb ⟨⟨p, mem_univ p⟩, rfl⟩
theorem xmm
    (P : alX.{u}) (PS : cnA.{u})
    (C : ℝ) (hC : 1 ≤ C) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ 156 * (4 * (C + 1)) * d ≤ 1 ∧
      ∀ (F : kW.{u}) (origin Q : ℝ) (x : (F.slice origin).carrier),
        (F.connection origin).aF x = Q → 6 ≤ Q → Real.exp 4 ≤ Q →
        ∀ N : aBD (F.metric origin) (F.connection origin) (2 * C),
          x ∈ N.carrier →
        ∀ (U : TopologicalSpace.Opens (F.slice origin).carrier),
          (U : Set (F.slice origin).carrier) = N.carrier →
        ∀ a : ℝ, -d / Q ≤ a → a < 0 →
        ∀ e : rJ F (F.slice origin) origin 1 (Icc a 0) U,
          (∀ hs y, y ∈ U → HEq (e.forward 0 hs y) y) →
          (∀ t ∈ Icc (origin - d / Q) origin,
            aUJ (F.connection t) t) →
          (∀ t ∈ Ico (origin - d / Q) origin, ∀ y : (F.slice t).carrier,
            Q ≤ (F.connection t).aF y →
              ajR F t y F.parameters.epsilon C) →
          ∀ s : ℝ, ∀ hs : s ∈ Ioc a 0, ∀ y : U,
            (F.connection (origin + s / 1)).aF
              (e.forward s ⟨hs.1.le, hs.2⟩ y.val) < 4 * (C + 1) * Q := by
  let L := 4 * (C + 1)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have alq : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨B, hB, xmJ⟩ := pEq.{u} C
  obtain ⟨tau, kB, _htau1, bfI⟩ :=
    xmK PS P.m13 13 B (by norm_num) hB
  let d := min 1 (min (tau / L) (1 / (156 * L)))
  have hd : 0 < d := lt_min zero_lt_one (lt_min (div_pos kB alq) (by positivity))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hLd : L * d ≤ tau := by
    have hle : d ≤ tau / L := (min_le_right _ _).trans (min_le_left _ _)
    have h := (le_div_iff₀ alq).1 hle
    linarith
  have lVF : 156 * L * d ≤ 1 := by
    have hle : d ≤ 1 / (156 * L) := (min_le_right _ _).trans (min_le_right _ _)
    have h := (le_div_iff₀ (by positivity : 0 < 156 * L)).1 hle
    linarith
  refine ⟨d, hd, hd1, lVF, ?_⟩
  intro F origin Q x hxQ hQ6 dES N hx U hU a ha ha0 e he ab5 ae8
  simp only [neg_div] at ha
  have hQ : 0 < Q := by linarith
  let H := L * Q
  have hH : 0 < H := mul_pos alq hQ
  have hxU : x ∈ U := by change x ∈ (U : Set _); rw [hU]; exact hx
  have hcompact : Qg (U : Set (F.slice origin).carrier) := hU.symm ▸ N.compact
  have hconnected : IsConnected (U : Set (F.slice origin).carrier) := by
    rw [hU, N.arX]
    exact isConnected_connectedComponent
  let : CompactSpace U := isCompact_iff_compactSpace.mp hcompact
  let : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨G, yA⟩ := jSQ P ha0 U ⟨x, hxU⟩ e
  have jSS (y : U) :
      (G.connection origin).aF y =
        (F.connection origin).aF y.val := by
    have hpoint : (⟨origin + 0 / 1, e.forward 0 ⟨ha0.le, le_rfl⟩ y.val⟩ :
        (t : ℝ) × (F.slice t).carrier) = ⟨origin, y.val⟩ :=
      Sigma.ext (by simp) (he _ y.val y.property)
    have hs := congrArg (fun p : (t : ℝ) × (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hpoint
    exact (congrArg (fun t => (G.connection t).aF y)
      (show origin + 0 / 1 = origin by simp)).symm.trans
        (((yA 0 ⟨ha0, le_rfl⟩ y).2.1).trans hs)
  have gHa (y : U) : (G.connection origin).aF y < H / 4 := by
    rw [jSS]
    have hyN : y.val ∈ N.carrier := hU ▸ y.property
    have h := pEp N hx hxQ hyN
    have xg : (C / 3) * Q < H / 4 := by
      dsimp only [H, L]
      nlinarith
    exact h.trans xg
  let f (t : ℝ) := aem (G.metric t) (G.connection t) univ
  have hf : Qn f (Ioc (origin + a) origin) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (Proofs.je.lVP P.m04 G isCompact_univ)
  have hsup (t : ℝ) (y : U) : (G.connection t).aF y ≤ f t := by
    obtain ⟨p, hp, hmax⟩ := lVO (G.metric t) (G.connection t)
    exact (hmax y).trans_eq hp.symm
  have xmL : f origin < H / 4 := by
    obtain ⟨p, hp, _hmax⟩ := lVO (G.metric origin) (G.connection origin)
    exact hp.trans_lt (gHa p)
  let param (t : ℝ) := t - origin
  have u7 (t : ℝ) (ht : t ∈ Ioc (origin + a) origin) : param t ∈ Ioc a 0 := by
    dsimp only [param]
    constructor <;> linarith [ht.1, ht.2]
  have lB (t : ℝ) : origin + param t / 1 = t := by
    simp only [param, div_one, add_sub_cancel]
  have ko (t : ℝ) (ht : t ∈ Ioc (origin + a) origin) :
      t ∈ Icc (origin - d / Q) origin := by
    constructor
    · have nW : origin - d / Q ≤ origin + a := by linarith
      exact nW.trans ht.1.le
    · exact ht.2
  have hscalar (t : ℝ) (ht : t ∈ Ioc (origin + a) origin) (y : U) :
      (G.connection t).aF y =
        (F.connection (origin + param t / 1)).aF
          (e.forward (param t) ⟨(u7 t ht).1.le, (u7 t ht).2⟩ y.val) :=
    (congrArg (fun v => (G.connection v).aF y) (lB t)).symm.trans
      (yA (param t) (u7 t ht) y).2.1
  have hnorm (t : ℝ) (ht : t ∈ Ioc (origin + a) origin) (y : U) :
      (G.connection t).iQ y =
        (F.connection (origin + param t / 1)).iQ
          (e.forward (param t) ⟨(u7 t ht).1.le, (u7 t ht).2⟩ y.val) :=
    (congrArg (fun v => (G.connection v).iQ y) (lB t)).symm.trans
      (yA (param t) (u7 t ht) y).2.2
  intro s hs y
  by_contra hbad
  let t0 := origin + s / 1
  have ht0 : t0 ∈ Ioc (origin + a) origin := by
    dsimp only [t0]
    simp only [div_one]
    constructor <;> linarith [hs.1, hs.2]
  have xmM : H ≤ f t0 := by
    have hRy : H ≤ (G.connection t0).aF y := by
      rw [(yA s hs y).2.1]
      exact le_of_not_gt hbad
    exact hRy.trans (hsup t0 y)
  have hI : Icc t0 origin ⊆ Ioc (origin + a) origin :=
    fun _ ht => ⟨ht0.1.trans_le ht.1, ht.2⟩
  obtain ⟨c, hc, hfc, aw7, _hstrict⟩ := xmN ht0.2
    (hf.mono hI) xmM (xmL.trans (by linarith))
  have hcJ : c ∈ Ioc (origin + a) origin := ⟨ht0.1.trans_le hc.1, hc.2.le⟩
  have hJ : Icc c origin ⊆ Ioc (origin + a) origin :=
    fun _ ht => ⟨hcJ.1.trans_le ht.1, ht.2⟩
  let Gc : bY 3 U (Icc c origin) := {
    metric := G.metric
    connection := G.connection
    interval := ordConnected_Icc
    nontrivial := ⟨c, ⟨le_rfl, hc.2.le⟩, origin, ⟨hc.2.le, le_rfl⟩, hc.2.ne⟩
    smooth := G.smooth.mono (Set.prod_mono hJ Subset.rfl)
    equation := fun t ht z v w => (G.equation t (hJ ht) z v w).mono hJ
  }
  obtain ⟨p, hp, hmax⟩ := lVO (G.metric c) (G.connection c)
  have hpH : (Gc.connection c).aF p = H := hp.symm.trans hfc
  have aR9 (t : ℝ) (ht : t ∈ Icc c origin) (z : U) :
      (G.connection t).aF z ≤ H := (hsup t z).trans (aw7 t ht)
  have acn : ∀ t ∈ Icc c origin, ∀ z : U,
      (Gc.connection t).iQ z ≤ 13 * H := by
    intro t ht z
    change (G.connection t).iQ z ≤ 13 * H
    rw [hnorm t (hJ ht) z]
    apply lVG P
      (ab5 (origin + param t / 1) (by rw [lB]; exact ko t (hJ ht)))
      dES hL (mem_univ _)
    exact (hscalar t (hJ ht) z).symm.trans_le (aR9 t ht z)
  have hfloor : ∀ t ∈ Icc c origin, ∀ z : U,
      -H ≤ (Gc.connection t).aF z := by
    intro t ht z
    change -H ≤ (G.connection t).aF z
    rw [hscalar t (hJ ht) z]
    exact xmO
      (ab5 (origin + param t / 1) (by rw [lB]; exact ko t (hJ ht)))
      hQ6 hL (mem_univ _)
  obtain ⟨q, _hq, hqQ⟩ := pEF PS G isCompact_univ isOpen_univ
    hc.2.le hJ (mem_univ (⟨x, hxU⟩ : U))
  rw [jSS, hxQ] at hqQ
  let sc := param c
  have hsc : sc ∈ Ioc a 0 := u7 c hcJ
  let point (z : U) := e.forward sc ⟨hsc.1.le, hsc.2⟩ z.val
  have himage : e.forward sc ⟨hsc.1.le, hsc.2⟩ '' (U : Set (F.slice origin).carrier) =
      connectedComponent (point p) :=
    dUF e U.isOpen hcompact hconnected sc _ p.property
  have hpoint (z : U) : point z ∈ connectedComponent (point p) :=
    himage ▸ mem_image_of_mem _ z.property
  have xmP : (F.connection (origin + sc / 1)).aF (point p) = H :=
    (hscalar c hcJ p).symm.trans hpH
  have xmQ : (F.connection (origin + sc / 1)).aF (point q) ≤ Q :=
    (hscalar c hcJ q).symm.trans_le hqQ
  have o8 : (C / 6) * (F.connection (origin + sc / 1)).aF (point q) ≤
      (F.connection (origin + sc / 1)).aF (point p) := by
    rw [xmP]
    have hmul := mul_le_mul_of_nonneg_left xmQ (by linarith : 0 ≤ C / 6)
    dsimp only [H, L]
    nlinarith
  have hmap : ContMDiff (𝓡 3) (𝓡 3) ∞ point := by
    intro z
    exact ((e.aa6 sc ⟨hsc.1.le, hsc.2⟩ z.val z.property).contMDiffAt
      (U.isOpen.mem_nhds z.property)).comp z (contMDiff_subtype_val (n := ∞) z)
  have hm (z : U) (v w : Qc (𝓡 3) z) :
      (G.metric c).inner z v w = (F.metric (origin + sc / 1)).inner (point z)
        (mfderiv (𝓡 3) (𝓡 3) point z v) (mfderiv (𝓡 3) (𝓡 3) point z w) :=
    (congrArg (fun t => (G.metric t).inner z v w) (lB c)).symm.trans
      ((yA sc hsc z).1 v w).symm
  have awQ : ∀ z : U, 3 * H / 4 ≤ (Gc.connection c).aF z →
      ∀ v : Qc (𝓡 3) z, (Gc.metric c).inner z v v = 1 →
        |mvfderiv (𝓡 3) (Gc.connection c).aF z v| ≤
          B * (Gc.connection c).aF z ^ (3 / 2 : ℝ) := by
    intro z hz v hv
    have hzQ : Q ≤ (F.connection (origin + sc / 1)).aF (point z) := by
      have xg : Q ≤ 3 * H / 4 := by dsimp only [H, L]; nlinarith
      exact (xg.trans hz).trans_eq (hscalar c hcJ z)
    have xmR : origin + sc / 1 ∈ Ico (origin - d / Q) origin := by
      rw [lB c]
      exact ⟨(ko c hcJ).1, hc.2⟩
    have hcan := ae8 (origin + sc / 1) xmR (point z) hzQ
    have aWf := xmJ F (origin + sc / 1) (point p) (point q)
      (point z) (hpoint q) (hpoint z) o8 hcan
    have hunit : (F.metric (origin + sc / 1)).inner (point z)
        (mfderiv (𝓡 3) (𝓡 3) point z v) (mfderiv (𝓡 3) (𝓡 3) point z v) = 1 :=
      (hm z v v).symm.trans hv
    have eQ6 := M45.pEI
      (G.connection c) (F.connection (origin + sc / 1)) isOpen_univ hmap.contMDiffOn
      (fun w _hw => hm w) (mem_univ z) v
    change |mvfderiv (𝓡 3) (G.connection c).aF z v| ≤
      B * (G.connection c).aF z ^ (3 / 2 : ℝ)
    rw [eQ6, hscalar c hcJ z]
    exact ((F.connection (origin + sc / 1)).itY
      (point z) _ hunit).trans aWf.2.1
  have tO : H * (origin - c) ≤ tau := by
    have jSR := (ko c hcJ).1
    have htime : (origin - c) * Q ≤ d := (le_div_iff₀ hQ).1 (by linarith : origin - c ≤ d / Q)
    have abK := mul_le_mul_of_nonneg_left htime alq.le
    dsimp only [H]
    nlinarith [hLd]
  have hne := bfI U c origin H hc.2 hH Gc acn hfloor
    (aR9 c ⟨le_rfl, hc.2.le⟩) awQ tO gHa p
  exact hne hpH
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {g0 : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
theorem pIo
    (E : amG g0 K P slice metric T) (D : aO (metric T))
    (i : Fin E.w6) :
    D.aF (E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)) =
      (E.vP i).b9.scale⁻¹ ^ 2 := by
  rw [← PoincareMT.je.pEA E D i]
  exact xtT (E.ah7 i)
theorem pIp
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    {s : ℝ} (hs : 0 < s) (jg : s ≤ (E.vP i).b9.scale) :
    ENNReal.ofReal ((wI.cCp / 512) * s ^ 3) ≤
      m7 (metric T)
        ((metric T).ball
          (E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)) s) := by
  let R := E.ah7 i
  let c := R.collapse (E.vP i).b9.center
  have hcont : Continuous (fun y => R.metric.edist c y) :=
    (M36.cnk R.metric).comp (continuous_const.prodMk continuous_id)
  have hmeas : MeasurableSet (R.metric.ball c s) :=
    (isOpen_Iio.preimage hcont).measurableSet
  have hsub : E.atJ i '' R.metric.ball c s ⊆
      (metric T).ball (E.atJ i c) s := by
    rintro _ ⟨y, hy, rfl⟩
    exact (xxG E i c y).trans_lt hy
  exact (xtY R hs jg).trans
    ((xxH E i hmeas).symm.le.trans
      (measure_mono hsub))
theorem xxI
    (E : amG g0 K P slice metric T) (i : Fin E.w6) :
    E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center) ∈
      (E.caps i).carrier := by
  rw [← E.b6F i]
  refine mem_image_of_mem _ (frontier_subset_closure ?_)
  rw [← (E.ah7 i).bTK]
  exact mem_image_of_mem _ (E.vP i).b9.aay
theorem lX6
    (E : amG g0 K P slice metric T) (i : Fin E.w6)
    {z : (slice T).carrier} (hz : z ∈ (E.caps i).carrier) :
    (metric T).edist z
      (E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)) ≤
        ENNReal.ofReal (2 * (E.vP i).b9.scale * (g0.s9.radius + 5)) := by
  let c := E.atJ i ((E.ah7 i).collapse (E.vP i).b9.center)
  have hzc := (E.caps i).bTI hz
  have hcc := (E.caps i).bTI (xxI E i)
  change (metric T).edist (E.caps i).tip z ≤ _ at hzc
  change (metric T).edist (E.caps i).tip c ≤ _ at hcc
  have pIq : ENNReal.ofReal (P.h T * (g0.s9.radius + 5)) =
      ENNReal.ofReal ((E.vP i).b9.scale * (g0.s9.radius + 5)) := by
    rw [E.chg i]
  have hR : 0 ≤ (E.vP i).b9.scale * (g0.s9.radius + 5) :=
    mul_nonneg (E.vP i).b9.iO.le (by linarith [g0.s9.radius_pos])
  calc
    _ ≤ (metric T).edist z (E.caps i).tip + (metric T).edist (E.caps i).tip c :=
      M36.cuN (metric T) z (E.caps i).tip c
    _ ≤ ENNReal.ofReal ((E.vP i).b9.scale * (g0.s9.radius + 5)) +
        ENNReal.ofReal ((E.vP i).b9.scale * (g0.s9.radius + 5)) := by
      let : Bundle.RiemannianBundle (Qc (𝓡 3) : (slice T).carrier → Type _) :=
        ⟨(metric T).toRiemannianMetric⟩
      let : PseudoEMetricSpace (slice T).carrier :=
        PseudoEMetricSpace.ofRiemannianMetric (𝓡 3) (slice T).carrier
      change edist z (E.caps i).tip + edist (E.caps i).tip c ≤ _
      rw [edist_comm z (E.caps i).tip]
      exact add_le_add (hzc.trans_eq pIq) (hcc.trans_eq pIq)
    _ = _ := by
      rw [← ENNReal.ofReal_add hR hR]
      congr 1
      ring
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
theorem xlz
    {scale a : ℝ} (ha : a < 0) {U : Set (F.slice t).carrier}
    (e : rJ F (F.slice t) t scale (Ioc a 0) U)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x) :
    U ⊆ range (H.history.forward t ht) := by
  rw [H.b2n]
  intro x hx
  have hzero : (0 : ℝ) ∈ Ioc a 0 := ⟨ha, le_rfl⟩
  have he : (⟨t + 0 / scale, e.forward 0 hzero x⟩ : Σ s, (F.slice s).carrier) =
      ⟨t, x⟩ := Sigma.ext (by simp) (hbase hzero x hx)
  exact (congrArg (fun p : Σ s, (F.slice s).carrier =>
    p.2 ∈ aUP F p.1) he).mp (e.lVs hzero ⟨x, hx, rfl⟩)
theorem xlA {epsilon : ℝ}
    (N : bfY F t epsilon) :
    ∃ N' : zS H.generalized t epsilon,
      N'.center = H.history.inverse t ht N.b9.center ∧
      N'.scale = N.b9.scale ∧
      N'.carrier = H.history.forward t ht ⁻¹' N.b9.carrier := by
  rcases N with ⟨N, rfl, aeS, e, hbase, mK⟩
  have hU := xlz H ht (by norm_num : (-1 : ℝ) < 0) e hbase
  let N' := xlB H ht N aeS hU
  obtain ⟨d, yI, bEK⟩ :=
    xlC H ht N.rO e
  let d' := lVt H ht N.carrier d
  have hmaps : MapsTo N.cO (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
      (range (H.history.forward t ht)) :=
    fun _ hz => hU (N.cCb.map_source hz)
  have yP : ∀ h x, x ∈ N'.carrier →
      d'.aaF 0 h x = (⟨t, x⟩ : H.generalized.point) := by
    intro h x hx
    apply Sigma.ext (by simp [abI.aaF])
    have aar := yI 0 h (H.history.forward t ht x) hx
    have hcancel (s : ℝ) (hst : s = t) (hs : s ∈ H.generalized.interval)
        (y : (H.generalized.slice s).carrier)
        (heq : HEq (H.history.forward s hs y) (H.history.forward t ht x)) : HEq y x := by
      subst s
      exact heq_of_eq ((H.history.az5 t ht).injective
        (eq_of_heq heq))
    exact hcancel (t + 0 / N.scale⁻¹ ^ 2) (by simp)
      (lVu H ht e 0 h)
      (d.forward 0 h (H.history.forward t ht x))
      ((heq_of_eq aar).trans (hbase h _ hx))
  have acg : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (avJ d' N'.cO) := by
    apply lN.jRh _ mK
    intro s hs z hz v w
    have hzV : z ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨mem_univ _, hz⟩
    have hzN : N.cO z ∈ N.carrier := N.cCb.map_source hzV
    have hright : H.history.forward t ht (N'.cO z) = N.cO z :=
      H.history.z7 t ht (hU hzN)
    have jU : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N'.cO
        (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := N'.acz
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) (N'.cO z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N'.cO z) =
          mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO z := by
      rw [← mfderiv_comp z
        ((H.history.aa6 t ht).mdifferentiable (by simp) _)
        (((jU.mdifferentiableOn (by simp)) z hzV).mdifferentiableAt
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds hzV))]
      apply Filter.EventuallyEq.mfderiv_eq
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hzV] with q hq
      exact H.history.z7 t ht (hmaps hq)
    simp only [azP, avJ, dif_pos hs]
    rw [pEg H ht N.carrier d N.rO s hs
      (N'.cO z) (hright.symm ▸ hzN)]
    simp only [← ContinuousLinearMap.comp_apply, hderiv]
    rw [hright]
    exact (bEK s hs (N.cO z) hzN _ _).symm
  refine ⟨{
    epsilon_pos := N'.epsilon_pos
    center := N'.center
    aiy := N'.aiy
    scale := N'.scale
    iO := N'.iO
    bII := N'.aye
    carrier := N'.carrier
    rO := N'.rO
    coordinate := N'.coordinate
    cO := N'.cO
    cO_eq := N'.cO_eq
    acz := N'.acz
    dD := N'.dD
    aa3 := fun x hx => (N'.aa3 x hx).2
    dD_left := N'.dD_left
    dD_right := ?_
    afX := N'.afX
    lK := N'.lK
    amF := N'.amF
    aay := N'.aay
    abQ := N'.abQ
    alC := d'
    bWY := yP
    aj0 := acg
  }, rfl, rfl, rfl⟩
  intro x hx
  exact N'.cCb.right_inv hx
theorem xls {epsilon C : ℝ}
    (x : (H.generalized.slice t).carrier) (N : bfY F t epsilon)
    (hcenter : N.b9.center = H.history.forward t ht x) :
    Nonempty (aRg (F := H.generalized) t x epsilon C) := by
  obtain ⟨N', bdS, _, _⟩ := xlA H ht N
  refine ⟨aRg.b9 N' ?_⟩
  rw [bdS, hcenter, H.history.tA t ht x]
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option synthInstance.maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.je
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M] {J : Set ℝ} {F : bY n M J}
theorem xMk
    (jo : kD.{u}) {T d eta v K B r : ℝ}
    (hd : 0 < d) (jh : 0 < eta) (jU6 : eta < v) (hvd : v < d)
    (hK : 0 ≤ K) (hr : 0 < r) (ko : Icc (T - d) T ⊆ J)
    (hL : an6 F T d) (x : M) (path : adA F T 0 (d - eta))
    (hstart : path.curve 0 = x) (hmin : aEx F T 0 (d - eta) path)
    (afT : ag4 F T 0 (d - eta) path.curve ≤ B)
    (hscalar : ∀ t ∈ J, ∀ z : M, 0 ≤ (F.connection t).aF z)
    (hcompact : Qg (closure ((F.metric (T - d)).ball (path.curve (d - v)) r)))
    (j4 : ∀ t ∈ Icc (T - d) (T - d + v), ∀ z : M, ∀ w : Qc (𝓡 n) z,
      (F.metric t).inner z w w ≤ (F.metric (T - d)).inner z w w)
    (jU7 : ∀ t ∈ Icc (T - d) (T - d + v),
      ∀ z ∈ (F.metric (T - d)).ball (path.curve (d - v)) r,
        (F.connection t).aF z ≤ K)
    (y : M) (hy : y ∈ (F.metric (T - d)).ball (path.curve (d - v)) r) :
    aat F T x y (d - v / 2) ≤
      (B + (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d) /
        (2 * Real.sqrt (d - v / 2)) := by
  have hv : 0 < v := jh.trans jU6
  have lX : 0 < d - v / 2 := by linarith
  have l1P : d - v / 2 ≤ d := by linarith
  have hpoint : 0 < d - v := sub_pos.mpr hvd
  have pNw : d - v ≤ d - eta := by linarith
  have pNx : d - eta ≤ d := sub_le_self _ jh.le
  obtain ⟨xMl⟩ := hL.fNH 0 (d - eta) le_rfl path.ordered pNx path
    (hL.d7X 0 (d - eta) le_rfl path.ordered pNx path hmin)
  let R := xMl.path
  let q := path.curve (d - v)
  let c := Real.sqrt (d - v)
  have hc : 0 < c := Real.sqrt_pos.mpr hpoint
  have dNg : c < Real.sqrt (d - eta) := Real.sqrt_lt_sqrt hpoint.le (by linarith)
  have d39 : c < Real.sqrt (d - v / 2) := Real.sqrt_lt_sqrt hpoint.le (by linarith)
  obtain ⟨b0, hcb, hb⟩ := exists_between (lt_min dNg d39)
  have xMm : b0 < Real.sqrt (d - eta) := hb.trans_le (min_le_left _ _)
  have xMn : b0 < Real.sqrt (d - v / 2) := hb.trans_le (min_le_right _ _)
  have hIa : Icc 0 b0 ⊆ R.domain := by
    intro s hs
    apply R.adn
    exact ⟨by simpa only [Real.sqrt_zero] using hs.1, hs.2.trans xMm.le⟩
  have aFu : R.curve 0 = x := by
    have h := R.agrees 0 (show (0 : ℝ) ∈ abF 0 (d - eta) by
      exact ⟨by simp, Real.sqrt_nonneg _⟩)
    exact (h.trans (congrArg path.curve (zero_pow two_ne_zero))).trans hstart
  have hRc : R.curve c = q := by
    have h := R.agrees c (show c ∈ abF 0 (d - eta) by
      exact ⟨by simpa only [Real.sqrt_zero] using hc.le, dNg.le⟩)
    simpa only [c, Real.sq_sqrt hpoint.le] using h
  obtain ⟨gamma, kN, axj, aTx, hmap, oM⟩ :=
    xL7 (F.metric (T - d)) q y hr hcompact hy
  let beta (s : ℝ) := gamma (2 * (s ^ 2 - (d - v)) / v)
  have aam := pNu gamma kN d v
  have jU8 : beta c = q := by
    simp only [beta, c, Real.sq_sqrt hpoint.le, sub_self, mul_zero, zero_div, axj]
  have xMo : beta (Real.sqrt (d - v / 2)) = y := by
    dsimp only [beta]
    rw [Real.sq_sqrt lX.le]
    have apA : 2 * (d - v / 2 - (d - v)) / v = 1 := by field_simp; ring
    rw [apA, aTx]
  have affF : (∫ s in 0..c, Proofs.M09.aM7 F T R.curve s) ≤ B :=
    (xMp R hpoint pNw).trans_le
      ((pNy path hpoint pNw hscalar).trans afT)
  have affG := xMq jo F (F.metric (T - d))
    T d v K r hd hv hvd hK hr.le ko gamma kN hmap
    (fun s hs => (oM s hs).le) (fun t ht z _hz w => j4 t ht z w) jU7
  have l1Q : Icc (T - (d - v / 2)) T ⊆ J :=
    (Icc_subset_Icc (by linarith) le_rfl).trans ko
  have hden : 0 < 2 * Real.sqrt (d - v / 2) := by positivity
  apply le_of_forall_pos_le_add
  intro eps oQ
  obtain ⟨cQF, hzero, j6, aUe⟩ := xMe
    (F := F) jo T (d - v / 2) b0 c lX l1Q hc hcb xMn R.curve beta
    R.acq isOpen_univ hIa (subset_univ _) R.smooth aam.contMDiffOn
    (hRc.trans jU8.symm) (eps * (2 * Real.sqrt (d - v / 2))) (mul_pos oQ hden)
  have xMr : ag4 F T 0 (d - v / 2) cQF.curve ≤
      B + (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d +
        eps * (2 * Real.sqrt (d - v / 2)) := by
    linarith
  have dEF := Proofs.M09.cve hL lX l1P cQF
    (hzero.trans aFu) (j6.trans xMo)
  have hquot : (B + (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d +
      eps * (2 * Real.sqrt (d - v / 2))) / (2 * Real.sqrt (d - v / 2)) =
      (B + (K * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d) /
        (2 * Real.sqrt (d - v / 2)) + eps := by
    rw [add_div, mul_div_cancel_right₀ _ hden.ne']
  exact dEF.trans ((div_le_div_of_nonneg_right xMr hden.le).trans_eq hquot)
theorem l1v [CompactSpace M]
    (jo : kD.{u}) {T d eta v A B L a : ℝ}
    (hd : 0 < d) (jh : 0 < eta) (jU6 : eta < v) (hvd : v ≤ d / 2)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (alq : 0 < L) (ha : 0 < a) (hav : a ≤ v)
    (ko : Icc (T - d) T ⊆ J) (hL : an6 F T d)
    (x : M) (path : adA F T 0 (d - eta))
    (hstart : path.curve 0 = x) (hmin : aEx F T 0 (d - eta) path)
    (afT : ag4 F T 0 (d - eta) path.curve ≤ 3 * Real.sqrt d)
    (hscalar : ∀ t ∈ J, ∀ z : M, 0 ≤ (F.connection t).aF z)
    (hsec : ∀ t ∈ Icc (T - d) (T - d + v), ∀ z : M, ∀ w w' : Qc (𝓡 n) z,
      0 ≤ (F.connection t).jW z w w' w w')
    (jU7 : ∀ z ∈ closure ((F.metric (T - d)).ball (path.curve (d - v))
        (Real.sqrt a / (4 * A * B))),
      ∀ t ∈ Icc (T - d) (T - d + v), (F.connection t).aF z ≤ 8 * L)
    (aed : A * L * v ≤ 1 / 64) :
    ∀ y ∈ (F.metric (T - d + v / 2)).ball (path.curve (d - v))
        ((Real.sqrt a / (4 * A * B)) / 2),
      aat F T x y (d - v / 2) ≤ 2 := by
  let r := Real.sqrt a / (4 * A * B)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hv : 0 < v := jh.trans jU6
  have xMs : v < d := by linarith
  have htime : Icc (T - d) (T - d + v) ⊆ J :=
    (Icc_subset_Icc le_rfl (by linarith)).trans ko
  have j4 (t : ℝ) (ht : t ∈ Icc (T - d) (T - d + v)) (z : M)
      (w : Qc (𝓡 n) z) :
      (F.metric t).inner z w w ≤ (F.metric (T - d)).inner z w w :=
    jU0 F ht.1
      ((Icc_subset_Icc le_rfl ht.2).trans htime)
      (fun s hs => hsec s ((Icc_subset_Icc le_rfl ht.2) hs)) z w
  have hmid : T - d + v / 2 ∈ Icc (T - d) (T - d + v) := ⟨by linarith, by linarith⟩
  have d7 := pMS F hA alq hv.le htime hsec jU7 aed
  have xMt := pMR (F.metric (T - d))
    (F.metric (T - d + v / 2)) (path.curve (d - v)) hr (j4 _ hmid)
    (fun z hz w => (d7 _ hmid z hz w).1)
  intro y hy
  have ahL := xMt.2 hy
  have dEF := xMk jo hd jh jU6 xMs
    (by positivity : 0 ≤ 8 * L) hr ko hL x path hstart hmin afT hscalar
    (isClosed_closure.isCompact) j4
    (fun t ht z hz => jU7 z (subset_closure hz) t ht) y ahL
  have dCI := xMu hA hB ha hav
  have xMv := xMw hA alq.le hv.le aed
  have hnorm := xMx hd hv hvd xMv dCI
  have xMy : (3 * Real.sqrt d + ((8 * L) * v / 2 + 2 * r ^ 2 / v) * Real.sqrt d) /
        (2 * Real.sqrt (d - v / 2)) ≤
      (3 * Real.sqrt d + (8 * L * v + 2 * r ^ 2 / v) * Real.sqrt d) /
        (2 * Real.sqrt (d - v / 2)) := by
    apply div_le_div_of_nonneg_right ?_ (by positivity)
    have h := mul_nonneg alq.le hv.le
    have hmul := mul_le_mul_of_nonneg_right
      (show (8 * L) * v / 2 + 2 * r ^ 2 / v ≤ 8 * L * v + 2 * r ^ 2 / v by nlinarith)
      (Real.sqrt_nonneg d)
    linarith
  exact (dEF.trans xMy).trans hnorm.le
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xMz
    (P : cnA.{u}) [CompactSpace M]
    {J : Set ℝ} (F : bY 3 M J) {s t C L : ℝ} (q z : M)
    (hst : s ≤ t) (hJ : Icc s t ⊆ J) (hC : 1 ≤ C)
    (hscalar : ∀ p : M, 0 ≤ (F.connection s).aF p)
    (yP : C * (F.connection t).aF q ≤ L)
    (tW : L < (F.connection s).aF z) :
    ∃ p : M, (C / 6) * (F.connection s).aF p ≤
      (F.connection s).aF z := by
  obtain ⟨p, _hp, xMA⟩ := pEF P F (U := univ)
    isCompact_univ isOpen_univ hst hJ (mem_univ q)
  have hCpos : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  refine ⟨p, ?_⟩
  calc
    _ ≤ C * (F.connection s).aF p :=
      mul_le_mul_of_nonneg_right (by linarith) (hscalar p)
    _ ≤ C * (F.connection t).aF q :=
      mul_le_mul_of_nonneg_left xMA hCpos
    _ ≤ L := yP
    _ ≤ _ := tW.le
theorem pMF
    (P : cnA.{u}) [CompactSpace M]
    {J : Set ℝ} (G : bY 3 M J)
    (F : kW.{u}) {s t C L : ℝ} (q z : M)
    (phi : M → (F.slice s).carrier)
    (himage : ∀ p : M, phi p ∈ connectedComponent (phi z))
    (yA : ∀ p : M, (G.connection s).aF p =
      (F.connection s).aF (phi p))
    (hst : s ≤ t) (hJ : Icc s t ⊆ J) (hC : 1 ≤ C)
    (hscalar : ∀ p : M, 0 ≤ (G.connection s).aF p)
    (yP : C * (G.connection t).aF q ≤ L)
    (tW : L < (G.connection s).aF z) :
    ∃ p ∈ connectedComponent (phi z),
      (C / 6) * (F.connection s).aF p ≤
        (F.connection s).aF (phi z) := by
  obtain ⟨p, hp⟩ := xMz P G q z
    hst hJ hC hscalar yP tW
  refine ⟨phi p, himage p, ?_⟩
  simpa only [yA] using hp
theorem l1t
    (g : RiemannianMetric 3 M) (D : aO g)
    {A L r : ℝ} (hA : 0 < A) (hL : 0 < L) (q : M)
    (hr : r < (Real.sqrt (2 * L))⁻¹ / (8 * A))
    (hcenter : D.aF q ≤ 2 * L)
    (awQ : ∀ z : M, 2 * L ≤ D.aF z →
      aje g D z ≤ A * D.aF z ^ (3 / 2 : ℝ)) :
    ∀ z ∈ closure (g.ball q r), D.aF z ≤ 4 * L := by
  have yT : 0 < (Real.sqrt (2 * L))⁻¹ := by positivity
  have hsq : ((Real.sqrt (2 * L))⁻¹)⁻¹ ^ 2 = 2 * L := by
    rw [inv_inv, Real.sq_sqrt (by positivity : 0 ≤ 2 * L)]
  have hball := Proofs.wI.l1J g D
    (nD.atH D) hA yT q
    (by simpa only [hsq] using hcenter) (fun z _hz tW v hv =>
      (D.itY z v hv).trans
        (awQ z (by simpa only [hsq] using tW)))
  have hsubset : g.ball q r ⊆ {z | D.aF z ≤ 4 * L} := by
    intro z hz
    have l1R : z ∈ g.ball q ((Real.sqrt (2 * L))⁻¹ / (8 * A)) :=
      lt_of_lt_of_le hz (ENNReal.ofReal_le_ofReal hr.le)
    have h := hball z l1R
    rw [hsq] at h
    exact h.trans_eq (by ring)
  exact closure_minimal hsubset
    (isClosed_le (nD.atH D).continuous continuous_const)
theorem l1u
    (P : cnA.{u})
    {J : Set ℝ} (F : bY 3 M J) {b v A L r : ℝ} (q : M)
    (hv : 0 ≤ v) (hJ : Icc b (b + v) ⊆ J) (hA : 0 ≤ A) (hL : 0 < L)
    (z5 : ∀ z ∈ closure ((F.metric b).ball q r),
      (F.connection b).aF z ≤ 4 * L)
    (aWf : ∀ z ∈ closure ((F.metric b).ball q r), ∀ s ∈ Ioo b (b + v),
      4 * L < (F.connection s).aF z →
      |(F.connection s).laplacian (F.connection s).aF z +
          2 * (F.connection s).z6 z| ≤
        A * (F.connection s).aF z ^ 2)
    (aed : A * L * v ≤ 1 / 64) :
    ∀ z ∈ closure ((F.metric b).ball q r), ∀ s ∈ Icc b (b + v),
      (F.connection s).aF z < 8 * L := by
  intro z hz s hs
  have h := xMB P F z (by linarith)
    hJ hA (by positivity : 0 < 4 * L) (z5 z hz) (aWf z hz)
    (by nlinarith : A * (4 * L) * (b + v - b) ≤ 1 / 4) s hs
  linarith
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open M04 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afjJ :
    Qf (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afjK :
    Ql ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afjL :
    Qf (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afjM :
    Ql ℝ (afh 3) := Prod.normedSpace
theorem xQj
    {M : Type u} [Qb M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    {g : RiemannianMetric 3 M} (D : aO g)
    (f : Qj (𝓡 3) (𝓡 3) E M ∞)
    {K : Set E} (hK : Qg K) (bn8 : K ⊆ f.source) (a : ℝ)
    (hsec : ∀ x ∈ K, ∀ u v : Qc (𝓡 3) (f x),
      aO.afl g (f x) u v → a < D.oH (f x) u v) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ x ∈ K, ∀ J : afh 3,
      ‖J - aax (g.c7 f) x‖ ≤ delta →
      ∀ p ∈ a7S 3, J ∈ cS1 a p.1 p.2 := by
  have hJ : Qn (aax (g.c7 f)) K := by
    intro x hx
    exact (c2A (g.aii
      (f.contMDiffOn_toFun.contMDiffAt
        (f.open_source.mem_nhds (bn8 hx))))).continuousAt.continuousWithinAt
  obtain ⟨delta, hdelta, hbound⟩ := xQk
    hK (d7C 3) (aax (g.c7 f)) hJ a
    (fun x hx p hp => xQl D f
      (bn8 hx) a (hsec x hx) p hp)
  exact ⟨delta, hdelta, fun x hx J iJ p hp => hbound x hx p hp J iJ⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
theorem xO1
    {C : l5.{u}} (F : ℕ → kW.{u})
    (index : ℕ → ℕ) (base Q : ℕ → ℝ) (U : ℕ → Set C.carrier)
    (j : ℕ → ℕ) (T : ℝ) (d : ℕ → ℝ)
    (P : ∀ m k b, rJ (F (index k)) C
      (base (index k)) (Q (index k)) (Icc b 0) (U (j m)) → Prop)
    (ewX : ∀ m, ∀ᶠ k in atTop, ∃ b, b ≤ -(T + d m / 2) ∧
      ∃ E : rJ (F (index k)) C
        (base (index k)) (Q (index k)) (Icc b 0) (U (j m)), P m k b E) :
    ∃ eta : ℕ → ℕ, StrictMono eta ∧
      ∃ b : ∀ k m, m ≤ k → ℝ,
        (∀ k m hmk, b k m hmk ≤ -(T + d m / 2)) ∧
        ∃ E : ∀ k m (hmk : m ≤ k), rJ (F (index (eta k))) C
          (base (index (eta k))) (Q (index (eta k))) (Icc (b k m hmk) 0) (U (j m)),
          ∀ k m hmk, P m (eta k) (b k m hmk) (E k m hmk) := by
  classical
  obtain ⟨eta, jh, hrows⟩ :=
    Poincare.dBC ewX
  choose b hb E hE using hrows
  exact ⟨eta, jh, b, hb, E, hE⟩
theorem xO2
    {C : l5.{u}} (F : ℕ → kW.{u})
    (base Q : ℕ → ℝ) (U : ℕ → Set C.carrier)
    (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (j : ℕ → ℕ) (hsub : ∀ k, U k ⊆ U (j k))
    {T : ℝ} (hT : 0 < T) (d : ℕ → ℝ) (hd : ∀ k, 0 < d k)
    (b : ℕ → ℝ) (hb : ∀ k, b k ≤ -(T + d k / 2))
    (E : ∀ k, rJ (F k) C (base k) (Q k) (Icc (b k) 0) (U (j k)))
    (Z : ∀ k, C.carrier → ((F k).slice (base k + 0 / Q k)).carrier)
    (hzero : ∀ k (h0 : 0 ∈ Icc (b k) 0) x, x ∈ U (j k) →
      (E k).forward 0 h0 x = Z k x) :
    ∃ psi : ∀ k, Qj (𝓡 3) (𝓡 3) C.carrier
        ((F k).slice (base k + -T / Q k)).carrier ∞,
      (∀ k, (psi k).source = U k) ∧
      (∀ k, ∀ ht : -T ∈ Icc (b k) 0,
        ((psi k : C.carrier → _) = (E k).forward (-T) ht) ∧
        (((psi k).symm : _ → C.carrier) = (E k).inverse (-T) ht)) ∧
      (∀ k, 0 < Q k ∧ base k + -T / Q k ∈ (F k).vO ∧
        base k + -T / Q k ∈ Ico 0 (base k)) ∧
      ∀ m k, j m ≤ k → ∀ b' : ℝ, b' ≤ -(T + d m / 2) →
        ∀ E' : rJ (F k) C (base k) (Q k) (Icc b' 0) (U (j m)),
          (∀ (h0 : 0 ∈ Icc b' 0) x, x ∈ U (j m) → E'.forward 0 h0 x = Z k x) →
          ∀ ht : -T ∈ Icc b' 0, EqOn (psi k) (E'.forward (-T) ht) (U (j m)) := by
  classical
  have htime (k : ℕ) : -T ∈ Icc (b k) 0 :=
    ⟨by linarith [hb k, hd k], neg_nonpos.mpr hT.le⟩
  let er := fun k => (E k).restrict (Subset.refl (Icc (b k) 0))
    ordConnected_Icc (hsub k)
  let psi := fun k => rH.aWD (er k) (hU k) (-T) (htime k)
  refine ⟨psi, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro k
    have hQ := (E k).iO
    have hdom := (E k).afN (mem_image_of_mem _ (htime k))
    exact ⟨hQ, hdom, (F k).ao7 hdom,
      by linarith [div_neg_of_neg_of_pos (neg_neg_of_pos hT) hQ]⟩
  · intro m k hj b' hb' E' hzero' ht' x hx
    have hI : Icc (-T) 0 ⊆ Icc (b k) 0 := Icc_subset_Icc_left (htime k).1
    have hJ : Icc (-T) 0 ⊆ Icc b' 0 := Icc_subset_Icc_left ht'.1
    have hxk : x ∈ U (j k) := hsub k (hmono hj hx)
    exact ivo (E k) E' (neg_nonpos.mpr hT.le)
      hI hJ x hxk x hx ((hzero k _ x hxk).trans (hzero' _ x hx).symm)
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.je
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qd (Qa ℝ (Fin 3)) L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} (L : akC.{u} J) :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} (L : akC.{u} J) :
    Qm L.carrier.carrier := L.connectedSpace
private theorem pNN (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    {a b scale : ℝ} (ha : -H.toReal < a) (hab : a ≤ b) (hb : b < 0)
    (jg : 0 < scale) (x y : L.carrier.carrier) :
    ((L.flow.metric a).edist x y).toReal ≤ ((L.flow.metric b).edist x y).toReal +
      (12 * scale + 8 * (Q * H.toReal / (a + H.toReal)) / scale) * (b - a) := by
  have hJ : Icc a b ⊆ interior (acV H) := by
    rw [pNL hfinite]
    exact fun _ hτ => ⟨ha.trans_le hτ.1, hτ.2.trans_lt hb⟩
  have hΛ : 0 ≤ Q * H.toReal / (a + H.toReal) :=
    div_nonneg (mul_nonneg hQ.le (ecM hH hfinite).le) (by linarith)
  have hlocal : ∀ τ ∈ Icc a b, ∃ r : ℝ, y ∈ (L.flow.metric τ).ball x r ∧
      ∀ z ∈ (L.flow.metric τ).ball x r, ∀ v : Qc (𝓡 3) z,
        (L.flow.connection τ).e4 z v v ≤
          (Q * H.toReal / (a + H.toReal)) * (L.flow.metric τ).inner z v v := by
    intro τ hτ
    refine ⟨((L.flow.metric τ).edist x y).toReal + 1, ?_, fun z _ v =>
      (pNI h04 hH hfinite L hQ hQ0 ha hb.le τ hτ z v).2⟩
    change (L.flow.metric τ).edist x y < _
    conv_lhs => rw [← ENNReal.ofReal_toReal ((L.flow.metric τ).edist_ne_top x y)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  let : Qd (Qa ℝ (Fin (2 + 1))) L.carrier.carrier :=
    L.carrier.chartedSpace
  let : Qe (𝓡 (2 + 1)) ∞ L.carrier.carrier := L.carrier.isManifold
  have h := bY.toReal_edist_le_add_of_ricci_upper_on_balls h04 L.flow
    (by norm_num : 0 < (2 : ℕ)) hab hJ
    (fun τ hτ => L.complete τ (interior_subset (hJ hτ)))
    (fun τ hτ z v => (jVb h04 L τ (interior_subset (hJ hτ)) z v).1)
    hΛ jg x y hlocal
  norm_num only [Nat.cast_ofNat] at h
  exact h
theorem xMR (h04 : kD.{u})
    {H : ℝ≥0∞} (hH : 0 < H) (hfinite : H ≠ ⊤)
    (L : akC.{u} (acV H)) {Q : ℝ} (hQ : 0 < Q)
    (hQ0 : ∀ x : L.carrier.carrier, (L.flow.connection 0).aF x ≤ Q)
    {a b scale : ℝ} (ha : -H.toReal < a) (hab : a ≤ b) (hb : b ≤ 0)
    (jg : 0 < scale) (x y : L.carrier.carrier) :
    ((L.flow.metric a).edist x y).toReal ≤ ((L.flow.metric b).edist x y).toReal +
      (12 * scale + 8 * (Q * H.toReal / (a + H.toReal)) / scale) * (b - a) := by
  rcases lt_or_eq_of_le hb with bl4 | rfl
  · exact pNN h04 hH hfinite L hQ hQ0 ha hab bl4 jg x y
  rcases lt_or_eq_of_le hab with eaM | rfl
  · have hzero : (0 : ℝ) ∈ closure (Ioo a 0) := by
      rw [closure_Ioo eaM.ne]
      exact ⟨eaM.le, le_rfl⟩
    have hsub : Ioo a 0 ⊆ acV H := by
      rw [chS hfinite]
      exact fun _ hτ => ⟨ha.trans hτ.1, hτ.2.le⟩
    have hc : ContinuousWithinAt (fun τ => ((L.flow.metric τ).edist x y).toReal)
        (acV H) 0 :=
      pNJ h04 hH hfinite L hQ hQ0 x y
    exact ContinuousWithinAt.closure_le hzero continuousWithinAt_const
      ((hc.mono hsub).add (continuousWithinAt_const.mul
        (continuousWithinAt_id.sub continuousWithinAt_const)))
      (fun τ hτ => pNN h04 hH hfinite L hQ hQ0 ha hτ.1.le hτ.2 jg x y)
  · simp
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aKp
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M]
theorem xnr
    (hC : kD.{u}) {T : ℝ} (hT : 0 < T)
    (F : bY 3 M (Ico 0 T))
    (hpos : ∀ x : M, ∀ v w : Qc (𝓡 3) x,
      aO.afl (F.metric 0) x v w →
        0 < (F.connection 0).oH x v w)
    {eta : ℝ} (jh : 0 < eta) :
    ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ico 0 T, ∀ x : M,
      (F.metric t).inner x
        ((F.connection t).gradient (F.connection t).aF x)
        ((F.connection t).gradient (F.connection t).aF x) ≤
      eta * (F.connection t).aF x ^ 3 + K := by
  obtain ⟨delta, hdelta, _, ab5⟩ := lVX hC hT F hpos
  obtain ⟨r, hr, jG⟩ := jSV hT F hpos
  obtain ⟨epsilon, C, hepsilon, _, _, aiA⟩ :=
    xns hC hT F hpos
  have hR (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) :
      0 < (F.connection t).aF x := hr.trans_le (jG t ht x)
  have m5 (t : ℝ) (ht : t ∈ Ico 0 T) (x : M)
      (v : Qc (𝓡 3) x) (hv : (F.metric t).inner x v v = 1) :
      0 ≤ (F.connection t).e4 x v v :=
    (mul_nonneg hdelta.le (hR t ht x).le).trans (ab5 t ht x v hv)
  let beta := min (eta / 2) 1
  have aam : 0 < beta := lt_min (by positivity) (by norm_num)
  have iu0 : beta ≤ 1 := min_le_right _ _
  have xnt : beta ≤ eta / 2 := min_le_left _ _
  obtain ⟨L, hL, aQ9⟩ := xmY (C := C) hepsilon aam
  let H := fun s y => (F.metric s).inner y
    ((F.connection s).gradient (F.connection s).aF y)
    ((F.connection s).gradient (F.connection s).aF y) /
      (F.connection s).aF y +
    240 * ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3) -
      beta * (F.connection s).aF y ^ 2
  have hH0 : Continuous (H 0) :=
    (pEP (F.connection 0)
      (hC.acO 3 M (F.metric 0) (F.connection 0)) (hR 0 ⟨le_rfl, hT⟩) beta).continuous
  obtain ⟨C0, hC0⟩ := isCompact_univ.bddAbove_image hH0.continuousOn
  let gHi := max 0 C0
  have jqw : 0 ≤ gHi := le_max_left _ _
  have oC (x : M) : H 0 x ≤ gHi :=
    (hC0 ⟨x, mem_univ x, rfl⟩).trans (le_max_right _ _)
  have ewW := xnu hC F hR beta
  have bpX (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) : H t x ≤ gHi + L * T := by
    let W := fun y s => H s y - L * s - gHi
    let W' := fun y s => deriv (fun a => H a y) s - L
    have htime (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ Ico 0 T :=
      ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hinterior (s : ℝ) (hs : s ∈ Ioc 0 t) : s ∈ interior (Ico 0 T) := by
      rw [interior_Ico]
      exact ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hW : Qn (Function.uncurry W) (univ ×ˢ Icc 0 t) := by
      exact ((ewW.comp (continuous_snd.prodMk continuous_fst).continuousOn
        (fun z hz => ⟨htime z.2 hz.2, mem_univ z.1⟩)).sub
          (continuousOn_const.mul continuousOn_snd)).sub continuousOn_const
    have hderiv : ∀ y s, s ∈ Ioc 0 t →
        HasDerivWithinAt (W y) (W' y s) (Icc 0 t) s := by
      intro y s hs
      have hd := xnv hC F (hinterior s hs) y
        (hR s (htime s ⟨hs.1.le, hs.2⟩) y) beta
      convert ((hd.hasDerivAt.sub ((hasDerivAt_id s).const_mul L)).sub_const gHi).hasDerivWithinAt
        using 1 <;> first | rfl | simp only [W', H, mul_one]
    have hmax : ∀ y s, s ∈ Ioc 0 t → 0 < W y s →
        (∀ z, W z s ≤ W y s) → W' y s ≤ 0 * W y s := by
      intro y s hs _ hbound
      have hs' := htime s ⟨hs.1.le, hs.2⟩
      have hD := hC.acO 3 M (F.metric s) (F.connection s)
      have hnorm := jSW (F.connection s) hD y (m5 s hs' y)
      have xnw : IsLocalMax (H s) y := Filter.Eventually.of_forall (fun z => by
        have hz := hbound z
        dsimp only [W] at hz
        linarith only [hz])
      have ag1 := pEP (F.connection s) hD (hR s hs') beta
      have bgJ := (F.connection s).laplacian_nonpos_of_isLocalMax ag1 xnw
      have cf9 := xnx hC F (hinterior s hs)
        (hR s hs') y (m5 s hs' y) aam.le iu0
      have xny : (F.connection s).z6 y -
          (F.connection s).aF y ^ 2 / 3 ≤
            (F.connection s).aF y ^ 2 := by
        nlinarith only [hnorm.2, sq_nonneg ((F.connection s).aF y)]
      have a2z := aQ9 ((F.connection s).aF y)
        ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3)
        (hR s hs' y) xny (aiA s hs' y)
      change deriv (fun a => H a y) s ≤ (F.connection s).laplacian (H s) y +
        960 * (F.connection s).aF y *
          ((F.connection s).z6 y - (F.connection s).aF y ^ 2 / 3) -
        (4 * beta / 3) * (F.connection s).aF y ^ 3 at cf9
      change deriv (fun a => H a y) s - L ≤ 0 * W y s
      nlinarith only [cf9, bgJ, a2z]
    have hcomp := Poincare.acI.dyL hW hderiv hmax
      (fun y => by simpa only [W, mul_zero, sub_zero] using sub_nonpos.mpr (oC y))
    have h := hcomp x t ⟨ht.1, le_rfl⟩
    have hLt := mul_le_mul_of_nonneg_left ht.2.le hL
    dsimp only [W] at h
    linarith only [h, hLt]
  let C1 := gHi + L * T
  have hC1 : 0 ≤ C1 := add_nonneg jqw (mul_nonneg hL hT.le)
  obtain ⟨K, hK, b9n⟩ := xmZ (by positivity : 0 < eta / 2) hC1
  refine ⟨K, hK, ?_⟩
  intro t ht x
  have hRx := hR t ht x
  have hD := hC.acO 3 M (F.metric t) (F.connection t)
  have hnorm := jSW (F.connection t) hD x (m5 t ht x)
  have avZ := bpX t ht x
  have hquot : (F.metric t).inner x
      ((F.connection t).gradient (F.connection t).aF x)
      ((F.connection t).gradient (F.connection t).aF x) /
        (F.connection t).aF x ≤
          beta * (F.connection t).aF x ^ 2 + C1 := by
    dsimp only [H] at avZ
    change _ ≤ C1 at avZ
    linarith only [avZ, hnorm.1]
  have zQ := (div_le_iff₀ hRx).mp hquot
  have aj7 := b9n ((F.connection t).aF x) hRx
  have xnA := mul_le_mul_of_nonneg_right xnt (pow_nonneg hRx.le 3)
  nlinarith only [zQ, aj7, xnA]
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aKp
theorem xnN
    (F : kW.{u}) {origin a : ℝ} (ha : a ≤ 0)
    (hJ : Icc (origin + a) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U)
    (hcompact : Qg U) (hconnected : IsConnected U) :
    ∃ (b : ℝ) (hb : b ∈ Icc a 0),
      ∃ e : rJ F (F.slice origin) origin 1 (Icc b 0) U,
        (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) ∧
        (b = a ∨ ∃ hT : origin + b / 1 ∈ F.lG,
          ∀ [Nonempty (F.slice (origin + b / 1)).carrier],
            ∃ i : Fin (F.event (origin + b / 1) hT).w6,
              (e.forward b ⟨le_rfl, hb.2⟩ '' U ∩
                ((F.event (origin + b / 1) hT).caps i).carrier).Nonempty) := by
  classical
  obtain ⟨x0, hx0⟩ := hconnected.nonempty
  let Stop (b : ℝ) (hb : b ≤ 0)
      (e : rJ F (F.slice origin) origin 1 (Icc b 0) U) : Prop :=
    ∃ hT : origin + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (origin + b / 1)).carrier],
        ∃ i : Fin (F.event (origin + b / 1) hT).w6,
          (e.forward b ⟨le_rfl, hb⟩ '' U ∩
            ((F.event (origin + b / 1) hT).caps i).carrier).Nonempty
  let Q (c : ℝ) : Prop := ∃ (b : ℝ) (hb : b ∈ Icc c 0),
    ∃ e : rJ F (F.slice origin) origin 1 (Icc b 0) U,
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) ∧ (b = c ∨ Stop b hb.2 e)
  have horigin : origin ∈ F.vO := hJ ⟨by linarith, le_rfl⟩
  obtain ⟨initial, z5⟩ := je.iuR F origin horigin U
  have hQ0 : Q 0 := ⟨0, ⟨le_rfl, le_rfl⟩, initial, z5, Or.inl rfl⟩
  let events : Set ℝ := (fun s : ℝ => origin + s / 1) ⁻¹' F.lG
  have lB : StrictMono (fun s : ℝ => origin + s / 1) := by
    intro s t hst
    simpa only [div_one, add_comm] using add_lt_add_left hst origin
  have htime : Icc (origin + a / 1) (origin + 0 / 1) ⊆ F.vO := by
    simpa only [div_one, add_zero] using hJ
  have hfinite : (events ∩ Ioc a 0).Finite := by
    have hf := F.chl isCompact_Icc htime
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  have hord : ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0, s ≤ t →
      Disjoint events (Ioc s t) → Q t → Q s := by
    intro s hs t ht hst hfree hQt
    obtain ⟨b, hb, e, he, hstop⟩ := hQt
    rcases hstop with hstart | hstop
    · subst b
      rcases lt_or_eq_of_le hst with hst | heq
      · have cQ : Icc (origin + s / 1) (origin + t / 1) ⊆ F.vO := by
          intro z hz
          exact htime ⟨(lB.monotone hs.1).trans hz.1,
            hz.2.trans (lB.monotone ht.2)⟩
        have aGM : Disjoint F.lG
            (Ioc (origin + s / 1) (origin + t / 1)) := by
          apply Set.disjoint_left.mpr
          intro z hz hzI
          have hze : z - origin ∈ events := by
            simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
          exact Set.disjoint_left.mp hfree hze
            (by simp only [div_one] at hzI; constructor <;> linarith [hzI.1, hzI.2])
        obtain ⟨E, hE⟩ := Proofs.wI.fmO e hU
          ht.2 hst cQ aGM
        refine ⟨s, ⟨le_rfl, hs.2⟩, E, ?_, Or.inl rfl⟩
        intro h x hx
        rw [hE 0 ⟨ht.2, le_rfl⟩ h x]
        exact he _ x hx
      · subst s
        exact ⟨t, ⟨le_rfl, ht.2⟩, e, he, Or.inl rfl⟩
    · exact ⟨b, ⟨hst.trans hb.1, hb.2⟩, e, he, Or.inr hstop⟩
  have ae3 : ∀ c ∈ events ∩ Ioc a 0, Q c →
      ∃ d ∈ Icc a c, d < c ∧ Q d := by
    intro c hc hQc
    obtain ⟨b, hb, e, he, hstop⟩ := hQc
    have dqu (hstop : Stop b hb.2 e) : ∃ d ∈ Icc a c, d < c ∧ Q d := by
      obtain ⟨d, had, hdc⟩ := exists_between hc.2.1
      exact ⟨d, ⟨had.le, hdc.le⟩, hdc, b, ⟨hdc.le.trans hb.1, hb.2⟩,
        e, he, Or.inr hstop⟩
    rcases hstop with hstart | hstop
    · subst b
      let : Nonempty (F.slice (origin + c / 1)).carrier :=
        ⟨e.forward c ⟨le_rfl, hc.2.2⟩ x0⟩
      have hT : origin + c / 1 ∈ F.lG := hc.1
      let event := F.event (origin + c / 1) hT
      by_cases kS : ∃ i : Fin event.w6,
          (e.forward c ⟨le_rfl, hc.2.2⟩ '' U ∩ (event.caps i).carrier).Nonempty
      · apply dqu
        exact ⟨hT, fun [_] => kS⟩
      · have himage := je.dUF e hU hcompact hconnected
          c ⟨le_rfl, hc.2.2⟩ hx0
        have lrf : ∀ i : Fin event.w6,
            Disjoint (connectedComponent (e.forward c ⟨le_rfl, hc.2.2⟩ x0))
              (event.caps i).carrier := by
          intro i
          rw [← himage]
          exact Set.disjoint_left.mpr fun z hz bCD => kS ⟨i, z, hz, bCD⟩
        have hret : e.forward c ⟨le_rfl, hc.2.2⟩ '' U ⊆ interior event.at5 := by
          rw [himage]
          exact je.pEy event lrf
        let d := max a (event.kQ - origin)
        have had : a ≤ d := le_max_left _ _
        have hdc : d < c := by
          apply max_lt hc.2.1
          have ht := event.ag9
          simp only [div_one] at ht
          linarith
        have hd : event.kQ ≤ origin + d / 1 := by
          have h := le_max_right a (event.kQ - origin)
          dsimp only [d]
          simp only [div_one]
          linarith
        obtain ⟨E, hE⟩ := je.gHc e hU
          hc.2.2 hdc hT hd hret
        refine ⟨d, ⟨had, hdc.le⟩, hdc, d, ⟨le_rfl, hdc.le.trans hc.2.2⟩, E,
          ?_, Or.inl rfl⟩
        intro h x hx
        rw [hE 0 ⟨hc.2.2, le_rfl⟩ h x]
        exact he _ x hx
    · exact dqu hstop
  exact Proofs.wI.fWW ha hfinite Q hQ0 hord ae3
end PoincareMT.aKp
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xLE (g0 : k5)
    {bhH aZH : ℝ} (htip : 0 < bhH) (hmax : 0 < aZH) :
    ∃ k : ℝ, 0 < k ∧
      ∀ (M : Type u) [Qb M]
        [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        [Qk M] [Qo M] [T3Space M] [SecondCountableTopology M],
      ∀ (g : RiemannianMetric 3 M) (Q : ℝ) (hQ : 0 < Q),
      ∀ (e : OpenPartialHomeomorph cZ M),
        Qh (𝓡 3) (𝓡 3) 1 e e.source →
        Qh (𝓡 3) (𝓡 3) 1 e.symm e.target →
        ∀ A : ℝ, 2 * bhH + aZH ≤ A → e.source = g0.metric.ball 0 A →
          (∀ x ∈ e.source, ∀ v : Qc (𝓡 3) x,
            RiemannianMetric.cV (M13.ado g Q hQ) (e x)
              (mfderiv (𝓡 3) (𝓡 3) e x v) ≤ 2 * g0.metric.cV x v) →
          (∀ x ∈ e.source, ∀ v : Qc (𝓡 3) x,
            g0.metric.cV x v ≤
              2 * RiemannianMetric.cV (M13.ado g Q hQ) (e x)
                (mfderiv (𝓡 3) (𝓡 3) e x v)) →
          RiemannianMetric.ball (M13.ado g Q hQ) (e 0) bhH ⊆ e.target →
          ∀ z ∈ RiemannianMetric.ball (M13.ado g Q hQ) (e 0) bhH,
            ∀ r : ℝ, 0 < r → Real.sqrt Q * r ≤ aZH →
              ENNReal.ofReal (k * r ^ 3) ≤ m7 g (g.ball z r) := by
  obtain ⟨k, hk, hdensity⟩ := xLz g0 htip hmax
  refine ⟨k, hk, ?_⟩
  intro M _ _ _ _ _ _ _ g Q hQ e hf hi A hA hsource j4 jG hcover z hz r hr gIt
  exact xJL g hQ z k r
    (hdensity M (M13.ado g Q hQ) e hf hi A hA hsource j4 jG hcover
      z hz (Real.sqrt Q * r) (mul_pos (Real.sqrt_pos.mpr hQ) hr) gIt)
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
open Proofs.wI
theorem xK8
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {origin duration B r : ℝ} (a1V : 0 ≤ duration)
    (hB : 0 < B) (hr : 0 < r)
    (tO : 64 * B * r⁻¹ ^ 2 * duration ≤ 1)
    (htime : Icc (origin - duration) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty)
    (hscalar : ∀ x ∈ U, (F.connection origin).aF x ≤ 2 * r⁻¹ ^ 2)
    (apU : ∀ t ∈ Ioo (origin - duration) origin, t ∉ F.lG →
      ∀ x : (F.slice t).carrier, r⁻¹ ^ 2 ≤ (F.connection t).aF x →
        |(F.connection t).laplacian (F.connection t).aF x +
          2 * (F.connection t).z6 x| ≤ B * (F.connection t).aF x ^ 2)
    (hcap : ∀ t ∈ Ioc (origin - duration) origin,
      ∀ (hT : t ∈ F.lG) [Nonempty (F.slice t).carrier],
      ∀ i : Fin (F.event t hT).w6,
      ∀ x ∈ ((F.event t hT).caps i).carrier,
        4 * r⁻¹ ^ 2 < (F.connection t).aF x) :
    ∃ e : rJ F (F.slice origin) origin 1 (Icc (-duration) 0) U,
      (∀ h x, x ∈ U → HEq (e.forward 0 h x) x) ∧
      ∀ s hs x, x ∈ U →
        (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤
          4 * r⁻¹ ^ 2 := by
  classical
  have aB6 : 0 ≤ 64 * B * r⁻¹ ^ 2 := by positivity
  have adh (c : ℝ) (hc : c ∈ Icc (-duration) 0)
      (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
      (he : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
      (x : (F.slice origin).carrier) (hx : x ∈ U) :
      ∀ s ∈ Icc c 0, aUQ e x s ≤ 4 * r⁻¹ ^ 2 := by
    have hpoint : (⟨origin + 0 / 1, e.forward 0 ⟨hc.2, le_rfl⟩ x⟩ :
        (t : ℝ) × (F.slice t).carrier) = ⟨origin, x⟩ :=
      Sigma.ext (by simp) (he _ x hx)
    have hzero := congrArg (fun q : (t : ℝ) × (F.slice t).carrier =>
      (F.connection q.1).aF q.2) hpoint
    apply gH2 P ab5 e hx hc.2 hB hr
    · rw [byR e x 0 ⟨hc.2, le_rfl⟩, hzero]
      exact hscalar x hx
    · intro s hs hnot tW
      have dbJ : origin + s / 1 ∈ Ioo (origin - duration) origin := by
        simp only [div_one]
        constructor <;> linarith only [hc.1, hs.1, hs.2]
      have hR : r⁻¹ ^ 2 ≤ (F.connection (origin + s / 1)).aF
          (e.forward s (Ioo_subset_Icc_self hs) x) := by
        simpa only [byR e x s (Ioo_subset_Icc_self hs)] using tW
      simpa only [aUQ, cvb, dif_pos (Ioo_subset_Icc_self hs)]
        using apU _ dbJ hnot _ hR
    · exact (mul_le_mul_of_nonneg_left
        (by linarith only [hc.1] : -c ≤ duration) aB6).trans tO
  have horigin : origin ∈ F.vO := htime ⟨by linarith, le_rfl⟩
  obtain ⟨initial, z5⟩ := iuR F origin horigin U
  obtain ⟨e, he⟩ := pEz
    (neg_nonpos.mpr a1V) (by simpa only [sub_eq_add_neg] using htime)
    U hU hne initial z5 (by
      intro c hc e he hT _
      rintro _ ⟨x, hx, rfl⟩
      apply pNd F hT
        (hcap (origin + c / 1)
          (by simp only [div_one]; constructor <;> linarith only [hc.1, hc.2]) hT)
      have h := adh c ⟨hc.1.le, hc.2⟩ e he x hx c ⟨le_rfl, hc.2⟩
      simpa only [mem_ofPred_eq, byR e x c ⟨le_rfl, hc.2⟩] using h)
  refine ⟨e, he, ?_⟩
  intro s hs x hx
  have h := adh (-duration) ⟨le_rfl, neg_nonpos.mpr a1V⟩ e he x hx s hs
  simpa only [byR e x s hs] using h
theorem xK9
    (P : aBn.{u}) {F : kW.{u}}
    (ab5 : ai7 F)
    {origin duration r : ℝ} (hr : 0 < r) (azm : r ≤ 1 / 200)
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc (-duration) 0) U)
    (hscalar : ∀ s hs x, x ∈ U →
      (F.connection (origin + s / 1)).aF (e.forward s hs x) ≤
        4 * r⁻¹ ^ 2) :
    ∀ s hs x, x ∈ U →
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤
        52 * r⁻¹ ^ 2 := by
  intro s hs x hx
  exact ixw P
    (ab5 _ (e.afN (mem_image_of_mem _ hs))) hr azm _ (hscalar s hs x hx)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
theorem jTV
    (F : kW.{u}) {origin a : ℝ} (ha : a ≤ 0)
    (hJ : Icc (origin + a) origin ⊆ F.vO)
    (U : Set (F.slice origin).carrier) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ (b : ℝ) (hb : b ∈ Icc a 0),
      ∃ e : rJ F (F.slice origin) origin 1 (Icc b 0) U,
        (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) ∧
        (b = a ∨ ∃ hT : origin + b / 1 ∈ F.lG,
          ∀ [Nonempty (F.slice (origin + b / 1)).carrier],
            ∃ i : Fin (F.event (origin + b / 1) hT).w6,
              (e.forward b ⟨le_rfl, hb.2⟩ '' U ∩
                ((F.event (origin + b / 1) hT).caps i).carrier).Nonempty) := by
  classical
  obtain ⟨x0, hx0⟩ := hne
  let Stop (b : ℝ) (hb : b ≤ 0)
      (e : rJ F (F.slice origin) origin 1 (Icc b 0) U) : Prop :=
    ∃ hT : origin + b / 1 ∈ F.lG,
      ∀ [Nonempty (F.slice (origin + b / 1)).carrier],
        ∃ i : Fin (F.event (origin + b / 1) hT).w6,
          (e.forward b ⟨le_rfl, hb⟩ '' U ∩
            ((F.event (origin + b / 1) hT).caps i).carrier).Nonempty
  let Q (c : ℝ) : Prop := ∃ (b : ℝ) (hb : b ∈ Icc c 0),
    ∃ e : rJ F (F.slice origin) origin 1 (Icc b 0) U,
      (∀ hs x, x ∈ U → HEq (e.forward 0 hs x) x) ∧ (b = c ∨ Stop b hb.2 e)
  have horigin : origin ∈ F.vO := hJ ⟨by linarith, le_rfl⟩
  obtain ⟨initial, z5⟩ :=
    PoincareMT.je.iuR F origin horigin U
  have hQ0 : Q 0 := ⟨0, ⟨le_rfl, le_rfl⟩, initial, z5, Or.inl rfl⟩
  let events : Set ℝ := (fun s : ℝ => origin + s / 1) ⁻¹' F.lG
  have lB : StrictMono (fun s : ℝ => origin + s / 1) := by
    intro s t hst
    simpa only [div_one, add_comm] using add_lt_add_left hst origin
  have htime : Icc (origin + a / 1) (origin + 0 / 1) ⊆ F.vO := by
    simpa only [div_one, add_zero] using hJ
  have hfinite : (events ∩ Ioc a 0).Finite := by
    have hf := F.chl isCompact_Icc htime
    apply (hf.preimage lB.injective.injOn).subset
    intro s hs
    exact ⟨hs.1, lB.monotone hs.2.1.le, lB.monotone hs.2.2⟩
  have hord : ∀ s ∈ Icc a 0, ∀ t ∈ Icc a 0, s ≤ t →
      Disjoint events (Ioc s t) → Q t → Q s := by
    intro s hs t ht hst hfree hQt
    obtain ⟨b, hb, e, he, hstop⟩ := hQt
    rcases hstop with hstart | hstop
    · subst b
      rcases lt_or_eq_of_le hst with hst | heq
      · have cQ : Icc (origin + s / 1) (origin + t / 1) ⊆ F.vO := by
          intro z hz
          exact htime ⟨(lB.monotone hs.1).trans hz.1,
            hz.2.trans (lB.monotone ht.2)⟩
        have aGM : Disjoint F.lG
            (Ioc (origin + s / 1) (origin + t / 1)) := by
          apply Set.disjoint_left.mpr
          intro z hz hzI
          have hze : z - origin ∈ events := by
            simpa only [events, mem_preimage, div_one, add_sub_cancel] using hz
          exact Set.disjoint_left.mp hfree hze
            (by simp only [div_one] at hzI; constructor <;> linarith [hzI.1, hzI.2])
        obtain ⟨E, hE⟩ := wI.fmO e hU
          ht.2 hst cQ aGM
        refine ⟨s, ⟨le_rfl, hs.2⟩, E, ?_, Or.inl rfl⟩
        intro h x hx
        rw [hE 0 ⟨ht.2, le_rfl⟩ h x]
        exact he _ x hx
      · subst s
        exact ⟨t, ⟨le_rfl, ht.2⟩, e, he, Or.inl rfl⟩
    · exact ⟨b, ⟨hst.trans hb.1, hb.2⟩, e, he, Or.inr hstop⟩
  have ae3 : ∀ c ∈ events ∩ Ioc a 0, Q c →
      ∃ d ∈ Icc a c, d < c ∧ Q d := by
    intro c hc hQc
    obtain ⟨b, hb, e, he, hstop⟩ := hQc
    have dqu (hstop : Stop b hb.2 e) : ∃ d ∈ Icc a c, d < c ∧ Q d := by
      obtain ⟨d, had, hdc⟩ := exists_between hc.2.1
      exact ⟨d, ⟨had.le, hdc.le⟩, hdc, b, ⟨hdc.le.trans hb.1, hb.2⟩,
        e, he, Or.inr hstop⟩
    rcases hstop with hstart | hstop
    · subst b
      let : Nonempty (F.slice (origin + c / 1)).carrier :=
        ⟨e.forward c ⟨le_rfl, hc.2.2⟩ x0⟩
      have hT : origin + c / 1 ∈ F.lG := hc.1
      let event := F.event (origin + c / 1) hT
      by_cases kS : ∃ i : Fin event.w6,
          (e.forward c ⟨le_rfl, hc.2.2⟩ '' U ∩ (event.caps i).carrier).Nonempty
      · exact dqu ⟨hT, fun [_] => kS⟩
      · let chart := (rH.aWD e hU c ⟨le_rfl, hc.2.2⟩).toOpenPartialHomeomorph
        have hopen : IsOpen (e.forward c ⟨le_rfl, hc.2.2⟩ '' U) :=
          chart.isOpen_image_of_subset_source hU (Subset.refl U)
        have hret : e.forward c ⟨le_rfl, hc.2.2⟩ '' U ⊆ interior event.at5 := by
          apply hopen.subset_interior_iff.mpr
          intro z hz
          have hcover : z ∈ event.at5 ∪ (⋃ i, (event.caps i).carrier) := by
            rw [event.b13]
            exact mem_univ z
          apply hcover.resolve_right
          intro hcap
          obtain ⟨i, hi⟩ := mem_iUnion.mp hcap
          exact kS ⟨i, z, hz, hi⟩
        let d := max a (event.kQ - origin)
        have had : a ≤ d := le_max_left _ _
        have hdc : d < c := by
          apply max_lt hc.2.1
          have ht := event.ag9
          simp only [div_one] at ht
          linarith
        have hd : event.kQ ≤ origin + d / 1 := by
          have h := le_max_right a (event.kQ - origin)
          dsimp only [d]
          simp only [div_one]
          linarith
        obtain ⟨E, hE⟩ := PoincareMT.je.gHc
          e hU hc.2.2 hdc hT hd hret
        refine ⟨d, ⟨had, hdc.le⟩, hdc, d, ⟨le_rfl, hdc.le.trans hc.2.2⟩, E,
          ?_, Or.inl rfl⟩
        intro h x hx
        rw [hE 0 ⟨hc.2.2, le_rfl⟩ h x]
        exact he _ x hx
    · exact dqu hstop
  exact wI.fWW ha hfinite Q hQ0 hord ae3
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xKa
    (P : alX.{u}) {F : kW.{u}}
    (ab5 : ai7 F) {origin c K : ℝ}
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hU : IsOpen U) (hK : 0 ≤ K)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ K)
    (tO : 6 * K * (-c) ≤ 1 / 2)
    (q : (F.slice origin).carrier) {r : ℝ} (hr : 0 < r)
    (hcompact : Qg (closure ((F.metric origin).ball q r)))
    (hsource : closure ((F.metric origin).ball q r) ⊆ U)
    (s : ℝ) (hs : s ∈ Icc c 0) :
    (F.metric (origin + s / 1)).ball (e.forward s hs q) (r / 2) ⊆
        e.forward s hs '' (F.metric origin).ball q r ∧
      e.forward s hs '' (F.metric origin).ball q r ⊆
        (F.metric (origin + s / 1)).ball (e.forward s hs q) (2 * r) := by
  let chart := rH.aWD e hU s hs
  have mK := ixz P ab5 e hU hK hbase hRm tO s hs
  have aKe (x : (F.slice origin).carrier) (v : Qc (𝓡 3) x) :
      0 ≤ (F.metric origin).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric origin).pos x v hv).le
  have jG : ∀ x ∈ chart.source, ∀ v : Qc (𝓡 3) x,
      (F.metric origin).inner x v v ≤
        4 * (F.metric (origin + s / 1)).inner (chart x)
          (mfderiv (𝓡 3) (𝓡 3) chart x v) (mfderiv (𝓡 3) (𝓡 3) chart x v) := by
    intro x hx v
    change (F.metric origin).inner x v v ≤
      4 * (F.metric (origin + s / 1)).inner (e.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
    have h := mK x hx v
    nlinarith [aKe x v]
  have j4 : ∀ x ∈ chart.source, ∀ v : Qc (𝓡 3) x,
      (F.metric (origin + s / 1)).inner (chart x)
          (mfderiv (𝓡 3) (𝓡 3) chart x v) (mfderiv (𝓡 3) (𝓡 3) chart x v) ≤
        4 * (F.metric origin).inner x v v := by
    intro x hx v
    change (F.metric (origin + s / 1)).inner (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
        4 * (F.metric origin).inner x v v
    have h := mK x hx v
    nlinarith [aKe x v]
  exact ⟨l06 (F.metric origin) (F.metric (origin + s / 1))
      chart jG q hr hcompact hsource,
    iwG (F.metric origin) (F.metric (origin + s / 1))
      chart j4 q (subset_closure.trans hsource)⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem l00
    (P : alX.{u}) {F : kW.{u}}
    (ab5 : ai7 F) {origin c K : ℝ}
    {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin 1 (Icc c 0) U)
    (hU : IsOpen U) (hK : 0 ≤ K)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (hRm : ∀ s (hs : s ∈ Icc c 0), ∀ x ∈ U,
      (F.connection (origin + s / 1)).iQ (e.forward s hs x) ≤ K)
    (tO : 6 * K * (-c) ≤ 1 / 2)
    (q : (F.slice origin).carrier) {r k : ℝ} (hr : 0 < r)
    (hcompact : Qg (closure ((F.metric origin).ball q r)))
    (hsource : closure ((F.metric origin).ball q r) ⊆ U)
    (s : ℝ) (hs : s ∈ Icc c 0)
    (z9 : ENNReal.ofReal (k * (r / 2) ^ 3) ≤
      m7 (F.metric (origin + s / 1))
        ((F.metric (origin + s / 1)).ball (e.forward s hs q) (r / 2))) :
    ENNReal.ofReal ((k / 64) * r ^ 3) ≤
      m7 (F.metric origin) ((F.metric origin).ball q r) := by
  let chart := rH.aWD e hU s hs
  have mK := ixz P ab5 e hU hK hbase hRm tO s hs
  have aKe (x : (F.slice origin).carrier) (v : Qc (𝓡 3) x) :
      0 ≤ (F.metric origin).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((F.metric origin).pos x v hv).le
  apply xJ8 (F.metric origin) (F.metric (origin + s / 1))
    chart ?_ ?_ q hr hcompact hsource z9
  · intro x hx v
    change (F.metric origin).inner x v v ≤
      4 * (F.metric (origin + s / 1)).inner (e.forward s hs x)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
    have h := mK x hx v
    nlinarith [aKe x v]
  · intro x hx v
    change (F.metric (origin + s / 1)).inner (e.forward s hs x)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (e.forward s hs) x v) ≤
        4 * (F.metric origin).inner x v v
    have h := mK x hx v
    nlinarith [aKe x v]
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xxS
    (g : RiemannianMetric 3 M) (D : aO g)
    (gamma : ℝ → M) (kN : Qn gamma (Icc 0 1))
    {H L : ℝ} (hL : 0 ≤ L) (nW : D.aF (gamma 0) ≤ H)
    (oM : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      g.edist (gamma v) (gamma w) ≤ ENNReal.ofReal (L * |v - w|)) :
    ∃ delta : ℝ → M, delta 1 = gamma 0 ∧
      delta 0 ∈ connectedComponent (gamma 0) ∧
      ContinuousOn delta (Icc 0 1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, D.aF (delta v) ≤ H) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        g.edist (delta v) (delta w) ≤ ENNReal.ofReal (L * |v - w|)) ∧
      (D.aF (delta 0) = H ∨ delta 0 = gamma 1) := by
  classical
  by_cases mD : ∃ b ∈ Icc (0 : ℝ) 1, H ≤ D.aF (gamma b)
  · obtain ⟨b, hb, tW⟩ := mD
    let f : ℝ → ℝ := fun v => b * v
    let path := gamma ∘ f
    have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := by
      intro v hv
      exact ⟨mul_nonneg hb.1 hv.1,
        (mul_le_mul_of_nonneg_left hv.2 hb.1).trans (by simpa only [mul_one] using hb.2)⟩
    have abf : Qn path (Icc 0 1) :=
      kN.comp (by fun_prop : ContinuousOn f (Icc 0 1)) hmaps
    have hzero : path 0 = gamma 0 := by simp only [path, Function.comp_apply, f, mul_zero]
    have hone : path 1 = gamma b := by simp only [path, Function.comp_apply, f, mul_one]
    have xLF : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        g.edist (path v) (path w) ≤ ENNReal.ofReal (L * |v - w|) := by
      intro v hv w hw
      have h := oM _ (hmaps hv) _ (hmaps hw)
      have hdiff : |f v - f w| = b * |v - w| := by
        rw [show f v - f w = b * (v - w) by dsimp only [f]; ring,
          abs_mul, abs_of_nonneg hb.1]
      rw [hdiff] at h
      exact h.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hb.2) hL))
    obtain ⟨delta, hd1, hcomp, hvalue, hd, hbound, xLG⟩ :=
      xJk g D path abf (H := H) (L := L) hL
        (by simpa only [hzero] using nW) (by simpa only [hone] using tW) xLF
    refine ⟨delta, hd1.trans hzero, ?_, hd, hbound, xLG, Or.inl hvalue⟩
    simpa only [hzero] using hcomp
  · let f : ℝ → ℝ := fun v => 1 - v
    let delta := gamma ∘ f
    have hmaps : MapsTo f (Icc 0 1) (Icc 0 1) := by
      intro v hv
      dsimp only [f]
      constructor <;> linarith [hv.1, hv.2]
    have hzero : delta 0 = gamma 1 := by simp only [delta, Function.comp_apply, f, sub_zero]
    have hone : delta 1 = gamma 0 := by simp only [delta, Function.comp_apply, f, sub_self]
    have hcomp : gamma 1 ∈ connectedComponent (gamma 0) :=
      (isPreconnected_Icc.image gamma kN).subset_connectedComponent
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    refine ⟨delta, hone, hzero ▸ hcomp,
      kN.comp (by fun_prop : ContinuousOn f (Icc 0 1)) hmaps, ?_, ?_, Or.inr hzero⟩
    · intro v hv
      exact (lt_of_not_ge (fun h => mD ⟨f v, hmaps hv, h⟩)).le
    · intro v hv w hw
      have h := oM _ (hmaps hv) _ (hmaps hw)
      have hdiff : |f v - f w| = |v - w| := by
        rw [show f v - f w = w - v by dsimp only [f]; ring, abs_sub_comm]
      simpa only [delta, Function.comp_apply, hdiff] using h
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qo M] [SecondCountableTopology M]
theorem xLu
    (g h : RiemannianMetric 3 M) (q : M) {R B V : ℝ} (hR : 0 < R)
    (j4 : ∀ x : M, ∀ w : Qc (𝓡 3) x,
      h.inner x w w ≤ g.inner x w w)
    (jG : ∀ x ∈ closure (g.ball q R), ∀ w : Qc (𝓡 3) x,
      Real.exp (-4 * B) * g.inner x w w ≤ h.inner x w w)
    (z9 : ENNReal.ofReal V ≤ m7 g (g.ball q (R / 2))) :
    ENNReal.ofReal (Real.exp (-6 * B) * V) ≤
      m7 h (h.ball q (R / 2)) := by
  have hopen (r : ℝ) : IsOpen (g.ball q r) := by
    let : PseudoEMetricSpace M := g.btQ
    exact isOpen_lt (continuous_const.edist continuous_id) continuous_const
  let e := OpenPartialHomeomorph.ofSet (g.ball q R) (hopen R)
  have hcancel : Real.exp (4 * B) * Real.exp (-4 * B) = 1 := by
    rw [← Real.exp_add, show 4 * B + -4 * B = 0 by ring, Real.exp_zero]
  have aek : Real.exp (2 * B) ^ 2 = Real.exp (4 * B) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hnorm : ∀ x ∈ e.source, ∀ w : Qc (𝓡 3) x,
      g.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x w) ≤
        Real.exp (2 * B) * h.cV x w := by
    intro x hx w
    change g.cV x (mfderiv (𝓡 3) (𝓡 3) id x w) ≤ _
    rw [mfderiv_id, ContinuousLinearMap.id_apply]
    have hh : 0 ≤ h.inner x w w := by
      by_cases hw : w = 0
      · simp [hw]
      · exact (h.pos x w hw).le
    have afR := mul_le_mul_of_nonneg_left (jG x (subset_closure hx) w)
      (Real.exp_pos (4 * B)).le
    rw [← mul_assoc, hcancel, one_mul] at afR
    change Real.sqrt (g.inner x w w) ≤ Real.exp (2 * B) * Real.sqrt (h.inner x w w)
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hh, aek] using afR
  have hsub : g.ball q (R / 2) ⊆ e.source := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (half_le_self hR.le))
  have hvol := nD.dEt h g e
    (show ContMDiffOn (𝓡 3) (𝓡 3) 1 e e.source from contMDiffOn_id)
    (Real.exp_pos (2 * B)) hnorm (hopen (R / 2)).measurableSet hsub
  change m7 g (id '' g.ball q (R / 2)) ≤ _ at hvol
  simp only [image_id] at hvol
  have hball : g.ball q (R / 2) ⊆ h.ball q (R / 2) := by
    have hb := g.dxi h q (R / 2) 1 zero_lt_one
      (fun x _hx w => by
        change Real.sqrt (h.inner x w w) ≤ 1 * Real.sqrt (g.inner x w w)
        simpa only [one_mul] using Real.sqrt_le_sqrt (j4 x w))
    simpa only [one_mul] using hb
  have hbound := z9.trans (hvol.trans (mul_le_mul' le_rfl (measure_mono hball)))
  have hreal : Real.exp (-6 * B) * Real.exp (2 * B) ^ 3 = 1 := by
    rw [pow_succ, pow_two]
    simp only [← Real.exp_add]
    rw [show -6 * B + (2 * B + 2 * B + 2 * B) = 0 by ring, Real.exp_zero]
  have xLv : ENNReal.ofReal (Real.exp (-6 * B)) *
      ENNReal.ofReal (Real.exp (2 * B)) ^ 3 = 1 := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos (2 * B)).le,
      ← ENNReal.ofReal_mul (Real.exp_pos (-6 * B)).le, hreal, ENNReal.ofReal_one]
  rw [ENNReal.ofReal_mul (Real.exp_pos (-6 * B)).le]
  exact (mul_le_mul_right hbound _).trans_eq
    (by rw [← mul_assoc, xLv, one_mul])
theorem l1y
    {J : Set ℝ} (G : bY 3 M J) {b v d B R V : ℝ}
    (q : M) (hd : 0 < d) (hB : 0 ≤ B) (hR : 0 < R)
    (hv : 0 ≤ v) (hvd : v ≤ d / 2) (hJ : Icc b (b + v) ⊆ J)
    (hsec : ∀ s ∈ Icc b (b + v), ∀ x : M, ∀ w z : Qc (𝓡 3) x,
      0 ≤ (G.connection s).jW x w z w z)
    (hscalar : ∀ x ∈ closure ((G.metric b).ball q R), ∀ s ∈ Icc b (b + v),
      (G.connection s).aF x ≤ 8 * B / d)
    (z9 : ENNReal.ofReal V ≤
      m7 (G.metric b) ((G.metric b).ball q (R / 2))) :
    ENNReal.ofReal (Real.exp (-6 * B) * V) ≤
      m7 (G.metric (b + v / 2))
        ((G.metric (b + v / 2)).ball q (R / 2)) := by
  have ht : b + v / 2 ∈ Icc b (b + v) := ⟨by linarith, by linarith⟩
  have hsub : Icc b (b + v / 2) ⊆ Icc b (b + v) := Icc_subset_Icc le_rfl ht.2
  apply xLu
    (G.metric b) (G.metric (b + v / 2)) q hR
    (fun x w => PoincareMT.je.jU0
      G ht.1 (hsub.trans hJ) (fun s hs => hsec s (hsub hs)) x w) _ z9
  intro x hx w
  have hlocal := PoincareMT.je.pNl
    G ht.1 (hsub.trans hJ) x (fun s hs => hsec s (hsub hs) x)
    (fun s hs => hscalar x hx s (hsub hs)) w
  have cya : -2 * (8 * B / d) * (b + v / 2 - b) = (-8 * B * v) / d := by ring
  have htime : -4 * B ≤ -2 * (8 * B / d) * (b + v / 2 - b) := by
    rw [cya]
    apply (le_div_iff₀ hd).mpr
    have h := mul_le_mul_of_nonneg_left hvd hB
    nlinarith only [h]
  have hnonneg : 0 ≤ (G.metric b).inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((G.metric b).pos x w hw).le
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htime) hnonneg).trans hlocal
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
open nD aaI aaI.Bootstrap
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilinear" => E →L[ℝ] E →L[ℝ] ℝ
theorem pE5
    {ι : Type*} [Finite ι] [Nonempty ι]
    {M : ℕ → Type u} [∀ k, Qb (M k)] [∀ k, Qd E (M k)]
    [∀ k, Qe (𝓡 3) ∞ (M k)] [∀ k, T2Space (M k)]
    {X : Type v} [Qb X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T2Space X]
    (g : ∀ k, RiemannianMetric 3 (M k)) (h : RiemannianMetric 3 X)
    (D : aO h)
    (psi : ∀ k, Qj (𝓡 3) (𝓡 3) (M k) X ∞)
    (c : ι → Qj (𝓡 3) (𝓡 3) X E ∞)
    (K : ι → Set E) (hK : ∀ i, Qg (K i))
    (aWm : ∀ i, K i ⊆ (c i).target)
    (hsource : ∀ i, ∀ᶠ k in atTop, K i ⊆ ((psi k).trans (c i)).target)
    (nQ : ∀ i j, TendstoUniformlyOn
      (fun k => iteratedFDeriv ℝ j ((g k).c7
        ((psi k).trans (c i)).symm))
      (iteratedFDeriv ℝ j (h.c7 (c i).symm)) atTop (K i))
    {epsilon L H : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2)
    (hL : 0 < L) :
    ∀ᶠ k in atTop, ∀ N : d9 (g k), N.epsilon = epsilon →
      L ≤ N.connection.aF N.center →
      N.connection.aF N.center ≤ H →
      N.carrier ⊆ (psi k).source →
      (∀ z ∈ N.carrier, ∃ i, psi k z ∈ (c i).source ∧ c i (psi k z) ∈ K i) →
      ∃ W : d9 h,
        W.epsilon = 2 * epsilon ∧ W.center = psi k N.center ∧ W.connection = D ∧
        W.carrier = psi k '' N.region (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ∧
        W.cO = psi k ∘ N.cO := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let m := Nat.floor (2 * epsilon)⁻¹
  let B0 : ι → E → Bilinear := fun i => h.c7 (c i).symm
  let B : ι → ℕ → E → Bilinear := fun i k =>
    (g k).c7 ((psi k).trans (c i)).symm
  have hsmooth (i : ι) : Qp ℝ ∞ (B0 i) (c i).target := by
    intro x hx
    exact (h.aii
      ((c i).contMDiffOn_invFun.contMDiffAt
        ((c i).open_target.mem_nhds hx))).contDiffWithinAt
  have hpos (i : ι) (x : E) (hx : x ∈ K i) (v : E) (hv : v ≠ 0) :
      0 < B0 i x v v := by
    have hlocal := (c i).symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (aWm i hx)
    have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (c i).symm x) :=
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
    apply h.pos
    intro hz
    apply hv
    apply hinj
    rw [map_zero]
    convert! hz using 1
  have hinv (i : ι) (x : E) (hx : x ∈ (c i).target) : (B0 i x).IsInvertible := by
    have hlocal := (c i).symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx
    exact h.aVi
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  have hbounds (i : ι) := lV4
    (c i).open_target (hK i) (aWm i) (hsmooth i) (hpos i) (m + 1)
    (fun j _ => nQ i j)
  choose b hb C hC hbounds using hbounds
  let jS0 : ℝ := Finset.univ.inf' Finset.univ_nonempty b
  have hbmin : 0 < jS0 := (Finset.lt_inf'_iff _).mpr (fun i _ => hb i)
  have xol (i : ι) : jS0 ≤ b i := Finset.inf'_le b (Finset.mem_univ i)
  obtain ⟨C0, hC0⟩ := Finite.exists_le C
  let jS1 := max 1 C0
  have jS2 : 1 ≤ jS1 := le_max_left _ _
  have fUY (i : ι) : C i ≤ jS1 := (hC0 i).trans (le_max_right _ _)
  let A := max 1 H
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let bound := max jS1 (A * jS1)
  have hbound : 1 ≤ bound := jS2.trans (le_max_left _ _)
  obtain ⟨delta, hdelta, sigma, oO, _, himage⟩ :=
    xom.{u, v}
      hepsilon cQ (mul_pos hL hbmin) hbound
  let eta := delta / (A + 1)
  have jh : 0 < eta := div_pos hdelta (by positivity)
  have lV5 : A * eta ≤ delta := by
    have heq : (A + 1) * eta = delta := by dsimp only [eta]; field_simp
    nlinarith
  have cF3 : ∀ᶠ k in atTop, ∀ i, ∀ j : Fin (m + 1), ∀ x ∈ K i,
      ‖iteratedFDeriv ℝ (j : ℕ) (B i k) x -
        iteratedFDeriv ℝ (j : ℕ) (B0 i) x‖ ≤ eta := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (nQ i j)) eta jh]
      with k hk x hx
    have he := hk x hx
    rw [dist_comm, dist_eq_norm] at he
    exact he.le
  have hscalar : ∀ᶠ k in atTop, ∀ i, ∀ x ∈ K i,
      |bJf (aax (B i k) x) -
        bJf (aax (B0 i) x)| < sigma * L := by
    apply Filter.eventually_all.mpr
    intro i
    exact lV6
      (c i).open_target (hK i) (aWm i) (hsmooth i) (hinv i)
      (fun j _ => nQ i j) (mul_pos oO hL)
  filter_upwards [Filter.eventually_all.mpr hbounds, Filter.eventually_all.mpr hsource,
    cF3, hscalar] with k bV5 lV7 d8x b2h N hN hlo hhi blh hcover
  have jg := xon N hL hlo hhi
  have pE6 : N.scale⁻¹ ^ 2 ≤ A := jg.2.1.trans (le_max_right _ _)
  have cmb : 0 ≤ N.scale⁻¹ ^ 2 := sq_nonneg _
  apply himage (M k) X (g k) h N hN D (psi k) blh ?_ ?_
  · intro q s hs
    have pE7 : (2 * epsilon)⁻¹ ≤ epsilon⁻¹ := inv_anti₀ hepsilon (by linarith)
    have cA8 : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      rw [hN]
      exact ⟨(neg_le_neg pE7).trans_lt hs.1, hs.2.trans_le pE7⟩
    have hz : N.cO (q, s) ∈ N.carrier :=
      N.a4z cA8
    obtain ⟨i, hi, hxi⟩ := hcover _ hz
    let ci := (psi k).trans (c i)
    have hci : N.cO (q, s) ∈ ci.source := ⟨blh hz, hi⟩
    have hx : ci (N.cO (q, s)) ∈ K i := hxi
    have hxt : ci (N.cO (q, s)) ∈ ci.target := ci.map_source hci
    obtain ⟨jU, qO, nW⟩ := bV5 i _ hx
    have hsB := (g k).aii
      (ci.contMDiffOn_invFun.contMDiffAt (ci.open_target.mem_nhds hxt))
    refine ⟨ci, hci, jU.trans ((fUY i).trans (le_max_left _ _)), ?_, ?_, ?_⟩
    · intro j hj
      have xoo : iteratedFDeriv ℝ j
          (fun y => N.scale⁻¹ ^ 2 • (g k).c7 ci.symm y)
          (ci (N.cO (q, s))) = N.scale⁻¹ ^ 2 •
          iteratedFDeriv ℝ j ((g k).c7 ci.symm)
            (ci (N.cO (q, s))) :=
        iteratedFDeriv_const_smul_apply' (hsB.of_le (by exact_mod_cast le_top))
      rw [xop, xoo,
        norm_smul, Real.norm_of_nonneg cmb]
      exact (mul_le_mul pE6 ((qO j hj).trans (fUY i))
        (norm_nonneg _) hA.le).trans (le_max_right _ _)
    · intro v
      change (L * jS0) * ‖v‖ ^ 2 ≤ N.scale⁻¹ ^ 2 * B i k (ci _) v v
      calc
        _ = L * (jS0 * ‖v‖ ^ 2) := by ring
        _ ≤ L * (b i * ‖v‖ ^ 2) := by gcongr; exact xol i
        _ ≤ N.scale⁻¹ ^ 2 * (b i * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right jg.1 (mul_nonneg (hb i).le (sq_nonneg _))
        _ ≤ _ := mul_le_mul_of_nonneg_left (nW v) cmb
    · intro j hj
      rw [xoq (g k) h (psi k) (c i) hxt,
        norm_smul, Real.norm_of_nonneg cmb, norm_sub_rev]
      exact (mul_le_mul pE6 (d8x i ⟨j, by omega⟩ _ hx)
        (norm_nonneg _) hA.le).trans lV5
  · have hz : N.center ∈ N.carrier :=
      N.abQ N.aay
    obtain ⟨i, hi, hxi⟩ := hcover N.center hz
    have hci : N.center ∈ ((psi k).trans (c i)).source := ⟨blh hz, hi⟩
    have zL := b2h i _ hxi
    have hi0 : (c i).symm (c i (psi k N.center)) = psi k N.center := (c i).left_inv hi
    have hik : ((psi k).trans (c i)).symm (c i (psi k N.center)) = N.center :=
      ((psi k).trans (c i)).left_inv hci
    change |bJf (aax ((g k).c7
      ((psi k).trans (c i)).symm) _) -
      bJf (aax (h.c7 (c i).symm) _)| < sigma * L at zL
    rw [gHj N.connection _ (lV7 i hxi),
      gHj D _ (aWm i hxi), hik, hi0] at zL
    apply xos N oO.le hlo
    exact (abs_sub_comm _ _).trans_le zL.le
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.je
theorem lWr {Q H : ℝ} (hQ : 0 < Q) (hH : 0 < H) :
    Real.sqrt Q * (Q * H) ^ (-1 / 2 : ℝ) = H ^ (-1 / 2 : ℝ) := by
  rw [Real.mul_rpow hQ.le hH.le, Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hQ]
  norm_num
theorem pFK
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {Q H C : ℝ} (hQ : 0 < Q) (hH : 0 < H)
    (x : M) : g.ball x (C * (Q * H) ^ (-1 / 2 : ℝ)) ⊆
      (ac3 g Q hQ).ball x (C * H ^ (-1 / 2 : ℝ)) := by
  intro y hy
  change (ac3 g Q hQ).edist x y < _
  rw [beT]
  have hm := ENNReal.mul_lt_mul_left
    (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne' ENNReal.ofReal_ne_top hy
  rw [mul_comm (g.edist x y), mul_comm (ENNReal.ofReal (C * (Q * H) ^ (-1 / 2 : ℝ)))] at hm
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Q)] at hm
  have hr : Real.sqrt Q * (C * (Q * H) ^ (-1 / 2 : ℝ)) = C * H ^ (-1 / 2 : ℝ) := by
    rw [mul_left_comm, lWr hQ hH]
  rwa [hr] at hm
theorem pFI
    {M : Type*} [Qb M] [Qk M] [Qo M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (N : nJ g)
    {Q C H : ℝ} (hQ : 0 < Q) (hC : N.aan ≤ C) (hH : 0 < H)
    {x : M} (hx : x ∈ N.core)
    (hscalar : H ≤ (asA g N.connection Q hQ).aF x) :
    N.carrier ⊆ (ac3 g Q hQ).ball x (C * H ^ (-1 / 2 : ℝ)) := by
  rw [bnW] at hscalar
  have aar : Q * H ≤ N.connection.aF x := by
    have hh := (le_div_iff₀ hQ).mp (show H ≤ N.connection.aF x / Q by
      simpa only [div_eq_mul_inv, mul_comm] using hscalar)
    simpa only [mul_comm] using hh
  exact (pE8 N hC (mul_pos hQ hH) hx aar).trans
    (pFK g hQ hH x)
theorem xoI
    {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g} {C : ℝ}
    (N : aBD g D C) {Q H : ℝ} (hQ : 0 < Q) (hH : 0 < H)
    {x : M} (hx : x ∈ N.carrier)
    (hscalar : H ≤ (asA g D Q hQ).aF x) :
    N.carrier ⊆ (ac3 g Q hQ).ball x (C * H ^ (-1 / 2 : ℝ)) := by
  rw [bnW] at hscalar
  have aar : Q * H ≤ D.aF x := by
    have hh := (le_div_iff₀ hQ).mp (show H ≤ D.aF x / Q by
      simpa only [div_eq_mul_inv, mul_comm] using hscalar)
    simpa only [mul_comm] using hh
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos hQ hH) aar
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  have hc : N.carrier ⊆ g.ball x (C * (Q * H) ^ (-1 / 2 : ℝ)) := by
    intro y hy
    exact (xl3 N hx hy).trans_le (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hp N.an2.le))
  exact hc.trans (pFK g hQ hH x)
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter Metric TopologicalSpace Poincare.Gluing
open scoped Manifold ContDiff Bundle Topology NNReal
universe u v
namespace PoincareMT.je
open adN
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "V" => E →L[ℝ] E →L[ℝ] ℝ
theorem xsU
    (U : ℕ → Set E) (hU : ∀ n, IsOpen (U n)) [∀ n, Nonempty (Piece U n)]
    {M : ℕ → Type v} [∀ k, MetricSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold (𝓡 3) ∞ (M k)]
    (maps : ∀ k n, Piece U n → M k)
    (D : ∀ n n', C(Piece U n × Piece U n', ℝ))
    (hD : ∀ n n' x y, Tendsto (fun k => dist (maps k n x) (maps k n' y)) atTop
      (𝓝 (D n n' (x, y))))
    (L : ℕ → ℝ≥0) (he : ∀ k n, LipschitzWith (L n) (maps k n))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (jG : ∀ k n x y, c n * dist x y ≤ dist (maps k n x) (maps k n y))
    (hopen : ∀ k n, Topology.IsOpenEmbedding (maps k n))
    (hconn : ∀ k (x : M k) r, IsPreconnected (ball x r))
    (hsmooth : letI : ∀ n, ChartedSpace E (Piece U n) :=
        fun n => (hU n).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k n, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (maps k n))
    (i j : ℕ) (raw : ℕ → kW.{u}) (origin Q : ℕ → ℝ)
    (C1 C2 : ℕ → l5.{u})
    (V1 : ∀ k, Opens (C1 k).carrier) (V2 : ∀ k, Opens (C2 k).carrier)
    {biY dTY s : ℝ} (btj : 0 < biY) (jOr : 0 < dTY)
    (hs1 : s ∈ Icc (-biY) 0) (hs2 : s ∈ Icc (-dTY) 0)
    (e1 : ∀ k, rJ (raw k) (C1 k) (origin k) (Q k)
      (Icc (-biY) 0) (V1 k))
    (e2 : ∀ k, rJ (raw k) (C2 k) (origin k) (Q k)
      (Icc (-dTY) 0) (V2 k))
    (g1 : ∀ k, RiemannianMetric 3 (V1 k)) (g2 : ∀ k, RiemannianMetric 3 (V2 k))
    (lhY : ∀ k (y : V1 k) (a b : TangentSpace (𝓡 3) y),
      (g1 k).inner y a b = (e1 k).abL s hs1 y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V1 k → (C1 k).carrier) y a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V1 k → (C1 k).carrier) y b))
    (lhZ : ∀ k (y : V2 k) (a b : TangentSpace (𝓡 3) y),
      (g2 k).inner y a b = (e2 k).abL s hs2 y.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V2 k → (C2 k).carrier) y a)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V2 k → (C2 k).carrier) y b))
    (bLI : ∀ k, E → V1 k) (ivv : ∀ k, E → V2 k)
    (b9Y : ∀ k, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (bLI k) (U i))
    (cYv : ∀ k, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (ivv k) (U j))
    (physical : ∀ k, M k → ((raw k).slice (origin k + 0 / Q k)).carrier)
    (xtf : ∀ k (x : Piece U i), physical k (maps k i x) =
      (e1 k).forward 0 ⟨neg_nonpos.mpr btj.le, le_rfl⟩ (bLI k x.val).val)
    (xtg : ∀ k (x : Piece U j), physical k (maps k j x) =
      (e2 k).forward 0 ⟨neg_nonpos.mpr jOr.le, le_rfl⟩ (ivv k x.val).val)
    (a6s apT : ℕ → E → V)
    (hA : ∀ k, EqOn (a6s k) ((g1 k).c7 (bLI k)) (U i))
    (hB : ∀ k, EqOn (apT k) ((g2 k).c7 (ivv k)) (U j)) :
    ∀ x ∈ Subtype.val '' overlap (fun n n' => D n n') i j,
      ∀ᶠ k in atTop, ∀ v w,
        let T := azr U hU
          (fun y => Function.invFun (maps k j) (maps k i y))
        apT k (T x) (fderiv ℝ T x v) (fderiv ℝ T x w) = a6s k x v w := by
  let : ∀ n, ChartedSpace E (Piece U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ n, IsManifold (𝓡 3) ∞ (Piece U n) :=
    fun n => (hU n).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ n, LocallyCompactSpace (Piece U n) := fun n => (hU n).locallyCompactSpace
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨W, hW, hxW, K, _hK, hrep⟩ :=
    ivw hD L he c hc jG hopen hconn hx
  filter_upwards [hrep] with k hk v w
  let T := azr U hU
    (fun y => Function.invFun (maps k j) (maps k i y))
  have dEW : IsOpen (Subtype.val '' W) :=
    (hU i).isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have xth : Subtype.val '' W ⊆ U i := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hT : ContDiffOn ℝ ∞ T (Subtype.val '' W) := by
    apply pGF
    exact (gD2 (hsmooth k j)
      (hopen k j).injective).comp (hsmooth k i).contMDiff.contMDiffOn
        (fun y hy => image_subset_range _ _ (hk y hy).1)
  have hTU : MapsTo T (Subtype.val '' W) (U j) := by
    rintro _ ⟨y, _hy, rfl⟩
    dsimp only [T]
    rw [dBD]
    exact (Function.invFun (maps k j) (maps k i y)).property
  have yP : ∀ y ∈ Subtype.val '' W,
      (e1 k).forward 0 ⟨neg_nonpos.mpr btj.le, le_rfl⟩ (bLI k y).val =
        (e2 k).forward 0 ⟨neg_nonpos.mpr jOr.le, le_rfl⟩ (ivv k (T y)).val := by
    rintro _ ⟨y, hy, rfl⟩
    have yQ : maps k j (Function.invFun (maps k j) (maps k i y)) = maps k i y :=
      Function.invFun_eq (image_subset_range _ _ (hk y hy).1)
    rw [← xtf k y]
    dsimp only [T]
    rw [dBD, ← xtg]
    exact congrArg (physical k) yQ.symm
  have hI : Icc s 0 ⊆ Icc (-biY) 0 := fun _ ht => ⟨hs1.1.trans ht.1, ht.2⟩
  have hJ : Icc s 0 ⊆ Icc (-dTY) 0 := fun _ ht => ⟨hs2.1.trans ht.1, ht.2⟩
  have beQ : x.val ∈ Subtype.val '' W := mem_image_of_mem _ hxW
  change apT k (T x.val) (fderiv ℝ T x.val v) (fderiv ℝ T x.val w) = a6s k x.val v w
  rw [hB k (hTU beQ), hA k x.property]
  exact xst (V1 k) (V2 k) (e1 k) (e2 k)
    hs1.2 hI hJ (g1 k) (g2 k) (lhY k) (lhZ k) dEW (hU j)
    (bLI k) (ivv k) T ((b9Y k).mono xth) (cYv k) hT hTU yP beQ v w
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
local instance : Qf (V3 →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ (V3 →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : Qf (Bil3) := ContinuousLinearMap.toNormedAddCommGroup
local instance : Ql ℝ (Bil3) := ContinuousLinearMap.toNormedSpace
theorem wEe
    {A B : l5.{u}}
    {g : ℝ → RiemannianMetric 3 A.carrier}
    {gT : RiemannianMetric 3 B.carrier}
    {f : A.carrier → B.carrier} {U : Set A.carrier} {T : ℝ}
    (hU : IsOpen U) (hf : Qh (𝓡 3) (𝓡 3) ∞ f U)
    (hlim : a6T A B g gT f U T)
    {h : V3 → A.carrier} {W : Set V3} (hW : IsOpen W)
    (hh : Qh (𝓡 3) (𝓡 3) ∞ h W) (hhU : MapsTo h W U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[<] T))
    (m : ℕ) {K : Set V3} (hK : Qg K) (hKW : K ⊆ W) :
    TendstoUniformlyOn
      (fun i => iteratedFDeriv ℝ m ((g (t i)).c7 h))
      (iteratedFDeriv ℝ m (gT.c7 (f ∘ h))) atTop K := by
  apply jMF hW ?_ m hK hKW
  intro z hz
  let q := h z
  let c := extChartAt (𝓡 3) q
  let O := ip3 A q U
  let V := W ∩ h ⁻¹' c.source
  let a := c ∘ h
  let S : ℕ → V3 → Bil3 := fun i => (g (t i)).c7 c.symm
  let S₀ : V3 → Bil3 := gT.c7 (f ∘ c.symm)
  have hO : IsOpen O := lKv A q hU
  have hV : IsOpen V := hh.continuousOn.isOpen_inter_preimage hW
    (isOpen_extChartAt_source q)
  have hzV : z ∈ V := ⟨hz, mem_extChartAt_source q⟩
  have hhh : Qh (𝓡 3) (𝓡 3) ∞ h V := hh.mono inter_subset_left
  have ha : Qp ℝ ∞ a V := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_extChartAt (I := 𝓡 3) (x := q)).comp hhh
      (fun _ hy => by simpa only [c, extChartAt_source] using hy.2))
  have haO : MapsTo a V O := by
    intro y hy
    refine ⟨c.map_source hy.2, ?_⟩
    change c.symm (c (h y)) ∈ U
    rw [c.left_inv hy.2]
    exact hhU hy.1
  have hS₀ : Qp ℝ ∞ S₀ O := pnV gT hU hf q
  have wEl : ∀ x ∈ O, ∃ R, IsOpen R ∧ x ∈ R ∧
      ∀ᶠ i in atTop, Qp ℝ ∞ (S i) R := by
    intro x hx
    exact ⟨O, hO, hx, Eventually.of_forall fun i =>
      ((g (t i)).apf q).mono inter_subset_left⟩
  have bDe : ∀ j C, Qg C → C ⊆ V → TendstoUniformlyOn
      (fun _ : ℕ => iteratedFDeriv ℝ j a) (iteratedFDeriv ℝ j a) atTop C := by
    intro j C _ _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro eta jh
    exact Eventually.of_forall fun _ _ _ => by simpa using jh
  obtain ⟨_, nQ⟩ := jME hO hV hS₀ ha haO
    wEl (fun x hx => ⟨V, hV, hx, Eventually.of_forall fun _ => ha⟩)
    (fun j C hC hCO => wEm hU hf hlim q (hhU hz) ht j C hC hCO)
    bDe
  refine ⟨V, hV, hzV, inter_subset_left,
    (fun i y => (S i (a y)).bilinearComp (fderiv ℝ a y) (fderiv ℝ a y)),
    (fun y => (S₀ (a y)).bilinearComp (fderiv ℝ a y) (fderiv ℝ a y)),
    Eventually.of_forall ?_, ?_, nQ⟩
  · intro i y hy
    have hheq := pnW q
      (hhh.contMDiffAt (hV.mem_nhds hy)).continuousAt hy.2
    have hc : Qi (𝓡 3) (𝓡 3) ∞ c.symm (a y) :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (c.map_source hy.2))
    exact (pnX (g (t i)) hheq.symm).trans
      (eO6 (g (t i)) hc (ha.contDiffAt (hV.mem_nhds hy)))
  · intro y hy
    have hheq := pnW q
      (hhh.contMDiffAt (hV.mem_nhds hy)).continuousAt hy.2
    have hfeq : ((f ∘ c.symm) ∘ a) =ᶠ[𝓝 y] (f ∘ h) := by
      filter_upwards [hheq] with w hw
      exact congrArg f hw
    have hc : Qi (𝓡 3) (𝓡 3) ∞ c.symm (a y) :=
      (contMDiffOn_extChartAt_symm q).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (c.map_source hy.2))
    have hcf : Qi (𝓡 3) (𝓡 3) ∞ (f ∘ c.symm) (a y) :=
      (hf.contMDiffAt (hU.mem_nhds (haO hy).2)).comp (a y) hc
    exact (pnX gT hfeq.symm).trans
      (eO6 gT hcf (ha.contDiffAt (hV.mem_nhds hy)))
end PoincareMT.bTN
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set
universe u
namespace PoincareMT.M51
theorem ipR (F : kW.{u})
    (H13 : avd.{u} 3)
    (admissible : ayj F) (amQ : ai7 F) :
    cBK F :=
  ⟨admissible, amQ, F.dpI,
    F.fUg, F.jM2 H13⟩
theorem pnl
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
    (F : kW.{u})
    (aPF : F.n5 = S.n5)
    (bsQ : F.aj5 = S.constants)
    (admissible : ayj F) (amQ : ai7 F)
    (hdelta : ∀ j t, t ∈ auk j → t ∈ F.vO →
      F.parameters.delta t ≤ (auj.schedule S N C).Delta j) :
    ∃ V : cbQ F (ipR F H13 admissible amQ),
      Nonempty (jNr F (ipR F H13 admissible amQ) V) := by
  have hbound : ∀ t ∈ F.lG, F.parameters.delta t ≤ d := by
    intro t ht
    have htF := F.aiI ht
    obtain ⟨j, hj⟩ := lKd (F.ao7 htF)
    exact (hdelta j t hj htF).trans
      (((auj.schedule S N C).dpB (Nat.zero_le j)).trans hd)
  obtain ⟨V⟩ := chk F (ipR F H13 admissible amQ)
    aPF bsQ hbound
  exact ⟨V, F50.pns F (ipR F H13 admissible amQ) V⟩
end PoincareMT.M51
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
universe u
namespace PoincareMT.dpE
variable {K : agd} {S : byd K}
    {delta : ℝ → ℝ} {F : kW.{u}} {H : ℝ}
    (P : dpE S delta F H)
include P
def observation : adG F where
  H := H
  bMv := P.cSP
  adn := by rw [P.azJ]
  anT := P.alW ▸ S.setup.anT
theorem jNq (H13 : avd.{u} 3) :
    cBK F :=
  ⟨P.admissible, P.amQ, F.dpI,
    F.fUg, F.jM2 H13⟩
theorem wCL (d : ℝ) (hd : S.Delta 0 ≤ d)
    (hdelta : ∀ j t, t ∈ auk j → 0 ≤ t → delta t ≤ S.Delta j)
    {t : ℝ} (ht : t ∈ F.lG) : F.parameters.delta t ≤ d := by
  have ht0 := F.ao7 (F.aiI ht)
  obtain ⟨j, hj⟩ := lKd ht0
  rw [P.eTk t ht0]
  exact (hdelta j t hj ht0).trans ((S.dpB (Nat.zero_le j)).trans hd)
end PoincareMT.dpE
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M08
export PoincareMT.acL (foY)
end PoincareMT.M08
namespace PoincareMT.Proofs.wI
variable {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
structure cvp (G : wN 3 X time I) where
  index : G.jN.index
  source : Set G.Point
  lift : G.Point → (G.oZ.interval (G.jN.interval index)).Point ×
    G.jN.wA index
  center : G.jN.wA index
  c3k : IsOpen source
  smooth : Qh (gI 3) (gI 3) ∞ lift source
  right_inv : ∀ q ∈ source, (G.jN.cylinder index).tol9 (lift q) = q
  clock : ∀ q ∈ source, (lift q).1.val = G.e9.rW q
variable {G : wN 3 X time I}
theorem pZ6 (q : G.Point) :
    ∃ e : cvp G, q ∈ e.source := by
  obtain ⟨j, U, lift, hU, hq, hlift, hright, lB⟩ := k6.cbj G q
  exact ⟨⟨j, U, lift, (lift q).2, hU, hlift, hright, lB⟩, hq⟩
theorem ynI {a b : ℝ} (hab : a ≤ b)
    (alpha : C(Icc a b, G.Point)) (paths : ℕ → ℝ → G.Point)
    (hlim :
      let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformly (fun k (s : Icc a b) => paths k s.val) alpha atTop) :
    let gamma := fun s => alpha (projIcc a b hab s)
    Continuous gamma ∧
      (let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
        ⟨(k6.bCY G.e9).toRiemannianMetric⟩
      let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
      TendstoUniformlyOn paths gamma atTop (Icc a b)) := by
  let : Bundle.RiemannianBundle (TangentSpace (gI 3) : G.Point → Type _) :=
    ⟨(k6.bCY G.e9).toRiemannianMetric⟩
  let : EMetricSpace G.Point := .ofRiemannianMetric (gI 3) G.Point
  refine ⟨alpha.continuous.comp continuous_projIcc, ?_⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have bqd : (fun s : Icc a b => alpha (projIcc a b hab s.val)) = alpha := by
    funext s
    rw [projIcc_of_mem _ s.property]
  simpa only [Function.comp_def, bqd] using hlim
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem l9a.iw8
    {F : kW.{u}} {O : adG F}
    {D : bcN F O} {H : ccb D}
    {rho a budget : ℝ} {ha : 0 < a}
    (Q : l9a H rho a ha) (j5 : aaM.{u} 3)
    (jD : 0 < rho) (ap3 : budget < rho ^ 2 / (16 * Real.sqrt a))
    {tau : ℝ} {y : H.e9.geometry.toacL.Point}
    (p : zH H.e9.geometry.toacL D.time 0 tau
      ((H.e9.geometry.ag2 D.time).identification H.center).val y)
    (aed : (∫ t in 0..tau, Real.sqrt t * bwk p t) ≤ budget) :
    ∀ s ∈ Icc 0 tau, s ≤ a →
      afA H.e9.geometry.toacL.wC (p.curve s) ≤
        9 * rho⁻¹ ^ 2 := by
  let : CompactSpace (F.slice D.time).carrier :=
    isCompact_univ_iff.mp (F.aLV D.time D.vO)
  let G := H.e9.geometry
  let b := Real.sqrt (min tau a)
  have hmin : 0 < min tau a := lt_min p.ad4 ha
  have hb : 0 < b := Real.sqrt_pos.mpr hmin
  have a8a : b ≤ Real.sqrt tau := Real.sqrt_le_sqrt (min_le_left _ _)
  have hba : b ≤ Real.sqrt a := Real.sqrt_le_sqrt (min_le_right _ _)
  have lB : ∀ s ∈ Icc 0 b,
      G.realization.e9.rW (p.curve (s ^ 2)) ∈
        (ap5 D.time 1 Q.cylinder.iO
          (cJ6 a ha)).domain := by
    intro s hs
    have aek : s ^ 2 ≤ min tau a := by
      have hsq : b ^ 2 = min tau a := Real.sq_sqrt hmin.le
      nlinarith [hs.1, hs.2]
    rw [Q.dUQ]
    change G.toacL.e9.rW (p.curve (s ^ 2)) ∈
      Icc (D.time - a) D.time
    rw [p.ay6 (s ^ 2) ⟨sq_nonneg s, aek.trans (min_le_left _ _)⟩]
    constructor <;> nlinarith [aek.trans (min_le_right tau a), sq_nonneg s]
  have hzero : (0 : ℝ) ∈ (cJ6 a ha).domain := ⟨by linarith, le_rfl⟩
  let z : (G.realization.oZ.interval
      (ap5 D.time 1 Q.cylinder.iO (cJ6 a ha))).Point ×
        Q.source :=
    ((bCH D.time 1 Q.cylinder.iO (cJ6 a ha)).symm
      ⟨0, hzero⟩, ⟨D.center, Q.aCc⟩)
  have hbase : p.curve 0 = ato G.realization Q.cylinder z := by
    rw [dUR, Q.based, p.aTy]
  have mo : (∫ t in 0..tau, Real.sqrt t * bwk p t) <
      rho ^ 2 / (16 * b) := by
    apply (aed.trans_lt ap3).trans_le
    exact div_le_div_of_nonneg_left (sq_nonneg rho) (mul_pos (by norm_num) hb)
      (mul_le_mul_of_nonneg_left hba (by norm_num))
  have w7 := pLJ G j5 Q.cylinder Q.afN
    (F.metric D.time) jD (by simpa only [one_mul] using Q.exo)
    D.center Q.source_eq p hb a8a lB z hbase rfl mo
  intro s hs hsa
  have fYc : Real.sqrt s ∈ Icc 0 b :=
    ⟨Real.sqrt_nonneg s, Real.sqrt_le_sqrt (le_min hs.2 hsa)⟩
  have hcap := w7 fYc
  change p.curve (Real.sqrt s ^ 2) ∈ range (ato G.realization Q.cylinder) at hcap
  rw [Real.sq_sqrt hs.1] at hcap
  obtain ⟨w, hw⟩ := hcap
  rw [← hw]
  exact Q.iw9 w
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function MeasureTheory
open scoped Manifold ContDiff Topology intervalIntegral
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
def dFe {X : Type u} [Qb X] {time : X → ℝ}
    {I : mO} (G : wN 3 X time I)
    (T start : ℝ) (x : G.Point) (B : ℝ) : Set G.Point :=
  {v | ∃ tau, 0 < tau ∧ tau ≤ T - start ∧ ∃ y,
    ∃ p : zH G T 0 tau x y, ag5 G p < B ∧
      ∃ s ∈ Icc 0 tau, p.curve s = v}
theorem l0v
    {F : kW.{u}} {W : al9 F}
    (H : apc W) (G : boH H.generalized)
    {T start B energy : ℝ} {x : G.toacL.Point}
    (hstart : 0 ≤ start) (aj4 : start < T)
    (ko : Icc 0 T ⊆ H.generalized.interval)
    (hB : 3 * Real.sqrt (T - start) < B) (zQ : 0 ≤ energy)
    (dCI : ∀ tau, 0 < tau → tau ≤ T - start → ∀ y,
      ∀ p : zH G.toacL T 0 tau x y,
        ag5 G.toacL p < B →
          IntervalIntegrable (k6.aFz p) volume 0 (Real.sqrt tau) ∧
            (∫ s in 0..Real.sqrt tau, k6.aFz p s) ≤ energy)
    (bd8 : ∀ t ∈ Ico start T, t ∈ F.lG →
      ∃ K : Set H.generalized.point, Qg K ∧
        (∀ v ∈ dFe G.toacL T start x B, v.1 = t → v ∈ K) ∧
        ∃ N : Set H.generalized.point, IsCompact N ∧ ∃ delta : ℝ, 0 < delta ∧
          ∀ v ∈ dFe G.toacL T start x B,
            v.1 ∈ Icc t (t + delta) → v ∈ N) :
    ∃ C : blj G.toacL T start x, C.barrier = B := by
  let Z := dFe G.toacL T start x B
  have lB : MapsTo (fun v : H.generalized.point => v.1) Z (Icc start T) := by
    rintro v ⟨tau, kB, hbound, y, p, afT, s, hs, rfl⟩
    have hp := p.ay6 s hs
    change (p.curve s).1 = T - s at hp
    change (p.curve s).1 ∈ Icc start T
    rw [hp]
    constructor <;> linarith [hs.1, hs.2]
  have hlocal : ∀ t ∈ Icc start T, ∃ N : Set H.generalized.point, Qg N ∧
      ∃ delta : ℝ, 0 < delta ∧ ∀ v ∈ Z, |v.1 - t| < delta → v ∈ N := by
    intro t ht
    by_cases yP : t = T
    · subst t
      obtain ⟨N, hN, _hinside, delta, hdelta, mD⟩ :=
        pYE G.toacL
          (isCompact_singleton : Qg ({x} : Set G.toacL.Point))
          zQ (sub_nonneg.mpr aj4.le)
      refine ⟨N, hN, delta, hdelta, ?_⟩
      rintro v ⟨tau, kB, hbound, y, p, afT, s, hs, rfl⟩ iJ
      have aOh := dCI tau kB hbound y p afT
      apply mD T tau x y p hbound aOh.1 aOh.2 0 ⟨le_rfl, kB.le⟩ s hs
      · have hp := p.ay6 s hs
        change (p.curve s).1 = T - s at hp
        simpa only [hp, show T - s - T = -s by ring, abs_neg, sub_zero] using iJ
      · simp only [p.aTy, mem_singleton_iff]
    have htT : t < T := lt_of_le_of_ne ht.2 yP
    by_cases ae3 : t ∈ F.lG
    · obtain ⟨K, hK, ahL, yiP, hpost, pYF, yiQ, yiR⟩ :=
        bd8 t ⟨ht.1, htT⟩ ae3
      obtain ⟨yiS, hpre, _hinside, pYG, yiT, mD⟩ :=
        pYE G.toacL hK zQ
          (sub_nonneg.mpr aj4.le)
      refine ⟨yiS ∪ yiP, hpre.union hpost, min pYG pYF,
        lt_min yiT yiQ, ?_⟩
      intro v hv iJ
      by_cases aw7 : t ≤ v.1
      · right
        apply yiR v hv
        exact ⟨aw7, by linarith [(abs_lt.mp iJ).2, min_le_right pYG pYF]⟩
      left
      have aeP : v.1 < t := lt_of_not_ge aw7
      obtain ⟨tau, kB, hbound, y, p, afT, s, hs, rfl⟩ := hv
      have hp := p.ay6 s hs
      change (p.curve s).1 = T - s at hp
      have ha : T - t ∈ Icc 0 tau := by
        constructor
        · linarith
        · rw [hp] at aeP
          linarith [hs.2]
      have aOh := dCI tau kB hbound y p afT
      apply mD T tau x y p hbound aOh.1 aOh.2 (T - t) ha s hs
      · have heq : |s - (T - t)| = |T - s - t| := by
          rw [show s - (T - t) = -(T - s - t) by ring, abs_neg]
        rw [heq]
        exact (hp ▸ iJ).trans_le (min_le_left _ _)
      · apply ahL (p.curve (T - t))
        · exact ⟨tau, kB, hbound, y, p, afT, T - t, ha, rfl⟩
        · have htime := p.ay6 (T - t) ha
          change (p.curve (T - t)).1 = T - (T - t) at htime
          simpa only [sub_sub_cancel] using htime
    · obtain ⟨N, hN, delta, hdelta, w7⟩ :=
        yiU H ko
          ⟨hstart.trans ht.1, htT⟩ ae3
      refine ⟨N, hN, delta, hdelta, ?_⟩
      intro v hv iJ
      exact w7 v ⟨hstart.trans (lB hv).1, (lB hv).2⟩ iJ
  obtain ⟨K, hK, w7⟩ := yiV lB hlocal
  refine ⟨{
    barrier := B
    gKc := hB
    cage := K
    fny := hK
    fYd := ?_
  }, rfl⟩
  intro tau kB hbound y p afT s hs
  exact w7 ⟨tau, kB, hbound, y, p, afT, s, hs, rfl⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem lR4 (P : aov)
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
    letI : SecondCountableTopology L.limit.carrier.carrier :=
      L.limit.carrier.abd
    letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
    ¬Nonempty (bvY A.solution) := by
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
  rintro ⟨K⟩
  apply w57 P E t x ht hR L K.cover
    K.aY4
  intro p
  exact ((K.bTA p (-p.1, p.2)).mpr (Or.inr rfl)).symm
theorem pyY (P : aov) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∃ C : ℝ, 0 < C ∧ ∀ (g₀ : k5)
        (E : agj g₀)
        (t : ℕ → ℝ) (x : ℕ → cZ)
        (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
        (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
        (L : ab9 (afJ P E t x ht hR)
          (acV ⊤)) (kappa : ℝ)
        (A : bPZ L.limit kappa),
        letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
        letI : MeasurableSpace L.limit.carrier.carrier := L.limit.carrier.measurableSpace
        letI : BorelSpace L.limit.carrier.carrier := L.limit.carrier.borelSpace
        letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
          L.limit.carrier.chartedSpace
        letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
        letI : T2Space L.limit.carrier.carrier := L.limit.carrier.t2Space
        letI : T3Space L.limit.carrier.carrier := L.limit.carrier.t3Space
        letI : SecondCountableTopology L.limit.carrier.carrier :=
          L.limit.carrier.abd
        letI : ConnectedSpace L.limit.carrier.carrier := L.limit.connectedSpace
        ∀ s : ℝ, s ≤ 0 → ∀ y : L.limit.carrier.carrier,
          (∃ N : amh A.solution s epsilon,
            N.center = y ∧ ∃ j : ℕ,
              closure N.adU.carrier ⊆ L.exhaustion.space j) ∨
          (∃ N : d93 A.solution s y epsilon C, ∃ j : ℕ,
            closure N.cap.carrier ⊆ L.exhaustion.space j) := by
  obtain ⟨delta, hdelta, ayf⟩ := P.jQP.lCo
  refine ⟨delta, hdelta, ?_⟩
  intro epsilon he w58
  obtain ⟨C, hC, ae8⟩ := ayf epsilon he w58
  refine ⟨C, hC, ?_⟩
  intro g₀ E t x ht hR L kappa A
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
  intro s hs y
  have hnot := lR4 P E t x ht hR L A
  have amp := lR5 P E t x ht hR L
  have hcover (z : L.limit.carrier.carrier) : z ∈ ⋃ i, L.exhaustion.space i :=
    (congrArg (fun U : Set L.limit.rS.carrier => z ∈ U)
      L.exhaustion.bDj).mpr (mem_univ z)
  cases ae8 A.solution hnot s hs y with
  | b9 N hcenter =>
      have hc := N.adU.isCompact_closure (A.solution.complete s hs)
      obtain ⟨j, hj⟩ := hc.elim_directed_cover L.exhaustion.space
        L.exhaustion.ak0 (fun z _ => hcover z)
        (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
          L.exhaustion.avu (le_max_right _ _)⟩)
      exact Or.inl ⟨N, hcenter, j, hj⟩
  | cap N =>
      have hc := N.cap.isCompact_closure (A.solution.complete s hs)
      obtain ⟨j, hj⟩ := hc.elim_directed_cover L.exhaustion.space
        L.exhaustion.ak0 (fun z _ => hcover z)
        (fun i j => ⟨max i j, L.exhaustion.avu (le_max_left _ _),
          L.exhaustion.avu (le_max_right _ _)⟩)
      exact Or.inr ⟨N, j, hj⟩
  | component N => exact (amp N.compact).elim
  | round N => exact (amp N.compact).elim
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem jRn
    {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n N) (f : M → N) (q : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) q).source)
    (hf : Qi (𝓡 n) (𝓡 n) ∞ f y)
    (v w : Qc (𝓡 n) y) :
    g.c7 (f ∘ (extChartAt (𝓡 n) q).symm) (extChartAt (𝓡 n) q y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) y w) =
    g.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w) := by
  let c := extChartAt (𝓡 n) q
  have hcy : c y ∈ c.target := c.map_source hy
  have hinv : c.symm (c y) = y := c.left_inv hy
  have hf' : Qi (𝓡 n) (𝓡 n) ∞ f (c.symm (c y)) := hinv.symm ▸ hf
  have hc := (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) q).mem_nhds hcy)
  have itV : y ∈ (chartAt (Qa ℝ (Fin n)) q).source := by
    rwa [← extChartAt_source (I := 𝓡 n)]
  have fWk := contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) itV
  have heq : (f ∘ c.symm) ∘ c =ᶠ[𝓝 y] f := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds hy] with z hz
    exact congrArg f (c.left_inv hz)
  have hd : mfderiv (𝓡 n) (𝓡 n) ((f ∘ c.symm) ∘ c) y =
      mfderiv (𝓡 n) (𝓡 n) f y := heq.mfderiv_eq
  have hchain := mfderiv_comp y
    ((hf'.comp (c y) hc).mdifferentiableAt (by simp))
    (fWk.mdifferentiableAt (by simp))
  have hv (u : Qc (𝓡 n) y) := congrArg
    (fun A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) => A u)
    (hchain.symm.trans hd)
  have hpoint := congrArg (fun z : N =>
    g.inner z (mfderiv (𝓡 n) (𝓡 n) f y v) (mfderiv (𝓡 n) (𝓡 n) f y w))
    (congrArg f hinv)
  exact (congrArg₂ (fun a b : Qa ℝ (Fin n) => g.inner (f (c.symm (c y))) a b)
    (hv v) (hv w)).trans hpoint
theorem pzb
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (q : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) q).source) (v w : Qc (𝓡 n) y) :
    g.c7 (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q) y w) = g.inner y v w := by
  have h := g.jRn id q hy contMDiffAt_id v w
  simpa only [Function.id_comp, id_eq, mfderiv_id, ContinuousLinearMap.id_apply] using h
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem w6K (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j r : ℕ)
    (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ aXr L.limit q ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N,
      K ⊆ Icc (-L.exhaustion.time k) 0 ×ˢ (extChartAt (𝓡 3) q).target ∧
      ∀ a b : Fin 3, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ r (fun z =>
            bGk E.flow.base.flow L.limit.rS
              (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
              (fun y => ((L.embedding k).forward 0
                ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val)
              q a b (p.1, z)) p.2 -
          iteratedFDeriv ℝ r (fun z => d5.ahT L.limit.carrier q
            (fun s y v w => (L.limit.flow.metric s).inner y v w) a b (p.1, z)) p.2‖ < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have hJ : UniqueDiffOn ℝ (acV ⊤) := by
    convert uniqueDiffOn_Iic (0 : ℝ) using 1
    ext s
    simp [acV]
  obtain ⟨N, hjN, hN⟩ := pzc P E t x ht hR L q j r
    K hK hKU eta jh
  refine ⟨N, hjN, fun k hk => ⟨(hN k hk).1, ?_⟩⟩
  intro a b p hp
  let I := Icc (-L.exhaustion.time k) 0
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let f : L.limit.rS.carrier → cZ :=
    fun y => ((L.embedding k).forward 0 hzero y).val
  have htime : MapsTo
      (fun s : ℝ => t (L.subsequence k) +
        s / (afJ P E t x ht hR).scale (L.subsequence k)) I
      (Ico 0 E.flow.base.lifetime) :=
    fun s hs => ((L.embedding k).forward s hs L.limit.base).property
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (L.exhaustion.space k) :=
    (ase (htime hzero)).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)
  have ag1 := pzd E.flow.base.flow
    L.limit.rS (t (L.subsequence k))
    ((afJ P E t x ht hR).scale (L.subsequence k)) f q a b
    (L.exhaustion.ak0 k) hf
    (uniqueDiffOn_Icc (neg_neg_of_pos (L.exhaustion.af7 k))) ((hN k hk).1 hp).1 htime
    (hKU hp).1.2 (L.exhaustion.avu (hjN.trans hk) (hKU hp).2) r
  have lSf := pze
    L.limit.flow.smooth q a b
  have abE := pxD hJ (hKU hp).1.1
    (isOpen_extChartAt_target (I := 𝓡 3) q) lSf (hKU hp).1.2 r
  change iteratedFDeriv ℝ r
      (fun z => d5.ahT L.limit.carrier q
        (fun s y v w => (L.limit.flow.metric s).inner y v w) a b (p.1, z)) p.2 = _ at abE
  rw [ag1, abE]
  let B := iteratedFDerivWithin ℝ r
    (bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      f q a b) (I ×ˢ (extChartAt (𝓡 3) q).target) p -
    iteratedFDerivWithin ℝ r
      (d5.ahT L.limit.carrier q
        (fun s y v w => (L.limit.flow.metric s).inner y v w) a b)
      (aXr L.limit q) p
  change ‖B.compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))‖ < eta
  have hnorm : ‖B.compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))‖ ≤ ‖B‖ :=
    (B.norm_compContinuousLinearMap_le _).trans
      ((mul_le_mul_of_nonneg_left (Finset.prod_le_one
        (fun _ _ => norm_nonneg _) (fun _ _ =>
          ContinuousLinearMap.norm_inr_le_one ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
        (norm_nonneg B)).trans_eq (mul_one _))
  exact hnorm.trans_lt ((hN k hk).2 a b p hp)
theorem lSg (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j : ℕ) (a b : Fin 3)
    (K : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ aXr L.limit q ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ L.exhaustion.space j})
    (sigma : ℕ → ℕ) (oO : Tendsto sigma atTop atTop)
    (adQ : ℕ → ℝ × EuclideanSpace ℝ (Fin 3)) (cfy : ∀ k, adQ k ∈ K) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    let A (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :=
      bGk E.flow.base.flow L.limit.rS
        (t (L.subsequence (sigma k)))
        ((afJ P E t x ht hR).scale (L.subsequence (sigma k)))
        (fun z => ((L.embedding (sigma k)).forward 0
          ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩ z).val)
        q a b ((adQ k).1, y) -
      d5.ahT L.limit.carrier q
        (fun s z v w => (L.limit.flow.metric s).inner z v w) a b ((adQ k).1, y)
    (∀ᶠ k in atTop, ContDiffAt ℝ ∞ (A k) (adQ k).2) ∧
      ∀ r : ℕ, Tendsto (fun k => iteratedFDeriv ℝ r (A k) (adQ k).2) atTop (𝓝 0) := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  let f (k : ℕ) (z : L.limit.rS.carrier) := ((L.embedding k).forward 0
    ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ z).val
  let B (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :=
    bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence (sigma k)))
      ((afJ P E t x ht hR).scale (L.subsequence (sigma k)))
      (f (sigma k)) q a b ((adQ k).1, y)
  let C (k : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :=
    d5.ahT L.limit.carrier q
      (fun s z v w => (L.limit.flow.metric s).inner z v w) a b ((adQ k).1, y)
  have hreg : ∀ᶠ k in atTop,
      ContDiffAt ℝ ∞ (B k) (adQ k).2 ∧ ContDiffAt ℝ ∞ (C k) (adQ k).2 := by
    filter_upwards [oO.eventually (eventually_ge_atTop j)] with k hk
    have hzero : (0 : ℝ) ∈ Icc (-L.exhaustion.time (sigma k)) 0 :=
      ⟨neg_nonpos.mpr (L.exhaustion.af7 (sigma k)).le, le_rfl⟩
    have htime : t (L.subsequence (sigma k)) +
        0 / (afJ P E t x ht hR).scale (L.subsequence (sigma k)) ∈
          Ico 0 E.flow.base.lifetime :=
      ((L.embedding (sigma k)).forward 0 hzero L.limit.base).property
    have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f (sigma k)) (L.exhaustion.space (sigma k)) :=
      (ase htime).contMDiff.comp_contMDiffOn
        ((L.embedding (sigma k)).aa6 0 hzero)
    refine ⟨w6L E.flow.base.flow
      L.limit.rS _ _ (f (sigma k)) q a b (L.exhaustion.ak0 _) hf
      (adQ k).1 (adQ k).2 (hKU (cfy k)).1.2
      (L.exhaustion.avu hk (hKU (cfy k)).2), ?_⟩
    have hc := ((L.limit.flow.metric (adQ k).1).apf q).contDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 3) q).mem_nhds (hKU (cfy k)).1.2)
    exact (hc.clm_apply (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ a))).clm_apply
      (contDiffAt_const (c := EuclideanSpace.basisFun (Fin 3) ℝ b))
  refine ⟨hreg.mono (fun _ hk => hk.1.sub hk.2), fun r => ?_⟩
  have zL : Tendsto (fun k => iteratedFDeriv ℝ r (B k) (adQ k).2 -
      iteratedFDeriv ℝ r (C k) (adQ k).2) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro eta jh
    obtain ⟨N, _, hN⟩ := w6K
      P E t x ht hR L q j r K hK hKU eta jh
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (oO.eventually (eventually_ge_atTop N))
    refine ⟨k₀, fun k hk => ?_⟩
    simpa only [dist_zero_right] using (hN (sigma k) (hk₀ k hk)).2 a b (adQ k) (cfy k)
  apply zL.congr'
  filter_upwards [hreg] with k hk
  have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
  exact (fun_iteratedFDeriv_sub_apply (hk.1.of_le hr) (hk.2.of_le hr)).symm
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN.aiF
theorem gGx (P : aov)
    {g₀ : k5} (E : agj g₀)
    (t : ℕ → ℝ) (x : ℕ → cZ)
    (ht : ∀ k, t k ∈ Ico 0 E.flow.base.lifetime)
    (hR : Tendsto (fun k => (E.flow.connection (t k)).aF (x k)) atTop atTop)
    (L : ab9 (afJ P E t x ht hR)
      (acV ⊤))
    (q : L.limit.rS.carrier) (j r : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin 3))) (hK : IsCompact K)
    (hKU : K ⊆ {p | p ∈ (extChartAt (𝓡 3) q).target ∧
      (extChartAt (𝓡 3) q).symm p ∈ L.exhaustion.space j})
    (eta : ℝ) (jh : 0 < eta) :
    letI : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
      L.limit.carrier.chartedSpace
    letI : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
    ∃ N : ℕ, j ≤ N ∧ ∀ k ≥ N, ∀ a b : Fin 3, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ r (fun z =>
          bGk E.flow.base.flow L.limit.rS
            (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
            (fun y => ((L.embedding k).forward 0
              ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩ y).val) q a b (0, z)) p -
        iteratedFDeriv ℝ r (fun z => d5.ahT L.limit.carrier q
          (fun s y v w => (L.limit.flow.metric s).inner y v w) a b (0, z)) p‖ < eta := by
  let : TopologicalSpace L.limit.carrier.carrier := L.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) L.limit.carrier.carrier :=
    L.limit.carrier.chartedSpace
  have : IsManifold (𝓡 3) ∞ L.limit.carrier.carrier := L.limit.carrier.isManifold
  have hJ : UniqueDiffOn ℝ (acV ⊤) := by
    convert uniqueDiffOn_Iic (0 : ℝ) using 1
    ext s
    simp [acV]
  have w6M : IsCompact (({0} : Set ℝ) ×ˢ K) := isCompact_singleton.prod hK
  have hsource : ({0} : Set ℝ) ×ˢ K ⊆ {p | p ∈ aXr L.limit q ∧
      (extChartAt (𝓡 3) q).symm p.2 ∈ L.exhaustion.space j} := by
    intro p hp
    have hpzero : p.1 = 0 := hp.1
    exact ⟨⟨hpzero.symm ▸ L.limit.zero_mem, (hKU hp.2).1⟩, (hKU hp.2).2⟩
  obtain ⟨N, hjN, hN⟩ := pzc P E t x ht hR L q j r
    (({0} : Set ℝ) ×ˢ K) w6M hsource eta jh
  refine ⟨N, hjN, ?_⟩
  intro k hk a b p hp
  let I := Icc (-L.exhaustion.time k) 0
  have hzero : (0 : ℝ) ∈ I := ⟨neg_nonpos.mpr (L.exhaustion.af7 k).le, le_rfl⟩
  let f : L.limit.rS.carrier → cZ :=
    fun y => ((L.embedding k).forward 0 hzero y).val
  have htime : MapsTo
      (fun s : ℝ => t (L.subsequence k) +
        s / (afJ P E t x ht hR).scale (L.subsequence k)) I
      (Ico 0 E.flow.base.lifetime) :=
    fun s hs => ((L.embedding k).forward s hs L.limit.base).property
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (L.exhaustion.space k) :=
    (ase (htime hzero)).contMDiff.comp_contMDiffOn
      ((L.embedding k).aa6 0 hzero)
  have ag1 := w6N E.flow.base.flow
    L.limit.rS (t (L.subsequence k))
    ((afJ P E t x ht hR).scale (L.subsequence k)) f q a b
    (L.exhaustion.ak0 k) hf
    (uniqueDiffOn_Icc (neg_neg_of_pos (L.exhaustion.af7 k))) hzero htime
    (hKU hp).1 (L.exhaustion.avu (hjN.trans hk) (hKU hp).2) r
  have lSf := pze
    L.limit.flow.smooth q a b
  have abE := pxC hJ L.limit.zero_mem
    (isOpen_extChartAt_target (I := 𝓡 3) q) lSf (hKU hp).1 r
  change iteratedFDeriv ℝ r
      (fun z => d5.ahT L.limit.carrier q
        (fun s y v w => (L.limit.flow.metric s).inner y v w) a b (0, z)) p = _ at abE
  rw [ag1, abE]
  let B := iteratedFDerivWithin ℝ r
    (bGk E.flow.base.flow L.limit.rS
      (t (L.subsequence k)) ((afJ P E t x ht hR).scale (L.subsequence k))
      f q a b) (I ×ˢ (extChartAt (𝓡 3) q).target) (0, p) -
    iteratedFDerivWithin ℝ r
      (d5.ahT L.limit.carrier q
        (fun s y v w => (L.limit.flow.metric s).inner y v w) a b)
      (aXr L.limit q) (0, p)
  change ‖B.compContinuousLinearMap
    (fun _ => ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))‖ < eta
  have hnorm : ‖B.compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))‖ ≤ ‖B‖ :=
    (B.norm_compContinuousLinearMap_le _).trans
      ((mul_le_mul_of_nonneg_left (Finset.prod_le_one
        (fun _ _ => norm_nonneg _) (fun _ _ =>
          ContinuousLinearMap.norm_inr_le_one ℝ ℝ (EuclideanSpace ℝ (Fin 3))))
        (norm_nonneg B)).trans_eq (mul_one _))
  exact hnorm.trans_lt ((hN k hk).2 a b (0, p) ⟨rfl, hp⟩)
end PoincareMT.lN.aiF
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.ah5
variable {length : ℝ} {center : cZ}
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem itZ (N : ah5 length center)
    {y : cZ} (hy : y ∈ N.carrier) :
    Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z => (N.inverse z).2) y :=
  contMDiffAt_snd.comp y
    ((N.yF y hy).contMDiffAt (N.rO.mem_nhds hy))
theorem lSq (N : ah5 length center)
    (q : aZ) {p : Qa ℝ (Fin 3)}
    (hp : (lN.wP p).2 ∈ Ioo (-length) length)
    (v : Qa ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (N.inverse y).2)
      (N.coordinate (lN.ak1 q p))
      (mfderiv (𝓡 3) (𝓡 3) (N.coordinate ∘ lN.ak1 q) p v) =
      (lN.wP v).2 := by
  let f := N.coordinate ∘ lN.ak1 q
  let L := (ContinuousLinearMap.snd ℝ (Qa ℝ (Fin 2)) ℝ).comp
    lN.wP.toContinuousLinearMap
  have hU := (isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)).mem_nhds hp
  have heq : ((fun y => (N.inverse y).2) ∘ f) =ᶠ[𝓝 p] L := by
    filter_upwards [hU] with y hy
    have jU : N.inverse (N.coordinate (lN.ak1 q y)) = lN.ak1 q y :=
      N.aZ1 ⟨mem_univ _, hy⟩
    exact congrArg Prod.snd jU
  have hmem : f p ∈ N.carrier :=
    N.baW ▸ mem_image_of_mem N.coordinate ⟨mem_univ _, hp⟩
  have hderiv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((fun y => (N.inverse y).2) ∘ f) p =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L p := heq.mfderiv_eq
  have hL : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) L p = L := by
    rw [mfderiv_eq_fderiv, L.hasFDerivAt.fderiv]
  rw [mfderiv_comp p ((N.itZ hmem).mdifferentiableAt (by simp))
    ((N.fWo q hp).mdifferentiableAt (by simp)),
    hL] at hderiv
  exact congrArg (fun A => A v) hderiv
theorem w7E {epsilon u : ℝ} {x : cZ}
    (N : ah5 epsilon⁻¹ x) (g : RiemannianMetric 3 cZ)
    (he : 0 < epsilon) (aZV : epsilon ≤ 1 / 24) (hu : u ∈ Icc (-1) 0)
    (lZ : acF epsilon u (oP g N.coordinate))
    {y : cZ} (hy : y ∈ N.carrier) (w : Qc (𝓡 3) y) :
    |mvfderiv (𝓡 3) (fun z => (N.inverse z).2) y w| ≤
      2 * g.cV y w := by
  obtain ⟨⟨q, s⟩, hs, rfl⟩ := N.baW.symm ▸ hy
  let p := lN.wP.symm (0, s)
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
    simpa only [hp] using hs.2
  have lC : lN.ak1 q p = (q, s) := by
    change ((chartAt (EuclideanSpace ℝ (Fin 2)) q).symm
      (lN.wP p).1, (lN.wP p).2) = _
    rw [hp]
    apply Prod.ext
    · have h := (chartAt (Qa ℝ (Fin 2)) q).left_inv
        (mem_chart_source (Qa ℝ (Fin 2)) q)
      simpa only [lN.aLa] using h
    · rfl
  let f := N.coordinate ∘ lN.ak1 q
  let A := mfderiv (𝓡 3) (𝓡 3) f p
  obtain ⟨e, heA⟩ := N.fmu q hdom
  let v : Qa ℝ (Fin 3) := e.symm w
  have hv : A v = w := by
    change mfderiv (𝓡 3) (𝓡 3) f p (e.symm w) = w
    rw [← heA]
    exact e.apply_symm_apply w
  have d7 := N.w5N g he aZV hu lZ q s hs.2 v
  change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner (f p) (A v) (A v) at d7
  have hroot : (g.cV (f p) (A v)) ^ 2 = g.inner (f p) (A v) (A v) :=
    Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2).trans d7)
  have hnorm : ‖v‖ ≤ 2 * g.cV (f p) (A v) := by
    have hnonneg : 0 ≤ g.cV (f p) (A v) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg v]
  have mJ : |(lN.wP v).2| ≤ ‖v‖ :=
    PiLp.norm_apply_le v (2 : Fin 3)
  have hdiff : mvfderiv (𝓡 3) (fun z => (N.inverse z).2) (f p) (A v) =
      (lN.wP v).2 := N.lSq q hdom v
  have hbound := (congrArg abs hdiff).trans_le (mJ.trans hnorm)
  rw [hv] at hbound
  change |mvfderiv (𝓡 3) (fun z => (N.inverse z).2)
    (N.coordinate (lN.ak1 q p)) w| ≤
      2 * g.cV (N.coordinate (lN.ak1 q p)) w at hbound
  rw [lC] at hbound
  exact hbound
end PoincareMT.ah5
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
theorem w7B :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ u ∈ Icc (-1 : ℝ) 0,
        ∀ (g : RiemannianMetric 3 cZ) (D : aO g)
          (x : cZ) (N : ah5 epsilon⁻¹ x)
          (q : aZ) (s : ℝ), s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
          acF epsilon u (oP g N.coordinate) →
            D.iQ (N.coordinate (q, s)) < 2 := by
  classical
  by_contra h
  push Not at h
  have hbad (n : ℕ) := h (min (1 / 4) (1 / ((n : ℝ) + 1))) (by positivity)
  choose epsilon he dqf u hu g D x N q s hs lZ abo using hbad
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
  have bL1 : u' < 1 := hu'.2.trans_lt (by norm_num)
  have hreal (n : ℕ) :=
    (N n).w7C (g n) (D n) (q n) (s n) (hs n)
  choose G DG hG hnorm using hreal
  have abE := pzy
    (fun n => G (phi n)) (fun n => DG (phi n)) (fun n => epsilon (phi n))
    (fun n => oP (g (phi n)) (N (phi n)).coordinate)
    (fun n => q (phi n)) (fun n => s (phi n)) (fun n => u (phi n)) u' bL1
    (fun n => hs (phi n)) (fun n => hu (phi n)) (fun n => he (phi n))
    (fun n => hk (phi n)) (fun n => lZ (phi n))
    (as4.comp jw.tendsto_atTop) htime (fun n => hG (phi n))
  have oq : 1 / (1 - u') < (2 : ℝ) := by
    have hpos : 0 < 1 - u' := sub_pos.mpr bL1
    apply (div_lt_iff₀ hpos).mpr
    linarith [hu'.2]
  obtain ⟨n, hn⟩ := (abE.eventually (gt_mem_nhds oq)).exists
  have hge := abo (phi n)
  rw [← hnorm (phi n)] at hge
  linarith
theorem w7D :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ delta →
      ∀ u ∈ Icc (-1 : ℝ) 0,
        ∀ (g : RiemannianMetric 3 cZ) (D : aO g)
          (x : cZ) (N : ah5 epsilon⁻¹ x),
          acF epsilon u (oP g N.coordinate) →
            ∀ y ∈ N.carrier, D.iQ y < 2 := by
  obtain ⟨delta, hdelta, hbound⟩ := w7B
  refine ⟨delta, hdelta, fun epsilon he bWZ u hu g D x N lZ y hy => ?_⟩
  rw [← N.baW] at hy
  obtain ⟨⟨q, s⟩, hs, rfl⟩ := hy
  exact hbound epsilon he bWZ u hu g D x N q s hs.2 lZ
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
local notation "V" => EuclideanSpace ℝ (Fin 3)
theorem gGD (N : d9 g) (q : aZ)
    {p : V} (hp : (lN.wP p).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Qi (𝓡 3) (𝓡 3) ∞ (N.cO ∘ lN.ak1 q) p ∧
      (mfderiv (𝓡 3) (𝓡 3) (N.cO ∘ lN.ak1 q) p).IsInvertible := by
  have hc : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      N.cO (lN.ak1 q p) :=
    ⟨N.cCb, ⟨mem_univ _, hp⟩, fun _ _ => rfl⟩
  have hi : (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      N.cO (lN.ak1 q p)).IsInvertible :=
    ⟨hc.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine ⟨hc.contMDiffAt.comp p (lN.chE q p), ?_⟩
  rw [mfderiv_comp p (hc.mdifferentiableAt (by simp))
    ((lN.chE q p).mdifferentiableAt (by simp))]
  exact hi.comp (lN.fWg q p)
theorem pzE (N : d9 g) (q : aZ)
    {p : V} (hp : (lN.wP p).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (a b : Fin 3) :
    (N.scale⁻¹ ^ 2 • g.c7 (N.cO ∘ lN.ak1 q) p)
      (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) =
      vh (fun z v w => N.scale⁻¹ ^ 2 *
        oP g N.cO z v w)
        (chartAt (Qa ℝ (Fin 2)) q) (lN.wP p) a b := by
  have hc := N.acz.contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds
      (show lN.ak1 q p ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ from
        ⟨mem_univ _, hp⟩))
  have hd := (lN.chE q p).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp p (hc.mdifferentiableAt (by simp)) hd
  have hv (i : Fin 3) :
      mfderiv (𝓡 3) (𝓡 3) (N.cO ∘ lN.ak1 q) p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.cO (lN.ak1 q p)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt (Qa ℝ (Fin 2)) q).symm
          (lN.wP p).1 (oK i).1,
          (oK i).2) := by
    have lC := lN.dEI q p (EuclideanSpace.basisFun (Fin 3) ℝ i)
    rw [lN.cTh] at lC
    exact (congrArg (fun L => L (EuclideanSpace.basisFun (Fin 3) ℝ i)) hcomp).trans
      (congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        N.cO (lN.ak1 q p)) lC)
  exact congrArg₂ (fun v w => N.scale⁻¹ ^ 2 *
    g.inner (N.cO (lN.ak1 q p)) v w) (hv a) (hv b)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem w7P (N : d9 g) (q : aZ)
    {p : V} (hp : (lN.wP p).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (g' : RiemannianMetric 3 V) (_D' : aO g'),
      ∀ᶠ y in 𝓝 p, g'.jd y =
        N.scale⁻¹ ^ 2 • g.c7 (N.cO ∘ lN.ak1 q) y := by
  let : Qf (V →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (V →L[ℝ] ℝ) := inferInstance
  let : Qf (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let : Ql ℝ (V →L[ℝ] V →L[ℝ] ℝ) := inferInstance
  let U : Set V := {y | (lN.wP y).2 ∈
    Ioo (-N.epsilon⁻¹) N.epsilon⁻¹}
  let f := N.cO ∘ lN.ak1 q
  have hU : IsOpen U := isOpen_Ioo.preimage
    (continuous_snd.comp lN.wP.continuous)
  have jg : 0 < N.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr N.iO)
  obtain ⟨g', D', W, hW, hpW, _, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp
      (fun y => N.scale⁻¹ ^ 2 • g.c7 f y)
      (fun y hy => ((g.aii
        (N.gGD q hy).1).const_smul _).contDiffWithinAt)
      (fun y _ v w => congrArg (fun a : ℝ => N.scale⁻¹ ^ 2 * a) (g.symm (f y) _ _))
      (fun y hy v hv => mul_pos jg (g.pos (f y) _ (fun hz => hv
        ((N.gGD q hy).2.injective
          (hz.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) f y)).symm)))))
  exact ⟨g', D', Filter.mem_of_superset (hW.mem_nhds hpW) hcoeff⟩
theorem w7Q (N : d9 g)
    (he : N.epsilon ≤ 1 / 24) (q : aZ) (s : ℝ)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (v : V) :
    (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      (N.scale⁻¹ ^ 2 • g.c7 (N.cO ∘ lN.ak1 q)
        (lN.wP.symm (0, s))) v v := by
  let p := lN.wP.symm (0, s)
  let B := N.scale⁻¹ ^ 2 • g.c7 (N.cO ∘ lN.ak1 q) p
  let C := lN.bJw 0 p
  have hp : lN.wP p = (0, s) :=
    lN.wP.apply_symm_apply (0, s)
  have hdom : (lN.wP p).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [hp] using hs
  have hB (i j : Fin 3) :
      |(B - C) (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ 4 * N.epsilon := by
    have hb := N.aj0.close.ewK N.epsilon_pos
      (by norm_num) (by norm_num) (z := (q, s)) hs (Nat.zero_le _) ![i, j]
    dsimp only at hb
    rw [lN.aLa] at hb
    norm_num [abt] at hb
    have hC := lN.eUr 0 (by norm_num) q p i j
    change C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = _ at hC
    change |B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) -
      C (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)| ≤ _
    rw [hC, N.pzE q hdom, hp]
    simpa only [inv_pow] using hb.le
  have zL := lN.itS (B - C)
    (mul_nonneg (by norm_num) N.epsilon_pos.le) hB v
  change |B v v - C v v| ≤ 3 * (4 * N.epsilon) * ‖v‖ ^ 2 at zL
  have oq := lN.gGu (u := 0) le_rfl s v
  have cQ : 3 * (4 * N.epsilon) * ‖v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ B v v
  have hlo := (abs_le.mp (zL.trans cQ)).1
  change ‖v‖ ^ 2 ≤ C v v at oq
  linarith
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem py7
    {M : Type*} [Qb M] [Qd E M]
    [Qe (𝓡 3) ∞ M] [T2Space M]
    (g : RiemannianMetric 3 M) (D : aO g) (f : E → M)
    {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hf : ∀ z ∈ U, Qi (𝓡 3) (𝓡 3) ∞ f z)
    (hi : ∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible)
    (hR : Qi (𝓡 3) 𝓘(ℝ, ℝ) ∞ D.aF (f p)) :
    ∃ (g' : RiemannianMetric 3 E) (D' : aO g'),
      (∀ᶠ z in 𝓝 p, g'.jd z = g.c7 f z) ∧
      D'.aF p = D.aF (f p) ∧
      aje g' D' p = aje g D (f p) ∧
      D'.laplacian D'.aF p + 2 * D'.z6 p =
        D.laplacian D.aF (f p) + 2 * D.z6 (f p) := by
  obtain ⟨g', D', V, hVo, hpV, hVU, hcoeff⟩ :=
    RiemannianMetric.aIZ hU hp (g.c7 f)
      (fun z hz => (g.aii (hf z hz)).contDiffWithinAt)
      (fun z _ v w => g.symm (f z) _ _)
      (fun z hz v hv => by
        apply g.pos (f z)
        intro heq
        apply hv
        apply (hi z hz).injective
        exact heq.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) f z)).symm)
  have d7 (z : E) (hz : z ∈ V) : ∀ u v : E,
      g'.inner z u v = g.inner (f z)
        (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) := by
    intro u v
    exact congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A u v) (hcoeff z hz)
  have hscalar : D'.aF =ᶠ[𝓝 p] D.aF ∘ f := by
    filter_upwards [hVo.mem_nhds hpV] with z hz
    exact jQ7 D' D (hf z (hVU hz))
      (Filter.mem_of_superset (hU.mem_nhds (hVU hz)) fun y hy => hi y hy)
      (Filter.mem_of_superset (hVo.mem_nhds hz) fun y hy => d7 y hy)
  have hinv : ∀ᶠ z in 𝓝 p, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible :=
    Filter.mem_of_superset (hU.mem_nhds hp) fun z hz => hi z hz
  have cr9 : ∀ᶠ z in 𝓝 p, ∀ u v : E, g'.inner z u v = g.inner (f z)
      (mfderiv (𝓡 3) (𝓡 3) f z u) (mfderiv (𝓡 3) (𝓡 3) f z v) :=
    Filter.mem_of_superset (hVo.mem_nhds hpV) fun z hz => d7 z hz
  exact ⟨g', D', Filter.mem_of_superset (hVo.mem_nhds hpV) (fun z hz => hcoeff z hz),
    hscalar.self_of_nhds,
    py8 D' D (hf p hp) (hi p hp)
      (d7 p hpV) hR hscalar,
    w6C D' D (hf p hp) hinv cr9 hR hscalar⟩
theorem w5q
    (g : RiemannianMetric 3 E) (D : aO g) (Q : ℝ) (hQ : 0 < Q)
    (f : E → E) {U : Set E} (hU : IsOpen U) {p : E} (hp : p ∈ U)
    (hf : ∀ z ∈ U, Qi (𝓡 3) (𝓡 3) ∞ f z)
    (hi : ∀ z ∈ U, (mfderiv (𝓡 3) (𝓡 3) f z).IsInvertible) :
    ∃ (g' : RiemannianMetric 3 E) (D' : aO g'),
      (∀ᶠ z in 𝓝 p, g'.jd z = Q • g.c7 f z) ∧
      D'.aF p = D.aF (f p) / Q ∧
      aje g' D' p = aje g D (f p) / (Q * Real.sqrt Q) ∧
      D'.laplacian D'.aF p + 2 * D'.z6 p =
        (D.laplacian D.aF (f p) + 2 * D.z6 (f p)) / Q ^ 2 := by
  let G : RiemannianMetric 3 E := M13.ado g Q hQ
  let DG := M13.aol D Q hQ
  obtain ⟨g', D', hcoeff, hscalar, oR, aoC⟩ :=
    py7 G DG f hU hp hf hi
      (lR6 DG (f p)).contMDiffAt
  have hsc : DG.aF (f p) = D.aF (f p) / Q :=
    M13.bgV g G (Diffeomorph.refl (𝓡 3) E ∞) Q hQ
      (M13.aNS g Q hQ) D DG (f p)
  exact ⟨g', D', hcoeff, hscalar.trans hsc,
    oR.trans (w6m D Q hQ (f p)),
    aoC.trans (w6r D Q hQ (f p))⟩
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nJ
theorem pAx
    {M N : Type u} [Qb M] [Qb N]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qd (Qa ℝ (Fin 3)) N]
    [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ N]
    [Qk M] [Qo M] [T3Space M]
    {g : RiemannianMetric 3 M} (C : nJ g)
    (phi : Qj (𝓡 3) (𝓡 3) M N ∞)
    (hU : C.carrier ⊆ phi.source) :
    ∀ p ∈ phi '' C.aa4, ∃ V : Set N, ∃ f : N → ℝ,
      IsOpen V ∧ p ∈ V ∧ V ⊆ phi '' C.carrier ∧
        (∀ q ∈ V, q ∈ phi '' C.vQ ↔ f q ≤ 0) ∧ f p = 0 ∧
        Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞ f V ∧
        ∃ d : Qc (𝓡 3) p, d ≠ 0 ∧ mvfderiv (𝓡 3) f p d ≠ 0 := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, f, hV, hxV, hVU, lP, hfx, hf, d, hd, hdf⟩ :=
    C.bdR x hx
  have hVs : V ⊆ phi.source := hVU.trans hU
  have ax7 := hVs hxV
  have hleft : phi.invFun (phi x) = x := phi.left_inv ax7
  have himage : phi '' V ⊆ phi.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact phi.map_source (hVs hz)
  have yQ : MapsTo phi.invFun (phi '' V) V := by
    rintro _ ⟨z, hz, rfl⟩
    have iup : phi.invFun (phi z) = z := phi.left_inv (hVs hz)
    exact iup.symm ▸ hz
  refine ⟨phi '' V, f ∘ phi.invFun,
    phi.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV hVs,
    ⟨x, hxV, rfl⟩, image_mono hVU, ?_, ?_,
    hf.comp (phi.contMDiffOn_invFun.mono himage) yQ, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have iup : phi.invFun (phi z) = z := phi.left_inv (hVs hz)
    change phi z ∈ phi '' C.vQ ↔ f (phi.invFun (phi z)) ≤ 0
    rw [iup, ← lP z hz]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwU : w ∈ C.carrier := by
        rw [C.al8] at hw
        exact hw.1
      exact phi.toPartialEquiv.injOn (hU hwU) (hVs hz) heq ▸ hw
    · intro hzc
      exact ⟨z, hzc, rfl⟩
  · change f (phi.invFun (phi x)) = 0
    rw [hleft, hfx]
  · have jw := phi.mdifferentiableAt (by simp) ax7
    have hinv : MDifferentiableAt (𝓡 3) (𝓡 3) phi.invFun (phi x) :=
      phi.symm.mdifferentiableAt (by simp) (phi.map_source ax7)
    have aro : (phi.invFun ∘ phi) =ᶠ[𝓝 x] id :=
      eventuallyEq_of_mem (phi.open_source.mem_nhds ax7)
        (fun z hz => phi.left_inv hz)
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) phi.invFun (phi x))
        ((mfderiv (𝓡 3) (𝓡 3) phi x) d) = d := by
      have h : mfderiv (𝓡 3) (𝓡 3) (phi.invFun ∘ phi) x =
          mfderiv (𝓡 3) (𝓡 3) (id : M → M) x := aro.mfderiv_eq
      rw [mfderiv_comp x hinv jw, mfderiv_id] at h
      exact congrArg (fun A : Qa ℝ (Fin 3) →L[ℝ]
        Qa ℝ (Fin 3) => A d) h
    refine ⟨mfderiv (𝓡 3) (𝓡 3) phi x d, ?_, ?_⟩
    · intro hzero
      rw [hzero, map_zero] at hderiv
      exact hd hderiv.symm
    · have cmI : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (phi.invFun (phi x)) := by
        rw [hleft]
        exact (hf.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply (phi x) cmI hinv, hderiv, hleft]
      exact hdf
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "E2" => EuclideanSpace ℝ (Fin 2)
theorem xcd
    {epsilon : ℝ} {C : abl}
    (he : 0 < epsilon) (hC : acF epsilon 0 C)
    (B : ℕ → abl) (hB : ∀ k, akJ epsilon (B k))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1))
    (nQ : ∀ r ≤ ⌊epsilon⁻¹⌋₊, ∀ i j : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ K : ℕ, ∀ k ≥ K, ∀ q : aZ, ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
        ‖iteratedFDeriv ℝ r (fun y => vh (B k)
          (chartAt E2 q) y i j - vh C
            (chartAt E2 q) y i j) (0, s)‖ < eta)
    (r : ℕ) (hr : r ≤ ⌊epsilon⁻¹⌋₊) (i j : Fin 3) (eta : ℝ) (jh : 0 < eta) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ q : aZ, ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
      ‖iteratedFDeriv ℝ r (fun y => vh
        (fun z v w => a k * B k z v w) (chartAt E2 q) y i j -
        vh C (chartAt E2 q) y i j) (0, s)‖ < eta := by
  classical
  by_contra hn
  push Not at hn
  choose sigma oO q s hs hbad using hn
  have hsig : Tendsto sigma atTop atTop := tendsto_atTop_mono oO tendsto_id
  let f (k : ℕ) (y : n6) :=
    vh (B (sigma k)) (chartAt E2 (q k)) y i j
  let g (k : ℕ) (y : n6) :=
    vh C (chartAt E2 (q k)) y i j
  have hf (k : ℕ) : Qq ℝ ∞ (f k) (0, s k) := by
    apply (hB (sigma k) (q k) i j).contDiffAt
    apply ((chartAt E2 (q k)).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial, hs k⟩
  have hg (k : ℕ) : Qq ℝ ∞ (g k) (0, s k) :=
    hC.cGb (q k) (0, s k) (hs k) i j
  have zL : Tendsto (fun k => iteratedFDeriv ℝ r (fun y => f k y - g k y) (0, s k))
      atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro d hd
    obtain ⟨K, hK⟩ := nQ r hr i j d hd
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hsig.eventually (eventually_ge_atTop K))
    refine ⟨J, ?_⟩
    intro k hk
    simpa only [dist_zero_right] using hK (sigma k) (hJ k hk) (q k) (s k) (hs k)
  obtain ⟨D, _hD, hbound⟩ := pzH hC he r hr
  have cQ : Tendsto (fun k => (a (sigma k) - 1) •
      iteratedFDeriv ℝ r (g k) (0, s k)) atTop (𝓝 0) := by
    have hb : ∀ᶠ k in atTop, ‖(a (sigma k) - 1) •
        iteratedFDeriv ℝ r (g k) (0, s k)‖ ≤ ‖a (sigma k) - 1‖ * D := by
      filter_upwards [] with k
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hbound (q k) (s k) (hs k) i j) (norm_nonneg _)
    apply squeeze_zero_norm' hb
    simpa only [Function.comp_apply, sub_self, norm_zero, zero_mul] using
      (((ha.comp hsig).sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.mul_const D)
  have hmain : Tendsto (fun k => a (sigma k) •
      iteratedFDeriv ℝ r (fun y => f k y - g k y) (0, s k)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, smul_zero] using (ha.comp hsig).smul zL
  have hlim : Tendsto (fun k => iteratedFDeriv ℝ r
      (fun y => a (sigma k) * f k y - g k y) (0, s k)) atTop (𝓝 0) := by
    have hh := hmain.add cQ
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [] with k
    have hr' : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
    symm
    change iteratedFDeriv ℝ r (fun y => a (sigma k) • f k y - g k y) (0, s k) = _
    rw [fun_iteratedFDeriv_sub_apply (((hf k).const_smul (a (sigma k))).of_le hr')
      ((hg k).of_le hr')]
    change iteratedFDeriv ℝ r (a (sigma k) • f k) (0, s k) - _ = _
    rw [iteratedFDeriv_const_smul_apply ((hf k).of_le hr'),
      fun_iteratedFDeriv_sub_apply ((hf k).of_le hr') ((hg k).of_le hr')]
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hnorm := hlim.norm
  rw [norm_zero] at hnorm
  exact (not_le.mpr jh) (ge_of_tendsto hnorm (Eventually.of_forall (fun k => hbad k)))
theorem w9m
    {epsilon : ℝ} {C : abl}
    (he : 0 < epsilon) (hC : acF epsilon 0 C)
    (B : ℕ → abl) (hB : ∀ k, akJ epsilon (B k))
    (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 1))
    (nQ : ∀ r ≤ ⌊epsilon⁻¹⌋₊, ∀ i j : Fin 3, ∀ eta : ℝ, 0 < eta →
      ∃ K : ℕ, ∀ k ≥ K, ∀ q : aZ, ∀ s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹,
        ‖iteratedFDeriv ℝ r (fun y => vh (B k)
          (chartAt E2 q) y i j - vh C
            (chartAt E2 q) y i j) (0, s)‖ < eta) :
    ∀ᶠ k in atTop, acF epsilon 0 (fun z v w => a k * B k z v w) := by
  let B' (k : ℕ) : abl := fun z v w => a k * B k z v w
  have hB' (k : ℕ) : akJ epsilon (B' k) :=
    fun q i j => (hB k q i j).const_smul (a k)
  have acg : aiP epsilon {0} (fun _ => C) := by
    refine ⟨fun _ _ => hC.1, hC.2.choose, hC.2.choose_spec.1, ?_⟩
    intro u hu z hz
    have hu0 : u = 0 := mem_singleton_iff.mp hu
    simpa only [hu0] using hC.2.choose_spec.2 z hz
  obtain ⟨eta, jh, aby⟩ := acg.pzA
    (fun u hu => by simpa only [mem_singleton_iff.mp hu] using zero_lt_one)
  have hAt (D : abl) (hD : akJ epsilon D)
      (q : aZ) (s : ℝ) (hs : s ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) (i j : Fin 3) :
      Qq ℝ ∞ (fun y => vh D (chartAt E2 q) y i j)
        (0, s) := by
    apply (hD q i j).contDiffAt
    apply ((chartAt E2 q).open_target.prod isOpen_Ioo).mem_nhds
    exact ⟨by rw [bVK]; trivial, hs⟩
  obtain ⟨K, hK⟩ := pAH ⌊epsilon⁻¹⌋₊ {0}
    isCompact_singleton (fun u hu => by simpa only [mem_singleton_iff.mp hu] using zero_lt_one)
    epsilon⁻¹ (fun k _ => B' k) (fun _ _ => C)
    (fun k _ _ => hAt _ (hB' k)) (fun _ _ _ => hAt _ hC.1) (by
      intro r hr i j d hd
      obtain ⟨J, hJ⟩ := xcd
        he hC B hB a ha nQ r hr i j d hd
      exact ⟨J, fun k hk _ _ => hJ k hk⟩) eta jh
  filter_upwards [eventually_ge_atTop K] with k hk
  have hh := aby (fun _ => B' k) (fun _ _ => hB' k)
    (fun u hu z hz => (hK k hk u hu z hz).le)
  exact ⟨hh.1 0 (mem_singleton 0), hh.2.choose, hh.2.choose_spec.1,
    hh.2.choose_spec.2 0 (mem_singleton 0)⟩
end PoincareMT.lN
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.lN
private theorem xdk {r : ℕ}
    {F : ℕ → n6 [×r]→L[ℝ] ℝ}
    (h : ∀ a : Fin r → Fin 3,
      Tendsto (fun k => F k (fun j => oK (a j)))
        atTop (𝓝 0)) : Tendsto F atTop (𝓝 0) := by
  let ev : (n6 [×r]→L[ℝ] ℝ) →ₗ[ℝ]
      ((Fin r → Fin 3) → ℝ) :=
    { toFun := fun T a => T (fun j => oK (a j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map wP.toLinearEquiv
  have hb (i : Fin 3) : b i = oK i := cTh i
  have hinj : Function.Injective ev := by
    intro T S hTS
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => b)
    intro a
    change T (fun j => b (a j)) = S (fun j => b (a j))
    simp only [hb]
    exact congrFun hTS a
  let : FiniteDimensional ℝ (n6 [×r]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ev hinj
  have hev := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply hev.isInducing.tendsto_nhds_iff.mpr
  change Tendsto (fun (k : ℕ) (a : Fin r → Fin 3) =>
    F k (fun j => oK (a j)))
      atTop (𝓝 (fun _ : Fin r → Fin 3 => (0 : ℝ)))
  exact tendsto_pi_nhds.mpr h
theorem xdl
    (epsilon u s : ℕ → ℝ) (B : ℕ → abl)
    (q : ℕ → aZ) (s₀ : ℝ) (M : ℕ)
    (he : ∀ k, 0 < epsilon k) (hlo : ∀ k, -1 ≤ u k) (hu : ∀ k, u k < 1)
    (hs : ∀ k, s k ∈ Ioo (-(epsilon k)⁻¹) (epsilon k)⁻¹)
    (lZ : ∀ k, acF (epsilon k) (u k) (B k))
    (hdegree : ∀ k, M ≤ ⌊(epsilon k)⁻¹⌋₊)
    (as4 : Tendsto epsilon atTop (𝓝 0)) (btU : Tendsto s atTop (𝓝 s₀))
    (r n : ℕ) (hnr : n + r ≤ M) (a : Fin (2 + n) → Fin 3) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
      abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
        (B k) n y a) (0, s k)) atTop (𝓝 0) := by
  let T (n k : ℕ) (a : Fin (2 + n) → Fin 3) (y : n6) :=
    abt (u k) (chartAt (Qa ℝ (Fin 2)) (q k))
      (B k) n y a
  let G (i j l : Fin 3) (y : n6) :=
    akc 0 (chartAt (Qa ℝ (Fin 2)) (q 0)) y i j l
  have hG (i j l : Fin 3) : ContDiff ℝ ∞ (G i j l) :=
    bqS zero_lt_one (q 0) i j l
  have aQ4 (k : ℕ) (y : n6) (i j l : Fin 3) :
      akc (u k) (chartAt (Qa ℝ (Fin 2)) (q k)) y i j l =
        G i j l y := by
    change _ = akc 0 (chartAt (EuclideanSpace ℝ (Fin 2)) (q 0)) y i j l
    rw [ewI (hu k), ewI zero_lt_one]
  have hp : Tendsto (fun k => ((0, s k) : n6)) atTop (𝓝 (0, s₀)) :=
    tendsto_const_nhds.prodMk_nhds btU
  have hT (n k : ℕ) (a : Fin (2 + n) → Fin 3) : Qq ℝ ∞ (T n k a) (0, s k) :=
    fmp (hu k) (q k) (B k) (0, s k)
      (fun i j => (lZ k).cGb (q k) (0, s k) (hs k) i j) n a
  change Tendsto (fun k => iteratedFDeriv ℝ r (T n k a) (0, s k)) atTop (𝓝 0)
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    cases r with
    | zero =>
      apply squeeze_zero_norm
        (fun k => ?_) (by simpa only [mul_zero] using as4.const_mul ((2 : ℝ) ^ (2 + n)))
      have hn : n ≤ ⌊(epsilon k)⁻¹⌋₊ := (by omega : n ≤ M).trans (hdegree k)
      have h := (lZ k).ewK (he k) (hlo k) (hu k)
        (z := (q k, s k)) (hs k) hn a
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, T, aLa] using h.le
    | succ r =>
      apply xdk
      intro v
      let d := v (Fin.last r)
      let aa : Fin (2 + (n + 1)) → Fin 3 := Fin.cons d a
      let J (k : ℕ) (i : Fin (2 + n)) (j : Fin 3) (y : n6) :=
        G j d (a i) y * T n k (Function.update a i j) y
      have hJ (k : ℕ) (i : Fin (2 + n)) (j : Fin 3) :
          Qq ℝ ∞ (J k i j) (0, s k) :=
        (hG j d (a i)).contDiffAt.mul (hT n k (Function.update a i j))
      have dli (i : Fin (2 + n)) (j : Fin 3) :
          Tendsto (fun k => iteratedFDeriv ℝ r (J k i j) (0, s k)) atTop (𝓝 0) := by
        have h := fmc
          (f := fun _ => G j d (a i)) (f₀ := G j d (a i))
          (g := fun k => T n k (Function.update a i j)) (g₀ := fun _ => (0 : ℝ))
          (p₀ := (0, s₀)) r (hG j d (a i)).contDiffAt contDiffAt_const
          (Eventually.of_forall fun _ => (hG j d (a i)).contDiffAt)
          (Eventually.of_forall fun k => hT n k (Function.update a i j))
          (fun m _ => ((hG j d (a i)).contDiffAt.continuousAt_iteratedFDeriv
            (by exact_mod_cast le_top (a := (m : ℕ∞)))).tendsto.comp hp)
          (fun m hm => by
            simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply] using
              ih m (by omega) n (by omega) (Function.update a i j))
        simpa only [mul_zero, iteratedFDeriv_fun_zero, Pi.zero_apply] using h
      have hrec (k : ℕ) : (fun y => fderiv ℝ (T n k a) y (oK d)) =
          fun y => T (n + 1) k aa y + ∑ i : Fin (2 + n), ∑ j : Fin 3, J k i j y := by
        funext y
        simp only [T, aa, abt, awk,
          Fin.cons_zero, Fin.cons_succ, J, aQ4]
        exact (sub_add_cancel _ _).symm
      have hderiv : Tendsto (fun k => iteratedFDeriv ℝ r
          (fun y => fderiv ℝ (T n k a) y (oK d)) (0, s k))
          atTop (𝓝 0) := by
        have hsum : Tendsto (fun k => ∑ i : Fin (2 + n), ∑ j : Fin 3,
            iteratedFDeriv ℝ r (J k i j) (0, s k)) atTop
            (𝓝 (∑ _i : Fin (2 + n), ∑ _j : Fin 3,
              (0 : n6 [×r]→L[ℝ] ℝ))) :=
          tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => dli i j))
        simp only [Finset.sum_const_zero] at hsum
        have hlim := (ih r (Nat.lt_succ_self r) (n + 1) (by omega) aa).add hsum
        simp only [add_zero] at hlim
        apply hlim.congr'
        apply Eventually.of_forall
        intro k
        have hr : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
        change iteratedFDeriv ℝ r (T (n + 1) k aa) (0, s k) +
          ∑ i : Fin (2 + n), ∑ j : Fin 3, iteratedFDeriv ℝ r (J k i j) (0, s k) =
          iteratedFDeriv ℝ r
          (fun y => fderiv ℝ (T n k a) y (oK d)) (0, s k)
        rw [hrec k, fun_iteratedFDeriv_add_apply ((hT (n + 1) k aa).of_le hr)
          ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => hJ k i j).of_le hr),
          iteratedFDeriv_fun_sum_apply (fun i _ =>
            (ContDiffAt.sum fun j _ => hJ k i j).of_le hr)]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [iteratedFDeriv_fun_sum_apply (fun j _ => (hJ k i j).of_le hr)]
      apply squeeze_zero_norm (fun k => ?_) (by simpa only [norm_zero] using hderiv.norm)
      rw [pyX r (hT n k a)]
      have h := (iteratedFDeriv ℝ r
        (fun y => fderiv ℝ (T n k a) y (oK d)) (0, s k)).le_opNorm
          (Fin.init (fun j => oK (v j)))
      have hb (i : Fin 3) : ‖oK i‖ = 1 := by
        fin_cases i <;> simp [oK, Prod.norm_def]
      simpa only [Fin.init_def, hb, Finset.prod_const_one, mul_one] using h
theorem w9f
    (epsilon u s : ℕ → ℝ) (B : ℕ → abl)
    (q : ℕ → aZ) (s₀ : ℝ) (M : ℕ)
    (he : ∀ k, 0 < epsilon k) (hlo : ∀ k, -1 ≤ u k) (hu : ∀ k, u k < 1)
    (hs : ∀ k, s k ∈ Ioo (-(epsilon k)⁻¹) (epsilon k)⁻¹)
    (lZ : ∀ k, acF (epsilon k) (u k) (B k))
    (hdegree : ∀ k, M ≤ ⌊(epsilon k)⁻¹⌋₊)
    (as4 : Tendsto epsilon atTop (𝓝 0)) (btU : Tendsto s atTop (𝓝 s₀))
    (r : ℕ) (hr : r ≤ M) (i j : Fin 3) :
    Tendsto (fun k => iteratedFDeriv ℝ r (fun y : n6 =>
      vh (B k) (chartAt (Qa ℝ (Fin 2)) (q k)) y i j -
        ab6 (u k) (chartAt (Qa ℝ (Fin 2)) (q k)) y i j)
          (0, s k)) atTop (𝓝 0) := by
  exact xdl epsilon u s B q s₀ M he hlo hu hs
    lZ hdegree as4 btU r 0 (by omega) ![i, j]
end PoincareMT.lN
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.lN
local notation "V" => cZ
theorem w9P
    (g : ℕ → RiemannianMetric 3 V) (D : ∀ n, aO (g n))
    (epsilon : ℕ → ℝ) (B : ℕ → abl) (q : ℕ → aZ)
    (s u : ℕ → ℝ) (u' : ℝ) (hu' : u' < 1)
    (hs : ∀ n, s n ∈ Set.Ioo (-(epsilon n)⁻¹) (epsilon n)⁻¹)
    (hlo : ∀ n, -1 ≤ u n) (hu : ∀ n, u n < 1)
    (he : ∀ n, 0 < epsilon n) (hk : ∀ n, 2 ≤ ⌊(epsilon n)⁻¹⌋₊)
    (lZ : ∀ n, acF (epsilon n) (u n) (B n))
    (hlim : Tendsto epsilon atTop (𝓝 0)) (htime : Tendsto u atTop (𝓝 u'))
    (hcoeff : ∀ n (i j : Fin 3),
      (fun p : V => (g n).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)) =ᶠ[𝓝 0]
      (fun p => vh (B n)
        (chartAt (Qa ℝ (Fin 2)) (q n))
          (wP p + (0, s n)) i j)) :
    Tendsto (fun n => (D n).aF 0) atTop (𝓝 (1 / (1 - u'))) := by
  let model := ayN u' hu'
  let cB7 := eUl u' hu'
  let varying n := ayN (u n) (hu n)
  have nQ (r : ℕ) (hr : r ≤ 2) (i j : Fin 3) :
      Tendsto (fun n => iteratedFDeriv ℝ r (fun p : V => (g n).inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0) atTop
      (𝓝 (iteratedFDeriv ℝ r (fun p : V => model.inner p
        (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0)) := by
    let J (G : RiemannianMetric 3 V) := iteratedFDeriv ℝ r
      (fun p : V => G.inner p (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0
    have zL : Tendsto (fun n => J (g n) - J (varying n)) atTop (𝓝 0) := by
      apply jQS
      intro a
      have hbound (n : ℕ) :
          ‖iteratedFDeriv ℝ r (fun p : V => (g n).inner p
              (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0
              (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k)) -
            iteratedFDeriv ℝ r (fun p : V => (varying n).inner p
              (EuclideanSpace.basisFun (Fin 3) ℝ i)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) 0
              (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))‖ ≤ 52 * epsilon n := by
        have hr' : (r : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top (a := (r : ℕ∞))
        have hsub := iteratedFDeriv_sub_apply
          ((fmg (g n) 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
          ((fmg (varying n) 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
            (EuclideanSpace.basisFun (Fin 3) ℝ j)).of_le hr')
        have hsv := congrArg (fun T => T
          (fun k => EuclideanSpace.basisFun (Fin 3) ℝ (a k))) hsub
        have hb := (lZ n).jRq
          (he n) (hlo n) (hu n) (q n) (s n) (hs n) (hk n) (g n) i j (hcoeff n i j) hr a
        exact ((congrArg abs hsv).symm.trans_lt hb).le
      exact squeeze_zero_norm hbound (by simpa only [mul_zero] using hlim.const_mul 52)
    have oq : Tendsto (fun n => J (varying n)) atTop (𝓝 (J model)) :=
      ((pyW r 0 (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (EuclideanSpace.basisFun (Fin 3) ℝ j)).tendsto u').comp htime
    simpa only [sub_add_cancel, zero_add] using zL.add oq
  have hscalar := lSc
    D cB7 0 (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis nQ
  have oq : cB7.aF 0 = 1 / (1 - u') := by
    have h := jQ8 u' hu' cB7 (q 0) 0
    simpa only [← Prod.zero_eq_mk, map_zero] using h
  exact oq ▸ hscalar
end PoincareMT.lN
end
section
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology ENNReal Manifold
open Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
def bsC.restrict {m : ℕ}
    {u : aW → Qa ℝ (Fin m)}
    {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R r : ℝ}
    (S : bsC u V center R) (hr : 0 < r) (hrR : r ≤ R) :
    bsC u V center r := by
  have hsub : ball center r ⊆ ball center R := ball_subset_ball hrR
  have dMU : closedBall center r ⊆ closedBall center R := closedBall_subset_closedBall hrR
  have hprod : closedBall center r ×ˢ closedBall (u center) S.cky ⊆
      closedBall center R ×ˢ closedBall (u center) S.cky :=
    prod_mono dMU Subset.rfl
  refine { S with
    radius_pos := hr
    a8N := S.a8N.mono dMU
    bHT := S.bHT.mono_measure (Measure.restrict_mono hsub le_rfl)
    bgN := fun i => (S.bgN i).mono_measure (Measure.restrict_mono hsub le_rfl)
    aUg := fun i a => (S.aUg i a).restrict isOpen_ball hsub
    b9b := S.b9b.mono_left dMU
    asX_continuous := S.asX_continuous.mono (prod_mono hprod Subset.rfl)
    en7 := S.en7.mono (prod_mono hprod Subset.rfl)
    asX_bound := fun z hz q => S.asX_bound z (hprod hz) q
    g9M := fun z hz q => S.g9M z (hprod hz) q
    asX_monotone := fun z hz q w => S.asX_monotone z (hprod hz) q w
    asX_gradient_bound := fun z hz q w => S.asX_gradient_bound z (hprod hz) q w
    asX_base_bound := fun x hx y hy q => S.asX_base_bound x (hprod hx) y (hprod hy) q
    jiR := fun z hz q w => S.jiR z (hprod hz) q w
    jiS := fun x hx y hy q => S.jiS x (hprod hx) y (hprod hy) q
    asX_integrable := fun phi hp hpc hps =>
      (S.asX_integrable phi hp hpc (hps.trans hsub)).mono_set hsub
    kNn := fun phi hp hpc hps =>
      (S.kNn phi hp hpc (hps.trans hsub)).mono_set hsub
    equation := ?_ }
  intro phi hp hpc hps
  have he := S.equation phi hp hpc (hps.trans hsub)
  have hnot (x : aW) (hx : x ∉ ball center r) : x ∉ tsupport phi :=
    fun ht => hx (hps ht)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by
        simp only [fderiv_of_notMem_tsupport (𝕜 := ℝ) (hnot x hx.2), zero_apply,
          Prod.mk_zero_zero, map_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (hnot x hx.2), map_zero])] at he
  exact he
theorem sT1 :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (m : ℕ)
      {u : aW → Qa ℝ (Fin m)}
      {V : Fin 2 → aW → Qa ℝ (Fin m)} {center : aW} {R : ℝ}
      (S : bsC u V center R) (C : a8P m),
      S.asX = C.asX → S.source = C.source →
      ∀ {O : Set (aW × Qa ℝ (Fin m))}, IsOpen O → (center, u center) ∈ O →
      Qp ℝ ∞ C.principal O → Qp ℝ ∞ C.be5 O →
      Qp ℝ ∞ C.boe O → Qp ℝ ∞ C.bB6 O →
      ∀ {nu : ℝ}, 0 < nu →
      (∀ z ∈ O, ∀ q, nu * ‖q‖ ^ 2 ≤ C.principal z q q) →
      eIT C O delta → ContDiffAt ℝ ∞ u center := by
  obtain ⟨delta, hdelta, hfinite⟩ := sTY
  refine ⟨delta, hdelta, ?_⟩
  intro m u V center R S C aqc hsource O hO hcenter hA hc hB hd nu hnu atg N
  have hu : ContinuousAt u center :=
    S.a8N.continuousAt (closedBall_mem_nhds center S.radius_pos)
  have iJ := (continuousAt_id.prodMk hu).preimage_mem_nhds (hO.mem_nhds hcenter)
  obtain ⟨s, hs, cQ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp iJ
  let r := min (s / 2) (R / 2)
  have hr : 0 < r := lt_min (half_pos hs) (half_pos S.radius_pos)
  have hrs : r ≤ s := (min_le_left _ _).trans (half_le_self hs.le)
  have hrR : r ≤ R := (min_le_right _ _).trans (half_le_self S.radius_pos.le)
  have hmap : MapsTo (fun x => (x, u x)) (closedBall center r) O :=
    fun x hx => cQ (closedBall_subset_closedBall hrs hx)
  apply contDiffAt_infty.mpr
  intro k
  exact hfinite k m (S.restrict hr hrR) C aqc hsource hO hmap hA hc hB hd
    hnu atg N
theorem sT2
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (f : C(aZ, M))
    (jU : ∀ p : aZ,
      Qq ℝ ∞ (crd (n := n) f p) ((chartAt aW p) p)) :
    ContMDiff (𝓡 2) (𝓡 n) ∞ f := by
  intro p
  let cs := chartAt aW p
  let ct := chartAt (Qa ℝ (Fin n)) (f p)
  let u := crd (n := n) f p
  have hps : p ∈ cs.source := mem_chart_source aW p
  have hpt : f p ∈ ct.source := mem_chart_source (Qa ℝ (Fin n)) (f p)
  have hvalue : u (cs p) = ct (f p) := by
    change ct (f (cs.symm (cs p))) = ct (f p)
    rw [cs.left_inv hps]
  have hi : Qi (𝓡 n) (𝓡 n) ∞ ct.symm (u (cs p)) := by
    rw [hvalue]
    exact contMDiffOn_chart_symm.contMDiffAt (ct.open_target.mem_nhds (ct.map_source hpt))
  have hs : Qi (𝓡 2) (𝓡 2) ∞ cs p :=
    contMDiffOn_chart.contMDiffAt (cs.open_source.mem_nhds hps)
  have hu : Qi (𝓡 2) (𝓡 n) ∞ u (cs p) :=
    contMDiffAt_iff_contDiffAt.mpr (jU p)
  apply ((hi.comp (cs p) hu).comp p hs).congr_of_eventuallyEq
  filter_upwards [cs.open_source.mem_nhds hps,
    f.continuous.continuousAt (ct.open_source.mem_nhds hpt)] with y hys hyt
  change f y = ct.symm (ct (f (cs.symm (cs y))))
  rw [cs.left_inv hys, ct.left_inv hyt]
theorem sT3
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) :
    ∃ a6m : ℝ, 0 < a6m ∧ a6m ≤ 1 / 32 ∧
      ∀ (b : M) (alpha : ℝ)
        (u : aW → Qa ℝ (Fin n))
        (V : Fin 2 → aW → Qa ℝ (Fin n))
        (center : aW) (radius : ℝ),
        1 ≤ alpha → alpha ≤ 1 + a6m →
        (S : aRJ g b alpha u V center radius) →
        (G : bB4 u V center radius) →
        dM6 u V center G.radius → Qq ℝ ∞ u center := by
  obtain ⟨delta, hdelta, hsmooth⟩ := sT1
  let a6m := min (1 / 32 : ℝ) (delta / 16)
  have oQ : 0 < a6m := lt_min (by norm_num) (div_pos hdelta (by norm_num))
  refine ⟨a6m, oQ, min_le_left _ _, ?_⟩
  intro b alpha u V center radius ha ha' S G H
  have cQ : 16 * (alpha - 1) ≤ delta := by
    have ht := min_le_right (1 / 32 : ℝ) (delta / 16)
    dsimp only [a6m] at ha'
    linarith
  obtain ⟨r, _, _, T, htF, htB⟩ :=
    sT4 S ha G H
  have hy : ajH (0 : Fin 3) (a3Z u center) ∈
      (extChartAt (𝓡 n) b).target := by
    rw [dxV]
    exact S.b9b (mem_closedBall_self S.radius_pos.le)
  obtain ⟨O, hO, hcenter, _, hA, hc, hB, hd, nu, hnu, atg, ⟨N⟩⟩ :=
    sT5 g b ha cQ (center, a3Z u center) hy
  have hJ := hsmooth (3 * n) T (cYy g b alpha)
    htF htB hO hcenter hA hc hB hd hnu atg N
  have hu := (ajH (0 : Fin 3)).contDiff.contDiffAt.comp center hJ
  have he : (ajH (0 : Fin 3)) ∘ a3Z u = u :=
    funext (dxV u)
  rwa [he] at hu
theorem nWG
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) :
    ∃ a6m : ℝ, 0 < a6m ∧ a6m ≤ 1 / 32 ∧
      ∀ (b : M) (alpha : ℝ)
        (u : aW → Qa ℝ (Fin n))
        (V : Fin 2 → aW → Qa ℝ (Fin n))
        (center : aW) (radius : ℝ),
        1 ≤ alpha → alpha ≤ 1 + a6m →
        aRJ g b alpha u V center radius → Qq ℝ ∞ u center := by
  obtain ⟨eh, heh, sT6, aru⟩ := sTs g
  obtain ⟨es, hes, _, hsmooth⟩ := sT3 g
  let a6m := min eh es
  refine ⟨a6m, lt_min heh hes, (min_le_left _ _).trans sT6, ?_⟩
  intro b alpha u V center radius ha ha' S
  have hah : alpha ≤ 1 + eh := ha'.trans (add_le_add le_rfl (min_le_left eh es))
  have has : alpha ≤ 1 + es := ha'.trans (add_le_add le_rfl (min_le_right eh es))
  obtain ⟨G⟩ := sT7 S ha
  obtain ⟨H⟩ := aru b alpha u V center radius ha hah S G
  exact hsmooth b alpha u V center radius ha has S G H
theorem g8R
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : fDZ g := by
  obtain ⟨a6m, oQ, _, hsmooth⟩ := nWG g
  intro b u V center radius S
  exact hsmooth b 1 u V center radius le_rfl (by linarith) S
theorem sMg
    {n : ℕ} {M : Type*} [Qb M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) :
    ∃ a6m : ℝ, 0 < a6m ∧ ∀ (alpha : ℝ) (S : gmQ g a6m alpha),
      ContMDiff (𝓡 2) (𝓡 n) ∞ S.map := by
  obtain ⟨a6m, oQ, _, hsmooth⟩ := nWG g
  refine ⟨a6m, oQ, ?_⟩
  intro alpha S
  apply sT2 S.map
  intro p
  exact hsmooth (S.map p) alpha (crd (n := n) S.map p)
    (S.chart p).column ((chartAt aW p) p) (S.chart p).radius
    S.kLF.1.le S.kLF.2.le (S.chart p).nUd
end PoincareMT.q6
end
end
