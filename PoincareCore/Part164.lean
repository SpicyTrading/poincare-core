/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Order.IsLUB
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue
import PoincareCore.Part157
import PoincareCore.Part158
import PoincareCore.Part156
import PoincareCore.Part159
import PoincareCore.Part161
import PoincareCore.Part160
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => AddCircle
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => NormedSpace
local notation:max "Qh" => IsCompact
local notation:max "Qi" => Diffeomorph
local notation:max "Qj" => ChartedSpace
local notation:max "Qk" => IsManifold
local notation:max "Ql" => ContMDiffOn
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => MDifferentiableAt
local notation:max "Qo" => Continuous
local notation:max "Qp" => DecidableEq
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => IsLocalDiffeomorph
local notation:max "Qs" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qa M]
  [Qj E₃ M] [Qk (𝓡 3) ∞ M]
  [T3Space M] [Qs M] [BorelSpace M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qa L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qj E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qk (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wP3
    (p : ℕ → (G).point) (hp : ∀ k, 0 < (G).scalar (p k))
    (hd : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (G) p hp hd) J)
    (hJ : UniqueDiffOn ℝ J) (N : d9 (C.limit.flow.metric 0))
    (m : ℕ) (hm : m + 1 ≤ Nat.floor N.epsilon⁻¹)
    {K : Set C.limit.rS.carrier} (hK : Qh K) (hNK : N.carrier ⊆ K)
    (rho : ℝ) (jD : 0 < rho) :
    ∀ᶠ k : ℕ in atTop, K ⊆ C.exhaustion.space k ∧
      ∀ (q : aZ) (s : ℝ), s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
            (avJ (C.embedding k) N.cO 0)
            (chartAt E₂ q) y i l -
          vh
            (oP (C.limit.flow.metric 0) N.cO)
            (chartAt E₂ q) y i l) (0, s)‖ < rho := by
  classical
  let P (k : ℕ) (q : aZ) (s : ℝ) : Prop :=
    ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh
          (avJ (C.embedding k) N.cO 0)
          (chartAt E₂ q) y i l -
        vh
          (oP (C.limit.flow.metric 0) N.cO)
          (chartAt E₂ q) y i l) (0, s)‖ < rho
  have hlocal (a : C.limit.rS.carrier) :
      ∃ U : Set C.limit.rS.carrier, U ∈ 𝓝 a ∧
        ∀ᶠ k : ℕ in atTop, ∀ (q : aZ) (s : ℝ),
          s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO (q, s) ∈ U → P k q s := by
    let c := extChartAt (𝓡 3) a
    obtain ⟨H, hH, haH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) a) (mem_extChartAt_target (I := 𝓡 3) a)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 a := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) a)
      ((continuousAt_extChartAt (I := 𝓡 3) a).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp haH))
    refine ⟨U, hU, ?_⟩
    filter_upwards [wQa
      R p hp hd C hJ N m hm a hH hHt rho jD] with k hk q s hs hx
    exact hk q s hs hx.1 hx.2
  choose U hU hbound using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover U (fun a _ => hU a)
  obtain ⟨j0, hj0⟩ := C.aoZ hK
  filter_upwards [S.eventually_all.mpr (fun a _ => hbound a), eventually_ge_atTop j0]
    with k hk hjk
  refine ⟨hj0.trans (C.exhaustion.avu hjk), ?_⟩
  intro q s hs
  obtain ⟨a, haS, hxa⟩ : ∃ a ∈ S, N.cO (q, s) ∈ U a := by
    simpa only [mem_iUnion, exists_prop] using hcover (hNK (N.a4z hs))
  exact hk a haS q s hs hxa
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qa M]
  [Qj (Qc ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
def aMi (g : RiemannianMetric n M) (alpha : ℝ)
    (f : aZ → M) : ℝ :=
  ∫ p, (1 + 2 * aPv g f p) ^ alpha
    ∂auC.e6
theorem e96 (g : RiemannianMetric n M)
    (f : aZ → M) (p : aZ) :
    0 ≤ aPv g f p := by
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro i _
  by_cases h : mfderiv (𝓡 2) (𝓡 n) f p
      (auC.orthonormalBasis p i) = 0
  · simp [h]
  · exact (g.pos _ _ h).le
theorem gmX (g : RiemannianMetric n M)
    (alpha : ℝ) (f : aZ → M) (hf : Qm (𝓡 2) (𝓡 n) ∞ f) :
    Integrable (fun p => (1 + 2 * aPv g f p) ^ alpha)
      auC.e6 := by
  have hbase : Qo (fun p => 1 + 2 * aPv g f p) :=
    continuous_const.add (continuous_const.mul
      (e9X g f hf).continuous)
  have hcont : Qo (fun p => (1 + 2 * aPv g f p) ^ alpha) :=
    hbase.rpow_const fun p => Or.inl (by
      have := e96 g f p
      positivity)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem g9F (g : RiemannianMetric n M)
    (alpha : ℝ) (f : aZ → M) : 0 ≤ aMi g alpha f := by
  apply integral_nonneg
  intro p
  exact Real.rpow_nonneg (by
    have := e96 g f p
    positivity) _
theorem kLi (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qm (𝓡 2) (𝓡 n) ∞ f) :
    aMi g 1 f = 4 * Real.pi + 2 * aOV g f := by
  have hi : Integrable (aPv g f)
      auC.e6 :=
    (e9X g f hf).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [aMi, Real.rpow_one]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
    integral_const_mul, jhj,
    nSV g f hf]
  simp
theorem nTz (g : RiemannianMetric n M)
    {alpha : ℝ} (aal : 1 ≤ alpha)
    (f : aZ → M) (hf : Qm (𝓡 2) (𝓡 n) ∞ f) :
    4 * Real.pi + 2 * aOV g f ≤ aMi g alpha f := by
  rw [← kLi g f hf]
  apply integral_mono (gmX g 1 f hf)
    (gmX g alpha f hf)
  intro p
  exact Real.rpow_le_rpow_of_exponent_le (by
    have := e96 g f p
    linarith) aal
theorem sRM (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qm (𝓡 2) (𝓡 n) ∞ f) :
    ∃ C : ℝ, 0 < C ∧ ∀ alpha : ℝ, 1 ≤ alpha → alpha ≤ 2 →
      aMi g alpha f < C := by
  refine ⟨aMi g 2 f + 1,
    by have := g9F g 2 f; linarith, fun alpha _ htwo => ?_⟩
  apply lt_of_le_of_lt (b := aMi g 2 f) ?_ (by linarith)
  apply integral_mono (gmX g alpha f hf)
    (gmX g 2 f hf)
  intro p
  exact Real.rpow_le_rpow_of_exponent_le
    (by have := e96 g f p; linarith) htwo
namespace q6
theorem cOI
    (g : RiemannianMetric n M) (b : M) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) b).target) :
    let B := g.c7 (extChartAt (𝓡 n) b).symm
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ UniformContinuousOn B K ∧
      (∀ y ∈ K, ‖B y‖ ≤ C) ∧ ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤ B y v v := by
  let B := g.c7 (extChartAt (𝓡 n) b).symm
  have hB : ContinuousOn B K := (g.apf b).continuousOn.mono hKt
  obtain ⟨a, ha, hab⟩ := bVW hK hB (by
    intro y hy v hv
    have hAv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v ≠ 0 := by
      intro hzero
      obtain ⟨e, he⟩ := g.aDh b (hKt hy)
      apply hv
      apply e.injective
      change (e : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v = e 0
      rw [map_zero, he]
      ext w
      change g.inner ((extChartAt (𝓡 n) b).symm y)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y w) = 0
      rw [hzero]
      simp +instances only [map_zero, zero_apply]
    exact g.pos _ _ hAv)
  have hnorm : ContinuousOn (fun y => ‖B y‖) K :=
    (continuous_norm (E := EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).comp_continuousOn hB
  obtain ⟨C, hC⟩ := hK.bddAbove_image hnorm
  exact ⟨a, max C 0, ha, le_max_right _ _, hK.uniformContinuousOn_of_continuous hB,
    fun y hy => (hC ⟨y, hy, rfl⟩).trans (le_max_left _ _), hab⟩
theorem jhx {F : Type*} [Qd F] [Qg ℝ F]
    (L : aW →L[ℝ] F) : ‖L‖ ^ 2 ≤
      2 * (‖L (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ ^ 2 +
        ‖L (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb : ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
    apply L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) (fun x => ?_)
    have hx := congrArg L (b.sum_repr x)
    simp only [map_sum, map_smul] at hx
    calc
      ‖L x‖ = ‖∑ i, b.repr x i • L (b i)‖ := congrArg norm hx.symm
      _ ≤ ∑ i, ‖b.repr x i • L (b i)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right
          ((PiLp.norm_apply_le (b.repr x) i).trans_eq (b.repr.norm_map x)) (norm_nonneg _)
      _ = (∑ i, ‖L (b i)‖) * ‖x‖ := by rw [← Finset.mul_sum]; ring
  rw [Fin.sum_univ_two] at hb
  have hs := sq_le_sq₀ (norm_nonneg L) (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr hb
  dsimp only [b] at hs
  nlinarith [sq_nonneg (‖L (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ -
    ‖L (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖)]
theorem jiq [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (g : RiemannianMetric n M) (e : M → F)
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, F) 1 e) :
    let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖mfderiv (𝓡 n) 𝓘(ℝ, F) e x‖ ≤ B := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : IsContinuousRiemannianBundle F (TangentSpace 𝓘(ℝ, F) : F → Type _) :=
    ⟨⟨(riemannianMetricVectorSpace F).inner,
      (riemannianMetricVectorSpace F).contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have j4 : UpperSemicontinuous (fun x => ‖mfderiv (𝓡 n) 𝓘(ℝ, F) e x‖) := by
    intro x B hB
    exact M40.gne (he x) hB
  obtain ⟨B, hB⟩ := (j4.upperSemicontinuousOn univ).bddAbove_of_isCompact isCompact_univ
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  exact (hB ⟨x, mem_univ _, rfl⟩).trans (le_max_left _ _)
theorem gmM [CompactSpace M]
    {F : Type*} [Qd F] [InnerProductSpace ℝ F]
    (g : RiemannianMetric n M) (e : M → F)
    (he : Qm (𝓡 n) 𝓘(ℝ, F) 1 e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : aW → M), Qm (𝓡 2) (𝓡 n) 1 f →
      ∀ z (i : Fin 2),
        ‖fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 ≤
          B * agl g f z := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨B, hB, hbound⟩ := jiq g e he
  refine ⟨2 * B ^ 2, by positivity, fun f hf z i => ?_⟩
  let v := mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)
  have hnorm : ‖(show F from mfderiv (𝓡 n) 𝓘(ℝ, F) e (f z) v)‖ ≤ B * ‖v‖ := by
    rw [← norm_tangentSpace_vectorSpace (x := e (f z))]
    exact ((mfderiv (𝓡 n) 𝓘(ℝ, F) e (f z)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _))
  have hder : fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      mfderiv (𝓡 n) 𝓘(ℝ, F) e (f z) v := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z (he.mdifferentiable (by simp) _)
      (hf.mdifferentiable (by simp) _)]
    rfl
  have hv : ‖v‖ ^ 2 = xZ g f z i i := (real_inner_self_eq_norm_sq v).symm
  have aPw : ‖v‖ ^ 2 ≤ 2 * agl g f z := by
    rw [hv, agl, Matrix.trace_fin_two]
    have h0 := bZU g f z 0
    have h1 := bZU g f z 1
    fin_cases i
    · change xZ g f z 0 0 ≤ 2 * (1 / 2 *
        (xZ g f z 0 0 + xZ g f z 1 1))
      linarith
    · change xZ g f z 1 1 ≤ 2 * (1 / 2 *
        (xZ g f z 0 0 + xZ g f z 1 1))
      linarith
  rw [hder]
  have aek := mul_self_le_mul_self (norm_nonneg _) hnorm
  nlinarith [mul_le_mul_of_nonneg_left aPw (sq_nonneg B)]
theorem sR0 {r B a E alpha : ℝ}
    (hr : 0 ≤ r) (hB : 0 ≤ B) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hE : 0 ≤ E) (aal : 1 ≤ alpha) (hder : r ^ 2 ≤ B * (E * a)) :
    r ^ (2 * alpha) ≤ B ^ alpha * (1 + 2 * E) ^ alpha * a := by
  have abo : r ^ 2 ≤ B * (1 + 2 * E) * a := hder.trans (by
    nlinarith [mul_nonneg (mul_nonneg hB ha0) hE, mul_nonneg hB ha0])
  calc
    _ = (r ^ 2) ^ alpha := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr]
      norm_num
    _ ≤ (B * (1 + 2 * E) * a) ^ alpha :=
      Real.rpow_le_rpow (sq_nonneg _) abo (by linarith)
    _ = B ^ alpha * (1 + 2 * E) ^ alpha * a ^ alpha := by
      rw [Real.mul_rpow (mul_nonneg hB (by positivity)) ha0,
        Real.mul_rpow hB (by positivity)]
    _ ≤ B ^ alpha * (1 + 2 * E) ^ alpha * a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one ha0 ha1 aal) (by positivity)
end q6
def bZV (g : RiemannianMetric n M) (alpha : ℝ) : Set ℝ :=
  {r | ∃ f : aZ → M, Qm (𝓡 2) (𝓡 n) ∞ f ∧
    ¬ aFp f ∧ aMi g alpha f = r}
theorem jhi (g : RiemannianMetric n M) (alpha : ℝ) :
    BddBelow (bZV g alpha) := by
  refine ⟨0, ?_⟩
  rintro r ⟨f, _, _, rfl⟩
  exact g9F g alpha f
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators NNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sHP
    (D : aO g) {f : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (x : M) (agQ : ∀ v : Qf (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    (v : Qf (𝓡 n) x) :
    g.cV x (D.connection (D.gradient f) x v) ≤ C * g.cV x v := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let A := D.connection (D.gradient f) x
  have hsym : A.IsSymmetric := by
    intro u w
    change g.inner x (A u) w = g.inner x u (A w)
    rw [g.symm x u, ← D.aHf (hf x),
      ← D.aHf (hf x)]
    exact D.dL0 hf x u w
  have hnorm : ‖A‖ ≤ C := by
    rw [A.norm_eq_iSup_rayleighQuotient hsym]
    apply ciSup_le
    intro w
    by_cases hw : w = 0
    · simp [hw, ContinuousLinearMap.rayleighQuotient, hC]
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    rw [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, abs_div,
      abs_of_pos hpos, div_le_iff₀ hpos]
    have h := agQ w
    rw [D.aHf (hf x)] at h
    change |inner ℝ (A w) w| ≤ C * inner ℝ w w at h
    simpa only [real_inner_self_eq_norm_sq] using h
  exact (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg v))
theorem sHQ
    (D : aO g) {f : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (agQ : ∀ x : M, ∀ v : Qf (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    {ε : ℝ} (hε : 0 < ε) (x : M) :
    g.cV x (D.gradient
      (fun y => Real.sqrt (g.inner y (D.gradient f y) (D.gradient f y) + ε)) x) ≤
        ((n : ℝ) + 1) * C := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qf (𝓡 n) x) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  have hsum : (∑ i, g.inner x
      (D.connection (D.gradient f) x (g.orthonormalBasis x i))
      (D.connection (D.gradient f) x (g.orthonormalBasis x i))) ≤ (n : ℝ) * C ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin (Module.finrank ℝ (Qf (𝓡 n) x)), C ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := D.sHP hf hC x (agQ x)
          (g.orthonormalBasis x i)
        have he : g.cV x (g.orthonormalBasis x i) = 1 :=
          (g.orthonormalBasis x).norm_eq_one i
        rw [he, mul_one] at h
        change inner ℝ (D.connection (D.gradient f) x (g.orthonormalBasis x i))
          (D.connection (D.gradient f) x (g.orthonormalBasis x i)) ≤ C ^ 2
        rw [real_inner_self_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by simp [hdim]
  have hk := (D.nSf (D.bp1 hf) hε x).trans hsum
  have htarget : (n : ℝ) * C ^ 2 ≤ (((n : ℝ) + 1) * C) ^ 2 := by
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg C,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg C)]
  have yT := Real.sqrt_le_sqrt (hk.trans htarget)
  rw [Real.sqrt_sq (mul_nonneg (by positivity) hC)] at yT
  exact yT
variable [T3Space M] [ConnectedSpace M]
theorem sHR
    (D : aO g) (hc : mC g) {f : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (agQ : ∀ x : M, ∀ v : Qf (𝓡 n) x,
      |D.k8 f x v v| ≤ C * g.inner x v v)
    (p x : M) :
    g.cV x (D.gradient f x) ≤ g.cV p (D.gradient f p) + 1 +
      (((n : ℝ) + 1) * C) * (g.edist p x).toReal := by
  let w := fun y => Real.sqrt (g.inner y (D.gradient f y) (D.gradient f y) + 1)
  have hw : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ w :=
    gmh (D.bp1 hf) (by norm_num)
  let B : ℝ≥0 := ⟨((n : ℝ) + 1) * C, mul_nonneg (by positivity) hC⟩
  have hinc := g.e8V hc hw p x
    (L := B) (fun y _ => D.sHQ
      hf hC agQ (by norm_num : (0 : ℝ) < 1) y)
  have hpx : w x ≤ w p + B * (g.edist p x).toReal := by
    linarith [(le_abs_self (w x - w p)).trans hinc]
  have hx : g.cV x (D.gradient f x) ≤ w x :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have hp : w p ≤ g.cV p (D.gradient f p) + 1 := by
    have hq : 0 ≤ g.inner p (D.gradient f p) (D.gradient f p) := by
      by_cases h : D.gradient f p = 0
      · simp [h]
      · exact (g.pos p _ h).le
    have hq1 : 0 ≤ g.inner p (D.gradient f p) (D.gradient f p) + 1 := by linarith
    have hsq := Real.sq_sqrt hq
    have nSg := Real.sq_sqrt hq1
    dsimp [w, RiemannianMetric.cV]
    nlinarith [Real.sqrt_nonneg (g.inner p (D.gradient f p) (D.gradient f p)),
      Real.sqrt_nonneg (g.inner p (D.gradient f p) (D.gradient f p) + 1)]
  change w x ≤ w p + ((n : ℝ) + 1) * C * (g.edist p x).toReal at hpx
  linarith
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate
open aOe ah8 abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qa M] [T2Space M]
  [Qj (Qc ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T2Space M] in
theorem nQV
    {q : ℝ → M} {V W : (t : ℝ) → Qf (𝓡 n) (q t)}
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (af5 q (q t) V) t)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (af5 q (q t) W) t)
    (hDV : ∀ t ∈ Icc (0 : ℝ) 1, afs g q V 1 t = 0)
    (hDW : ∀ t ∈ Icc (0 : ℝ) 1, afs g q W 1 t = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g.inner (q t) (V t) (W t) = g.inner (q 1) (V 1) (W 1) := by
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => g.inner (q r) (V r) (W r)) 0 s := by
    have h := glU g (hq s hs) (hV s hs) (hW s hs)
    simpa [hDV s hs, hDW s hs] using h
  have hc := constant_of_derivWithin_zero
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one s ⟨hs.1, hs.2.le⟩))
  exact (hc t ht).trans (hc 1 ⟨zero_le_one, le_rfl⟩).symm
theorem sEo
    {q : ℝ → M} {I : Set ℝ} {Z : (t : ℝ) → Qf (𝓡 n) (q t)}
    {C : ℝ} (hI : IsOpen I) (ow : g.og q I)
    (hsub : Icc (0 : ℝ) 1 ⊆ I)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (af5 q (q t) Z) t)
    (hDZ : ∀ t ∈ Icc (0 : ℝ) 1, afs g q Z 1 t = 0)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g.inner (q t) (t • Z t) (t • Z t) *
        g.inner (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) -
      (g.inner (q t) (t • Z t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) ^ 2 =
      t ^ 2 * (C ^ 2 * g.cV (q 1) (Z 1) ^ 2 -
        (g.inner (q 1) (Z 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) ^ 2) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let T : (s : ℝ) → Qf (𝓡 n) (q s) :=
    fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q s 1
  have hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun s hs => (Realization.aVh ow hs).contMDiffWithinAt
  have hqt (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ q s :=
    hq.contMDiffAt (hI.mem_nhds (hsub hs))
  have hT s (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (af5 q (q s) T) s :=
    RiemannianMetric.kJj (hqt s hs) (mem_extChartAt_source _)
  have hDT s (hs : s ∈ Icc (0 : ℝ) 1) : afs g q T 1 s = 0 :=
    ow.nQW hI hq (hsub hs)
  have hZZ := nQV hqt hZ hZ hDZ hDZ ht
  have hZT := nQV hqt hZ hT hDZ hDT ht
  have hsq (s : ℝ) (v : Qf (𝓡 n) (q s)) :
      g.cV (q s) v ^ 2 = g.inner (q s) v v :=
    Real.sq_sqrt (show 0 ≤ inner ℝ v v from real_inner_self_nonneg)
  have hTT : g.inner (q t) (T t) (T t) = C ^ 2 := by
    rw [← hsq, oM t ht]
  have jg : g.inner (q t) (t • Z t) (t • Z t) * g.inner (q t) (T t) (T t) -
      (g.inner (q t) (t • Z t) (T t)) ^ 2 =
      t ^ 2 * (g.inner (q t) (Z t) (Z t) * g.inner (q t) (T t) (T t) -
        (g.inner (q t) (Z t) (T t)) ^ 2) := by
    change inner ℝ (t • Z t) (t • Z t) * inner ℝ (T t) (T t) -
      (inner ℝ (t • Z t) (T t)) ^ 2 =
      t ^ 2 * (inner ℝ (Z t) (Z t) * inner ℝ (T t) (T t) -
        (inner ℝ (Z t) (T t)) ^ 2)
    simp only [real_inner_smul_left, real_inner_smul_right]
    ring
  change g.inner (q t) (t • Z t) (t • Z t) * g.inner (q t) (T t) (T t) -
    (g.inner (q t) (t • Z t) (T t)) ^ 2 = _
  rw [jg, hZZ, hTT, hZT, ← hsq 1 (Z 1)]
  ring
theorem sEp
    (D : aO g)
    {q : ℝ → M} {I : Set ℝ} {Z : (t : ℝ) → Qf (𝓡 n) (q t)}
    {C κ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc (0 : ℝ) 1 ⊆ I)
    (hZ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (af5 q (q t) Z) t)
    (hDZ : ∀ t ∈ Icc (0 : ℝ) 1, afs g q Z 1 t = 0)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (afe : Qq (fun t => D.jW (q t) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) (Icc 0 1))
    (hsec : D.ahW)
    (jG : ∀ t ∈ Icc s 1, ∀ u v : Qf (𝓡 n) (q t),
      g.inner (q t) u u = 1 → g.inner (q t) v v = 1 →
      g.inner (q t) u v = 0 → κ ≤ D.oH (q t) u v) :
    κ * (C ^ 2 * g.cV (q 1) (Z 1) ^ 2 -
        (g.inner (q 1) (Z 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) ^ 2) *
        ((1 - s ^ 3) / 3) ≤
      ∫ t in (0 : ℝ)..1, D.jW (q t) (t • Z t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  let F := fun t => D.jW (q t) (t • Z t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
  let A := κ * (C ^ 2 * g.cV (q 1) (Z 1) ^ 2 -
    (g.inner (q 1) (Z 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) ^ 2)
  have hFs : Qq F (Icc s 1) :=
    afe.mono (Icc_subset_Icc hs.1 le_rfl)
  have hFi : IntervalIntegrable F volume 0 1 :=
    afe.intervalIntegrable_of_Icc zero_le_one
  have hbound (t : ℝ) (ht : t ∈ Icc s 1) : A * t ^ 2 ≤ F t := by
    have h := D.kJi (q t)
      (jG t ht) (t • Z t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
    rw [sEo hI ow hsub hZ hDZ oM
      ⟨hs.1.trans ht.1, ht.2⟩] at h
    convert h using 1
    dsimp [A, F]
    ring
  have hmono : (∫ t in s..1, A * t ^ 2) ≤ ∫ t in s..1, F t :=
    intervalIntegral.integral_mono_on hs.2
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable s 1)
      (hFs.intervalIntegrable_of_Icc hs.2) hbound
  have kL : (∫ t in s..1, F t) ≤ ∫ t in (0 : ℝ)..1, F t :=
    intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
      (Eventually.of_forall fun t => hsec (q t) (t • Z t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) hFi
  have am5 : (∫ t in s..1, A * t ^ 2) = A * ((1 - s ^ 3) / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [am5] at hmono
  exact hmono.trans kL
theorem sEm
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qf (𝓡 n) (q t)} {a b C κ s : ℝ}
    (ha : a < 0) (hb : 1 < b) (hs : s ∈ Icc (0 : ℝ) 1)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, ContDiffAt ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C)
    (hsec : D.ahW)
    (jG : ∀ t ∈ Icc s 1, ∀ u v : Qf (𝓡 n) (q t),
      g.inner (q t) u u = 1 → g.inner (q t) v v = 1 →
      g.inner (q t) u v = 0 → κ ≤ D.oH (q t) u v) :
    g.inner (q 1) (afs g q J 1 1) (J 1) ≤
      g.inner (q 1) (J 1) (J 1) -
        κ * (C ^ 2 * g.cV (q 1) (J 1) ^ 2 -
          (g.inner (q 1) (J 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 1 1)) ^ 2) *
          ((1 - s ^ 3) / 3) := by
  obtain ⟨Z, hZ, hDZ, hZ1, _, afe, hbound⟩ :=
    sEf
      D ha hb hI ow hsub hJ hjac hJ0 hC oM hmin
  have h01 : Icc (0 : ℝ) 1 ⊆ Icc a b :=
    Icc_subset_Icc ha.le hb.le
  have bBU := sEp D hs hI ow
    (h01.trans hsub) (fun t ht => hZ t (h01 ht)) (fun t ht => hDZ t (h01 ht))
    oM afe hsec jG
  rw [hZ1] at bBU
  exact hbound.trans (sub_le_sub_left bBU _)
end PoincareMT.Conjugate
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akh
variable {n : ℕ} {M : Type*} {N : Type} [Qa M] [Qa N]
  [Qj (Qc ℝ (Fin n)) M] [Qk (𝓡 n) ∞ M]
  [Qj (Qc ℝ (Fin n)) N] [Qk (𝓡 n) ∞ N]
def sBU (g : RiemannianMetric n M) (h : RiemannianMetric n N) :
    TopCat.PrelocalPredicate (fun _ : TopCat.of M => N) where
  pred {U} f := ∃ k : M → N,
    Ql (𝓡 n) (𝓡 n) ∞ k U ∧
    (∀ x ∈ U, ∀ v w : Qf (𝓡 n) x,
      g.inner x v w = h.inner (k x)
        (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w)) ∧
    ∀ x : U, k x = f x
  res {U V} i f hf := by
    obtain ⟨k, hk, hm, heq⟩ := hf
    exact ⟨k, hk.mono i.le, fun x hx => hm x (i.le hx),
      fun x => heq ⟨x, i.le x.property⟩⟩
def g7F (g : RiemannianMetric n M) (h : RiemannianMetric n N) :
    TopCat.LocalPredicate (fun _ : TopCat.of M => N) :=
  (sBU g h).sheafify
abbrev cep (g : RiemannianMetric n M) (h : RiemannianMetric n N) :=
  (TopCat.subsheafToTypes (g7F g h)).presheaf
def bZN [Nonempty N] (U : Opens (TopCat.of M)) (f : U → N) : M → N := by
  classical
  exact fun x => if hx : x ∈ U then f ⟨x, hx⟩ else Classical.choice ‹Nonempty N›
omit [Qa N] in
theorem cyo [Nonempty N] (U : Opens (TopCat.of M))
    (f : U → N) {x : M} (hx : x ∈ U) : bZN U f x = f ⟨x, hx⟩ := by
  simp [bZN, hx]
theorem d24 [Nonempty N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {U : Opens (TopCat.of M)} {f : U → N} (hf : (g7F g h).pred f) :
    Ql (𝓡 n) (𝓡 n) ∞ (bZN U f) U ∧
    ∀ x ∈ U, ∀ v w : Qf (𝓡 n) x,
      g.inner x v w = h.inner (bZN U f x)
        (mfderiv (𝓡 n) (𝓡 n) (bZN U f) x v)
        (mfderiv (𝓡 n) (𝓡 n) (bZN U f) x w) := by
  have hlocal (x : M) (hx : x ∈ U) :
      ∃ k : M → N, (bZN U f) =ᶠ[𝓝 x] k ∧
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ k x ∧
        ∀ v w : Qf (𝓡 n) x, g.inner x v w = h.inner (k x)
          (mfderiv (𝓡 n) (𝓡 n) k x v) (mfderiv (𝓡 n) (𝓡 n) k x w) := by
    obtain ⟨V, hxV, i, k, hk, hm, heq⟩ := hf ⟨x, hx⟩
    refine ⟨k, ?_, hk.contMDiffAt (V.isOpen.mem_nhds hxV), hm x hxV⟩
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rw [cyo U f (i.le hy)]
    exact (heq ⟨y, hy⟩).symm
  constructor
  · intro x hx
    obtain ⟨k, heq, hk, _⟩ := hlocal x hx
    exact (hk.congr_of_eventuallyEq heq).contMDiffWithinAt
  · intro x hx v w
    obtain ⟨k, heq, _, hm⟩ := hlocal x hx
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    exact hm v w
theorem kIr
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (U : Opens (TopCat.of M)) (f : M → N)
    (hf : Ql (𝓡 n) (𝓡 n) ∞ f U)
    (hm : ∀ x ∈ U, ∀ v w : Qf (𝓡 n) x,
      g.inner x v w = h.inner (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)) :
    (g7F g h).pred (fun x : U => f x) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨f, hf, hm, fun _ => rfl⟩
theorem sBI [Nonempty N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {U V : Opens (TopCat.of M)} {x : M} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (cep g h).obj (_root_.Opposite.op U)) (t : (cep g h).obj (_root_.Opposite.op V))
    (heq : bZN U s.val =ᶠ[𝓝 x] bZN V t.val) :
    (cep g h).germ U x hxU s = (cep g h).germ V x hxV t := by
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (U.isOpen.mem_nhds hxU) (inter_mem (V.isOpen.mem_nhds hxV) heq))
  let W' : Opens (TopCat.of M) := ⟨W, hWo⟩
  let iU : W' ⟶ U := homOfLE (fun y hy => (hWsub hy).1)
  let iV : W' ⟶ V := homOfLE (fun y hy => (hWsub hy).2.1)
  have hres : (cep g h).map iU.op s = (cep g h).map iV.op t := by
    apply Subtype.ext
    funext y
    have hy := (hWsub y.property).2.2
    change bZN U s.val y = bZN V t.val y at hy
    rw [cyo U s.val (iU.le y.property),
      cyo V t.val (iV.le y.property)] at hy
    exact hy
  rw [← (cep g h).germ_res_apply iU x hxW s,
    ← (cep g h).germ_res_apply iV x hxW t, hres]
theorem sBV [Nonempty N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {U V : Opens (TopCat.of M)} {x : M} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (cep g h).obj (_root_.Opposite.op U)) (t : (cep g h).obj (_root_.Opposite.op V))
    (heq : (cep g h).germ U x hxU s = (cep g h).germ V x hxV t) :
    bZN U s.val =ᶠ[𝓝 x] bZN V t.val := by
  obtain ⟨W, hxW, iU, iV, hres⟩ := (cep g h).germ_eq x hxU hxV s t heq
  filter_upwards [W.isOpen.mem_nhds hxW] with y hy
  rw [cyo U s.val (iU.le hy), cyo V t.val (iV.le hy)]
  exact congrArg (fun a : (cep g h).obj (_root_.Opposite.op W) => a.val ⟨y, hy⟩) hres
theorem sBG [T2Space M] [CompactSpace M] [T2Space N] [Nonempty N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (U : Opens (TopCat.of M)) (hUc : IsPreconnected (U : Set M))
    (x : M) (hx : x ∈ U) : Function.Injective ((cep g h).germ U x hx) := by
  intro s t hst
  have heq := sBV g h hx hx s t hst
  obtain ⟨hs, hsm⟩ := d24 g h s.property
  obtain ⟨ht, htm⟩ := d24 g h t.property
  have ahv := jfI g h U.isOpen hUc hs ht hsm htm hx
    heq.self_of_nhds heq.mfderiv_eq
  apply Subtype.ext
  funext y
  have h := ahv y.property
  simpa only [cyo U s.val y.property,
    cyo U t.val y.property] using h
end PoincareMT.akh
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private instance : ConnectedSpace (ajl 3) := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere _ _ (by norm_num)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
variable {M : Type*} [Qa M] [T2Space M]
  [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
theorem sBy
    (g : RiemannianMetric 3 M) (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x u) (mfderiv (𝓡 3) (𝓡 3) q x v) =
        (ady 3).inner x u v)
    {x y : ajl 3} (hxy : q x = q y) :
    ∃ L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4),
      av0 L x = y ∧ ∀ z, q (av0 L z) = q z := by
  let Lx := hq.mfderivToContinuousLinearEquiv (by simp) x
  let Ly := hq.mfderivToContinuousLinearEquiv (by simp) y
  let A : Qf (𝓡 3) x ≃L[ℝ] Qf (𝓡 3) y := Lx.trans Ly.symm
  have hA (u v : Qf (𝓡 3) x) :
      (ady 3).inner y (A u) (A v) =
        (ady 3).inner x u v := by
    rw [← d7 y (A u) (A v)]
    change g.inner (q y) (Ly (Ly.symm (Lx u))) (Ly (Ly.symm (Lx v))) = _
    rw [Ly.apply_symm_apply, Ly.apply_symm_apply, ← hxy]
    exact d7 x u v
  obtain ⟨L, hpos, hder⟩ := jfH x y A hA
  refine ⟨L, hpos, ?_⟩
  have hcomp : Qm (𝓡 3) (𝓡 3) ∞ (q ∘ av0 L) :=
    hq.contMDiff.comp (av0 L).contMDiff
  have kIi (z : ajl 3) (u v : Qf (𝓡 3) z) :
      (ady 3).inner z u v = g.inner ((q ∘ av0 L) z)
        (mfderiv (𝓡 3) (𝓡 3) (q ∘ av0 L) z u)
        (mfderiv (𝓡 3) (𝓡 3) (q ∘ av0 L) z v) := by
    rw [mfderiv_comp z (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    exact (fDf L z u v).symm.trans (d7 _ _ _).symm
  have kIj : mfderiv (𝓡 3) (𝓡 3) (q ∘ av0 L) x =
      mfderiv (𝓡 3) (𝓡 3) q x := by
    rw [mfderiv_comp x (hq.mdifferentiable (by simp) _)
      ((av0 L).contMDiffAt.mdifferentiableAt (by simp))]
    ext v
    change mfderiv (𝓡 3) (𝓡 3) q (av0 L x)
      (mfderiv (𝓡 3) (𝓡 3) (av0 L) x v) = _
    rw [hder]
    erw [hpos]
    change Ly (Ly.symm (Lx v)) = Lx v
    exact Ly.apply_symm_apply (Lx v)
  have heq := PoincareMT.akh.jfI
    (ady 3) g isOpen_univ isPreconnected_univ
    hcomp.contMDiffOn hq.contMDiff.contMDiffOn
    (fun z _ u v => kIi z u v)
    (fun z _ u v => (d7 z u v).symm) (mem_univ x)
    (by simpa only [Function.comp_apply, hpos] using hxy.symm) kIj
  exact fun z => heq (mem_univ z)
private theorem nPL (x : ajl 3) :
    av0 (1 : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4)) x = x :=
  Subtype.ext rfl
private theorem nPM
    (L K : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4))
    (x : ajl 3) :
    av0 (L * K) x = av0 L (av0 K x) := Subtype.ext rfl
private theorem sBz
    (L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4))
    (x : ajl 3) : av0 L (av0 L⁻¹ x) = x :=
  Subtype.ext (L.apply_symm_apply x)
private theorem sBA :
    Function.Injective (fun L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ]
      Qc ℝ (Fin 4) => (av0 L : ajl 3 → ajl 3)) := by
  intro L K h
  apply LinearIsometryEquiv.ext
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let x : ajl 3 := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hn]⟩
  have hx : L (x : Qc ℝ (Fin 4)) = K x :=
    congrArg Subtype.val (congrFun h x)
  have jg : ‖v‖ • (x : Qc ℝ (Fin 4)) = v := by
    change ‖v‖ • (‖v‖⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  calc
    L v = L (‖v‖ • (x : Qc ℝ (Fin 4))) := congrArg L jg.symm
    _ = ‖v‖ • L (x : Qc ℝ (Fin 4)) := L.map_smul _ _
    _ = ‖v‖ • K (x : Qc ℝ (Fin 4)) := congrArg (‖v‖ • ·) hx
    _ = K (‖v‖ • (x : Qc ℝ (Fin 4))) := (K.map_smul _ _).symm
    _ = K v := congrArg K jg
def b80 (q : ajl 3 → M) :
    Subgroup (Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4)) where
  carrier := {L | ∀ x, q (av0 L x) = q x}
  one_mem' := fun x => congrArg q (nPL x)
  mul_mem' := by
    intro L K hL hK x
    rw [nPM, hL, hK]
  inv_mem' := by
    intro L hL x
    have h := hL (av0 L⁻¹ x)
    rw [sBz] at h
    exact h.symm
instance aeWW (q : ajl 3 → M) :
    MulAction (b80 q) (ajl 3) where
  smul L x := av0 L.val x
  one_smul := nPL
  mul_smul L K x := nPM L.val K.val x
omit [Qa M] [T2Space M]
    [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M] in
@[simp] theorem aeWX (q : ajl 3 → M)
    (L : b80 q) (x : ajl 3) :
    L • x = av0 L.val x := rfl
omit [Qa M] [T2Space M]
    [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M] in
theorem g7C (q : ajl 3 → M)
    (L : b80 q) (x : ajl 3) : q (L • x) = q x :=
  L.property x
omit [Qk (𝓡 3) ∞ M] in
theorem nPN (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q) (x : ajl 3) :
    Function.Injective (fun L : b80 q => L • x) := by
  intro L K hLK
  apply Subtype.ext
  apply sBA
  have hcov : IsCoveringMap q := isLocalHomeomorph_iff_isCoveringMap.mp hq.isLocalHomeomorph
  exact hcov.eq_of_comp_eq (av0 L.val).continuous (av0 K.val).continuous
    (funext fun z => (L.property z).trans (K.property z).symm) x hLK
omit [Qk (𝓡 3) ∞ M] in
theorem g7D (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q)
    (L : b80 q) (x : ajl 3) (hL : L • x = x) : L = 1 :=
  nPN q hq x (hL.trans (one_smul _ x).symm)
omit [Qk (𝓡 3) ∞ M] in
theorem jfJ (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q) : Finite (b80 q) := by
  let x : ajl 3 := ⟨EuclideanSpace.single 0 1, by simp [ajl]⟩
  have hcov : IsCoveringMap q := isLocalHomeomorph_iff_isCoveringMap.mp hq.isLocalHomeomorph
  let : DiscreteTopology (q ⁻¹' {q x}) := (hcov (q x)).discreteTopology_fiber
  have hcompact : Qh (q ⁻¹' {q x}) :=
    (isClosed_singleton.preimage hq.contMDiff.continuous).isCompact
  let : CompactSpace (q ⁻¹' {q x}) := isCompact_iff_compactSpace.mp hcompact
  let : Finite (q ⁻¹' {q x}) := finite_of_compact_of_discrete
  let ev : b80 q → q ⁻¹' {q x} :=
    fun L => ⟨L • x, g7C q L x⟩
  apply Finite.of_injective ev
  intro L K h
  exact nPN q hq x (congrArg Subtype.val h)
theorem jfK
    (g : RiemannianMetric 3 M) (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q)
    (d7 : ∀ x u v, g.inner (q x)
      (mfderiv (𝓡 3) (𝓡 3) q x u) (mfderiv (𝓡 3) (𝓡 3) q x v) =
        (ady 3).inner x u v)
    (x y : ajl 3) : q x = q y ↔ ∃ L : b80 q, L • x = y := by
  constructor
  · intro hxy
    obtain ⟨L, kIk, hL⟩ := sBy g q hq d7 hxy
    exact ⟨⟨L, hL⟩, kIk⟩
  · rintro ⟨L, rfl⟩
    exact (g7C q L x).symm
def dxj
    (L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4)) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearEquiv.toLinearMap
@[simp] theorem kIl :
    dxj (1 : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ]
      Qc ℝ (Fin 4)) = 1 :=
  LinearMap.toMatrix_id _
@[simp] theorem nPO
    (L K : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4)) :
    dxj (L * K) = dxj L * dxj K :=
  LinearMap.toMatrix_comp _ _ _ _ _
theorem kIm
    (L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4)) :
    (dxj L).transpose * dxj L = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).mp
    (L.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin 4) ℝ)
      (EuclideanSpace.basisFun (Fin 4) ℝ))
theorem nPP
    (L : Qc ℝ (Fin 4) ≃ₗᵢ[ℝ] Qc ℝ (Fin 4))
    (v : Qc ℝ (Fin 4)) :
    (dxj L).mulVec (WithLp.ofLp v) = WithLp.ofLp (L v) := by
  have h := LinearMap.toMatrix_mulVec_repr (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearEquiv.toLinearMap v
  have azW (w : Qc ℝ (Fin 4)) :
      ⇑((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.repr w) = WithLp.ofLp w := by
    funext i
    rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rw [azW v, azW (L.toLinearEquiv.toLinearMap v)] at h
  exact h
omit [Qk (𝓡 3) ∞ M] in
theorem kIn (q : ajl 3 → M)
    (hq : Qr (𝓡 3) (𝓡 3) ∞ q) (L : b80 q) :
    (dxj L.val).det = 1 := by
  by_cases hL : L = 1
  · subst L
    change (dxj (1 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ]
      Qc ℝ (Fin 4))).det = 1
    rw [kIl, Matrix.det_one]
  apply sBB
  · exact mul_eq_one_comm.mp (kIm L.val)
  · change Even 4
    exact ⟨2, rfl⟩
  · intro v hv nT
    let x : ajl 3 := ⟨v, by simpa only [Metric.mem_sphere, dist_zero_right] using hv⟩
    apply hL
    apply g7D q hq L x
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact (nPP L.val v).symm.trans nT
omit [Qa M] [T2Space M]
    [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M] in
theorem kIo (q : ajl 3 → M)
    (L : b80 q) (x : ajl 3) :
    WithLp.ofLp ((L • x : ajl 3) : Qc ℝ (Fin 4)) =
      (dxj L.val).mulVec (WithLp.ofLp (x : Qc ℝ (Fin 4))) :=
  (nPP L.val x).symm
omit [Qa M] [T2Space M]
    [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M] in
theorem nPQ (q : ajl 3 → M)
    (L : b80 q) (x y : ajl 3) :
    dist (L • x) (L • y) = dist x y :=
  L.val.isometry.dist_eq x y
omit [Qa M] [T2Space M]
    [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M] in
theorem jfL (q : ajl 3 → M)
    (L : b80 q) :
    Qm (𝓡 3) (𝓡 3) ∞ (fun x : ajl 3 => L • x) :=
  (av0 L.val).contMDiff
end Poincare.Geometry.Riemannian.akh
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {S : Type*} [Qa S]
  [Qj (Qc ℝ (Fin 2)) S] [Qk (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
theorem tgD
    (D : aO g) {γ : ℝ → S} {t : ℝ}
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 2) γ t)
    {T W : (x : S) → Qf (𝓡 2) x}
    (hT : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% T) (γ t))
    (hW : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ t))
    (heq : ∀ᶠ s in 𝓝 t, T (γ s) = W (γ s)) :
    D.connection T (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) =
      D.connection W (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) := by
  obtain ⟨U, e₁, e₂, hU, ht, he₁, he₂, hu₁, hu₂, ho⟩ :=
    g.s64 (γ t)
  let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1
  have hchain (f : S → ℝ) (hf : Qn (𝓡 2) 𝓘(ℝ, ℝ) f (γ t)) :
      mvfderiv (𝓡 2) f (γ t) v = deriv (f ∘ γ) t := by
    have h := congrArg (fun L => L 1) (mvfderiv_comp t hf hγ)
    simp only [ContinuousLinearMap.comp_apply] at h
    have hd : mvfderiv 𝓘(ℝ, ℝ) (f ∘ γ) t 1 = deriv (f ∘ γ) t := by
      simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
      rfl
    rw [hd] at h
    exact h.symm
  have jU (e : (x : S) → Qf (𝓡 2) x)
      (he : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% e) (γ t)) :
      g.inner (γ t) (D.connection T (γ t) v) (e (γ t)) =
        g.inner (γ t) (D.connection W (γ t) v) (e (γ t)) := by
    have hTe := D.mvfderiv_inner (FiberBundle.extend (Qc ℝ (Fin 2)) v) hT he
    have hWe := D.mvfderiv_inner (FiberBundle.extend (Qc ℝ (Fin 2)) v) hW he
    simp only [aiR, FiberBundle.extend_apply_self] at hTe hWe
    have hinner (A : (x : S) → Qf (𝓡 2) x)
        (hA : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% A) (γ t)) :
        Qn (𝓡 2) 𝓘(ℝ, ℝ) (fun y => g.inner y (A y) (e y)) (γ t) := by
      have hA' := ((g.contMDiff (γ t)).mdifferentiableAt (by simp)).clm_bundle_apply hA
      simpa using (mdifferentiableAt_totalSpace (𝓡 2) _).mp
        (hA'.clm_bundle_apply he) |>.2
    rw [hchain _ (hinner T hT)] at hTe
    rw [hchain _ (hinner W hW)] at hWe
    have hcoeff : (fun s => g.inner (γ s) (T (γ s)) (e (γ s))) =ᶠ[𝓝 t]
        (fun s => g.inner (γ s) (W (γ s)) (e (γ s))) :=
      heq.mono fun s hs => by dsimp only; rw [hs]
    have hd := hcoeff.deriv_eq
    dsimp only [Function.comp_def] at hTe hWe
    rw [heq.self_of_nhds] at hTe
    linarith
  rw [g.enU (γ t) (hu₁ _ ht) (hu₂ _ ht) (ho _ ht)
    (D.connection T (γ t) v),
    g.enU (γ t) (hu₁ _ ht) (hu₂ _ ht) (ho _ ht)
    (D.connection W (γ t) v)]
  rw [jU e₁ ((he₁.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)),
    jU e₂ ((he₂.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp))]
theorem jk1
    (D : aO g) {γ : ℝ → S} {t : ℝ}
    (hγ : Qn 𝓘(ℝ, ℝ) (𝓡 2) γ t)
    (e₁ e₂ : (x : S) → Qf (𝓡 2) x)
    {T W V Z : (x : S) → Qf (𝓡 2) x}
    (hT : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% T) (γ t))
    (hW : Qn (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ t))
    (heq : ∀ᶠ s in 𝓝 t, T (γ s) = W (γ s))
    (hV : V (γ t) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
    (hZ : Z (γ t) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) :
    D.aLc e₁ e₂ T V (γ t) =
      D.aLc e₁ e₂ W Z (γ t) := by
  simp only [aLc, hV, hZ,
    D.tgD hγ hT hW heq, heq.self_of_nhds]
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qa S]
  [Qj (Qc ℝ (Fin 2)) S] [Qk (𝓡 2) ∞ S]
noncomputable def bV2 (g : RiemannianMetric 2 S) (x : S)
    (e₁ e₂ f₁ f₂ : Qf (𝓡 2) x) : ℝ :=
  g.inner x f₁ e₁ * g.inner x f₂ e₂ - g.inner x f₁ e₂ * g.inner x f₂ e₁
theorem n3H (g : RiemannianMetric 2 S) (x : S)
    (e₁ e₂ : Qf (𝓡 2) x) {f₁ f₂ : Qf (𝓡 2) x}
    (hf₁ : g.inner x f₁ f₁ = 1) (hf₂ : g.inner x f₂ f₂ = 1)
    (hf : g.inner x f₁ f₂ = 0) (v w : Qf (𝓡 2) x) :
    g.bV2 x e₁ e₂ v w =
      g.bV2 x f₁ f₂ v w * g.bV2 x e₁ e₂ f₁ f₂ := by
  conv_lhs =>
    rw [g.enU x hf₁ hf₂ hf v,
      g.enU x hf₁ hf₂ hf w]
  simp only [bV2, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring
theorem n3I (g : RiemannianMetric 2 S) (x : S)
    {e₁ e₂ f₁ f₂ : Qf (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (he : g.inner x e₁ e₂ = 0)
    (hf₁ : g.inner x f₁ f₁ = 1) (hf₂ : g.inner x f₂ f₂ = 1)
    (hf : g.inner x f₁ f₂ = 0) :
    g.bV2 x e₁ e₂ f₁ f₂ ^ 2 = 1 := by
  have h := aO.kQk g x he₁ he₂ he f₁ f₂
  simpa [bV2, hf₁, hf₂, hf] using h.symm
theorem tgk (g : RiemannianMetric 2 S) {U : Set S}
    {e₁ e₂ f₁ f₂ : (x : S) → Qf (𝓡 2) x}
    (he₁ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (hf₁ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% f₁) U)
    (hf₂ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% f₂) U) :
    Qq (fun x => g.bV2 x (e₁ x) (e₂ x) (f₁ x) (f₂ x)) U := by
  let : Bundle.RiemannianBundle (Qf (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ (Qc ℝ (Fin 2))
      (Qf (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  intro x hx
  exact ((((hf₁ x hx).inner_bundle (he₁ x hx)).mul
    ((hf₂ x hx).inner_bundle (he₂ x hx))).sub
    (((hf₁ x hx).inner_bundle (he₂ x hx)).mul
      ((hf₂ x hx).inner_bundle (he₁ x hx)))).continuousWithinAt
theorem n3J
    (g : RiemannianMetric 2 S) {U : Set S}
    {e₁ e₂ f₁ f₂ : (x : S) → Qf (𝓡 2) x}
    (he₁ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (hf₁ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% f₁) U)
    (hf₂ : Ql (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% f₂) U)
    (tgl : ∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1)
    (tgm : ∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1)
    (heo : ∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0)
    (tgn : ∀ x ∈ U, g.inner x (f₁ x) (f₁ x) = 1)
    (tgo : ∀ x ∈ U, g.inner x (f₂ x) (f₂ x) = 1)
    (hfo : ∀ x ∈ U, g.inner x (f₁ x) (f₂ x) = 0)
    {A : Type*} [Qa A] {K : Set A} (hK : IsPreconnected K)
    {γ : A → S} (hγ : Qq γ K) (hγU : MapsTo γ K U) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ t ∈ K, g.bV2 (γ t)
        (e₁ (γ t)) (e₂ (γ t)) (f₁ (γ t)) (f₂ (γ t)) = δ := by
  have hc := (g.tgk he₁ he₂ hf₁ hf₂).comp hγ hγU
  have hs : EqOn
      ((fun t => g.bV2 (γ t)
        (e₁ (γ t)) (e₂ (γ t)) (f₁ (γ t)) (f₂ (γ t))) ^ 2) 1 K := by
    intro t ht
    exact g.n3I (γ t) (tgl _ (hγU ht)) (tgm _ (hγU ht))
      (heo _ (hγU ht)) (tgn _ (hγU ht)) (tgo _ (hγU ht)) (hfo _ (hγU ht))
  rcases hK.eq_one_or_eq_neg_one_of_sq_eq hc hs with h | h
  · exact ⟨1, Or.inl rfl, h⟩
  · exact ⟨-1, Or.inr rfl, h⟩
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qa S]
theorem tgp
    (e f : Qb S (ℝ × ℝ))
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (he : (0, a) ∈ e.target) (hf : (0, b) ∈ f.target)
    (hpoint : e.symm (0, a) = f.symm (0, b))
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), (e (f.symm (u, b))).1 ≤ 0 := by
  have hx : f.symm (0, b) ∈ e.source := hpoint ▸ e.map_target he
  have hpair : ContinuousAt (fun u : ℝ => (u, b)) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have aak : ContinuousAt (fun u : ℝ => f.symm (u, b)) 0 :=
    (f.symm.continuousAt hf).comp (f := fun u : ℝ => (u, b)) hpair
  have aNA : ContinuousAt (fun u : ℝ => e (f.symm (u, b))) 0 :=
    (e.continuousAt hx).comp (f := fun u : ℝ => f.symm (u, b)) aak
  have hzero : e (f.symm (0, b)) = (0, a) := by rw [← hpoint, e.right_inv he]
  have hsource : ∀ᶠ u in 𝓝 (0 : ℝ), f.symm (u, b) ∈ e.source :=
    aak.preimage_mem_nhds (e.open_source.mem_nhds hx)
  have hy : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (e (f.symm (u, b))).2 :=
    (aNA.snd.eventually (Ioi_mem_nhds (by simpa only [hzero] using ha.1)))
  have hsum : ∀ᶠ u in 𝓝 (0 : ℝ),
      (e (f.symm (u, b))).1 + (e (f.symm (u, b))).2 < 1 :=
    ((aNA.fst.add aNA.snd).eventually
      (Iio_mem_nhds (by simpa only [Pi.add_apply, hzero, zero_add] using ha.2)))
  have hu : ∀ᶠ u in 𝓝 (0 : ℝ), u + b < 1 :=
    (continuousAt_id.add continuousAt_const).eventually
      (Iio_mem_nhds (by simpa using hb.2))
  filter_upwards [hsource.filter_mono nhdsWithin_le_nhds,
    hy.filter_mono nhdsWithin_le_nhds, hsum.filter_mono nhdsWithin_le_nhds,
    hu.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hs hy hsum hu hpos
  by_contra h
  have fO : 0 < (e (f.symm (u, b))).1 := lt_of_not_ge h
  exact disjoint_left.mp hdisjoint
    ⟨e (f.symm (u, b)), ⟨fO, hy, hsum⟩, e.left_inv hs⟩
    ⟨(u, b), ⟨hpos, hb.1, hu⟩, rfl⟩
theorem tgq
    (e f : Qb S (ℝ × ℝ))
    {a b d : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (he : (0, a) ∈ e.target) (hf : (0, b) ∈ f.target)
    (hpoint : e.symm (0, a) = f.symm (0, b))
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}))
    (hd : HasDerivAt (fun u : ℝ => (e (f.symm (u, b))).1) d 0) : d ≤ 0 := by
  have hzero : (e (f.symm (0, b))).1 = 0 := by rw [← hpoint, e.right_inv he]
  apply le_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [tgp e f ha hb he hf hpoint hdisjoint,
    self_mem_nhdsWithin] with u hu hpos
  simp only [zero_add, hzero, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hpos)) hu
theorem tgr
    (e f : Qb S (ℝ × ℝ))
    (he : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ e.target)
    (himage : (fun s : ℝ => f.symm (0, s)) '' Icc (0 : ℝ) 1 ⊆
      (fun s : ℝ => e.symm (0, s)) '' Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 b, (e (f.symm (0, s))).1 = 0 := by
  filter_upwards [isOpen_Ioo.mem_nhds hb] with s hs
  obtain ⟨t, ht, hts⟩ := himage (mem_image_of_mem _ (Ioo_subset_Icc_self hs))
  rw [← hts, e.right_inv (he t ht)]
variable [Qj (Qc ℝ (Fin 2)) S]
theorem tgs
    (e f : Qb S (ℝ × ℝ))
    (heD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ))
    (hfD : f.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ))
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (he : (0, a) ∈ e.target) (hf : (0, b) ∈ f.target)
    (hpoint : e.symm (0, a) = f.symm (0, b))
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}))
    (fq : ∀ᶠ s in 𝓝 b, (e (f.symm (0, s))).1 = 0) :
    (fderiv ℝ (fun p : ℝ × ℝ => e (f.symm p)) (0, b) (1, 0)).1 < 0 := by
  let C := f.symm.trans e
  have hCD : C.MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) := hfD.symm.trans heD
  have hx : f.symm (0, b) ∈ e.source := hpoint ▸ e.map_target he
  have hsrc : (0, b) ∈ C.source := ⟨hf, hx⟩
  let L := fderiv ℝ C (0, b)
  have hL : HasFDerivAt C L (0, b) := (hCD.mdifferentiableAt hsrc).differentiableAt.hasFDerivAt
  have hsurj : Function.Surjective L := by
    have h := hCD.mfderiv_surjective hsrc
    dsimp only [TangentSpace] at h
    simpa only [mfderiv_eq_fderiv] using h
  have hnormal : HasDerivAt (fun u : ℝ => (e (f.symm (u, b))).1) (L (1, 0)).1 0 := by
    have h := hL.comp_hasDerivAt 0 ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 b))
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  have aks : HasDerivAt (fun s : ℝ => (e (f.symm (0, s))).1) (L (0, 1)).1 b := by
    have h := hL.comp_hasDerivAt b ((hasDerivAt_const b (0 : ℝ)).prodMk (hasDerivAt_id b))
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b h
  have fGt : (L (0, 1)).1 = 0 :=
    aks.unique ((hasDerivAt_const b (0 : ℝ)).congr_of_eventuallyEq fq)
  have atw := tgq e f ha hb he hf hpoint hdisjoint hnormal
  have hne : (L (1, 0)).1 ≠ 0 := by
    intro hzero
    obtain ⟨p, hp⟩ := hsurj (1, 0)
    have tgu : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    have heq := congrArg Prod.fst hp
    rw [tgu, map_add, map_smul, map_smul] at heq
    change p.1 * (L (1, 0)).1 + p.2 * (L (0, 1)).1 = 1 at heq
    rw [hzero, fGt, mul_zero, mul_zero, add_zero] at heq
    exact zero_ne_one heq
  exact lt_of_le_of_ne atw hne
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField MeasureTheory
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qa S]
  [Qj (Qc ℝ (Fin 2)) S] [Qk (𝓡 2) ∞ S]
  [Qs S] [BorelSpace S] [T3Space S]
  {g : RiemannianMetric 2 S}
theorem taH
    (D : aO g) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (a6p : ∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0)
    (adp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆ e.target)
    (mo : ∀ x ∈ e.source,
      let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
      let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) x
      0 < g.inner x X (e₁ x) * g.inner x Y (e₂ x) -
        g.inner x X (e₂ x) * g.inner x Y (e₁ x))
    (aRQ : ∀ x ∈ e.source,
      let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
      e₁ x = (Real.sqrt (g.inner x X X))⁻¹ • X) :
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
    let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
    let W := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
    let A := e.symm (0, 0)
    let B := e.symm (1, 0)
    let C := e.symm (0, 1)
    (∫ x in e.symm '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
      D.aF x ∂g.e6) +
      2 * ((∫ t in (0 : ℝ)..1, D.aLc e₁ e₂ e₁ X (e.symm (t, 0))) +
        (∫ t in (0 : ℝ)..1, D.aLc e₁ e₂ W V (e.symm (1 - t, t))) -
        (∫ t in (0 : ℝ)..1, D.aLc e₁ e₂ T Y (e.symm (0, t)))) +
      2 * (Real.arccos (g.inner B (e₁ B) (W B)) +
        Real.arccos (g.inner C (W C) (-T C)) +
        Real.arccos (g.inner A (-T A) (e₁ A))) = 4 * Real.pi := by
  dsimp only
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
  let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
  let W := fun x => (Real.sqrt (g.inner x (V x) (V x)))⁻¹ • V x
  let α := fun x => Real.arccos (g.inner x (T x) (e₁ x))
  let β := fun x => Real.arccos (g.inner x (W x) (e₁ x))
  let A := e.symm (0, 0)
  let B := e.symm (1, 0)
  let C := e.symm (0, 1)
  have kQ0 (x : S) : V x = Y x - X x := by
    dsimp only [V, Y, X, mpullback]
    rw [← map_sub]
    congr 1
    change ((-1, 1) : ℝ × ℝ) = (0, 1) - (1, 0)
    ext <;> norm_num
  have jU (x : S) (hx : x ∈ e.source) :=
    g.s61 x (X := X x) (Y := Y x)
      (a6p x hx) (horth x hx) (aRQ x hx) (mo x hx)
  have hYp (x : S) (hx : x ∈ e.source) : 0 < g.inner x (Y x) (e₂ x) :=
    (jU x hx).2.2.2
  have hVp (x : S) (hx : x ∈ e.source) : 0 < g.inner x (V x) (e₂ x) := by
    rw [kQ0]
    simpa only [map_sub, sub_apply, (jU x hx).2.2.1, sub_zero] using hYp x hx
  have hA : A ∈ e.source := e.map_target (adp (by norm_num))
  have hB : B ∈ e.source := e.map_target (adp (by norm_num))
  have hC : C ∈ e.source := e.map_target (adp (by norm_num))
  have aCa (x : S) (hx : x ∈ e.source) :
      Real.arccos (g.inner x (e₁ x) (W x)) = β x ∧
      Real.arccos (g.inner x (W x) (-T x)) = Real.pi + α x - β x ∧
      Real.arccos (g.inner x (-T x) (e₁ x)) = Real.pi - α x := by
    have hc := g.taI x (a6p x hx) (a8I x hx) (horth x hx)
      (jU x hx).1 (hYp x hx)
    have hVeq : Y x - Real.sqrt (g.inner x (X x) (X x)) • e₁ x = V x := by
      rw [← (jU x hx).2.1, kQ0]
    simp only [hVeq] at hc
    exact hc.2.2.2.2.2
  have jlK := D.n4B e he hei he₁ he₂ a6p a8I horth
    (0, 0) (0, 1) (by norm_num) (s := 0) (t := 1) (fun r hr => ?_) hYp
  · have jlL := D.n4B e he hei he₁ he₂ a6p a8I horth
      (1, 0) (-1, 1) (by norm_num) (s := 0) (t := 1) (fun r hr => ?_) hVp
    · have d4s := D.taJ e he hei he₁ he₂ a6p
        a8I horth mo adp
      let P := D.bdu e₁ e₂ X ∘ e.symm
      let Q := D.bdu e₁ e₂ Y ∘ e.symm
      have hγY (r : ℝ) : ((0, 0) : ℝ × ℝ) + r • (0, 1) = (0, r) := by
        ext <;> simp
      have hγV (r : ℝ) : ((1, 0) : ℝ × ℝ) + r • (-1, 1) = (1 - r, r) := by
        ext <;> simp [sub_eq_add_neg]
      change (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ T Y
          (e.symm ((0, 0) + r • (0, 1)))) =
        (∫ r in (0 : ℝ)..1, Q ((0, 0) + r • (0, 1))) +
          α (e.symm ((0, 0) + 1 • (0, 1))) - α (e.symm ((0, 0) + 0 • (0, 1))) at jlK
      change (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ W V
          (e.symm ((1, 0) + r • (-1, 1)))) =
        (∫ r in (0 : ℝ)..1, D.bdu e₁ e₂ V
          (e.symm ((1, 0) + r • (-1, 1)))) +
          β (e.symm ((1, 0) + 1 • (-1, 1))) - β (e.symm ((1, 0) + 0 • (-1, 1))) at jlL
      simp only [hγY, hγV, sub_self, sub_zero] at jlK jlL
      change (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ T Y (e.symm (0, r))) =
        (∫ r in (0 : ℝ)..1, Q (0, r)) + α C - α A at jlK
      change (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ W V (e.symm (1 - r, r))) =
        (∫ r in (0 : ℝ)..1, D.bdu e₁ e₂ V (e.symm (1 - r, r))) +
          β C - β B at jlL
      have acR : (∫ r in (0 : ℝ)..1,
          D.aLc e₁ e₂ e₁ X (e.symm (r, 0))) =
          ∫ r in (0 : ℝ)..1, P (r, 0) := by
        apply intervalIntegral.integral_congr
        intro r hr
        have hx : e.symm (r, 0) ∈ e.source := by
          apply e.map_target
          apply adp
          rw [uIcc_of_le zero_le_one] at hr
          exact ⟨hr.1, le_rfl, by simpa using hr.2⟩
        simp only [aLc, horth _ hx, a6p _ hx, neg_zero,
          zero_smul, one_smul, zero_add]
        rfl
      have hωV (x : S) : D.bdu e₁ e₂ V x =
          D.bdu e₁ e₂ Y x - D.bdu e₁ e₂ X x := by
        simp only [bdu, aiR, kQ0,
          map_sub, sub_apply]
      have hdiag : (∫ r in (0 : ℝ)..1,
          D.bdu e₁ e₂ V (e.symm (1 - r, r))) =
          -(∫ r in (0 : ℝ)..1, P (r, 1 - r) - Q (r, 1 - r)) := by
        let f := fun r : ℝ => P (r, 1 - r) - Q (r, 1 - r)
        have n4C := intervalIntegral.integral_comp_sub_left f (a := 0) (b := 1) 1
        simp only [sub_self, sub_zero] at n4C
        calc
          _ = ∫ r in (0 : ℝ)..1, -f (1 - r) := by
            apply intervalIntegral.integral_congr
            intro r _
            dsimp only [f, P, Q, Function.comp_apply]
            rw [hωV, show 1 - (1 - r) = r by ring]
            ring
          _ = -(∫ r in (0 : ℝ)..1, f (1 - r)) := intervalIntegral.integral_neg
          _ = _ := congrArg Neg.neg n4C
      change (∫ x in e.symm '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
        D.aF x ∂g.e6) +
        2 * ((∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ e₁ X (e.symm (r, 0))) +
          (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ W V (e.symm (1 - r, r))) -
          (∫ r in (0 : ℝ)..1, D.aLc e₁ e₂ T Y (e.symm (0, r)))) +
        2 * (Real.arccos (g.inner B (e₁ B) (W B)) +
          Real.arccos (g.inner C (W C) (-T C)) +
          Real.arccos (g.inner A (-T A) (e₁ A))) = 4 * Real.pi
      rw [acR, jlL, jlK, hdiag, (aCa B hB).1,
        (aCa C hC).2.1, (aCa A hA).2.2]
      change (∫ x in e.symm '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
        D.aF x ∂g.e6) =
        -2 * ((∫ r in (0 : ℝ)..1, P (r, 0)) -
          (∫ r in (0 : ℝ)..1, P (r, 1 - r) - Q (r, 1 - r)) -
          (∫ r in (0 : ℝ)..1, Q (0, r))) at d4s
      linarith
    · apply adp
      rw [uIcc_of_le zero_le_one] at hr
      change 0 ≤ 1 + r * -1 ∧ 0 ≤ 0 + r * 1 ∧ (1 + r * -1) + (0 + r * 1) ≤ 1
      constructor
      · linarith [hr.2]
      constructor <;> linarith [hr.1]
  · apply adp
    rw [uIcc_of_le zero_le_one] at hr
    change 0 ≤ 0 + r * 0 ∧ 0 ≤ 0 + r * 1 ∧ (0 + r * 0) + (0 + r * 1) ≤ 1
    constructor
    · ring_nf; exact le_rfl
    constructor <;> linarith [hr.1, hr.2]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
open PoincareMT
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem z08
    (f : e8 → e8)
    (hf : Qm CylModel CylModel ∞ f)
    (hzero : ∀ q : aZ, f (q, 0) = (q, 0))
    (hinj : ∀ q : aZ,
      Function.Injective (mfderiv CylModel CylModel f (q, 0))) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : Qi CylModel CylModel
        e8 e8 ∞,
      ∀ p : e8, |p.2| < r → F p = f p := by
  obtain ⟨R, hR, D, axY, jCo⟩ := z09 f hf hzero
  obtain ⟨r, hr, _, σ, hσ, b1y, bCU⟩ := mxY hR
  have d8P (p : e8) : (D.symm p).2 = p.2 := by
    simpa only [D.apply_symm_apply] using (axY (D.symm p)).symm
  let S : e8 → e8 := fun p => (p.1, σ p.2)
  have hS : Qm CylModel CylModel ∞ S :=
    contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)
  let G : e8 → e8 := fun p => f (D.symm (S p))
  have hG : Qm CylModel CylModel ∞ G := hf.comp (D.symm.contMDiff.comp hS)
  have j84 (p : e8) : (G p).1 = p.1 := by
    have hh := jCo (D.symm (S p))
      (by rw [d8P]; exact b1y p.2)
    rw [D.apply_symm_apply] at hh
    exact hh.symm
  have qBL (p : e8) (hp : |p.2| < r) : G p = f (D.symm p) := by
    change f (D.symm (p.1, σ p.2)) = f (D.symm p)
    rw [bCU p.2 hp]
  have bqU (q : aZ) :
      Function.Injective (mfderiv CylModel CylModel G (q, 0)) := by
    have heq : G =ᶠ[𝓝 (q, (0 : ℝ))] f ∘ D.symm := by
      have hn : {p : e8 | |p.2| < r} ∈ 𝓝 (q, (0 : ℝ)) :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with p hp using qBL p hp
    rw [heq.mfderiv_eq, mfderiv_comp (q, (0 : ℝ))
      (hf.mdifferentiableAt (by simp)) (D.symm.contMDiff.mdifferentiableAt (by simp))]
    have hp : D.symm (q, 0) = ((D.symm (q, 0)).1, 0) :=
      Prod.ext rfl (d8P (q, 0))
    have hfi : Function.Injective (mfderiv CylModel CylModel f (D.symm (q, 0))) := by
      rw [hp]
      exact hinj _
    exact hfi.comp ((D.symm.mfderivToContinuousLinearEquiv (by simp) (q, 0)).injective)
  obtain ⟨a, K, ha, _, hK⟩ := aOB.z1a
    (fun p => (G p).2) (contMDiff_snd.comp hG)
    (fun q => aOB.jEc
      G hG j84 (q, 0) (bqU q))
  refine ⟨min r a, lt_min hr ha, D.trans K, ?_⟩
  intro p hp
  have hpr : |p.2| < r := hp.trans_le (min_le_left r a)
  have hpa : |p.2| < a := hp.trans_le (min_le_right r a)
  have hKp := hK (D p).1 p.2 hpa
  have hpair : ((D p).1, p.2) = D p := Prod.ext rfl (axY p).symm
  rw [hpair] at hKp
  have hGp : G (D p) = f p := by
    rw [qBL (D p) (by rw [axY]; exact hpr), D.symm_apply_apply]
  change K (D p) = f p
  rw [hKp]
  have g6N : ((D p).1, (G (D p)).2) = G (D p) :=
    Prod.ext (j84 (D p)).symm rfl
  exact g6N.trans hGp
theorem z1b
    {δ : ℝ} (hδ : 0 < δ)
    (c : Qb e8 e8)
    (hsource : (univ : Set aZ) ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hc : Ql CylModel CylModel ∞ c c.source)
    (hci : Ql CylModel CylModel ∞ c.symm c.target)
    (hzero : ∀ q : aZ, c (q, 0) = (q, 0)) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ F : Qi CylModel CylModel e8 e8 ∞,
        ∀ p : e8, |p.2| < η → F p = c p := by
  obtain ⟨r, hr, hrδ, σ, hσ, b1y, bCU⟩ := mxY hδ
  let S : e8 → e8 := fun p => (p.1, σ p.2)
  have hS : Qm CylModel CylModel ∞ S :=
    contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd)
  have bRJ (p : e8) : S p ∈ c.source :=
    hsource ⟨mem_univ _, abs_lt.mp (b1y p.2)⟩
  let f : e8 → e8 := fun p => c (S p)
  have hf : Qm CylModel CylModel ∞ f := by
    intro p
    exact (hc.contMDiffAt (c.open_source.mem_nhds (bRJ p))).comp p hS.contMDiffAt
  have mxZ (p : e8) (hp : |p.2| < r) : f p = c p := by
    change c (p.1, σ p.2) = c p
    rw [bCU p.2 hp]
  have hfzero (q : aZ) : f (q, 0) = (q, 0) :=
    (mxZ (q, 0) (by simpa using hr)).trans (hzero q)
  have hfinj (q : aZ) :
      Function.Injective (mfderiv CylModel CylModel f (q, 0)) := by
    have hmem : (q, (0 : ℝ)) ∈ c.source :=
      hsource ⟨mem_univ _, by constructor <;> linarith⟩
    have hfc : f =ᶠ[𝓝 (q, (0 : ℝ))] c := by
      have hn : {p : e8 | |p.2| < r} ∈ 𝓝 (q, (0 : ℝ)) :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hr)
      filter_upwards [hn] with p hp using mxZ p hp
    rw [hfc.mfderiv_eq]
    have hh := mfderiv_comp (q, (0 : ℝ))
      ((hci.contMDiffAt (c.open_target.mem_nhds (c.map_source hmem))).mdifferentiableAt
        (by simp))
      ((hc.contMDiffAt (c.open_source.mem_nhds hmem)).mdifferentiableAt (by simp))
    have heq : c.symm ∘ c =ᶠ[𝓝 (q, (0 : ℝ))] id := by
      filter_upwards [c.open_source.mem_nhds hmem] with p hp using c.left_inv hp
    rw [heq.mfderiv_eq, mfderiv_id] at hh
    have hleft (v : Qf CylModel (q, (0 : ℝ))) :
        mfderiv CylModel CylModel c.symm (c (q, 0))
          (mfderiv CylModel CylModel c (q, 0) v) = v :=
      (congrArg (fun L => L v) hh).symm
    intro v w hvw
    exact (hleft v).symm.trans
      ((congrArg (mfderiv CylModel CylModel c.symm (c (q, 0))) hvw).trans (hleft w))
  obtain ⟨a, ha, F, hF⟩ := z08 f hf hfzero hfinj
  refine ⟨min a r, lt_min ha hr, (min_le_right a r).trans_lt hrδ, F, ?_⟩
  intro p hp
  exact (hF p (hp.trans_le (min_le_left a r))).trans
    (mxZ p (hp.trans_le (min_le_right a r)))
end Poincare
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [Qs M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
omit [T2Space M] in
theorem fTj {γ : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 γ)
    (o7 : MapsTo γ (Icc a b) N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) *
      |(N.dD (γ b)).2 - (N.dD (γ a)).2|) ≤
      g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let f : M → ℝ := fun x => (N.dD x).2
  let η : ℝ → ℝ := f ∘ γ
  have hf : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ f N.carrier :=
    contMDiff_snd.comp_contMDiffOn N.afX
  have hη : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 η (Icc a b) :=
    (hf.of_le (by simp)).comp hγ.contMDiffOn o7
  have hdist : EDist.edist (η a) (η b) ≤ Manifold.pathELength 𝓘(ℝ, ℝ) η a b := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ))]
    exact riemannianEDist_le_pathELength hη rfl rfl hab
  have xg : 0 ≤ N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_nonneg N.iO.le (Real.sqrt_nonneg _)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) *
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) η t 1‖ₑ ≤
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1‖ₑ := by
    have hchain : mvfderiv 𝓘(ℝ, ℝ) η t 1 =
        mvfderiv (𝓡 3) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1) := by
      change mvfderiv 𝓘(ℝ, ℝ) (f ∘ γ) t 1 = _
      rw [mvfderiv_comp t ((hf.contMDiffAt
        (N.rO.mem_nhds (o7 ht))).mdifferentiableAt (by simp))
        (hγ.mdifferentiable one_ne_zero t)]
      rfl
    have h := N.es4 (o7 ht)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)
    change N.scale * Real.sqrt (1 - N.epsilon) *
      |mvfderiv (𝓡 3) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1)| ≤ _ at h
    rw [← hchain] at h
    have he := ENNReal.ofReal_le_ofReal h
    simp only [mvfderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs,
      ENNReal.ofReal_mul xg] at he
    rw [← ofReal_norm, ← ofReal_norm, norm_tangentSpace_vectorSpace]
    exact he
  calc
    _ = ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) *
        EDist.edist (η a) (η b) := by
      rw [edist_dist, Real.dist_eq, abs_sub_comm, ← ENNReal.ofReal_mul xg]
      rfl
    _ ≤ ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) *
        Manifold.pathELength 𝓘(ℝ, ℝ) η a b := mul_le_mul_right hdist _
    _ = ∫⁻ t in Icc a b, ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon)) *
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) η t 1‖ₑ := by
      rw [pathELength_eq_lintegral_mfderiv_Icc,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ t in Icc a b, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t 1‖ₑ :=
      lintegral_mono_ae (ae_restrict_mem measurableSet_Icc |>.mono hpoint)
    _ = g.pathELength γ a b := (pathELength_eq_lintegral_mfderiv_Icc).symm
theorem jWG {x : M} (hx : x ∉ N.carrier) :
    ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * N.epsilon⁻¹) ≤
      g.edist N.center x := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hε : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  have hcenter := (N.aDr N.center).mp N.aay
  have aao (r : ℝ) (hr : r ∈ Ioo 0 N.epsilon⁻¹) :
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) ≤
        g.edist N.center x := by
    by_contra h
    have hdist : Manifold.riemannianEDist (𝓡 3) N.center x <
        ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) := lt_of_not_ge h
    obtain ⟨γ, hγ0, hγ1, hγ, uj, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hdist (show (0 : ℝ) < 1 by norm_num)
    have hleft : -N.epsilon⁻¹ < -r := neg_lt_neg hr.2
    have hstart : γ 0 ∈ N.region (-r) r := by
      rw [hγ0]
      exact ⟨hcenter.1, hcenter.2 ▸ neg_lt_zero.mpr hr.1, hcenter.2 ▸ hr.1⟩
    have hout : γ 1 ∉ N.cO '' (univ ×ˢ Icc (-r) r) := by
      rw [hγ1]
      intro hmem
      exact hx ((N.bPx hleft hr.2).mp hmem).1
    obtain ⟨t, ht, o7, fq, -⟩ := N.dCd
      (show (0 : ℝ) ≤ 1 by norm_num) hleft hr.2 hγ.continuous.continuousOn hstart hout
    have hax := N.fTj ht.1.le hγ o7
    have hvalue : |(N.dD (γ t)).2 -
        (N.dD (γ 0)).2| = r := by
      rw [hγ0, hcenter.2, sub_zero]
      rcases fq with hneg | hpos
      · rw [hneg, abs_neg, abs_of_pos hr.1]
      · rw [hpos, abs_of_pos hr.1]
    rw [hvalue] at hax
    have hmono : g.pathELength γ 0 t ≤ g.pathELength γ 0 1 :=
      Manifold.pathELength_mono le_rfl ht.2
    exact (not_lt_of_ge (hax.trans hmono)) uj
  have hclosed : IsClosed {r : ℝ |
      ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) ≤ g.edist N.center x} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id))
      continuous_const
  have hclosure := hclosed.closure_subset_iff.mpr (show Ioo 0 N.epsilon⁻¹ ⊆
      {r : ℝ | ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * r) ≤
        g.edist N.center x} from aao)
  rw [closure_Ioo hε.ne] at hclosure
  exact hclosure ⟨hε.le, le_rfl⟩
theorem dbv (hε : N.epsilon ≤ 1 / 1000)
    {x : M} (hx : x ∉ N.carrier) :
    ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤ g.edist N.center x := by
  have hs : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  apply (ENNReal.ofReal_le_ofReal ?_).trans (N.jWG hx)
  have jg := N.iO
  have hinv := inv_pos.mpr N.epsilon_pos
  nlinarith [mul_le_mul_of_nonneg_right hs (mul_nonneg jg.le hinv.le)]
end PoincareMT.d9
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin 3)) M]
  [Qk (𝓡 3) ∞ M] [Qs M] [BorelSpace M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem adun {x : M} (hx : x ∈ N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((2 * Real.pi + Real.sqrt (1 + N.epsilon) *
        |(N.dD x).2|) * N.scale) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let z := N.dD x
  have jg := N.iO
  have hepsilon := N.epsilon_pos
  have hz : z.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    (N.aa3 x hx).2
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  have jU : N.cO z = x := by
    have h := congrArg Subtype.val (N.dD_right x hx)
    rwa [N.cO_eq] at h
  have agO : N.cO (z.1, 0) ∈ N.lK := by
    rw [N.amF]
    exact ⟨(z.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  have aIm := N.dCf z.1 hzero hz
  simp only [sub_zero] at aIm
  rw [Prod.eta z, jU] at aIm
  calc
    g.edist N.center x ≤ g.edist N.center (N.cO (z.1, 0)) +
        g.edist (N.cO (z.1, 0)) x := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) +
        ENNReal.ofReal (N.scale * Real.sqrt (1 + N.epsilon) * |z.2|) :=
      add_le_add (N.bR1
        N.aay agO) aIm
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
theorem aduo {x : M} (hx : x ∈ N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((2 * Real.pi + Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹) * N.scale) := by
  apply (N.adun hx).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ N.iO.le
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hz := (N.aa3 x hx).2
  exact abs_le.mpr ⟨hz.1.le, hz.2.le⟩
theorem adup {x : M} (hx : x ∈ closure N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal
      ((2 * Real.pi + Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹) * N.scale) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qc ℝ (Fin 3))
      (Qf (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  exact closure_minimal (fun y hy => N.aduo hy)
    (isClosed_le (continuous_const.edist continuous_id) continuous_const) hx
theorem kys
    (hε : N.epsilon ≤ 1 / 1000) {x : M} (hx : x ∈ closure N.carrier) :
    g.edist N.center x ≤ ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹) := by
  apply (N.adup hx).trans
  apply ENNReal.ofReal_le_ofReal
  have rWP := inv_pos.mpr N.epsilon_pos
  have cQ := mul_le_mul_of_nonneg_right hε rWP.le
  rw [mul_inv_cancel₀ N.epsilon_pos.ne'] at cQ
  have hinv : (1000 : ℝ) ≤ N.epsilon⁻¹ := by linarith
  have hroot : Real.sqrt (1 + N.epsilon) ≤ (1.001 : ℝ) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + N.epsilon by linarith [N.epsilon_pos])
    nlinarith [Real.sqrt_nonneg (1 + N.epsilon)]
  have hbound : 2 * Real.pi + Real.sqrt (1 + N.epsilon) * N.epsilon⁻¹ ≤
      (1.01 : ℝ) * N.epsilon⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hroot rWP.le
    nlinarith [Real.pi_le_four]
  calc
    _ ≤ ((1.01 : ℝ) * N.epsilon⁻¹) * N.scale :=
      mul_le_mul_of_nonneg_right hbound N.iO.le
    _ = _ := by ring
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [Qs M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem aduF
    (N : d9 g) {T : Set M} (hT : IsPreconnected T)
    {c : ℝ} (hc : -N.epsilon⁻¹ < c)
    (kO : Disjoint T (N.region (-N.epsilon⁻¹) c))
    (aiw : N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ ⊆ T)
    {p : M} (hp : p ∈ closure T) (aKQ : p ∉ N.carrier) :
    N.region 0 N.epsilon⁻¹ ⊆ connectedComponentIn N.lKᶜ p := by
  have hi := inv_pos.mpr N.epsilon_pos
  obtain ⟨s, bkN, btx⟩ := exists_between (lt_min hc (neg_lt_zero.mpr hi))
  have hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨bkN, (btx.trans_le (min_le_right _ _)).trans hi⟩
  have hsc : s < c := btx.trans_le (min_le_left _ _)
  obtain ⟨r, hr, hrN, hbound⟩ := N.bPw (fun _ => s)
    continuous_const (fun _ => hs)
  let e := N.bv1 hr hrN (fun _ => s) continuous_const hbound
  have nT {x : M} (hx : x ∉ N.carrier) : e x = x :=
    N.bXx hr hrN (fun _ => s) continuous_const hbound
      (fun hk => hx (N.bAR hrN hk))
  have mIR : closure T ⊆ (N.region (-N.epsilon⁻¹) c)ᶜ :=
    closure_minimal kO.subset_compl_right (N.a5F _ _).isClosed_compl
  have aduG : range (fun q : aZ => N.cO (q, s)) ⊆
      N.region (-N.epsilon⁻¹) c := by
    rintro x ⟨q, rfl⟩
    have hz : (q, s) ∈ N.acG := ⟨mem_univ _, hs⟩
    refine ⟨N.acj hz, ?_⟩
    rw [N.aib hz]
    exact ⟨bkN, hsc⟩
  let U := e.symm '' closure T
  have hU : IsPreconnected U := hT.closure.image e.symm e.symm.continuous.continuousOn
  have hpU : p ∈ U := by
    refine ⟨p, hp, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, nT aKQ]
  have noB : U ⊆ N.lKᶜ := by
    rintro x ⟨y, hy, heq⟩ hxS
    have hey : e x = y := by rw [← heq, e.apply_symm_apply]
    have lpB : y ∈ range (fun q : aZ => N.cO (q, s)) := by
      rw [← N.b1S hr hrN (fun _ => s)
        continuous_const hbound]
      exact ⟨x, hxS, hey⟩
    exact mIR hy (aduG lpB)
  let t := (max r (N.epsilon⁻¹ / 2) + N.epsilon⁻¹) / 2
  have htmax : max r (N.epsilon⁻¹ / 2) < N.epsilon⁻¹ :=
    max_lt hrN (by linarith)
  have htr : r < t := by dsimp [t]; linarith [le_max_left r (N.epsilon⁻¹ / 2)]
  have eKu : N.epsilon⁻¹ / 2 < t := by
    dsimp [t]
    linarith [le_max_right r (N.epsilon⁻¹ / 2)]
  have ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    dsimp [t] at eKu ⊢
    constructor <;> linarith
  let q := (N.dD N.center).1
  let z := N.cO (q, t)
  have aVF : (q, t) ∈ N.acG := ⟨mem_univ _, ht⟩
  have e6F : z ∈ N.region (N.epsilon⁻¹ / 2) N.epsilon⁻¹ := by
    refine ⟨N.acj aVF, ?_⟩
    change (N.dD (N.cO (q, t))).2 ∈ Ioo _ _
    rw [N.aib aVF]
    exact ⟨eKu, ht.2⟩
  have hzpos : z ∈ N.region 0 N.epsilon⁻¹ :=
    ⟨e6F.1, by linarith [e6F.2.1], e6F.2.2⟩
  have e3f : e z = z := by
    apply N.bXx hr hrN (fun _ => s) continuous_const hbound
    intro hzK
    have jU := ((N.bPx (neg_lt_neg hrN) hrN).mp hzK).2
    change (N.dD (N.cO (q, t))).2 ∈ Icc (-r) r at jU
    rw [N.aib aVF] at jU
    exact (not_le_of_gt htr) jU.2
  have hzU : z ∈ U := by
    refine ⟨z, subset_closure (aiw e6F), ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, e3f]
  have mo := N.aXh (a := 0) (b := N.epsilon⁻¹)
    (by linarith) le_rfl hi
  have aduH : N.region 0 N.epsilon⁻¹ ⊆ N.lKᶜ := by
    intro x hx hxS
    exact disjoint_left.mp (N.ca3 0 N.epsilon⁻¹ (Or.inr le_rfl)) hxS hx
  have hconnected := hU.union z hzU hzpos mo.isPreconnected
  exact subset_union_right.trans (hconnected.subset_connectedComponentIn (Or.inl hpU)
    (union_subset noB aduH))
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def b6u (f k : aZ → ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ f (N.dD x).1 ≤ (N.dD x).2 ∧
    (N.dD x).2 ≤ k (N.dD x).1}
theorem iAy (f k : aZ → ℝ)
    {q : aZ} {t : ℝ} (ht : t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    N.cO (q, t) ∈ N.b6u f k ↔ f q ≤ t ∧ t ≤ k q := by
  have hz : (q, t) ∈ N.acG := ⟨mem_univ _, ht⟩
  simp only [b6u, mem_ofPred_eq, N.acj hz, true_and,
    N.aib hz]
theorem fjT (f k : aZ → ℝ)
    (hf : Qo f) (hk : Qo k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) : Qh (N.b6u f k) := by
  let F : e8 → e8 :=
    fun p => (p.1, (1 - p.2) * f p.1 + p.2 * k p.1)
  have hF : Qo F := continuous_fst.prodMk
    (((continuous_const.sub continuous_snd).mul (hf.comp continuous_fst)).add
      (continuous_snd.mul (hk.comp continuous_fst)))
  have hbounds (p : e8) (hp : p ∈ univ ×ˢ Icc (0 : ℝ) 1) :
      f p.1 ≤ (F p).2 ∧ (F p).2 ≤ k p.1 := by
    dsimp [F]
    have h0 := mul_nonneg hp.2.1 (sub_nonneg.mpr (hfk p.1).le)
    have h1 := mul_nonneg (sub_nonneg.mpr hp.2.2) (sub_nonneg.mpr (hfk p.1).le)
    constructor <;> nlinarith
  have hmem : MapsTo F (univ ×ˢ Icc (0 : ℝ) 1) N.acG := by
    intro p hp
    exact ⟨mem_univ _, (avs p.1).1.trans_le (hbounds p hp).1,
      (hbounds p hp).2.trans_lt (cRP p.1).2⟩
  have hEq : (N.cO ∘ F) '' (univ ×ˢ Icc (0 : ℝ) 1) =
      N.b6u f k := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨N.acj (hmem hp), ?_⟩
      dsimp only [Function.comp_apply]
      rw [N.aib (hmem hp)]
      exact hbounds p hp
    · rintro ⟨hx, hlo, hhi⟩
      let q := (N.dD x).1
      let a := (N.dD x).2
      let t := (a - f q) / (k q - f q)
      have o8 : 0 < k q - f q := sub_pos.mpr (hfk q)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hlo) o8.le,
          (div_le_one o8).mpr (by dsimp [q, a]; linarith)⟩
      have jU : F (q, t) = N.dD x := by
        apply Prod.ext
        · rfl
        change (1 - t) * f q + t * k q = a
        dsimp [t]
        field_simp [o8.ne']
        ring
      refine ⟨(q, t), ⟨mem_univ _, ht⟩, ?_⟩
      simp only [Function.comp_apply, jU, N.aif hx]
  rw [← hEq]
  exact (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    (N.acz.continuousOn.comp hF.continuousOn hmem)
variable [T2Space M]
theorem iAw (f k : aZ → ℝ)
    (hf : Qo f) (hk : Qo k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) :
    frontier (N.b6u f k) ⊆
      range (fun q => N.cO (q, f q)) ∪
        range (fun q => N.cO (q, k q)) := by
  have hclosed := (N.fjT f k hf hk avs cRP hfk).isClosed
  intro x hx
  have hmem : x ∈ N.b6u f k := hclosed.closure_eq ▸ hx.1
  by_cases c9G : (N.dD x).2 = f (N.dD x).1
  · exact Or.inl ((N.dcq f avs).mpr ⟨hmem.1, c9G⟩)
  by_cases fPv : (N.dD x).2 = k (N.dD x).1
  · exact Or.inr ((N.dcq k cRP).mpr ⟨hmem.1, fPv⟩)
  have hopen := (N.kyx f hf).inter (N.nts k hk)
  have hsub : N.a9l f ∩ N.bUg k ⊆ N.b6u f k :=
    fun _ hy => ⟨hy.1.1, hy.1.2.le, hy.2.2.le⟩
  exfalso
  apply hx.2
  apply interior_mono hsub
  rw [hopen.interior_eq]
  exact ⟨⟨hmem.1, lt_of_le_of_ne hmem.2.1 (Ne.symm c9G)⟩,
    ⟨hmem.1, lt_of_le_of_ne hmem.2.2 fPv⟩⟩
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem advm
    (H E : Qi CylModel CylModel e8 e8 ∞)
    (K : Set e8) (hK : Qh K)
    (hE : ∀ p : e8, p.2 ≤ 0 → (E.symm p).2 < 0) :
    ∃ H' : Qi CylModel CylModel e8 e8 ∞,
      (∀ p : e8, (H p).2 ≤ 0 → H' p = E.symm (H p)) ∧
      (∀ p ∈ K, (H' p).2 < 0) := by
  let V : Opens e8 := ⟨{p | (E.symm p).2 < 0},
    isOpen_lt (continuous_snd.comp E.symm.continuous) continuous_const⟩
  obtain ⟨b, hb⟩ := hK.bddAbove_image (continuous_snd.comp H.continuous).continuousOn
  obtain ⟨C, _, ntq, hCV⟩ := advg V 0 b hE
  refine ⟨(H.trans C).trans E.symm, ?_, ?_⟩
  · intro p hp
    change E.symm (C (H p)) = E.symm (H p)
    rw [ntq _ hp]
  · intro p hp
    exact hCV (H p) (hb (mem_image_of_mem _ hp))
theorem advn
    (E : ℕ → Qi CylModel CylModel e8 e8 ∞)
    (hE : ∀ n (p : e8), p.2 ≤ 0 → ((E n).symm p).2 < 0) :
    ∃ H : ℕ → Qi CylModel CylModel e8 e8 ∞,
      H 0 = Diffeomorph.refl CylModel e8 ∞ ∧
      (∀ n (p : e8), (H n p).2 ≤ 0 →
        H (n + 1) p = (E n).symm (H n p)) ∧
      (∀ (n : ℕ) (p : e8), |p.2| < (n : ℝ) → (H n p).2 < 0) := by
  classical
  let K (n : ℕ) : Set e8 :=
    (univ : Set aZ) ×ˢ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ)
  have hK (n : ℕ) : Qh (K n) := isCompact_univ.prod isCompact_Icc
  have hnext (n : ℕ)
      (H : Qi CylModel CylModel e8 e8 ∞) :=
    advm H (E n) (K n) (hK n) (hE n)
  let H : ℕ → Qi CylModel CylModel e8 e8 ∞ :=
    Nat.rec (Diffeomorph.refl CylModel e8 ∞)
      (fun n H => (hnext n H).choose)
  have hstep (n : ℕ) :
      (∀ p : e8, (H n p).2 ≤ 0 →
        H (n + 1) p = (E n).symm (H n p)) ∧
      (∀ p ∈ K n, (H (n + 1) p).2 < 0) := (hnext n (H n)).choose_spec
  refine ⟨H, rfl, fun n => (hstep n).1, ?_⟩
  intro n p hp
  cases n with
  | zero => exact False.elim ((not_lt_of_ge (abs_nonneg p.2)) (by simpa using hp))
  | succ n =>
    apply (hstep n).2
    refine ⟨mem_univ _, ?_⟩
    apply abs_le.mp
    exact hp.le.trans (by norm_num)
end PoincareMT.aOB
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qa M]
  [Qj (Qc ℝ (Fin 3)) M] [Qk (𝓡 3) ∞ M]
  [Qs M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem l7N (A B : d9 g)
    (f : aZ → ℝ) (hf : Qo f)
    (hdom : ∀ q, f q ∈ Ioo (-A.epsilon⁻¹) A.epsilon⁻¹)
    {s : ℝ} (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (r7 : range (fun q : aZ => B.cO (q, s)) =
      range (fun q : aZ => A.cO (q, f q)))
    (ars : A.carrier ∩ B.carrier ⊆
      A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) :
    Disjoint (A.bUg f) (B.region s B.epsilon⁻¹) := by
  obtain ⟨c, hc, hcA, hbound⟩ := A.bPw f hf hdom
  have hA : 0 < A.epsilon⁻¹ := inv_pos.mpr A.epsilon_pos
  have hB : 0 < B.epsilon⁻¹ := inv_pos.mpr B.epsilon_pos
  let S := B.region s B.epsilon⁻¹
  let P := A.bUg f ∩ S
  let K := A.cO '' (univ ×ˢ Icc (-A.epsilon⁻¹ / 2) c)
  have hKcompact : Qh K := A.aOz (by linarith) hcA
  have hKsub : K ⊆ A.carrier := A.foC (by linarith) hcA
  have hPK : P ⊆ K := by
    intro x hx
    have hover := ars ⟨hx.1.1, hx.2.1⟩
    refine ⟨A.dD x, ⟨mem_univ _, hover.1.2.1.le, ?_⟩,
      A.aif hx.1.1⟩
    exact hx.1.2.le.trans ((le_abs_self _).trans (hbound _).le)
  have igQ : IsConnected S := B.aXh hs.1.le le_rfl hs.2
  have b0D : IsOpen P := (A.nts f hf).inter (B.a5F _ _)
  have hclosed : closure P ∩ S ⊆ P := by
    intro x hx
    have hxA : x ∈ A.carrier := hKsub ((closure_minimal hPK hKcompact.isClosed) hx.1)
    have jU : ContinuousAt A.dD x :=
      A.afX.continuousOn.continuousAt (A.rO.mem_nhds hxA)
    have hle : (A.dD x).2 ≤ f (A.dD x).1 :=
      ContinuousWithinAt.closure_le hx.1 jU.snd.continuousWithinAt
        (hf.continuousAt.comp jU.fst).continuousWithinAt
        (fun y hy => hy.1.2.le)
    have hne : (A.dD x).2 ≠ f (A.dD x).1 := by
      intro heq
      have bTk := (A.dcq f hdom).mpr ⟨hxA, heq⟩
      rw [← r7] at bTk
      obtain ⟨q, hq⟩ := bTk
      have hxs : (B.dD x).2 = s := by
        rw [← hq, B.aib ⟨mem_univ _, hs⟩]
      exact (ne_of_gt hx.2.2.1) hxs
    exact ⟨⟨hxA, lt_of_le_of_ne hle hne⟩, hx.2⟩
  apply disjoint_left.mpr
  intro x hxA hxS
  have nZ : (S ∩ P).Nonempty := ⟨x, hxS, hxA, hxS⟩
  have hSsub : S ⊆ P := igQ.2.subset_of_closure_inter_subset b0D nZ hclosed
  obtain ⟨y, hy⟩ := (B.aXh
    (a := max s (B.epsilon⁻¹ / 2)) (b := B.epsilon⁻¹)
    (hs.1.le.trans (le_max_left _ _)) le_rfl (max_lt hs.2 (by linarith))).1
  have hyS : y ∈ S := ⟨hy.1, (le_max_left _ _).trans_lt hy.2.1, hy.2.2⟩
  have hover := ars ⟨(hSsub hyS).1.1, hy.1⟩
  exact hover.2.2.2.not_gt ((le_max_right _ _).trans_lt hy.2.1)
end PoincareMT.d9
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qc Real (Fin 3)
theorem zJF
    {v : E3} (hv : ‖v‖ = 1) {b s : Real} (hb : 0 < b) (hs : 0 < s) :
    ∃ F : Qi (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 =
        bYn v (-2) 1 ∪
          (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
            (Icc (-2 + (7 / 8 : Real) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) 1) ∪
          agE hv b s hs.ne'
            (Diffeomorph.refl 𝓘(Real, Hemisphere.Plane v) (Hemisphere.Plane v) ∞) ''
              ah3 v := by
  obtain ⟨B, _, hB⟩ := zJI hv
  obtain ⟨H, gL8, quE, quF⟩ := zJG hb hs
  let C := (aDg hv).toDiffeomorph
  let P : (Real × Hemisphere.Plane v) ≃ₘ[Real] (Real × Hemisphere.Plane v) := {
    toEquiv := H.toEquiv.prodCongr (Equiv.refl _)
    contMDiff_toFun := ((H.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
    contMDiff_invFun := ((H.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  let G := (C.symm.trans P).trans C
  have hG (t : Real) (q : Hemisphere.Plane v) :
      G (t • v + (q : E3)) = H t • v + (q : E3) := by
    change C (P (C.symm (C (t, q)))) = C (H t, q)
    rw [C.symm_apply_apply]
    rfl
  have c9N (y : E3) : G y =
      H (inner Real v y) • v + ((Hemisphere.Plane v).orthogonalProjectionOnto y : E3) := rfl
  have mtN (y : E3) (hy : inner Real v y ≤ -1) : G y = y := by
    rw [c9N, quE _ hy]
    exact (aDg hv).apply_symm_apply y
  have hcap : G '' bYn v (-2) 1 = bYn v (-2) 1 := by
    suffices he : EqOn G id (bYn v (-2) 1) by
      simpa only [image_id] using image_congr he
    rintro _ ⟨x, hx, rfl⟩
    apply mtN
    rw [iIL hv]
    have hn := mem_closedBall_zero_iff.mp hx
    norm_num at hn
    change ‖x‖ ≤ 7 / 8 at hn
    nlinarith [norm_nonneg x]
  have ahM : H '' Icc (-2 + (7 / 8 : Real) ^ 2) 0 =
      Icc (-2 + (7 / 8 : Real) ^ 2) b := by
    rw [H.continuous.image_Icc_of_strictMono gL8,
      quE _ (by norm_num), quF 0 le_rfl]
    simp
  have a6w : G ''
      ((fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) 0 ×ˢ sphere (0 : Hemisphere.Plane v) 1)) =
      (fun z : Real × Hemisphere.Plane v => z.1 • v + (z.2 : E3)) ''
        (Icc (-2 + (7 / 8 : Real) ^ 2) b ×ˢ sphere (0 : Hemisphere.Plane v) 1) := by
    apply Subset.antisymm
    · rintro y ⟨_, ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩, rfl⟩
      refine ⟨(H t, q), ⟨?_, hq⟩, (hG t q).symm⟩
      rw [← ahM]
      exact ⟨t, ht, rfl⟩
    · rintro y ⟨⟨t, q⟩, ⟨ht, hq⟩, rfl⟩
      rw [← ahM] at ht
      obtain ⟨z, hz, rfl⟩ := ht
      exact ⟨z • v + (q : E3), ⟨(z, q), ⟨hz, hq⟩, rfl⟩, hG z q⟩
  have j4 : G '' ah3 v =
      agE hv b s hs.ne'
        (Diffeomorph.refl 𝓘(Real, Hemisphere.Plane v) (Hemisphere.Plane v) ∞) ''
          ah3 v := by
    apply image_congr
    intro y hy
    rw [c9N, quF _ (cUy hy),
      bgG]
    rfl
  refine ⟨B.trans G, ?_⟩
  change (G ∘ B) '' sphere (0 : E3) 1 = _
  rw [image_comp, hB, image_union, image_union, hcap, a6w, j4]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zT9
    (B D : Qi (𝓡 3) (𝓡 3) E3 E3 ∞)
    (m : E2 → S2) (hmi : InjOn m (closedBall 0 1))
    (hml : ∀ x ∈ closedBall (0 : E2) 1,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m x)
    {W O : Set E3} (hW : IsOpen W) (hO : IsOpen O)
    (hmarked : (fun x => B (m x : E3)) '' closedBall (0 : E2) 1 ⊆ W)
    (hDW : ∀ y ∈ W, D y = y)
    (hBO : (B '' closedBall (0 : E3) 1) \
      ((fun x => B (m x : E3)) '' closedBall (0 : E2) 1) ⊆ O)
    (mqh : (D '' (B '' closedBall (0 : E3) 1)) \
      ((fun x => B (m x : E3)) '' closedBall (0 : E2) 1) ⊆ O) :
    ∃ K : Set E3, Qh K ∧ K ⊆ O ∧
      Disjoint K ((fun x => B (m x : E3)) '' closedBall (0 : E2) 1) ∧
      ∃ F : Qi (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, F y = y) ∧
        ∀ y ∈ B '' closedBall (0 : E3) 1, F y = D y := by
  obtain ⟨J, hJ, hJO, j7U, G, atp, c9O⟩ :=
    Rounding.qwO B m hmi hml W (O ∩ D ⁻¹' O) hW
      (hO.inter (hO.preimage D.continuous)) hmarked
      (fun y hy => ⟨hBO hy, mqh ⟨mem_image_of_mem D hy.1, by
        intro hDy
        have hfix := hDW (D y) (hmarked hDy)
        have heq : D y = y := D.injective hfix
        exact hy.2 (heq ▸ hDy)⟩⟩)
  let K := J ∪ D '' J
  have hK : Qh K := hJ.union (hJ.image D.continuous)
  have hKO : K ⊆ O := by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact (hJO hy).1
    · exact (hJO hz).2
  have j7T : Disjoint K ((fun x => B (m x : E3)) '' closedBall (0 : E2) 1) := by
    apply disjoint_left.mpr
    rintro y (hy | ⟨z, hz, he⟩) aj9
    · exact disjoint_left.mp j7U hy aj9
    · have hzy : z = y := D.injective (he.trans (hDW y (hmarked aj9)).symm)
      exact disjoint_left.mp j7U (hzy ▸ hz) aj9
  let F := ((G.trans D.symm).trans G.symm).trans D
  have hF (y : E3) : F y = D (G.symm (D.symm (G y))) := rfl
  have mqj (y : E3) (hy : y ∉ J) : G.symm y = y := by
    apply G.injective
    change G (G.symm y) = G y
    rw [G.apply_symm_apply, atp y hy]
  refine ⟨K, hK, hKO, j7T, F, ?_, ?_⟩
  · intro y hy
    have hyJ : y ∉ J := fun h => hy (Or.inl h)
    have mqk : D.symm y ∉ J := fun h =>
      hy (Or.inr ⟨D.symm y, h, D.apply_symm_apply y⟩)
    rw [hF, atp y hyJ, mqj _ mqk, D.apply_symm_apply]
  · intro y hy
    have hGy : G y ∈ W := (c9O (mem_image_of_mem G hy)).2
    have dmr : D.symm (G y) = G y := by
      apply D.injective
      change D (D.symm (G y)) = D (G y)
      rw [D.apply_symm_apply, hDW _ hGy]
    rw [hF, dmr, G.symm_apply_apply]
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qc Real (Fin 2)
def gNI : Qi (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![x 0, -x 1]
  invFun x := WithLp.toLp 2 ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.neg
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.neg
@[simp] theorem afup (s t : Real) :
    gNI (WithLp.toLp 2 ![s, t]) = WithLp.toLp 2 ![s, -t] := rfl
theorem mpl
    (A R : Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (abY : ∀ᶠ t in 𝓝[>] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∉ A '' closedBall (0 : E2) 1) :
    ∀ᶠ t in 𝓝[<] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∈ A '' ball (0 : E2) 1 := by
  let P := (cUk.trans R.toPartialDiffeomorph).trans
    A.symm.toPartialDiffeomorph
  have hp : (bQu : E2) ∈ P.source :=
    ⟨⟨qow, mem_univ _⟩, mem_univ _⟩
  have jU : ∀ᶠ x : E2 in 𝓝 (bQu : E2), x 0 ∈ Ioo (-w) w :=
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).continuous.continuousAt).eventually
      (Ioo_mem_nhds (by simpa [bQu] using neg_neg_of_pos hw)
        (by simpa [bQu] using hw))
  have fq : ∀ᶠ x in 𝓝 (bQu : E2),
      x ∈ sphere (0 : E2) 1 → P x ∈ sphere (0 : E2) 1 := by
    filter_upwards [qox, jU] with x hx hwx hs
    change A.symm (R (cUk x)) ∈ sphere (0 : E2) 1
    rw [hx hs]
    obtain ⟨y, hy, heq⟩ := u6 _ hwx
    rw [← heq, A.symm_apply_apply]
    exact hy
  have hout : ∀ᶠ t in 𝓝[>] (0 : Real),
      1 < ‖P ((1 + t) • (bQu : E2))‖ := by
    filter_upwards [abY] with t ht
    change 1 < ‖A.symm (R (cUk ((1 + t) • (bQu : E2))))‖
    rw [j5q]
    apply lt_of_not_ge
    intro hnorm
    apply ht
    exact ⟨A.symm (R (WithLp.toLp 2 ![0, t])),
      mem_closedBall_zero_iff.mpr hnorm, A.apply_symm_apply _⟩
  have hin := zv0 P bQu hp fq hout
  filter_upwards [hin] with t ht
  change ‖A.symm (R (cUk ((1 + t) • (bQu : E2))))‖ < 1 at ht
  rw [j5q] at ht
  exact ⟨A.symm (R (WithLp.toLp 2 ![0, t])),
    mem_ball_zero_iff.mpr ht, A.apply_symm_apply _⟩
theorem qoy
    (A R : Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    {w : Real} (hw : 0 < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, 0]) ∈ A '' sphere (0 : E2) 1)
    (abY : ∀ᶠ t in 𝓝[>] (0 : Real),
      R (WithLp.toLp 2 ![0, t]) ∉ A '' closedBall (0 : E2) 1) :
    ∃ F : Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
      F '' closedBall (0 : E2) 1 = A '' closedBall (0 : E2) 1 ∧
      F '' ball (0 : E2) 1 = A '' ball (0 : E2) 1 ∧
      F '' sphere (0 : E2) 1 = A '' sphere (0 : E2) 1 ∧
      (F : E2 → E2) =ᶠ[𝓝 (bQu : E2)]
        (fun x => R (cUk x)) :=
  mpm A R hw u6
    (mpl A R hw u6 abY)
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E1 := Qc Real (Fin 1)
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem qqt
    (A : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (R : E2 → E2) (hR : Continuous R) (a : Real)
    (hstart : ∀ s ∈ Icc (-a) a,
      R (WithLp.toLp 2 ![s, 0]) ∈ A 0 '' closedBall (0 : E2) 1)
    (ax8 : ∀ s ∈ Icc (-a) a,
      R (WithLp.toLp 2 ![s, 1]) ∈ A 1 '' closedBall (0 : E2) 1)
    (kO : ∀ s ∈ Icc (-a) a,
      Disjoint ((fun t : Real => R (WithLp.toLp 2 ![s, t])) '' Ioo 0 1)
        (frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1))) :
    let P := (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-a) a ×ˢ Icc 0 1)
    IsCompact P ∧ ∀ i : Fin 2, (A i '' closedBall 0 1) ∩ P ⊆
      (fun s : Real => R (WithLp.toLp 2 ![s, (i : Real)])) '' Icc (-a) a := by
  have hout (s : Real) (hs : s ∈ Icc (-a) a) :=
    mrL
      ((isCompact_closedBall _ _).image (A 0).continuous).isClosed
      ((isCompact_closedBall _ _).image (A 1).continuous).isClosed hA
      ((hR.comp (by fun_prop : Continuous (fun t : Real =>
        (WithLp.toLp 2 ![s, t] : E2))))).continuousOn
      (hstart s hs) (ax8 s hs) (kO s hs)
  refine ⟨(isCompact_Icc.prod isCompact_Icc).image (hR.comp (by fun_prop)), ?_⟩
  rintro i x ⟨hx, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩⟩
  fin_cases i
  · by_cases ht0 : t = 0
    · subst t
      exact ⟨s, hs, by norm_num⟩
    · by_cases ht1 : t = 1
      · subst t
        exact (disjoint_left.mp hA hx (ax8 s hs)).elim
      · have hti : t ∈ Ioo 0 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
          lt_of_le_of_ne ht.2 ht1⟩
        exact (hout s hs (mem_image_of_mem _ hti) (Or.inl hx)).elim
  · by_cases ht1 : t = 1
    · subst t
      exact ⟨s, hs, by norm_num⟩
    · by_cases ht0 : t = 0
      · subst t
        exact (disjoint_left.mp hA (hstart s hs) hx).elim
      · have hti : t ∈ Ioo 0 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),
          lt_of_le_of_ne ht.2 ht1⟩
        exact (hout s hs (mem_image_of_mem _ hti) (Or.inr hx)).elim
theorem zAj
    (A B : Fin 2 → Qi (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (hB : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1))
    {r : Real} (hr : 1 < r)
    (f g : Fin 2 → E1 → S1)
    (hfi : ∀ i, InjOn (f i) (closedBall 0 r))
    (hfl : ∀ i x, x ∈ closedBall (0 : E1) r →
      IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (f i) x)
    (hgi : ∀ i, InjOn (g i) (closedBall 0 r))
    (hgl : ∀ i x, x ∈ closedBall (0 : E1) r →
      IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (g i) x)
    (hmark : ∀ i x, x ∈ closedBall (0 : E1) r → A i (f i x) = B i (g i x))
    (V : Fin 2 → Set E2) (hV : ∀ i, IsOpen (V i))
    (dGZ : ∀ i, (fun x => A i (f i x)) '' closedBall (0 : E1) r ⊆ V i)
    (kH : ∀ i, V i ∩ (A i '' closedBall 0 1) = V i ∩ (B i '' closedBall 0 1))
    (P : Set E2) (hP : IsClosed P)
    (hAP : ∀ i, (A i '' closedBall 0 1) ∩ P ⊆
      (fun x => A i (f i x)) '' closedBall (0 : E1) 1)
    (hBP : ∀ i, (B i '' closedBall 0 1) ∩ P ⊆
      (fun x => A i (f i x)) '' closedBall (0 : E1) 1) :
    ∃ K : Set E2, Qh K ∧ Disjoint K P ∧
      (∀ i, Disjoint K ((fun x => A i (f i x)) '' closedBall (0 : E1) 1)) ∧
      ∃ Φ : Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Φ t x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧ P ⊆ U ∧ ∀ t, EqOn (Φ t) id U := by
  let L : Set E2 := (fun x => A 1 (f 1 x)) '' closedBall (0 : E1) r
  have hfcont : Qq (fun x => A 1 (f 1 x)) (closedBall (0 : E1) r) :=
    (A 1).continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      (fun x hx => (hfl 1 x hx).contMDiffAt.continuousAt.continuousWithinAt))
  have hL : Qh L := (isCompact_closedBall _ _).image_of_continuousOn hfcont
  have hLA : L ⊆ A 1 '' closedBall 0 1 := by
    rintro _ ⟨x, _, rfl⟩
    exact mem_image_of_mem (A 1) (sphere_subset_closedBall (f 1 x).property)
  have hLB : L ⊆ B 1 '' closedBall 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    change A 1 (f 1 x) ∈ B 1 '' closedBall 0 1
    rw [hmark 1 x hx]
    exact mem_image_of_mem (B 1) (sphere_subset_closedBall (g 1 x).property)
  obtain ⟨K₀, hK₀, gNR, zD3, Φ₀, mp7, mp8, mp9, iHb, iHc⟩ :=
    mqg (A 0) (B 0) hr (f 0) (g 0)
      (hfi 0) (hfl 0) (hgi 0) (hgl 0) (hmark 0) (V 0) (hV 0) (dGZ 0)
      (kH 0) (Pᶜ ∩ Lᶜ) (hP.isOpen_compl.inter hL.isClosed.isOpen_compl)
      (fun x hx => ⟨fun hxp => hx.2 (hAP 0 ⟨hx.1, hxp⟩),
        fun hxl => disjoint_left.mp hA hx.1 (hLA hxl)⟩)
      (fun x hx => ⟨fun hxp => hx.2 (hBP 0 ⟨hx.1, hxp⟩),
        fun hxl => disjoint_left.mp hB hx.1 (hLB hxl)⟩)
  have gNQ : Disjoint K₀ P := disjoint_left.mpr (fun x hx => (gNR hx).1)
  have mr0 : K₀ ⊆ Lᶜ := fun x hx => (gNR hx).2
  let Q := Φ₀ 1
  let A' := (A 1).trans Q
  have a16 (x : E2) (hx : x ∉ K₀) : Q x = x := iHb 1 x hx
  have hQP (x : E2) (hx : x ∈ P) : Q x = x :=
    a16 x (fun h => disjoint_left.mp gNQ h hx)
  have hQL (x : E1) (hx : x ∈ closedBall 0 r) : Q (A 1 (f 1 x)) = A 1 (f 1 x) :=
    a16 _ (fun h => mr0 h (mem_image_of_mem _ hx))
  have iH8 (x : E1) (hx : x ∈ closedBall 0 r) : A' (f 1 x) = B 1 (g 1 x) :=
    (hQL x hx).trans (hmark 1 x hx)
  have dr5 : (fun x => A' (f 1 x)) '' closedBall (0 : E1) r ⊆ V 1 ∩ K₀ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    change Q (A 1 (f 1 x)) ∈ _
    rw [hQL x hx]
    exact ⟨dGZ 1 (mem_image_of_mem _ hx), fun h => mr0 h (mem_image_of_mem _ hx)⟩
  have mqa : (V 1 ∩ K₀ᶜ) ∩ (A' '' closedBall 0 1) =
      (V 1 ∩ K₀ᶜ) ∩ (B 1 '' closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      have hey : A 1 y = x := Q.injective (he.trans (a16 x hx.2).symm)
      have ha : x ∈ A 1 '' closedBall 0 1 := ⟨y, hy, hey⟩
      exact ⟨hx, (show x ∈ V 1 ∩ (B 1 '' closedBall 0 1) from
        kH 1 ▸ ⟨hx.1, ha⟩).2⟩
    · rintro ⟨hx, hxb⟩
      obtain ⟨y, hy, he⟩ := (show x ∈ V 1 ∩ (A 1 '' closedBall 0 1) from
        (kH 1).symm ▸ ⟨hx.1, hxb⟩).2
      refine ⟨hx, y, hy, ?_⟩
      change Q (A 1 y) = x
      rw [he, a16 x hx.2]
  have cDl : Disjoint (A' '' closedBall 0 1) (B 0 '' closedBall 0 1) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    obtain ⟨z, hz, he⟩ := iHc.symm ▸ hx
    have he' : z = A 1 y := Q.injective he
    exact disjoint_left.mp hA hz (he'.symm ▸ mem_image_of_mem (A 1) hy)
  have mr1 : (fun x => A' (f 1 x)) '' closedBall (0 : E1) 1 =
      (fun x => A 1 (f 1 x)) '' closedBall (0 : E1) 1 :=
    image_congr (fun x hx => hQL x (closedBall_subset_closedBall hr.le hx))
  have zD4 : (A' '' closedBall 0 1) ∩ P ⊆
      (fun x => A' (f 1 x)) '' closedBall (0 : E1) 1 := by
    rintro x ⟨⟨y, hy, he⟩, hxP⟩
    have hey : A 1 y = x := Q.injective (he.trans (hQP x hxP).symm)
    rw [mr1]
    exact hAP 1 ⟨⟨y, hy, hey⟩, hxP⟩
  have zD5 : IsClosed (B 0 '' closedBall (0 : E2) 1) :=
    ((isCompact_closedBall _ _).image (B 0).continuous).isClosed
  obtain ⟨K₁, hK₁, iHd, qrW, Φ₁, mqb, mqc, mqd, iHe, mqe⟩ :=
    mqg A' (B 1) hr (f 1) (g 1)
      (hfi 1) (hfl 1) (hgi 1) (hgl 1) iH8 (V 1 ∩ K₀ᶜ)
      ((hV 1).inter hK₀.isClosed.isOpen_compl) dr5 mqa
      (Pᶜ ∩ (B 0 '' closedBall 0 1)ᶜ) (hP.isOpen_compl.inter zD5.isOpen_compl)
      (fun x hx => ⟨fun hxp => hx.2 (zD4 ⟨hx.1, hxp⟩),
        fun hxB => disjoint_left.mp cDl hx.1 hxB⟩)
      (fun x hx => ⟨fun hxp => hx.2 (mr1.symm ▸ hBP 1 ⟨hx.1, hxp⟩),
        fun hxB => disjoint_left.mp hB hxB hx.1⟩)
  have zD6 : Disjoint K₁ P := disjoint_left.mpr (fun x hx => (iHd hx).1)
  have qrX : K₁ ⊆ (B 0 '' closedBall 0 1)ᶜ := fun x hx => (iHd hx).2
  rw [mr1] at qrW
  let Φ (t : Real) := (Φ₀ t).trans (Φ₁ t)
  have hcompact : Qh (K₀ ∪ K₁) := hK₀.union hK₁
  have hKP : Disjoint (K₀ ∪ K₁) P := disjoint_union_left.mpr ⟨gNQ, zD6⟩
  have hfix (t : Real) (x : E2) (hx : x ∉ K₀ ∪ K₁) : Φ t x = x := by
    change Φ₁ t (Φ₀ t x) = x
    rw [iHb t x (fun h => hx (Or.inl h)), iHe t x (fun h => hx (Or.inr h))]
  refine ⟨K₀ ∪ K₁, hcompact, hKP, ?_, Φ, ?_, ?_, ?_, hfix, ?_, ?_⟩
  · intro i
    apply disjoint_union_left.mpr
    fin_cases i
    · refine ⟨zD3, disjoint_left.mpr ?_⟩
      rintro x hx ⟨y, hy, rfl⟩
      apply qrX hx
      change A 0 (f 0 y) ∈ B 0 '' closedBall 0 1
      rw [hmark 0 y (closedBall_subset_closedBall hr.le hy)]
      exact mem_image_of_mem (B 0) (sphere_subset_closedBall (g 0 y).property)
    · refine ⟨disjoint_left.mpr ?_, qrW⟩
      intro x hx hxm
      exact mr0 hx (image_mono (closedBall_subset_closedBall hr.le) hxm)
  · intro x
    change Φ₁ 0 (Φ₀ 0 x) = x
    rw [mp7, mqb]
  · exact mqc.comp (contDiff_fst.prodMk mp8)
  · exact mp9.comp (contDiff_fst.prodMk mqd)
  · intro i
    change (Φ₁ 1 ∘ Φ₀ 1) '' (A i '' closedBall 0 1) = _
    rw [image_comp]
    fin_cases i
    · change Φ₁ 1 '' (Φ₀ 1 '' (A 0 '' closedBall 0 1)) = B 0 '' closedBall 0 1
      rw [iHc]
      exact (image_congr (fun x hx => iHe 1 x (fun h => qrX h hx))).trans
        (image_id _)
    · change Φ₁ 1 '' (Φ₀ 1 '' (A 1 '' closedBall 0 1)) = B 1 '' closedBall 0 1
      simpa only [A', Q, Diffeomorph.coe_trans, image_comp] using mqe
  · exact ⟨(K₀ ∪ K₁)ᶜ, hcompact.isClosed.isOpen_compl,
      fun x hxP hxK => disjoint_left.mp hKP hxK hxP, fun t x hx => hfix t x hx⟩
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Nested
private abbrev E1 := Qc Real (Fin 1)
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem qpO
    (A R : Qi (𝓡 2) (𝓡 2) E2 E2 ∞) (c : Real)
    (e : E1 → S1) {a b : Real} (hab : a ≤ b)
    (he : ∀ x ∈ closedBall (0 : E1) b,
      A (e x) = R (WithLp.toLp 2 ![x 0, c])) :
    (fun x => A (e x)) '' closedBall (0 : E1) a =
      (fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-a) a := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ ≤ a := by simpa using hx
    have jU := (PiLp.norm_apply_le x 0).trans hnorm
    exact ⟨x 0, abs_le.mp jU, (he x (closedBall_subset_closedBall hab hx)).symm⟩
  · rintro ⟨s, hs, rfl⟩
    let x : E1 := WithLp.toLp 2 ![s]
    have hx : x ∈ closedBall (0 : E1) a := by
      simpa [x, mem_closedBall, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs] using
        (abs_le.mpr hs)
    exact ⟨x, hx, he x (closedBall_subset_closedBall hab hx)⟩
private theorem zy5
    (A B R : Qi (𝓡 2) (𝓡 2) E2 E2 ∞) (c : Real)
    {w : Real} (hw : 1 < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, c]) ∈
        (A '' sphere (0 : E2) 1) ∩ (B '' sphere (0 : E2) 1))
    (V : Set E2) (hV : IsOpen V)
    (hRV : (fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Ioo (-w) w ⊆ V)
    (kH : V ∩ (A '' closedBall 0 1) = V ∩ (B '' closedBall 0 1))
    (O : Set E2) (hO : IsOpen O)
    (hAO : (A '' closedBall (0 : E2) 1) \
      ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-1) 1) ⊆ O)
    (hBO : (B '' closedBall (0 : E2) 1) \
      ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-1) 1) ⊆ O) :
    ∃ K : Set E2, Qh K ∧ K ⊆ O ∧
      Disjoint K ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-1) 1) ∧
      ∃ dQ : Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧
        dQ 1 '' (A '' closedBall 0 1) = B '' closedBall 0 1 := by
  obtain ⟨r, hr, hrw⟩ := exists_between hw
  obtain ⟨e, he, hes, hei, heR⟩ := qpM A R c
    (zero_lt_one.trans hr) hrw (fun s hs => (u6 s hs).1)
  obtain ⟨f, hf, hfs, hfi, hfR⟩ := qpM B R c
    (zero_lt_one.trans hr) hrw (fun s hs => (u6 s hs).2)
  let E : PartialDiffeomorph (𝓡 1) (𝓡 1) E1 S1 ∞ := {
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := hes
    contMDiffOn_invFun := hei }
  let F : PartialDiffeomorph (𝓡 1) (𝓡 1) E1 S1 ∞ := {
    toPartialEquiv := f.toPartialEquiv
    open_source := f.open_source
    open_target := f.open_target
    contMDiffOn_toFun := hfs
    contMDiffOn_invFun := hfi }
  have caG := qpO A R c e hr.le heR
  rw [← caG] at hAO hBO ⊢
  apply cDe.mqg A B hr e f
    (e.injOn.mono he) (fun x hx => ⟨E, he hx, fun _ _ => rfl⟩)
    (f.injOn.mono hf) (fun x hx => ⟨F, hf hx, fun _ _ => rfl⟩)
    (fun x hx => (heR x hx).trans (hfR x hx).symm) V hV _ kH O hO hAO hBO
  rw [qpO A R c e le_rfl heR]
  exact (image_mono (Icc_subset_Ioo (by linarith) hrw)).trans hRV
private def mqf (a : Real) (ha : a ≠ 0) :
    Qi (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![a * x 0, x 1]
  invFun x := WithLp.toLp 2 ![x 0 / a, x 1]
  left_inv x := by ext i; fin_cases i <;> simp [ha]
  right_inv x := by
    ext i
    fin_cases i
    · change a * (x 0 / a) = x 0
      field_simp
    · rfl
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.div_const a
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
theorem qpI
    (A B R : Qi (𝓡 2) (𝓡 2) E2 E2 ∞) (c : Real)
    {a w : Real} (ha : 0 < a) (haw : a < w)
    (u6 : ∀ s ∈ Ioo (-w) w,
      R (WithLp.toLp 2 ![s, c]) ∈
        (A '' sphere (0 : E2) 1) ∩ (B '' sphere (0 : E2) 1))
    (V : Set E2) (hV : IsOpen V)
    (hRV : (fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Ioo (-w) w ⊆ V)
    (kH : V ∩ (A '' closedBall 0 1) = V ∩ (B '' closedBall 0 1))
    (O : Set E2) (hO : IsOpen O)
    (hAO : (A '' closedBall (0 : E2) 1) \
      ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-a) a) ⊆ O)
    (hBO : (B '' closedBall (0 : E2) 1) \
      ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-a) a) ⊆ O) :
    ∃ K : Set E2, Qh K ∧ K ⊆ O ∧
      Disjoint K ((fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-a) a) ∧
      ∃ dQ : Real → Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧
        dQ 1 '' (A '' closedBall 0 1) = B '' closedBall 0 1 := by
  let T := (mqf a ha.ne').trans R
  have hT (s : Real) : T (WithLp.toLp 2 ![s, c]) =
      R (WithLp.toLp 2 ![a * s, c]) := rfl
  have ahM (s : Real) (hs : s ∈ Ioo (-(w / a)) (w / a)) :
      a * s ∈ Ioo (-w) w := by
    constructor
    · have h := (div_lt_iff₀ ha).mp (show -w / a < s by simpa only [neg_div] using hs.1)
      nlinarith
    · have h := (lt_div_iff₀ ha).mp hs.2
      nlinarith
  have himage : (fun s : Real => T (WithLp.toLp 2 ![s, c])) '' Icc (-1) 1 =
      (fun s : Real => R (WithLp.toLp 2 ![s, c])) '' Icc (-a) a := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨a * s, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, (hT s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨s / a, ⟨?_, ?_⟩, ?_⟩
      · apply (le_div_iff₀ ha).mpr
        linarith [hs.1]
      · apply (div_le_iff₀ ha).mpr
        linarith [hs.2]
      · change T (WithLp.toLp 2 ![s / a, c]) = R (WithLp.toLp 2 ![s, c])
        rw [hT]
        congr 2
        field_simp
  rw [← himage] at hAO hBO ⊢
  apply zy5 A B T c
    ((one_lt_div ha).mpr haw) _ V hV _ kH O hO hAO hBO
  · intro s hs
    rw [hT]
    exact u6 _ (ahM s hs)
  · rintro y ⟨s, hs, rfl⟩
    change T (WithLp.toLp 2 ![s, c]) ∈ V
    rw [hT]
    exact hRV (mem_image_of_mem _ (ahM s hs))
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qc Real (Fin 2)
private def zCN (b : Real) :
    Qi (𝓡 2) 𝓘(Real, Real × Real) E2 (Real × Real) ∞ where
  toFun x := (x 1, x 0 - b)
  invFun p := WithLp.toLp 2 ![b + p.2, p.1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp
  contMDiff_toFun := ((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.prodMk
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.sub contDiff_const)).contMDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const.add contDiff_snd
    · exact contDiff_fst
private theorem qrv
    {r t a ρ : Real} (hr : 0 < r) (ht : 0 < t)
    (hρ : 0 < ρ) (hρa : ρ < a) (har : t + a ^ 2 < r ^ 2)
    (W : Set E2) (hW : IsOpen W)
    (u6 : ∀ s ∈ Icc (-a) a,
      (WithLp.toLp 2 ![Real.sqrt (t + s ^ 2), s] : E2) ∈ W) :
    ∃ K : Set E2, Qh K ∧
      K ⊆ {x | x ∈ aiU r ∧ Real.sqrt (t + (x 1)^2) < x 0} ∧
      ∃ F : Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x ∉ K, F x = x) ∧
        (∀ x, F x 1 = x 1) ∧
        ∀ x, |x 1| ≤ ρ → Real.sqrt (t + (x 1)^2) ≤ x 0 → x 0 ≤ ρ →
          F x ∈ W ∧ Real.sqrt (t + (x 1)^2) ≤ F x 0 := by
  let h : Real → Real := fun s => Real.sqrt (t + s ^ 2)
  have hh : ContDiff Real ∞ h :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun s => ne_of_gt (by positivity))
  have ha : 0 < a := hρ.trans hρa
  have zCO : h a < r := (Real.sqrt_lt (by positivity) hr.le).mpr har
  obtain ⟨b, hab, hbr⟩ := exists_between zCO
  have hapos : a < h a := by
    have hs := Real.sq_sqrt (show 0 ≤ t + a ^ 2 by positivity)
    have hp := Real.sqrt_nonneg (t + a ^ 2)
    dsimp [h]
    nlinarith
  have hρb : ρ < b := hρa.trans (hapos.trans hab)
  let j : Real × Real → E2 := fun p => WithLp.toLp 2 ![h p.1 + p.2, p.1]
  have hj : Continuous j := by dsimp [j]; fun_prop
  have hbase : Icc (-a) a ×ˢ {(0 : Real)} ⊆ j ⁻¹' W := by
    rintro ⟨s, v⟩ ⟨hs, hv⟩
    have hv0 : v = 0 := hv
    simpa [j, hv0] using u6 s hs
  obtain ⟨U, V, _, hV, hIU, h0V, hUV⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton (hW.preimage hj) hbase
  obtain ⟨d, hd, hdV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hV.mem_nhds (h0V (mem_singleton 0)))
  let ε := min d ((b - h a) / 2)
  have hε : 0 < ε := lt_min hd (by linarith)
  have hεd : ε ≤ d := min_le_left _ _
  have hεb : h a + ε < b := by
    have := min_le_right d ((b - h a) / 2)
    dsimp [ε]
    linarith
  have ad6 (s v : Real) (hs : |s| ≤ a) (hv : 0 ≤ v ∧ v ≤ ε) :
      (WithLp.toLp 2 ![h s + v, s] : E2) ∈ W := by
    change (s, v) ∈ j ⁻¹' W
    apply hUV
    exact ⟨hIU (abs_le.mp hs), hdV (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hv.1]
      exact hv.2.trans hεd)⟩
  obtain ⟨c, hρc, hca⟩ := exists_between hρa
  let χ : ContDiffBump (0 : Real) := ⟨ρ, c, hρ, hρc⟩
  let q : Real → Real := fun s => χ s * (h s + ε - b)
  have hq : ContDiff Real ∞ q := χ.contDiff.mul ((hh.add contDiff_const).sub contDiff_const)
  have hqc : HasCompactSupport q := χ.hasCompactSupport.mul_right
  have hsc (s : Real) (hs : s ∈ tsupport q) : |s| ≤ c := by
    have hh : s ∈ tsupport χ := tsupport_mul_subset_left (f := χ) (g := fun s => h s + ε - b) hs
    rw [χ.tsupport_eq] at hh
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hh
  have hha (s : Real) (hs : |s| ≤ a) : h s ≤ h a := by
    apply Real.sqrt_le_sqrt
    have := abs_le.mp hs
    nlinarith [sq_nonneg (a - s), sq_nonneg (a + s)]
  let O : Set (Real × Real) := {p | |p.1| < a ∧ h p.1 < b + p.2 ∧ b + p.2 < r}
  have hO : IsOpen O :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt (hh.continuous.comp continuous_fst) (continuous_const.add continuous_snd)).inter
        (isOpen_lt (continuous_const.add continuous_snd) continuous_const))
  have htrace (s : Real) (hs : s ∈ tsupport q) (u : Real) (hu : u ∈ Icc (0 : Real) 1) :
      (s, u * q s) ∈ O := by
    have hsa : |s| < a := (hsc s hs).trans_lt hca
    have hhs := hha s hsa.le
    have hneg : h s + ε - b < 0 := by linarith
    have hχ := χ.nonneg (x := s)
    have hχ1 := χ.le_one (x := s)
    have hc0 : 0 ≤ u * χ s := mul_nonneg hu.1 hχ
    have hc1 : u * χ s ≤ 1 := by nlinarith [hu.1, hu.2]
    have hlo := mul_le_mul_of_nonpos_right hc1 hneg.le
    have hhi := mul_nonpos_of_nonneg_of_nonpos hc0 hneg.le
    change |s| < a ∧ h s < b + u * (χ s * (h s + ε - b)) ∧
      b + u * (χ s * (h s + ε - b)) < r
    simp only [← mul_assoc]
    exact ⟨hsa, by constructor <;> linarith⟩
  obtain ⟨J, hJ, hJO, G, cvQ, atp, zCP, _⟩ :=
    Rounding.mp4 q hq hqc hO htrace
  let C := zCN b
  let F := (C.trans G).trans C.symm
  let K := C.symm '' J
  have hK : Qh K := hJ.image C.symm.continuous
  have hKO : K ⊆ {x | x ∈ aiU r ∧ h (x 1) < x 0} := by
    rintro _ ⟨p, hp, rfl⟩
    have hh := hJO hp
    change |p.1| < a ∧ h p.1 < b + p.2 ∧ b + p.2 < r at hh
    change ((|b + p.2| < r ∧ |p.1| < r) ∧ h p.1 < b + p.2)
    have hp0 : 0 < b + p.2 := (Real.sqrt_pos.mpr (by positivity)).trans hh.2.1
    exact ⟨⟨by simpa only [abs_of_pos hp0] using hh.2.2,
      hh.1.trans (hapos.trans (hab.trans hbr))⟩, hh.2.1⟩
  have hfix (x : E2) (hx : x ∉ K) : F x = x := by
    have hn : C x ∉ J := fun h => hx ⟨C x, h, C.symm_apply_apply x⟩
    change C.symm (G (C x)) = x
    rw [atp _ hn, C.symm_apply_apply]
  have fO (x : E2) : F x 1 = x 1 := by
    change (G (C x)).1 = x 1
    rw [cvQ]
    rfl
  refine ⟨K, hK, hKO, F, hfix, fO, ?_⟩
  intro x hx a1i bn4
  have hχx : χ (x 1) = 1 := χ.one_of_mem_closedBall (by
    simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx)
  have acR : G (x 1, h (x 1) - b) = (x 1, h (x 1) - b) := by
    apply atp
    intro hm
    have hh := (hJO hm).2.1
    change h (x 1) < b + (h (x 1) - b) at hh
    linarith
  have hm := (fqV G.toHomeomorph cvQ hJ atp (x 1)).monotone
  have hlo := hm (show h (x 1) - b ≤ x 0 - b by linarith)
  have hhi := hm (show x 0 - b ≤ 0 by linarith)
  change (G (x 1, h (x 1) - b)).2 ≤ (G (x 1, x 0 - b)).2 at hlo
  change (G (x 1, x 0 - b)).2 ≤ (G (x 1, 0)).2 at hhi
  rw [acR] at hlo
  rw [zCP] at hhi
  change h (x 1) - b ≤ (G (x 1, x 0 - b)).2 at hlo
  change (G (x 1, x 0 - b)).2 ≤ q (x 1) at hhi
  have hFx : F x 0 = b + (G (x 1, x 0 - b)).2 := rfl
  have hbounds : h (x 1) ≤ F x 0 ∧ F x 0 ≤ h (x 1) + ε := by
    dsimp [q] at hhi
    rw [hχx, one_mul] at hhi
    rw [hFx]
    constructor <;> linarith
  refine ⟨?_, hbounds.1⟩
  have heq : F x = WithLp.toLp 2 ![h (x 1) + (F x 0 - h (x 1)), x 1] := by
    ext i
    fin_cases i
    · simp
    · exact fO x
  rw [heq]
  exact ad6 _ _ (hx.trans hρa.le) ⟨by linarith [hbounds.1], by linarith [hbounds.2]⟩
private def cDh : Qi (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![-x 0, x 1]
  invFun x := WithLp.toLp 2 ![-x 0, x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.neg
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
private theorem zCQ
    {t a : Real} (ht : 0 < t) (x : E2) (hy : |x 1| ≤ a)
    (hx : |x 0| ≤ Real.sqrt (t + (x 1)^2)) :
    x ∈ ((fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-a) a ×ˢ Icc 0 1)) := by
  let d := Real.sqrt (t + (x 1)^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hratio : |x 0 / d| ≤ 1 := by
    rw [abs_div, abs_of_pos hd]
    exact (div_le_one hd).mpr hx
  have hq : (x 0 / d + 1) / 2 ∈ Icc (0 : Real) 1 := by
    have h := abs_le.mp hratio
    constructor <;> linarith [h.1, h.2]
  refine ⟨(x 1, (x 0 / d + 1) / 2), ⟨abs_le.mp hy, hq⟩, ?_⟩
  ext i
  fin_cases i
  · change (2 * ((x 0 / d + 1) / 2) - 1) * d = x 0
    field_simp
    ring
  · rfl
theorem qrw
    {r t a ρ : Real} (hr : 0 < r) (ht : 0 < t)
    (hρ : 0 < ρ) (hρa : ρ < a) (har : t + a ^ 2 < r ^ 2)
    (W : Set E2) (hW : IsOpen W)
    (hPW : ((fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-a) a ×ˢ Icc 0 1)) ⊆ W) :
    ∃ K : Set E2, Qh K ∧
      K ⊆ aiU r ∧ Disjoint K {x : E2 | -(x 0)^2 + (x 1)^2 = -t} ∧
      ∃ H : Qi (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x ∉ K, H x = x) ∧
        (∀ x, |x 0| ≤ Real.sqrt (t + (x 1)^2) → H x = x) ∧
        H '' agC ρ ⊆ W := by
  have hpos (s : Real) (hs : s ∈ Icc (-a) a) :
      (WithLp.toLp 2 ![Real.sqrt (t + s ^ 2), s] : E2) ∈ W := by
    apply hPW
    refine ⟨(s, 1), ⟨hs, by norm_num⟩, ?_⟩
    ext i
    fin_cases i <;> norm_num [bcQ, b7o, b2L]
  have hneg (s : Real) (hs : s ∈ Icc (-a) a) :
      (WithLp.toLp 2 ![Real.sqrt (t + s ^ 2), s] : E2) ∈ cDh ⁻¹' W := by
    apply hPW
    refine ⟨(s, 0), ⟨hs, by norm_num⟩, ?_⟩
    change bcQ t (WithLp.toLp 2 ![s, 0]) =
      WithLp.toLp 2 ![-Real.sqrt (t + s ^ 2), s]
    ext i
    fin_cases i <;> norm_num [bcQ, b7o, b2L]
  obtain ⟨Kp, hKp, j6x, Fp, qrx, zCR, zCS⟩ :=
    qrv hr ht hρ hρa har W hW hpos
  obtain ⟨Kn, hKn, zCT, Fn, zCU, afuD, zCV⟩ :=
    qrv hr ht hρ hρa har (cDh ⁻¹' W)
      (hW.preimage cDh.continuous) hneg
  let J := cDh '' Kn
  let K := Kp ∪ J
  let Fm := (cDh.trans Fn).trans cDh
  let H := Fp.trans Fm
  have g8V (x : E2) : cDh (cDh x) = x :=
    cDh.symm_apply_apply x
  have hJ (x : E2) (hx : x ∈ J) :
      x ∈ aiU r ∧ Real.sqrt (t + (x 1)^2) < -x 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    have h := zCT hy
    change (|-y 0| < r ∧ |y 1| < r) ∧ Real.sqrt (t + (y 1)^2) < - -y 0
    simpa only [Set.mem_ofPred_eq, aiU, abs_neg, neg_neg] using h
  have mry (x : E2) (hx : x ∉ J) : Fm x = x := by
    have hn : cDh x ∉ Kn := fun hh => hx ⟨cDh x, hh, g8V x⟩
    change cDh (Fn (cDh x)) = x
    rw [zCU _ hn, g8V]
  have auH (x : E2) (hx : x ∉ K) : H x = x := by
    change Fm (Fp x) = x
    rw [qrx x (fun h => hx (Or.inl h)), mry x (fun h => hx (Or.inr h))]
  have cr4 : K ⊆ aiU r := by
    rintro x (hx | hx)
    · exact (j6x hx).1
    · exact (hJ x hx).1
  have j6y : Disjoint K {x : E2 | -(x 0)^2 + (x 1)^2 = -t} := by
    apply disjoint_left.mpr
    intro x hx heq
    have hs := Real.sq_sqrt (show 0 ≤ t + (x 1)^2 by positivity)
    have hp := Real.sqrt_nonneg (t + (x 1)^2)
    change -(x 0)^2 + (x 1)^2 = -t at heq
    rcases hx with hx | hx
    · have h := (j6x hx).2
      nlinarith
    · have h := (hJ x hx).2
      nlinarith
  have iHO (x : E2) (hx : |x 0| ≤ Real.sqrt (t + (x 1)^2)) : H x = x := by
    apply auH
    rintro (hp | hn)
    · exact (not_lt_of_ge ((le_abs_self _).trans hx)) (j6x hp).2
    · exact (not_lt_of_ge ((neg_le_abs _).trans hx)) (hJ x hn).2
  refine ⟨K, hKp.union (hKn.image cDh.continuous), cr4, j6y,
    H, auH, iHO, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : |x 0| ≤ ρ := hx.1
  have hx1 : |x 1| ≤ ρ := hx.2
  have hroot : 0 ≤ Real.sqrt (t + (x 1)^2) := Real.sqrt_nonneg _
  by_cases hp : Real.sqrt (t + (x 1)^2) ≤ x 0
  · have hcap := zCS x hx1 hp (le_abs_self _ |>.trans hx0)
    have hnot : Fp x ∉ J := by
      intro hh
      have h := (hJ (Fp x) hh).2
      rw [zCR] at h
      linarith [hcap.2]
    change Fm (Fp x) ∈ W
    rw [mry _ hnot]
    exact hcap.1
  · have zCW : Fp x = x := qrx x (fun hh => hp (j6x hh).2.le)
    change Fm (Fp x) ∈ W
    rw [zCW]
    by_cases hn : Real.sqrt (t + (x 1)^2) ≤ -x 0
    · have hy1 : |cDh x 1| ≤ ρ := hx1
      have cN2 : Real.sqrt (t + (cDh x 1)^2) ≤ cDh x 0 := hn
      have cN3 : cDh x 0 ≤ ρ := (neg_le_abs _).trans hx0
      exact (zCV (cDh x) hy1 cN2 cN3).1
    · have hFm : Fm x = x := mry x (fun hh => hn (hJ x hh).2.le)
      rw [hFm]
      apply hPW
      apply zCQ ht x (hx1.trans hρa.le)
      exact abs_le.mpr ⟨by linarith, (not_le.mp hp).le⟩
end Poincare.Manifold.kG.akl.Terminal
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qc Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
theorem qtr
    {ε : Real} (hε : 0 < ε) (T : OpenPartialHomeomorph (S1 × Real) S2)
    (hT : ContMDiffOn Iprod (𝓡 2) ∞ T T.source)
    (hTi : ContMDiffOn (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε) :
    let f := fun p : S1 => T (p, 0)
    ContMDiff (𝓡 1) (𝓡 2) ∞ f ∧ Injective f ∧
      ∀ p, Injective (mfderiv (𝓡 1) (𝓡 2) f p) := by
  let f : S1 -> S2 := fun p => T (p, 0)
  let g : S2 -> S1 := fun p => (T.symm p).1
  have h0 (p : S1) : (p, (0 : Real)) ∈ T.source := by
    rw [hsource]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f := by
    intro p
    exact (hT.contMDiffAt (T.open_source.mem_nhds (h0 p))).comp p
      ((contMDiff_id.prodMk contMDiff_const) p)
  have hgf : g ∘ f = id := by
    funext p
    change (T.symm (T (p, 0))).1 = p
    rw [T.left_inv (h0 p)]
  refine ⟨hf, (fun p q hpq => congrArg Prod.fst (T.injOn (h0 p) (h0 q) hpq)), ?_⟩
  intro p
  have hg : MDifferentiableAt (𝓡 2) (𝓡 1) g (f p) :=
    (contMDiff_fst.contMDiffAt.comp (f p)
      (hTi.contMDiffAt (T.open_target.mem_nhds (T.map_source (h0 p))))).mdifferentiableAt
        (by simp)
  have hd := mfderiv_comp p hg (hf.mdifferentiable (by simp) p)
  rw [hgf, mfderiv_id] at hd
  intro x y hxy
  have h := congrArg (mfderiv (𝓡 2) (𝓡 1) g (f p)) hxy
  have hx := congrArg (fun L => L x) hd
  have hy := congrArg (fun L => L y) hd
  exact hx.trans (h.trans hy.symm)
theorem zHe
    {ε : Real} (hε : 0 < ε) (T : Qb (S1 × Real) S2)
    (hT : Ql Iprod (𝓡 2) ∞ T T.source)
    (hTi : Ql (𝓡 2) Iprod ∞ T.symm T.target)
    (hsource : T.source = univ ×ˢ Ioo (-ε) ε) :
    ∃ e : Qb E2 S2,
      closedBall 0 1 ⊆ e.source ∧
      Ql (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Ql (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      range (fun p : S1 => T (p, 0)) = e '' sphere (0 : E2) 1 ∧
      ∀ p : S1, ∀ t ∈ Ioo (-ε) 0, T (p, t) ∈ e '' ball 0 1 := by
  let C := range (fun p : S1 => T (p, 0))
  obtain ⟨hf, hfi, hfd⟩ := qtr hε T hT hTi hsource
  obtain ⟨e₀, e₁, hs₀, hs₁, he₀, drr, he₁, ckT, hb₀, hb₁, _, hdis, hcover, _⟩ :=
    qts hf hfi hfd
  let N := T '' (univ ×ˢ Ioo (-ε) 0)
  have hNs : univ ×ˢ Ioo (-ε) 0 ⊆ T.source := by
    rw [hsource]
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hε⟩
  have hNc : N ⊆ Cᶜ := by
    rintro y ⟨⟨p, t⟩, ht, rfl⟩ ⟨q, heq⟩
    have h0 : (q, (0 : Real)) ∈ T.source := by
      rw [hsource]
      exact ⟨mem_univ _, by constructor <;> linarith⟩
    have hz := congrArg Prod.snd (T.injOn h0 (hNs ht) heq)
    exact (ne_of_lt ht.2.2) hz.symm
  have lU (e : Qb E2 S2)
      (hb : e '' sphere (0 : E2) 1 = C) : e '' closedBall 0 1 \ C ⊆ e '' ball 0 1 := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
    intro heq
    exact hy (hb ▸ mem_image_of_mem e (mem_sphere_zero_iff_norm.mpr heq))
  have dqw : N ⊆ (e₀ '' ball 0 1) ∪ (e₁ '' ball 0 1) := by
    intro y hy
    have zHs : y ∈ e₀ '' closedBall 0 1 ∪ e₁ '' closedBall 0 1 := hcover ▸ mem_univ y
    rcases zHs with hy₀ | hy₁
    · exact Or.inl (lU e₀ hb₀ ⟨hy₀, hNc hy⟩)
    · exact Or.inr (lU e₁ hb₁ ⟨hy₁, hNc hy⟩)
  let : ConnectedSpace S1 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := E2) (by rw [← Module.finrank_eq_rank]; norm_num) 0 zero_le_one)
  have hN : IsPreconnected N := ((isPreconnected_univ.prod isPreconnected_Ioo).image T
    (T.continuousOn.mono hNs))
  have ho₀ := e₀.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hs₀)
  have ho₁ := e₁.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hs₁)
  rcases hN.subset_or_subset ho₀ ho₁ hdis dqw with hn | hn
  · exact ⟨e₀, hs₀, he₀, drr, hb₀.symm,
      fun p t ht => hn ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
  · exact ⟨e₁, hs₁, he₁, ckT, hb₁.symm,
      fun p t ht => hn ⟨(p, t), ⟨mem_univ _, ht⟩, rfl⟩⟩
end Poincare.Manifold.kG
end
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qp E]
local notation "I" => Icc (-1 : ℝ) 1
theorem fwP.iWz
    {T : azB E} (F : fwP T)
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 3) :
    ∃ P : kmf T s, ∀ x, P.map x = F.map s x.2 := by
  classical
  let B := T.ad3 s ∩ (T.marked 2).space
  have hbase : B = {s.centroid ℝ id} := T.duR hs hcard
  have hF := F.afd s hs hcard
  obtain ⟨K, hK, hKs, _⟩ := hF
  let a : ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ (s.centroid ℝ id)).prod (ContinuousAffineMap.id ℝ ℝ)
  have ha : InjOn a K.space := by
    intro x _ y _ h
    exact congrArg (fun z : E × ℝ => z.2) h
  let L := (K.wY a).afc ha
  have hL : L.faces.Finite := (K.wY a).apx ha hK
  have hLs : L.space = B ×ˢ I := by
    rw [(K.wY a).akX ha, hKs, hbase]
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨rfl, hr⟩
    · rintro ⟨hx, hr⟩
      exact ⟨x.2, hr, Prod.ext hx.symm rfl⟩
  have r8 : fF (Prod.snd : E × ℝ → ℝ)
      (B ×ˢ I) :=
    ⟨L, hL, hLs, L.wY
      (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap⟩
  let g : E × ℝ → E := fun x => F.map s x.2
  have hg : fF g (B ×ˢ I) :=
    (F.afd s hs hcard).comp r8 (fun _ hx => hx.2)
  have hi : InjOn g (B ×ˢ I) := by
    intro x hx y hy he
    apply Prod.ext
    · exact (hbase.subset hx.1).trans (hbase.subset hy.1).symm
    · exact F.injective s hs hcard hx.2 hy.2 he
  have him : g '' (B ×ˢ I) = T.ad3 s := by
    rw [← F.image_eq s hs hcard]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, hx.2, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(s.centroid ℝ id, r), ⟨hbase.symm.subset rfl, hr⟩, rfl⟩
  have agO : ∀ x ∈ B, g (x, 0) = x := by
    intro x hx
    exact (F.central s hs hcard).trans (hbase.subset hx).symm
  have fwL : s.centroid ℝ id ∉ T.ak6 s := by
    intro hx
    have hr := (F.rim s hs hcard 0 (by norm_num)).mp
      ((F.central s hs hcard).symm ▸ hx)
    norm_num at hr
  have fq := T.iWw hs hcard
  refine ⟨⟨g, hg, hi, him, agO, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · intro x hx
    exact iff_of_false
      (fun h => fq.subset ⟨him.subset (mem_image_of_mem g hx), h⟩)
      (fun h => fq.subset ⟨hx.1.1, h⟩)
  · intro x hx
    have hn : x.1 ∉ T.ak6 s ∩ (T.marked 2).space := by
      intro h
      exact fwL ((hbase.subset hx.1) ▸ h.1)
    simpa only [g, hn, false_or] using F.rim s hs hcard x.2 hx.2
  · intro p hp x hx
    exact F.positive s hs hcard p hp x.2 hx.2
  · intro p hp x hx
    exact F.negative s hs hcard p hp x.2 hx.2
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "I" => Icc (-1 : ℝ) 1
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qp E] {T : azB E}
structure abwI (F : fwP T)
    (s : Finset E) where
  endpoint : Bool → E
  distinct : endpoint false ≠ endpoint true
  base : c8 ℝ (T.ad3 s ∩ (T.marked 2).space)
    {endpoint false, endpoint true}
  fwT : T.ak6 s ∩ (T.marked 2).space = {endpoint false, endpoint true}
  fiber : Bool → ℝ → E
  afd : ∀ i, fF (fiber i) I
  injective : ∀ i, InjOn (fiber i) I
  central : ∀ i, fiber i 0 = endpoint i
  image_subset : ∀ i, fiber i '' I ⊆ T.ak6 s
  disjoint : Disjoint (fiber false '' I) (fiber true '' I)
  positive : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : E) ∈ s → ∀ r ∈ I, 0 ≤ T.height p (fiber i r) ↔ 0 ≤ r
  negative : ∀ i, ∀ p : (T.marked 2).vertices,
    (p : E) ∈ s → ∀ r ∈ I, T.height p (fiber i r) ≤ 0 ↔ r ≤ 0
  coface : ∀ t ∈ (T.marked 2).faces, t.card = 3 → s ⊆ t →
    ∃ i, endpoint i = t.centroid ℝ id ∧ EqOn (fiber i) (F.map t) I
  boundary : s ∈ (T.marked 1).faces → ∃ i, endpoint i = s.centroid ℝ id ∧
    fiber i '' I = T.ad3 s ∩ (T.marked 1).space
private theorem iWN
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) {x y : E} (hxy : x ≠ y)
    (hx : x ∈ T.ak6 s ∩ (T.marked 2).space)
    (hy : y ∈ T.ak6 s ∩ (T.marked 2).space) :
    c8 ℝ (T.ad3 s ∩ (T.marked 2).space) {x, y} ∧
      T.ak6 s ∩ (T.marked 2).space = {x, y} := by
  obtain ⟨a, z, _, hB, hQ⟩ := T.gbp hs hcard
  have hx' := hQ.subset hx
  have hy' := hQ.subset hy
  have he : ({x, y} : Set E) = {a, z} := by
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact False.elim (hxy rfl)
    · rfl
    · exact pair_comm _ _
    · exact False.elim (hxy rfl)
  exact ⟨he.symm ▸ hB, hQ.trans he.symm⟩
theorem fwP.iWJ
    (F : fwP T)
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) : Nonempty (abwI F s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  have htri {t : Finset E} (_ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) : T.ad3 t ⊆ T.ak6 s := by
    apply T.eiS hs
    refine hst.ssubset_of_ne ?_
    intro he
    have hc := congrArg Finset.card he
    omega
  have hcenter {t : Finset E} (ht : t ∈ (T.marked 2).faces)
      (htc : t.card = 3) (hst : s ⊆ t) :
      t.centroid ℝ id ∈ T.ak6 s ∩ (T.marked 2).space := by
    have hx := (T.duR ht htc).symm.subset
      (show t.centroid ℝ id ∈ ({t.centroid ℝ id} : Set E) from rfl)
    exact ⟨htri ht htc hst hx.1, hx.2⟩
  by_cases hsB : s ∈ (T.marked 1).faces
  · obtain ⟨t, ht, hst, htc, hunique⟩ := T.iWO hs hcard
      ((T.iWv hs).mp hsB)
    obtain ⟨B, hB, hiB, cUu, h0B, cAe, gbq⟩ :=
      T.iWH hs hcard hsB
    have hcs : s.centroid ℝ id ∈
        (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space :=
      (T.duT hs hcard hsB).symm.subset rfl
    have iWP : s.centroid ℝ id ∈ T.ak6 s ∩ (T.marked 2).space :=
      ⟨Or.inr ⟨hcs.1.1.1, hcs.2⟩, hcs.1.2⟩
    have hne : s.centroid ℝ id ≠ t.centroid ℝ id := by
      intro he
      have heq : (⟨s, hs⟩ : (T.marked 2).faces) = ⟨t, ht⟩ :=
        (T.marked 2).aGt he
      have hc := congrArg (fun a : (T.marked 2).faces ↦ a.val.card) heq
      change s.card = t.card at hc
      omega
    obtain ⟨hbase, lW⟩ := iWN hs hcard hne
      iWP (hcenter ht htc hst)
    let a : Bool → E :=
      fun i ↦ if i then t.centroid ℝ id else s.centroid ℝ id
    let g : Bool → ℝ → E := fun i ↦ if i then F.map t else B
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact hB
      · exact F.afd t ht htc
    · intro i
      cases i
      · exact hiB
      · exact F.injective t ht htc
    · intro i
      cases i
      · exact h0B
      · exact F.central t ht htc
    · intro i
      cases i
      · intro x hx
        have hxB := cUu.subset hx
        exact Or.inr ⟨hxB.1.1, hxB.2⟩
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
    · change Disjoint (B '' I) (F.map t '' I)
      rw [cUu, F.image_eq t ht htc]
      exact disjoint_left.mpr (fun _ hx hy ↦
        (T.iWw ht htc).subset ⟨hy, hx.2⟩)
    · intro i p hp r hr
      cases i
      · exact cAe p hp r hr
      · exact F.positive t ht htc p (hst hp) r hr
    · intro i p hp r hr
      cases i
      · exact gbq p hp r hr
      · exact F.negative t ht htc p (hst hp) r hr
    · intro u hu huc hsu
      have he := hunique u hu hsu huc
      subst u
      exact ⟨true, rfl, fun _ _ ↦ rfl⟩
    · intro _
      exact ⟨false, rfl, cUu⟩
  · have hsQ : s ∉ (T.marked 3).faces :=
      fun h ↦ hsB ((T.iWv hs).mpr h)
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, k9⟩ :=
      T.iWQ hs hcard hsQ
    have hne : t.centroid ℝ id ≠ u.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 2).faces) = ⟨u, hu⟩ :=
        (T.marked 2).aGt he
      exact htu (congrArg Subtype.val heq)
    obtain ⟨hbase, lW⟩ := iWN hs hcard hne
      (hcenter ht htc hst) (hcenter hu huc hsu)
    have iWR : t ∪ u ∉ (T.marked 2).faces := by
      intro n8
      have aq1 := T.gWv n8
      have het : t = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      have heu : u = t ∪ u :=
        Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact htu (het.trans heu.symm)
    have hdis : Disjoint (T.ad3 t) (T.ad3 u) := by
      apply disjoint_iff_inter_eq_empty.mpr
      rw [T.duU]
      apply T.m1m
        (((T.marked 2).nonempty_of_mem_faces ht).mono Finset.subset_union_left) ?_ iWR
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (T.marked 2).ala ht hx
      · exact (T.marked 2).ala hu hx
    let a : Bool → E :=
      fun i ↦ if i then u.centroid ℝ id else t.centroid ℝ id
    let g : Bool → ℝ → E := fun i ↦ if i then F.map u else F.map t
    refine ⟨⟨a, hne, hbase, lW, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i
      cases i
      · exact F.afd t ht htc
      · exact F.afd u hu huc
    · intro i
      cases i
      · exact F.injective t ht htc
      · exact F.injective u hu huc
    · intro i
      cases i
      · exact F.central t ht htc
      · exact F.central u hu huc
    · intro i
      cases i
      · exact (F.image_eq t ht htc).subset.trans (htri ht htc hst)
      · exact (F.image_eq u hu huc).subset.trans (htri hu huc hsu)
    · change Disjoint (F.map t '' I) (F.map u '' I)
      rwa [F.image_eq t ht htc, F.image_eq u hu huc]
    · intro i p hp r hr
      cases i
      · exact F.positive t ht htc p (hst hp) r hr
      · exact F.positive u hu huc p (hsu hp) r hr
    · intro i p hp r hr
      cases i
      · exact F.negative t ht htc p (hst hp) r hr
      · exact F.negative u hu huc p (hsu hp) r hr
    · intro v hv hvc hsv
      rcases k9 v hv hsv hvc with rfl | rfl
      · exact ⟨false, rfl, fun _ _ ↦ rfl⟩
      · exact ⟨true, rfl, fun _ _ ↦ rfl⟩
    · exact fun h ↦ False.elim (hsB h)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.rgw
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (x : X) (hx : x ∈ Y) :
    ∃ B : Qb X V3, x ∈ B.source ∧ B.source ⊆ Y ∧
      (∀ i, (e i).symm.trans B ∈ jz V3) ∧
      (Disjoint B.source F ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧
        (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        ∀ y ∈ B.source, y ∈ F ↔ ell (B y) = 0) := by
  by_cases hxf : x ∈ frontier N
  · obtain ⟨ell, v, C, hv, hxC, _, lV, kH⟩ := hN.halfspace x hxf
    let B := C.restrOpen Y hY
    have hnonzero : ell.toAffineMap.linear ≠ 0 := by
      intro hz
      have heq : ell.contLinear v = 0 := congrArg (fun a : V3 →ₗ[ℝ] ℝ => a v) hz
      rw [hv] at heq
      norm_num at heq
    have cW := C.aN7 ell hnonzero kH
    refine ⟨B, ⟨hxC, hx⟩, fun _ hy => hy.2, ?_,
      Or.inr ⟨ell, v, hv, fun y hy => kH y hy.1, ?_⟩⟩
    · intro i
      apply (amL _).mpr
      exact ((amL _).mp (lV i)).mono
        ((e i).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
    · intro y hy
      rw [← j8, mem_inter_iff, and_iff_right hy.2]
      exact (cW.apply_mem_iff hy.1).symm
  · obtain ⟨i, hi⟩ := hN.cover x
    let B := (e i).restrOpen (Y ∩ (frontier N)ᶜ) (hY.inter isClosed_frontier.isOpen_compl)
    refine ⟨B, ⟨hi, hx, hxf⟩, fun _ hy => hy.2.1, ?_, Or.inl ?_⟩
    · intro j
      apply (amL _).mpr
      exact ((amL _).mp (hN.compatible j i)).mono
        ((e j).symm.trans B).open_source (fun _ hy => ⟨hy.1, hy.2.1⟩)
    · exact disjoint_left.mpr fun y hy hyF => hy.2.2 (j8.symm.subset hyF).2
theorem j3.abBk
    {E X ι κ : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qp E] [Qa X] [Finite κ]
    {e : ι → Qb X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hfY : MapsTo f K.space Y)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ B : Qb X V3,
        B.source ⊆ Y ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        MapsTo f (R.jZ p).space B.source ∧
        (R.jZ p).n9 (B ∘ f) ∧
        (Disjoint B.source F ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧
          (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
          ∀ y ∈ B.source, y ∈ F ↔ ell (B y) = 0) := by
  classical
  choose B hpoint hBY lV ayi using fun x : K.space =>
    hN.rgw hY j8 (f x) (hfY x.property)
  obtain ⟨R, L, hR, hRK, hL, ac6⟩ :=
    hf.egu K hK B lV hpoint J hJ hJK
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  obtain ⟨x, hsource, q7⟩ := ac6 p hp
  exact ⟨B x, hBY x, lV x, hsource, q7, ayi x⟩
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCc
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [Qp E] [Qa X]
    (e : ι → Qb X V3)
    (K : SimplicialComplex ℝ E) (g : E → X) (N : Set X)
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)))
    (p : E) (hp : p ∈ K.vertices) (hpN : g p ∈ frontier N) :
    ∃ (C : Qb X V3) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      ell.contLinear n = 1 ∧
      (∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)) ∧
      ∀ t ∈ K.faces, p ∈ t →
        MapsTo g (convexHull ℝ (t : Set E)) (frontier N) →
        ∃ A : E →ᴬ[ℝ] V3,
          EqOn (C ∘ g) A (convexHull ℝ (t : Set E)) ∧
          ∀ z ∈ convexHull ℝ (t : Set E), ell (A z) = 0 := by
  obtain ⟨C, lV, hsource, aWW, kH⟩ := ac6 p hp
  have hps : p ∈ (K.jZ p).space := by
    apply (K.jZ p).convexHull_subset_space (s := {p})
    · exact ⟨K.mem_vertices.mp hp, by simpa using K.mem_vertices.mp hp⟩
    · exact subset_convexHull ℝ _ (by simp)
  have hnot : ¬ C.source ⊆ N := by
    intro hCN
    have hpi : g p ∈ interior N := interior_mono hCN (C.open_source.interior_eq.symm ▸ hsource hps)
    exact hpN.2 hpi
  obtain ⟨ell, n, hn, kH⟩ := kH.resolve_left hnot
  refine ⟨C, ell, n, lV, hsource, aWW, hn, kH, ?_⟩
  intro t ht hpt cW
  have bcP : t ∈ (K.jZ p).faces :=
    ⟨ht, by simpa only [Finset.insert_eq_of_mem hpt] using ht⟩
  obtain ⟨A, hA⟩ := aWW t bcP
  refine ⟨A, hA, ?_⟩
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : ell.contLinear n = 0 := congrArg (fun L : V3 →ₗ[ℝ] ℝ => L n) he
    rw [hn] at hz
    norm_num at hz
  have hf := C.aN7 ell hell kH
  intro z hz
  rw [← hA hz]
  exact (hf.apply_mem_iff (hsource ((K.jZ p).convexHull_subset_space bcP hz))).mpr
    (cW hz)
theorem rgP
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [Qp E] [Qa X]
    (e : ι → Qb X V3)
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K) (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g A.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ C : Qb X V3,
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)))
    (p : E) (hp : p ∈ A.vertices) :
    ∃ (C : Qb X V3) (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
      (∀ i, (e i).symm.trans C ∈ jz V3) ∧
      MapsTo g (A.jZ p).space C.source ∧
      (A.jZ p).n9 (C ∘ g) ∧
      InjOn (C ∘ g) (A.jZ p).space ∧
      ell.contLinear n = 1 ∧
      (∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y)) ∧
      ∀ z ∈ (A.jZ p).space, ell (C (g z)) = 0 := by
  have hpK : p ∈ K.vertices := K.mem_vertices.mpr (hAK (A.mem_vertices.mp hp))
  obtain ⟨C, ell, n, lV, hsource, aWW, hn, kH, _⟩ :=
    abCc e K g N ac6 p hpK
      (cW (A.vertices_subset_space hp))
  have cB1 : A.jZ p ≤ K.jZ p := fun _ hs => ⟨hAK hs.1, hAK hs.2⟩
  have m2W : A.jZ p ≤ A := fun _ hs => hs.1
  have cSz : MapsTo g (A.jZ p).space C.source :=
    fun _ hz => hsource (Geometry.SimplicialComplex.zV cB1 hz)
  have hiA : InjOn (C ∘ g) (A.jZ p).space := by
    intro x hx y hy he
    exact hgi (Geometry.SimplicialComplex.zV (m2W.trans hAK) hx)
      (Geometry.SimplicialComplex.zV (m2W.trans hAK) hy)
      (C.injOn (cSz hx) (cSz hy) he)
  refine ⟨C, ell, n, lV, cSz, fun t ht => aWW t (cB1 ht), hiA, hn, kH, ?_⟩
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : ell.contLinear n = 0 := congrArg (fun L : V3 →ₗ[ℝ] ℝ => L n) he
    rw [hn] at hz
    norm_num at hz
  have hf := C.aN7 ell hell kH
  intro z hz
  exact (hf.apply_mem_iff (cSz hz)).mpr
    (cW (Geometry.SimplicialComplex.zV m2W hz))
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E F X : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qg ℝ F]
  [FiniteDimensional ℝ F] [Qa X]
theorem abB6
    (b : Module.Basis (Fin 3) ℝ F)
    (H J : Qb X F)
    (hPL : H.symm.trans J ∈ jz F)
    (N : Set X) (ell m : F →ᴬ[ℝ] ℝ) (n n' : F)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (hH : ∀ y ∈ H.source, y ∈ N ↔ 0 ≤ ell (H y))
    (hJ : ∀ y ∈ J.source, y ∈ N ↔ 0 ≤ m (J y))
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (g : E → X) (hi : InjOn g (convexHull ℝ (range p)))
    (hgH : MapsTo g (convexHull ℝ (range p)) H.source)
    (hgJ : MapsTo g (convexHull ℝ (range p)) J.source)
    (hgN : MapsTo g (convexHull ℝ (range p)) (frontier N))
    (A D : E →ᴬ[ℝ] F)
    (hA : EqOn (H ∘ g) A (convexHull ℝ (range p)))
    (hD : EqOn (J ∘ g) D (convexHull ℝ (range p)))
    (kmZ km0 : LocallyConstant (convexHull ℝ (range p)) buv)
    (apo : ∀ z : convexHull ℝ (range p),
      (km0 z).val =
        aIV (H.symm.trans J) hPL
          ⟨H (g z), H.map_source (hgH z.property), by
            change H.symm (H (g z)) ∈ J.source
            rw [H.left_inv (hgH z.property)]
            exact hgJ z.property⟩ * (kmZ z).val) :
    ∀ z w : convexHull ℝ (range p),
      (kmZ z).val *
          SignType.sign (b.det ![A (p 1) - A (p 0), A (p 2) - A (p 0), n]) =
        (km0 w).val *
          SignType.sign (b.det ![D (p 1) - D (p 0), D (p 2) - D (p 0), n']) := by
  have himage : convexHull ℝ (range (A ∘ p)) = A '' convexHull ℝ (range p) := by
    simpa only [range_comp, ContinuousAffineMap.coe_toAffineMap] using
      (A.toAffineMap.image_convexHull (range p)).symm
  obtain ⟨y, hy⟩ := (range_nonempty (A ∘ p)).convexHull.intrinsicInterior
    (convex_convexHull ℝ _)
  obtain ⟨q, hq, hAq⟩ := himage ▸ intrinsicInterior_subset hy
  let qT : convexHull ℝ (range p) := ⟨q, hq⟩
  have jU : H (g q) = y := (hA hq).trans hAq
  let x : (H.symm.trans J).source :=
    ⟨H (g q), H.map_source (hgH hq), by
      change H.symm (H (g q)) ∈ J.source
      rw [H.left_inv (hgH hq)]
      exact hgJ hq⟩
  have hs := abB7 b H J hPL N ell m n n'
    hn hn' hH hJ p hp g hi hgH hgJ hgN A D hA hD x (by
      change H (g q) ∈ intrinsicInterior ℝ (convexHull ℝ (range (A ∘ p)))
      rw [jU]
      exact hy)
  have agN := apo qT
  change (km0 qT).val = aIV (H.symm.trans J) hPL x * (kmZ qT).val at agN
  have hsq : aIV (H.symm.trans J) hPL x *
      aIV (H.symm.trans J) hPL x = 1 := by
    have hne := iWe (H.symm.trans J) hPL x
    cases he : aIV (H.symm.trans J) hPL x <;> simp_all
  let : PreconnectedSpace (convexHull ℝ (range p)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_convexHull ℝ (range p)).isPreconnected
  intro z w
  rw [kmZ.apply_eq_of_preconnectedSpace z qT, km0.apply_eq_of_preconnectedSpace w qT]
  rw [agN, ← hs]
  rw [mul_mul_mul_comm, hsq, one_mul]
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qg ℝ F]
  [FiniteDimensional ℝ F]
theorem n9.abCq
    (K : SimplicialComplex ℝ E) (f : E → F)
    (hf : K.n9 f) (hi : InjOn f K.space)
    (hdim : Module.finrank ℝ F = 3)
    (ell : F →ᴬ[ℝ] ℝ) (n o : F) (hn : ell.contLinear n = 1)
    (ho : ell o = 0) (adH : ∀ x ∈ K.space, ell (f x) = 0)
    {s t u : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hu : u ∈ K.faces)
    (hsc : s.card = 2) (htc : t.card = 3) (huc : u.card = 3)
    (hst : s ⊆ t) (hsu : s ⊆ u) (htu : t ≠ u)
    (L : F →ₗ[ℝ] ℝ) (hzero : ∀ x ∈ s, L (f x - o) = 0)
    (v : E) (hv : v ∈ K.space) (hvL : L (f v - o) ≠ 0) :
    (L (f (t.centroid ℝ id) - o) < 0 ∧ 0 < L (f (u.centroid ℝ id) - o)) ∨
      (0 < L (f (t.centroid ℝ id) - o) ∧ L (f (u.centroid ℝ id) - o) < 0) := by
  obtain ⟨P, _, hon, hPi, nMH⟩ := abCo ell n o hn ho
  have dgn : Module.finrank ℝ (LinearMap.ker ell.toAffineMap.linear) = 2 := by omega
  let q := P ∘ f
  have hq : K.n9 q := hf.postcomp P
  have hqi : InjOn q K.space := by
    intro x hx y hy he
    exact hi hx hy (hPi (adH x hx) (adH y hy) he)
  let L' : LinearMap.ker ell.toAffineMap.linear →ₗ[ℝ] ℝ :=
    L.comp (LinearMap.ker ell.toAffineMap.linear).subtype
  have heval (x : E) (hx : x ∈ K.space) : L' (q x) = L (f x - o) := by
    change L (P (f x)) = L (f x - o)
    rw [hon _ (adH x hx)]
  have hL : L'.toAffineMap.linear ≠ 0 := by
    intro he
    have hz : L' (q v) = 0 := congrArg (fun M : LinearMap.ker ell.toAffineMap.linear →ₗ[ℝ] ℝ => M (q v)) he
    exact hvL ((heval v hv).symm.trans hz)
  have hsign := hq.cWc hqi hs ht hu
    (hsc.trans dgn.symm) (by omega) (by omega) hst hsu htu L'.toAffineMap hL
    (by intro x hx; exact (heval x (K.subset_space hs hx)).trans (hzero x hx))
  change (L' (q (t.centroid ℝ id)) < 0 ∧ 0 < L' (q (u.centroid ℝ id))) ∨
    (0 < L' (q (t.centroid ℝ id)) ∧ L' (q (u.centroid ℝ id)) < 0) at hsign
  rw [heval _ (K.convexHull_subset_space ht
    (t.centroid_mem_convexHull (K.nonempty_of_mem_faces ht))),
    heval _ (K.convexHull_subset_space hu
      (u.centroid_mem_convexHull (K.nonempty_of_mem_faces hu)))] at hsign
  exact hsign
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Set
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E]
theorem abDx
    (B T J Q : ℕ → Set E) (n : ℕ) {F₀ F₁ : Set E}
    (hB : ∀ i ≤ n, c8 ((ℝ × ℝ) × ℝ) (B i) (T i))
    (hJ : ∀ i < n, c8 (ℝ × ℝ) (J i) (Q i))
    (kS : ∀ i < n, B i ∩ B (i + 1) = J i)
    (fq : ∀ i < n, J i ⊆ T i ∧ J i ⊆ T (i + 1))
    (acH : ∀ i ≤ n, ∀ j ≤ n, i + 1 < j → Disjoint (B i) (B j))
    (eiD : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (J i) (J j))
    (hF₀ : F₀ ⊆ T 0) (hF₁ : F₁ ⊆ T n)
    (f7W : F₀.Nonempty) (hne₁ : F₁.Nonempty)
    (kO : ∀ i < n, Disjoint F₀ (J i) ∧ Disjoint F₁ (J i)) :
    c8 ((ℝ × ℝ) × ℝ) (⋃ i ≤ n, B i)
      ((⋃ i ≤ n, T i) \ ⋃ i < n, J i \ Q i) ∧
      F₀ ⊆ ((⋃ i ≤ n, T i) \ ⋃ i < n, J i \ Q i) ∧
      F₁ ⊆ ((⋃ i ≤ n, T i) \ ⋃ i < n, J i \ Q i) := by
  let C : ℕ → Set E := fun k => ⋃ i ≤ k, B i
  let U : ℕ → Set E := fun k => ⋃ i < k, J i \ Q i
  let S : ℕ → Set E := fun k => (⋃ i ≤ k, T i) \ U k
  have fO (k : ℕ) (hk : k ≤ n) : F₀ ⊆ S k := by
    intro x hx
    refine ⟨mem_iUnion₂.mpr ⟨0, Nat.zero_le k, hF₀ hx⟩, ?_⟩
    intro hxU
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
    exact disjoint_left.mp (kO i (hi.trans_le hk)).1 hx hxi.1
  have hlast : F₁ ⊆ S n := by
    intro x hx
    refine ⟨mem_iUnion₂.mpr ⟨n, le_rfl, hF₁ hx⟩, ?_⟩
    intro hxU
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
    exact disjoint_left.mp (kO i hi).2 hx hxi.1
  have hprefix : ∀ k, k ≤ n → c8 ((ℝ × ℝ) × ℝ) (C k) (S k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa [C, S, U] using hB 0 hk
    | succ k ih =>
      intro hk
      have hkn : k < n := by omega
      have hk' : k ≤ n := by omega
      have hold := ih hk'
      have hnew := hB (k + 1) hk
      have aox := hJ k hkn
      have abDy : J k ⊆ S k := by
        intro x hx
        refine ⟨mem_iUnion₂.mpr ⟨k, le_rfl, (fq k hkn).1 hx⟩, ?_⟩
        intro hxU
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
        exact disjoint_left.mp
          (eiD i (hi.trans hkn) k hkn (Nat.ne_of_lt hi)) hxi.1 hx
      have bcj : C k ∩ B (k + 1) = J k := by
        apply Subset.antisymm
        · rintro x ⟨hx, aUm⟩
          obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          by_cases hik : i = k
          · exact (kS k hkn).subset ⟨hik ▸ hxi, aUm⟩
          · exact False.elim (disjoint_left.mp
              (acH i (hi.trans hk') (k + 1) hk (by omega)) hxi aUm)
        · intro x hx
          have hi := (kS k hkn).symm.subset hx
          exact ⟨mem_iUnion₂.mpr ⟨k, le_rfl, hi.1⟩, hi.2⟩
      have abDz : (S k \ J k).Nonempty := by
        obtain ⟨x, hx⟩ := f7W
        exact ⟨x, fO k hk' hx,
          fun hxJ => disjoint_left.mp (kO k hkn).1 hx hxJ⟩
      have abDA : (T (k + 1) \ J k).Nonempty := by
        by_cases hnext : k + 1 < n
        · obtain ⟨x, hx, _⟩ := (hJ (k + 1) hnext).sdiff_nonempty
          refine ⟨x, (fq (k + 1) hnext).1 hx, ?_⟩
          exact fun hxJ => disjoint_left.mp
            (eiD k hkn (k + 1) hnext (by omega)) hxJ hx
        · have iIl : k + 1 = n := by omega
          obtain ⟨x, hx⟩ := hne₁
          refine ⟨x, ?_, fun hxJ => disjoint_left.mp (kO k hkn).2 hx hxJ⟩
          rw [iIl]
          exact hF₁ hx
      have abDB (x : E) (hx : x ∈ T (k + 1)) : x ∉ U k := by
        intro hxU
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
        have hin : i < n := hi.trans hkn
        have f63 : x ∈ B i :=
          (hB i hin.le).1 ((fq i hin).1 hxi.1)
        exact disjoint_left.mp
          (acH i hin.le (k + 1) hk (by omega)) f63 (hnew.1 hx)
      have abDC : C (k + 1) = C k ∪ B (k + 1) := biUnion_le_succ B k
      have abDD : S (k + 1) =
          (S k \ (J k \ Q k)) ∪ (T (k + 1) \ (J k \ Q k)) := by
        have hU : U (k + 1) = U k ∪ (J k \ Q k) :=
          biUnion_lt_succ (fun i => J i \ Q i) k
        dsimp only [S]
        rw [biUnion_le_succ, hU]
        ext x
        have hx := abDB x
        simp only [mem_sdiff, mem_union]
        tauto
      rw [abDC, abDD]
      exact hold.f7j hnew aox abDy
        (fq k hkn).2 abDz abDA bcj
  exact ⟨hprefix n le_rfl, fO n le_rfl, hlast⟩
end Set
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abC7
    {E X : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qp E] [Qa X]
    (K D : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype D.faces]
    (hDK : D ≤ K) {R : Set X} (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    {p : E} (hp : p ∈ D.vertices)
    (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (cW : ∀ z ∈ (K.jZ p).space,
      (g z : X) ∈ frontier R ↔ z ∈ D.space)
    (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (hv : ell.contLinear v = 1)
    (kF : ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Nonempty (cD2 K D p) := by
  classical
  have hpK : p ∈ K.vertices := hDK hp
  have aJo : p ∈ (K.jZ p).vertices := by
    change {p} ∈ K.faces ∧ insert p {p} ∈ K.faces
    exact ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p)]
      using (show {p} ∈ K.faces from hpK)⟩
  have hpb : (g p : X) ∈ frontier R :=
    (cW p ((K.jZ p).vertices_subset_space aJo)).mpr
      (D.vertices_subset_space hp)
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let H' : R ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) :=
    hg ⟨z, hJs.subset z.property⟩
  have hpJ : p ∈ J.vertices := K.azA.c4S hpK
  have ays : K.m6 {p} = J.jZ p :=
    K.bNp hpK
  have aor : ∀ s ∈ (J.jZ p).faces,
      ∃ t ∈ (K.jZ p).faces,
        convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
    rw [← ays]
    exact fun _ hs => K.bHa hpK hs
  have ab8 : (J.jZ p).space ⊆ (K.jZ p).space := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact (K.jZ p).convexHull_subset_space ht (hst hzs)
  have h := qZi J K.buk
    H' g hg' hpJ hpb B (fun _ hz => hsource (ab8 hz))
    (n8.cVI aor) (Or.inr ⟨ell, v, hv, kF⟩)
  rw [← ays] at h
  obtain ⟨C, A, w, G, hw, hC, hcv, hC0, am5, hball, hG, hGb, hG0⟩ := h
  have rhr : (K.m6 {p}).space ⊆ (K.jZ p).space := by
    rw [ays]
    exact ab8
  have hmarks : (K.m6 {p}).space ∩
      {z | (g z : X) ∈ frontier R} = (D.m6 {p}).space := by
    rw [← K.aQO D hDK {p}]
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      exact ⟨hz, (cW z (rhr hz)).mp hzb⟩
    · rintro ⟨hz, hzD⟩
      exact ⟨hz, (cW z (rhr hz)).mpr hzD⟩
  rw [hmarks] at hball
  refine ⟨⟨C, A, w, G, hw, hC, hcv, hC0, am5, hball, hG, hGb, ?_⟩⟩
  intro x
  rw [hG0 x, ← hmarks]
  exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
end PoincareMT.aY
end
section
open Set Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abxu
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X] [T2Space X]
    {e : ι → Qb X V3}
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {N D S₀ S₁ d₀ r₀ d₁ r₁ : Set E} {h : E → ℝ} {beta : ℝ}
    (hNK : N ⊆ K.space) (hDN : D ⊆ N) (hS₀ : S₀ ⊆ D) (hS₁ : S₁ ⊆ D)
    (e₀ : S₀ ≃ₜ frontier (aqr 1)) (he₀ : e₀.f8)
    (e₁ : S₁ ≃ₜ frontier (aqr 1)) (he₁ : e₁.f8)
    (hball : c8 ((ℝ × ℝ) × ℝ)
      (N ∩ {x | beta ≤ h x})
      ((N ∩ {x | h x = beta}) ∪ (D ∩ {x | beta ≤ h x})))
    (hd₀ : c8 (ℝ × ℝ) d₀ r₀)
    (hd₁ : c8 (ℝ × ℝ) d₁ r₁)
    (hc₀ : (N ∩ {x | beta ≤ h x}) ∩ S₀ = d₀)
    (hc₁ : (N ∩ {x | beta ≤ h x}) ∩ S₁ = d₁)
    (bnG : d₀ ∪ d₁ = D ∩ {x | beta ≤ h x})
    (hr₀ : r₀ = d₀ ∩ {x | h x = beta})
    (hr₁ : r₁ = d₁ ∩ {x | h x = beta})
    (hdisjoint : Disjoint S₀ S₁)
    (de6 : (S₀ \ d₀).Nonempty) (dsg : (S₁ \ d₁).Nonempty) :
    Nonempty (oG e
      (g '' (((S₀ ∪ S₁) ∩ {x | h x ≤ beta}) ∪ (N ∩ {x | h x = beta})))) := by
  have kmx : d₀ ⊆ (N ∩ {x | h x = beta}) ∪ (D ∩ {x | beta ≤ h x}) :=
    fun _ hx => Or.inr (bnG.subset (Or.inl hx))
  have iXq : d₁ ⊆ (N ∩ {x | h x = beta}) ∪ (D ∩ {x | beta ≤ h x}) :=
    fun _ hx => Or.inr (bnG.subset (Or.inr hx))
  obtain ⟨G, hG⟩ := abxx e₀ he₀ e₁ he₁
    hball hd₀ hd₁ hc₀ hc₁ kmx iXq hdisjoint de6 dsg
  have o7 := abvB
    hDN hS₀ hS₁ hc₀ hc₁ bnG hr₀ hr₁
  let H := (Homeomorph.setCongr o7.symm).trans G
  have hH : H.f8 := hG.setCongr o7 rfl
  have hcv : Convex ℝ (aqr 1) := by
    rw [cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage (ci2 1 i)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  obtain ⟨b, hb⟩ := hH.gU5
    (cMf (Or.inl rfl)) hcv
    (c43 (h := 1) (Or.inl rfl)) hdim
  apply eBz K hg hgi _ b hb
  rintro x (⟨hx | hx, _⟩ | hx)
  · exact hNK (hDN (hS₀ hx))
  · exact hNK (hDN (hS₁ hx))
  · exact hNK hx.1
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qa M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.mXs
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j ajg : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : InjOn j K.space) (gaa : e5 t.charts ajg K.space)
    (hfinal : InjOn ajg K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    (hjQ : MapsTo j (convexHull ℝ (face : Set V2)) Q.source)
    {B : Qb s.Carrier V3}
    (hB : ∀ k, (s.charts k).symm.trans B ∈ jz V3)
    (hval : ∀ z, Q z = B (step.projection (step.inclusion z)))
    (hmaps : MapsTo (step.projection ∘ step.inclusion) Q.source B.source)
    {J : SimplicialComplex ℝ V3} {U : K.faces → Set t.Carrier}
    {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (hold : EqOn ajg j K₀.space)
    (hnext : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (hcell : InjOn ((step.projection ∘ step.inclusion) ∘ ajg)
      (convexHull ℝ (old.val : Set V2))) :
    ∃ T : Finset (AffineSubspace ℝ (V2 × V2)),
      (∀ L ∈ T, Module.finrank ℝ L.direction ≤ 1) ∧
      ∀ z : V2 × V2, z.1 ∈ convexHull ℝ (face : Set V2) → z.1 ∉ K₀.space →
        z.2 ∈ convexHull ℝ (old.val : Set V2) →
        step.projection (step.inclusion (ajg z.1)) =
          step.projection (step.inclusion (ajg z.2)) →
        ∃ L ∈ T, z ∈ L := by
  classical
  let p : V2 → s.Carrier := (step.projection ∘ step.inclusion) ∘ ajg
  have hp : e5 s.charts p K.space :=
    gaa.project step.bbv (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  let c5C := K.ayT (face : Set V2)
  let bZC := K.ayT (old.val : Set V2)
  have e3o : c5C.faces.Finite := K.bUR (face : Set V2) hK
  have cbP : bZC.faces.Finite := K.bUR (old.val : Set V2) hK
  have dWP : c5C.space = convexHull ℝ (face : Set V2) :=
    K.fv9 n8
  have fwe : bZC.space = convexHull ℝ (old.val : Set V2) :=
    K.fv9 (hK₀ old.property)
  have iUI : c5C.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX (face : Set V2))
  have iUJ : bZC.space ⊆ K.space :=
    SimplicialComplex.zV (K.ciX (old.val : Set V2))
  have hpi : InjOn p bZC.space := hcell.mono fwe.subset
  let common : Set V3 :=
    (motion.coordinates.map 1 '' motion.source.space \ motion.bQZ.space) ∩
      (motion.targets old).space
  have agh : common ⊆ motion.support.space := by
    intro w hw
    exact ((motion.e3b old).subset hw.2).2
  obtain ⟨T, hT, hcover⟩ :=
    motion.iQM hK hK₀ n8 hsucc hj hQ A hA old hmarked
  obtain ⟨Z, hZ, iMs⟩ :=
    (gaa.restrict_finite c5C e3o iUI).q8L
      c5C e3o bZC cbP (hfinal.mono iUI)
      (hp.restrict_finite bZC cbP iUJ) hpi Q hQ B hB motion.support
      motion.duA motion.cVO motion.gac
      agh T (fun L hL => (hT L hL).2.1)
      (fun w hw => hcover w hw.1.1 hw.1.2 hw.2)
  refine ⟨Z, hZ, ?_⟩
  intro z hx ajL hy hpair
  obtain ⟨hxQ, hyB, heq, _, hsource, hfree, htarget⟩ :=
    motion.iUG hK₀ n8 hsucc hji hjQ hval hmaps
      hold hnext old hx ajL hy hpair
  exact iMs z.1 (dWP.symm.subset hx) z.2 (fwe.symm.subset hy)
    hxQ hyB heq ⟨⟨hsource, hfree⟩, htarget⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [Qd U] [Qg ℝ U]
  [Qd G] [Qg ℝ G] [FiniteDimensional ℝ G]
  [Qp G] [Qa M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.ki5 (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite) [Fintype K.vertices]
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K) [Fintype A.vertices]
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z ↦ (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z ↦ B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (hrank :
      Module.finrank (ZMod 2)
          (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex)) ≤
        Module.finrank (ZMod 2)
          (LinearMap.range
            (apR K.lJ.toPreAbstractSimplicialComplex)) + 1) :
    let B := A.lJ.toPreAbstractSimplicialComplex
    Module.finrank (ZMod 2) (LinearMap.ker (ak5 B)) ≤
        Module.finrank (ZMod 2) (LinearMap.range (apR B)) + 2 ∧
      Module.finrank (ZMod 2) (LinearMap.ker (apR B).dualMap) ≤
        Module.finrank (ZMod 2) (LinearMap.range (ak5 B).dualMap) + 2 ∧
      Module.finrank (ZMod 2)
        (Submodule.Subquotient (LinearMap.ker (apR B).dualMap)
          (LinearMap.range (ak5 B).dualMap)) ≤ 2 := by
  classical
  let KL := K.lJ.toPreAbstractSimplicialComplex
  let AL := A.lJ.toPreAbstractSimplicialComplex
  have fq (z : G) (hz : z ∈ K.space) :
      (g z : st.Carrier) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hpure := PoincareMT.aY.gQW
    K hK J g hg ac6
  let : ConnectedSpace N := st.q05 hDN a H ha
  let : ConnectedSpace K.space := J.connectedSpace_iff.mp inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have u6 := K.bns hK hconn
  have cVG := q03
    K hK A hAK kL hN J F g hJF hg hAs hpure ac6 hconn
  have k9 := q7G
    K hK A hAK kL hN J F g hJF hg hAs hpure ac6
  have awY := PoincareMT.aY.dtL
    K A hK hAK hN.frontier_subset J g hg fq ac6
  have f9Y (q : Edge AL) : (azV AL q).card = 2 := by
    rw [A.cwO q]
    let s : Finset G := q.val.map (Function.Embedding.subtype _)
    have hs : s ∈ A.faces := q.property.1
    have hsc : s.card = 2 := by
      simpa only [s, Finset.card_map] using q.property.2
    have ace : (A.aaQ s).vertices.ncard =
        {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
      simpa only [hsc] using A.a7d s
    exact ace.symm.trans (awY.2.1 s hs hsc)
  have huN := st.gTz hN hDN hNR hu hfu
  have huA : F (st.af8 u) ∈ A.space :=
    hAs.symm ▸ mem_image_of_mem F huN
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp huA
  obtain ⟨t, ht, _, htc⟩ := awY.1 s hs
  let tg : Triangle A.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
  let tv : Triangle AL := (A.aFD 3).symm tg
  have hbound := K.q7H A hAK k9 cVG f9Y tv
  have htop : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AL).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (apR AL)) :=
    (PoincareMT.aY.q7I
      K A hK hAK hN.frontier_subset J g hg fq ac6).finrank_eq.symm
  have mWZ := (PoincareMT.aY.q7J
    K A hK hAK kL hN.frontier_subset J g hg fq ac6).2.2.2
  have hcount : 2 * Nat.card K.vertices + 2 * Nat.card (Triangle KL) +
      Nat.card (Edge AL) = 2 * Nat.card (Edge KL) + 2 * Nat.card (bgo KL) +
        Nat.card A.vertices + Nat.card (Triangle AL) := by
    rw [Nat.card_congr (K.aFD 3), Nat.card_congr (A.aFD 2),
      Nat.card_congr (K.aFD 2), Nat.card_congr (K.aFD 4),
      Nat.card_congr (A.aFD 3)]
    exact mWZ
  have ehU : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AL)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (apR AL)) + 2 := by
    simpa using K.lJ.abf2
      A.lJ 1 u6 hrank htop hbound hcount
  exact ⟨ehU, q7E AL 2 ehU,
    abf4 AL 2 ehU⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO PoincareMT.aY.dO.afx
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
theorem ehS (x : V1) :
    x ∈ sphere (0 : V1) 1 ↔ ∃ b : Bool, x = endpoint b := by
  constructor
  · intro hx
    have hc : x = fun _ ↦ x 0 := funext fun i ↦ congrArg x (Subsingleton.elim i 0)
    have hn : |x 0| = 1 := by
      have hn := mem_sphere_zero_iff_norm.mp hx
      rw [hc, pi_norm_const, Real.norm_eq_abs] at hn
      exact hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn with hp | hn
    · refine ⟨true, funext fun i ↦ ?_⟩
      exact (congrFun hc i).trans hp
    · refine ⟨false, funext fun i ↦ ?_⟩
      exact (congrFun hc i).trans hn
  · rintro ⟨b, rfl⟩
    exact aOb b
theorem q7h {X : Type*} (g : (V1 × V2) → X)
    (hinj : ∀ b : Bool, Function.Injective
      (fun u : sphere (0 : V2) 1 ↦ g (endpoint b, u)))
    (hdis : Disjoint (range (fun u : sphere (0 : V2) 1 ↦ g (endpoint false, u)))
      (range (fun u : sphere (0 : V2) 1 ↦ g (endpoint true, u)))) :
    InjOn g (sphere (0 : V1) 1 ×ˢ sphere (0 : V2) 1) := by
  rintro ⟨a, u⟩ ⟨ha, hu⟩ ⟨b, v⟩ ⟨hb, hv⟩ heq
  obtain ⟨i, rfl⟩ := (ehS a).mp ha
  obtain ⟨k, rfl⟩ := (ehS b).mp hb
  have hik : i = k := by
    cases i <;> cases k
    · rfl
    · exact False.elim (disjoint_left.mp hdis ⟨⟨u, hu⟩, rfl⟩ ⟨⟨v, hv⟩, heq.symm⟩)
    · exact False.elim (disjoint_left.mp hdis ⟨⟨v, hv⟩, rfl⟩ ⟨⟨u, hu⟩, heq⟩)
    · rfl
  subst k
  exact Prod.ext rfl (congrArg Subtype.val (hinj i (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) heq))
end PoincareMT.aY.dO.afx
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "A" => (V1 × V2)
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem Stage.abe0
    {M ι : Type*} [Qa M]
    {e : ι → Qb M V3} {S : SimplicialComplex ℝ A}
    {f : A → M} {r : M → ℝ} {C R : Set M}
    (s : Stage e S f r C) (hs : IsOpenEmbedding s.projection)
    (hS : S.space = afx.source)
    (j : A → s.Carrier) (hj : e5 s.charts j S.space)
    (hji : IsEmbedding (fun x : S.space ↦ j x))
    (hjR : MapsTo j S.space (s.projection ⁻¹' R))
    (kZ : ∀ x ∈ S.space, j x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Rim)
    (oL : ∀ (b : Bool) (u : sphere (0 : V2) 1),
      j (afx.endpoint b, u) = s.aRB hS b u) :
    ∃ g : A → M, e5 e g S.space ∧
      IsEmbedding (fun x : S.space ↦ g x) ∧ MapsTo g S.space R ∧
      (∀ x ∈ S.space, g x ∈ frontier R ↔ x ∈ Rim) ∧
      ∀ (b : Bool) (u : sphere (0 : V2) 1),
        g (afx.endpoint b, u) = f (afx.endpoint b, u) := by
  refine ⟨s.projection ∘ j, ?_, hs.isEmbedding.comp hji, hjR, ?_, ?_⟩
  · exact hj.project s.bbv s.projection.continuous s.bxG
      (fun k x _ ↦ congrFun (s.ci8 k) x)
  · intro x hx
    have hh := kZ x hx
    rwa [s.bNu] at hh
  · intro b u
    change s.projection (j (afx.endpoint b, u)) = _
    rw [oL, s.e2L]
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qd U] [Qg ℝ U]
  [Qd V] [Qg ℝ V] [FiniteDimensional ℝ V]
  [Qa M] {e : ι → Qb M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.abfC (step : Step s t)
    {R : Set M} (he : PoincareMT.aY.j3 e R)
    (K A P : SimplicialComplex ℝ V) (hK : K.faces.Finite) (hAK : A ≤ K)
    (hAs : A.space = K.space ∩ P.space)
    {boundary : Set V} (fq : boundary ⊆ interior P.space)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hjR : MapsTo j K.space (t.projection ⁻¹' R))
    (kZ : ∀ x ∈ K.space,
      j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ boundary) :
    ∃ (K' A' : SimplicialComplex ℝ V),
      K'.faces.Finite ∧ K'.aqi K ∧ A' ≤ K' ∧ A'.space = A.space ∧
      (∀ a ∈ K'.faces, (∀ v ∈ a, v ∈ A'.vertices) → a ∈ A'.faces) ∧
      ∃ (center : K'.faces → K.space)
        (box : ∀ a : K'.faces, dZe step R (j (center a))),
        (∀ a : K'.faces, MapsTo j (convexHull ℝ (a.val : Set V))
          (box a).neighborhood) ∧
        ∀ a : K'.faces, a.val ∉ A'.faces →
          (box a).upper.source ⊆ interior (t.projection ⁻¹' R) := by
  classical
  let boxes (x : K.space) : dZe step R (j x) :=
    Classical.choice (step.abfL he (hjR x.property))
  let W (x : K.space) : Set K.space :=
    (fun z : K.space ↦ j z) ⁻¹'
      ((boxes x).upper.source ∩ (boxes x).upper ⁻¹'
        ball ((boxes x).upper (j x)) (boxes x).radius) ∩
    (if (x : V) ∈ interior P.space then Subtype.val ⁻¹' interior P.space else univ)
  have hjc : Qo (fun z : K.space ↦ j z) :=
    hj.continuousOn.comp_continuous continuous_subtype_val (fun z ↦ z.property)
  have hW (x : K.space) : IsOpen (W x) := by
    apply IsOpen.inter
    · exact ((boxes x).upper.isOpen_inter_preimage isOpen_ball).preimage hjc
    · split_ifs
      · exact isOpen_interior.preimage continuous_subtype_val
      · exact isOpen_univ
  have hcover (x : K.space) : ∃ y, x ∈ W y := by
    refine ⟨x, ⟨(boxes x).point, mem_ball_self (boxes x).radius_pos⟩, ?_⟩
    split_ifs with hx
    · exact hx
    · exact mem_univ x
  obtain ⟨K', A', hK', hsub, hA', evu, q7w, kL, q7⟩ :=
    K.mWR A hK (hK.subset hAK)
      (SimplicialComplex.zV hAK) W hW hcover
  have hchoose (a : K'.faces) : ∃ x : K.space,
      ∀ (z : V) (hz : z ∈ convexHull ℝ (a.val : Set V)),
        (⟨z, hsub.aaN.subset (K'.convexHull_subset_space a.property hz)⟩ : K.space)
          ∈ W x := by
    obtain ⟨x, hx⟩ := q7 a a.property
    exact ⟨x, fun z hz ↦ hx ⟨z, hsub.aaN.subset
      (K'.convexHull_subset_space a.property hz)⟩ hz⟩
  choose center hcenter using hchoose
  refine ⟨K', A', hK', hsub, evu, q7w, kL, center,
    fun a ↦ boxes (center a), ?_, ?_⟩
  · intro a z hz
    have cQ := (hcenter a z hz).1
    exact ⟨cQ.1, (boxes (center a)).abfI (subset_closure cQ.2)⟩
  · intro a ha
    apply (boxes (center a)).abfK
    have hnot : (center a : V) ∉ interior P.space := by
      intro hc
      obtain ⟨z, hz⟩ := Set.Nonempty.intrinsicInterior
        (convex_convexHull ℝ (a.val : Set V))
        (Finset.coe_nonempty.mpr (K'.nonempty_of_mem_faces a.property)).convexHull
      have hzp : z ∈ interior P.space := by
        have hzW := (hcenter a z (intrinsicInterior_subset hz)).2
        simpa only [if_pos hc, mem_preimage] using hzW
      apply ha
      apply K'.bNj A' evu a.property hz
      rw [q7w, hAs]
      exact ⟨hsub.aaN.subset (K'.convexHull_subset_space a.property
        (intrinsicInterior_subset hz)), interior_subset hzp⟩
    by_contra hn
    have cW : j (center a) ∈ frontier (t.projection ⁻¹' R) :=
      ⟨subset_closure (hjR (center a).property), hn⟩
    exact hnot (fq ((kZ _ (center a).property).mp cW))
end Geometry.aaU
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem mWq
    (J P : SimplicialComplex ℝ V3) (hP : P.faces.Finite)
    (hzero : (0 : V3) ∈ interior J.space) :
    ∃ (ρ : ℝ) (P₀ : SimplicialComplex ℝ V3), 0 < ρ ∧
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
  choose L hL hLs using fun i : Fin 3 × Bool ↦
    P.bKa hP {A i}
  obtain ⟨P₀, hP₀, a55, _⟩ := SimplicialComplex.bcW L hL
  have oD : P₀.space = P.space \ ball (0 : V3) ρ := by
    rw [a55]
    ext x
    simp only [mem_iUnion, hLs, mem_inter_iff, mem_ofPred_eq,
      Finset.mem_singleton, forall_eq, mem_sdiff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨⟨i, b⟩, hxP, hxA⟩
      refine ⟨hxP, fun hxnorm ↦ ?_⟩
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
        fun h ↦ hxnorm ((pi_norm_lt_iff hρ).mpr h)
      obtain ⟨i, hi⟩ := not_forall.mp hn
      have hi' : ¬ (-ρ < x i ∧ x i < ρ) := by
        simpa only [Real.norm_eq_abs, abs_lt] using hi
      by_cases hn : x i ≤ -ρ
      · refine ⟨(i, false), hxP, ?_⟩
        change ρ + x i ≤ 0
        linarith
      · refine ⟨(i, true), hxP, ?_⟩
        change ρ - x i ≤ 0
        have hp : ρ ≤ x i := le_of_not_gt (fun h ↦ hi' ⟨lt_of_not_ge hn, h⟩)
        linarith
  refine ⟨ρ, P₀, hρ, hclosed, hP₀, oD, ?_⟩
  intro x hx
  exact oD.symm.subset ⟨hx.1, fun h ↦ hx.2.2 (hball h)⟩
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem q4B {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L)
    (H : rectangle (4 * L) d ≃ₜ rectangle (4 * L) d) (hH : H.f8)
    (hleft : ∀ u : Icc (-d) d,
      (H ⟨(0, u), ⟨by constructor <;> linarith, u.property⟩⟩ : P2) = (0, (u : ℝ)))
    (hright : ∀ u : Icc (-d) d,
      (H ⟨(4 * L, u), ⟨by constructor <;> linarith, u.property⟩⟩ : P2) = (4 * L, (u : ℝ))) :
    ∃ A : m9 L d ≃ₜ m9 L d, A.f8 ∧
      ∀ (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (A ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩ : P2) =
        aen L (by linarith)
          (((H ⟨(s, u), hs, u.property⟩ : P2).1 : Qe (4 * L)),
            (H ⟨(s, u), hs, u.property⟩ : P2).2) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨mul_pos (by norm_num) hL⟩
  obtain ⟨g, hg, ag6⟩ := hH
  have hgm : MapsTo g (rectangle (4 * L) d) (rectangle (4 * L) d) := by
    intro x hx
    rw [← ag6 ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  let q : P2 → P2 := fun x ↦ aen L hL ((x.1 : Qe (4 * L)), x.2)
  have hq : fF q (rectangle (4 * L) d) := by
    simpa only [q, rectangle, zero_add] using iSw hL hd oT
      (c := 0) (AddCircle.coe_zero _)
  let phi := q ∘ g
  have jw : fF phi (rectangle (4 * L) d) := hq.comp hg hgm
  have hzero (z : rectangle (4 * L) d) (hz : (H z : P2).1 = 0) :
      (z : P2) = (0, (H z : P2).2) := by
    have hh : H z = H ⟨(0, (H z : P2).2),
        ⟨⟨le_rfl, by linarith⟩, (H z).property.2⟩⟩ := by
      apply Subtype.ext
      rw [hleft ⟨(H z : P2).2, (H z).property.2⟩]
      exact Prod.ext hz rfl
    exact congrArg Subtype.val (H.injective hh)
  have hone (z : rectangle (4 * L) d) (hz : (H z : P2).1 = 4 * L) :
      (z : P2) = (4 * L, (H z : P2).2) := by
    have hh : H z = H ⟨(4 * L, (H z : P2).2),
        ⟨⟨by linarith, le_rfl⟩, (H z).property.2⟩⟩ := by
      apply Subtype.ext
      rw [hright ⟨(H z : P2).2, (H z).property.2⟩]
      exact Prod.ext hz rfl
    exact congrArg Subtype.val (H.injective hh)
  have abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      phi x = phi y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L)) := by
    intro x hx y hy
    change q (g x) = q (g y) ↔ _
    rw [← ag6 ⟨x, hx⟩, ← ag6 ⟨y, hy⟩]
    constructor
    · intro heq
      have hh := cVJ hL oT
        (a₁ := (((H ⟨x, hx⟩ : P2).1 : Qe (4 * L)),
          ⟨(H ⟨x, hx⟩ : P2).2, (H ⟨x, hx⟩).property.2⟩))
        (a₂ := (((H ⟨y, hy⟩ : P2).1 : Qe (4 * L)),
          ⟨(H ⟨y, hy⟩ : P2).2, (H ⟨y, hy⟩).property.2⟩)) heq
      have ht := congrArg (fun z : Qe (4 * L) × Icc (-d) d ↦ (z.2 : ℝ)) hh
      have hs := congrArg Prod.fst hh
      rcases (AddCircle.coR
        (H ⟨x, hx⟩).property.1 (H ⟨y, hy⟩).property.1).mp hs with hs | hs | hs
      · have hxy : x = y := congrArg Subtype.val
          (H.injective (Subtype.ext (Prod.ext hs ht)))
        rw [hxy]
        exact ⟨rfl, rfl⟩
      · have hx' := hzero ⟨x, hx⟩ hs.1
        have hy' := hone ⟨y, hy⟩ hs.2
        exact ⟨(congrArg Prod.snd hx').trans (ht.trans (congrArg Prod.snd hy').symm),
          by rw [congrArg Prod.fst hx', congrArg Prod.fst hy'];
             exact (AddCircle.coe_zero _).trans (AddCircle.coe_period _).symm⟩
      · have hx' := hone ⟨x, hx⟩ hs.1
        have hy' := hzero ⟨y, hy⟩ hs.2
        exact ⟨(congrArg Prod.snd hx').trans (ht.trans (congrArg Prod.snd hy').symm),
          by rw [congrArg Prod.fst hx', congrArg Prod.fst hy'];
             exact (AddCircle.coe_period _).trans (AddCircle.coe_zero _).symm⟩
    · rintro ⟨ht, hs⟩
      rcases (AddCircle.coR hx.1 hy.1).mp hs with hs | hs | hs
      · have hxy : x = y := Prod.ext hs ht
        subst y
        rfl
      · have hx' : (⟨x, hx⟩ : rectangle (4 * L) d) =
            ⟨(0, x.2), ⟨⟨le_rfl, by linarith⟩, hx.2⟩⟩ := Subtype.ext (Prod.ext hs.1 rfl)
        have hy' : (⟨y, hy⟩ : rectangle (4 * L) d) =
            ⟨(4 * L, y.2), ⟨⟨by linarith, le_rfl⟩, hy.2⟩⟩ := Subtype.ext (Prod.ext hs.2 rfl)
        rw [hx', hy', hleft ⟨x.2, hx.2⟩, hright ⟨y.2, hy.2⟩]
        change aen L hL ((0 : ℝ), x.2) =
          aen L hL (((4 * L : ℝ) : Qe (4 * L)), y.2)
        rw [AddCircle.coe_period, ht]
        rfl
      · have hx' : (⟨x, hx⟩ : rectangle (4 * L) d) =
            ⟨(4 * L, x.2), ⟨⟨by linarith, le_rfl⟩, hx.2⟩⟩ := Subtype.ext (Prod.ext hs.1 rfl)
        have hy' : (⟨y, hy⟩ : rectangle (4 * L) d) =
            ⟨(0, y.2), ⟨⟨le_rfl, by linarith⟩, hy.2⟩⟩ := Subtype.ext (Prod.ext hs.2 rfl)
        rw [hx', hy', hright ⟨x.2, hx.2⟩, hleft ⟨y.2, hy.2⟩]
        change aen L hL ((((4 * L : ℝ) : AddCircle (4 * L)), x.2)) =
          aen L hL ((0 : ℝ), y.2)
        rw [AddCircle.coe_period, ht]
        rfl
  have himage : phi '' rectangle (4 * L) d = m9 L d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact _root_.dO.ax1 hd oT _ ⟨(g x).2, (hgm hx).2⟩
    · intro z hz
      obtain ⟨s, hs, hsz⟩ := a4R hd oT ⟨z, hz⟩
      have hu := arO.mp hz
      let y : rectangle (4 * L) d := ⟨(s, depth L z), hs, hu⟩
      refine ⟨H.symm y, (H.symm y).property, ?_⟩
      change q (g (H.symm y)) = z
      rw [← ag6, H.apply_symm_apply]
      exact hsz.symm
  obtain ⟨A, hA, _, p8, _⟩ :=
    _root_.dO.df9 hd oT phi jw abD
  refine ⟨A.trans (Homeomorph.setCongr himage), hA.setCongr rfl himage, ?_⟩
  intro s hs u
  exact (p8 s hs u).trans (congrArg q (ag6 ⟨(s, u), hs, u.property⟩).symm)
end PoincareMT.aY.dO
end
section
set_option maxHeartbeats 800000
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aa9T {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ A : m9 L d ≃ₜ m9 L d, A.f8 ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (A ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩ : P2) =
        aen L (by linarith) (-((s : ℝ) : Qe (4 * L)), u) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨mul_pos (by norm_num) hL⟩
  let B : P2 →ᴬ[ℝ] P2 :=
    (ContinuousAffineMap.const ℝ P2 (4 * L) -
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hB (x : P2) : B x = (4 * L - x.1, x.2) := rfl
  have hmaps : MapsTo B (rectangle (4 * L) d) (rectangle (4 * L) d) := by
    intro x hx
    exact ⟨⟨by change 0 ≤ 4 * L - x.1; linarith [hx.1.2],
      by change 4 * L - x.1 ≤ 4 * L; linarith [hx.1.1]⟩, hx.2⟩
  have aXD : fF B (rectangle (4 * L) d) := by
    obtain ⟨K, hK, hKs, _⟩ := cpr hd oT
    exact ⟨K, hK, hKs, K.wY B⟩
  let phi : P2 → P2 := fun x ↦ aen L hL (-((x.1 : ℝ) : Qe (4 * L)), x.2)
  have aa90 : fF
      (fun x : P2 ↦ aen L hL ((x.1 : Qe (4 * L)), x.2))
      (rectangle (4 * L) d) := by
    simpa only [zero_add, rectangle] using iSw
      hL hd oT (c := 0) (AddCircle.coe_zero _)
  have jw : fF phi (rectangle (4 * L) d) :=
    (aa90.comp aXD hmaps).congr (by
      intro x _
      change aen L hL (((4 * L - x.1 : ℝ) : AddCircle (4 * L)), x.2) = _
      simp only [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, phi])
  have abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      phi x = phi y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L)) := by
    intro x hx y hy
    constructor
    · intro h
      have hh := cVJ hL oT
        (a₁ := (-((x.1 : ℝ) : Qe (4 * L)), ⟨x.2, hx.2⟩))
        (a₂ := (-((y.1 : ℝ) : Qe (4 * L)), ⟨y.2, hy.2⟩)) h
      exact ⟨congrArg (fun z ↦ (z.2 : ℝ)) hh, neg_injective (congrArg Prod.fst hh)⟩
    · rintro ⟨hu, hs⟩
      simp only [phi, hu, hs]
  have himage : phi '' rectangle (4 * L) d = m9 L d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact _root_.dO.ax1 hd oT _ ⟨x.2, hx.2⟩
    · intro z hz
      obtain ⟨s, hs, hsz⟩ := a4R hd oT ⟨z, hz⟩
      have hu := arO.mp hz
      refine ⟨(4 * L - s, depth L z), ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hu⟩, ?_⟩
      change aen L hL (-((4 * L - s : ℝ) : AddCircle (4 * L)), depth L z) = z
      simp only [AddCircle.coe_sub, AddCircle.coe_period, zero_sub, neg_neg]
      exact hsz.symm
  obtain ⟨A, hA, _, p8, _⟩ :=
    _root_.dO.df9 hd oT phi jw abD
  exact ⟨A.trans (Homeomorph.setCongr himage), hA.setCongr rfl himage, p8⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem q4z {L d a₀ a₁ : ℝ}
    (hd : 0 < d) (oT : 4 * d < L)
    (ha₀ : a₀ ∈ Icc 0 (4 * L)) (ha₁ : a₁ ∈ Icc 0 (4 * L)) :
    ∃ A : m9 L d ≃ₜ m9 L d, A.f8 ∧
      (∀ z, depth L (A z) = depth L z) ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (A ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩ : P2) =
        aen L (by linarith)
          ((((s + (a₀ + a₁) / 2 + (a₁ - a₀) / (2 * d) * (u : ℝ) : ℝ) :
            Qe (4 * L))), u) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨mul_pos (by norm_num) hL⟩
  let shift : ℝ → ℝ := fun u ↦ (a₀ + a₁) / 2 + (a₁ - a₀) / (2 * d) * u
  let B : P2 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap +
      (ContinuousAffineMap.const ℝ P2 ((a₀ + a₁) / 2) +
        ((a₁ - a₀) / (2 * d)) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hB (x : P2) : B x = (x.1 + shift x.2, x.2) := rfl
  have hshift {u : ℝ} (hu : u ∈ Icc (-d) d) : 0 ≤ shift u ∧ shift u ≤ 4 * L := by
    have h₀ : 0 ≤ d - u := by linarith [hu.2]
    have h₁ : 0 ≤ d + u := by linarith [hu.1]
    have heq : 2 * d * shift u = (d - u) * a₀ + (d + u) * a₁ := by
      dsimp [shift]
      field_simp
      ring
    have hlo := add_nonneg (mul_nonneg h₀ ha₀.1) (mul_nonneg h₁ ha₁.1)
    have hhi := add_le_add (mul_le_mul_of_nonneg_left ha₀.2 h₀)
      (mul_le_mul_of_nonneg_left ha₁.2 h₁)
    constructor <;> nlinarith
  have hmaps : MapsTo B (rectangle (4 * L) d)
      (Icc (4 * L - 4 * L) (4 * L + 4 * L) ×ˢ Icc (-d) d) := by
    intro x hx
    rw [hB]
    exact ⟨⟨by dsimp; linarith [hx.1.1, (hshift hx.2).1],
      by dsimp; linarith [hx.1.2, (hshift hx.2).2]⟩, hx.2⟩
  have aXD : fF B (rectangle (4 * L) d) := by
    obtain ⟨K, hK, hKs, _⟩ := cpr hd oT
    exact ⟨K, hK, hKs, K.wY B⟩
  let phi : P2 → P2 := fun x ↦
    aen L hL (((x.1 + shift x.2 : ℝ) : Qe (4 * L)), x.2)
  have jw : fF phi (rectangle (4 * L) d) :=
    (mTl hL hd oT
      (c := 4 * L) (AddCircle.coe_period _)).comp aXD hmaps
  have abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      phi x = phi y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L)) := by
    intro x hx y hy
    constructor
    · intro h
      have heq := cVJ hL oT
        (a₁ := (((x.1 + shift x.2 : ℝ) : Qe (4 * L)), ⟨x.2, hx.2⟩))
        (a₂ := (((y.1 + shift y.2 : ℝ) : Qe (4 * L)), ⟨y.2, hy.2⟩)) h
      have hu : x.2 = y.2 := congrArg (fun z ↦ (z.2 : ℝ)) heq
      have hs := congrArg Prod.fst heq
      change ((x.1 + shift x.2 : ℝ) : AddCircle (4 * L)) =
        ((y.1 + shift y.2 : ℝ) : Qe (4 * L)) at hs
      simp only [hu, AddCircle.coe_add] at hs
      exact ⟨hu, add_right_cancel hs⟩
    · rintro ⟨hu, hs⟩
      dsimp [phi]
      simp only [hu, hs]
  have himage : phi '' rectangle (4 * L) d = m9 L d := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact _root_.dO.ax1 hd oT _ ⟨x.2, hx.2⟩
    · intro z hz
      obtain ⟨s, hs, hsz⟩ := a4R hd oT ⟨z, hz⟩
      let u := depth L z
      have hu : u ∈ Icc (-d) d := arO.mp hz
      let v : ℝ := AddCircle.equivIco (4 * L) 0
        ((s : Qe (4 * L)) - (shift u : Qe (4 * L)))
      have hv : v ∈ Icc 0 (4 * L) :=
        ⟨(AddCircle.equivIco (4 * L) 0 _).property.1,
          by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0
            ((s : Qe (4 * L)) - (shift u : Qe (4 * L)))).property.2.le⟩
      have mTm : (v : Qe (4 * L)) =
          (s : Qe (4 * L)) - (shift u : Qe (4 * L)) := AddCircle.coe_equivIco
      refine ⟨(v, u), ⟨hv, hu⟩, ?_⟩
      change aen L hL ((((v + shift u : ℝ) : AddCircle (4 * L))), u) = z
      rw [AddCircle.coe_add, mTm, sub_add_cancel]
      exact hsz.symm
  obtain ⟨A, hA, _, p8, hpoint⟩ :=
    _root_.dO.df9 hd oT phi jw abD
  refine ⟨A.trans (Homeomorph.setCongr himage), hA.setCongr rfl himage, ?_, ?_⟩
  · intro z
    obtain ⟨s, hs, hsz⟩ := a4R hd oT z
    change depth L (A z) = depth L z
    rw [hpoint z s hs hsz]
    exact bpu hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (abs_le.mpr (arO.mp z.property)) (by norm_num)) oT) _
  · intro s hs u
    exact (p8 s hs u).trans (by simp only [phi, shift, add_assoc])
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "C" => AddCircle (4 * (8 : ℝ))
private theorem q4A {f : ℝ → ℝ}
    (hf : fF f I) (hm : StrictMonoOn f I)
    (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∃ e : I ≃ₜ I, e.f8 ∧ ∀ t : I, (e t : ℝ) = f t := by
  have himage : f '' I = I := by
    simpa only [h0, h1] using hf.continuousOn.image_Icc_of_monotoneOn
      zero_le_one hm.monotoneOn
  obtain ⟨e, he, hev⟩ := hf.akI hm.injOn
  exact ⟨e.trans (Homeomorph.setCongr himage), he.setCongr rfl himage, hev⟩
theorem aa9V (q : C ≃ₜ C) {u : ℝ}
    (hu : u ∈ Ioo (-(3 / 2 : ℝ)) (3 / 2))
    (akv : fF
      (fun s : ℝ ↦ aen 8 (by norm_num) (q ((32 * s : ℝ) : C), u)) I) :
    ∃ (b : ℝ) (positive : Bool) (e : I ≃ₜ I), b ∈ Ico 0 32 ∧ e.f8 ∧
      (e ⟨0, by norm_num⟩ : ℝ) = 0 ∧ (e ⟨1, by norm_num⟩ : ℝ) = 1 ∧
      ∀ s : I, q ((32 * (s : ℝ) : ℝ) : C) =
        ((b + (if positive then 32 * (e s : ℝ) else -(32 * (e s : ℝ))) : ℝ) : C) := by
  let : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
  let b : ℝ := AddCircle.equivIco (4 * (8 : ℝ)) 0 (q 0)
  have hb : b ∈ Ico 0 32 := by
    have h := (AddCircle.equivIco (4 * (8 : ℝ)) 0 (q 0)).property
    change 0 ≤ b ∧ b < 0 + 4 * 8 at h
    norm_num at h
    exact h
  have hbq : (b : C) = q 0 := AddCircle.coe_equivIco
  obtain ⟨L, hL0, hLq⟩ := AddCircle.aa9W q b hbq
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKI, _⟩, _⟩, _⟩ :=
    aa2 zero_lt_one
  have hLP : fF (fun s : ℝ ↦ L (32 * s)) I := by
    rw [← hKI]
    apply aa9X (L := 8) (d := 3 / 2)
      (by norm_num) (by norm_num) (by norm_num) hu K hK
      (L.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    rw [hKI]
    exact akv.congr (fun s _ ↦ by dsimp only [Function.comp_apply, Pi.mul_apply, id]; rw [hLq])
  rcases AddCircle.aa9Y q L hLq with ⟨hm, hp⟩ | ⟨hm, hp⟩
  · let f : ℝ → ℝ := fun s ↦ (L (32 * s) - b) / 32
    have hf : fF f I := (hLP.postcomp
      ((1 / 32 : ℝ) • (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ b))).congr
      (fun s _ ↦ by change (1 / 32) * (L (32 * s) - b) = (L (32 * s) - b) / 32; ring)
    have hm' : StrictMonoOn f I := by
      intro x _ y _ hxy
      exact div_lt_div_of_pos_right (sub_lt_sub_right (hm (by linarith)) b) (by norm_num)
    have h0 : f 0 = 0 := by simp [f, hL0]
    have h1 : f 1 = 1 := by
      have hh := hp 0
      norm_num [hL0] at hh
      dsimp [f]
      norm_num [hh]
    obtain ⟨e, he, hev⟩ := q4A hf hm' h0 h1
    refine ⟨b, true, e, hb, he, (hev _).trans h0, (hev _).trans h1, ?_⟩
    intro s
    rw [← hLq, hev]
    congr 1
    dsimp [f]
    ring
  · let f : ℝ → ℝ := fun s ↦ (b - L (32 * s)) / 32
    have hf : fF f I := (hLP.postcomp
      ((1 / 32 : ℝ) • (ContinuousAffineMap.const ℝ ℝ b - ContinuousAffineMap.id ℝ ℝ))).congr
      (fun s _ ↦ by change (1 / 32) * (b - L (32 * s)) = (b - L (32 * s)) / 32; ring)
    have hm' : StrictMonoOn f I := by
      intro x _ y _ hxy
      exact div_lt_div_of_pos_right (sub_lt_sub_left (hm (by linarith)) b) (by norm_num)
    have h0 : f 0 = 0 := by simp [f, hL0]
    have h1 : f 1 = 1 := by
      have hh := hp 0
      norm_num [hL0] at hh
      dsimp [f]
      norm_num [hh]
    obtain ⟨e, he, hev⟩ := q4A hf hm' h0 h1
    refine ⟨b, false, e, hb, he, (hev _).trans h0, (hev _).trans h1, ?_⟩
    intro s
    rw [← hLq, hev]
    congr 1
    dsimp [f]
    ring
end PoincareMT.aY.dO
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qp E]
theorem iTJ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (hconn : IsConnected K.space) (hcount : K.aiu = 2) :
    ∃ H : K.space ≃ₜ frontier (aoI.aqr 1), H.f8 := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype K.vertices := (K.asy hK).fintype
  have htri := K.eCE
    (K.eCF hK
      (fun s hs ↦ by
        obtain ⟨t, ht, htc, hst⟩ := hpure s hs
        exact ⟨t, ht, hst, htc⟩)
      hconn (fun p hp ↦ by simpa only [K.aYo] using abz p hp))
  have bQO (e : Edge K.lJ.toPreAbstractSimplicialComplex) :
      (azV K.lJ.toPreAbstractSimplicialComplex e).card = 2 := by
    rw [K.cwO]
    exact k9 _ e.property.1 (by simpa only [Finset.card_map] using e.property.2)
  have eCf : Nat.card K.vertices +
      Nat.card (Triangle K.lJ.toPreAbstractSimplicialComplex) =
      Nat.card (Edge K.lJ.toPreAbstractSimplicialComplex) + 2 := by
    rw [K.dut] at hcount
    omega
  obtain ⟨T, hT, dg9, ays⟩ := K.lJ.mVP
    (K.bns hK hconn) bQO htri eCf
  exact K.q3R hpure k9 abz
    T hT dg9 ays
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open scoped unitInterval
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "D2" => closedBall (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qb (lY (Fin 1) (Fin 2) L) V3}
  {h : Qb (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
  {S : SimplicialComplex ℝ (V1 × V2)}
  {f : (V1 × V2) → aIU L retained}
  {r : aIU L retained → ℝ} {C : Set (aIU L retained)}
  (s : Geometry.aaU.Stage (fun _ : Unit ↦
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
      (aIU L retained) (b7R L retained)) S f r C)
  (hS : S.space = source)
  (ae5 : ∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x))
include ae5
theorem abdu (b : Bool) :
    ¬ (s.aRB hS b).Nullhomotopic := by
  intro hn
  have hn' := hn.comp_right ((eDe L retained).comp s.projection)
  have heq : ((eDe L retained).comp s.projection).comp
      (s.aRB hS b) = ContinuousMap.id Q2 :=
    ContinuousMap.ext (mTt L retained s hS ae5 b)
  rw [heq] at hn'
  let : ContractibleSpace Q2 := (contractible_iff_id_nullhomotopic Q2).mpr hn'
  exact iSp
    (Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic _ _))
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Filter
open scoped Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.abdi
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X] {S : Set E}
    {e : ι → Qb X V3} {f : E → X} {R : Set X} {a b : E}
    (C : arZ e f S R a b) (hf : e5 e f S)
    (hR : MapsTo f S R) (side : Bool) (x : S)
    (hx : (x : E) ∈ if side then C.right else C.left)
    (hxG : (x : E) ∈ aac f S) (aga : f x ∈ interior R) :
    ∃ D Q : Set E, c8 ℝ D Q ∧ (x : E) ∈ D \ Q ∧
      D ⊆ aac f S ∧ ∀ᶠ z in 𝓝 (x : E), z ∈ aac f S ↔ z ∈ D := by
  let B := if side then C.right else C.left
  have hBS : B ⊆ S := by cases side <;> first | exact C.b7Z | exact C.b70
  have hBo : IsOpen ((Subtype.val : S → E) ⁻¹' B) := by
    cases side <;> first | exact C.bEg | exact C.bEh
  have hBe : IsEmbedding (fun z : B ↦ f z) := by
    cases side <;> first | exact C.brY | exact C.brZ
  have hBT := C.q6t side
  have hxT : f x ∈ C.chart.source := hBT hx
  have bSi := (C.gUZ hR x.property hxT).mp hxG
  obtain ⟨N, V, hN, hNB, hV, hxV, hVN, _, H, _, hHi, anh, mVj⟩ :=
    C.q6x hf side x hx
  have hNS : N.space ⊆ S := hNB.trans hBS
  have iTz : IsEmbedding (fun z : B ↦ C.chart (f z)) :=
    C.chart.isEmbedding_restrict.comp (hBe.codRestrict _ (fun z ↦ hBT z.property))
  have hVo : IsOpen ((fun z : B ↦ (⟨z, hBS z.property⟩ : S)) ⁻¹' V) :=
    hV.preimage (continuous_subtype_val.subtype_mk _)
  obtain ⟨W, hW, hWV⟩ := iTz.isInducing.isOpen_iff.mp hVo
  have hxW : C.chart (f x) ∈ W := hWV.symm.subset
    (show (⟨x, hx⟩ : B) ∈ (fun z : B ↦ (⟨z, hBS z.property⟩ : S)) ⁻¹' V from hxV)
  let O := W ∩ (C.chart.target ∩ C.chart.symm ⁻¹' interior R)
  have hO : IsOpen O := hW.inter (C.chart.isOpen_inter_preimage_symm isOpen_interior)
  have xQ : C.chart (f x) ∈ O :=
    ⟨hxW, C.chart.map_source hxT, by
      change C.chart.symm (C.chart (f x)) ∈ interior R
      rwa [C.chart.left_inv hxT]⟩
  let axis : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun i : Fin 3 ↦
    if i = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  have mJ (t : ℝ) (i : Fin 3) : axis t i = if i = 2 then t else 0 := by
    by_cases hi : i = 2 <;> simp [axis, hi]
  have hinj : Function.Injective axis := fun u v h ↦ by
    have hh := congrArg (fun z : V3 ↦ z 2) h
    simpa only [mJ, if_true] using hh
  have dZb {z : V3} (h0 : z 0 = 0) (h1 : z 1 = 0) : axis (z 2) = z := by
    ext i
    fin_cases i <;> simp [mJ, h0, h1]
  let t := C.chart (f x) 2
  have hat : axis t = C.chart (f x) := dZb bSi.1 bSi.2
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp (hO.preimage axis.continuous) t
    (show axis t ∈ O from hat.symm ▸ xQ)
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεO {u : ℝ} (hu : u ∈ Icc (t - ε) (t + ε)) : axis u ∈ O := by
    apply hδO
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> dsimp only [ε] at * <;> linarith [hu.1, hu.2]
  have bpE {u : ℝ} (hu : u ∈ Icc (t - ε) (t + ε)) :
      axis u ∈ (C.chart ∘ f) '' N.space := by
    have huO := hεO hu
    obtain ⟨z, hzB, hzeq⟩ := C.q6u side huO.2.1
      (by simp [mJ]) (by simp [mJ]) (interior_subset huO.2.2)
    have hzV : (⟨z, hBS hzB⟩ : S) ∈ V :=
      hWV.subset (show (⟨z, hzB⟩ : B) ∈ (fun z : B ↦ C.chart (f z)) ⁻¹' W from
        (show C.chart (f z) ∈ W from hzeq.symm ▸ huO.1))
    exact ⟨z, hVN ⟨⟨z, hBS hzB⟩, hzV, rfl⟩, hzeq⟩
  obtain ⟨q, hq, abR⟩ := hHi
  have bMZ : InjOn q ((C.chart ∘ f) '' N.space) := by
    intro u hu v hv huv
    exact congrArg Subtype.val (H.symm.injective (Subtype.ext
      ((abR ⟨u, hu⟩).trans (huv.trans (abR ⟨v, hv⟩).symm))))
  have hqN {z : V3} (hz : z ∈ (C.chart ∘ f) '' N.space) : q z ∈ N.space := by
    rw [← abR ⟨z, hz⟩]
    exact (H.symm ⟨z, hz⟩).property
  have dJk {z : V3} (hz : z ∈ (C.chart ∘ f) '' N.space) : C.chart (f (q z)) = z := by
    rw [← abR ⟨z, hz⟩]
    exact mVj ⟨z, hz⟩
  have hxN : (x : E) ∈ N.space := hVN ⟨x, hxV, rfl⟩
  have hqt : q (axis t) = x := by
    have hxH := anh ⟨x, hxN⟩
    have htN := bpE (show t ∈ Icc (t - ε) (t + ε) by constructor <;> linarith)
    have heq : (⟨axis t, htN⟩ : (C.chart ∘ f) '' N.space) = H ⟨x, hxN⟩ :=
      Subtype.ext (hat.trans hxH.symm)
    rw [← abR ⟨axis t, htN⟩, heq, H.symm_apply_apply]
  let J := axis '' Icc (t - ε) (t + ε)
  have hJ : J ⊆ (C.chart ∘ f) '' N.space := by rintro z ⟨u, hu, rfl⟩; exact bpE hu
  have ahM := (bNe (by linarith : t - ε < t + ε)
    axis hinj.injOn).aqT hq hJ bMZ
  have hJG : q '' J ⊆ aac f S := by
    rintro z ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hqB := hNB (hqN (bpE hu))
    apply (C.gUZ hR (hBS hqB) (hBT hqB)).mpr
    rw [dJk (bpE hu)]
    constructor <;> simp [mJ]
  have hxI : (x : E) ∈ q '' J \ q '' {axis (t - ε), axis (t + ε)} := by
    refine ⟨⟨axis t, ⟨t, by constructor <;> linarith, rfl⟩, hqt⟩, ?_⟩
    rintro ⟨z, hz, hzq⟩
    have htN := bpE (show t ∈ Icc (t - ε) (t + ε) by constructor <;> linarith)
    rcases hz with rfl | rfl
    · have he := hinj (bMZ (bpE ⟨le_rfl, by linarith⟩) htN (hzq.trans hqt.symm))
      linarith
    · have he := hinj (bMZ (bpE ⟨by linarith, le_rfl⟩) htN (hzq.trans hqt.symm))
      linarith
  let iTA : Set S := (Subtype.val ⁻¹' B) ∩ (fun z : S ↦ f z) ⁻¹'
    (C.chart.source ∩ C.chart ⁻¹' {z : V3 | |z 2 - t| < ε})
  have dkB : IsOpen iTA := hBo.inter
    ((C.chart.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).preimage
      hf.continuousOn.domRestrict)
  have iqC : x ∈ iTA := ⟨hx, hxT, by simpa [t] using hε⟩
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp dkB
  have hxU : (x : E) ∈ U := hUV.symm.subset iqC
  refine ⟨q '' J, q '' {axis (t - ε), axis (t + ε)}, ahM, hxI, hJG, ?_⟩
  filter_upwards [hU.mem_nhds hxU] with z hzU
  constructor
  · intro hzG
    have dm9 := hUV.subset (show (⟨z, hzG.1⟩ : S) ∈ Subtype.val ⁻¹' U from hzU)
    have cmo := (C.gUZ hR hzG.1 dm9.2.1).mp hzG
    let u := C.chart (f z) 2
    have hu : u ∈ Icc (t - ε) (t + ε) := by
      have hh := abs_lt.mp (show |C.chart (f z) 2 - t| < ε from dm9.2.2)
      constructor <;> dsimp only [u] <;> linarith [hh.1, hh.2]
    have hqB := hNB (hqN (bpE hu))
    refine ⟨axis u, ⟨u, hu, rfl⟩, ?_⟩
    exact congrArg Subtype.val (iTz.injective
      (a₁ := ⟨q (axis u), hqB⟩) (a₂ := ⟨z, dm9.1⟩)
      ((dJk (bpE hu)).trans (dZb cmo.1 cmo.2)))
  · exact fun hz ↦ hJG hz
theorem arZ.q6w
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X] {S : Set E}
    {e : ι → Qb X V3} {f : E → X} {R : Set X} {a b : E}
    (C : arZ e f S R a b) (hf : e5 e f S)
    (hR : MapsTo f S R) (side : Bool) (x : S)
    (hx : (x : E) ∈ if side then C.right else C.left)
    (hxG : (x : E) ∈ aac f S) (aga : f x ∈ interior R) :
    ∃ u v : E, u ≠ x ∧ v ≠ x ∧ segment ℝ (x : E) u ∩ segment ℝ (x : E) v ⊆ {(x : E)} ∧
      ∀ᶠ z in 𝓝 (x : E), z ∈ aac f S ↔ z ∈ segment ℝ (x : E) u ∪ segment ℝ (x : E) v := by
  obtain ⟨D, Q, hD, hxD, _, iJ⟩ := C.abdi hf hR side x hx hxG aga
  obtain ⟨u, v, hu, hv, hinter, acP⟩ := hD.kfp hxD
  refine ⟨u, v, hu, hv, hinter, ?_⟩
  filter_upwards [iJ, acP] with z hz hz'
  exact hz.trans hz'
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
open PoincareMT.aY.dO.aef
namespace dO
theorem abiX
    {X : Type*} {L d b : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) :
    Disjoint (τ '' (strip b true '' rectangle (4 * L) d))
      (τ '' (strip b false '' rectangle (4 * L) d)) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨_, ⟨p, hp, rfl⟩, hpy⟩ ⟨_, ⟨q, hq, rfl⟩, hqy⟩
  have h := ((abD _ (iUP hbd true hp)
    _ (iUP hbd false hq)).mp (hpy.trans hqy.symm)).1
  have hh := congrArg Prod.snd h
  change max |p.2| b = -max |q.2| b at hh
  linarith [le_max_right |p.2| b, le_max_right |q.2| b]
theorem abio
    {F X ι : Type*} [Qd F] [Qg ℝ F]
    [FiniteDimensional ℝ F] [Qa X] [T2Space X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : ((ℝ × ℝ) × ℝ) → X)
    (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔
        z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) :
    ∃ g : Bool → (ℝ × ℝ) → X,
      (∀ positive,
        Topology.IsEmbedding (fun x : m9 L d => g positive x) ∧
        e5 e (g positive) (m9 L d) ∧
        (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
          g positive (aen L (by linarith) ((s : Qe (4 * L)), u)) =
            τ ((u, bEe b positive u), s)) ∧
        g positive '' m9 L d = τ '' (strip b positive '' rectangle (4 * L) d) ∧
        m9 L d ∩ g positive ⁻¹' (τ '' iU0 L d) =
          frontier (m9 L d) ∧
        Disjoint (g positive '' m9 L d) (τ '' q9f L d)) ∧
      Disjoint (g true '' m9 L d) (g false '' m9 L d) := by
  classical
  choose a E g h using fun positive =>
    mUf e lV hd oT hb hbd positive τ hτ abD
  refine ⟨g, ?_, ?_⟩
  · intro positive
    obtain ⟨_, bDG, abw, hE, hgE, p8, himage, _, _, _, mJ, cW⟩ := h positive
    refine ⟨bDG, abw, ?_, himage, cW, mJ⟩
    intro s hs u
    rw [← hE ((s : AddCircle (4 * L)), u), hgE]
    exact p8 s hs u
  · have aRU := (h true).2.2.2.2.2.2.1
    have hfalse := (h false).2.2.2.2.2.2.1
    rw [aRU, hfalse]
    exact abiX hb hbd.le τ abD
end dO
end
section
open Set Metric Geometry wZ
open scoped Topology
open PoincareMT.aY.dO.aef
namespace dO
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "R" => sphere (0 : V2) 1
theorem abi1
    {F X ι : Type*} [Qd F] [Qg ℝ F]
    [FiniteDimensional ℝ F] [Qa X] [T2Space X]
    (e : ι → Qb X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {m n k : ℕ}
    (P : Polygon V2 (m + 3)) (I : Polygon V2 (n + 3)) (Q : Polygon V2 (k + 3))
    (hP : P.vH) (amM : Function.Injective P)
    (hI : I.vH) (b71 : Function.Injective I)
    (hQ : Q.vH) (aOO : Function.Injective Q)
    (bh7 : P.boundary ℝ ⊆ ball 0 1) (e3q : I.boundary ℝ ⊆ ball 0 1)
    (cpM : Q.boundary ℝ ⊆ ball 0 1)
    (hIP : closure I.inside ⊆ P.inside) (hQI : closure Q.inside ⊆ I.inside)
    (eb : Q.boundary ℝ ≃ₜ I.boundary ℝ) (heb : eb.f8)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (c : m9 L d ≃ₜ ↥(closure P.inside \ I.inside)) (hc : c.f8)
    (abH : ∀ p : m9 L d,
      (c p : V2) ∈ P.boundary ℝ ↔ depth L p = -d)
    (mo : ∀ p : m9 L d,
      (c p : V2) ∈ I.boundary ℝ ↔ depth L p = d)
    (f : V2 → X) (hf : e5 e f D)
    (hlocal : IsLocallyInjective (fun x : D => f x))
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L)))
    (o9 : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d),
      (p : P2) = aen L (by linarith) ((s : Qe (4 * L)), -d) →
        f (c p) = τ ((-d, d), s))
    (hinner : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (p : m9 L d)
      (x : Q.boundary ℝ),
      (p : P2) = aen L (by linarith) ((s : Qe (4 * L)), d) →
      (eb x : V2) = c p → f x = τ ((d, d), s))
    (bXW : Set V2) (ajU : D ∩ f ⁻¹' (τ '' aeU L d) = bXW)
    (iUN : bXW ∩ (D \ P.inside) = P.boundary ℝ)
    (iUO : bXW ∩ closure Q.inside = Q.boundary ℝ) :
    ∃ (H : closure Q.inside ≃ₜ closure I.inside) (j : V2 → V2)
      (a : P2 → X) (g : V2 → X),
      H.f8 ∧ fF j (closure Q.inside) ∧
      (∀ x : closure Q.inside, j x = (H x : V2)) ∧
      (∀ x : Q.boundary ℝ, j x = (eb x : V2)) ∧
      j '' closure Q.inside = closure I.inside ∧
      Topology.IsEmbedding (fun p : m9 L d => a p) ∧
      e5 e a (m9 L d) ∧
      e5 e g D ∧ IsLocallyInjective (fun x : D => g x) ∧
      (∀ x : D, ∃ K : Set D, Qh K ∧ K ∈ 𝓝 x ∧
        Topology.IsEmbedding (fun y : K => g (y : D))) ∧
      (∀ x ∈ closure Q.inside, g (j x) = f x) ∧
      EqOn g f (D \ P.inside) ∧ EqOn g f R ∧
      (∀ p : m9 L d, g (c p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        a (aen L (by linarith) ((s : Qe (4 * L)), u)) =
          τ ((u, max |(u : ℝ)| b), s)) ∧
      g '' D = (f '' closure Q.inside ∪ f '' (D \ P.inside)) ∪ a '' m9 L d ∧
      (∀ x ∈ closure P.inside \ I.inside,
        ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y ↔ x = y) ∧
      (∀ W : Set X, D ∩ g ⁻¹' W =
        (j '' (closure Q.inside ∩ f ⁻¹' W) ∪ ((D \ P.inside) ∩ f ⁻¹' W)) ∪
          (fun p : m9 L d => (c p : V2)) '' {p | a p ∈ W}) ∧
      (∀ Z : Set X, (∀ x ∈ D, f x ∈ Z ↔ x ∈ R) →
        Disjoint (τ '' aeU L d) Z →
        (∀ x ∈ D, g x ∈ Z ↔ x ∈ R) ∧ c8 V2 D (D ∩ g ⁻¹' Z)) ∧
      c8 V2 D R := by
  classical
  obtain ⟨H, j, hH, hj, hjH, hjb, himage, a5N, kjf, afzE, a2c, hball⟩ :=
    abiG P I Q hP amM hI b71 hQ aOO
      bh7 e3q cpM hIP hQI eb heb
  obtain ⟨hcover, duj, dI3, hdis, cip, cMw, lW⟩ :=
    gVp P I hP amM hI b71 bh7 hIP
  obtain ⟨_, _, _, hQD⟩ := cET Q
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO (convex_ball _ _) cpM
  have a1B : closure Q.inside ⊆ D := hQD.trans ball_subset_closedBall
  have dha : closure I.inside ⊆ D := fun _ hx => hcover ▸ Or.inl (Or.inl hx)
  have aBf : closure P.inside \ I.inside ⊆ D := fun _ hx => hcover ▸ Or.inl (Or.inr hx)
  obtain ⟨aa, E, a, _, b3x, a3w, hE, haE, gmb, aM5, b1k, q9g, _, _, _⟩ :=
    mUf e lV hd oT hb hbd true τ hτ abD
  have abi2 (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d) :
      a (aen L (by linarith) ((s : Qe (4 * L)), u)) =
        τ ((u, max |(u : ℝ)| b), s) := by
    rw [← hE ((s : AddCircle (4 * L)), u), haE]
    exact gmb s hs u
  obtain ⟨rI, hrI, cMv⟩ := hH.symm
  obtain ⟨rC, hrC, cEN⟩ := hc.symm
  have cw1 : MapsTo rI (closure I.inside) (closure Q.inside) := by
    intro x hx
    rw [← cMv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have bzk : MapsTo rC (closure P.inside \ I.inside) (m9 L d) := by
    intro x hx
    rw [← cEN ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  have q9h (x : closure Q.inside) : rI (j x) = x := by
    rw [hjH, ← cMv, H.symm_apply_apply]
  have q9i (x : closure I.inside) : j (rI x) = x := by
    rw [← cMv, hjH, H.apply_symm_apply]
  have mTW (p : m9 L d) : rC (c p) = p := by
    rw [← cEN, c.symm_apply_apply]
  have jU (x : ↥(closure P.inside \ I.inside)) :
      (c ⟨rC x, bzk x.property⟩ : V2) = x := by
    have hp : (⟨rC x, bzk x.property⟩ : m9 L d) = c.symm x :=
      Subtype.ext (cEN x).symm
    rw [hp, c.apply_symm_apply]
  have iSP (x : V2) (hx : x ∈ P.boundary ℝ) :
      a (rC x) = f x := by
    have hxC : x ∈ closure P.inside \ I.inside := (dI3.symm ▸ hx).1
    let p : m9 L d := ⟨rC x, bzk hxC⟩
    have hcp : (c p : V2) = x := jU ⟨x, hxC⟩
    have dHP : depth L p = -d := (abH p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [dHP] at hsp
    have azf := (q9g s hs).1
    simp only [if_true] at azf
    exact (congrArg a hsp).trans (azf.trans ((o9 s hs p hsp).symm.trans (congrArg f hcp)))
  have gUP (x : V2) (hx : x ∈ I.boundary ℝ) :
      a (rC x) = f (rI x) := by
    have hxI : x ∈ closure I.inside := (duj.symm ▸ hx).1
    have hxC : x ∈ closure P.inside \ I.inside := (duj.symm ▸ hx).2
    let p : m9 L d := ⟨rC x, bzk hxC⟩
    let q : Q.boundary ℝ := eb.symm ⟨x, hx⟩
    have hq : j q = x := (hjb q).trans (congrArg Subtype.val (eb.apply_symm_apply _))
    have hqQ : (q : V2) ∈ closure Q.inside := by
      obtain ⟨_, hi, hfr, _⟩ := cET Q
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hQ aOO (convex_ball _ _) cpM
      have ag8 : (q : V2) ∈ frontier (closure Q.inside) := hfr.symm ▸ q.property
      simpa only [isClosed_closure.closure_eq] using frontier_subset_closure ag8
    have hrq : rI x = q := by rw [← hq]; exact q9h ⟨q, hqQ⟩
    have hcp : (c p : V2) = x := jU ⟨x, hxC⟩
    have dHP : depth L p = d := (mo p).mp (hcp.symm ▸ hx)
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    rw [dHP] at hsp
    have azf := (q9g s hs).2
    simp only [if_true] at azf
    have heq : (eb q : V2) = c p :=
      (congrArg Subtype.val (eb.apply_symm_apply _)).trans hcp.symm
    rw [hrq]
    exact (congrArg a hsp).trans (azf.trans (hinner s hs p q hsp heq).symm)
  have kjg := hrI
  have abi3 := hrC
  obtain ⟨KI, hKI, aXA, _⟩ := kjg
  obtain ⟨KC, hKC, bBv, _⟩ := abi3
  obtain ⟨_, KO, hKO, c5t⟩ := gVq P hP amM bh7
  have hfi : e5 e (f ∘ rI) KI.space :=
    hf.afH KI hKI (by simpa only [aXA] using hrI)
      (fun _ hx => a1B (cw1 (aXA.subset hx)))
  have hfo : e5 e f KO.space :=
    hf.restrict_finite KO hKO (fun _ hx => (c5t.subset hx).1)
  have hfa : e5 e (a ∘ rC) KC.space :=
    a3w.afH KC hKC (by simpa only [bBv] using hrC)
      (fun _ hx => bzk (bBv.subset hx))
  obtain ⟨v, bY1, hvi, hvo⟩ := bJ8 lV KI KO hKI hKO hfi hfo
    (fun x hxi hxo => (Set.disjoint_left.mp hdis (aXA.subset hxi) (c5t.subset hxo)).elim)
  obtain ⟨KR, hKR, dul⟩ := KI.a8k KO hKI hKO
  have hvR : e5 e v KR.space := by simpa only [dul] using bY1
  obtain ⟨g, abw, hgr, hga⟩ := bJ8 lV KR KC hKR hKC hvR hfa (by
    intro x hxr hxc
    rcases dul.subset hxr with hxi | hxo
    · rw [hvi hxi]
      exact (gUP x (duj ▸ ⟨aXA.subset hxi, bBv.subset hxc⟩)).symm
    · rw [hvo hxo]
      exact (iSP x (dI3 ▸ ⟨bBv.subset hxc, c5t.subset hxo⟩)).symm)
  have hdom : KR.space ∪ KC.space = D := by
    rw [dul, aXA, c5t, bBv, union_right_comm]
    exact hcover
  have hgD : e5 e g D := by simpa only [hdom] using abw
  have hgi (x : V2) (hx : x ∈ closure I.inside) : g x = f (rI x) :=
    (hgr (dul.symm ▸ Or.inl (aXA.symm ▸ hx))).trans (hvi (aXA.symm ▸ hx))
  have hgo : EqOn g f (D \ P.inside) := fun x hx =>
    (hgr (dul.symm ▸ Or.inr (c5t.symm ▸ hx))).trans (hvo (c5t.symm ▸ hx))
  have hgc (x : V2) (hx : x ∈ closure P.inside \ I.inside) : g x = a (rC x) :=
    hga (bBv.symm ▸ hx)
  have hgj (x : V2) (hx : x ∈ closure Q.inside) : g (j x) = f x := by
    rw [hgi (j x) (himage ▸ mem_image_of_mem j hx), q9h ⟨x, hx⟩]
  have dY4 (p : m9 L d) : g (c p) = a p := by
    rw [hgc (c p) (c p).property, mTW p]
  have gVw : InjOn g (closure P.inside \ I.inside) := by
    intro x hx y hy heq
    rw [hgc x hx, hgc y hy] at heq
    have hp := b3x.injective (show a (⟨rC x, bzk hx⟩ : m9 L d) =
      a (⟨rC y, bzk hy⟩ : m9 L d) from heq)
    exact (jU ⟨x, hx⟩).symm.trans ((congrArg (fun p => (c p : V2)) hp).trans (jU ⟨y, hy⟩))
  have mD : ∀ x ∈ closure P.inside \ I.inside,
      ∀ y ∈ closure I.inside ∪ (D \ P.inside), g x = g y → x = y := by
    intro x hx y hy heq
    have bRQ : g x ∈ τ '' aeU L d := by
      rw [hgc x hx]
      exact b1k (mem_image_of_mem a (bzk hx))
    have edi : g y ∈ τ '' aeU L d := heq ▸ bRQ
    rcases hy with hyI | hyO
    · rw [hgi y hyI] at edi
      have erg : rI y ∈ Q.boundary ℝ := iUO ▸
        ⟨ajU ▸ ⟨a1B (cw1 hyI), edi⟩, cw1 hyI⟩
      have eiv : y ∈ I.boundary ℝ := by
        have he := (hjb ⟨rI y, erg⟩).symm.trans (q9i ⟨y, hyI⟩)
        rw [← show (eb ⟨rI y, erg⟩ : V2) = y from he]
        exact (eb ⟨rI y, erg⟩).property
      exact gVw hx (duj.symm ▸ eiv).2 heq
    · rw [hgo hyO] at edi
      have eiv : y ∈ P.boundary ℝ := iUN ▸ ⟨ajU ▸ ⟨hyO.1, edi⟩, hyO⟩
      exact gVw hx (dI3.symm ▸ eiv).1 heq
  have cEU : IsLocallyInjective (fun x : closure I.inside => g x) := by
    let k : closure I.inside → D := fun x => ⟨rI x, a1B (cw1 x.property)⟩
    have hk : Qo k := by
      have he : (fun x : closure I.inside => rI x) = fun x => (H.symm x : V2) :=
        funext fun x => (cMv x).symm
      apply Continuous.subtype_mk
      rw [he]
      exact continuous_subtype_val.comp H.symm.continuous
    have hki : Function.Injective k := by
      intro x y heq
      apply H.symm.injective
      apply Subtype.ext
      exact (cMv x).trans ((congrArg (fun z : D => (z : V2)) heq).trans (cMv y).symm)
    have he : (fun x : closure I.inside => g x) = (fun x : D => f x) ∘ k :=
      funext fun x => hgi x x.property
    rw [he]
    exact hlocal.comp_right hk hki
  have mXA : IsLocallyInjective (fun x : ↥(D \ P.inside) => g x) := by
    have he : (fun x : ↥(D \ P.inside) => g x) =
        (fun x : D => f x) ∘ Set.inclusion (show D \ P.inside ⊆ D from sdiff_subset) :=
      funext fun x => hgo x.property
    rw [he]
    exact hlocal.comp_right (continuous_inclusion _) (Set.inclusion_injective _)
  have egs := mXB isClosed_closure cMw hdis cEU mXA
  have e80 : IsLocallyInjective (fun x : ↥(closure P.inside \ I.inside) => g x) := by
    have hi : Function.Injective (fun x : ↥(closure P.inside \ I.inside) => g x) :=
      fun x y heq => Subtype.ext (gVw x.property y.property heq)
    exact hi.IsLocallyInjective
  have mXC := q86 cip
    (isClosed_closure.union cMw) e80 egs mD
  have oL : (closure P.inside \ I.inside) ∪ (closure I.inside ∪ (D \ P.inside)) = D := by
    rw [← union_assoc, union_comm (closure P.inside \ I.inside)]
    exact hcover
  have iUS : IsLocallyInjective (fun x : D => g x) := by
    exact mXC.comp_right (Homeomorph.setCongr oL.symm).continuous
      (Homeomorph.setCongr oL.symm).injective
  have aQ8 : ∀ x : D, ∃ K : Set D, Qh K ∧ K ∈ 𝓝 x ∧
      Topology.IsEmbedding (fun y : K => g (y : D)) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
    exact q87 hgD.continuousOn.domRestrict iUS
  refine ⟨H, j, a, g, hH, hj, hjH, hjb, himage, b3x, a3w, hgD, iUS, aQ8,
    hgj, hgo, fun _ hx => hgo (lW hx), dY4, abi2, ?_, ?_, ?_, ?_, hball⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rcases hcover.symm ▸ hx with (hxI | hxC) | xQ
      · exact Or.inl (Or.inl ⟨rI x, cw1 hxI, (hgi x hxI).symm⟩)
      · exact Or.inr ⟨rC x, bzk hxC, (hgc x hxC).symm⟩
      · exact Or.inl (Or.inr ⟨x, xQ, (hgo xQ).symm⟩)
    · rintro _ ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨j x, dha (himage ▸ mem_image_of_mem j hx), hgj x hx⟩
      · exact ⟨x, hx.1, hgo hx⟩
      · exact ⟨c ⟨p, hp⟩, aBf (c ⟨p, hp⟩).property, dY4 ⟨p, hp⟩⟩
  · intro x hx y hy
    exact ⟨mD x hx y hy, fun he => congrArg g he⟩
  · intro W
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      change g x ∈ W at hxW
      rcases hcover.symm ▸ hx with (hxI | hxC) | xQ
      · refine Or.inl (Or.inl ⟨rI x, ⟨cw1 hxI, ?_⟩, q9i ⟨x, hxI⟩⟩)
        rwa [hgi x hxI] at hxW
      · refine Or.inr ⟨⟨rC x, bzk hxC⟩, ?_, jU ⟨x, hxC⟩⟩
        rwa [hgc x hxC] at hxW
      · exact Or.inl (Or.inr ⟨xQ, by rwa [hgo xQ] at hxW⟩)
    · rintro ((⟨y, ⟨hy, hyW⟩, rfl⟩ | ⟨xQ, hxW⟩) | ⟨p, hp, rfl⟩)
      · exact ⟨dha (himage ▸ mem_image_of_mem j hy), by rwa [mem_preimage, hgj y hy]⟩
      · exact ⟨xQ.1, by rwa [mem_preimage, hgo xQ]⟩
      · exact ⟨aBf (c p).property, by rwa [mem_preimage, dY4 p]⟩
  · intro Z kZ kO
    obtain ⟨_, _, _, hPD⟩ := cET P
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) hP amM (convex_ball _ _) bh7
    have eiw : ∀ x ∈ D, g x ∈ Z ↔ x ∈ R := by
      intro x hx
      rcases hcover.symm ▸ hx with (hxI | hxC) | xQ
      · have hleft : g x ∉ Z := by
          rw [hgi x hxI]
          intro hZ
          exact (ne_of_lt (hQD (cw1 hxI))) ((kZ (rI x) (a1B (cw1 hxI))).mp hZ)
        have hright : x ∉ R := fun hr => (ne_of_lt (hPD (subset_closure (hIP hxI)))) hr
        exact iff_of_false hleft hright
      · have hleft : g x ∉ Z := by
          rw [hgc x hxC]
          exact Set.disjoint_left.mp kO (b1k (mem_image_of_mem a (bzk hxC)))
        have hright : x ∉ R := fun hr => (ne_of_lt (hPD hxC.1)) hr
        exact iff_of_false hleft hright
      · rw [hgo xQ]
        exact kZ x xQ.1
    refine ⟨eiw, ?_⟩
    have hr : D ∩ g ⁻¹' Z = R := by
      ext x
      exact ⟨fun hx => (eiw x hx.1).mp hx.2,
        fun hx => ⟨sphere_subset_closedBall hx, (eiw x (sphere_subset_closedBall hx)).mpr hx⟩⟩
    rw [hr]
    exact hball
end dO
end
section
open Set Geometry
namespace dO
local notation "C3" => ((ℝ × ℝ) × ℝ)
def aSs (L d : ℝ) : Set C3 :=
  (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc 0 (2 * L)
def mXv (L d : ℝ) : Set C3 :=
  {z | z ∈ aSs L d ∧ (|z.1.1| = d ∨ |z.1.2| = d)}
def c5D (L : ℝ) (z : C3) : C3 :=
  ((z.1.1, -z.1.2), z.2 - 2 * L)
noncomputable def cdd {X : Type*} (L : ℝ) (τ : C3 → X) : C3 → X :=
  fun z => if z.2 ≤ 2 * L then τ z else τ (c5D L z)
private theorem abia {L s t : ℝ} (hL : 0 < L)
    (hs : s ∈ Icc 0 (4 * L)) (ht : t ∈ Icc 0 (4 * L)) :
    (s : Qe (4 * L)) = ((t + 2 * L : ℝ) : Qe (4 * L)) ↔
      s = t + 2 * L ∨ s + 2 * L = t := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  by_cases h : t ≤ 2 * L
  · rw [AddCircle.coR hs
      (show t + 2 * L ∈ Icc 0 (4 * L) from ⟨by linarith [ht.1], by linarith⟩)]
    constructor
    · rintro (he | ⟨he, he'⟩ | ⟨he, he'⟩)
      · exact Or.inl he
      · exact Or.inr (by linarith)
      · linarith [ht.1]
    · rintro (he | he)
      · exact Or.inl he
      · exact Or.inr (Or.inl ⟨by linarith [hs.1], by linarith [hs.1]⟩)
  · have hcoe : ((t + 2 * L : ℝ) : Qe (4 * L)) =
        ((t - 2 * L : ℝ) : Qe (4 * L)) := by
      convert AddCircle.coe_add_period (p := 4 * L) (t - 2 * L) using 1
      congr 1
      ring
    rw [hcoe, AddCircle.coR hs
      (show t - 2 * L ∈ Icc 0 (4 * L) from ⟨by linarith, by linarith [ht.2]⟩)]
    constructor
    · rintro (he | ⟨he, he'⟩ | ⟨he, he'⟩)
      · exact Or.inr (by linarith)
      · linarith [ht.2]
      · linarith
    · rintro (he | he)
      · linarith [hs.2]
      · exact Or.inl (by linarith)
theorem abib
    {X : Type*} {L d : ℝ} (hL : 0 < L) (τ : C3 → X)
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (z : C3) (hz : z ∈ cWj L d)
    (w : C3) (hw : w ∈ cWj L d) :
    cdd L τ z = cdd L τ w ↔
      (z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) ∨
      (z.1 = (w.1.1, -w.1.2) ∧
        (z.2 : Qe (4 * L)) = ((w.2 + 2 * L : ℝ) : Qe (4 * L))) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  rw [AddCircle.coR hz.2 hw.2, abia hL hz.2 hw.2]
  have fO (v : C3) (hv : v ∈ cWj L d) (hh : v.2 ≤ 2 * L) :
      v ∈ aSs L d := ⟨hv.1, hv.2.1, hh⟩
  have kJ (v : C3) (hv : v ∈ cWj L d) (hh : ¬v.2 ≤ 2 * L) :
      c5D L v ∈ aSs L d := by
    change ((v.1.1 ∈ Icc (-d) d) ∧ -v.1.2 ∈ Icc (-d) d) ∧ v.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hv.1.1, ⟨by linarith [hv.1.2.2], by linarith [hv.1.2.1]⟩⟩,
      ⟨by linarith, by linarith [hv.2.2]⟩⟩
  have hz0 := hz.2.1
  have hz4 := hz.2.2
  have hw0 := hw.2.1
  have hw4 := hw.2.2
  by_cases c4X : z.2 ≤ 2 * L <;> by_cases fwg : w.2 ≤ 2 * L
  · simp only [cdd, if_pos c4X, if_pos fwg]
    rw [abD z (fO z hz c4X) w (fO w hw fwg)]
    clear abD fO kJ hz hw
    simp only [Prod.ext_iff]
    aesop (add safe (by linarith))
  · simp only [cdd, if_pos c4X, if_neg fwg]
    rw [abD z (fO z hz c4X) _ (kJ w hw fwg)]
    clear abD fO kJ hz hw
    simp only [c5D, Prod.ext_iff, neg_neg]
    aesop (add safe (by linarith))
  · simp only [cdd, if_neg c4X, if_pos fwg]
    rw [abD _ (kJ z hz c4X) w (fO w hw fwg)]
    clear abD fO kJ hz hw
    simp only [c5D, Prod.ext_iff, neg_neg, neg_eq_iff_eq_neg]
    aesop (add safe (by linarith))
  · simp only [cdd, if_neg c4X, if_neg fwg]
    rw [abD _ (kJ z hz c4X) _ (kJ w hw fwg)]
    clear abD fO kJ hz hw
    simp only [c5D, Prod.ext_iff, neg_neg, neg_eq_iff_eq_neg]
    aesop (add safe (by linarith))
theorem q8Y
    {X : Type*} {L d : ℝ} (τ : C3 → X)
    (ajN : ∀ v ∈ Icc (-d) d ×ˢ Icc (-d) d,
      τ (v, 2 * L) = τ ((v.1, -v.2), 0))
    {z : C3} (hz : z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (2 * L) (4 * L)) :
    cdd L τ z = τ (c5D L z) := by
  by_cases hh : z.2 ≤ 2 * L
  · have ht : z.2 = 2 * L := le_antisymm hh hz.2.1
    rw [cdd, if_pos hh]
    have axi : z = (z.1, 2 * L) := Prod.ext rfl ht
    exact (congrArg τ axi).trans (by
      simpa only [c5D, ht, sub_self] using ajN z.1 hz.1)
  · exact if_neg hh
private theorem q8Z {d a b : ℝ} (hd : 0 < d) (hab : a < b) :
    ∃ K : SimplicialComplex ℝ C3, K.faces.Finite ∧
      K.space = (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc a b := by
  have hI := aa2 (show -d < d by linarith)
  have agg := (hI.prod hI).prod (aa2 hab)
  obtain ⟨_, _, _, _, _, c, hc, _⟩ := agg
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
  exact ⟨K, hK, hKs⟩
private noncomputable def abic (L : ℝ) : C3 →ᴬ[ℝ] C3 :=
  (((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.prod
    (-ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap).prod
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ C3 (2 * L))
theorem abid
    {F X ι : Type*} [Qd F] [Qg ℝ F]
    [FiniteDimensional ℝ F] [Qa X]
    {e : ι → Qb X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : e5 e τ (aSs L d))
    (ajN : ∀ v ∈ Icc (-d) d ×ˢ Icc (-d) d,
      τ (v, 2 * L) = τ ((v.1, -v.2), 0)) :
    e5 e (cdd L τ) (cWj L d) := by
  obtain ⟨K₀, hK₀, aw5⟩ := q8Z hd (show (0 : ℝ) < 2 * L by linarith)
  obtain ⟨K₁, hK₁, ehk⟩ := q8Z hd (show 2 * L < 4 * L by linarith)
  have hzero : e5 e (cdd L τ) K₀.space := by
    rw [aw5]
    exact hτ.congr (fun z hz => (if_pos hz.2.2).symm)
  have hA : fF (c5D L) K₁.space :=
    (K₁.wY (abic L)).afb hK₁
  have hmap : MapsTo (c5D L) K₁.space (aSs L d) := by
    intro z hz
    have hz := ehk.subset hz
    change ((z.1.1 ∈ Icc (-d) d) ∧ -z.1.2 ∈ Icc (-d) d) ∧ z.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hz.1.1, ⟨by linarith [hz.1.2.2], by linarith [hz.1.2.1]⟩⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hone : e5 e (cdd L τ) K₁.space :=
    (hτ.afH K₁ hK₁ hA hmap).congr
      (fun z hz => (q8Y τ ajN (ehk.subset hz)).symm)
  have hcover : K₀.space ∪ K₁.space = cWj L d := by
    rw [aw5, ehk]
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    · intro hz
      by_cases hh : z.2 ≤ 2 * L
      · exact Or.inl ⟨hz.1, hz.2.1, hh⟩
      · exact Or.inr ⟨hz.1, le_of_not_ge hh, hz.2.2⟩
  rw [← hcover]
  exact e5.cL6 lV K₀ K₁ hK₀ hK₁ hzero hone
theorem abie
    {F X ι : Type*} [Qd F] [Qg ℝ F]
    [FiniteDimensional ℝ F] [Qa X]
    {e : ι → Qb X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (τ : C3 → X) (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0)))) :
    e5 e (cdd L τ) (cWj L d) ∧
      EqOn (cdd L τ) τ (aSs L d) ∧
      (∀ z ∈ (Icc (-d) d ×ˢ Icc (-d) d) ×ˢ Icc (2 * L) (4 * L),
        cdd L τ z = τ (c5D L z)) ∧
      (∀ z ∈ cWj L d, ∀ w ∈ cWj L d,
        cdd L τ z = cdd L τ w ↔
          (z.1 = w.1 ∧ (z.2 : Qe (4 * L)) = (w.2 : Qe (4 * L))) ∨
          (z.1 = (w.1.1, -w.1.2) ∧
            (z.2 : Qe (4 * L)) = ((w.2 + 2 * L : ℝ) : Qe (4 * L)))) ∧
      cdd L τ '' cWj L d = τ '' aSs L d ∧
      cdd L τ '' gVu L d =
        τ '' mXv L d := by
  have ajN (v : ℝ × ℝ) (hv : v ∈ Icc (-d) d ×ˢ Icc (-d) d) :
      τ (v, 2 * L) = τ ((v.1, -v.2), 0) := by
    apply (abD (v, 2 * L) ⟨hv, by positivity, le_rfl⟩
      ((v.1, -v.2), 0) ⟨⟨hv.1, ⟨by linarith [hv.2.2], by linarith [hv.2.1]⟩⟩,
        le_rfl, by positivity⟩).mpr
    exact Or.inr ⟨by simp only [neg_neg, Prod.eta], Or.inr ⟨rfl, rfl⟩⟩
  have fO : EqOn (cdd L τ) τ (aSs L d) :=
    fun z hz => if_pos hz.2.2
  have hsubset : aSs L d ⊆ cWj L d :=
    fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have kJ (z : C3) (hz : z ∈ cWj L d) (hh : ¬z.2 ≤ 2 * L) :
      c5D L z ∈ aSs L d := by
    change ((z.1.1 ∈ Icc (-d) d) ∧ -z.1.2 ∈ Icc (-d) d) ∧ z.2 - 2 * L ∈ Icc 0 (2 * L)
    exact ⟨⟨hz.1.1, ⟨by linarith [hz.1.2.2], by linarith [hz.1.2.1]⟩⟩,
      ⟨by linarith, by linarith [hz.2.2]⟩⟩
  refine ⟨abid lV hL hd τ hτ ajN,
    fO, fun _ hz => q8Y τ ajN hz,
    abib hL τ abD, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hh : z.2 ≤ 2 * L
      · exact ⟨z, ⟨hz.1, hz.2.1, hh⟩, (if_pos hh).symm⟩
      · exact ⟨c5D L z, kJ z hz hh, (if_neg hh).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hsubset hz, fO hz⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨hz, kH⟩, rfl⟩
      by_cases hh : z.2 ≤ 2 * L
      · exact ⟨z, ⟨⟨hz.1, hz.2.1, hh⟩, kH⟩, (if_pos hh).symm⟩
      · refine ⟨c5D L z, ⟨kJ z hz hh, ?_⟩, (if_neg hh).symm⟩
        simpa only [c5D, abs_neg] using kH
    · rintro ⟨z, ⟨hz, kH⟩, rfl⟩
      exact ⟨z, ⟨hsubset hz, kH⟩, fO hz⟩
end dO
end
section
open Set Geometry wZ
namespace dO
theorem gUj {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ r : m9 L d ≃ₜ m9 L d, r.f8 ∧
      (∀ p, depth L (r p) = -depth L p) ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (r ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          ax1 hd oT _ u⟩ : ℝ × ℝ) =
          aen L (by linarith) ((s : Qe (4 * L)), -(u : ℝ)) := by
  let h : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hh (x : ℝ × ℝ) : h x = (x.1, -x.2) := rfl
  have hhs (x : ℝ × ℝ) : h.symm x = (x.1, -x.2) := rfl
  have him : h.symm '' rectangle (4 * L) d = rectangle (4 * L) d := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ Icc (-d) d
      constructor <;> linarith [hy.2.1, hy.2.2]
    · intro hx
      refine ⟨h x, ⟨hx.1, ?_⟩, h.symm_apply_apply x⟩
      change -x.2 ∈ Icc (-d) d
      constructor <;> linarith [hx.2.1, hx.2.2]
  let φ : (ℝ × ℝ) → (ℝ × ℝ) := aRz L ∘ h
  have hφ : fF φ (rectangle (4 * L) d) := by
    have hf := (cpr hd oT).b72
      h.toContinuousAffineEquiv
    change fF φ (h.symm '' rectangle (4 * L) d) at hf
    simpa only [him] using hf
  have hval (x : ℝ × ℝ) (hx : x ∈ rectangle (4 * L) d) :
      φ x = aen L (by linarith) ((x.1 : Qe (4 * L)), -x.2) := by
    have hn : 4 * |-x.2| < L := by
      rw [abs_neg]
      exact lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (abs_le.mpr hx.2) (by norm_num)) oT
    exact (bBr (by linarith) hn hx.1).symm
  have hneg {x : ℝ} (hx : x ∈ Icc (-d) d) : -x ∈ Icc (-d) d := by
    constructor <;> linarith [hx.1, hx.2]
  have abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      φ x = φ y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L)) := by
    intro x hx y hy
    rw [hval x hx, hval y hy]
    constructor
    · intro he
      have he' := cVJ (by linarith : 0 < L) oT
        (a₁ := ((x.1 : Qe (4 * L)), ⟨-x.2, hneg hx.2⟩))
        (a₂ := ((y.1 : Qe (4 * L)), ⟨-y.2, hneg hy.2⟩)) he
      exact ⟨neg_injective (congrArg (fun p => (p.2 : ℝ)) he'), congrArg Prod.fst he'⟩
    · rintro ⟨hu, hs⟩
      rw [hu, hs]
  have hrange : φ '' rectangle (4 * L) d = m9 L d := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hval x hx]
      exact ax1 hd oT _ ⟨-x.2, hneg hx.2⟩
    · intro hp
      obtain ⟨s, hs, hsp⟩ := a4R hd oT ⟨p, hp⟩
      have hu := arO.mp hp
      refine ⟨(s, -depth L p), ⟨hs, hneg hu⟩, ?_⟩
      rw [hval _ ⟨hs, hneg hu⟩, neg_neg]
      exact hsp.symm
  obtain ⟨c, hc, _, p8, hpoint⟩ :=
    df9 hd oT φ hφ abD
  let r := c.trans (Homeomorph.setCongr hrange)
  have hr : r.f8 := by
    obtain ⟨f, hf, hcf⟩ := hc
    exact ⟨f, hf, hcf⟩
  refine ⟨r, hr, ?_, ?_⟩
  · intro p
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    change depth L (c p) = -depth L p
    rw [hpoint p s hs hsp, hval _ ⟨hs, arO.mp p.property⟩]
    apply bpu (by linarith)
    rw [abs_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr
      (arO.mp p.property)) (by norm_num)) oT
  · intro s hs u
    exact (p8 s hs u).trans (hval _ ⟨hs, u.property⟩)
end dO
end
section
open Set Geometry wZ
namespace dO
local notation "P2" => (ℝ × ℝ)
theorem abiJ {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ c : m9 L d ≃ₜ m9 L d,
      c.f8 ∧ c.symm.f8 ∧
      (∀ p, depth L (c p) = depth L p) ∧
      ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        (c ⟨aen L (by linarith) ((s : Qe (4 * L)), u),
          ax1 hd oT _ u⟩ : P2) =
          aen L (by linarith)
            (((s + (L - (L / d) * u) : ℝ) : Qe (4 * L)), u) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by positivity⟩
  let shift : ℝ → ℝ := fun u ↦ L - (L / d) * u
  let A : P2 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap +
      (ContinuousAffineMap.const ℝ P2 L -
        (L / d) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have hA (x : P2) : A x = (x.1 + shift x.2, x.2) := rfl
  have hshift {u : ℝ} (hu : u ∈ Icc (-d) d) : 0 ≤ shift u ∧ shift u ≤ 2 * L := by
    have hpos : 0 ≤ L / d := (div_pos hL hd).le
    have hlo := mul_le_mul_of_nonneg_left hu.1 hpos
    have hhi := mul_le_mul_of_nonneg_left hu.2 hpos
    rw [mul_neg, div_mul_cancel₀ _ hd.ne'] at hlo
    rw [div_mul_cancel₀ _ hd.ne'] at hhi
    dsimp [shift]
    constructor <;> linarith
  have hmaps : MapsTo A (rectangle (4 * L) d)
      (Icc (4 * L - 4 * L) (4 * L + 4 * L) ×ˢ Icc (-d) d) := by
    intro x hx
    rw [hA]
    exact ⟨⟨by dsimp; linarith [hx.1.1, (hshift hx.2).1],
      by dsimp; linarith [hx.1.2, (hshift hx.2).2]⟩, hx.2⟩
  have b23 : fF A (rectangle (4 * L) d) := by
    obtain ⟨K, hK, hKs, _⟩ := cpr hd oT
    exact ⟨K, hK, hKs, K.wY A⟩
  let phi : P2 → P2 := fun x ↦
    aen L hL (((x.1 + shift x.2 : ℝ) : Qe (4 * L)), x.2)
  have jw : fF phi (rectangle (4 * L) d) :=
    (mTl hL hd oT
      (c := 4 * L) (AddCircle.coe_period _)).comp b23 hmaps
  have abD : ∀ x ∈ rectangle (4 * L) d, ∀ y ∈ rectangle (4 * L) d,
      phi x = phi y ↔ x.2 = y.2 ∧
        (x.1 : Qe (4 * L)) = (y.1 : Qe (4 * L)) := by
    intro x hx y hy
    constructor
    · intro h
      have heq := cVJ hL oT
        (a₁ := (((x.1 + shift x.2 : ℝ) : Qe (4 * L)), ⟨x.2, hx.2⟩))
        (a₂ := (((y.1 + shift y.2 : ℝ) : Qe (4 * L)), ⟨y.2, hy.2⟩)) h
      have hu : x.2 = y.2 := congrArg (fun z ↦ (z.2 : ℝ)) heq
      have hs := congrArg Prod.fst heq
      change ((x.1 + shift x.2 : ℝ) : AddCircle (4 * L)) =
        ((y.1 + shift y.2 : ℝ) : Qe (4 * L)) at hs
      simp only [hu, AddCircle.coe_add] at hs
      exact ⟨hu, add_right_cancel hs⟩
    · rintro ⟨hu, hs⟩
      dsimp [phi]
      simp only [hu, hs]
  have himage : phi '' rectangle (4 * L) d = m9 L d := by
    apply Subset.antisymm
    · rintro p ⟨x, hx, rfl⟩
      exact ax1 hd oT _ ⟨x.2, hx.2⟩
    · intro p hp
      obtain ⟨s, hs, hsp⟩ := a4R hd oT ⟨p, hp⟩
      let u := depth L p
      have hu : u ∈ Icc (-d) d := arO.mp hp
      let v : ℝ := AddCircle.equivIco (4 * L) 0
        ((s : Qe (4 * L)) - (shift u : Qe (4 * L)))
      have hv : v ∈ Icc 0 (4 * L) :=
        ⟨(AddCircle.equivIco (4 * L) 0 _).property.1,
          by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0
            ((s : Qe (4 * L)) - (shift u : Qe (4 * L)))).property.2.le⟩
      have mTm : (v : Qe (4 * L)) =
          (s : Qe (4 * L)) - (shift u : Qe (4 * L)) :=
        AddCircle.coe_equivIco
      refine ⟨(v, u), ⟨hv, hu⟩, ?_⟩
      change aen L hL ((((v + shift u : ℝ) : AddCircle (4 * L))), u) = p
      rw [AddCircle.coe_add, mTm, sub_add_cancel]
      exact hsp.symm
  obtain ⟨b, hb, _hbi, p8, hpoint⟩ :=
    df9 hd oT phi jw abD
  let c := b.trans (Homeomorph.setCongr himage)
  have hc : c.f8 := by
    obtain ⟨g, hg, ag6⟩ := hb
    exact ⟨g, hg, ag6⟩
  refine ⟨c, hc, hc.symm, ?_, p8⟩
  intro p
  obtain ⟨s, hs, hsp⟩ := a4R hd oT p
  change depth L (b p) = depth L p
  rw [hpoint p s hs hsp]
  exact bpu hL
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (abs_le.mpr (arO.mp p.property)) (by norm_num)) oT) _
end dO
end
section
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem mUO
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {C : Set X}
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (v : E) (hvK : v ∈ K.vertices) (hvC : (g v : X) ∈ interior C)
    (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z))) :
    let V := K.m6 {v}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ (V.link v).space ↔ (theta z : V3) ∈ frontier C0) ∧
      ∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g v)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g v)) j) := by
  classical
  let V := K.m6 {v}
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let H' : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hg' (z : J.space) : (g z : X) = (H'.symm z : X) := hg ⟨z, hJs.subset z.property⟩
  have hvJ : v ∈ J.vertices := K.azA.c4S hvK
  have hVeq : V = J.jZ v := K.bNp hvK
  have aor : ∀ s ∈ V.faces, ∃ t ∈ (K.jZ v).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.bHa hvK hs
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact hsource ((K.jZ v).convexHull_subset_space ht (hst hzs))
  have hvV : v ∈ V.vertices := by
    rw [hVeq]
    change {v} ∈ J.faces ∧ insert v {v} ∈ J.faces
    exact ⟨hvJ, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self v)]
      using (show {v} ∈ J.faces from hvJ)⟩
  have d5b : V.jZ v = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert v s ∈ J.faces) ∧
      insert v s ∈ J.faces ∧ insert v (insert v s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert v s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hnb := J.dgd
    K.buk H' g hg' hvJ hvC B (hVeq ▸ hVB)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  let f : E → V3 := fun z => B (g z) - B (g v)
  let shift : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.id ℝ V3 - ContinuousAffineMap.const ℝ V3 (B (g v))
  have hf : V.n9 f := (n8.cVI aor).postcomp shift
  have hfi : InjOn f V.space := by
    intro x hx y hy hxy
    exact hinj hx hy (sub_left_inj.mp hxy)
  have hfp : f v = 0 := sub_self _
  have hfint : (0 : V3) ∈ interior (f '' V.space) := by
    have himage : f '' V.space = (Homeomorph.subRight (B (g v))) ''
        ((fun z => B (g z)) '' V.space) := by rw [image_image]; rfl
    rw [himage, ← Homeomorph.image_interior]
    exact ⟨B (g v), hint, sub_self _⟩
  have d4G : V.faces.Finite := K.cwl {v}
  let I := hf.afc hfi
  have hI : I.faces.Finite := hf.apx hfi d4G
  have hIs : I.space = f '' V.space := hf.akX hfi
  have mXW : (I.jZ 0).space = f '' V.space := by
    simpa only [hfp, d5b] using hf.df7 hfi hvV
  have mXX : (I.link 0).space = f '' (V.link v).space := by
    simpa only [hfp] using hf.blI hfi hvV
  have hzI : (0 : V3) ∈ I.vertices := by
    rw [hf.aTS hfi]
    exact ⟨v, hvV, hfp⟩
  obtain ⟨C0, L, T, hC, hcv, hC0, hL, hrep, hT, iM4, ahw⟩ :=
    I.fuw hI hzI
      (hIs.symm ▸ hfint) (ContinuousLinearEquiv.refl ℝ V3)
      (fun j : Fin 3 => LinearMap.proj j)
  let u : V.space ≃ₜ (I.jZ 0).space :=
    (hf.homeomorphImage d4G hfi).trans (Homeomorph.setCongr mXW.symm)
  have hu : u.f8 := ⟨f, hf.afb d4G, fun _ => rfl⟩
  let theta : V.space ≃ₜ C0 := u.trans T
  have lX : theta.f8 := hu.trans hT
  have bc1 : (V.link v).space ⊆ V.space :=
    zV (show V.link v ≤ V from fun _ hs => hs.1)
  have ace (z : V.space) : (z : E) ∈ (V.link v).space ↔ (theta z : V3) ∈ frontier C0 := by
    have hfz : f z ∈ (I.link 0).space ↔ (z : E) ∈ (V.link v).space := by
      rw [mXX]
      exact ⟨fun ⟨w, hw, he⟩ => hfi (bc1 hw) z.property he ▸ hw,
        fun hz => mem_image_of_mem f hz⟩
    exact hfz.symm.trans (iM4 (u z))
  have hmarks (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j) := ahw j (u z)
  exact ⟨C0, L, theta, hC, hcv, hC0, hL, hrep, lX, lX.symm, ace, hmarks⟩
end PoincareMT.aY.dO
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem q2P
    {E X : Type*} [Qd E] [Qg ℝ E]
    {S A M C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pL pR pC : I01 → E}
    (s : c5c A M C source pA pL pR pC cMl cMm
      f (τ ∘ alternate (1 / 4) false) f (τ ∘ alternate (1 / 4) true) f g)
    (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = B0 ∪ B1)
    (hAS : A ⊆ S) (hMS : M ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hM0 : M ∩ B0 = range pR) (hM1 : M ∩ B1 = range pL)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (y : source) {z : V2} (hz : z ∈ D) :
    (g z = g (s.jL y) ↔ z = s.jL y) ∧ (g z = g (s.jR y) ↔ z = s.jR y) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have bjP := (gUb hτ hb.le false).2
  have a2j := (gUb hτ hb.le true).2
  have hsep := mRB hτ (by norm_num : (0 : ℝ) < 1 / 4) hb.le
  have hmL (y : source) : alternate (1 / 4) false y ∈ iG :=
    (b3q hb.le false).2 y.property
  have hmR (y : source) : alternate (1 / 4) true y ∈ iG :=
    (b3q hb.le true).2 y.property
  have cwX : A ∩ f ⁻¹' (τ '' iG) = range pA := by
    simpa only [union_empty] using e2x kL hAS hA0 hA1
  have cMp : C ∩ f ⁻¹' (τ '' iG) = range pC := by
    simpa only [empty_union] using e2x kL hCS hC0 hC1
  have c5n : M ∩ f ⁻¹' (τ '' iG) = range pL ∪ range pR := by
    simpa only [union_comm] using e2x kL hMS hM0 hM1
  have hAc (t : I01) : f (pA t) = τ (alternate (1 / 4) false (cMm t)) := by
    simpa only [cMm, (b7W hb (t : ℝ)).2.2.2.2.2.2.2] using hA t
  have hLc (t : I01) : f (pL t) = τ (alternate (1 / 4) false (cMl t)) := by
    simpa only [cMl, (b7W hb (t : ℝ)).2.2.2.2.2.2.1] using hL t
  have hRc (t : I01) : f (pR t) = τ (alternate (1 / 4) true (cMl t)) := by
    simpa only [cMl, (b7W hb (t : ℝ)).2.2.2.2.1] using hR t
  have hCc (t : I01) : f (pC t) = τ (alternate (1 / 4) true (cMm t)) := by
    simpa only [cMm, (b7W hb (t : ℝ)).2.2.2.2.2.1] using hC t
  have hAL := kh6 cwX hmL bjP iRQ hAc
  have hML := kh7
    (r' := fun y : source ↦ alternate (1 / 4) true y) c5n hmL bjP
    iRP hLc hRc hsep
  have hMR := kh7
    (r' := fun y : source ↦ alternate (1 / 4) false y)
    (c5n.trans (union_comm _ _)) hmR a2j
    iRP hRc hLc hsep.symm
  have hCR := kh6 cMp hmR a2j iRQ hCc
  have hAR := kh8
    (r' := fun y : source ↦ alternate (1 / 4) false y) cwX hmR hAc hsep.symm
  have hCL := kh8
    (r' := fun y : source ↦ alternate (1 / 4) true y) cMp hmL hCc hsep
  have cVZ (x : A) : g (s.jA x) = f x := s.fuX x
  have e2z (x : source) : g (s.jL x) = τ (alternate (1 / 4) false x) := s.q1T x
  have cV0 (x : M) : g (s.jM x) = f x := s.q1U x
  have ehI (x : source) : g (s.jR x) = τ (alternate (1 / 4) true x) := s.q1V x
  have fvg (x : C) : g (s.jC x) = f x := s.iRp x
  constructor
  · constructor
    · intro h
      rcases s.cover.symm.subset hz with
        ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · rw [cVZ, e2z] at h
        exact (s.iRK x y).mpr ((hAL x y).mp h)
      · rw [e2z, e2z] at h
        exact congrArg s.jL (bjP h)
      · rw [cV0, e2z] at h
        apply Eq.symm
        apply (s.f8T y x).mpr
        simpa only [and_comm] using (hML x y).mp h
      · rw [ehI, e2z] at h
        exact False.elim (disjoint_left.mp hsep ⟨y, rfl⟩ ⟨x, h⟩)
      · rw [fvg, e2z] at h
        exact False.elim (hCL x y h)
    · rintro rfl
      rfl
  · constructor
    · intro h
      rcases s.cover.symm.subset hz with
        ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩)
      · rw [cVZ, ehI] at h
        exact False.elim (hAR x y h)
      · rw [e2z, ehI] at h
        exact False.elim (disjoint_left.mp hsep ⟨x, h⟩ ⟨y, rfl⟩)
      · rw [cV0, ehI] at h
        exact (s.f8U x y).mpr ((hMR x y).mp h)
      · rw [ehI, ehI] at h
        exact congrArg s.jR (a2j h)
      · rw [fvg, ehI] at h
        apply Eq.symm
        apply (s.iRL y x).mpr
        simpa only [and_comm] using (hCR x y).mp h
    · rintro rfl
      rfl
end PoincareMT.aY.dO.aef
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "i0" => (0 : unitInterval)
local notation "i1" => (1 : unitInterval)
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
def iRC {Y X : Type*} [Qa Y] [Qa X]
    {D : Set Y} {Z : Set X} {g : Y → X} (hg : Qq g D) :
    C((D ∩ g ⁻¹' Z : Set Y), Z) where
  toFun x := ⟨g x, x.property.2⟩
  continuous_toFun := (hg.comp_continuous continuous_subtype_val
    (fun x ↦ x.property.1)).subtype_mk _
def mRr
    {E Y X : Type*} [Qa E] [Qa Y] [Qa X]
    {S : Set E} {R D : Set Y} {Z : Set X} {f : E → X} {g : Y → X}
    (H : S ≃ₜ R) (hRD : R ⊆ D) (aas : ∀ x : S, g (H x) = f x)
    {a b : S} (p : Path a b) (hmark : ∀ t : I01, f (p t) ∈ Z)
    {x y : (D ∩ g ⁻¹' Z : Set Y)} (hx : (x : Y) = H a) (hy : (y : Y) = H b) :
    Path x y where
  toFun t := ⟨H (p t), hRD (H (p t)).property, by
    change g (H (p t)) ∈ Z
    rw [aas]
    exact hmark t⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp H.continuous).comp p.continuous).subtype_mk _
  source' := Subtype.ext (by simpa only [p.source] using hx.symm)
  target' := Subtype.ext (by simpa only [p.target] using hy.symm)
def mRs {Y : Type*} [Qa Y] (q : I01 ≃ₜ Y) :
    Path (q i0) (q i1) where
  toFun := q
  continuous_toFun := q.continuous
  source' := rfl
  target' := rfl
theorem aa4V
    {Y X : Type*} [Qa Y] [Qa X]
    {D : Set Y} {Z : Set X} {g : Y → X} (hg : Qq g D)
    (q : I01 ≃ₜ (D ∩ g ⁻¹' Z : Set Y)) {x y : (D ∩ g ⁻¹' Z : Set Y)}
    (hx : q i0 = x) (hy : q i1 = y) (P : Path x y) :
    (((mRs q).cast hx.symm hy.symm).map
      (iRC hg).continuous).Homotopic
        (P.map (iRC hg).continuous) :=
  (q14 q
    ((mRs q).cast hx.symm hy.symm) P).map (iRC hg)
theorem q15
    {E0 E1 X : Type*} [TopologicalSpace E0] [TopologicalSpace E1]
    [TopologicalSpace X] {S0 : Set E0} {S1 : Set E1} {Z : Set X}
    {f0 : E0 → X} {f1 : E1 → X} {g : P2 → X}
    (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (hg : ContinuousOn g T)
    (aYq : ∀ x : S0, g (n0 x) = f0 x)
    (aWN : ∀ x : S1, g (n1 x) = f1 x)
    {a0 b0 : S0} {a1 b1 u v : S1}
    (guK : (n1 a1 : P2) = n0 a0) (mRt : (n0 b0 : P2) = n1 b1)
    (α : Path u a1) (β : Path a0 b0) (γ : Path b1 v)
    (hα : ∀ t : I01, f1 (α t) ∈ Z)
    (hβ : ∀ t : I01, f0 (β t) ∈ Z)
    (hγ : ∀ t : I01, f1 (γ t) ∈ Z)
    {V : Set P2}
    (hball : c8 P2 T ((T ∩ g ⁻¹' Z) ∪ V))
    (hV : c8 ℝ V {(n1 u : P2), (n1 v : P2)})
    (rP : (n1 u : P2) ≠ n1 v)
    (kS : V ∩ g ⁻¹' Z = {(n1 u : P2), (n1 v : P2)}) :
    let B := T ∩ g ⁻¹' Z
    let G := iRC (Z := Z) hg
    c8 ℝ B {(n1 u : P2), (n1 v : P2)} ∧
    ∃ (uB aB bB vB : B) (αB : Path uB aB) (βB : Path aB bB) (γB : Path bB vB)
      (P : Path uB vB),
      (uB : P2) = n1 u ∧ (aB : P2) = n0 a0 ∧
      (bB : P2) = n0 b0 ∧ (vB : P2) = n1 v ∧
      (∀ t : I01, (αB t : P2) = n1 (α t)) ∧
      (∀ t : I01, (βB t : P2) = n0 (β t)) ∧
      (∀ t : I01, (γB t : P2) = n1 (γ t)) ∧
      P = (αB.trans βB).trans γB ∧
      (∀ t : I01, (αB.map G.continuous t : X) = f1 (α t)) ∧
      (∀ t : I01, (βB.map G.continuous t : X) = f0 (β t)) ∧
      (∀ t : I01, (γB.map G.continuous t : X) = f1 (γ t)) ∧
      P.map G.continuous =
        ((αB.map G.continuous).trans (βB.map G.continuous)).trans
          (γB.map G.continuous) ∧
      ∀ (q : I01 ≃ₜ B) (hq0 : q i0 = uB) (hq1 : q i1 = vB),
        (((mRs q).cast hq0.symm hq1.symm).map G.continuous).Homotopic
          (((αB.map G.continuous).trans (βB.map G.continuous)).trans
            (γB.map G.continuous)) := by
  let B := T ∩ g ⁻¹' Z
  have hB : c8 ℝ B {(n1 u : P2), (n1 v : P2)} :=
    aef.f8Q hball hV rP kS
  have hu : g (n1 u) ∈ Z := by
    rw [aWN]
    simpa only [α.source] using hα i0
  have ha : g (n0 a0) ∈ Z := by
    rw [aYq]
    simpa only [β.source] using hβ i0
  have hb : g (n0 b0) ∈ Z := by
    rw [aYq]
    simpa only [β.target] using hβ i1
  have hv : g (n1 v) ∈ Z := by
    rw [aWN]
    simpa only [γ.target] using hγ i1
  let uB : B := ⟨n1 u, Or.inr (n1 u).property, hu⟩
  let aB : B := ⟨n0 a0, Or.inl (n0 a0).property, ha⟩
  let bB : B := ⟨n0 b0, Or.inl (n0 b0).property, hb⟩
  let vB : B := ⟨n1 v, Or.inr (n1 v).property, hv⟩
  let αB : Path uB aB :=
    mRr n1 subset_union_right aWN α hα rfl guK.symm
  let βB : Path aB bB :=
    mRr n0 subset_union_left aYq β hβ rfl rfl
  let γB : Path bB vB :=
    mRr n1 subset_union_right aWN γ hγ mRt rfl
  let P := (αB.trans βB).trans γB
  let G := iRC (Z := Z) hg
  have hmap : P.map G.continuous =
      ((αB.map G.continuous).trans (βB.map G.continuous)).trans
        (γB.map G.continuous) := by simp only [P, Path.map_trans]
  refine ⟨hB, uB, aB, bB, vB, αB, βB, γB, P,
    rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl,
    ?_, ?_, ?_, hmap, ?_⟩
  · intro t
    exact aWN (α t)
  · intro t
    exact aYq (β t)
  · intro t
    exact aWN (γ t)
  · intro q hq0 hq1
    rw [← hmap]
    exact aa4V hg q hq0 hq1 P
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem q2f
    {E : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {M Q W Z : Set E} {a b u v : E}
    (hM : c8 (ℝ × ℝ) M (((M ∩ Q) ∪ W) ∪ Z))
    (hW : c8 ℝ W {a, b}) (hZ : c8 ℝ Z {u, v})
    (hab : a ≠ b) (huv : u ≠ v) (hWZ : Disjoint W Z)
    (hWQ : W ∩ Q = {a, b}) (hZQ : Z ∩ Q = {u, v}) :
    ∃ (L R : Set E) (c d : E),
      ({c, d} : Set E) = {u, v} ∧ c ≠ d ∧
      c8 ℝ L {a, c} ∧ c8 ℝ R {d, b} ∧
      Disjoint L R ∧ L ∪ R = M ∩ Q ∧
      L ∩ W = {a} ∧ R ∩ W = {b} ∧ L ∩ Z = {c} ∧ R ∩ Z = {d} := by
  obtain ⟨J, hJ, iRN, iRO⟩ := hM.bG2 hW
    (subset_union_right.trans subset_union_left) hab
  have hZJ : Z ⊆ J := by
    intro x hxZ
    rcases iRN.symm.subset (Or.inr hxZ) with hxW | hxJ
    · exact False.elim (Set.disjoint_left.mp hWZ hxW hxZ)
    · exact hxJ
  have gR6 : Disjoint Z {a, b} := hWZ.symm.mono Subset.rfl hW.1
  obtain ⟨L, R, c, d, hpair, hcd, hL, hR, hLR, mRz, hLZ, hZR⟩ :=
    q2g hJ hZ hZJ hab huv gR6
  have hLJ : L ⊆ J := (subset_union_left.trans subset_union_left).trans mRz.subset
  have hRJ : R ⊆ J := subset_union_right.trans mRz.subset
  have hLa : a ∈ L := hL.1 (Or.inl rfl)
  have hRb : b ∈ R := hR.1 (Or.inr rfl)
  have hWa : a ∈ W := hW.1 (Or.inl rfl)
  have hWb : b ∈ W := hW.1 (Or.inr rfl)
  have hLW : L ∩ W = {a} := by
    ext x
    constructor
    · rintro ⟨hxL, hxW⟩
      rcases iRO.subset ⟨hxW, hLJ hxL⟩ with hxa | hxb
      · exact hxa
      · exact False.elim (Set.disjoint_left.mp hLR hxL (hxb ▸ hRb))
    · rintro rfl
      exact ⟨hLa, hWa⟩
  have hRW : R ∩ W = {b} := by
    ext x
    constructor
    · rintro ⟨hxR, hxW⟩
      rcases iRO.subset ⟨hxW, hRJ hxR⟩ with hxa | hxb
      · exact False.elim (Set.disjoint_left.mp hLR (hxa ▸ hLa) hxR)
      · exact hxb
    · rintro rfl
      exact ⟨hRb, hWb⟩
  have hRZ : R ∩ Z = {d} := by rwa [inter_comm] at hZR
  have hJM : J ⊆ M := (subset_union_right.trans iRN.subset).trans hM.1
  have hcQ : c ∈ Q := (hZQ.symm.subset (hpair.subset (Or.inl rfl))).2
  have hdQ : d ∈ Q := (hZQ.symm.subset (hpair.subset (Or.inr rfl))).2
  have hLQ : L ⊆ Q := by
    intro x hxL
    rcases iRN.subset (Or.inr (hLJ hxL)) with (hxQ | hxW) | hxZ
    · exact hxQ.2
    · exact (hWQ.symm.subset (iRO.subset ⟨hxW, hLJ hxL⟩)).2
    · have heq : x = c := hLZ.subset ⟨hxL, hxZ⟩
      exact heq ▸ hcQ
  have hRQ : R ⊆ Q := by
    intro x hxR
    rcases iRN.subset (Or.inr (hRJ hxR)) with (hxQ | hxW) | hxZ
    · exact hxQ.2
    · exact (hWQ.symm.subset (iRO.subset ⟨hxW, hRJ hxR⟩)).2
    · have heq : x = d := hRZ.subset ⟨hxR, hxZ⟩
      exact heq ▸ hdQ
  have hold : L ∪ R = M ∩ Q := by
    apply Subset.antisymm
    · rintro x (hxL | hxR)
      · exact ⟨hJM (hLJ hxL), hLQ hxL⟩
      · exact ⟨hJM (hRJ hxR), hRQ hxR⟩
    · intro x hxQ
      have hxJ : x ∈ J := by
        rcases iRN.symm.subset (Or.inl (Or.inl hxQ)) with hxW | hxJ
        · exact (iRO.symm.subset (hWQ.subset ⟨hxW, hxQ.2⟩)).2
        · exact hxJ
      rcases mRz.symm.subset hxJ with (hxL | hxZ) | hxR
      · exact Or.inl hxL
      · have arW := hpair.symm.subset (hZQ.subset ⟨hxZ, hxQ.2⟩)
        rcases arW with hxc | hxd
        · exact Or.inl (hxc ▸ hL.1 (Or.inr rfl))
        · exact Or.inr (hxd ▸ hR.1 (Or.inl rfl))
      · exact Or.inr hxR
  exact ⟨L, R, c, d, hpair, hcd, hL, hR, hLR, hold, hLW, hRW, hLZ, hRZ⟩
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
def cMo : Set P2 := ({0, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1
theorem mQS : cMo ⊆ source := by
  rintro x ⟨hx, hu⟩
  rcases hx with hx | hx
  · exact ⟨by rw [hx]; norm_num, hu⟩
  · exact ⟨by rw [hx]; norm_num, hu⟩
theorem mQT : bKc = (cMo ∪ arm (-1)) ∪ arm 1 := by
  ext x
  simp only [bKc, cMo, arm, mem_union, mem_prod,
    mem_insert_iff, mem_singleton_iff]
  tauto
theorem gTY {b : ℝ} (hb : b ≤ 1) (a9D positive : Bool) :
    MapsTo (resolutionMap b a9D positive) source iG := by
  cases a9D
  · exact (b3q hb positive).1
  · exact (b3q hb positive).2
theorem khV (b : ℝ) (a9D positive : Bool) (p : P2) :
    (resolutionMap b a9D positive p).2 = p.1 := by
  cases a9D <;> rfl
theorem q1L
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ iG, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    (s0 s1 : Bool) (z : C3) (hz : z ∈ iG) :
    (τ ∘ aBL s0 s1) z ∈ F ↔ z.2 = 0 ∨ z.2 = 1 := by
  have h := hτF _ ((brR s0 s1 z).mpr hz)
  rwa [eCg] at h
theorem aa4m
    {X : Type*} {wS : Set X} (τ : C3 → X)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    (s0 s1 : Bool) (z : C3) (hz : z ∈ iG) (ht : z.2 = 0 ∨ z.2 = 1) :
    (τ ∘ aBL s0 s1) z ∈ wS := by
  apply bQ4 _ ((brR s0 s1 z).mpr hz)
  simpa only [eCg] using ht
theorem q1M
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ iG, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    {b : ℝ} (hb : b ≤ 1) (a9D positive : Bool) :
    source ∩ (τ ∘ resolutionMap b a9D positive) ⁻¹' F = cMo := by
  ext p
  constructor
  · rintro ⟨hp, hF⟩
    have ht := (hτF _ (gTY hb a9D positive hp)).mp hF
    rw [khV] at ht
    exact ⟨ht, hp.2⟩
  · intro hp
    have hpS := mQS hp
    refine ⟨hpS, (hτF _ (gTY hb a9D positive hpS)).mpr ?_⟩
    simpa only [khV, mem_insert_iff, mem_singleton_iff] using hp.1
theorem aa4n
    {X : Type*} {wS : Set X} (τ : C3 → X)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    {b : ℝ} (hb : b ≤ 1) (a9D positive : Bool) :
    MapsTo (τ ∘ resolutionMap b a9D positive) cMo wS := by
  intro p hp
  apply bQ4 _ (gTY hb a9D positive (mQS hp))
  simpa only [khV, mem_insert_iff, mem_singleton_iff] using hp.1
theorem mQU
    {X : Type*} {F : Set X} (τ : C3 → X)
    (hτF : ∀ z ∈ iG, τ z ∈ F ↔ z.2 = 0 ∨ z.2 = 1)
    {b u : ℝ} (hb : b ≤ 1) (hu : u ∈ Icc (-1 : ℝ) 1)
    (a9D positive : Bool) :
    arm u ∩ (τ ∘ resolutionMap b a9D positive) ⁻¹' F = {(0, u), (1, u)} := by
  have hQ (x : P2) (hx : x ∈ source) :
      id x ∈ (τ ∘ resolutionMap b a9D positive) ⁻¹' F ↔ x.1 = 0 ∨ x.1 = 1 := by
    have h := hτF _ (gTY hb a9D positive hx)
    simpa only [khV, mem_preimage, id_eq, Function.comp_apply] using h
  simpa only [id_eq, image_id'] using fu4 id hQ u hu
theorem mQV
    {E X : Type*} {S Q A : Set E} {F : Set X} (f : E → X)
    (hf : ∀ x ∈ S, f x ∈ F ↔ x ∈ Q) (hAS : A ⊆ S) :
    A ∩ f ⁻¹' F = A ∩ Q := by
  ext x
  exact and_congr_right fun hx ↦ hf x (hAS hx)
theorem aa4o
    {E X : Type*} {S Q : Set E} {F : Set X} (f : E → X) (c : P2 → E)
    (hf : ∀ x ∈ S, f x ∈ F ↔ x ∈ Q) (hcS : MapsTo c source S)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) :
    (c '' arm u) ∩ f ⁻¹' F = {c (0, u), c (1, u)} := by
  apply fu4 c _ u hu
  intro x hx
  exact (hf (c x) (hcS hx)).trans (hcQ x hx)
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
private theorem kib
    {E : Type*} {H K B A T Z F L : Set E}
    (hcover : H ∪ K = L) (hKB : K ⊆ B) (hTA : T ⊆ A)
    (hAB : A ∩ B = Z) (hTZ : Disjoint T Z) (hHT : H ∩ T = F) : L ∩ T = F := by
  apply Subset.antisymm
  · rintro x ⟨hxL, hxT⟩
    rcases hcover.symm.subset hxL with hxH | hxK
    · exact hHT.subset ⟨hxH, hxT⟩
    · exact False.elim (Set.disjoint_left.mp hTZ hxT (hAB.subset ⟨hTA hxT, hKB hxK⟩))
  · intro x hxF
    obtain ⟨hxH, hxT⟩ := hHT.symm.subset hxF
    exact ⟨hcover.subset (Or.inl hxH), hxT⟩
theorem q2n
    {E : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    {S Q : Set E} (hS : c8 P2 S Q) (c : Bool → P2 → E)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source S)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source)) :
    ∃ (A M C : Set E) (s0 s1 : Bool),
      c8 P2 A ((A ∩ Q) ∪ c false '' arm (adl (!s0))) ∧
      c8 P2 M
        (((M ∩ Q) ∪ c false '' arm (adl s0)) ∪
          c true '' arm (adl s1)) ∧
      c8 P2 C ((C ∩ Q) ∪ c true '' arm (adl (!s1))) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S ∧
      (c false '' source) ∩ A = c false '' arm (adl (!s0)) ∧
      (c false '' source) ∩ M = c false '' arm (adl s0) ∧
      (c true '' source) ∩ M = c true '' arm (adl s1) ∧
      (c true '' source) ∩ C = c true '' arm (adl (!s1)) ∧
      Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) := by
  obtain ⟨A0, M0, C0, s0, s1, hA0, hM0, hC0, cQL, mRH, mRI, mRJ,
      iRU, iRV, iRW, ehH⟩ :=
    aa5u hS (c false) (c true) (apZ false) (apZ true)
      (hci false) (hci true) (hcS false) (hcS true) (hcQ false) (hcQ true) hdisj
  let positive : Bool → Bool := fun i => if i then s1 else s0
  let H := fun i => c i '' aow (positive i)
  let W := fun i => c i '' arm (adl (positive i))
  let L0 := c false '' aow (!s0)
  let L1 := c true '' aow (!s1)
  let F0 := c false '' arm (adl (!s0))
  let F1 := c true '' arm (adl (!s1))
  let A := A0 \ (L0 \ F0)
  let M := M0 \ ((H false \ W false) ∪ (H true \ W true))
  let C := C0 \ (L1 \ F1)
  obtain ⟨hA, je7, aa5v, mRK, _⟩ :=
    kic hA0 (c false) (!s0) (apZ false) (hci false)
      (hcQ false) iRV rfl
  obtain ⟨hC, btb, dAM, mRL, _⟩ :=
    kic hC0 (c true) (!s1) (apZ true) (hci true)
      (hcQ true) ehH rfl
  have iRS (i : Bool) : c i '' aow (positive i) ⊆ M0 := by
    cases i
    · exact iRU
    · exact iRW
  obtain ⟨hM, iO1, kgP, _, q2o⟩ :=
    q2h hM0 c positive apZ hci hcQ iRS hdisj rfl
  have bna : A ⊆ A0 := sdiff_subset
  have kid : M ⊆ M0 := sdiff_subset
  have iRX : C ⊆ C0 := sdiff_subset
  have aa5w : Disjoint M (c false '' arm 0) :=
    q2o.mono Subset.rfl subset_union_left
  have aa5x : Disjoint M (c true '' arm 0) :=
    q2o.mono Subset.rfl subset_union_right
  have hAM : Disjoint A M := by
    apply Set.disjoint_left.mpr
    intro x hxA hxM
    exact Set.disjoint_left.mp mRK hxA (mRH.subset ⟨bna hxA, kid hxM⟩)
  have hMC : Disjoint M C := by
    apply Set.disjoint_left.mpr
    intro x hxM hxC
    exact Set.disjoint_left.mp mRL hxC (mRI.subset ⟨kid hxM, iRX hxC⟩)
  have hAC : Disjoint A C := mRJ.mono bna iRX
  have mRM : H false ∪ L0 = c false '' source := by
    change (c false '' aow s0) ∪ (c false '' aow (!s0)) = _
    rw [← image_union, mRN]
  have f8V : H true ∪ L1 = c true '' source := by
    change (c true '' aow s1) ∪ (c true '' aow (!s1)) = _
    rw [← image_union, mRN]
  have hcover : ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = S := by
    change L0 ∪ A = A0 at je7
    change (H false ∪ H true) ∪ M = M0 at iO1
    change L1 ∪ C = C0 at btb
    rw [← mRM, ← f8V]
    calc
      _ = ((L0 ∪ A) ∪ ((H false ∪ H true) ∪ M)) ∪ (L1 ∪ C) := by ac_rfl
      _ = S := by rw [je7, iO1, btb, cQL]
  have h0A : (c false '' source) ∩ A = F0 :=
    kib (by rwa [union_comm]) iRU bna mRH mRK aa5v
  have h0M : (c false '' source) ∩ M = W false :=
    kib mRM iRV kid (by rwa [inter_comm]) aa5w (kgP false)
  have h1M : (c true '' source) ∩ M = W true :=
    kib f8V ehH kid mRI aa5x (kgP true)
  have h1C : (c true '' source) ∩ C = F1 :=
    kib (by rwa [union_comm]) iRW iRX
      (by rwa [inter_comm]) mRL dAM
  have aa5y : Disjoint A (c true '' source) := by
    apply Set.disjoint_left.mpr
    intro x hxA biw
    rcases f8V.symm.subset biw with hxH | hxL
    · exact Set.disjoint_left.mp mRK hxA (mRH.subset ⟨bna hxA, iRW hxH⟩)
    · exact Set.disjoint_left.mp mRJ (bna hxA) (ehH hxL)
  have aa5z : Disjoint C (c false '' source) := by
    apply Set.disjoint_left.mpr
    intro x hxC biw
    rcases mRM.symm.subset biw with hxH | hxL
    · exact Set.disjoint_left.mp mRL hxC (mRI.subset ⟨iRU hxH, iRX hxC⟩)
    · exact Set.disjoint_left.mp mRJ (iRV hxL) (iRX hxC)
  exact ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, aa5y, aa5z⟩
end PoincareMT.aY.dO.aef
end
section
open Set Metric
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem aa3V
    {E X : Type*} [Qd E] [Qg ℝ E]
    {S A C B0 B1 : Set E} {f : E → X} {τ : C3 → X} {g : V2 → X}
    {pA pC : I01 → E}
    (s : dgZ A C source pA pC cMl cMm
      f (τ ∘ strip (1 / 4) true) f g)
    (hτ : InjOn τ iG)
    (kL : S ∩ f ⁻¹' (τ '' iG) = B0 ∪ B1) (hAS : A ⊆ S) (hCS : C ⊆ S)
    (hA0 : A ∩ B0 = range pA) (hA1 : A ∩ B1 = ∅)
    (hC0 : C ∩ B0 = ∅) (hC1 : C ∩ B1 = range pC)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (y : source) {z : V2} (hz : z ∈ D) :
    g z = g (s.jS y) ↔ z = s.jS y := by
  constructor
  · intro h
    have hinj := (gUb hτ (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      true).1
    have cwX : A ∩ f ⁻¹' (τ '' iG) = range pA := by
      simpa only [union_empty] using e2x kL hAS hA0 hA1
    have cMp : C ∩ f ⁻¹' (τ '' iG) = range pC := by
      simpa only [empty_union] using e2x kL hCS hC0 hC1
    have cVZ (x : A) : g (s.jA x) = f x := s.fuX x
    have eC5 (x : source) : g (s.jS x) = τ (strip (1 / 4) true x) := s.q2K x
    have fvg (x : C) : g (s.jC x) = f x := s.iRp x
    rcases s.cover.symm.subset hz with (⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · rw [cVZ, eC5] at h
      have hx : (x : E) ∈ A ∩ f ⁻¹' (τ '' iG) :=
        ⟨x.property, ⟨strip (1 / 4) true y,
          (b3q (by norm_num : (1 / 4 : ℝ) ≤ 1) true).1 y.property, h.symm⟩⟩
      obtain ⟨t, ht⟩ := cwX.subset hx
      have hy : cMl t = y := hinj (by
        change τ (strip (1 / 4) true ((t : ℝ), -1)) = τ (strip (1 / 4) true y)
        rw [(b7W (by norm_num : (1 / 4 : ℝ) < 1) (t : ℝ)).1, ← hA, ht]
        exact h)
      apply (s.f8T x y).mpr
      exact ⟨t, ⟨ht.symm, hy.symm⟩,
        fun u hu ↦ iRP (hu.2.symm.trans hy.symm)⟩
    · rw [eC5, eC5] at h
      exact congrArg s.jS (hinj h)
    · rw [fvg, eC5] at h
      have hx : (x : E) ∈ C ∩ f ⁻¹' (τ '' iG) :=
        ⟨x.property, ⟨strip (1 / 4) true y,
          (b3q (by norm_num : (1 / 4 : ℝ) ≤ 1) true).1 y.property, h.symm⟩⟩
      obtain ⟨t, ht⟩ := cMp.subset hx
      have hy : cMm t = y := hinj (by
        change τ (strip (1 / 4) true ((t : ℝ), 1)) = τ (strip (1 / 4) true y)
        rw [(b7W (by norm_num : (1 / 4 : ℝ) < 1) (t : ℝ)).2.1, ← hC, ht]
        exact h)
      apply Eq.symm
      apply (s.f8U y x).mpr
      exact ⟨t, ⟨hy.symm, ht.symm⟩,
        fun u hu ↦ iRQ (hu.1.symm.trans hy.symm)⟩
  · rintro rfl
    rfl
end PoincareMT.aY.dO.aef
end
section
open Set Metric Filter Geometry Geometry.SimplicialComplex
open scoped Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem abnG
    {C J : Set V3} (hC : Qh C) (hcv : Convex ℝ C)
    (hzero : (0 : V3) ∈ interior C) (hJ : IsClosed J)
    (fdY : ∀ x ∈ J, 0 < x 2) (signs : Fin 2 → Bool) :
    ∃ y ∈ frontier C, y ∉ J ∧ 0 < y 2 ∧
      ∀ i : Fin 2, if signs i then 0 < y i.castSucc else y i.castSucc < 0 := by
  let w : ℝ → V3 := fun t => ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, t]
  have hw (t : ℝ) : w t ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    change (if signs 0 then (1 : ℝ) else -1) = 0 at h0
    cases hs : signs 0 <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h0 <;> norm_num at h0
  let r : ℝ → V3 := fun t => (gauge C (w t))⁻¹ • w t
  have hrad (t : ℝ) : 0 < (gauge C (w t))⁻¹ ∧ r t ∈ frontier C :=
    hC.c5G hcv hzero (hw t)
  have hr02 : r 0 2 = 0 := by change (gauge C (w 0))⁻¹ * 0 = 0; exact mul_zero _
  have hr0 : r 0 ∉ J := by
    intro hj
    have hp := fdY (r 0) hj
    rw [hr02] at hp
    exact lt_irrefl 0 hp
  have hwc : Qo w := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] <;> fun_prop
  have hgc : Qo (fun t => gauge C (w t)) :=
    (continuous_gauge hcv (mem_interior_iff_mem_nhds.mp hzero)).comp hwc
  have hgne : gauge C (w 0) ≠ 0 := by
    intro h
    exact (hrad 0).1.ne' (by simp only [h, inv_zero])
  have hrc : ContinuousAt r 0 := (hgc.continuousAt.inv₀ hgne).smul hwc.continuousAt
  have hn : r ⁻¹' Jᶜ ∈ 𝓝 (0 : ℝ) := hrc.preimage_mem_nhds (hJ.isOpen_compl.mem_nhds hr0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  have bxE : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hε
  have hwi (i : Fin 2) : w t i.castSucc = if signs i then 1 else -1 := by
    fin_cases i <;> rfl
  refine ⟨r t, (hrad t).2, hball bxE, ?_, ?_⟩
  · change 0 < (gauge C (w t))⁻¹ * t
    exact mul_pos (hrad t).1 ht
  · intro i
    cases hs : signs i
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      change (gauge C (w t))⁻¹ * w t i.castSucc < 0
      rw [hwi]
      simp only [hs, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
      exact neg_neg_of_pos (hrad t).1
    · simp only [hs, ↓reduceIte]
      change 0 < (gauge C (w t))⁻¹ * w t i.castSucc
      rw [hwi]
      simpa only [hs, ↓reduceIte, mul_one] using (hrad t).1
theorem abnI
    {E : Type*} [Qd E] [Qg ℝ E]
    {V J : Set E} {C : Set V3} (theta : V ≃ₜ C)
    (hC : Qh C) (hcv : Convex ℝ C) (hzero : (0 : V3) ∈ interior C)
    (hJ : Qh J) (hJV : J ⊆ V)
    (fdY : ∀ x : J, 0 < (theta ⟨x, hJV x.property⟩ : V3) 2)
    (signs : Fin 2 → Bool) :
    ∃ z : V, (theta z : V3) ∈ frontier C ∧ (z : E) ∉ J ∧
      0 < (theta z : V3) 2 ∧
      ∀ i : Fin 2, if signs i then 0 < (theta z : V3) i.castSucc
        else (theta z : V3) i.castSucc < 0 := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let u : J → V := fun x => ⟨x, hJV x.property⟩
  have hu : Qo u := continuous_subtype_val.subtype_mk _
  let f : J → V3 := fun x => theta (u x)
  have hf : Qo f := continuous_subtype_val.comp (theta.continuous.comp hu)
  have hfc : Qh (range f) := isCompact_range hf
  have hfpos : ∀ y ∈ range f, 0 < y 2 := by
    rintro _ ⟨x, rfl⟩
    exact fdY x
  obtain ⟨y, auv, csQ, hy2, abnJ⟩ :=
    abnG
      hC hcv hzero hfc.isClosed hfpos signs
  have hyC : y ∈ C := hC.isClosed.closure_eq ▸ frontier_subset_closure auv
  let z : V := theta.symm ⟨y, hyC⟩
  have lX : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
  refine ⟨z, lX.symm ▸ auv, ?_, lX.symm ▸ hy2, ?_⟩
  · intro hz
    apply csQ
    refine ⟨⟨z, hz⟩, ?_⟩
    exact lX
  · intro i
    simpa only [lX] using abnJ i
open Classical in
theorem abnK
    {E X κ : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X]
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (g : E → X) (R : Set X) (S : Fin 2 → Set X)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ g z ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ g z ∈ frontier R)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ g z ∈ S i))
    (v : (M arc).vertices) (B : Qb X V3)
    (hsource : MapsTo g (K.jZ v).space B.source)
    (blK : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (bc5 : g v ∈ frontier R)
    (C0 : Set V3) (theta : (K.m6 {(v : E)}).space ≃ₜ C0)
    (hC : Qh C0) (hcv : Convex ℝ C0) (hzero : (0 : V3) ∈ interior C0)
    (ace : ∀ z : (K.m6 {(v : E)}).space,
      (z : E) ∈ ((K.m6 {(v : E)}).link v).space ↔
        (theta z : V3) ∈ frontier C0)
    (hmarks : ∀ j (z : (K.m6 {(v : E)}).space),
      ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j))
    (J : Set E) (hJ : Qh J)
    (hJV : J ⊆ (K.m6 {(v : E)}).space)
    (hJD : J ⊆ ((M reg).m6 {(v : E)}).space)
    (aso : Disjoint J (M fr).space) (signs : Fin 2 → Bool) :
    ∃ z : E, z ∈ ((M reg).m6 {(v : E)}).space ∧
      z ∈ ((K.m6 {(v : E)}).link v).space ∧ z ∉ J ∧
      z ∉ (M fr).space ∧ (∀ i, z ∉ (M (sheet i)).space) ∧
      ∀ i : Fin 2, if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
  classical
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have c5v : (v : E) ∈ (K.jZ v).space := by
    apply (K.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo g V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.bHa hvK ht
    exact hsource ((K.jZ v).convexHull_subset_space hu (htu hzt))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.aQO (M reg) (hMK reg) {(v : E)}).symm
  obtain ⟨kF, cW⟩ := wD.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource c5v)) bc5)
  have fdY (x : J) : 0 < (theta ⟨x, hJV x.property⟩ : V3) 2 := by
    have hxR : g x ∈ R := (hreg x (hVK (hJV x.property))).mp
      ((hD.subset (hJD x.property)).2)
    have hnonneg := (hmarks 2 ⟨x, hJV x.property⟩).2.mpr
      ((kF (g x) (hVB (hJV x.property))).mp hxR)
    refine lt_of_le_of_ne hnonneg ?_
    intro heq
    have aQp := (hmarks 2 ⟨x, hJV x.property⟩).1.mp heq.symm
    exact disjoint_left.mp aso x.property
      ((hfr x (hVK (hJV x.property))).mpr
        ((cW (g x) (hVB (hJV x.property))).mpr aQp))
  obtain ⟨z, avH, hzJ, hz2, abnL⟩ :=
    abnI theta hC hcv hzero
      hJ hJV fdY signs
  have hpos (j : Fin 3) (hy : 0 < (theta z : V3) j) : 0 < B (g z) j := by
    refine lt_of_le_of_ne ((hmarks j z).2.mp hy.le) ?_
    intro h
    exact hy.ne' ((hmarks j z).1.mpr h.symm)
  have ju : 0 < B (g z) 2 := hpos 2 hz2
  have hzD : (z : E) ∈ D.space := by
    apply hD.superset
    exact ⟨z.property, (hreg z (hVK z.property)).mpr
      ((kF (g z) (hVB z.property)).mpr ju.le)⟩
  have hstrict (i : Fin 2) :
      if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
    have hi := abnL i
    cases hs : signs i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    · exact lt_of_not_ge (fun h => not_le_of_gt hi ((hmarks i.castSucc z).2.mpr h))
    · exact hpos i.castSucc hi
  refine ⟨z, hzD, (ace z).mpr avH, hzJ, ?_, ?_, hstrict⟩
  · intro hf
    exact ju.ne' ((cW (g z) (hVB z.property)).mp ((hfr z (hVK z.property)).mp hf))
  · intro i hs
    have hc := ((blK i (g z) (hVB z.property)).mp
      ((aer i z (hVK z.property)).mp hs)).2
    have hi := hstrict i
    cases hsi : signs i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte, hc] at hi <;>
      exact lt_irrefl 0 hi
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
def aoj (i : Fin 2) (sign : Bool) : P2 :=
  if i = 0 then (0, if sign then 1 else -1)
  else (if sign then 1 else -1, 0)
def afy (i : Fin 2) (sign : Bool) : Set P2 :=
  segment ℝ (0, 0) (aoj i sign)
def bU5 (eps delta : Bool) : Set P2 :=
  segment ℝ (aoj 1 eps) (aoj 0 delta)
def ahI (eps delta : Bool) : Set P2 :=
  convexHull ℝ (range ![(0, 0), aoj 1 eps,
    aoj 0 delta])
def oN : Set P2 :=
  ⋃ eps : Bool, ⋃ delta : Bool, ahI eps delta
def bQ9 (eps delta : Bool) : Set P2 :=
  afy 0 delta ∪ afy 1 eps
def alP (i : Fin 2) : Set P2 :=
  afy i false ∪ afy i true
theorem dY1 (i : Fin 2) (sign : Bool) :
    aoj i sign ≠ (0, 0) := by
  fin_cases i <;> cases sign <;>
    norm_num [aoj, Fin.cases_zero, Fin.cases_succ]
theorem kkN (i : Fin 2) (sign : Bool)
    (j : Fin 2) (other : Bool) (h : (i, sign) ≠ (j, other)) :
    aoj i sign ≠ aoj j other := by
  fin_cases i <;> fin_cases j <;> cases sign <;> cases other <;>
    simp_all [aoj] <;> norm_num
theorem fvo (i : Fin 2) (sign : Bool) :
    c8 ℝ (afy i sign)
      {(0, 0), aoj i sign} := by
  have h := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap (0 : P2) (aoj i sign))
    (AffineMap.lineMap_injective ℝ (dY1 i sign).symm).injOn
  change c8 ℝ
      ((AffineMap.lineMap (0 : P2) (aoj i sign)) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap (0 : P2) (aoj i sign)) '' ({0, 1} : Set ℝ)) at h
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at h
  exact h
theorem kkM (a b : P2) (hab : a ≠ b) :
    c8 ℝ (segment ℝ a b) {a, b} := by
  have h := (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).affine_image
    (ContinuousAffineMap.lineMap a b)
    (AffineMap.lineMap_injective ℝ hab).injOn
  change c8 ℝ
      ((AffineMap.lineMap a b) '' Icc (0 : ℝ) 1)
      ((AffineMap.lineMap a b) '' ({0, 1} : Set ℝ)) at h
  rw [← segment_eq_image_lineMap, image_pair, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at h
  exact h
private theorem rbV (i : Fin 2) :
    afy i false ∩ afy i true = {(0, 0)} := by
  fin_cases i
  · apply Subset.antisymm
    · intro z hz
      rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
      rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
      norm_num [aoj, afy, Fin.cases_zero,
        Fin.cases_succ] at hzu hzv ⊢
      have h : -v = v' := by
        exact congrArg Prod.snd (hzu.trans hzv.symm)
      have hv0 : v = 0 := by linarith
      have f8F : v' = 0 := by linarith
      rw [← hzu]
      simp [hv0, f8F]
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
  · apply Subset.antisymm
    · intro z hz
      rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
      rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
      norm_num [aoj, afy, Fin.cases_zero,
        Fin.cases_succ] at hzu hzv ⊢
      have h : -v = v' := by
        exact congrArg Prod.fst (hzu.trans hzv.symm)
      have hv0 : v = 0 := by linarith
      have f8F : v' = 0 := by linarith
      rw [← hzu]
      simp [hv0, f8F]
    · rintro z rfl
      exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
theorem q3A (i : Fin 2) (sign : Bool) :
    afy i sign ∩ afy i (!sign) = {(0, 0)} := by
  cases sign
  · exact rbV i
  · simpa [inter_comm] using rbV i
theorem gVF (eps delta : Bool) :
    afy 0 delta ∩ afy 1 eps = {(0, 0)} := by
  apply Subset.antisymm
  · intro z hz
    rcases hz.1 with ⟨u, v, hu, hv, huv, hzu⟩
    rcases hz.2 with ⟨u', v', hu', hv', huv', hzv⟩
    fin_cases eps <;> fin_cases delta <;>
      norm_num [aoj, Fin.cases_zero, Fin.cases_succ] at hzu hzv ⊢
    all_goals
      have hxy := hzu.trans hzv.symm
      have hf := congrArg Prod.fst hxy
      have hs := congrArg Prod.snd hxy
      rw [← hzu]
      apply Prod.ext <;> norm_num at hf hs ⊢ <;> linarith [hu, hv, hu', hv']
  · rintro z rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
theorem bgr (eps delta : Bool) :
    c8 P2 (ahI eps delta)
      (bU5 eps delta ∪ bQ9 eps delta) := by
  let P : Polygon P2 3 :=
    ⟨![(0, 0), aoj 1 eps, aoj 0 delta]⟩
  have hP : AffineIndependent ℝ P := by
    let S : AffineSubspace ℝ P2 :=
      (affineSpan ℝ {(0 : ℝ)}).comap (LinearMap.snd ℝ ℝ ℝ).toAffineMap
    have h : AffineIndependent ℝ
        ![(aoj 1 eps), (aoj 0 delta), (0, 0)] := by
      apply affineIndependent_of_ne_of_mem_of_notMem_of_mem (s := S)
      · fin_cases eps <;> fin_cases delta <;>
          norm_num [aoj, Fin.cases_zero, Fin.cases_succ]
      · simp [S, aoj, Fin.cases_zero, Fin.cases_succ]
      · cases delta <;> norm_num [S, aoj]
      · simp [S, aoj, Fin.cases_zero, Fin.cases_succ]
    simpa [P] using h.comm_right.comm_left
  have hball := P.dgr hP
  have fq : P.boundary ℝ =
      bU5 eps delta ∪ bQ9 eps delta := by
    ext z
    simp only [Polygon.boundary, Polygon.edgeSet, affineSegment_eq_segment,
      mem_iUnion, mem_union]
    fin_cases eps <;> fin_cases delta <;>
      simp [P, bU5, bQ9, afy,
        aoj, Fin.cases_zero, Fin.cases_succ, Fin.exists_fin_succ,
        segment_symm, or_assoc, or_left_comm, or_comm]
  rw [P.dgk hP, fq] at hball
  simpa only [ahI, P] using hball
theorem dJa :
    (0, 0) ∈ ahI false false := by
  apply subset_convexHull ℝ
  simp [ahI, aoj]
private def bpF (b : Bool) : ℝ := if b then 1 else -1
private theorem mY9 (eps delta : Bool) (x : P2) :
    x ∈ ahI eps delta ↔
      0 ≤ bpF eps * x.1 ∧ 0 ≤ bpF delta * x.2 ∧
        bpF eps * x.1 + bpF delta * x.2 ≤ 1 := by
  let P : Fin 3 → P2 := ![(0, 0), aoj 1 eps, aoj 0 delta]
  let L : P2 →ₗ[ℝ] ℝ := bpF eps • LinearMap.fst ℝ ℝ ℝ
  let M : P2 →ₗ[ℝ] ℝ := bpF delta • LinearMap.snd ℝ ℝ ℝ
  have hL : convexHull ℝ (range P) ⊆ {x | 0 ≤ L x} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, L, bpF, aoj]
    · exact (convex_Ici (0 : ℝ)).linear_preimage L
  have hM : convexHull ℝ (range P) ⊆ {x | 0 ≤ M x} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, M, bpF, aoj]
    · exact (convex_Ici (0 : ℝ)).linear_preimage M
  have hLM : convexHull ℝ (range P) ⊆ {x | (L + M) x ≤ 1} := by
    apply convexHull_min
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> cases eps <;> cases delta <;>
        norm_num [P, L, M, bpF, aoj]
    · exact (convex_Iic (1 : ℝ)).linear_preimage (L + M)
  constructor
  · intro hx
    exact ⟨hL hx, hM hx, hLM hx⟩
  · rintro ⟨hx, hy, hsum⟩
    apply mem_convexHull_of_exists_fintype
      ![1 - bpF eps * x.1 - bpF delta * x.2,
        bpF eps * x.1, bpF delta * x.2] P
    · intro i
      fin_cases i <;> dsimp <;> linarith
    · simp [Fin.sum_univ_succ]
    · exact mem_range_self
    · cases eps <;> cases delta <;>
        apply Prod.ext <;> simp [P, Fin.sum_univ_succ, bpF, aoj]
private theorem rbW (sign : Bool) (x : P2) :
    x ∈ afy 0 sign ↔
      x.1 = 0 ∧ 0 ≤ bpF sign * x.2 ∧ bpF sign * x.2 ≤ 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases sign <;> simp [aoj, bpF] at hx hy ⊢ <;>
      exact ⟨hx.symm, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hy1⟩
    refine ⟨1 - bpF sign * x.2, bpF sign * x.2,
      by linarith, hy, by ring, ?_⟩
    cases sign <;> apply Prod.ext <;> simp [aoj, bpF, hx]
private theorem rbX (sign : Bool) (x : P2) :
    x ∈ afy 1 sign ↔
      x.2 = 0 ∧ 0 ≤ bpF sign * x.1 ∧ bpF sign * x.1 ≤ 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases sign <;> simp [aoj, bpF] at hx hy ⊢ <;>
      exact ⟨hy.symm, by linarith, by linarith⟩
  · rintro ⟨hy, hx, hx1⟩
    refine ⟨1 - bpF sign * x.1, bpF sign * x.1,
      by linarith, hx, by ring, ?_⟩
    cases sign <;> apply Prod.ext <;> simp [aoj, bpF, hy]
private theorem abou (eps delta : Bool) (x : P2) :
    x ∈ bU5 eps delta ↔
      0 ≤ bpF eps * x.1 ∧ 0 ≤ bpF delta * x.2 ∧
        bpF eps * x.1 + bpF delta * x.2 = 1 := by
  constructor
  · rintro ⟨u, v, hu, hv, huv, heq⟩
    have hx := congrArg Prod.fst heq
    have hy := congrArg Prod.snd heq
    cases eps <;> cases delta <;>
      simp [aoj, bpF] at hx hy ⊢ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨bpF eps * x.1, bpF delta * x.2, hx, hy, hsum, ?_⟩
    cases eps <;> cases delta <;>
      apply Prod.ext <;> simp [aoj, bpF]
theorem kkO (eps delta : Bool) :
    bU5 eps delta ∩ bQ9 eps delta =
      {aoj 0 delta, aoj 1 eps} := by
  ext x
  simp only [mem_inter_iff, bQ9, mem_union,
    abou, rbW,
    rbX, mem_insert_iff, mem_singleton_iff]
  cases eps <;> cases delta <;>
    simp [bpF, aoj, Prod.ext_iff] <;>
    constructor
  all_goals
    first
    | rintro ⟨h, h' | h'⟩ <;> rcases h with ⟨h1, h2, h3⟩ <;>
        rcases h' with ⟨h4, h5, h6⟩ <;> simp_all <;> linarith
    | rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp_all
theorem eiB (eps delta : Bool) :
    ahI eps delta ∩ ahI eps (!delta) =
      afy 1 eps := by
  ext x
  simp only [mem_inter_iff, mY9,
    rbX]
  cases eps <;> cases delta <;> simp [bpF] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨h1, h2, h3⟩; simp_all <;> linarith
theorem eiC (eps delta : Bool) :
    ahI eps delta ∩ ahI (!eps) delta =
      afy 0 delta := by
  ext x
  simp only [mem_inter_iff, mY9,
    rbW]
  cases eps <;> cases delta <;> simp [bpF] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith, by linarith⟩
    | rintro ⟨h1, h2, h3⟩; simp_all <;> linarith
theorem e3w (eps delta : Bool) :
    ahI eps delta ∩ ahI (!eps) (!delta) = {(0, 0)} := by
  ext x
  simp only [mem_inter_iff, mY9, mem_singleton_iff,
    Prod.ext_iff]
  cases eps <;> cases delta <;> simp [bpF] <;>
    constructor
  all_goals
    first
    | rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩; exact ⟨by linarith, by linarith⟩
    | rintro ⟨h1, h2⟩; simp_all
private theorem abov
    {E : Type*} [Qd E] [Qg ℝ E] [FiniteDimensional ℝ E]
    (m : E) (a : Fin 2 → Bool → E) (Q : Bool → Bool → Set E) (q : Set E)
    (eps delta : Bool)
    (hQB : c8 P2 (Q eps delta)
      ((Q eps delta ∩ q) ∪ (segment ℝ m (a 0 delta) ∪ segment ℝ m (a 1 eps))))
    (hOB : c8 ℝ (Q eps delta ∩ q) {a 0 delta, a 1 eps})
    (hUO : (segment ℝ m (a 0 delta) ∪ segment ℝ m (a 1 eps)) ∩
      (Q eps delta ∩ q) = {a 0 delta, a 1 eps})
    (d7u : segment ℝ m (a 0 delta) ∩ segment ℝ m (a 1 eps) = {m})
    (e : ∀ i sign, afy i sign ≃ₜ segment ℝ m (a i sign))
    (he : ∀ i sign, (e i sign).f8)
    (dZv : ∀ i sign (x : afy i sign),
      (e i sign x : E) = m ↔ (x : P2) = (0, 0))
    (dp0 : ∀ i sign (x : afy i sign),
      (e i sign x : E) = a i sign ↔ (x : P2) = aoj i sign) :
    ∃ f : ahI eps delta ≃ₜ Q eps delta, f.f8 ∧
      (∀ x : afy 0 delta,
        (f ⟨x, (bgr eps delta).1 (Or.inr (Or.inl x.property))⟩ : E) =
          e 0 delta x) ∧
      (∀ x : afy 1 eps,
        (f ⟨x, (bgr eps delta).1 (Or.inr (Or.inr x.property))⟩ : E) =
          e 1 eps x) := by
  have axH := gVF eps delta
  have adq (x : afy 0 delta) :
      (x : P2) ∈ afy 1 eps ↔ (e 0 delta x : E) ∈ segment ℝ m (a 1 eps) := by
    have hs : (x : P2) ∈ afy 1 eps ↔ (x : P2) = (0, 0) := by
      constructor
      · intro hx
        exact axH.subset ⟨x.property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    have ht : (e 0 delta x : E) ∈ segment ℝ m (a 1 eps) ↔ (e 0 delta x : E) = m := by
      constructor
      · intro hx
        exact d7u.subset ⟨(e 0 delta x).property, hx⟩
      · intro hx
        rw [hx]
        exact left_mem_segment ℝ _ _
    exact hs.trans ((dZv 0 delta x).symm.trans ht.symm)
  have hagree (x : P2) (hx : x ∈ afy 0 delta)
      (hy : x ∈ afy 1 eps) :
      (e 0 delta ⟨x, hx⟩ : E) = e 1 eps ⟨x, hy⟩ := by
    have hzero : x = (0, 0) := axH.subset ⟨hx, hy⟩
    exact ((dZv 0 delta ⟨x, hx⟩).mpr hzero).trans
      ((dZv 1 eps ⟨x, hy⟩).mpr hzero).symm
  obtain ⟨r, hr, hr0, hr1⟩ := Homeomorph.a8h
    (e 0 delta) (e 1 eps) (he 0 delta) (he 1 eps) adq hagree
  have ehQ : aoj 0 delta ∈ bQ9 eps delta :=
    Or.inl (right_mem_segment ℝ _ _)
  have ehR : aoj 1 eps ∈ bQ9 eps delta :=
    Or.inr (right_mem_segment ℝ _ _)
  have fwj : (r ⟨aoj 0 delta, ehQ⟩ : E) = a 0 delta :=
    (hr0 ⟨aoj 0 delta, right_mem_segment ℝ _ _⟩).trans
      ((dp0 0 delta ⟨aoj 0 delta, right_mem_segment ℝ _ _⟩).mpr rfl)
  have fwk : (r ⟨aoj 1 eps, ehR⟩ : E) = a 1 eps :=
    (hr1 ⟨aoj 1 eps, right_mem_segment ℝ _ _⟩).trans
      ((dp0 1 eps ⟨aoj 1 eps, right_mem_segment ℝ _ _⟩).mpr rfl)
  have iVd (x : bQ9 eps delta) :
      (x : P2) ∈ ({aoj 0 delta, aoj 1 eps} : Set P2) ↔
        (r x : E) ∈ ({a 0 delta, a 1 eps} : Set E) := by
    have h0 : (r x : E) = a 0 delta ↔ (x : P2) = aoj 0 delta := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwj.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 eps delta => (r y : E))
          (show x = ⟨aoj 0 delta, ehQ⟩ from Subtype.ext h)).trans fwj
    have h1 : (r x : E) = a 1 eps ↔ (x : P2) = aoj 1 eps := by
      constructor
      · intro h
        exact congrArg Subtype.val (r.injective (Subtype.ext (h.trans fwk.symm)))
      · intro h
        exact (congrArg (fun y : bQ9 eps delta => (r y : E))
          (show x = ⟨aoj 1 eps, ehR⟩ from Subtype.ext h)).trans fwk
    simp only [mem_insert_iff, mem_singleton_iff, h0, h1]
  have hOuter : c8 ℝ (bU5 eps delta)
      {aoj 0 delta, aoj 1 eps} := by
    simpa only [bU5, pair_comm] using kkM
      (aoj 1 eps) (aoj 0 delta)
      (kkN 1 eps 0 delta (by simp))
  obtain ⟨f, hf, hfR, _, _⟩ := (bgr eps delta).c42
    hQB hOuter hOB (kkO eps delta)
    (by simpa only [inter_comm] using hUO) r hr iVd
  refine ⟨f, hf, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inl x.property⟩)).trans (hr0 x)
  · intro x
    exact (congrArg Subtype.val (hfR ⟨x, Or.inr x.property⟩)).trans (hr1 x)
theorem axu (i : Fin 2) (sign : Bool) :
    afy i sign ⊆ oN := by
  intro x hx
  fin_cases i
  · exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨sign,
      (bgr false sign).1 (Or.inr (Or.inl hx))⟩⟩
  · exact mem_iUnion.mpr ⟨sign, mem_iUnion.mpr ⟨false,
      (bgr sign false).1 (Or.inr (Or.inr hx))⟩⟩
open Classical in
theorem abmT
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
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source →
        (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.m6 s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    let I := fun i : Fin 2 => ((M (sheet i)).m6 s).space
    ∃ (p : (M arc).vertices) (T : Fin 2 → Bool → Finset E),
      let a := fun i sign => (T i sign).centroid ℝ id
      let rad := fun i sign => segment ℝ m (a i sign)
      let Q := fun eps delta : Bool => {z | z ∈ J.space ∧
        (if eps then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
        if delta then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
      ∃ (H : oN ≃ₜ J.space), H.f8 ∧
        (∀ eps delta (x : ahI eps delta),
          (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            Q eps delta) ∧
        (∀ eps delta (x : ahI eps delta),
          (x : P2) ∈ ahI eps delta ↔
            (H ⟨x, by exact mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
              Q eps delta) ∧
        (∀ (i : Fin 2) (x : oN),
          (x : P2) ∈ alP i ↔
            (H x : E) ∈ I i) ∧
        (H ⟨(0, 0), by
          exact mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false,
            dJa⟩⟩⟩ : E) = m ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 0)).space =
          rad 0 delta) ∧
        (∀ eps delta, Q eps delta ∩ (M (sheet 1)).space =
          rad 1 eps) ∧
        (p : E) ∈ s ∧
        ∃ (quarter : ∀ eps delta, ahI eps delta ≃ₜ Q eps delta)
          (radius : ∀ i sign, afy i sign ≃ₜ rad i sign),
          (∀ eps delta, (quarter eps delta).f8) ∧
          (∀ i sign, (radius i sign).f8) ∧
          (∀ eps delta (x : ahI eps delta),
            (H ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
              quarter eps delta x) ∧
          (∀ i sign (x : afy i sign),
            (H ⟨x, axu i sign x.property⟩ : E) = radius i sign x) ∧
          (∀ i sign (x : afy i sign),
            (radius i sign x : E) = m ↔ (x : P2) = (0, 0)) ∧
          (∀ i sign (x : afy i sign),
            (radius i sign x : E) = a i sign ↔ (x : P2) = aoj i sign) ∧
          J.space = ((M reg).m6 s).space ∧
          Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
          (∀ v ∈ s, J.space ⊆ ((K.m6 {v}).link v).space) ∧
          (∀ i sign, a i sign ≠ m) ∧
          (∀ eps delta : Bool,
            let U := rad 0 delta ∪ rad 1 eps
            let O := Q eps delta ∩ q
            c8 P2 (Q eps delta) (O ∪ U) ∧
            c8 ℝ U {a 0 delta, a 1 eps} ∧
            c8 ℝ O {a 0 delta, a 1 eps} ∧
            U ∩ O = {a 0 delta, a 1 eps} ∧
            Q eps delta ∩ (M (sheet 0)).space = rad 0 delta ∧
            Q eps delta ∩ (M (sheet 1)).space = rad 1 eps ∧
            rad 0 delta ∩ rad 1 eps = {m}) ∧
          ∀ v : (M arc).vertices, (v : E) ∈ s → ∃ eta : Fin 2 → Bool,
            (∀ i : Fin 2,
              if eta i then
                B v (g (a i.rev false)) i.castSucc < 0 ∧
                  0 < B v (g (a i.rev true)) i.castSucc
              else
                0 < B v (g (a i.rev false)) i.castSucc ∧
                  B v (g (a i.rev true)) i.castSucc < 0) ∧
            ∀ (i : Fin 2) (sign : Bool) z, z ∈ J.space →
              ((if sign then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
                if (if eta i then sign else !sign) then 0 ≤ B v (g z) i.castSucc
                  else B v (g z) i.castSucc ≤ 0) := by
  classical
  let J := K.m6 s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  let I := fun i : Fin 2 => ((M (sheet i)).m6 s).space
  obtain ⟨p, T, hQ⟩ := abow
    hAC hAR hAF S K F hF H hH g hg abw M hMK kL reg fr arc sheet
      hreg hfr afn aer B hB s hs hcard
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ m (a i sign)
  let lam : Fin 2 → E → ℝ := fun i z => B p (g z) i.castSucc
  let side : Bool → ℝ → Prop := fun sign x => if sign then 0 ≤ x else x ≤ 0
  let Q : Bool → Bool → Set E := fun eps delta =>
    {z | z ∈ J.space ∧ side eps (lam 0 z) ∧ side delta (lam 1 z)}
  rcases hQ with ⟨hps, hpR, hJ, hJR, dYm, aso, cUm, abz,
    gaQ, hI, bpD, aDG, hcover, apo⟩
  have iVx (eps delta : Bool) :
      Q eps delta ∩ Q eps (!delta) = rad 1 eps ∧
      Q eps delta ∩ Q (!eps) delta = rad 0 delta ∧
      Q eps delta ∩ Q (!eps) (!delta) = {m} := aDG eps delta
  have rbY (i : Fin 2) : I i = rad i false ∪ rad i true := (hI i).2.2.1
  have eDO (i : Fin 2) (sign : Bool) : a i sign ≠ m := by
    obtain ⟨_, _, _, ha, _⟩ := (hI i).2.2.2.2 sign
    exact ha
  have abox (i : Fin 2) (sign : Bool) :
      c8 ℝ (rad i sign) {m, a i sign} := by
    obtain ⟨_, _, _, _, hr, _⟩ := (hI i).2.2.2.2 sign
    exact hr
  choose er her eiz gax using fun (i : Fin 2) (sign : Bool) =>
    (fvo i sign).e0f
      (abox i sign) (dY1 i sign).symm (eDO i sign).symm
  have mYE (eps delta : Bool) :=
    abov m a Q q eps delta
      (bpD eps delta).1 (bpD eps delta).2.2.1
      (bpD eps delta).2.2.2.1 (bpD eps delta).2.2.2.2.2.2
      er her eiz gax
  choose f hf aYq aWN using mYE
  have dhp (eps delta : Bool) : afy 0 delta ⊆ ahI eps delta :=
    fun _ hx => (bgr eps delta).1 (Or.inr (Or.inl hx))
  have dZs (eps delta : Bool) : afy 1 eps ⊆ ahI eps delta :=
    fun _ hx => (bgr eps delta).1 (Or.inr (Or.inr hx))
  have e3u (eps delta : Bool) : rad 0 delta ⊆ Q eps delta :=
    fun _ hx => (bpD eps delta).1.1 (Or.inr (Or.inl hx))
  have e3v (eps delta : Bool) : rad 1 eps ⊆ Q eps delta :=
    fun _ hx => (bpD eps delta).1.1 (Or.inr (Or.inr hx))
  have gay (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) ∈ afy 0 delta ↔ (f eps delta x : E) ∈ rad 0 delta :=
    (f eps delta).aH0 (er 0 delta)
      (dhp eps delta) (e3u eps delta)
      (fun z => Subtype.ext (aYq eps delta z)) x
  have gaz (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) ∈ afy 1 eps ↔ (f eps delta x : E) ∈ rad 1 eps :=
    (f eps delta).aH0 (er 1 eps)
      (dZs eps delta) (e3v eps delta)
      (fun z => Subtype.ext (aWN eps delta z)) x
  have dzJ (eps delta : Bool) : (0, 0) ∈ ahI eps delta :=
    dhp eps delta (left_mem_segment ℝ _ _)
  have dZu (eps delta : Bool) :
      (f eps delta ⟨(0, 0), dzJ eps delta⟩ : E) = m :=
    (aYq eps delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).trans
      ((eiz 0 delta ⟨(0, 0), left_mem_segment ℝ _ _⟩).mpr rfl)
  have eiA (eps delta : Bool) (x : ahI eps delta) :
      (x : P2) = (0, 0) ↔ (f eps delta x : E) = m := by
    constructor
    · intro hx
      exact (congrArg (fun z : ahI eps delta => (f eps delta z : E))
        (show x = ⟨(0, 0), dzJ eps delta⟩ from Subtype.ext hx)).trans (dZu eps delta)
    · intro hx
      exact congrArg Subtype.val ((f eps delta).injective
        (Subtype.ext (hx.trans (dZu eps delta).symm)))
  have adq (u v : Bool × Bool) (x : ahI u.1 u.2) :
      (x : P2) ∈ ahI v.1 v.2 ↔ (f u.1 u.2 x : E) ∈ Q v.1 v.2 := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨bNC, aNH⟩
    dsimp only at x ⊢
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        exact iff_of_true x.property (f eps delta x).property
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2) ∈ ahI eps (!delta) ↔
            (x : P2) ∈ afy 1 eps := by
          rw [← eiB eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q eps (!delta) ↔
            (f eps delta x : E) ∈ rad 1 eps := by
          rw [← (iVx eps delta).1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((gaz eps delta x).trans ht.symm)
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hs : (x : P2) ∈ ahI (!eps) delta ↔
            (x : P2) ∈ afy 0 delta := by
          rw [← eiC eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) delta ↔
            (f eps delta x : E) ∈ rad 0 delta := by
          rw [← (iVx eps delta).2.1]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((gay eps delta x).trans ht.symm)
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hs : (x : P2) ∈ ahI (!eps) (!delta) ↔
            (x : P2) = (0, 0) := by
          rw [← mem_singleton_iff, ← e3w eps delta]
          simp only [mem_inter_iff, x.property, true_and]
        have ht : (f eps delta x : E) ∈ Q (!eps) (!delta) ↔
            (f eps delta x : E) = m := by
          rw [← mem_singleton_iff, ← (iVx eps delta).2.2]
          simp only [mem_inter_iff, (f eps delta x).property, true_and]
        exact hs.trans ((eiA eps delta x).trans ht.symm)
  have hagree (u v : Bool × Bool) (x : P2)
      (hx : x ∈ ahI u.1 u.2) (hy : x ∈ ahI v.1 v.2) :
      (f u.1 u.2 ⟨x, hx⟩ : E) = f v.1 v.2 ⟨x, hy⟩ := by
    rcases u with ⟨eps, delta⟩
    rcases v with ⟨bNC, aNH⟩
    dsimp only at hx hy ⊢
    by_cases oQ : eps = bNC
    · subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        rfl
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hr : x ∈ afy 1 eps :=
          (eiB eps delta).subset ⟨hx, hy⟩
        exact (aWN eps delta ⟨x, hr⟩).trans (aWN eps (!delta) ⟨x, hr⟩).symm
    · have hn : bNC = !eps := Bool.eq_not_of_ne (Ne.symm oQ)
      subst bNC
      by_cases hdelta : delta = aNH
      · subst aNH
        have hr : x ∈ afy 0 delta :=
          (eiC eps delta).subset ⟨hx, hy⟩
        exact (aYq eps delta ⟨x, hr⟩).trans (aYq (!eps) delta ⟨x, hr⟩).symm
      · have hn : aNH = !delta := Bool.eq_not_of_ne (Ne.symm hdelta)
        subst aNH
        have hz : x = (0, 0) :=
          (e3w eps delta).subset ⟨hx, hy⟩
        exact ((eiA eps delta ⟨x, hx⟩).mp hz).trans
          ((eiA (!eps) (!delta) ⟨x, hy⟩).mp hz).symm
  obtain ⟨G, hG, cDx⟩ := Homeomorph.cwF
    (fun u : Bool × Bool => ahI u.1 u.2)
    (fun u : Bool × Bool => Q u.1 u.2)
    (fun u => f u.1 u.2) (fun u => hf u.1 u.2) adq hagree
  have axH : (⋃ u : Bool × Bool, ahI u.1 u.2) = oN := by
    ext x
    simp only [oN, mem_iUnion, Prod.exists]
  have bGD : (⋃ u : Bool × Bool, Q u.1 u.2) = J.space := by
    calc
      (⋃ u : Bool × Bool, Q u.1 u.2) = ⋃ eps, ⋃ delta, Q eps delta := by
        ext x
        simp only [mem_iUnion, Prod.exists]
      _ = J.space := hcover
  let G' : oN ≃ₜ J.space :=
    (Homeomorph.setCongr axH.symm).trans (G.trans (Homeomorph.setCongr bGD))
  have hG' : G'.f8 := hG.setCongr axH bGD
  have br1 (eps delta : Bool) (x : ahI eps delta) :
      (G' ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) =
        f eps delta x := cDx (eps, delta) x
  have aboy (sign : Bool) : afy 0 sign ⊆ oN :=
    fun x hx => mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨sign, dhp false sign hx⟩⟩
  have aboz (sign : Bool) : afy 1 sign ⊆ oN :=
    fun x hx => mem_iUnion.mpr ⟨sign, mem_iUnion.mpr ⟨false, dZs sign false hx⟩⟩
  have aboA (sign : Bool) : rad 0 sign ⊆ J.space :=
    fun _ hx => (e3u false sign hx).1
  have aboB (sign : Bool) : rad 1 sign ⊆ J.space :=
    fun _ hx => (e3v sign false hx).1
  have rbZ (sign : Bool) (x : oN) :
      (x : P2) ∈ afy 0 sign ↔ (G' x : E) ∈ rad 0 sign :=
    G'.aH0 (er 0 sign) (aboy sign) (aboA sign)
      (fun z => Subtype.ext ((br1 false sign ⟨z, dhp false sign z.property⟩).trans
        (aYq false sign z))) x
  have rb0 (sign : Bool) (x : oN) :
      (x : P2) ∈ afy 1 sign ↔ (G' x : E) ∈ rad 1 sign :=
    G'.aH0 (er 1 sign) (aboz sign) (aboB sign)
      (fun z => Subtype.ext ((br1 sign false ⟨z, dZs sign false z.property⟩).trans
        (aWN sign false z))) x
  refine ⟨p, T, G', hG', ?_, ?_, ?_, ?_, ?_, ?_, hps,
    f, er, hf, her, br1, ?_, eiz, gax,
    dYm, aso, cUm, abz, eDO, bpD, apo⟩
  · intro eps delta x
    rw [br1]
    exact (f eps delta x).property
  · intro eps delta x
    exact iff_of_true x.property (by rw [br1]; exact (f eps delta x).property)
  · intro i x
    fin_cases i
    · change (x : P2) ∈ afy 0 false ∪ afy 0 true ↔ (G' x : E) ∈ I 0
      rw [rbY]
      exact or_congr (rbZ false x) (rbZ true x)
    · change (x : P2) ∈ afy 1 false ∪ afy 1 true ↔ (G' x : E) ∈ I 1
      rw [rbY]
      exact or_congr (rb0 false x) (rb0 true x)
  · exact (br1 false false ⟨(0, 0), dJa⟩).trans (dZu false false)
  · intro eps delta
    exact (bpD eps delta).2.2.2.2.1
  · intro eps delta
    exact (bpD eps delta).2.2.2.2.2.1
  · intro i sign x
    fin_cases i
    · exact (br1 false sign ⟨x, dhp false sign x.property⟩).trans (aYq false sign x)
    · exact (br1 sign false ⟨x, dZs sign false x.property⟩).trans (aWN sign false x)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
open Classical in
theorem kkV
    {E X ι κ : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X]
    {e : ι → Qb X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (v : (M arc).vertices) (B : Qb X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (bc5 : (g v : X) ∉ frontier R) :
    ((M reg).m6 {(v : E)}).space =
        (K.m6 {(v : E)}).space ∧
      Disjoint (K.m6 {(v : E)}).space (M fr).space ∧
      ∀ z ∈ (K.m6 {(v : E)}).space, (g z : X) ∈ interior R := by
  classical
  let V := K.m6 {(v : E)}
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have hvA : (g v : X) ∈ A := (afn v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have hball := mYm K H g hg
    hvK (hAC hvA) B hsource n8
  have cUE : (v : E) ∉ (M fr).vertices := fun h => bc5
    ((hfr v (K.vertices_subset_space hvK)).mp ((M fr).vertices_subset_space h))
  have bSu : V.space ∩ (M fr).space = ∅ := by
    rw [K.aQO (M fr) (hMK fr) {(v : E)}]
    exact (M fr).bh1
      (Finset.singleton_nonempty (v : E)) cUE
  have hconn := hball.isConnected.isPreconnected.image (fun z => (g z : X))
    (abw.continuousOn.mono hVK)
  have kO : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' V.space) := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨w, hw, rfl⟩
    exact (bSu.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset hz)⟩).elim
  have hvR : (g v : X) ∈ interior R := by
    by_contra hn
    exact bc5 ⟨subset_closure (hAR hvA), hn⟩
  have hvV : (v : E) ∈ V.space := by
    rw [show V = K.aaB.jZ v from
      K.bNp hvK]
    apply (K.aaB.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.aaB.faces ∧
      insert (v : E) {(v : E)} ∈ K.aaB.faces
    have mYn : {(v : E)} ∈ K.aaB.faces :=
      K.azA.c4S hvK
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self] using mYn
  have lU (z : E) (hz : z ∈ V.space) : (g z : X) ∈ interior R :=
    hconn.aTT isOpen_interior kO
      ⟨g v, mem_image_of_mem _ hvV, hvR⟩ (mem_image_of_mem _ hz)
  refine ⟨?_, Set.disjoint_iff_inter_eq_empty.mpr bSu, lU⟩
  rw [← K.aQO (M reg) (hMK reg) {(v : E)}]
  exact inter_eq_left.mpr (fun z hz => (hreg z (hVK hz)).mpr (interior_subset (lU z hz)))
open Classical in
theorem ablq
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (v : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ v).space B.source)
    (n8 : (K.jZ v).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source → (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (bc5 : (g v : X) ∉ frontier R) (signs : Fin 2 → Bool) :
    let V := K.m6 {(v : E)}
    let D := (M reg).m6 {(v : E)}
    let cuts := {z | ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    c8 V3 (D.space ∩ cuts)
      {z | z ∈ D.space ∧ z ∈ cuts ∧
        (z ∈ (V.link v).space ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)} := by
  classical
  let V := K.m6 {(v : E)}
  let D := (M reg).m6 {(v : E)}
  obtain ⟨hD, aso, lU⟩ := kkV hAC hAR K H g hg abw
    M hMK reg fr arc hreg hfr afn v B hsource n8 bc5
  have hvK : (v : E) ∈ K.vertices := hMK arc v.property
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(v : E)})).trans
      K.azA.aaN.subset
  have c5v : (v : E) ∈ (K.jZ v).space := by
    apply (K.jZ v).vertices_subset_space
    change {(v : E)} ∈ K.faces ∧ insert (v : E) {(v : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (v : E)), and_self]
      using (show {(v : E)} ∈ K.faces from hvK)
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_space_iff.mp hz
    obtain ⟨u, hu, htu⟩ := K.bHa hvK ht
    exact hsource ((K.jZ v).convexHull_subset_space hu (htu hzt))
  have hvA : (g v : X) ∈ A := (afn v (K.vertices_subset_space hvK)).mp
    ((M arc).vertices_subset_space v.property)
  have aom (i : Fin 2) : B (g v) i.castSucc = 0 := by
    have hz := ((mJ (g v) (hsource c5v)).mp hvA).2
    fin_cases i
    · exact hz.1
    · exact hz.2
  have jU (z : E) (hz : z ∈ V.space) (i : Fin 2) :
      z ∈ (M (sheet i)).space ↔ B (g z) i.castSucc = 0 := by
    rw [aer i z (hVK hz), blK i (g z) (hVB hz)]
    exact and_iff_right (interior_subset (lU z hz))
  have hball := mUR K H g hg v hvK
    (hAC hvA) B hsource n8 aom signs
  dsimp only at hball ⊢
  rw [hD]
  convert hball using 1
  ext z
  constructor
  · rintro ⟨hz, hc, hl | hf | ⟨i, hi⟩⟩
    · exact ⟨hz, hc, Or.inl hl⟩
    · exact (Set.disjoint_left.mp aso hz hf).elim
    · exact ⟨hz, hc, Or.inr ⟨i, (jU z hz i).mp hi⟩⟩
  · rintro ⟨hz, hc, hl | ⟨i, hi⟩⟩
    · exact ⟨hz, hc, Or.inl hl⟩
    · exact ⟨hz, hc, Or.inr (Or.inr ⟨i, (jU z hz i).mpr hi⟩)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open scoped Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qa M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
open Classical in
theorem Step.abnS
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    (new : aSq t R wS base aEH)
    (hD2 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (T : Qb s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∃ (G : SimplicialComplex ℝ V2) (ae4 : G.space ≃ₜ G.space),
      G.faces.Finite ∧
      G.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y))} ∧
      ae4.f8 ∧ ae4.symm.f8 ∧
      Function.Involutive ae4 ∧ (∀ x : G.space, ae4 x ≠ x) ∧
      (∀ x : G.space,
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map (ae4 x)))) ∧
      (∀ (x : G.space) (y : V2), y ∈ D → (x : V2) ≠ y →
        step.projection (step.inclusion (new.map x)) =
          step.projection (step.inclusion (new.map y)) → y = (ae4 x : V2)) ∧
      (∀ x : G.space, (ae4 x : V2) ∈ Rim ↔ (x : V2) ∈ Rim) ∧
      (∀ a ∈ G.faces, a.card ≤ 2) ∧
      (∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard =
        if (v : V2) ∈ Rim then 1 else 2) ∧
      G.space ∩ Rim = (Subtype.val : G.vertices → V2) ''
        {v | (G.lJ.pZ.neighborSet v).ncard = 1} ∧
      ∃ (pieces : G.lJ.pZ.ConnectedComponent → Set V2)
        (mate : Equiv.Perm G.lJ.pZ.ConnectedComponent),
        Finite G.lJ.pZ.ConnectedComponent ∧
        (∀ A, pieces A = A.toSimpleGraph.akK (fun v => (v.val : V2))) ∧
        G.space = ⋃ A, pieces A ∧
        Pairwise (fun A B => Disjoint (pieces A) (pieces B)) ∧
        (∀ A, Qh (pieces A) ∧ IsConnected (pieces A) ∧
          IsClopen ((Subtype.val : G.space → V2) ⁻¹' pieces A)) ∧
        (∀ A, c8 ℝ (pieces A) (pieces A ∩ Rim) ∨
          ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
            P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Rim) ∧
        Function.Involutive mate ∧
        (∀ A (x : G.space), (x : V2) ∈ pieces A ↔
          (ae4 x : V2) ∈ pieces (mate A)) ∧
        (∀ A, (step.projection ∘ step.inclusion ∘ new.map) '' pieces (mate A) =
          (step.projection ∘ step.inclusion ∘ new.map) '' pieces A) ∧
        (∀ A B, A ≠ B → mate A ≠ B → Disjoint
          ((step.projection ∘ step.inclusion ∘ new.map) '' pieces A)
          ((step.projection ∘ step.inclusion ∘ new.map) '' pieces B)) ∧
        ∀ A, c8 ℝ (pieces A) (pieces A ∩ Rim) →
          mate A ≠ A ∧
          ∃ (alpha : I ≃ₜ pieces A) (beta : I ≃ₜ pieces (mate A)) (arc : ℝ → s.Carrier),
            alpha.f8 ∧ beta.f8 ∧
            (∀ u : I, ∃ hx : (alpha u : V2) ∈ G.space,
              (beta u : V2) = (ae4 ⟨alpha u, hx⟩ : V2)) ∧
            pieces A ∩ Rim = {(alpha 0 : V2), (alpha 1 : V2)} ∧
            pieces (mate A) ∩ Rim = {(beta 0 : V2), (beta 1 : V2)} ∧
            IsEmbedding (fun u : I => arc u) ∧
            e5 s.charts arc (Icc (0 : ℝ) 1) ∧
            (∀ u : I, arc u = step.projection (step.inclusion (new.map (alpha u))) ∧
              arc u = step.projection (step.inclusion (new.map (beta u)))) ∧
            (∀ x ∈ D, step.projection (step.inclusion (new.map x)) ∈
              range (fun u : I => arc u) ↔ x ∈ pieces A ∪ pieces (mate A)) ∧
            (∀ u : I, arc u ∈ frontier (s.projection ⁻¹' R) ↔ u = 0 ∨ u = 1) ∧
            ∀ u : I, u ≠ 0 → u ≠ 1 → arc u ∈ interior (s.projection ⁻¹' R) := by
  classical
  obtain ⟨G, ae4, hG, hGs, hp, bO3, hp2, c5r, bGc, bFW,
    hprim, _hgerms, hcard, hdegree, lW⟩ :=
    step.abnT new hD2
  let : Finite G.vertices := (G.asy hG).to_subtype
  let Γ := G.lJ.pZ
  let pieces := fun A : Γ.ConnectedComponent =>
    A.toSimpleGraph.akK (fun v => (v.val : V2))
  have u6 {v w : G.vertices} (hvw : Γ.Adj v w) :
      ({(v : V2), (w : V2)} : Finset V2) ∈ G.faces := by
    have h := hvw.2
    change ({v, w} : Finset G.vertices).map (Function.Embedding.subtype _) ∈ G.faces at h
    simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
      using h
  have hinter {v w a b : G.vertices} (hvw : Γ.Adj v w) (hab : Γ.Adj a b) :
      segment ℝ (v : V2) (w : V2) ∩ segment ℝ (a : V2) (b : V2) ⊆
        convexHull ℝ (({(v : V2), (w : V2)} : Set V2) ∩ {(a : V2), (b : V2)}) := by
    simpa only [Finset.coe_pair, convexHull_pair] using
      G.inter_subset_convexHull (u6 hvw) (u6 hab)
  have mo (v : G.vertices) : 0 < (Γ.neighborSet v).ncard := by
    change 0 < (G.lJ.pZ.neighborSet v).ncard
    rw [hdegree]
    split_ifs <;> norm_num
  have fwu (v : G.vertices) : (Γ.neighborSet v).ncard ≤ 2 := by
    change (G.lJ.pZ.neighborSet v).ncard ≤ 2
    rw [hdegree]
    split_ifs <;> norm_num
  have agu (A : Γ.ConnectedComponent) (v : A) : (v.val : V2) ∈ pieces A := by
    obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet v.val))).mp
      (mo v.val)
    have hw : w ∈ A.supp := A.mem_supp_of_adj_mem_supp v.property hvw
    exact ⟨v, ⟨w, hw⟩, hvw, left_mem_segment ℝ _ _⟩
  have o7 : Γ.akK (Subtype.val : G.vertices → V2) = G.space := by
    apply subset_antisymm
    · rintro x ⟨v, w, hvw, hx⟩
      exact G.convexHull_subset_space (u6 hvw)
        (by simpa only [Finset.coe_pair, convexHull_pair] using hx)
    · intro x hx
      obtain ⟨face, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
      have hpos := Finset.card_pos.mpr (G.nonempty_of_mem_faces hf)
      rcases (show face.card = 1 ∨ face.card = 2 by have := hcard face hf; omega) with h1 | h2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
        have hxv : x = v := by
          simpa only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] using hxf
        subst x
        obtain ⟨w, hvw⟩ := (Set.ncard_pos (Set.toFinite (Γ.neighborSet ⟨v, hf⟩))).mp
          (mo ⟨v, hf⟩)
        exact ⟨⟨v, hf⟩, w, hvw, left_mem_segment ℝ _ _⟩
      · obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp h2
        have hv := G.ala hf (Finset.mem_insert_self _ _)
        have hw := G.ala hf (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _))
        have hadj : Γ.Adj ⟨v, hv⟩ ⟨w, hw⟩ := by
          refine ⟨fun h => hvw (congrArg Subtype.val h), ?_⟩
          change ({(⟨v, hv⟩ : G.vertices), ⟨w, hw⟩} : Finset G.vertices).map
            (Function.Embedding.subtype _) ∈ G.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hf
        exact ⟨⟨v, hv⟩, ⟨w, hw⟩, hadj,
          by simpa only [Finset.coe_pair, convexHull_pair] using hxf⟩
  have hcover : G.space = ⋃ A, pieces A :=
    o7.symm.trans (Γ.f7o _)
  have hsub (A : Γ.ConnectedComponent) : pieces A ⊆ G.space :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨A, hx⟩)
  have hdisj : Pairwise (fun A B => Disjoint (pieces A) (pieces B)) :=
    Γ.e04 _ Subtype.val_injective
      (fun {_ _ _ _} h h' => hinter h h')
  have aap {A B : Γ.ConnectedComponent} {x : V2}
      (hx : x ∈ pieces A) (hy : x ∈ pieces B) : A = B := by
    by_contra h
    exact disjoint_left.mp (hdisj h) hx hy
  have fq (A : Γ.ConnectedComponent) : pieces A ∩ Rim =
      (fun v : A => (v.val : V2)) ''
        {v | (A.toSimpleGraph.neighborSet v).ncard = 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨v, hv, hvx⟩ := lW.subset ⟨hsub A hx.1, hx.2⟩
      let B := Γ.connectedComponentMk v
      have hvB : v ∈ B.supp := rfl
      have hBA : B = A := aap (agu B ⟨v, hvB⟩) (hvx.symm ▸ hx.1)
      have hvA : v ∈ A.supp := hBA ▸ hvB
      exact ⟨⟨v, hvA⟩, (A.co0 Γ ⟨v, hvA⟩).trans hv, hvx⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨agu A v, ?_⟩
      exact (lW.symm.subset ⟨v.val,
        (A.co0 Γ v).symm.trans hv, rfl⟩).2
  have ayf (A : Γ.ConnectedComponent) :
      c8 ℝ (pieces A) (pieces A ∩ Rim) ∨
        ∃ (n : ℕ) (P : Polygon V2 (n + 3)), Function.Injective P ∧
          P.vH ∧ P.boundary ℝ = pieces A ∧ Disjoint (pieces A) Rim := by
    by_cases aSm : ∃ v : A, (A.toSimpleGraph.neighborSet v).ncard = 1
    · left
      rw [fq]
      exact A.toSimpleGraph.kdC
        (fun v => (v.val : V2)) A.connected_toSimpleGraph
        (fun v => (A.co0 Γ v).le.trans (fwu v.val)) aSm
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
    · have htwo (v : A) : (A.toSimpleGraph.neighborSet v).ncard = 2 := by
        have hpv := mo v.val
        have hb := fwu v.val
        have heq := A.co0 Γ v
        have hn : (A.toSimpleGraph.neighborSet v).ncard ≠ 1 :=
          fun h => aSm ⟨v, h⟩
        omega
      obtain ⟨n, P, hPi, hP, hPs⟩ := A.toSimpleGraph.f7p
        (fun v => (v.val : V2)) A.connected_toSimpleGraph htwo
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun {_ _ _ _} h h' => hinter h h')
      refine Or.inr ⟨n, P, hPi, hP, hPs, disjoint_iff_inter_eq_empty.mpr ?_⟩
      rw [fq]
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨v, hv, _⟩
      exact aSm ⟨v, hv⟩
  have htop (A : Γ.ConnectedComponent) : Qh (pieces A) ∧ IsConnected (pieces A) := by
    rcases ayf A with hball | ⟨n, P, hPi, hP, hPs, _⟩
    · exact ⟨hball.isCompact, hball.isConnected⟩
    · obtain ⟨eP⟩ := P.blL hP hPi
      have hc : IsConnected (P.boundary ℝ) := isConnected_iff_connectedSpace.mpr
        (eP.connectedSpace_iff.mpr inferInstance)
      exact ⟨hPs ▸ P.bJ6, hPs ▸ hc⟩
  have htri (A : Γ.ConnectedComponent) : ∃ K : SimplicialComplex ℝ V2,
      K.faces.Finite ∧ K.space = pieces A := by
    rcases ayf A with hball | ⟨n, P, _hPi, hP, hPs, _⟩
    · obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
      exact ⟨K, hK, hKs⟩
    · exact ⟨P.aSn hP, P.bew hP,
        (P.a69 hP).trans hPs⟩
  have hclopen (A : Γ.ConnectedComponent) :
      IsClopen ((Subtype.val : G.space → V2) ⁻¹' pieces A) := by
    have hc : IsClosed ((Subtype.val : G.space → V2) ⁻¹' pieces A) :=
      (htop A).1.isClosed.preimage continuous_subtype_val
    have hcompl : ((Subtype.val : G.space → V2) ⁻¹' pieces A)ᶜ =
        ⋃ B : {B : Γ.ConnectedComponent // B ≠ A},
          (Subtype.val : G.space → V2) ⁻¹' pieces B.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨B, hxB⟩ := mem_iUnion.mp (hcover.subset x.property)
        exact mem_iUnion.mpr ⟨⟨B, fun h => hx (h ▸ hxB)⟩, hxB⟩
      · rintro hx hxA
        obtain ⟨B, hxB⟩ := mem_iUnion.mp hx
        exact B.property (aap hxB hxA)
    refine ⟨hc, isClosed_compl_iff.mp ?_⟩
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun B =>
      (htop B.val).1.isClosed.preimage continuous_subtype_val
  obtain ⟨sigma, oO, bKk⟩ := hp
  have fvL {x : V2} (hx : x ∈ G.space) : sigma x ∈ G.space := by
    rw [← bKk ⟨x, hx⟩]
    exact (ae4 ⟨x, hx⟩).property
  have ddx {x : V2} (hx : x ∈ G.space) : sigma (sigma x) = x := by
    rw [← bKk ⟨x, hx⟩, ← bKk (ae4 ⟨x, hx⟩)]
    exact congrArg Subtype.val (hp2 ⟨x, hx⟩)
  have avi : ∀ A : Γ.ConnectedComponent, ∃ B, sigma '' pieces A ⊆ pieces B := by
    intro A
    have hc := (htop A).2.image sigma (oO.continuousOn.mono (hsub A))
    obtain ⟨B, hB⟩ := hc.eh6 pieces
      (fun B => (htop B).1.isClosed)
      (by rintro _ ⟨x, hx, rfl⟩; exact hcover.subset (fvL (hsub A hx)))
      (g := ∅) (fun A B hAB => (disjoint_iff_inter_eq_empty.mp (hdisj hAB)).subset)
      (disjoint_empty _)
    exact ⟨B, subset_closure.trans hB⟩
  choose mate avi using avi
  have duq (A : Γ.ConnectedComponent) : mate (mate A) = A := by
    obtain ⟨x, hx⟩ := (htop A).2.nonempty
    have h1 := avi A (mem_image_of_mem sigma hx)
    have h2 := avi (mate A) (mem_image_of_mem sigma h1)
    rw [ddx (hsub A hx)] at h2
    exact aap h2 hx
  let perm : Equiv.Perm Γ.ConnectedComponent :=
    { toFun := mate, invFun := mate, left_inv := duq, right_inv := duq }
  have hmem (A : Γ.ConnectedComponent) (x : G.space) :
      (x : V2) ∈ pieces A ↔ (ae4 x : V2) ∈ pieces (perm A) := by
    rw [bKk]
    constructor
    · exact fun hx => avi A (mem_image_of_mem sigma hx)
    · intro hx
      have h := avi (mate A) (mem_image_of_mem sigma hx)
      rwa [duq, ddx x.property] at h
  have arT (A : Γ.ConnectedComponent) :
      (ae4.aqz (hsub A) (hsub (perm A)) (hmem A)).f8 := by
    obtain ⟨K, hK, hKs⟩ := htri A
    exact (show ae4.f8 from ⟨sigma, oO, bKk⟩).aqz
      (hsub A) (hsub (perm A)) (hmem A) K hK hKs
  let lower := step.projection ∘ step.inclusion ∘ new.map
  have mYX : e5 s.charts lower D :=
    new.afd.project step.bbv
      (step.projection.continuous.comp step.inclusion.continuous)
      step.bxG (fun k x _ => congrFun (step.ci8 k) x)
  have iVs {x : V2} (hx : x ∈ G.space) : lower (sigma x) = lower x := by
    rw [← bKk ⟨x, hx⟩]
    exact (bGc ⟨x, hx⟩).symm
  have a6E (A : Γ.ConnectedComponent) : lower '' pieces (perm A) = lower '' pieces A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub (perm A) hx
      have hxA := (hmem A ⟨sigma x, fvL hxG⟩).mpr (by
        rw [bKk, ddx hxG]
        exact hx)
      exact ⟨sigma x, hxA, iVs hxG⟩
    · rintro ⟨x, hx, rfl⟩
      have hxG := hsub A hx
      refine ⟨sigma x, ?_, iVs hxG⟩
      simpa only [bKk] using (hmem A ⟨x, hxG⟩).mp hx
  have iTC (A B : Γ.ConnectedComponent) (hAB : A ≠ B) (f44 : perm A ≠ B) :
      Disjoint (lower '' pieces A) (lower '' pieces B) := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, hxy⟩ ⟨z, hz, hzy⟩
    have hxG := hsub A hx
    have hzG := hsub B hz
    by_cases hxz : x = z
    · exact hAB (aap hx (hxz.symm ▸ hz))
    · have heq := bFW ⟨x, hxG⟩ z (hGs.subset hzG).1 hxz (hxy.trans hzy.symm)
      exact f44 (aap ((hmem A ⟨x, hxG⟩).mp hx) (heq ▸ hz))
  refine ⟨G, ae4, hG, hGs, ⟨sigma, oO, bKk⟩, bO3, hp2, c5r, bGc,
    bFW, hprim, hcard, hdegree, lW, pieces, perm, inferInstance,
    fun _ => rfl, hcover, hdisj, fun A => ⟨(htop A).1, (htop A).2, hclopen A⟩,
    ayf, duq, hmem, a6E, iTC, ?_⟩
  intro A hball
  obtain ⟨a, b, hab, aHQ⟩ := hball.brT
  have bkM : c8 ℝ (pieces A) {a, b} := by
    simpa only [aHQ] using hball
  obtain ⟨alpha, aal, erx, f0d⟩ := bkM.aDH hab
  let d := ae4.aqz (hsub A) (hsub (perm A)) (hmem A)
  have hd : d.f8 := arT A
  have hne : perm A ≠ A := by
    intro heq
    have hm : ∀ x : G.space, (x : V2) ∈ pieces A ↔ (ae4 x : V2) ∈ pieces A := by
      intro x
      simpa only [heq] using hmem A x
    let d0 := ae4.aqz (hsub A) (hsub A) hm
    obtain ⟨K, hK, hKs⟩ := htri A
    have hd0 : d0.f8 :=
      (show ae4.f8 from ⟨sigma, oO, bKk⟩).aqz
        (hsub A) (hsub A) hm K hK hKs
    let e0 := alpha.trans (d0.trans alpha.symm)
    obtain ⟨F, hF, aos⟩ := aal.trans (hd0.trans aal.symm)
    have hFI : MapsTo F (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
      intro x hx
      rw [← aos ⟨x, hx⟩]
      exact (e0 ⟨x, hx⟩).property
    obtain ⟨x, hx, hFx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
      hF.continuousOn zero_le_one hFI
    have he0 : e0 ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext ((aos ⟨x, hx⟩).trans hFx)
    have iVt : d0 (alpha ⟨x, hx⟩) = alpha ⟨x, hx⟩ := by
      have h := congrArg alpha he0
      change alpha (alpha.symm (d0 (alpha ⟨x, hx⟩))) = alpha ⟨x, hx⟩ at h
      simpa only [alpha.apply_symm_apply] using h
    exact c5r ⟨alpha ⟨x, hx⟩, hsub A (alpha ⟨x, hx⟩).property⟩
      (Subtype.ext (congrArg (fun y : pieces A => (y : V2)) iVt))
  let beta := alpha.trans d
  have aam : beta.f8 := aal.trans hd
  have ehZ (u : I) : (beta u : V2) =
      (ae4 ⟨alpha u, hsub A (alpha u).property⟩ : V2) := rfl
  have cdg : pieces A ∩ Rim = {(alpha 0 : V2), (alpha 1 : V2)} := by
    have h0 : (alpha (0 : I) : V2) = a := erx
    have h1 : (alpha (1 : I) : V2) = b := f0d
    rw [h0, h1]
    exact aHQ
  have iVu : pieces (perm A) ∩ Rim = {(beta 0 : V2), (beta 1 : V2)} := by
    ext x
    constructor
    · intro hx
      let y : pieces A := d.symm ⟨x, hx.1⟩
      have hdx : (d y : V2) = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx.1⟩)
      have hyr : (y : V2) ∈ Rim := (hprim ⟨y, hsub A y.property⟩).mp (hdx.symm ▸ hx.2)
      rcases cdg.subset ⟨y.property, hyr⟩ with h0 | h1
      · exact Or.inl (hdx.symm.trans (congrArg (fun z : pieces A => (d z : V2))
          (Subtype.ext h0)))
      · exact Or.inr (hdx.symm.trans (congrArg (fun z : pieces A => (d z : V2))
          (Subtype.ext h1)))
    · rintro (rfl | rfl)
      · exact ⟨(beta 0).property, (hprim ⟨alpha 0, hsub A (alpha 0).property⟩).mpr
          (cdg.symm.subset (Or.inl rfl)).2⟩
      · exact ⟨(beta 1).property, (hprim ⟨alpha 1, hsub A (alpha 1).property⟩).mpr
          (cdg.symm.subset (Or.inr rfl)).2⟩
  obtain ⟨l, hl, bfw⟩ := aal
  have hlD : MapsTo l (Icc (0 : ℝ) 1) D := by
    intro u hu
    rw [← bfw ⟨u, hu⟩]
    exact (hGs.subset (hsub A (alpha ⟨u, hu⟩).property)).1
  let arc := lower ∘ l
  have afn (u : I) : arc u = lower (alpha u) := congrArg lower (bfw u).symm
  have caH (u : I) : arc u = lower (beta u) :=
    (afn u).trans (bGc ⟨alpha u, hsub A (alpha u).property⟩)
  have fwv : e5 s.charts arc (Icc (0 : ℝ) 1) := by
    obtain ⟨K, hK, hKs, iVv⟩ := hl
    have h := mYX.afH K hK
      (show fF l K.space from
        ⟨K, hK, rfl, iVv⟩) (by simpa only [hKs] using hlD)
    simpa only [hKs] using h
  have fLE : Function.Injective (fun u : I => arc u) := by
    intro u v huv
    have huG := hsub A (alpha u).property
    have hvG := hsub A (alpha v).property
    by_cases heq : (alpha u : V2) = (alpha v : V2)
    · exact alpha.injective (Subtype.ext heq)
    · have hval : lower (alpha u) = lower (alpha v) := (afn u).symm.trans (huv.trans (afn v))
      have h := bFW ⟨alpha u, huG⟩ (alpha v) (hGs.subset hvG).1 heq hval
      exact (disjoint_left.mp (hdisj hne) ((hmem A ⟨alpha u, huG⟩).mp (alpha u).property)
        (h ▸ (alpha v).property)).elim
  let : T2Space s.Carrier := s.t2
  have iVw : IsEmbedding (fun u : I => arc u) :=
    (fwv.continuousOn.domRestrict.isClosedEmbedding fLE).isEmbedding
  have aHl (x : V2) (hx : x ∈ D) : lower x ∈ range (fun u : I => arc u) ↔
      x ∈ pieces A ∪ pieces (perm A) := by
    constructor
    · rintro ⟨u, hu⟩
      by_cases hxu : (alpha u : V2) = x
      · exact Or.inl (hxu ▸ (alpha u).property)
      · have hval : lower (alpha u) = lower x := (afn u).symm.trans hu
        have h := bFW ⟨alpha u, hsub A (alpha u).property⟩ x hx hxu hval
        exact Or.inr (h.symm ▸ (hmem A ⟨alpha u, hsub A (alpha u).property⟩).mp (alpha u).property)
    · rintro (hxA | hxB)
      · refine ⟨alpha.symm ⟨x, hxA⟩, ?_⟩
        change arc (alpha.symm ⟨x, hxA⟩) = lower x
        rw [afn, alpha.apply_symm_apply]
      · refine ⟨beta.symm ⟨x, hxB⟩, ?_⟩
        change arc (beta.symm ⟨x, hxB⟩) = lower x
        rw [caH, beta.apply_symm_apply]
  have kZ (u : I) : arc u ∈ frontier (s.projection ⁻¹' R) ↔ u = 0 ∨ u = 1 := by
    have hxD := (hGs.subset (hsub A (alpha u).property)).1
    have h := new.bYU ⟨alpha u, hxD⟩
    rw [step.frontier_preimage R] at h
    have ht : lower (alpha u) ∈ frontier (s.projection ⁻¹' R) ↔
        (alpha u : V2) ∈ Rim := h
    rw [afn]
    change lower (alpha u) ∈ frontier (s.projection ⁻¹' R) ↔ _
    rw [ht]
    constructor
    · intro hu
      rcases cdg.subset ⟨(alpha u).property, hu⟩ with h0 | h1
      · exact Or.inl (alpha.injective (Subtype.ext h0))
      · exact Or.inr (alpha.injective (Subtype.ext h1))
    · rintro (rfl | rfl)
      · exact (cdg.symm.subset (Or.inl rfl)).2
      · exact (cdg.symm.subset (Or.inr rfl)).2
  refine ⟨hne, alpha, beta, arc, ⟨l, hl, bfw⟩, aam,
    fun u => ⟨hsub A (alpha u).property, ehZ u⟩, cdg, iVu,
    iVw, fwv, fun u => ⟨afn u, caH u⟩, aHl, kZ, ?_⟩
  intro u hu0 hu1
  have hxD := (hGs.subset (hsub A (alpha u).property)).1
  have hin : arc u ∈ s.projection ⁻¹' R := by
    rw [afn]
    exact (step.c5z R).subset (new.inside hxD)
  have hn : arc u ∉ frontier (s.projection ⁻¹' R) := by
    rw [kZ]
    exact not_or.mpr ⟨hu0, hu1⟩
  exact (closure_sdiff_frontier (s.projection ⁻¹' R)).subset ⟨subset_closure hin, hn⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "C3" => (P2 × ℝ)
theorem rb4 (i : Bool) :
    fF (aIu i) source := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨J, hJ, hJs, _⟩, _⟩, _⟩ :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  let x := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let y := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  let a := (y.prod (if i then -y else y)).prod x
  have ha : (a : P2 → C3) = aIu i := by
    funext p
    cases i <;> rfl
  rw [← ha]
  exact ⟨J, hJ, hJs, J.wY a⟩
theorem mZd
    {E X : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X]
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V2} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (bSo : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (dhq : fF tau iG)
    (cWp : InjOn tau iG) (cEV : MapsTo tau iG K.space)
    (aer : ∀ i z, z ∈ iG →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1)) :
    ∃ c : Bool → P2 → V2,
      (∀ i, fF (c i) source ∧ InjOn (c i) source ∧
        MapsTo (c i) source (P (if i then 1 else 0)).space) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (aIu i p)) : X)) ∧
      InjOn (fun z => (g (tau z) : X)) iG ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' iG) =
        (c false '' source) ∪ (c true '' source) := by
  classical
  obtain ⟨u, hu, hvalue, cpA, yI, hunique⟩ :=
    kk2 C K F H g hH hg hsep P T M
      (fun _ => f) hinj aKo hPL himage hMK
  choose v hv bvh using fun i => (hu i).1
  let index : Bool → Fin 2 := fun i => if i then 1 else 0
  have hdiag (i : Bool) (p : P2) (hp : p ∈ source) :
      tau (aIu i p) ∈ (M (index i)).space := by
    apply (aer (index i) _ (brU i hp)).mpr
    cases i <;> simp [index, aIu]
  let c : Bool → P2 → V2 := fun i => v (index i) ∘ tau ∘ aIu i
  have hcv (i : Bool) (p : P2) (hp : p ∈ source) :
      c i p = (u (index i) ⟨tau (aIu i p), hdiag i p hp⟩ : V2) :=
    (bvh (index i) ⟨tau (aIu i p), hdiag i p hp⟩).symm
  have hcP (i : Bool) : MapsTo (c i) source (P (index i)).space := by
    intro p hp
    rw [hcv i p hp]
    exact ((aKo _).subset (u _ _).property).1
  have ccw (i : Bool) (p : P2) (hp : p ∈ source) :
      f (c i p) = (g (tau (aIu i p)) : X) := by
    rw [hcv i p hp]
    exact hvalue _ _
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hgi : InjOn (fun z => (g (tau z) : X)) iG := by
    intro z hz w hw he
    apply cWp hz hw
    have hh := congrArg F he
    simpa only [hFg _ (cEV hz), hFg _ (cEV hw)] using hh
  have hci (i : Bool) : InjOn (c i) source := by
    intro p hp q hq he
    have hh := congrArg f he
    rw [ccw i p hp, ccw i q hq] at hh
    have hd := hgi (brU i hp)
      (brU i hq) hh
    exact congrArg (fun z : C3 => (z.2, z.1.1)) hd
  refine ⟨c, fun i => ⟨(hv (index i)).comp
    (dhq.comp (rb4 i) (fun p hp => brU i hp))
      (hdiag i), hci i, hcP i⟩, ?_, ccw, hgi, ?_⟩
  · apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    exact disjoint_left.mp hdisj (hcP false hp) (he ▸ hcP true hq)
  · ext x
    constructor
    · rintro ⟨hxD, z, hz, he⟩
      have hxC : f x ∈ C := he ▸ (g (tau z)).property
      have mZe := bSo ⟨hxD, hxC⟩
      have aMW (i : Bool) (hxP : x ∈ (P (index i)).space) : x ∈ c i '' source := by
        have hxT : x ∈ (T (index i)).space := (aKo _).symm.subset ⟨hxP, hxC⟩
        have hFx : F (f x) = tau z := (congrArg F he).symm.trans (hFg _ (cEV hz))
        have hzM : tau z ∈ (M (index i)).space := by
          rw [← hFx, ← himage]
          exact ⟨x, hxT, rfl⟩
        let p : P2 := (z.2, z.1.1)
        have hp : p ∈ source := ⟨hz.2, hz.1.1⟩
        have hd : aIu i p = z := by
          have hs := (aer (index i) z hz).mp hzM
          cases i <;> norm_num [index] at hs <;>
            exact Prod.ext (Prod.ext rfl hs.symm) rfl
        refine ⟨p, hp, ?_⟩
        apply hinj (index i) (hcP i hp) hxP
        rw [ccw i p hp, hd]
        exact he
      rcases mZe with hx0 | hx1
      · exact Or.inl (aMW false hx0)
      · exact Or.inr (aMW true hx1)
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨hPD 0 (hcP false hp), aIu false p,
          brU false hp, (ccw false p hp).symm⟩
      · exact ⟨hPD 1 (hcP true hp), aIu true p,
          brU true hp, (ccw true p hp).symm⟩
theorem mYN
    {E X ι : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qa X] [T2Space X]
    (e : ι → Qb X (Fin 3 → ℝ))
    (C : Set X) (K : SimplicialComplex ℝ E)
    (F : X → E) (H : C ≃ₜ K.space) (g : E → C)
    (hH : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (hsep : ∀ x ∈ C, ∀ y : X, F x = F y → x = y)
    (P T : Fin 2 → SimplicialComplex ℝ V2)
    (M : Fin 2 → SimplicialComplex ℝ E) (f : V2 → X)
    (hinj : ∀ i, InjOn f (P i).space)
    (aKo : ∀ i, (T i).space = (P i).space ∩ f ⁻¹' C)
    (hPL : ∀ i, fF (F ∘ f) (T i).space)
    (himage : ∀ i, (F ∘ f) '' (T i).space = (M i).space)
    (hMK : ∀ i, M i ≤ K)
    {D : Set V2} (hPD : ∀ i, (P i).space ⊆ D)
    (hdisj : Disjoint (P 0).space (P 1).space)
    (bSo : D ∩ f ⁻¹' C ⊆ (P 0).space ∪ (P 1).space)
    (tau : C3 → E) (dhq : fF tau iG)
    (cWp : InjOn tau iG) (cEV : MapsTo tau iG K.space)
    (aer : ∀ i z, z ∈ iG →
      (tau z ∈ (M i).space ↔ z.1.2 = if i = 0 then z.1.1 else -z.1.1))
    (A : Fin 2 → Set V2) (alpha : ∀ i, Icc (0 : ℝ) 1 ≃ₜ A i)
    (hAP : ∀ i, A i ⊆ (P i).space)
    (mJ : ∀ i (t : Icc (0 : ℝ) 1), tau ((0, 0), t) = F (f (alpha i t))) :
    ∃ c : Bool → P2 → V2,
      (∀ i, fF (c i) source ∧
        Topology.IsEmbedding (fun p : source => c i p) ∧ MapsTo (c i) source D) ∧
      Disjoint (c false '' source) (c true '' source) ∧
      e5 e (fun z => (g (tau z) : X)) iG ∧
      Topology.IsEmbedding (fun z : iG => (g (tau z) : X)) ∧
      (∀ i p, p ∈ source → f (c i p) = (g (tau (aIu i p)) : X)) ∧
      D ∩ f ⁻¹' ((fun z => (g (tau z) : X)) '' iG) =
        (c false '' source) ∪ (c true '' source) ∧
      (∀ i (t : Icc (0 : ℝ) 1), c i (t, 0) = alpha (if i then 1 else 0) t) ∧
      (∀ i, c i '' arm 0 = A (if i then 1 else 0)) ∧
      ∀ (Z : Set X) (Q : Set V2),
        (∀ x ∈ D, f x ∈ Z ↔ x ∈ Q) →
        (∀ z ∈ iG, (g (tau z) : X) ∈ Z ↔ z.2 = 0 ∨ z.2 = 1) →
        ∀ i p, p ∈ source → (c i p ∈ Q ↔ p.1 = 0 ∨ p.1 = 1) := by
  obtain ⟨c, hc, hcd, hcv, hti, kL⟩ := mZd
    C K F H g hH hg hsep P T M f hinj aKo hPL himage hMK hPD hdisj
      bSo tau dhq cWp cEV aer
  have aar : e5 e (fun z => (g (tau z) : X)) iG := by
    obtain ⟨J, hJ, hJs, hJa⟩ := dhq
    have hm : MapsTo tau J.space K.space := by simpa only [hJs] using cEV
    have hh := abw.afH J hJ
      (show fF tau J.space from ⟨J, hJ, rfl, hJa⟩) hm
    simpa only [hJs, Function.comp_def] using hh
  have hcompact : Qh source := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace source := isCompact_iff_compactSpace.mp hcompact
  let : CompactSpace iG := isCompact_iff_compactSpace.mp
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have hce (i : Bool) : Topology.IsEmbedding (fun p : source => c i p) :=
    ((hc i).1.continuousOn.restrict.isClosedEmbedding (fun p q he =>
      Subtype.ext ((hc i).2.1 p.property q.property he))).isEmbedding
  have hte : Topology.IsEmbedding (fun z : iG => (g (tau z) : X)) :=
    (aar.continuousOn.restrict.isClosedEmbedding (fun z w he =>
      Subtype.ext (hti z.property w.property he))).isEmbedding
  have hcD (i : Bool) : MapsTo (c i) source D := fun p hp => hPD _ ((hc i).2.2 hp)
  have hcenter (i : Bool) (t : Icc (0 : ℝ) 1) :
      c i (t, 0) = alpha (if i then 1 else 0) t := by
    have hp : ((t : ℝ), (0 : ℝ)) ∈ source := ⟨t.property, by norm_num⟩
    apply hinj (if i then 1 else 0) ((hc i).2.2 hp) (hAP _ (alpha _ t).property)
    rw [hcv i _ hp]
    have hd : aIu i ((t : ℝ), 0) = (((0, 0), (t : ℝ)) : C3) := by
      cases i <;> simp [aIu]
    rw [hd]
    apply hsep _ (g _).property
    have hz : ((0, 0), (t : ℝ)) ∈ iG := ⟨⟨by norm_num, by norm_num⟩, t.property⟩
    have hgF : F (g (tau ((0, 0), t))) = tau ((0, 0), t) := by
      rw [← hH (g _)]
      have he : g (tau ((0, 0), t)) = H.symm ⟨tau ((0, 0), t), cEV hz⟩ :=
        Subtype.ext (hg ⟨tau ((0, 0), t), cEV hz⟩)
      rw [he, H.apply_symm_apply]
    exact hgF.trans (mJ _ t)
  refine ⟨c, fun i => ⟨(hc i).1, hce i, hcD i⟩, hcd, aar, hte, hcv,
    kL, hcenter, ?_, ?_⟩
  · intro i
    ext x
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      change u = 0 at hu
      subst u
      rw [hcenter i ⟨t, ht⟩]
      exact (alpha _ _).property
    · intro hx
      let t := (alpha (if i then 1 else 0)).symm ⟨x, hx⟩
      refine ⟨(t, 0), ⟨t.property, rfl⟩, ?_⟩
      exact (hcenter i t).trans (congrArg Subtype.val ((alpha _).apply_symm_apply ⟨x, hx⟩))
  · intro Z Q hfQ htQ i p hp
    rw [← hfQ _ (hcD i hp), hcv i p hp, htQ _ (brU i hp)]
    rfl
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem rcu {P L : Set V2}
    (hP : Qh P) (hPD : P ⊆ D2)
    (hL : IsOpen ((Subtype.val : D2 → V2) ⁻¹' L)) : Qh (P \ L) := by
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have ho : IsOpen ((Subtype.val : P → V2) ⁻¹' L) :=
    hL.preimage (continuous_subtype_val.subtype_mk (fun x ↦ hPD x.property))
  have heq : (Subtype.val : P → V2) '' ((Subtype.val : P → V2) ⁻¹' L)ᶜ = P \ L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨⟨x, hx⟩, hn, rfl⟩
  rw [← heq]
  exact ho.isClosed_compl.isCompact.image continuous_subtype_val
theorem aU6.mZJ
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {f : V2 → X} {R : Set X} {x y : V2}
    (C : aU6 e f R x y) (hf : e5 e f D2)
    {P Q : Set V2} (hP : Qh P) (hQ : Qh Q)
    (hPD : P ⊆ D2) (hQD : Q ⊆ D2)
    (hiP : InjOn f P) (hiQ : InjOn f Q) (hx : x ∈ P) (hy : y ∈ Q)
    (hxy : f x = f y) {O A : Set X} (hO : IsOpen O) (xQ : f x ∈ O)
    (kL : ∀ z ∈ D2, f z ∈ O → z ∈ P ∪ Q)
    (hinter : O ∩ (f '' P ∩ f '' Q) = A) :
    ∃ T : Qb X V3,
      f x ∈ T.source ∧ T.source ⊆ O ∧
      (∀ k, (e k).symm.trans T ∈ jz V3) ∧
      (∀ z ∈ T.source, z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R) ∧
      (∀ z ∈ T.source, z ∈ A ↔ z ∈ R ∧ T z 0 = 0 ∧ T z 1 = 0) ∧
      (T.source ⊆ interior R ∨
        ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
          ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) ∧
      ∃ D : aU6 e f R x y, x ∈ D.left ∧ y ∈ D.right ∧
        (T : X → V3) = D.chart ∧ T.source ⊆ D.chart.source := by
  obtain ⟨D, hxL, hyR⟩ := C.mZK
  have hPc : IsClosed (f '' (P \ D.left)) :=
    ((rcu hP hPD D.bEg).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hPD))).isClosed
  have hQc : IsClosed (f '' (Q \ D.right)) :=
    ((rcu hQ hQD D.bEh).image_of_continuousOn
      (hf.continuousOn.mono (sdiff_subset.trans hQD))).isClosed
  let W := O \ (f '' (P \ D.left) ∪ f '' (Q \ D.right))
  have hW : IsOpen W := hO.sdiff (hPc.union hQc)
  have hxW : f x ∈ W := by
    refine ⟨xQ, ?_⟩
    rintro (⟨a, ha, hfa⟩ | ⟨a, ha, hfa⟩)
    · exact ha.2 ((hiP ha.1 hx hfa).symm ▸ hxL)
    · exact ha.2 ((hiQ ha.1 hy (hfa.trans hxy)).symm ▸ hyR)
  have gS5 (z : V2) (hz : z ∈ P) (hzW : f z ∈ W) : z ∈ D.left := by
    by_contra hn
    exact hzW.2 (Or.inl ⟨z, ⟨hz, hn⟩, rfl⟩)
  have eY5 (z : V2) (hz : z ∈ Q) (hzW : f z ∈ W) : z ∈ D.right := by
    by_contra hn
    exact hzW.2 (Or.inr ⟨z, ⟨hz, hn⟩, rfl⟩)
  have eMu (z : X) (hz : z ∈ W) : z ∈ f '' P ↔ z ∈ f '' D.left := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, gS5 a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases kL a (D.b7Z ha) hz.1 with hp | hq
      · exact ⟨a, hp, rfl⟩
      · exact (disjoint_left.mp D.disjoint ha (eY5 a hq hz)).elim
  have bgg (z : X) (hz : z ∈ W) : z ∈ f '' Q ↔ z ∈ f '' D.right := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, eY5 a ha hz, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      rcases kL a (D.b70 ha) hz.1 with hp | hq
      · exact (disjoint_left.mp D.disjoint (gS5 a hp hz) ha).elim
      · exact ⟨a, hq, rfl⟩
  let T := D.chart.restrOpen W hW
  have hleft (z : X) (hz : z ∈ T.source) :
      z ∈ f '' P ↔ T z 0 = 0 ∧ z ∈ R :=
    (eMu z hz.2).trans (D.blR z hz.1)
  have hright (z : X) (hz : z ∈ T.source) :
      z ∈ f '' Q ↔ T z 1 = 0 ∧ z ∈ R :=
    (bgg z hz.2).trans (D.blS z hz.1)
  refine ⟨T, ⟨D.point, hxW⟩, fun _ hz ↦ hz.2.1, ?_, hleft, hright, ?_, ?_,
    D, hxL, hyR, rfl, fun _ hz ↦ hz.1⟩
  · intro k
    apply (amL _).mpr
    exact ((amL _).mp (D.compatible k)).mono
      ((e k).symm.trans T).open_source (fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
  · intro z hz
    rw [← hinter, mem_inter_iff, mem_inter_iff, hleft z hz, hright z hz]
    exact ⟨fun h ↦ ⟨h.2.1.2, h.2.1.1, h.2.2.1⟩,
      fun h ↦ ⟨hz.2.1, ⟨h.2.1, h.1⟩, h.2.2, h.1⟩⟩
  · rcases D.region with hin | ⟨hr, hfr⟩
    · exact Or.inl (fun _ hz ↦ hin hz.1)
    · exact Or.inr ⟨fun z hz ↦ hr z hz.1, fun z hz ↦ hfr z hz.1⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
noncomputable def bus (ε : ℝ) : C3 →ᴬ[ℝ] C3 :=
  let xy := ContinuousLinearMap.fst ℝ P2 ℝ
  let t := ContinuousLinearMap.snd ℝ P2 ℝ
  ((ε • xy).prod t).toContinuousAffineMap
theorem fwz (ε : ℝ) (z : C3) :
    bus ε z = ((ε * z.1.1, ε * z.1.2), z.2) := rfl
theorem f83 {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    MapsTo (bus ε) iG iG := by
  rintro ⟨⟨x, y⟩, t⟩ ⟨⟨hx, hy⟩, ht⟩
  change ((ε * x ∈ Icc (-1 : ℝ) 1) ∧ ε * y ∈ Icc (-1 : ℝ) 1) ∧ t ∈ Icc 0 1
  exact ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩⟩, ht⟩
theorem q28 (ε t : ℝ) :
    bus ε ((0, 0), t) = ((0, 0), t) := by
  simp [fwz]
theorem mSk {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (bus ε) := by
  intro x y h
  have h1 := congrArg (fun z : C3 ↦ z.1.1) h
  have h2 := congrArg (fun z : C3 ↦ z.1.2) h
  have ht := congrArg (fun z : C3 ↦ z.2) h
  apply Prod.ext
  · exact Prod.ext (mul_left_cancel₀ hε h1) (mul_left_cancel₀ hε h2)
  · exact ht
theorem q27 {ε : ℝ} (hε : ε ≠ 0)
    (j : Fin 2) (z : C3) :
    (bus ε z).1.2 =
      (if j = 0 then (bus ε z).1.1
        else -(bus ε z).1.1) ↔
      z.1.2 = if j = 0 then z.1.1 else -z.1.1 := by
  rw [fwz]
  split_ifs <;> simp only [← mul_neg]
  all_goals exact ⟨mul_left_cancel₀ hε, fun h ↦ congrArg (fun x ↦ ε * x) h⟩
theorem mZu (ε : ℝ) :
    fF (bus ε) iG := by
  have agg := ((aa2 (show (-1 : ℝ) < 1 by norm_num)).prod
    (aa2 (show (-1 : ℝ) < 1 by norm_num))).prod
    (aa2 (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := agg
  exact ⟨K, hK, hKs, K.wY (bus ε)⟩
theorem q25
    {X : Type*} [Qa X] {τ : C3 → X}
    (hτ : Qq τ iG) {O : Set X} (hO : IsOpen O)
    (mJ : ∀ t : I01, τ ((0, 0), t) ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ MapsTo (τ ∘ bus ε) iG O := by
  have ajU : Qh iG := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have : CompactSpace iG := isCompact_iff_compactSpace.mp ajU
  let c : I01 × iG → iG := fun p ↦ ⟨bus p.1 p.2,
    f83 p.1.property.1 p.1.property.2 p.2.property⟩
  have hc : Qo c := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I01 × iG ↦
      (((p.1 : ℝ) * (p.2 : C3).1.1, (p.1 : ℝ) * (p.2 : C3).1.2), (p.2 : C3).2))
    fun_prop
  have htc : Qo (fun p : I01 × iG ↦ τ (c p)) := hτ.domRestrict.comp hc
  have hzero : ({0} : Set I01) ×ˢ (univ : Set iG) ⊆
      (fun p : I01 × iG ↦ τ (c p)) ⁻¹' O := by
    rintro ⟨s, z⟩ ⟨hs, _⟩
    have hs0 : s = 0 := hs
    subst s
    change τ (bus 0 z) ∈ O
    simpa only [fwz, zero_mul] using
      mJ ⟨(z : C3).2, z.property.2⟩
  obtain ⟨U, V, hU, _, h0U, hUV, hprod⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ (hO.preimage htc) hzero
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU 0 (h0U (mem_singleton 0))
  let ε : ℝ := min (δ / 2) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hεU : (⟨ε, hε.le, hε1⟩ : I01) ∈ U := by
    apply hδU
    change dist ε 0 < δ
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using hεδ
  refine ⟨ε, hε, hε1, ?_⟩
  intro z hz
  exact hprod (show (⟨ε, hε.le, hε1⟩, ⟨z, hz⟩) ∈ U ×ˢ V from
    ⟨hεU, hUV (mem_univ (⟨z, hz⟩ : iG))⟩)
theorem abpN
    {F X ι : Type*} [Qd F] [Qg ℝ F] [FiniteDimensional ℝ F]
    [Qa X] {e : ι → Qb X F} {τ : C3 → X}
    (hτ : e5 e τ iG) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    e5 e (τ ∘ bus ε) iG := by
  obtain ⟨K, hK, hKs, bG5⟩ := mZu ε
  have h := hτ.afH K hK
    (show fF (bus ε) K.space from
      ⟨K, hK, rfl, bG5⟩)
    (fun z hz ↦ f83 hε hε1 (hKs.subset hz))
  exact hKs ▸ h
theorem q26
    {E : Type*} [Qd E] [Qg ℝ E]
    {sigma : C3 → E} (hσ : fF sigma iG)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    fF (sigma ∘ bus ε) iG :=
  hσ.comp (mZu ε) (f83 hε hε1)
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem q1m
    {E : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qp E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E → ℝ × ℝ} (hq : K.n9 q) (hi : InjOn q K.space)
    {v : E} (hv : v ∈ K.vertices) (hint : q v ∈ interior (q '' K.space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.link v).space := by
  classical
  let L := hq.afc hi
  have hL : L.faces.Finite := hq.apx hi hK
  have hvL : q v ∈ L.vertices := by
    rw [hq.aTS hi]
    exact ⟨v, hv, rfl⟩
  have iRd : q v ∈ interior L.space := by
    rw [hq.akX hi]
    exact hint
  have hball := L.f8D hL hvL iRd
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  obtain ⟨n, P, hPi, hP, hPb⟩ := hball.bIv
  let u := Function.invFunOn q K.space
  have hu : fF u L.space :=
    (hq.f70 hi).afb hL
  have hui : InjOn u L.space := by
    rw [hq.akX hi]
    exact Function.invFunOn_injOn_image q K.space
  have hsub : P.boundary ℝ ⊆ L.space := by
    rw [hPb]
    exact SimplicialComplex.zV
      (show L.link (q v) ≤ L from fun _ hs => hs.1)
  obtain ⟨m, Q, hQi, hQ, hQb⟩ :=
    P.brO hP hPi hu hsub (hui.mono hsub)
  have ace : (L.link (q v)).space = q '' (K.link v).space :=
    hq.blI hi hv
  have bc1 : (K.link v).space ⊆ K.space :=
    SimplicialComplex.zV (show K.link v ≤ K from fun _ hs => hs.1)
  refine ⟨m, Q, hQi, hQ, ?_⟩
  rw [hQb, hPb, ace]
  exact hi.invFunOn_image bc1
theorem aa1X
    {E : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] [Qp E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E → (Fin 2 → ℝ)} (hq : K.n9 q) (hi : InjOn q K.space)
    {v : E} (hv : v ∈ K.vertices) (hint : q v ∈ interior (q '' K.space)) :
    ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
      P.vH ∧ P.boundary ℝ = (K.link v).space := by
  let c := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have hcq : K.n9 (c ∘ q) := by
    intro face n8
    obtain ⟨a, ha⟩ := hq face n8
    exact ⟨c.toContinuousLinearMap.toContinuousAffineMap.comp a,
      fun x hx => congrArg c (ha hx)⟩
  have hci : InjOn (c ∘ q) K.space := c.injective.comp_injOn hi
  apply q1m K hK hcq hci hv
  have h := c.toHomeomorph.image_interior (q '' K.space)
  change c '' interior (q '' K.space) = interior (c '' (q '' K.space)) at h
  have hm := mem_image_of_mem c hint
  rw [h] at hm
  simpa only [image_image, Function.comp_def] using hm
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D2" => closedBall (0 : V2) 1
def q0F : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.1.1, z.1.2, z.2]
  invFun := fun z ↦ ((z 0, z 1), z 2)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def cVP : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.2, z.1.1, z.1.2]
  invFun := fun z ↦ ((z 1, z 2), z 0)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def khi : C3 ≃L[ℝ] V3 where
  toFun := fun z ↦ ![z.1.1, z.2, z.1.2]
  invFun := fun z ↦ ((z 0, z 2), z 1)
  left_inv := fun _ ↦ rfl
  right_inv := by intro z; ext i; fin_cases i <;> rfl
  map_add' := by intros; ext i; fin_cases i <;> rfl
  map_smul' := by intros; ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem mQy
    {X Y : Type*} [Qa X] [Qa Y]
    {p : X → Y} (w : a3z p) {x y : X}
    (hne : x ≠ y) (hpair : p x = p y) (hx : p x ∈ w.target) :
    (x ∈ w.left.source ∧ y ∈ w.right.source) ∨
      (x ∈ w.right.source ∧ y ∈ w.left.source) := by
  have hy : p y ∈ w.target := hpair ▸ hx
  rcases w.aS1.subset hx with hxl | hxr <;>
    rcases w.aS1.subset hy with hyl | hyr
  · exact False.elim (hne (w.left.injOn hxl hyl (by simpa only [w.aU2] using hpair)))
  · exact Or.inl ⟨hxl, hyr⟩
  · exact Or.inr ⟨hxr, hyl⟩
  · exact False.elim (hne (w.right.injOn hxr hyr (by simpa only [w.arF] using hpair)))
theorem iQP
    {X Y : Type*} [Qa X] [Qa Y]
    {p : X → Y} (w : a3z p) {A : Set X} {x y : X}
    (hxA : x ∈ A) (hyA : y ∈ A) (hne : x ≠ y)
    (hpair : p x = p y) (hx : p x ∈ w.target) :
    p x ∈ p '' (A ∩ w.left.source) ∧ p x ∈ p '' (A ∩ w.right.source) := by
  rcases mQy w hne hpair hx with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · exact ⟨⟨x, ⟨hxA, hl⟩, rfl⟩, ⟨y, ⟨hyA, hr⟩, hpair.symm⟩⟩
  · exact ⟨⟨y, ⟨hyA, hl⟩, hpair.symm⟩, ⟨x, ⟨hxA, hr⟩, rfl⟩⟩
theorem mO0
    {X Y ι : Type*} [Qa X] [Qa Y]
    (e : ι → Qb Y V3) (p : X → Y) (d : V2 → X)
    (R : Set Y) (x y : V2) (w : a3z p)
    (T : Qb Y V3) (L : V3 ≃L[ℝ] V3)
    (hne : d x ≠ d y) (hpair : p (d x) = p (d y))
    (hpoint : p (d x) ∈ T.source) (hsource : T.source ⊆ w.target)
    (hPL : ∀ k, (e k).symm.trans T ∈ jz V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.left.source) ↔
      L (T z) 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.right.source) ↔
      L (T z) 1 = 0 ∧ z ∈ R)
    (wD : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ L (T z) 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ L (T z) 2 = 0)) :
    ∃ B : dYH e p d R x y, B.chart.source = T.source := by
  let Q := T.trans L.toHomeomorph.toOpenPartialHomeomorph
  have hQs : Q.source = T.source := by ext z; simp [Q]
  have akn : ∀ k, (e k).symm.trans Q ∈ jz V3 := by
    intro k
    apply (amL _).mpr
    have h := (adV
      L.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp (hPL k).1
    exact h.mono ((e k).symm.trans Q).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1⟩, mem_univ _⟩)
  refine ⟨{
    window := w
    chart := Q
    labels := mQy w hne hpair (hsource hpoint)
    point := hQs.symm ▸ hpoint
    source := hQs ▸ hsource
    compatible := akn
    blR := ?_
    blS := ?_
    region := ?_ }, hQs⟩
  · intro z hz
    exact hleft z (hQs ▸ hz)
  · intro z hz
    exact hright z (hQs ▸ hz)
  · rcases wD with h | ⟨hR, hF⟩
    · exact Or.inl (hQs.symm ▸ h)
    · exact Or.inr ⟨fun z hz ↦ hR z (hQs ▸ hz), fun z hz ↦ hF z (hQs ▸ hz)⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace AffineSubspace
theorem q0x
    {E : Type*} [Qd E] [Qg ℝ E]
    [FiniteDimensional ℝ E] (L : AffineSubspace ℝ E)
    (hL : Module.finrank ℝ L.direction = 0) : (L : Set E).Finite := by
  apply Set.Subsingleton.finite
  intro x hx y hy
  have hxy := vsub_mem_direction hx hy
  rw [Submodule.finrank_eq_zero.mp hL, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hxy
  exact hxy
end AffineSubspace
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qa M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.mOU
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite) (hK₀ : K₀ ≤ K)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qb t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qb s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    (old : K₀.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old.val ∈ A.faces)
    (cQ : boundary = true ∨ face.card ≤ 2 ∨ old.val.card ≤ 2) :
    {w : V3 | w ∈ motion.coordinates.map 1 '' motion.source.space ∧
      w ∉ motion.bQZ.space ∧ w ∈ (motion.targets old).space}.Finite := by
  obtain ⟨T, hT, hcover⟩ :=
    motion.iQM hK hK₀ n8 hsucc hj hQ A hA old hmarked
  have hzero (L : AffineSubspace ℝ V3) (hL : L ∈ T) :
      Module.finrank ℝ L.direction = 0 :=
    cQ.elim (hT L hL).2.2.1 (hT L hL).2.2.2
  have hfinite : (⋃ L ∈ (T : Set (AffineSubspace ℝ V3)), (L : Set V3)).Finite :=
    T.finite_toSet.biUnion fun L hL => L.q0x (hzero L hL)
  apply hfinite.subset
  intro w hw
  obtain ⟨L, hL, hwL⟩ := hcover w hw.1 hw.2.1 hw.2.2
  exact mem_iUnion₂.mpr ⟨L, hL, hwL⟩
end Geometry.aaU
end
section
open Set
namespace PoincareMT.aY.dO.aef
theorem b7V.eq
    {X : Type*} [Qa X] {Z : Set X} {τ : ((ℝ × ℝ) × ℝ) → X}
    {b : ℝ} {t : unitInterval} (d e : b7V Z τ b t) : d = e := by
  rcases d with ⟨z, a, c, l, r, hz, ha, hc, hl, hr,
    ra, rc, rl, rr, U, L, R, hra, hrc, hrl, hrr, hU, hL, hR, _, _, _⟩
  rcases e with ⟨z', a', c', l', r', hz', ha', hc', hl', hr',
    ra', rc', rl', rr', U', L', R', ium, hrc', hrl', hrr', hU', hL', hR', _, _, _⟩
  have ez : z' = z := Subtype.ext (hz'.trans hz.symm)
  have ea : a' = a := Subtype.ext (ha'.trans ha.symm)
  have ec : c' = c := Subtype.ext (hc'.trans hc.symm)
  have el : l' = l := Subtype.ext (hl'.trans hl.symm)
  have er : r' = r := Subtype.ext (hr'.trans hr.symm)
  subst z' a' c' l' r'
  have era : ra = ra' := Path.ext (funext fun s ↦ Subtype.ext ((hra s).trans (ium s).symm))
  have erc : rc = rc' := Path.ext (funext fun s ↦ Subtype.ext ((hrc s).trans (hrc' s).symm))
  have erl : rl = rl' := Path.ext (funext fun s ↦ Subtype.ext ((hrl s).trans (hrl' s).symm))
  have err : rr = rr' := Path.ext (funext fun s ↦ Subtype.ext ((hrr s).trans (hrr' s).symm))
  have eU : U = U' := Path.ext (funext fun s ↦ Subtype.ext ((hU s).trans (hU' s).symm))
  have eL : L = L' := Path.ext (funext fun s ↦ Subtype.ext ((hL s).trans (hL' s).symm))
  have eR : R = R' := Path.ext (funext fun s ↦ Subtype.ext ((hR s).trans (hR' s).symm))
  subst ra' rc' rl' rr' U' L' R'
  rfl
end PoincareMT.aY.dO.aef
namespace PoincareMT.aY.dO
theorem e2t
    {E X : Type*} [Qa E] [Qa X]
    {W : Set E} {Z : Set X} {a b : E}
    (p q : Icc (0 : ℝ) 1 ≃ₜ W)
    (hp0 : (p (0 : unitInterval) : E) = a) (hp1 : (p (1 : unitInterval) : E) = b)
    (hq0 : (q (0 : unitInterval) : E) = a) (hq1 : (q (1 : unitInterval) : E) = b)
    (f : E → X) (hf : Qq f W) (hfZ : MapsTo f W Z)
    {x y : Z} (P Q : Path x y)
    (hP : ∀ s, (P s : X) = f (p s)) (hQ : ∀ s, (Q s : X) = f (q s)) :
    P.Homotopic Q :=
  kih p f hf hfZ
    ((cwV p).cast hp0.symm hp1.symm)
    ((cwV q).cast hq0.symm hq1.symm)
    (fun s ↦ (p s).property) (fun s ↦ (q s).property) P Q hP hQ
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w z
open Set Geometry PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {G : Type v} {M : Type w} {ι : Type z}
  [Qd U] [Qg ℝ U]
  [Qd G] [Qg ℝ G] [FiniteDimensional ℝ G]
  [Qp G] [Qa M]
  {e : ι → Qb M V3} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
theorem Stage.abkY (st : Stage e S f r C)
    {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    {u : U} (hu : u ∈ S.space) (hfu : f u ∈ frontier R)
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (K : SimplicialComplex ℝ G) (hK : K.faces.Finite)
    (A : SimplicialComplex ℝ G) (hAK : A ≤ K) [Fintype A.vertices]
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (J : N ≃ₜ K.space) (F : st.Carrier → G) (g : G → N)
    (hJF : ∀ x : N, (J x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier))
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [TopologicalSpace Y]
      [T2Space Y] [ConnectedSpace Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False) :
    let L := A.lJ.toPreAbstractSimplicialComplex
    LinearMap.ker (ak5 L) = LinearMap.range (apR L) ∧
      LinearMap.range (ak5 L).dualMap =
        LinearMap.ker (apR L).dualMap := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  let KL := K.lJ.toPreAbstractSimplicialComplex
  let AL := A.lJ.toPreAbstractSimplicialComplex
  have fq (z : G) (hz : z ∈ K.space) :
      (g z : st.Carrier) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact PoincareMT.aY.bUK J F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  have hpure := PoincareMT.aY.gQW
    K hK J g hg ac6
  let : ConnectedSpace N := st.q05 hDN a H ha
  let : ConnectedSpace K.space := J.connectedSpace_iff.mp inferInstance
  have hconn : IsConnected K.space := isConnected_iff_connectedSpace.mpr inferInstance
  have u6 := K.bns hK hconn
  have cVG := q03
    K hK A hAK kL hN J F g hJF hg hAs hpure ac6 hconn
  have k9 := q7G
    K hK A hAK kL hN J F g hJF hg hAs hpure ac6
  have awY := PoincareMT.aY.dtL
    K A hK hAK hN.frontier_subset J g hg fq ac6
  have f9Y (q : Edge AL) : (azV AL q).card = 2 := by
    rw [A.cwO q]
    let s : Finset G := q.val.map (Function.Embedding.subtype _)
    have hs : s ∈ A.faces := q.property.1
    have hsc : s.card = 2 := by
      simpa only [s, Finset.card_map] using q.property.2
    have ace : (A.aaQ s).vertices.ncard =
        {t : Finset G | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard := by
      simpa only [hsc] using A.a7d s
    exact ace.symm.trans (awY.2.1 s hs hsc)
  have huN := st.gTz hN hDN hNR hu hfu
  have huA : F (st.af8 u) ∈ A.space :=
    hAs.symm ▸ mem_image_of_mem F huN
  obtain ⟨s, hs, _⟩ := SimplicialComplex.mem_space_iff.mp huA
  obtain ⟨t, ht, _, htc⟩ := awY.1 s hs
  let tg : Triangle A.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
  let tv : Triangle AL := (A.aFD 3).symm tg
  have hbound := K.q7H A hAK k9 cVG f9Y tv
  have htop : Module.finrank (ZMod 2) (LinearMap.ker (ak5 AL).dualMap) =
      Module.finrank (ZMod 2) (LinearMap.ker (apR AL)) :=
    (PoincareMT.aY.q7I
      K A hK hAK hN.frontier_subset J g hg fq ac6).finrank_eq.symm
  have mWZ := (PoincareMT.aY.q7J
    K A hK hAK kL hN.frontier_subset J g hg fq ac6).2.2.2
  have hcount : 2 * Nat.card K.vertices + 2 * Nat.card (Triangle KL) +
      Nat.card (Edge AL) = 2 * Nat.card (Edge KL) + 2 * Nat.card (bgo KL) +
        Nat.card A.vertices + Nat.card (Triangle AL) := by
    rw [Nat.card_congr (K.aFD 3), Nat.card_congr (A.aFD 2),
      Nat.card_congr (K.aFD 2), Nat.card_congr (K.aFD 4),
      Nat.card_congr (A.aFD 3)]
    exact mWZ
  have j6 (x : st.Carrier) : st.endpoint x ∈ st.af8 '' S.space :=
    st.ci6.subset (mem_range_self x)
  have eAF (x : N) : (a x : st.Carrier) ∈ st.af8 '' S.space :=
    ha.subset (mem_range_self x)
  have abqu := khj KL
    K.lJ.singleton_mem hDN st.deformation j6 H eAF
    (K.buq.trans J.symm) yP
  have aJE := K.lJ.abqv
    A.lJ u6 abqu htop hbound hcount
  exact ⟨aJE, A.lJ.abqw aJE⟩
end Geometry.aaU
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E] [Qp E] (K : SimplicialComplex ℝ E)
theorem q3Q
    (hK : K.faces.Finite) (C : K.lJ.pZ.ConnectedComponent)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.aaQ {p}).space)
    (T : SimpleGraph (K.abX C).vertices)
    (hT : T ≤ (K.abX C).lJ.pZ)
    (dg9 : T.IsTree)
    (ays : (ayq
      (K.abX C).lJ.toPreAbstractSimplicialComplex T).IsTree) :
    ∃ H : (K.abX C).space ≃ₜ frontier (aoI.aqr 1),
      H.f8 := by
  classical
  let J := K.abX C
  have hJ : J.faces.Finite := hK.subset (K.aqj C)
  let : Fintype J.faces := hJ.fintype
  apply J.q3R _ _ _ T hT dg9 ays
  · intro s hs
    obtain ⟨t, ht, hst, htc⟩ := K.ehs C hpure s hs
    exact ⟨t, ht, htc, hst⟩
  · intro e he hec
    rw [K.cEA C he 3]
    exact k9 e (K.aqj C he) hec
  · intro p hp
    rw [← J.aYo, K.cVQ C hp]
    exact abz p (K.aqj C hp)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace wZ
theorem rFS {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    ∃ e : Qb (Qe (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (Qe (4 * L) × ℝ) → ℝ × ℝ) = cFo L hL := by
  obtain ⟨e, heS, heval⟩ := rMC hL hd oT
  let A : (Qe (4 * L) × ℝ) ≃ₜ (Qe (4 * L) × ℝ) :=
    (Homeomorph.addLeft ((L / 2 : ℝ) : Qe (4 * L))).prodCongr (Homeomorph.refl ℝ)
  let B : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-(L / 2), 0)).toHomeomorph
  let C := A.toOpenPartialHomeomorph.trans (e.trans B.toOpenPartialHomeomorph)
  refine ⟨C, ?_, ?_⟩
  · ext p
    change (p ∈ univ ∧ A p ∈ e.source ∧ e (A p) ∈ univ) ↔
      p ∈ univ ×ˢ Ioo (-d) d
    rw [heS]
    simp only [mem_univ, true_and, and_true, mem_prod]
    rfl
  · funext p
    change B (e (A p)) = cFo L hL p
    rw [heval]
    change (-(L / 2) +
        (aen L hL ((((L / 2 : ℝ) : Qe (4 * L)) + p.1), p.2)).1,
        0 + (aen L hL ((((L / 2 : ℝ) : Qe (4 * L)) + p.1), p.2)).2) = _
    simp only [cFo, zero_add, sub_eq_add_neg, add_comm]
theorem rGr {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = cFo L hL ∧
      ∀ a : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (OpenPartialHomeomorph.refl ℝ)).trans e ∈ jz (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨e, heS, heval⟩ := rFS hL hd oT
  refine ⟨e, heS, heval, ?_⟩
  intro a
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  apply (amL (Q.trans e)).mpr
  have hPL := (rFV hL hd oT).mono
    (Q.trans e).open_source (fun p hp => by
      have h := hp.2
      rw [heS] at h
      exact ⟨mem_univ _, h.2⟩)
  apply hPL.congr
  intro p _
  change cFo L hL ((p.1 : AddCircle (4 * L)), p.2) = e (Q p)
  rw [heval]
  rfl
end wZ
end
section
open Set Geometry
namespace Set
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
local notation "I-" => Icc (-1 : ℝ) 0
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E]
theorem c8.m1n
    {B q N Nm Np : Set E} (hB : c8 (ℝ × ℝ) B q)
    (M : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Nm)
    (P : (B ×ˢ I+ : Set (E × ℝ)) ≃ₜ Np)
    (hM : M.f8) (hP : P.f8)
    (hM0 : ∀ (x : E) (hx : x ∈ B),
      (M ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (hP0 : ∀ (x : E) (hx : x ∈ B),
      (P ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ : E) = x)
    (nZ : Nm ∩ Np = B) (hcover : Nm ∪ Np = N) :
    ∃ H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ N, H.f8 ∧
      (∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I+),
        (H ⟨x, ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩⟩ : E) = P ⟨x, hx⟩) ∧
      ∀ (x : E × ℝ) (hx : x ∈ B ×ˢ I-),
        (H ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩⟩ : E) =
          M ⟨(x.1, -x.2), ⟨hx.1, neg_nonneg.mpr hx.2.2,
            by linarith [hx.2.1]⟩⟩ := by
  classical
  let j : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hball := hB.prod (aa2 (show (-1 : ℝ) < 0 by norm_num))
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  have hj : fF j (B ×ˢ I-) :=
    ⟨K, hK, hKs, K.wY j⟩
  have hji : InjOn j (B ×ˢ I-) := by
    intro x _ y _ he
    change (x.1, -x.2) = (y.1, -y.2) at he
    have fO := congrArg (fun z : E × ℝ => z.1) he
    have kJ := congrArg (fun z : E × ℝ => z.2) he
    exact Prod.ext fO (neg_injective kJ)
  have brG : j '' (B ×ˢ I-) = B ×ˢ I+ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hy.1, ?_⟩
      change -y.2 ∈ I+
      constructor <;> linarith [hy.2.1, hy.2.2]
    · rintro ⟨hx, ht⟩
      refine ⟨(x.1, -x.2), ⟨hx, ?_⟩, ?_⟩
      · constructor <;> linarith [ht.1, ht.2]
      · change (x.1, - -x.2) = x
        simp only [neg_neg, Prod.mk.eta]
  have dsY := hj.akI hji
  rw [brG] at dsY
  obtain ⟨J, hJ, aPL⟩ := dsY
  let M' := J.trans M
  have hM' : M'.f8 := hJ.trans hM
  have iYd (x : E) (hx : x ∈ B) :
      (M' ⟨(x, 0), ⟨hx, by norm_num, le_rfl⟩⟩ : E) = x := by
    have he : J ⟨(x, 0), ⟨hx, by norm_num, le_rfl⟩⟩ =
        ⟨(x, 0), ⟨hx, le_rfl, zero_le_one⟩⟩ := by
      apply Subtype.ext
      rw [aPL]
      change (x, -(0 : ℝ)) = (x, 0)
      rw [neg_zero]
    change (M (J _) : E) = x
    rw [he]
    exact hM0 x hx
  have m3y (x : (B ×ˢ I- : Set (E × ℝ))) :
      (M' x : E) ∈ B ↔ (x : E × ℝ).2 = 0 := by
    constructor
    · intro hxB
      have he : M' ⟨((M' x : E), 0), ⟨hxB, by norm_num, le_rfl⟩⟩ = M' x :=
        Subtype.ext                            (iYd (M' x) hxB)
      exact (congrArg (fun z : (B ×ˢ I- : Set (E × ℝ)) => (z : E × ℝ).2)
        (M'.injective he)).symm
    · intro ht
      have he : x = ⟨((x : E × ℝ).1, 0), ⟨x.property.1, by norm_num, le_rfl⟩⟩ :=
        Subtype.ext                                         (Prod.ext rfl ht)
      have hv : (M' x : E) = (x : E × ℝ).1 := by
        rw [he]
        exact iYd _ x.property.1
      exact hv.symm ▸ x.property.1
  have adq (x : (B ×ˢ I- : Set (E × ℝ))) :
      (x : E × ℝ) ∈ B ×ˢ I+ ↔ (M' x : E) ∈ Np := by
    have hx0 : (x : E × ℝ) ∈ B ×ˢ I+ ↔ (x : E × ℝ).2 = 0 := by
      constructor
      · exact fun h => le_antisymm x.property.2.2 h.2.1
      · intro h
        exact ⟨x.property.1, by rw [h]; exact ⟨le_rfl, zero_le_one⟩⟩
    rw [hx0, ← m3y]
    constructor
    · exact fun h => (nZ.symm.subset h).2
    · exact fun h => nZ.subset ⟨(M' x).property, h⟩
  have hagree (x : E × ℝ) (hxM : x ∈ B ×ˢ I-) (hxP : x ∈ B ×ˢ I+) :
      (M' ⟨x, hxM⟩ : E) = P ⟨x, hxP⟩ := by
    have ht : x.2 = 0 := le_antisymm hxM.2.2 hxP.2.1
    have hx : x = (x.1, 0) := Prod.ext rfl ht
    have heM : (⟨x, hxM⟩ : (B ×ˢ I- : Set (E × ℝ))) =
        ⟨(x.1, 0), ⟨hxM.1, by norm_num, le_rfl⟩⟩ := Subtype.ext hx
    have heP : (⟨x, hxP⟩ : (B ×ˢ I+ : Set (E × ℝ))) =
        ⟨(x.1, 0), ⟨hxP.1, le_rfl, zero_le_one⟩⟩ := Subtype.ext hx
    rw [heM, heP]
    exact (iYd x.1 hxM.1).trans (hP0 x.1 hxP.1).symm
  obtain ⟨G, hG, hGM, hGP⟩ := Homeomorph.a8h M' P hM' hP adq hagree
  have hsource : (B ×ˢ I-) ∪ (B ×ˢ I+) = B ×ˢ I := by
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans zero_le_one⟩
      · exact ⟨h.1, (by linarith [h.2.1]), h.2.2⟩
    · intro h
      exact (le_total x.2 0).elim
        (fun ht => Or.inl ⟨h.1, h.2.1, ht⟩) (fun ht => Or.inr ⟨h.1, ht, h.2.2⟩)
  let H := (Homeomorph.setCongr hsource.symm).trans (G.trans (Homeomorph.setCongr hcover))
  have hH : H.f8 := hG.setCongr hsource hcover
  refine ⟨H, hH, fun x hx => hGP ⟨x, hx⟩, ?_⟩
  intro x hx
  have he : J ⟨x, hx⟩ =
      ⟨(x.1, -x.2), ⟨hx.1, neg_nonneg.mpr hx.2.2,
        by linarith [hx.2.1]⟩⟩ := Subtype.ext (aPL _)
  have aas : (H ⟨x, ⟨hx.1, hx.2.1, hx.2.2.trans zero_le_one⟩⟩ : E) = M' ⟨x, hx⟩ :=
    hGM ⟨x, hx⟩
  rw [aas]
  change (M (J ⟨x, hx⟩) : E) = _
  rw [he]
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qg ℝ E]
  [FiniteDimensional ℝ E]
def dhC (S : Set E) (f : E → ((ℝ × ℝ) × ℝ)) (boundary : Bool) : Set E :=
  S ∩ {x | (boundary = true → 0 ≤ (f x).1.1) ∧ 0 ≤ (f x).2}
def cWx (L : Set E) (f : E → ((ℝ × ℝ) × ℝ))
    (boundary : Bool) : Set E := dhC L f boundary
def duW (S : Set E) (f : E → ((ℝ × ℝ) × ℝ))
    (boundary : Bool) : Set E :=
  S ∩ {x | (boundary = true → 0 ≤ (f x).1.1) ∧ 0 ≤ (f x).2 ∧
    ((boundary = true ∧ (f x).1.1 = 0) ∨ (f x).2 = 0)}
theorem n9.m1p
    [Qp E] {K : SimplicialComplex ℝ E} {f : E → ((ℝ × ℝ) × ℝ)}
    (hf : K.n9 f) (hK : K.faces.Finite) (hinj : InjOn f K.space)
    {p : E} (hp : p ∈ K.vertices) (ab8 : K.jZ p = K) (hfp : f p = 0)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior (f '' K.space))
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (boundary : Bool) :
    c8 ((ℝ × ℝ) × ℝ) (dhC K.space f boundary)
      (cWx (K.link p).space f boundary ∪
        duW K.space f boundary) ∧
    c8 (ℝ × ℝ) (cWx (K.link p).space f boundary)
      (cWx (K.link p).space f boundary ∩
        duW K.space f boundary) := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  have bc1 : (K.link p).space ⊆ K.space :=
    zV (fun _ hs => hs.1)
  obtain ⟨adJ, niW⟩ := hf.acI5 hK hinj hp hfp hint c
  cases boundary
  · have hball := hf.gTn hK hinj hp ab8 hfp hint c
      (fun _ : Unit => B) ⟨((0, 0), 1), fun _ => by norm_num [B]⟩
    have hbody : dhC K.space f false = K.space ∩ {x | 0 ≤ (f x).2} := by
      ext x
      simp [dhC]
    have lW : {x | x ∈ K.space ∧ (0 ≤ (f x).2) ∧
        (x ∈ (K.link p).space ∨ (f x).2 = 0)} =
        cWx (K.link p).space f false ∪
          duW K.space f false := by
      ext x
      simp only [cWx, dhC, duW,
        mem_union, mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true,
        false_implies, false_and, false_or, true_and]
      constructor
      · rintro ⟨hxs, hn, hl | he⟩
        · exact Or.inl ⟨hl, hn⟩
        · exact Or.inr ⟨hxs, hn, he⟩
      · rintro (⟨hl, hn⟩ | ⟨hxs, hn, he⟩)
        · exact ⟨bc1 hl, hn, Or.inl hl⟩
        · exact ⟨hxs, hn, Or.inr he⟩
    have kS : cWx (K.link p).space f false ∩
        duW K.space f false = (K.link p).space ∩ {x | (f x).2 = 0} := by
      ext x
      simp only [cWx, dhC, duW,
        mem_inter_iff, mem_ofPred_eq, Bool.false_eq_true, false_implies,
        false_and, false_or, true_and]
      constructor
      · rintro ⟨⟨hl, _⟩, _, _, he⟩
        exact ⟨hl, he⟩
      · rintro ⟨hl, he⟩
        have hn : 0 ≤ (f x).2 := he ▸ le_rfl
        exact ⟨⟨hl, hn⟩, bc1 hl, hn, he⟩
    refine ⟨?_, ?_⟩
    · rw [hbody, ← lW]
      simpa [B] using hball
    · rw [kS]
      simpa [cWx, dhC] using adJ false
  · let F : Bool → ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := fun j => if j then B else A
    have hball := hf.gTn hK hinj hp ab8 hfp hint c
      F ⟨((1, 0), 1), fun j => by cases j <;> norm_num [F, A, B]⟩
    have hbody : dhC K.space f true =
        K.space ∩ {x | 0 ≤ (f x).1.1 ∧ 0 ≤ (f x).2} := by
      ext x
      simp [dhC]
    have lW : {x | x ∈ K.space ∧ (0 ≤ (f x).1.1 ∧ 0 ≤ (f x).2) ∧
        (x ∈ (K.link p).space ∨ (f x).1.1 = 0 ∨ (f x).2 = 0)} =
        cWx (K.link p).space f true ∪
          duW K.space f true := by
      ext x
      simp only [cWx, dhC, duW,
        mem_union, mem_inter_iff, mem_ofPred_eq, true_implies,
        true_and]
      constructor
      · rintro ⟨hxs, hx, hl | he⟩
        · exact Or.inl ⟨hl, hx⟩
        · exact Or.inr ⟨hxs, hx.1, hx.2, he⟩
      · rintro (⟨hl, hx⟩ | ⟨hxs, ha, hb, he⟩)
        · exact ⟨bc1 hl, hx, Or.inl hl⟩
        · exact ⟨hxs, ⟨ha, hb⟩, Or.inr he⟩
    have kS : cWx (K.link p).space f true ∩
        duW K.space f true =
        ((K.link p).space ∩ {x | (f x).1.1 = 0 ∧ 0 ≤ (f x).2}) ∪
          ((K.link p).space ∩ {x | (f x).2 = 0 ∧ 0 ≤ (f x).1.1}) := by
      ext x
      simp only [cWx, dhC, duW,
        mem_union, mem_inter_iff, mem_ofPred_eq, true_implies,
        true_and]
      constructor
      · rintro ⟨⟨hl, ha, hb⟩, _, _, _, he | he⟩
        · exact Or.inl ⟨hl, he, hb⟩
        · exact Or.inr ⟨hl, he, ha⟩
      · rintro (⟨hl, he, hb⟩ | ⟨hl, he, ha⟩)
        · have ha : 0 ≤ (f x).1.1 := he ▸ le_rfl
          exact ⟨⟨hl, ha, hb⟩, bc1 hl, ha, hb, Or.inl he⟩
        · have hb : 0 ≤ (f x).2 := he ▸ le_rfl
          exact ⟨⟨hl, ha, hb⟩, bc1 hl, ha, hb, Or.inr he⟩
    refine ⟨?_, ?_⟩
    · rw [hbody, ← lW]
      simpa [F, A, B] using hball
    · rw [kS]
      simpa [cWx, dhC] using niW false false
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
noncomputable def aN6 : l5.{u} := by
  letI := f5a F T hT P
  letI := mAO F T hT P
  letI := aafz F T hT P
  letI := qJb F T hT P
  letI : Qs (bDO F T hT P) :=
    borel (bDO F T hT P)
  exact {
    carrier := bDO F T hT P
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := ⟨rfl⟩
    chartedSpace := f5a F T hT P
    isManifold := inferInstance
    t2Space := inferInstance
    t3Space := inferInstance
    abd := ChartedSpace.secondCountable_of_sigmaCompact cZ _ }
theorem kaJ :
    Qh (Set.univ : Set (aN6 F T hT P).carrier) := by
  change IsCompact (Set.univ : Set (bDO F T hT P))
  letI := qJb F T hT P
  exact isCompact_univ
end PoincareMT.M38
end
