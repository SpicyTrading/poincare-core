/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Connected.Clopen
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import PoincareCore.Part148
import PoincareCore.Part150
import PoincareCore.Part149
local notation:max "Qa" => OpenPartialHomeomorph
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => Diffeomorph
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => TangentSpace
local notation:max "Qi" => ChartedSpace
local notation:max "Qj" => IsManifold
local notation:max "Qk" => IsCompact
local notation:max "Ql" => Continuous
local notation:max "Qm" => IsLocalDiffeomorphAt
local notation:max "Qn" => AddCircle
local notation:max "Qo" => ContMDiff
local notation:max "Qp" => DecidableEq
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.d9
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M] [Qi E₃ M]
  [Qj (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem eTS
    (T : ∀ y : M, Qh (𝓡 3) y → Qh (𝓡 3) y → ℝ)
    (q : aZ) (s : ℝ) {x : E₃}
    (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
    vh (fun z v w => T (N.cO z)
      (mfderiv Ic (𝓡 3) N.cO z v)
      (mfderiv Ic (𝓡 3) N.cO z w)) (chartAt E₂ q)
      (a4y x + (0, s)) a b =
      T (N.bhF q s x)
        (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) x
          (EuclideanSpace.basisFun (Fin 3) ℝ a))
        (mfderiv (𝓡 3) (𝓡 3) (N.bhF q s) x
          (EuclideanSpace.basisFun (Fin 3) ℝ b)) := by
  have hp : a4y x + (0, s) =
      (bwb x, x 2 + s) := by
    apply Prod.ext
    · exact add_zero _
    · rfl
  rw [hp, N.gFk q s hx,
    N.gFk q s hx,
    gFl, gFl]
  have ha := jO3 a
  have hb := jO3 b
  have ha₁ := congrArg Prod.fst ha
  have ha₂ := congrArg Prod.snd ha
  have hb₁ := congrArg Prod.fst hb
  have hb₂ := congrArg Prod.snd hb
  change bwb _ = _ at ha₁ hb₁
  change (EuclideanSpace.basisFun (Fin 3) ℝ a) 2 = _ at ha₂
  change (EuclideanSpace.basisFun (Fin 3) ℝ b) 2 = _ at hb₂
  rw [ha₁, ha₂, hb₁, hb₂]
  rfl
end PoincareMT.d9
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {J : Set ℝ} {L : akC.{u} J}
private local instance : Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance : Qi E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance : Qj (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem prO
    {G : uO.{u}} {origin scale : ℝ} {K : Set ℝ}
    {U : Set L.rS.carrier}
    (e : abI G L.rS origin scale K U)
    (N : d9 (L.flow.metric 0)) (q : aZ)
    (s : ℝ) (a : L.rS.carrier) (h0 : (0 : ℝ) ∈ K) {x : E₃}
    (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (ha : N.bhF q s x ∈ (extChartAt (𝓡 3) a).source)
    (i j : Fin 3) :
    let φ := N.bhF q s
    let f := (extChartAt (𝓡 3) a) ∘ φ
    vh (avJ e N.cO 0)
        (chartAt E₂ q) (a4y x + (0, s)) i j -
      vh (oP (L.flow.metric 0) N.cO)
        (chartAt E₂ q) (a4y x + (0, s)) i j =
      ((bJp e a 0 (f x) - bJq L a 0 (f x)).bilinearComp
        (fderiv ℝ f x) (fderiv ℝ f x))
          (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
  dsimp only
  have hφ := (N.cnp q s hx).mdifferentiableAt (by simp)
  have hb := jO4 e a h0 hφ ha
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  have hl := jO5 a 0 hφ ha
    (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j)
  have hs := N.eTS (e.abL 0 h0) q s hx i j
  have ht := N.eTS
    (fun y v w => (L.flow.metric 0).inner y v w) q s hx i j
  have yA := congrArg₂ (fun v w : ℝ => v - w) hb hl
  simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply] at yA ⊢
  simp only [avJ, dif_pos h0]
  exact (congrArg₂ (fun v w : ℝ => v - w) hs ht).trans yA.symm
end PoincareMT.nD
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akh
open aOe ah8 RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kIh
    (D : aO g)
    {e : Qc ℝ (Fin n) → M} {U : Set (Qc ℝ (Fin n))}
    (hU : IsOpen U) (h0 : (0 : Qc ℝ (Fin n)) ∈ U)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qc ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
        (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v)
    (hsec : ∀ x ∈ U, ∀ u v : Qh (𝓡 n) (e x),
      g.inner (e x) u u * g.inner (e x) v v - (g.inner (e x) u v) ^ 2 ≠ 0 →
        D.oH (e x) u v = 1)
    (θ w : Qc ℝ (Fin n)) (hθ : inner ℝ θ θ = 1)
    (hw : inner ℝ w θ = 0) {b : ℝ} (hb : 0 < b)
    (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U) {t : ℝ} (ht : t ∈ Icc 0 b) :
    t ^ 2 * g.inner (e (t • θ))
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w) =
        Real.sin t ^ 2 * inner ℝ w w := by
  let q : ℝ → M := fun s => e (s • θ)
  let I : Set ℝ := {s | s • θ ∈ U}
  let J : (s : ℝ) → Qh (𝓡 n) (q s) :=
    fun s => mfderiv (𝓡 n) (𝓡 n) e (s • θ) (s • w)
  have hI : IsOpen I := hU.preimage (by fun_prop)
  have hq : Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I := by
    intro s hs
    exact ((he.contMDiffAt (hU.mem_nhds hs)).comp s
      (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun r : ℝ => r • θ) s from
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).contMDiffWithinAt
  have hg := g.nPH (hU.mem_nhds h0) ow
  have he0 := he.contMDiffAt (hU.mem_nhds h0)
  have em0 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1 = mfderiv (𝓡 n) (𝓡 n) e 0 θ := by
    have h := eHD (e := e) (t := 0) θ
      (by simpa only [zero_smul] using he0.mdifferentiableAt (by simp))
    erw [zero_smul] at h
    exact h
  have d23 : afs g q J 1 0 = mfderiv (𝓡 n) (𝓡 n) e 0 w := by
    have w8 : Continuous (fun s : ℝ => s • θ) := by fun_prop
    have aaL : (fun s => mfderiv 𝓘(ℝ, ℝ) (𝓡 n)
        (fun r : ℝ => e (s • (θ + r • w))) 0 1) =ᶠ[𝓝 (0 : ℝ)] J := by
      filter_upwards [w8.continuousAt.preimage_mem_nhds
        (hU.mem_nhds (show (0 : ℝ) • θ ∈ U by simpa only [zero_smul] using h0))]
        with s hs
      exact em4 θ w s
        ((he.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt (by simp))
    rw [← g.g7B q aaL]
    exact g.glx he0 θ w
  have hunit : g.inner (q 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = 1 := by
    rw [em0]
    change g.inner (e ((0 : ℝ) • θ)) _ _ = 1
    erw [zero_smul, d7]
    exact hθ
  have hn : g.inner (q 0) (afs g q J 1 0)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = 0 := by
    rw [d23, em0]
    change g.inner (e ((0 : ℝ) • θ)) _ _ = 0
    erw [zero_smul, d7]
    exact hw
  have h := sBc D hb hI hq hsub (hg θ) hunit J
    (fun s hs => nPI hU he θ w hs
      (mem_extChartAt_source _))
    (fun s hs => g.nPJ D hU he hg θ w (hsub s hs))
    (fun s hs => hsec (s • θ) (hsub s hs)) (by simp [J]) hn ht
  rw [d23] at h
  simp only [J, q, map_smul, smul_apply, smul_eq_mul] at h
  erw [zero_smul, d7] at h
  nlinarith only [h]
theorem sBw
    (D : aO g)
    {e : Qc ℝ (Fin n) → M} {U : Set (Qc ℝ (Fin n))}
    (hU : IsOpen U) (h0 : (0 : Qc ℝ (Fin n)) ∈ U)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qc ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
        (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v)
    (hsec : ∀ x ∈ U, ∀ u v : Qh (𝓡 n) (e x),
      g.inner (e x) u u * g.inner (e x) v v - (g.inner (e x) u v) ^ 2 ≠ 0 →
        D.oH (e x) u v = 1)
    (θ w z : Qc ℝ (Fin n)) (hθ : inner ℝ θ θ = 1)
    (hw : inner ℝ w θ = 0) (hz : inner ℝ z θ = 0) {b : ℝ} (hb : 0 < b)
    (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U) {t : ℝ} (ht : t ∈ Icc 0 b) :
    t ^ 2 * g.inner (e (t • θ))
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) z) =
        Real.sin t ^ 2 * inner ℝ w z := by
  have h := kIh D hU h0 he ow d7 hsec θ
    (w + z) hθ (by simp [inner_add_left, hw, hz]) hb hsub ht
  have hw' := kIh D hU h0 he ow d7 hsec θ w hθ hw hb hsub ht
  have hz' := kIh D hU h0 he ow d7 hsec θ z hθ hz hb hsub ht
  simp only [map_add, add_apply, inner_add_left, inner_add_right,
    g.symm (e (t • θ)) (mfderiv (𝓡 n) (𝓡 n) e (t • θ) z)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)] at h
  rw [real_inner_comm w z] at h
  nlinarith only [h, hw', hz']
theorem sBx
    (D : aO g) {e : Qc ℝ (Fin n) → M} {R : ℝ}
    (hR : 0 < R) (he : Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ Metric.ball 0 R})
    (d7 : ∀ u v : Qc ℝ (Fin n),
      g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
        (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v)
    (hsec : ∀ x ∈ Metric.ball 0 R, ∀ u v : Qh (𝓡 n) (e x),
      g.inner (e x) u u * g.inner (e x) v v - (g.inner (e x) u v) ^ 2 ≠ 0 →
        D.oH (e x) u v = 1)
    (θ w z : Qc ℝ (Fin n)) (hθ : inner ℝ θ θ = 1)
    {t : ℝ} (ht : 0 ≤ t) (htR : t < R) :
    t ^ 2 * g.inner (e (t • θ))
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) z) =
      Real.sin t ^ 2 * inner ℝ w z +
        (t ^ 2 - Real.sin t ^ 2) * inner ℝ w θ * inner ℝ z θ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have jfG : ‖θ‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hθ
    nlinarith [norm_nonneg θ]
  have hsub (s : ℝ) (hs : s ∈ Icc 0 t) : s • θ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1, jfG, mul_one]
    exact hs.2.trans_lt htR
  have htmem := hsub t ⟨ht.le, le_rfl⟩
  have hrad (u : Qc ℝ (Fin n)) :
      g.inner (e (t • θ)) (mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ)
        (mfderiv (𝓡 n) (𝓡 n) e (t • θ) u) = inner ℝ θ u := by
    have h := g.djP D he d7 ow (t • θ) htmem u
    simp only [map_smul, smul_apply, smul_eq_mul, real_inner_smul_left] at h
    exact mul_left_cancel₀ (ne_of_gt ht) h
  have hw : inner ℝ (w - inner ℝ w θ • θ) θ = 0 := by
    simp only [inner_sub_left, real_inner_smul_left, hθ, mul_one, sub_self]
  have hz : inner ℝ (z - inner ℝ z θ • θ) θ = 0 := by
    simp only [inner_sub_left, real_inner_smul_left, hθ, mul_one, sub_self]
  have h := sBw D Metric.isOpen_ball (by simpa using hR)
    he ow d7 hsec θ (w - inner ℝ w θ • θ) (z - inner ℝ z θ • θ)
    hθ hw hz ht hsub ⟨ht.le, le_rfl⟩
  have hrw : g.inner (e (t • θ)) (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)
      (mfderiv (𝓡 n) (𝓡 n) e (t • θ) θ) = inner ℝ w θ := by
    rw [g.symm, hrad, real_inner_comm w θ]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hrw, hrad, hθ] at h
  rw [real_inner_comm z θ] at h
  nlinarith only [h]
theorem nPK [T2Space M] [CompactSpace M]
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : ∀ (x : M) (u v : Qh (𝓡 n) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = 1) (p : M) :
    ∃ e : Qc ℝ (Fin n) → M,
      e 0 = p ∧ Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 1) ∧
      (∀ u v : Qc ℝ (Fin n),
        g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 u)
          (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ u v) ∧
      (∀ v ∈ Metric.ball 0 1,
        g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ Metric.ball 0 1}) ∧
      ∀ (θ w z : Qc ℝ (Fin n)), inner ℝ θ θ = 1 →
        ∀ t : ℝ, 0 ≤ t → t < 1 →
          t ^ 2 * g.inner (e (t • θ))
            (mfderiv (𝓡 n) (𝓡 n) e (t • θ) w)
            (mfderiv (𝓡 n) (𝓡 n) e (t • θ) z) =
          Real.sin t ^ 2 * inner ℝ w z +
            (t ^ 2 - Real.sin t ^ 2) * inner ℝ w θ * inner ℝ z θ := by
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p (R := 1)
      (by norm_num) isClosed_closure.isCompact
  have d7 := g.bZM p
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp))) he0 hed hL
  refine ⟨e, he0, he, d7, fun v hv => (ow v hv).1, ?_⟩
  intro θ w z hθ t ht ht1
  exact sBx D (by norm_num) he (fun v hv => (ow v hv).1)
    d7 (fun x _ => hsec (e x)) θ w z hθ ht ht1
end PoincareMT.akh
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi (Qc ℝ (Fin n)) M] [Qj (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] in
private theorem fET
    (g : RiemannianMetric n M) (a : M) {y : M}
    (hy : y ∈ (extChartAt (𝓡 n) a).source) (v w : Qh (𝓡 n) y) :
    g.c7 (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w) = g.inner y v w := by
  have hid := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 n) hy
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hid
  have dkx := congrArg (fun L => L v) hid
  have dky := congrArg (fun L => L w) hid
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at dkx dky
  change g.inner ((extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm (extChartAt (𝓡 n) a y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) y w)) = _
  rw [dkx, dky]
  exact congrArg (fun z => g.inner z v w) ((extChartAt (𝓡 n) a).left_inv hy)
omit [T3Space M] in
private theorem eI0
    {F : M → M} {x : M} (hF : ContMDiffAt (𝓡 n) (𝓡 n) ∞ F x)
    (a : M) (ha : F x ∈ (extChartAt (𝓡 n) a).source)
    (v w : TangentSpace (𝓡 n) x) :
    let c := extChartAt (𝓡 n) a
    let d := extChartAt (𝓡 n) x
    g.c7 c.symm (c (F x))
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) v)
      (fderiv ℝ (c ∘ F ∘ d.symm) (d x) w) =
        g.inner (F x) (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  let c := extChartAt (𝓡 n) a
  let d := extChartAt (𝓡 n) x
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c (F x) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) d.symm (d x) :=
    ((contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt
        (extChartAt_target_mem_nhds x)).mdifferentiableAt (by simp)
  have d31 : mfderiv (𝓡 n) (𝓡 n) d.symm (d x) = ContinuousLinearMap.id ℝ _ := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hFd : MDifferentiableAt (𝓡 n) (𝓡 n) F (d.symm (d x)) := by
    simpa only [d, extChartAt_to_inv] using hF.mdifferentiableAt (by simp)
  have hcd : MDifferentiableAt (𝓡 n) (𝓡 n) c (F (d.symm (d x))) := by
    simpa only [d, extChartAt_to_inv] using hc
  have hderiv := mfderiv_comp (d x) hcd (hFd.comp (d x) hd)
  rw [mfderiv_comp (d x) hFd hd, d31, ContinuousLinearMap.comp_id] at hderiv
  rw [mfderiv_eq_fderiv] at hderiv
  change fderiv ℝ (c ∘ F ∘ d.symm) (d x) =
    (mfderiv (𝓡 n) (𝓡 n) c (F (d.symm (d x)))).comp
      (mfderiv (𝓡 n) (𝓡 n) F (d.symm (d x))) at hderiv
  rw [show d.symm (d x) = x from extChartAt_to_inv x] at hderiv
  dsimp only
  rw [hderiv]
  exact fET g a ha _ _
theorem sWd
    {D : aO g} {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (hs : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => Φ z.1 z.2))
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f))
    (x : M) (v w : Qh (𝓡 n) x) (t : ℝ) :
    HasDerivAt (fun s => g.inner (Φ s x)
      (mfderiv (𝓡 n) (𝓡 n) (Φ s) x v) (mfderiv (𝓡 n) (𝓡 n) (Φ s) x w)) 0 t := by
  let c := extChartAt (𝓡 n) (Φ t x)
  let d := extChartAt (𝓡 n) x
  let q : ℝ × Qc ℝ (Fin n) → Qc ℝ (Fin n) :=
    fun z => c (Φ z.1 (d.symm z.2))
  let G := mpullback (𝓡 n) (𝓡 n) c.symm (D.gradient f)
  let B := g.c7 c.symm
  have hdx : d.symm (d x) = x := extChartAt_to_inv x
  have hqt : q (t, d x) = c (Φ t x) := by simp only [q, hdx]
  have hct : q (t, d x) ∈ c.target := by rw [hqt]; exact mem_extChartAt_target _
  have hd : ContMDiffAt (𝓡 n) (𝓡 n) ∞ d.symm (d x) :=
    (contMDiffWithinAt_extChartAt_symm_target (I := 𝓡 n) (n := ∞) x
      (mem_extChartAt_target x)).contMDiffAt (extChartAt_target_mem_nhds x)
  have acg : ContMDiffAt 𝓘(ℝ, ℝ × Qc ℝ (Fin n)) (𝓡 n) ∞
      (fun z : ℝ × Qc ℝ (Fin n) => Φ z.1 (d.symm z.2)) (t, d x) := by
    have hp : ContMDiffAt 𝓘(ℝ, ℝ × Qc ℝ (Fin n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun z : ℝ × Qc ℝ (Fin n) => (z.1, d.symm z.2)) (t, d x) :=
      (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst).prodMk
        (hd.comp (t, d x) (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd))
    exact (hs _).comp (t, d x) hp
  have hc : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c (Φ t (d.symm (d x))) := by
    rw [hdx]
    exact contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContDiffAt ℝ ∞ q (t, d x) :=
    contMDiffAt_iff_contDiffAt.mp (hc.comp (t, d x) acg)
  have hG : DifferentiableAt ℝ G (q (t, d x)) :=
    (g98 hf (Φ t x) hct).differentiableAt (by simp)
  have hB : DifferentiableAt ℝ B (q (t, d x)) :=
    ((g.apf (Φ t x)).contDiffAt
      (extChartAt_target_mem_nhds' hct)).differentiableAt (by simp)
  have hF (s : ℝ) : Qo (𝓡 n) (𝓡 n) ∞ (Φ s) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ᶠ y in 𝓝 (d x), Φ t (d.symm y) ∈ c.source :=
    ((hF t _).comp (d x) hd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
        (by simpa only [Function.comp_apply, hdx] using mem_extChartAt_source (I := 𝓡 n) (Φ t x)))
  have htime : ∀ᶠ y in 𝓝 (d x),
      HasDerivAt (fun s => q (s, y)) (G (q (t, y))) t := by
    filter_upwards [hout] with y hy
    have hh := kNN (hΦ (d.symm y)) (Φ t x) t
      (by simpa only [c, extChartAt_source] using hy)
    have oR := kNO (D := D) (f := f)
      (Φ t x) (c.map_source hy)
    change G (c (Φ t (d.symm y))) =
      mfderiv (𝓡 n) (𝓡 n) c (c.symm (c (Φ t (d.symm y))))
        (D.gradient f (c.symm (c (Φ t (d.symm y))))) at oR
    rw [c.left_inv hy] at oR
    change HasDerivAt (fun s => c (Φ s (d.symm y))) (G (c (Φ t (d.symm y)))) t
    rw [oR]
    exact hh
  have hpair := nXE hq hG hB htime
    (sWe hf hzero (Φ t x) hct) v w
  apply hpair.congr_of_eventuallyEq
  have ht : ContinuousAt (fun s => Φ s x) t :=
    (hs.comp (contMDiff_id.prodMk contMDiff_const)).continuous.continuousAt
  filter_upwards [ht.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (Φ t x)).mem_nhds
      (mem_extChartAt_source _))] with s hsx
  simpa +instances only [q, B, c, d, Function.comp_def, extChartAt_to_inv] using
    (eI0 (g := g) (hF s x) (Φ t x) hsx v w).symm
theorem nXF
    {D : aO g} {f : M → ℝ} {Φ : ℝ → M → M}
    (hf : Qo (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hzero : aIC D f)
    (hs : Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (fun z : ℝ × M => Φ z.1 z.2))
    (hΦ : ∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f))
    (h0 : ∀ x, Φ 0 x = x) (t : ℝ) (x : M) (v w : Qh (𝓡 n) x) :
    g.inner (Φ t x) (mfderiv (𝓡 n) (𝓡 n) (Φ t) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Φ t) x w) = g.inner x v w := by
  have hd := sWd hf hzero hs hΦ x v w
  have heq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hfun : Φ 0 = id := funext h0
  have hid : mfderiv (𝓡 n) (𝓡 n) (Φ 0) x = ContinuousLinearMap.id ℝ _ := by
    rw [hfun]
    exact mfderiv_id
  rw [hid, h0] at heq
  exact heq
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle Topology
noncomputable section
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qi (Qc ℝ (Fin (n + 1))) M] [Qj (𝓡 (n + 1)) ∞ M]
  {g : RiemannianMetric (n + 1) M}
theorem nXI
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f) (hzero : aIC D f) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hunit x) n 0
    ∃ Φ : ℝ → M → M,
      ∃ e : (aty f × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M,
        (∀ x, Φ 0 x = x) ∧
        (∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f)) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
          (fun z : ℝ × M => Φ z.1 z.2) ∧
        (∀ z, e z = Φ z.2 (aFs f z.1)) ∧
        (∀ x, (e.symm x).2 = f x) ∧
        (∀ x, aFs f (e.symm x).1 = Φ (-f x) x) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hunit x
  letI := ahu hf (⊤ : Opens M) hreg n 0
  letI := alx hf (⊤ : Opens M) hreg n 0
  obtain ⟨Φ, h0, hΦ, ow, _, hadd, hscalar⟩ := sWi hc hf hunit hzero
  have hs := sWk hf h0 hΦ ow
  let e := sod hf (fun x => awM hunit x)
    Φ hs h0 hadd hscalar
  refine ⟨Φ, e, h0, hΦ, hs, ?_, ?_, ?_⟩
  · intro z; rfl
  · intro x; rfl
  · intro x; rfl
theorem sWl [ConnectedSpace M]
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : Qo (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f) (hzero : aIC D f) :
    ConnectedSpace (aty f) := by
  letI : Fact (Module.finrank ℝ (Qc ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  letI := ahu hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  letI := alx hf (⊤ : Opens M)
    (fun x _ => awM hunit x) n 0
  obtain ⟨Φ, e, _⟩ := nXI hc hf hunit hzero
  have hsurj : Function.Surjective (fun x => (e.symm x).1) := by
    intro y
    exact ⟨e (y, 0), congrArg Prod.fst (e.symm_apply_apply (y, 0))⟩
  exact hsurj.connectedSpace e.symm.contMDiff.continuous.fst
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qi (Qc ℝ (Fin 2)) S] [Qj (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
noncomputable def aLc (D : aO g)
    (e₁ e₂ T V : (x : S) → Qh (𝓡 2) x) (x : S) : ℝ :=
  g.inner x (D.connection T x (V x))
    (-g.inner x (T x) (e₂ x) • e₁ x + g.inner x (T x) (e₁ x) • e₂ x)
theorem n2u (D : aO g)
    {U : Set S} (hU : IsOpen U)
    {e₁ e₂ T V : (x : S) → Qh (𝓡 2) x}
    (he₁ : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (hT : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) U)
    (hV : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) U) :
    Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (D.aLc e₁ e₂ T V) U := by
  let : Bundle.RiemannianBundle (Qh (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ (Qc ℝ (Fin 2))
      (Qh (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hN := ((hT.inner_bundle he₂).neg.smul_section he₁).add_section
    ((hT.inner_bundle he₁).smul_section he₂)
  intro x hx
  have hn := hU.mem_nhds hx
  exact (D.e9k (hV.contMDiffAt hn)
    (hT.contMDiffAt hn) (hN.contMDiffAt hn)).contMDiffWithinAt
theorem s6Z
    (D : aO g) {U : Set S} (hU : IsOpen U)
    {e₁ e₂ T : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (hT : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) U)
    (a6p : ∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0)
    {θ : S → ℝ} (hθ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ U)
    (hangle : ∀ x ∈ U, T x = Real.cos (θ x) • e₁ x + Real.sin (θ x) • e₂ x)
    {γ : ℝ → S} {s t : ℝ}
    (hγ : ∀ x ∈ uIcc s t, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ x)
    (hγU : MapsTo γ (uIcc s t) U) :
    let N := fun x => -g.inner x (T x) (e₂ x) • e₁ x +
      g.inner x (T x) (e₁ x) • e₂ x
    (∫ x in s..t,
      g.inner (γ x) (D.connection T (γ x)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ x 1)) (N (γ x)) -
        g.inner (γ x) (D.connection e₁ (γ x)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ x 1)) (e₂ (γ x))) =
      θ (γ t) - θ (γ s) := by
  dsimp only
  have hint := D.s60 hU he₁ he₂ a6p a8I
    horth hθ hγ hγU
  refine (intervalIntegral.integral_congr (fun x hx => ?_)).trans hint
  have hxu := hγU hx
  have hn := hU.mem_nhds hxu
  have h₁ := (he₁.contMDiffAt hn).mdifferentiableAt (by simp)
  have h₂ := (he₂.contMDiffAt hn).mdifferentiableAt (by simp)
  have hθx := hθ.contMDiffAt hn
  have hc := (Real.contDiff_cos.contDiffAt.comp_contMDiffAt hθx).mdifferentiableAt (by simp)
  have hs := (Real.contDiff_sin.contDiffAt.comp_contMDiffAt hθx).mdifferentiableAt (by simp)
  have alH := mdifferentiableAt_add_section (hc.smul_section h₁) (hs.smul_section h₂)
  have heq : T =ᶠ[𝓝 (γ x)] (Real.cos ∘ θ) • e₁ + (Real.sin ∘ θ) • e₂ :=
    Filter.mem_of_superset hn (fun y hy => hangle y hy)
  have hconn := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hT.contMDiffAt hn).mdifferentiableAt (by simp)) alH (by simp) heq
  have cyR : g.inner (γ x) (e₂ (γ x)) (e₁ (γ x)) = 0 := by
    rw [g.symm, horth (γ x) hxu]
  have hcT : g.inner (γ x) (T (γ x)) (e₁ (γ x)) = Real.cos (θ (γ x)) := by
    rw [hangle (γ x) hxu]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      a6p (γ x) hxu, cyR, mul_one, mul_zero, add_zero]
  have hsT : g.inner (γ x) (T (γ x)) (e₂ (γ x)) = Real.sin (θ (γ x)) := by
    rw [hangle (γ x) hxu]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      a8I (γ x) hxu, horth (γ x) hxu, mul_one, mul_zero, zero_add]
  rw [hconn, hcT, hsT]
  rfl
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qi (Qc ℝ (Fin 2)) S] [Qj (𝓡 2) ∞ S]
theorem kQg
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ T : Qh (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) (hT : g.inner x T T = 1)
    (hpos : 0 < g.inner x T e₂) :
    Real.arccos (g.inner x T e₁) ∈ Ioo 0 Real.pi ∧
      T = Real.cos (Real.arccos (g.inner x T e₁)) • e₁ +
        Real.sin (Real.arccos (g.inner x T e₁)) • e₂ := by
  have hunit := (g.goV x he₁ he₂ horth T).symm.trans hT
  obtain ⟨hrange, hc, hs⟩ := Surface.kQh hunit hpos
  exact ⟨hrange, by rw [hc, hs]; exact g.enU x he₁ he₂ horth T⟩
theorem s6I
    (g : RiemannianMetric 2 S) {U : Set S}
    {e₁ e₂ T : (x : S) → Qh (𝓡 2) x}
    (he₁ : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (hT : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) U)
    (a6p : ∀ x ∈ U, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ U, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ U, g.inner x (e₁ x) (e₂ x) = 0)
    (s6J : ∀ x ∈ U, g.inner x (T x) (T x) = 1)
    (hpos : ∀ x ∈ U, 0 < g.inner x (T x) (e₂ x)) :
    Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => Real.arccos (g.inner x (T x) (e₁ x))) U := by
  let : Bundle.RiemannianBundle (Qh (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 2) ∞ (Qc ℝ (Fin 2))
      (Qh (𝓡 2) : S → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  intro x hx
  have hunit := (g.goV x (a6p x hx) (a8I x hx)
    (horth x hx) (T x)).symm.trans (s6J x hx)
  have hp := sq_pos_of_pos (hpos x hx)
  have hn₁ : g.inner x (T x) (e₁ x) ≠ -1 := by nlinarith
  have hn₂ : g.inner x (T x) (e₁ x) ≠ 1 := by nlinarith
  exact (Real.contDiffAt_arccos hn₁ hn₂).comp_contMDiffWithinAt
    (f := fun y => g.inner y (T y) (e₁ y))
    ((hT x hx).inner_bundle (he₁ x hx))
theorem kQi
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ v w : Qh (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) {α β : ℝ}
    (hv : v = Real.cos α • e₁ + Real.sin α • e₂)
    (hw : w = Real.cos β • e₁ + Real.sin β • e₂)
    (hangle : β - α ∈ Icc 0 Real.pi) :
    Real.arccos (g.inner x v w) = β - α := by
  have cyR : g.inner x e₂ e₁ = 0 := by rw [g.symm]; exact horth
  have hinner : g.inner x v w = Real.cos (β - α) := by
    rw [hv, hw, Real.cos_sub]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      he₁, he₂, horth, cyR, mul_one, mul_zero, zero_add, add_zero]
  rw [hinner, Real.arccos_cos hangle.1 hangle.2]
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff
open Poincare.Topology.Plane.Curves Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
namespace afO.aE6.azF
variable {M : Type*} [Qb M]
  [Qi Plane M] [Qj (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qa Plane M} {a b : ℝ}
  {G : D.aE6 e R C a b} {ua wa ub wb : ℝ}
  {P : aF9 G.lower (G.parameter a) (G.parameter b) ua wa ub wb}
  {δ ra rb : ℝ} (B : G.azF P δ ra rb)
noncomputable def aEr (i : Fin B.faces.interface.count) : Plane →ᵃ[ℝ] ℝ :=
  (B.faces.crG i).comp
    (G.frame.trans m8.symm).toContinuousLinearMap.toLinearMap.toAffineMap
theorem jlv (i : Fin B.faces.interface.count) :
    (B.aEr i).linear (G.frame.symm (0,1)) = 1 := by
  simpa [aEr] using B.faces.teH i
theorem d4E (i : Fin B.faces.interface.count) :
    B.aEr i (B.ajX i.castSucc) = 0 := by
  simpa [aEr, ajX] using B.faces.n4w i
theorem eoN (i : Fin B.faces.interface.count) :
    B.aEr i (B.ajX i.succ) = 0 := by
  simpa [aEr, ajX] using B.faces.n4x i
theorem gpb (i : Fin B.faces.interface.count) :
    Function.Surjective (B.aEr i) := by
  intro r
  refine ⟨r • G.frame.symm (0,1) + B.ajX i.castSucc, ?_⟩
  have h := (B.aEr i).map_vadd (B.ajX i.castSucc) (r • G.frame.symm (0,1))
  simpa only [vadd_eq_add, map_smul, jlv, smul_eq_mul,
    mul_one, d4E, add_zero] using h
theorem hoJ (i : Fin B.faces.interface.count) :
    ∃ r : ℝ, r ≠ 0 ∧ B.aEr i = r • B.cyW i := by
  let q := B.ajX i.castSucc
  let p := B.ajX i.succ
  have hne : p - q ≠ 0 := by
    intro he
    have hh := congrArg (fun z : Plane => (G.frame z).1) (sub_eq_zero.mp he)
    simp only [p,q,ajX,G.frame.apply_symm_apply] at hh
    exact (B.faces.interface.aof Fin.castSucc_lt_succ).ne hh.symm
  have hq := (B.fGs i).2 (left_mem_segment ℝ q p)
  have hp := (B.fGs i).2 (right_mem_segment ℝ q p)
  apply fFZ (B.cyW i) (B.aEr i)
    (B.fGs i).1 (B.gpb i) hne hq (B.d4E i)
  · change (B.cyW i).linear (p -ᵥ q) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, hp, hq, sub_self]
  · change (B.aEr i).linear (p -ᵥ q) = 0
    rw [AffineMap.linearMap_vsub, vsub_eq_sub, eoN, d4E, sub_self]
theorem tfM (i : Fin B.faces.interface.count) :
    (B.aEr i).linear (G.frame.symm (1,0)) = -(B.faces.interface.piece i).linear 1 := by
  simpa [aEr] using B.faces.tfv i
theorem n67
    (i j : Fin B.faces.interface.count)
    (hne : (B.faces.interface.piece i).linear 1 ≠ (B.faces.interface.piece j).linear 1) :
    LinearIndependent ℝ
      (![(B.aEr i).linear, (B.aEr j).linear] : Fin 2 → Module.Dual ℝ Plane) := by
  rw [linearIndependent_fin2]
  refine ⟨?_, ?_⟩
  · intro h
    change (B.aEr j).linear = 0 at h
    have hv := B.jlv j
    rw [h, LinearMap.zero_apply] at hv
    exact zero_ne_one hv
  · intro r he
    have hv := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (G.frame.symm (0, 1))) he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
      jlv, smul_eq_mul, mul_one] at hv
    have hh := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (G.frame.symm (1, 0))) he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.smul_apply,
      tfM, smul_eq_mul, hv, one_mul] at hh
    exact hne (neg_injective hh).symm
theorem kSb (N : vE)
    (hN : ∀ l ∈ B.cyX, N.aFJ l) (i : Fin B.faces.interface.count) :
    N.aFJ (B.aEr i) := by
  obtain ⟨r, _, he⟩ := B.hoJ i
  rw [he]
  exact jlk N (B.cyW i)
    (hN _ (by simp [cyX, List.mem_ofFn])) r
theorem kSc
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc) :
    ∀ᶠ z in 𝓝 (B.ajX i.succ), z ∈ C.symm '' B.faces.carrier ↔
      if (B.faces.interface.piece i).linear 1 ≤ (B.faces.interface.piece j).linear 1 then
        B.aEr i z ≤ 0 ∨ B.aEr j z ≤ 0
      else B.aEr i z ≤ 0 ∧ B.aEr j z ≤ 0 := by
  have hc : ContinuousAt (fun z : Plane => m8.symm (G.frame z))
      (B.ajX i.succ) :=
    (m8.symm.continuous.comp G.frame.continuous).continuousAt
  have hv : m8.symm (G.frame (B.ajX i.succ)) =
      B.faces.cPi i.succ := by simp [ajX, ajc.cPi]
  have hlocal := hc.eventually (by
    simpa only [hv] using B.faces.teN i j hij)
  filter_upwards [hlocal] with z hz
  rw [jmi C G.frame B.faces.carrier]
  exact hz
theorem tfN
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hne : (B.faces.interface.piece i).linear 1 ≠ (B.faces.interface.piece j).linear 1) :
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = B.ajX i.succ ∧ c.coord 1 = B.aEr i ∧
        c.coord 2 = B.aEr j := by
  exact hoM _ _ _
    (B.eoN i) (hij ▸ B.d4E j)
    (B.n67 i j hne)
theorem tfO
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (he : (B.faces.interface.piece i).linear 1 = (B.faces.interface.piece j).linear 1) :
    B.aEr i = B.aEr j := by
  unfold aEr
  rw [B.faces.tfw i j hij he]
theorem s9X
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (he : (B.faces.interface.piece i).linear 1 = (B.faces.interface.piece j).linear 1) :
    C.symm '' B.faces.carrier =ᶠ[𝓝 (B.ajX i.succ)]
      {z | B.aEr i z ≤ 0} := by
  have hfun := B.tfO i j hij he
  filter_upwards [B.kSc i j hij] with z hz
  apply propext
  change z ∈ C.symm '' B.faces.carrier ↔ B.aEr i z ≤ 0
  simpa only [he, le_refl, if_true, hfun, or_self] using hz
theorem s9R
    (N : vE) (hN : ∀ l ∈ B.cyX, N.aFJ l)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece j).linear 1 < (B.faces.interface.piece i).linear 1) :
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = B.ajX i.succ ∧
      c.coord 1 = -B.aEr i ∧ c.coord 2 = -B.aEr j ∧
      N.aFJ (c.coord 1) ∧ N.aFJ (c.coord 2) ∧
      C.symm '' B.faces.carrier =ᶠ[𝓝 (B.ajX i.succ)]
        {z | 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z} := by
  have hind := (B.n67 i j hslope.ne').neg
  have hneg : LinearIndependent ℝ
      (![(-B.aEr i).linear, (-B.aEr j).linear] :
        Fin 2 → Module.Dual ℝ Plane) := by
    convert! hind using 1
    ext k
    fin_cases k <;> rfl
  obtain ⟨c, hc0, hc1, hc2⟩ := hoM
    (-B.aEr i) (-B.aEr j) (B.ajX i.succ)
    (by change -(B.aEr i (B.ajX i.succ)) = 0
        rw [B.eoN i, neg_zero])
    (by change -(B.aEr j (B.ajX i.succ)) = 0
        rw [hij, B.d4E j, neg_zero]) hneg
  have hmono (k : Fin B.faces.interface.count) :
      N.aFJ (-B.aEr k) := by
    simpa only [neg_one_smul] using jlk N (B.aEr k)
      (B.kSb N hN k) (-1)
  refine ⟨c, hc0, hc1, hc2, hc1 ▸ hmono i, hc2 ▸ hmono j, ?_⟩
  filter_upwards [B.kSc i j hij] with z hz
  apply propext
  change z ∈ C.symm '' B.faces.carrier ↔ 0 ≤ c.coord 1 z ∧ 0 ≤ c.coord 2 z
  rw [hc1, hc2]
  change z ∈ C.symm '' B.faces.carrier ↔ 0 ≤ -(B.aEr i z) ∧
    0 ≤ -(B.aEr j z)
  simpa only [not_le.mpr hslope, if_false, neg_nonneg] using hz
theorem s9U
    (N : vE) (hN : ∀ l ∈ B.cyX, N.aFJ l)
    (i j : Fin B.faces.interface.count) (hij : i.succ = j.castSucc)
    (hslope : (B.faces.interface.piece i).linear 1 < (B.faces.interface.piece j).linear 1) :
    ∃ c : AffineBasis (Fin 3) ℝ Plane,
      c 0 = B.ajX i.succ ∧
      c.coord 1 = B.aEr i ∧ c.coord 2 = B.aEr j ∧
      N.aFJ (c.coord 1) ∧ N.aFJ (c.coord 2) ∧
      C.symm '' B.faces.carrier =ᶠ[𝓝 (B.ajX i.succ)]
        {z | c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0} := by
  obtain ⟨c, hc0, hc1, hc2⟩ := B.tfN i j hij hslope.ne
  refine ⟨c, hc0, hc1, hc2, hc1 ▸ B.kSb N hN i,
    hc2 ▸ B.kSb N hN j, ?_⟩
  filter_upwards [B.kSc i j hij] with z hz
  apply propext
  change z ∈ C.symm '' B.faces.carrier ↔ c.coord 1 z ≤ 0 ∨ c.coord 2 z ≤ 0
  simpa only [hslope.le, if_true, hc1, hc2] using hz
end afO.aE6.azF
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField Bundle
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qi (Qc ℝ (Fin 2)) S] [Qj (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
private theorem kSe (v : ℝ × ℝ) (p : ℝ × ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun y => TotalSpace.mk' (ℝ × ℝ) y (E := Qh 𝓘(ℝ, ℝ × ℝ)) v) p := by
  rw [contMDiffAt_totalSpace]
  exact ⟨contMDiffAt_id, by simpa using
    (contMDiffAt_const       (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (c := v))⟩
theorem eJ8
    (e : Qa S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {x : S} (hx : x ∈ e.source) (v : ℝ × ℝ) :
    ContMDiffAt (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞
      (T% (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v))) x := by
  have hD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  exact (kSe v (e x)).mpullback_vectorField_preimage
    (he.contMDiffAt (e.open_source.mem_nhds hx)) ⟨hD.mfderiv hx, rfl⟩ (by simp)
private theorem tf7
    (e : Qa S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    {x : S} (hx : x ∈ e.source) (v w : ℝ × ℝ) :
    mlieBracket (𝓡 2)
      (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v))
      (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => w)) x = 0 := by
  let : Qj (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qj (𝓡 2) 2 S)
  have hb := mpullback_mlieBracket
    ((kSe v (e x)).mdifferentiableAt (by simp))
    ((kSe w (e x)).mdifferentiableAt (by simp))
    (he.contMDiffAt (e.open_source.mem_nhds hx))
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  rw [← hb]
  have hzero : mlieBracket 𝓘(ℝ, ℝ × ℝ)
      (fun _ : ℝ × ℝ => v) (fun _ : ℝ × ℝ => w) = 0 := by
    funext p
    simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin,
      lieBracketWithin, fderivWithin_univ, fderiv_const_apply]
    simp +instances
  rw [hzero]
  simp [mpullback]
theorem tf3
    (g : RiemannianMetric 2 S) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target) :
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    ∃ e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x,
      ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source ∧
      ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source ∧
      (∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1) ∧
      (∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1) ∧
      (∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0) ∧
      (∀ x ∈ e.source, 0 <
        g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x)) ∧
      e₁ = fun x => (Real.sqrt (g.inner x (X x) (X x)))⁻¹ • X x := by
  apply g.n2y
    (fun x hx => (eJ8 e he hei hx (1, 0)).contMDiffWithinAt)
    (fun x hx => (eJ8 e he hei hx (0, 1)).contMDiffWithinAt)
  intro x hx
  have hD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e x).IsInvertible :=
    ⟨hD.mfderiv hx, rfl⟩
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have h := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e x) hab
  simp only [mpullback, map_add, map_smul, map_zero, hinv.self_apply_inverse] at h
  change a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) = 0 at h
  exact ⟨by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩
omit [Qj (𝓡 2) ∞ S] in
theorem hw8
    (e : Qa S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {p : ℝ × ℝ} (hp : p ∈ e.target) (v : ℝ × ℝ) :
    mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) (e.symm p) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e.symm p v := by
  have hD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (e.symm p)).IsInvertible :=
    ⟨hD.mfderiv (e.map_target hp), rfl⟩
  apply hD.mfderiv_injective (e.map_target hp)
  simp only [mpullback, hinv.self_apply_inverse]
  have h := congrArg (fun L => L v) (hD.comp_symm_deriv hp)
  exact h.symm
omit [Qj (𝓡 2) ∞ S] in
private theorem n7a
    (e : Qa S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {p : ℝ × ℝ} (hp : p ∈ e.target) {f : S → ℝ}
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f (e.symm p)) (v : ℝ × ℝ) :
    fderiv ℝ (f ∘ e.symm) p v =
      mvfderiv (𝓡 2) f (e.symm p)
        (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) (e.symm p)) := by
  rw [hw8 e he hei hp]
  have h := congrArg (fun L => L v) (mvfderiv_comp p hf
    ((hei.contMDiffAt (e.open_target.mem_nhds hp)).mdifferentiableAt (by simp)))
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] at h
  exact h
theorem tf8
    (D : aO g) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (a6p : ∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0)
    {p : ℝ × ℝ} (hp : p ∈ e.target) :
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let x := e.symm p
    D.aF x *
        (g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x)) =
      -2 * (fderiv ℝ (D.bdu e₁ e₂ Y ∘ e.symm) p (1, 0) -
        fderiv ℝ (D.bdu e₁ e₂ X ∘ e.symm) p (0, 1)) := by
  dsimp only
  have hx := e.map_target hp
  have hX := eJ8 e he hei hx (1, 0)
  have hY := eJ8 e he hei hx (0, 1)
  have h₁ := he₁.contMDiffAt (e.open_source.mem_nhds hx)
  have h₂ := he₂.contMDiffAt (e.open_source.mem_nhds hx)
  have hωX := (D.e9k hX h₁ h₂).mdifferentiableAt
    (by simp)
  have hωY := (D.e9k hY h₁ h₂).mdifferentiableAt
    (by simp)
  unfold bdu
  rw [n7a e he hei hp hωY, n7a e he hei hp hωX]
  have h := D.s6N e.open_source hx
    he₁ he₂ a6p a8I horth hX hY
  simp only [bdu, aiR,
    tf7 e he hx, map_zero, zero_apply, sub_zero] at h
  exact h
private theorem n7b
    (D : aO g) (e : Qa S (ℝ × ℝ))
    (he : Qg (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qg 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → Qh (𝓡 2) x}
    (he₁ : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : Qg (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞
      (D.bdu e₁ e₂
        (mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v)) ∘ e.symm) e.target := by
  intro p hp
  have hx := e.map_target hp
  have hX := eJ8 e he hei hx v
  have h₁ := he₁.contMDiffAt (e.open_source.mem_nhds hx)
  have h₂ := he₂.contMDiffAt (e.open_source.mem_nhds hx)
  have hω := D.e9k hX h₁ h₂
  have h := contMDiffAt_iff_contDiffAt.mp
    (hω.comp p (hei.contMDiffAt (e.open_target.mem_nhds hp)))
  exact h.contDiffWithinAt
theorem tgb
    (D : aO g) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (a6p : ∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0)
    (adp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆ e.target) :
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let P := D.bdu e₁ e₂ X ∘ e.symm
    let Q := D.bdu e₁ e₂ Y ∘ e.symm
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
      let x := e.symm (u, v)
      D.aF x *
        (g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x))) =
      -2 * ((∫ u in (0 : ℝ)..1, P (u, 0)) -
        (∫ u in (0 : ℝ)..1, P (u, 1 - u) - Q (u, 1 - u)) -
        ∫ v in (0 : ℝ)..1, Q (0, v)) := by
  dsimp only
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  let P := D.bdu e₁ e₂ X ∘ e.symm
  let Q := D.bdu e₁ e₂ Y ∘ e.symm
  have d4s := PoincareMT.Surface.tgc P Q
    e.open_target adp
    ((D.n7b e he hei he₁ he₂ (1, 0)).of_le (by simp))
    ((D.n7b e he hei he₁ he₂ (0, 1)).of_le (by simp))
  have hi : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
      let x := e.symm (u, v)
      D.aF x *
        (g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
          g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x))) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        -2 * (fderiv ℝ Q (u, v) (1, 0) - fderiv ℝ P (u, v) (0, 1)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (sub_nonneg.mpr hu.2)] at hv
    exact D.tf8 e he hei he₁ he₂
      a6p a8I horth (adp ⟨hu.1, hv.1, by linarith [hv.2]⟩)
  change _ = -2 * ((∫ u in (0 : ℝ)..1, P (u, 0)) -
    (∫ u in (0 : ℝ)..1, P (u, 1 - u) - Q (u, 1 - u)) -
    ∫ v in (0 : ℝ)..1, Q (0, v))
  rw [hi]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [d4s]
variable [MeasurableSpace S] [BorelSpace S] [T3Space S]
theorem taJ
    (D : aO g) (e : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {e₁ e₂ : (x : S) → TangentSpace (𝓡 2) x}
    (he₁ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) e.source)
    (he₂ : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) e.source)
    (a6p : ∀ x ∈ e.source, g.inner x (e₁ x) (e₁ x) = 1)
    (a8I : ∀ x ∈ e.source, g.inner x (e₂ x) (e₂ x) = 1)
    (horth : ∀ x ∈ e.source, g.inner x (e₁ x) (e₂ x) = 0)
    (hpos : ∀ x ∈ e.source,
      let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
      let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
      0 < g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
        g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x))
    (adp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆ e.target) :
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let P := D.bdu e₁ e₂ X ∘ e.symm
    let Q := D.bdu e₁ e₂ Y ∘ e.symm
    (∫ x in e.symm '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1},
      D.aF x ∂g.e6) =
      -2 * ((∫ u in (0 : ℝ)..1, P (u, 0)) -
        (∫ u in (0 : ℝ)..1, P (u, 1 - u) - Q (u, 1 - u)) -
        ∫ v in (0 : ℝ)..1, Q (0, v)) := by
  dsimp only
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  have hdensity (p : ℝ × ℝ) (hp : p ∈ e.target) :
      g.dyh e.symm p =
        g.inner (e.symm p) (X (e.symm p)) (e₁ (e.symm p)) *
          g.inner (e.symm p) (Y (e.symm p)) (e₂ (e.symm p)) -
        g.inner (e.symm p) (X (e.symm p)) (e₂ (e.symm p)) *
          g.inner (e.symm p) (Y (e.symm p)) (e₁ (e.symm p)) := by
    have hx := e.map_target hp
    have h := g.s6P e.symm p
      (e₁ (e.symm p)) (e₂ (e.symm p)) (a6p _ hx) (a8I _ hx) (horth _ hx)
    dsimp only at h
    rw [← hw8 e he hei hp (1, 0),
      ← hw8 e he hei hp (0, 1)] at h
    rw [abs_of_pos (hpos _ hx)] at h
    exact h
  rw [g.s6T e.symm hei he
    D.ayr.continuousOn
    PoincareMT.Surface.kSf.measurableSet adp]
  refine (PoincareMT.Surface.tgd
    (fun p => D.aF (e.symm p) * g.dyh e.symm p)
    (((D.ayr.comp_continuousOn e.symm.continuousOn).mul
      (g.n2t e.symm hei he)).mono adp)).trans ?_
  calc
    _ = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u),
        let x := e.symm (u, v)
        D.aF x *
          (g.inner x (X x) (e₁ x) * g.inner x (Y x) (e₂ x) -
            g.inner x (X x) (e₂ x) * g.inner x (Y x) (e₁ x)) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      apply intervalIntegral.integral_congr
      intro v hv
      rw [uIcc_of_le (sub_nonneg.mpr hu.2)] at hv
      exact congrArg (D.aF (e.symm (u, v)) * ·)
        (hdensity (u, v) (adp ⟨hu.1, hv.1, by linarith [hv.2]⟩))
    _ = _ := D.tgb e he hei he₁ he₂
      a6p a8I horth adp
end PoincareMT.aO
end
section
open scoped Manifold ContDiff
namespace Poincare.Manifold
open Set
theorem z12
    (d : Qf (𝓡 2) (𝓡 2)
      PoincareMT.aZ PoincareMT.aZ ∞) :
    ∃ A : Qc ℝ (Fin 3) ≃ₗᵢ[ℝ] Qc ℝ (Fin 3),
      ∃ f : ℝ → Qf (𝓡 2) (𝓡 2)
        PoincareMT.aZ PoincareMT.aZ ∞,
        Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun z : ℝ × PoincareMT.aZ => f z.1 z.2) ∧
        Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun z : ℝ × PoincareMT.aZ => (f z.1).symm z.2) ∧
        (∀ p : PoincareMT.aZ,
          (f 0 p : Qc ℝ (Fin 3)) = A p) ∧
        (∀ p : PoincareMT.aZ, f 1 p = d p) := by
  classical
  let p : PoincareMT.aZ :=
    ⟨EuclideanSpace.single 0 1, by simp [Metric.mem_sphere, dist_zero_right]⟩
  obtain ⟨A, a, ha, Φ, hΦ0, hΦs, U, hU, hpU, hΦ1⟩ :=
    dfz.z13 d p
  let b := (d.trans (Φ 1)).trans a.symm
  have hbU : EqOn b id U := by
    intro q hq
    change a.symm (Φ 1 (d q)) = q
    rw [hΦ1 q hq, a.symm_apply_apply]
  have hbp : b p = p := hbU hpU
  obtain ⟨g, hg, K, hK, a5W⟩ := dfz.z14 b p hU hpU hbU
  obtain ⟨F, hFs, hF0, hF1, S, hS, arE⟩ :=
    dfz.z15 g hK a5W
  obtain ⟨H, hHs, _, hH0, hH1, _⟩ :=
    dfz.z16 b p hbp F hF0 hFs hS arE
      (fun x => (hF1 x).trans (hg x))
  let f : ℝ → Qf (𝓡 2) (𝓡 2)
      PoincareMT.aZ PoincareMT.aZ ∞ :=
    fun t => ((H t).trans a).trans (Φ t).symm
  have hf : Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun z : ℝ × PoincareMT.aZ => f z.1 z.2) :=
    (eYp Φ hΦs).comp
      (contMDiff_fst.prodMk (a.contMDiff.comp hHs))
  refine ⟨A, f, hf, eYp f hf, ?_, ?_⟩
  · intro q
    have hz : (Φ 0).symm (a (H 0 q)) = a q := by
      rw [hH0]
      apply (Φ 0).injective
      change Φ 0 ((Φ 0).symm (a q)) = Φ 0 (a q)
      rw [(Φ 0).apply_symm_apply, hΦ0]
    exact (congrArg Subtype.val hz).trans (ha q)
  · intro q
    change (Φ 1).symm (a (H 1 q)) = d q
    rw [hH1]
    change (Φ 1).symm (a (a.symm (Φ 1 (d q)))) = d q
    rw [a.apply_symm_apply, (Φ 1).symm_apply_apply]
end Poincare.Manifold
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.ata
variable {Q : Type u} [Qb Q]
  [Qi (Qc ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
  (S : ata Q p U)
private theorem mAe
    {f : aZ → Q} (hf : Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞ f)
    {F : aZ → vG} (hF : Ql F)
    (hmem : ∀ q, Quotient.mk' (F q) ≠ p) (hlift : ∀ q, S.cover (F q) = f q) :
    Manifold.IsImmersion (𝓡 2) (𝓡 3) ∞ F := by
  apply Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement)
  intro x
  let h := hf.isImmersionOfComplement_complement x
  obtain ⟨φ, hx, heq⟩ := S.aHq ⟨F x, hmem x⟩
  let s := F ⁻¹' φ.source
  have hs : IsOpen s := φ.open_source.preimage hF
  let d := h.domChart.restr s
  let b := φ.toOpenPartialHomeomorph.trans h.codChart
  have a8z : d.source = h.domChart.source ∩ s :=
    h.domChart.restr_source' s hs
  have hb : b ∈ IsManifold.maximalAtlas (𝓡 3) ∞ vG := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · exact (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).comp
        (φ.contMDiffOn.mono inter_subset_left) inter_subset_right
    · exact φ.symm.contMDiffOn.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mono
          inter_subset_left) inter_subset_right
  have hsource (y : aZ) (hy : y ∈ d.source) : F y ∈ b.source := by
    rw [a8z] at hy
    change F y ∈ φ.source ∧ φ (F y) ∈ h.codChart.source
    refine ⟨hy.2, ?_⟩
    rw [← heq hy.2, hlift]
    exact h.source_subset_preimage_source hy.1
  have hdx : x ∈ d.source := by
    rw [a8z]
    exact ⟨h.mem_domChart_source, hx⟩
  apply Manifold.IsImmersionAtOfComplement.mk_of_charts h.equiv d b hdx
    (hsource x hdx) (restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hs) hb hsource
  intro v hv
  have hv' : v ∈ d.target := by simpa using hv
  have hdv := d.map_target hv'
  rw [a8z] at hdv
  change h.codChart (φ (F (d.symm v))) = h.equiv (v, 0)
  rw [← heq hdv.2, hlift]
  apply h.writtenInCharts
  simpa using hv'.1
private theorem rWq
    {f : aZ → Q} (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {F : aZ → vG} (hF : Ql F)
    (hmem : ∀ q, Quotient.mk' (F q) ≠ p) (hlift : ∀ q, S.cover (F q) = f q) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F := by
  have hi := S.mAe hf.isImmersion hF hmem hlift
  refine ⟨hi, (hF.isClosedEmbedding ?_).isEmbedding⟩
  intro x y hxy
  exact hf.isEmbedding.injective
    ((hlift x).symm.trans ((congrArg S.cover hxy).trans (hlift y)))
theorem z2I
    (f : aZ → Q) (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (hU : ∀ q, f q ∈ U) :
    ∃ F : aZ → vG,
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ F ∧
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => -F q) ∧
      (∀ q, Quotient.mk' (F q) ≠ p) ∧
      (∀ q, S.cover (F q) = f q) ∧
      Disjoint (range F) (range (fun q => -F q)) ∧
      {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ range f} =
        range F ∪ range (fun q => -F q) := by
  let : SimplyConnectedSpace aZ := Poincare.Topology.dbA 0
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qc ℝ (Fin 2)) aZ
  let fU : C(aZ, U) :=
    ⟨fun q => ⟨f q, hU q⟩, hf.contMDiff.continuous.subtype_mk _⟩
  let q₀ : aZ := Poincare.Topology.by8 0
  obtain ⟨x₀, hx₀⟩ := S.e6i (fU q₀)
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    S.i6B.existsUnique_continuousMap_lifts fU q₀ x₀ hx₀
  let F : aZ → vG := fun q => (L q).val
  have hF : Ql F := continuous_subtype_val.comp L.continuous
  have hmem (q : aZ) : Quotient.mk' (F q) ≠ p := (L q).property
  have hlift (q : aZ) : S.cover (F q) = f q :=
    congrArg Subtype.val (congrFun hL q)
  have bS9 (q : aZ) : Quotient.mk' (-F q) ≠ p :=
    (bev.antipode ⟨F q, hmem q⟩).property
  have ns9 (q : aZ) : S.cover (-F q) = f q :=
    ((S.fibers (-F q) (F q) (bS9 q) (hmem q)).mpr (Or.inr rfl)).trans (hlift q)
  refine ⟨F, S.rWq hf hF hmem hlift,
    S.rWq hf hF.neg bS9 ns9,
    hmem, hlift, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro z ⟨a, ha⟩ ⟨b, hb⟩
    have heq : F a = -F b := ha.trans hb.symm
    have hab : a = b := hf.isEmbedding.injective
      ((hlift a).symm.trans ((congrArg S.cover heq).trans (ns9 b)))
    subst b
    exact ne_neg_of_mem_unit_sphere ℝ (F a) heq
  · ext q
    constructor
    · rintro ⟨hq, x, hx⟩
      have heq : S.cover q = S.cover (F x) := hx.symm.trans (hlift x).symm
      rcases (S.fibers q (F x) hq (hmem x)).mp heq with h | h
      · exact Or.inl ⟨x, h.symm⟩
      · exact Or.inr ⟨x, h.symm⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨hmem x, x, (hlift x).symm⟩
      · exact ⟨bS9 x, x, (ns9 x).symm⟩
end PoincareMT.ata
namespace PoincareMT.nJ
end PoincareMT.nJ
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.d9
variable {M : Type u} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M]
  [Qj (𝓡 3) ∞ M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem ac6S (f : aZ → ℝ)
    (hf : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞
      (fun q => N.cO (q, f q)) :=
  N.aMz.sp0 N.acz
    N.afX (RiemannianMetric.alu 2) f hf
      (fun q => ⟨mem_univ q, hdom q⟩)
theorem fhK (f₀ f₁ : aZ → ℝ)
    (hf₀ : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ f₀)
    (hf₁ : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ f₁)
    (h₀ : ∀ q, f₀ q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (h₁ : ∀ q, f₁ q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    at2 N.carrier
      (range (fun q => N.cO (q, f₀ q)))
      (range (fun q => N.cO (q, f₁ q))) := by
  let height := fun (z : ℝ × aZ) => (1 - z.1) * f₀ z.2 + z.1 * f₁ z.2
  have hsmooth : Qo (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ height :=
    ((contMDiff_const.sub contMDiff_fst).mul (hf₀.comp contMDiff_snd)).add
      (contMDiff_fst.mul (hf₁.comp contMDiff_snd))
  have ju (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : aZ) :
      height (t, q) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    exact convex_Ioo _ _ (h₀ q) (h₁ q) (sub_nonneg.mpr ht.2) ht.1 (by ring)
  refine ⟨fun z => N.cO (z.2, height z), ?_, ?_, ?_, ?_⟩
  · exact N.acz.comp
      (contMDiff_snd.prodMk hsmooth).contMDiffOn
      (fun z hz => ⟨mem_univ _, ju z.1 hz.1 z.2⟩)
  · intro t ht
    refine ⟨N.ac6S (fun q => height (t, q))
      (((contMDiff_const.sub contMDiff_const).mul hf₀).add
        (contMDiff_const.mul hf₁)) (ju t ht), ?_⟩
    rintro x ⟨q, rfl⟩
    exact N.acj ⟨mem_univ _, ju t ht q⟩
  · simp only [height, sub_zero, one_mul, zero_mul, add_zero]
  · simp only [height, sub_self, zero_mul, one_mul, zero_add]
end PoincareMT.d9
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
def bTF (r : ℝ) : Set M :=
  N.cO '' (univ ×ˢ Icc (-r) r)
theorem bAR {r : ℝ} (hr : r < N.epsilon⁻¹) :
    N.bTF r ⊆ N.carrier := by
  rintro x ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
  exact N.acj ⟨mem_univ _, by constructor <;> linarith [ht.1, ht.2]⟩
theorem dDv {r : ℝ} (hr : r < N.epsilon⁻¹) :
    Qk (N.bTF r) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply N.acz.continuousOn.mono
  intro z hz
  exact ⟨mem_univ _, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
private def kwi {r : ℝ} (hr : 0 < r) (hrN : r < N.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r) :
    N.carrier ≃ₜ N.carrier :=
  N.aMz.toHomeomorphSourceTarget.symm.trans
    ((Homeomorph.Vertical.rOM hr hrN.le h hh hbound).trans
      N.aMz.toHomeomorphSourceTarget)
private theorem rON {r : ℝ} (hr : 0 < r)
    (hrN : r < N.epsilon⁻¹) (h : aZ → ℝ) (hh : Ql h)
    (hbound : ∀ q, |h q| < r) (x : N.carrier) :
    (N.kwi hr hrN h hh hbound x : M) =
      N.cO (Homeomorph.Vertical.c1i r h (N.dD x)) := rfl
private theorem rOO {r : ℝ} (hr : 0 < r)
    (hrN : r < N.epsilon⁻¹) (h : aZ → ℝ) (hh : Ql h)
    (hbound : ∀ q, |h q| < r) (x : N.carrier) (hx : (x : M) ∉ N.bTF r) :
    N.kwi hr hrN h hh hbound x = x := by
  apply Subtype.ext
  rw [N.rON]
  have ht : r ≤ |(N.dD x).2| := by
    by_contra ht
    have ht' := abs_lt.mp (lt_of_not_ge ht)
    exact hx ⟨N.dD x, ⟨mem_univ _, ht'.1.le, ht'.2.le⟩,
      N.aif x.property⟩
  rw [Homeomorph.Vertical.rOP ht]
  exact N.aif x.property
variable [T2Space M]
def bv1 {r : ℝ} (hr : 0 < r) (hrN : r < N.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r) : M ≃ₜ M :=
  (N.kwi hr hrN h hh hbound).j83 N.rO
    (N.dDv hrN) (N.bAR hrN)
    (N.rOO hr hrN h hh hbound)
theorem bXx {r : ℝ} (hr : 0 < r) (hrN : r < N.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r)
    {x : M} (hx : x ∉ N.bTF r) : N.bv1 hr hrN h hh hbound x = x :=
  Homeomorph.qBH _ _ _ _ _ hx
theorem rOQ {r : ℝ} (hr : 0 < r) (hrN : r < N.epsilon⁻¹)
    (h : aZ → ℝ) (hh : Ql h) (hbound : ∀ q, |h q| < r)
    {z : e8} (hz : z ∈ N.acG) :
    N.bv1 hr hrN h hh hbound (N.cO z) =
      N.cO (Homeomorph.Vertical.c1i r h z) := by
  have heq := Homeomorph.qBG
    (N.kwi hr hrN h hh hbound) N.rO
    (N.dDv hrN) (N.bAR hrN)
    (N.rOO hr hrN h hh hbound)
    (⟨N.cO z, N.acj hz⟩ : N.carrier)
  change N.bv1 hr hrN h hh hbound (N.cO z) = _ at heq
  rw [N.rON, N.aib hz] at heq
  exact heq
theorem b1S {r : ℝ} (hr : 0 < r)
    (hrN : r < N.epsilon⁻¹) (h : aZ → ℝ) (hh : Ql h)
    (hbound : ∀ q, |h q| < r) :
    N.bv1 hr hrN h hh hbound '' N.lK =
      range (fun q => N.cO (q, h q)) := by
  have hz (q : aZ) : (q, (0 : ℝ)) ∈ N.acG :=
    ⟨mem_univ _, by constructor <;> linarith [inv_pos.mpr N.epsilon_pos]⟩
  rw [← N.bkT, ← range_comp]
  congr 1
  funext q
  rw [Function.comp_apply, N.rOQ hr hrN h hh hbound (hz q)]
  simp [Homeomorph.Vertical.c1i, Homeomorph.Vertical.etT hr]
variable [MeasurableSpace M] [BorelSpace M] [T3Space M]
theorem jWf {r : ℝ} (hr : 0 < r)
    (hrN : r < N.epsilon⁻¹) (h : aZ → ℝ) (hh : Ql h)
    (hbound : ∀ q, |h q| < r) (x : M) :
    N.bv1 hr hrN h hh hbound '' connectedComponent x = connectedComponent x := by
  apply Homeomorph.l4L
    (U := N.carrier) _ N.aNT.isPreconnected
  intro y hy
  exact N.bXx hr hrN h hh hbound
    (fun hmem => hy (N.bAR hrN hmem))
omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [T3Space M] in
theorem bPw (h : aZ → ℝ) (hh : Ql h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ r : ℝ, 0 < r ∧ r < N.epsilon⁻¹ ∧ ∀ q, |h q| < r := by
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set aZ).Nonempty) hh.abs.continuousOn
  have hqN : |h q| < N.epsilon⁻¹ := abs_lt.mpr (hdom q)
  refine ⟨(|h q| + N.epsilon⁻¹) / 2, ?_, ?_, ?_⟩
  · linarith [abs_nonneg (h q), inv_pos.mpr N.epsilon_pos]
  · linarith
  · intro p
    have hp : |h p| ≤ |h q| := hq (mem_univ p)
    linarith
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem jEa (B : d9 g) {s : ℝ}
    (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (V : Set M) (hV : IsOpen V)
    (hc : ∀ q : aZ, B.cO (q, s) ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : aZ) (t : ℝ), |t| < r →
      s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
      B.cO (q, s + t) ∈ V := by
  let U : Set e8 := B.acG ∩ B.cO ⁻¹' V
  have hU : IsOpen U := B.acz.continuousOn.isOpen_inter_preimage
    B.aJf hV
  let shift : e8 → e8 := fun p => (p.1, s + p.2)
  have hshift : Ql shift :=
    continuous_fst.prodMk (continuous_const.add continuous_snd)
  have hzero : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ shift ⁻¹' U := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact ⟨⟨mem_univ _, by simpa [shift] using hs⟩, by simpa [shift] using hc q⟩
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qk (univ : Set aZ))
    (isCompact_singleton : Qk ({0} : Set ℝ)) (hU.preimage hshift) hzero
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv 0 (hz (by simp))
  refine ⟨r, hr, fun q t ht => ?_⟩
  have hqt := huv (show (q, t) ∈ u ×ˢ v from
    ⟨hu (mem_univ q), hrv (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩)
  exact ⟨hqt.1.2, hqt.2⟩
theorem lr7 (A B : d9 g) {s : ℝ}
    (hs : s ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹)
    (hc : ∀ q : aZ, B.cO (q, s) ∈ A.carrier) :
    ∃ r : ℝ, 0 < r ∧ ∀ (q : aZ) (t : ℝ), |t| < r →
      s + t ∈ Ioo (-B.epsilon⁻¹) B.epsilon⁻¹ ∧
      B.cO (q, s + t) ∈ A.carrier :=
  B.jEa hs A.carrier A.rO hc
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
theorem dn3 (U : Opens e8)
    (hzero : ∀ q : aZ, (q, (0 : ℝ)) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r → p ∈ U := by
  have hz : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact hzero q
  obtain ⟨u, v, _, hv, hu, h0, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qk (univ : Set aZ))
    (isCompact_singleton : Qk ({0} : Set ℝ)) U.isOpen hz
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv 0 (h0 (by simp))
  refine ⟨r, hr, fun p hp => huv ⟨hu (mem_univ p.1), ?_⟩⟩
  exact hrv (by simpa [Metric.mem_ball, Real.dist_eq] using hp)
end PoincareMT.aOB
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem dRT
    (f : aZ → ℝ) (hf : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hdom : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (r : ℝ) (D : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
        e8 N.aeb ∞),
      0 < r ∧
      (∀ p, (N.dD (D p)).1 = p.1) ∧
      (∀ p : e8, |p.2| < r →
        N.dD (D p) = (p.1, f p.1 + p.2)) ∧
      ∀ p : e8,
        (N.dD (D p)).2 ≤ f p.1 ↔ p.2 ≤ 0 := by
  obtain ⟨K, dRS, a0F, kyu, d8K⟩ := N.ntn f hf hdom
  let h : e8 → ℝ := fun p => (N.dD (K p)).2 - f p.1
  have hh : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h :=
    (contMDiff_snd.comp (contMDiff_subtype_val.comp
      (N.exW.symm.contMDiff.comp K.contMDiff))).sub
        (hf.comp contMDiff_fst)
  have hz (q : aZ) : h (q, 0) = 0 := by
    dsimp [h]
    rw [a0F, N.aib ⟨mem_univ _, hdom q⟩]
    exact sub_self _
  have hp (q : aZ) : 0 < deriv (fun t : ℝ => h (q, t)) 0 := by
    obtain ⟨a, ha, hd⟩ := kyu (q, 0)
    have hhd := hd.sub_const (f q)
    change HasDerivAt (fun t : ℝ => h (q, t)) a 0 at hhd
    rwa [hhd.deriv]
  obtain ⟨R, C, hR, adu1, bWl, _, iDh, adu2⟩ :=
    aOB.jD9 h hh hz hp
  have kyv (p : e8) : (C.symm p).1 = p.1 := by
    simpa only [C.apply_symm_apply] using (adu1 (C.symm p)).symm
  let U : Opens e8 :=
    ⟨{p | |(C.symm p).2| < R},
      isOpen_lt ((continuous_snd.comp C.symm.continuous).abs) continuous_const⟩
  have hU0 (q : aZ) : (q, (0 : ℝ)) ∈ U := by
    have heq : C.symm (q, 0) = (q, 0) := by
      simpa only [bWl] using C.symm_apply_apply (q, 0)
    change |(C.symm (q, 0)).2| < R
    simpa only [heq, abs_zero] using hR
  obtain ⟨r, hr, hrc⟩ := aOB.dn3 U hU0
  let D := C.symm.trans K
  refine ⟨r, D, hr, ?_, ?_, ?_⟩
  · intro p
    change (N.dD (K (C.symm p))).1 = p.1
    rw [dRS, kyv]
  · intro p hpr
    have heq := adu2 (C.symm p).1 (C.symm p).2 (hrc p hpr)
    have hpair : ((C.symm p).1, (C.symm p).2) = C.symm p := Prod.eta _
    rw [hpair, C.apply_symm_apply] at heq
    have ju := congrArg Prod.snd heq
    change p.2 = (N.dD (K (C.symm p))).2 - f (C.symm p).1 at ju
    rw [kyv] at ju
    apply Prod.ext
    · exact (dRS (C.symm p)).trans (kyv p)
    · change (N.dD (K (C.symm p))).2 = f p.1 + p.2
      linarith
  · intro p
    have hs := d8K (C.symm p).1 (C.symm p).2
    change (N.dD (K (C.symm p))).2 ≤ f (C.symm p).1 ↔
      (C.symm p).2 ≤ 0 at hs
    have hp := iDh (C.symm p)
    rw [C.apply_symm_apply] at hp
    rw [kyv] at hs
    exact hs.trans hp.symm
end PoincareMT.d9
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT
namespace ae2
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M]
def toDiffeomorph (U : Opens M) (T : ae2 (U : Set M)) :
    Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) domain U ∞ where
  toFun z := ⟨T.coordinate z, by
    have h := (T.homeomorph (z.1.1, ⟨z.1.2, z.property.2⟩)).property
    rwa [T.aLn] at h⟩
  invFun x := ⟨T.inverse x, T.auh x x.property⟩
  left_inv z := Subtype.ext (T.tA z.property)
  right_inv x := Subtype.ext (T.z7 x.property)
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff U]
    exact T.av5.comp_contMDiff contMDiff_subtype_val fun z => z.property
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff domain]
    exact T.yF.comp_contMDiff contMDiff_subtype_val fun x => x.property
@[simp] theorem toDiffeomorph_apply (U : Opens M) (T : ae2 (U : Set M))
    (z : domain) : (T.toDiffeomorph U z : M) = T.coordinate z := rfl
@[simp] theorem toDiffeomorph_symm_apply (U : Opens M) (T : ae2 (U : Set M))
    (x : U) : (T.toDiffeomorph U).symm x = ⟨T.inverse x, T.auh x x.property⟩ := rfl
end ae2
namespace d9
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem etU (N : d9 g) :
    ∃ E : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      ae2.domain e8 ∞,
      ∀ q : aZ, E ⟨(q, 1 / 2), mem_univ _, by norm_num⟩ = (q, 0) := by
  have hzero : (0 : ℝ) ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
  obtain ⟨K, _, a0F, _, _⟩ :=
    N.ntn (fun _ => 0) contMDiff_const (fun _ => hzero)
  let F := N.fSy.toDiffeomorph N.aeb
  refine ⟨F.trans K.symm, ?_⟩
  intro q
  let z : ae2.domain := ⟨(q, 1 / 2), mem_univ _, by norm_num⟩
  have hF : (F z : M) = N.cO (q, 0) := by
    change N.cO (q, (2 * (1 / 2) - 1) * N.epsilon⁻¹) = _
    norm_num
  have heq : F z = K (q, 0) := Subtype.ext (hF.trans (a0F q).symm)
  change K.symm (F z) = (q, 0)
  rw [heq, K.symm_apply_apply]
end d9
end PoincareMT
end
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.d9
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem aduX (c : ℝ)
    (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (T : Qf CylModel (𝓡 3) e8 N.aeb ∞)
    (aX6 : ∀ p : e8,
      c < (N.dD (T p)).2 ↔ 0 < p.2) :
    range (fun q : aZ => (T (q, 0) : M)) =
      range (fun q : aZ => N.cO (q, c)) := by
  obtain ⟨K, _, a0F, _, d8K⟩ :=
    N.ntn (fun _ => c) contMDiff_const (fun _ => hc)
  let e := (T.trans K.symm).toHomeomorph
  have he (p : e8) : K (e p) = T p := K.apply_symm_apply (T p)
  have kH (p : e8) : 0 < (e p).2 ↔ 0 < p.2 := by
    have h := not_congr (d8K (e p).1 (e p).2)
    simp only [not_le] at h
    rw [← h, he]
    exact aX6 p
  let P : Set e8 := univ ×ˢ Ioi (0 : ℝ)
  have hpre : e ⁻¹' P = P := by
    ext p
    simpa only [P, mem_preimage, mem_prod, mem_univ, mem_Ioi, true_and] using kH p
  have cW := e.preimage_frontier P
  rw [hpre] at cW
  have hzero (p : e8) : (e p).2 = 0 ↔ p.2 = 0 := by
    have h := Set.ext_iff.mp cW p
    simpa only [P, mem_preimage, frontier_univ_prod_eq, frontier_Ioi,
      mem_prod, mem_univ, mem_singleton_iff, true_and] using h
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(e (q, 0)).1, ?_⟩
    have hz := (hzero (q, 0)).2 rfl
    have hp : ((e (q, 0)).1, 0) = e (q, 0) := by
      exact Prod.ext rfl hz.symm
    change N.cO ((e (q, 0)).1, c) = (T (q, 0) : M)
    rw [← a0F, hp, he]
  · rintro ⟨q, rfl⟩
    let p := e.symm (q, 0)
    have hep : e p = (q, 0) := e.apply_symm_apply _
    have hp : p.2 = 0 := (hzero p).1 (congrArg Prod.snd hep)
    refine ⟨p.1, ?_⟩
    have hpair : (p.1, 0) = p := Prod.ext rfl hp.symm
    change (T (p.1, 0) : M) = N.cO (q, c)
    rw [hpair, ← he, hep, a0F]
theorem ig1 [T2Space M] (U : Opens M) (c : ℝ)
    (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (F : Qf CylModel (𝓡 3) e8 U ∞)
    (T : Qf CylModel (𝓡 3) e8 N.aeb ∞)
    (cgF : ∀ p : e8, 0 < p.2 → (F p : M) = T p)
    (aX6 : ∀ p : e8,
      c < (N.dD (T p)).2 ↔ 0 < p.2) :
    range (fun q : aZ => (F (q, 0) : M)) =
      range (fun q : aZ => N.cO (q, c)) := by
  have heq : EqOn (fun p => (F p : M)) (fun p => (T p : M))
      (univ ×ˢ Ioi (0 : ℝ)) := fun p hp => cgF p hp.2
  have hzero (q : aZ) : (F (q, 0) : M) = T (q, 0) := by
    apply heq.closure (continuous_subtype_val.comp F.continuous)
      (continuous_subtype_val.comp T.continuous)
    simp only [closure_prod_eq, closure_univ, closure_Ioi, mem_prod, mem_univ,
      mem_Ici, le_refl, and_self]
  rw [show (fun q : aZ => (F (q, 0) : M)) =
    (fun q : aZ => (T (q, 0) : M)) from funext hzero]
  exact N.aduX c hc T aX6
end PoincareMT.d9
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private def reflection : Qf CylModel CylModel
    e8 e8 ∞ where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
  contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg
variable {M : Type*} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M] [Qj (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem pWt (N : d9 g) (hN : N.IsSeparating)
    (U V : Opens M) (hNU : N.carrier ⊆ U) (hNV : N.carrier ⊆ V)
    (F : Qf CylModel (𝓡 3) e8 U ∞)
    (B : Qf CylModel (𝓡 3) e8 V ∞)
    (hF : (fun p : e8 => (F p : M)) '' {p | p.2 ≤ 0} =
      {x | x ∈ N.carrier ∧ (N.dD x).2 ≤ 0})
    (hB : (fun p : e8 => (B p : M)) '' {p | p.2 ≤ 0} =
      {x | x ∈ N.carrier ∧ 0 ≤ (N.dD x).2})
    (rF rB : ℝ) (hrF : 0 < rF) (hrB : 0 < rB)
    (advc : ∀ p : e8, |p.2| < rF → (F p : M) = N.cO p)
    (gC8 : ∀ p : e8, |p.2| < rB →
      (B p : M) = N.cO (p.1, -p.2)) :
    ∃ D : Qf CylModel (𝓡 3) e8 ↥(U ⊔ V) ∞,
      (∀ q : aZ, (D (q, 0) : M) = N.cO (q, 0)) ∧
      range (fun q : aZ => (D (q, 0) : M)) = N.lK := by
  let R := (fun p : e8 => (F p : M)) '' {p | 0 < p.2}
  let L := (fun p : e8 => (B p : M)) '' {p | 0 < p.2}
  obtain ⟨hRL, hRS, _, hcover, _⟩ := advb N hN U V hNU hNV F B hF hB
  change Disjoint R L at hRL
  change Disjoint R N.lK at hRS
  change (U : Set M) ∪ V = (R ∪ N.lK) ∪ L at hcover
  let B' := reflection.trans B
  have hB' (p : e8) : (B' p : M) = B (p.1, -p.2) := rfl
  have aQp (q : aZ) : (B (q, 0) : M) = N.cO (q, 0) := by
    simpa only [neg_zero] using gC8 (q, 0) (by simpa only [abs_zero] using hrB)
  have dQA : (fun p : e8 => (B' p : M)) '' {p | p.2 ≤ 0} =
      L ∪ N.lK := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      change p.2 ≤ 0 at hp
      rcases lt_or_eq_of_le hp with hp | hp
      · exact Or.inl ⟨(p.1, -p.2), neg_pos.mpr hp, (hB' p).symm⟩
      · right
        change (B' p : M) ∈ N.lK
        rw [hB', hp, neg_zero, aQp, ← N.bkT]
        exact mem_range_self p.1
    · rintro (⟨p, hp, rfl⟩ | hx)
      · refine ⟨(p.1, -p.2), ?_, ?_⟩
        · change -p.2 ≤ 0
          exact neg_nonpos.mpr (le_of_lt hp)
        change (B' (p.1, -p.2) : M) = B p
        simp only [hB', neg_neg]
      · rw [← N.bkT] at hx
        obtain ⟨q, rfl⟩ := hx
        refine ⟨(q, 0), by change (0 : ℝ) ≤ 0; exact le_rfl, ?_⟩
        change (B' (q, 0) : M) = N.cO (q, 0)
        rw [hB', neg_zero, aQp]
  have hagree (p : e8) (hp : |p.2| < min rF rB) : (B' p : M) = F p := by
    rw [hB', gC8 (p.1, -p.2) (by simpa only [abs_neg] using hp.trans_le (min_le_right _ _)),
      neg_neg, advc p (hp.trans_le (min_le_left _ _))]
  have hsep (p q : e8) (hp : p.2 ≤ 0) (hq : 0 < q.2) :
      (B' p : M) ≠ F q := by
    intro heq
    have hx : (B' p : M) ∈ L ∪ N.lK := dQA ▸ mem_image_of_mem _ hp
    have hqR : (B' p : M) ∈ R := heq.symm ▸ mem_image_of_mem _ hq
    rcases hx with hx | hx
    · exact disjoint_left.mp hRL hqR hx
    · exact disjoint_left.mp hRS hqR hx
  obtain ⟨W, D, hD, hW⟩ := Poincare.fPu V U B' F
    (min rF rB) (lt_min hrF hrB) hagree hsep
  have advd : W = U ⊔ V := by
    apply SetLike.coe_injective
    rw [dQA] at hW
    change (W : Set M) = (U : Set M) ∪ V
    rw [hW, hcover]
    ext x
    simp only [mem_union]
    tauto
  have hzero (q : aZ) : (D (q, 0) : M) = N.cO (q, 0) := by
    rw [hD, if_pos le_rfl, hB', neg_zero, aQp]
  have hout : ∃ D : Qf CylModel (𝓡 3) e8 W ∞,
      (∀ q : aZ, (D (q, 0) : M) = N.cO (q, 0)) ∧
      range (fun q : aZ => (D (q, 0) : M)) = N.lK := by
    refine ⟨D, hzero, ?_⟩
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => N.cO (q, 0)) from funext hzero, N.bkT]
  exact advd ▸ hout
end PoincareMT.aOB
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zH3
    (b : Qf (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → S2) (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E2) 1,
      Qm (𝓡 2) (𝓡 2) ∞ g x) :
    ∃ C : Opens E3,
      ∃ e : Qf (𝓡 3) 𝓘(Real, Hemisphere.Plane (g 0 : E3) × Real)
          C (Hemisphere.Plane (g 0 : E3) × Real) ∞,
        (b '' closedBall 0 1) ∩ C =
          (fun p => (e.symm p : E3)) '' {p | 0 ≤ p.2 ∧ p.2 ≤ 1} ∧
        (b '' ball 0 1) ∩ C =
          (fun p => (e.symm p : E3)) '' {p | 0 < p.2 ∧ p.2 < 1} ∧
        (fun x => b (g x)) '' ball (0 : E2) 1 =
          (fun p => (e.symm p : E3)) '' {p | p.2 = 0} ∧
        ((fun x => b (g x)) '' closedBall (0 : E2) 1) ∩ C =
          (fun p => (e.symm p : E3)) '' {p | p.2 = 0} ∧
        (b '' closedBall 0 1) \ C ⊆
          (fun x => b (g x)) '' sphere (0 : E2) 1 := by
  obtain ⟨J, H, hHB, mqw, _, _, hHD, mqx, hHE⟩ :=
    Normalization.mtk b g hgi hgl
  let hv := norm_eq_of_mem_sphere (g 0)
  let C₀ := ccD hv
  let e₀ := eeJ hv
  let C := foj H C₀
  let e := (a5z H C₀).trans e₀
  have jU (p : Hemisphere.Plane (g 0 : E3) × Real) :
      (e.symm p : E3) = H.symm (e₀.symm p : E3) := rfl
  have hclosed := gNT H C₀ e₀.symm hHB
    (mqq hv)
  have hopen := gNT H C₀ e₀.symm mqw
    (mqr hv)
  have aj9 := gNT H C₀ e₀.symm hHD
    (mqu hv)
  refine ⟨C, e, hclosed, hopen, ?_, aj9, ?_⟩
  · apply (H.toEquiv.injective.image_injective)
    change H '' ((fun x => b (g x)) '' ball (0 : E2) 1) =
      H '' ((fun p => (e.symm p : E3)) '' {p | p.2 = 0})
    rw [mqx, iHr hv, image_image]
    apply image_congr
    intro p _
    change (bGG hv p : E3) = H (H.symm (e₀.symm p : E3))
    rw [H.apply_symm_apply]
    rfl
  · intro y hy
    have hHy : H y ∈ closedBall (0 : E3) 1 := hHB ▸ mem_image_of_mem H hy.1
    have hnot : H y ∉ C₀ := hy.2
    have u6 := mqv hv ⟨hHy, hnot⟩
    rw [← hHE] at u6
    obtain ⟨z, hz, he⟩ := u6
    exact H.injective he ▸ hz
end Poincare.Manifold.kG.Rounding
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
def ah3 (v : E3) : Set E3 :=
  (fun p : S2 => aKu v p • (p : E3)) ''
    {p : S2 | 0 ≤ inner Real v (p : E3)}
theorem cUy {v y : E3}
    (hy : y ∈ ah3 v) : 0 ≤ inner Real v y := by
  obtain ⟨p, hp, rfl⟩ := hy
  rw [inner_smul_right]
  exact mul_nonneg (ciu v p).le hp
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private theorem zNo
    (B L : Qf (𝓡 3) (𝓡 3) E3 E3 ∞)
    (m n : E2 → S2) {x : E2} (hx : x ∈ ball 0 1)
    (hml : Qm (𝓡 2) (𝓡 2) ∞ m x)
    (hnl : Qm (𝓡 2) (𝓡 2) ∞ n x)
    (hmark : ∀ z ∈ closedBall (0 : E2) 1, B (m z : E3) = L (n z : E3))
    {X : Set E3} (hp : B (m x : E3) ∈ closure X)
    (hXB : X ⊆ (B '' closedBall (0 : E3) 1)ᶜ)
    (hXL : X ⊆ (L '' closedBall (0 : E3) 1)ᶜ) :
    ∃ V : Set E3, IsOpen V ∧ B (m x : E3) ∈ V ∧
      (L '' closedBall (0 : E3) 1) ∩ V ⊆ B '' closedBall (0 : E3) 1 := by
  obtain ⟨W, hW, hpW, fq, _⟩ :=
    Rounding.iIE.qtK B L m n hx hml hnl hmark
  obtain ⟨V, hV, hpV, hVW, hconn⟩ :=
    Rounding.iIE.qtL B (m x) hW hpW
  have kO : Disjoint (V ∩ (B '' closedBall (0 : E3) 1)ᶜ)
      (frontier (L '' closedBall (0 : E3) 1)ᶜ) := by
    apply disjoint_left.mpr
    intro y hy hyL
    rw [frontier_compl] at hyL
    change y ∈ frontier (L.toHomeomorph '' closedBall (0 : E3) 1) at hyL
    rw [← L.toHomeomorph.image_frontier, frontier_closedBall (0 : E3) one_ne_zero] at hyL
    have hyB : y ∈ B '' sphere (0 : E3) 1 :=
      (fq.symm ▸ (show y ∈ W ∩ (L '' sphere (0 : E3) 1) from
        ⟨hVW hy.1, hyL⟩)).2
    exact hy.2 (image_mono sphere_subset_closedBall hyB)
  obtain ⟨y, hyV, hyX⟩ := mem_closure_iff.mp hp V hV hpV
  have cok : IsClosed (L '' closedBall (0 : E3) 1) :=
    (isCompact_closedBall 0 1).image L.continuous |>.isClosed
  have abY : V ∩ (B '' closedBall (0 : E3) 1)ᶜ ⊆
      (L '' closedBall (0 : E3) 1)ᶜ :=
    Poincare.Topology.c3I
      cok.isOpen_compl hconn kO ⟨y, ⟨hyV, hXB hyX⟩, hXL hyX⟩
  refine ⟨V, hV, hpV, ?_⟩
  intro y hy
  by_contra hyB
  exact abY ⟨hy.2, hyB⟩ hy.1
theorem zNp
    (B L : Qf (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : Qr Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {s r : Real} (hr : 0 < r) (hsr : s < r)
    (hB : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (hL : g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1)
    {X : Set E3} (bt7 : g '' closedBall (0 : E2) s ⊆ closure X)
    (hXB : X ⊆ (B '' closedBall (0 : E3) 1)ᶜ)
    (hXL : X ⊆ (L '' closedBall (0 : E3) 1)ᶜ) :
    ∃ V : Set E3, IsOpen V ∧ g '' closedBall (0 : E2) s ⊆ V ∧
      (L '' closedBall (0 : E3) 1) ∩ V ⊆ B '' closedBall (0 : E3) 1 := by
  obtain ⟨p, hp, _⟩ := hB (mem_image_of_mem g (mem_closedBall_self hr.le))
  obtain ⟨m, _, hml, hm, _⟩ :=
    Reverse.frs B g hg hgi hgd hr hB ⟨p, hp⟩
  obtain ⟨n, _, hnl, hn, _⟩ :=
    Reverse.frs L g hg hgi hgd hr hL ⟨p, hp⟩
  let A : Set (Set E3) := {V | IsOpen V ∧
    (L '' closedBall (0 : E3) 1) ∩ V ⊆ B '' closedBall (0 : E3) 1}
  refine ⟨⋃₀ A, isOpen_sUnion (fun V hV => hV.1), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    let x : E2 := r⁻¹ • y
    have hx : x ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      change ‖r⁻¹ • y‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖y‖ ≤ r⁻¹ * s :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (inv_pos.mpr hr).le
        _ < r⁻¹ * r := mul_lt_mul_of_pos_left hsr (inv_pos.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    have qwM : B (m x : E3) = g y := by
      rw [hm x (ball_subset_closedBall hx)]
      simp only [x, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    obtain ⟨V, hV, hxV, kH⟩ := zNo B L m n hx
      (hml x (ball_subset_closedBall hx)) (hnl x (ball_subset_closedBall hx))
      (fun z hz => (hm z hz).trans (hn z hz).symm)
      (qwM.symm ▸ bt7 (mem_image_of_mem g hy)) hXB hXL
    exact mem_sUnion.mpr ⟨V, ⟨hV, kH⟩, qwM ▸ hxV⟩
  · intro y hy
    obtain ⟨V, hV, hyV⟩ := mem_sUnion.mp hy.2
    exact hV.2 ⟨hy.1, hyV⟩
end Poincare.Manifold.kG.Saddle.af4
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Wall.Side
theorem zMB
    {X : Type*} [Qb X] [T2Space X]
    {K : Set X} (hK : Qk K)
    (f : X → Real) (hf : Ql f) (hfo : IsOpenMap f) {c : Real}
    (cW : ∀ x ∈ frontier K, f x ≤ c) : ∀ x ∈ K, f x ≤ c := by
  intro x hx
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩ hf.continuousOn
  have ah0 : p ∈ frontier K := by
    rw [hK.isClosed.frontier_eq]
    refine ⟨hp, ?_⟩
    intro hpi
    obtain ⟨r, hr, aQe⟩ := Metric.isOpen_iff.mp
      (hfo (interior K) isOpen_interior) (f p) ⟨p, hpi, rfl⟩
    have hy : f p + r / 2 ∈ ball (f p) r := by
      rw [mem_ball, Real.dist_eq]
      simp only [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      linarith
    obtain ⟨q, hq, he⟩ := aQe hy
    have hle := hmax (interior_subset hq)
    change f q ≤ f p at hle
    rw [he] at hle
    linarith
  exact (hmax hx).trans (cW p ah0)
namespace zMC
end zMC
end Poincare.Manifold.kG.Saddle.Wall.Side
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
private abbrev E2 := Qc Real (Fin 2)
def eYX (t s : Real) : E2 :=
  WithLp.toLp 2 ![0, (2 * s - 1) * Real.sqrt t]
def gOM (t s : Real) : E2 :=
  b2L (eYX t s)
@[simp] theorem afvc (t s : Real) :
    eYX t s 0 = 0 := rfl
@[simp] theorem afvd (t s : Real) :
    eYX t s 1 = (2 * s - 1) * Real.sqrt t := rfl
@[simp] theorem afve (t : Real) :
    eYX t 0 = a9v t 1 0 := by
  ext i
  fin_cases i <;> simp [eYX, a9v]
@[simp] theorem afvf (t : Real) :
    eYX t 1 = a9v t 0 0 := by
  ext i
  fin_cases i <;> norm_num [eYX, a9v]
@[simp] theorem afvg (t : Real) :
    gOM t 0 = aUW t 1 0 := by
  simp [gOM, aUW]
@[simp] theorem afvh (t : Real) :
    gOM t 1 = aUW t 0 0 := by
  simp [gOM, aUW]
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qc Real (Fin 2)
private theorem iH9 : 1 < Module.rank Real E2 := by
  rw [← Module.finrank_eq_rank]
  norm_num
theorem zKt
    (F : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hF : F '' sphere (0 : E2) 1 = dr4) :
    frl ⊆ F '' closedBall (0 : E2) 1 := by
  let K := F '' closedBall (0 : E2) 1
  have hK : Qk K := (isCompact_closedBall 0 1).image F.contMDiff.continuous
  have hc : IsConnected Kᶜ :=
    F.toHomeomorph.toOpenPartialHomeomorph.moQ iH9
      (fun x _ => mem_univ x)
  have hu : ¬ Bornology.IsBounded Kᶜ := by
    intro hb
    apply NormedSpace.unbounded_univ Real E2
    simpa only [union_compl_self] using hK.isBounded.union hb
  have hm : (Kᶜ ∩ frlᶜ).Nonempty := by
    by_contra hempty
    apply hu
    apply quQ.isBounded.subset
    intro q hq
    by_contra hq'
    exact hempty ⟨q, hq, hq'⟩
  have hsub : Kᶜ ⊆ frlᶜ := by
    apply Poincare.Topology.c3I
      quQ.isClosed.isOpen_compl hc.isPreconnected ?_ hm
    rw [frontier_compl]
    apply disjoint_left.mpr
    intro q hq hk
    exact hq (image_mono sphere_subset_closedBall
      (hF.symm ▸ zKa hk))
  intro q hq
  by_contra hq'
  exact hsub hq' hq
theorem zKu
    (F : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hF : F '' sphere (0 : E2) 1 = dr4) :
    closedBall (0 : E2) (79 / 100) ⊆ F '' ball (0 : E2) 1 := by
  intro q hq
  have hqK := zKt F hF (Or.inr hq)
  obtain ⟨p, hp, rfl⟩ := hqK
  refine ⟨p, ?_, rfl⟩
  have hpn := mem_closedBall_zero_iff.mp hp
  rw [mem_ball_zero_iff]
  by_contra hpn'
  have hpe : ‖p‖ = 1 := le_antisymm hpn (le_of_not_gt hpn')
  have fq : F p ∈ dr4 := hF ▸
    mem_image_of_mem F (mem_sphere_zero_iff_norm.mpr hpe)
  have hlo := zKv fq
  have hhi := mem_closedBall_zero_iff.mp hq
  linarith
theorem zyB :
    ∃ A B : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
      A '' sphere (0 : E2) 1 = dr4 ∧
      B '' sphere (0 : E2) 1 = ezE ∧
      closedBall (0 : E2) (79 / 100) ⊆ A '' ball (0 : E2) 1 ∧
      B '' closedBall (0 : E2) 1 ⊆ A '' ball (0 : E2) 1 := by
  obtain ⟨A, hA⟩ := fqG
    mtZ zKe
  obtain ⟨B, hB⟩ := fqG
    mt2 zKf
  rw [zKg] at hA
  rw [zKh] at hB
  have frq := zKu A hA
  refine ⟨A, B, hA, hB, frq, ?_⟩
  apply A.toHomeomorph.iIa B.toHomeomorph iH9
  intro q hq
  exact frq (ball_subset_closedBall (quR (hB ▸ hq)))
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
theorem qzG
    (B : Qf (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 -> E3) (hg : Qr Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {s r : Real} (hr : 0 < r) (hsr : s < r)
    (hsub : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1) :
    ∃ U : Set E3, IsOpen U ∧ g '' closedBall (0 : E2) s ⊆ U ∧
      U ∩ (B '' sphere (0 : E3) 1) ⊆ g '' closedBall (0 : E2) r := by
  obtain ⟨p, hp, _⟩ := hsub (mem_image_of_mem g (mem_closedBall_self hr.le))
  obtain ⟨m, _, hml, hm, cou⟩ :=
    frs B g hg hgi hgd hr hsub ⟨p, hp⟩
  let A : Set (Set E3) := {W | IsOpen W ∧
    W ∩ (B '' sphere (0 : E3) 1) ⊆ g '' closedBall (0 : E2) r}
  refine ⟨⋃₀ A, isOpen_sUnion (fun W hW => hW.1), ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    let z : E2 := r⁻¹ • y
    have hz : z ∈ ball (0 : E2) 1 := by
      rw [mem_ball_zero_iff]
      change ‖r⁻¹ • y‖ < 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        r⁻¹ * ‖y‖ ≤ r⁻¹ * s :=
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (inv_pos.mpr hr).le
        _ < r⁻¹ * r := mul_lt_mul_of_pos_left hsr (inv_pos.mpr hr)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    obtain ⟨W, hW, hzW, hWsub⟩ :=
      Rounding.iIE.mtm B m hz (hml z (ball_subset_closedBall hz))
    have zUK : B (m z : E3) = g y := by
      rw [hm z (ball_subset_closedBall hz)]
      simp only [z, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    refine mem_sUnion.mpr ⟨W, ⟨hW, ?_⟩, zUK ▸ hzW⟩
    exact hWsub.trans ((image_mono ball_subset_closedBall).trans_eq cou)
  · rintro y ⟨hy, hyS⟩
    obtain ⟨W, hW, hyW⟩ := mem_sUnion.mp hy
    exact hW.2 ⟨hyW, hyS⟩
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zv1
    (A : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (P : PartialDiffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) (p : S1)
    (hp : (p : E2) ∈ P.source)
    (fq : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 →
      P x ∈ A '' sphere (0 : E2) 1)
    (lU : ∀ᶠ t in 𝓝[<] (0 : Real),
      P ((1 + t) • (p : E2)) ∈ A '' ball (0 : E2) 1) :
    ∃ F : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
      F '' closedBall (0 : E2) 1 = A '' closedBall (0 : E2) 1 ∧
      F '' ball (0 : E2) 1 = A '' ball (0 : E2) 1 ∧
      F '' sphere (0 : E2) 1 = A '' sphere (0 : E2) 1 ∧
      (F : E2 → E2) =ᶠ[𝓝 (p : E2)] P := by
  let Q := P.trans A.symm.toPartialDiffeomorph
  have hpQ : (p : E2) ∈ Q.source := ⟨hp, mem_univ _⟩
  have f2M : ∀ᶠ x in 𝓝 (p : E2), x ∈ sphere (0 : E2) 1 →
      Q x ∈ sphere (0 : E2) 1 := by
    filter_upwards [fq] with x hx
    intro hs
    obtain ⟨y, hy, hxy⟩ := hx hs
    change A.symm (P x) ∈ sphere (0 : E2) 1
    rwa [← hxy, A.symm_apply_apply]
  have ccC : ∀ᶠ t in 𝓝[<] (0 : Real), ‖Q ((1 + t) • (p : E2))‖ < 1 := by
    filter_upwards [lU] with t ht
    obtain ⟨y, hy, hty⟩ := ht
    change ‖A.symm (P ((1 + t) • (p : E2)))‖ < 1
    rw [← hty, A.symm_apply_apply]
    simpa only [mem_ball, dist_zero_right] using hy
  obtain ⟨G, hGc, hGb, cAn⟩ :=
    zwc Q p hpQ f2M ccC
  have hGs : G '' sphere (0 : E2) 1 = sphere (0 : E2) 1 := by
    have h := G.toHomeomorph.image_frontier (closedBall (0 : E2) 1)
    change G '' frontier (closedBall (0 : E2) 1) = frontier (G '' closedBall (0 : E2) 1) at h
    rw [frontier_closedBall _ (by norm_num : (1 : Real) ≠ 0), hGc,
      frontier_closedBall _ (by norm_num : (1 : Real) ≠ 0)] at h
    exact h
  refine ⟨G.trans A, ?_, ?_, ?_, ?_⟩
  · change (A ∘ G) '' closedBall (0 : E2) 1 = _
    rw [image_comp, hGc]
  · change (A ∘ G) '' ball (0 : E2) 1 = _
    rw [image_comp, hGb]
  · change (A ∘ G) '' sphere (0 : E2) 1 = _
    rw [image_comp, hGs]
  · filter_upwards [cAn] with x hx
    change A (G x) = P x
    rw [hx]
    exact A.apply_symm_apply (P x)
end Poincare.Manifold.kG.cob
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane.deX.deY
private abbrev S1 := sphere (0 : E2) 1
theorem zyz
    {a b : Real} (hab : a ≤ b) (c : Fin 2 → Real → S1 → E2)
    (hc : ∀ i, Qo (𝓘(Real, Real).prod (𝓡 1)) (𝓡 2) ∞
      (fun z : Real × S1 => c i z.1 z.2))
    (hemb : ∀ i t, t ∈ Icc a b →
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (c i t))
    (hdisj : ∀ t ∈ Icc a b, Disjoint (range (c 0 t)) (range (c 1 t))) :
    ∃ K : Set E2, Qk K ∧
      ∃ Φ : Real → Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ a x = x) ∧
        Qr Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        Qr Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → Φ t x = x) ∧
        ∀ i t, t ∈ Icc a b → ∀ q : S1, Φ t (c i a q) = c i t q := by
  have hinj (t : Real) (ht : t ∈ Icc a b) :
      Injective (fun z : Fin 2 × S1 => c z.1 t z.2) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hij : i = j := by
      by_contra hn
      fin_cases i <;> fin_cases j
      · exact hn rfl
      · exact disjoint_left.mp (hdisj t ht) ⟨x, rfl⟩ ⟨y, h.symm⟩
      · exact disjoint_left.mp (hdisj t ht) ⟨y, h.symm⟩ ⟨x, rfl⟩
      · exact hn rfl
    subst j
    exact Prod.ext rfl ((hemb i t ht).isEmbedding.injective h)
  obtain ⟨Φ, hi, hs, ⟨K, hK, hfix⟩, aR1⟩ :=
    qr0 hab
      (fun i z => c i z.1 z.2) hc hemb hinj
  exact ⟨K, hK, Φ, hi, hs, qoZ Φ hs, hfix, aR1⟩
end Poincare.Manifold.kG.Plane.deX.deY
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane.deX.deY
abbrev auS := sphere (0 : E2) 1
def aOI (inner outer : auS → E2) : Prop :=
  ∃ F : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
    F '' sphere (0 : E2) 1 = range outer ∧ range inner ⊆ F '' ball 0 1
private theorem iH9 : 1 < Module.rank Real E2 := by
  rw [← Module.finrank_eq_rank]
  norm_num
theorem iHx
    (inner outer : auS → E2)
    (A B : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A '' sphere (0 : E2) 1 = range inner)
    (hB : B '' sphere (0 : E2) 1 = range outer) :
    aOI inner outer ↔ A '' closedBall 0 1 ⊆ B '' ball 0 1 := by
  constructor
  · rintro ⟨F, hF, hin⟩
    have heq := F.toHomeomorph.f2G
      B.toHomeomorph iH9 (hF.trans hB.symm)
    apply B.toHomeomorph.iIa
      A.toHomeomorph iH9
    change A '' sphere (0 : E2) 1 ⊆ B '' ball 0 1
    rw [hA]
    change range inner ⊆ B.toHomeomorph '' ball 0 1
    exact heq ▸ hin
  · intro hin
    exact ⟨B, hB, hA ▸ (image_mono sphere_subset_closedBall).trans hin⟩
end Poincare.Manifold.kG.Plane.deX.deY
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.akl.cDe
private abbrev E1 := Qc Real (Fin 1)
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private theorem qrZ
    (f : E1 → S1) {s r : Real} (hsr : s < r)
    (hfi : InjOn f (closedBall 0 r))
    (hfl : ∀ x ∈ closedBall (0 : E1) r,
      Qm (𝓡 1) (𝓡 1) ∞ f x) :
    ∃ U : Set E2, IsOpen U ∧
      (fun x => (f x : E2)) '' closedBall (0 : E1) s ⊆ U ∧
      U ∩ sphere (0 : E2) 1 ⊆ (fun x => (f x : E2)) '' closedBall (0 : E1) r := by
  obtain ⟨e, hes, _, heq, _, _⟩ :=
    Poincare.c0q
      (isCompact_closedBall 0 r) hfi hfl
  let V := e '' (e.source ∩ ball (0 : E1) r)
  have hVo : IsOpen V := e.isOpen_image_source_inter isOpen_ball
  obtain ⟨U, hU, hUV⟩ :=
    (Topology.IsInducing.isOpen_iff (f := (Subtype.val : S1 → E2))
      Topology.IsEmbedding.subtypeVal.isInducing).mp hVo
  refine ⟨U, hU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change f x ∈ Subtype.val ⁻¹' U
    rw [hUV]
    have hxr : x ∈ ball (0 : E1) r := closedBall_subset_ball hsr hx
    exact ⟨x, ⟨hes (ball_subset_closedBall hxr), hxr⟩,
      heq (hes (ball_subset_closedBall hxr))⟩
  · rintro x ⟨hxU, hxS⟩
    have hxV : (⟨x, hxS⟩ : S1) ∈ V := by rw [← hUV]; exact hxU
    obtain ⟨y, ⟨hye, hyr⟩, hey⟩ := hxV
    exact ⟨y, ball_subset_closedBall hyr,
      congrArg Subtype.val ((heq hye).symm.trans hey)⟩
theorem zDZ
    (A B : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    {r : Real} (hr : 1 < r)
    (f g : E1 → S1)
    (hfi : InjOn f (closedBall 0 r))
    (hfl : ∀ x ∈ closedBall (0 : E1) r,
      Qm (𝓡 1) (𝓡 1) ∞ f x)
    (hgi : InjOn g (closedBall 0 r))
    (hgl : ∀ x ∈ closedBall (0 : E1) r,
      Qm (𝓡 1) (𝓡 1) ∞ g x)
    (hmark : ∀ x ∈ closedBall (0 : E1) r, A (f x) = B (g x))
    (V : Set E2) (hV : IsOpen V)
    (dGZ : (fun x => A (f x)) '' closedBall (0 : E1) r ⊆ V)
    (kH : V ∩ (A '' closedBall 0 1) = V ∩ (B '' closedBall 0 1)) :
    ∃ E : Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
      E '' (A '' closedBall 0 1) = B '' closedBall 0 1 ∧
      ∃ W : Set E2, IsOpen W ∧
        (fun x => A (f x)) '' closedBall (0 : E1) 1 ⊆ W ∧
        ∀ x ∈ W, E x = x := by
  have hrpos : 0 < r := zero_lt_one.trans hr
  obtain ⟨Q, bt4, dWo⟩ := zEa A B hrpos f g hfi hfl hgi hgl
  have a16 (x : E1) (hx : x ∈ closedBall 0 r) : Q (A (f x)) = A (f x) :=
    (dWo x hx).trans (hmark x hx).symm
  let D := A.trans (Q.trans A.symm)
  have mr3 (x : E2) : D x = A.symm (Q (A x)) := rfl
  have aUU (x : E1) (hx : x ∈ closedBall 0 r) : D (f x) = (f x : E2) := by
    rw [mr3, a16 x hx, A.symm_apply_apply]
  obtain ⟨ρ, hρ, hρr⟩ := exists_between hr
  let P : Set E2 := (fun x => (f x : E2)) '' closedBall (0 : E1) ρ
  let K : Set E2 := (fun x => (f x : E2)) '' closedBall (0 : E1) 1
  have hfr : Qq (fun x => (f x : E2)) (closedBall (0 : E1) r) :=
    continuous_subtype_val.comp_continuousOn
      (fun x hx => (hfl x hx).contMDiffAt.continuousAt.continuousWithinAt)
  have hP : Qk P := (isCompact_closedBall _ _).image_of_continuousOn
    (hfr.mono (closedBall_subset_closedBall hρr.le))
  have hK : Qk K := (isCompact_closedBall _ _).image_of_continuousOn
    (hfr.mono (closedBall_subset_closedBall hr.le))
  have hKP : K ⊆ P := image_mono (closedBall_subset_closedBall hρ.le)
  obtain ⟨T, hT, hPT, hTr⟩ := qrZ f hρr hfi hfl
  obtain ⟨U, hU, hKU, hUP⟩ := qrZ f hρ
    (hfi.mono (closedBall_subset_closedBall hρr.le))
    (fun x hx => hfl x (closedBall_subset_closedBall hρr.le hx))
  have hPV : P ⊆ T ∩ sphere (0 : E2) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hPT (mem_image_of_mem _ hx), (f x).property⟩
  have hfix : ∀ x ∈ T ∩ sphere (0 : E2) 1, D x = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hTr hx
    exact aUU y hy
  have hinj (x : E2) (_ : x ∈ P) : Injective (fderiv Real D x) := by
    have h := (D.mfderivToContinuousLinearEquiv (by simp) x).injective
    change Injective (mfderiv (𝓡 2) (𝓡 2) D x) at h
    simpa only [mfderiv_eq_fderiv, TangentSpace] using h
  have lU : ∀ x ∈ P, ∀ᶠ s in 𝓝[<] (0 : Real), ‖D ((1 + s) • x)‖ ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hyr : y ∈ closedBall (0 : E1) r := closedBall_subset_closedBall hρr.le hy
    have hc : Ql (fun s : Real => Q (A ((1 + s) • (f y : E2)))) :=
      Q.continuous.comp (A.continuous.comp
        ((continuous_const.add continuous_id).smul continuous_const))
    have hev : ∀ᶠ s in 𝓝 (0 : Real), Q (A ((1 + s) • (f y : E2))) ∈ V := by
      apply hc.continuousAt.eventually
      change V ∈ 𝓝 (Q (A ((1 + (0 : Real)) • (f y : E2))))
      rw [add_zero, one_smul, a16 y hyr]
      exact hV.mem_nhds (dGZ (mem_image_of_mem _ hyr))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show (-1 : Real) < 0 by norm_num)] with s hsV hs
    have hrad : (1 + s) • (f y : E2) ∈ closedBall (0 : E2) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere (f y), mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith [hs.1] : 0 < 1 + s)]
      linarith [hs.2]
    have htarget : Q (A ((1 + s) • (f y : E2))) ∈ B '' closedBall 0 1 :=
      bt4 ▸ mem_image_of_mem Q (mem_image_of_mem A hrad)
    have hsource : Q (A ((1 + s) • (f y : E2))) ∈ A '' closedBall 0 1 :=
      (kH.symm ▸ (show Q (A ((1 + s) • (f y : E2))) ∈
        V ∩ (B '' closedBall 0 1) from ⟨hsV, htarget⟩)).2
    obtain ⟨z, hz, hez⟩ := hsource
    rw [mr3, ← hez, A.symm_apply_apply]
    exact mem_closedBall_zero_iff.mp hz
  obtain ⟨S, _, _, W, hW, hKW, F, _, hFD, fZd⟩ :=
    zEc D.contDiff hP hK hKP
      hT hPV hfix hinj lU hU hKU hUP
  have frd : F.toHomeomorph '' sphere (0 : E2) 1 =
      (Homeomorph.refl E2) '' sphere (0 : E2) 1 := by
    change F '' sphere (0 : E2) 1 = id '' sphere (0 : E2) 1
    exact image_congr fZd
  have hdim : 1 < Module.rank Real E2 := by rw [← Module.finrank_eq_rank]; norm_num
  have bpQ : F '' closedBall (0 : E2) 1 = closedBall 0 1 := by
    simpa using F.toHomeomorph.eX9
      (Homeomorph.refl E2) hdim frd
  have mr4 : F.symm '' closedBall 0 1 = closedBall 0 1 := by
    calc
      F.symm '' closedBall 0 1 = F.symm '' (F '' closedBall 0 1) :=
        congrArg (image F.symm) bpQ.symm
      _ = closedBall 0 1 := F.toEquiv.symm_image_image _
  let E := A.symm.trans (F.symm.trans (A.trans Q))
  have hAsymm : A.symm '' (A '' closedBall 0 1) = closedBall 0 1 :=
    A.toEquiv.symm_image_image _
  refine ⟨E, ?_, A '' (F '' W), A.toHomeomorph.isOpenMap _
    (F.toHomeomorph.isOpenMap _ hW), ?_, ?_⟩
  · change (Q ∘ A ∘ F.symm ∘ A.symm) '' (A '' closedBall 0 1) = _
    rw [image_comp, image_comp, image_comp, hAsymm, mr4, bt4]
  · rintro _ ⟨x, hx, rfl⟩
    refine mem_image_of_mem A ⟨f x, hKW (mem_image_of_mem _ hx), ?_⟩
    exact (hFD (hKW (mem_image_of_mem _ hx))).trans
      (aUU x (closedBall_subset_closedBall hr.le hx))
  · rintro _ ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    change Q (A (F.symm (A.symm (A (F y))))) = A (F y)
    rw [A.symm_apply_apply, F.symm_apply_apply, hFD hy, mr3, A.apply_symm_apply]
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.akl.cDe
private theorem qrU
    {X : Type*} [Qb X] {C G : Set X}
    (hC : IsClosed C) (hG : IsPreconnected G)
    (kO : Disjoint G (frontier C))
    (kS : (closure G \ C).Nonempty) : G ⊆ Cᶜ := by
  have hsplit : G ⊆ interior C ∨ G ⊆ Cᶜ := by
    apply hG.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_left.mpr fun _ hx hy => hy (interior_subset hx))
    intro x hx
    by_cases hin : x ∈ interior C
    · exact Or.inl hin
    · right
      intro hxC
      exact disjoint_left.mp kO hx (by rw [hC.frontier_eq]; exact ⟨hxC, hin⟩)
  rcases hsplit with hin | hout
  · obtain ⟨x, hxG, hxC⟩ := kS
    exact (hxC ((closure_minimal (hin.trans interior_subset) hC) hxG)).elim
  · exact hout
theorem zD0
    {X : Type*} [Qb X] {C₀ C₁ G : Set X}
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (hdis : Disjoint C₀ C₁)
    (hG : IsPreconnected G)
    (kO : Disjoint G (frontier C₀ ∪ frontier C₁))
    (aWG : (closure G ∩ C₀).Nonempty)
    (a4L : (closure G ∩ C₁).Nonempty) : G ⊆ (C₀ ∪ C₁)ᶜ := by
  have de6 : G ⊆ C₀ᶜ := by
    apply qrU hC₀ hG
      (kO.mono_right subset_union_left)
    obtain ⟨x, hxG, hxC⟩ := a4L
    exact ⟨x, hxG, fun hx => disjoint_left.mp hdis hx hxC⟩
  have dsg : G ⊆ C₁ᶜ := by
    apply qrU hC₁ hG
      (kO.mono_right subset_union_right)
    obtain ⟨x, hxG, hxC⟩ := aWG
    exact ⟨x, hxG, fun hx => disjoint_left.mp hdis hxC hx⟩
  exact fun x hx hmem => hmem.elim (de6 hx) (dsg hx)
theorem mrL
    {X : Type*} [Qb X] {C₀ C₁ : Set X}
    (hC₀ : IsClosed C₀) (hC₁ : IsClosed C₁) (hdis : Disjoint C₀ C₁)
    {β : Real → X} (hβ : Qq β (Icc 0 1))
    (hβ₀ : β 0 ∈ C₀) (hβ₁ : β 1 ∈ C₁)
    (kO : Disjoint (β '' Ioo 0 1) (frontier C₀ ∪ frontier C₁)) :
    β '' Ioo 0 1 ⊆ (C₀ ∪ C₁)ᶜ := by
  have j6 {t : Real} (ht : t ∈ Icc 0 1) :
      β t ∈ closure (β '' Ioo 0 1) := by
    have hc : closure (Ioo (0 : Real) 1) = Icc 0 1 := closure_Ioo zero_ne_one
    have hβc : Qq β (closure (Ioo 0 1)) := hc ▸ hβ
    exact hβc.image_closure (mem_image_of_mem β (hc.symm ▸ ht))
  exact zD0 hC₀ hC₁ hdis
    (isPreconnected_Ioo.image β (hβ.mono Ioo_subset_Icc_self)) kO
    ⟨β 0, j6 (by simp), hβ₀⟩ ⟨β 1, j6 (by simp), hβ₁⟩
end Poincare.Manifold.kG.akl.cDe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Compression
private abbrev E1 := Qc Real (Fin 1)
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
theorem zy6
    (b : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (g : E1 → S1) (hgi : InjOn g (closedBall 0 1))
    (hgl : ∀ x ∈ closedBall (0 : E1) 1,
      Qm (𝓡 1) (𝓡 1) ∞ g x)
    (W O : Set E2) (hW : IsOpen W) (hO : IsOpen O)
    (hDW : (fun x => b (g x)) '' closedBall (0 : E1) 1 ⊆ W)
    (hBO : (b '' closedBall (0 : E2) 1) \
      ((fun x => b (g x)) '' closedBall (0 : E1) 1) ⊆ O) :
    ∃ K : Set E2, Qk K ∧ K ⊆ O ∧
      Disjoint K ((fun x => b (g x)) '' closedBall (0 : E1) 1) ∧
      ∃ dQ : Real → Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ 0 x = x) ∧
        Qr Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        Qr Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ t x, x ∉ K → dQ t x = x) ∧
        dQ 1 '' (b '' closedBall (0 : E2) 1) ⊆
          (b '' closedBall (0 : E2) 1) ∩ W := by
  obtain ⟨C, e, abC, _, _, hzero, u6⟩ :=
    zy7 b g hgi hgl
  exact zy8 C e
    ((isCompact_closedBall 0 1).image b.continuous) hW hO abC hzero
    (u6.trans (image_mono sphere_subset_closedBall)) hDW hBO
theorem zy9
    (B D : Qf (𝓡 2) (𝓡 2) E2 E2 ∞)
    (m : E1 → S1) (hmi : InjOn m (closedBall 0 1))
    (hml : ∀ x ∈ closedBall (0 : E1) 1,
      Qm (𝓡 1) (𝓡 1) ∞ m x)
    {W O : Set E2} (hW : IsOpen W) (hO : IsOpen O)
    (hmarked : (fun x => B (m x : E2)) '' closedBall (0 : E1) 1 ⊆ W)
    (hDW : ∀ y ∈ W, D y = y)
    (hBO : (B '' closedBall (0 : E2) 1) \
      ((fun x => B (m x : E2)) '' closedBall (0 : E1) 1) ⊆ O)
    (mqh : (D '' (B '' closedBall (0 : E2) 1)) \
      ((fun x => B (m x : E2)) '' closedBall (0 : E1) 1) ⊆ O) :
    ∃ K : Set E2, Qk K ∧ K ⊆ O ∧
      Disjoint K ((fun x => B (m x : E2)) '' closedBall (0 : E1) 1) ∧
      ∃ dQ : Real → Qf (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ y, dQ 0 y = y) ∧
        Qr Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        Qr Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ t y, y ∉ K → dQ t y = y) ∧
        ∀ y ∈ B '' closedBall (0 : E2) 1, dQ 1 y = D y := by
  obtain ⟨J, hJ, hJO, cUm, G, hG0, hGs, hGi, atp, c9O⟩ :=
    zy6 B m hmi hml W (O ∩ D ⁻¹' O) hW
      (hO.inter (hO.preimage D.continuous)) hmarked
      (fun y hy => ⟨hBO hy, mqh ⟨mem_image_of_mem D hy.1, by
        intro hDy
        have hfix := hDW (D y) (hmarked hDy)
        have heq : D y = y := D.injective hfix
        exact hy.2 (heq ▸ hDy)⟩⟩)
  let K := J ∪ D '' J
  have hK : Qk K := hJ.union (hJ.image D.continuous)
  have hKO : K ⊆ O := by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact (hJO hy).1
    · exact (hJO hz).2
  have mqi : Disjoint K ((fun x => B (m x : E2)) '' closedBall (0 : E1) 1) := by
    apply disjoint_left.mpr
    rintro y (hy | ⟨z, hz, he⟩) afn
    · exact disjoint_left.mp cUm hy afn
    · have hzy : z = y := D.injective (he.trans (hDW y (hmarked afn)).symm)
      exact disjoint_left.mp cUm (hzy ▸ hz) afn
  let dQ (t : Real) := (((G t).trans D.symm).trans (G t).symm).trans D
  have aaV (t : Real) (y : E2) : dQ t y = D ((G t).symm (D.symm (G t y))) := rfl
  have mqj (t : Real) (y : E2) (hy : y ∉ J) : (G t).symm y = y := by
    apply (G t).injective
    change G t ((G t).symm y) = G t y
    rw [(G t).apply_symm_apply, atp t y hy]
  have zza (y : E2) : (G 0).symm y = y := by
    apply (G 0).injective
    change G 0 ((G 0).symm y) = G 0 y
    rw [(G 0).apply_symm_apply, hG0]
  have bi2 (y : E2) : dQ 0 y = y := by
    rw [aaV, hG0, zza, D.apply_symm_apply]
  have cDb : Qr Real ∞ (fun z : Real × E2 => dQ z.1 z.2) :=
    D.contDiff.comp (hGi.comp (contDiff_fst.prodMk (D.symm.contDiff.comp hGs)))
  have f20 : Qr Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) :=
    hGi.comp (contDiff_fst.prodMk (D.contDiff.comp
      (hGs.comp (contDiff_fst.prodMk (D.symm.contDiff.comp contDiff_snd)))))
  refine ⟨K, hK, hKO, mqi, dQ, bi2, cDb, f20, ?_, ?_⟩
  · intro t y hy
    have hyJ : y ∉ J := fun h => hy (Or.inl h)
    have mqk : D.symm y ∉ J := fun h =>
      hy (Or.inr ⟨D.symm y, h, D.apply_symm_apply y⟩)
    rw [aaV, atp t y hyJ, mqj t _ mqk, D.apply_symm_apply]
  · intro y hy
    have hGy : G 1 y ∈ W := (c9O (mem_image_of_mem (G 1) hy)).2
    have dmr : D.symm (G 1 y) = G 1 y := by
      apply D.injective
      change D (D.symm (G 1 y)) = D (G 1 y)
      rw [D.apply_symm_apply, hDW _ hGy]
    rw [aaV, dmr, (G 1).symm_apply_apply]
end Poincare.Manifold.kG.akl.Compression
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open Saddle.Nested ahp
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem zCX
    {f : S2 → E3} (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    {v : E3} (hv : ‖v‖ = 1) (p : S2)
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p = 0)
    (e : Qa E2 S2) (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qg (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qg (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source, inner Real v (f (e x)) =
      inner Real v (f p) - (x 0)^2 + (x 1)^2)
    {s : Real} (hs : 0 < s) :
    ∃ d : Qa E2 S2,
      0 ∈ d.source ∧ 1 < height (d 0) ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) height (d 0) = 0 ∧
      Qg (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qg (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      (∀ x ∈ d.source, height (d x) = height (d 0) - (x 0)^2 + (x 1)^2) ∧
      ∃ r > 0, closedBall (0 : E2) r ⊆ d.source ∧
        closedBall (0 : E2) r ⊆ (bYh d).source ∧
        (∀ x ∈ closedBall (0 : E2) r, Real.sqrt s • x ∈ e.source) ∧
        ∃ T F : Fin 2 → Qf (𝓡 3) (𝓡 3) E3 E3 ∞,
          (∀ i y, F i y = T i (shear (3 / 10) y)) ∧
          (∀ i y, inner Real v (T i y) =
            inner Real v (f p) + s * (y 2 - height (d 0))) ∧
          (∀ i, F i '' closedBall (0 : E3) 1 =
            T i '' {y | polynomial (3 / 10) y ≤ 1}) ∧
          (∀ i, F i '' ball (0 : E3) 1 =
            T i '' {y | polynomial (3 / 10) y < 1}) ∧
          (∀ i (q : S2), inner Real v (F i q) =
            inner Real v (f p) + s * (height q - height (d 0))) ∧
          (∀ x ∈ closedBall (0 : E2) r, F 0 (d x) = f (e (Real.sqrt s • x))) ∧
          (∀ x ∈ closedBall (0 : E2) r,
            F 1 (bYh d x) = f (e (Real.sqrt s • x))) ∧
          ∀ t u i, bYh d (aUW t i u) =
            d (aUW t (Equiv.swap (0 : Fin 2) 1 i) u) := by
  obtain ⟨p₀, hc₀, hp₀, d, hd0, hdp, hd, hdi, fq6⟩ :=
    zCY
  have ewO : ∀ x ∈ d.source,
      height (d x) = height (d 0) - (x 0)^2 + (x 1)^2 := by
    simpa only [hdp] using fq6
  obtain ⟨r₀, hr₀, zCZ, qry, T₀, F₀, hF₀, hT₀,
      cKW, aEU, dGR, mrz⟩ :=
    qrz hf hv p hp e he0 hep he hei zF
      d hd0 hd hdi ewO hs
  have zC0 : 0 ∈ (bYh d).source := by
    apply (j6z d 0).mpr
    simpa only [map_zero] using hd0
  obtain ⟨r₁, hr₁, zC1, _, T₁, F₁, hF₁, hT₁,
      ezS, bkR, dBZ, mrA⟩ :=
    qrz hf hv p hp e he0 hep he hei zF
      (bYh d) zC0 (qrA d hd)
      (qrB d hdi)
      (zC2 d height ewO) hs
  have hsub₀ : closedBall (0 : E2) (min r₀ r₁) ⊆ closedBall (0 : E2) r₀ :=
    closedBall_subset_closedBall (min_le_left _ _)
  have hsub₁ : closedBall (0 : E2) (min r₀ r₁) ⊆ closedBall (0 : E2) r₁ :=
    closedBall_subset_closedBall (min_le_right _ _)
  refine ⟨d, hd0, by simpa only [hdp] using hc₀, by rw [hdp]; exact hp₀,
    hd, hdi, ewO, min r₀ r₁, lt_min hr₀ hr₁, hsub₀.trans zCZ,
    hsub₁.trans zC1, (fun x hx => qry x (hsub₀ hx)),
    ![T₀, T₁], ![F₀, F₁], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y
    fin_cases i
    · exact hF₀ y
    · exact hF₁ y
  · intro i y
    fin_cases i
    · exact hT₀ y
    · change inner Real v (T₁ y) = _
      simpa only [iHB] using hT₁ y
  · intro i
    fin_cases i
    · exact cKW
    · exact ezS
  · intro i
    fin_cases i
    · exact aEU
    · exact bkR
  · intro i q
    fin_cases i
    · exact dGR q
    · change inner Real v (F₁ q) = _
      simpa only [iHB] using dBZ q
  · intro x hx
    exact mrz x (hsub₀ hx)
  · intro x hx
    exact mrA x (hsub₁ hx)
  · intro t u i
    rw [iHC, mqL]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem j3.abyh
    {X E ι κ : Type*} [Qb X] [T2Space X]
    [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qp E] [Finite κ]
    {e : ι → Qa X V3} {L : Set X} (he : j3 e L)
    {q : ℝ → X} (hq : e5 e q I) (hqi : InjOn q I)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    {W : Set X} (hW : IsOpen W) (hqW : MapsTo q I W)
    (U : Fin 2 → Set X) (hU : ∀ i, IsOpen (U i))
    (hU0 : q 0 ∈ U 0) (hU1 : q 1 ∈ U 1)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → X} (hf : e5 e f K.space) (hfi : InjOn f K.space)
    (A : κ → SimplicialComplex ℝ E) (hA : ∀ i, (A i).faces.Finite)
    (hAK : ∀ i, (A i).space ⊆ K.space) (a : κ)
    (hAa : MapsTo f (A a).space (q '' I)) :
    ∃ (R : SimplicialComplex ℝ E) (B : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, B i ≤ R ∧ (B i).space = (A i).space ∧
        ∀ t ∈ R.faces, (∀ v ∈ t, v ∈ (B i).vertices) → t ∈ (B i).faces) ∧
      (∀ s ∈ (B a).faces, s.card ≤ 2) ∧
      ∀ p ∈ (B a).vertices, ∃ G : Qa X V3,
        MapsTo f (R.jZ p).space G.source ∧
        (R.jZ p).n9 (G ∘ f) ∧
        (∀ i, (e i).symm.trans G ∈ jz V3) ∧ G.source ⊆ W ∧
        ((G.source ⊆ Lᶜ ∧ ∃ v : V3, v ≠ 0 ∧
          ∀ y ∈ G.source, y ∈ q '' I ↔ ∃ r : ℝ, G y = r • v) ∨
        ∃ (i : Fin 2) (A : V3 →L[ℝ] ℝ) (v : V3),
          G.source ⊆ U i ∧ A v = 1 ∧
          (∀ y ∈ G.source, y ∈ L ↔ 0 ≤ A (G y)) ∧
          (∀ y ∈ G.source, y ∈ frontier L ↔ A (G y) = 0) ∧
          ∀ y ∈ G.source,
            y ∈ q '' I ↔ ∃ r : ℝ, r ≤ 0 ∧ G y = r • v) := by
  classical
  obtain ⟨R, B, hR, hRK, hB, ac6⟩ :=
    he.abyi hq hqi hzero hone kZ hW hqW U hU hU0 hU1
      K hK hf A hA hAK a hAa
  have dtK : InjOn f R.space := hfi.mono hRK.aaN.subset
  have hBa : MapsTo f (B a).space (q '' I) := hAa.mono_left (hB a).2.1.subset
  refine ⟨R, B, hR, hRK, hB, ?_, ac6⟩
  intro s hs
  obtain ⟨p, hps⟩ := (B a).nonempty_of_mem_faces hs
  have hp : p ∈ (B a).vertices :=
    (B a).down_closed hs (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty p)
  have hsR : s ∈ R.faces := (hB a).1 hs
  have bb5 : s ∈ (R.jZ p).faces :=
    ⟨hsR, by simpa only [Finset.insert_eq_of_mem hps] using hsR⟩
  have kmB : R.jZ p ≤ R := fun _ ht => ht.1
  obtain ⟨G, hsource, n8, _, _, hpair⟩ := ac6 p hp
  have hcomp : InjOn (G ∘ f) (R.jZ p).space := by
    intro x hx y hy hxy
    exact dtK (zV kmB hx) (zV kmB hy)
      (G.injOn (hsource hx) (hsource hy) hxy)
  have ciO (x : E) (hx : x ∈ s) : x ∈ (R.jZ p).space :=
    (R.jZ p).convexHull_subset_space bb5 (subset_convexHull ℝ _ hx)
  have cVE (x : E) (hx : x ∈ s) : f x ∈ q '' I :=
    hBa ((B a).convexHull_subset_space hs (subset_convexHull ℝ _ hx))
  rcases hpair with ⟨_, v, _, w8⟩ | ⟨i, A, v, _, _, _, _, acX⟩
  · apply n8.rfk hcomp bb5 v
    intro x hx
    exact (w8 (f x) (hsource (ciO x hx))).mp (cVE x hx)
  · apply n8.rfk hcomp bb5 v
    intro x hx
    obtain ⟨r, _, hr⟩ := (acX (f x) (hsource (ciO x hx))).mp (cVE x hx)
    exact ⟨r, hr⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E]
local notation "I" => Icc (-1 : ℝ) 1
structure fwP (T : azB E) where
  map : Finset E → ℝ → E
  afd : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    fF (map s) I
  injective : ∀ s ∈ (T.marked 2).faces, s.card = 3 → InjOn (map s) I
  image_eq : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s '' I = T.ad3 s
  central : ∀ s ∈ (T.marked 2).faces, s.card = 3 → map s 0 = s.centroid ℝ id
  rim : ∀ s ∈ (T.marked 2).faces, s.card = 3 → ∀ r ∈ I,
    map s r ∈ T.ak6 s ↔ r ∈ ({-1, 1} : Set ℝ)
  positive : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
      0 ≤ T.height p (map s r) ↔ 0 ≤ r
  negative : ∀ s ∈ (T.marked 2).faces, s.card = 3 →
    ∀ p : (T.marked 2).vertices, (p : E) ∈ s → ∀ r ∈ I,
      T.height p (map s r) ≤ 0 ↔ r ≤ 0
theorem azB.iWt
    (T : azB E) : Nonempty (fwP T) := by
  classical
  let S := {s : Finset E // s ∈ (T.marked 2).faces ∧ s.card = 3}
  choose F hF hi him h0 lW hpos hneg using
    fun s : S => T.iWu s.property.1 s.property.2
  let f : Finset E → ℝ → E := fun s =>
    if h : s ∈ (T.marked 2).faces ∧ s.card = 3 then F ⟨s, h⟩ else fun _ => 0
  have hval (s : S) : f s = F s := by
    simp only [f, dif_pos s.property]
    rfl
  refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hF ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hi ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact him ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact h0 ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact lW ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hpos ⟨s, hs, hc⟩
  · intro s hs hc
    rw [hval ⟨s, hs, hc⟩]
    exact hneg ⟨s, hs, hc⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E] (T : azB E)
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem e3Y (p : (T.marked 2).vertices) {s : Finset E}
    (hps : (p : E) ∈ s) (hs : s ∈ (T.marked 2).faces) (hscard : s.card = 2) :
    c8 P2 (T.ad3 s) (T.ak6 s) := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  let N := T.ambient.m6 s
  let Q := (N.link (s.centroid ℝ id)).space
  have hpair : c8 P2 N.space Q := T.m1y hs hscard
  have hQN : Q ⊆ N.space := hpair.1
  have hNS : N.space ⊆ (T.ambient.jZ p).space := T.kmp p hps
  by_cases hsB : s ∈ (T.marked 1).faces
  · let L := (T.marked 1).m6 s
    have oq := T.kml p ((T.marked 1).subset_space hsB hps)
    let ell : C3 →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ P2 ℝ)
    have hell : ell.toContinuousAffineMap.toAffineMap.linear ≠ 0 := by
      intro he
      have h := congrArg (fun m : C3 →ₗ[ℝ] ℝ ↦ m ((1, 0), 0)) he
      change (1 : ℝ) = 0 at h
      exact one_ne_zero h
    obtain ⟨t, ht, v, hv, hst, hsv, htc, hvc, htv, hW, iXo⟩ :=
      T.reO hs hsB hscard
    have hne : t.centroid ℝ id ≠ v.centroid ℝ id := by
      intro he
      have heq : (⟨t, ht⟩ : (T.marked 1).faces) = ⟨v, hv⟩ :=
        (T.marked 1).aGt he
      exact htv (congrArg Subtype.val heq)
    have hNB : N.space ∩ (T.marked 1).space = L.space :=
      T.ambient.aQO (T.marked 1) (T.arG 1) s
    have hzero : N.space ∩ {x | ell (T.chart p x) = 0} = L.space := by
      calc
        N.space ∩ {x | ell (T.chart p x) = 0} = N.space ∩ (T.marked 1).space := by
          ext x
          exact and_congr_right (fun hx ↦ (oq.2 x (hNS hx)).symm)
        _ = L.space := hNB
    have ace : (L.link (s.centroid ℝ id)).space = L.space ∩ Q :=
      cEv N L
        (T.ambient.bG0 (T.marked 1) (T.arG 1) s)
        (s.centroid ℝ id) ((T.marked 1).bpt hsB)
    have ajO : Q ∩ {x | ell (T.chart p x) = 0} =
        {t.centroid ℝ id, v.centroid ℝ id} := by
      calc
        Q ∩ {x | ell (T.chart p x) = 0} = L.space ∩ Q := by
          ext x
          exact ⟨fun hx ↦ ⟨hzero.subset ⟨hQN hx.1, hx.2⟩, hx.1⟩,
            fun hx ↦ ⟨hx.2, (hzero.symm.subset hx.1).2⟩⟩
        _ = {t.centroid ℝ id, v.centroid ℝ id} := ace.symm.trans iXo
    have htz : ∀ x ∈ t, ell (T.chart p x) = 0 := by
      intro x hx
      have bcP : t ∈ (T.ambient.jZ p).faces :=
        ⟨T.arG 1 ht, by
          simpa only [Finset.insert_eq_of_mem (hst hps)] using T.arG 1 ht⟩
      exact (oq.2 x ((T.ambient.jZ p).subset_space bcP hx)).mp
        ((T.marked 1).subset_space ht hx)
    obtain ⟨u, _, w, _, _, _, _, _, huQ, hwQ, hun, hwp⟩ :=
      T.gbu p hps hs hscard (T.arG 1 ht) htc hst
        ell.toContinuousAffineMap.toAffineMap hell htz
    have hcont : Qq (fun x ↦ ell (T.chart p x)) N.space :=
      ell.continuous.comp_continuousOn
        (((T.bBx p).continuousOn (bnr T.finite p)).mono hNS)
    have ahw := hpair.eiy (fun x ↦ ell (T.chart p x))
      hcont hW hne hzero ajO ⟨u.centroid ℝ id, huQ, hun⟩ ⟨w.centroid ℝ id, hwQ, hwp⟩
    have o7 : N.space ∩ {x | 0 ≤ ell (T.chart p x)} = T.ad3 s := by
      ext x
      exact and_congr_right (fun hx ↦ (oq.1 x (hNS hx)).symm)
    have lW : L.space ∪ (Q ∩ {x | 0 ≤ ell (T.chart p x)}) = T.ak6 s := by
      change L.space ∪ (Q ∩ {x | 0 ≤ ell (T.chart p x)}) =
        (Q ∩ (T.marked 0).space) ∪ (N.space ∩ (T.marked 1).space)
      rw [hNB]
      have hR (x : E) (hx : x ∈ Q) :
          0 ≤ ell (T.chart p x) ↔ x ∈ (T.marked 0).space :=
        (oq.1 x (hNS (hQN hx))).symm
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · exact Or.inl ⟨hx.1, (hR x hx.1).mp hx.2⟩
      · rintro (hx | hx)
        · exact Or.inr ⟨hx.1, (hR x hx.1).mpr hx.2⟩
        · exact Or.inl hx
    rw [o7, lW] at ahw
    exact ahw.2
  · rw [T.rey hs hsB,
      T.rez hs hsB]
    exact hpair
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E] (T : azB E)
local notation "I" => Icc (-1 : ℝ) 1
theorem iW3 {s : Finset E}
    (hs : s ∈ (T.marked 2).faces) (hsF : s ∉ (T.marked 1).faces) :
    T.aCI s ∩ (T.marked 1).space = ∅ := by
  classical
  let : Fintype (T.marked 2).faces := (T.aDd 2).fintype
  let : Fintype (T.marked 3).faces := (T.aDd 3).fintype
  have hnot : s ∉ (T.marked 3).faces := fun h => hsF (T.eD2 h)
  change (T.ad3 s ∩ (T.marked 2).space) ∩ (T.marked 1).space = ∅
  rw [T.fwQ, T.kmh]
  exact (T.marked 3).bh1
    ((T.marked 2).nonempty_of_mem_faces hs) hnot
open Classical in
theorem m1t (p : (T.marked 2).vertices)
    {x : E} (hxN : x ∈ (T.aiQ p).space)
    (hxF : x ∈ (T.marked 1).space) : (p : E) ∈ (T.marked 1).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let : Fintype (T.marked 1).faces := (T.aDd 1).fintype
  by_contra hn
  have hnot : {(p : E)} ∉ (T.marked 1).faces :=
    fun h => hn ((T.marked 1).vertices_subset_space h)
  have he : (T.aiQ p).space ∩ (T.marked 1).space = ∅ := by
    rw [show (T.aiQ p).space =
      (T.ambient.m6 {(p : E)}).space from rfl,
      T.ambient.aQO
        (T.marked 1) (T.arG 1)]
    exact (T.marked 1).bh1
      (Finset.singleton_nonempty _) hnot
  exact he.subset ⟨hxN, hxF⟩
end Geometry.SimplicialComplex.azB
end
section
open Set
namespace Geometry.SimplicialComplex.azB
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E] (T : azB E)
local notation "I" => Icc (-1 : ℝ) 1
open Classical in
theorem e3W (p : (T.marked 2).vertices)
    {s : Finset E} (hs : s ∈ (T.marked 2).faces)
    (hcard : s.card = 2) (hps : (p : E) ∈ s) :
    let : Fintype T.ambient.faces := T.finite.fintype
    (T.ambient.m6 s).space ⊆ ((T.aiQ p).link p).space := by
  classical
  let : Fintype T.ambient.faces := T.finite.fintype
  let N := T.aiQ p
  have hpK : {(p : E)} ∈ T.ambient.faces :=
    T.ambient.down_closed (T.arG 2 hs)
      (Finset.singleton_subset_iff.mpr hps) (Finset.singleton_nonempty _)
  have ab8 : N.jZ p = N := (T.kmo p).2.2.1
  change (T.ambient.m6 s).space ⊆ (N.link p).space
  intro x hx
  obtain ⟨f, hf, hxf⟩ := SimplicialComplex.mem_space_iff.mp hx
  have hfN : f ∈ N.faces := T.ambient.a04
    (Finset.singleton_subset_iff.mpr hps) hf
  have aSL : (p : E) ∉ f := by
    intro hpf
    obtain ⟨u, hu, hsu, hup⟩ := hf.2 p hpf
    have he : (⟨u, hu⟩ : T.ambient.faces) = ⟨{(p : E)}, hpK⟩ :=
      T.ambient.aGt (by
        simpa only [Finset.centroid_singleton, id_eq] using hup)
    have bL1 : u = {(p : E)} := congrArg Subtype.val he
    have hle := Finset.card_le_card hsu
    rw [bL1, Finset.card_singleton, hcard] at hle
    omega
  have hfst : f ∈ (N.jZ p).faces := ab8.symm ▸ hfN
  exact (N.link p).convexHull_subset_space ⟨hfN, aSL, hfst.2⟩ hxf
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qe ℝ F]
  [FiniteDimensional ℝ F]
theorem f8.iTE
    {S : Set E} {C : Set F} {e : S ≃ₜ frontier C} (he : e.f8)
    (hC : Qk C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3) {d q : Set E}
    (hd : c8 (ℝ × ℝ) d q) (hdS : d ⊆ S)
    (hout : (S \ d).Nonempty) :
    c8 (ℝ × ℝ) (S \ (d \ q)) q := by
  have bjN := he
  obtain ⟨f, hf, heval⟩ := bjN
  obtain ⟨g, hg, ag6⟩ := he.symm
  have hgf : LeftInvOn g f S := by
    intro x hx
    rw [← heval ⟨x, hx⟩, ← ag6, e.symm_apply_apply]
  have hfg : LeftInvOn f g (frontier C) := by
    intro y hy
    rw [← ag6 ⟨y, hy⟩, ← heval, e.apply_symm_apply]
  have hfS : f '' S = frontier C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← heval ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).property
    · intro hy
      refine ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
      rw [← heval, e.apply_symm_apply]
  have wL (U : Set E) (hUS : U ⊆ S) : g '' (f '' U) = U := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hgf (hUS hy)]
    · intro hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (hUS hx)⟩
  have hgS : g '' frontier C = S := by rw [← hfS, wL S subset_rfl]
  have hd' := hd.aqT hf hdS hgf.injOn
  have hdf : f '' d ⊆ frontier C := (image_mono hdS).trans hfS.subset
  obtain ⟨p, hpS, hpd⟩ := hout
  have bOA : (frontier C \ f '' d).Nonempty := by
    refine ⟨f p, hfS.subset (mem_image_of_mem f hpS), ?_⟩
    rintro ⟨x, hx, hxp⟩
    exact hpd (hgf.injOn (hdS hx) hpS hxp ▸ hx)
  have c4V := hg
  obtain ⟨K, hK, hKC, _⟩ := c4V
  have hcomp := K.gRf
    hK hC hcv hne hKC hdim hd' hdf bOA
  have akj := hcomp.aqT hg sdiff_subset hfg.injOn
  have hremove : g '' (f '' d \ f '' q) = d \ q := by
    rw [(hfg.injOn.mono hdf).image_sdiff_subset (image_mono hd.1),
      wL d hdS, wL q (hd.1.trans hdS)]
  have o7 : g '' (frontier C \ (f '' d \ f '' q)) = S \ (d \ q) := by
    rw [hfg.injOn.image_sdiff_subset (sdiff_subset.trans hdf), hgS, hremove]
  rwa [o7, wL q (hd.1.trans hdS)] at akj
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem rgM (b : Module.Basis (Fin 3) ℝ E)
    (ell : E →ᴬ[ℝ] ℝ) (n : E) (hn : ell.contLinear n = 1)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p) (hz : ∀ i, ell (p i) = 0) :
    b.det ![p 1 - p 0, p 2 - p 0, n] ≠ 0 := by
  have hpair : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0] := by
    have h := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp hp
    have hc := h.comp (fun i : Fin 2 => (⟨i.succ, Fin.succ_ne_zero i⟩ : {j : Fin 3 // j ≠ 0}))
      (by intro i j he; exact Fin.succ_injective _ (congrArg Subtype.val he))
    convert! hc using 1
    funext i
    fin_cases i <;> rfl
  have ht (i : Fin 2) : ell.toAffineMap.linear (![p 1 - p 0, p 2 - p 0] i) = 0 := by
    fin_cases i
    all_goals
      change ell.contLinear (_ -ᵥ p 0) = 0
      rw [ell.contLinear_map_vsub]
      simp [hz]
  have hspan : Submodule.span ℝ (range ![p 1 - p 0, p 2 - p 0]) ≤
      LinearMap.ker ell.toAffineMap.linear := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ht i
  have abB1 : n ∉ Submodule.span ℝ (range ![p 1 - p 0, p 2 - p 0]) := by
    intro he
    have hz' : ell.contLinear n = 0 := hspan he
    rw [hn] at hz'
    norm_num at hz'
  have kL : LinearIndependent ℝ ![p 1 - p 0, p 2 - p 0, n] := by
    convert! (linearIndependent_finSnoc.mpr ⟨hpair, abB1⟩) using 1
    funext i
    fin_cases i <;> rfl
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis b).symm
  exact ((b.is_basis_iff_det).mp ⟨kL, kL.span_eq_top_of_card_eq_finrank hcard⟩).ne_zero
theorem abB2
    (hdim : Module.finrank ℝ E = 3) (ell : E →ᴬ[ℝ] ℝ) (n : E)
    (hn : ell.contLinear n = 1) (p : Fin 3 → E) (hp : AffineIndependent ℝ p)
    (hz : ∀ i, ell (p i) = 0) :
    (affineSpan ℝ (convexHull ℝ (range p)) : Set E) = {x | ell x = 0} := by
  let S := AffineSubspace.mk' (p 0) (LinearMap.ker ell.toAffineMap.linear)
  have hS : (S : Set E) = {x | ell x = 0} := by
    ext x
    change ell.toAffineMap.linear (x -ᵥ p 0) = 0 ↔ ell x = 0
    rw [ell.toAffineMap.linearMap_vsub]
    change ell x - ell (p 0) = 0 ↔ ell x = 0
    rw [hz 0, sub_zero]
  have hsurj : Function.Surjective ell.toAffineMap.linear := by
    intro r
    refine ⟨r • n, ?_⟩
    change ell.contLinear (r • n) = r
    simp [hn]
  have abB3 : Module.finrank ℝ (LinearMap.ker ell.toAffineMap.linear) = 2 := by
    have h := ell.toAffineMap.linear.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at h
    norm_num at h
    omega
  have hle : affineSpan ℝ (range p) ≤ S := by
    apply affineSpan_le.mpr
    rintro x ⟨i, rfl⟩
    change p i ∈ (S : Set E)
    rw [hS]
    exact hz i
  have heq := hp.affineSpan_eq_of_le_of_card_eq_finrank_add_one hle
    (by change 3 = Module.finrank ℝ S.direction + 1
        rw [show S.direction = LinearMap.ker ell.toAffineMap.linear from
          AffineSubspace.direction_mk' (p 0) _, abB3])
  rw [affineSpan_convexHull, heq, hS]
theorem abB4
    (b : Module.Basis (Fin 3) ℝ E)
    (h : Qa E E) (hh : h ∈ jz E)
    (ell m : E →ᴬ[ℝ] ℝ) (n n' : E) (B : E →ᴬ[ℝ] E)
    (hn : ell.contLinear n = 1) (hn' : m.contLinear n' = 1)
    (p : Fin 3 → E) (hp : AffineIndependent ℝ p) (hz : ∀ i, ell (p i) = 0)
    (hsource : convexHull ℝ (range p) ⊆ h.source)
    (kH : ∀ y ∈ h.source, 0 ≤ m (h y) ↔ 0 ≤ ell y)
    (hagree : EqOn h B (convexHull ℝ (range p))) (x : h.source)
    (hx : (x : E) ∈ intrinsicInterior ℝ (convexHull ℝ (range p))) :
    aIV h hh x * SignType.sign (b.det ![p 1 - p 0, p 2 - p 0, n]) =
      SignType.sign (b.det ![B (p 1) - B (p 0), B (p 2) - B (p 0), n']) := by
  have hdim : Module.finrank ℝ E = 3 := by simpa using Module.finrank_eq_card_basis b
  exact abB5 b h hh ell m n n' B hn hn'
    (convexHull ℝ (range p)) (convex_convexHull ℝ _)
    (range_nonempty p).convexHull hsource
    (abB2 hdim ell n hn p hp hz) kH hagree x hx p
    (fun i => subset_convexHull ℝ _ (mem_range_self i))
end Geometry
end
section
open Set Geometry Topology
namespace Geometry
theorem e1u
    {X E ι : Type*} [Qb X] [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] (e : ι → Qa X E)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (H J : Qa X E)
    (hH : ∀ i, (e i).symm.trans H ∈ jz E)
    (hJ : ∀ i, (e i).symm.trans J ∈ jz E) :
    H.symm.trans J ∈ jz E := by
  letI := ChartedSpace.cwj e hcover
  letI : HasGroupoid X (jz E) :=
    ChartedSpace.rgQ e hcover (jz E) lV
  have hmem (A : Qa X E)
      (hA : ∀ i, (e i).symm.trans A ∈ jz E) :
      A ∈ (jz E).maximalAtlas X := by
    apply mem_maximalAtlas_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨by simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm] using (jz E).symm (hA i), hA i⟩
  exact (jz E).compatible_of_mem_maximalAtlas (hmem H hH) (hmem J hJ)
end Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem abCd
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] [TopologicalSpace X]
    (e : ι → OpenPartialHomeomorph X V3)
    (hcover : ∀ x : X, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (A : SimplicialComplex ℝ E) (hA : A.faces.Finite)
    (c : A.lJ.pZ.ConnectedComponent)
    {R C F T : Set X} (HC : (A.abX c).space ≃ₜ T)
    (hTF : T ⊆ F) (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    let charts := {H : OpenPartialHomeomorph X V3 |
      ∀ i, (e i).symm.trans H ∈ jz V3}
    let q : charts → OpenPartialHomeomorph X V3 := Subtype.val
    let V : charts → Set (A.abX c).space :=
      fun H => {z | (HC z : X) ∈ (q H).source}
    ∃ hq : ∀ H J, (q H).symm.trans (q J) ∈ jz V3,
      ∃ label : ∀ H, LocallyConstant (V H) buv,
        ∀ H J z (hH : z ∈ V H) (hJ : z ∈ V J),
          (label J ⟨z, hJ⟩).val =
            a8o q hq H J ⟨HC z, hH, hJ⟩ *
              (label H ⟨z, hH⟩).val := by
  let charts := {H : OpenPartialHomeomorph X V3 |
    ∀ i, (e i).symm.trans H ∈ jz V3}
  let q : charts → OpenPartialHomeomorph X V3 := Subtype.val
  have hq : ∀ H J, (q H).symm.trans (q J) ∈ jz V3 :=
    fun H J => e1u e hcover lV H J H.property J.property
  have eZi : ∀ x : X, ∃ H, x ∈ (q H).source := by
    intro x
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨⟨e i, fun j => lV j i⟩, hi⟩
  obtain ⟨_, _, _, _, _, a0, L, _, _, _, _, label, _, apo⟩ :=
    abCe q eZi hq A hA c HC hTF hFU hloops
  exact ⟨hq, label, apo⟩
end PoincareMT.aY
end
section
open PreAbstractSimplicialComplex.afK AbstractSimplicialComplex
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E] [Qp E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "L" => K.lJ.toPreAbstractSimplicialComplex
noncomputable local instance : Qp K.vertices := Classical.decEq _
open Classical in
theorem mVK
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (abz : ∀ v : K.vertices,
      (K.aaQ {v.val}).lJ.pZ.Preconnected)
    (number : K.vertices ↪ ℕ)
    (sigma : Triangle L → ZMod 2)
    (hcancel : ∀ t u : Triangle L, t ≠ u → ∀ s : Edge L,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (k9 : ∀ e : Edge L, (azV L e).card = 2) :
    Even (Fintype.card K.vertices + Fintype.card (Edge L) +
      Fintype.card (Triangle L)) := by
  choose p hp himage aj4 using fun t : Triangle L =>
    km1 number t.val t.property.2
  let rho := cxd L p hp himage sigma * bKq L k9
  have hs := Equiv.Perm.abCP rho
    (abCO L p hp himage sigma k9)
  change Equiv.Perm.sign
    (cxd L p hp himage sigma * bKq L k9) = _ at hs
  rw [abCQ] at hs
  change (-1 : ℤˣ) ^ Fintype.card (Edge L) =
    (-1 : ℤˣ) ^ (Fintype.card (br4 L) + Nat.card
      (Quotient (Equiv.Perm.SameCycle.setoid
        (cxd L p hp himage sigma * bKq L k9)))) at hs
  rw [m27 L k9,
    K.abCR hpure (by intro v; convert! abz v)
      number p hp himage aj4 sigma hcancel k9] at hs
  have hs' : (-1 : ℤ) ^ Fintype.card (Edge L) =
      (-1 : ℤ) ^ (2 * Fintype.card (Edge L) + Fintype.card K.vertices) := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using congrArg Units.val hs
  have hv : Even (Fintype.card K.vertices + Fintype.card (Edge L)) := by
    apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp
    rw [pow_add]
    have htwo : (-1 : ℤ) ^ (2 * Fintype.card (Edge L)) = 1 := by
      simp [pow_mul]
    rw [pow_add, htwo, one_mul] at hs'
    rw [← hs', ← pow_two]
    rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  exact hv.add (abCM L k9)
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.c5x
theorem q68
    (K : SimplicialComplex ℝ Ambient) (hK : K.faces.Finite)
    (oD : K.space = sphere (0 : Plane) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) :
    K.aiu = 0 := by
  choose C hC hCs using m2z
  apply K.rfX hK C hC
    (by simp only [hCs]; exact oD.trans iXQ.symm)
    (fun i => hCs i ▸ rge i) (fun i => hCs i ▸ side_nonempty i)
    gWI (fun i => hCs i ▸ rgf i) rgg
  · simpa only [hCs] using iXR
  · simpa only [hCs] using m2A
end PoincareMT.aY.c5x
end
section
open Set Metric Geometry
namespace PoincareMT.aY.c5x
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
private def cMa (i : Fin 4) : Set V2 := Prod.fst '' side i
private theorem kmN (i : Fin 4) (z : V2) :
    z ∈ cMa i ↔ (z, (0 : ℝ)) ∈ side i := by
  constructor
  · rintro ⟨⟨w, t⟩, hw, rfl⟩
    exact (dZU i (w, 0)).mpr ⟨by norm_num, ((dZU i (w, t)).mp hw).2⟩
  · intro hz
    exact ⟨(z, 0), hz, rfl⟩
private theorem abAG : (⋃ i, cMa i) = Q := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact (iXQ.subset (mem_iUnion.mpr ⟨i, (kmN i z).mp hi⟩)).1
  · intro hz
    have h : (z, (0 : ℝ)) ∈ carrier := ⟨hz, by norm_num⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (iXQ.symm.subset h)
    exact mem_iUnion.mpr ⟨i, (kmN i z).mpr hi⟩
theorem abdH (K : SimplicialComplex ℝ V2)
    (hK : K.faces.Finite) (oD : K.space = Q) : K.aiu = 0 := by
  let rgi : (V2 × ℝ) →ᴬ[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 ℝ).toContinuousAffineMap
  have ayf (i : Fin 4) : ∃ C : SimplicialComplex ℝ V2,
      C.faces.Finite ∧ C.space = cMa i := by
    obtain ⟨J, hJ, hJs⟩ := m2z i
    obtain ⟨C, hC, hCs⟩ :=
      ((J.wY rgi).afb hJ).a9z
    exact ⟨C, hC, hCs.trans (congrArg (fun S => Prod.fst '' S) hJs)⟩
  choose C hC hCs using ayf
  have hcover : K.space = ⋃ i, (C i).space := by
    simp only [hCs]
    exact oD.trans abAG.symm
  have hconvex (i : Fin 4) : Convex ℝ (C i).space := by
    rw [hCs]
    exact (rge i).affine_image rgi.toAffineMap
  have hne (i : Fin 4) : (C i).space.Nonempty := by
    rw [hCs]
    exact (side_nonempty i).image Prod.fst
  have hadj : ((C 0).space ∩ (C 1).space).Nonempty ∧
      ((C 2).space ∩ (C 3).space).Nonempty ∧
      ((C 0).space ∩ (C 3).space).Nonempty ∧
      ((C 1).space ∩ (C 2).space).Nonempty := by
    have hpair (i j : Fin 4) (h : (side i ∩ side j).Nonempty) :
        ((C i).space ∩ (C j).space).Nonempty := by
      obtain ⟨z, hi, hj⟩ := h
      rw [hCs, hCs]
      exact ⟨z.1, mem_image_of_mem Prod.fst hi, mem_image_of_mem Prod.fst hj⟩
    exact ⟨hpair 0 1 iXR.1,
      hpair 2 3 iXR.2.1,
      hpair 0 3 iXR.2.2.1,
      hpair 1 2 iXR.2.2.2⟩
  have hdisj : Disjoint (C 0).space (C 2).space ∧
      Disjoint (C 1).space (C 3).space := by
    have hpair (i j : Fin 4) (h : Disjoint (side i) (side j)) :
        Disjoint (C i).space (C j).space := by
      rw [hCs, hCs]
      exact disjoint_left.mpr (fun z hi hj =>
        disjoint_left.mp h ((kmN i z).mp hi) ((kmN j z).mp hj))
    exact ⟨hpair 0 2 m2A.1, hpair 1 3 m2A.2⟩
  exact K.rfX hK C hC hcover hconvex hne
    (fun _ => ⊤) (fun _ _ _ => by trivial) (fun _ => by
      rw [AffineSubspace.direction_top, finrank_top]
      simp) hadj hdisj
end PoincareMT.aY.c5x
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology Metric
open PoincareMT.aY.dO
namespace Geometry.aaU
variable {U E V M ι : Type*}
  [Qd U] [Qe ℝ U]
  [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qd V] [Qe ℝ V] [FiniteDimensional ℝ V]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C}
theorem Step.mV3 (step : Step s t)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space ↦ j x))
    (Q : Set V) (hQ : IsCompact Q) (hQK : Q ⊆ K.space) (R : Set M)
    (kZ : ∀ x ∈ K.space, j x ∈ frontier (t.projection ⁻¹' R) ↔ x ∈ Q)
    (lW : InjOn (t.projection ∘ j) Q) :
    let p := (step.projection ∘ step.inclusion) ∘ j
    ∃ (D : SimplicialComplex ℝ V) (O : Set s.Carrier) (ε : ℝ),
      D.faces.Finite ∧ D.space = aac p K.space ∧
      IsCompact D.space ∧ D.space ⊆ K.space ∧ Disjoint D.space Q ∧
      IsOpen O ∧ p '' Q ⊆ O ∧ 0 < ε ∧ cthickening ε Q ⊆ D.spaceᶜ ∧
      K.space ∩ p ⁻¹' O = K.space \ D.space ∧
      InjOn p (K.space \ D.space) ∧
      (∀ x ∈ K.space, x ∈ cthickening ε Q →
        ∀ y ∈ K.space, p x = p y → x = y) := by
  dsimp only
  let p := (step.projection ∘ step.inclusion) ∘ j
  obtain ⟨hp, _, L, D, _, hD, _, _, hDs, hDc, hDK⟩ :=
    step.kj3 K hK hj hji
  have cW (x : V) (hx : x ∈ K.space) :
      p x ∈ frontier (s.projection ⁻¹' R) ↔ x ∈ Q := by
    rw [step.frontier_preimage R] at kZ
    exact kZ x hx
  have hdis : Disjoint D.space Q := by
    apply disjoint_left.mpr
    intro x hx hxQ
    obtain ⟨hxK, y, hyK, hxy, hne⟩ := hDs.subset hx
    change p x = p y at hxy
    have hyQ : y ∈ Q := (cW y hyK).mp (hxy ▸ (cW x hxK).mpr hxQ)
    apply hne
    apply lW hxQ hyQ
    change t.projection (j x) = t.projection (j y)
    rw [step.bKi, step.bKi]
    exact congrArg s.projection hxy
  have af9 {x y : V} (hx : x ∈ K.space) (hn : x ∉ D.space)
      (hy : y ∈ K.space) (heq : p x = p y) : x = y := by
    by_contra hne
    exact hn (hDs.symm.subset ⟨hx, y, hy, heq, hne⟩)
  let O : Set s.Carrier := (p '' D.space)ᶜ
  have hO : IsOpen O :=
    (hDc.image_of_continuousOn (hp.continuousOn.mono hDK)).isClosed.isOpen_compl
  have hpre : K.space ∩ p ⁻¹' O = K.space \ D.space := by
    ext x
    constructor
    · rintro ⟨hx, hpO⟩
      exact ⟨hx, fun hxD ↦ hpO ⟨x, hxD, rfl⟩⟩
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      rintro ⟨y, hyD, hyx⟩
      exact hn ((af9 hx hn (hDK hyD) hyx.symm).symm ▸ hyD)
  have hQO : p '' Q ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hpre.symm.subset ⟨hQK hx, fun hxD ↦ disjoint_left.mp hdis hxD hx⟩).2
  obtain ⟨ε, hε, hεQ⟩ := hQ.exists_cthickening_subset_open
    hDc.isClosed.isOpen_compl (fun _ hx hxD ↦ disjoint_left.mp hdis hxD hx)
  refine ⟨D, O, ε, hD, hDs, hDc, hDK, hdis, hO, hQO, hε, hεQ, hpre, ?_, ?_⟩
  · intro x hx y hy hxy
    exact af9 hx.1 hx.2 hy.1 hxy
  · intro x hx hxε y hy hxy
    exact af9 hx (hεQ hxε) hy hxy
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem arZ.q6x
    {E X ι : Type*} [Qd E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb X] {S : Set E}
    {e : ι → Qa X V3} {f : E → X} {R : Set X} {a b : E}
    (C : arZ e f S R a b) (hf : e5 e f S)
    (side : Bool) (x : S) (hx : (x : E) ∈ if side then C.right else C.left) :
    ∃ (N : SimplicialComplex ℝ E) (V : Set S),
      N.faces.Finite ∧ N.space ⊆ (if side then C.right else C.left) ∧
      IsOpen V ∧ x ∈ V ∧ Subtype.val '' V ⊆ N.space ∧
      fF (C.chart ∘ f) N.space ∧
      ∃ H : N.space ≃ₜ (C.chart ∘ f) '' N.space,
        H.f8 ∧ H.symm.f8 ∧
        (∀ z : N.space, (H z : V3) = C.chart (f z)) ∧
        (∀ w : (C.chart ∘ f) '' N.space, C.chart (f (H.symm w)) = (w : V3)) := by
  let B := if side then C.right else C.left
  have hBo : IsOpen ((Subtype.val : S → E) ⁻¹' B) := by
    cases side <;> first | exact C.bEg | exact C.bEh
  have hBe : IsEmbedding (fun z : B ↦ f z) := by
    cases side <;> first | exact C.brY | exact C.brZ
  have hBT (z : E) (hz : z ∈ B) : f z ∈ C.chart.source := by
    apply (C.aS1.symm.subset ?_).2
    cases side
    · exact Or.inl hz
    · exact Or.inr hz
  obtain ⟨_, J, V0, hJ, hJD, hV0, f19, q6y, _, _⟩ := hf.coordinates x
  have hxJ : (x : E) ∈ J.space := q6y ⟨x, f19, rfl⟩
  have hBJ : IsOpen ((Subtype.val : J.space → E) ⁻¹' B) :=
    hBo.preimage (continuous_subtype_val.subtype_mk (fun z ↦ hJD z.property))
  obtain ⟨N, W, hN, hNJ, hW, hxW, hWN, hNB'⟩ :=
    J.a7f hJ ⟨x, hxJ⟩ hBJ hx
  have hNB : N.space ⊆ B := fun z hz ↦
    hNB' (show (⟨z, hNJ hz⟩ : J.space) ∈ (Subtype.val : J.space → E) ⁻¹' N.space from hz)
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.mp hW
  let V : Set S := V0 ∩ (Subtype.val : S → E) ⁻¹' O
  have hVo : IsOpen V := hV0.inter (hO.preimage continuous_subtype_val)
  have hxV : x ∈ V := ⟨f19, hOW.symm.subset hxW⟩
  have hVN : Subtype.val '' V ⊆ N.space := by
    rintro z ⟨y, ⟨mVm, hyO⟩, rfl⟩
    have hyJ : (y : E) ∈ J.space := q6y ⟨y, mVm, rfl⟩
    exact hWN ⟨⟨y, hyJ⟩, hOW.subset hyO, rfl⟩
  have hfN := hf.restrict_finite N hN (hNJ.trans hJD)
  have aae : fF (C.chart ∘ f) N.space :=
    hfN.c4F N hN C.chart C.compatible
      (fun z hz ↦ hBT z (hNB hz))
  have hinj : InjOn (C.chart ∘ f) N.space := by
    intro u hu v hv huv
    have hfu : f u = f v := C.chart.injOn (hBT u (hNB hu)) (hBT v (hNB hv)) huv
    exact congrArg Subtype.val (hBe.injective
      (show (fun z : B ↦ f z) ⟨u, hNB hu⟩ = (fun z : B ↦ f z) ⟨v, hNB hv⟩ from hfu))
  obtain ⟨H, hH, anh⟩ := aae.akI hinj
  refine ⟨N, V, hN, hNB, hVo, hxV, hVN, aae, H, hH, hH.symm, anh, ?_⟩
  intro w
  have h := anh (H.symm w)
  rw [H.apply_symm_apply] at h
  exact h.symm
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
theorem iSM
    {E X ι : Type*} [Qb E] [Qb X]
    {e : ι → Qa X (Fin 3 → ℝ)} {f : E → X} {S : Set E} {R : Set X}
    (hG : IsClosed (aac f S))
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y)) :
    IsLocallyInjective (fun x : S ↦ f x) := by
  classical
  intro x
  by_cases hx : (x : E) ∈ aac f S
  · obtain ⟨y, hy, hxy, hne⟩ := hx.2
    obtain ⟨C⟩ := mD x x.property y hy hne hxy
    have ajQ (A : Set E) (hAo : IsOpen ((Subtype.val : S → E) ⁻¹' A))
        (hxA : (x : E) ∈ A) (he : IsEmbedding (fun z : A ↦ f z)) :
        ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ InjOn (fun z : S ↦ f z) U := by
      refine ⟨Subtype.val ⁻¹' A, hAo, hxA, ?_⟩
      intro z hz w hw hzw
      exact Subtype.ext (congrArg (fun t : A ↦ (t : E)) (he.injective
        (a₁ := ⟨z, hz⟩) (a₂ := ⟨w, hw⟩) hzw))
    rcases C.labels with h | h
    · exact ajQ C.left C.bEg h.1 C.brY
    · exact ajQ C.right C.bEh h.1 C.brZ
  · refine ⟨Subtype.val ⁻¹' (aac f S)ᶜ,
      hG.isOpen_compl.preimage continuous_subtype_val, hx, ?_⟩
    intro z hz w hw hzw
    apply Subtype.ext
    by_contra hne
    exact hz ⟨z.property, w, w.property, hzw, hne⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe a
open Set Metric Geometry Topology Geometry.aaU
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
variable (L : Submodule ℤ V2) {α : Type*}
  {e : α → Qa (lY (Fin 1) (Fin 2) L) V3}
  {h : Qa (V1 × V2) V3}
  (retained : aQR (Fin 1) (Fin 2) L e h)
local notation "U" => aIU L retained
local notation "R" => aNW L retained
local notation "chart" => TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe
  (aIU L retained) (b7R L retained)
theorem abac
    (he : j3 e (p7 (Fin 1) (Fin 2) L))
    (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
    {N : Set (V1 × V2)} (hN : IsOpen N)
    (fq : frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ⊆ N)
    (hPL : k7 h (h.source ∩ N)) :
    ∃ f : (V1 × V2) → U,
      e5 (fun _ : Unit ↦ chart) f source ∧ MapsTo f source R ∧
      (∀ x ∈ sphere (0 : V1) 1 ×ˢ Q2, (f x : V3) = h (coordinates x)) ∧
      (∀ x : source, f x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1) ∧
      ∃ S : SimplicialComplex ℝ (V1 × V2),
        S.faces.Finite ∧ S.space = source ∧
        ∃ (r : U → ℝ) (C : Set U) (s0 t : Stage (fun _ : Unit ↦ chart) S f r C),
          Qk C ∧ f '' source ⊆ interior C ∧
          Ql r ∧
          (∀ i : Unit, k7
            (r ∘ ((fun _ : Unit ↦ chart) i).symm) ((fun _ : Unit ↦ chart) i).target) ∧
          IsOpenEmbedding s0.projection ∧ Reaches s0 t ∧
          (∀ y ∈ C, (y ∈ R ↔ 0 ≤ r y) ∧
            (y ∈ frontier R ↔ r y = 0) ∧ (y ∈ interior R ↔ 0 < r y)) ∧
          ∀ (Y : Type a) [Qb Y] [T2Space Y] [ConnectedSpace Y]
            (p : Y → t.Carrier), IsCoveringMap p →
              (∀ x, (p ⁻¹' {x}).ncard = 2) →
              ∀ negative : C(Q2, Y),
                (∀ u : Q2, p (negative u) = t.af8 (endpoint false, u)) → False := by
  classical
  obtain ⟨g, hg, kiY, dtx, H, _, hH1, _, bDZ⟩ :=
    aa9L h hsource hN fq hPL
  let u0 : U := Classical.choice (b7R L retained)
  let f : (V1 × V2) → U := fun x ↦
    if hx : g x ∈ (U : Set V3) then ⟨g x, hx⟩ else u0
  have hfu (x : V1 × V2) (hx : x ∈ source) : (f x : V3) = g x := by
    simp only [f, dif_pos (kiZ L retained (kiY hx))]
  have hfc : Qq f source := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hgc := hg.continuousOn.comp_continuous continuous_subtype_val (fun x ↦ x.property)
    exact (hgc.subtype_mk (fun x ↦ kiZ L retained (kiY x.property))).congr
      (fun x ↦ Subtype.ext (hfu x x.property).symm)
  obtain ⟨K, hK, hKs⟩ := dIE
  have asx : e5 (fun _ : Unit ↦ chart) f source := by
    rw [← hKs]
    apply fuR (fun _ : Unit ↦ chart)
      (Subtype.val : U → V3) univ ?_ K hK (hKs.symm ▸ hfc)
      (fun _ _ ↦ mem_univ _) (hKs.symm ▸ hg)
      (fun x hx ↦ hfu x (hKs ▸ hx))
    intro y _
    refine ⟨(), univ, ContinuousAffineMap.id ℝ V3, isOpen_univ, mem_univ y, ?_, ?_⟩
    · intro z _
      exact mem_univ z
    · intro z _
      rfl
  have hfR : MapsTo f source R := by
    intro x hx
    have hmem := (q0j L retained).symm.subset (kiY hx)
    obtain ⟨y, hy, bx2⟩ := hmem
    have hxy : f x = y := Subtype.ext ((hfu x hx).trans bx2.symm)
    exact hxy.symm ▸ hy
  have abad (x : source) :
      f x ∈ frontier R ↔ (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
    rw [abae L retained hsource (f x)
      ((hfu x x.property).symm ▸ kiY x.property), hfu x x.property]
    rw [← hH1 x]
    exact bDZ 1 x
  have hdomain := kg9 L retained he
  let : LocallyCompactSpace U := (aIU L retained).isOpen.locallyCompactSpace
  obtain ⟨S, hS, hSs, r, W, s, q, C, s0, t, hW, hC, hAC, hCW, hr, aYp,
    hq, akv, bMZ, hF, hs0, hreach, hterm, j8⟩ :=
    q4I hdomain.compatible hdomain.cover
      asx hfR hdomain.halfspace
  refine ⟨f, asx, hfR, ?_, abad, S, hS, hSs, r, C, s0, t,
    hC, hSs ▸ hAC, hr, aYp, hs0, hreach, fun y hy ↦ j8 y (hCW hy), hterm⟩
  intro x hx
  exact (hfu x ⟨sphere_subset_closedBall hx.1, hx.2⟩).trans (dtx x hx)
end PoincareMT.aY.dO.afx
end
section
open Set
namespace wZ
theorem a4R {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (p : m9 L d) :
    ∃ s ∈ Icc 0 (4 * L),
      (p : ℝ × ℝ) = aen L (by linarith) ((s : Qn (4 * L)), depth L p) := by
  have hL : 0 < L := by linarith
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨E, hE⟩ := cEp hL hd.le oT
  let q := E.symm p
  let s : ℝ := AddCircle.equivIco (4 * L) 0 q.1
  have hs : s ∈ Icc 0 (4 * L) :=
    ⟨(AddCircle.equivIco (4 * L) 0 q.1).property.1,
      by simpa only [zero_add] using (AddCircle.equivIco (4 * L) 0 q.1).property.2.le⟩
  have hsq : (s : Qn (4 * L)) = q.1 := AddCircle.coe_equivIco
  have hpoint : (p : ℝ × ℝ) = aen L hL (q.1, q.2) := by
    rw [← hE q]
    exact congrArg Subtype.val (E.apply_symm_apply p).symm
  have ahb : depth L p = (q.2 : ℝ) := by
    rw [hpoint]
    exact bpu hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (by norm_num)) oT) q.1
  exact ⟨s, hs, by rw [hsq, ahb]; exact hpoint⟩
end wZ
end
section
open Set Geometry wZ
namespace dO
theorem gah
    {F X ι : Type*} [Qd F] [Qe ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    {e : ι → Qa X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (φ : (ℝ × ℝ) → X) (hφ : e5 e φ (rectangle (4 * L) d))
    (a : Qn (4 * L) × Icc (-d) d → X)
    (ha : ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d),
      a ((s : Qn (4 * L)), t) = φ (s, t)) :
    ∃ (E : (Qn (4 * L) × Icc (-d) d) ≃ₜ m9 L d)
      (g : (ℝ × ℝ) → X),
      (∀ p, (E p : ℝ × ℝ) = aen L (by linarith) (p.1, p.2)) ∧
      e5 e g (m9 L d) ∧
      (∀ p, g (E p) = a p) ∧
      (∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d),
        g (aen L (by linarith) ((s : Qn (4 * L)), t)) = φ (s, t)) ∧
      (Topology.IsEmbedding a → Topology.IsEmbedding (fun x : m9 L d => g x)) := by
  classical
  have hL : 0 < L := by linarith
  obtain ⟨E, hE⟩ := cEp hL hd.le oT
  let g : (ℝ × ℝ) → X := fun x =>
    if hx : x ∈ m9 L d then a (E.symm ⟨x, hx⟩) else φ (0, 0)
  have hg (x : m9 L d) : g x = a (E.symm x) := by simp only [g, dif_pos x.property]
  have hgE (p : Qn (4 * L) × Icc (-d) d) : g (E p) = a p := by
    rw [hg, E.symm_apply_apply]
  have p8 (s : ℝ) (hs : s ∈ Icc 0 (4 * L)) (t : Icc (-d) d) :
      g (aen L hL ((s : Qn (4 * L)), t)) = φ (s, t) := by
    rw [← hE (((s : AddCircle (4 * L)), t)), hgE, ha s hs t]
  have aiE (i : Fin 4) : ∃ K : SimplicialComplex ℝ (ℝ × ℝ),
      K.faces.Finite ∧ K.space = bnF L d i ∧ e5 e g K.space := by
    obtain ⟨c, hc, hcv⟩ := gai hd oT i
    obtain ⟨r, hr, hrv⟩ := hc.symm
    have abiw := hr
    obtain ⟨K, hK, hKs, _⟩ := abiw
    let A : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) :=
      ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) ((i.val : ℝ) * L, 0)
    have hrK : fF r K.space := by simpa only [hKs] using hr
    have hAr : fF (A ∘ r) K.space := hrK.postcomp A.toContinuousAffineMap
    have hmap : MapsTo (A ∘ r) K.space (rectangle (4 * L) d) := by
      intro x hx
      have hp : r x ∈ rectangle L d := by
        rw [← hrv ⟨x, hKs.subset hx⟩]
        exact (c.symm ⟨x, hKs.subset hx⟩).property
      change ((i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L)) ∧
        0 + (r x).2 ∈ Icc (-d) d
      refine ⟨?_, by simpa only [zero_add] using hp.2⟩
      fin_cases i <;> norm_num <;> constructor <;> linarith [hp.1.1, hp.1.2]
    refine ⟨K, hK, hKs, (hφ.afH K hK hAr hmap).congr ?_⟩
    intro x hx
    let p : rectangle L d := c.symm ⟨x, hKs.subset hx⟩
    have hrp : r x = p := (hrv ⟨x, hKs.subset hx⟩).symm
    have hcp : (c p : ℝ × ℝ) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have ht : 4 * |(p : ℝ × ℝ).2| < L :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr p.property.2) (by norm_num)) oT
    have hs : (p : ℝ × ℝ).1 + (i.val : ℝ) * L ∈ Icc 0 (4 * L) := by
      have h := (hmap hx).1
      change (i.val : ℝ) * L + (r x).1 ∈ Icc 0 (4 * L) at h
      simpa only [hrp, add_comm] using h
    have hpoint : aen L hL
        ((((p : ℝ × ℝ).1 + (i.val : ℝ) * L : ℝ) : Qn (4 * L)),
          (p : ℝ × ℝ).2) = x := by
      rw [bBr hL ht hs, dZo ht p.property.1 i, ← hcv p, hcp]
    have hval := p8 _ hs ⟨(p : ℝ × ℝ).2, p.property.2⟩
    rw [hpoint] at hval
    change φ ((i.val : ℝ) * L + (r x).1, 0 + (r x).2) = g x
    simpa only [hrp, zero_add, add_comm] using hval.symm
  choose K hK hKs hgK using aiE
  obtain ⟨K01, q88, q89⟩ := (K 0).a8k (K 1) (hK 0) (hK 1)
  have hg01 : e5 e g K01.space := by
    rw [q89]
    exact e5.cL6 lV (K 0) (K 1) (hK 0) (hK 1) (hgK 0) (hgK 1)
  obtain ⟨mXE, abix, q9a⟩ := K01.a8k (K 2) q88 (hK 2)
  have abiy : e5 e g mXE.space := by
    rw [q9a]
    exact e5.cL6 lV K01 (K 2) q88 (hK 2) hg01 (hgK 2)
  have hall := e5.cL6 lV mXE (K 3) abix (hK 3) abiy (hgK 3)
  have oL : mXE.space ∪ (K 3).space = m9 L d := by
    rw [q9a, q89, hKs 0, hKs 1, hKs 2, hKs 3]
    exact gaj hd.le (by linarith)
  refine ⟨E, g, hE, by simpa only [oL] using hall, hgE, p8, ?_⟩
  intro ha
  have hfun : (fun x : m9 L d => g x) = a ∘ E.symm := funext hg
  rw [hfun]
  exact ha.comp E.symm.isEmbedding
end dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
variable {U E M ι : Type*}
  [Qd U] [Qe ℝ U]
  [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb M]
  {e : ι → Qa M E} {S : SimplicialComplex ℝ U}
  {f : U → M} {r : M → ℝ} {C : Set M} {s t : Stage e S f r C}
theorem Step.dhl (step : Step s t)
    (B : Qa t.Carrier s.Carrier)
    (hB : EqOn B (step.projection ∘ step.inclusion) B.source)
    (Q : Qa s.Carrier E)
    (hQ : ∀ l, (s.charts l).symm.trans Q ∈ jz E) :
    ∀ k, (t.charts k).symm.trans (B.trans Q) ∈ jz E := by
  intro k
  let T := (t.charts k).symm.trans (B.trans Q)
  let A := (s.charts (step.bbv k)).symm.trans Q
  have heq : EqOn T A T.source := by
    intro z hz
    change Q (B ((t.charts k).symm z)) = Q ((s.charts (step.bbv k)).symm z)
    exact congrArg Q ((hB hz.2.1).trans (step.ctO k hz.1))
  have hsub : T.source ⊆ A.source := by
    intro z hz
    refine ⟨step.cC9 k hz.1, ?_⟩
    have hi : B ((t.charts k).symm z) = (s.charts (step.bbv k)).symm z :=
      (hB hz.2.1).trans (step.ctO k hz.1)
    change (s.charts (step.bbv k)).symm z ∈ Q.source
    rw [← hi]
    exact hz.2.2
  apply (amL T).mpr
  exact (((amL A).mp
    (hQ (step.bbv k))).mono T.open_source hsub).congr heq.symm
local notation "V3" => (Fin 3 → ℝ)
theorem Step.q7v
    {e : ι → Qa M V3}
    {s t : Stage e S f r C} (step : Step s t) {R : Set M}
    (he : PoincareMT.aY.j3 e R)
    {x : t.Carrier} (hxR : x ∈ t.projection ⁻¹' R)
    {W : Set t.Carrier} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ (Q : Qa t.Carrier V3)
      (B : Qa s.Carrier V3),
      x ∈ Q.source ∧ Q.source ⊆ W ∧
      InjOn (step.projection ∘ step.inclusion) Q.source ∧
      (∀ k, (t.charts k).symm.trans Q ∈ jz V3) ∧
      (∀ l, (s.charts l).symm.trans B ∈ jz V3) ∧
      Q.target = B.target ∧
      (∀ y, Q y = B (step.projection (step.inclusion y))) ∧
      MapsTo (step.projection ∘ step.inclusion) Q.source B.source ∧
      EqOn ((step.projection ∘ step.inclusion) ∘ Q.symm) B.symm B.target ∧
      (B.source ⊆ interior (s.projection ⁻¹' R) ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ B.source, y ∈ s.projection ⁻¹' R ↔ 0 ≤ ell (B y)) ∧
          ∀ y ∈ B.source, y ∈ frontier (s.projection ⁻¹' R) ↔ ell (B y) = 0) := by
  let p := step.projection ∘ step.inclusion
  obtain ⟨L, hxL, hpL⟩ := step.dt3 x
  have hLp : (L : t.Carrier → s.Carrier) = p := hpL.symm
  let O := L.target ∩ L.symm ⁻¹' W
  have hO : IsOpen O := L.isOpen_inter_preimage_symm hW
  have xQ : p x ∈ O := by
    rw [← hLp]
    refine ⟨L.map_source hxL, ?_⟩
    change L.symm (L x) ∈ W
    rw [L.left_inv hxL]
    exact hxW
  have hxRs : p x ∈ s.projection ⁻¹' R := (step.c5z R).subset hxR
  have hid : IsLocallyInjective (id : s.Carrier → s.Carrier) :=
    Function.injective_id.IsLocallyInjective
  obtain ⟨B, hxB, hBO, _, hB, oq⟩ :=
    (s.f9U he).abhy hid hxRs hO xQ
  let Q := L.trans B
  have hval (y : t.Carrier) : Q y = B (p y) := congrArg B (congrFun hLp y)
  have hmaps : MapsTo p Q.source B.source := by
    intro y hy
    have hyB : L y ∈ B.source := hy.2
    exact (congrFun hLp y) ▸ hyB
  have hsource : Q.source ⊆ W := by
    intro y hy
    have hyW := (hBO hy.2).2
    change L.symm (L y) ∈ W at hyW
    rwa [L.left_inv hy.1] at hyW
  have hinj : InjOn p Q.source := by
    intro y hy z hz hyz
    apply L.injOn hy.1 hz.1
    exact (congrFun hLp y).trans (hyz.trans (congrFun hLp z).symm)
  have htarget : Q.target = B.target := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz, (hBO (B.map_target hz)).1⟩
  have hinv : EqOn (p ∘ Q.symm) B.symm B.target := by
    intro z hz
    change p (L.symm (B.symm z)) = B.symm z
    rw [← hLp]
    exact L.right_inv (hBO (B.map_target hz)).1
  refine ⟨Q, B, ⟨hxL, ?_⟩, hsource, hinj,
    step.dhl L (fun y _ => congrFun hLp y) B hB,
    hB, htarget, hval, hmaps, hinv, ?_⟩
  · change L x ∈ B.source
    rw [hLp]
    exact hxB
  · rcases oq with lU | ⟨ell, v, hv, hzero, kF, cW⟩
    · exact Or.inl lU
    · exact Or.inr ⟨ell, v, hv, by simpa only [hval] using hzero, kF, cW⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u w z
open Set Topology Geometry unitInterval
open PreAbstractSimplicialComplex.afK
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U : Type u} {M : Type w} {ι : Type z}
  [Qd U] [Qe ℝ U] [FiniteDimensional ℝ U]
  [Qb M] [T2Space M] [LocallyCompactSpace M]
theorem aa3B
    (e : ι → OpenPartialHomeomorph M V3)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (S : SimplicialComplex ℝ U) (hS : S.faces.Finite)
    [SimplyConnectedSpace S.space] [LocallyPathConnectedSpace S.space]
    {f : U → M} (hf : e5 e f S.space) (v0 : S.space)
    {R : Set M} (hfR : MapsTo f S.space R) (hR : IsClosed R)
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph M V3),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∃ (r : M → ℝ) (C : Set M) (s0 st : Stage e S f r C),
      IsOpenEmbedding s0.projection ∧ Reaches s0 st ∧
      (∀ (Y : Type w) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y]
        (p : Y → st.Carrier), IsCoveringMap p →
          (∀ x, (p ⁻¹' {x}).ncard = 2) → False) ∧
      ∃ (z : st.Carrier → ℝ) (c : ℝ) (N : Set st.Carrier),
        c ∈ Ioo (1 / 3 : ℝ) (2 / 3 : ℝ) ∧ Continuous z ∧
        N = {x | st.projection x ∈ R ∧ c ≤ z x} ∧
        IsCompact N ∧ IsCompact {x | c ≤ z x} ∧
        st.af8 '' S.space ⊆ interior {x | c ≤ z x} ∧
        st.af8 '' S.space ⊆ N ∧
        (∀ x ∈ frontier N,
          ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (B : OpenPartialHomeomorph st.Carrier V3),
            ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
            ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
        (∀ x ∈ frontier (st.projection ⁻¹' R), z x = c →
          ∃ (ell eta : V3 →ᴬ[ℝ] ℝ) (u v : V3)
            (B : OpenPartialHomeomorph st.Carrier V3),
            ell.contLinear u = 1 ∧ ell.contLinear v = 0 ∧ eta.contLinear v = 1 ∧
            x ∈ B.source ∧ ell (B x) = 0 ∧ eta (B x) = 0 ∧
            (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
            (∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)) ∧
            (∀ y ∈ B.source,
              (y ∈ frontier (st.projection ⁻¹' R) ∧ c ≤ z y) ↔
                (ell (B y) = 0 ∧ 0 ≤ eta (B y))) ∧
            ∀ y ∈ B.source,
              (z y = c ∧ st.projection y ∈ R) ↔ (ell (B y) = 0 ∧ eta (B y) ≤ 0)) ∧
        (∀ u ∈ S.space, f u ∈ frontier R → st.af8 u ∈ frontier N) ∧
        ∃ (a : C(N, N))
          (H : (ContinuousMap.id N).HomotopyRel a
            (Subtype.val ⁻¹' (st.af8 '' S.space))),
          range a = Subtype.val ⁻¹' (st.af8 '' S.space) ∧
          (∀ (tau : I) (x : N), (x : st.Carrier) ∈ frontier (st.projection ⁻¹' R) →
            (H (tau, x) : st.Carrier) ∈ frontier (st.projection ⁻¹' R)) ∧
          ∃ (p : Finset N) (F : st.Carrier → (p → ℝ × V3))
            (K : SimplicialComplex ℝ (p → ℝ × V3))
            (A : Fin 2 → SimplicialComplex ℝ (p → ℝ × V3))
            (J : N ≃ₜ K.space) (g : (p → ℝ × V3) → N),
            Continuous F ∧
            (∀ k, k7 (F ∘ (st.charts k).symm) (st.charts k).target) ∧
            K.faces.Finite ∧
            (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
              ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
            K.space = F '' N ∧ (A 0).space = F '' frontier N ∧
            (A 1).space = F '' (st.af8 '' S.space) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) = F x) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) ∈ (A 0).space ↔
              (x : st.Carrier) ∈ frontier N) ∧
            (∀ x : N, (J x : (p → ℝ × V3)) ∈ (A 1).space ↔
              (x : st.Carrier) ∈ st.af8 '' S.space) ∧
            (∀ x ∈ N, ∃ (k : st.Index) (V : Set st.Carrier)
              (b : (p → ℝ × V3) →ᴬ[ℝ] V3),
              IsOpen V ∧ x ∈ V ∧ V ⊆ (st.charts k).source ∧
                EqOn (b ∘ F) (st.charts k) V) ∧
            ContinuousOn g K.space ∧
            (∀ z : K.space, (g z : st.Carrier) = (J.symm z : st.Carrier)) ∧
            e5 st.charts (fun z => (g z : st.Carrier)) K.space ∧
            (∀ v ∈ K.vertices, ∃ B : OpenPartialHomeomorph st.Carrier V3,
              MapsTo (fun z => (g z : st.Carrier)) (K.jZ v).space B.source ∧
              (∀ k, (st.charts k).symm.trans B ∈ jz V3) ∧
              (K.jZ v).n9 (fun z => B (g z)) ∧
              (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
                ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y))) ∧
            (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
            ∀ [Fintype K.vertices],
              let B := K.lJ.toPreAbstractSimplicialComplex
              LinearMap.ker (ak5 B) = LinearMap.range (apR B) ∧
                LinearMap.range (ak5 B).dualMap =
                  LinearMap.ker (apR B).dualMap := by
  classical
  obtain ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, bNh,
    hN, hP, hDP, hDN, cW, aij, a, H, ha, bDZ,
    p, F, K0, L0, J0, hFc, akw, hK0, gRa, _, aGr, e0r,
    hJF, _, r8, _⟩ :=
    aa1p e lV hcover S hS hf v0 hfR hR fq
  have heN : PoincareMT.aY.j3 st.charts N :=
    ⟨st.cover, st.compatible, hN.isClosed, cW⟩
  obtain ⟨K, A, J, g, hK, _, hA, hKs, cyE, iUF, gTL, hgc, ag6, abw,
    ac6, hpure⟩ :=
    mPY heN S hS st.dYG v0
      (image_subset_iff.mp hDN) F akw K0 L0 hK0 gRa aGr e0r J0 hJF r8
  have awv : InjOn F N := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (J.injective
      (Subtype.ext ((gTL ⟨x, hx⟩).trans (hxy.trans (gTL ⟨y, hy⟩).symm))))
  have hmarked (D : Set st.Carrier) (hD : D ⊆ N) (x : N) :
      (J x : (p → ℝ × V3)) ∈ F '' D ↔ (x : st.Carrier) ∈ D := by
    rw [gTL]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact awv (hD hy) x.property hyx ▸ hy
    · exact mem_image_of_mem F
  have hNR : N ⊆ st.projection ⁻¹' R := by
    rw [bNh]
    exact fun _ hx => hx.1
  refine ⟨r, C, s0, st, hs0, hreach, hterm, z, c, N, hc, hz, bNh,
    hN, hP, hDP, hDN, cW, aij,
    fun u hu hfu => st.gTz hN.isClosed hDN hNR hu hfu,
    a, H, ha, bDZ, p, F, K, A, J, g, hFc, akw, hK, hA,
    hKs, cyE, iUF, gTL, ?_, ?_, r8, hgc, ag6, abw, ac6, hpure, ?_⟩
  · intro x
    rw [cyE]
    exact hmarked _ hN.isClosed.frontier_subset x
  · intro x
    rw [iUF]
    exact hmarked _ hDN x
  · intro aa1r
    have j6 (x : st.Carrier) : st.endpoint x ∈ st.af8 '' S.space := by
      rw [← st.ci6]
      exact mem_range_self x
    have eAF (x : N) : (a x : st.Carrier) ∈ st.af8 '' S.space :=
      ha.subset (mem_range_self x)
    let B := K.buq.trans J.symm
    exact ⟨khj
      K.lJ.toPreAbstractSimplicialComplex
      K.lJ.singleton_mem hDN st.deformation j6 H eAF B hterm,
      q0G K.lJ.toPreAbstractSimplicialComplex
        K.lJ.singleton_mem hDN st.deformation j6 H eAF B hterm⟩
end Geometry.aaU
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
namespace gUi
variable {S T : Set P2} {D : dYY S T} (C : gUi D)
theorem kiD (z : Sq) (hz : (z : P2).1 = 0 ∨ (z : P2).1 = 1) :
    (C.chart 0 z : P2) = C.chart 1 z := by
  rcases hz with hz | hz
  · have he : z = ⟨(0, z.val.2), by norm_num, z.property.2⟩ :=
      Subtype.ext                    (Prod.ext hz rfl)
    rw [he]
    exact C.aa7S ⟨z.val.2, z.property.2⟩
  · have he : z = ⟨(1, z.val.2), by norm_num, z.property.2⟩ :=
      Subtype.ext                    (Prod.ext hz rfl)
    rw [he]
    exact C.aa7T ⟨z.val.2, z.property.2⟩
theorem gUk (z : Sq) :
    (C.chart 0 z : P2) ∈ D.disk 1 ↔ (z : P2).1 = 0 ∨ (z : P2).1 = 1 := by
  constructor
  · intro hz
    have hh := D.ehK.subset ⟨(C.chart 0 z).property, hz⟩
    exact hh.elim (fun h ↦ Or.inl ((C.q3j 0 z).mp h))
      (fun h ↦ Or.inr ((C.q3k 0 z).mp h))
  · intro hz
    exact hz.elim (fun h ↦ D.aa7U 1 ((C.q3j 0 z).mpr h))
      (fun h ↦ D.aa7V 1 ((C.q3k 0 z).mpr h))
theorem q3o {z : P2} (hz₀ : z ∈ D.disk 0) (hz₁ : z ∈ D.disk 1) :
    (C.chart 0).symm ⟨z, hz₀⟩ = (C.chart 1).symm ⟨z, hz₁⟩ := by
  let u := (C.chart 0).symm ⟨z, hz₀⟩
  have hu : (u : P2).1 = 0 ∨ (u : P2).1 = 1 := by
    apply (C.gUk u).mp
    simpa only [u, Homeomorph.apply_symm_apply] using hz₁
  apply (C.chart 1).injective
  apply Subtype.ext
  rw [Homeomorph.apply_symm_apply]
  exact (C.kiD u hu).symm.trans
    (congrArg Subtype.val ((C.chart 0).apply_symm_apply ⟨z, hz₀⟩))
end gUi
theorem aa7X {S T S' T' : Set P2}
    (hS : c8 P2 S (frontier S))
    (hT : c8 P2 T (frontier T)) (hST : S ⊆ interior T)
    (hS' : c8 P2 S' (frontier S'))
    (hT' : c8 P2 T' (frontier T')) (dlJ : S' ⊆ interior T') :
    ∃ H : (T \ interior S : Set P2) ≃ₜ (T' \ interior S' : Set P2), H.f8 ∧
      (∀ z : (T \ interior S : Set P2), (z : P2) ∈ frontier T ↔ (H z : P2) ∈ frontier T') ∧
      (∀ z : (T \ interior S : Set P2), (z : P2) ∈ frontier S ↔ (H z : P2) ∈ frontier S') := by
  obtain ⟨D⟩ := mSx hS hT hST
  obtain ⟨E⟩ := mSx hS' hT' dlJ
  obtain ⟨C⟩ := D.mSD
  obtain ⟨F⟩ := E.mSD
  let e (j : Fin 2) : D.disk j ≃ₜ E.disk j := (C.chart j).symm.trans (F.chart j)
  have he (j : Fin 2) : (e j).f8 := (C.bno j).symm.trans (F.bno j)
  have mD (z : D.disk 0) : (z : P2) ∈ D.disk 1 ↔ (e 0 z : P2) ∈ E.disk 1 := by
    have hh := (C.gUk ((C.chart 0).symm z)).trans
      (F.gUk ((C.chart 0).symm z)).symm
    simpa only [e, Homeomorph.trans_apply, Homeomorph.apply_symm_apply] using hh
  have hagree (z : P2) (hz₀ : z ∈ D.disk 0) (hz₁ : z ∈ D.disk 1) :
      (e 0 ⟨z, hz₀⟩ : P2) = e 1 ⟨z, hz₁⟩ := by
    change (F.chart 0 ((C.chart 0).symm ⟨z, hz₀⟩) : P2) =
      F.chart 1 ((C.chart 1).symm ⟨z, hz₁⟩)
    have hh : ((C.chart 0).symm ⟨z, hz₀⟩ : P2).1 = 0 ∨
        ((C.chart 0).symm ⟨z, hz₀⟩ : P2).1 = 1 := by
      apply (C.gUk _).mp
      simpa only [Homeomorph.apply_symm_apply] using hz₁
    exact (F.kiD _ hh).trans
      (congrArg (fun w : Sq ↦ (F.chart 1 w : P2)) (C.q3o hz₀ hz₁))
  have o9 (j : Fin 2) (z : D.disk j) :
      (z : P2) ∈ frontier T ↔ (e j z : P2) ∈ frontier T' := by
    have h₀ := C.mSB j ((C.chart j).symm z)
    simp only [Homeomorph.apply_symm_apply] at h₀
    exact (D.iSb j z).trans (h₀.trans
      ((F.mSB j ((C.chart j).symm z)).symm.trans
        (E.iSb j (e j z)).symm))
  have hinner (j : Fin 2) (z : D.disk j) :
      (z : P2) ∈ frontier S ↔ (e j z : P2) ∈ frontier S' := by
    have h₀ := C.mSC j ((C.chart j).symm z)
    simp only [Homeomorph.apply_symm_apply] at h₀
    exact (D.iSc j z).trans (h₀.trans
      ((F.mSC j ((C.chart j).symm z)).symm.trans
        (E.iSc j (e j z)).symm))
  obtain ⟨G, hG, hG₀, hG₁⟩ := Homeomorph.a8h
    (e 0) (e 1) (he 0) (he 1) mD hagree
  let H := (Homeomorph.setCongr D.cMr.symm).trans
    (G.trans (Homeomorph.setCongr E.cMr))
  refine ⟨H, hG.setCongr D.cMr E.cMr, ?_, ?_⟩
  · intro z
    rcases D.cMr.symm.subset z.property with hz | hz
    · change (z : P2) ∈ frontier T ↔ (G ⟨z, _⟩ : P2) ∈ frontier T'
      rw [hG₀ ⟨z, hz⟩]
      exact o9 0 ⟨z, hz⟩
    · change (z : P2) ∈ frontier T ↔ (G ⟨z, _⟩ : P2) ∈ frontier T'
      rw [hG₁ ⟨z, hz⟩]
      exact o9 1 ⟨z, hz⟩
  · intro z
    rcases D.cMr.symm.subset z.property with hz | hz
    · change (z : P2) ∈ frontier S ↔ (G ⟨z, _⟩ : P2) ∈ frontier S'
      rw [hG₀ ⟨z, hz⟩]
      exact hinner 0 ⟨z, hz⟩
    · change (z : P2) ∈ frontier S ↔ (G ⟨z, _⟩ : P2) ∈ frontier S'
      rw [hG₁ ⟨z, hz⟩]
      exact hinner 1 ⟨z, hz⟩
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
private theorem aa4p
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {S W : Set E} {a b : E} (n : S ≃ₜ TL) (hn : n.f8)
    (hW : c8 ℝ W {a, b}) (hWS : W ⊆ S)
    (p : I01 ≃ₜ W) (hp : p.f8)
    (hp0 : (p (0 : unitInterval) : E) = a)
    (hp1 : (p (1 : unitInterval) : E) = b) :
    ∃ (V : Set P2) (q : I01 ≃ₜ V),
      c8 ℝ V {(q 0 : P2), (q 1 : P2)} ∧ q.f8 ∧
      (∀ t : I01, (q t : P2) = n ⟨p t, hWS (p t).property⟩) ∧
      V = (fun x : S ↦ (n x : P2)) '' (Subtype.val ⁻¹' W) := by
  obtain ⟨f, hf, hval⟩ := hn
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (n.injective (Subtype.ext
      ((hval ⟨x, hx⟩).trans (hxy.trans (hval ⟨y, hy⟩).symm))))
  have hcopy := hW
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hfW : fF f W := by
    rw [← hKs]
    exact hf.restrict K hK (hKs.subset.trans hWS)
  obtain ⟨j, hj, aOM⟩ := hfW.akI (hinj.mono hWS)
  let q := p.trans j
  have abR (t : I01) : (q t : P2) = f (p t) := aOM (p t)
  refine ⟨f '' W, q, ?_, hp.trans hj, ?_, ?_⟩
  · have h := hW.image hfW (hinj.mono hWS)
    rw [image_pair] at h
    simpa only [abR, hp0, hp1] using h
  · intro t
    exact (abR t).trans (hval ⟨p t, hWS (p t).property⟩).symm
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hWS hx⟩, hx, hval ⟨x, hWS hx⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hval x).symm⟩
theorem aa4q
    {EA EM EC F X ι : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {SA QA WA : Set EA} {SM QM LM RM : Set EM} {SC QC WC : Set EC}
    {aA bA : EA} {aL bL aR bR : EM} {aC bC : EC}
    (hSA : c8 P2 SA QA) (hSM : c8 P2 SM QM)
    (hSC : c8 P2 SC QC)
    (hWA : c8 ℝ WA {aA, bA})
    (hLM : c8 ℝ LM {aL, bL})
    (hRM : c8 ℝ RM {aR, bR})
    (hWC : c8 ℝ WC {aC, bC})
    (cVV : WA ⊆ QA) (fu1 : LM ⊆ QM) (dt8 : RM ⊆ QM) (dIQ : WC ⊆ QC)
    (hdisj : Disjoint LM RM) (c5f : aA ≠ bA) (c2i : aL ≠ bL) (bnf : aC ≠ bC)
    (pA : I01 ≃ₜ WA) (pL : I01 ≃ₜ LM) (pR : I01 ≃ₜ RM) (pC : I01 ≃ₜ WC)
    (hpA : pA.f8) (hpL : pL.f8)
    (hpR : pR.f8) (hpC : pC.f8)
    (cpD : (pA (0 : unitInterval) : EA) = aA)
    (cMn : (pA (1 : unitInterval) : EA) = bA)
    (dIR : (pL (0 : unitInterval) : EM) = aL)
    (dIS : (pL (1 : unitInterval) : EM) = bL)
    (ehz : (pR (0 : unitInterval) : EM) = aR)
    (ehA : (pR (1 : unitInterval) : EM) = bR)
    (dIT : (pC (0 : unitInterval) : EC) = aC)
    (czo : (pC (1 : unitInterval) : EC) = bC)
    {fA : EA → X} {fM : EM → X} {fC : EC → X} {τ : C3 → X}
    (hfA : e5 e fA SA) (hfM : e5 e fM SM)
    (hfC : e5 e fC SC) (hτ : e5 e τ iG)
    (hA : ∀ t : I01, fA (pA t) = τ (((-1, 1), (t : ℝ)) : C3))
    (hL : ∀ t : I01, fM (pL t) = τ (((-1, -1), (t : ℝ)) : C3))
    (hR : ∀ t : I01, fM (pR t) = τ (((1, -1), (t : ℝ)) : C3))
    (hC : ∀ t : I01, fC (pC t) = τ (((1, 1), (t : ℝ)) : C3)) :
    ∃ (D : Set P2) (BC : Set EC)
      (nA : SA ≃ₜ TR) (nL : source ≃ₜ TL) (mL : T ≃ₜ TR) (nM : SM ≃ₜ TL)
      (aPn : T ≃ₜ TR) (nR : source ≃ₜ TL) (mR : T ≃ₜ TR) (nC : SC ≃ₜ TL)
      (g : P2 → X),
      let k := fun x : T ↦ (mR ⟨aPn x, Or.inl (aPn x).property⟩ : P2)
      let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
        Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
      let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
        Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
      let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
      let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
      nA.f8 ∧ nL.f8 ∧ mL.f8 ∧ nM.f8 ∧
      aPn.f8 ∧ nR.f8 ∧ mR.f8 ∧ nC.f8 ∧
      c8 ℝ BC {aC, bC} ∧ WC ∪ BC = QC ∧ WC ∩ BC = {aC, bC} ∧
      (∀ t : I01, jA ⟨pA t, hSA.1 (cVV (pA t).property)⟩ =
        jL ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩) ∧
      (∀ t : I01, jL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩ =
        jM ⟨pL t, hSM.1 (fu1 (pL t).property)⟩) ∧
      (∀ t : I01, jM ⟨pR t, hSM.1 (dt8 (pR t).property)⟩ =
        jR ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩) ∧
      (∀ t : I01, jR ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩ =
        (nC ⟨pC t, hSC.1 (dIQ (pC t).property)⟩ : P2)) ∧
      e5 e g T ∧
      (∀ x : SA, g (jA x) = fA x) ∧
      (∀ x : source, g (jL x) = τ (alternate (1 / 4) false x)) ∧
      (∀ x : SM, g (jM x) = fM x) ∧
      (∀ x : source, g (jR x) = τ (alternate (1 / 4) true x)) ∧
      (∀ x : SC, g (nC x) = fC x) ∧
      g '' T = (((fA '' SA ∪ τ '' (alternate (1 / 4) false '' source)) ∪
        fM '' SM) ∪ τ '' (alternate (1 / 4) true '' source)) ∪ fC '' SC ∧
      c8 P2 T
        ((fun x : T ↦ (mR x : P2)) '' (Subtype.val ⁻¹' D) ∪
          (fun x : SC ↦ (nC x : P2)) '' (Subtype.val ⁻¹' BC)) ∧
      (∀ Z : Set X, T ∩ g ⁻¹' Z =
        (((jA '' {x : SA | fA x ∈ Z} ∪
          jL '' {x : source | τ (alternate (1 / 4) false x) ∈ Z}) ∪
          jM '' {x : SM | fM x ∈ Z}) ∪
          jR '' {x : source | τ (alternate (1 / 4) true x) ∈ Z}) ∪
          (fun x : SC ↦ (nC x : P2)) '' {x : SC | fC x ∈ Z}) ∧
      ∃ (BA : Set EA) (BL D1 f8O BR V1 V V2 : Set P2) (BM : Set EM)
        (q1 : I01 ≃ₜ V1) (q : I01 ≃ₜ V) (q2 : I01 ≃ₜ V2),
        q1.f8 ∧ q.f8 ∧ q2.f8 ∧
        WA ∪ BA = QA ∧ WA ∩ BA = {aA, bA} ∧
        arm 1 ∪ BL = bKc ∧ arm 1 ∩ BL = {(0, 1), (1, 1)} ∧
        V1 = (fun x : source ↦ (nL x : P2)) '' (Subtype.val ⁻¹' arm (-1)) ∧
        (∀ t : I01, (q1 t : P2) =
          nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩) ∧
        V1 ∪ D1 = (fun x : SA ↦ (nA x : P2)) '' (Subtype.val ⁻¹' BA) ∪
          (fun x : source ↦ (nL x : P2)) '' (Subtype.val ⁻¹' BL) ∧
        V1 ∩ D1 = {(q1 0 : P2), (q1 1 : P2)} ∧
        LM ∪ BM = QM ∧ LM ∩ BM = {aL, bL} ∧
        V = (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' RM) ∧
        (∀ t : I01, (q t : P2) = nM ⟨pR t, hSM.1 (dt8 (pR t).property)⟩) ∧
        V ∪ f8O = (fun x : T ↦ (mL x : P2)) '' (Subtype.val ⁻¹' D1) ∪
          (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' BM) ∧
        V ∩ f8O = {(q 0 : P2), (q 1 : P2)} ∧
        arm (-1) ∪ BR = bKc ∧ arm (-1) ∩ BR = {(0, -1), (1, -1)} ∧
        V2 = (fun x : source ↦ (nR x : P2)) '' (Subtype.val ⁻¹' arm 1) ∧
        (∀ t : I01, (q2 t : P2) =
          nR ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩) ∧
        V2 ∪ D = (fun x : T ↦ (aPn x : P2)) '' (Subtype.val ⁻¹' f8O) ∪
          (fun x : source ↦ (nR x : P2)) '' (Subtype.val ⁻¹' BR) ∧
        V2 ∩ D = {(q2 0 : P2), (q2 1 : P2)} ∧
        (∀ (x : SA) (y : source), (nA x : P2) = nL y ↔
          ∃ t : I01, (x : EA) = pA t ∧ (y : P2) = ((t : ℝ), 1)) ∧
        (∀ (z : T) (y : SM), (mL z : P2) = nM y ↔
          ∃ t : I01, (z : P2) = q1 t ∧ (y : EM) = pL t) ∧
        (∀ (x : SA) (y : SM),
          (mL ⟨nA x, Or.inl (nA x).property⟩ : P2) ≠ nM y) ∧
        (∀ (x : T) (y : source), (aPn x : P2) = nR y ↔
          ∃ t : I01, (x : P2) = q t ∧ (y : P2) = ((t : ℝ), -1)) ∧
        (∀ (z : T) (y : SC), (mR z : P2) = nC y ↔
          ∃ t : I01, (z : P2) = q2 t ∧ (y : EC) = pC t) ∧
        (∀ (x : T) (y : SC),
          (mR ⟨aPn x, Or.inl (aPn x).property⟩ : P2) ≠ nC y) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  have afm : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  obtain ⟨aec, bgp, iRu, cEF⟩ := cVw (-1)
  obtain ⟨aeB, bc3, iRv, cEG⟩ := cVw 1
  have gT0 : arm (-1) ⊆ bKc := fun _ hx ↦ Or.inr ⟨hx.1, Or.inl hx.2⟩
  have gT1 : arm 1 ⊆ bKc := fun _ hx ↦ Or.inr ⟨hx.1, Or.inr hx.2⟩
  have hdisjoint : Disjoint (arm (-1)) (arm 1) := by
    apply disjoint_left.mpr
    intro x hx hy
    have hneg : x.2 = -1 := hx.2
    have hpos : x.2 = 1 := hy.2
    linarith
  have rP (u : ℝ) : ((0, u) : P2) ≠ (1, u) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  have aa9 (positive : Bool) :
      e5 e (τ ∘ alternate (1 / 4) positive) source := by
    have hs := (iRw (1 / 4) positive).2
    have hcopy := hs
    obtain ⟨K, hK, hKs, _⟩ := hcopy
    have hr : fF (alternate (1 / 4) positive) K.space := by
      simpa only [hKs] using hs
    have hm : MapsTo (alternate (1 / 4) positive) K.space iG := by
      simpa only [hKs] using (b3q hb.le positive).2
    simpa only [hKs] using hτ.afH K hK hr hm
  have mQW (t : I01) : fA (pA t) =
      (τ ∘ alternate (1 / 4) false) (bc3 t) := by
    change fA (pA t) = τ (alternate (1 / 4) false (bc3 t))
    rw [cEG, (b7W hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  have iRx (t : I01) : (τ ∘ alternate (1 / 4) false) (bgp t) = fM (pL t) := by
    change τ (alternate (1 / 4) false (bgp t)) = fM (pL t)
    rw [cEF, (b7W hb (t : ℝ)).2.2.2.2.2.2.1]
    exact (hL t).symm
  obtain ⟨BA, BL, V1, D1, BM, nA, nL, q1, mL, nM, mQX,
      _, _, mQY, mQZ, mQ0, mQ1, hV1, aa4r, hq1, _, hBM,
      mQ2, mQ3, khW, mQ4,
      hnA, hnL, hmL, hnM, aa4s, jvS, mQ5, aa4t, aa4u,
      mQ6, hgA, hgL, hgM,
      mQ7, khX, aa4v⟩ :=
    q1N e lV hSA afm hSM hWA aeB aec hLM
      cVV gT1 gT0 fu1 hdisjoint.symm c5f (rP 1) c2i
      pA bc3 bgp pL hpA iRv iRu hpL
      cpD cMn (cEG 0) (cEG 1) (cEF 0) (cEF 1)
      dIR dIS hfA (aa9 false) hfM mQW iRx
  let QAML := (fun x : T ↦ (mL x : P2)) '' (Subtype.val ⁻¹' D1) ∪
    (fun x : SM ↦ (nM x : P2)) '' (Subtype.val ⁻¹' BM)
  have hRMB : RM ⊆ BM := by
    intro x hx
    exact (khW.symm.subset (dt8 hx)).resolve_left
      (fun hxl ↦ disjoint_left.mp hdisj hxl hx)
  obtain ⟨V, q, hV, hq, mQ8, hVeq⟩ :=
    aa4p nM hnM hRM (dt8.trans hSM.1) pR hpR ehz ehA
  have hVQ : V ⊆ QAML := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hVeq.subset hy
    exact Or.inr ⟨x, hRMB hx, rfl⟩
  have aa4y : (q 0 : P2) ≠ (q 1 : P2) := by
    intro h
    have h01 := congrArg (fun t : I01 ↦ (t : ℝ)) (q.injective (Subtype.ext h))
    norm_num at h01
  have iRy (t : I01) : mQX (q t) =
      (τ ∘ alternate (1 / 4) true) (bgp t) := by
    rw [mQ8, hgM]
    change fM (pR t) = τ (alternate (1 / 4) true (bgp t))
    rw [cEF, (b7W hb (t : ℝ)).2.2.2.2.1]
    exact hR t
  have iRz (t : I01) : (τ ∘ alternate (1 / 4) true) (bc3 t) = fC (pC t) := by
    change τ (alternate (1 / 4) true (bc3 t)) = fC (pC t)
    rw [cEG, (b7W hb (t : ℝ)).2.2.2.2.2.1]
    exact (hC t).symm
  obtain ⟨f8O, BR, V2, D, BC, aPn, nR, q2, mR, nC, g,
      _, _, mQ9, mRa, mRb, mRc, hV2, aa4z, hq2, _, hBC,
      mRd, mRe, mRf, mRg,
      iRA, hnR, hmR, hnC, aa4A, aa4B, mRh, iRB, aa4C,
      hg, mRi, hgR, hgC,
      him, hball, hpre⟩ :=
    q1N e lV khX afm hSC hV aec aeB hWC
      hVQ gT0 gT1 dIQ hdisjoint aa4y (rP (-1)) bnf
      q bgp bc3 pC hq iRu iRv hpC
      rfl rfl (cEF 0) (cEF 1) (cEG 0) (cEG 1)
      dIT czo mQ6 (aa9 true) hfC iRy iRz
  let k := fun x : T ↦ (mR ⟨aPn x, Or.inl (aPn x).property⟩ : P2)
  let jA := fun x : SA ↦ k ⟨mL ⟨nA x, Or.inl (nA x).property⟩,
    Or.inl (mL ⟨nA x, Or.inl (nA x).property⟩).property⟩
  let jL := fun x : source ↦ k ⟨mL ⟨nL x, Or.inr (nL x).property⟩,
    Or.inl (mL ⟨nL x, Or.inr (nL x).property⟩).property⟩
  let jM := fun x : SM ↦ k ⟨nM x, Or.inr (nM x).property⟩
  let jR := fun x : source ↦ (mR ⟨nR x, Or.inr (nR x).property⟩ : P2)
  have mRj (t : I01) :
      (⟨bgp t, afm.1 (gT0 (bgp t).property)⟩ : source) =
        ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (cEF t)
  have mRk (t : I01) :
      (⟨bc3 t, afm.1 (gT1 (bc3 t).property)⟩ : source) =
        ⟨((t : ℝ), 1), ⟨t.property, by norm_num⟩⟩ := Subtype.ext (cEG t)
  have q1O (x : SA) : g (jA x) = fA x :=
    (mRi _).trans (hgA x)
  have q1P (x : source) : g (jL x) = τ (alternate (1 / 4) false x) :=
    (mRi _).trans (hgL x)
  have q1Q (x : SM) : g (jM x) = fM x := (mRi _).trans (hgM x)
  refine ⟨D, BC, nA, nL, mL, nM, aPn, nR, mR, nC, g,
    hnA, hnL, hmL, hnM, iRA, hnR, hmR, hnC, hBC, mRf, mRg,
    ?_, ?_, ?_, ?_, hg, q1O, q1P, q1Q, hgR, hgC, ?_, hball, ?_, ?_⟩
  · intro t
    have h := aa4s t
    rw [mRk] at h
    exact congrArg (fun z : T ↦ k ⟨mL z, Or.inl (mL z).property⟩) (Subtype.ext h)
  · intro t
    have h := jvS t
      ⟨nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩,
        Or.inr (nL ⟨((t : ℝ), -1), ⟨t.property, by norm_num⟩⟩).property⟩
      ((hq1 t).trans (congrArg (fun z : source ↦ (nL z : P2)) (mRj t))).symm
    exact congrArg k (Subtype.ext h)
  · intro t
    have h := aa4A t
    have hx : (⟨q t, khX.1 (hVQ (q t).property)⟩ : T) =
        ⟨nM ⟨pR t, hSM.1 (dt8 (pR t).property)⟩,
          Or.inr (nM ⟨pR t, hSM.1 (dt8 (pR t).property)⟩).property⟩ :=
      Subtype.ext (mQ8 t)
    rw [hx, mRj] at h
    exact congrArg (fun z : T ↦ (mR z : P2)) (Subtype.ext h)
  · intro t
    apply aa4B t
    exact ((hq2 t).trans (congrArg (fun z : source ↦ (nR z : P2)) (mRk t))).symm
  · rw [mQ7] at him
    simpa only [image_image, Function.comp_def] using him
  · intro Z
    ext y
    constructor
    · intro hy
      rcases (hpre Z).subset hy with (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩
      · rcases (aa4v Z).subset ⟨x.property, hx⟩ with
          (⟨z, hz, hzx⟩ | ⟨z, hz, hzx⟩) | ⟨z, hz, hzx⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz, congrArg k (Subtype.ext hzx)⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, hz, congrArg k (Subtype.ext hzx)⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨z, hz, congrArg k (Subtype.ext hzx)⟩))
      · exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro ((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
          ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jA x) ∈ Z
        rwa [q1O]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jL x) ∈ Z
        rwa [q1P]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (jM x) ∈ Z
        rwa [q1Q]
      · refine ⟨Or.inl (mR _).property, ?_⟩
        change g (mR ⟨nR x, Or.inr (nR x).property⟩) ∈ Z
        rwa [hgR]
      · refine ⟨Or.inr (nC x).property, ?_⟩
        change g (nC x) ∈ Z
        rwa [hgC]
  · refine ⟨BA, BL, D1, f8O, BR, V1, V, V2, BM, q1, q, q2,
      aa4r, hq, aa4z, mQY, mQZ, mQ0, mQ1, hV1, ?_, mQ2, mQ3,
      khW, mQ4, hVeq, mQ8, mQ9, mRa, mRb, mRc,
      hV2, ?_, mRd, mRe, ?_, aa4t, aa4u, ?_, iRB, aa4C⟩
    · intro t
      exact (hq1 t).trans (congrArg (fun z : source ↦ (nL z : P2)) (mRj t))
    · intro t
      exact (hq2 t).trans (congrArg (fun z : source ↦ (nR z : P2)) (mRk t))
    · intro x y
      simpa only [cEG] using mQ5 x y
    · intro x y
      simpa only [cEF] using mRh x y
end PoincareMT.aY.dO.aef
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
structure c5c
    {EA EM EC X : Type*}
    [Qd EA] [Qe ℝ EA]
    [Qd EM] [Qe ℝ EM]
    [Qd EC] [Qe ℝ EC]
    (SA : Set EA) (SM : Set EM) (SC : Set EC) (a4V : Set P2)
    (pA : I01 → EA) (pL pR : I01 → EM) (pC : I01 → EC)
    (bgp bc3 : I01 → a4V)
    (fA : EA → X) (fL : P2 → X) (fM : EM → X) (fR : P2 → X) (fC : EC → X)
    (g : V2 → X) where
  nA : SA ≃ₜ TR
  nL : a4V ≃ₜ TL
  mL : T ≃ₜ TR
  nM : SM ≃ₜ TL
  aPn : T ≃ₜ TR
  nR : a4V ≃ₜ TL
  mR : T ≃ₜ TR
  nC : SC ≃ₜ TL
  H : D ≃ₜ T
  iRm : nA.f8
  mQI : nL.f8
  khM : mL.f8
  mQJ : nM.f8
  iRo : aPn.f8
  mQK : nR.f8
  gTU : mR.f8
  iRn : nC.f8
  mQF : H.f8
  eCV : ∀ t : I01, pR t ∈ SM
  gT3 : ∀ (x : SA) (y : a4V), (nA x : P2) = nL y ↔
    ∃! t : I01, (x : EA) = pA t ∧ y = bc3 t
  f8P : ∀ (x : T) (y : SM), (mL x : P2) = nM y ↔
    ∃! t : I01, (x : P2) = nL (bgp t) ∧ (y : EM) = pL t
  ehB : ∀ (x : T) (y : a4V), (aPn x : P2) = nR y ↔
    ∃! t : I01, (x : P2) = nM ⟨pR t, eCV t⟩ ∧ y = bgp t
  dYR : ∀ (x : T) (y : SC), (mR x : P2) = nC y ↔
    ∃! t : I01, (x : P2) = nR (bc3 t) ∧ (y : EC) = pC t
  fuX : ∀ x : SA, g (H.symm (aBs mR
    (aBs aPn (aBs mL (aBs nA x))))) = fA x
  q1T : ∀ x : a4V, g (H.symm (aBs mR
    (aBs aPn (aBs mL (a2i nL x))))) = fL x
  q1U : ∀ x : SM, g (H.symm (aBs mR
    (aBs aPn (a2i nM x)))) = fM x
  q1V : ∀ x : a4V, g (H.symm (aBs mR (a2i nR x))) = fR x
  iRp : ∀ x : SC, g (H.symm (a2i nC x)) = fC x
namespace c5c
variable {EA EM EC X : Type*}
  [Qd EA] [Qe ℝ EA]
  [Qd EM] [Qe ℝ EM]
  [Qd EC] [Qe ℝ EC]
  {SA : Set EA} {SM : Set EM} {SC : Set EC} {a4V : Set P2}
  {pA : I01 → EA} {pL pR : I01 → EM} {pC : I01 → EC}
  {bgp bc3 : I01 → a4V}
  {fA : EA → X} {fL : P2 → X} {fM : EM → X} {fR : P2 → X} {fC : EC → X}
  {g : V2 → X}
  (s : c5c SA SM SC a4V pA pL pR pC bgp bc3
    fA fL fM fR fC g)
def jA (x : SA) : V2 := s.H.symm (aBs s.mR
  (aBs s.aPn (aBs s.mL (aBs s.nA x))))
def jL (x : a4V) : V2 := s.H.symm (aBs s.mR
  (aBs s.aPn (aBs s.mL (a2i s.nL x))))
def jM (x : SM) : V2 := s.H.symm (aBs s.mR
  (aBs s.aPn (a2i s.nM x)))
def jR (x : a4V) : V2 := s.H.symm (aBs s.mR (a2i s.nR x))
def jC (x : SC) : V2 := s.H.symm (a2i s.nC x)
theorem embeddings : Topology.IsEmbedding s.jA ∧ Topology.IsEmbedding s.jL ∧
    Topology.IsEmbedding s.jM ∧ Topology.IsEmbedding s.jR ∧ Topology.IsEmbedding s.jC := by
  have h := Topology.IsEmbedding.subtypeVal.comp s.H.symm.isEmbedding
  exact ⟨(((h.comp (bh5 s.mR)).comp
    (bh5 s.aPn)).comp (bh5 s.mL)).comp
      (bh5 s.nA),
    (((h.comp (bh5 s.mR)).comp
    (bh5 s.aPn)).comp (bh5 s.mL)).comp
      (eCW s.nL),
    ((h.comp (bh5 s.mR)).comp
      (bh5 s.aPn)).comp (eCW s.nM),
    (h.comp (bh5 s.mR)).comp (eCW s.nR),
    h.comp (eCW s.nC)⟩
theorem cover : (((range s.jA ∪ range s.jL) ∪ range s.jM) ∪ range s.jR) ∪
    range s.jC = D := by
  ext y
  constructor
  · rintro ((((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;>
      exact (s.H.symm _).property
  · intro hy
    rcases eCX s.mR s.nC (s.H ⟨y, hy⟩) with ⟨z3, hz3⟩ | ⟨x, hx⟩
    · rcases eCX s.aPn s.nR z3 with ⟨z2, rfl⟩ | ⟨x, rfl⟩
      · rcases eCX s.mL s.nM z2 with ⟨z1, rfl⟩ | ⟨x, rfl⟩
        · rcases eCX s.nA s.nL z1 with ⟨x, rfl⟩ | ⟨x, rfl⟩
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, by
              simpa only [jA, Homeomorph.symm_apply_apply] using
                congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, by
              simpa only [jL, Homeomorph.symm_apply_apply] using
                congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x, by
            simpa only [jM, Homeomorph.symm_apply_apply] using
              congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩))
      · exact Or.inl (Or.inr ⟨x, by
          simpa only [jR, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz3⟩)
    · exact Or.inr ⟨x, by
        simpa only [jC, Homeomorph.symm_apply_apply] using
          congrArg (fun z : T ↦ (s.H.symm z : V2)) hx⟩
end c5c
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E]
  (K : SimplicialComplex ℝ E) [Finite K.faces]
theorem aa46
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (S : Finset K.vertices)
    (htree : (K.lJ.pZ.induce (S : Set K.vertices)).IsTree)
    (hcomp : (K.lJ.pZ.induce (S : Set K.vertices)ᶜ).IsTree) :
    ∃ D₀ D₁ Q : Set E, D₀ ∪ D₁ = K.space ∧ D₀ ∩ D₁ = Q ∧
      c8 (ℝ × ℝ) D₀ Q ∧ c8 (ℝ × ℝ) D₁ Q := by
  classical
  let : Fintype K.faces := Fintype.ofFinite K.faces
  let : Fintype K.vertices := (K.asy (Set.toFinite _)).fintype
  let T := Finset.univ \ S
  have hT : (T : Set K.vertices) = (S : Set K.vertices)ᶜ := by
    ext p
    change p ∈ (Finset.univ : Finset K.vertices) \ S ↔ p ∉ S
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  have hD₀ := K.kh5
    hpure k9 abz S htree
  have hD₁ := K.kh5
    hpure k9 abz T (by rw [hT]; exact hcomp)
  have lW : K.bez (T : Set K.vertices) =
      K.bez (S : Set K.vertices) := by
    simp only [bez, hT, compl_compl, inter_comm]
  refine ⟨K.aH1 (S : Set K.vertices), K.aH1 (S : Set K.vertices)ᶜ,
    K.bez (S : Set K.vertices), ?_, rfl, hD₀, ?_⟩
  · rw [← K.gUa, union_compl_self, K.mRx]
  · rw [lW] at hD₁
    simpa only [hT] using hD₁
end Geometry.SimplicialComplex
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
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
private theorem q1G {E : Type*} {W B U Q P : Set E}
    (hWB : W ∪ B = Q) (hWiB : W ∩ B = P)
    (hQ : Q = U ∪ W) (hWiU : W ∩ U = P) : B = U := by
  ext x
  have h1 := congrArg (fun A : Set E ↦ x ∈ A) hWB
  have h2 := congrArg (fun A : Set E ↦ x ∈ A) hWiB
  have h3 := congrArg (fun A : Set E ↦ x ∈ A) hQ
  have h4 := congrArg (fun A : Set E ↦ x ∈ A) hWiU
  simp only [mem_union, mem_inter_iff] at h1 h2 h3 h4
  tauto
theorem khP
    {E0 E1 Y X : Type*} {S0 Q0 W0 B0 P0 : Set E0} {S1 Q1 W1 B1 V1 P1 : Set E1}
    {f0 : E0 → X} {f1 : E1 → X} {g : Y → X} {T : Set Y} {Z : Set X}
    (j0 : S0 → Y) (j1 : S1 → Y)
    (cVU : W0 ⊆ S0) (c5e : W1 ⊆ S1)
    (dt7 : W0 ∪ B0 = Q0) (dIP : W1 ∪ B1 = Q1)
    (hi0 : W0 ∩ B0 = P0) (hi1 : W1 ∩ B1 = P1)
    (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (cpc : W0 ∩ f0 ⁻¹' Z = P0) (cLV : W1 ∩ f1 ⁻¹' Z = P1)
    (hdisj : W1 ∩ V1 = ∅)
    (hpre : T ∩ g ⁻¹' Z = j0 '' {x : S0 | f0 x ∈ Z} ∪
      j1 '' {x : S1 | f1 x ∈ Z}) :
    j0 '' (Subtype.val ⁻¹' B0) ∪ j1 '' (Subtype.val ⁻¹' B1) =
      (T ∩ g ⁻¹' Z) ∪ j1 '' (Subtype.val ⁻¹' V1) := by
  have hWi0 : W0 ∩ (S0 ∩ f0 ⁻¹' Z) = P0 := by
    rw [← cpc]
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, cVU h.1, h.2⟩⟩
  have hWi1 : W1 ∩ ((S1 ∩ f1 ⁻¹' Z) ∪ V1) = P1 := by
    rw [inter_union_distrib_left, hdisj, union_empty, ← cLV]
    ext x
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, c5e h.1, h.2⟩⟩
  rw [q1G dt7 hi0 hQ0 hWi0,
    q1G dIP hi1 hQ1 hWi1, hpre, preimage_union, image_union]
  have h0 : (Subtype.val ⁻¹' (S0 ∩ f0 ⁻¹' Z) : Set S0) =
      {x : S0 | f0 x ∈ Z} := by ext x; simp
  have h1 : (Subtype.val ⁻¹' (S1 ∩ f1 ⁻¹' Z) : Set S1) =
      {x : S1 | f1 x ∈ Z} := by ext x; simp
  rw [h0, h1, union_assoc]
section imQ
variable {E0 E1 F X ι : Type*}
  [Qd E0] [Qe ℝ E0] [FiniteDimensional ℝ E0]
  [Qd E1] [Qe ℝ E1] [FiniteDimensional ℝ E1]
  [Qd F] [Qe ℝ F] [FiniteDimensional ℝ F]
  [Qb X] (e : ι → Qa X F)
  (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
  {S0 Q0 W0 : Set E0} {S1 Q1 W1 : Set E1} {a0 b0 : E0} {a1 b1 : E1}
  (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
  (hW0 : c8 ℝ W0 {a0, b0}) (hW1 : c8 ℝ W1 {a1, b1})
  (bzj : W0 ⊆ Q0) (bNx : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
  (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
  (hp0 : p0.f8) (hp1 : p1.f8)
  (bBu : (p0 i0 : E0) = a0) (bvx : (p0 i1 : E0) = b0)
  (bwh : (p1 i0 : E1) = a1) (bGo : (p1 i1 : E1) = b1)
  {f0 : E0 → X} {f1 : E1 → X}
  (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
  (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t))
  (Z : Set X)
  (hQ0 : Q0 = (S0 ∩ f0 ⁻¹' Z) ∪ W0)
  (cpc : W0 ∩ f0 ⁻¹' Z = {a0, b0})
  (cLV : W1 ∩ f1 ⁻¹' Z = {a1, b1})
include lV hS0 hS1 hW0 hW1 bzj bNx hab0 hab1 hp0 hp1 bBu bvx
  bwh bGo hf0 hf1 hagree hQ0 cpc cLV
private theorem aa31
    {V1 : Set E1} (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (hdisj : W1 ∩ V1 = ∅) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X),
      n0.f8 ∧ n1.f8 ∧ p.f8 ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩ : P2) = p t) ∧
      e5 e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
      c8 P2 (TR ∪ TL) (((TR ∪ TL) ∩ g ⁻¹' Z) ∪
        (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1)) := by
  obtain ⟨B0, B1, n0, n1, p, g, hB0, hB1, dt7, dIP, hi0, hi1,
    hn0, hn1, hp, hpzero, dn8, cwT, cwU, hg, hg0, hg1, ax9, hball, hpre⟩ :=
    khQ e lV hS0 hS1 hW0 hW1 bzj bNx
      hab0 hab1 p0 p1 hp0 hp1 bBu bvx bwh bGo hf0 hf1 hagree
  have lW := khP (fun x : S0 ↦ (n0 x : P2))
    (fun x : S1 ↦ (n1 x : P2)) (bzj.trans hS0.1) (bNx.trans hS1.1)
    dt7 dIP hi0 hi1 hQ0 hQ1 cpc cLV hdisj (hpre Z)
  exact ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, dn8, cwT, cwU,
    hg, hg0, hg1, ax9, hpre, lW ▸ hball⟩
theorem q1H
    {V1 : Set E1} {c1 d1 : E1}
    (hV1 : c8 ℝ V1 {c1, d1}) (f8M : V1 ⊆ Q1)
    (hdisj : W1 ∩ V1 = ∅) (pV : I01 ≃ₜ V1) (hpV : pV.f8)
    (iRr : (pV i0 : E1) = c1) (iRs : (pV i1 : E1) = d1)
    (hQ1 : Q1 = ((S1 ∩ f1 ⁻¹' Z) ∪ V1) ∪ W1)
    (dGZ : V1 ∩ f1 ⁻¹' Z = {c1, d1}) :
    ∃ (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X)
      (V : Set P2) (q : I01 ≃ₜ V),
      n0.f8 ∧ n1.f8 ∧ p.f8 ∧
      (p i0 : P2) = (0, 1) ∧ (p i1 : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩ : P2) = p t) ∧
      e5 e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ U : Set X, (TR ∪ TL) ∩ g ⁻¹' U =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ U} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ U}) ∧
      c8 P2 (TR ∪ TL) (((TR ∪ TL) ∩ g ⁻¹' Z) ∪ V) ∧
      V = (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1) ∧
      c8 ℝ V {(q i0 : P2), (q i1 : P2)} ∧ q.f8 ∧
      (∀ t : I01, (q t : P2) = n1 ⟨pV t, hS1.1 (f8M (pV t).property)⟩) ∧
      V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} := by
  obtain ⟨n0, n1, p, g, hn0, hn1, hp, hpzero, dn8, cwT, cwU,
    hg, hg0, hg1, ax9, hpre, hball⟩ :=
    aa31 e lV hS0 hS1 hW0 hW1 bzj bNx hab0 hab1
      p0 p1 hp0 hp1 bBu bvx bwh bGo hf0 hf1 hagree Z hQ0 cpc cLV hQ1 hdisj
  let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' V1)
  obtain ⟨q, hq, abR⟩ :=
    mQM n1 hn1 hV1 (f8M.trans hS1.1) pV hpV
  have jVp : c8 ℝ V {(q i0 : P2), (q i1 : P2)} := by
    apply (aa2 (show (0 : ℝ) < 1 from zero_lt_one)).bnm
      (by intro x hx; rcases hx with rfl | hx; exact (q i0).property
          simpa only [mem_singleton_iff.mp hx] using (q i1).property) q.symm hq.symm
    intro x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (hx | hx)
      · left
        have heq : x = q i0 := Subtype.ext hx
        simp [heq]
      · right
        have heq : x = q i1 := Subtype.ext hx
        simp [heq]
    · rintro (hx | hx)
      · left
        have heq : q.symm x = i0 := Subtype.ext hx
        exact congrArg Subtype.val ((q.apply_symm_apply x).symm.trans (congrArg q heq))
      · right
        have heq : q.symm x = i1 := Subtype.ext hx
        exact congrArg Subtype.val ((q.apply_symm_apply x).symm.trans (congrArg q heq))
  have kS : V ∩ g ⁻¹' Z = {(q i0 : P2), (q i1 : P2)} := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hm : (x : E1) ∈ ({c1, d1} : Set E1) := by
        apply dGZ.subset
        exact ⟨hx, by simpa only [mem_preimage, hg1] using hy⟩
      rcases hm with hx0 | hx1
      · left
        rw [abR]
        exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hx0.trans iRr.symm))
      · right
        rw [mem_singleton_iff, abR]
        exact congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (hx1.trans iRs.symm))
    · intro hy
      have j6 (t : I01) (ht : (pV t : E1) ∈ ({c1, d1} : Set E1)) :
          (q t : P2) ∈ V ∩ g ⁻¹' Z := by
        refine ⟨(q t).property, ?_⟩
        change g (q t) ∈ Z
        rw [abR, hg1]
        exact (dGZ.symm.subset ht).2
      rcases hy with rfl | hy
      · exact j6 i0 (by simp [iRr])
      · rw [mem_singleton_iff] at hy
        subst y
        exact j6 i1 (by simp [iRs])
  exact ⟨n0, n1, p, g, V, q, hn0, hn1, hp, hpzero, dn8, cwT, cwU,
    hg, hg0, hg1, ax9, hpre, hball, rfl, jVp, hq, abR, kS⟩
end imQ
end PoincareMT.aY.dO
end
section
open Set Metric Geometry aDv
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "TE" => segment ℝ ((0, 1) : P2) (0, 0)
noncomputable def aa5n {X : Type*} [Qb X] (f : V2 → X)
    (hf : Qq f D) : Path (f ajf) (f ajf) where
  toFun t := f (acZ t)
  continuous_toFun := hf.comp_continuous
    (continuous_subtype_val.comp acZ.continuous)
    (fun t ↦ sphere_subset_closedBall (acZ t).property)
  source' := congrArg (fun x : Q ↦ f x) acZ.source
  target' := congrArg (fun x : Q ↦ f x) acZ.target
theorem aa5o
    {E0 E1 F X ι : Type*}
    [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace X] (e : ι → OpenPartialHomeomorph X F)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    {S0 Q0 W0 : Set E0} {S1 Q1 W1 : Set E1} {a0 b0 : E0} {a1 b1 : E1}
    (hS0 : c8 P2 S0 Q0) (hS1 : c8 P2 S1 Q1)
    (hW0 : c8 ℝ W0 {a0, b0}) (hW1 : c8 ℝ W1 {a1, b1})
    (bzj : W0 ⊆ Q0) (bNx : W1 ⊆ Q1) (hab0 : a0 ≠ b0) (hab1 : a1 ≠ b1)
    (p0 : I01 ≃ₜ W0) (p1 : I01 ≃ₜ W1)
    (hp0 : p0.f8) (hp1 : p1.f8)
    (bBu : (p0 (0 : unitInterval) : E0) = a0)
    (bvx : (p0 (1 : unitInterval) : E0) = b0)
    (bwh : (p1 (0 : unitInterval) : E1) = a1)
    (bGo : (p1 (1 : unitInterval) : E1) = b1)
    {f0 : E0 → X} {f1 : E1 → X}
    (hf0 : e5 e f0 S0) (hf1 : e5 e f1 S1)
    (hagree : ∀ t : I01, f0 (p0 t) = f1 (p1 t)) :
    ∃ (B0 : Set E0) (B1 : Set E1) (c5j : B0 ⊆ S0) (c5k : B1 ⊆ S1)
      (n0 : S0 ≃ₜ TR) (n1 : S1 ≃ₜ TL) (p : I01 ≃ₜ TE) (g : P2 → X)
      (q0 : I01 ≃ₜ B0) (q1 : I01 ≃ₜ B1) (d : V2 → P2),
      let U := (fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)
      let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
      c8 ℝ B0 {a0, b0} ∧ c8 ℝ B1 {a1, b1} ∧
      W0 ∪ B0 = Q0 ∧ W1 ∪ B1 = Q1 ∧
      W0 ∩ B0 = {a0, b0} ∧ W1 ∩ B1 = {a1, b1} ∧
      n0.f8 ∧ n1.f8 ∧ p.f8 ∧
      (p (0 : unitInterval) : P2) = (0, 1) ∧
      (p (1 : unitInterval) : P2) = (0, 0) ∧
      (∀ t : I01, (n0 ⟨p0 t, hS0.1 (bzj (p0 t).property)⟩ : P2) = p t) ∧
      (∀ t : I01, (n1 ⟨p1 t, hS1.1 (bNx (p1 t).property)⟩ : P2) = p t) ∧
      q0.f8 ∧ q1.f8 ∧
      (q0 (0 : unitInterval) : E0) = a0 ∧ (q0 (1 : unitInterval) : E0) = b0 ∧
      (q1 (0 : unitInterval) : E1) = a1 ∧ (q1 (1 : unitInterval) : E1) = b1 ∧
      U ∩ V = {(0, 1), (0, 0)} ∧ c8 P2 (TR ∪ TL) (U ∪ V) ∧
      e5 e g (TR ∪ TL) ∧
      (∀ x : S0, g (n0 x) = f0 x) ∧ (∀ x : S1, g (n1 x) = f1 x) ∧
      g '' (TR ∪ TL) = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ Z : Set X, (TR ∪ TL) ∩ g ⁻¹' Z =
        (fun x : S0 ↦ (n0 x : P2)) '' {x : S0 | f0 x ∈ Z} ∪
        (fun x : S1 ↦ (n1 x : P2)) '' {x : S1 | f1 x ∈ Z}) ∧
      fF d D ∧ Topology.IsEmbedding (fun x : D ↦ d x) ∧
      d '' D = TR ∪ TL ∧ (∀ x : D, d x ∈ U ∪ V ↔ (x : V2) ∈ Q) ∧
      (∀ t : I01, d (acZ (bNm false t)) =
        n0 ⟨q0 t, c5j (q0 t).property⟩) ∧
      (∀ t : I01, d (acZ (bNm true t)) =
        n1 ⟨q1 t, c5k (q1 t).property⟩) ∧
      e5 e (g ∘ d) D ∧
      (g ∘ d) '' D = f0 '' S0 ∪ f1 '' S1 ∧
      (∀ t : I01, (g ∘ d) (acZ (bNm false t)) = f0 (q0 t)) ∧
      (∀ t : I01, (g ∘ d) (acZ (bNm true t)) = f1 (q1 t)) ∧
      ∃ (r0 r1 : Path (f0 a0) (f0 b0)) (hcont : ContinuousOn (g ∘ d) D)
        (hbase : (g ∘ d) ajf = f0 a0),
        (∀ t : I01, r0 t = f0 (q0 t)) ∧ (∀ t : I01, r1 t = f1 (q1 t)) ∧
        (aa5n (g ∘ d) hcont).cast hbase.symm hbase.symm =
          r0.trans r1.symm := by
  obtain ⟨B0, B1, n0, n1, p, g, hB0, hB1, dt7, dIP, hi0, hi1,
    hn0, hn1, hp, hpzero, dn8, cwT, cwU, hg, hg0, hg1, ax9, hball, hpre⟩ :=
    khQ e lV hS0 hS1 hW0 hW1 bzj bNx
      hab0 hab1 p0 p1 hp0 hp1 bBu bvx bwh bGo hf0 hf1 hagree
  have c5j : B0 ⊆ S0 := (subset_union_right.trans dt7.subset).trans hS0.1
  have c5k : B1 ⊆ S1 := (subset_union_right.trans dIP.subset).trans hS1.1
  obtain ⟨q0, hq0, dg6, cEI⟩ := hB0.aDH hab0
  obtain ⟨q1, hq1, eC1, dX7⟩ := hB1.aDH hab1
  let U := (fun x : S0 ↦ (n0 x : P2)) '' (Subtype.val ⁻¹' B0)
  let V := (fun x : S1 ↦ (n1 x : P2)) '' (Subtype.val ⁻¹' B1)
  obtain ⟨v0, hv0, mRD⟩ := mQM n0 hn0 hB0 c5j q0 hq0
  obtain ⟨v1, hv1, mRE⟩ := mQM n1 hn1 hB1 c5k q1 hq1
  have hinter : U ∩ V = {(0, 1), (0, 0)} := by
    have h := aa5p (bzj.trans hS0.1)
      (bNx.trans hS1.1) c5j c5k hi0 hi1 n0 n1 p0 p1 p
      bBu bvx bwh bGo cwT cwU
    simpa only [hpzero, dn8] using h
  have hv00 : (v0 (0 : unitInterval) : P2) = (0, 1) := by
    calc
      _ = (n0 ⟨q0 0, c5j (q0 0).property⟩ : P2) := mRD 0
      _ = (n0 ⟨p0 0, hS0.1 (bzj (p0 0).property)⟩ : P2) :=
        congrArg (fun x : S0 ↦ (n0 x : P2)) (Subtype.ext (dg6.trans bBu.symm))
      _ = (0, 1) := (cwT 0).trans hpzero
  have hv01 : (v0 (1 : unitInterval) : P2) = (0, 0) := by
    calc
      _ = (n0 ⟨q0 1, c5j (q0 1).property⟩ : P2) := mRD 1
      _ = (n0 ⟨p0 1, hS0.1 (bzj (p0 1).property)⟩ : P2) :=
        congrArg (fun x : S0 ↦ (n0 x : P2)) (Subtype.ext (cEI.trans bvx.symm))
      _ = (0, 0) := (cwT 1).trans dn8
  have hv10 : (v1 (0 : unitInterval) : P2) = (0, 1) := by
    calc
      _ = (n1 ⟨q1 0, c5k (q1 0).property⟩ : P2) := mRE 0
      _ = (n1 ⟨p1 0, hS1.1 (bNx (p1 0).property)⟩ : P2) :=
        congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (eC1.trans bwh.symm))
      _ = (0, 1) := (cwU 0).trans hpzero
  have hv11 : (v1 (1 : unitInterval) : P2) = (0, 0) := by
    calc
      _ = (n1 ⟨q1 1, c5k (q1 1).property⟩ : P2) := mRE 1
      _ = (n1 ⟨p1 1, hS1.1 (bNx (p1 1).property)⟩ : P2) :=
        congrArg (fun x : S1 ↦ (n1 x : P2)) (Subtype.ext (dX7.trans bGo.symm))
      _ = (0, 0) := (cwU 1).trans dn8
  obtain ⟨H, d, hH, hd, mRF, fLG, hdH, hdiff, hd0, hd1, _⟩ :=
    mJZ hball (by norm_num) hinter
      v0 v1 hv0 hv1 hv00 hv01 hv10 hv11
  have cGw (t : I01) : d (acZ (bNm false t)) =
      n0 ⟨q0 t, c5j (q0 t).property⟩ := (hd0 t).trans (mRD t)
  have hd1' (t : I01) : d (acZ (bNm true t)) =
      n1 ⟨q1 t, c5k (q1 t).property⟩ := (hd1 t).trans (mRE t)
  obtain ⟨hgd, mNZ⟩ := aa4D e hg hd fLG
  have mRG (t : I01) :
      (g ∘ d) (acZ (bNm false t)) = f0 (q0 t) := by
    change g (d _) = _
    rw [cGw]
    exact hg0 _
  have q2l (t : I01) :
      (g ∘ d) (acZ (bNm true t)) = f1 (q1 t) := by
    change g (d _) = _
    rw [hd1']
    exact hg1 _
  have ha : f0 a0 = f1 a1 := by simpa only [bBu, bwh] using hagree 0
  have hb : f0 b0 = f1 b1 := by simpa only [bvx, bGo] using hagree 1
  let r0 : Path (f0 a0) (f0 b0) :=
    { toFun := fun t ↦ f0 (q0 t)
      continuous_toFun := hf0.continuousOn.comp_continuous
        (continuous_subtype_val.comp q0.continuous) (fun t ↦ c5j (q0 t).property)
      source' := congrArg f0 dg6
      target' := congrArg f0 cEI }
  let r1 : Path (f0 a0) (f0 b0) :=
    { toFun := fun t ↦ f1 (q1 t)
      continuous_toFun := hf1.continuousOn.comp_continuous
        (continuous_subtype_val.comp q1.continuous) (fun t ↦ c5k (q1 t).property)
      source' := (congrArg f1 eC1).trans ha.symm
      target' := (congrArg f1 dX7).trans hb.symm }
  have hbase : (g ∘ d) ajf = f0 a0 := by
    have heq : acZ (bNm false 0) = ajf :=
      Subtype.ext (gSt false)
    simpa only [heq] using (mRG 0).trans (congrArg f0 dg6)
  refine ⟨B0, B1, c5j, c5k, n0, n1, p, g, q0, q1, d,
    hB0, hB1, dt7, dIP, hi0, hi1, hn0, hn1, hp, hpzero, dn8, cwT, cwU,
    hq0, hq1, dg6, cEI, eC1, dX7, hinter, hball, hg, hg0, hg1, ax9, hpre,
    hd, mRF, fLG, hdiff, cGw, hd1', hgd, mNZ.trans ax9, mRG, q2l,
    r0, r1, hgd.continuousOn, hbase, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  apply Path.ext
  funext t
  change (g ∘ d) (acZ t) = (r0.trans r1.symm) t
  rw [Path.trans_apply]
  split_ifs with ht
  · let s : I01 := ⟨2 * (t : ℝ), ⟨by linarith [t.property.1], by linarith⟩⟩
    have hs : bNm false s = t := by
      apply Subtype.ext
      change (2 * (t : ℝ)) / 2 = (t : ℝ)
      ring
    change (g ∘ d) (acZ t) = f0 (q0 s)
    rw [← hs]
    exact mRG s
  · let s : I01 := ⟨1 - (2 * (t : ℝ) - 1),
      ⟨by linarith [t.property.2], by linarith⟩⟩
    have hs : bNm true s = t := by
      apply Subtype.ext
      change 1 - (1 - (2 * (t : ℝ) - 1)) / 2 = (t : ℝ)
      ring
    change (g ∘ d) (acZ t) = f1 (q1 s)
    rw [← hs]
    exact q2l s
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
private theorem aa4I
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {D R A Q : Set E} (hD : c8 P2 D R)
    (hA : c8 P2 A Q) (hDA : D ⊆ A) : D ∩ Q ⊆ R := by
  obtain ⟨_, B, _, _, _, H, hH, hHQ⟩ := hA
  obtain ⟨f, hf, hHf⟩ := hH
  have hfi : InjOn f A := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (H.injective (Subtype.ext
      ((hHf ⟨x, hx⟩).trans (hxy.trans (hHf ⟨y, hy⟩).symm))))
  have himage := hD.aqT hf hDA hfi
  have cQM : f '' D ⊆ B := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hHf ⟨x, hDA hx⟩]
    exact (H ⟨x, hDA hx⟩).property
  intro x hx
  by_contra hxR
  have hxnot : f x ∉ f '' R := by
    rintro ⟨y, hy, hyx⟩
    exact hxR ((hfi (hDA (hD.1 hy)) (hDA hx.1) hyx) ▸ hy)
  have aga : f x ∈ interior B := interior_mono cQM
    ((himage.aYn rfl).superset
      ⟨mem_image_of_mem f hx.1, hxnot⟩)
  have ag8 := (hHQ ⟨x, hDA hx.1⟩).mp hx.2
  rw [hHf] at ag8
  exact ag8.2 aga
private theorem q1W
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {A Q : Set E} (hA : c8 P2 A Q) (c : P2 → E)
    (apZ : fF c source) (hci : InjOn c source)
    (hcenter : c '' arm 0 ⊆ Q) : ¬ c '' source ⊆ A := by
  intro hsub
  have aa9 : c8 P2 source bKc :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 (show (-1 : ℝ) < 1 by norm_num))
  have himage := aa9.image apZ hci
  have hx : ((1 / 2, 0) : P2) ∈ source := by norm_num [source]
  have cm1 : ((1 / 2, 0) : P2) ∈ arm 0 := by norm_num [arm]
  have hxr := aa4I himage hA hsub
    ⟨mem_image_of_mem c hx, hcenter (mem_image_of_mem c cm1)⟩
  obtain ⟨y, hy, heq⟩ := hxr
  have hyx := hci (aa9.1 hy) hx heq
  rw [hyx] at hy
  norm_num [bKc] at hy
theorem mRl
    {E : Type*} [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {A B QA QB : Set E}
    (hA : c8 P2 A QA) (hB : c8 P2 B QB)
    (c : P2 → E) (apZ : fF c source) (hci : InjOn c source)
    (dtA : c '' source ⊆ A ∪ B) (hinter : A ∩ B = c '' arm 0)
    (eda : c '' arm 0 ⊆ QA) (dnT : c '' arm 0 ⊆ QB) :
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ A ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ B) ∨
    (c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ B ∧
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ A) := by
  let L := Icc (0 : ℝ) 1 ×ˢ Ico (-1 : ℝ) 0
  let U := Icc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hLS : L ⊆ source := fun _ hx => ⟨hx.1, hx.2.1, le_trans hx.2.2.le (by norm_num)⟩
  have hUS : U ⊆ source := fun _ hx => ⟨hx.1, le_trans (by norm_num) hx.2.1.le, hx.2.2⟩
  have cVl : arm 0 ⊆ source := by
    rintro x ⟨hx, hx0⟩
    exact ⟨hx, by change x.2 = 0 at hx0; rw [hx0]; norm_num⟩
  have mJb : Disjoint (c '' L) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (cVl hy) (hLS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_lt hx.2.2) hx0
  have eeC : Disjoint (c '' U) (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    have hxy := hci (cVl hy) (hUS hx) heq
    have hx0 : x.2 = 0 := hxy ▸ hy.2
    exact (ne_of_gt hx.2.1) hx0
  have efw := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ico (-1 : ℝ) 0)).isPreconnected.image
      c (apZ.continuousOn.mono hLS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hLS).trans dtA) hinter mJb
  have iOG := bUP
    (((convex_Icc (0 : ℝ) 1).prod (convex_Ioc (0 : ℝ) 1)).isPreconnected.image
      c (apZ.continuousOn.mono hUS)) hA.isCompact.isClosed hB.isCompact.isClosed
      ((image_mono hUS).trans dtA) hinter eeC
  have oL {T : Set E} (hL : c '' L ⊆ T) (hU : c '' U ⊆ T)
      (hC : c '' arm 0 ⊆ T) : c '' source ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases lt_trichotomy x.2 0 with hneg | hzero | hpos
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have cok {T : Set E} (hL : c '' L ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.2.eq_or_lt with hzero | hneg
    · exact hC ⟨x, ⟨hx.1, hzero⟩, rfl⟩
    · exact hL ⟨x, ⟨hx.1, hx.2.1, hneg⟩, rfl⟩
  have dVP {T : Set E} (hU : c '' U ⊆ T) (hC : c '' arm 0 ⊆ T) :
      c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    rcases hx.2.1.eq_or_lt with hzero | hpos
    · exact hC ⟨x, ⟨hx.1, hzero.symm⟩, rfl⟩
    · exact hU ⟨x, ⟨hx.1, hpos, hx.2.2⟩, rfl⟩
  have hCA := eda.trans hA.1
  have hCB := dnT.trans hB.1
  rcases efw with hLA | hLB <;> rcases iOG with hUA | hUB
  · exact False.elim (q1W hA c apZ hci
      eda (oL hLA hUA hCA))
  · exact Or.inl ⟨cok hLA hCA, dVP hUB hCB⟩
  · exact Or.inr ⟨cok hLB hCB, dVP hUA hCA⟩
  · exact False.elim (q1W hB c apZ hci
      dnT (oL hLB hUB hCB))
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
def aow (positive : Bool) : Set P2 :=
  Icc (0 : ℝ) 1 ×ˢ if positive then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0
def adl (positive : Bool) : ℝ := if positive then 1 else -1
theorem bNo (positive : Bool) : aow positive ⊆ source := by
  cases positive with
  | false => exact fun x hx => ⟨hx.1, hx.2.1, hx.2.2.trans (by norm_num)⟩
  | true => exact fun x hx => ⟨hx.1, le_trans (by norm_num) hx.2.1, hx.2.2⟩
theorem cVX (positive : Bool) : arm 0 ⊆ aow positive := by
  intro x hx
  have hx0 : x.2 = 0 := hx.2
  cases positive <;> exact ⟨hx.1, by rw [hx0]; norm_num⟩
theorem q2j (positive : Bool) : adl positive ≠ 0 := by
  cases positive <;> norm_num [adl]
theorem mRN (positive : Bool) :
    aow positive ∪ aow (!positive) = source := by
  have ahM : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 1 :=
    Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  cases positive with
  | false =>
      change (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ∪
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = _
      rw [← prod_union, ahM]
      rfl
  | true =>
      change (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∪
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) = _
      rw [union_comm, ← prod_union, ahM]
      rfl
theorem b7L (positive : Bool) :
    arm (adl positive) ⊆ source := by
  intro x hx
  have aa66 : x.2 = adl positive := hx.2
  refine ⟨hx.1, ?_⟩
  rw [aa66]
  cases positive <;> norm_num [adl]
theorem eC6
    {E : Type*} (c : P2 → E) (hci : InjOn c source) (positive : Bool) :
    Disjoint (c '' arm 0) (c '' arm (adl positive)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hxS := bNo false (cVX false hx)
  have heq := hci (b7L positive hy) hxS hyx
  have dMk : y.2 = adl positive := hy.2
  have hx0 : x.2 = 0 := hx.2
  exact q2j positive
    (dMk.symm.trans ((congrArg Prod.snd heq).trans hx0))
private theorem q2X
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (lo hi far : ℝ) (hlohi : lo < hi) (hlo : -1 ≤ lo) (hhi : hi ≤ 1)
    (hpair : ({lo, hi} : Set ℝ) = {0, far}) (mR8 : far ≠ 0)
    {A QA Q : Set E} (c : P2 → E)
    (apZ : fF c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (cm5 : c '' (Icc (0 : ℝ) 1 ×ˢ Icc lo hi) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc lo hi)
    let W := c '' arm far
    ∃ U : Set E,
      c8 P2 H (U ∪ W) ∧
      c8 ℝ U {c (0, far), c (1, far)} ∧ U ⊆ QA ∧
      c8 ℝ W {c (0, far), c (1, far)} ∧ c (0, far) ≠ c (1, far) ∧
      W \ {c (0, far), c (1, far)} ⊆ A \ QA := by
  let D := Icc (0 : ℝ) 1 ×ˢ Icc lo hi
  let R := ({0, 1} : Set ℝ) ×ˢ Icc lo hi ∪
    Icc (0 : ℝ) 1 ×ˢ {lo, hi}
  have hD : c8 P2 D R :=
    (aa2 (show (0 : ℝ) < 1 by norm_num)).prod
      (aa2 hlohi)
  have hDS : D ⊆ source := fun x hx => ⟨hx.1, hlo.trans hx.2.1, hx.2.2.trans hhi⟩
  have acH : c8 ℝ (arm far) {(0, far), (1, far)} :=
    (cVw far).1
  have q2Y : arm far ⊆ R := by
    intro x hx
    refine Or.inr ⟨hx.1, ?_⟩
    rw [hpair]
    exact Or.inr hx.2
  have kio := q2Y.trans hD.1
  have rP : ((0, far) : P2) ≠ (1, far) := by
    intro h
    have h01 : (0 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at h01
  obtain ⟨U, hU, mR9, aa67⟩ := hD.bG2 acH q2Y rP
  have hUD : U ⊆ D := (subset_union_right.trans mR9.subset).trans hD.1
  have kF : c8 P2 (c '' D) (c '' U ∪ c '' arm far) := by
    have h := hD.aqT apZ hDS hci
    rw [← mR9, image_union, union_comm] at h
    exact h
  have b7a : c8 ℝ (c '' U) {c (0, far), c (1, far)} := by
    simpa only [image_pair] using hU.aqT apZ (hUD.trans hDS) hci
  have cCD : c8 ℝ (c '' arm far) {c (0, far), c (1, far)} := by
    simpa only [image_pair] using acH.aqT apZ (kio.trans hDS) hci
  have f80 : c '' U ⊆ QA := by
    rintro y ⟨x, hxU, rfl⟩
    rw [hQA]
    have hxD := hUD hxU
    have hxR : x ∈ R := mR9.subset (Or.inr hxU)
    have mSa (ht : x.1 = 0 ∨ x.1 = 1) : c x ∈ (A ∩ Q) ∪ c '' arm 0 :=
      Or.inl ⟨cm5 ⟨x, hxD, rfl⟩, (hcQ x (hDS hxD)).mpr ht⟩
    rcases hxR with ⟨ht, _⟩ | ⟨ht, hu⟩
    · exact mSa ht
    · rw [hpair] at hu
      rcases hu with hzero | aa68
      · exact Or.inr ⟨x, ⟨ht, hzero⟩, rfl⟩
      · have b29 := aa67.subset ⟨⟨ht, aa68⟩, hxU⟩
        rcases b29 with hx | hx
        · exact mSa (Or.inl (congrArg Prod.fst hx))
        · exact mSa (Or.inr (congrArg Prod.fst hx))
  have aa69 : c (0, far) ≠ c (1, far) := by
    intro h
    exact rP (hci (hDS (kio (acH.1 (by simp))))
      (hDS (kio (acH.1 (by simp)))) h)
  have kZ : (c '' arm far) \ {c (0, far), c (1, far)} ⊆ A \ QA := by
    rintro y ⟨⟨x, hx, rfl⟩, hnot⟩
    have hxD := kio hx
    refine ⟨cm5 ⟨x, hxD, rfl⟩, ?_⟩
    rw [hQA]
    rintro (⟨_, hxQ⟩ | ⟨z, hz, hzx⟩)
    · rcases (hcQ x (hDS hxD)).mp hxQ with ht | ht
      · have heq : x = (0, far) := Prod.ext ht hx.2
        exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, true_or])
      · have heq : x = (1, far) := Prod.ext ht hx.2
        exact hnot (by simp only [heq, mem_insert_iff, mem_singleton_iff, or_true])
    · have hz0 : z.2 = 0 := hz.2
      have hzS : z ∈ source := ⟨hz.1, by rw [hz0]; norm_num⟩
      have bcz := hci hzS (hDS hxD) hzx
      have amE : x.2 = 0 := bcz ▸ hz.2
      exact mR8 (hx.2.symm.trans amE)
  exact ⟨c '' U, kF, b7a, f80, cCD, aa69, kZ⟩
theorem kh9
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (c : P2 → E) (positive : Bool)
    (apZ : fF c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (cm5 : c '' aow positive ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' aow positive
    let W := c '' arm (adl positive)
    ∃ U : Set E,
      c8 P2 H (U ∪ W) ∧
      c8 ℝ U {c (0, adl positive), c (1, adl positive)} ∧
      U ⊆ QA ∧
      c8 ℝ W {c (0, adl positive), c (1, adl positive)} ∧
      c (0, adl positive) ≠ c (1, adl positive) ∧
      W \ {c (0, adl positive), c (1, adl positive)} ⊆ A \ QA := by
  cases positive with
  | false =>
      exact q2X (-1) 0 (-1) (by norm_num)
        le_rfl (by norm_num) (by rw [pair_comm]) (by norm_num)
        c apZ hci hcQ cm5 hQA
  | true =>
      exact q2X 0 1 1 (by norm_num)
        (by norm_num) le_rfl rfl one_ne_zero c apZ hci hcQ cm5 hQA
theorem aa7a
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : c8 P2 A QA) (c : P2 → E)
    (apZ : fF c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (cm5 : c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 0)
    let W := c '' arm (-1)
    ∃ V : Set E,
      c8 ℝ V {c (0, -1), c (1, -1)} ∧
      c8 P2 (A \ (H \ W)) (W ∪ V) ∧
      H ∪ (A \ (H \ W)) = A ∧ H ∩ (A \ (H \ W)) = W ∧
      (A \ (H \ W)) ∩ QA = V := by
  obtain ⟨U, hH, hU, f80, hW, rP, kZ⟩ :=
    kh9 c false apZ hci hcQ cm5 hQA
  obtain ⟨V, hV, _, _, hcomp, hcover, hinter, _, kS⟩ :=
    hA.dua hH cm5 hU f80 hW rP kZ
  exact ⟨V, hV, hcomp, hcover, hinter, kS⟩
theorem q2Z
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : c8 P2 A QA) (c : P2 → E)
    (apZ : fF c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (cm5 : c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    let W := c '' arm 1
    ∃ V : Set E,
      c8 ℝ V {c (0, 1), c (1, 1)} ∧
      c8 P2 (A \ (H \ W)) (W ∪ V) ∧
      H ∪ (A \ (H \ W)) = A ∧ H ∩ (A \ (H \ W)) = W ∧
      (A \ (H \ W)) ∩ QA = V := by
  obtain ⟨U, hH, hU, f80, hW, rP, kZ⟩ :=
    kh9 c true apZ hci hcQ cm5 hQA
  obtain ⟨V, hV, _, _, hcomp, hcover, hinter, _, kS⟩ :=
    hA.dua hH cm5 hU f80 hW rP kZ
  exact ⟨V, hV, hcomp, hcover, hinter, kS⟩
theorem kic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A QA Q : Set E} (hA : c8 P2 A QA) (c : P2 → E) (positive : Bool)
    (apZ : fF c source) (hci : InjOn c source)
    (hcQ : ∀ x ∈ source, c x ∈ Q ↔ x.1 = 0 ∨ x.1 = 1)
    (cm5 : c '' aow positive ⊆ A)
    (hQA : QA = (A ∩ Q) ∪ c '' arm 0) :
    let H := c '' aow positive
    let W := c '' arm (adl positive)
    let C := A \ (H \ W)
    c8 P2 C ((C ∩ Q) ∪ W) ∧ H ∪ C = A ∧ H ∩ C = W ∧
      Disjoint C (c '' arm 0) ∧
      c8 ℝ W {c (0, adl positive), c (1, adl positive)} := by
  let H := c '' aow positive
  let W := c '' arm (adl positive)
  let C := A \ (H \ W)
  obtain ⟨U, hH, hU, f80, hW, rP, kZ⟩ :=
    kh9 c positive apZ hci hcQ cm5 hQA
  obtain ⟨V, _, _, _, hcomp, hcover, hinter, _, kS⟩ :=
    hA.dua hH cm5 hU f80 hW rP kZ
  have dYT : Disjoint C (c '' arm 0) := by
    apply Set.disjoint_left.mpr
    intro x hxC cm1
    apply hxC.2
    refine ⟨(image_mono (cVX positive)) cm1, ?_⟩
    exact fun hxW => Set.disjoint_left.mp (eC6 c hci positive) cm1 hxW
  have hV : V = C ∩ Q := by
    rw [← kS, hQA]
    ext x
    constructor
    · rintro ⟨hxC, ⟨_, hxQ⟩ | cm1⟩
      · exact ⟨hxC, hxQ⟩
      · exact False.elim (Set.disjoint_left.mp dYT hxC cm1)
    · rintro ⟨hxC, hxQ⟩
      exact ⟨hxC, Or.inl ⟨hxC.1, hxQ⟩⟩
  refine ⟨?_, hcover, hinter, dYT, hW⟩
  simpa only [hV, union_comm] using hcomp
end PoincareMT.aY.dO.aef
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E)
theorem aa5m
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    {n : ℕ} (P : Polygon E (n + 3)) (hPK : P.boundary ℝ ⊆ K.space) :
    ∃ p : K.space, (p : E) ∉ P.boundary ℝ := by
  classical
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp (hPK (P.aWK 0))
  obtain ⟨t, ht, _, hcard⟩ := hpure s hs
  by_contra h
  have hsub : K.space ⊆ P.boundary ℝ := by
    intro x hx
    by_contra hn
    exact h ⟨⟨x, hx⟩, hn⟩
  have hcover : convexHull ℝ (t : Set E) ⊆
      ⋃ i : Fin (n + 3), (affineSpan ℝ (P.aq4 i : Set E) : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub (K.convexHull_subset_space ht hx))
    refine mem_iUnion.mpr ⟨i, convexHull_subset_affineSpan _ ?_⟩
    rwa [P.brM] at hi
  have hne : (convexHull ℝ (t : Set E)).Nonempty :=
    (K.nonempty_of_mem_faces ht).to_set.mono (subset_convexHull ℝ _)
  obtain ⟨i, hi⟩ :=
    (convex_convexHull ℝ (t : Set E)).f6F hne
      (fun i : Fin (n + 3) => affineSpan ℝ (P.aq4 i : Set E)) hcover
  have hle := (K.indep ht).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans hi)
  have htwo : (P.aq4 i).card ≤ 2 := by
    calc
      (P.aq4 i).card ≤ ({P (finRotate (n + 3) i)} : Finset E).card + 1 :=
        Finset.card_insert_le _ _
      _ = 2 := by simp
  omega
theorem aa3z
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3)
    (e : K.space ≃ₜ frontier (aoI.aqr 1)) (he : e.f8)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hPK : P.boundary ℝ ⊆ K.space) :
    ∃ b c : Set E, c8 (ℝ × ℝ) b (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) c (P.boundary ℝ) ∧ b ∪ c = K.space ∧
      b ∩ c = P.boundary ℝ := by
  obtain ⟨p, hp⟩ := K.aa5m hpure P hPK
  have hcv : Convex ℝ (aoI.aqr 1) := by
    rw [aoI.cMe]
    simp only [ofPred_forall]
    exact convex_iInter fun i => (convex_Iic 0).affine_preimage
      (aoI.ci2 1 i)
  obtain ⟨b, c, hb, hc, hu, hi, _⟩ := he.mRC
    (aoI.cMf (Or.inl rfl)) hcv
    (aoI.c43 (Or.inl rfl))
    (by simp [Module.finrank_prod]) P hP hinj hPK p hp
  exact ⟨b, c, hb, hc, hu, hi⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
structure dgZ
    {EA EC X : Type*}
    [Qd EA] [Qe ℝ EA]
    [Qd EC] [Qe ℝ EC]
    (SA : Set EA) (SC : Set EC) (a4V : Set P2)
    (pA : I01 → EA) (pC : I01 → EC) (bgp bc3 : I01 → a4V)
    (fA : EA → X) (fS : P2 → X) (fC : EC → X) (g : V2 → X) where
  nA : SA ≃ₜ TR
  nS : a4V ≃ₜ TL
  m : T ≃ₜ TR
  nC : SC ≃ₜ TL
  H : D ≃ₜ T
  iRm : nA.f8
  aa3O : nS.f8
  pl_m : m.f8
  iRn : nC.f8
  mQF : H.f8
  q2m : ∀ (x : SA) (y : a4V), (nA x : P2) = nS y ↔
    ∃! t : I01, (x : EA) = pA t ∧ y = bgp t
  dYR : ∀ (x : T) (y : SC), (m x : P2) = nC y ↔
    ∃! t : I01, (x : P2) = nS (bc3 t) ∧ (y : EC) = pC t
  fuX : ∀ x : SA, g (H.symm (aBs m (aBs nA x))) = fA x
  q2K : ∀ x : a4V, g (H.symm (aBs m (a2i nS x))) = fS x
  iRp : ∀ x : SC, g (H.symm (a2i nC x)) = fC x
namespace dgZ
variable {EA EC X : Type*}
  [Qd EA] [Qe ℝ EA]
  [Qd EC] [Qe ℝ EC]
  {SA : Set EA} {SC : Set EC} {a4V : Set P2}
  {pA : I01 → EA} {pC : I01 → EC} {bgp bc3 : I01 → a4V}
  {fA : EA → X} {fS : P2 → X} {fC : EC → X} {g : V2 → X}
  (s : dgZ SA SC a4V pA pC bgp bc3 fA fS fC g)
def jA (x : SA) : V2 := s.H.symm (aBs s.m (aBs s.nA x))
def jS (x : a4V) : V2 := s.H.symm (aBs s.m (a2i s.nS x))
def jC (x : SC) : V2 := s.H.symm (a2i s.nC x)
theorem embeddings : Topology.IsEmbedding s.jA ∧ Topology.IsEmbedding s.jS ∧
    Topology.IsEmbedding s.jC := by
  have h := Topology.IsEmbedding.subtypeVal.comp s.H.symm.isEmbedding
  exact ⟨(h.comp (bh5 s.m)).comp (bh5 s.nA),
    (h.comp (bh5 s.m)).comp (eCW s.nS),
    h.comp (eCW s.nC)⟩
theorem cover : (range s.jA ∪ range s.jS) ∪ range s.jC = D := by
  ext y
  constructor
  · rintro ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;> exact (s.H.symm _).property
  · intro hy
    rcases eCX s.m s.nC (s.H ⟨y, hy⟩) with ⟨z, hz⟩ | ⟨x, hx⟩
    · rcases eCX s.nA s.nS z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · exact Or.inl (Or.inl ⟨x, by
          simpa only [jA, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz⟩)
      · exact Or.inl (Or.inr ⟨x, by
          simpa only [jS, Homeomorph.symm_apply_apply] using
            congrArg (fun z : T ↦ (s.H.symm z : V2)) hz⟩)
    · exact Or.inr ⟨x, by
        simpa only [jC, Homeomorph.symm_apply_apply] using
          congrArg (fun z : T ↦ (s.H.symm z : V2)) hx⟩
end dgZ
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
private theorem abon
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    {C : Set ((ℝ × ℝ) × ℝ)} (hC : Qk C) (hcv : Convex ℝ C)
    (hKC : K.space = C) (hC0 : (0 : (ℝ × ℝ) × ℝ) ∈ interior C)
    {n : ℕ} (P : Polygon ((ℝ × ℝ) × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hPC : P.boundary ℝ ⊆ frontier C)
    {a b : (ℝ × ℝ) × ℝ} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | x.2 = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, x.2 < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < x.2) :
    ∃ e : frontier C ≃ₜ frontier C, e.f8 ∧
      (∀ x : frontier C, (x : (ℝ × ℝ) × ℝ).2 = 0 ↔
        (e x : (ℝ × ℝ) × ℝ).1.1 = 0) ∧
      (∀ x : frontier C, 0 ≤ (x : (ℝ × ℝ) × ℝ).2 ↔
        0 ≤ (e x : (ℝ × ℝ) × ℝ).1.1) ∧
      ∀ x : frontier C, (x : (ℝ × ℝ) × ℝ) ∈ P.boundary ℝ ↔
        (e x : (ℝ × ℝ) × ℝ).2 = 0 := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  obtain ⟨arc, disk, aPM, hAi, aSZ, hDi, hcover, duH,
      awY, mo, _⟩ :=
    K.rbM hK hC hcv hKC
      (by simp [Module.finrank_prod]) A.toAffineMap hC0 rfl
      P hP hinj hPC hab hzero hneg hpos
  obtain ⟨hn, hnC⟩ := hC.c5G hcv hC0
    (show (((0, -1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  obtain ⟨hp, hpC⟩ := hC.c5G hcv hC0
    (show (((0, 1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  let c := -(gauge C (((0, -1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  let d := (gauge C (((0, 1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  have hc : c < 0 := neg_neg_of_pos hn
  have hd : 0 < d := hp
  have hcC : ((0, c), 0) ∈ frontier C := by simpa [c, smul_eq_mul] using hnC
  have hdC : ((0, d), 0) ∈ frontier C := by simpa [d, smul_eq_mul] using hpC
  have hcd : (((0, c), 0) : (ℝ × ℝ) × ℝ) ≠ ((0, d), 0) := by
    intro h
    exact (hc.trans hd).ne (congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) h)
  obtain ⟨hB0, hB1, hT⟩ := K.klp
    hK hC hcv hKC hC0 hc hd hcC hdC
  let B := bc6.arc (frontier C)
  let T := bc6.region (frontier C)
  have hB (i : Bool × Bool) : c8 ℝ (B i)
      {((0, c), 0), ((0, d), 0)} := by
    rcases i with ⟨i, j⟩
    cases i
    · exact hB0 j
    · exact hB1 j
  have hBi : Pairwise (fun i j => B i ∩ B j = {((0, c), 0), ((0, d), 0)}) := by
    intro i j hij
    exact (bc6.rbN (frontier C) hij).trans
      (hcv.klq hC0 hc hd hcC hdC)
  have hT' (i : Bool × Bool) : c8 (ℝ × ℝ) (T i)
      (B (false, i.2) ∪ B (true, i.1)) := hT i.1 i.2
  obtain ⟨H, hH, aMn, awT, _, _⟩ := aboo
    arc disk B T hab hcd aPM hB hAi hBi aSZ hT' hDi
      (bc6.mY5 (frontier C))
  have htarget : (⋃ i, T i) = frontier C :=
    bc6.klr (frontier C)
  let e := (Homeomorph.setCongr hcover.symm).trans
    (H.trans (Homeomorph.setCongr htarget))
  have kls (i : Bool × Bool) (x : frontier C) :
      (x : (ℝ × ℝ) × ℝ) ∈ arc i ↔ (e x : (ℝ × ℝ) × ℝ) ∈ B i :=
    awT i ⟨x, hcover.symm.subset x.property⟩
  have rbO (i : Bool × Bool) (x : frontier C) :
      (x : (ℝ × ℝ) × ℝ) ∈ disk i ↔ (e x : (ℝ × ℝ) × ℝ) ∈ T i :=
    aMn i ⟨x, hcover.symm.subset x.property⟩
  have aQp : B (false, false) ∪ B (false, true) =
      frontier C ∩ {x | x.1.1 = 0} :=
    bc6.mY6 (frontier C) false
  have abop : B (true, false) ∪ B (true, true) =
      frontier C ∩ {x | x.2 = 0} :=
    bc6.mY6 (frontier C) true
  have myu : T (false, false) ∪ T (false, true) =
      frontier C ∩ {x | 0 ≤ x.1.1} :=
    bc6.rbP (frontier C) false
  refine ⟨e, hH.setCongr hcover htarget, ?_, ?_, ?_⟩
  · intro x
    have h := or_congr (kls (false, false) x) (kls (false, true) x)
    change (x.val ∈ arc (false, false) ∪ arc (false, true)) ↔
      ((e x).val ∈ B (false, false) ∪ B (false, true)) at h
    rw [duH, aQp] at h
    change (x.val ∈ frontier C ∧ x.val.2 = 0) ↔
      ((e x).val ∈ frontier C ∧ (e x).val.1.1 = 0) at h
    simpa only [x.property, (e x).property, true_and] using h
  · intro x
    have h := or_congr (rbO (false, false) x) (rbO (false, true) x)
    change (x.val ∈ disk (false, false) ∪ disk (false, true)) ↔
      ((e x).val ∈ T (false, false) ∪ T (false, true)) at h
    rw [mo, myu] at h
    change (x.val ∈ frontier C ∧ 0 ≤ x.val.2) ↔
      ((e x).val ∈ frontier C ∧ 0 ≤ (e x).val.1.1) at h
    simpa only [x.property, (e x).property, true_and] using h
  · intro x
    have h := or_congr (kls (true, false) x) (kls (true, true) x)
    change (x.val ∈ arc (true, false) ∪ arc (true, true)) ↔
      ((e x).val ∈ B (true, false) ∪ B (true, true)) at h
    rw [awY, abop] at h
    change (x.val ∈ P.boundary ℝ) ↔
      ((e x).val ∈ frontier C ∧ (e x).val.2 = 0) at h
    simpa only [(e x).property, true_and] using h
theorem mHJ
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hz : (0 : (ℝ × ℝ) × ℝ) ∈ K.vertices)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior K.space)
    {n : ℕ} (P : Polygon ((ℝ × ℝ) × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hPK : P.boundary ℝ ⊆ (K.link 0).space)
    {a b : (ℝ × ℝ) × ℝ} (hab : a ≠ b)
    (hzero : P.boundary ℝ ∩ {x | x.2 = 0} = {a, b})
    (hneg : ∃ x ∈ P.boundary ℝ, x.2 < 0)
    (hpos : ∃ x ∈ P.boundary ℝ, 0 < x.2) :
    ∃ (C : Set ((ℝ × ℝ) × ℝ)) (g : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ))
      (H : (K.jZ 0).space ≃ₜ C)
      (e : (K.link 0).space ≃ₜ frontier C),
      Qk C ∧ Convex ℝ C ∧ (0 : (ℝ × ℝ) × ℝ) ∈ interior C ∧
      H.f8 ∧ e.f8 ∧
      (∀ x, (H x : (ℝ × ℝ) × ℝ) = g x) ∧ g 0 = 0 ∧
      (∀ x : (K.link 0).space, g x = e x) ∧
      (∀ (x : (K.link 0).space) (r : ℝ), r ∈ Icc 0 1 →
        g (r • (x : (ℝ × ℝ) × ℝ)) = r • (e x : (ℝ × ℝ) × ℝ)) ∧
      (∀ x : (K.jZ 0).space,
        (x : (ℝ × ℝ) × ℝ) ∈ (K.link 0).space ↔
          (H x : (ℝ × ℝ) × ℝ) ∈ frontier C) ∧
      (∀ x : (K.jZ 0).space, (x : (ℝ × ℝ) × ℝ).2 = 0 ↔
        (H x : (ℝ × ℝ) × ℝ).1.1 = 0) ∧
      (∀ x : (K.jZ 0).space, 0 ≤ (x : (ℝ × ℝ) × ℝ).2 ↔
        0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      ∀ x : (K.jZ 0).space,
        (x : (ℝ × ℝ) × ℝ) ∈ convexJoin ℝ {0} (P.boundary ℝ) ↔
          (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  classical
  let Z : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  obtain ⟨C, _, S, hC, hcv, hC0, _, _, hS, fq, ahw⟩ :=
    K.fuw
      hK hz hint c (fun _ : Unit => Z)
  have hsub : (K.link 0).space ⊆ (K.jZ 0).space :=
    SimplicialComplex.zV (K.c4x 0)
  let e0 := S.aqz hsub hC.isClosed.frontier_subset fq
  have he0 : e0.f8 := hS.aqz hsub hC.isClosed.frontier_subset
    fq (K.link 0) (SimplicialComplex.bGT hK 0) rfl
  obtain ⟨f, hf, hef⟩ := he0
  have hfi : InjOn f (K.link 0).space := by
    intro x hx y hy hxy
    have hexy : e0 ⟨x, hx⟩ = e0 ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e0.injective hexy)
  have hmarks (x : (K.link 0).space) :
      ((f x).2 = 0 ↔ (x : (ℝ × ℝ) × ℝ).2 = 0) ∧
      (0 ≤ (f x).2 ↔ 0 ≤ (x : (ℝ × ℝ) × ℝ).2) := by
    have h := ahw () ⟨x, hsub x.property⟩
    change ((e0 x : (ℝ × ℝ) × ℝ).2 = 0 ↔ x.val.2 = 0) ∧
      (0 ≤ (e0 x : (ℝ × ℝ) × ℝ).2 ↔ 0 ≤ x.val.2) at h
    rwa [hef x] at h
  obtain ⟨m, Q, hQi, hQ, hQb⟩ :=
    P.brO hP hinj hf hPK (hfi.mono hPK)
  have hQC : Q.boundary ℝ ⊆ frontier C := by
    rw [hQb]
    rintro y ⟨x, hx, rfl⟩
    rw [← hef ⟨x, hPK hx⟩]
    exact (e0 ⟨x, hPK hx⟩).property
  have haP : a ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hbP : b ∈ P.boundary ℝ := (hzero.symm.subset (by simp)).1
  have hfAB : f a ≠ f b := fun h => hab (hfi (hPK haP) (hPK hbP) h)
  have hQzero : Q.boundary ℝ ∩ {x | x.2 = 0} = {f a, f b} := by
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      obtain ⟨x, hx, rfl⟩ := hQb.subset hy
      have hx0 := (hmarks ⟨x, hPK hx⟩).1.mp hy0
      have cVa := hzero.subset ⟨hx, hx0⟩
      rcases mem_insert_iff.mp cVa with hxa | hxb
      · exact mem_insert_iff.mpr (Or.inl (congrArg f hxa))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          (congrArg f (mem_singleton_iff.mp hxb))))
    · intro hy
      rcases mem_insert_iff.mp hy with hya | hyb
      · subst y
        exact ⟨hQb.symm.subset (mem_image_of_mem f haP),
          (hmarks ⟨a, hPK haP⟩).1.mpr (hzero.symm.subset (by simp)).2⟩
      · have qPZ := mem_singleton_iff.mp hyb
        subst y
        exact ⟨hQb.symm.subset (mem_image_of_mem f hbP),
          (hmarks ⟨b, hPK hbP⟩).1.mpr (hzero.symm.subset (by simp)).2⟩
  have bog : ∃ x ∈ Q.boundary ℝ, x.2 < 0 := by
    obtain ⟨x, hx, hn⟩ := hneg
    refine ⟨f x, hQb.symm.subset (mem_image_of_mem f hx), ?_⟩
    exact lt_of_not_ge (fun h => hn.not_ge ((hmarks ⟨x, hPK hx⟩).2.mp h))
  have a3W : ∃ x ∈ Q.boundary ℝ, 0 < x.2 := by
    obtain ⟨x, hx, hp⟩ := hpos
    have hnonneg := (hmarks ⟨x, hPK hx⟩).2.mpr hp.le
    have hne : (f x).2 ≠ 0 := fun h => hp.ne' ((hmarks ⟨x, hPK hx⟩).1.mp h)
    exact ⟨f x, hQb.symm.subset (mem_image_of_mem f hx), lt_of_le_of_ne hnonneg hne.symm⟩
  obtain ⟨_, ⟨J, hJ, hJC, _⟩, _⟩ := hS.symm
  obtain ⟨d, hd, hd0, hdp, hdP⟩ := abon J hJ
    hC hcv hJC hC0 Q hQ hQi hQC hfAB hQzero bog a3W
  let e := e0.trans d
  have he : e.f8 := (show e0.f8 from ⟨f, hf, hef⟩).trans hd
  have bqq (x : (K.link 0).space) : x.val.2 = 0 ↔ (e x).val.1.1 = 0 := by
    have h0 : (e0 x).val.2 = 0 ↔ x.val.2 = 0 := by
      rw [hef x]
      exact (hmarks x).1
    exact h0.symm.trans (hd0 (e0 x))
  have hEpos (x : (K.link 0).space) : 0 ≤ x.val.2 ↔ 0 ≤ (e x).val.1.1 := by
    have hp : 0 ≤ (e0 x).val.2 ↔ 0 ≤ x.val.2 := by
      rw [hef x]
      exact (hmarks x).2
    exact hp.symm.trans (hdp (e0 x))
  have hEP (x : (K.link 0).space) : x.val ∈ P.boundary ℝ ↔ (e x).val.2 = 0 := by
    have hmem : x.val ∈ P.boundary ℝ ↔ (e0 x).val ∈ Q.boundary ℝ := by
      rw [hef x, hQb]
      constructor
      · exact mem_image_of_mem f
      · rintro ⟨y, hy, hxy⟩
        exact hfi (hPK hy) x.property hxy ▸ hy
    exact hmem.trans (hdP (e0 x))
  have hne : (K.link 0).space.Nonempty := ⟨a, hPK haP⟩
  obtain ⟨g, H, hH, hHg, hg0, hbase, acX⟩ :=
    he.mY7 K hK hz hne hC hcv hC0
  have aas (x : (K.link 0).space) :
      H ⟨x, hsub x.property⟩ = ⟨e x, hC.isClosed.frontier_subset (e x).property⟩ := by
    apply Subtype.ext
    exact (hHg ⟨x, hsub x.property⟩).trans (hbase x)
  have oL (x : (K.jZ 0).space) :
      (x.val.2 = 0 ↔ (H x).val.1.1 = 0) ∧
      (0 ≤ x.val.2 ↔ 0 ≤ (H x).val.1.1) := by
    by_cases hx0 : x.val = 0
    · have hHx : (H x).val = 0 := (hHg x).trans (by rw [hx0, hg0])
      simp [hx0, hHx]
    · obtain ⟨z, bps, r, hr, hxr⟩ :=
        SimplicialComplex.dts x.property hx0
      have hval : (H x).val = r • (e ⟨z, bps⟩).val := by
        rw [hHg x, hxr]
        exact acX ⟨z, bps⟩ r ⟨hr.1.le, hr.2⟩
      rw [hval, hxr]
      change (r * z.2 = 0 ↔ r * (e ⟨z, bps⟩).val.1.1 = 0) ∧
        (0 ≤ r * z.2 ↔ 0 ≤ r * (e ⟨z, bps⟩).val.1.1)
      simpa only [mul_eq_zero,
        hr.1.ne', false_or, mul_nonneg_iff_of_pos_left hr.1] using
        ⟨bqq ⟨z, bps⟩, hEpos ⟨z, bps⟩⟩
  refine ⟨C, g, H, e, hC, hcv, hC0, hH, he, hHg, hg0, hbase, acX,
    H.aH0 e hsub hC.isClosed.frontier_subset aas,
    fun x => (oL x).1, fun x => (oL x).2, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨z, hzP, r, hr, hxr⟩ := (aTU _ _).mp hx
    have hval : (H x).val = r • (e ⟨z, hPK hzP⟩).val := by
      rw [hHg x, hxr]
      exact acX ⟨z, hPK hzP⟩ r hr
    rw [hval]
    change r * (e ⟨z, hPK hzP⟩).val.2 = 0
    rw [(hEP ⟨z, hPK hzP⟩).mp hzP, mul_zero]
  · intro hx
    by_cases hx0 : x.val = 0
    · exact (aTU _ _).mpr
        ⟨a, haP, 0, by simp, by simpa only [zero_smul] using hx0⟩
    · obtain ⟨z, bps, r, hr, hxr⟩ :=
        SimplicialComplex.dts x.property hx0
      have hval : (H x).val = r • (e ⟨z, bps⟩).val := by
        rw [hHg x, hxr]
        exact acX ⟨z, bps⟩ r ⟨hr.1.le, hr.2⟩
      have hez : (e ⟨z, bps⟩).val.2 = 0 := by
        rw [hval] at hx
        change r * (e ⟨z, bps⟩).val.2 = 0 at hx
        exact (mul_eq_zero.mp hx).resolve_left hr.1.ne'
      exact (aTU _ _).mpr
        ⟨z, (hEP ⟨z, bps⟩).mpr hez, r, ⟨hr.1.le, hr.2⟩, hxr⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem kk1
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
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0) :
    let V := K.m6 {(p : E)}
    let D := (M reg).m6 {(p : E)}
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
    ∃ (C0 : Set V3) (L : (Fin 3 ⊕ Fin 3) → V3 →ₗ[ℝ] ℝ)
      (theta : V.space ≃ₜ C0),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      (∀ j, L j ≠ 0) ∧ C0 = {x | ∀ j, L j x ≤ 1} ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ (V.link p).space ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ (B (g z) - B (g p)) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ (B (g z) - B (g p)) j)) ∧
      c8 ℝ Z bZ ∧
      (∀ (i : Fin 2) (sign : Bool),
        let F := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
          if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
        let O := {z | z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
        c8 P2 F (Z ∪ O) ∧ c8 ℝ O bZ) ∧
      ((g p : X) ∈ frontier R → ∀ signs : Fin 2 → Bool,
        let F := {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
          if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
        c8 P2 F
          {z | z ∈ F ∧ (z ∈ (V.link p).space ∨
            z ∈ (M (sheet 0)).space ∨ z ∈ (M (sheet 1)).space)}) := by
  classical
  let V := K.m6 {(p : E)}
  let D := (M reg).m6 {(p : E)}
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have hpA : (g p : X) ∈ A :=
    (afn p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have aJo : (p : E) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hpzero := ((mJ (g p) (hsource aJo)).mp hpA).2
  let J := K.aaB
  have hJs : J.space = K.space := K.azA.aaN
  let HJ : C ≃ₜ J.space := H.trans (Homeomorph.setCongr hJs.symm)
  have hgJ (z : J.space) : (g z : X) = (HJ.symm z : X) := hg ⟨z, hJs.subset z.property⟩
  have hpJ : (p : E) ∈ J.vertices := K.azA.c4S hpK
  have hVeq : V = J.jZ p := K.bNp hpK
  have d4G : V.faces.Finite :=
    K.buk.subset (K.bbp {(p : E)})
  have hVK : V.space ⊆ K.space := fun _ hz =>
    hJs.subset (zV (K.bbp {(p : E)}) hz)
  have aor : ∀ s ∈ V.faces, ∃ t ∈ (K.jZ p).faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) :=
    fun _ hs => K.bHa hpK hs
  have b54 : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hst⟩ := aor s hs
    exact hsource ((K.jZ p).convexHull_subset_space ht (hst hzs))
  have hVp : (p : E) ∈ V.vertices := by
    rw [hVeq]
    change {(p : E)} ∈ J.faces ∧ insert (p : E) {(p : E)} ∈ J.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ J.faces from hpJ)
  have d5b : V.jZ p = V := by
    rw [hVeq]
    ext s
    change ((s ∈ J.faces ∧ insert (p : E) s ∈ J.faces) ∧
      insert (p : E) s ∈ J.faces ∧ insert (p : E) (insert (p : E) s) ∈ J.faces) ↔
      s ∈ J.faces ∧ insert (p : E) s ∈ J.faces
    simp only [Finset.insert_idem, and_self, and_assoc]
  have hnb := J.dgd
    K.buk HJ g hgJ hpJ (hAC hpA) B (hVeq ▸ b54)
  rw [← hVeq] at hnb
  obtain ⟨hinj, _, hint⟩ := hnb
  let f : E → V3 := fun z => B (g z) - B (g p)
  let shift : V3 →ᴬ[ℝ] V3 :=
    ContinuousAffineMap.id ℝ V3 - ContinuousAffineMap.const ℝ V3 (B (g p))
  have hf : V.n9 f := (n8.cVI aor).postcomp shift
  have hfi : InjOn f V.space := by
    intro x hx y hy hxy
    apply hinj hx hy
    simpa only [f, sub_add_cancel] using congrArg (fun v : V3 => v + B (g p)) hxy
  have hfp : f p = 0 := sub_self _
  have hfint : (0 : V3) ∈ interior (f '' V.space) := by
    have himage : f '' V.space = (Homeomorph.subRight (B (g p))) ''
        ((fun z => B (g z)) '' V.space) := by rw [image_image]; rfl
    rw [himage, ← Homeomorph.image_interior]
    exact ⟨B (g p), hint, sub_self _⟩
  have jU (z : E) (i : Fin 2) : f z i.castSucc = B (g z) i.castSucc := by
    fin_cases i <;> simp [f, hpzero.1, hpzero.2]
  have ckM (z : E) : f z 0 = B (g z) 0 := jU z 0
  have eMI (z : E) : f z 1 = B (g z) 1 := jU z 1
  let endpoint : Bool := decide ((g p : X) ∈ frontier R)
  have aMn (z : E) (hz : z ∈ V.space) :
      (z ∈ (M reg).space ↔ (endpoint = true → 0 ≤ f z 2)) ∧
      (z ∈ (M fr).space ↔ endpoint = true ∧ f z 2 = 0) := by
    by_cases hpF : (g p : X) ∈ frontier R
    · obtain ⟨kF, cW⟩ := wD.resolve_left
        (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource aJo)) hpF)
      have hp2 : B (g p) 2 = 0 := (cW _ (hsource aJo)).mp hpF
      simp only [hreg z (hVK hz), hfr z (hVK hz), kF _ (b54 hz),
        cW _ (b54 hz), endpoint, hpF, decide_true, true_implies, true_and]
      simp [f, hp2]
    · have aSL : (p : E) ∉ (M fr).vertices := fun h => hpF
        ((hfr p (K.vertices_subset_space hpK)).mp ((M fr).vertices_subset_space h))
      have bSu : V.space ∩ (M fr).space = ∅ := by
        rw [K.aQO (M fr) (hMK fr) {(p : E)}]
        exact (M fr).bh1
          (Finset.singleton_nonempty (p : E)) aSL
      have hball := mYm K H g hg
        hpK (hAC hpA) B hsource n8
      have hconn := hball.isConnected.isPreconnected.image
        (fun z => (g z : X)) (abw.continuousOn.mono hVK)
      have hdis : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' V.space) := by
        apply disjoint_left.mpr
        rintro _ cW ⟨w, hw, rfl⟩
        exact (bSu.subset ⟨hw, (hfr w (hVK hw)).mpr (frontier_interior_subset cW)⟩).elim
      have hpR : (g p : X) ∈ interior R := by
        by_contra hn
        exact hpF ⟨subset_closure (hAR hpA), hn⟩
      have hzR := hconn.aTT isOpen_interior hdis
        ⟨g p, mem_image_of_mem _ (V.vertices_subset_space hVp), hpR⟩ (mem_image_of_mem _ hz)
      have ero := (hreg z (hVK hz)).mpr (interior_subset hzR)
      have f5S : z ∉ (M fr).space := fun h =>
        disjoint_left.mp disjoint_interior_frontier hzR ((hfr z (hVK hz)).mp h)
      simp [endpoint, hpF, ero, f5S]
  have gV0 (i : Fin 2) (z : E) (hz : z ∈ V.space) :
      z ∈ (M (sheet i)).space ↔ (endpoint = true → 0 ≤ f z 2) ∧ f z i.castSucc = 0 := by
    rw [aer i z (hVK hz), blK i (g z) (b54 hz),
      ← hreg z (hVK hz), (aMn z hz).1, jU]
  have iVB (z : E) (hz : z ∈ V.space) : z ∈ (M arc).space ↔
      (endpoint = true → 0 ≤ f z 2) ∧ f z 0 = 0 ∧ f z 1 = 0 := by
    rw [afn z (hVK hz), mJ (g z) (b54 hz),
      ← hreg z (hVK hz), (aMn z hz).1]
    simp only [f, Pi.sub_apply, hpzero.1, hpzero.2, sub_zero]
  have cMK : D.space = V.space ∩ (M reg).space :=
    (K.aQO (M reg) (hMK reg) {(p : E)}).symm
  let I := hf.afc hfi
  have hI : I.faces.Finite := hf.apx hfi d4G
  have hIs : I.space = f '' V.space := hf.akX hfi
  have mXW : (I.jZ 0).space = f '' V.space := by
    simpa only [hfp, d5b] using hf.df7 hfi hVp
  have mXX : (I.link 0).space = f '' (V.link p).space := by
    simpa only [hfp] using hf.blI hfi hVp
  have hzI : (0 : V3) ∈ I.vertices := by
    rw [hf.aTS hfi]
    exact ⟨p, hVp, hfp⟩
  obtain ⟨C0, L, T, hC, hcv, hC0, hL, hrep, hT, iM4, ahw⟩ :=
    I.fuw hI hzI
      (hIs.symm ▸ hfint) (ContinuousLinearEquiv.refl ℝ V3)
      (fun j : Fin 3 => LinearMap.proj j)
  let u : V.space ≃ₜ (I.jZ 0).space :=
    (hf.homeomorphImage d4G hfi).trans (Homeomorph.setCongr mXW.symm)
  have hu : u.f8 := ⟨f, hf.afb d4G, fun _ => rfl⟩
  let theta : V.space ≃ₜ C0 := u.trans T
  have lX : theta.f8 := hu.trans hT
  have bc1 : (V.link p).space ⊆ V.space :=
    zV (show V.link p ≤ V from fun _ hs => hs.1)
  have ace (z : V.space) : (z : E) ∈ (V.link p).space ↔ (theta z : V3) ∈ frontier C0 := by
    have hfz : f z ∈ (I.link 0).space ↔ (z : E) ∈ (V.link p).space := by
      rw [mXX]
      exact ⟨fun ⟨w, hw, he⟩ => hfi (bc1 hw) z.property he ▸ hw,
        fun hz => mem_image_of_mem f hz⟩
    exact hfz.symm.trans (iM4 (u z))
  have hmarks (j : Fin 3) (z : V.space) :
      ((theta z : V3) j = 0 ↔ f z j = 0) ∧
      (0 ≤ (theta z : V3) j ↔ 0 ≤ f z j) := ahw j (u z)
  refine ⟨C0, L, theta, hC, hcv, hC0, hL, hrep, lX, lX.symm,
    ace, hmarks, ?_⟩
  obtain ⟨q, hq, abR⟩ := lX.symm
  have bkF (x : V3) (hx : x ∈ C0) : q x ∈ V.space := by
    rw [← abR ⟨x, hx⟩]
    exact (theta.symm ⟨x, hx⟩).property
  have yI (x : V3) (hx : x ∈ C0) : (theta ⟨q x, bkF x hx⟩ : V3) = x := by
    have he : (⟨q x, bkF x hx⟩ : V.space) = theta.symm ⟨x, hx⟩ :=
      Subtype.ext (abR ⟨x, hx⟩).symm
    rw [he, theta.apply_symm_apply]
  have wL (z : V.space) : q (theta z) = z := by
    rw [← abR (theta z), theta.symm_apply_apply]
  have hqi : InjOn q C0 := by
    intro x hx y hy he
    have he' : (⟨q x, bkF x hx⟩ : V.space) = ⟨q y, bkF y hy⟩ := Subtype.ext he
    have ht := congrArg (fun z : V.space => (theta z : V3)) he'
    exact (yI x hx).symm.trans (ht.trans (yI y hy))
  have ajO (x : V3) (hx : x ∈ C0) (j : Fin 3) : x j = 0 ↔ f (q x) j = 0 := by
    have h := (hmarks j ⟨q x, bkF x hx⟩).1
    rwa [yI x hx] at h
  have hqpos (x : V3) (hx : x ∈ C0) (j : Fin 3) : 0 ≤ x j ↔ 0 ≤ f (q x) j := by
    have h := (hmarks j ⟨q x, bkF x hx⟩).2
    rwa [yI x hx] at h
  have cHJ (x : V3) (hx : x ∈ C0) (j : Fin 3) (b : Bool) :
      (if b then 0 ≤ x j else x j ≤ 0) ↔
        (if b then 0 ≤ f (q x) j else f (q x) j ≤ 0) := by
    cases b
    · change x j ≤ 0 ↔ f (q x) j ≤ 0
      constructor
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mpr (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((ajO x hx j).mp hz)
      · intro hn
        by_contra hp
        have hz := le_antisymm hn ((hqpos x hx j).mp (le_of_lt (lt_of_not_ge hp)))
        exact (lt_of_not_ge hp).ne' ((ajO x hx j).mpr hz)
    · exact hqpos x hx j
  have aCe (x : V3) (hx : x ∈ C0) : x ∈ frontier C0 ↔ q x ∈ (V.link p).space := by
    rw [ace ⟨q x, bkF x hx⟩, yI x hx]
  have himage (P : V3 → Prop) (Q : E → Prop)
      (hPQ : ∀ x ∈ C0, P x ↔ Q (q x)) :
      q '' {x | x ∈ C0 ∧ P x} = {z | z ∈ V.space ∧ Q z} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨bkF x hx.1, (hPQ x hx.1).mp hx.2⟩
    · rintro ⟨hz, hQ⟩
      refine ⟨theta ⟨z, hz⟩, ⟨(theta ⟨z, hz⟩).property, ?_⟩, wL ⟨z, hz⟩⟩
      apply (hPQ _ (theta ⟨z, hz⟩).property).mpr
      simpa only [wL] using hQ
  have adi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] {α : Type} [Fintype α]
      (a : Y →ᴬ[ℝ] V3) (r : V3 →ᴬ[ℝ] Y) (hleft : Function.LeftInverse r a)
      (ha0 : a 0 = 0) (cuts : α → Y →ₗ[ℝ] ℝ)
      (hpos : ∃ v : Y, ∀ i, 0 < cuts i v) :
      c8 Y {w | a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w}
        {w | (a w ∈ C0 ∧ ∀ i, 0 ≤ cuts i w) ∧
          (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
    have hright : LeftInvOn a r (range a) := by rintro _ ⟨w, rfl⟩; rw [hleft w]
    have hrange : range a = {x | a (r x) = x} :=
      Set.ext fun x => ⟨fun hx => hright hx, fun hx => ⟨r x, hx⟩⟩
    have hclosed : IsClosed (range a) := by
      rw [hrange]
      exact isClosed_eq (a.continuous.comp r.continuous) continuous_id
    have him : r '' (C0 ∩ range a) = a ⁻¹' C0 := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        change a (r x) ∈ C0
        rw [hright hx.2]
        exact hx.1
      · exact fun hw => ⟨a w, ⟨hw, mem_range_self w⟩, hleft w⟩
    have bxj : IsCompact (a ⁻¹' C0) := him ▸ (hC.inter_right hclosed).image r.continuous
    have hz : (0 : Y) ∈ interior (a ⁻¹' C0) := by
      apply preimage_interior_subset_interior_preimage a.continuous
      change a 0 ∈ interior C0
      rw [ha0]
      exact hC0
    obtain ⟨v, hv⟩ := hpos
    have hnonzero (i : α) : cuts i ≠ 0 := by
      intro he
      have h := hv i
      rw [he, LinearMap.zero_apply] at h
      exact (lt_irrefl _ h)
    let Q : Set Y := {w | ∀ i, 0 ≤ cuts i w}
    have hQc : IsClosed Q := by
      simp only [Q, ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_le continuous_const (cuts i).continuous_of_finiteDimensional
    have hQi : interior Q = {w | ∀ i, 0 < cuts i w} := by
      have h := eCy (fun i => -(cuts i).toAffineMap)
        (fun i => by simpa using hnonzero i)
      simpa only [Q, AffineMap.coe_neg, Pi.neg_apply, LinearMap.coe_toAffineMap,
        neg_nonpos, neg_lt_zero] using h
    let T0 := a ⁻¹' C0 ∩ Q
    have hTc : IsCompact T0 := bxj.inter_right hQc
    have hTi : interior T0 = a ⁻¹' interior C0 ∩ {w | ∀ i, 0 < cuts i w} := by
      change interior (a ⁻¹' C0 ∩ Q) = _
      rw [interior_inter, a.mXN hcv ⟨0, ha0.symm ▸ hC0⟩, hQi]
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 hz
    let t := ε / (‖v‖ + 1)
    have ht : 0 < t := div_pos hε (by positivity)
    have htv : t * ‖v‖ < ε := by
      change ε / (‖v‖ + 1) * ‖v‖ < ε
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have hw : t • v ∈ interior (a ⁻¹' C0) := by
      apply hball
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact htv
    have hne : (interior T0).Nonempty := by
      refine ⟨t • v, ?_⟩
      change t • v ∈ interior (a ⁻¹' C0 ∩ Q)
      rw [interior_inter, hQi]
      exact ⟨hw, fun i => by simpa only [map_smul, smul_eq_mul] using mul_pos ht (hv i)⟩
    let forms : Finset (Y →ᵃ[ℝ] ℝ) :=
      Finset.univ.image (fun i => (L i).toAffineMap.comp a.toAffineMap - AffineMap.const ℝ Y 1) ∪
        Finset.univ.image (fun i => -(cuts i).toAffineMap)
    have cmr : T0 = {w | ∀ A ∈ forms, A w ≤ 0} := by
      ext w
      simp only [T0, mem_inter_iff, mem_preimage, hrep, Q, mem_ofPred_eq, forms,
        Finset.forall_mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        forall_exists_index, forall_apply_eq_imp_iff, AffineMap.coe_sub, Pi.sub_apply,
        AffineMap.comp_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
        AffineMap.coe_neg, Pi.neg_apply, sub_nonpos, neg_nonpos]
      rfl
    have hb := e11 hTc forms cmr hne
    have cW : frontier T0 = {w | w ∈ T0 ∧
        (a w ∈ frontier C0 ∨ ∃ i, cuts i w = 0)} := by
      rw [frontier, hTc.isClosed.closure_eq, hTi]
      ext w
      constructor
      · rintro ⟨hwT, hn⟩
        refine ⟨hwT, ?_⟩
        by_cases hi : a w ∈ interior C0
        · obtain ⟨i, hni⟩ := not_forall.mp (fun h => hn ⟨hi, h⟩)
          exact Or.inr ⟨i, le_antisymm (not_lt.mp hni) (hwT.2 i)⟩
        · exact Or.inl ⟨hC.isClosed.closure_eq.symm ▸ hwT.1, hi⟩
      · rintro ⟨hwT, hb | ⟨i, hi⟩⟩
        · exact ⟨hwT, fun h => hb.2 h.1⟩
        · exact ⟨hwT, fun h => (lt_irrefl (0 : ℝ)) (hi ▸ h.2 i)⟩
    rw [cW] at hb
    convert hb using 1 <;> ext w <;>
      simp only [T0, Q, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  let idx : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]
  have iVb (i : Fin 2) : idx i.castSucc 0 = i.rev.castSucc := by fin_cases i <;> rfl
  have hidx1 (i : Fin 2) : idx i.castSucc 1 = 2 := by fin_cases i <;> rfl
  let a (j : Fin 3) : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun k : Fin 3 =>
    if k = idx j 0 then ContinuousLinearMap.fst ℝ ℝ ℝ else
      if k = idx j 1 then ContinuousLinearMap.snd ℝ ℝ ℝ else 0).toContinuousAffineMap
  let r (j : Fin 3) : V3 →ᴬ[ℝ] P2 :=
    ((ContinuousLinearMap.proj (idx j 0)).prod
      (ContinuousLinearMap.proj (idx j 1))).toContinuousAffineMap
  have hleft (j : Fin 3) : Function.LeftInverse (r j) (a j) := by
    intro w
    fin_cases j <;> simp [a, r, idx]
  have ha0 (j : Fin 3) : a j 0 = 0 := by fin_cases j <;> ext k <;> fin_cases k <;> simp [a, idx]
  have har (j : Fin 3) (x : V3) : a j (r j x) = x ↔ x j = 0 := by
    fin_cases j <;> simp [a, r, idx, funext_iff, Fin.forall_fin_succ, eq_comm]
  have adH (j : Fin 3) (active signs : Fin 2 → Bool) :
      c8 P2
        {z | z ∈ V.space ∧ f z j = 0 ∧ ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0}
        {z | z ∈ V.space ∧ f z j = 0 ∧
          (∀ k : Fin 2, active k = true →
            if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
          (z ∈ (V.link p).space ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0)} := by
    let cuts : {k : Fin 2 // active k = true} → P2 →ₗ[ℝ] ℝ := fun k =>
      (if signs k then 1 else -1 : ℝ) •
        (if (k : Fin 2) = 0 then LinearMap.fst ℝ ℝ ℝ else LinearMap.snd ℝ ℝ ℝ)
    have hpos : ∃ v : P2, ∀ k, 0 < cuts k v := by
      refine ⟨(if signs 0 then 1 else -1, if signs 1 then 1 else -1), ?_⟩
      rintro ⟨k, hk⟩
      fin_cases k
      · cases hs : signs 0 <;> norm_num [cuts, hs]
      · cases hs : signs 1 <;> norm_num [cuts, hs]
    have kH (x : V3) : (∀ k, 0 ≤ cuts k (r j x)) ↔
        ∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0 := by
      simp only [Subtype.forall]
      apply forall_congr'
      intro k
      apply forall_congr'
      intro hk
      fin_cases k
      · cases hs : signs 0 <;> simp [cuts, r, hs]
      · cases hs : signs 1 <;> simp [cuts, r, hs]
    have hzero (x : V3) : (∃ k, cuts k (r j x) = 0) ↔
        ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0 := by
      constructor
      · rintro ⟨⟨k, hk⟩, hz⟩
        refine ⟨k, hk, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
      · rintro ⟨k, hk, hz⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        fin_cases k
        · cases hs : signs 0 <;> simpa [cuts, r, hs] using hz
        · cases hs : signs 1 <;> simpa [cuts, r, hs] using hz
    let U : Set P2 := {w | a j w ∈ C0 ∧ ∀ k, 0 ≤ cuts k w}
    let bU : Set P2 := {w | w ∈ U ∧ (a j w ∈ frontier C0 ∨ ∃ k, cuts k w = 0)}
    have eSL : c8 P2 U bU := adi (a j) (r j) (hleft j) (ha0 j) cuts hpos
    have b7a : a j '' U = {x | x ∈ C0 ∧ x j = 0 ∧ ∀ k : Fin 2,
        active k = true → if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨hw.1, (har j _).mp (by rw [hleft j]), ?_⟩
        apply (kH _).mp
        rw [hleft j w]
        exact hw.2
      · rintro ⟨hx, hz, hs⟩
        refine ⟨r j x, ⟨?_, (kH x).mpr hs⟩, (har j x).mpr hz⟩
        rwa [(har j x).mpr hz]
    have mXS : a j '' bU = {x | x ∈ C0 ∧ x j = 0 ∧
        (∀ k : Fin 2, active k = true →
          if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0)} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have h := b7a.subset (mem_image_of_mem (a j) hw.1)
        refine ⟨h.1, h.2.1, h.2.2, ?_⟩
        rcases hw.2 with hc | hc
        · exact Or.inl hc
        · right
          apply (hzero _).mp
          rw [hleft j w]
          exact hc
      · rintro ⟨hx, hz, hs, hb⟩
        refine ⟨r j x, ⟨⟨?_, (kH x).mpr hs⟩, ?_⟩, (har j x).mpr hz⟩
        · rwa [(har j x).mpr hz]
        · rw [(har j x).mpr hz]
          exact hb.imp id (hzero x).mpr
    have hb := (eSL.affine_image (a j) (hleft j).injective.injOn).aqT hq
      (by rintro _ ⟨w, hw, rfl⟩; exact hw.1) hqi
    rw [b7a, mXS] at hb
    have ciq := himage
      (fun x => x j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0)
      (fun z => f z j = 0 ∧ ∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0)
      (fun x hx => (ajO x hx j).and (forall_congr' fun k =>
        forall_congr' fun (_ : active k = true) => cHJ x hx (idx j k) (signs k)))
    have lW := himage
      (fun x => x j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ x (idx j k) else x (idx j k) ≤ 0) ∧
        (x ∈ frontier C0 ∨ ∃ k : Fin 2, active k = true ∧ x (idx j k) = 0))
      (fun z => f z j = 0 ∧ (∀ k : Fin 2, active k = true →
        if signs k then 0 ≤ f z (idx j k) else f z (idx j k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2, active k = true ∧ f z (idx j k) = 0))
      (fun x hx => (ajO x hx j).and
        ((forall_congr' fun k => forall_congr' fun (_ : active k = true) =>
          cHJ x hx (idx j k) (signs k)).and
          ((aCe x hx).or (exists_congr fun k =>
            and_congr_right' (ajO x hx (idx j k))))))
    simpa only [ciq, lW] using hb
  let ax : ℝ →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
    if j = 2 then ContinuousLinearMap.id ℝ ℝ else 0).toContinuousAffineMap
  let az : V3 →ᴬ[ℝ] ℝ := (ContinuousLinearMap.proj (2 : Fin 3)).toContinuousAffineMap
  have mZa : Function.LeftInverse az ax := by intro t; simp [ax, az]
  have dAU : ax 0 = 0 := by ext j; fin_cases j <;> simp [ax]
  have hax (x : V3) : ax (az x) = x ↔ x 0 = 0 ∧ x 1 = 0 := by
    simp [ax, az, funext_iff, Fin.forall_fin_succ, eq_comm]
  let klt : {k : Unit // endpoint = true} → ℝ →ₗ[ℝ] ℝ := fun _ => LinearMap.id
  have aboF : ∃ t : ℝ, ∀ k : {k : Unit // endpoint = true}, 0 < klt k t :=
    ⟨1, fun _ => zero_lt_one⟩
  have aboG := adi ax az mZa dAU klt aboF
  let U : Set ℝ := {t | ax t ∈ C0 ∧ (endpoint = true → 0 ≤ t)}
  let bU : Set ℝ := {t | t ∈ U ∧ (ax t ∈ frontier C0 ∨ endpoint = true ∧ t = 0)}
  have aboH (t : ℝ) : (∀ k, 0 ≤ klt k t) ↔ (endpoint = true → 0 ≤ t) :=
    ⟨fun h he => h ⟨(), he⟩, fun h k => h k.property⟩
  have lbh (t : ℝ) : (∃ k, klt k t = 0) ↔ endpoint = true ∧ t = 0 :=
    ⟨fun ⟨k, hk⟩ => ⟨k.property, hk⟩, fun ⟨he, ht⟩ => ⟨⟨(), he⟩, ht⟩⟩
  have eSL : c8 ℝ U bU := by
    convert aboG using 1 <;> ext t <;>
      simp only [U, bU, mem_ofPred_eq, aboH, lbh]
  have hAU : ax '' U = {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2)} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hz := (hax (ax t)).mp (by rw [mZa])
      exact ⟨ht.1, hz.1, hz.2, by simpa [ax] using ht.2⟩
    · rintro ⟨hx, hz0, hz1, hp⟩
      refine ⟨az x, ⟨?_, hp⟩, (hax x).mpr ⟨hz0, hz1⟩⟩
      rwa [(hax x).mpr ⟨hz0, hz1⟩]
  have hAbU : ax '' bU = {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2) ∧ (x ∈ frontier C0 ∨ endpoint = true ∧ x 2 = 0)} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h := hAU.subset (mem_image_of_mem ax ht.1)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by simpa [ax] using ht.2⟩
    · rintro ⟨hx, hz0, hz1, hp, hb⟩
      refine ⟨az x, ⟨⟨?_, hp⟩, ?_⟩, (hax x).mpr ⟨hz0, hz1⟩⟩
      · rwa [(hax x).mpr ⟨hz0, hz1⟩]
      · rwa [(hax x).mpr ⟨hz0, hz1⟩]
  have bQM := (eSL.affine_image ax mZa.injective.injOn).aqT hq
    (by rintro _ ⟨t, ht, rfl⟩; exact ht.1) hqi
  rw [hAU, hAbU] at bQM
  have mYl : q '' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2)} = Z := by
    rw [himage _ (fun z => f z 0 = 0 ∧ f z 1 = 0 ∧ (endpoint = true → 0 ≤ f z 2))
      (fun x hx => (ajO x hx 0).and ((ajO x hx 1).and
        (forall_congr' fun (_ : endpoint = true) => hqpos x hx 2)))]
    ext z
    by_cases hz : z ∈ V.space
    · simp only [mem_ofPred_eq, Z, mem_inter_iff, hz, true_and, iVB z hz]
      exact ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
    · simp [hz, Z]
  have aboJ : q '' {x | x ∈ C0 ∧ x 0 = 0 ∧ x 1 = 0 ∧
      (endpoint = true → 0 ≤ x 2) ∧ (x ∈ frontier C0 ∨ endpoint = true ∧ x 2 = 0)} = bZ := by
    rw [himage _ (fun z => f z 0 = 0 ∧ f z 1 = 0 ∧
      (endpoint = true → 0 ≤ f z 2) ∧
      (z ∈ (V.link p).space ∨ endpoint = true ∧ f z 2 = 0))
      (fun x hx => (ajO x hx 0).and ((ajO x hx 1).and
        ((forall_congr' fun (_ : endpoint = true) => hqpos x hx 2).and
          ((aCe x hx).or (and_congr_right' (ajO x hx 2))))))]
    ext z
    by_cases hz : z ∈ V.space
    · simp only [bZ, Z, mem_ofPred_eq, mem_inter_iff, hz, true_and, iVB z hz,
        (aMn z hz).2]
      exact ⟨fun h => ⟨⟨h.2.2.1, h.1, h.2.1⟩, h.2.2.2⟩,
        fun h => ⟨h.1.2.1, h.1.2.2, h.1.1, h.2⟩⟩
    · simp [hz, bZ, Z]
  have hZ : c8 ℝ Z bZ := by simpa only [mYl, aboJ] using bQM
  refine ⟨hZ, ?_, ?_⟩
  · intro i sign
    let F : Set E := {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let O : Set E := {z | z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)}
    have hb := adH i.castSucc ![true, endpoint] ![sign, true]
    have hcond (z : E) : (∀ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0) ↔
        (if sign then 0 ≤ f z i.rev.castSucc else f z i.rev.castSucc ≤ 0) ∧
          (endpoint = true → 0 ≤ f z 2) := by
      simp [Fin.forall_fin_two, iVb, hidx1]
    have aUI (z : E) : (∃ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true ∧ f z (idx i.castSucc k) = 0) ↔
        f z i.rev.castSucc = 0 ∨ endpoint = true ∧ f z 2 = 0 := by
      simp [Fin.exists_fin_two, iVb, hidx1]
    have hbody : {z | z ∈ V.space ∧ f z i.castSucc = 0 ∧ ∀ k : Fin 2,
        (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0} = F := by
      ext z
      by_cases hz : z ∈ V.space
      · simp only [F, cMK, mem_ofPred_eq, mem_inter_iff, hz, true_and,
          (aMn z hz).1, gV0 i z hz, hcond, ← jU z i.rev]
        exact ⟨fun h => ⟨h.2.2, ⟨h.2.2, h.1⟩, h.2.1⟩,
          fun h => ⟨h.2.1.2, h.2.2, h.1⟩⟩
      · simp [F, cMK, hz]
    have hZF : Z ⊆ F := by
      intro z hz
      obtain ⟨hr, hz0, hz1⟩ := (iVB z hz.1).mp hz.2
      refine ⟨cMK.symm.subset ⟨hz.1, (aMn z hz.1).1.mpr hr⟩,
        (gV0 i z hz.1).mpr ⟨hr, ?_⟩, ?_⟩
      · fin_cases i <;> assumption
      · have ho : B (g z) i.rev.castSucc = 0 := by
          rw [← jU z i.rev]
          fin_cases i <;> assumption
        cases sign <;> simp [ho]
    have lW : {z | z ∈ V.space ∧ f z i.castSucc = 0 ∧
        (∀ k : Fin 2, (![true, endpoint] : Fin 2 → Bool) k = true →
          if (![sign, true] : Fin 2 → Bool) k then 0 ≤ f z (idx i.castSucc k)
          else f z (idx i.castSucc k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2,
          (![true, endpoint] : Fin 2 → Bool) k = true ∧ f z (idx i.castSucc k) = 0)} = Z ∪ O := by
      ext z
      constructor
      · rintro ⟨hz, hi, hc, hb⟩
        have hzF := hbody.subset ⟨hz, hi, hc⟩
        rcases hb with hL | hzero
        · exact Or.inr ⟨hzF, Or.inl hL⟩
        rcases (aUI z).mp hzero with ho | hFr
        · apply Or.inl
          refine ⟨hz, (iVB z hz).mpr ⟨((hcond z).mp hc).2, ?_⟩⟩
          fin_cases i
          · exact ⟨hi, ho⟩
          · exact ⟨ho, hi⟩
        · exact Or.inr ⟨hzF, Or.inr ((aMn z hz).2.mpr hFr)⟩
      · rintro (hzZ | hzO)
        · obtain ⟨hz, hi, hc⟩ := hbody.symm.subset (hZF hzZ)
          have hza := (iVB z hz).mp hzZ.2
          refine ⟨hz, hi, hc, Or.inr ((aUI z).mpr (Or.inl ?_))⟩
          fin_cases i
          · exact hza.2.2
          · exact hza.2.1
        · obtain ⟨hz, hi, hc⟩ := hbody.symm.subset hzO.1
          refine ⟨hz, hi, hc, ?_⟩
          rcases hzO.2 with hL | hFr
          · exact Or.inl hL
          · exact Or.inr ((aUI z).mpr (Or.inr ((aMn z hz).2.mp hFr)))
    have hF : c8 P2 F (Z ∪ O) := by simpa only [hbody, lW] using hb
    have hZO : Z ∩ O = bZ := by
      ext z
      change (z ∈ Z ∧ z ∈ F ∧ (z ∈ (V.link p).space ∨ z ∈ (M fr).space)) ↔ _
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hZF h.1, h.2⟩⟩
    obtain ⟨x, y, hxy, d30⟩ := hZ.brT
    obtain ⟨O', hO', oL, hinter⟩ := hF.bG2
      (d30 ▸ hZ) subset_union_left hxy
    have bnl : O' = O := by
      apply Subset.antisymm
      · intro z hz
        by_cases hzZ : z ∈ Z
        · exact (hZO.symm.subset (d30.symm.subset (hinter.subset ⟨hzZ, hz⟩))).2
        · exact (oL.subset (Or.inr hz)).resolve_left hzZ
      · intro z hz
        by_cases hzZ : z ∈ Z
        · exact hO'.1 (d30.subset (hZO.subset ⟨hzZ, hz⟩))
        · exact (oL.symm.subset (Or.inr hz)).resolve_left hzZ
    exact ⟨hF, by simpa only [bnl, ← d30] using hO'⟩
  · intro hpF signs
    have hep : endpoint = true := by simp [endpoint, hpF]
    have hb := adH 2 ![true, true] signs
    let F : Set E := {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    have hbody : {z | z ∈ V.space ∧ f z 2 = 0 ∧ ∀ k : Fin 2,
        (![true, true] : Fin 2 → Bool) k = true →
          if signs k then 0 ≤ f z (idx 2 k) else f z (idx 2 k) ≤ 0} = F := by
      ext z
      by_cases hz : z ∈ V.space
      · simp only [F, mem_ofPred_eq, hz, true_and, (aMn z hz).2, hep]
        simp [idx, Fin.forall_fin_two, ckM, eMI]
      · simp [F, hz]
    have lW : {z | z ∈ V.space ∧ f z 2 = 0 ∧
        (∀ k : Fin 2, (![true, true] : Fin 2 → Bool) k = true →
          if signs k then 0 ≤ f z (idx 2 k) else f z (idx 2 k) ≤ 0) ∧
        (z ∈ (V.link p).space ∨ ∃ k : Fin 2,
          (![true, true] : Fin 2 → Bool) k = true ∧ f z (idx 2 k) = 0)} =
        {z | z ∈ F ∧ (z ∈ (V.link p).space ∨
          z ∈ (M (sheet 0)).space ∨ z ∈ (M (sheet 1)).space)} := by
      ext z
      constructor
      · rintro ⟨hz, hz2, hc, hL | ⟨k, _, hk⟩⟩
        · exact ⟨hbody.subset ⟨hz, hz2, hc⟩, Or.inl hL⟩
        · refine ⟨hbody.subset ⟨hz, hz2, hc⟩, Or.inr ?_⟩
          have hr : endpoint = true → 0 ≤ f z 2 := fun _ => hz2.symm ▸ le_rfl
          fin_cases k
          · exact Or.inl ((gV0 0 z hz).mpr ⟨hr, hk⟩)
          · exact Or.inr ((gV0 1 z hz).mpr ⟨hr, hk⟩)
      · rintro ⟨hzF, hb⟩
        obtain ⟨hz, hz2, hc⟩ := hbody.symm.subset hzF
        refine ⟨hz, hz2, hc, ?_⟩
        rcases hb with hL | hS0 | hS1
        · exact Or.inl hL
        · exact Or.inr ⟨0, rfl, ((gV0 0 z hz).mp hS0).2⟩
        · exact Or.inr ⟨1, rfl, ((gV0 1 z hz).mp hS1).2⟩
    simpa only [hbody, lW] using hb
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem raI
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
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2) :
    let J := K.m6 s
    let m := s.centroid ℝ id
    let q := (J.link m).space
    ∃ p : (M arc).vertices, (p : E) ∈ s ∧ (g p : X) ∈ interior R ∧
      c8 P2 J.space q ∧
      MapsTo (fun z => (g z : X)) J.space (interior R) ∧
      J.space = ((M reg).m6 s).space ∧
      Disjoint J.space (M fr).space ∧ J.space ∩ (M arc).space = {m} ∧
      (∀ v ∈ s, J.space ⊆ ((K.m6 {v}).link v).space) ∧
      ∃ t u : Fin 2 → Finset E, ∀ i : Fin 2,
        t i ∈ (M (sheet i)).faces ∧ u i ∈ (M (sheet i)).faces ∧
        s ⊆ t i ∧ s ⊆ u i ∧ (t i).card = 3 ∧ (u i).card = 3 ∧ t i ≠ u i ∧
        (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 → v = t i ∨ v = u i) ∧
        let I := ((M (sheet i)).m6 s).space
        let a := (t i).centroid ℝ id
        let b := (u i).centroid ℝ id
        I = J.space ∩ (M (sheet i)).space ∧
        c8 ℝ I {a, b} ∧ m ∈ I \ {a, b} ∧
        I ∩ q = {a, b} ∧
        J.space ∩ {z | B p (g z) i.castSucc = 0} = I ∧
        q ∩ {z | B p (g z) i.castSucc = 0} = {a, b} ∧
        B p (g a) i.rev.castSucc < 0 ∧ 0 < B p (g b) i.rev.castSucc := by
  classical
  let J := K.m6 s
  let m := s.centroid ℝ id
  let q := (J.link m).space
  have hsK : s ∈ K.faces := hMK arc hs
  have hFg (z : E) (hz : z ∈ K.space) : F (g z) = z := by
    rw [← hH (g z)]
    have he : g z = H.symm ⟨z, hz⟩ := Subtype.ext (hg ⟨z, hz⟩)
    rw [he, H.apply_symm_apply]
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have he := hg (H ⟨x, hx⟩)
    simpa only [hH, H.symm_apply_apply] using he
  have hFK (x : X) (hx : x ∈ C) : F x ∈ K.space := hH ⟨x, hx⟩ ▸ (H ⟨x, hx⟩).property
  have hfinite : ((M arc).space ∩ (M fr).space).Finite := by
    apply (hAF.image F).subset
    intro z hz
    have hzK := zV (hMK arc) hz.1
    exact ⟨g z, ⟨(afn z hzK).mp hz.1, (hfr z hzK).mp hz.2⟩, hFg z hzK⟩
  obtain ⟨aso, p0, hps, dZz⟩ := K.iVq
    (M arc) (M fr) (hMK arc) (hMK fr) (kL fr) hfinite hs hcard
  have mYS := (M arc).ala hs hps
  let p : (M arc).vertices := ⟨p0, mYS⟩
  have hpK : p0 ∈ K.vertices := hMK arc mYS
  have hpA : (g p0 : X) ∈ A :=
    (afn p0 (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space mYS)
  have agu (i : κ) {z : E} (hzK : z ∈ K.vertices) (hzi : z ∈ (M i).space) :
      z ∈ (M i).vertices := by
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hzi
    exact (M i).ala hv ((K.vertex_mem_convexHull_iff hzK (hMK i hv)).mp hzv)
  have hpR : (g p0 : X) ∈ interior R := by
    by_contra hn
    have ah0 : (g p0 : X) ∈ frontier R := ⟨subset_closure (hAR hpA), hn⟩
    exact dZz (agu fr hpK ((hfr p0 (K.vertices_subset_space hpK)).mpr ah0))
  obtain ⟨hsource, n8, mJ, blK⟩ := hB p
  have aJo : p0 ∈ (K.jZ p0).space := by
    apply vertices_subset_space
    exact ⟨hpK, by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self p0)]
      using (show {p0} ∈ K.faces from hpK)⟩
  have hpzero := ((mJ (g p0) (hsource aJo)).mp hpA).2
  have cMg : (K.jZ p0).space ⊆ K.space := zV (fun _ hv => hv.1)
  have bmC : c8 P2 J.space q :=
    kjG K H g hg hsK hcard hps
      (hAC hpA) (B p) hsource n8
  have hJK : J.space ⊆ K.space :=
    (zV (K.bbp s)).trans
      K.azA.aaN.subset
  have hmJ : m ∈ J.space :=
    J.vertices_subset_space (K.blJ hsK)
  have hmA : (g m : X) ∈ A := (afn m (hJK hmJ)).mp
    ((M arc).convexHull_subset_space hs
      (s.centroid_mem_convexHull ((M arc).nonempty_of_mem_faces hs)))
  have hmR : (g m : X) ∈ interior R := by
    by_contra hn
    exact disjoint_left.mp aso hmJ ((hfr m (hJK hmJ)).mpr ⟨subset_closure (hAR hmA), hn⟩)
  have hJR : MapsTo (fun z => (g z : X)) J.space (interior R) := by
    have hc := bmC.isConnected.isPreconnected.image (fun z => (g z : X))
      (abw.continuousOn.mono hJK)
    have hd : Disjoint (frontier (interior R)) ((fun z => (g z : X)) '' J.space) := by
      apply disjoint_left.mpr
      rintro _ hz ⟨w, hw, rfl⟩
      exact disjoint_left.mp aso hw ((hfr w (hJK hw)).mpr (frontier_interior_subset hz))
    exact fun z hz => hc.aTT isOpen_interior hd
      ⟨g m, mem_image_of_mem _ hmJ, hmR⟩ (mem_image_of_mem _ hz)
  have dYm : J.space = ((M reg).m6 s).space := by
    rw [← K.aQO (M reg) (hMK reg) s]
    exact (inter_eq_left.mpr (fun z hz => (hreg z (hJK hz)).mpr (interior_subset (hJR hz)))).symm
  have ace (v : E) (hvs : v ∈ s) :
      J.space ⊆ ((K.m6 {v}).link v).space := by
    have hvK := K.ala hsK hvs
    have hstrict : ({v} : Finset E) ⊂ s :=
      (Finset.singleton_subset_iff.mpr hvs).ssubset_of_ne (by
        intro he
        rw [← he] at hcard
        simp at hcard)
    simpa only [Finset.centroid_singleton, id_eq] using
      zV (K.eg9 hvK hstrict)
  have bpr : J.space ⊆ (K.jZ p0).space := by
    intro z hz
    have hV := zV (K.a04
      (Finset.singleton_subset_iff.mpr hps)) hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hV
    obtain ⟨t, ht, hvt⟩ := K.bHa hpK hv
    exact (K.jZ p0).convexHull_subset_space ht (hvt hzv)
  have cER (j : κ) : (M j).jZ p0 ≤ K.jZ p0 :=
    fun _ hv => ⟨hMK j hv.1, hMK j hv.2⟩
  have rbh (j : κ) : (M j).jZ p0 ≤ M j := fun _ hv => hv.1
  have cMz (z : E) (hz : z ∈ ((M arc).jZ p0).space) :
      B p (g z) 0 = 0 ∧ B p (g z) 1 = 0 := by
    have hzK := zV (cER arc) hz
    exact ((mJ (g z) (hsource hzK)).mp
      ((afn z (cMg hzK)).mp (zV (rbh arc) hz))).2
  have gUX : InjOn (fun z => B p (g z)) (K.jZ p0).space :=
    (K.dgd (Set.toFinite K.faces)
      H g hg hpK (hAC hpA) (B p) hsource).1
  have abnn : ((M arc).jZ p0).n9 (fun z => B p (g z) 2) := by
    change ((M arc).jZ p0).n9
      (((ContinuousLinearMap.proj (2 : Fin 3) : V3 →L[ℝ] ℝ).toContinuousAffineMap) ∘
        fun z => B p (g z))
    exact (show ((M arc).jZ p0).n9 (fun z => B p (g z)) from
      fun v hv => n8 v (cER arc hv)).postcomp _
  have abno : InjOn (fun z => B p (g z) 2) ((M arc).jZ p0).space := by
    intro x hx y hy he
    apply gUX (zV (cER arc) hx) (zV (cER arc) hy)
    ext j
    fin_cases j
    · exact (cMz x hx).1.trans (cMz y hy).1.symm
    · exact (cMz x hx).2.trans (cMz y hy).2.symm
    · exact he
  have hmax (v : Finset E) (hv : v ∈ (M arc).faces) (hsv : s ⊆ v) : v = s := by
    have c5v : v ∈ ((M arc).jZ p0).faces :=
      ⟨hv, by simpa only [Finset.insert_eq_of_mem (hsv hps)] using hv⟩
    have hbound := abnn.cwR abno c5v
    exact (Finset.eq_of_subset_of_card_le hsv (by simpa [hcard] using hbound)).symm
  have cUm : J.space ∩ (M arc).space = {m} :=
    (K.aQO (M arc) (hMK arc) s).trans
      ((M arc).e12 hs hmax)
  let f : E → V3 := fun z => B p (g z) - B p (g p0)
  have jU (z : E) (i : Fin 2) : f z i.castSucc = B p (g z) i.castSucc := by
    fin_cases i <;> simp [f, hpzero.1, hpzero.2]
  have hpSi (i : Fin 2) : p0 ∈ (M (sheet i)).vertices := by
    apply agu (sheet i) hpK
    apply (aer i p0 (K.vertices_subset_space hpK)).mpr
    apply (blK i (g p0) (hsource aJo)).mpr
    refine ⟨hAR hpA, ?_⟩
    fin_cases i
    · exact hpzero.1
    · exact hpzero.2
  have kli (i : Fin 2) : s ∈ (M (sheet i)).faces := by
    apply kL (sheet i) s hsK
    intro z hzs
    have cje : z ∈ ((M arc).jZ p0).space := by
      apply ((M arc).jZ p0).subset_space
        (show s ∈ ((M arc).jZ p0).faces from
          ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩) hzs
    have hzK := zV (cER arc) cje
    apply agu (sheet i) (K.ala hsK hzs)
    apply (aer i z (cMg hzK)).mpr
    apply (blK i (g z) (hsource hzK)).mpr
    refine ⟨hAR ((afn z (cMg hzK)).mp ((M arc).subset_space hs hzs)), ?_⟩
    fin_cases i
    · exact (cMz z cje).1
    · exact (cMz z cje).2
  have abnq (i : Fin 2) : ∃ t u : Finset E,
      t ∈ (M (sheet i)).faces ∧ u ∈ (M (sheet i)).faces ∧ s ⊆ t ∧ s ⊆ u ∧
      t.card = 3 ∧ u.card = 3 ∧ t ≠ u ∧
      (∀ v ∈ (M (sheet i)).faces, s ⊆ v → v.card = 3 → v = t ∨ v = u) ∧
      c8 ℝ ((M (sheet i)).m6 s).space
        {t.centroid ℝ id, u.centroid ℝ id} ∧
      m ∈ ((M (sheet i)).m6 s).space \ {t.centroid ℝ id, u.centroid ℝ id} ∧
      (((M (sheet i)).m6 s).link m).space = {t.centroid ℝ id, u.centroid ℝ id} ∧
      B p (g (t.centroid ℝ id)) i.rev.castSucc < 0 ∧
      0 < B p (g (u.centroid ℝ id)) i.rev.castSucc := by
    let N := (M (sheet i)).jZ p0
    let r : V3 →ᴬ[ℝ] P2 := ((ContinuousLinearMap.proj i.rev.castSucc).prod
      (ContinuousLinearMap.proj (2 : Fin 3))).toContinuousAffineMap
    let a : P2 →ᴬ[ℝ] V3 := (ContinuousLinearMap.pi fun j : Fin 3 =>
      if j = i.castSucc then 0 else
        if j = i.rev.castSucc then ContinuousLinearMap.fst ℝ ℝ ℝ
        else ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
    let ell : E → P2 := fun z => r (f z)
    have hra (w : P2) : r (a w) = w := by fin_cases i <;> simp [r, a]
    have ha0 : a 0 = 0 := by ext j; fin_cases i <;> fin_cases j <;> simp [a]
    have haz (w : P2) : a w i.castSucc = 0 := by fin_cases i <;> simp [a]
    have hNz (z : E) (hz : z ∈ N.space) : f z i.castSucc = 0 := by
      rw [jU]
      have hzK := zV (cER (sheet i)) hz
      exact ((blK i (g z) (hsource hzK)).mp ((aer i z (cMg hzK)).mp
        (zV (rbh (sheet i)) hz))).2
    let shift : V3 →ᴬ[ℝ] V3 := ContinuousAffineMap.id ℝ V3 -
      ContinuousAffineMap.const ℝ V3 (B p (g p0))
    have hell : N.n9 ell :=
      ((show N.n9 (fun z => B p (g z)) from
        fun v hv => n8 v (cER (sheet i) hv)).postcomp shift).postcomp r
    have hfi : InjOn f (K.jZ p0).space := by
      intro x hx y hy he
      apply gUX hx hy
      simpa only [f, sub_add_cancel] using congrArg (fun v : V3 => v + B p (g p0)) he
    have ccn : InjOn ell N.space := by
      intro x hx y hy he
      apply hfi (zV (cER (sheet i)) hx)
        (zV (cER (sheet i)) hy)
      have hf0 := congrArg Prod.fst he
      have hf1 := congrArg Prod.snd he
      ext j
      fin_cases i <;> fin_cases j
      · exact (hNz x hx).trans (hNz y hy).symm
      · exact hf0
      · exact hf1
      · exact hf0
      · exact (hNz x hx).trans (hNz y hy).symm
      · exact hf1
    obtain ⟨eta, jh, cQ⟩ := (M (sheet i)).b3e
      (Set.toFinite _) (hpSi i)
    let O : Set X := ((B p).source ∩ interior C) ∩ interior R ∩ F ⁻¹' ball p0 eta
    have hOo : IsOpen O := (((B p).open_source.inter isOpen_interior).inter
      isOpen_interior).inter (isOpen_ball.preimage hF)
    have hOB : O ⊆ (B p).source := fun _ hx => hx.1.1.1
    have hpO : (g p0 : X) ∈ O := by
      refine ⟨⟨⟨hsource aJo, hAC hpA⟩, hpR⟩, ?_⟩
      change F (g p0) ∈ ball p0 eta
      rw [hFg p0 (K.vertices_subset_space hpK)]
      exact mem_ball_self jh
    let b : X → V3 := fun x => B p x - B p (g p0)
    have hbO : IsOpen (b '' O) := by
      have he : b '' O = (Homeomorph.subRight (B p (g p0))) '' ((B p) '' O) := by
        rw [image_image]; rfl
      rw [he]
      exact (Homeomorph.subRight _).isOpenMap _ ((B p).isOpen_image_of_subset_source hOo hOB)
    let W := a ⁻¹' (b '' O)
    have hWo : IsOpen W := hbO.preimage a.continuous
    have hW0 : (0 : P2) ∈ W := ⟨g p0, hpO, by simp [b, ha0]⟩
    have cCD : W ⊆ ell '' N.space := by
      rintro w ⟨x, hx, hbx⟩
      have hxC : x ∈ C := interior_subset hx.1.1.2
      have hxR : x ∈ R := interior_subset hx.1.2
      have amE : B p x i.castSucc = 0 := by
        have he := congrArg (fun v : V3 => v i.castSucc) hbx
        have hpz : B p (g p0) i.castSucc = 0 := by
          fin_cases i
          · exact hpzero.1
          · exact hpzero.2
        simpa only [b, Pi.sub_apply, hpz, sub_zero, haz] using he
      have hxS := (blK i x (hOB hx)).mpr ⟨hxR, amE⟩
      have hFxS : F x ∈ (M (sheet i)).space :=
        (aer i (F x) (hFK x hxC)).mpr ((hgF x hxC).symm ▸ hxS)
      refine ⟨F x, cQ ⟨hFxS, hx.2⟩, ?_⟩
      change r (B p (g (F x)) - B p (g p0)) = w
      rw [hgF x hxC]
      change r (b x) = w
      rw [hbx, hra]
    have iTn : ell p0 = 0 := by simp [ell, f, r]
    have abns : ell p0 ∈ interior (ell '' N.space) := by
      rw [iTn]
      exact interior_maximal cCD hWo hW0
    obtain ⟨t, ht, u, hu, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI⟩ :=
      (M (sheet i)).iTo (kli i)
        (by simpa using hcard) hps ell hell ccn abns
    have htN : t ∈ N.faces := ⟨ht, by simpa only [Finset.insert_eq_of_mem (hst hps)] using ht⟩
    have huN : u ∈ N.faces := ⟨hu, by simpa only [Finset.insert_eq_of_mem (hsu hps)] using hu⟩
    have hsN : s ∈ N.faces := ⟨kli i, by simpa only [Finset.insert_eq_of_mem hps] using kli i⟩
    have hsign := hell.cWc ccn hsN htN huN
      (by simpa using hcard) htc huc hst hsu htu (LinearMap.fst ℝ ℝ ℝ).toAffineMap
      (by intro hz; have h := congrArg (fun L : P2 →ₗ[ℝ] ℝ => L (1, 0)) hz; norm_num at h)
      (by
        intro z hzs
        have cje : z ∈ ((M arc).jZ p0).space :=
          ((M arc).jZ p0).subset_space
            ⟨hs, by simpa only [Finset.insert_eq_of_mem hps] using hs⟩ hzs
        change f z i.rev.castSucc = 0
        rw [jU]
        fin_cases i
        · exact (cMz z cje).2
        · exact (cMz z cje).1)
    change (f (t.centroid ℝ id) i.rev.castSucc < 0 ∧ 0 < f (u.centroid ℝ id) i.rev.castSucc) ∨
      (0 < f (t.centroid ℝ id) i.rev.castSucc ∧ f (u.centroid ℝ id) i.rev.castSucc < 0) at hsign
    simp only [jU] at hsign
    rcases hsign with hsg | hsg
    · exact ⟨t, u, ht, hu, hst, hsu, by simpa using htc, by simpa using huc,
        htu, by simpa using hco, hI, hmI, hbI, hsg⟩
    · refine ⟨u, t, hu, ht, hsu, hst, by simpa using huc, by simpa using htc,
        htu.symm, ?_, ?_, ?_, ?_, hsg.2, hsg.1⟩
      · intro v hv hsv hvc
        exact (hco v hv hsv (by simpa using hvc)).symm
      · simpa only [pair_comm] using hI
      · simpa only [pair_comm] using hmI
      · simpa only [pair_comm] using hbI
  choose t u ht using abnq
  refine ⟨p, hps, hpR, bmC, hJR, dYm, aso, cUm, ace, t, u, ?_⟩
  intro i
  obtain ⟨htf, huf, hst, hsu, htc, huc, htu, hco, hI, hmI, hbI, hneg, hpos⟩ := ht i
  let I := (M (sheet i)).m6 s
  have hIs : I.space = J.space ∩ (M (sheet i)).space :=
    (K.aQO (M (sheet i)) (hMK (sheet i)) s).symm
  have hIq : I.space ∩ q = {(t i).centroid ℝ id, (u i).centroid ℝ id} := by
    rw [← J.cEv I
      (K.bG0 (M (sheet i)) (hMK (sheet i)) s) m
      ((M (sheet i)).bpt (kli i))]
    exact hbI
  have hzero : J.space ∩ {z | B p (g z) i.castSucc = 0} = I.space := by
    rw [hIs]
    ext z
    constructor
    · rintro ⟨hz, hzi⟩
      exact ⟨hz, (aer i z (hJK hz)).mpr
        ((blK i (g z) (hsource (bpr hz))).mpr ⟨interior_subset (hJR hz), hzi⟩)⟩
    · rintro ⟨hz, hzi⟩
      exact ⟨hz, ((blK i (g z) (hsource (bpr hz))).mp
        ((aer i z (hJK hz)).mp hzi)).2⟩
  have ajO : q ∩ {z | B p (g z) i.castSucc = 0} =
      {(t i).centroid ℝ id, (u i).centroid ℝ id} := by
    rw [← hIq, ← hzero]
    ext z
    exact ⟨fun h => ⟨⟨bmC.1 h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  exact ⟨htf, huf, hst, hsu, htc, huc, htu, hco, hIs, hI, hmI, hIq, hzero,
    ajO, hneg, hpos⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
abbrev aU6 {X ι : Type*} [Qb X]
    (e : ι → Qa X V3) (f : V2 → X) (R : Set X) (x y : V2) :=
  Annuli.arZ e f D2 R x y
theorem abpO
    {X Y ι : Type*} [Qb X] [Qb Y]
    {e : ι → Qa X V3} (d : V2 → Y) (p : Y → X)
    (hd : IsEmbedding (fun z : D2 ↦ d z))
    {R : Set X} {x y : V2} (hx : x ∈ D2) (hy : y ∈ D2)
    (hxy : p (d x) = p (d y)) (w : a3z p)
    (T : Qa X V3)
    (ae0 : (d x ∈ w.left.source ∧ d y ∈ w.right.source) ∨
      (d x ∈ w.right.source ∧ d y ∈ w.left.source))
    (hxT : p (d x) ∈ T.source) (hTw : T.source ⊆ w.target)
    (lV : ∀ k, (e k).symm.trans T ∈ jz V3)
    (hleft : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.left.source) ↔
      T z 0 = 0 ∧ z ∈ R)
    (hright : ∀ z ∈ T.source, z ∈ p '' (d '' D2 ∩ w.right.source) ↔
      T z 1 = 0 ∧ z ∈ R)
    (wD : T.source ⊆ interior R ∨
      ((∀ z ∈ T.source, z ∈ R ↔ 0 ≤ T z 2) ∧
        ∀ z ∈ T.source, z ∈ frontier R ↔ T z 2 = 0)) :
    Nonempty (aU6 e (p ∘ d) R x y) := by
  exact Annuli.q5q d p hd hx hy hxy w T ae0 hxT hTw
    lV hleft hright wD
end PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
open PoincareMT.aY.dO
theorem Step.abpf
    {M ι : Type*} [Qb M]
    {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
    {f : V2 → M} {r : M → ℝ} {C : Set M}
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {J : Subgroup (FundamentalGroup wS base)}
    (new : aSq t R wS base J)
    (hD2 : ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      step.projection (step.inclusion (new.map x)) =
        step.projection (step.inclusion (new.map y)) →
      ∃ (w : a3z (step.projection ∘ step.inclusion))
        (T : Qa s.Carrier V3),
        ((new.map x ∈ w.left.source ∧ new.map y ∈ w.right.source) ∨
          (new.map x ∈ w.right.source ∧ new.map y ∈ w.left.source)) ∧
        step.projection (step.inclusion (new.map x)) ∈ T.source ∧
        T.source ⊆ w.target ∧
        (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.left.source) ↔
            T z 0 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (∀ z ∈ T.source,
          z ∈ (step.projection ∘ step.inclusion) '' (new.map '' D2 ∩ w.right.source) ↔
            T z 1 = 0 ∧ z ∈ s.projection ⁻¹' R) ∧
        (T.source ⊆ interior (s.projection ⁻¹' R) ∨
          ((∀ z ∈ T.source, z ∈ s.projection ⁻¹' R ↔ 0 ≤ T z 2) ∧
            ∀ z ∈ T.source, z ∈ frontier (s.projection ⁻¹' R) ↔ T z 2 = 0))) :
    ∀ x ∈ D2, ∀ y ∈ D2, x ≠ y →
      (step.projection ∘ step.inclusion ∘ new.map) x =
        (step.projection ∘ step.inclusion ∘ new.map) y →
      Nonempty (aU6 s.charts (step.projection ∘ step.inclusion ∘ new.map)
        (s.projection ⁻¹' R) x y) := by
  intro x hx y hy hne hxy
  obtain ⟨w, T, ae0, hxT, hTw, lV, hleft, hright, wD⟩ :=
    hD2 x hx y hy hne hxy
  exact abpO new.map
    (step.projection ∘ step.inclusion) new.embedding hx hy hxy w T ae0 hxT hTw
      lV hleft hright wD
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Step.kkZ
    {s t : Stage e S f r C} (step : Step s t)
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {j : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    (hji : IsEmbedding (fun x : K.space => j x)) :
    ∃ (L : SimplicialComplex ℝ (V2 × V2)) (G : SimplicialComplex ℝ V2)
      (H : L.space ≃ₜ G.space),
      L.faces.Finite ∧ G.faces.Finite ∧
      L.space = {z | z.1 ∈ K.space ∧ z.2 ∈ K.space ∧
        step.projection (step.inclusion (j z.1)) =
          step.projection (step.inclusion (j z.2)) ∧ z.1 ≠ z.2} ∧
      G.space = {x | x ∈ K.space ∧ ∃ y ∈ K.space, x ≠ y ∧
        step.projection (step.inclusion (j x)) = step.projection (step.inclusion (j y))} ∧
      H.f8 ∧ H.symm.f8 ∧ ∀ z : L.space, (H z : V2) = z.val.1 := by
  obtain ⟨L, hL, hLs⟩ := step.abpd K hK hj hji
  let p : K.space → s.Carrier := fun x => step.projection (step.inclusion (j x))
  have j4 : Function.Injective (fun x : K.space => step.inclusion (j x)) :=
    step.cTR.isEmbedding.injective.comp hji.injective
  have aiS (y : s.Carrier) : (p ⁻¹' {y}).Finite ∧ (p ⁻¹' {y}).ncard ≤ 2 := by
    have hfinite : (step.projection ⁻¹' {y}).Finite :=
      finite_of_ncard_pos (by rw [step.two y]; norm_num)
    have hbound := j4.mOm hfinite
    exact ⟨hbound.1, hbound.2.trans_eq (step.two y)⟩
  have fO : InjOn Prod.fst L.space := by
    intro z hz w hw heq
    rw [hLs] at hz hw
    let z' : K.space × K.space := (⟨z.1, hz.1⟩, ⟨z.2, hz.2.1⟩)
    let w' : K.space × K.space := (⟨w.1, hw.1⟩, ⟨w.2, hw.2.1⟩)
    have hzw : z' = w' := Function.rb6 (f := p)
      (fun y => (aiS y).1) (fun y => (aiS y).2)
      ⟨hz.2.2.1, fun h => hz.2.2.2 (congrArg Subtype.val h)⟩
      ⟨hw.2.2.1, fun h => hw.2.2.2 (congrArg Subtype.val h)⟩
      (Subtype.ext heq)
    exact Prod.ext heq (congrArg (fun q : K.space × K.space => (q.2 : V2)) hzw)
  let first : V2 × V2 →ᴬ[ℝ] V2 := (ContinuousLinearMap.fst ℝ V2 V2).toContinuousAffineMap
  have q7 := L.wY first
  let G := q7.afc fO
  have hG : G.faces.Finite := q7.apx fO hL
  have hGs : G.space = Prod.fst '' L.space := q7.akX fO
  have hPL := q7.afb hL
  obtain ⟨H₀, hH₀, f9D⟩ := hPL.akI fO
  let H : L.space ≃ₜ G.space := H₀.trans (Homeomorph.setCongr hGs.symm)
  have hH : H.f8 := hH₀.trans (Homeomorph.cD4 hGs.symm G hG hGs)
  refine ⟨L, G, H, hL, hG, hLs, ?_, hH, hH.symm, f9D⟩
  rw [hGs, hLs]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz.1, z.2, hz.2.1, hz.2.2.2, hz.2.2.1⟩
  · rintro ⟨hx, y, hy, hne, heq⟩
    exact ⟨(x, y), ⟨hx, hy, heq, hne⟩, rfl⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.aa1T
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
    {Q : OpenPartialHomeomorph t.Carrier V3}
    {B : OpenPartialHomeomorph s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (A : SimplicialComplex ℝ V2) (hA : A.space = Metric.sphere (0 : V2) 1)
    {face old : Finset V2} (n8 : face ∈ K.faces) (hold : old ∈ K.faces)
    (hmarked : boundary = true → face ∈ A.faces ∧ old ∈ A.faces)
    {a b : Finset V3} (ha : a.card ≤ face.card) (hb : b.card ≤ old.card)
    (hrank : Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
          (a.card - 1) + (b.card - 1)) :
    let d := Module.finrank ℝ
      ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction)
    2 ≤ a.card ∧ 2 ≤ b.card ∧ d ≤ 1 ∧
      (boundary = true → d = 0) ∧
      ((face.card ≤ 2 ∨ old.card ≤ 2) → d = 0) ∧
      (boundary = false → 3 ≤ a.card ∨ 3 ≤ b.card) := by
  have cwQ (c : Finset V2) (hc : c ∈ K.faces) : c.card ≤ 3 := by
    have hbound := (K.indep hc).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] using hbound
  have bXi (c : Finset V2) (hc : c ∈ A.faces) : c.card ≤ 2 := by
    have hint : interior A.space = ∅ := by rw [hA, interior_sphere']
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      A.fsQ hint hc
  exact bjO.mPD motion cwQ A bXi
    n8 hold hmarked ha hb hrank
end Geometry.aaU
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qp E] [Qb X]
open Classical in
theorem aa01
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    {R : Set X} (hFR : frontier R ⊆ R) (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ K.space, (g z : X) ∈ frontier R ↔ z ∈ A.space)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
      MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)))
    {p : E} (hp : p ∈ K.vertices) :
    let Q := K.aaQ {p}
    let L := Q.lJ.toPreAbstractSimplicialComplex
    (bNt L).Connected ∧
      Nat.card Q.vertices + Nat.card (Triangle L) =
        Nat.card (Edge L) + if p ∈ A.vertices then 1 else 2 := by
  classical
  let Q := K.aaQ {p}
  let L := Q.lJ.toPreAbstractSimplicialComplex
  obtain ⟨hpure, hconn, abz, aKZ, khg, aa02⟩ :=
    aa03 K A hK hAK kL
      hFR H g hg fq ac6 hp
  have hQ : Q.faces.Finite := SimplicialComplex.cwM hK {p}
  let : Fintype Q.vertices := (Q.asy hQ).fintype
  have u6 := Q.bns hQ hconn
  have htri := Q.eCE
    (Q.eCF hQ hpure hconn abz)
  have aJE := aa04
    K hK A H g hg fq ac6 hp
  have mMk (e : Edge L) :
      (azV L e).card =
        if insert p (e.val.map (Function.Embedding.subtype _)) ∈ A.faces then 1 else 2 := by
    rw [Q.cwO e]
    apply aKZ _ e.property.1
    simpa only [Finset.card_map] using e.property.2
  refine ⟨htri, ?_⟩
  by_cases hpA : p ∈ A.vertices
  · rw [if_pos hpA]
    refine Q.lJ.q0r
      u6 aJE ?_ htri.preconnected ?_
    · intro e
      rw [mMk e]
      split_ifs <;> omega
    · obtain ⟨e, he, hec, hcount⟩ := khg hpA
      let eg : Edge Q.toPreAbstractSimplicialComplex := ⟨e, he, hec⟩
      let ev : Edge L := (Q.aFD 2).symm eg
      refine ⟨ev, ?_⟩
      rw [Q.cwO ev]
      change {t : Finset E | t ∈ Q.faces ∧ t.card = 3 ∧
        ((Q.aFD 2).symm eg).val.map (Function.Embedding.subtype _) ⊆ t}.ncard = 1
      rw [Q.bQX]
      exact hcount
  · rw [if_neg hpA]
    refine Q.lJ.mOI
      u6 aJE ?_ htri
    intro e
    rw [Q.cwO e]
    apply aa02 hpA _ e.property.1
    simpa only [Finset.card_map] using e.property.2
end PoincareMT.aY
end
section
open Set Metric Topology wZ
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem aa81 {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) :
    ∃ r : C(m9 L d, m9 L d),
      (∀ p, depth L (r p) = 0) ∧
      ∀ p : m9 L d, depth L p = 0 → r p = p := by
  have hL : 0 < L := by linarith
  obtain ⟨e, he⟩ := cEp hL hd.le oT
  have ahb (q : Qn (4 * L) × Icc (-d) d) :
      depth L (e q) = (q.2 : ℝ) := by
    rw [he]
    exact bpu hL (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (abs_le.mpr q.2.property) (by norm_num)) oT) q.1
  let z : Icc (-d) d := ⟨0, by constructor <;> linarith⟩
  let r : C(m9 L d, m9 L d) :=
    ⟨fun p ↦ e ((e.symm p).1, z), e.continuous.comp
      ((continuous_fst.comp e.symm.continuous).prodMk continuous_const)⟩
  refine ⟨r, fun p ↦ ahb ((e.symm p).1, z), ?_⟩
  intro p hp
  have ht : ((e.symm p).2 : ℝ) = 0 := by
    rw [← ahb (e.symm p), e.apply_symm_apply, hp]
  have hz : ((e.symm p).1, z) = e.symm p := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext ht.symm
  change e ((e.symm p).1, z) = p
  rw [hz, e.apply_symm_apply]
theorem aa82
    {X : Type*} [Qb X] {S T : Set X} {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (hST : S ⊆ T)
    (a : m9 L d ≃ₜ T)
    (agG : ∀ p, (a p : X) ∈ S ↔ depth L p = 0) :
    ∃ r : C(T, S), ∀ x : S, r ⟨x, hST x.property⟩ = x := by
  obtain ⟨r0, hzero, hfix⟩ := aa81 hd oT
  let r : C(T, S) := ⟨fun x ↦ ⟨a (r0 (a.symm x)), (agG _).mpr (hzero _)⟩,
    (continuous_subtype_val.comp (a.continuous.comp
      (r0.continuous.comp a.symm.continuous))).subtype_mk _⟩
  refine ⟨r, ?_⟩
  intro x
  have hx : depth L (a.symm ⟨x, hST x.property⟩) = 0 := by
    apply (agG _).mp
    rw [a.apply_symm_apply]
    exact x.property
  apply Subtype.ext
  change (a (r0 (a.symm ⟨x, hST x.property⟩)) : X) = x
  rw [hfix _ hx, a.apply_symm_apply]
theorem aa3p
    {X : Type*} [Qb X] {S F T : Set X} {L d : ℝ}
    (hd : 0 < d) (oT : 4 * d < L) (hSF : S ⊆ F) (hFT : F ⊆ T)
    (a : m9 L d ≃ₜ T)
    (agG : ∀ p, (a p : X) ∈ S ↔ depth L p = 0)
    (gamma : Q2 ≃ₜ S) (e2p : C(Q2, F))
    (kN : ∀ x, (e2p x : X) = (gamma x : X)) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map e2p.continuous)) ≠ 1 := by
  obtain ⟨r, hr⟩ := aa82 hd oT (hSF.trans hFT) a agG
  let inclusion : C(F, T) :=
    ⟨fun x ↦ ⟨x, hFT x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let inverse : C(S, Q2) := ⟨gamma.symm, gamma.symm.continuous⟩
  let q : C(F, Q2) := inverse.comp (r.comp inclusion)
  apply mS3 e2p q
  intro x
  have heq : inclusion (e2p x) =
      (⟨gamma x, hFT (hSF (gamma x).property)⟩ : T) := Subtype.ext (kN x)
  change gamma.symm (r (inclusion (e2p x))) = x
  rw [heq, hr, gamma.symm_apply_apply]
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO.aef
local notation "C3" => ((ℝ × ℝ) × ℝ)
structure b7V {X : Type*} [Qb X]
    (wS : Set X) (τ : C3 → X) (b : ℝ) (t : unitInterval) where
  z : wS
  a : wS
  c : wS
  l : wS
  r : wS
  q4m : (z : X) = τ ((0, 0), (t : ℝ))
  fvb : (a : X) = τ ((-1, 1), (t : ℝ))
  fvc : (c : X) = τ ((1, 1), (t : ℝ))
  fvd : (l : X) = τ ((-1, -1), (t : ℝ))
  gUd : (r : X) = τ ((1, -1), (t : ℝ))
  ra : Path z a
  rc : Path z c
  rl : Path z l
  rr : Path z r
  U : Path a c
  L : Path l a
  R : Path r c
  q4n : ∀ s : unitInterval, (ra s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((-1, 1), (t : ℝ)) (s : ℝ))
  q4o : ∀ s : unitInterval, (rc s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((1, 1), (t : ℝ)) (s : ℝ))
  q4p : ∀ s : unitInterval, (rl s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((-1, -1), (t : ℝ)) (s : ℝ))
  q4q : ∀ s : unitInterval, (rr s : X) =
    τ (AffineMap.lineMap ((0, 0), (t : ℝ)) ((1, -1), (t : ℝ)) (s : ℝ))
  mR7 : ∀ s : unitInterval, (U s : X) = τ (strip b true ((t : ℝ), 2 * (s : ℝ) - 1))
  mRR : ∀ s : unitInterval, (L s : X) = τ (alternate b false ((t : ℝ), 2 * (s : ℝ) - 1))
  mRT : ∀ s : unitInterval, (R s : X) = τ (alternate b true ((t : ℝ), 2 * (s : ℝ) - 1))
  e2G : U.Homotopic (ra.symm.trans rc)
  e2H : L.Homotopic (rl.symm.trans ra)
  e2I : R.Homotopic (rr.symm.trans rc)
theorem gUc
    {X : Type*} [Qb X] {wS : Set X} (τ : C3 → X)
    (hτ : Qq τ iG)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    {b : ℝ} (hb : b < 1) (t : unitInterval) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    Nonempty (b7V wS τ b t) := by
  have hconv : Convex ℝ (a7l (t : ℝ)) :=
    ((convex_Icc (-1 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).prod
      (convex_singleton (t : ℝ))
  have ajU (x : a7l (t : ℝ)) : (x : C3) ∈ iG := by
    refine ⟨x.property.1, ?_⟩
    have hx : (x : C3).2 = (t : ℝ) := x.property.2
    rw [hx]
    exact t.property
  let f : C(a7l (t : ℝ), wS) :=
    { toFun := fun x ↦ ⟨τ x, bQ4 x (ajU x) (by
        have hx : (x : C3).2 = (t : ℝ) := x.property.2
        rwa [hx])⟩
      continuous_toFun :=
        (hτ.comp_continuous continuous_subtype_val ajU).subtype_mk _ }
  let a : a7l (t : ℝ) := ⟨((-1, 1), (t : ℝ)), by norm_num [a7l]⟩
  let c : a7l (t : ℝ) := ⟨((1, 1), (t : ℝ)), by norm_num [a7l]⟩
  let l : a7l (t : ℝ) := ⟨((-1, -1), (t : ℝ)), by norm_num [a7l]⟩
  let r : a7l (t : ℝ) := ⟨((1, -1), (t : ℝ)), by norm_num [a7l]⟩
  let radial (x : a7l (t : ℝ)) : Path (bYY t) x :=
    Path.cU9 (a7l (t : ℝ)) (bYY t) x
      (hconv.segment_subset (bYY t).property x.property)
  have abf (a9D positive : Bool) (x y : a7l (t : ℝ))
      (hx : (x : C3) = resolutionMap 0 a9D positive ((t : ℝ), -1))
      (hy : (y : C3) = resolutionMap 0 a9D positive ((t : ℝ), 1)) :
      ∃ P : Path x y,
        (∀ s : unitInterval, (P s : C3) =
          resolutionMap b a9D positive ((t : ℝ), 2 * (s : ℝ) - 1)) ∧
        (P.map f.continuous).Homotopic
          (((radial x).map f.continuous).symm.trans ((radial y).map f.continuous)) := by
    obtain ⟨x', y', P, _, _, hx', hy', hP, _, _, _, _⟩ :=
      aa9D (X := wS) hb t a9D positive
    have hxx : x = x' := Subtype.ext (hx.trans hx'.symm)
    have hyy : y = y' := Subtype.ext (hy.trans hy'.symm)
    let P' := P.cast hxx hyy
    have hhom : P'.Homotopic ((radial x).symm.trans (radial y)) :=
      Path.e2J hconv Subset.rfl P'
        ((radial x).symm.trans (radial y)) (fun s ↦ (P' s).property)
        (fun s ↦ (((radial x).symm.trans (radial y)) s).property)
    refine ⟨P', hP, ?_⟩
    have h := hhom.map f
    rw [Path.map_trans, ← Path.map_symm] at h
    exact h
  obtain ⟨U, hU, aa9E⟩ := abf false true a c
    (by norm_num [a, resolutionMap, strip, bEe, height])
    (by norm_num [c, resolutionMap, strip, bEe, height])
  obtain ⟨L, hL, aa9F⟩ := abf true false l a
    (by norm_num [l, resolutionMap, alternate, bEe, height])
    (by norm_num [a, resolutionMap, alternate, bEe, height])
  obtain ⟨R, hR, e2y⟩ := abf true true r c
    (by norm_num [r, resolutionMap, alternate, bEe, height])
    (by norm_num [c, resolutionMap, alternate, bEe, height])
  refine ⟨{
    z := f (bYY t), a := f a, c := f c, l := f l, r := f r
    q4m := rfl, fvb := rfl, fvc := rfl, fvd := rfl, gUd := rfl
    ra := (radial a).map f.continuous, rc := (radial c).map f.continuous
    rl := (radial l).map f.continuous, rr := (radial r).map f.continuous
    U := U.map f.continuous, L := L.map f.continuous, R := R.map f.continuous
    q4n := fun _ ↦ rfl, q4o := fun _ ↦ rfl
    q4p := fun _ ↦ rfl, q4q := fun _ ↦ rfl
    mR7 := ?_, mRR := ?_, mRT := ?_
    e2G := aa9E, e2H := aa9F, e2I := e2y }⟩
  · intro s
    exact congrArg τ (hU s)
  · intro s
    exact congrArg τ (hL s)
  · intro s
    exact congrArg τ (hR s)
theorem aa9c
    {X : Type*} [TopologicalSpace X] {wS : Set X} (τ : C3 → X)
    (hτ : ContinuousOn τ iG)
    (bQ4 : ∀ z ∈ iG, z.2 = 0 ∨ z.2 = 1 → τ z ∈ wS)
    {b : ℝ} (hb : b < 1) :
    ∃ (E0 : b7V wS τ b 0)
      (E1 : b7V wS τ b 1),
      (∀ (base : wS) (p : Path base E0.z) (q : Path base E1.z)
        (a : Path E0.a E1.a) (β : Path E1.r E1.l)
        (c : Path E1.c E0.c) (d : Path E0.l E0.r),
        let A := awt (p.trans E0.ra) (q.trans E1.ra) a
        let B := awt (q.trans E1.rr) (q.trans E1.rl) β
        let C := awt (q.trans E1.rc) (p.trans E0.rc) c
        let D := awt (p.trans E0.rl) (p.trans E0.rr) d
        awt (p.trans E0.ra) (p.trans E0.ra)
            (((a.trans E1.U).trans c).trans E0.U.symm) = A * C ∧
          awt (p.trans E0.ra) (p.trans E0.ra)
            (((((((a.trans E1.L.symm).trans β.symm).trans E1.R).trans c).trans
              E0.R.symm).trans d.symm).trans E0.L) = A * B⁻¹ * C * D⁻¹) ∧
      (∀ (base : wS) (p : Path base E0.z) (q : Path base E1.z)
        (a : Path E1.a E0.a) (β : Path E0.r E1.l)
        (c : Path E1.c E0.c) (d : Path E0.l E1.r),
        let A := awt (q.trans E1.ra) (p.trans E0.ra) a
        let B := awt (p.trans E0.rr) (q.trans E1.rl) β
        let C := awt (q.trans E1.rc) (p.trans E0.rc) c
        let D := awt (p.trans E0.rl) (q.trans E1.rr) d
        awt (q.trans E1.ra) (q.trans E1.ra)
            (((a.trans E0.U).trans c.symm).trans E1.U.symm) = A * C⁻¹ ∧
          awt (q.trans E1.ra) (q.trans E1.ra)
            (((((((a.trans E0.L.symm).trans d).trans E1.R).trans c).trans
              E0.R.symm).trans β).trans E1.L) = A * D * C * B) := by
  obtain ⟨E0⟩ := gUc τ hτ bQ4 hb 0 (Or.inl rfl)
  obtain ⟨E1⟩ := gUc τ hτ bQ4 hb 1 (Or.inr rfl)
  refine ⟨E0, E1, ?_, ?_⟩
  · intro base p q a β c d
    exact aa4E p q E0.ra E0.rc E0.rl E0.rr
      E1.ra E1.rc E1.rl E1.rr E0.U E0.L E0.R E1.U E1.L E1.R
      E0.e2G E0.e2H E0.e2I
      E1.e2G E1.e2H E1.e2I a β c d
  · intro base p q a β c d
    exact aa4F p q E0.ra E0.rc E0.rl E0.rr
      E1.ra E1.rc E1.rl E1.rr E0.U E0.L E0.R E1.U E1.L E1.R
      E0.e2G E0.e2H E0.e2I
      E1.e2G E1.e2H E1.e2I a β c d
end PoincareMT.aY.dO.aef
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
  {Q : Qa t.Carrier V3}
  {B : Qa s.Carrier V3} {J : SimplicialComplex ℝ V3}
  {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
theorem bBs.dII
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    {ajg : V2 → t.Carrier} (heq : EqOn ajg j K₀.space)
    (a : K₀.faces) :
    (motion.targets a).space = B ''
      (((step.projection ∘ step.inclusion) ∘ ajg) ''
        convexHull ℝ (a.val : Set V2) ∩ B.source) ∩ motion.support.space := by
  have himage : ((step.projection ∘ step.inclusion) ∘ ajg) ''
      convexHull ℝ (a.val : Set V2) =
      ((step.projection ∘ step.inclusion) ∘ j) '' convexHull ℝ (a.val : Set V2) :=
    image_congr (fun x hx => congrArg (step.projection ∘ step.inclusion)
      (heq (K₀.convexHull_subset_space a.property hx)))
  rw [himage]
  exact motion.e3b a
theorem bBs.c48
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    {ajg : V2 → t.Carrier}
    (heq : EqOn ajg (motion.ambient 1 ∘ j) K₁.space)
    {x : V2} (hx : x ∈ K₁.space) (hxQ : j x ∈ Q.source)
    (hxC : Q (j x) ∈ motion.support.space) :
    Q (ajg x) = motion.coordinates.map 1 (Q (j x)) := by
  have lU : motion.coordinates.map 1 (Q (j x)) ∈ motion.support.space :=
    (motion.coordinates.carrier 1).subset
      (mem_image_of_mem (motion.coordinates.map 1) hxC)
  rw [heq hx]
  change Q (motion.ambient 1 (j x)) = motion.coordinates.map 1 (Q (j x))
  rw [motion.dgU 1 hxQ]
  exact Q.right_inv (motion.cVO lU)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
abbrev e2h (t : Stage e S f r C) (K : SimplicialComplex ℝ V2)
    (U : K.faces → Set t.Carrier) (R wS : Set M) :=
  c5B t K U R wS (Metric.sphere (0 : V2) 1)
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.e3a
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} (hK : K.faces.Finite)
    {face : Finset V2} (n8 : face ∈ K.faces)
    (hsucc : K₁.space = K₀.space ∪ convexHull ℝ (face : Set V2))
    {j : V2 → t.Carrier} (hj : e5 t.charts j K.space)
    {Q : Qa t.Carrier V3}
    (hQ : ∀ k, (t.charts k).symm.trans Q ∈ jz V3)
    {B : Qa s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary) :
    ∃ L : SimplicialComplex ℝ V3,
      L.faces.Finite ∧
      L.space = Q '' (j '' convexHull ℝ (face : Set V2) ∩ Q.source) ∩
        motion.support.space ∧
      (∀ a ∈ L.faces, a.card ≤ face.card) ∧
      ∀ a ∈ motion.aJV.faces, a ∉ motion.aH3.faces →
        convexHull ℝ (a : Set V3) ⊆ L.space ∧ a.card ≤ face.card := by
  obtain ⟨L, hL, hLs, hbound⟩ := hj.gRN K hK n8 Q hQ
    motion.support motion.duA motion.cVO
  have hcover : motion.aJV.space ⊆ motion.aH3.space ∪ L.space := by
    intro z hz
    have bWP : z ∈ Q '' (j '' K₁.space ∩ Q.source) ∩ motion.support.space := by
      rw [← motion.ayU, ← motion.dux]
      exact hz
    obtain ⟨⟨y, ⟨⟨x, hx, rfl⟩, fvR⟩, hvalue⟩, c8x⟩ := bWP
    rcases hsucc.subset hx with ajL | iTP
    · left
      rw [motion.bU8, motion.ci5]
      exact ⟨⟨j x, ⟨mem_image_of_mem j ajL, fvR⟩, hvalue⟩, c8x⟩
    · right
      rw [hLs]
      exact ⟨⟨j x, ⟨mem_image_of_mem j iTP, fvR⟩, hvalue⟩, c8x⟩
  refine ⟨L, hL, hLs, hbound, ?_⟩
  intro a ha hnot
  have hsub := motion.aJV.mV9
    motion.aH3 motion.cw5 (L.adC hL).isClosed
    hcover ha hnot
  exact ⟨hsub, motion.aJV.dta
    L hL ha hsub hbound⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {M ι : Type*} [Qb M]
  {e : ι → Qa M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bBs.f9L
    {s t : Stage e S f r C} {step : Step s t}
    {K K₀ K₁ : SimplicialComplex ℝ V2} {j : V2 → t.Carrier}
    {Q : Qa t.Carrier V3}
    {B : Qa s.Carrier V3} {J : SimplicialComplex ℝ V3}
    {U : K.faces → Set t.Carrier} {R wS : Set M} {boundary : Bool}
    (motion : bBs step K K₀ K₁ j Q B J U R wS boundary)
    (old : K₀.faces) {w : V3}
    (hsource : w ∈ motion.coordinates.map 1 '' motion.source.space)
    (hfree : w ∉ motion.bQZ.space)
    (htarget : w ∈ (motion.targets old).space) :
    ∃ a b : Finset V3,
      a ∈ motion.aJV.faces ∧ a ∉ motion.aH3.faces ∧
      b ∈ (motion.targets old).faces ∧
      w ∈ intrinsicInterior ℝ
        (convexHull ℝ (motion.coordinates.map 1 '' (a : Set V3))) ∧
      w ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set V3)) ∧
      affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) =
        motion.plane ∧
      b.card ≤ old.val.card ∧
      Module.finrank ℝ ((affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊓
        affineSpan ℝ (b : Set V3)).direction) + Module.finrank ℝ motion.plane.direction =
        (a.card - 1) + (b.card - 1) := by
  have hfinite : motion.aJV.faces.Finite :=
    motion.duy.subset motion.cw6
  have aWW : motion.aJV.n9 (motion.coordinates.map 1) :=
    fun a ha => motion.bQ6 a (motion.cw6 ha)
  have hfix : EqOn (motion.coordinates.map 1) id motion.aH3.space :=
    fun z hz => motion.coordinates.a4Q 1 z (motion.bU8.subset hz)
  have exx : w ∈ motion.coordinates.map 1 '' motion.aJV.space := by
    rw [motion.dux]
    exact hsource
  have fYm : w ∉ motion.aH3.space :=
    fun hw => hfree (motion.bU8.subset hw)
  obtain ⟨a, ha, ha0, hwa, fvS, aM5, hcard, hind⟩ :=
    SimplicialComplex.n9.mWa hfinite aWW
      (motion.coordinates.map 1).injective.injOn motion.aH3 hfix exx fYm
  obtain ⟨b, hb, hwb⟩ := (motion.targets old).aYl
    (motion.cMA old) htarget
  have hspan : affineSpan ℝ
      (motion.coordinates.map 1 '' (a : Set V3) ∪ (b : Set V3)) = motion.plane := by
    rcases motion.position old a ha ha0 b hb with hspan | hdis
    · exact hspan
    · exact False.elim (Set.disjoint_left.mp hdis hwa (intrinsicInterior_subset hwb))
  have cLP : a.card = (a.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr (motion.aJV.nonempty_of_mem_faces ha)
    omega
  have cpK : b.card = (b.card - 1) + 1 := by
    have hpos := Finset.card_pos.mpr ((motion.targets old).nonempty_of_mem_faces hb)
    omega
  have hrange : range ((↑) : fvS → V3) =
      motion.coordinates.map 1 '' (a : Set V3) := Subtype.range_coe.trans aM5
  have iTQ : Module.finrank ℝ
      (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3))).direction = a.card - 1 := by
    rw [direction_affineSpan]
    have h := hind.finrank_vectorSpan (n := a.card - 1)
      (show Fintype.card fvS = (a.card - 1) + 1 by
        simpa only [Fintype.card_coe] using hcard.trans cLP)
    rw [hrange] at h
    exact h
  have iTR : Module.finrank ℝ (affineSpan ℝ (b : Set V3)).direction = b.card - 1 :=
    (motion.targets old).bzb hb cpK
  have hjoin : affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)) ⊔
      affineSpan ℝ (b : Set V3) = motion.plane := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have hrank := AffineSubspace.kj4
    (affineSpan ℝ (motion.coordinates.map 1 '' (a : Set V3)))
    (affineSpan ℝ (b : Set V3))
      (convexHull_subset_affineSpan (s := motion.coordinates.map 1 '' (a : Set V3))
        (intrinsicInterior_subset hwa))
      (convexHull_subset_affineSpan (s := (b : Set V3)) (intrinsicInterior_subset hwb))
  rw [hjoin, iTQ, iTR] at hrank
  exact ⟨a, b, ha, ha0, hb, hwa, hwb, hspan, motion.eDw old b hb, hrank⟩
end Geometry.aaU
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qb E]
theorem acYX
    {d b R : Set E} (H : E ≃ₜ E) {A r upper : E → ℝ} {f : E → E} {a c : ℝ}
    (aiW : d ⊆ {x | A x = 0}) (hc : 0 < c)
    (hfix : ∀ x ∈ R, H x = x)
    (tW : ∀ x ∈ b, a ≤ r x → c < upper x)
    (kS : ∀ x ∈ (b ∩ {x | r x ≤ a}) ∩ {x | c ≤ upper x},
      f x ∈ R ↔ upper x = c) :
    ((((H '' d) ∩ {x | A x = c}) ∪
      f '' ((b ∩ {x | r x ≤ a}) ∩ {x | c ≤ upper x})) ∩ R) =
      f '' (b ∩ {x | upper x = c}) := by
  obtain ⟨_, _, o9⟩ := i4z tW
  ext y
  constructor
  · rintro ⟨hy, hyR⟩
    rcases hy with ⟨⟨x, hx, rfl⟩, hAx⟩ | ⟨x, hx, rfl⟩
    · have hHx : H x = x := H.injective (hfix _ hyR)
      have hc0 : c = 0 := hAx.symm.trans ((congrArg A hHx).trans (aiW hx))
      exact False.elim (hc.ne' hc0)
    · exact ⟨x, ⟨hx.1.1, (kS x hx).mp hyR⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Or.inr (mem_image_of_mem f (o9 hx)), (kS x (o9 hx)).mpr hx.2⟩
end Homeomorph
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
private theorem rMH {a b : ℝ}
    (hz : a = 0 ↔ b = 0) (hp : 0 ≤ a ↔ 0 ≤ b) : a ≤ 0 ↔ b ≤ 0 := by
  constructor
  · intro ha
    by_contra hb
    have hbpos : 0 < b := lt_of_not_ge hb
    have ha0 : a = 0 := le_antisymm ha (hp.mpr hbpos.le)
    exact hbpos.ne' (hz.mp ha0)
  · intro hb
    by_contra ha
    have hapos : 0 < a := lt_of_not_ge ha
    have hb0 : b = 0 := le_antisymm hb (hp.mp hapos.le)
    exact hapos.ne' (hz.mpr hb0)
theorem acKF
    (K : SimplicialComplex ℝ ((ℝ × ℝ) × ℝ)) (hK : K.faces.Finite)
    (hz : (0 : (ℝ × ℝ) × ℝ) ∈ K.vertices)
    (hint : (0 : (ℝ × ℝ) × ℝ) ∈ interior K.space)
    (c : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (Fin 3 → ℝ)) :
    (∀ j : Bool, c8 (ℝ × ℝ)
      ((K.link 0).space ∩ {x | if j then x.2 ≤ 0 else 0 ≤ x.2})
      ((K.link 0).space ∩ {x | x.2 = 0})) ∧
    ∀ i j : Bool, c8 (ℝ × ℝ)
      ((K.link 0).space ∩ {x | (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧
        (if j then x.2 ≤ 0 else 0 ≤ x.2)})
      (((K.link 0).space ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
        ((K.link 0).space ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)})) := by
  classical
  let A : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let B : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
  let F : Bool → ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := fun j => if j then B else A
  obtain ⟨C, _, H, hC, hcv, hC0, _, _, hH, fq, hmarks⟩ :=
    K.fuw hK hz hint c F
  obtain ⟨g, ⟨J, hJ, hJC, hg⟩, hginv⟩ := hH.symm
  have fdV : fF g C := ⟨J, hJ, hJC, hg⟩
  have aEK (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) : g x ∈ (K.jZ 0).space := by
    rw [← hginv ⟨x, hx⟩]
    exact (H.symm ⟨x, hx⟩).property
  have yI (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (H ⟨g x, aEK x hx⟩ : (ℝ × ℝ) × ℝ) = x := by
    have he : (⟨g x, aEK x hx⟩ : (K.jZ 0).space) = H.symm ⟨x, hx⟩ :=
      Subtype.ext (hginv ⟨x, hx⟩).symm
    rw [he, H.apply_symm_apply]
  have wL (x : (K.jZ 0).space) : g (H x) = x := by
    rw [← hginv (H x), H.symm_apply_apply]
  have hginj : InjOn g C := by
    intro x hx y hy hxy
    have he : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hginv] using hxy
    exact congrArg Subtype.val (H.symm.injective he)
  have hX (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (x.1.1 = 0 ↔ (g x).1.1 = 0) ∧ (0 ≤ x.1.1 ↔ 0 ≤ (g x).1.1) := by
    have h := hmarks false ⟨g x, aEK x hx⟩
    change ((H ⟨g x, aEK x hx⟩ : (ℝ × ℝ) × ℝ).1.1 = 0 ↔ (g x).1.1 = 0) ∧
      (0 ≤ (H ⟨g x, aEK x hx⟩ : (ℝ × ℝ) × ℝ).1.1 ↔ 0 ≤ (g x).1.1) at h
    rwa [yI x hx] at h
  have hZ (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (x.2 = 0 ↔ (g x).2 = 0) ∧ (0 ≤ x.2 ↔ 0 ≤ (g x).2) := by
    have h := hmarks true ⟨g x, aEK x hx⟩
    change ((H ⟨g x, aEK x hx⟩ : (ℝ × ℝ) × ℝ).2 = 0 ↔ (g x).2 = 0) ∧
      (0 ≤ (H ⟨g x, aEK x hx⟩ : (ℝ × ℝ) × ℝ).2 ↔ 0 ≤ (g x).2) at h
    rwa [yI x hx] at h
  have hXs (i : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ↔
        (if i then (g x).1.1 ≤ 0 else 0 ≤ (g x).1.1) := by
    cases i
    · exact (hX x hx).2
    · exact rMH (hX x hx).1 (hX x hx).2
  have hZs (j : Bool) (x : (ℝ × ℝ) × ℝ) (hx : x ∈ C) :
      (if j then x.2 ≤ 0 else 0 ≤ x.2) ↔
        (if j then (g x).2 ≤ 0 else 0 ≤ (g x).2) := by
    cases j
    · exact (hZ x hx).2
    · exact rMH (hZ x hx).1 (hZ x hx).2
  have bc1 : (K.link 0).space ⊆ (K.jZ 0).space :=
    zV (K.c4x 0)
  have himage (P : ((ℝ × ℝ) × ℝ) → Prop)
      (hP : ∀ x ∈ C, P x ↔ P (g x)) :
      g '' (frontier C ∩ {x | P x}) = (K.link 0).space ∩ {x | P x} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxC := hC.isClosed.frontier_subset hx.1
      refine ⟨(fq ⟨g x, aEK x hxC⟩).mpr ?_, (hP x hxC).mp hx.2⟩
      rw [yI x hxC]
      exact hx.1
    · intro hy
      let z : (K.jZ 0).space := ⟨y, bc1 hy.1⟩
      refine ⟨H z, ⟨(fq z).mp hy.1, ?_⟩, wL z⟩
      apply (hP (H z) (H z).property).mpr
      rw [wL z]
      exact hy.2
  have hpull (P Q : ((ℝ × ℝ) × ℝ) → Prop)
      (hP : ∀ x ∈ C, P x ↔ P (g x)) (hQ : ∀ x ∈ C, Q x ↔ Q (g x))
      (hb : c8 (ℝ × ℝ)
        (frontier C ∩ {x | P x}) (frontier C ∩ {x | Q x})) :
      c8 (ℝ × ℝ)
        ((K.link 0).space ∩ {x | P x}) ((K.link 0).space ∩ {x | Q x}) := by
    have hr := hb.aqT fdV
      (show frontier C ∩ {x | P x} ⊆ C from
        fun _ hx => hC.isClosed.frontier_subset hx.1) hginj
    simpa only [himage P hP, himage Q hQ] using hr
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) =
      Module.finrank ℝ (ℝ × ℝ) + 1 := by simp [Module.finrank_prod]
  obtain ⟨_, qn, _, hqn, _, _, _, hqnB⟩ :=
    hC.gXx hcv hC0 A (-B)
      (v := ((0, 0), -1)) rfl (by norm_num [B])
  obtain ⟨_, qp, _, hqp, _, _, _, hqpB⟩ :=
    hC.gXx hcv hC0 A B
      (v := ((0, 0), 1)) rfl (by norm_num [B])
  have hcap (j : Bool) : c8 (ℝ × ℝ)
      (frontier C ∩ {x | if j then x.2 ≤ 0 else 0 ≤ x.2})
      (frontier C ∩ {x | x.2 = 0}) := by
    cases j
    · exact J.ciR hJ hC hcv hJC
        B.toAffineMap ⟨qn, hqn, neg_pos.mp hqnB⟩ ⟨0, hC0, B.map_zero⟩ hdim
    · have h := J.ciR hJ hC hcv hJC
        (-B).toAffineMap (F := ℝ × ℝ) ⟨qp, hqp, neg_neg_of_pos hqpB⟩
        ⟨0, hC0, (-B).map_zero⟩ hdim
      simpa only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, neg_nonneg,
        neg_eq_zero, B, LinearMap.snd_apply, ite_true] using h
  obtain ⟨hn, hnC⟩ := hC.c5G hcv hC0
    (show (((0, -1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  obtain ⟨hp, hpC⟩ := hC.c5G hcv hC0
    (show (((0, 1), 0) : (ℝ × ℝ) × ℝ) ≠ 0 by norm_num)
  let a := -(gauge C (((0, -1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  let b := (gauge C (((0, 1), 0) : (ℝ × ℝ) × ℝ))⁻¹
  have ha : a < 0 := neg_neg_of_pos hn
  have hb : 0 < b := hp
  have haC : ((0, a), 0) ∈ frontier C := by simpa [a, smul_eq_mul] using hnC
  have hbC : ((0, b), 0) ∈ frontier C := by simpa [b, smul_eq_mul] using hpC
  obtain ⟨_, _, afR⟩ := J.klp
    hJ hC hcv hJC hC0 ha hb haC hbC
  refine ⟨?_, ?_⟩
  · intro j
    exact hpull _ _ (hZs j) (fun x hx => (hZ x hx).1) (hcap j)
  · intro i j
    let P : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
      (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1) ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)
    let Q : ((ℝ × ℝ) × ℝ) → Prop := fun x =>
      (x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)) ∨
        (x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1))
    have lW (S : Set ((ℝ × ℝ) × ℝ)) :
        (S ∩ {x | x.1.1 = 0 ∧ (if j then x.2 ≤ 0 else 0 ≤ x.2)}) ∪
          (S ∩ {x | x.2 = 0 ∧ (if i then x.1.1 ≤ 0 else 0 ≤ x.1.1)}) =
          S ∩ {x | Q x} := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, Q]
      tauto
    have hq := afR i j
    rw [lW] at hq
    rw [lW]
    exact hpull P Q (fun x hx => (hXs i x hx).and (hZs j x hx))
      (fun x hx => ((hX x hx).1.and (hZs j x hx)).or
        ((hZ x hx).1.and (hXs i x hx))) hq
end Geometry.SimplicialComplex
end
section
open Set Topology Geometry
namespace wZ
theorem m59 {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    range (fun p : Qn (4 * L) × Ioo (-d) d =>
      aen L hL (p.1, p.2)) = depth L ⁻¹' Ioo (-d) d := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, rfl⟩
    change depth L (aen L hL (z, t)) ∈ Ioo (-d) d
    rw [bpu hL
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨t.property.1.le, t.property.2.le⟩) (by norm_num)) oT)]
    exact t.property
  · intro hx
    have hxs : x ∈ m9 L d :=
      arO.mpr ⟨hx.1.le, hx.2.le⟩
    rw [← gXs hL hd.le oT] at hxs
    obtain ⟨⟨z, t⟩, he⟩ := hxs
    have a2E : depth L x = (t : ℝ) := by
      rw [← he]
      exact bpu hL
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le.mpr t.property)
          (by norm_num)) oT) z
    have htopen : (t : ℝ) ∈ Ioo (-d) d := by
      rw [← a2E]
      exact hx
    exact ⟨(z, ⟨t, htopen⟩), he⟩
theorem rAn {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    IsOpenEmbedding (fun p : Qn (4 * L) × Ioo (-d) d =>
      aen L hL (p.1, p.2)) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have he := (kiU hd.le oT).isClosedEmbedding
    (cVJ hL oT)
  refine ⟨he.isEmbedding.comp
    (IsEmbedding.id.prodMap (IsEmbedding.inclusion Ioo_subset_Icc_self)), ?_⟩
  rw [m59 hL hd oT]
  exact isOpen_Ioo.preimage (f87 L)
theorem rMC {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    ∃ e : Qa (Qn (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (Qn (4 * L) × ℝ) → ℝ × ℝ) = aen L hL := by
  let U : Set (Qn (4 * L) × ℝ) := univ ×ˢ Ioo (-d) d
  let D : U ≃ₜ Qn (4 * L) × Ioo (-d) d :=
    (Homeomorph.Set.prod univ (Ioo (-d) d)).trans
      ((Homeomorph.Set.univ (Qn (4 * L))).prodCongr (Homeomorph.refl _))
  have he : IsOpenEmbedding (U.domRestrict (aen L hL)) :=
    (rAn hL hd oT).comp D.isOpenEmbedding
  have hi : InjOn (aen L hL) U := injOn_iff_injective.mpr he.injective
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict hi.toPartialEquiv
    (continuousOn_iff_continuous_domRestrict.mpr he.continuous)
    he.isOpenMap (isOpen_univ.prod isOpen_Ioo), rfl, rfl⟩
theorem iSx {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (oT : 4 * d < L) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    ∃ e : OpenPartialHomeomorph (AddCircle (4 * L) × ℝ) (ℝ × ℝ),
      e.source = univ ×ˢ Ioo (-d) d ∧
      (e : (AddCircle (4 * L) × ℝ) → ℝ × ℝ) = aen L hL ∧
      ∀ a : ℝ, ((AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
        (OpenPartialHomeomorph.refl ℝ)).trans e ∈ jz (ℝ × ℝ) := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  obtain ⟨e, heS, heval⟩ := rMC hL hd oT
  refine ⟨e, heS, heval, ?_⟩
  intro a
  let Q := (AddCircle.openPartialHomeomorphCoe (4 * L) a).prod
    (OpenPartialHomeomorph.refl ℝ)
  apply (amL (Q.trans e)).mpr
  have hPL := (gce hL hd oT).mono
    (Q.trans e).open_source (fun p hp => by
      have h := hp.2
      rw [heS] at h
      exact ⟨mem_univ _, h.2⟩)
  apply hPL.congr
  intro p _
  change aen L hL ((p.1 : AddCircle (4 * L)), p.2) = e (Q p)
  rw [heval]
  rfl
end wZ
end
section
open Set Filter Topology Geometry
namespace ayp
theorem acKK {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRB : R < B) :
    ∃ H : Qa Ambient Ambient,
      H.source = {x | ‖x‖ ∈ Ioo 0 B} ∧
      H.target = {y | ‖y‖ ∈ Ioo r B} ∧
      H ∈ jz Ambient ∧ EqOn H id (shell R B) := by
  let a : ℕ → ℝ
    | 0 => B
    | n + 1 => R * (1 / 2 : ℝ) ^ n
  let b : ℕ → ℝ
    | 0 => B
    | n + 1 => r + (R - r) * (1 / 2 : ℝ) ^ n
  have hR : 0 < R := hr.trans hrR
  have hB : 0 < B := hR.trans hRB
  have hpow (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have ha : StrictAnti a := by
    apply strictAnti_nat_of_succ_lt
    rintro (_ | n)
    · simpa only [a, pow_zero, mul_one] using hRB
    · dsimp only [a]
      rw [pow_succ]
      nlinarith [mul_pos hR (hpow n)]
  have hb : StrictAnti b := by
    apply strictAnti_nat_of_succ_lt
    rintro (_ | n)
    · dsimp [b]
      linarith
    · dsimp only [b]
      rw [pow_succ]
      nlinarith [mul_pos (sub_pos.mpr hrR) (hpow n)]
  have habove (n : ℕ) : 0 < a n := by
    cases n with
    | zero => exact hB
    | succ n => exact mul_pos hR (hpow n)
  have ekk (n : ℕ) : r < b n := by
    cases n with
    | zero => exact hrR.trans hRB
    | succ n =>
      dsimp only [b]
      linarith [mul_pos (sub_pos.mpr hrR) (hpow n)]
  have i4d := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have bEX : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [a, mul_zero] using i4d.const_mul R
  have c90 : Tendsto b atTop (𝓝 r) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [b, mul_zero, add_zero] using
      tendsto_const_nhds.add (i4d.const_mul (R - r))
  obtain ⟨H, hHS, hHT, hPL, hval⟩ := niL
    (c := 0) (d := r) le_rfl hr.le ha hb habove ekk bEX c90
  refine ⟨H, hHS, hHT, hPL, ?_⟩
  intro x hx
  have hx' : x ∈ shell (a 1) (a 0) := by
    simpa only [a, pow_zero, mul_one] using hx
  apply (hval 0 x hx').2
  · dsimp [a, b]
    ring
  · rfl
end ayp
end
section
open Set Filter Topology Geometry
namespace aJT
theorem acNn {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRB : R < B) :
    ∃ H : Qa (ℝ × ℝ) (ℝ × ℝ),
      H.source = {x | ‖x‖ ∈ Ioo 0 B} ∧
      H.target = {y | ‖y‖ ∈ Ioo r B} ∧
      H ∈ jz (ℝ × ℝ) ∧ EqOn H id (shell R B) := by
  let a : ℕ → ℝ
    | 0 => B
    | n + 1 => R * (1 / 2 : ℝ) ^ n
  let b : ℕ → ℝ
    | 0 => B
    | n + 1 => r + (R - r) * (1 / 2 : ℝ) ^ n
  have hR : 0 < R := hr.trans hrR
  have hB : 0 < B := hR.trans hRB
  have hpow (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have ha : StrictAnti a := by
    apply strictAnti_nat_of_succ_lt
    rintro (_ | n)
    · simpa only [a, pow_zero, mul_one] using hRB
    · dsimp only [a]
      rw [pow_succ]
      nlinarith [mul_pos hR (hpow n)]
  have hb : StrictAnti b := by
    apply strictAnti_nat_of_succ_lt
    rintro (_ | n)
    · dsimp [b]
      linarith
    · dsimp only [b]
      rw [pow_succ]
      nlinarith [mul_pos (sub_pos.mpr hrR) (hpow n)]
  have habove (n : ℕ) : 0 < a n := by
    cases n with
    | zero => exact hB
    | succ n => exact mul_pos hR (hpow n)
  have ekk (n : ℕ) : r < b n := by
    cases n with
    | zero => exact hrR.trans hRB
    | succ n =>
      dsimp only [b]
      linarith [mul_pos (sub_pos.mpr hrR) (hpow n)]
  have i4d := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have bEX : Tendsto a atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [a, mul_zero] using i4d.const_mul R
  have c90 : Tendsto b atTop (𝓝 r) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    simpa only [b, mul_zero, add_zero] using
      tendsto_const_nhds.add (i4d.const_mul (R - r))
  obtain ⟨H, hHS, hHT, hPL, hval⟩ := niL
    (c := 0) (d := r) le_rfl hr.le ha hb habove ekk bEX c90
  refine ⟨H, hHS, hHT, hPL, ?_⟩
  intro x hx
  have hx' : x ∈ shell (a 1) (a 0) := by
    simpa only [a, pow_zero, mul_one] using hx
  apply (hval 0 x hx').2
  · dsimp [a, b]
    ring
  · rfl
end aJT
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem f8.acSf
    {S B T d b k R s₀ s₁ : Set E} {upper g : E → ℝ}
    {C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T}
    (hC : C.f8) (A : E →ᵃ[ℝ] ℝ) {β : ℝ}
    (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β}) (hsS : s₀ ⊆ S)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hcap : d ∩ T = b) (hdR : Disjoint d R)
    (aVp : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (C p : E) ∈ R ↔ (p : E × ℝ).2 = upper (p : E × ℝ).1)
    (hs₀ : c8 (ℝ × ℝ) s₀ b) (hs₁ : IsClosed s₁)
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ ⊆ b)
    (aDA : b ⊆ {x | A x = 0})
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ b → (C p : E) ∈ s₀)
    (H : E ≃ₜ E) (hfix : ∀ x ∈ R, H x = x)
    (aD3 : ∀ x ∈ s₀, A x ≤ A (H x))
    (hneg : ∀ x ∈ s₀, A x < 0 → H x = x)
    (hB : B = b ∪ k) (hbk : Disjoint b k)
    (hgb : ∀ x ∈ b, g x = 1) (hgk : ∀ x ∈ k, g x = 0)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKk : K.space = k)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    {t c : ℝ} (hc : c ∈ Ioc (0 : ℝ) β) (hct : c < t)
    (aZf : ∀ x ∈ b, c < upper x) (hHb : ∀ x ∈ b, A (H x) = t)
    {L : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} ≃ₜ
      ((H '' T) ∩ {x | A x = c} : Set E)} (hL : L.f8)
    (cjF : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      (L x : E) ∈ R ↔ upper x = c)
    (hLp : ∀ x : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)},
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = (x : E) ∧ (L x : E) = H (C p) ∧
        (upper x = c ↔ (p : E × ℝ).2 = upper x)) :
    ∃ (f : E → E) (X Y : Set E),
      fF f {x | x ∈ B ∧ c ≤ upper x} ∧
      InjOn f {x | x ∈ B ∧ c ≤ upper x} ∧
      b ⊆ {x | x ∈ B ∧ c ≤ upper x} ∧
      s₀ ∩ {x | A x = c} = (f '' b) ∪ X ∧ Disjoint (f '' b) X ∧
      (H '' (s₀ ∪ d)) ∩ {x | A x = c} = ((H '' d) ∩ {x | A x = c}) ∪ Y ∧
      Disjoint ((H '' d) ∩ {x | A x = c}) Y ∧
      ∃ F : X ≃ₜ Y, F.f8 ∧
        ∀ x : ((R ∩ s₀) ∩ {x | A x = c} : Set E),
          ∃ y : X, (y : E) = x ∧ (F y : E) = x := by
  obtain ⟨f₀, f₁, hf₀, _, hinj, diw, gfr, hsource, hsep, e5R,
      F, hF, hFR, hFw⟩ := hC.acSg A ju
    hcap hdR aVp H hfix hB hbk hgb hgk K hK hKk J hJ hJR
    hc.1 hct aZf hHb hL cjF hLp
  let w : Set E := {x | x ∈ k ∧ c ≤ upper x}
  let Rc : Set E := R ∩ {x | A x = c}
  let X₀ : Set E := (f₀ '' w) ∪ Rc
  let Y₀ : Set E := ((H '' T) ∪ R) ∩ {x | A x = c}
  let X := X₀ ∩ s₀
  let Y := Y₀ ∩ (H '' s₀)
  have hwb : Disjoint w b := hbk.symm.mono_left (fun _ hx => hx.1)
  have h₀ (x : E) (hx : x ∈ w) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = x ∧ f₀ x = (C p : E) :=
    ⟨⟨(x, c), hB.symm.subset (Or.inr hx.1), hc.1.le, hx.2⟩, rfl,
      diw x (hB.symm.subset (Or.inr hx.1)) hx.2⟩
  have h₁ (x : E) (hx : x ∈ w) :
      ∃ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
        (p : E × ℝ).1 = x ∧ f₁ x = H (C p) := by
    let z : {x : E | x ∈ B ∧ c ∈ Icc (t * g x) (upper x)} :=
      ⟨x, hB.symm.subset (Or.inr hx.1),
        by simpa only [hgk x hx.1, mul_zero] using hc.1.le, hx.2⟩
    obtain ⟨p, hp, hv, _⟩ := hLp z
    exact ⟨p, hp, (gfr x hx.1 hx.2).trans hv⟩
  have hmem := C.acSh ju acR
    hs₀.isCompact.isClosed hs₁ hcover hinter aDA H (fun x hx => hfix x hx.1)
    hwb f₀ f₁ h₀ h₁ F hFR hFw
  have hcopy := hs₀
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K₀, hK₀, aw5, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨G, hG, axV⟩ := hF.acSi H hmem K₀ hK₀ aw5
  have acSj : f₀ '' b ⊆ s₀ := by
    rintro y ⟨x, hx, rfl⟩
    rw [diw x (hB.symm.subset (Or.inl hx)) (aZf x hx).le]
    exact aeG _ hx
  have hsrc : s₀ ∩ {x | A x = c} = (f₀ '' b) ∪ X := by
    have oL : ((T ∪ R) ∩ {x | A x = c}) ∩ s₀ = s₀ ∩ {x | A x = c} := by
      rw [← i3H hsS abC ⟨hc.1.le, hc.2⟩]
      ext x
      simp only [mem_inter_iff, mem_union]
      tauto
    rw [← oL, hsource, union_inter_distrib_right,
      inter_eq_left.mpr acSj]
  have hY : Y = ((H '' (T ∩ s₀)) ∪ (R ∩ s₀)) ∩ {x | A x = c} := by
    ext y
    constructor
    · rintro ⟨⟨hyT | hyR, hyc⟩, hys⟩
      · exact ⟨Or.inl ((image_inter H.injective).symm.subset ⟨hyT, hys⟩), hyc⟩
      · have hys₀ : y ∈ s₀ := by
          rw [← hfix y hyR, H.injective.mem_set_image] at hys
          exact hys
        exact ⟨Or.inr ⟨hyR, hys₀⟩, hyc⟩
    · rintro ⟨hy | hy, hyc⟩
      · have hboth := (image_inter H.injective).subset hy
        exact ⟨⟨Or.inl hboth.1, hyc⟩, hboth.2⟩
      · exact ⟨⟨Or.inr hy.1, hyc⟩, ⟨y, hy.2, hfix y hy.1⟩⟩
  have aKg : (H '' (s₀ ∪ d)) ∩ {x | A x = c} =
      ((H '' d) ∩ {x | A x = c}) ∪ Y := by
    rw [gZZ hsS abC H aD3 hneg hfix hc, hY,
      image_union]
    simp only [union_inter_distrib_right, union_assoc]
  refine ⟨f₀, X, Y, hf₀, hinj,
    fun x hx => ⟨hB.symm.subset (Or.inl hx), (aZf x hx).le⟩, hsrc,
    hsep.mono_right inter_subset_left, aKg, e5R.mono_right inter_subset_left,
    G, hG, ?_⟩
  intro x
  let y : X := ⟨x, Or.inr ⟨x.property.1.1, x.property.2⟩, x.property.1.2⟩
  exact ⟨y, rfl, (axV y).trans (hFR ⟨x, x.property.1.1, x.property.2⟩)⟩
end Homeomorph
end
section
open Set Geometry
namespace Set
variable {E F : Type*}
  [Qd E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qd F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem ac1G {ι : Type*} [Finite ι]
    (S R : ι → Set E) (T Q : ι → Set F)
    (hS : ∀ i, c8 (ℝ × ℝ) (S i) (R i))
    (hT : ∀ i, c8 (ℝ × ℝ) (T i) (Q i))
    {g : Set E} {h : Set F}
    (b3V : ∀ i, S i ∩ g = R i) (cKQ : ∀ i, T i ∩ h = Q i)
    (e50 : Pairwise (fun i j => S i ∩ S j ⊆ g))
    (bTd : Pairwise (fun i j => T i ∩ T j ⊆ h))
    (ekz : g ⊆ ⋃ i, S i) (e51 : h ⊆ ⋃ i, T i)
    (G : g ≃ₜ h) (hG : G.f8)
    (a7G : ∀ i (x : g), (x : E) ∈ R i ↔ (G x : F) ∈ Q i)
    (d u w : ι → Bool → Set E) (D U W : ι → Bool → Set F)
    (a b : ι → Bool → E) (A B : ι → Bool → F)
    (hd : ∀ i j, c8 (ℝ × ℝ) (d i j) (u i j ∪ w i j))
    (hds : ∀ i j, d i j ⊆ S i)
    (hD : ∀ i j, c8 (ℝ × ℝ) (D i j) (U i j ∪ W i j))
    (hDt : ∀ i j, D i j ⊆ T i)
    (hu : ∀ i j, c8 ℝ (u i j) {a i j, b i j})
    (huR : ∀ i j, u i j ⊆ R i)
    (hw : ∀ i j, c8 ℝ (w i j) {a i j, b i j})
    (hab : ∀ i j, a i j ≠ b i j)
    (kZ : ∀ i j, w i j \ {a i j, b i j} ⊆ S i \ R i)
    (hU : ∀ i j, c8 ℝ (U i j) {A i j, B i j})
    (hUQ : ∀ i j, U i j ⊆ Q i)
    (hW : ∀ i j, c8 ℝ (W i j) {A i j, B i j})
    (hAB : ∀ i j, A i j ≠ B i j)
    (bwM : ∀ i j, W i j \ {A i j, B i j} ⊆ T i \ Q i)
    (hdis : ∀ i, Disjoint (d i false) (d i true))
    (bc2 : ∀ i, Disjoint (D i false) (D i true))
    (e : ∀ i j, d i j ≃ₜ D i j) (he : ∀ i j, (e i j).f8)
    (dvy : ∀ i j (x : d i j), (x : E) ∈ u i j ↔ (e i j x : F) ∈ U i j)
    (c56 : ∀ i j (x : d i j), (x : E) ∈ w i j ↔ (e i j x : F) ∈ W i j)
    (hagree : ∀ i j (x : u i j),
      (G ⟨x, ((b3V i).symm.subset (huR i j x.property)).2⟩ : F) =
        e i j ⟨x, (hd i j).1 (Or.inl x.property)⟩) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      (∀ i j (x : d i j),
        (H ⟨x, mem_iUnion.mpr ⟨i, hds i j x.property⟩⟩ : F) = e i j x) ∧
      (∀ x : g, H ⟨x, ekz x.property⟩ = ⟨G x, e51 (G x).property⟩) ∧
      (∀ i (x : ⋃ i, S i), (x : E) ∈ S i ↔ (H x : F) ∈ T i) ∧
      ∀ i j (x : ⋃ i, S i), (x : E) ∈ d i j ↔ (H x : F) ∈ D i j := by
  classical
  have hRg (i : ι) : R i ⊆ g := fun x hx => ((b3V i).symm.subset hx).2
  have hQh (i : ι) : Q i ⊆ h := fun x hx => ((cKQ i).symm.subset hx).2
  have hex (i : ι) : ∃ f : S i ≃ₜ T i, f.f8 ∧
      (∀ j (x : d i j), f ⟨x, hds i j x.property⟩ =
        ⟨e i j x, hDt i j (e i j x).property⟩) ∧
      (∀ x : R i, (f ⟨x, (hS i).1 x.property⟩ : F) = G ⟨x, hRg i x.property⟩) ∧
      ∀ x : S i, (x : E) ∈ R i ↔ (f x : F) ∈ Q i := by
    have hcopy := hS i
    have m5J := hG
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ := hcopy
    obtain ⟨_, ⟨J, hJ, hJg, _⟩, _⟩ := m5J
    obtain ⟨L, hL, hLR⟩ := K.a2f J hK hJ
    rw [hKS, hJg, b3V i] at hLR
    let bnd := G.aqz (hRg i) (hQh i) (a7G i)
    have aq1 : bnd.f8 :=
      hG.aqz (hRg i) (hQh i) (a7G i) L hL hLR
    obtain ⟨f, hf, hfd, hfr, _, hfmem⟩ :=
      (hS i).acPZ (hT i)
        (d i) (u i) (w i) (D i) (U i) (W i) (a i) (b i) (A i) (B i)
        (hd i) (hds i) (hD i) (hDt i)
        (hu i) (huR i) (hw i) (hab i) (kZ i)
        (hU i) (hUQ i) (hW i) (hAB i) (bwM i)
        (hdis i) (bc2 i) (e i) (he i) (dvy i) (c56 i)
        bnd aq1 (hagree i)
    exact ⟨f, hf, hfd, fun x => congrArg (fun y : T i => (y : F)) (hfr x), hfmem⟩
  choose f hf hfd hfr hfmem using hex
  obtain ⟨H, hH, hHf, hHG, aiE⟩ :=
    ac4k S R T Q b3V cKQ e50 bTd
      ekz e51 G a7G f hf hfmem hfr
  have aas (i : ι) (j : Bool) (x : d i j) :
      (H ⟨x, mem_iUnion.mpr ⟨i, hds i j x.property⟩⟩ : F) = e i j x :=
    (hHf i ⟨x, hds i j x.property⟩).trans
      (congrArg (fun y : T i => (y : F)) (hfd i j x))
  refine ⟨H, hH, aas, hHG, aiE, ?_⟩
  intro i j
  exact H.aH0 (e i j)
    ((hds i j).trans (subset_iUnion S i)) ((hDt i j).trans (subset_iUnion T i))
    (fun x => Subtype.ext (aas i j x))
end Set
end
section
open Set Geometry
namespace PoincareMT.aY
variable {E : Type*} [Qd E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem aaoX
    {s q w W : Set E} {a b : E}
    (hs : c8 (ℝ × ℝ) s q)
    (hw : c8 ℝ w {a, b})
    (hW : c8 ℝ W {a, b})
    (hab : a ≠ b) (ha : a ∈ q) (hb : b ∈ q)
    (kZ : w \ {a, b} ⊆ s \ q)
    (iMl : W \ {a, b} ⊆ s \ q)
    (e : w ≃ₜ W) (he : e.f8)
    (hfix : ∀ x : w, (x : E) ∈ ({a, b} : Set E) → (e x : E) = x)
    {b6M : Set E} (kO : Disjoint W b6M) :
    ∃ H : s ≃ₜ s, H.f8 ∧
      (∀ (x : w) (hx : (x : E) ∈ s),
        (H ⟨x, hx⟩ : E) = e x) ∧
      (∀ x : s, (x : E) ∈ q → H x = x) ∧
      (∀ x : s, (x : E) ∈ w ↔ (H x : E) ∈ W) ∧
      (∀ y : s, (y : E) ∈ b6M →
        (H.symm y : E) ∉ w) := by
  obtain ⟨H, hH, hmap, hq, hiff⟩ :=
    hs.aayi hw hW hab ha hb
      kZ iMl e he hfix
  refine ⟨H, hH, hmap, hq, hiff, ?_⟩
  intro y aayj hyw
  have hyW : (H (H.symm y) : E) ∈ W :=
    (hiff (H.symm y)).mp hyw
  have hyW' : (y : E) ∈ W := by
    rw [← congrArg Subtype.val (H.apply_symm_apply y)]
    exact hyW
  exact Set.disjoint_left.mp kO hyW' aayj
end PoincareMT.aY
end
section
open Set Geometry aDv
namespace PoincareMT.aY
theorem aat2
    {E V X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [TopologicalSpace X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s a : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (has : a ⊆ s) (ha2 : a.card = 2)
    (Q : OpenPartialHomeomorph X V) (A : E →ᴬ[ℝ] V)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E)))
    (G : SimplicialComplex ℝ V) (hG : G.faces.Finite)
    (hdim : ∀ b ∈ G.faces, b.card ≤ 2)
    (hGT : G.space ⊆ convexHull ℝ (A '' (s : Set E)))
    (hfinite : (G.space ∩ intrinsicFrontier ℝ (convexHull ℝ (A '' (s : Set E)))).Finite)
    (hinterior : ∀ v : G.vertices,
      (v : V) ∈ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 2)
    (ayC : ∀ v : G.vertices,
      (v : V) ∉ intrinsicInterior ℝ (convexHull ℝ (A '' (s : Set E))) →
        (G.lJ.pZ.neighborSet v).ncard = 1)
    (aqe : ∃ C : G.lJ.pZ.ConnectedComponent,
      (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
        convexHull ℝ (A '' (a : Set E))) :
    let I := {C : G.lJ.pZ.ConnectedComponent //
      (∃ v : C, (G.lJ.pZ.neighborSet v.val).ncard = 1) ∧
      Subtype.val '' {v : G.vertices | v ∈ C.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} ⊆
        convexHull ℝ (A '' (a : Set E))}
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] V) (R : V →ᴬ[ℝ] (ℝ × ℝ))
      (n : I → ℕ) (e : ∀ i, Fin (n i + 2) ≃ i.val) (P : ∀ i, Polygon (ℝ × ℝ) (n i + 3)),
      let p : ∀ i, Fin (n i + 2) → ℝ × ℝ := fun i j => R ((e i j).val : V)
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (affineSpan ℝ (A '' (s : Set E))) ∧
      F '' convexHull ℝ (range atV) = convexHull ℝ (A '' (s : Set E)) ∧
      F '' segment ℝ (0, 0) (1, 0) = convexHull ℝ (A '' (a : Set E)) ∧
      (∀ i, Function.Injective (p i)) ∧
      (∀ i (r s : Fin (n i + 1)),
        segment ℝ ((p i) r.castSucc) ((p i) r.succ) ∩
            segment ℝ ((p i) s.castSucc) ((p i) s.succ) ⊆
          convexHull ℝ (({(p i) r.castSucc, (p i) r.succ} : Set (ℝ × ℝ)) ∩
            {(p i) s.castSucc, (p i) s.succ})) ∧
      (∀ i j, 0 ≤ (p i j).2) ∧
      (∀ i, Polygon.auJ (p i) ∩ {z : ℝ × ℝ | z.2 = 0} =
        {p i 0, p i (Fin.last (n i + 1))}) ∧
      Pairwise (fun i j => Disjoint (Polygon.auJ (p i)) (Polygon.auJ (p j))) ∧
      (∀ i, R '' i.val.toSimpleGraph.akK (fun v => (v.val : V)) =
        Polygon.auJ (p i)) ∧
      (∀ i, F '' Polygon.auJ (p i) =
        i.val.toSimpleGraph.akK (fun v => (v.val : V))) ∧
      (∀ i, c8 ℝ (i.val.toSimpleGraph.akK (fun v => (v.val : V)))
        {((e i 0).val : V), ((e i (Fin.last (n i + 1))).val : V)}) ∧
      (∀ i, Subtype.val '' {v : G.vertices | v ∈ i.val.supp ∧
          (G.lJ.pZ.neighborSet v).ncard = 1} =
        {((e i 0).val : V), ((e i (Fin.last (n i + 1))).val : V)}) ∧
      (∀ i, (P i).vH ∧ Function.Injective (P i)) ∧
      (∀ i j, 0 ≤ (P i j).2) ∧
      (∀ i, (P i).boundary ℝ = Polygon.auJ (p i) ∪
        segment ℝ (p i 0) (p i (Fin.last (n i + 1)))) ∧
      (∀ i, F '' (P i).boundary ℝ =
        i.val.toSimpleGraph.akK (fun v => (v.val : V)) ∪
          segment ℝ ((e i 0).val : V) ((e i (Fin.last (n i + 1))).val : V)) ∧
      (∀ i, closure (P i).inside ⊆ convexHull ℝ (range atV)) ∧
      ∃ i, c8 (ℝ × ℝ) (closure (P i).inside) ((P i).boundary ℝ) ∧
        closure (P i).inside ∩ {z : ℝ × ℝ | z.2 = 0} =
          segment ℝ (p i 0) (p i (Fin.last (n i + 1))) ∧
        closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
        Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) := by
  classical
  let K₀ : SimplicialComplex ℝ E :=
    { faces := {b | b ∈ K.faces ∧ b ⊆ s}
      indep := fun hb => K.indep hb.1
      isRelLowerSet_faces := by
        intro b hb
        exact ⟨K.nonempty_of_mem_faces hb.1, fun c hcb hc =>
          ⟨K.down_closed hb.1 hcb hc, hcb.trans hb.2⟩⟩
      inter_subset_convexHull := fun hb hc => K.inter_subset_convexHull hb.1 hc.1 }
  have hs₀ : s ∈ K₀.faces := ⟨hs, Finset.Subset.rfl⟩
  have aw5 : K₀.space = convexHull ℝ (s : Set E) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b, hb, hxb⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact convexHull_mono hb.2 hxb
    · exact K₀.convexHull_subset_space hs₀
  have hAi : InjOn A K₀.space := by
    intro x hx y hy hxy
    have hx' := aw5.subset hx
    have hy' := aw5.subset hy
    exact hgi (K.convexHull_subset_space hs hx') (K.convexHull_subset_space hs hy')
      (Q.injOn (hmap hx') (hmap hy') ((hA hx').trans (hxy.trans (hA hy').symm)))
  have hf : K₀.n9 A := K₀.wY A
  let T := hf.afc hAi
  have ht : s.image A ∈ T.faces :=
    (hf.aNm hAi (K₀.subset_space hs₀)).mpr hs₀
  have mHK : InjOn A (s : Set E) := hAi.mono (K₀.subset_space hs₀)
  obtain ⟨v0, v1, h01, ha⟩ := Finset.card_eq_two.mp ha2
  obtain ⟨v2, h2, hs'⟩ := Finset.exists_eq_insert_iff.mpr
    ⟨has, by rw [ha2, hs3]⟩
  have hs'' : s = {v2, v0, v1} := by rw [← hs', ha]
  have hv0 : v0 ∈ s := by rw [hs'']; simp
  have hv1 : v1 ∈ s := by rw [hs'']; simp
  have hv2 : v2 ∈ s := by rw [hs'']; simp
  have h02 : v0 ≠ v2 := fun he => h2 (by rw [ha, ← he]; simp)
  have h12 : v1 ≠ v2 := fun he => h2 (by rw [ha, ← he]; simp)
  have h01A : A v0 ≠ A v1 := fun he => h01 (mHK hv0 hv1 he)
  have h02A : A v0 ≠ A v2 := fun he => h02 (mHK hv0 hv2 he)
  have h12A : A v1 ≠ A v2 := fun he => h12 (mHK hv1 hv2 he)
  have n8 : ({A v0, A v1, A v2} : Set V) = A '' (s : Set E) := by
    rw [hs'']
    ext x
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton,
      mem_insert_iff, mem_singleton_iff]
    tauto
  have u6 : ({A v0, A v1} : Set V) = A '' (a : Set E) := by
    rw [ha]
    simp only [Finset.coe_insert, Finset.coe_singleton, image_insert_eq, image_singleton]
  have ht' : ({A v0, A v1, A v2} : Finset V) ∈ T.faces := by
    convert ht using 1
    apply Finset.coe_injective
    simpa only [Finset.coe_insert, Finset.coe_singleton, Finset.coe_image] using n8
  have h := T.aayl G hG hdim h01A h02A h12A ht'
    (by simpa only [n8] using hGT) (by simpa only [n8] using hfinite)
    (by simpa only [n8] using hinterior) (by simpa only [n8] using ayC)
    (by simpa only [u6] using aqe)
  dsimp only at h
  rw [n8, u6] at h
  obtain ⟨F, R, n, e, P, hRF, hFR, _, _, _, hrest⟩ := h
  exact ⟨F, R, n, e, P, hRF, hFR, hrest⟩
end PoincareMT.aY
end
section
open Set Geometry Filter
open scoped Topology
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
theorem aaoN
    (K K₀ G : SimplicialComplex ℝ V3) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3) (brl : K₀ ≤ K)
    (hG : G.faces.Finite) (a1t : ∀ s ∈ G.faces, s.card ≤ 2)
    {p u v : V3} (hp₀ : p ∈ K₀.space) (hpG : p ∈ G.vertices)
    {d rim : Set V3} (hd : c8 (Fin 2 → ℝ) d rim)
    (hdK : d ⊆ K.space) (hpd : p ∈ d \ rim)
    (hopen : IsOpen (Subtype.val ⁻¹' (d \ rim) : Set K.space))
    (A : V3 →ᵃ[ℝ] ℝ) (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (hlocal : ∀ᶠ x in 𝓝 p,
      x ∈ K.space ∩ {y | A y = 0} ↔ x ∈ segment ℝ p u ∪ segment ℝ p v)
    (hneg : p ∈ closure (K.space ∩ {x | A x < 0}))
    (hpos : p ∈ closure (K.space ∩ {x | 0 < A x}))
    (f : V3 ≃ₜ V3) (hf : K.n9 f) (hfix : EqOn f id K₀.space)
    (dUT : ∀ w ∈ K.vertices, 0 < A w → 0 < A (f w))
    (ft9 : ∀ w ∈ K.vertices, A w < 0 → A (f w) < 0)
    (clx : ∀ᶠ x in 𝓝 p,
      x ∈ G.space ↔ x ∈ f '' K.space ∩ {y | A y = 0}) :
    (G.lJ.pZ.neighborSet ⟨p, hpG⟩).ncard = 2 := by
  classical
  have hpK : p ∈ K.space := hdK hpd.1
  have hpA : A p = 0 :=
    ((mem_of_mem_nhds hlocal).mpr (Or.inl (left_mem_segment ℝ p u))).2
  have hfp : f p = p := hfix hp₀
  obtain ⟨a, ha, hpa⟩ := K.aYl hK hpK
  have ha₀ : a ∈ K₀.faces :=
    K.bNj K₀ brl ha hpa hp₀
  have qUY : EqOn f id (convexHull ℝ (a : Set V3)) :=
    hfix.mono (K₀.convexHull_subset_space ha₀)
  by_cases ha1 : a.card = 1
  · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp ha1
    have hpw : p = w := by
      simpa only [hw, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
        using intrinsicInterior_subset hpa
    have mHN : p ∈ K.vertices := by
      rw [hpw]
      exact K.ala ha (by simp [hw])
    exact K.aaMh G hK hbound
      hG a1t mHN hpG hd hdK hpd hopen A hu hv hinter hlocal hneg hpos
      hf f.injective.injOn hfp dUT ft9 clx
  by_cases hne : ∃ w ∈ a, A w ≠ 0
  · let M := hf.afc f.injective.injOn
    have hM : M.faces.Finite := hf.apx f.injective.injOn hK
    have hMs : M.space = f '' K.space := hf.akX f.injective.injOn
    have fY3 (s : Finset V3) (hs : s ∈ M.faces) : s.card ≤ 3 := by
      rw [hf.aq0] at hs
      obtain ⟨b, hb, rfl⟩ := hs
      exact Finset.card_image_le.trans (hbound b hb)
    have hfa : a.image f = a := by
      calc
        a.image f = a.image id := Finset.image_congr (fun w hw =>
          qUY (subset_convexHull ℝ (a : Set V3) hw))
        _ = a := Finset.image_id
    have haM : a ∈ M.faces := by
      rw [hf.aq0]
      exact ⟨a, ha, hfa⟩
    obtain ⟨d', aWJ, hd', hd'M, mHw, hopen'⟩ :=
      K.qMH M hK f hf hMs hd hdK hpd hopen
    have aaMj : p ∈ d' \ aWJ := by simpa only [hfp] using mHw
    obtain ⟨u', v', hu', hv', bSM, adi⟩ :=
      M.kfm hM fY3 haM hpa A hpA hne
        ⟨d', aWJ, hd', hd'M, aaMj, hopen'⟩
    apply G.f7q hG a1t hpG hu' hv' bSM.subset
    filter_upwards [clx, adi] with x hx hs
    exact hx.trans (by simpa only [hMs] using hs)
  · have hzero : ∀ w ∈ a, A w = 0 := by simpa only [not_exists, not_and, not_not] using hne
    have ha3 : a.card ≠ 3 := fun h => hne
      (K.aaxC hK hbound ha h hpa A hpos)
    have ha2 : a.card = 2 := by
      have := hbound a ha
      have := Finset.card_pos.mpr (K.nonempty_of_mem_faces ha)
      omega
    exact K.aaMk G hK hbound
      hG a1t ha ha2 hpG hpa hd hdK hpd hopen A hzero hneg hpos f hf qUY
      dUT ft9 clx
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem aaxd
    {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {e : ι → OpenPartialHomeomorph X V3} {R D : Set X}
    (hR : IsCompact R) (he : j3 e R) (hDR : D ⊆ R)
    (b : adW e D (frontier D)) :
    ∃ (s : Finset R) (F : X → (s → ℝ × V3))
      (K : SimplicialComplex ℝ (s → ℝ × V3))
      (A : Fin 3 → SimplicialComplex ℝ (s → ℝ × V3))
      (H : R ≃ₜ K.space) (g : (s → ℝ × V3) → R)
      (HB : (A 0).space ≃ₜ frontier R) (hK : K.faces.Finite),
      let : Fintype K.faces := hK.fintype
      Continuous F ∧
      (∀ i, k7 (F ∘ (e i).symm) (e i).target) ∧
      (∀ a, A a ≤ K ∧ (A a).faces.Finite ∧
        ∀ t ∈ K.faces, (∀ v ∈ t, v ∈ (A a).vertices) → t ∈ (A a).faces) ∧
      K.space = F '' R ∧ (A 0).space = F '' frontier R ∧
      (A 1).space = F '' D ∧ (A 2).space = F '' frontier D ∧
      (∀ x : R, (H x : s → ℝ × V3) = F x) ∧
      ContinuousOn g K.space ∧
      (∀ z : K.space, (g z : X) = (H.symm z : X)) ∧
      e5 e (fun z => (g z : X)) K.space ∧
      (∀ t ∈ K.faces, ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4) ∧
      (∀ p ∈ K.vertices, ∃ B : OpenPartialHomeomorph X V3,
        MapsTo (fun z => (g z : X)) (K.jZ p).space B.source ∧
        (∀ i, (e i).symm.trans B ∈ jz V3) ∧
        (K.jZ p).n9 (fun z => B (g z)) ∧
        (B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y))) ∧
      (∀ t ∈ K.faces, t.card = 3 →
        (t ∈ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 1) ∧
        (t ∉ (A 0).faces →
          {u | u ∈ K.faces ∧ u.card = 4 ∧ t ⊆ u}.ncard = 2)) ∧
      (∀ z : (A 0).space, (HB z : X) = (g z : X)) ∧
      (∀ t ∈ (A 0).faces, ∃ u ∈ (A 0).faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ (A 0).faces, t.card = 2 → ((A 0).aaQ t).vertices.ncard = 2) ∧
      (∀ p ∈ (A 0).vertices, IsConnected ((A 0).aaQ {p}).space) ∧
      ∀ t ∈ (A 0).faces, t.card = 3 →
        ∃ u ∈ K.faces, t ⊆ u ∧ u.card = 4 ∧
          ∃ J : Icc (0 : ℝ) 1 ≃ₜ (K.m6 t).space,
            J.f8 ∧
            (∀ x, (J x : s → ℝ × V3) =
              AffineMap.lineMap (t.centroid ℝ id) (u.centroid ℝ id) (x : ℝ)) ∧
            ∀ x, (J x : s → ℝ × V3) ∈ (A 0).space ↔ (x : ℝ) = 0 := by
  classical
  obtain ⟨s, F, K, A, H, g, HB, hFc, hF, hK, hA, hKs, hBs, hDs, hSs,
    hHF, hgc, hg, abw, hpure, ac6, bGX, hHB, dH2, clK, cDu⟩ :=
    aaxe hR he hDR b
  refine ⟨s, F, K, A, H, g, HB, hK, ?_⟩
  let : Fintype K.faces := hK.fintype
  let : Fintype (A 0).faces := (hA 0).2.1.fintype
  refine ⟨hFc, hF, hA, hKs, hBs, hDs, hSs, hHF, hgc, hg, abw,
    hpure, ac6, bGX, hHB, dH2, clK, cDu, ?_⟩
  intro t ht htcard
  exact K.qPN (A 0) (hA 0).1 hpure dH2
    (fun u hu hucard => (bGX u ((hA 0).1 hu) hucard).1 hu) ht htcard
end PoincareMT.aY
end
section
open Set wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem aaPt :
    closure {z : P2 | -1 < depth 8 z ∧ depth 8 z < 1} = Ann := by
  let U : Set P2 :=
    (Ioo (-1) 9 ×ˢ Ioo (-1) 1) ∪ (Ioo (-1) 9 ×ˢ Ioo 7 9) ∪
      (Ioo (-1) 1 ×ˢ Ioo (-1) 9) ∪ (Ioo 7 9 ×ˢ Ioo (-1) 9)
  have hU : U = {z : P2 | -1 < depth 8 z ∧ depth 8 z < 1} := by
    ext z
    simp only [U,mem_union,mem_prod,mem_Ioo,mem_ofPred_eq,depth,lt_min_iff,
      min_lt_iff]
    constructor
    · rintro (((h | h) | h) | h) <;> rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      all_goals constructor
      all_goals first | exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩ |
        (first | exact Or.inl (Or.inr (by linarith)) |
          exact Or.inr (Or.inr (by linarith)) |
          exact Or.inl (Or.inl (by linarith)) |
          exact Or.inr (Or.inl (by linarith)))
    · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,((h | h) | (h | h))⟩
      · exact Or.inl (Or.inr ⟨⟨h1,h⟩,⟨h2,by linarith⟩⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨h1,by linarith⟩,⟨h2,h⟩⟩))
      · exact Or.inr ⟨⟨by linarith,by linarith⟩,⟨h2,by linarith⟩⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1,by linarith⟩,⟨by linarith,by linarith⟩⟩))
  rw [←hU]
  simp only [U,closure_union,closure_prod_eq]
  norm_num only [closure_Ioo,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  ext z
  simp only [m9,mem_union,mem_prod,mem_Icc,mem_sdiff,mem_Ioo]
  norm_num only [show (8 : ℝ) + 1 = 9 by norm_num,show (8 : ℝ) - 1 = 7 by norm_num]
  push Not
  constructor
  · rintro (((h | h) | h) | h) <;> rcases h with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    all_goals constructor
    all_goals first | exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩ |
      (rintro ⟨ha,hb⟩ hc; linarith)
  · rintro ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,h⟩
    by_cases hx : z.1 ≤ 1
    · exact Or.inl (Or.inr ⟨⟨h1,hx⟩,h3,h4⟩)
    by_cases hx' : 7 ≤ z.1
    · exact Or.inr ⟨⟨hx',h2⟩,h3,h4⟩
    by_cases hy : z.2 ≤ 1
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h1,h2⟩,h3,hy⟩))
    exact Or.inl (Or.inl (Or.inr ⟨⟨h1,h2⟩,h ⟨by linarith,by linarith⟩ (by linarith),h4⟩))
theorem f67
    {X : Type*} [Qb X] [T2Space X] {D R : Set X}
    (p : P2 → X) (hp : Qq p Ann)
    (cW : p '' Ann ⊆ frontier D)
    (kL : frontier D ∩ interior R ⊆ p '' Ann)
    (hint : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} ⊆ interior R)
    (rP : ∀ z : Ann, p z ∈ frontier R ↔
      depth 8 (z : P2) = -1 ∨ depth 8 (z : P2) = 1) :
    p '' Ann = closure (frontier D ∩ interior R) := by
  have hopen : p '' {z | -1 < depth 8 z ∧ depth 8 z < 1} =
      frontier D ∩ interior R := by
    apply Subset.antisymm
    · rintro x ⟨z,hz,rfl⟩
      exact ⟨cW ⟨z,arO.mpr ⟨hz.1.le,hz.2.le⟩,rfl⟩,
        hint ⟨z,hz,rfl⟩⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := kL hx
      have hd := arO.mp hz
      have hne : depth 8 z ≠ -1 ∧ depth 8 z ≠ 1 := by
        constructor <;> intro hh
        all_goals exact ((rP ⟨z,hz⟩).mpr (by tauto)).2 hx.2
      exact ⟨z,⟨lt_of_le_of_ne hd.1 hne.1.symm,lt_of_le_of_ne hd.2 hne.2⟩,rfl⟩
  have hcompact : Qk Ann :=
    (isCompact_Icc.prod isCompact_Icc).diff (isOpen_Ioo.prod isOpen_Ioo)
  apply Subset.antisymm
  · rw [←aaPt] at hp ⊢
    exact hp.image_closure.trans (closure_mono hopen.subset)
  · exact closure_minimal kL (hcompact.image_of_continuousOn hp).isClosed
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
noncomputable local instance : Qp P2 := fun _ _ => Classical.propDecidable _
open Classical in
theorem aIt.qSJ
    {X : Type*} {J K q B : Set P2} {f g : P2 → X}
    (C : aIt J K f g B)
    (M : aIt K J g f q)
    (hfi : InjOn f J) (hgi : InjOn g K)
    (apy : ∀ x ∈ J, ∀ y ∈ K, f x = g y → (x ∈ q ↔ y ∈ B))
    (awT : ∀ j, c8 ℝ (M.pieces j) (M.pieces j ∩ q))
    (i : C.right.lJ.pZ.ConnectedComponent) :
    ∃ j, ∃ a b c d : P2,
      a ≠ b ∧ c ≠ d ∧
      c8 ℝ (M.pieces j) {a,b} ∧
      c8 ℝ (C.pieces i) {c,d} ∧
      M.pieces j ∩ q = {a,b} ∧ C.pieces i ∩ B = {c,d} ∧
      a ∈ q ∧ b ∈ q ∧ c ∈ B ∧ d ∈ B ∧
      M.pieces j \ {a,b} ⊆ J \ q ∧ C.pieces i \ {c,d} ⊆ K \ B ∧
      f '' M.pieces j = g '' C.pieces i ∧ f a = g c ∧ f b = g d ∧
      IsClosed ((J ∩ f ⁻¹' (g '' K)) \ M.pieces j) := by
  obtain ⟨H,hH⟩ := C.gR5 M
  let j := H.symm i
  have a5u : f '' M.pieces j = g '' C.pieces i := by
    rw [hH]
    simp only [j,H.apply_symm_apply]
  have coV : M.pieces j ⊆ J := fun x hx =>
    (M.bcY.subset (M.cover.symm.subset (mem_iUnion.mpr ⟨j,hx⟩))).1
  have aBf : C.pieces i ⊆ K := fun x hx =>
    (C.bcY.subset (C.cover.symm.subset (mem_iUnion.mpr ⟨i,hx⟩))).1
  obtain ⟨a,b,hab,rP⟩ := (awT j).brT
  have ha := rP.symm.subset (show a ∈ ({a,b}:Set P2) from Or.inl rfl)
  have hb := rP.symm.subset (show b ∈ ({a,b}:Set P2) from Or.inr rfl)
  obtain ⟨c,hc,hca⟩ := a5u.subset (mem_image_of_mem f ha.1)
  obtain ⟨d,hd,hdb⟩ := a5u.subset (mem_image_of_mem f hb.1)
  have hcB := (apy a (coV ha.1) c (aBf hc) hca.symm).mp ha.2
  have hdB := (apy b (coV hb.1) d (aBf hd) hdb.symm).mp hb.2
  have hcd : c ≠ d := by
    intro h
    apply hab
    apply hfi (coV ha.1) (coV hb.1)
    exact hca.symm.trans ((congrArg g h).trans hdb)
  have mJG : C.pieces i ∩ B = {c,d} := by
    apply Subset.antisymm
    · intro y hy
      obtain ⟨x,hx,hxy⟩ := a5u.symm.subset (mem_image_of_mem g hy.1)
      have hxq := (apy x (coV hx) y (aBf hy.1) hxy).mpr hy.2
      rcases rP.subset ⟨hx,hxq⟩ with hx | hx
      · left
        apply hgi (aBf hy.1) (aBf hc)
        exact hxy.symm.trans ((congrArg f hx).trans hca.symm)
      · right
        apply hgi (aBf hy.1) (aBf hd)
        exact hxy.symm.trans ((congrArg f hx).trans hdb.symm)
    · rintro y (rfl | rfl)
      · exact ⟨hc,hcB⟩
      · exact ⟨hd,hdB⟩
  have bqH : c8 ℝ (C.pieces i) {c,d} := by
    rcases C.models i with h | ⟨_,_,_,_,_,hno⟩
    · exact mJG ▸ h
    · exact (disjoint_left.mp hno hc hcB).elim
  refine ⟨j,a,b,c,d,hab,hcd,rP ▸ awT j,bqH,rP,mJG,
    ha.2,hb.2,hcB,hdB,?_,?_,a5u,hca.symm,hdb.symm,M.gSn j⟩
  · exact fun x hx => ⟨coV hx.1,fun hxq => hx.2 (rP.subset ⟨hx.1,hxq⟩)⟩
  · exact fun x hx => ⟨aBf hx.1,fun hxB => hx.2 (mJG.subset ⟨hx.1,hxB⟩)⟩
open Classical in
theorem aIt.qSf
    {X : Type*} {J K q B : Set P2} {f g : P2 → X}
    (C : aIt J K f g B)
    (M : aIt K J g f q)
    (hfi : InjOn f J) (hgi : InjOn g K)
    (apy : ∀ x ∈ J, ∀ y ∈ K, f x = g y → (x ∈ q ↔ y ∈ B))
    (awT : ∀ j, c8 ℝ (M.pieces j) (M.pieces j ∩ q)) :
    ∀ i, c8 ℝ (C.pieces i) (C.pieces i ∩ B) := by
  intro i
  obtain ⟨_,_,_,_,_,_,_,_,hball,_,heq,_⟩ :=
    C.qSJ M hfi hgi apy awT i
  exact heq.symm ▸ hball
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qe ℝ E]
  {K L : SimplicialComplex ℝ E} [Fintype K.faces] [Fintype L.faces]
local notation "I" => Icc (0 : ℝ) 1
structure cLH (T : cwo K L) where
  map : Finset E → E × ℝ → E
  afd : ∀ s ∈ L.faces, s.card = 2 →
    fF (map s) ((L.m6 s).space ×ˢ I)
  injective : ∀ s ∈ L.faces, s.card = 2 →
    InjOn (map s) ((L.m6 s).space ×ˢ I)
  image_eq : ∀ s ∈ L.faces, s.card = 2 →
    map s '' ((L.m6 s).space ×ˢ I) = (K.m6 s).space
  central : ∀ s ∈ L.faces, s.card = 2 →
    ∀ x ∈ (L.m6 s).space, map s (x, 0) = x
  kgJ : ∀ s ∈ L.faces, s.card = 2 → ∀ t ∈ L.faces,
    s ⊆ t → t.card = 3 → ∀ r ∈ I, map s (t.centroid ℝ id, r) = T.map t r
  boundary : ∀ s ∈ L.faces, s.card = 2 →
    ∀ x ∈ (L.m6 s).space ×ˢ I, map s x ∈ L.space ↔ x.2 = 0
theorem cwo.mED [FiniteDimensional ℝ E] [Qp E]
    (T : cwo K L) (hLK : L ≤ K)
    (aIs : ∀ t ∈ L.faces, t.card ≤ 3)
    (kL : ∀ t ∈ K.faces, (∀ p ∈ t, p ∈ L.vertices) → t ∈ L.faces)
    (rP : ∀ s ∈ L.faces, s.card = 2 → (L.aaQ s).vertices.ncard = 2)
    (abz : ∀ s ∈ L.faces, s.card = 2 →
      c8 ℝ (K.aaQ s).space (L.aaQ s).space) :
    Nonempty (cLH T) := by
  classical
  let J := {s : Finset E // s ∈ L.faces ∧ s.card = 2}
  have hex (s : J) := T.ft4 hLK aIs kL
    s.property.1 s.property.2 (rP s s.property.1 s.property.2)
    (abz s s.property.1 s.property.2)
  choose f hf hi him hc aas hb lW using hex
  let g : Finset E → E × ℝ → E := fun s =>
    if h : s ∈ L.faces ∧ s.card = 2 then f ⟨s, h⟩ else fun _ => 0
  have hval (s : J) : g s = f s := by
    simp only [g, dif_pos s.property]
    rfl
  refine ⟨⟨g, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hf ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hi ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact him ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hc ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact aas ⟨s, hs, hsc⟩
  · intro s hs hsc
    rw [hval ⟨s, hs, hsc⟩]
    exact hb ⟨s, hs, hsc⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qd E] [Qe ℝ E]
  [Qp E] (K L : SimplicialComplex ℝ E) [Fintype K.faces] [Fintype L.faces]
structure cD2 (p : E) where
  body : Set V3
  height : V3 →ₗ[ℝ] ℝ
  normal : V3
  chart : (K.m6 {p}).space ≃ₜ
    (body ∩ {x | 0 ≤ height x} : Set V3)
  normalized : height normal = 1
  compact : Qk body
  convex : Convex ℝ body
  center : (0 : V3) ∈ interior body
  polyhedral : ∃ J : SimplicialComplex ℝ V3, J.faces.Finite ∧ J.space = body
  ball : c8 V3 (K.m6 {p}).space
    (((K.m6 {p}).link p).space ∪ (L.m6 {p}).space)
  afd : chart.f8
  link : ∀ x : (K.m6 {p}).space,
    (x : E) ∈ ((K.m6 {p}).link p).space ↔
      (chart x : V3) ∈ frontier body
  boundary : ∀ x : (K.m6 {p}).space,
    height (chart x : V3) = 0 ↔ (x : E) ∈ (L.m6 {p}).space
theorem aaXr [FiniteDimensional ℝ E]
    {X : Type*} [Qb X] (hLK : L ≤ K) {R : Set X}
    (H : R ≃ₜ K.space) (g : E → R)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (HB : L.space ≃ₜ frontier R)
    (hHB : ∀ z : L.space, (HB z : X) = (g z : X))
    {p : E} (hp : p ∈ L.vertices)
    (B : Qa X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (wD : B.source ⊆ R ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
      ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    Nonempty (cD2 K L p) := by
  obtain ⟨C, A, v, G, hv, hC, hcv, hC0, am5, hball, hG, hGb, hG0⟩ :=
    PoincareMT.aY.aaW4 K L hLK H g hg HB hHB
      hp B hsource n8 wD
  exact ⟨⟨C, A, v, G, hv, hC, hcv, hC0, am5, hball, hG, hGb, hG0⟩⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
private noncomputable def dYz : ayp.Ambient ≃ᴬ[ℝ] V3 :=
  let A : ayp.Ambient ≃ₗ[ℝ] V3 := {
    toFun := fun x i => ayp.coordinate i x
    invFun := ayp.vector
    left_inv := ayp.mNo
    right_inv := fun x => funext (ayp.f7Z x)
    map_add' := by intro x y; funext i; exact map_add (ayp.coordinate i) x y
    map_smul' := by intro r x; funext i; exact map_smul (ayp.coordinate i) r x }
  A.toContinuousLinearEquiv.toContinuousAffineEquiv
private theorem mNp (x : ayp.Ambient) : ‖dYz x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    exact (Real.norm_eq_abs _).trans_le (ayp.gTi x i)
  · apply (ayp.norm_le_iff _ _).mpr
    intro i
    exact (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (dYz x) i)
theorem aaW8 {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcb : c < b) :
    ∃ H : closedBall (0 : V3) b ≃ₜ closedBall (0 : V3) b, H.f8 ∧
      (∀ x : closedBall (0 : V3) b, ‖(x : V3)‖ ≤ a →
        (H x : V3) = (c/a) • (x : V3)) ∧
      (∀ x : closedBall (0 : V3) b, ‖(x : V3)‖ = b → H x = x) ∧
      ∀ x : closedBall (0 : V3) b, ‖(x : V3)‖ ≤ a ↔ ‖(H x : V3)‖ ≤ c := by
  obtain ⟨G,hG,cQ,hfix,hmem⟩ := ayp.aaW9 ha hab hc hcb
  have him : dYz '' ayp.shell 0 b = closedBall (0 : V3) b := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_closedBall,dist_zero_right,mNp] using hy.2
    · intro hx
      refine ⟨dYz.symm x,⟨norm_nonneg _,?_⟩,dYz.apply_symm_apply x⟩
      have hn := mNp (dYz.symm x)
      rw [dYz.apply_symm_apply] at hn
      simpa only [mem_closedBall,dist_zero_right,hn] using hx
  let C := (dYz.toHomeomorph.image (ayp.shell 0 b)).trans
    (Homeomorph.setCongr him)
  let H := C.symm.trans (G.trans C)
  have hH : H.f8 := (hG.f7n dYz dYz).setCongr him him
  have hnorm (x : ayp.shell 0 b) : ‖(C x : V3)‖ = ‖(x : ayp.Ambient)‖ :=
    mNp x
  refine ⟨H,hH,?_,?_,?_⟩
  · intro x hx
    have hx' : ‖(C.symm x : ayp.Ambient)‖ ≤ a := by
      simpa only [C.apply_symm_apply] using (hnorm (C.symm x)) ▸ hx
    change dYz (G (C.symm x)) = _
    rw [cQ _ hx']
    change (fun i => ayp.coordinate i ((c/a) • (C.symm x : ayp.Ambient))) = _
    have heq : dYz (C.symm x) = (x : V3) := congrArg Subtype.val (C.apply_symm_apply x)
    funext i
    rw [map_smul]
    exact congrArg (fun v : V3 => (c/a) * v i) heq
  · intro x hx
    have hx' : ‖(C.symm x : ayp.Ambient)‖ = b := by
      rw [←hnorm,C.apply_symm_apply,hx]
    change C (G (C.symm x)) = x
    rw [hfix _ hx',C.apply_symm_apply]
  · intro x
    have hh := hmem (C.symm x)
    rw [←hnorm (C.symm x),C.apply_symm_apply,←hnorm (G (C.symm x))] at hh
    exact hh
theorem aaLv {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcb : c < b) :
    ∃ G : V3 ≃ₜ V3,
      G.toOpenPartialHomeomorph ∈ jz V3 ∧
      (∀ x, b ≤ ‖x‖ → G x = x) ∧
      (∀ x, ‖x‖ ≤ a → G x = (c/a) • x) ∧
      ∀ x, ‖x‖ ≤ a ↔ ‖G x‖ ≤ c := by
  obtain ⟨H,hH,cQ,hfix,hmem⟩ := aaW8 ha hab hc hcb
  have hclosed : IsClosed (closedBall (0 : V3) b) := isClosed_closedBall
  have cW : ∀ x : closedBall (0 : V3) b,
      (x : V3) ∈ frontier (closedBall (0 : V3) b) → H x = x := by
    intro x hx
    apply hfix
    simpa only [frontier_closedBall _ (ha.trans hab).ne',mem_sphere,dist_zero_right] using hx
  let G := H.aY7 hclosed cW
  have hout (x : V3) (hx : b ≤ ‖x‖) : G x = x := by
    apply H.kgE hclosed cW
    simpa only [interior_closedBall _ (ha.trans hab).ne',mem_ball,dist_zero_right,not_lt] using hx
  have hin (x : V3) (hx : ‖x‖ ≤ b) : G x = H ⟨x,by simpa using hx⟩ :=
    H.bBo                                           hclosed cW (by simpa using hx)
  refine ⟨G,?_,hout,?_,?_⟩
  · apply G.toOpenPartialHomeomorph.iMM
    intro x _
    obtain ⟨K,hK,hxK,_⟩ := SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
    exact ⟨K.space,hxK (mem_singleton x),hH.kcB hclosed cW K hK⟩
  · intro x hx
    rw [hin x (hx.trans hab.le)]
    exact cQ _ hx
  · intro x
    by_cases hx : ‖x‖ ≤ b
    · rw [hin x hx]
      exact hmem ⟨x,by simpa using hx⟩
    · rw [hout x (le_of_not_ge hx)]
      constructor <;> intro h <;> linarith
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem oG.qN1
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (sS : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {t : Finset V3} (ht : t ∈ P.faces) : t.card ≤ 3 := by
  obtain ⟨L, hL, hLs, hbound, _⟩ := sS.dHM Q hQ J hJ hJQ
  exact P.dta L hL ht
    ((P.convexHull_subset_space ht).trans (hPs.trans hLs.symm).subset) hbound
theorem oG.aarq
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qa X V3} {S : Set X}
    (sS : oG e S) (Q : Qa X V3)
    (hQ : ∀ i, (e i).symm.trans Q ∈ jz V3)
    (J P : SimplicialComplex ℝ V3) (hJ : J.faces.Finite)
    (hJQ : J.space ⊆ Q.target) (hP : P.faces.Finite)
    (hPs : P.space = Q '' (S ∩ Q.source) ∩ J.space)
    {a : Finset V3} (ha : a ∈ P.faces) (ha2 : a.card = 2)
    {w : V3} (hwa : w ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V3)))
    (hwJ : w ∈ interior J.space) :
    {t : Finset V3 | t ∈ P.faces ∧ t.card = 3 ∧ a ⊆ t}.ncard = 2 := by
  have hwP := P.convexHull_subset_space ha (intrinsicInterior_subset hwa)
  obtain ⟨d, q, hd, hdP, hwd, hopen⟩ :=
    sS.f56 Q hQ J P hJ hJQ hP hPs hwP hwJ
  exact P.gQ8 hP
    (fun t ht => sS.qN1 Q hQ J P hJ hJQ hPs ht)
    ha ha2 hwa hd hdP hwd hopen
end PoincareMT.aY
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qi (Qc ℝ (Fin 3)) M]
  [Qj (𝓡 3) ∞ M]
theorem lj3
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [SimplyConnectedSpace M] :
    Nonempty (gwZ (M := M)) := by
  exact Poincare.Topology.zYd
    (Poincare.Topology.zYh (M := M))
end PoincareMT
end
