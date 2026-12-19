/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Max
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import PoincareCore.Part092
import PoincareCore.Part093
import PoincareCore.Part094
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => NormedSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => EuclideanSpace
local notation:max "Qe" => TopologicalSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => DecidableEq
local notation:max "Qh" => IsCompact
local notation:max "Qi" => IsManifold
local notation:max "Qj" => ChartedSpace
local notation:max "Qk" => ContMDiffAt
local notation:max "Ql" => Continuous
local notation:max "Qm" => InnerProductSpace
local notation:max "Qn" => ContinuousOn
local notation:max "Qo" => AffineSubspace
local notation:max "Qp" => AddCircle
local notation:max "Qq" => Diffeomorph
local notation:max "Qr" => ContractibleSpace
local notation:max "Qs" => PreAbstractSimplicialComplex
local notation:max "Qt" => ContMDiff
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => LipschitzWith
local notation:max "Qw" => MeasurableSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
set_option backward.isDefEq.respectTransparency false
open Filter Poincare.Geometry.avP.aIX
open scoped ContDiff Manifold Bundle Topology
namespace PoincareMT.RiemannianMetric.dxY
variable {n : ℕ}
  {g : RiemannianMetric (n + 1) (Qd ℝ (Fin (n + 1)))}
  {h : RiemannianMetric n (Qd ℝ (Fin n))}
theorem nXL
    (D : aO g) (Dh : aO h)
    {F ν : Qd ℝ (Fin n) → Qd ℝ (Fin (n + 1))}
    {x : Qd ℝ (Fin n)}
    (hF : Qu ℝ ∞ F x) (hν : DifferentiableAt ℝ ν x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hunit : g.inner (F x) (ν x) (ν x) = 1)
    (horth : ∀ᶠ y in 𝓝 x, ∀ a, g.inner (F y) (ν y) (fderiv ℝ F y a) = 0)
    (aum : ∀ a, awK D F ν x a = 0)
    (u v : Qd ℝ (Fin n)) : ayE D Dh F x u v = 0 := by
  have hn := kGt D Dh hF hν horth u v
  rw [aum, dw1] at hn
  simp only [map_neg, neg_apply, map_zero, zero_apply] at hn
  have hn' : g.inner (F x) (ayE D Dh F x u v) (ν x) = 0 := by
    rw [g.symm]
    linarith
  have hs := jfo g (F x) (fderiv ℝ F x).toLinearMap
    (g7f d7.self_of_nhds) (ν x) hunit
    horth.self_of_nhds (ayE D Dh F x u v)
    (ayE D Dh F x u v) (c7o D Dh hF d7 u v)
  rw [hn', zero_mul] at hs
  by_contra hne
  exact (ne_of_gt (g.pos (F x) _ hne)) hs
theorem sWq
    (D : aO g) (Dh : aO h)
    {F ν : Qd ℝ (Fin n) → Qd ℝ (Fin (n + 1))}
    {x : Qd ℝ (Fin n)}
    (hF : ∀ᶠ y in 𝓝 x, Qu ℝ ∞ F y) (hν : DifferentiableAt ℝ ν x)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b, h.inner y a b =
      g.inner (F y) (fderiv ℝ F y a) (fderiv ℝ F y b))
    (hunit : g.inner (F x) (ν x) (ν x) = 1)
    (horth : ∀ᶠ y in 𝓝 x, ∀ a, g.inner (F y) (ν y) (fderiv ℝ F y a) = 0)
    (aum : ∀ a, awK D F ν x a = 0)
    (u v w z : Qd ℝ (Fin n)) :
    Dh.jW x u v w z = D.jW (F x)
      (fderiv ℝ F x u) (fderiv ℝ F x v) (fderiv ℝ F x w) (fderiv ℝ F x z) := by
  rw [g7d D Dh hF d7]
  simp only [nXL D Dh hF.self_of_nhds hν
    d7 hunit horth aum, map_zero, add_zero, sub_zero]
end PoincareMT.RiemannianMetric.dxY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators InnerProductSpace
namespace PoincareMT.RiemannianMetric.dxY
private theorem kNP
    {V W : Type*} [Qa V] [Qm ℝ V]
    [Qa W] [Qm ℝ W]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (L : V →ₗ[ℝ] W) (hL : ∀ u v, ⟪L u, L v⟫_ℝ = ⟪u, v⟫_ℝ)
    (N : W) (hN : ⟪N, N⟫_ℝ = 1) (hNT : ∀ u, ⟪N, L u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ W = Fintype.card ι + 1) :
    ∃ B : OrthonormalBasis (Option ι) ℝ W,
      B none = N ∧ ∀ i, B (some i) = L (b i) := by
  classical
  let v : Option ι → W := fun i => i.elim N (fun j => L (b j))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    cases i with
    | none =>
      cases j with
      | none => exact hN
      | some j => exact hNT (b j)
    | some i =>
      cases j with
      | none => exact (real_inner_comm _ _).trans (hNT (b i))
      | some j => simpa only [v, Option.elim_some, hL, Option.some.injEq]
          using b.inner_eq_ite i j
  have hcard : Fintype.card (Option ι) = Module.finrank ℝ W := by
    simpa using hdim.symm
  let a := basisOfOrthonormalOfCardEqFinrank hv hcard
  have ha : Orthonormal ℝ a := by simpa [a] using hv
  refine ⟨a.toOrthonormalBasis ha, ?_, ?_⟩ <;> simp [a, v]
private theorem emU {ι : Type*} [Fintype ι] {k : ℕ}
    (f : (Fin (k + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ a, ∑ q, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ p : ι × (Fin k → ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).symm _ _
        (fun p => congrArg f (Fin.cons_self_tail p).symm)
    _ = _ := Fintype.sum_prod_type _
variable {n : ℕ} {M N : Type*} [Qe M] [Qe N]
  [Qj (Qd ℝ (Fin (n + 1))) M]
  [Qj (Qd ℝ (Fin n)) N]
  [Qi (𝓡 (n + 1)) ∞ M] [Qi (𝓡 n) ∞ N]
  {g : RiemannianMetric (n + 1) M} {h : RiemannianMetric n N}
private theorem sWr (D : aO g) (x : M)
    {ι : Type} [Fintype ι]
    (b : letI : Bundle.RiemannianBundle (Qf (𝓡 (n + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
      OrthonormalBasis ι ℝ (Qf (𝓡 (n + 1)) x)) :
    D.iQ x = Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
      (D.jW x (b i) (b j) (b k) (b l)) ^ 2) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := D.ene x
  have expand {κ : Type} [Fintype κ] (c : κ → Qf (𝓡 (n + 1)) x) :
      (∑ a : Fin 4 → κ, A (fun r => c (a r)) * A (fun r => c (a r))) =
        ∑ i, ∑ j, ∑ k, ∑ l, (D.jW x (c i) (c j) (c k) (c l)) ^ 2 := by
    simp_rw [← hA, aO.wX, emU]
    simp only [Fintype.sum_unique, pow_two]
    rfl
  have he := glC A A (g.orthonormalBasis x) b
  rw [expand, expand] at he
  exact congrArg Real.sqrt he
theorem nXM
    (D : aO g) (Dh : aO h) (x : M) (y : N)
    (L : Qf (𝓡 n) y →ₗ[ℝ] Qf (𝓡 (n + 1)) x)
    (hL : ∀ u v, g.inner x (L u) (L v) = h.inner y u v)
    (ν : Qf (𝓡 (n + 1)) x)
    (hν : g.inner x ν ν = 1) (hνT : ∀ u, g.inner x ν (L u) = 0)
    (hR : ∀ u v w z, Dh.jW y u v w z =
      D.jW x (L u) (L v) (L w) (L z))
    (hzero : ∀ u v w,
      D.jW x ν u v w = 0 ∧ D.jW x u ν v w = 0 ∧
      D.jW x u v ν w = 0 ∧ D.jW x u v w ν = 0) :
    (∀ u v, Dh.e4 y u v = D.e4 x (L u) (L v)) ∧
      Dh.aF y = D.aF x ∧
      Dh.iQ y = D.iQ x := by
  classical
  let : Bundle.RiemannianBundle (Qf (𝓡 (n + 1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let b := h.orthonormalBasis y
  obtain ⟨B, hB0, hBi⟩ := kNP b L hL ν hν hνT (by
    change Module.finrank ℝ (Qd ℝ (Fin (n + 1))) =
      Fintype.card (Fin (Module.finrank ℝ (Qd ℝ (Fin n)))) + 1
    simp)
  have z₁ := fun u v w => (hzero u v w).1
  have z₂ := fun u v w => (hzero u v w).2.1
  have z₃ := fun u v w => (hzero u v w).2.2.1
  have z₄ := fun u v w => (hzero u v w).2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    have ht := bRM
      (D.a3N x (L u) (L v))
      (g.orthonormalBasis x) B
    simp only [aO.bEt] at ht
    have hs (a) : D.jW x a (L u) a (L v) =
        D.jW x (L u) a (L v) a := by
      rw [D.awa, D.ayW, neg_neg]
    simp_rw [hs] at ht
    simpa only [aO.e4, hR, Fintype.sum_option, hB0, hBi,
      z₂, zero_add] using ht.symm
  · rw [D.e8P x B]
    change (∑ i, ∑ j, Dh.jW y (b i) (b j) (b i) (b j)) = _
    simp only [Fintype.sum_option, hB0, hBi, z₁, z₂, zero_add, Finset.sum_const_zero, hR]
  · rw [sWr D x B]
    change Real.sqrt (∑ i, ∑ j, ∑ k, ∑ l,
      (Dh.jW y (b i) (b j) (b k) (b l)) ^ 2) = _
    simp only [Fintype.sum_option, hB0, hBi, z₁, z₂, z₃, z₄, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, zero_add, hR]
theorem sWs
    (D : aO g) (Dh : aO h) (x : M) (y : N)
    (L : Qf (𝓡 n) y →ₗ[ℝ] Qf (𝓡 (n + 1)) x)
    (hR : ∀ u v w z, Dh.jW y u v w z =
      D.jW x (L u) (L v) (L w) (L z))
    (hD : D.aaO x) : Dh.aaO y := by
  intro A hA
  have hp := D.e9l x hD
    (fun i => L (h.orthonormalBasis y i)) A hA
  simpa only [aO.bVG, hR] using hp
end PoincareMT.RiemannianMetric.dxY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.aO
private theorem kV1
    {E F : Type*} [Qa E] [Qm ℝ E]
    [Qa F] [Qm ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (w : ι → F)
    (hw : ∀ i j, inner ℝ (w i) (w j) = inner ℝ (b i) (b j))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ P : E ≃ₗᵢ[ℝ] F, ∀ v, P v = ∑ i, b.repr v i • w i := by
  classical
  let L : E →ₗ[ℝ] F := b.toBasis.constr ℝ w
  have hL : Orthonormal ℝ (L ∘ b.toBasis) := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [Function.comp_apply, L, Module.Basis.constr_basis]
    exact (hw i j).trans ((orthonormal_iff_ite.mp b.orthonormal) i j)
  let f := L.isometryOfOrthonormal b.orthonormal hL
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp f.injective
  refine ⟨LinearIsometryEquiv.ofSurjective f hsurj, ?_⟩
  intro v
  change b.toBasis.constr ℝ w v = _
  simp [Module.Basis.constr_apply_fintype]
variable {n : ℕ} {M : Type*} [Qe M]
  [Qj (Qd ℝ (Fin n)) M] [Qi (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def cZg (p : M) (r : ℝ) : Set M :=
  (extChartAt (𝓡 n) p).source ∩
    {x | extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p ∈ Metric.ball 0 r}
omit [Qi (𝓡 n) ∞ M] in
lemma fcm (p : M) (r : ℝ) : IsOpen (cZg (n := n) p r) := by
  have hc : Qn (fun x => extChartAt (𝓡 n) p x - extChartAt (𝓡 n) p p)
      (extChartAt (𝓡 n) p).source :=
    (continuousOn_extChartAt (I := 𝓡 n) p).sub continuousOn_const
  exact hc.isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
omit [Qi (𝓡 n) ∞ M] in
lemma fco (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ cZg (n := n) p r := by
  exact ⟨mem_extChartAt_source p, by simpa only [mem_ofPred_eq, sub_self] using
    (Metric.mem_ball_self             hr : (0 : Qd ℝ (Fin n)) ∈ Metric.ball 0 r)⟩
theorem odt (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ)
      (Y : Fin (Module.finrank ℝ (Qf (𝓡 n) p)) →
        Qd ℝ (Fin n) → Qd ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧
      (∀ i, ContDiff ℝ ∞ (Y i)) ∧
      (∀ i, aVB p (Y i) p = g.orthonormalBasis p i) ∧
      (∀ i u, u ∈ Metric.ball 0 r → ∀ t ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Y i (s • u))
          (-(D.cPH p (t • u) u (Y i (t • u)))) t) ∧
      (∀ i a, D.connection (aVB p (Y i)) p a = 0) ∧
      (∀ i a, D.connection (D.aiR
        (FiberBundle.extend (Qd ℝ (Fin n)) a)
        (aVB p (Y i))) p a = 0) ∧
      ∃ P : (x : cZg (n := n) p r) →
          Qf (𝓡 n) p ≃ₗᵢ[ℝ] Qf (𝓡 n) x.1,
        ∀ x v, P x v = ∑ i, (g.orthonormalBasis p).repr v i •
          aVB p (Y i) x.1 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis p
  choose ρ Y hρ hρU hY oC hpar fO kJ using
    fun i => D.kV2 p (b i)
  have hnhds : ∀ᶠ z in 𝓝 (0 : Qd ℝ (Fin n)),
      z ∈ cZf (n := n) p ∧ ∀ i, z ∈ Metric.ball 0 (ρ i) := by
    refine Filter.Eventually.and
      ((joB p).mem_nhds (kV3 p)) ?_
    exact Filter.eventually_all.mpr fun i => Metric.ball_mem_nhds _ (hρ i)
  obtain ⟨r, hr, ckX⟩ := Metric.mem_nhds_iff.mp hnhds
  have hrU : Metric.ball (0 : Qd ℝ (Fin n)) r ⊆ cZf p :=
    fun z hz => (ckX hz).1
  have aum i u (hu : u ∈ Metric.ball 0 r) t (ht : t ∈ Icc (-1 : ℝ) 1) :=
    hpar i u ((ckX hu).2 i) t ht
  have hP : ∀ x : cZg (n := n) p r,
      ∃ P : Qf (𝓡 n) p ≃ₗᵢ[ℝ] Qf (𝓡 n) x.1,
        ∀ v, P v = ∑ i, b.repr v i • aVB p (Y i) x.1 := by
    intro x
    let : FiniteDimensional ℝ (Qf (𝓡 n) p) := by
      unfold TangentSpace
      infer_instance
    let : FiniteDimensional ℝ (Qf (𝓡 n) x.1) := by
      unfold TangentSpace
      infer_instance
    apply kV1 b
      (fun i => aVB p (Y i) x.1)
    · intro i j
      have h := D.tAx p hrU (Y i) (Y j)
        (aum i) (aum j) x.2.1 x.2.2
      change g.inner x.1 (aVB p (Y i) x.1)
        (aVB p (Y j) x.1) = g.inner p (b i) (b j)
      simpa only [oC] using h
    · unfold TangentSpace
      rfl
  choose P hP using hP
  exact ⟨r, Y, hr, hrU, hY, oC, aum, fO, kJ, P, hP⟩
theorem tAy (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ)
      (Y : Fin (Module.finrank ℝ (Qf (𝓡 n) p)) →
        Qd ℝ (Fin n) → Qd ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧
      (∀ i, ContDiff ℝ ∞ (Y i)) ∧
      (∀ i, aVB p (Y i) p = g.orthonormalBasis p i) ∧
      (∀ i u, u ∈ Metric.ball 0 r → ∀ t ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Y i (s • u))
          (-(D.cPH p (t • u) u (Y i (t • u)))) t) ∧
      ∃ P : (x : cZg (n := n) p r) →
          Qf (𝓡 n) p ≃ₗᵢ[ℝ] Qf (𝓡 n) x.1,
        ∀ x v, P x v = ∑ i, (g.orthonormalBasis p).repr v i •
          aVB p (Y i) x.1 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, _, _, P, hP⟩ :=
    D.odt p
  exact ⟨r, Y, hr, hrU, hY, oC, hpar, P, hP⟩
lemma kV4 {ι : Type*} [Fintype ι] (p : M)
    (Y : ι → Qd ℝ (Fin n) → Qd ℝ (Fin n)) (a : ι → ℝ) (x : M) :
    aVB p (fun z => ∑ i, a i • Y i z) x =
      ∑ i, a i • aVB p (Y i) x := by
  unfold aVB aOj
  simp only [map_sum, map_smul]
private lemma tAz (D : aO g) {ι : Type*} (s : Finset ι)
    (W : ι → (x : M) → Qf (𝓡 n) x) (p : M)
    (hW : ∀ i ∈ s, MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (W i)) p) :
    D.connection (fun x => ∑ i ∈ s, W i x) p = ∑ i ∈ s, D.connection (W i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! D.connection.isCovariantDerivativeOn.zero
  | @insert i s hi ih =>
    have hsum := MDifferentiableAt.sum_section (fun j hj => hW j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    change D.connection (W i + (fun x => ∑ j ∈ s, W j x)) p = _
    rw [D.connection.isCovariantDerivativeOn.add (hW i (Finset.mem_insert_self i s)) hsum]
    rw [ih (fun j hj => hW j (Finset.mem_insert_of_mem hj))]
private lemma kV5 (D : aO g) {ι : Type*} [Fintype ι]
    (W : ι → (x : M) → Qf (𝓡 n) x) (a : ι → ℝ) (p : M)
    (hW : ∀ i, Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% (W i)) p) :
    D.connection (fun x => ∑ i, a i • W i x) p = ∑ i, a i • D.connection (W i) p := by
  rw [tAz D Finset.univ (fun i x => a i • W i x) p
    (fun i _ => (hW i).const_smul_section.mdifferentiableAt (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  exact D.connection.isCovariantDerivativeOn.smul_const (a i)
    ((hW i).mdifferentiableAt (by simp))
theorem hN8 (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (Y : Qf (𝓡 n) p → Qd ℝ (Fin n) → Qd ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧
      (∀ v, ContDiff ℝ ∞ (Y v)) ∧
      (∀ v, aVB p (Y v) p = v) ∧
      (∀ v u, u ∈ Metric.ball 0 r → ∀ t ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Y v (s • u))
          (-(D.cPH p (t • u) u (Y v (t • u)))) t) ∧
      (∀ v a, D.connection (aVB p (Y v)) p a = 0) ∧
      (∀ v a, D.connection (D.aiR
        (FiberBundle.extend (Qd ℝ (Fin n)) a)
        (aVB p (Y v))) p a = 0) ∧
      ∃ P : (x : cZg (n := n) p r) →
          Qf (𝓡 n) p ≃ₗᵢ[ℝ] Qf (𝓡 n) x.1,
        ∀ x v, P x v = aVB p (Y v) x.1 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, W, hr, hrU, hW, oC, aum, fO, kJ, P, hP⟩ :=
    D.odt p
  let b := g.orthonormalBasis p
  let Y : Qf (𝓡 n) p → Qd ℝ (Fin n) → Qd ℝ (Fin n) :=
    fun v z => ∑ i, b.repr v i • W i z
  have hY (v) : ContDiff ℝ ∞ (Y v) := by
    apply ContDiff.sum
    intro i _
    exact (hW i).const_smul (b.repr v i)
  have hsum (v) : aVB p (Y v) =
      fun x => ∑ i, b.repr v i • aVB p (W i) x :=
    funext (kV4 p W (b.repr v))
  have hlift (i) (x) (hx : x ∈ (extChartAt (𝓡 n) p).source) :=
    dlC p (hW i).contDiffAt hx
  refine ⟨r, Y, hr, hrU, hY, ?_, ?_, ?_, ?_, P, ?_⟩
  · intro v
    rw [kV4]
    simp only [oC]
    exact b.sum_repr v
  · intro v u hu t ht
    have hd := HasDerivAt.sum (u := Finset.univ) fun i _ =>
      (aum i u hu t ht).const_smul (b.repr v i)
    convert! hd using 1
    · funext s
      simp only [Y, Finset.sum_apply, Pi.smul_apply]
    · simp only [Y, map_sum, map_smul, smul_neg, Finset.sum_neg_distrib]
  · intro v a
    rw [hsum, kV5 D _ _ p (fun i => hlift i p (mem_extChartAt_source p))]
    simp only [sum_apply, smul_apply, fO,
      smul_zero, Finset.sum_const_zero]
  · intro v a
    let X := FiberBundle.extend (Qd ℝ (Fin n)) a
    let Z := fun i => D.aiR X (aVB p (W i))
    have hZ (i) := D.aPr
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qd ℝ (Fin n)) (k := ∞) a)
      (hlift i p (mem_extChartAt_source p))
    have hleft := D.aPr
      (FiberBundle.contMDiffAt_extend (𝓡 n) (Qd ℝ (Fin n)) (k := ∞) a)
      (dlC p (hY v).contDiffAt (mem_extChartAt_source p))
    have heq : D.aiR X (aVB p (Y v)) =ᶠ[𝓝 p]
        fun x => ∑ i, b.repr v i • Z i x := by
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) p] with x hx
      change D.connection (aVB p (Y v)) x (X x) = _
      rw [hsum, kV5 D _ _ x (fun i => hlift i x hx)]
      simp only [sum_apply, smul_apply]
      rfl
    have hright := ContMDiffAt.sum_section (s := Finset.univ) fun i _ =>
      (hZ i).const_smul_section (a := b.repr v i)
    have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hleft.mdifferentiableAt (by simp)) (hright.mdifferentiableAt (by simp)) (by simp) heq
    change D.connection (D.aiR X (aVB p (Y v))) p a = 0
    rw [hc]
    change D.connection (fun x => ∑ i, b.repr v i • Z i x) p a = 0
    rw [kV5 D Z (b.repr v) p hZ]
    simp only [sum_apply, smul_apply]
    simp only [Z, X, kJ, smul_zero, Finset.sum_const_zero]
  · intro x v
    rw [kV4]
    exact hP x v
theorem odu (D : aO g) (p : M) :
    letI : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∃ (r : ℝ) (Y : Qf (𝓡 n) p → Qd ℝ (Fin n) → Qd ℝ (Fin n)),
      0 < r ∧ Metric.ball 0 r ⊆ cZf (n := n) p ∧
      (∀ v, ContDiff ℝ ∞ (Y v)) ∧
      (∀ v, aVB p (Y v) p = v) ∧
      (∀ v u, u ∈ Metric.ball 0 r → ∀ t ∈ Icc (-1 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Y v (s • u))
          (-(D.cPH p (t • u) u (Y v (t • u)))) t) ∧
      ∃ P : (x : cZg (n := n) p r) →
          Qf (𝓡 n) p ≃ₗᵢ[ℝ] Qf (𝓡 n) x.1,
        ∀ x v, P x v = aVB p (Y v) x.1 := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨r, Y, hr, hrU, hY, oC, hpar, _, _, P, hP⟩ :=
    D.hN8 p
  exact ⟨r, Y, hr, hrU, hY, oC, hpar, P, hP⟩
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle BigOperators Topology
open Bundle Set
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
private lemma ql8 {ι : Type} [Fintype ι] [Qg ι]
    (G : F.Point → Matrix ι ι ℝ) (x : F.Point)
    (hG : ∀ i j, Qk (gI n) 𝓘(ℝ) ∞ (fun y => G y i j) x) :
    Qk (gI n) 𝓘(ℝ) ∞ (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  apply ContMDiffAt.sum
  intro σ _
  exact contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hG (σ i) i)
private lemma zr0 {ι : Type} [Fintype ι] [Qg ι]
    (G : F.Point → Matrix ι ι ℝ) (x : F.Point)
    (hG : ∀ i j, Qk (gI n) 𝓘(ℝ) ∞ (fun y => G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qk (gI n) 𝓘(ℝ) ∞ (fun y => (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((ql8 G x hG).inv₀ hx).mul
  apply ql8
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (contMDiffAt_const (I := gI n) (x := x) (n := ∞)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
private theorem emU {ι : Type*} [Fintype ι] {d : ℕ}
    (f : (Fin (d + 1) → ι) → ℝ) :
    (∑ p, f p) = ∑ a, ∑ q, f (Fin.cons a q) := by
  calc
    (∑ p, f p) = ∑ p : ι × (Fin d → ι), f (Fin.cons p.1 p.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) => ι)).symm _ _
        (fun p => congrArg f (Fin.cons_self_tail p).symm)
    _ = _ := Fintype.sum_prod_type _
private theorem zr1
    (D : arj F S) (p : F.Point)
    (A : MultilinearMap ℝ (fun _ : Fin 4 => F.Horizontal p) ℝ)
    (hA : ∀ v, byg D p (v 0) (v 1) (v 2) (v 3) = A v)
    (b : Module.Basis (Fin n) ℝ (F.Horizontal p)) :
    cKL D p =
      ∑ i : Fin 4 → Fin n, ∑ j : Fin 4 → Fin n,
        (∏ r, (Matrix.of (fun a c => F.q8.inner p (b a) (b c)))⁻¹
          (i r) (j r)) *
        (A (fun r => b (i r)) * A (fun r => b (j r))) := by
  let t := F.rW p
  let : Qj (Qd ℝ (Fin n)) (S t).Point := (S t).chartedSpace
  let : RiemannianBundle (Qf (𝓡 n) : (S t).Point → Type _) :=
    ⟨(S t).abN.toRiemannianMetric⟩
  let x := aOx S p
  let j := (S t).aoE x
  let B := A.compLinearMap (fun _ => j.toLinearMap)
  let c := b.map j.symm.toLinearEquiv
  let o := (S t).abN.orthonormalBasis x
  have h := e9h B B c o
  have acN : (Matrix.of (fun a d => inner ℝ (c a) (c d))) =
      Matrix.of (fun a d => F.q8.inner p (b a) (b d)) := by
    ext a d
    change (S t).abN.inner x (j.symm (b a)) (j.symm (b d)) = _
    rw [(S t).ahN]
    simp only [j, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [acN] at h
  have hB (v : Fin 4 → Qf (𝓡 n) x) : B v =
      (D.at1 t).jW x (v 0) (v 1) (v 2) (v 3) := by
    rw [show B v = A (fun r => j (v r)) from rfl, ← hA]
    simp only [byg, j, t, x, ContinuousLinearEquiv.symm_apply_apply]
  have hBc (a : Fin 4 → Fin n) : B (fun r => c (a r)) = A (fun r => b (a r)) := by
    change A (fun r => j (j.symm (b (a r)))) = _
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hBc] at h
  rw [← h]
  simp_rw [hB, ← pow_two]
  rw [emU]
  simp only [emU, Fin.cons_zero, Fintype.sum_unique]
  unfold cKL bfH aO.iQ
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem zrX
    (D : arj F S)
    (hR : cC5 F (k := 4)
      (fun p v => byg D p (v 0) (v 1) (v 2) (v 3))) :
    Qt (gI n) 𝓘(ℝ) ∞ (cKL D) := by
  classical
  let : RiemannianBundle F.Horizontal := ⟨F.q8.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (gI n) ∞
      (Qd ℝ (Fin n)) F.Horizontal :=
    ⟨F.q8.inner, F.q8.contMDiff, fun _ _ _ => rfl⟩
  intro p
  let E := Qd ℝ (Fin n)
  let e := trivializationAt E F.Horizontal p
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let V := e.localFrame b
  let G : F.Point → Matrix (Fin n) (Fin n) ℝ := fun q i j =>
    F.q8.inner q (V i q) (V j q)
  let R : F.Point → (Fin 4 → Fin n) → ℝ := fun q a =>
    byg D q (V (a 0) q) (V (a 1) q) (V (a 2) q) (V (a 3) q)
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p
  have hV (i : Fin n) : aBV F (V i) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ b i
  have hG (i j) : Qk (gI n) 𝓘(ℝ) ∞ (fun q => G q i j) p :=
    ((hV i).contMDiffAt (e.open_baseSet.mem_nhds hp)).inner_bundle
      ((hV j).contMDiffAt (e.open_baseSet.mem_nhds hp))
  have hR' (a : Fin 4 → Fin n) :
      Qk (gI n) 𝓘(ℝ) ∞ (fun q => R q a) p :=
    (hR.2 e.baseSet e.open_baseSet (fun r => V (a r)) (fun r => hV (a r))).contMDiffAt
      (e.open_baseSet.mem_nhds hp)
  have hdet : (G p).det ≠ 0 := by
    have hb := (e.basisAt b hp).linearIndependent
    change (Matrix.gram ℝ (fun i => V i p)).det ≠ 0
    apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    simpa only [V, e.localFrame_apply_of_mem_baseSet b hp] using hb
  have hinv := zr0 G p hG hdet
  have hs : Qk (gI n) 𝓘(ℝ) ∞
      (fun q => ∑ i : Fin 4 → Fin n, ∑ j : Fin 4 → Fin n,
        (∏ r, (G q)⁻¹ (i r) (j r)) * (R q i * R q j)) p := by
    exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
      (ContMDiffAt.prod fun r _ => hinv (i r) (j r)).mul ((hR' i).mul (hR' j))
  apply hs.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  obtain ⟨A, hA⟩ := hR.1 q
  have h := zr1 D q A hA (e.basisAt b hq)
  have hg : Matrix.of (fun a c => F.q8.inner q
      (e.basisAt b hq a) (e.basisAt b hq c)) = G q := by
    ext a c
    simp only [G, V, Matrix.of_apply, e.localFrame_apply_of_mem_baseSet b hq]
  rw [hg] at h
  simpa only [← e.localFrame_apply_of_mem_baseSet b hq, ← hA, V, R] using h
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle BigOperators Topology
open Bundle Filter Set
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qe X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
private lemma dwW {ι : Type} [Fintype ι] [Qg ι]
    (G : F.Point → Matrix ι ι ℝ) (x : F.Point)
    (hG : ∀ i j, Qk (gI n) 𝓘(ℝ) ∞ (fun y => G y i j) x) :
    Qk (gI n) 𝓘(ℝ) ∞ (fun y => (G y).det) x := by
  simp only [Matrix.det_apply']
  apply ContMDiffAt.sum
  intro σ _
  exact contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hG (σ i) i)
private lemma d2r {ι : Type} [Fintype ι] [Qg ι]
    (G : F.Point → Matrix ι ι ℝ) (x : F.Point)
    (hG : ∀ i j, Qk (gI n) 𝓘(ℝ) ∞ (fun y => G y i j) x)
    (hx : (G x).det ≠ 0) (i j : ι) :
    Qk (gI n) 𝓘(ℝ) ∞ (fun y => (G y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((dwW G x hG).inv₀ hx).mul
  apply dwW
  intro a b
  by_cases ha : a = j
  · subst a
    simpa using (contMDiffAt_const (I := gI n) (x := x) (n := ∞)
      (c := (Pi.single i (1 : ℝ) : ι → ℝ) b))
  · simpa [Matrix.updateRow_apply, ha] using hG a b
noncomputable def mn9
    (S : ∀ t : ℝ, aFQ F t) {k : ℕ}
    (T : iGs F (k + 2)) :
    iGs F k := fun p v =>
  let x := aOx S p
  let j := (S (F.rW p)).aoE x
  let b := (S (F.rW p)).abN.orthonormalBasis x
  ∑ i, T p (Fin.cons (j (b i)) (Fin.cons (j (b i)) v))
theorem cC5.ak7 {k : ℕ}
    {T : iGs F (k + 2)}
    (hT : cC5 F T) :
    cC5 F (mn9 S T) := by
  classical
  constructor
  · intro p
    obtain ⟨A, hA⟩ := hT.1 p
    let x := aOx S p
    let j := (S (F.rW p)).aoE x
    let b := (S (F.rW p)).abN.orthonormalBasis x
    refine ⟨∑ i, (A.curryLeft (j (b i))).curryLeft (j (b i)), fun v => ?_⟩
    simp only [mn9, sum_apply, hA, MultilinearMap.curryLeft_apply]
    rfl
  · intro U hU V hV p hp
    let E := Qd ℝ (Fin n)
    let e := trivializationAt E F.Horizontal p
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let W := e.localFrame b
    have hep : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E F.Horizontal p
    let G : F.Point → Matrix (Fin n) (Fin n) ℝ :=
      fun q i j => F.q8.inner q (W i q) (W j q)
    let A : F.Point → Matrix (Fin n) (Fin n) ℝ := fun q i j =>
      T q (Fin.cons (W i q) (Fin.cons (W j q) (fun a => V a q)))
    have hW i : aBV F (W i) e.baseSet :=
      e.contMDiffOn_localFrame_baseSet ∞ b i
    have hG i j : Qk (gI n) 𝓘(ℝ) ∞ (fun q => G q i j) p :=
      (contMDiffAt_totalSpace.mp ((F.q8.contMDiff p).clm_bundle_apply₂
        (F₃ := ℝ) (E₃ := Bundle.Trivial F.Point ℝ)
        ((hW i).contMDiffAt (e.open_baseSet.mem_nhds hep))
        ((hW j).contMDiffAt (e.open_baseSet.mem_nhds hep)))).2
    have hA i j : Qk (gI n) 𝓘(ℝ) ∞ (fun q => A q i j) p := by
      let VV : Fin (k + 2) → as6 F := fun a q =>
        Fin.cons (α := fun _ : Fin (k + 2) => F.Horizontal q) (W i q)
          (Fin.cons (α := fun _ : Fin (k + 1) => F.Horizontal q) (W j q)
            (fun a => V a q)) a
      have hh : ∀ a : Fin (k + 2), aBV F (VV a)
          (U ∩ e.baseSet) := by
        intro a
        refine Fin.cases ((hW i).mono inter_subset_right)
          (fun a => Fin.cases ((hW j).mono inter_subset_right)
            (fun a => (hV a).mono inter_subset_left) a) a
      exact (hT.2 (U ∩ e.baseSet) (hU.inter e.open_baseSet) VV hh).contMDiffAt
        ((hU.inter e.open_baseSet).mem_nhds ⟨hp, hep⟩)
    let : RiemannianBundle F.Horizontal := ⟨F.q8.toRiemannianMetric⟩
    have hdet : (G p).det ≠ 0 := by
      have h := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
        (e.basisAt b hep).linearIndependent
      change (Matrix.gram ℝ (fun i => W i p)).det ≠ 0
      simpa only [W, e.localFrame_apply_of_mem_baseSet b hep] using h
    have hinv := d2r G p hG hdet
    have hs : Qk (gI n) 𝓘(ℝ) ∞
        (fun q => ∑ i, ∑ j, (G q)⁻¹ i j * A q i j) p :=
      ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ => (hinv i j).mul (hA i j)
    apply ContMDiffAt.contMDiffWithinAt
    apply hs.congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hep] with q hq
    let t := F.rW q
    let : Qj (Qd ℝ (Fin n)) (S t).Point := (S t).chartedSpace
    let x := aOx S q
    let j := (S t).aoE x
    let : RiemannianBundle (Qf (𝓡 n) : (S t).Point → Type _) :=
      ⟨(S t).abN.toRiemannianMetric⟩
    let c := (e.basisAt b hq).map j.symm.toLinearEquiv
    obtain ⟨B, hB⟩ := hT.1 q
    let C := (fck B (fun a => V a q)).compl₁₂ j.toLinearMap j.toLinearMap
    have h := cew C c
      ((S t).abN.orthonormalBasis x)
    have hj (v : F.Horizontal q) : j (j.symm v) = v := j.apply_symm_apply v
    have hc i : j (c i) = W i q := by
      change j (j.symm ((e.basisAt b hq) i)) = _
      rw [hj]
      exact (e.localFrame_apply_of_mem_baseSet b hq).symm
    have hg : Matrix.of (fun i l => (S t).abN.inner x (c i) (c l)) = G q := by
      ext i l
      change (S t).abN.inner x (c i) (c l) = G q i l
      rw [(S t).ahN]
      change F.q8.inner q (j (c i)) (j (c l)) = G q i l
      rw [hc, hc]
    change (∑ i, B (Fin.cons (j ((S t).abN.orthonormalBasis x i))
      (Fin.cons (j ((S t).abN.orthonormalBasis x i)) (fun a => V a q)))) =
      ∑ i, ∑ l, (Matrix.of (fun i l => (S t).abN.inner x (c i) (c l)))⁻¹ i l *
        B (Fin.cons (j (c i)) (Fin.cons (j (c l)) (fun a => V a q))) at h
    rw [hg] at h
    simp only [← hB, hc] at h
    simpa only [mn9, A, t, x, j] using h
theorem cC5.perm {k : ℕ}
    {T : iGs F k}
    (hT : cC5 F T) (σ : Equiv.Perm (Fin k)) :
    cC5 F (fun p v => T p (v ∘ σ)) := by
  constructor
  · intro p
    obtain ⟨A, hA⟩ := hT.1 p
    exact ⟨A.domDomCongr σ, fun v => hA _⟩
  · intro U hU V hV
    exact hT.2 U hU (fun i => V (σ i)) (fun i => hV (σ i))
theorem zrV
    (D : arj F S)
    (hR : cC5 F (k := 4)
      (fun p v => byg D p (v 0) (v 1) (v 2) (v 3))) :
    cC5 F (k := 2)
      (fun p v => arB D p (v 0) (v 1)) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective ![2, 0, 3, 1] (by decide)
  have h := (hR.perm σ).ak7 (S := S)
  convert h using 1
  funext p v
  let x := aOx S p
  let j := (S (F.rW p)).aoE x
  let b := (S (F.rW p)).abN.orthonormalBasis x
  change (∑ i, (D.at1 (F.rW p)).jW x
      (j.symm (v 0)) (b i) (j.symm (v 1)) (b i)) =
    ∑ i, (D.at1 (F.rW p)).jW x
      (j.symm (v 0)) (j.symm (j (b i))) (j.symm (v 1)) (j.symm (j (b i)))
  simp only [ContinuousLinearEquiv.symm_apply_apply]
theorem zrW
    (D : arj F S)
    (m5 : cC5 F (k := 2)
      (fun p v => arB D p (v 0) (v 1))) :
    Qt (gI n) 𝓘(ℝ) ∞ (afA D) := by
  have h := m5.ak7 (S := S) (k := 0)
  have hs := h.2 Set.univ isOpen_univ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [contMDiffOn_univ] at hs
  convert hs using 1
  funext p
  let x := aOx S p
  let j := (S (F.rW p)).aoE x
  let b := (S (F.rW p)).abN.orthonormalBasis x
  change (∑ i, (D.at1 (F.rW p)).e4 x (b i) (b i)) =
    ∑ i, (D.at1 (F.rW p)).e4 x
      (j.symm (j (b i))) (j.symm (j (b i)))
  simp only [ContinuousLinearEquiv.symm_apply_apply]
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qe X]
noncomputable def zqz (A : apE n X) (b : A.alS) :
    letI := aHZ A
    TangentBundle (gI n) X → Qd ℝ (Fin n) := by
  letI := aHZ A
  letI := aAo (A.box b).interval
  exact fun v ↦
    (mfderiv (gI n) (gI n) (arN (A.box b)).symm v.proj v.2).2
theorem zqA (A : apE n X) (b : A.alS) :
    letI := aHZ A
    letI : Qi (gI n) ∞ X := cKK A
    ContMDiffOn ((gI n).prod 𝓘(ℝ, ahC n)) (𝓡 n) ∞
      (zqz A b)
      ((π (ahC n) (Qf (gI n) : X → Type _)) ⁻¹'
        (b7g A b : Set X)) := by
  let := aHZ A
  let : Qi (gI n) ∞ X := cKK A
  let := aAo (A.box b).interval
  have hf : ContMDiffOn (gI n) (𝓡 n) ∞
      (fun p : X ↦ ((arN (A.box b)).symm p).2.val) (b7g A b) :=
    (eeu (A.box b)).comp_contMDiffOn (ezl A b)
  have hs := zqu hf (b7g A b).isOpen
  apply hs.congr
  intro v hv
  have hchain := mfderiv_comp_apply v.proj
    ((eeu (A.box b) ((arN (A.box b)).symm v.proj)).mdifferentiableAt
      (by simp))
    (((ezl A b).contMDiffAt
      ((b7g A b).isOpen.mem_nhds hv)).mdifferentiableAt (by simp)) v.2
  rw [gNh] at hchain
  exact hchain.symm
variable {E : Type*} [Qa E] [Qb ℝ E]
  {H : Type*} [Qe H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [Qe M] [Qj H M]
theorem zqB (A : apE n X)
    (f : M → TotalSpace (Qd ℝ (Fin n)) (fun p ↦ bDE A p)) (z : M) :
    letI := aHZ A
    letI : Qi (gI n) ∞ X := cKK A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qk J ((gI n).prod 𝓘(ℝ, ahC n)) ∞
        (j4K A ∘ f) z →
      Qk J ((gI n).prod (𝓡 n)) ∞ f z := by
  let := aHZ A
  let : Qi (gI n) ∞ X := cKK A
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  intro h
  obtain ⟨b, hb⟩ := bUv A (f z).proj
  let := aAo (A.box b).interval
  let e := fqq A b
  let : MemTrivializationAtlas e := iGp A b
  have hbase : Qk J (gI n) ∞ (fun y ↦ (f y).proj) z :=
    (contMDiff_proj (Qf (gI n) : X → Type _)).contMDiffAt.comp z h
  apply (e.contMDiffAt_iff (show f z ∈ e.source from hb)).mpr
  refine ⟨hbase, ?_⟩
  have hopen : IsOpen
      ((π (ahC n) (Qf (gI n) : X → Type _)) ⁻¹'
        (b7g A b : Set X)) :=
    (b7g A b).isOpen.preimage
      (FiberBundle.continuous_proj (ahC n)
        (Qf (gI n) : X → Type _))
  have jU := ((zqA A b).contMDiffAt
    (hopen.mem_nhds (show (j4K A (f z)).proj ∈ b7g A b from hb))).comp z h
  apply jU.congr_of_eventuallyEq
  filter_upwards [hbase.continuousAt.preimage_mem_nhds ((b7g A b).isOpen.mem_nhds hb)]
    with y hy
  have htriv := congrArg Prod.snd
    (qlz A b (f y).proj hy (f y).2)
  have aNB := qli A b (f y).proj hy (f y).2
  have yQ := congrArg Prod.snd (mnP A b (f y).proj hy (f y).2.val)
  exact htriv.trans (aNB.trans yQ)
theorem qlA (A : apE n X)
    (f : M → TotalSpace (Qd ℝ (Fin n)) (fun p ↦ bDE A p)) :
    letI := aHZ A
    letI : Qi (gI n) ∞ X := cKK A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qt J ((gI n).prod (𝓡 n)) ∞ f ↔
      Qt J ((gI n).prod 𝓘(ℝ, ahC n)) ∞
        (j4K A ∘ f) := by
  let := aHZ A
  let : Qi (gI n) ∞ X := cKK A
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  constructor
  · exact fun h ↦ (qk2 A).comp h
  · exact fun h z ↦ zqB A f z (h z)
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qe X]
theorem qlx (A : apE n X) (p : X) :
    letI := bUu A
    letI := b7f A
    trivializationAt (Qd ℝ (Fin n)) (fun p ↦ bDE A p) p =
      fqq A (bUv A p).choose := rfl
theorem qly (A : apE n X) (b : A.alS)
    (p : X) (hp : p ∈ b7g A b) (v : Qd ℝ (Fin n)) :
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := iGp A b
    (fqq A b).symmL ℝ p v = bQq A b p hp v := by
  let := bUu A
  let := b7f A
  let := cvK A
  let := iGp A b
  rw [Trivialization.symmL_apply _ hp]
  exact mnW (b7g A b)
    (fun p hp ↦ (bQq A b p hp).symm) p hp v
theorem qkY (A : apE n X) :
    letI := aHZ A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    letI := drK A
    Qt (gI n)
      ((gI n).prod
        𝓘(ℝ, Qd ℝ (Fin n) →L[ℝ] Qd ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (Qd ℝ (Fin n) →L[ℝ]
        Qd ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun p ↦ bDE A p →L[ℝ] bDE A p →L[ℝ] ℝ)
        p (dGy A p)) := by
  let := aHZ A
  let := bUu A
  let := b7f A
  let := cvK A
  let := drK A
  intro p₀
  let b := (bUv A p₀).choose
  have hb : p₀ ∈ b7g A b := (bUv A p₀).choose_spec
  let := aAo (A.box b).interval
  let := iGp A b
  have hlocal := (zpW (A.box b)).contMDiffAt.comp p₀
    ((ezl A b).contMDiffAt ((b7g A b).isOpen.mem_nhds hb))
  rw [contMDiffAt_section]
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(b7g A b).isOpen.mem_nhds hb] with p hp
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [hom_trivializationAt_apply]
  simp only [inCoordinates, comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (show p ∈ (trivializationAt
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun p ↦ bDE A p →L[ℝ] ℝ) p₀).baseSet from
        ⟨by rw [qlx]; exact hp, mem_univ p⟩)]
  rw [hom_trivializationAt_apply]
  simp only [inCoordinates, comp_apply]
  simp only [qlx]
  change (trivializationAt ℝ (fun _ : X ↦ ℝ) p₀).continuousLinearMapAt ℝ p
      (dGy A p
        ((fqq A b).symmL ℝ p v)
        ((fqq A b).symmL ℝ p w)) = _
  rw [qly A b p hp, qly A b p hp,
    iGo A b p hp, fqo]
  simp
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qe X]
  {A : apE n X}
noncomputable def yKY (eWT : aaM.{u} n)
    (R : GeneralizedFlowCarrierConclusion A) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    p7o R Q hQ a where
  geometry := aYh R Q hQ a
  horizontal := qmf eWT
  zsq := zsr (aYh R Q hQ a)
  bounds := zsf (aYh R Q hQ a)
    (qmf eWT)
  domains := f2r.{u, u} R Q hQ a
  zss := qmg R.compatible
  qmh := f2r.{u, 0} R Q hQ a
  zst := qmg R.fNs
  zsu := zsv (f2r.{u, u} R Q hQ a)
end PoincareMT.aNR
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
structure cn9 (F : kW.{u})
    (T : ℝ) (hT : T ∈ F.lG) where
  blz : ℝ
  qnd : 0 ≤ blz
  gNw : blz < T
  conclusion : a8b (F.slice blz) (F.slice T)
  moH : ∀ hN : Nonempty (F.slice T).carrier,
    (@F.event T hT hN).kQ < blz
  moI : ∀ hE : IsEmpty (F.slice T).carrier,
    (@F.aPe T hT hE).kQ < blz
  gNx :
    ∀ hN : Nonempty (F.slice T).carrier,
      ∀ i : Fin (@F.event T hT hN).w6,
        ∃ j : Fin conclusion.a4D,
          conclusion.kind j = .awG ∧
          Set.Subset ((@F.event T hT hN).caps i).carrier
            (conclusion.bA8 j)
  j43 :
    ∀ _hE : IsEmpty (F.slice T).carrier,
      ∀ i : Fin conclusion.a4D,
        conclusion.kind i ≠ .awG
  predecessor : ℝ
  fqA : predecessor = 0 ∨ predecessor ∈ F.lG
  dGE : predecessor < blz
  ezp :
    Disjoint F.lG (Set.Ioc predecessor blz)
  f2A :
    Disjoint F.lG (Set.Ioo blz T)
  j44 :
    Set.Icc predecessor blz ⊆ F.vO
  iGC :
    Qq (𝓡 3) (𝓡 3)
      (F.slice predecessor).carrier (F.slice blz).carrier ∞
  qne :
    ∀ x, iGC x =
      (F.am3 predecessor blz dGE
        j44 ezp).identify
        ⟨blz, ⟨dGE.le, le_rfl⟩⟩ x
def cn9.zud
    {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
    (E : cn9 F T hT) [hN : Nonempty (F.slice T).carrier] :
    Qq (𝓡 3) (𝓡 3)
      (F.slice (F.event T hT).kQ).carrier (F.slice E.blz).carrier ∞ :=
  (F.event T hT).abr
    ⟨E.blz, ⟨(E.moH hN).le, E.gNw⟩⟩
def cn9.zue
    {F : kW.{u}} {T : ℝ} {hT : T ∈ F.lG}
    (E : cn9 F T hT) [hE : IsEmpty (F.slice T).carrier] :
    Qq (𝓡 3) (𝓡 3)
      (F.slice (F.aPe T hT).kQ).carrier (F.slice E.blz).carrier ∞ :=
  (F.aPe T hT).abr
    ⟨E.blz, ⟨(E.moI hE).le, E.gNw⟩⟩
structure zuf (F : kW.{u})
    (H T T' : ℝ) (hT : T ∈ F.lG) (hT' : T' ∈ F.lG)
    (E : cn9 F T hT)
    (E' : cn9 F T' hT')
    (i : Fin E.conclusion.a4D) where
  order : T < T'
  zug : T' ≤ H
  zuh : ∀ T'' : ℝ, T < T'' → T'' ∈ F.lG → T' ≤ T''
  zui : E'.predecessor = T
  moJ : T < E'.blz
  vO : Set.Icc T E'.blz ⊆ F.vO
  gNy : Disjoint F.lG (Set.Ioc T E'.blz)
  transport : Qq (𝓡 3) (𝓡 3)
    (F.slice T).carrier (F.slice E'.blz).carrier ∞
  zuj : ∀ x,
    transport x = (F.am3 T E'.blz moJ vO gNy).identify
      ⟨E'.blz, ⟨moJ.le, le_rfl⟩⟩ x
  qnf : (F.slice E'.blz).carrier
  zuk : Set.image transport (E.conclusion.bA8 i) =
    connectedComponent qnf
structure iGD (F : kW.{u})
    (H : ℝ)
    (event : ∀ (T : ℝ) (hT : T ∈ F.lG), T ≤ H →
      cn9 F T hT)
    (T : ℝ) (hT : T ∈ F.lG)
    (E : cn9 F T hT)
    (i : Fin E.conclusion.a4D) where
  dV7 : ℝ
  target_mem : dV7 ∈ F.lG
  j45 : dV7 ≤ H
  successor : zuf F H T dV7 hT target_mem E
    (event dV7 target_mem j45) i
def iGD.qng
    {F : kW.{u}} {H : ℝ}
    {event : ∀ (T : ℝ) (hT : T ∈ F.lG), T ≤ H →
      cn9 F T hT}
    {T : ℝ} {hT : T ∈ F.lG}
    {E : cn9 F T hT} {i : Fin E.conclusion.a4D}
    (S : iGD F H event T hT E i) :
    cn9 F S.dV7 S.target_mem :=
  event S.dV7 S.target_mem S.j45
structure qnh (F : kW.{u}) (H : ℝ) where
  admissible : ayj F
  moK : bIG F
  event : ∀ (T : ℝ) (hT : T ∈ F.lG) (_hH : T ≤ H),
    cn9 F T hT
  zul : ∀ (T : ℝ) (hT : T ∈ F.lG)
    (_hH : T ≤ H) (_hN : Nonempty (F.slice T).carrier),
    letI := _hN
    (event T hT _hH).conclusion =
      (Classical.choice (moK.fZt T hT)).conclusion.eX6
        (event T hT _hH).zud
  zum : ∀ (T : ℝ) (hT : T ∈ F.lG)
    (_hH : T ≤ H) (_hE : IsEmpty (F.slice T).carrier),
    letI := _hE
    (event T hT _hH).conclusion =
      (Classical.choice (moK.moL T hT)).conclusion.eX6
        (event T hT _hH).zue
structure bf9
    {M : Type u} [Qe M] [Qw M] [BorelSpace M]
    [Qj (Qd ℝ (Fin 3)) M]
    [Qi (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    (N : aPs (M := M)) where
  global : b5S N
  b2J : fM7 global.certificate.flow
  icC : IsConnected (Set.univ : Set M)
  iGE :
    qnh global.certificate.flow b2J.bWV
variable {M : Type u} [Qe M] [Qw M] [BorelSpace M]
  [Qj (Qd ℝ (Fin 3)) M]
  [Qi (𝓡 3) ∞ M] [T2Space M] [T3Space M]
  [SecondCountableTopology M]
variable {N : aPs (M := M)}
structure bGE (I : bf9 N) where
  c3H : Finset ℝ
  eX7 :
    (↑c3H : Set ℝ) =
      I.global.certificate.flow.lG ∩
        Set.Icc 0 I.b2J.bWV
def bpg (I : bf9 N)
    (L : bGE I) :=
  L.c3H
theorem eX8 (I : bf9 N)
    (L : bGE I) (e : bpg I L) :
    e.1 ∈ I.global.certificate.flow.lG := by
  have h : e.1 ∈ (↑L.c3H : Set ℝ) := e.2
  rw [L.eX7] at h
  exact h.1
theorem f2B (I : bf9 N)
    (L : bGE I) (e : bpg I L) :
    e.1 ≤ I.b2J.bWV := by
  have h : e.1 ∈ (↑L.c3H : Set ℝ) := e.2
  rw [L.eX7] at h
  exact h.2.2
def a13 (I : bf9 N)
    (L : bGE I) (e : bpg I L) :
    cn9 I.global.certificate.flow e.1 (eX8 I L e) :=
  I.iGE.event e.1 (eX8 I L e)
    (f2B I L e)
def fqB (I : bf9 N)
    (L : bGE I) (e : bpg I L) :=
  {i : Fin (a13 I L e).conclusion.a4D //
    (a13 I L e).conclusion.kind i ≠ .awG}
def f2C (I : bf9 N)
    (L : bGE I) :=
  Σ e : bpg I L, fqB I L e
structure f2y
    {M : Type u} [Qe M] [Qw M] [BorelSpace M]
    [Qj (Qd ℝ (Fin 3)) M]
    [Qi (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (I : bf9 N) where
  cil : bGE I
  gNv : ℕ
  cim : Fin gNv → f2C I cil
  zun : Function.Bijective cim
  pieces : Fin gNv → l5
  gNz : ∀ j,
    pieces j =
      (a13 I cil (cim j).1).conclusion.piece
        (cim j).2.1
  qni : ∀ j,
    (a13 I cil (cim j).1).conclusion.kind
        (cim j).2.1 ≠ .awG
  moM :
    ∀ (e : bpg I cil)
      (i : Fin (a13 I cil e).conclusion.a4D),
      (a13 I cil e).conclusion.kind i = .awG →
      iGD I.global.certificate.flow I.b2J.bWV
        I.iGE.event e.1
        (eX8 I cil e)
        (a13 I cil e) i
  zuo :
    ∀ (e : bpg I cil)
      (i : Fin (a13 I cil e).conclusion.a4D)
      (dV8 :
        (a13 I cil e).conclusion.kind i = .awG),
      ∃ e' : bpg I cil,
        (moM e i dV8).dV7 = e'.1 ∧
        HEq (moM e i dV8).qng
          (a13 I cil e')
  assembly : aAG pieces
    (I.global.certificate.flow.slice 0)
  j46 : Nonempty (I.global.certificate.flow.slice 0).carrier
  iGF : IsConnected
    (Set.univ : Set (I.global.certificate.flow.slice 0).carrier)
end PoincareMT
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set Topology
open Poincare.Topology
universe u
namespace PoincareMT.Topology.a41
theorem ac5T
    {X E : Type u} [Qe X] [T2Space X]
    [Qa E] [Qb ℝ E]
    (S : Set X) (e : Qc X (E × ℝ))
    (hS : ∀ x ∈ e.source, x ∈ S ↔ (e x).2 = 0)
    (D : Set E) (hD : Qh D) (t : ℝ) (ht : 0 < t)
    (hKt : D ×ˢ Icc (-t) t ⊆ e.target) (n : Nat) :
    IsIso (homologyMap (aqg
      (ContinuousMap.inclusion
        (subset_union_left : S ⊆ S ∪ (e.symm '' (D ×ˢ Icc (-t) t))ᶜ))
      (A := (Subtype.val : S → X) ⁻¹' (e.symm '' (D ×ˢ Icc (-t) t))ᶜ)
      (B := (Subtype.val : (S ∪ (e.symm '' (D ×ˢ Icc (-t) t))ᶜ : Set X) → X) ⁻¹'
        (e.symm '' (D ×ˢ Icc (-t) t))ᶜ) (fun _ hx => hx)) n) := by
  let K := D ×ˢ Icc (-t) t
  let KX := e.symm '' K
  let L := KXᶜ
  let A := S ∪ L
  let Q := kv7 D t
  let U := e.target
  let AV : Set U := (Subtype.val : U → E × ℝ) ⁻¹' Q
  let LV : Set U := (Subtype.val : U → E × ℝ) ⁻¹' Kᶜ
  let f : C(U, X) := ⟨fun z => e.symm z, e.symm.continuousOn.domRestrict⟩
  let g : C(U, E × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := e.symm.isOpenEmbedding_restrict
  have hg : IsOpenEmbedding g := e.open_target.isOpenEmbedding_subtypeVal
  have hK : Qh K := hD.prod isCompact_Icc
  have hKX : Qh KX := hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have c6g : KX ⊆ e.source := by
    rintro x ⟨z, hz, rfl⟩
    exact e.map_target (hKt hz)
  have kwb : KX ⊆ range f := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨⟨z, hKt hz⟩, rfl⟩
  have nmP : K ⊆ range g := fun z hz => ⟨⟨z, hKt hz⟩, rfl⟩
  have hKmem (z : U) : f z ∈ KX ↔ z.val ∈ K := by
    constructor
    · rintro ⟨w, hw, heq⟩
      have hwz := e.symm.injOn (hKt hw) z.property heq
      exact hwz ▸ hw
    · exact fun hz => ⟨z.val, hz, rfl⟩
  have hfL (z : U) : z ∈ LV ↔ f z ∈ L := (not_congr (hKmem z)).symm
  have hfA (z : U) : z ∈ AV ↔ f z ∈ A := by
    have hs : f z ∈ S ↔ z.val.2 = 0 := by
      change e.symm z.val ∈ S ↔ z.val.2 = 0
      simpa only [e.right_inv z.property] using
        hS (e.symm z.val) (e.map_target z.property)
    exact or_congr hs.symm (hfL z)
  let fA := (f.restrictPreimage A).comp
    (ContinuousMap.inclusion (fun z hz => (hfA z).mp hz))
  let gA := (g.restrictPreimage Q).comp (ContinuousMap.inclusion (fun _ hz => hz))
  let LA : Set A := (Subtype.val : A → X) ⁻¹' L
  let LQ : Set Q := (Subtype.val : Q → E × ℝ) ⁻¹' Kᶜ
  let LAV : Set AV := (Subtype.val : AV → U) ⁻¹' LV
  let F := aqg fA (A := LAV) (B := LA)
    (fun z hz => (hfL z.val).mp hz)
  let G := aqg gA (A := LAV) (B := LQ) (fun _ hz => hz)
  let : IsIso (homologyMap F n) :=
    nmQ f hf hfA hfL
      hKX.isClosed kwb Subset.rfl n
  let : IsIso (homologyMap G n) :=
    nmQ g hg
      (A := AV) (A' := Q) (B := LV) (B' := Kᶜ)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) hK.isClosed nmP Subset.rfl n
  let P := e.kwd
  let R : Set P := (Subtype.val : P → E) ⁻¹' Dᶜ
  let LS : Set S := (Subtype.val : S → X) ⁻¹' L
  let p : C(P, E) := ⟨Subtype.val, continuous_subtype_val⟩
  let s := e.nmR S hS
  let j : C(S, A) := ContinuousMap.inclusion subset_union_left
  let k : C(P, AV) :=
    ⟨fun z => ⟨⟨(z.val, 0), z.property⟩, Or.inl rfl⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_subtype_val.prodMk continuous_const⟩
  have nmS (z : P) : z ∈ R ↔ s z ∈ LS := by
    change z.val ∉ D ↔ f ⟨(z.val, 0), z.property⟩ ∉ KX
    rw [hKmem]
    constructor
    · exact fun hz hKz => hz hKz.1
    · intro hz hDz
      exact hz ⟨hDz, neg_nonpos.mpr ht.le, ht.le⟩
  let Pm := aqg p (A := R) (B := Dᶜ) (fun _ hz => hz)
  let Sm := aqg s (A := R) (B := LS) (fun z hz => (nmS z).mp hz)
  let J := aqg j (A := LS) (B := LA) (fun _ hz => hz)
  let H := aqg k (A := R) (B := LAV) (fun _ hz hKz => hz hKz.1)
  let C := aqg (i48 D t) (A := Dᶜ) (B := LQ)
    (fun _ hz hKz => hz hKz.1)
  have mwq : D ⊆ range p := by
    intro z hz
    exact ⟨⟨z, hKt ⟨hz, neg_nonpos.mpr ht.le, ht.le⟩⟩, rfl⟩
  let : IsIso (homologyMap Pm n) := i5b p
    e.ac5U.isOpenEmbedding_subtypeVal (fun _ => Iff.rfl)
    hD.isClosed mwq Subset.rfl n
  have ac5V : (Subtype.val : S → X) ⁻¹' KX ⊆ range s := by
    intro z hz
    exact (e.ac5W S hS z).mpr (c6g hz)
  let : IsIso (homologyMap Sm n) := i5b s
    (e.ac5X S hS) nmS
    (hKX.isClosed.preimage continuous_subtype_val) ac5V Subset.rfl n
  let : IsIso (homologyMap C n) := ac5O D t
    hD.isClosed ht n
  have hleft : Sm ≫ J = H ≫ F := by
    dsimp only [Sm, J, H, F]
    rw [diD s j (A := R) (B := LS) (D := LA)
      (fun z hz => (nmS z).mp hz) (fun _ hz => hz),
      diD k fA (A := R) (B := LAV) (D := LA)
        (fun _ hz hKz => hz hKz.1) (fun z hz => (hfL z.val).mp hz)]
    rfl
  have hright : Pm ≫ C = H ≫ G := by
    dsimp only [Pm, C, H, G]
    rw [diD p (i48 D t) (A := R) (B := Dᶜ) (D := LQ)
      (fun _ hz => hz) (fun _ hz hKz => hz hKz.1),
      diD k gA (A := R) (B := LAV) (D := LQ)
        (fun _ hz hKz => hz hKz.1) (fun _ hz => hz)]
    rfl
  have rOx := congrArg (fun q => homologyMap q n) hleft
  have jpZ := congrArg (fun q => homologyMap q n) hright
  rw [homologyMap_comp, homologyMap_comp] at rOx jpZ
  let : IsIso (homologyMap H n ≫ homologyMap G n) := by
    rw [← jpZ]
    infer_instance
  let : IsIso (homologyMap H n) := IsIso.of_isIso_comp_right
    (homologyMap H n) (homologyMap G n)
  let : IsIso (homologyMap Sm n ≫ homologyMap J n) := by
    rw [rOx]
    infer_instance
  exact IsIso.of_isIso_comp_left (homologyMap Sm n) (homologyMap J n)
end PoincareMT.Topology.a41
end
end
section
open Set Function Topology
open scoped Manifold ContDiff
universe u
namespace Poincare.Topology
theorem jKG (n : ℕ) (M : Type*)
    [Qe M] [Qj (Qd ℝ (Fin n)) M] :
    byC M := by
  apply byC.adrx
  intro x
  let e := chartAt (Qd ℝ (Fin n)) x
  have hx : x ∈ e.source := mem_chart_source _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let U := e.symm '' Metric.ball (e x) r
  have hUopen : IsOpen U := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball
  have hxU : x ∈ U := ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩
  let : Qr (Metric.ball (e x) r) :=
    (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
  let : Qr U :=
    (e.symm.homeomorphOfImageSubsetSource hball rfl).contractibleSpace_iff.mp inferInstance
  exact ⟨U, hUopen.mem_nhds hxU, show SimplyConnectedSpace U from inferInstance⟩
theorem adry {E X : Type*} [Qe E]
    [Qe X] [T2Space X] {p : E → X} (hp : IsCoveringMap p) :
    T2Space E := by
  constructor
  intro e₁ e₂ hne
  by_cases he : p e₁ = p e₂
  · exact hp.isSeparatedMap e₁ e₂ he hne
  · obtain ⟨U, V, hU, hV, heU, heV, hUV⟩ := t2_separation he
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous,
      heU, heV, hUV.preimage p⟩
namespace a5M
variable {M : Type*} [Qe M]
  [Qj (Qd ℝ (Fin 3)) M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [byC M]
@[instance_reducible] noncomputable def chartedSpace (x₀ : M) :
    Qj (Qd ℝ (Fin 3)) (a5M x₀) :=
  Poincare.Manifold.cj1.chartedSpace (isCoveringMap x₀).isLocalHomeomorph
theorem isManifold [Qi (𝓡 3) ∞ M] (x₀ : M) :
    letI := chartedSpace x₀
    Qi (𝓡 3) ∞ (a5M x₀) :=
  Poincare.Manifold.cj1.isManifold
    (isCoveringMap x₀).isLocalHomeomorph (𝓡 3) ∞
theorem isLocalDiffeomorph [Qi (𝓡 3) ∞ M] (x₀ : M) :
    letI := chartedSpace x₀
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (proj (x₀ := x₀)) :=
  Poincare.Manifold.cj1.isLocalDiffeomorph
    (isCoveringMap x₀).isLocalHomeomorph (𝓡 3) ∞
omit [Qj (Qd ℝ (Fin 3)) M] in
theorem t2Space [T2Space M] (x₀ : M) : T2Space (a5M x₀) :=
  adry (isCoveringMap x₀)
theorem t3Space [T2Space M] (x₀ : M) : T3Space (a5M x₀) := by
  let := chartedSpace x₀
  let := t2Space x₀
  let : LocallyCompactSpace (a5M x₀) :=
    ChartedSpace.locallyCompactSpace (Qd ℝ (Fin 3)) (a5M x₀)
  infer_instance
end a5M
end Poincare.Topology
namespace PoincareMT.axp
variable {M : Type u} [Qe M]
  [Qj (Qd ℝ (Fin 3)) M] [Qi (𝓡 3) ∞ M]
  [Qw M] [BorelSpace M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
open Poincare.Topology
end PoincareMT.axp
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aq8.adoD
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2)
    {n : ℕ} {p : Polygon E (n + 2)} (hp : aq8 p)
    (X : E →ₗ[ℝ] ℝ) (hLR : X (p 0) < X (p (Fin.last (n + 1))))
    (hX : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 1) →
      X (p 0) < X (p i) ∧ X (p i) < X (p (Fin.last (n + 1))))
    (u : Fin (n + 2)) (hu0 : u ≠ 0) (hul : u ≠ Fin.last (n + 1))
    (kyk : ¬ bde p u) :
    let B := {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
      ¬ bde p k}
    ∃ g : Fin (n + 2) → Fin (n + 2), ∃ N : ℕ,
      (∀ k, k ∉ B → g k = k) ∧
      (∀ k ∈ B, ∃ f : E ≃ᴬ[ℝ] (ℝ × ℝ),
        f (p k) = (0, 0) ∧ f (p ((finRotate (n + 2)).symm k)) = (1, 0) ∧
        f (p (finRotate (n + 2) k)) = (0, 1) ∧
        g k ≠ 0 ∧ g k ≠ Fin.last (n + 1) ∧ g k ≠ k ∧
        g k ≠ (finRotate (n + 2)).symm k ∧ g k ≠ finRotate (n + 2) k ∧
        f (p (g k)) ∈ aFX ∧ 0 < (f (p (g k))).1 ∧
        0 < (f (p (g k))).2 ∧
        (∀ l, l ≠ k → l ≠ (finRotate (n + 2)).symm k →
          l ≠ finRotate (n + 2) k → f (p l) ∈ aFX →
          (f (p (g k))).1 + (f (p (g k))).2 ≤ (f (p l)).1 + (f (p l)).2) ∧
        Disjoint (openSegment ℝ (p k) (p (g k))) (aul p)) ∧
      (∀ k ∈ B, g k ≠ k) ∧
      (∀ k ∈ B, g k ∈ B → g (g k) ≠ k) ∧
      (∀ k ∈ B, Disjoint (openSegment ℝ (p k) (p (g k))) (aul p)) ∧
      (∀ k ∈ B, ∀ l ∈ B, k ≠ l →
        segment ℝ (p k) (p (g k)) ∩ segment ℝ (p l) (p (g l)) =
          {p k, p (g k)} ∩ {p l, p (g l)}) ∧
      let A := {k : Fin (n + 2) | k ∈ B ∧
        k ≠ (finRotate (n + 2)).symm u ∧ k ≠ finRotate (n + 2) u}
      let v := fun t : ℕ => g^[t] u
      0 < N ∧ (∀ t : ℕ, t < N → v t ∈ A) ∧
      Function.Injective (fun i : Fin N => v i.val) ∧
      (∀ t : ℕ, t ≤ N → v t ≠ 0 ∧ v t ≠ Fin.last (n + 1)) ∧
      ((bde p (v N) ∧ v N ≠ (finRotate (n + 2)).symm u ∧
          v N ≠ finRotate (n + 2) u ∧
          Function.Injective (fun i : Fin (N + 1) => v i.val)) ∨
        ((v N = (finRotate (n + 2)).symm u ∨ v N = finRotate (n + 2) u) ∧
          2 ≤ N ∧ Function.Injective (fun i : Fin (N + 1) => v i.val) ∧
          ∃ cT : Fin (N + 1) ↪ Fin (n + 2),
            (∀ i, cT i = v i.val) ∧ cT 0 = u ∧ cT (Fin.last N) = v N ∧
            (∀ i : Fin N, cT i.succ = g (cT i.castSucc)) ∧
            (∀ i, cT i ≠ 0 ∧ cT i ≠ Fin.last (n + 1)) ∧
            (∀ i : Fin N, cT i.castSucc ∈ A) ∧
            (let w := if v N = (finRotate (n + 2)).symm u
              then finRotate (n + 2) u else (finRotate (n + 2)).symm u
             w ∉ range cT)) ∨
        ∃ j : Fin N, v N = v j.val ∧
          let m := N - j.val
          3 ≤ m ∧ ∃ c : Fin m ↪ Fin (n + 2), ∃ r : Polygon E m,
            (∀ i, c i = v (j.val + i.val)) ∧ r = Polygon.mk (fun i => p (c i)) ∧
            amq r ∧
            (∀ i, c i ∈ A ∧ c (finRotate m i) = g (c i)) ∧
            (∀ i, r.edgeSet ℝ i = segment ℝ (p (c i)) (p (g (c i)))) ∧
            r.boundary ℝ ∩ aul p = range r ∧
            p 0 ∈ aHy r ∧ p (Fin.last (n + 1)) ∈ aHy r ∧
            (∀ i, ∃ eps : ℝ, 0 < eps ∧ ∃ W Sm Sp : Set E,
              IsOpen W ∧ r i ∈ W ∧ IsPreconnected Sm ∧ IsPreconnected Sp ∧
              Sm ∪ Sp = W \ r.boundary ℝ ∧
              (∀ t ∈ Ioo 0 eps,
                AffineMap.lineMap (r i) (p ((finRotate (n + 2)).symm (c i))) t ∈ Sm) ∧
              (∀ t ∈ Ioo 0 eps,
                AffineMap.lineMap (r i) (p (finRotate (n + 2) (c i))) t ∈ Sp))) := by
  classical
  dsimp only
  let B := {k : Fin (n + 2) | k ≠ 0 ∧ k ≠ Fin.last (n + 1) ∧
    ¬ bde p k}
  obtain ⟨g, hout, dms, h1, h2, cdN, hinc⟩ :=
    hp.adow hdim X hLR hX
  let A := {k : Fin (n + 2) | k ∈ B ∧
    k ≠ (finRotate (n + 2)).symm u ∧ k ≠ finRotate (n + 2) u}
  let v (t : ℕ) := g^[t] u
  have hstep (t : ℕ) : v (t + 1) = g (v t) := Function.iterate_succ_apply' g t u
  obtain ⟨ei, ej, hei, hej, hep, hes, _⟩ := b8o u hu0 hul
  have hup : u ≠ (finRotate (n + 2)).symm u := by
    rw [← hep, ← hei]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hus : u ≠ finRotate (n + 2) u := by
    rw [← hes, ← hej]
    intro hh
    have hv := congrArg Fin.val hh
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hps : (finRotate (n + 2)).symm u ≠ finRotate (n + 2) u := by
    intro hh
    have hv := congrArg Fin.val (hep.trans (hh.trans hes.symm))
    have hu := congrArg Fin.val (hei.trans hej.symm)
    simp only [Fin.val_succ, Fin.val_castSucc] at hv hu
    omega
  have huB : u ∈ B := ⟨hu0, hul, kyk⟩
  obtain ⟨N, hN, hact, hinj, ae3⟩ :=
    adnY g A u ⟨huB, hup, hus⟩
  have cMc (t : ℕ) (ht : t ≤ N) : v t ≠ 0 ∧ v t ≠ Fin.last (n + 1) := by
    by_cases hlt : t < N
    · exact ⟨(hact t hlt).1.1, (hact t hlt).1.2.1⟩
    · have htN : t = N := by omega
      subst t
      have aeH := (hact (N - 1) (by omega)).1
      obtain ⟨_, _, _, _, hzero, hlast, _⟩ := dms (v (N - 1)) aeH
      rw [show N = (N - 1) + 1 from by omega, hstep]
      exact ⟨hzero, hlast⟩
  refine ⟨g, N, hout, dms, h1, h2, cdN, hinc, hN, hact, hinj, cMc, ?_⟩
  rcases ae3 with ⟨bqV, e3l⟩ | ⟨j, lZ⟩
  · by_cases hn : v N = (finRotate (n + 2)).symm u ∨ v N = finRotate (n + 2) u
    · right; left
      have htwo : 2 ≤ N := by
        by_contra hh
        have bNh : N = 1 := by omega
        obtain ⟨_, _, _, _, _, _, _, hgp, hgs, _⟩ := dms u huB
        have hv1 : v N = g u := by simp [v, bNh]
        exact hn.elim (fun h => hgp (hv1.symm.trans h)) (fun h => hgs (hv1.symm.trans h))
      let cT : Fin (N + 1) ↪ Fin (n + 2) := ⟨fun i => v i.val, e3l⟩
      refine ⟨hn, htwo, e3l, cT, fun _ => rfl, rfl, rfl,
        fun i => hstep i.val, fun i => cMc i.val (by omega),
        fun i => hact i.val i.isLt, ?_⟩
      rintro ⟨i, hi⟩
      change v i.val = _ at hi
      by_cases hiN : i.val < N
      · have hai := hact i.val hiN
        split_ifs at hi with hh
        · exact hai.2.2 hi
        · exact hai.2.1 hi
      · have rUK : i.val = N := by omega
        rw [rUK] at hi
        split_ifs at hi with hh
        · exact hps (hh.symm.trans hi)
        · exact hh hi
    · left
      have hnp : v N ≠ (finRotate (n + 2)).symm u := fun h => hn (Or.inl h)
      have hns : v N ≠ finRotate (n + 2) u := fun h => hn (Or.inr h)
      refine ⟨?_, hnp, hns, e3l⟩
      by_contra had
      exact bqV ⟨⟨(cMc N le_rfl).1, (cMc N le_rfl).2, had⟩, hnp, hns⟩
  · right; right
    obtain ⟨aGy, r, hrv, hr, hnext, u6, kS⟩ :=
      adnZ g A u p (aul p)
        hp.aTP (e6B p)
        (fun k hk => h1 k hk.1) (fun k hk hk' => h2 k hk.1 hk'.1)
        (fun k hk => cdN k hk.1) (fun k hk l hl hkl => hinc k hk.1 l hl.1 hkl)
        N j.val j.isLt hact hinj lZ
    let m := N - j.val
    have hbound (i : Fin m) : j.val + i.val < N := by have := i.isLt; dsimp [m] at *; omega
    let c : Fin m ↪ Fin (n + 2) := ⟨fun i => v (j.val + i.val), by
      intro i k hh
      have hv := congrArg Fin.val
        (hinj (a₁ := ⟨j.val + i.val, hbound i⟩) (a₂ := ⟨j.val + k.val, hbound k⟩) hh)
      apply Fin.ext
      dsimp only at hv
      omega⟩
    have hri (i : Fin m) : r i = p (c i) := hrv i
    have hre : r = Polygon.mk (fun i => p (c i)) := by
      cases r
      congr 1
      exact funext hri
    have hcA (i : Fin m) : c i ∈ A := (hnext i).1
    have kyl (i : Fin m) : c (finRotate m i) = g (c i) := (hnext i).2
    let Xc : E →L[ℝ] ℝ := X.toContinuousLinearMap
    let y := p (Fin.last (n + 1)) - p 0
    have hdy : 0 < X y := by dsimp [y]; rw [map_sub]; exact sub_pos.mpr hLR
    have hsurj : Function.Surjective Xc := by
      intro t
      refine ⟨(t / X y) • y, ?_⟩
      change X ((t / X y) • y) = t
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hdy.ne']
    have hbelow (Y : E →L[ℝ] ℝ) (hY : Function.Surjective Y) (z : E)
        (hz : ∀ i : Fin m, Y z < Y (r i)) : z ∈ aHy r := by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, by dsimp [m]; omega⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => Y (r i)) hne
      exact j60 r Y hY (Y (r i))
        (fun k => hmin k (Finset.mem_univ k)) (hz i)
    have hleft : p 0 ∈ aHy r := hbelow Xc hsurj (p 0) (by
      intro i
      rw [hri]
      exact (hX (c i) (hcA i).1.1 (hcA i).1.2.1).1)
    have adoE : Function.Surjective (-Xc) := by
      intro t
      obtain ⟨z, hz⟩ := hsurj (-t)
      refine ⟨z, ?_⟩
      change -Xc z = t
      rw [hz, neg_neg]
    have hright : p (Fin.last (n + 1)) ∈ aHy r :=
      hbelow (-Xc) adoE (p (Fin.last (n + 1))) (by
        intro i
        change -Xc (p (Fin.last (n + 1))) < -Xc (r i)
        rw [neg_lt_neg_iff, hri]
        exact (hX (c i) (hcA i).1.1 (hcA i).1.2.1).2)
    refine ⟨j, lZ, aGy, c, r, fun _ => rfl, hre, hr,
      fun i => ⟨hcA i, kyl i⟩, u6, kS, hleft, hright, ?_⟩
    intro i
    let ip := (finRotate m).symm i
    let k := c i
    let l := c ip
    have hk : k ∈ B := (hcA i).1
    have hl : l ∈ B := (hcA ip).1
    have hgl : g l = k := by
      have hh := kyl ip
      dsimp only [ip] at hh
      rw [Equiv.apply_symm_apply] at hh
      exact hh.symm
    have fgJ := dms l hl
    rw [hgl] at fgJ
    obtain ⟨F, hFl, hFp, hFs, hk0, hkl, i7j, hkp, hks, hkT,
      adoF, adoG, hmin, _⟩ := fgJ
    have ju := hp.nsr l k F
      hl.1 hl.2.1 hk0 hkl hFl hFp hFs i7j hkp hks hkT hmin
    let H : E →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap.comp
      F.toAffineEquiv.toAffineMap
    have hHl : H (p l) < H (p k) := by
      change (F (p l)).1 + (F (p l)).2 < (F (p k)).1 + (F (p k)).2
      rw [hFl]
      simpa only [Prod.fst, Prod.snd, zero_add] using add_pos adoF adoG
    obtain ⟨f, hfk, hfp, hfs, _, _, _, _, _, _, nsB, nsC, _⟩ := dms k hk
    obtain ⟨U, hU, hiU, hUeq⟩ := gOj
      (fun a : Fin m => r.edgeSet ℝ a)
      (fun a => (eYH r a).isClosed) {ip, i} (r i) (by
        intro a ha
        rcases (hr.aVV i a).mp ha with hh | hh
        · exact Or.inr hh.symm
        · left
          apply (finRotate m).injective
          exact hh.symm.trans ((finRotate m).apply_symm_apply i).symm)
    have i7n : r.edgeSet ℝ ip = segment ℝ (p k) (p l) := by
      rw [u6]
      change segment ℝ (p l) (p (g l)) = _
      rw [hgl, segment_symm]
    have i7o : r.edgeSet ℝ i = segment ℝ (p k) (p (g k)) := u6 i
    have c3u (x : E) (hx : x ∈ U) :
        x ∈ r.boundary ℝ ↔ x ∈ segment ℝ (p k) (p l) ∪ segment ℝ (p k) (p (g k)) := by
      have hh := hUeq x hx
      change x ∈ r.boundary ℝ ↔ _ at hh
      rw [hh]
      constructor
      · rintro ⟨a, ha, hxa⟩
        rcases ha with rfl | rfl
        · exact Or.inl (i7n ▸ hxa)
        · exact Or.inr (i7o ▸ hxa)
      · rintro (hx' | hx')
        · exact ⟨ip, Or.inl rfl, i7n.symm ▸ hx'⟩
        · exact ⟨i, Or.inr rfl, i7o.symm ▸ hx'⟩
    obtain ⟨e, rho, eps, _, _, _, _, _, _, _, oQ, _, hW, hkW, _, _,
      hCm, hCp, _, hcover, _, _, _, _, _, _, _, _, _, bAh⟩ :=
      rVg hp k l (g k) hk.1 hk.2.1 f H
        hfk hfp hfs ⟨nsB, nsC⟩ hHl ju.1 ju.2
        (r.boundary ℝ) U univ hU (hri i ▸ hiU) c3u isOpen_univ (mem_univ _)
    refine ⟨eps, oQ, e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo (-rho) rho),
      e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo 0 rho), e ⁻¹' (Ioo (-rho) rho ×ˢ Ioo (-rho) 0),
      hW, (hri i).symm ▸ hkW, hCp.isPreconnected, hCm.isPreconnected, ?_, ?_, ?_⟩
    · rw [union_comm]
      exact hcover
    · intro t ht
      rw [hri]
      exact (bAh t ht).1
    · intro t ht
      rw [hri]
      exact (bAh t ht).2.1
end PoincareMT.M25.abJ
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
theorem rXg
    (L : Qd Real (Fin 3) ≃L[Real] Qd Real (Fin 3))
    (hL : 0 < L.toLinearEquiv.toLinearMap.det) (d : Nat) :
    homologyMap (aqg (⟨L, L.continuous⟩ :
      C(Qd Real (Fin 3), Qd Real (Fin 3)))
      (A := ({0}ᶜ : Set (Qd Real (Fin 3))))
      (B := ({0}ᶜ : Set (Qd Real (Fin 3))))
      (by intro x hx h; exact hx (L.injective (h.trans L.map_zero.symm)))) d =
        𝟙 (dKW (Qd Real (Fin 3)) 0 d) := by
  obtain ⟨H, hH⟩ := adv7 L hL
  have h := ntx H
    (A := ({0}ᶜ : Set (Qd Real (Fin 3))))
    (B := ({0}ᶜ : Set (Qd Real (Fin 3))))
    (fun _ hx => hx)
    (by intro x hx h; exact hx (L.injective (h.trans L.map_zero.symm))) hH d
  rw [← h]
  exact adv8 0 d
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
noncomputable section
open CategoryTheory HomologicalComplex Set Filter
open scoped Topology
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
structure aqA (X : Type u) [Qe X] where
  aql : ∀ x : X, dKW X x 3
  generates : ∀ x : X, ∃ e : Int ≃ₗ[Int] dKW X x 3, e 1 = aql x
  fzW : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ b : aiG U 3, ∀ y : X, ∀ hy : y ∈ U,
      ahH (singleton_subset_iff.mpr hy) 3 b = aql y
namespace aqA
variable {X Y : Type u} [Qe X] [Qe Y]
def basis (O : aqA X) (x : X) : Int ≃ₗ[Int] dKW X x 3 :=
  (O.generates x).choose
@[simp]
theorem basis_one (O : aqA X) (x : X) : O.basis x 1 = O.aql x :=
  (O.generates x).choose_spec
theorem basis_apply (O : aqA X) (x : X) (z : Int) :
    O.basis x z = z • O.aql x := by
  simpa using map_zsmul (O.basis x) z (1 : Int)
theorem adv6 (O : aqA X) (x : X) :
    O.aql x ≠ -O.aql x := by
  intro h
  have he : (1 : Int) = -1 := (O.basis x).injective (by
    simpa only [map_neg, basis_one] using h)
  omega
def pullback [T2Space X] [T2Space Y] [LocallyCompactSpace X]
    (O : aqA Y) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f) :
    aqA X where
  aql := bNV f hf O.aql
  generates x := by
    refine ⟨(O.basis (f x)).trans (bRi f hf x 3).symm, ?_⟩
    apply (bRi f hf x 3).injective
    change (bRi f hf x 3)
      ((bRi f hf x 3).symm (O.basis (f x) 1)) = _
    rw [LinearEquiv.apply_symm_apply, basis_one]
    exact (rXo f hf O.aql x).symm
  fzW := ntG f hf
    O.aql O.fzW
theorem map_pullback [T2Space X] [T2Space Y] [LocallyCompactSpace X]
    (O : aqA Y) (f : C(X, Y)) (hf : _root_.Topology.IsOpenEmbedding f)
    (x : X) :
    aJX f hf.injective x 3 ((O.pullback f hf).aql x) =
      O.aql (f x) :=
  rXo f hf O.aql x
theorem m81 [T2Space X] (O P : aqA X) :
    IsLocallyConstant (fun x : X => (P.basis x).symm (O.aql x)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let z : Int := (P.basis x).symm (O.aql x)
  obtain ⟨U, hU, hxU, a, ha⟩ := O.fzW x
  obtain ⟨V, hV, hxV, b, hb⟩ := P.fzW x
  have hpoint : ahH (singleton_subset_iff.mpr hxU) 3 a =
      ahH (singleton_subset_iff.mpr hxV) 3 (z • b) := by
    rw [map_zsmul, ha x hxU, hb x hxV, ← P.basis_apply,
      LinearEquiv.apply_symm_apply]
  obtain ⟨W, hW, hxW, he⟩ :=
    nmW U V 3 a (z • b) x hxU hxV hpoint
  refine ⟨U ∩ V ∩ W, (hU.inter hV).inter hW, ⟨⟨hxU, hxV⟩, hxW⟩, ?_⟩
  intro y hy
  apply (P.basis y).injective
  rw [LinearEquiv.apply_symm_apply, P.basis_apply]
  have h := he y hy
  simpa only [map_zsmul, ha y hy.1.1, hb y hy.1.2] using h
end aqA
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
structure ntt
    {M : Type u} [Qe M] [Qw M] [BorelSpace M]
    [Qj (Qd ℝ (Fin 3)) M]
    [Qi (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M] (N : aPs (M := M)) where
  global : b5S N
  reduction : Nonempty (moN (global.certificate.flow.slice 0))
end PoincareMT
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem abx4 (A : SimplicialComplex ℝ E) (hAK : A ≤ K) :
    ∃ (f g : E → E) (e : K.space ≃ₜ K.space),
      K.aaB.n9 f ∧
      (K.aK3 (fun s => s.val.br3 A.vertices)
        (K.eD3 A.vertices)).n9 g ∧
      e.f8 ∧ e.symm.f8 ∧
      (∀ s : K.faces, f (s.val.centroid ℝ id) = s.val.br3 A.vertices) ∧
      (∀ s : K.faces, g (s.val.br3 A.vertices) = s.val.centroid ℝ id) ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      (∀ x : K.space, (e.symm x : E) = g x) ∧
      (∀ L : SimplicialComplex ℝ E, L ≤ K →
        f '' L.space = L.space ∧ g '' L.space = L.space) ∧ EqOn f id A.space := by
  classical
  let c : K.faces → E := fun s => s.val.centroid ℝ id
  have hc (s : K.faces) : ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s := by
    have hs := K.nonempty_of_mem_faces s.property
    refine ⟨s.val.centroidWeights ℝ, ?_,
      s.val.sum_centroidWeights_eq_one_of_nonempty ℝ hs, ?_⟩
    · intro v _
      simp only [Finset.centroidWeights_apply, inv_pos]
      exact_mod_cast hs.card_pos
    · change (∑ v ∈ s.val, s.val.centroidWeights ℝ v • v) = s.val.centroid ℝ id
      rw [Finset.e33 _ hs]
      simp only [Finset.centroidWeights_apply, Finset.smul_sum, id_eq]
  let d : K.faces → E := fun s => s.val.br3 A.vertices
  have hd := K.eD3 A.vertices
  obtain ⟨f, g, e, hf, hg, he, hei, hfc, hgd, hval, hinv⟩ :=
    K.abAQ c d hc hd
  have hfg : RightInvOn g f K.space := by
    intro x hx
    calc
      f (g x) = f (e.symm ⟨x, hx⟩) := congrArg f (hinv ⟨x, hx⟩).symm
      _ = (e (e.symm ⟨x, hx⟩) : E) := (hval (e.symm ⟨x, hx⟩)).symm
      _ = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  have hgf : RightInvOn f g K.space := by
    intro x hx
    calc
      g (f x) = g (e ⟨x, hx⟩) := congrArg g (hval ⟨x, hx⟩).symm
      _ = (e.symm (e ⟨x, hx⟩) : E) := (hinv (e ⟨x, hx⟩)).symm
      _ = x := congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hfB : K.aaB.n9 f := hf
  refine ⟨f, g, e, hfB, hg, he, hei, hfc, hgd, hval, hinv, ?_, ?_⟩
  · intro L hLK
    exact ⟨K.rgp c hc d hd hf hg hfc hgd hfg hLK,
      K.rgp d hd c hc hg hf hgd hfc hgf hLK⟩
  · apply K.abAR c hc hf hAK
    intro s
    exact (hfc ⟨s.val, hAK s.property⟩).trans
      (s.val.abyf (A.nonempty_of_mem_faces s.property) A.vertices
        (Or.inl (fun v hv => A.down_closed s.property
          (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))))
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
variable {X : Type*} [Qe X]
private theorem abus {C L : Set X}
    (hC : IsClosed C) (hLC : L ⊆ interior C) :
    closure (C \ L) = C \ interior L := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨closure_minimal sdiff_subset hC hx, ?_⟩
    have abY : closure (C \ L) ⊆ closure Lᶜ :=
      closure_mono (fun _ hy => hy.2)
    have iCM := abY hx
    simpa only [closure_compl, mem_compl_iff] using iCM
  · rintro x ⟨hxC, hxL⟩
    by_cases hxl : x ∈ L
    · have hxc : x ∈ closure Lᶜ := by
        simpa only [closure_compl, mem_compl_iff] using hxL
      have hsub : interior C ∩ Lᶜ ⊆ C \ L :=
        fun _ hy => ⟨interior_subset hy.1, hy.2⟩
      exact closure_mono hsub
        (isOpen_interior.inter_closure ⟨hLC hxl, hxc⟩)
    · exact subset_closure ⟨hxC, hxl⟩
variable [T2Space X]
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem abut
    {C L : Set X} (hC : Qh C) (hLC : L ⊆ interior C)
    (K P : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hPK : P ≤ K)
    (F : X → E) (hF : Ql F) (H : C ≃ₜ K.space)
    (hHF : ∀ x : C, (H x : E) = F x) (hP : P.space = F '' L) :
    ∃ (N : SimplicialComplex ℝ E) (J : (C \ interior L : Set X) ≃ₜ N.space),
      N ≤ K ∧ N.faces.Finite ∧ N.space = F '' (C \ interior L) ∧
      (∀ x : (C \ interior L : Set X), (J x : E) = F x) ∧
      ∀ A : SimplicialComplex ℝ E, A ≤ K →
        A.space ⊆ F '' (C \ interior L) → A ≤ N := by
  have dhf : L ⊆ C := hLC.trans interior_subset
  have hinj : InjOn F C := by
    intro x hx y hy hxy
    have hxy' : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hxy')
  have hFC : F '' C = K.space := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [← hHF ⟨x, hx⟩]
      exact (H ⟨x, hx⟩).property
    · intro z hz
      refine ⟨H.symm ⟨z, hz⟩, (H.symm ⟨z, hz⟩).property, ?_⟩
      exact (hHF (H.symm ⟨z, hz⟩)).symm.trans
        (congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩))
  have hdiff : F '' (C \ L) = K.space \ P.space := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨hFC.subset ⟨x, hx.1, rfl⟩, ?_⟩
      intro hxP
      obtain ⟨y, hy, hyx⟩ := hP.subset hxP
      exact hx.2 ((hinj (dhf hy) hx.1 hyx) ▸ hy)
    · rintro z ⟨hzK, hzP⟩
      obtain ⟨x, hx, rfl⟩ := hFC.symm.subset hzK
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      intro hxL
      exact hzP (hP.symm.subset ⟨x, hxL, rfl⟩)
  have hclosed : IsClosed (F '' (C \ interior L)) :=
    ((hC.diff isOpen_interior).image hF).isClosed
  have hclosure : closure (K.space \ P.space) = F '' (C \ interior L) := by
    rw [← hdiff]
    apply Subset.antisymm
    · apply closure_minimal _ hclosed
      exact image_mono (fun _ hx => ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩)
    · rw [← abus hC.isClosed hLC]
      exact image_closure_subset_closure_image hF
  obtain ⟨N, hNK, hN, hNs, hmarks⟩ := K.mXG P hK hPK
  have fko : N.space = F '' (C \ interior L) := hNs.trans hclosure
  let : CompactSpace (C \ interior L : Set X) :=
    isCompact_iff_compactSpace.mp (hC.diff isOpen_interior)
  let J0 : (C \ interior L : Set X) ≃ₜ F '' (C \ interior L) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn F (C \ interior L) (hinj.mono sdiff_subset))
      ((hF.comp continuous_subtype_val).subtype_mk _)
  let J := J0.trans (Homeomorph.setCongr fko.symm)
  refine ⟨N, J, hNK, hN, fko, fun _ => rfl, ?_⟩
  intro A hAK hA
  apply hmarks A hAK
  exact hA.trans hclosure.symm.subset
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem abBD
    {E V X κ : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qb ℝ V]
    [Qe X]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (apm : Module.finrank ℝ E = 2) (hconvex : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty)
    (C : κ → SimplicialComplex ℝ E) (q7 : K.faces = ⋃ i, (C i).faces)
    (f : E → X) (B : κ → Qc X V) (N F : Set X)
    (hsource : ∀ i, MapsTo f (C i).space (B i).source)
    (aae : ∀ i, (C i).n9 (B i ∘ f))
    (ayi : ∀ i, Disjoint (B i).source F ∨ ∃ ell : V →ᵃ[ℝ] ℝ,
      (∀ y ∈ (B i).source, y ∈ N ↔ 0 ≤ ell (B i y)) ∧
      ∀ y ∈ (B i).source, y ∈ F ↔ ell (B i y) = 0) :
    ∃ (ell : κ → V →ᵃ[ℝ] ℝ) (owner : K.faces → κ) (A : Finset E → E →ᵃ[ℝ] ℝ),
      (∀ i y, y ∈ (B i).source → (y ∈ F ↔ ell i (B i y) = 0)) ∧
      (∀ i, ¬ Disjoint (B i).source F →
        ∀ y ∈ (B i).source, y ∈ N ↔ 0 ≤ ell i (B i y)) ∧
      (∀ t : K.faces, t.val ∈ (C (owner t)).faces) ∧
      (∀ t : K.faces, ∀ x ∈ convexHull ℝ (t.val : Set E),
        A t.val x = ell (owner t) (B (owner t) (f x))) ∧
      (∀ t ∈ K.faces, ∀ x ∈ convexHull ℝ (t : Set E), A t x = 0 ↔ f x ∈ F) ∧
      K.cjk A ∧ K.c5M A = K.space ∩ f ⁻¹' F := by
  classical
  have hell (i : κ) : ∃ ell : V →ᵃ[ℝ] ℝ,
      (∀ y ∈ (B i).source, y ∈ F ↔ ell (B i y) = 0) ∧
      (¬ Disjoint (B i).source F → ∀ y ∈ (B i).source, y ∈ N ↔ 0 ≤ ell (B i y)) := by
    rcases ayi i with hd | ⟨ell, hN, hF⟩
    · refine ⟨AffineMap.const ℝ V 1, ?_, fun h => (h hd).elim⟩
      intro y hy
      have hyF : y ∉ F := fun h => disjoint_left.mp hd hy h
      simp [hyF]
    · exact ⟨ell, hF, fun _ => hN⟩
  choose ell hell kH using hell
  have ayR (t : K.faces) : ∃ i, t.val ∈ (C i).faces := by
    apply mem_iUnion.mp
    rw [← q7]
    exact t.property
  choose owner ayR using ayR
  choose D hD using fun t : K.faces => aae (owner t) t.val (ayR t)
  let A : Finset E → E →ᵃ[ℝ] ℝ := fun t =>
    if ht : t ∈ K.faces then (ell (owner ⟨t, ht⟩)).comp (D ⟨t, ht⟩).toAffineMap
      else AffineMap.const ℝ E 1
  have oA (t : K.faces) (x : E) (hx : x ∈ convexHull ℝ (t.val : Set E)) :
      A t.val x = ell (owner t) (B (owner t) (f x)) := by
    simp only [A, dif_pos t.property, AffineMap.comp_apply]
    exact congrArg (ell (owner t)) (hD t hx).symm
  have hzero (t : Finset E) (ht : t ∈ K.faces) (x : E)
      (hx : x ∈ convexHull ℝ (t : Set E)) : A t x = 0 ↔ f x ∈ F := by
    rw [oA ⟨t, ht⟩ x hx]
    exact (hell _ _ (hsource _ (convexHull_subset_space (ayR ⟨t, ht⟩) hx))).symm
  have hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t := by
    intro s hs
    obtain ⟨t, ht, hst, htc⟩ := K.fxg hK hconvex hne hs
    exact ⟨t, ht, by omega, hst⟩
  exact ⟨ell, owner, A, hell, kH, ayR, oA, hzero,
    K.abBE A f F (fun t ht _ => hzero t ht),
    K.abBF A f F hpure (fun t ht _ => hzero t ht)⟩
theorem abBG
    {E V X : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    [Qa V] [Qb ℝ V] [Qe X]
    (K T : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    (C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (hCS : ∀ s, (C s).space ⊆ convexHull ℝ (s.val.val : Set E))
    (f : E → X) (B : {s : K.faces // s.val.card = 3} → Qc X V)
    (ell : {s : K.faces // s.val.card = 3} → V →ᵃ[ℝ] ℝ)
    (owner : T.faces → {s : K.faces // s.val.card = 3})
    (A : Finset E → E →ᵃ[ℝ] ℝ)
    (ayR : ∀ t : T.faces, t.val ∈ (C (owner t)).faces)
    (oA : ∀ t : T.faces, ∀ x ∈ convexHull ℝ (t.val : Set E),
      A t.val x = ell (owner t) (B (owner t) (f x)))
    {s : {s : K.faces // s.val.card = 3}} {t : Finset E}
    (ht : t ∈ T.faces) (htC : t ∈ (C s).faces) (htcard : t.card = 3) :
    ∀ x ∈ convexHull ℝ (t : Set E), A t x = ell s (B s (f x)) := by
  have bO9 : owner ⟨t, ht⟩ = s :=
    K.rgJ hdim C hCS (ayR ⟨t, ht⟩) htC htcard
  intro x hx
  simpa only [bO9] using oA ⟨t, ht⟩ x hx
end Geometry.SimplicialComplex
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem abBf
    {E X V : Type*} [Qa E] [Qb ℝ E]
    [Qe X] [Qa V] [Qb ℝ V]
    (B : Qc X V) (g : E → X) (a b : E) {F : Set X}
    (hsource : ∀ r : I, g (AffineMap.lineMap a b (r : ℝ)) ∈ B.source)
    (w8 : ∀ r : I, B (g (AffineMap.lineMap a b (r : ℝ))) =
      AffineMap.lineMap (B (g a)) (B (g b)) (r : ℝ))
    (ha : g a ∉ F) (hb : g b ∉ F)
    (ayi : Disjoint B.source F ∨ ∃ ell : V →ᴬ[ℝ] ℝ,
      ∀ y ∈ B.source, y ∈ F ↔ ell (B y) = 0) :
    segment ℝ a b ∩ g ⁻¹' F = ∅ ∨ ∃ r : I,
      0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧
      segment ℝ a b ∩ g ⁻¹' F = {AffineMap.lineMap a b (r : ℝ)} ∧
      AffineMap.lineMap a b (r : ℝ) ∈ openSegment ℝ a b := by
  let f : I → X := fun r => g (AffineMap.lineMap a b (r : ℝ))
  have aHl : segment ℝ a b ∩ g ⁻¹' F =
      (fun r : I => AffineMap.lineMap a b (r : ℝ)) '' (f ⁻¹' F) := by
    ext x
    constructor
    · rintro ⟨hx, hf⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨⟨r, hr⟩, hf, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨lineMap_mem_segment ℝ a b r.property, hr⟩
  have hfl (r : I) : B (f r) = AffineMap.lineMap (B (f 0)) (B (f 1)) (r : ℝ) := by
    simpa [f] using w8 r
  rcases B.abBe f hsource hfl
      (by simpa [f] using ha) (by simpa [f] using hb) ayi with hnone |
      ⟨r, _, hr0, hr1, af9, _⟩
  · exact Or.inl (by rw [aHl, hnone, image_empty])
  · refine Or.inr ⟨r, hr0, hr1, ?_, lineMap_mem_openSegment ℝ a b ⟨hr0, hr1⟩⟩
    rw [aHl, af9, image_singleton]
end OpenPartialHomeomorph
namespace Geometry.SimplicialComplex
theorem abBg
    {E X V : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    [Qe X] [Qa V] [Qb ℝ V]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hdim : Module.finrank ℝ E = 2)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (a b : {s : K.faces // s.val.card = 2} → K.vertices)
    (hpair : ∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val)
    (T : SimplicialComplex ℝ E)
    (hTS : T.space = ⋃ k, segment ℝ (a k : E) (b k : E))
    (G : C(I × T.space, X)) (g : E → X) (p : K.vertices → C(I, X))
    {F : Set X} (c5L : ∀ v, p v 1 ∉ F)
    (hG1 : ∀ x : T.space, G (1, x) = g x)
    (j6 : ∀ k (t : I) (ha : (a k : E) ∈ T.space) (hb : (b k : E) ∈ T.space),
      G (t, ⟨a k, ha⟩) = p (a k) t ∧ G (t, ⟨b k, hb⟩) = p (b k) t)
    (B : K.vertices → Qc X V)
    (oA : ∀ k (t r : I)
      (hx : AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈ T.space),
      G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩) ∈ (B (a k)).source ∧
      B (a k) (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (r : ℝ), hx⟩)) =
        AffineMap.lineMap (B (a k) (p (a k) t)) (B (a k) (p (b k) t)) (r : ℝ))
    (ayi : ∀ v, Disjoint (B v).source F ∨ ∃ ell : V →ᴬ[ℝ] ℝ,
      ∀ y ∈ (B v).source, y ∈ F ↔ ell (B v y) = 0) :
    (∀ v : K.vertices, g v ∉ F) ∧
      (∀ k, (segment ℝ (a k : E) (b k : E) ∩ g ⁻¹' F).Subsingleton) ∧
      ∀ k, segment ℝ (a k : E) (b k : E) ∩ g ⁻¹' F = ∅ ∨ ∃ r : I,
        0 < (r : ℝ) ∧ (r : ℝ) < 1 ∧
        segment ℝ (a k : E) (b k : E) ∩ g ⁻¹' F =
          {AffineMap.lineMap (a k : E) (b k : E) (r : ℝ)} ∧
        AffineMap.lineMap (a k : E) (b k : E) (r : ℝ) ∈
          openSegment ℝ (a k : E) (b k : E) := by
  classical
  have cLR (k : {s : K.faces // s.val.card = 2}) :
      segment ℝ (a k : E) (b k : E) ⊆ T.space :=
    fun _ hx => hTS.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)
  have bvD (k : {s : K.faces // s.val.card = 2}) :
      g (a k) = p (a k) 1 ∧ g (b k) = p (b k) 1 := by
    have ha := cLR k (left_mem_segment ℝ (a k : E) (b k : E))
    have hb := cLR k (right_mem_segment ℝ (a k : E) (b k : E))
    exact ⟨(hG1 ⟨a k, ha⟩).symm.trans (j6 k 1 ha hb).1,
      (hG1 ⟨b k, hb⟩).symm.trans (j6 k 1 ha hb).2⟩
  have agu (v : K.vertices) : g v ∉ F := by
    obtain ⟨s, hs, hvs, hc⟩ := K.fxg hK hcv hne v.property
    have hv : (v : E) ∈ s := hvs (Finset.mem_singleton_self _)
    have hc3 : s.card = 3 := by omega
    have bM5 : (s.erase (v : E)).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hv, hc3]
      decide
    obtain ⟨w, hw⟩ := bM5
    have he : {(v : E), w} ∈ K.faces := K.down_closed hs
      (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro hv (Finset.mem_erase.mp hw).2) (by simp)
    let k : {s : K.faces // s.val.card = 2} :=
      ⟨⟨{(v : E), w}, he⟩, Finset.card_pair (Finset.mem_erase.mp hw).1.symm⟩
    have iXY : (v : E) = a k ∨ (v : E) = b k := by
      have hm : (v : E) ∈ ({(a k : E), (b k : E)} : Finset E) :=
        (hpair k).symm ▸ (show (v : E) ∈ k.val.val from Finset.mem_insert_self _ _)
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    rcases iXY with iXY | iXY
    · rw [iXY, (bvD k).1]
      exact c5L (a k)
    · rw [iXY, (bvD k).2]
      exact c5L (b k)
  have halt (k : {s : K.faces // s.val.card = 2}) :=
    (B (a k)).abBf g (a k : E) (b k : E)
      (fun r => by
        have h := (oA k 1 r (cLR k (lineMap_mem_segment ℝ _ _ r.property))).1
        rw [hG1] at h
        exact h)
      (fun r => by
        have h := (oA k 1 r (cLR k (lineMap_mem_segment ℝ _ _ r.property))).2
        rw [hG1] at h
        simpa only [← (bvD k).1, ← (bvD k).2] using h)
      (agu (a k)) (agu (b k)) (ayi (a k))
  refine ⟨agu, ?_, halt⟩
  intro k
  rcases halt k with he | ⟨r, _, _, he, _⟩
  · rw [he]
    exact subsingleton_empty
  · rw [he]
    exact subsingleton_singleton
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem n9.abvC
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {c : E → F} (hc : K.n9 c) (hinj : InjOn c K.space)
    {f : E → ℝ} (hf : K.n9 f) {x : E} (hxK : x ∈ K.space)
    (hx : c x ∈ interior (c '' K.space))
    (hreg : ∀ v ∈ K.vertices, f v ≠ f x)
    (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hxB : x ∈ B.space)
    (psi : F →ᴬ[ℝ] ℝ) (aad : ∀ y ∈ B.space, psi (c y) = psi (c x)) :
    ∃ (ell : F →ᴬ[ℝ] ℝ) (w : F) (H : Qc F F),
      ell.contLinear w = 1 ∧ psi.contLinear w = 0 ∧
      c x ∈ H.source ∧ H (c x) = c x ∧
      H.source ⊆ interior (c '' K.space) ∧
      H.target ⊆ interior (c '' K.space) ∧
      H ∈ jz F ∧
      (∀ y ∈ K.space, c y ∈ H.source → ell (H (c y)) = f y) ∧
      (∀ y, psi (H y) = psi y) ∧ ∀ y, psi (H.symm y) = psi y := by
  classical
  let u := Function.invFunOn c K.space
  have hleft : LeftInvOn u c K.space := hinj.leftInvOn_invFunOn
  let J := hc.afc hinj
  have hJ : J.faces.Finite := hc.apx hinj hK
  have hfJ : J.n9 (f ∘ u) :=
    hc.fuV hf hinj hleft
  have hxJ : c x ∈ interior J.space := by
    simpa only [J, hc.akX hinj] using hx
  have iVp : ∀ v ∈ J.vertices, (f ∘ u) v ≠ (f ∘ u) (c x) := by
    intro v hv
    rw [hc.aTS hinj] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    change f (u (c z)) ≠ f (u (c x))
    rw [hleft (K.vertices_subset_space hz), hleft hxK]
    exact hreg z hz
  have hcB : B.n9 c := fun s hs => hc s (hBK hs)
  have gbl : InjOn c B.space := hinj.mono (zV hBK)
  let D := hcB.afc gbl
  have hDJ : D ≤ J := by
    intro s hs
    change s ∈ (hcB.afc gbl).faces at hs
    change s ∈ (hc.afc hinj).faces
    rw [hcB.aq0 gbl] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [hc.aq0 hinj]
    exact ⟨t, hBK ht, rfl⟩
  have hxD : c x ∈ D.space := by
    rw [hcB.akX gbl]
    exact mem_image_of_mem c hxB
  have jsf : ∀ y ∈ D.space, psi y = psi (c x) := by
    intro y hy
    rw [hcB.akX gbl] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact aad z hz
  obtain ⟨ell, w, H, cVn, cpe, hxH, hHx, hHs, hHt, apQ,
    ju, iWm, aNc⟩ := J.iOP
      hJ hfJ hxJ iVp D hDJ hxD psi jsf
  refine ⟨ell, w, H, cVn, cpe, hxH, hHx, ?_, ?_, apQ, ?_, iWm, aNc⟩
  · simpa only [J, hc.akX hinj] using hHs
  · simpa only [J, hc.akX hinj] using hHt
  · intro y hy hyH
    have h := ju (c y) hyH
    change ell (H (c y)) = f (u (c y)) at h
    rw [hleft hy] at h
    exact h
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
abbrev b3E (K : SimplicialComplex ℝ E) (U : Set E) :=
  {t : Finset E // t ∈ K.faces ∧ t.card = Module.finrank ℝ E + 1 ∧
    (convexHull ℝ (t : Set E) ∩ U).Nonempty}
def kmy (K : SimplicialComplex ℝ E) (U : Set E) :
    SimpleGraph (K.b3E U) where
  Adj t u := t ≠ u ∧ ∃ s ∈ K.faces, s.card = Module.finrank ℝ E ∧
    s ⊆ t.val ∧ s ⊆ u.val ∧ (convexHull ℝ (s : Set E) ∩ U).Nonempty
  symm := ⟨by
    rintro t u ⟨hne, s, hs, hc, hst, hsu, nZ⟩
    exact ⟨Ne.symm hne, s, hs, hc, hsu, hst, nZ⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
variable [FiniteDimensional ℝ E]
private theorem abx6
    {K : SimplicialComplex ℝ E} {U : Set E} (hU : IsOpen U)
    (t : K.b3E U) {ι : Type*} [Finite ι]
    (A : ι → Qo ℝ E) (hA : ∀ i, A i ≠ ⊤) :
    ((U \ ⋃ i, (A i : Set E)) ∩ convexHull ℝ (t.val : Set E)).Nonempty := by
  obtain ⟨x, hx, hxU⟩ :=
    (convex_convexHull ℝ (t.val : Set E)).cwx
      hU t.property.2.2
  let b := (K.indep t.property.1).bY5 t.property.2.1
  have aga : x ∈ interior (convexHull ℝ (t.val : Set E)) := by
    have h : x ∈ interior (convexHull ℝ (range b)) :=
      b.eBW (by simpa [b] using hx)
    simpa [b] using h
  obtain ⟨y, hy, hyA⟩ := (AffineSubspace.eg1 A hA).inter_open_nonempty
    (U ∩ interior (convexHull ℝ (t.val : Set E))) (hU.inter isOpen_interior)
    ⟨x, hxU, aga⟩
  exact ⟨y, ⟨hy.1, hyA⟩, interior_subset hy.2⟩
theorem abx7 (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) {U : Set E} (hU : IsOpen U) (hcv : Convex ℝ U)
    (hne : U.Nonempty) (hUK : U ⊆ K.space) : (K.kmy U).Connected := by
  classical
  have hF : {t : Finset E | t ∈ K.faces ∧ t.card = Module.finrank ℝ E + 1 ∧
      (convexHull ℝ (t : Set E) ∩ U).Nonempty}.Finite :=
    hK.subset (fun _ ht => ht.1)
  let : Finite (K.b3E U) := hF.to_subtype
  let S : Set (Finset E) := {s | s ∈ K.faces ∧ s.card < Module.finrank ℝ E}
  have hS : S.Finite := hK.subset (fun _ hs => hs.1)
  let : Finite S := hS.to_subtype
  let A : S → Qo ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have hA : ∀ s, Module.finrank ℝ (A s).direction + 1 < Module.finrank ℝ E := by
    intro s
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces s.property.1)
    change Module.finrank ℝ (affineSpan ℝ (s.val : Set E)).direction + 1 < _
    rw [K.bzb s.property.1
      (show s.val.card = (s.val.card - 1) + 1 by omega)]
    have hlt := s.property.2
    omega
  have kZ : ∀ s, A s ≠ ⊤ := by
    intro s he
    have hd := hA s
    rw [he, AffineSubspace.direction_top, finrank_top] at hd
    omega
  let W := U \ ⋃ s, (A s : Set E)
  have hconn : IsConnected W :=
    (AffineSubspace.gRD A hA hU hcv hne).isConnected
  have nZ (t : K.b3E U) :
      (W ∩ convexHull ℝ (t.val : Set E)).Nonempty :=
    abx6 hU t A kZ
  have eLy : U ⊆ interior K.space := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hU.mem_nhds hx) hUK)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, ht, htc, hxt⟩ := K.dZM hK (eLy hx)
  let : Nonempty (K.b3E U) := ⟨⟨t, ht, htc, x, hxt, hx⟩⟩
  refine ⟨?_⟩
  intro q r
  let G := K.kmy U
  by_contra hnot
  let R : Set (K.b3E U) := {t | G.Reachable q t}
  let P : Set E := ⋃ t ∈ R, convexHull ℝ (t.val : Set E)
  let Q : Set E := ⋃ t ∈ Rᶜ, convexHull ℝ (t.val : Set E)
  have hP : IsClosed P :=
    ((Set.toFinite R).isCompact_biUnion
      (fun t _ => t.val.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hQ : IsClosed Q :=
    ((Set.toFinite Rᶜ).isCompact_biUnion
      (fun t _ => t.val.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hcover : W ⊆ P ∪ Q := by
    intro y hy
    obtain ⟨u, hu, huc, hyu⟩ := K.dZM hK (eLy hy.1)
    let v : K.b3E U := ⟨u, hu, huc, y, hyu, hy.1⟩
    by_cases hv : G.Reachable q v
    · exact Or.inl (mem_iUnion₂.mpr ⟨v, hv, hyu⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨v, hv, hyu⟩)
  have hWP : (W ∩ P).Nonempty := by
    obtain ⟨y, hyW, hyq⟩ := nZ q
    exact ⟨y, hyW, mem_iUnion₂.mpr ⟨q, SimpleGraph.Reachable.refl q, hyq⟩⟩
  have hWQ : (W ∩ Q).Nonempty := by
    obtain ⟨y, hyW, hyr⟩ := nZ r
    exact ⟨y, hyW, mem_iUnion₂.mpr ⟨r, hnot, hyr⟩⟩
  obtain ⟨y, hyW, hyP, hyQ⟩ :=
    isPreconnected_closed_iff.mp hconn.isPreconnected P Q hP hQ hcover hWP hWQ
  obtain ⟨t, htR, hyt⟩ := mem_iUnion₂.mp hyP
  obtain ⟨u, huR, hyu⟩ := mem_iUnion₂.mp hyQ
  have htu : t ≠ u := fun he => huR (he ▸ htR)
  let s := t.val ∩ u.val
  have hys : y ∈ convexHull ℝ (s : Set E) := by
    simpa only [s, Finset.coe_inter] using
      K.inter_subset_convexHull t.property.1 u.property.1 ⟨hyt, hyu⟩
  have hsne : s.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hys
  have hst : s ⊆ t.val := Finset.inter_subset_left
  have hsu : s ⊆ u.val := Finset.inter_subset_right
  have hs : s ∈ K.faces := K.down_closed t.property.1 hst hsne
  have hsc : s.card ≤ Module.finrank ℝ E := by
    have hle := Finset.card_le_card hst
    have htcard := t.property.2.1
    have hucard := u.property.2.1
    by_contra hn
    have he : s = t.val := Finset.eq_of_subset_of_card_le hst (by omega)
    have cL4 : t.val ⊆ u.val := he ▸ hsu
    exact htu (Subtype.ext (Finset.eq_of_subset_of_card_le cL4 (by omega)))
  have iEW : s.card = Module.finrank ℝ E := by
    by_contra hn
    have hsS : s ∈ S := ⟨hs, by omega⟩
    exact hyW.2 (mem_iUnion.mpr
      ⟨⟨s, hsS⟩, convexHull_subset_affineSpan _ hys⟩)
  have hadj : G.Adj t u := ⟨htu, s, hs, iEW, hst, hsu, y, hys, hyW.1⟩
  exact huR (htR.trans hadj.reachable)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abx8
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qg E]
    (K A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 2) → E) (hinj : Function.Injective p)
    (am4 : ∀ i, p i ∈ A.vertices)
    (u6 : ∀ i : Fin (n + 1), {p i.castSucc, p i.succ} ∈ A.faces)
    (hcover : A.space = ⋃ i : Fin (n + 1), segment ℝ (p i.castSucc) (p i.succ))
    {i j : Fin (n + 2)} (hne : i ≠ j) :
    {p i, p j} ∈ K.faces ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  constructor
  · intro hs
    have hsA : {p i, p j} ∈ A.faces := kL _ hs (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact am4 i
      · rcases Finset.mem_singleton.mp hx with rfl
        exact am4 j)
    obtain ⟨_, k, hsub⟩ := (A.klj p u6 hcover _).mp hsA
    have hi : i = k.castSucc ∨ i = k.succ := by
      have h := hsub (Finset.mem_insert_self (p i) {p j})
      simpa only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] using h
    have hj : j = k.castSucc ∨ j = k.succ := by
      have h := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self (p j)))
      simpa only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] using h
    rcases hi with rfl | rfl
    · rcases hj with rfl | rfl
      · exact False.elim (hne rfl)
      · exact Or.inl rfl
    · rcases hj with rfl | rfl
      · exact Or.inr rfl
      · exact False.elim (hne rfl)
  · rintro (hij | hji)
    · let k : Fin (n + 1) := ⟨i.val, by have hj := j.isLt; omega⟩
      have hi : k.castSucc = i := Fin.ext rfl
      have hj : k.succ = j := Fin.ext hij
      simpa only [hi, hj] using hAK (u6 k)
    · let k : Fin (n + 1) := ⟨j.val, by have hi := i.isLt; omega⟩
      have hj : k.castSucc = j := Fin.ext rfl
      have hi : k.succ = i := Fin.ext hji
      simpa only [hi, hj, Finset.pair_comm (p j) (p i)] using hAK (u6 k)
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
theorem fF.f7O
    {E F : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F]
    {f : E → F} {K : SimplicialComplex ℝ E}
    (hf : fF f K.space) (hK : K.faces.Finite)
    {n : ℕ} (hbound : ∀ a ∈ K.faces, a.card ≤ n)
    (L : SimplicialComplex ℝ F) (himage : L.space ⊆ f '' K.space) :
    ∀ b ∈ L.faces, b.card ≤ n := by
  obtain ⟨J, hJ, hJs, hfJ⟩ := hf
  have c7I : ∀ a ∈ J.faces, a.card ≤ n := by
    intro a ha
    exact J.dta K hK ha
      ((J.convexHull_subset_space ha).trans hJs.subset) hbound
  obtain ⟨I, hI, hIs, q7⟩ := hfJ.a9z hJ
  have jo3 : ∀ a ∈ I.faces, a.card ≤ n := by
    intro a ha
    obtain ⟨b, hb, _, hab⟩ := q7 a ha
    exact hab.trans (c7I b hb)
  intro a ha
  apply L.dta I hI ha _ jo3
  rw [hIs, hJs]
  exact (L.convexHull_subset_space ha).trans himage
end Geometry
end
section
open Set Metric
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem abx5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x : K.space) {N : Set K.space} (hN : N ∈ 𝓝 x) :
    ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ V ⊆ N := by
  obtain ⟨O, hO, xQ, q7⟩ := K.kdx hK x
  obtain ⟨W, hW, hWN⟩ := (mem_nhds_subtype K.space x N).mp hN
  obtain ⟨U, hUW, hU, hxU⟩ := _root_.mem_nhds_iff.mp hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.inter hU) x ⟨xQ, hxU⟩
  let T : Set E := K.space ∩ ball (x : E) r
  have mEN : StarConvex ℝ (x : E) T := by
    apply starConvex_iff_segment_subset.mpr
    intro y hy z hz
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy.1
    have hxs := q7 s hs ⟨y, hys, (hball hy.2).1⟩
    exact ⟨K.convexHull_subset_space hs
      ((convex_convexHull ℝ _).segment_subset hxs hys hz),
      (convex_ball (x : E) r).segment_subset (mem_ball_self hr) hy.2 hz⟩
  have hT : IsPathConnected T := mEN.isPathConnected ⟨x.property, mem_ball_self hr⟩
  let V : Set K.space := (Subtype.val : K.space → E) ⁻¹' ball (x : E) r
  have hV : IsOpen V := isOpen_ball.preimage continuous_subtype_val
  have himage : (Subtype.val : K.space → E) '' V = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.property, hz⟩
    · intro hy
      exact ⟨⟨y, hy.1⟩, hy.2, rfl⟩
  have aNL : IsPathConnected V := by
    apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
    rw [himage]
    exact hT
  refine ⟨V, hV, mem_ball_self hr, aNL, ?_⟩
  intro y hy
  exact hWN (hUW (hball hy).2)
theorem locallyPathConnectedSpace_of_finite
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    LocallyPathConnectedSpace K.space := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro N hN
  obtain ⟨V, hV, hxV, hconn, hVN⟩ :=
    K.abx5 hK x hN
  exact ⟨V, hV.mem_nhds hxV, hconn, hVN⟩
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem abhE
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space)
    (A : Qo ℝ E)
    (l : List E) (hl : l.Nodup)
    (aeu : ∀ v ∈ l, v ∈ J.vertices)
    (kks : ∀ v ∈ l, v ∈ A)
    (hfree : ∀ v ∈ l, v ∉ Q.vertices)
    (T : Set E) (hT : T.Finite) (hTA : T ⊆ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : aCl J.space Q.space ε,
      J.n9 (H.map 1) ∧
      (∀ t w, w ∈ J.vertices → w ∉ l → H.map t w = w) ∧
      (∀ t x, H.map t x - x ∈ A.direction) ∧
      ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
        ∀ S : Finset E,
          (S : Set E) ⊆ T ∪ H.map 1 '' {w | w ∈ p} →
          ¬A ≤ affineSpan ℝ (S : Set E) →
          H.map 1 v ∉ affineSpan ℝ (S : Set E) := by
  classical
  induction l generalizing J T ε with
  | nil =>
    refine ⟨aCl.refl J hJ Q.space hε, ?_, ?_, ?_, ?_⟩
    · exact J.wY (ContinuousAffineMap.id ℝ E)
    · intro t w _ _
      rfl
    · intro t x
      change x - x ∈ A.direction
      rw [sub_self]
      exact A.direction.zero_mem
    · intro p v q hp
      have hn := congrArg List.length hp
      simp only [List.length_nil, List.length_append, List.length_cons] at hn
      omega
  | cons v l ih =>
    have hnodup := List.nodup_cons.mp hl
    have hv : v ∈ J.vertices := aeu v (List.mem_cons_self ..)
    have hvA : v ∈ A := kks v (List.mem_cons_self ..)
    have hvQ : v ∉ Q.vertices := hfree v (List.mem_cons_self ..)
    have kF : 0 < ε / 2 := half_pos hε
    let B : Finset (Finset E) := hT.toFinset.powerset.filter
      (fun S => ¬A ≤ affineSpan ℝ (S : Set E))
    let Af : B → Qo ℝ E :=
      fun S => affineSpan ℝ (S.val : Set E)
    have hAf : ∀ i, ¬A ≤ Af i := fun i =>
      (Finset.mem_filter.mp i.property).2
    obtain ⟨F, bzN, auc, avB, ayo, hFQ, dJt,
      hFC, fhE, q8M, mXe, cWi⟩ :=
      abhF J Q hJ hcv hQJ cW hv hvQ A hvA Af hAf kF
    have mXf (S : Finset E) (hST : (S : Set E) ⊆ T)
        (kZ : ¬A ≤ affineSpan ℝ (S : Set E)) :
        F 1 v ∉ affineSpan ℝ (S : Set E) := by
      have hSB : S ∈ B := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, kZ⟩
        intro x hx
        exact hT.mem_toFinset.mpr (hST hx)
      exact mXe ⟨S, hSB⟩
    have fwa (t : I) (w : E) (hw : w ∈ l) : F t w = w := by
      apply dJt t w (aeu w (List.mem_cons_of_mem _ hw))
      intro he
      exact hnodup.1 (he ▸ hw)
    have abhG (t : I) (x : E) (hx : x ∈ A) : F t x ∈ A := by
      have hd := q8M t x
      have hm := A.vadd_mem_of_mem_direction hd hx
      simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using hm
    have hinj : InjOn (F 1) J.space := (F 1).injective.injOn
    let J' := (cWi 1).afc hinj
    have hJ' : J'.faces.Finite := (cWi 1).apx hinj hJ
    have oD : J'.space = J.space :=
      ((cWi 1).akX hinj).trans (hFC 1).1
    have mXg : Q ≤ J' :=
      (cWi 1).f96 hinj hQJ (hFQ 1)
    have fEu : Convex ℝ J'.space := oD.symm ▸ hcv
    have arA : frontier J'.space ⊆ Q.space := oD.symm ▸ cW
    have iUC (w : E) (hw : w ∈ l) : w ∈ J'.vertices := by
      rw [(cWi 1).aTS hinj]
      exact ⟨w, aeu w (List.mem_cons_of_mem _ hw), fwa 1 w hw⟩
    have abhH (w : E) (hw : w ∈ l) : w ∈ A :=
      kks w (List.mem_cons_of_mem _ hw)
    have aGM (w : E) (hw : w ∈ l) : w ∉ Q.vertices :=
      hfree w (List.mem_cons_of_mem _ hw)
    have hTA' : insert (F 1 v) T ⊆ A := by
      intro x hx
      rcases hx with rfl | hx
      · exact abhG 1 v hvA
      · exact hTA hx
    obtain ⟨G, in2, eff, abhJ, mXh⟩ := ih J' hJ' fEu mXg arA
      hnodup.2 iUC abhH aGM (insert (F 1 v) T) (hT.insert _)
        hTA' kF
    have mXi : F 1 v ∈ J'.vertices := by
      rw [(cWi 1).aTS hinj]
      exact mem_image_of_mem _ hv
    have mXj : F 1 v ∉ l := by
      intro hm
      have he : v = F 1 v := (F 1).injective (fwa 1 (F 1 v) hm).symm
      exact hnodup.1 (he.symm ▸ hm)
    have hhead : G.map 1 (F 1 v) = F 1 v :=
      eff 1 (F 1 v) mXi mXj
    let F₀ : aCl J.space Q.space (ε / 2) :=
      { map := F
        continuous_map := bzN
        continuous_symm := auc
        zero := avB
        outside := ayo
        a4Q := hFQ
        carrier := fun t => (hFC t).1
        bno := fun t => (hFC t).2
        small := fhE }
    let G₀ : aCl J.space Q.space (ε / 2) :=
      { map := G.map
        continuous_map := G.continuous_map
        continuous_symm := G.continuous_symm
        zero := G.zero
        outside := by simpa only [oD] using G.outside
        a4Q := G.a4Q
        carrier := by simpa only [oD] using G.carrier
        bno := by
          rw [← oD]
          exact G.bno
        small := G.small }
    rw [show ε = ε / 2 + ε / 2 by ring]
    refine ⟨F₀.trans G₀, ?_, ?_, ?_, ?_⟩
    · exact (cWi 1).q8C hinj in2
    · intro t w hw hwl
      have hwv : w ≠ v := by
        intro he
        exact hwl (List.mem_cons.mpr (Or.inl he))
      have mXk : w ∉ l := fun hm => hwl (List.mem_cons_of_mem _ hm)
      have hw' : w ∈ J'.vertices := by
        rw [(cWi 1).aTS hinj]
        exact ⟨w, hw, dJt 1 w hw hwv⟩
      change G.map t (F t w) = w
      rw [dJt t w hw hwv, eff t w hw' mXk]
    · intro t x
      have hfx := q8M t x
      have hgx := abhJ t (F t x)
      change G.map t (F t x) - x ∈ A.direction
      rw [show G.map t (F t x) - x =
        (G.map t (F t x) - F t x) + (F t x - x) by abel]
      exact A.direction.add_mem hgx hfx
    · intro p x q he S hS kZ
      change (S : Set E) ⊆ T ∪ (G.map 1 ∘ F 1) '' {w | w ∈ p} at hS
      change G.map 1 (F 1 x) ∉ affineSpan ℝ (S : Set E)
      cases p with
      | nil =>
        have hx : v = x := (List.cons.inj he).1
        have hST : (S : Set E) ⊆ T := by
          simpa only [List.not_mem_nil, ofPred_false, image_empty, union_empty] using hS
        rw [← hx, hhead]
        exact mXf S hST kZ
      | cons u p =>
        have he' : v = u ∧ l = p ++ x :: q := List.cons.inj he
        obtain ⟨rfl, f97⟩ := he'
        have hp (w : E) (hw : w ∈ p) : w ∈ l := by
          rw [f97]
          exact List.mem_append_left _ hw
        have hx : x ∈ l := by simp [f97]
        have hST : (S : Set E) ⊆ insert (F 1 v) T ∪ G.map 1 '' {w | w ∈ p} := by
          intro y hy
          rcases hS hy with hy | ⟨w, hw, hwy⟩
          · exact Or.inl (Or.inr hy)
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact Or.inl (Or.inl (hwy.symm.trans hhead))
            · exact Or.inr ⟨w, hw,
                (congrArg (G.map 1) (fwa 1 w (hp w hw))).symm.trans hwy⟩
        have hres := mXh p x q f97 S hST kZ
        change G.map 1 (F 1 x) ∉ affineSpan ℝ (S : Set E)
        rw [fwa 1 x hx]
        exact hres
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qs ι)
open Classical in
theorem q65 (B : Edge A → Prop) (e : Edge A) :
    dus A B (Pi.single e 1) = if B e then 1 else 0 := by
  rw [mVL, Finset.sum_pi_single']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
open Classical in
theorem abdX
    (B : Edge A → Prop)
    (hdegree : ∀ v : ι, (Finset.univ.filter (fun e : Edge A ↦ B e ∧ v ∈ e.val)).card = 0 ∨
      (Finset.univ.filter (fun e : Edge A ↦ B e ∧ v ∈ e.val)).card = 2) :
    (apR A).dualMap (dus A B) = 0 := by
  classical
  apply LinearMap.ext
  intro f
  change dus A B (apR A f) = 0
  rw [mVL]
  simp only [e2o]
  calc
    (∑ e ∈ Finset.univ.filter B, ∑ v ∈ e.val, f v) =
        ∑ e : Edge A, ∑ v : ι, if B e ∧ v ∈ e.val then f v else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : B e
      · simp only [he, true_and, ite_true]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun v ↦ v ∈ e.val) = e.val := by ext v; simp
        rw [hf]
      · simp only [he, false_and, if_false, Finset.sum_const_zero]
    _ = ∑ v : ι, (Finset.univ.filter (fun e : Edge A ↦ B e ∧ v ∈ e.val)).card • f v := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter, Finset.sum_const]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rcases hdegree v with h | h
      · rw [h, zero_nsmul]
      · rw [h, CharTwo.two_nsmul]
open Classical in
theorem abef
    (B : Edge A → Prop)
    (k9 : ∀ e : Edge A, (azV A e).card = if B e then 1 else 2)
    (hconn : (bNt A).Connected)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (bkK : ∀ e : Edge A, ¬ B e →
      (ak5 A).dualMap c (Pi.single e 1) = 0) :
    ∃ r : ZMod 2, c = r • cWf A ∧
      (ak5 A).dualMap c = r • dus A B := by
  classical
  have hle (e : Edge A) : (azV A e).card ≤ 2 := by
    rw [k9]
    split_ifs <;> norm_num
  have hadj {q r : Triangle A} (hqr : (bNt A).Adj q r) :
      c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨hne, e, heq, her⟩ := hqr
    have hpair := kjY A hle e q r hne heq her
    have hnot : ¬ B e := by
      intro he
      have hcard := k9 e
      rw [if_pos he, hpair, Finset.card_pair hne] at hcard
      omega
    have hz := bkK e hnot
    rw [f9J, hpair, Finset.sum_pair hne] at hz
    exact CharTwo.add_eq_zero.mp hz
  have hconstant (q r : Triangle A) : c (Pi.single q 1) = c (Pi.single r 1) := by
    obtain ⟨p⟩ := hconn.preconnected q r
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  obtain ⟨q⟩ := hconn.nonempty
  let r := c (Pi.single q 1)
  have hc : c = r • cWf A :=
    mVM A c r (fun t ↦ hconstant t q)
  refine ⟨r, hc, ?_⟩
  rw [hc, map_smul, abeg A B k9]
end PreAbstractSimplicialComplex.afK
end
section
open Set Geometry
namespace dO
theorem iSS
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (K A : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hA : A.faces.Finite)
    (hAK : A.space ⊆ interior K.space) :
    ∃ N : SimplicialComplex ℝ E, N.faces.Finite ∧
      N.space = K.space \ interior A.space ∧
      N.space ∪ A.space = K.space ∧ N.space ∩ A.space = frontier A.space := by
  have aB9 := (K.adC hK).isClosed
  have cy4 := (A.adC hA).isClosed
  obtain ⟨R, J, hR, hRK, hJ⟩ := K.f6B hK
    (fun _ : Unit ↦ A) (fun _ ↦ hA) (fun _ ↦ hAK.trans interior_subset)
  obtain ⟨N, _, hN, hNs, _⟩ := R.mXG (J ()) hR (hJ ()).1
  rw [hRK.aaN, (hJ ()).2] at hNs
  have hclosure : closure (K.space \ A.space) = K.space \ interior A.space := by
    apply Subset.antisymm
    · apply closure_minimal
      · exact sdiff_subset_sdiff_right interior_subset
      · exact aB9.sdiff isOpen_interior
    · intro x hx
      by_cases aga : x ∈ interior K.space
      · have e0O : x ∈ closure (A.spaceᶜ) := by
          rw [closure_compl]
          exact hx.2
        have hh := isOpen_interior.closure_inter (s := A.spaceᶜ) ⟨e0O, aga⟩
        have hsub : A.spaceᶜ ∩ interior K.space ⊆ K.space \ A.space :=
          fun _ hy ↦ ⟨interior_subset hy.2, hy.1⟩
        exact closure_mono hsub hh
      · exact subset_closure ⟨hx.1, fun hxA ↦ aga (hAK hxA)⟩
  rw [hclosure] at hNs
  refine ⟨N, hN, hNs, ?_, ?_⟩
  · rw [hNs]
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hx.1, interior_subset (hAK hx)]
    · intro hx
      by_cases hxA : x ∈ A.space
      · exact Or.inr hxA
      · exact Or.inl ⟨hx, fun hi ↦ hxA (interior_subset hi)⟩
  · rw [hNs, frontier, cy4.closure_eq]
    ext x
    constructor
    · rintro ⟨hx, hxA⟩
      exact ⟨hxA, hx.2⟩
    · rintro ⟨hxA, aga⟩
      exact ⟨⟨interior_subset (hAK hxA), aga⟩, hxA⟩
end dO
end
section
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qg E] (K : SimplicialComplex ℝ E)
noncomputable def abpF {n : ℕ} (hn : 0 < n)
    (t : K.acf (n + 1)) :
    {p : E // p ∈ t.val} ≃ {s : K.acf n // s.val ⊆ t.val} := by
  have hcard (p : E) (hp : p ∈ t.val) : (t.val.erase p).card = n := by
    rw [Finset.card_erase_of_mem hp, t.property.2]
    omega
  let f : {p : E // p ∈ t.val} → {s : K.acf n // s.val ⊆ t.val} := fun p =>
    ⟨⟨t.val.erase p.val,
      K.down_closed t.property.1 (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by rw [hcard p.val p.property]; exact hn)),
      hcard p.val p.property⟩, Finset.erase_subset _ _⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    apply Subtype.ext
    apply (Finset.erase_inj t.val p.property).mp
    exact congrArg (fun z => z.val.val) h
  · intro s
    have hdiff : (t.val \ s.val.val).card = 1 := by
      rw [Finset.card_sdiff_of_subset s.property, t.property.2, s.val.property.2]
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hdiff
    have hpmem : p ∈ t.val \ s.val.val := hp.symm ▸ Finset.mem_singleton_self p
    have hpt := (Finset.mem_sdiff.mp hpmem).1
    have hps := (Finset.mem_sdiff.mp hpmem).2
    have bVI : insert p s.val.val = t.val := by
      rw [← Finset.singleton_union, ← hp, Finset.sdiff_union_of_subset s.property]
    have bM5 : t.val.erase p = s.val.val := by
      have h := congrArg (fun u : Finset E => u.erase p) bVI
      exact h.symm.trans (Finset.erase_insert hps)
    exact ⟨⟨p, hpt⟩, Subtype.ext (Subtype.ext bM5)⟩
omit [Qg E] in
theorem abpG {n : ℕ} (hn : 0 < n) (t : K.acf (n + 1)) :
    Nat.card {s : K.acf n // s.val ⊆ t.val} = n + 1 := by
  classical
  rw [← Nat.card_congr (K.abpF hn t), Nat.card_eq_finsetCard, t.property.2]
omit [Qg E] in
theorem abpH {n m : ℕ} (s : K.acf n) :
    Nat.card {t : K.acf m // s.val ⊆ t.val} =
      {t : Finset E | t ∈ K.faces ∧ t.card = m ∧ s.val ⊆ t}.ncard := by
  let e : {t : K.acf m // s.val ⊆ t.val} ≃
      {t : Finset E // t ∈ K.faces ∧ t.card = m ∧ s.val ⊆ t} := {
    toFun := fun t => ⟨t.val.val, t.val.property.1, t.val.property.2, t.property⟩
    invFun := fun t => ⟨⟨t.val, t.property.1, t.property.2.1⟩, t.property.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e
omit [Qg E] in
theorem rco (hK : K.faces.Finite)
    {n : ℕ} (hn : 0 < n) [Fintype (K.acf n)] :
    (∑ s : K.acf n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard) =
      (n + 1) * Nat.card (K.acf (n + 1)) := by
  classical
  let : Finite (K.acf (n + 1)) := K.bwK hK _
  let : Fintype (K.acf (n + 1)) := Fintype.ofFinite _
  let e : (Σ s : K.acf n, {t : K.acf (n + 1) // s.val ⊆ t.val}) ≃
      Σ t : K.acf (n + 1), {s : K.acf n // s.val ⊆ t.val} := {
    toFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
    invFun := fun x => ⟨x.2.val, ⟨x.1, x.2.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have hcount := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at hcount
  simp_rw [K.abpH] at hcount
  calc
    (∑ s : K.acf n,
        {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard) =
        ∑ t : K.acf (n + 1), Nat.card {s : K.acf n // s.val ⊆ t.val} :=
      hcount
    _ = ∑ _t : K.acf (n + 1), (n + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      exact K.abpG hn t
    _ = (n + 1) * Nat.card (K.acf (n + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]
open Classical in
omit [Qg E] in
theorem abpI
    (A : SimplicialComplex ℝ E) (hAK : A ≤ K) (hK : K.faces.Finite)
    {n : ℕ} (hn : 0 < n)
    (k9 : ∀ s : K.acf n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard =
        if s.val ∈ A.faces then 1 else 2) :
    (n + 1) * Nat.card (K.acf (n + 1)) + Nat.card (A.acf n) =
      2 * Nat.card (K.acf n) := by
  classical
  let : Finite (K.acf n) := K.bwK hK n
  let : Fintype (K.acf n) := Fintype.ofFinite _
  rw [← K.rco hK hn]
  simp_rw [k9]
  have hmark := Nat.card_congr (K.abg6 A hAK n)
  simpa only [hmark] using
    Fintype.q8o (fun s : K.acf n => s.val ∈ A.faces)
omit [Qg E] in
theorem abpJ
    (hK : K.faces.Finite) {n : ℕ} (hn : 0 < n)
    (k9 : ∀ s : K.acf n,
      {t : Finset E | t ∈ K.faces ∧ t.card = n + 1 ∧ s.val ⊆ t}.ncard = 2) :
    (n + 1) * Nat.card (K.acf (n + 1)) = 2 * Nat.card (K.acf n) := by
  classical
  let : Finite (K.acf n) := K.bwK hK n
  let : Fintype (K.acf n) := Fintype.ofFinite _
  rw [← K.rco hK hn]
  simp only [k9, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    smul_eq_mul, Nat.mul_comm]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
theorem mWE
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (K L : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hL : L.faces.Finite)
    {a b : Finset E} (ha : a ∈ K.faces) (hb : b ∈ L.faces)
    (ha3 : a.card = 3) (hb3 : b.card = 3)
    (hamax : ∀ c ∈ K.faces, a ⊆ c → c = a)
    (hbmax : ∀ c ∈ L.faces, b ⊆ c → c = b)
    (hjoin : affineSpan ℝ ((a : Set E) ∪ (b : Set E)) = ⊤)
    {p : E} (hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
    (hpb : p ∈ intrinsicInterior ℝ (convexHull ℝ (b : Set E)))
    {O : Set E} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ H : Qc E ((ℝ × ℝ) × ℝ),
      p ∈ H.source ∧ H.source ⊆ O ∧ H p = 0 ∧
      k7 H H.source ∧
      k7 H.symm H.target ∧
      (∀ x ∈ H.source, x ∈ K.space ↔ (H x).2 = 0) ∧
      ∀ x ∈ H.source, x ∈ L.space ↔ (H x).1.1 = 0 := by
  obtain ⟨V, hV, hpV, hKV⟩ := K.eZ0 hK ha hamax hpa
  obtain ⟨W, hW, hpW, hLW⟩ := L.eZ0 hL hb hbmax hpb
  have lgd : affineSpan ℝ (a : Set E) ⊔ affineSpan ℝ (b : Set E) = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hjoin
  obtain ⟨F, avB, hFa, hFb⟩ :=
    (affineSpan ℝ (a : Set E)).aaZ1
      (affineSpan ℝ (b : Set E)) hdim (K.bzb ha ha3)
      (L.bzb hb hb3) lgd
      (convexHull_subset_affineSpan (s := (a : Set E)) (intrinsicInterior_subset hpa))
      (convexHull_subset_affineSpan (s := (b : Set E)) (intrinsicInterior_subset hpb))
  let U := O ∩ (V ∩ W)
  have hU : IsOpen U := hO.inter (hV.inter hW)
  let H := F.symm.toHomeomorph.toOpenPartialHomeomorphOfImageEq U hU (F.symm '' U) rfl
  have hsource : H.source = U := rfl
  have yI (x : E) : H x = F.symm x := rfl
  refine ⟨H, ⟨hpO, hpV, hpW⟩, fun _ hx => hx.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [yI, ← avB, F.symm_apply_apply]
  · exact adV F.symm.toContinuousAffineMap H.open_source
  · exact adV F.toContinuousAffineMap H.open_target
  · intro x hx
    have adH : x ∈ affineSpan ℝ (a : Set E) ↔ (F.symm x).2 = 0 := by
      simpa only [F.apply_symm_apply] using hFa (F.symm x)
    exact (hKV x ((hsource.subset hx).2.1)).trans adH
  · intro x hx
    have adH : x ∈ affineSpan ℝ (b : Set E) ↔ (F.symm x).1.1 = 0 := by
      simpa only [F.apply_symm_apply] using hFb (F.symm x)
    exact (hLW x ((hsource.subset hx).2.2)).trans adH
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [Qg E] (K : SimplicialComplex ℝ E)
noncomputable def abpB {n : ℕ} (hn : 0 < n) :
    (Σ p : K.vertices, (K.aaQ {p.val}).acf n) ≃
      Σ t : K.acf (n + 1), {p : E // p ∈ t.val} := by
  let f : (Σ p : K.vertices, (K.aaQ {p.val}).acf n) →
      Σ t : K.acf (n + 1), {p : E // p ∈ t.val} := fun x =>
    ⟨⟨insert x.1.val x.2.val,
        by simpa only [Finset.singleton_union] using x.2.property.1.2.2,
        by rw [Finset.card_insert_of_notMem
          (Finset.disjoint_singleton_left.mp x.2.property.1.2.1), x.2.property.2]⟩,
      ⟨x.1.val, Finset.mem_insert_self _ _⟩⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, s⟩ ⟨q, t⟩ h
    have hpq : p = q := Subtype.ext (congrArg (fun z => z.2.val) h)
    subst q
    have hst : insert p.val s.val = insert p.val t.val :=
      congrArg (fun z => z.1.val) h
    have hs : p.val ∉ s.val := Finset.disjoint_singleton_left.mp s.property.1.2.1
    have ht : p.val ∉ t.val := Finset.disjoint_singleton_left.mp t.property.1.2.1
    have heq : s = t := Subtype.ext (by
      simpa only [Finset.erase_insert hs, Finset.erase_insert ht] using
        congrArg (fun u : Finset E => u.erase p.val) hst)
    subst t
    rfl
  · rintro ⟨t, p⟩
    have hpK : p.val ∈ K.vertices := K.down_closed t.property.1
      (Finset.singleton_subset_iff.mpr p.property) (Finset.singleton_nonempty p.val)
    have hcard : (t.val.erase p.val).card = n := by
      rw [Finset.card_erase_of_mem p.property, t.property.2]
      omega
    have hne : (t.val.erase p.val).Nonempty := Finset.card_pos.mp (by omega)
    have n8 : t.val.erase p.val ∈ (K.aaQ {p.val}).faces := by
      refine ⟨K.down_closed t.property.1 (Finset.erase_subset _ _) hne,
        Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _), ?_⟩
      simpa only [Finset.singleton_union, Finset.insert_erase p.property] using t.property.1
    refine ⟨⟨⟨p.val, hpK⟩, ⟨t.val.erase p.val, n8, hcard⟩⟩, ?_⟩
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact Finset.insert_erase p.property
    · rfl
theorem mZt (hK : K.faces.Finite)
    [Fintype K.vertices] {n : ℕ} (hn : 0 < n) :
    (∑ p : K.vertices, Nat.card ((K.aaQ {p.val}).acf n)) =
      (n + 1) * Nat.card (K.acf (n + 1)) := by
  classical
  let (p : K.vertices) : Finite ((K.aaQ {p.val}).acf n) :=
    (K.aaQ {p.val}).bwK (cwM hK _) n
  let : Finite (K.acf (n + 1)) := K.bwK hK _
  let : Fintype (K.acf (n + 1)) := Fintype.ofFinite _
  have hcount := Nat.card_congr (K.abpB hn)
  rw [Nat.card_sigma, Nat.card_sigma] at hcount
  calc
    (∑ p : K.vertices, Nat.card ((K.aaQ {p.val}).acf n)) =
        ∑ t : K.acf (n + 1), Nat.card {p : E // p ∈ t.val} := hcount
    _ = ∑ _t : K.acf (n + 1), (n + 1) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.card_eq_finsetCard, t.property.2]
    _ = (n + 1) * Nat.card (K.acf (n + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
        smul_eq_mul, Nat.mul_comm]
theorem abpC (hK : K.faces.Finite) [Fintype K.vertices] :
    (∑ p : K.vertices, Nat.card (K.aaQ {p.val}).vertices) =
        2 * Nat.card (K.acf 2) ∧
      (∑ p : K.vertices, Nat.card ((K.aaQ {p.val}).acf 2)) =
        3 * Nat.card (K.acf 3) ∧
      (∑ p : K.vertices, Nat.card ((K.aaQ {p.val}).acf 3)) =
        4 * Nat.card (K.acf 4) := by
  refine ⟨?_, K.mZt hK (by decide : 0 < 2),
    K.mZt hK (by decide : 0 < 3)⟩
  simpa only [mXb] using
    K.mZt hK (by decide : 0 < 1)
open Classical in
theorem abpD (A : SimplicialComplex ℝ E) (hAK : A ≤ K)
    (hK : K.faces.Finite)
    (hlocal : ∀ p : K.vertices,
      Nat.card (K.aaQ {p.val}).vertices +
          Nat.card ((K.aaQ {p.val}).acf 3) =
        Nat.card ((K.aaQ {p.val}).acf 2) +
          if p.val ∈ A.vertices then 1 else 2) :
    2 * Nat.card (K.acf 2) + 4 * Nat.card (K.acf 4) +
        Nat.card A.vertices =
      3 * Nat.card (K.acf 3) + 2 * Nat.card K.vertices := by
  classical
  let : Fintype K.vertices := (K.asy hK).fintype
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ)
    rfl (fun p _ => hlocal p)
  simp only [Finset.sum_add_distrib] at hsum
  obtain ⟨aeu, alO, b3D⟩ := K.abpC hK
  rw [aeu, alO, b3D] at hsum
  have hmark := Nat.card_congr (K.abg7 A hAK)
  have abpE := Fintype.q8o
    (fun p : K.vertices => p.val ∈ A.vertices)
  rw [hmark] at abpE
  omega
end Geometry.SimplicialComplex
end
section
open scoped BigOperators
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : Qs ι)
open Classical in
def bEb (T : SimpleGraph ι) (e : Edge A) : Prop :=
  ∃ u v, T.Adj u v ∧ e.val = {u, v}
open Classical in
theorem aa3g (G : SimpleGraph ι) (u : ι) {v w : ι}
    (hvw : G.Adj v w) :
    (if G.Reachable u v then (1 : ZMod 2) else 0) =
      (if G.Reachable u w then (1 : ZMod 2) else 0) := by
  have h : G.Reachable u v ↔ G.Reachable u w :=
    ⟨fun h => h.trans hvw.reachable, fun h => h.trans hvw.symm.reachable⟩
  rw [h]
variable [Finite ι]
open Classical in
theorem aa3h (T : SimpleGraph ι) (hT : T.IsAcyclic)
    (c : Module.Dual (ZMod 2) (Edge A → ZMod 2))
    (hc : (apR A).dualMap c = 0)
    (hsupport : ∀ e : Edge A, ¬bEb A T e → c (Pi.single e 1) = 0) : c = 0 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  apply (Pi.basisFun (ZMod 2) (Edge A)).ext
  intro e
  rw [Pi.basisFun_apply]
  change c (Pi.single e 1) = 0
  by_cases heT : bEb A T e
  · obtain ⟨u, v, huv, he⟩ := heT
    let G := T.deleteEdges {s(u, v)}
    have hnot : ¬G.Reachable u v :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT huv)
    let a : ι → ZMod 2 := fun w => if G.Reachable u w then 1 else 0
    have hae : apR A a e = 1 := by
      rw [e2o, he, Finset.sum_pair huv.ne]
      simp only [a, if_pos (SimpleGraph.Reachable.refl u), if_neg hnot, add_zero]
    have haq (q : Edge A) (hqT : bEb A T q) (hqe : q ≠ e) :
        apR A a q = 0 := by
      obtain ⟨w, z, hwz, hq⟩ := hqT
      have hadj : G.Adj w z := by
        apply SimpleGraph.deleteEdges_adj.mpr
        refine ⟨hwz, ?_⟩
        simp only [Set.mem_singleton_iff]
        intro hpair
        apply hqe
        apply Subtype.ext
        have hp := congrArg Sym2.toFinset hpair
        simp only [Sym2.toFinset_mk_eq] at hp
        exact hq.trans (hp.trans he.symm)
      have hav : a w = a z := by
        simp only [a]; convert aa3g G u hadj
      rw [e2o, hq, Finset.sum_pair hwz.ne, hav]
      exact CharTwo.add_self_eq_zero (a z)
    have hzero := congrArg (fun d : Module.Dual (ZMod 2) (ι → ZMod 2) => d a) hc
    change c (apR A a) = 0 at hzero
    rw [gTS] at hzero
    have hsum : (∑ q : Edge A, apR A a q * c (Pi.single q 1)) =
        c (Pi.single e 1) := by
      calc
        _ = apR A a e * c (Pi.single e 1) := by
          apply Finset.sum_eq_single e
          · intro q _ hqe
            by_cases hqT : bEb A T q
            · rw [haq q hqT hqe, zero_mul]
            · rw [hsupport q hqT, mul_zero]
          · simp
        _ = c (Pi.single e 1) := by rw [hae, one_mul]
    exact hsum.symm.trans hzero
  · exact hsupport e heT
end PreAbstractSimplicialComplex.afK
end
section
open Set
namespace ContinuousAffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aa2f
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    {p : E} (hzero : ell p = 0) {ε : ℝ} (hε : 0 < ε) :
    Qr ((Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p} : Set E) := by
  have hopen : IsOpenMap (ell : E → ℝ) := ell.toAffineMap.isOpenMap ell.continuous
    (ell.toAffineMap.linear_surjective_iff.mp (LinearMap.surjective hell))
  have hclosure : closure {x | 0 < ell x} = {x | 0 ≤ ell x} := by
    change closure ((ell : E → ℝ) ⁻¹' Ioi 0) = (ell : E → ℝ) ⁻¹' Ici 0
    rw [← hopen.preimage_closure_eq_closure_preimage ell.continuous, closure_Ioi]
  have egq : p ∈ closure (Metric.ball p ε ∩ {x | 0 < ell x}) := by
    apply Metric.isOpen_ball.inter_closure
    refine ⟨Metric.mem_ball_self hε, ?_⟩
    rw [hclosure]
    change 0 ≤ ell p
    rw [hzero]
  obtain ⟨b, dTd, hbpos⟩ := (Set.nonempty_of_mem egq).of_closure
  have mP6 : 0 < ell b := hbpos
  have hb : b ∈ (Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p} := by
    refine ⟨⟨dTd, mP6.le⟩, ?_⟩
    intro hbp
    have hbp' : b = p := Set.mem_singleton_iff.mp hbp
    exact (ne_of_gt mP6) (by simpa only [hbp'] using hzero)
  have hconv : Convex ℝ (Metric.ball p ε ∩ {x | 0 ≤ ell x}) :=
    (convex_ball p ε).inter ((convex_Ici (0 : ℝ)).affine_preimage ell.toAffineMap)
  have ab8 : StarConvex ℝ b ((Metric.ball p ε ∩ {x | 0 ≤ ell x}) \ {p}) := by
    intro x hx a c ha hc hac
    refine ⟨hconv hb.1 hx.1 ha hc hac, ?_⟩
    by_cases ha0 : a = 0
    · have hc1 : c = 1 := by linarith
      simpa only [ha0, hc1, zero_smul, one_smul, zero_add] using hx.2
    · intro hmem
      have heq : a • b + c • x = p := Set.mem_singleton_iff.mp hmem
      have cAX : 1 - c = a := by linarith
      have hmap := ell.toAffineMap.apply_lineMap b x c
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_ring, cAX] at hmap
      have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hpos : 0 < a * ell b := mul_pos ha' mP6
      have hnonneg : 0 ≤ c * ell x := mul_nonneg hc hx.1.2
      have hval : ell (a • b + c • x) = 0 := by rw [heq, hzero]
      change ell (a • b + c • x) = a * ell b + c * ell x at hmap
      linarith
  exact ab8.contractibleSpace ⟨b, hb⟩
end ContinuousAffineMap
end
section
open PreAbstractSimplicialComplex.afK
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} [Fintype ι] (A : Qs ι)
open Classical in
theorem abk8
    (k9 : ∀ e : Edge A, (azV A e).card ≤ 2)
    (c : Module.Dual (ZMod 2) (Triangle A → ZMod 2))
    (hc : (ak5 A).dualMap c = 0)
    (e : Edge A) (q r : Triangle A) (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  by_cases hqr : q = r
  · rw [hqr]
  · have hpair := kjY A k9 e q r hqr heq her
    have hz : (ak5 A).dualMap c (Pi.single e 1) = 0 := by rw [hc]; rfl
    rw [f9J, hpair, Finset.sum_pair hqr] at hz
    exact CharTwo.add_eq_zero.mp hz
end PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
  (K : SimplicialComplex ℝ E) [Fintype K.vertices]
local notation "L" => K.lJ.toPreAbstractSimplicialComplex
open Classical in
theorem mYd
    (hpure : ∀ t ∈ K.faces, ∃ q ∈ K.faces, t ⊆ q ∧ q.card = 3)
    (k9 : ∀ e : Edge L, (azV L e).card ≤ 2)
    (p : K.vertices)
    (ace : (K.aaQ {p.val}).lJ.pZ.Preconnected)
    (c : Module.Dual (ZMod 2) (Triangle L → ZMod 2))
    (hc : (ak5 L).dualMap c = 0)
    (q r : Triangle L) (hpq : p ∈ q.val) (hpr : p ∈ r.val) :
    c (Pi.single q 1) = c (Pi.single r 1) := by
  classical
  let a : Triangle K.toPreAbstractSimplicialComplex → ZMod 2 :=
    fun t => c (Pi.single ((K.aFD 3).symm t) 1)
  have hnext (w : (K.aaQ {p.val}).vertices)
      (u z : Triangle K.toPreAbstractSimplicialComplex)
      (hwu : insert w.val {p.val} ⊆ u.val)
      (hwz : insert w.val {p.val} ⊆ z.val) : a u = a z := by
    have cEo : insert w.val {p.val} ∈ K.faces := by
      simpa only [Finset.union_singleton] using w.property.2.2
    have hwc : (insert w.val {p.val} : Finset E).card = 2 := by
      rw [Finset.card_insert_of_notMem
        (K.cwm {p.val} w.property).2, Finset.card_singleton]
    let e : Edge K.toPreAbstractSimplicialComplex := ⟨insert w.val {p.val}, cEo, hwc⟩
    have heu : ((K.aFD 2).symm e).val ⊆
        ((K.aFD 3).symm u).val := by
      apply Finset.map_subset_map.mp
      change ((K.aFD 2).symm e).val.map (Function.Embedding.subtype _) ⊆
        ((K.aFD 3).symm u).val.map (Function.Embedding.subtype _)
      rw [K.bQX, K.bQX]
      exact hwu
    have hez : ((K.aFD 2).symm e).val ⊆
        ((K.aFD 3).symm z).val := by
      apply Finset.map_subset_map.mp
      change ((K.aFD 2).symm e).val.map (Function.Embedding.subtype _) ⊆
        ((K.aFD 3).symm z).val.map (Function.Embedding.subtype _)
      rw [K.bQX, K.bQX]
      exact hwz
    have hcoef := abk8 L k9 c hc
      ((K.aFD 2).symm e) ((K.aFD 3).symm u)
      ((K.aFD 3).symm z) heu hez
    change c (Pi.single ((K.aFD 3).symm u) 1) =
      c (Pi.single ((K.aFD 3).symm z) 1)
    convert hcoef using 1
    · congr 1
      funext i
      by_cases hi : i = (K.aFD 3).symm u <;> simp [hi]
    · congr 1
      funext i
      by_cases hi : i = (K.aFD 3).symm z <;> simp [hi]
  have hq : {p.val} ⊆ (K.aFD 3 q).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨p, hpq, rfl⟩
  have hr : {p.val} ⊆ (K.aFD 3 r).val := by
    apply Finset.singleton_subset_iff.mpr
    exact Finset.mem_map.mpr ⟨p, hpr, rfl⟩
  have h := K.mW9 a hpure (s := {p.val})
    (by simp) ace hnext (K.aFD 3 q) (K.aFD 3 r) hq hr
  simpa only [a, Equiv.symm_apply_apply] using h
end Geometry.SimplicialComplex
end
section
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : Qs ι)
theorem mYe (a : ι → ZMod 2)
    (ha : apR A a = 0) {s : Finset ι} (hs : s ∈ A.faces)
    {u v : ι} (hu : u ∈ s) (hv : v ∈ s) : a u = a v := by
  classical
  by_cases huv : u = v
  · rw [huv]
  · have n8 := e2n A hs hu hv
    have hz := congrFun ha (cEC A u v n8 huv)
    rw [gTP] at hz
    exact CharTwo.add_eq_zero.mp hz
variable [Fintype ι]
theorem abk1
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (v : Triangle A → ι) (hv : ∀ t, v t ∈ t.val)
    (a : ι → ZMod 2) (ha : apR A a = 0) :
    (ak5 A).dualMap
      (dZn (Triangle A) (fun t => a (v t))) = 0 := by
  classical
  have apV (q : Triangle A) :
      dZn (Triangle A) (fun t => a (v t)) (Pi.single q 1) = a (v q) := by
    convert mXq (Triangle A) (fun t => a (v t)) q using 1
    congr 1
    funext t
    by_cases ht : t = q <;> simp [ht]
  apply (Pi.basisFun (ZMod 2) (Edge A)).ext
  intro e
  rw [Pi.basisFun_apply]
  change (ak5 A).dualMap
    (dZn (Triangle A) (fun t => a (v t))) (Pi.single e 1) = 0
  obtain ⟨q, r, hqr, hpair⟩ := Finset.card_eq_two.mp (k9 e)
  have heq : e.val ⊆ q.val := (Finset.mem_filter.mp
    (show q ∈ azV A e by rw [hpair]; simp)).2
  have her : e.val ⊆ r.val := (Finset.mem_filter.mp
    (show r ∈ azV A e by rw [hpair]; simp)).2
  obtain ⟨p, hpe⟩ := Finset.card_pos.mp (show 0 < e.val.card by rw [e.property.2]; decide)
  rw [f9J, hpair, Finset.sum_pair hqr,
    apV, apV]
  rw [mYe A a ha q.property.1 (hv q) (heq hpe),
    mYe A a ha r.property.1 (hv r) (her hpe)]
  exact CharTwo.add_self_eq_zero (a p)
end PreAbstractSimplicialComplex.afK
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem aa22
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (J Q : SimplicialComplex ℝ E) (hJ : J.faces.Finite)
    (hcv : Convex ℝ J.space) (hQJ : Q ≤ J)
    (cW : frontier J.space ⊆ Q.space)
    (l : List E) (hl : l.Nodup)
    (aeu : ∀ v ∈ l, v ∈ J.vertices)
    (hfree : ∀ v ∈ l, v ∉ Q.vertices)
    (T : Set E) (hT : T.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : aCl J.space Q.space ε,
      J.n9 (H.map 1) ∧
      (∀ t w, w ∈ J.vertices → w ∉ l → H.map t w = w) ∧
      ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
        ∀ S : Finset E,
          (S : Set E) ⊆ T ∪ H.map 1 '' {w | w ∈ p} →
          affineSpan ℝ (S : Set E) ≠ ⊤ →
          H.map 1 v ∉ affineSpan ℝ (S : Set E) := by
  classical
  induction l generalizing J T ε with
  | nil =>
    refine ⟨aCl.refl J hJ Q.space hε, ?_, ?_, ?_⟩
    · exact J.wY (ContinuousAffineMap.id ℝ E)
    · intro t w _ _
      rfl
    · intro p v q hp
      have := congrArg List.length hp
      simp only [List.length_nil, List.length_append, List.length_cons] at this
      omega
  | cons v l ih =>
    have hnodup := List.nodup_cons.mp hl
    have hv : v ∈ J.vertices := aeu v (List.mem_cons_self ..)
    have hvQ : v ∉ Q.vertices := hfree v (List.mem_cons_self ..)
    have kF : 0 < ε / 2 := half_pos hε
    let B : Finset (Finset E) := hT.toFinset.powerset.filter
      (fun S => affineSpan ℝ (S : Set E) ≠ ⊤)
    let A : B → Qo ℝ E := fun S => affineSpan ℝ (S.val : Set E)
    have hA : ∀ i, A i ≠ ⊤ := fun i => (Finset.mem_filter.mp i.property).2
    obtain ⟨F, bzN, auc, avB, ayo, hFQ, dJt,
      hFC, fhE, mXe, cWi⟩ :=
      abhl J Q hJ hcv hQJ cW hv hvQ A hA kF
    have mXf (S : Finset E) (hST : (S : Set E) ⊆ T)
        (kZ : affineSpan ℝ (S : Set E) ≠ ⊤) :
        F 1 v ∉ affineSpan ℝ (S : Set E) := by
      have hSB : S ∈ B := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, kZ⟩
        intro x hx
        exact hT.mem_toFinset.mpr (hST hx)
      exact mXe ⟨S, hSB⟩
    have fwa (t : I) (w : E) (hw : w ∈ l) : F t w = w := by
      apply dJt t w (aeu w (List.mem_cons_of_mem _ hw))
      intro he
      exact hnodup.1 (he ▸ hw)
    have hinj : InjOn (F 1) J.space := (F 1).injective.injOn
    let J' := (cWi 1).afc hinj
    have hJ' : J'.faces.Finite := (cWi 1).apx hinj hJ
    have oD : J'.space = J.space :=
      ((cWi 1).akX hinj).trans (hFC 1).1
    have mXg : Q ≤ J' :=
      (cWi 1).f96 hinj hQJ (hFQ 1)
    have fEu : Convex ℝ J'.space := oD.symm ▸ hcv
    have arA : frontier J'.space ⊆ Q.space := oD.symm ▸ cW
    have iUC (w : E) (hw : w ∈ l) : w ∈ J'.vertices := by
      rw [(cWi 1).aTS hinj]
      exact ⟨w, aeu w (List.mem_cons_of_mem _ hw), fwa 1 w hw⟩
    have aGM (w : E) (hw : w ∈ l) : w ∉ Q.vertices :=
      hfree w (List.mem_cons_of_mem _ hw)
    obtain ⟨G, in2, eff, mXh⟩ := ih J' hJ' fEu mXg arA
      hnodup.2 iUC aGM (insert (F 1 v) T) (hT.insert _) kF
    have mXi : F 1 v ∈ J'.vertices := by
      rw [(cWi 1).aTS hinj]
      exact mem_image_of_mem _ hv
    have mXj : F 1 v ∉ l := by
      intro hm
      have he : v = F 1 v := (F 1).injective (fwa 1 (F 1 v) hm).symm
      exact hnodup.1 (he.symm ▸ hm)
    let F₀ : aCl J.space Q.space (ε / 2) :=
      { map := F
        continuous_map := bzN
        continuous_symm := auc
        zero := avB
        outside := ayo
        a4Q := hFQ
        carrier := fun t => (hFC t).1
        bno := fun t => (hFC t).2
        small := fhE }
    let G₀ : aCl J.space Q.space (ε / 2) :=
      { map := G.map
        continuous_map := G.continuous_map
        continuous_symm := G.continuous_symm
        zero := G.zero
        outside := by simpa only [oD] using G.outside
        a4Q := G.a4Q
        carrier := by simpa only [oD] using G.carrier
        bno := by
          rw [← oD]
          exact G.bno
        small := G.small }
    let f : E → E := fun x => G.map 1 (F 1 x)
    have hhead : f v = F 1 v := eff 1 _ mXi mXj
    have htail (w : E) (hw : w ∈ l) : f w = G.map 1 w := by
      change G.map 1 (F 1 w) = G.map 1 w
      rw [fwa 1 w hw]
    rw [show ε = ε / 2 + ε / 2 by ring]
    refine ⟨F₀.trans G₀, ?_, ?_, ?_⟩
    · exact (cWi 1).q8C hinj in2
    · intro t w hw hwl
      have hwv : w ≠ v := by
        intro he
        exact hwl (List.mem_cons.mpr (Or.inl he))
      have mXk : w ∉ l := fun hm => hwl (List.mem_cons_of_mem _ hm)
      have hw' : w ∈ J'.vertices := by
        rw [(cWi 1).aTS hinj]
        exact ⟨w, hw, dJt 1 w hw hwv⟩
      change G.map t (F t w) = w
      rw [dJt t w hw hwv, eff t w hw' mXk]
    · intro p x q he S hS kZ
      change (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} at hS
      change f x ∉ affineSpan ℝ (S : Set E)
      cases p with
      | nil =>
        have hx : v = x := (List.cons.inj he).1
        have hST : (S : Set E) ⊆ T := by
          simpa only [List.not_mem_nil, ofPred_false, image_empty, union_empty] using hS
        rw [← hx, hhead]
        exact mXf S hST kZ
      | cons u p =>
        have he' : v = u ∧ l = p ++ x :: q := List.cons.inj he
        obtain ⟨rfl, f97⟩ := he'
        have hp (w : E) (hw : w ∈ p) : w ∈ l := by
          rw [f97]
          exact List.mem_append_left _ hw
        have hx : x ∈ l := by simp [f97]
        have hST : (S : Set E) ⊆ insert (F 1 v) T ∪ G.map 1 '' {w | w ∈ p} := by
          intro y hy
          rcases hS hy with hy | ⟨w, hw, hwy⟩
          · exact Or.inl (Or.inr hy)
          · rcases List.mem_cons.mp hw with rfl | hw
            · exact Or.inl (Or.inl (hwy.symm.trans hhead))
            · exact Or.inr ⟨w, hw, (htail w (hp w hw)).symm.trans hwy⟩
        rw [htail x hx]
        exact mXh p x q f97 S hST kZ
end Geometry.SimplicialComplex
end
section
open Set
namespace PoincareMT.aY.dO
theorem kih
    {E X : Type*} [Qe E] [Qe X]
    {B : Set E} {Z : Set X} (c : Icc (0 : ℝ) 1 ≃ₜ B)
    (f : E → X) (hf : Qn f B) (hfZ : MapsTo f B Z)
    {a b : E} (p q : Path a b)
    (hp : ∀ t, p t ∈ B) (hq : ∀ t, q t ∈ B)
    {x y : Z} (P Q : Path x y)
    (hP : ∀ t, (P t : X) = f (p t)) (hQ : ∀ t, (Q t : X) = f (q t)) :
    P.Homotopic Q := by
  have ha : a ∈ B := by simpa only [Path.source] using hp 0
  have hb : b ∈ B := by simpa only [Path.target] using hp 1
  let pB : Path (⟨a, ha⟩ : B) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qB : Path (⟨a, ha⟩ : B) ⟨b, hb⟩ :=
    { toFun := fun t ↦ ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  let F : C(B, Z) :=
    ⟨fun z ↦ ⟨f z, hfZ z.property⟩, hf.domRestrict.subtype_mk _⟩
  have hx : x = F ⟨a, ha⟩ := by
    apply Subtype.ext
    change (x : X) = f a
    simpa only [Path.source] using hP 0
  have hy : y = F ⟨b, hb⟩ := by
    apply Subtype.ext
    change (y : X) = f b
    simpa only [Path.target] using hP 1
  have h := ((q14 c pB qB).map F).pathCast hx hy
  have aQg : (pB.map F.continuous).cast hx hy = P := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hP t).symm
  have aoW : (qB.map F.continuous).cast hx hy = Q := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (hQ t).symm
  simpa only [aQg, aoW] using h
end PoincareMT.aY.dO
end
section
open Set Metric Geometry Polygon
open scoped unitInterval
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
theorem kia
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ e : Q ≃ₜ P.boundary ℝ, e.f8 ∧ (e ajf : E) = P 0 ∧
      ∀ (i : Fin (n + 3)) (u s : unitInterval),
        (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
        (e (acZ s) : E) =
          AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ) := by
  obtain ⟨e, he, hbase, jU⟩ := abgm P hP hinj
  refine ⟨e, he, hbase, ?_⟩
  intro i u s hs
  have hu : (u : ℝ) ∈ Icc (bHb 3 0)
      (bHb 3 (Fin.last 4)) := by
    simpa only [e3i, e3j] using u.property
  obtain ⟨j, hj⟩ := (f9Z 3).monotone.bpv hu
  have hj' : (j : ℝ) / 4 ≤ (u : ℝ) ∧ (u : ℝ) ≤ ((j : ℝ) + 1) / 4 := by
    simpa only [Set.mem_Icc, bHb, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show (3 : ℝ) + 1 = 4 from by norm_num] using hj
  let a : unitInterval := ⟨4 * (u : ℝ) - (j : ℝ),
    ⟨by linarith [hj'.1], by linarith [hj'.2]⟩⟩
  let hsize : 4 * (n + 3) = (n + 3) * 4 := Nat.mul_comm _ _
  let k : Fin (4 * (n + 3)) := Fin.cast hsize.symm (finProdFinEquiv (i, j))
  have hkv : (k : ℝ) = (j : ℝ) + 4 * (i : ℝ) := by
    change ((finProdFinEquiv (i, j)).val : ℝ) = (j : ℝ) + 4 * (i : ℝ)
    norm_num [finProdFinEquiv_apply_val, Nat.cast_add, Nat.cast_mul]
  have htime : 4 * (((n + 2 : ℕ) : ℝ) + 1) * (s : ℝ) = (k : ℝ) + (a : ℝ) := by
    rw [hkv]
    change 4 * (((n + 2 : ℕ) : ℝ) + 1) * (s : ℝ) =
      (j : ℝ) + 4 * (i : ℝ) + (4 * (u : ℝ) - (j : ℝ))
    push_cast
    nlinarith [hs]
  have jD := abgn (n + 2) k a s htime
  let U := aK2.bNB (bHb (n + 2))
  have hpoint : AffineMap.lineMap (U k) (U (finRotate (4 * (n + 3)) k)) (a : ℝ) ∈ Q :=
    jD ▸ (acZ s).property
  have aap : (⟨AffineMap.lineMap (U k) (U (finRotate (4 * (n + 3)) k)) (a : ℝ),
      hpoint⟩ : Q) = acZ s := Subtype.ext jD.symm
  have hv := jU k (a : ℝ) a.property hpoint
  rw [aap] at hv
  have hcast : Fin.cast hsize k = finProdFinEquiv (i, j) := by
    apply Fin.ext
    rfl
  rw [hcast, P.duC,
    P.iUs _ (e3i 3)
      (e3j 3), ← AffineMap.apply_lineMap] at hv
  have apA : AffineMap.lineMap (bHb 3 j.castSucc)
      (bHb 3 j.succ) (a : ℝ) = (u : ℝ) := by
    simp only [bHb, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, AffineMap.lineMap_apply_module, smul_eq_mul]
    dsimp [a]
    ring
  rw [apA] at hv
  exact hv
end PoincareMT.aY.dO
end
section
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qg ι] (A : AbstractSimplicialComplex ι)
theorem mW3
    (hconn : A.pZ.Connected)
    (aJE : LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR A.toPreAbstractSimplicialComplex)) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 +
        Module.finrank (ZMod 2)
          (LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex).dualMap) := by
  classical
  have h1 := A.q7U hconn aJE
  have h2 :=
    (ak5 A.toPreAbstractSimplicialComplex).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq,
    Module.finrank_pi] at h2
  simp only [Nat.card_eq_fintype_card] at h1 ⊢
  omega
theorem q0r
    (hconn : A.pZ.Connected)
    (aJE : LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR A.toPreAbstractSimplicialComplex))
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card ≤ 2)
    (htri : (bNt A.toPreAbstractSimplicialComplex).Preconnected)
    (hne : ∃ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 1) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 1 := by
  have h := A.mW3 hconn aJE
  rw [mVO _ k9 htri hne, add_zero] at h
  exact h
theorem mOI
    (hconn : A.pZ.Connected)
    (aJE : LinearMap.ker (ak5 A.toPreAbstractSimplicialComplex) =
      LinearMap.range (apR A.toPreAbstractSimplicialComplex))
    (k9 : ∀ e : Edge A.toPreAbstractSimplicialComplex,
      (azV A.toPreAbstractSimplicialComplex e).card = 2)
    (htri : (bNt A.toPreAbstractSimplicialComplex).Connected) :
    Nat.card ι + Nat.card (Triangle A.toPreAbstractSimplicialComplex) =
      Nat.card (Edge A.toPreAbstractSimplicialComplex) + 2 := by
  have h := A.mW3 hconn aJE
  rw [kjT _ k9 htri] at h
  omega
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E G : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
theorem aa1R
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (P Z : SimplicialComplex ℝ G) (hP : P.faces.Finite) (hZP : Z ≤ P)
    (f : C(K.space, P.space)) (B : Set K.space) (hB : Qh B)
    (O : Set G) (hO : IsOpen ((Subtype.val : Z.space → G) ⁻¹' O))
    (hBO : MapsTo (fun x : K.space => (f x : G)) B (O ∩ Z.space)) :
    ∃ (g : E → G) (a : C(K.space, P.space)),
      fF g K.space ∧
      (∀ x : K.space, (a x : G) = g x) ∧
      ∃ H : f.Homotopy a,
        ∀ (t : unitInterval) (x : K.space), x ∈ B → (H (t, x) : G) ∈ O ∩ Z.space := by
  obtain ⟨g, hg, hall, hmark⟩ :=
    K.abgq hK P Z hP hZP f B hB O hO hBO
  have hgc : Ql (fun x : K.space => g x) :=
    hg.continuousOn.comp_continuous continuous_subtype_val (fun x => x.property)
  let a : C(K.space, P.space) :=
    ⟨fun x => ⟨g x, hall x (right_mem_segment ℝ _ _)⟩, hgc.subtype_mk _⟩
  let fG : C(K.space, G) :=
    ⟨fun x => (f x : G), continuous_subtype_val.comp f.continuous⟩
  let gG : C(K.space, G) := ⟨fun x => g x, hgc⟩
  let H₀ := ContinuousMap.Homotopy.affine fG gG
  have ahG (z : unitInterval × K.space) :
      H₀ z ∈ segment ℝ (f z.2 : G) (g z.2) :=
    lineMap_mem_segment ℝ _ _ z.1.property
  let H : f.Homotopy a :=
    { toFun := fun z => ⟨H₀ z, hall z.2 (ahG z)⟩
      continuous_toFun := H₀.continuous.subtype_mk _
      map_zero_left := fun x => Subtype.ext (H₀.map_zero_left x)
      map_one_left := fun x => Subtype.ext (H₀.map_one_left x) }
  exact ⟨g, a, hg, fun _ => rfl, H, fun t x hx => hmark x hx (ahG (t, x))⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Topology NormedSpace
open scoped unitInterval
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
def source : Set (V1 × V2) := closedBall (0 : V1) 1 ×ˢ Q2
def eCC : Set (V1 × V2) :=
  closedBall (0 : V1) 1 ×ˢ {y : V2 | 1 < ‖y‖ ∧ ‖y‖ < 2}
def shell (h : Qc (V1 × V2) V3) : Set V3 := h '' eCC
def endpoint (b : Bool) : V1 := fun _ ↦ if b then 1 else -1
theorem aOb (b : Bool) : endpoint b ∈ sphere (0 : V1) 1 := by
  rw [mem_sphere_zero_iff_norm]
  change ‖fun _ : Fin 1 ↦ if b then (1 : ℝ) else -1‖ = 1
  cases b <;> simp
noncomputable def coordinates : (V1 × V2) →L[ℝ] (V1 × V2) :=
  (ContinuousLinearMap.fst ℝ V1 V2).prod
    ((3 / 2 : ℝ) • ContinuousLinearMap.snd ℝ V1 V2)
theorem a33 (x : V1 × V2) :
    coordinates x = (x.1, (3 / 2 : ℝ) • x.2) := rfl
theorem dtY {x : V1 × V2} (hx : x ∈ source) :
    coordinates x ∈ eCC := by
  refine ⟨hx.1, ?_⟩
  have hn : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
  change 1 < ‖(3 / 2 : ℝ) • x.2‖ ∧ ‖(3 / 2 : ℝ) • x.2‖ < 2
  norm_num [norm_smul, hn]
variable (h : Qc (V1 × V2) V3)
  (hsource : closedBall (0 : V1) 1 ×ˢ (univ : Set V2) ⊆ h.source)
include hsource
theorem eCD : eCC ⊆ h.source :=
  fun _ hx ↦ hsource ⟨hx.1, mem_univ _⟩
theorem aa0u : shell h ⊆ h.target := by
  rintro _ ⟨x, hx, rfl⟩
  exact h.mapsTo (eCD h hsource hx)
theorem aa0v {z : V3} (hz : z ∈ shell h) :
    h.symm z ∈ eCC := by
  obtain ⟨x, hx, rfl⟩ := hz
  rwa [h.left_inv (eCD h hsource hx)]
noncomputable def toShell : C(source, shell h) where
  toFun x := ⟨h (coordinates x),
    ⟨coordinates x, dtY x.property, rfl⟩⟩
  continuous_toFun := (h.continuousOn.comp_continuous
    (coordinates.continuous.comp continuous_subtype_val)
    (fun x ↦ eCD h hsource
      (dtY x.property))).subtype_mk _
noncomputable def rim (b : Bool) : C(Q2, shell h) :=
  (toShell h hsource).comp
    ⟨fun u ↦ ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩,
      (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩
private theorem q0k (z : shell h) : (h.symm z).2 ≠ 0 := by
  have hz := (aa0v h hsource z.property).2.1
  intro heq
  rw [heq, norm_zero] at hz
  linarith
noncomputable def radial : C(shell h, Q2) where
  toFun z := ⟨normalize (h.symm z).2, mem_sphere_zero_iff_norm.mpr
    (norm_normalize (q0k h hsource z))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hi : Ql (fun z : shell h ↦ (h.symm z).2) :=
      continuous_snd.comp (h.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun z ↦ aa0u h hsource z.property))
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun z : shell h ↦ (h.symm z).2)
      (khb (q0k h hsource z)) hi.continuousAt
theorem aa0w (x : source) :
    (radial h hsource (toShell h hsource x) : V2) = (x : V1 × V2).2 := by
  change normalize (h.symm (h (coordinates x))).2 = _
  rw [h.left_inv (eCD h hsource
    (dtY x.property)), a33]
  rw [normalize_smul_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property.2)
theorem aa0x (b : Bool) (u : Q2) : radial h hsource (rim h hsource b u) = u := by
  apply Subtype.ext
  exact aa0w h hsource
    ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩
theorem toShell_isClosedEmbedding : IsClosedEmbedding (toShell h hsource) := by
  let : CompactSpace source := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : V1) 1).prod (isCompact_sphere (0 : V2) 1))
  apply (toShell h hsource).continuous.isClosedEmbedding
  intro x y hxy
  have heq := h.injOn
    (eCD h hsource (dtY x.property))
    (eCD h hsource (dtY y.property))
    (congrArg Subtype.val hxy)
  rw [a33, a33] at heq
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · have hh := congrArg Prod.fst heq
    exact hh
  · ext i
    have hh := congrFun (congrArg Prod.snd heq) i
    change (3 / 2 : ℝ) * (x : V1 × V2).2 i = (3 / 2 : ℝ) * (y : V1 × V2).2 i at hh
    linarith
theorem aa0y (b : Bool) : IsClosedEmbedding (rim h hsource b) := by
  let : CompactSpace Q2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V2) 1)
  exact (rim h hsource b).continuous.isClosedEmbedding
    (Function.LeftInverse.injective (aa0x h hsource b))
theorem aa0z : Disjoint (range (rim h hsource false))
    (range (rim h hsource true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hi := (toShell_isClosedEmbedding h hsource).injective hv
  have hh := congrFun (congrArg (fun x : source ↦ (x : V1 × V2).1) hi) 0
  norm_num [endpoint] at hh
theorem toShell_old_boundary_iff (x : source) :
    h.symm (toShell h hsource x) ∈
        frontier (closedBall (0 : V1) 1 ×ˢ (univ : Set V2)) ↔
      (x : V1 × V2).1 ∈ sphere (0 : V1) 1 := by
  change h.symm (h (coordinates x)) ∈ _ ↔ _
  rw [h.left_inv (eCD h hsource
    (dtY x.property))]
  simp only [frontier_prod_univ_eq, frontier_closedBall _ one_ne_zero, a33,
    mem_prod, mem_univ, and_true]
end PoincareMT.aY.dO.afx
end
section
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K A : SimplicialComplex ℝ E)
def cVR (hAK : A ≤ K) : A.vertices ↪ K.vertices where
  toFun p := ⟨p.val, hAK p.property⟩
  inj' := by
    intro p q h
    apply Subtype.ext
    exact congrArg (fun z : K.vertices => z.val) h
noncomputable def a9C (hAK : A ≤ K) (n : ℕ) :
    {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = n} ↪
      {s : Finset K.vertices // s ∈ K.lJ.faces ∧ s.card = n} where
  toFun s := ⟨s.val.map (K.cVR A hAK), by
    change (s.val.map (K.cVR A hAK)).map
      (Function.Embedding.subtype _) ∈ K.faces
    rw [Finset.map_map]
    exact hAK s.property.1,
    by simpa only [Finset.card_map] using s.property.2⟩
  inj' := fun _ _ h => Subtype.ext
    (Finset.map_injective (K.cVR A hAK) (congrArg Subtype.val h))
theorem khI (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = n}) :
    (K.a9C A hAK n s).val =
      s.val.map (K.cVR A hAK) := rfl
theorem e2m (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = n}) :
    (K.a9C A hAK n s).val.map (Function.Embedding.subtype _) =
      s.val.map (Function.Embedding.subtype _) := by
  rw [K.khI, Finset.map_map]
  rfl
theorem khD (hAK : A ≤ K) (n : ℕ)
    (s : {s : Finset K.vertices // s ∈ K.lJ.faces ∧ s.card = n}) :
    s ∈ Set.range (K.a9C A hAK n) ↔
      s.val.map (Function.Embedding.subtype _) ∈ A.faces := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [K.e2m]
    exact t.property.1
  · intro hs
    let a : A.acf n := ⟨s.val.map (Function.Embedding.subtype _), hs,
      by simpa only [Finset.card_map] using s.property.2⟩
    let t := (A.aFD n).symm a
    refine ⟨t, Subtype.ext ?_⟩
    apply Finset.map_injective (Function.Embedding.subtype _)
    rw [K.e2m]
    exact A.bQX n a
theorem q1l (hAK : A ≤ K) {n m : ℕ}
    (s : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = n})
    (t : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = m}) :
    (K.a9C A hAK n s).val ⊆
        (K.a9C A hAK m t).val ↔ s.val ⊆ t.val := by
  rw [K.khI, K.khI]
  exact Finset.map_subset_map
theorem aa2L (hAK : A ≤ K) {n m : ℕ}
    (s : {s : Finset K.vertices // s ∈ K.lJ.faces ∧ s.card = n})
    (t : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = m})
    (hst : s.val ⊆ (K.a9C A hAK m t).val) :
    ∃! u : {s : Finset A.vertices // s ∈ A.lJ.faces ∧ s.card = n},
      K.a9C A hAK n u = s ∧ u.val ⊆ t.val := by
  have ad5 : s.val.map (Function.Embedding.subtype _) ⊆
      (K.a9C A hAK m t).val.map (Function.Embedding.subtype _) :=
    Finset.map_subset_map.mpr hst
  rw [K.e2m] at ad5
  have hmark : s.val.map (Function.Embedding.subtype _) ∈ A.faces :=
    A.down_closed t.property.1 ad5 (K.nonempty_of_mem_faces s.property.1)
  obtain ⟨u, hu⟩ := (K.khD A hAK n s).mpr hmark
  refine ⟨u, ⟨hu, ?_⟩, ?_⟩
  · apply (K.q1l A hAK u t).mp
    rw [hu]
    exact hst
  · intro v hv
    exact (K.a9C A hAK n).injective (hv.1.trans hu.symm)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
theorem dXP
    {E : Type*} [Qa E] [Qb ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s a b : Finset E} (hs : s ∈ K.faces) (ha : a ∈ K.faces) (hb : b ∈ K.faces)
    (k9 : ∀ t ∈ K.faces, s ⊆ t → t ⊆ a ∨ t ⊆ b)
    {p : E} (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E))) :
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, x ∈ K.space ↔
        x ∈ convexHull ℝ (a : Set E) ∪ convexHull ℝ (b : Set E) := by
  classical
  have hpK : p ∈ K.space := K.convexHull_subset_space hs (intrinsicInterior_subset hp)
  have ab8 := K.dto hK hs ⟨p, hpK⟩ hp
  obtain ⟨V, e1o, hV, hpV⟩ := mem_nhds_iff.mp ab8
  obtain ⟨U, hU, hUV⟩ := isOpen_induced_iff.mp hV
  have hpU : p ∈ U := hUV.symm.subset hpV
  refine ⟨U, hU, hpU, ?_⟩
  intro x hxU
  constructor
  · intro hxK
    have ciO : x ∈ (K.ags s).space :=
      e1o (hUV.subset (show (⟨x, hxK⟩ : K.space) ∈ Subtype.val ⁻¹' U from hxU))
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp ciO
    have hstK : s ∪ t ∈ K.faces := ht.2
    rcases k9 (s ∪ t) hstK Finset.subset_union_left with h | h
    · exact Or.inl (convexHull_mono (Finset.subset_union_right.trans h) hxt)
    · exact Or.inr (convexHull_mono (Finset.subset_union_right.trans h) hxt)
  · rintro (hx | hx)
    · exact K.convexHull_subset_space ha hx
    · exact K.convexHull_subset_space hb hx
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  (K : SimplicialComplex ℝ E) [Fintype K.faces]
theorem eCS
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t) :
    ∀ s ∈ K.aaB.faces,
      ∃ t ∈ K.aaB.faces, t.card = 3 ∧ s ⊆ t := by
  unfold aaB
  exact K.rNC _ _ hpure
theorem fuY
    (hbound : ∀ u ∈ K.faces, u.card ≤ 3)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {u : Finset E | u ∈ K.faces ∧ u.card = 3 ∧ e ⊆ u}.ncard = 2) :
    ∀ e ∈ K.aaB.faces, e.card = 2 →
      {u : Finset E | u ∈ K.aaB.faces ∧
        u.card = 3 ∧ e ⊆ u}.ncard = 2 := by
  unfold aaB
  exact K.rND _ _ hbound k9
theorem gRC :
    K.vertices ⊆ K.aaB.vertices := by
  intro p hp
  unfold aaB
  rw [K.e4d]
  exact ⟨⟨{p}, hp⟩, Finset.centroid_singleton ℝ id p⟩
variable [Qg E]
theorem q1F {p : E}
    (hp : {p} ∈ K.faces) (hconn : IsConnected (K.link p).space) :
    IsConnected (K.aaB.link p).space := by
  unfold aaB
  exact K.rNE _ _ hp hconn
theorem aa2c {p q : E}
    (hp : {p} ∈ K.faces) (hq : {q} ∈ K.faces) (hpq : p ≠ q) :
    (K.aaB.jZ p).space ∩
        (K.aaB.jZ q).space ⊆
      (K.aaB.link p).space ∩
        (K.aaB.link q).space := by
  unfold aaB
  exact K.ac28 _ _ hp hq hpq
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem q1E
    (K : SimplicialComplex ℝ E) [Fintype K.faces] (c : K.faces → E)
    (hc : ∀ s : K.faces, ∃ w : E → ℝ, (∀ v ∈ s.val, 0 < w v) ∧
      (∑ v ∈ s.val, w v) = 1 ∧ (∑ v ∈ s.val, w v • v) = c s)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space) (s : K.faces) :
    ((K.aK3 c hc).link (c s)).lJ.pZ.Connected := by
  classical
  have hbound (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hsne := K.nonempty_of_mem_faces s.property
  have hcases : s.val.card = 1 ∨ s.val.card = 2 ∨ s.val.card = 3 := by
    have hpos := hsne.card_pos
    have hle := hbound s.val s.property
    omega
  rcases hcases with af9 | u6 | adp
  · obtain ⟨v, hsv⟩ := Finset.card_eq_one.mp af9
    have hvK : {v} ∈ K.faces := hsv ▸ s.property
    have hcs : c s = v := by
      have he : s = ⟨{v}, hvK⟩ := Subtype.ext hsv
      rw [he]
      exact K.i43 c hc hvK
    rw [hcs]
    exact ((K.aK3 c hc).link v).bns
      (bGT (K.fxf c hc) v)
      (K.rNE c hc hvK (abz v hvK))
  · obtain ⟨v, hv⟩ := hsne
    let r : K.faces := ⟨{v}, K.down_closed s.property
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)⟩
    obtain ⟨t, ht, htc, hst⟩ := hpure s.val s.property
    let u : K.faces := ⟨t, ht⟩
    have hrs : r < s := by
      apply lt_iff_le_not_ge.mpr
      refine ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro h
      have hcard := Finset.card_le_card h
      change s.val.card ≤ ({v} : Finset E).card at hcard
      simp only [Finset.card_singleton] at hcard
      omega
    have hsu : s < u := by
      apply lt_iff_le_not_ge.mpr
      refine ⟨hst, ?_⟩
      intro h
      have hcard : t.card ≤ s.val.card := Finset.card_le_card h
      omega
    exact K.ac3e c hc r s u hrs hsu
  · have hmax (t : K.faces) (hst : s ≤ t) : t = s :=
      Subtype.ext (Finset.eq_of_subset_of_card_le hst
        (by simpa only [adp] using hbound t.val t.property)).symm
    apply ((K.aK3 c hc).link (c s)).bns
      (bGT (K.fxf c hc) (c s))
    rw [K.rNM c hc s hmax]
    exact (K.indep s.property).acYK adp.ge
theorem rGJ
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    (s : K.faces) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s.val : Set E))) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧ M.space = K.space ∧ p ∈ M.vertices ∧
      (∀ u ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ u ⊆ t) ∧
      (∀ u ∈ M.faces, u.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ u ⊆ t}.ncard = 2) ∧
      (M.link p).lJ.pZ.Connected ∧
      (s.val.card = 3 →
        (M.jZ p).space = convexHull ℝ (s.val : Set E) ∧
        (M.link p).space = intrinsicFrontier ℝ (convexHull ℝ (s.val : Set E))) := by
  classical
  let : Fintype K.faces := hK.fintype
  obtain ⟨c, hc, hcs⟩ := K.acXC s hp
  have hbound (t : Finset E) (ht : t ∈ K.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, huc, htu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq huc
  have hpM : p ∈ (K.aK3 c hc).vertices := by
    rw [← hcs, K.e4d c hc]
    exact mem_range_self s
  have hconn : ((K.aK3 c hc).link p).lJ.pZ.Connected := by
    rw [← hcs]
    exact K.q1E c hc hpure abz s
  refine ⟨K.aK3 c hc, K.fxf c hc,
    K.e4e c hc, hpM, K.rNC c hc hpure,
    K.rND c hc hbound k9, hconn, ?_⟩
  intro adp
  have hmax (t : K.faces) (hst : s ≤ t) : t = s :=
    Subtype.ext (Finset.eq_of_subset_of_card_le hst
      (by simpa only [adp] using hbound t.val t.property)).symm
  rw [← hcs]
  exact ⟨K.ac3l c hc s hmax,
    K.rNM c hc s hmax⟩
theorem ryY
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (k9 : ∀ s ∈ K.faces, s.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (abz : ∀ p ∈ K.vertices, IsConnected (K.link p).space)
    {p : E} (hp : p ∈ K.space) :
    ∃ M : SimplicialComplex ℝ E, M.faces.Finite ∧ M.space = K.space ∧ p ∈ M.vertices ∧
      (∀ u ∈ M.faces, ∃ t ∈ M.faces, t.card = 3 ∧ u ⊆ t) ∧
      (∀ u ∈ M.faces, u.card = 2 →
        {t : Finset E | t ∈ M.faces ∧ t.card = 3 ∧ u ⊆ t}.ncard = 2) ∧
      (M.link p).lJ.pZ.Connected := by
  obtain ⟨s, hs, hps⟩ := K.aYl hK hp
  obtain ⟨M, hM, hMK, hpM, b3d, cWH, i2r, _⟩ :=
    K.rGJ hK hpure k9 abz ⟨s, hs⟩ hps
  exact ⟨M, hM, hMK, hpM, b3d, cWH, i2r⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Polygon
variable {E : Type*} [Qa E] [Qb ℝ E] {n : ℕ}
theorem ac3i (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) (c : ℝ)
    (adi : P.boundary ℝ ⊆ K.space ∩ {x | A x = c})
    (hmarks : K.ge3 A c ∩ P.boundary ℝ ⊆ range P)
    (i : Fin (n + 3)) :
    ∃ s ∈ K.faces, s.card = 3 ∧
      AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) '' Ioo (0 : ℝ) 1 ⊆
        intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  let T := AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) '' Ioo (0 : ℝ) 1
  have hT : IsConnected T :=
    (isConnected_Ioo (show (0 : ℝ) < 1 from zero_lt_one)).image _
      AffineMap.lineMap_continuous.continuousOn
  have hTP : T ⊆ P.boundary ℝ := by
    rintro x ⟨r, hr, rfl⟩
    exact mem_iUnion.mpr ⟨i, r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
  apply K.acVG hK hpure A c hT
    (hTP.trans adi)
  apply disjoint_left.mpr
  rintro x ⟨r, hr, rfl⟩ hx
  exact P.kuV hP hinj (fun _ => r) hr
    (hmarks ⟨hx, hTP ⟨r, hr, rfl⟩⟩)
theorem abHy (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) (hA : InjOn A K.vertices) (c : ℝ)
    (adi : P.boundary ℝ ⊆ K.space ∩ {x | A x = c}) :
    ∃ (M : ℕ) (Q : Polygon E (M + 3)), Q.vH ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      range P ∪ (K.ge3 A c ∩ P.boundary ℝ) ⊆ range Q ∧
      ∀ i, ∃ s ∈ K.faces, s.card = 3 ∧
        AffineMap.lineMap (Q i) (Q (finRotate (M + 3) i)) '' Ioo (0 : ℝ) 1 ⊆
          intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
  have hF : (K.ge3 A c ∩ P.boundary ℝ).Finite :=
    (K.acLi hK A hA c).subset inter_subset_left
  obtain ⟨M, Q, hQ, hQi, hQP, alI⟩ :=
    P.ac3j hP hinj hF inter_subset_right
  have m4C : Q.boundary ℝ ⊆ K.space ∩ {x | A x = c} := by
    rw [hQP]
    exact adi
  have ac3k : K.ge3 A c ∩ Q.boundary ℝ ⊆ range Q := by
    intro x hx
    exact alI (Or.inr ⟨hx.1, hQP ▸ hx.2⟩)
  exact ⟨M, Q, hQ, hQi, hQP, alI,
    Q.ac3i hQ hQi K hK hpure A c m4C ac3k⟩
end Polygon
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qa E] [Qb ℝ E]
def bRc (W : aIv E) : Prop :=
  ∀ c : ℝ, W.aDx c ≠ 0 →
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)) (q : E),
      0 < m ∧
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      W.carrier ∩ {x | W.height x = c} = ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {q}) ∧
      (¬ Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))) ∧
      aJW (fun i => (P i).boundary ℝ) = W.aDx c ∧
      q ∈ closure ((W.carrier ∩ {x | W.height x = c}) \ {q}) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ β : ℝ, β ∈ Ioo 0 ε ∧ ∃ γ : ℝ, γ ∈ Ioo 0 ε ∧
          Nonempty (aml W.carrier
            (W.height - AffineMap.const ℝ E c) q β) ∧
          Nonempty (aml W.carrier
            (-(W.height - AffineMap.const ℝ E c)) q γ)
theorem bRc.bX7 {W : aIv E}
    (hW : W.bRc) (c : ℝ) : (W.bX7 c).bRc := by
  intro d hd
  obtain ⟨m, n, P, q, hm, hP, kL, hpair, ajQ, hcount, hacc, aMH⟩ :=
    hW (d + c) hd
  have adi : (W.bX7 c).carrier ∩ {x | (W.bX7 c).height x = d} =
      W.carrier ∩ {x | W.height x = d + c} := by
    ext x
    change (x ∈ W.carrier ∧ W.height x - c = d) ↔
      (x ∈ W.carrier ∧ W.height x = d + c)
    exact and_congr_right fun _ => sub_eq_iff_eq_add
  have ju : (W.bX7 c).height - AffineMap.const ℝ E d =
      W.height - AffineMap.const ℝ E (d + c) := by
    ext x
    change W.height x - c - d = W.height x - (d + c)
    ring
  refine ⟨m, n, P, q, hm, hP, adi.trans kL, hpair, ajQ,
    hcount, ?_, ?_⟩
  · rwa [adi]
  · intro ε hε
    simpa only [njL, ju] using aMH ε hε
theorem abRl (W : aIv E)
    {C : Set ℝ} (hC : C.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, δ ∈ Ioo 0 ε ∧
      ∀ c ∈ C ∪ Function.support W.aDx, c ≠ 0 → δ < |c| := by
  obtain ⟨δ, hδ, o8⟩ := (hC.union W.finite_support).eit
    (fun c : ℝ => |c|) hε
  exact ⟨δ, hδ, fun c hc hc0 => o8 c hc (abs_pos.mpr hc0)⟩
end Geometry.aIv
end
section
open Set
namespace Geometry.aml
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
theorem acTz (M : aml S A q β) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧
      K.space = S ∩ {x | A x ∈ Icc 0 β} := by
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := M.bG9.symm
  obtain ⟨K, hK, hKs⟩ := J.a8k
    M.b3I hJ M.cpW
  exact ⟨K, hK, hKs.trans (by rw [hJs, M.cpX, M.cover])⟩
theorem iZm (M : aml S A q β)
    {γ : ℝ} (hγ : 0 < γ) (hγβ : γ ≤ β) :
    ∃ N : aml S A q γ,
      N.upper = (fun x => min (M.upper x) γ) ∧
      N.collar = M.collar ∩ {x | A x ∈ Icc 0 γ} ∧
      N.residual = (M.residual ∩ {x | A x ∈ Icc 0 γ}) ∪
        (S ∩ {x | A x = γ}) := by
  let B : Set (E × ℝ) := {p | p.1 ∈ S ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (min (M.upper p.1) γ)}
  let T : Set E := M.collar ∩ {x | A x ∈ Icc 0 γ}
  let R : Set E := (M.residual ∩ {x | A x ∈ Icc 0 γ}) ∪
    (S ∩ {x | A x = γ})
  have hB : B ⊆ {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} := by
    intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans (min_le_left _ _)⟩
  have hT : T ⊆ M.collar := inter_subset_left
  have af3 (p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)}) :
      (p : E × ℝ) ∈ B ↔ (M.chart p : E) ∈ T := by
    constructor
    · intro hp
      refine ⟨(M.chart p).property, ?_⟩
      change A (M.chart p) ∈ Icc 0 γ
      rw [M.height p]
      exact ⟨hp.2.1, hp.2.2.trans (min_le_right _ _)⟩
    · intro hp
      refine ⟨p.property.1, p.property.2.1, le_min p.property.2.2 ?_⟩
      have h := hp.2.2
      rwa [M.height p] at h
  obtain ⟨_, ⟨J, hJ, hJs, _⟩, _⟩ := M.bG9.symm
  obtain ⟨JT, hJT, dKC⟩ := J.fs5 hJ A 0 γ
  have hJTT : JT.space = T := by rw [dKC, hJs]
  let C := M.chart.aqz hB hT af3
  have hC : C.f8 := M.bG9.eBy
    hB hT af3 JT hJT hJTT
  obtain ⟨K, hK, hKs⟩ := M.acTz
  obtain ⟨U, hU, hUs⟩ := K.co9 hK A γ
  have htop : U.space = S ∩ {x | A x = γ} := by
    rw [hUs, hKs]
    ext x
    constructor
    · exact fun hx => ⟨hx.1.1, hx.2⟩
    · intro hx
      refine ⟨⟨hx.1, ?_⟩, hx.2⟩
      change A x ∈ Icc 0 β
      rw [hx.2]
      exact ⟨hγ.le, hγβ⟩
  obtain ⟨V, hV, hVs⟩ := M.b3I.fs5
    M.cpW A 0 γ
  obtain ⟨W, hW, hWs⟩ := V.a8k U hV hU
  have hWR : W.space = R := by rw [hWs, hVs, M.cpX, htop]
  have hconst : fF (fun _ : E => γ) (S ∩ {x | A x = 0}) := by
    obtain ⟨L, hL, hLs, _⟩ := M.cE1
    exact ⟨L, hL, hLs, L.wY (ContinuousAffineMap.const ℝ E γ)⟩
  have j4 : fF (fun x => min (M.upper x) γ)
      (S ∩ {x | A x = 0}) := M.cE1.min hconst
  have rJ2 : M.collar ⊆ S :=
    subset_union_left.trans (M.cover.subset.trans inter_subset_left)
  have acTB : M.residual ⊆ S :=
    subset_union_right.trans (M.cover.subset.trans inter_subset_left)
  let N : aml S A q γ := {
    anr := hγ
    cWE := M.cWE
    cpV := M.cpV
    upper := fun x => min (M.upper x) γ
    collar := T
    residual := R
    b3I := W
    chart := C
    bG9 := hC
    cpW := hW
    cpX := hWR
    cover := by
      ext x
      constructor
      · rintro (hx | hx | hx)
        · exact ⟨rJ2 hx.1, hx.2⟩
        · exact ⟨acTB hx.1, hx.2⟩
        · refine ⟨hx.1, ?_⟩
          change A x ∈ Icc 0 γ
          rw [hx.2]
          exact ⟨hγ.le, le_rfl⟩
      · intro hx
        have ajL : x ∈ M.collar ∪ M.residual :=
          M.cover.symm.subset ⟨hx.1, hx.2.1, hx.2.2.trans hγβ⟩
        rcases ajL with hc | hr
        · exact Or.inl ⟨hc, hx.2⟩
        · exact Or.inr (Or.inl ⟨hr, hx.2⟩)
    cWF := by
      intro x hx
      rcases hx.1 with hr | ht
      · exact M.cWF ⟨hr.1, hx.2⟩
      · exact (ne_of_gt hγ (ht.2.symm.trans hx.2)).elim
    avx_contact := by
      intro p
      let kvd := (⟨p, hB p.property⟩ :
        {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
          p.2 ∈ Icc 0 (M.upper p.1)})
      have hval : (C p : E) = M.chart kvd := rfl
      have ju : A (C p) = (p : E × ℝ).2 := M.height kvd
      have hbound : (p : E × ℝ).2 ≤ min (M.upper (p : E × ℝ).1) γ :=
        p.property.2.2
      constructor
      · intro hp
        apply le_antisymm hbound
        rcases hp with hr | ht
        · have hu : (p : E × ℝ).2 = M.upper (p : E × ℝ).1 :=
            (M.avx_contact kvd).mp (hval ▸ hr.1)
          exact (min_le_left _ _).trans hu.symm.le
        · have ht' : (p : E × ℝ).2 = γ := ju.symm.trans ht.2
          exact (min_le_right _ _).trans ht'.symm.le
      · intro hp
        by_cases hu : M.upper (p : E × ℝ).1 ≤ γ
        · have hp' : (p : E × ℝ).2 = M.upper (p : E × ℝ).1 :=
            hp.trans (min_eq_left hu)
          exact Or.inl ⟨hval.symm ▸ (M.avx_contact kvd).mpr hp', (C p).property.2⟩
        · have hp' : (p : E × ℝ).2 = γ := hp.trans (min_eq_right (le_of_not_ge hu))
          exact Or.inr ⟨rJ2 (C p).property.1, ju.trans hp'⟩
    cE1 := j4
    bzr := fun x hx =>
      ⟨le_min (M.bzr x hx).1 hγ.le, min_le_right _ _⟩
    cpY := by rw [M.cpY, min_eq_left hγ.le]
    bVb := fun x hx hne => lt_min (M.bVb x hx hne) hγ
    height := fun p => M.height ⟨p, hB p.property⟩
    bottom := fun p => M.bottom ⟨p, hB p.property⟩
    du4 := by
      intro x hx
      refine ⟨M.du4 hx, ?_⟩
      change A x ∈ Icc 0 γ
      rw [hx.2]
      exact ⟨le_rfl, hγ.le⟩ }
  exact ⟨N, rfl, rfl, rfl⟩
end Geometry.aml
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.acSx {S S' : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    (abC : S ∩ {x | A x ∈ Icc 0 β} = S' ∩ {x | A x ∈ Icc 0 β}) :
    Nonempty (aml S' A q β) := by
  have hbase : S ∩ {x | A x = 0} = S' ∩ {x | A x = 0} := by
    have hzero (x : E) (hx : A x = 0) : A x ∈ Icc 0 β := by
      rw [hx]
      exact ⟨le_rfl, M.anr.le⟩
    ext x
    exact ⟨fun hx => ⟨(abC.subset ⟨hx.1, hzero x hx.2⟩).1, hx.2⟩,
      fun hx => ⟨(abC.symm.subset ⟨hx.1, hzero x hx.2⟩).1, hx.2⟩⟩
  have hdomain : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} =
      {p : E × ℝ | p.1 ∈ S' ∩ {x | A x = 0} ∧ p.2 ∈ Icc 0 (M.upper p.1)} := by
    rw [hbase]
  let C := (Homeomorph.setCongr hdomain.symm).trans
    (M.chart.trans (Homeomorph.setCongr rfl))
  exact ⟨{
    anr := M.anr
    cWE := (hbase.subset ⟨M.cWE, M.cpV⟩).1
    cpV := M.cpV
    upper := M.upper
    collar := M.collar
    residual := M.residual
    b3I := M.b3I
    chart := C
    bG9 := M.bG9.setCongr hdomain rfl
    cpW := M.cpW
    cpX := M.cpX
    cover := M.cover.trans abC
    cWF := M.cWF
    avx_contact := fun p => M.avx_contact ⟨p, hdomain.symm ▸ p.property⟩
    cE1 := hbase ▸ M.cE1
    bzr := fun x hx => M.bzr x (hbase.symm ▸ hx)
    cpY := M.cpY
    bVb := fun x hx => M.bVb x (hbase.symm ▸ hx)
    height := fun p => M.height ⟨p, hdomain.symm ▸ p.property⟩
    bottom := fun p => M.bottom ⟨p, hdomain.symm ▸ p.property⟩
    du4 := hbase.symm.subset.trans M.du4 }⟩
variable [FiniteDimensional ℝ E]
theorem aml.acSy {S s₀ s₁ : Set E}
    {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ} (M : aml S A q β)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hunion : s₀ ∪ s₁ = S)
    (hdisj : (S ∩ {x | A x ∈ Icc 0 β}) ∩ (s₀ ∩ s₁) = ∅)
    (hq : q ∈ s₀) (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hKs : K.space = s₀) :
    Nonempty (aml s₀ A q β) := by
  have hsS : s₀ ⊆ S := subset_union_left.trans hunion.subset
  have hT : M.collar ⊆ S ∩ {x | A x ∈ Icc 0 β} :=
    subset_union_left.trans M.cover.subset
  have j8 : M.collar ∩ (s₀ ∩ s₁) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ hx =>
      (hdisj.subset ⟨hT hx.1, hx.2⟩).elim)
  have hcover : M.collar ⊆ s₀ ∪ s₁ :=
    (hT.trans inter_subset_left).trans hunion.symm.subset
  have aiS := M.chart.acSz M.bottom hs₀ hs₁ hcover j8
  let B : Set (E × ℝ) := {p | p.1 ∈ s₀ ∩ {x | A x = 0} ∧
    p.2 ∈ Icc 0 (M.upper p.1)}
  have hB : B ⊆ {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)} := fun _ hx =>
    ⟨⟨hsS hx.1.1, hx.1.2⟩, hx.2⟩
  have af3 (p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
      p.2 ∈ Icc 0 (M.upper p.1)}) :
      (p : E × ℝ) ∈ B ↔ (M.chart p : E) ∈ M.collar ∩ s₀ := by
    constructor
    · exact fun hp => ⟨(M.chart p).property, (aiS p).1.mpr hp.1.1⟩
    · exact fun hp => ⟨⟨(aiS p).1.mp hp.2, p.property.1.2⟩, p.property.2⟩
  have cVf := M.bG9.symm
  obtain ⟨_, ⟨L, hL, hLT, _⟩, _⟩ := cVf
  obtain ⟨W, hW, hWs⟩ := L.a2f K hL hK
  have hWT : W.space = M.collar ∩ s₀ := by rw [hWs, hLT, hKs]
  let C := M.chart.aqz hB inter_subset_left af3
  have hC : C.f8 := M.bG9.eBy
    hB inter_subset_left af3 W hW hWT
  obtain ⟨J, hJ, hJs⟩ := M.b3I.a2f K
    M.cpW hK
  have hJR : J.space = M.residual ∩ s₀ := by rw [hJs, M.cpX, hKs]
  obtain ⟨Z, hZ, hZs⟩ := K.co9 hK A 0
  rw [hKs] at hZs
  have hZB : Z.space ⊆ S ∩ {x | A x = 0} :=
    hZs.subset.trans (inter_subset_inter_left _ hsS)
  have j4 : fF M.upper (s₀ ∩ {x | A x = 0}) :=
    hZs ▸ M.cE1.restrict Z hZ hZB
  refine ⟨{
    anr := M.anr
    cWE := hq
    cpV := M.cpV
    upper := M.upper
    collar := M.collar ∩ s₀
    residual := M.residual ∩ s₀
    b3I := J
    chart := C
    bG9 := hC
    cpW := hJ
    cpX := hJR
    cover := ?_
    cWF := fun _ hx => M.cWF ⟨hx.1.1, hx.2⟩
    avx_contact := ?_
    cE1 := j4
    bzr := fun x hx => M.bzr x ⟨hsS hx.1, hx.2⟩
    cpY := M.cpY
    bVb := fun x hx => M.bVb x ⟨hsS hx.1, hx.2⟩
    height := fun p => M.height ⟨p, hB p.property⟩
    bottom := fun p => M.bottom ⟨p, hB p.property⟩
    du4 := fun _ hx => ⟨M.du4 ⟨hsS hx.1, hx.2⟩, hx.1⟩ }⟩
  · calc
      (M.collar ∩ s₀) ∪ (M.residual ∩ s₀) = (M.collar ∪ M.residual) ∩ s₀ := by
        ext x
        simp only [mem_inter_iff, mem_union]
        tauto
      _ = s₀ ∩ {x | A x ∈ Icc 0 β} := by
        rw [M.cover]
        ext x
        exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨hsS hx.1, hx.2⟩, hx.1⟩⟩
  · intro p
    constructor
    · exact fun hp => (M.avx_contact ⟨p, hB p.property⟩).mp hp.1
    · exact fun hp => ⟨(M.avx_contact ⟨p, hB p.property⟩).mpr hp, (C p).property.2⟩
theorem aml.acSA
    {S s₀ s₁ d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (hunion : s₀ ∪ s₁ = S)
    (hq : q ∈ s₀) (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hKs : K.space = s₀)
    (L : E → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (j8 : s₀ ∩ s₁ ⊆ {x | L x = 0}) (hd : d ⊆ {x | L x = 0})
    (sW : ∀ x : E, A x ∈ Icc 0 β → δ ≤ |L x|)
    (H : E ≃ₜ E) (hfix : ∀ x, δ ≤ |L x| → H x = x) :
    (H '' (s₀ ∪ d)) ∩ {x | A x ∈ Icc 0 β} = s₀ ∩ {x | A x ∈ Icc 0 β} ∧
      Nonempty (aml (H '' (s₀ ∪ d)) A q β) := by
  have hnonzero (x : E) (hx : A x ∈ Icc 0 β) : L x ≠ 0 := by
    intro hz
    have h := sW x hx
    rw [hz, abs_zero] at h
    exact (not_le_of_gt hδ) h
  have hdisj : (S ∩ {x | A x ∈ Icc 0 β}) ∩ (s₀ ∩ s₁) = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun x hx => hnonzero x hx.1.2 (j8 hx.2))
  obtain ⟨M₀⟩ := M.acSy hs₀ hs₁ hunion hdisj hq K hK hKs
  have hdV : Disjoint d {x | A x ∈ Icc 0 β} :=
    disjoint_left.mpr (fun x hxd hx => hnonzero x hx (hd hxd))
  have heq := H.ku5
    (s := s₀) (fun x hx => hfix x (sW x hx)) hdV
  exact ⟨heq, M₀.acSx heq.symm⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.i3G
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) {x : E}
    (hx : x ∈ S ∩ {x | A x = 0}) (hxq : x ≠ q) :
    x ∈ closure (S ∩ {y | 0 < A y}) := by
  apply M.chart.kuy M.height M.bottom hx
    (M.bVb x hx hxq)
  intro p _ _
  exact (M.cover.subset (Or.inl (M.chart p).property)).1
end Geometry
end
section
open Set Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
noncomputable def b75 :
    Qc (ℝ × ℝ) (Qp p × Qp p) :=
  let A := ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (p / 2, p / 2)
  A.toHomeomorph.toOpenPartialHomeomorph.trans
    ((openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0))
theorem gXi (x : ℝ × ℝ) :
    b75 p x =
      (((p / 2 + x.1 : ℝ) : Qp p), ((p / 2 + x.2 : ℝ) : Qp p)) := rfl
theorem fxQ :
    (b75 p).source = {x | ‖x‖ < p / 2} := by
  ext x
  change (x ∈ univ ∧
    (p / 2 + x.1 ∈ Ioo 0 (0 + p) ∧ p / 2 + x.2 ∈ Ioo 0 (0 + p))) ↔ ‖x‖ < p / 2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt]
  simp only [mem_univ, true_and, mem_Ioo, zero_add]
  constructor
  · rintro ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
theorem acZQ :
    (b75 p).target = {z | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
  ext z
  change (((z.1 ≠ ((0 : ℝ) : Qp p)) ∧ (z.2 ≠ ((0 : ℝ) : Qp p))) ∧ True) ↔
    (z.1 ≠ 0 ∧ z.2 ≠ 0)
  simp
theorem abOs (a b : ℝ) :
    ((openPartialHomeomorphCoe p a).prod (openPartialHomeomorphCoe p b)).trans
      (b75 p).symm ∈ jz (ℝ × ℝ) := by
  let A := ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (p / 2, p / 2)
  have hA : A.symm.toHomeomorph.toOpenPartialHomeomorph ∈
      jz (ℝ × ℝ) :=
    ⟨adV A.symm.toContinuousAffineMap isOpen_univ,
      adV A.toContinuousAffineMap isOpen_univ⟩
  change ((openPartialHomeomorphCoe p a).prod (openPartialHomeomorphCoe p b)).trans
    (((openPartialHomeomorphCoe p 0).prod (openPartialHomeomorphCoe p 0)).symm.trans
      A.symm.toHomeomorph.toOpenPartialHomeomorph) ∈ jz (ℝ × ℝ)
  rw [← OpenPartialHomeomorph.trans_assoc, OpenPartialHomeomorph.prod_symm,
    OpenPartialHomeomorph.prod_trans]
  exact (jz (ℝ × ℝ)).trans
    (fv5 _ _
      (gfD p a 0)
      (gfD p b 0)) hA
end AddCircle
end
section
open Set Filter
open scoped Topology ContDiff
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem acHK (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces,
      t ⊆ u ∧ u.card = Module.finrank ℝ F + 1)
    {s : Finset E} (hs : s ∈ K.faces)
    (hpair : ∀ t ∈ K.faces, s ⊆ t → t.card = Module.finrank ℝ F →
      K.d0U (Module.finrank ℝ F) t)
    (a : K.space) (ha : (a : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (Q : E → E →L[ℝ] F) (hQ : Qu ℝ ∞ Q (a : E))
    (J : F →L[ℝ] E) (hJ : Function.RightInverse J (Q a))
    (adx : (Q a).ker.aHD (K.ags s).space)
    {V : Set K.space} (hV : V ∈ 𝓝 a) :
    ∃ e : Qc K.space F, a ∈ e.source ∧
      e.source ⊆ (Subtype.val ⁻¹' (K.ags s).space) ∩ V ∧
      ∀ x ∈ e.source, e x = Q x ((x : E) - a) := by
  let S : Set K.space := Subtype.val ⁻¹' (K.ags s).space
  have hS : S ∈ 𝓝 a := K.dto hfinite hs a ha
  obtain ⟨L, hL⟩ := (Q a).acH2 J hJ adx
  have hsub : (K.ags s).space ⊆ K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    exact convexHull_subset_space ht.1 hxt
  have himage : (fun x : K.space => Q a x) '' S = Q a '' (K.ags s).space := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have hinterior : Q a a ∈ interior ((fun x : K.space => Q a x) '' S) := by
    rw [himage]
    exact K.ac0a hfinite hpure hs hpair ha (Q a)
      (adx.injOn (Q a) rfl)
  exact hQ.acPl.ac0b
    hS (fun x hx y hy => hL x hx y hy) hinterior hV
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F G X Y Z ι κ nu : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
  [Qe X] [Qe Y] [Qe Z]
def cFs (Q : Qc E X) (R : Qc F Y)
    (f : X → Y) (U : Set X) : Set E :=
  (Q.source ∩ Q ⁻¹' U) ∩ (f ∘ Q) ⁻¹' R.target
omit [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qb ℝ F] [FiniteDimensional ℝ F] in
theorem eE6
    (Q : Qc E X) (R : Qc F Y)
    (f : X → Y) (U : Set X) (hU : IsOpen U) (hf : Qn f U) :
    IsOpen (cFs Q R f U) := by
  have hbase : IsOpen (Q.source ∩ Q ⁻¹' U) :=
    Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source hU
  have hcomp : Qn (f ∘ Q) (Q.source ∩ Q ⁻¹' U) :=
    hf.comp (Q.continuousOn_toFun.mono inter_subset_left) (fun _ hx => hx.2)
  exact hcomp.isOpen_inter_preimage hbase R.open_target
structure aCq (Q : ι → Qc E X)
    (R : κ → Qc F Y) (f : X → Y) (U : Set X) : Prop where
  isOpen : IsOpen U
  continuousOn : Qn f U
  coordinates : ∀ i j, k7 ((R j).symm ∘ f ∘ Q i)
    (cFs (Q i) (R j) f U)
namespace aCq
variable {Q : ι → Qc E X}
  {R : κ → Qc F Y} {S : nu → Qc G Z}
  {f f' : X → Y} {g : Y → Z} {U U' : Set X} {V : Set Y}
omit [FiniteDimensional ℝ F] in
theorem mono (hf : aCq Q R f U) (hU' : IsOpen U') (hsub : U' ⊆ U) :
    aCq Q R f U' where
  isOpen := hU'
  continuousOn := hf.continuousOn.mono hsub
  coordinates i j := (hf.coordinates i j).mono
    (eE6 (Q i) (R j) f U' hU' (hf.continuousOn.mono hsub))
      (fun _ hx => ⟨⟨hx.1.1, hsub hx.1.2⟩, hx.2⟩)
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem congr (hf : aCq Q R f U) (heq : EqOn f f' U) :
    aCq Q R f' U := by
  refine ⟨hf.isOpen, hf.continuousOn.congr heq.symm, ?_⟩
  intro i j
  have hdom : cFs (Q i) (R j) f' U = cFs (Q i) (R j) f U := by
    ext x
    constructor <;> intro hx
    · refine ⟨hx.1, ?_⟩
      change f (Q i x) ∈ (R j).target
      rw [heq hx.1.2]
      exact hx.2
    · refine ⟨hx.1, ?_⟩
      change f' (Q i x) ∈ (R j).target
      rw [← heq hx.1.2]
      exact hx.2
  rw [hdom]
  apply (hf.coordinates i j).congr
  intro x hx
  exact congrArg (R j).symm (heq hx.1.2)
omit [FiniteDimensional ℝ G] in
theorem comp (hg : aCq R S g V) (hf : aCq Q R f U)
    (hcover : ∀ y : Y, ∃ j, y ∈ (R j).target) :
    aCq Q S (g ∘ f) (U ∩ f ⁻¹' V) := by
  have hUV : IsOpen (U ∩ f ⁻¹' V) :=
    hf.continuousOn.isOpen_inter_preimage hf.isOpen hg.isOpen
  have hcont : Qn (g ∘ f) (U ∩ f ⁻¹' V) :=
    hg.continuousOn.comp (hf.continuousOn.mono inter_subset_left) (fun _ hx => hx.2)
  refine ⟨hUV, hcont, ?_⟩
  intro i k
  let D := cFs (Q i) (S k) (g ∘ f) (U ∩ f ⁻¹' V)
  have hD : IsOpen D := eE6 (Q i) (S k) (g ∘ f) _ hUV hcont
  apply k7.locality
  intro x hx
  obtain ⟨j, hxj⟩ := hcover (f (Q i x))
  let W := cFs (Q i) (R j) f U
  have hW : IsOpen W := eE6 (Q i) (R j) f U hf.isOpen hf.continuousOn
  refine ⟨W, ⟨⟨hx.1.1, hx.1.2.1⟩, hxj⟩, ?_⟩
  have hsub : D ∩ W ⊆ cFs (Q i) (R j) f U ∩
      ((R j).symm ∘ f ∘ Q i) ⁻¹' cFs (R j) (S k) g V := by
    intro y hy
    have hcancel : R j ((R j).symm (f (Q i y))) = f (Q i y) :=
      (R j).right_inv hy.2.2
    refine ⟨hy.2, ⟨⟨(R j).map_target hy.2.2, ?_⟩, ?_⟩⟩
    · change R j ((R j).symm (f (Q i y))) ∈ V
      rw [hcancel]
      exact hy.1.1.2.2
    · change g (R j ((R j).symm (f (Q i y)))) ∈ (S k).target
      rw [hcancel]
      exact hy.1.2
  apply (((hg.coordinates j k).comp (hf.coordinates i j)).mono (hD.inter hW) hsub).congr
  intro y hy
  change (S k).symm (g (R j ((R j).symm (f (Q i y))))) =
    (S k).symm (g (f (Q i y)))
  exact congrArg (fun z => (S k).symm (g z)) ((R j).right_inv hy.2.2)
omit [FiniteDimensional ℝ G] in
theorem comp_mapsTo (hg : aCq R S g V) (hf : aCq Q R f U)
    (hcover : ∀ y : Y, ∃ j, y ∈ (R j).target) (hmap : MapsTo f U V) :
    aCq Q S (g ∘ f) U :=
  (hg.comp hf hcover).mono hf.isOpen (fun _ hx => ⟨hx, hmap hx⟩)
end aCq
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
theorem abBj
    {E F ι κ : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
    [FiniteDimensional ℝ F] [Finite ι] [Finite κ]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : ι → SimplicialComplex ℝ E) (hJ : ∀ i, (J i).faces.Finite)
    (hJK : ∀ i, (J i).space ⊆ K.space)
    (f : ι → E → F) (hf : ∀ i, fF (f i) (J i).space)
    (P : κ → SimplicialComplex ℝ E) (hP : ∀ j, (P j).faces.Finite)
    (hPK : ∀ j, (P j).space ⊆ K.space) :
    ∃ (R : SimplicialComplex ℝ E) (L : ι → SimplicialComplex ℝ E)
      (Q : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ i, L i ≤ R ∧ (L i).space = (J i).space ∧
        (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L i).vertices) → s ∈ (L i).faces) ∧
        (L i).n9 (f i)) ∧
      ∀ j, Q j ≤ R ∧ (Q j).space = (P j).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (Q j).vertices) → s ∈ (Q j).faces := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose g hg hgf _ _ using fun i =>
    (hf i).ds8 K hK (hJK i) isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTK, hgT⟩ := fF.f6J K hK hg
  obtain ⟨S, hS, hSK, hST⟩ := K.dgp T hK hT hTK.symm
  let M : Sum ι κ → SimplicialComplex ℝ E := Sum.elim J P
  have hM (a : Sum ι κ) : (M a).faces.Finite := by
    cases a with
    | inl i => exact hJ i
    | inr j => exact hP j
  have hMS (a : Sum ι κ) : (M a).space ⊆ S.space := by
    rw [hSK.aaN]
    cases a with
    | inl i => exact hJK i
    | inr j => exact hPK j
  obtain ⟨R, L, hR, hRS, hL⟩ :=
    S.b27 hS M hM hMS
  have hgR (i : ι) : R.n9 (g i) :=
    ((hRS.trans hST).a50 hgT).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  refine ⟨R, fun i => L (.inl i), fun j => L (.inr j), hR, hRS.trans hSK, ?_,
    fun j => hL (.inr j)⟩
  intro i
  refine ⟨(hL (.inl i)).1, (hL (.inl i)).2.1, (hL (.inl i)).2.2, ?_⟩
  have hlocal : (L (.inl i)).n9 (g i) :=
    fun s hs => hgR i s ((hL (.inl i)).1 hs)
  apply hlocal.congr
  intro x hx
  exact hgf i ((hL (.inl i)).2.1.subset hx)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E] [Qg E]
  [Qe F]
theorem qQy (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) {p : E} (hp : {p} ∈ K.faces)
    (e : Qc K.space F) (f : E → F)
    (hsource : ∀ y : K.space, (y : E) ∈ (K.ags {p}).space → y ∈ e.source)
    (he : ∀ y : K.space, (y : E) ∈ (K.ags {p}).space → e y = f y) :
    InjOn f (K.ags {p}).space ∧
      f p ∈ interior (f '' (K.ags {p}).space) := by
  have hsub : (K.ags {p}).space ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact convexHull_subset_space hs.1 hxs
  have hpK : p ∈ K.space := convexHull_subset_space hp (by simp)
  let a : K.space := ⟨p, hpK⟩
  let S : Set K.space := Subtype.val ⁻¹' (K.ags {p}).space
  have hS : S ∈ 𝓝 a := K.dto hfinite hp a (by
    simp [a, intrinsicInterior_singleton])
  have haS : (a : E) ∈ (K.ags {p}).space :=
    (show a ∈ S from mem_of_mem_nhds hS)
  have himage : e '' S = f '' (K.ags {p}).space := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, (he y hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hsub hy⟩, hy, he ⟨y, hsub hy⟩ hy⟩
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hexy : e ⟨x, hsub hx⟩ = e ⟨y, hsub hy⟩ := by
      rw [he _ hx, he _ hy]
      exact hxy
    exact congrArg Subtype.val (e.injOn (hsource _ hx) (hsource _ hy) hexy)
  · apply mem_interior_iff_mem_nhds.mpr
    have hn := e.image_mem_nhds (hsource a haS) hS
    rwa [himage, he a haS] at hn
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem b3e [Qg E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {q : E} (hq : q ∈ K.vertices) :
    ∃ η : ℝ, 0 < η ∧ K.space ∩ Metric.ball q η ⊆ (K.jZ q).space := by
  let a : K.space := ⟨q, K.vertices_subset_space hq⟩
  have ac6 : K.ags {q} = K.jZ q := by
    ext s
    change (s ∈ K.faces ∧ {q} ∪ s ∈ K.faces) ↔
      (s ∈ K.faces ∧ insert q s ∈ K.faces)
    rw [Finset.singleton_union]
  have hnh : (Subtype.val ⁻¹' (K.jZ q).space : Set K.space) ∈ 𝓝 a := by
    rw [← ac6]
    apply K.dto hK hq a
    simp [a, intrinsicInterior_singleton]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnh
  refine ⟨η, hη, fun x hx => ?_⟩
  exact hball (show (⟨x, hx.1⟩ : K.space) ∈ Metric.ball a η from hx.2)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.rHr
    {S s b k d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hs : s ⊆ S) (hqs : q ∈ s)
    (hB : S ∩ {x | A x = 0} = b ∪ k) (hbd : b ⊆ d)
    (hdK : d ∩ k ⊆ {q}) (hqd : q ∉ d) :
    (((s ∪ d) ∩ {x | A x = 0}) \ d) = (k ∩ s) ∪ {q} := by
  have hkB : k ⊆ S ∩ {x | A x = 0} := subset_union_right.trans hB.symm.subset
  have hqk : q ∈ k :=
    (hB.subset ⟨M.cWE, M.cpV⟩).resolve_left (fun hb => hqd (hbd hb))
  have hdisj : Disjoint d k := by
    apply disjoint_left.mpr
    intro x hxd hxk
    have hxq : x = q := hdK ⟨hxd, hxk⟩
    exact hqd (hxq ▸ hxd)
  calc
    (((s ∪ d) ∩ {x | A x = 0}) \ d) = k ∩ s := by
      ext x
      constructor
      · rintro ⟨⟨hx | hx, hz⟩, hnd⟩
        · exact ⟨(hB.subset ⟨hs hx, hz⟩).resolve_left (fun hb => hnd (hbd hb)), hx⟩
        · exact (hnd hx).elim
      · exact fun hx => ⟨⟨Or.inl hx.2, (hkB hx.1).2⟩,
          fun hxd => disjoint_left.mp hdisj hxd hx.1⟩
    _ = (k ∩ s) ∪ {q} := by
      have hqks : ({q} : Set E) ⊆ k ∩ s := singleton_subset_iff.mpr ⟨hqk, hqs⟩
      exact (union_eq_left.mpr hqks).symm
end Geometry
end
section
open Set Geometry
namespace Homeomorph
variable {V E : Type*}
  [Qa V] [Qb ℝ V] [FiniteDimensional ℝ V]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem f8.niX
    {S q : Set V} {T₀ T₁ R : Set E} {L₀ : S ≃ₜ T₀} (hL₀ : L₀.f8)
    {L₁ : S ≃ₜ T₁} (hL₁ : L₁.f8)
    (aWG : ∀ x : S, (L₀ x : E) ∈ R ↔ (x : V) ∈ q)
    (a4L : ∀ x : S, (L₁ x : E) ∈ R ↔ (x : V) ∈ q)
    (kS : ∀ x : S, (x : V) ∈ q → (L₀ x : E) = L₁ x)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R)
    (A : E → ℝ) (ju : ∀ x : S, A (L₁ x) = A (L₀ x)) :
    ∃ F : (T₀ ∪ R : Set E) ≃ₜ (T₁ ∪ R : Set E), F.f8 ∧
      (∀ x : (T₀ ∪ R : Set E), A (F x) = A x) ∧
      (∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
      (∀ x : S, (F ⟨L₀ x, Or.inl (L₀ x).property⟩ : E) = L₁ x) ∧
      (∀ x : (T₀ ∪ R : Set E), (x : E) ∈ T₀ ↔ (F x : E) ∈ T₁) ∧
      ∀ x : (T₀ ∪ R : Set E), (x : E) ∈ R ↔ (F x : E) ∈ R := by
  obtain ⟨F, hF, hFR, hFC, hF₀, e5H⟩ :=
    hL₀.kt6 hL₁ aWG a4L
      kS J hJ hJR
  refine ⟨F, hF, ?_, hFR, hFC, hF₀, e5H⟩
  intro x
  rcases x.property with hx | hx
  · let p := L₀.symm ⟨x, hx⟩
    have hp : (L₀ p : E) = x := congrArg Subtype.val (L₀.apply_symm_apply _)
    have hxp : (⟨L₀ p, Or.inl (L₀ p).property⟩ : (T₀ ∪ R : Set E)) = x :=
      Subtype.ext hp
    have hFx : (F x : E) = L₁ p := hxp ▸ hFC p
    exact (congrArg A hFx).trans ((ju p).trans (congrArg A hp))
  · exact congrArg A (hFR ⟨x, hx⟩)
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.acKx
    {S s s' b k d TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs : IsClosed s) (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (hinter : s ∩ s' ⊆ b) (hB : S ∩ {x | A x = 0} = b ∪ k)
    (ayF : b ∩ k ⊆ {q}) (hqs : q ∈ s)
    (hcap : d ∩ S = b)
    (aeG : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).1 ∈ b → (M.chart p : E) ∈ s)
    (hTX : TX ⊆ M.collar) (hTY : TY ⊆ M.collar)
    (hX : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ (k ∩ s) ∪ {q})
    (hY : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TY ↔ (p : E × ℝ).1 ∈ b) :
    TX ⊆ s ∧ TY ⊆ s ∧ M.collar ∩ s = TX ∪ TY ∧
      TX ∩ TY ⊆ {q} ∧ d ∩ TX ⊆ {q} ∧
      TX ∩ ((M.residual ∩ s) ∪ (TY ∪ d)) = TX ∩ M.residual := by
  have hTS : M.collar ⊆ S :=
    (subset_union_left.trans M.cover.subset).trans inter_subset_left
  have aDA : b ⊆ {x | A x = 0} :=
    (subset_union_left.trans hB.symm.subset).trans inter_subset_right
  have jxz := M.chart.fy7 M.height M.bottom hs hs'
    (hTS.trans hunion.symm.subset) hinter aDA
  have hXs : TX ⊆ s := by
    intro x hx
    let p := M.chart.symm ⟨x, hTX hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    rcases (hX p).mp (hp.symm ▸ hx) with hpk | hpq
    · by_cases hpb : (p : E × ℝ).1 ∈ b
      · exact hp ▸ aeG p hpb
      · exact hp ▸ (jxz p hpb).1.mpr hpk.2
    · have hxq : x = q := hp.symm.trans (M.i3T p hpq)
      exact hxq.symm ▸ hqs
  have hYs : TY ⊆ s := by
    intro x hx
    let p := M.chart.symm ⟨x, hTY hx⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    exact hp ▸ aeG p ((hY p).mp (hp.symm ▸ hx))
  have hXY : TX ∩ TY ⊆ {q} := by
    intro x hx
    let p := M.chart.symm ⟨x, hTX hx.1⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have hpb := (hY p).mp (hp.symm ▸ hx.2)
    have hpq : (p : E × ℝ).1 = q := by
      rcases (hX p).mp (hp.symm ▸ hx.1) with hpk | hpq
      · exact ayF ⟨hpb, hpk.1⟩
      · exact hpq
    exact hp.symm.trans (M.i3T p hpq)
  have hdX : d ∩ TX ⊆ {q} := by
    intro x hx
    have hxb : x ∈ b := hcap.subset ⟨hx.1, hTS (hTX hx.2)⟩
    let p := M.chart.symm ⟨x, hTX hx.2⟩
    have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
    have hz : (p : E × ℝ).2 = 0 :=
      (M.height p).symm.trans ((congrArg A hp).trans (aDA hxb))
    have hpx : (p : E × ℝ).1 = x := (M.bottom p hz).symm.trans hp
    rcases (hX p).mp (hp.symm ▸ hx.2) with hpk | hpq
    · exact ayF ⟨hxb, hpx ▸ hpk.1⟩
    · exact hpx.symm.trans hpq
  refine ⟨hXs, hYs, ?_, hXY, hdX, ?_⟩
  · ext x
    constructor
    · intro hx
      let p := M.chart.symm ⟨x, hx.1⟩
      have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
      by_cases hpb : (p : E × ℝ).1 ∈ b
      · exact Or.inr (hp ▸ (hY p).mpr hpb)
      · have hpk : (p : E × ℝ).1 ∈ k := (hB.subset p.property.1).resolve_left hpb
        have hps : (p : E × ℝ).1 ∈ s := (jxz p hpb).1.mp (hp.symm ▸ hx.2)
        exact Or.inl (hp ▸ (hX p).mpr (Or.inl ⟨hpk, hps⟩))
    · exact fun hx => hx.elim (fun h => ⟨hTX h, hXs h⟩) (fun h => ⟨hTY h, hYs h⟩)
  · ext x
    constructor
    · rintro ⟨hx, hxR | hxT | hxd⟩
      · exact ⟨hx, hxR.1⟩
      · exact ⟨hx, (hXY ⟨hx, hxT⟩ : x = q).symm ▸ M.rGP⟩
      · exact ⟨hx, (hdX ⟨hxd, hx⟩ : x = q).symm ▸ M.rGP⟩
    · exact fun hx => ⟨hx.1, Or.inl ⟨hx.2, hXs hx.1⟩⟩
end Geometry
end
section
open Set
namespace ContinuousLinearEquiv
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qa G] [Qb ℝ G]
theorem acPd (e : E ≃L[ℝ] G)
    (Q : E →L[ℝ] F) (p : E) {S : Set E} {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ (fun z => e (z - p)) '' S,
      ∀ y ∈ (fun z => e (z - p)) '' S,
        c * ‖x - y‖ ≤ ‖Q (e.symm x) - Q (e.symm y)‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∀ y ∈ S, d * ‖x - y‖ ≤ ‖Q x - Q y‖ := by
  let k : ℝ := ‖e.symm.toContinuousLinearMap‖
  have hk : 0 ≤ k := norm_nonneg _
  have hden : 0 < k + 1 := by linarith
  refine ⟨c / (k + 1), div_pos hc hden, fun x hx y hy => ?_⟩
  have h := hb _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
  have jU : e (x - p) - e (y - p) = e (x - y) := by
    rw [← map_sub, sub_sub_sub_cancel_right]
  have hout : Q (x - p) - Q (y - p) = Q x - Q y := by
    rw [Q.map_sub, Q.map_sub]
    abel
  rw [jU, e.symm_apply_apply, e.symm_apply_apply, hout] at h
  have hinv : ‖x - y‖ ≤ k * ‖e (x - y)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
      e.symm.toContinuousLinearMap.le_opNorm (e (x - y))
  have hi := mul_le_mul_of_nonneg_left hinv hc.le
  have ho := mul_le_mul_of_nonneg_left h hk
  calc
    c / (k + 1) * ‖x - y‖ = (c * ‖x - y‖) / (k + 1) := by ring
    _ ≤ ‖Q x - Q y‖ := by
      apply (div_le_iff₀ hden).mpr
      nlinarith only [hi, ho, norm_nonneg (Q x - Q y)]
end ContinuousLinearEquiv
end
section
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace Geometry.aLx
variable {X Y E F : Type*} [Qa X] [Qb ℝ X]
  [FiniteDimensional ℝ X] [Qa Y] [Qb ℝ Y]
  [FiniteDimensional ℝ Y] [Qa E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qm ℝ F]
  [FiniteDimensional ℝ F]
theorem a9G.acHT
    {P : E → aLx E} {U : Set E} (hP : a9G P U)
    (hU : IsOpen U) (a : F →ᴬ[ℝ] E) (b : (X × Y) ≃L[ℝ] F)
    (hJ : Function.Injective a.contLinear)
    {C : Set X} (hC : Qh C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (fq : (fun x => a (b (x, 0))) '' frontier C ⊆ U)
    (hdim : ∀ x ∈ U,
      Module.finrank ℝ (P x).subspace + Module.finrank ℝ F = Module.finrank ℝ E)
    (A : Set E)
    (hdisjoint : ∀ L : Submodule ℝ E, L.aHD A → Disjoint a.contLinear.range L)
    [Qr {Q : E →L[ℝ] F // Function.RightInverse a.contLinear Q ∧
      Q.ker.aHD A}]
    (adx : ∀ x ∈ frontier C, (P (a (b (x, 0)))).subspace.aHD A) :
    ∃ V : Set E, IsOpen V ∧ (fun x => a (b (x, 0))) '' C ⊆ V ∧
      ∃ R : E → aLx E, a9G R V ∧
        (∀ y ∈ V, Module.finrank ℝ (R y).subspace + Module.finrank ℝ F =
          Module.finrank ℝ E ∧ (R y).subspace.aHD A) ∧
        P =ᶠ[𝓝ˢ ((fun x => a (b (x, 0))) '' frontier C)] R := by
  let c : X → E := fun x => a (b (x, 0))
  let S := c '' frontier C
  obtain ⟨V, hV, hSV, _, G, hG, hspec, aSm⟩ :=
    hP.rFj hU fq a.contLinear hJ hdim A hdisjoint
      (by rintro _ ⟨x, hx, rfl⟩; exact adx x hx)
  have cW : Qh (frontier C) :=
    hC.of_isClosed_subset isClosed_frontier hC.isClosed.frontier_subset
  obtain ⟨r, hr, hthick⟩ :=
    (a.continuous.comp b.continuous).kgF cW hV
      (fun x hx => hSV ⟨x, hx, rfl⟩)
  have cQ : ({0} : Set Y) ⊆ interior (Metric.closedBall (0 : Y) r) := by
    apply singleton_subset_iff.mpr
    exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds (0 : Y) hr)
  obtain ⟨Q0⟩ : Nonempty {Q : E →L[ℝ] F // Function.RightInverse a.contLinear Q ∧
      Q.ker.aHD A} := inferInstance
  obtain ⟨W, hW, hCW, q, hq, hqn, hql, hGq⟩ :=
    a.acHW b Q0.val Q0.property.1 hC hc hi
      (isCompact_closedBall (0 : Y) r) isCompact_singleton cQ hV hG
      (fun y hy => (hspec y hy).1) aSm
      (by rintro _ ⟨z, hz, rfl⟩; exact hthick hz) A
      (fun z hz => (hspec _ (hthick hz)).2.2)
  let R : E → aLx E := fun y => ⟨(q y).ker⟩
  have bTD (y : E) (hy : y ∈ W) : Function.Surjective (q y) :=
    fun v => ⟨a.contLinear v, (hqn y hy).1 v⟩
  have hR : a9G R W := a9G.acH3 hq bTD hql
  have hSsub : S ⊆ (a ∘ b) '' (frontier C ×ˢ ({0} : Set Y)) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, mem_singleton 0⟩, rfl⟩
  have hGqS : G =ᶠ[𝓝ˢ S] q := hGq.filter_mono (nhdsSet_mono hSsub)
  refine ⟨W, hW, ?_, R, hR, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hCW ⟨(x, 0), ⟨hx, mem_singleton 0⟩, rfl⟩
  · intro y hy
    refine ⟨?_, (hqn y hy).2⟩
    have acOv := (q y).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (bTD y hy), finrank_top] at acOv
    change Module.finrank ℝ (q y).ker + Module.finrank ℝ F = Module.finrank ℝ E
    omega
  · filter_upwards [hGqS, hV.mem_nhdsSet.mpr hSV] with y hyq hyV
    apply aLx.ext
    change (P y).subspace = (q y).ker
    rw [← (hspec y hyV).2.1, hyq]
end Geometry.aLx
end
section
open Set Geometry
open scoped NNReal
namespace Geometry
theorem fF.max {E : Type*}
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {S : Set E} (hf : fF f S)
    (hg : fF g S) :
    fF (fun x => max (f x) (g x)) S := by
  apply (hf.add (hg.sub hf).cdm).congr
  intro x _
  change f x + Max.max 0 (g x - f x) = Max.max (f x) (g x)
  by_cases h : f x ≤ g x
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith)]
    ring
end Geometry
namespace gZ3
noncomputable def margin (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (R - ‖z‖)
noncomputable def dKB (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  max (-margin R z) (min z.2 (margin R z))
theorem acOC (R : ℝ) : Qv 1 (margin R) := by
  have h : Qv 1 (fun z : ℝ × ℝ => R - ‖z‖) := by
    simpa using (LipschitzWith.const R).sub
      (lipschitzWith_one_norm : Qv 1 (norm : (ℝ × ℝ) → ℝ))
  exact h.const_max 0
theorem acOD (R : ℝ) :
    Qv 1 (dKB R) := by
  have h := acOC R
  change Qv 1 (fun z => max (-margin R z) (min z.2 (margin R z)))
  simpa only [Pi.neg_apply, max_self] using h.neg.max (LipschitzWith.prod_snd.min h)
theorem acOE {R : ℝ} {z : ℝ × ℝ} (hz : R ≤ ‖z‖) :
    dKB R z = 0 := by
  have hw : margin R z = 0 := max_eq_left (sub_nonpos.mpr hz)
  simp only [dKB, hw, neg_zero]
  exact max_eq_left (min_le_right _ _)
theorem acOF {R : ℝ} {z : ℝ × ℝ} (hz : 2 * ‖z‖ ≤ R) :
    dKB R z = z.2 := by
  have hy : |z.2| ≤ ‖z‖ := norm_snd_le z
  have hw : |z.2| ≤ margin R z := by
    exact (show |z.2| ≤ R - ‖z‖ by linarith).trans (le_max_right _ _)
  rw [dKB, min_eq_left (le_abs_self z.2 |>.trans hw),
    max_eq_right (by linarith [(abs_le.mp hw).1])]
theorem acOG (R : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    fF (dKB R) K.space := by
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
  let b := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap
  have ha := (K.wY a).afb hK
  have hb := (K.wY b).afb hK
  have hna := (K.wY (-a)).afb hK
  have hnb := (K.wY (-b)).afb hK
  have hnorm : fF (norm : (ℝ × ℝ) → ℝ) K.space := by
    apply ((ha.max hna).max (hb.max hnb)).congr
    intro z _
    change max (max z.1 (-z.1)) (max z.2 (-z.2)) = ‖z‖
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_eq_max_neg]
  have hR := (K.wY
    (ContinuousAffineMap.const ℝ (ℝ × ℝ) R)).afb hK
  have hw : fF (margin R) K.space := (hR.sub hnorm).cdm
  have hnw : fF (fun z => -margin R z) K.space := by
    exact (hw.postcomp (-ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact hnw.max (hb.min hw)
noncomputable def i4j (R c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + c * dKB R z, z.2)
theorem acOH (R c : ℝ)
    (K : SimplicialComplex ℝ (ℝ × ℝ)) (hK : K.faces.Finite) :
    fF (i4j R c) K.space := by
  have ha := (K.wY
    (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hb := (K.wY
    (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap).afb hK
  have hv : fF (fun z => c * dKB R z) K.space := by
    exact ((acOG R K hK).postcomp
      (c • ContinuousAffineMap.id ℝ ℝ)).congr (fun _ _ => rfl)
  exact (ha.add hv).prod_mk hb
theorem rHR (R c : ℝ) (hc : |c| < 1) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      H.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) ∧
      (∀ z, H z = i4j R c z) ∧
      (∀ z, R ≤ ‖z‖ → H z = z) ∧
      ∀ z, 2 * ‖z‖ ≤ R → H z = (z.1 + c * z.2, z.2) := by
  let L : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
  let u : (ℝ × ℝ) → ℝ × ℝ := fun z => (c * dKB R z, 0)
  have hu : Qv L u := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have hv : |dKB R x - dKB R y| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using
        (acOD R).norm_sub_le x y
    change ‖(c * dKB R x - c * dKB R y, (0 : ℝ) - 0)‖ ≤
      |c| * ‖x - y‖
    simp only [sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs, ← mul_sub, abs_mul]
    rw [max_eq_left (mul_nonneg (abs_nonneg c) (abs_nonneg _))]
    simpa only [Prod.norm_def, Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_left hv (abs_nonneg c)
  obtain ⟨H, hH⟩ := hu.iY9 (show L < 1 from hc)
  have hval (z : ℝ × ℝ) : H z = i4j R c z := by
    rw [hH]
    exact Prod.ext rfl (add_zero z.2)
  refine ⟨H, ?_, hval, ?_, ?_⟩
  · apply (amL H.toOpenPartialHomeomorph).mpr
    intro z _
    obtain ⟨K, hK, hzK, hKU⟩ :=
      SimplicialComplex.a3s
        isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ z))
    obtain ⟨J, hJ, hJK, hPL⟩ := acOH R c K hK
    refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, ?_⟩
    · rw [hJK]
      exact hzK (mem_singleton z)
    · exact hPL.congr (fun x _ => (hval x).symm)
  · intro z hz
    rw [hval, i4j, acOE hz, mul_zero, add_zero]
  · intro z hz
    rw [hval, i4j, acOF hz]
end gZ3
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
def gXA (u v : E) : Set E := segment ℝ 0 u ∪ segment ℝ 0 v
private theorem g0h (u : E) :
    segment ℝ 0 u = (fun a : ℝ => a • u) '' Icc (0 : ℝ) 1 := by
  simpa only [smul_zero, zero_add] using segment_eq_image ℝ (0 : E) u
theorem abTf (u v : E) (hv : LinearIndependent ℝ ![u, v])
    (Q : E →L[ℝ] ℝ) (hu : Q u = 1) : InjOn Q (gXA u v) ↔ Q v < 0 := by
  constructor
  · intro h
    by_contra hn
    have hq : 0 ≤ Q v := le_of_not_gt hn
    have hd : 0 < 1 + Q v := by linarith
    let a : ℝ := Q v / (1 + Q v)
    let b : ℝ := 1 / (1 + Q v)
    have ha : a ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hq hd.le, (div_le_one hd).mpr (by linarith)⟩
    have hb : b ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos one_pos hd).le, (div_le_one hd).mpr (by linarith)⟩
    have he : a • u = b • v := h
      (Or.inl (g0h u ▸ mem_image_of_mem _ ha))
      (Or.inr (g0h v ▸ mem_image_of_mem _ hb)) (by
        rw [map_smul, map_smul, hu]
        change a * 1 = b * Q v
        dsimp only [a, b]
        ring)
    have aDA := (hv.eq_zero_of_pair' he).2
    exact (div_pos one_pos hd).ne' aDA
  · intro ceM x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [g0h] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      have hab : a = b := by simpa only [map_smul, hu, smul_eq_mul, mul_one] using he
      rw [hab]
    · rw [g0h] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have he' : a = b * Q v := by simpa only [map_smul, hu, smul_eq_mul, mul_one] using he
      have hb0 : b = 0 := by nlinarith [ha.1, hb.1]
      have ha0 : a = 0 := by simpa only [hb0, zero_mul] using he'
      simp only [ha0, hb0, zero_smul]
    · rw [g0h] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have he' : a * Q v = b := by simpa only [map_smul, hu, smul_eq_mul, mul_one] using he
      have ha0 : a = 0 := by nlinarith [ha.1, hb.1]
      have hb0 : b = 0 := by simpa only [ha0, zero_mul] using he'.symm
      simp only [ha0, hb0, zero_smul]
    · rw [g0h] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, rfl⟩ := hy
      have he' : a * Q v = b * Q v := by simpa only [map_smul, smul_eq_mul] using he
      rw [mul_right_cancel₀ ceM.ne he']
end Geometry
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qe M] [T2Space M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
theorem acTV
    (c : ι → Qc M E) (d : Qc M E)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ jz E)
    {A B N : Set M} (hA : Qh A) (hB : Qh B) (hN : IsOpen N)
    (hAU : A ⊆ ⋃ i, (c i).source) (hBV : B ⊆ d.source) (hAB : A ∩ B ⊆ N)
    (aQu : ∀ i, (c i).symm.trans (d.restr N) ∈ jz E) :
    ∃ (U V : Set M) (C : Option ι → Qc M E),
      IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧
      U ⊆ ⋃ i, (c i).source ∧ V ⊆ d.source ∧ U ∩ V ⊆ N ∧
      C none = d.restr V ∧ (∀ i, C (some i) = (c i).restr U) ∧
      (∀ i j, (C i).symm.trans (C j) ∈ jz E) ∧
      (⋃ i, (C i).source) = U ∪ V := by
  obtain ⟨U, V, hU, hV, hAC, hBC, hUc, hVd, hUV⟩ :=
    hA.acTQ hB (isOpen_iUnion fun i => (c i).open_source)
      d.open_source hN hAU hBV hAB
  let C : Option ι → Qc M E := fun i =>
    i.elim (d.restr V) (fun j => (c j).restr U)
  have yI (i : ι) :
      ((c i).restr U).symm.trans (d.restr V) ∈ jz E :=
    (c i).acTW d hN hUV (aQu i)
  refine ⟨U, V, C, hU, hV, hAC, hBC, hUc, hVd, hUV, rfl, fun _ => rfl, ?_, ?_⟩
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => exact (d.restr V).kip
      | some j =>
        have hj := (jz E).symm (yI j)
        change (d.restr V).symm.trans ((c j).restr U) ∈ jz E
        simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm] using hj
    | some i =>
      cases j with
      | none => exact yI i
      | some j =>
        exact (c i).m5o
          (c j) (lV i j) U U
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none =>
        exact Or.inr (interior_subset hi.2)
      | some i =>
        exact Or.inl (interior_subset hi.2)
    · intro hx
      rcases hx with hxU | hxV
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hUc hxU)
        refine mem_iUnion.mpr ⟨some i, ?_⟩
        change x ∈ ((c i).restr U).source
        rw [OpenPartialHomeomorph.restr_source' _ _ hU]
        exact ⟨hi, hxU⟩
      · refine mem_iUnion.mpr ⟨none, ?_⟩
        change x ∈ (d.restr V).source
        rw [OpenPartialHomeomorph.restr_source' _ _ hV]
        exact ⟨hVd hxV, hxV⟩
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.acNI
    {S TY rim : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β t : ℝ}
    (M : aml S A q β) (hTY : TY ⊆ M.collar)
    (hY : ∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
        w.2 ∈ Icc 0 (M.upper w.1)},
      (M.chart w : E) ∈ TY → (w : E × ℝ).1 ∈ rim)
    (f : E → E)
    (hstrict : ∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
        w.2 ∈ Icc 0 (M.upper w.1)},
      (w : E × ℝ).1 ∈ rim → 0 < (w : E × ℝ).2 → t < A (f (M.chart w)))
    {x : E} (hx : x ∈ TY) (ju : A (f x) = t) : x ∈ rim := by
  let w := M.chart.symm ⟨x, hTY hx⟩
  have hw : (M.chart w : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
  have hbase := hY w (hw.symm ▸ hx)
  have hzero : (w : E × ℝ).2 = 0 := by
    apply le_antisymm _ w.property.2.1
    apply le_of_not_gt
    intro hpos
    have ht := hstrict w hbase hpos
    rw [hw, ju] at ht
    exact lt_irrefl _ ht
  exact ((M.bottom w hzero).symm.trans hw) ▸ hbase
theorem aml.acLC
    {S s d TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β t : ℝ}
    (M : aml S A q β)
    (hs : s ⊆ S) (hsplit : M.collar ∩ s = TX ∪ TY)
    (H : E ≃ₜ E) (aD3 : ∀ x ∈ s, A x ≤ A (H x))
    (hneg : ∀ x ∈ s, A x < 0 → H x = x)
    (hfix : ∀ x ∈ M.residual, H x = x) (ht : t ≤ β)
    (c31 : ∀ x ∈ TY, t ≤ A (H x))
    (gZ2 : ∀ x ∈ TY, A (H x) = t → x ∈ d) :
    (H '' (s ∪ d)) ∩ {x | A x ∈ Ioc (0 : ℝ) t} =
      ((H '' d) ∪ ((H '' TX) ∪ (M.residual ∩ s))) ∩
        {x | A x ∈ Ioc (0 : ℝ) t} := by
  have hXs : TX ⊆ s :=
    (subset_union_left.trans hsplit.symm.subset).trans inter_subset_right
  ext x
  constructor
  · intro hx
    have e5I := (gZZ hs M.cover H aD3 hneg hfix
      ⟨hx.2.1, hx.2.2.trans ht⟩).subset ⟨hx.1, rfl⟩
    refine ⟨?_, hx.2⟩
    rcases e5I.1 with hxT | hxR
    · obtain ⟨y, hyd | hyT, hyx⟩ := hxT
      · exact Or.inl ⟨y, hyd, hyx⟩
      · rcases hsplit.subset hyT with hyX | hyY
        · exact Or.inr (Or.inl ⟨y, hyX, hyx⟩)
        · have ju : A (H y) = t :=
            le_antisymm (hyx.symm ▸ hx.2.2) (c31 y hyY)
          exact Or.inl ⟨y, gZ2 y hyY ju, hyx⟩
    · exact Or.inr (Or.inr hxR)
  · rintro ⟨hxD | hxX | hxR, hxA⟩
    · exact ⟨image_mono subset_union_right hxD, hxA⟩
    · exact ⟨image_mono (hXs.trans subset_union_left) hxX, hxA⟩
    · exact ⟨⟨x, Or.inl hxR.2, hfix x hxR.1⟩, hxA⟩
end Geometry
end
section
open Set Geometry unitInterval
namespace OpenPartialHomeomorph
theorem rJt
    {M E G ι : Type*} [Qe M] [T2Space M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
    (e : ι → Qc M E)
    {C A : Set M} (hC : Qh C) (fzh : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Ql F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (aRQ : K.aTV ell) :
    ∃ (z : M → ℝ) (Q : Set M), Qh Q ∧ Q ⊆ interior C ∧
      Ql z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, k7 (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set M := {x | c ≤ z x}
        Qh N ∧ A ⊆ interior N ∧ N ⊆ interior C ∧
          ∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
            (∀ x : N, T (0, x) = (x : M)) ∧
            (∀ x : N, T (1, x) ∈ A) ∧
            (∀ (t : I) (x : N), (x : M) ∈ A → T (t, x) = (x : M)) ∧
            (∀ (t : I) (x : N), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            (∀ (t : I) (x : N), ell (F x) = 0 → ell (F (T (t, x))) = 0) ∧
            ∀ (t : I) (x : N), z (T (t, x)) =
              (1 - (t : ℝ)) * z x + (t : ℝ) := by
  classical
  have hAC : A ⊆ C := fzh.trans interior_subset
  have hFK : MapsTo F C K.space := by
    intro x hx
    rw [← hHF ⟨x, hx⟩]
    exact (H ⟨x, hx⟩).property
  have awv : InjOn F C := by
    intro x hx y hy hxy
    have he : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext
      ((hHF ⟨x, hx⟩).trans (hxy.trans (hHF ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective he)
  have hFH (y : K.space) : F (H.symm y) = (y : G) :=
    (hHF (H.symm y)).symm.trans (congrArg Subtype.val (H.apply_symm_apply y))
  have gYz (x : M) (hx : x ∈ C) : F x ∈ J.space ↔ x ∈ A := by
    constructor
    · intro hxJ
      rw [hJA] at hxJ
      obtain ⟨a, ha, hax⟩ := hxJ
      exact awv (hAC ha) hx hax ▸ ha
    · intro hxA
      rw [hJA]
      exact mem_image_of_mem F hxA
  have hJK : J.space ⊆ K.space := by
    intro y hy
    rw [hJA] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact hFK (hAC hx)
  let O : Set K.space := {y | (H.symm y : M) ∈ interior C}
  have hO : IsOpen O := isOpen_interior.preimage
    (continuous_subtype_val.comp H.symm.continuous)
  have hJO (y : K.space) (hy : (y : G) ∈ J.space) : y ∈ O := by
    apply fzh
    apply (gYz _ (H.symm y).property).mp
    rwa [hFH]
  obtain ⟨R, L, P, hR, hRK, hLR, hLJ, kL, hP, _, hPO, q7⟩ :=
    K.acKQ J hK hJ hJK hO hJO
  obtain ⟨w, hw, hwv, hwL, dIJ⟩ :=
    R.acQI L hR hLR kL ell
      (hRK.eEk aRQ)
  have ara (y : G) (hy : y ∈ R.space) (hyP : y ∉ P) : w y = 0 := by
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.mp hy
    have cUE (v : G) (hv : v ∈ s) : v ∉ L.vertices := by
      intro hvL
      have hvJ : v ∈ J.space := hLJ ▸ L.vertices_subset_space hvL
      exact hyP (q7 s hs ⟨v, subset_convexHull ℝ _ hv, hvJ⟩ hys)
    have ae5 : w '' (s : Set G) ⊆ ({0} : Set ℝ) := by
      rintro _ ⟨v, hv, rfl⟩
      change w v = 0
      have hvR : v ∈ R.vertices := R.down_closed hs
        (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      rw [hwv v hvR, if_neg (cUE v hv)]
    simpa using hw.e3n hs ae5 hys
  have hFR : MapsTo F C R.space := fun x hx => hRK.aaN.symm ▸ hFK hx
  have c4A (x : M) (hx : x ∈ C) (hxP : F x ∈ P) : x ∈ interior C := by
    obtain ⟨y, hyO, hyF⟩ := hPO hxP
    have he : (H.symm y : M) = x :=
      awv (H.symm y).property hx ((hFH y).trans hyF)
    have aB5 : (H.symm y : M) ∈ interior C := hyO
    exact he ▸ aB5
  obtain ⟨z, Q, hQ, hQC, hz, hzC, cv8, ejL⟩ :=
    acQJ e hF akw R hC hFR
      (hw.afb hR) hP.isClosed ara c4A
  have hzA (x : M) (hx : x ∈ A) : z x = 1 :=
    (hzC (hAC hx)).trans (hwL _ (hLJ.symm ▸ (gYz x (hAC hx)).mpr hx))
  refine ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, ?_⟩
  intro c hc hc1
  let N : Set M := {x | c ≤ z x}
  have hNQ : N ⊆ Q := by
    intro x hx
    by_contra hxQ
    have hcx : c ≤ z x := hx
    rw [cv8 x hxQ] at hcx
    exact (not_le_of_gt hc) hcx
  have hN : Qh N := hQ.of_isClosed_subset (isClosed_le continuous_const hz) hNQ
  have hNC : N ⊆ interior C := hNQ.trans hQC
  have hAN : A ⊆ interior N := by
    intro x hx
    apply interior_maximal (show {y | c < z y} ⊆ N from
      fun y hy => (show c < z y from hy).le) (isOpen_lt continuous_const hz)
    change c < z x
    rw [hzA x hx]
    exact hc1
  let S : Set G := {y | y ∈ R.space ∧ c ≤ w y}
  obtain ⟨D, hDS, hD0, hD1, aUU, aNG, asP, acQK⟩ := dIJ c hc hc1
  have hxC (x : N) : (x : M) ∈ C := interior_subset (hNC x.property)
  let j : N → S := fun x => ⟨F x, hFR (hxC x), by
    have hzx : z x = w (F x) := hzC (hxC x)
    rw [← hzx]
    exact x.property⟩
  have hj : Ql j := (hF.comp continuous_subtype_val).subtype_mk _
  let inv : S → M := fun y => H.symm ⟨y, hRK.aaN ▸ y.property.1⟩
  have kuX (y : S) : inv y ∈ C := (H.symm ⟨y, hRK.aaN ▸ y.property.1⟩).property
  have auc (y : S) : F (inv y) = (y : G) := hFH ⟨y, hRK.aaN ▸ y.property.1⟩
  have kZT : Ql inv := continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have acQL (y : S) : inv y ∈ N := by
    change c ≤ z (inv y)
    rw [hzC (kuX y)]
    change c ≤ w (F (inv y))
    rw [auc]
    exact y.property.2
  have rJu (x : N) : inv (j x) = x := awv (kuX (j x)) (hxC x) (auc (j x))
  have acQM (y : S) (hy : (y : G) ∈ L.space) : inv y ∈ A := by
    apply (gYz _ (kuX y)).mp
    rw [auc]
    exact hLJ ▸ hy
  let d : I × N → S := fun p => ⟨D (p.1, j p.2), hDS (p.1, j p.2)⟩
  have hd : Ql d := (D.continuous.comp
    (continuous_fst.prodMk (hj.comp continuous_snd))).subtype_mk _
  let T : C(I × N, M) := ⟨inv ∘ d, kZT.comp hd⟩
  have hT0 (x : N) : T (0, x) = (x : M) := by
    have he : d (0, x) = j x := Subtype.ext (hD0 (j x))
    change inv (d (0, x)) = x
    rw [he]
    exact rJu x
  have bUC (t : I) (x : N) (hx : (x : M) ∈ A) : T (t, x) = (x : M) := by
    have hFxL : F x ∈ L.space := hLJ.symm ▸ (gYz x (hxC x)).mpr hx
    have he : d (t, x) = j x := Subtype.ext (aUU t (j x) hFxL)
    change inv (d (t, x)) = x
    rw [he]
    exact rJu x
  refine ⟨hN, hAN, hNC, T, fun p => acQL (d p), hT0,
    fun x => acQM (d (1, x)) (hD1 (j x)), bUC, ?_, ?_, ?_⟩
  · intro t x hx
    change 0 ≤ ell (F (inv (d (t, x))))
    rw [auc]
    exact aNG t (j x) hx
  · intro t x hx
    change ell (F (inv (d (t, x)))) = 0
    rw [auc]
    exact asP t (j x) hx
  · intro t x
    change z (inv (d (t, x))) = (1 - (t : ℝ)) * z x + (t : ℝ)
    rw [hzC (kuX (d (t, x))), Function.comp_apply, auc]
    change w (D (t, j x)) = (1 - (t : ℝ)) * z x + (t : ℝ)
    rw [acQK]
    change (1 - (t : ℝ)) * w (F x) + (t : ℝ) = _
    exact congrArg (fun a => (1 - (t : ℝ)) * a + (t : ℝ)) (hzC (hxC x)).symm
theorem acQO
    {M E G ι : Type*} [Qe M] [T2Space M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qa G] [Qb ℝ G] [FiniteDimensional ℝ G]
    (e : ι → Qc M E)
    {C A : Set M} (hC : Qh C) (fzh : A ⊆ interior C)
    (K J : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hJ : J.faces.Finite)
    (H : C ≃ₜ K.space) (F : M → G) (hF : Ql F)
    (akw : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hHF : ∀ x : C, (H x : G) = F x) (hJA : J.space = F '' A)
    (ell : G →ᵃ[ℝ] ℝ) (aRQ : K.aTV ell) :
    ∃ (z : M → ℝ) (Q : Set M), Qh Q ∧ Q ⊆ interior C ∧
      Ql z ∧ (∀ x, x ∉ Q → z x = 0) ∧
      (∀ i, k7 (z ∘ (e i).symm) (e i).target) ∧
      (∀ x ∈ A, z x = 1) ∧
      ∀ c : ℝ, 0 < c → c < 1 →
        let N : Set M := {x | c ≤ z x}
        Qh N ∧ A ⊆ interior N ∧ N ⊆ interior C ∧
          ∃ T : C(I × N, M), (∀ p, T p ∈ N) ∧
            (∀ x : N, T (0, x) = (x : M)) ∧
            (∀ x : N, T (1, x) ∈ A) ∧
            (∀ (t : I) (x : N), (x : M) ∈ A → T (t, x) = (x : M)) ∧
            (∀ (t : I) (x : N), 0 ≤ ell (F x) → 0 ≤ ell (F (T (t, x)))) ∧
            ∀ (t : I) (x : N), ell (F x) = 0 → ell (F (T (t, x))) = 0 := by
  obtain ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, oW⟩ :=
    rJt e hC fzh K J hK hJ H F hF
      akw hHF hJA ell aRQ
  refine ⟨z, Q, hQ, hQC, hz, cv8, ejL, hzA, ?_⟩
  intro c hc hc1
  obtain ⟨hN, hAN, hNC, T, hTN, hT0, hT1, hfix, hpos, hzero, _⟩ := oW c hc hc1
  exact ⟨hN, hAN, hNC, T, hTN, hT0, hT1, hfix, hpos, hzero⟩
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem rJB
    {M E ι : Type*} [Qe M] [T2Space M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source)
    {w : M → ℝ} (hw : Ql w)
    (blT : ∀ i, k7 (w ∘ (e i).symm) (e i).target)
    {C : Set M} (hC : Qh C) (hzero : ∀ x, x ∉ C → w x = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ t ∈ Ioo a b, Qh {x | t ≤ w x} ∧
      ∀ x : M, w x = t →
        ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (H : Qc M E),
          ell.contLinear v = 1 ∧ x ∈ H.source ∧
          (∀ i, (e i).symm.trans H ∈ jz E) ∧
          ∀ y ∈ H.source, ell (H y) = w y := by
  classical
  let S : Set M := w ⁻¹' Icc a b
  have hSC : S ⊆ C := by
    intro x hx
    by_contra hxc
    have hax : a ≤ w x := hx.1
    rw [hzero x hxc] at hax
    exact (not_le_of_gt ha) hax
  have hS : Qh S := hC.of_isClosed_subset (isClosed_Icc.preimage hw) hSC
  have hchoose (x : S) : ∃ (i : ι) (K : SimplicialComplex ℝ E),
      K.faces.Finite ∧ (x : M) ∈ (e i).source ∧
      e i x ∈ interior K.space ∧ K.space ⊆ (e i).target ∧
      K.n9 (w ∘ (e i).symm) := by
    obtain ⟨i, hxi⟩ := hcover x
    obtain ⟨K, hK, hxK, hKt, hfK⟩ := blT i (e i x) ((e i).mapsTo hxi)
    exact ⟨i, K, hK, hxi, hxK, hKt, hfK⟩
  choose i K hK hsource hxK hKt hfK using hchoose
  let V : S → Set M := fun x => (e (i x)).source ∩ (e (i x)) ⁻¹' interior (K x).space
  have hV (x : S) : IsOpen (V x) :=
    (e (i x)).continuousOn_toFun.isOpen_inter_preimage (e (i x)).open_source isOpen_interior
  have hxV (x : S) : (x : M) ∈ V x := ⟨hsource x, hxK x⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover V hV
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  let F : Set ℝ := ⋃ x ∈ s, (w ∘ (e (i x)).symm) '' (K x).vertices
  have hF : F.Finite := s.finite_toSet.biUnion fun x _ =>
    ((K x).asy (hK x)).image _
  obtain ⟨t, ht, htF⟩ := (Ioo_infinite hab).exists_notMem_finite hF
  have ht0 : 0 < t := ha.trans ht.1
  have acRo : {x | t ≤ w x} ⊆ C := by
    intro x hx
    by_contra hxc
    have htx : t ≤ w x := hx
    rw [hzero x hxc] at htx
    exact (not_le_of_gt ht0) htx
  refine ⟨t, ht, hC.of_isClosed_subset (isClosed_le continuous_const hw) acRo, ?_⟩
  intro x hxt
  have hxS : x ∈ S := by
    change w x ∈ Icc a b
    rw [hxt]
    exact ⟨ht.1.le, ht.2.le⟩
  obtain ⟨q, hqs, hxq⟩ := mem_iUnion₂.mp (hs hxS)
  have ju : (w ∘ (e (i q)).symm) (e (i q) x) = t := by
    change w ((e (i q)).symm (e (i q) x)) = t
    rw [(e (i q)).left_inv hxq.1, hxt]
  have hreg : ∀ z ∈ (K q).vertices,
      (w ∘ (e (i q)).symm) z ≠ (w ∘ (e (i q)).symm) (e (i q) x) := by
    intro z hz heq
    apply htF
    exact mem_iUnion₂.mpr ⟨q, hqs, z, hz, heq.trans ju⟩
  obtain ⟨ell, v, H, hell, hxH, _, _, _, apQ, bqD⟩ :=
    (K q).m7K (hK q) (hfK q) hxq.2 hreg
  let T := (e (i q)).trans H
  refine ⟨ell, v, T, hell, ⟨hxq.1, hxH⟩, ?_, ?_⟩
  · intro j
    change (e j).symm.trans ((e (i q)).trans H) ∈ jz E
    rw [← OpenPartialHomeomorph.trans_assoc]
    exact (jz E).trans (lV j (i q)) apQ
  · intro y hy
    change ell (H (e (i q) y)) = w y
    rw [bqD (e (i q) y) hy.2]
    change w ((e (i q)).symm (e (i q) y)) = w y
    rw [(e (i q)).left_inv hy.1]
end OpenPartialHomeomorph
end
section
open Set Geometry NormedSpace unitInterval
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Nontrivial E]
  [Qa F] [Qb ℝ F]
theorem n9.acIl
    {K : SimplicialComplex ℝ E} {b : E → F} (hb : K.n9 b)
    (hK : K.faces.Finite) {S : Set E} (hS : Qh S) (b3H : Convex ℝ S)
    (hS0 : (0 : E) ∈ interior S) (hKS : K.space = frontier S)
    {W : Set F} (hW : Convex ℝ W) (f : E →ᴬ[ℝ] F) (hfW : MapsTo f S W)
    (B : C(I × frontier S, W))
    (hB0 : ∀ u : frontier S, (B (0, u) : F) = f u)
    (hB1 : ∀ u : frontier S, (B (1, u) : F) = b u)
    (a : F) (ha : a ∈ W) :
    ∃ (hlin : ∀ s ∈ K.faces, LinearIndependent ℝ ((↑) : s → E))
      (hrad : InjOn (normalize : E → E) K.space) (g : E → F)
      (H : C(I × S, W)),
      (K.aNl hlin hrad).space = S ∧
      (K.aNl hlin hrad).n9 g ∧
      fF g S ∧ g 0 = a ∧ EqOn g b (frontier S) ∧
      MapsTo g S W ∧
      (∀ u ∈ frontier S, ∀ r ∈ Icc (0 : ℝ) 1,
        g (r • u) = (1 - r) • a + r • b u) ∧
      (∀ x : S, (H (0, x) : F) = f x) ∧
      (∀ x : S, (H (1, x) : F) = g x) ∧
      ∀ (t : I) (u : frontier S),
        H (t, ⟨u, hS.isClosed.frontier_subset u.property⟩) = B (t, u) := by
  have hbW : MapsTo b (frontier S) W := by
    intro u hu
    rw [← hB1 ⟨u, hu⟩]
    exact (B (1, ⟨u, hu⟩)).property
  obtain ⟨hlin, hrad, g, hCS, hg, abw, hg0, hgb, hgW, rFu⟩ :=
    hb.acIj hK hS b3H hS0 hKS hW hbW a ha
  have edD : (frontier S).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨0, interior_subset hS0⟩, hS.ne_univ⟩
  let : CompactSpace (frontier S) :=
    isCompact_iff_compactSpace.mp (hS.of_isClosed_subset isClosed_frontier hS.isClosed.frontier_subset)
  let radial : C(I × frontier S, S) :=
    ⟨fun z => ⟨(z.1 : ℝ) • (z.2 : E), by
      have h := b3H (interior_subset hS0) (hS.isClosed.frontier_subset z.2.property)
        (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 (z.1 : ℝ))
      simpa only [smul_zero, zero_add] using h⟩,
      by fun_prop⟩
  have ads : Function.Surjective radial := by
    intro x
    by_cases hx : (x : E) = 0
    · obtain ⟨u, hu⟩ := edD
      exact ⟨(0, ⟨u, hu⟩), Subtype.ext (by simpa [radial] using hx.symm)⟩
    · obtain ⟨u, hu, r, hr, hxr⟩ := hS.fxN b3H hS0 x.property hx
      exact ⟨(⟨r, hr.1.le, hr.2⟩, ⟨u, hu⟩), Subtype.ext hxr.symm⟩
  let p : C(I × (I × frontier S), I × S) :=
    ⟨fun z => (z.1, radial z.2), continuous_fst.prodMk (radial.continuous.comp continuous_snd)⟩
  have hp : Function.Surjective p := by
    rintro ⟨t, x⟩
    obtain ⟨z, hz⟩ := ads x
    exact ⟨(t, z), Prod.ext rfl hz⟩
  have hpq : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.of_surjective_continuous hp p.continuous
  let apex : I → F := fun t => (1 - (t : ℝ)) • f 0 + (t : ℝ) • a
  have cMO (t : I) : apex t ∈ W :=
    hW (hfW (interior_subset hS0)) ha (sub_nonneg.mpr t.property.2)
      t.property.1 (sub_add_cancel 1 (t : ℝ))
  let T : C(I × (I × frontier S), W) :=
    ⟨fun z => ⟨(1 - (z.2.1 : ℝ)) • apex z.1 + (z.2.1 : ℝ) • (B (z.1, z.2.2) : F),
      hW (cMO z.1) (B (z.1, z.2.2)).property (sub_nonneg.mpr z.2.1.property.2)
        z.2.1.property.1 (sub_add_cancel 1 (z.2.1 : ℝ))⟩,
      by dsimp [apex]; fun_prop⟩
  have xg : Function.FactorsThrough T p := by
    intro z w hzw
    have ht : z.1 = w.1 := congrArg (fun v : I × S => v.1) hzw
    have hv : (z.2.1 : ℝ) • (z.2.2 : E) = (w.2.1 : ℝ) • (w.2.2 : E) :=
      congrArg (fun v : I × S => (v.2 : E)) hzw
    have hzG : gauge S (z.2.2 : E) = 1 :=
      (gauge_eq_one_iff_mem_frontier b3H (mem_interior_iff_mem_nhds.mp hS0)).mpr z.2.2.property
    have hwG : gauge S (w.2.2 : E) = 1 :=
      (gauge_eq_one_iff_mem_frontier b3H (mem_interior_iff_mem_nhds.mp hS0)).mpr w.2.2.property
    have hr : (z.2.1 : ℝ) = (w.2.1 : ℝ) := by
      have hh := congrArg (gauge S) hv
      simpa only [gauge_smul_of_nonneg z.2.1.property.1,
        gauge_smul_of_nonneg w.2.1.property.1, hzG, hwG, smul_eq_mul, mul_one] using hh
    by_cases hz : (z.2.1 : ℝ) = 0
    · apply Subtype.ext
      change (1 - (z.2.1 : ℝ)) • apex z.1 + (z.2.1 : ℝ) • (B (z.1, z.2.2) : F) =
        (1 - (w.2.1 : ℝ)) • apex w.1 + (w.2.1 : ℝ) • (B (w.1, w.2.2) : F)
      rw [← hr, hz, ht]
      simp
    · have hu : z.2.2 = w.2.2 := by
        apply Subtype.ext
        rw [← hr] at hv
        exact smul_right_injective E hz hv
      exact congrArg T (Prod.ext ht (Prod.ext (Subtype.ext hr) hu))
  let H := hpq.lift T xg
  have hH (t r : I) (u : frontier S) : H (t, radial (r, u)) = T (t, r, u) :=
    congrArg (fun k : C(I × (I × frontier S), W) => k (t, r, u))
      (hpq.lift_comp T xg)
  refine ⟨hlin, hrad, g, H, hCS, hg, abw, hg0, hgb, hgW, rFu, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨⟨r, u⟩, rfl⟩ := ads x
    rw [hH]
    change (1 - (r : ℝ)) • apex 0 + (r : ℝ) • (B (0, u) : F) = f ((r : ℝ) • (u : E))
    rw [hB0]
    have hzero : apex 0 = f 0 := by simp [apex]
    rw [hzero]
    have hf (y : E) : f y = f.contLinear y + f 0 := congrFun (f : E →ᵃ[ℝ] F).decomp y
    rw [hf ((r : ℝ) • (u : E)), hf u, map_smul]
    module
  · intro x
    obtain ⟨⟨r, u⟩, rfl⟩ := ads x
    rw [hH]
    change (1 - (r : ℝ)) • apex 1 + (r : ℝ) • (B (1, u) : F) = g ((r : ℝ) • (u : E))
    rw [hB1, rFu u u.property r r.property]
    simp [apex]
  · intro t u
    have hu : radial (1, u) = ⟨u, hS.isClosed.frontier_subset u.property⟩ :=
      Subtype.ext (one_smul ℝ _)
    rw [← hu, hH]
    apply Subtype.ext
    change (1 - (1 : ℝ)) • apex t + (1 : ℝ) • (B (t, u) : F) = _
    simp
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
theorem rKz {n : ℕ} (P : Polygon (ℝ × ℝ) n)
    (hn : 2 ≤ n) (hinj : Function.Injective (fun i => (P i).1)) : P.cjG := by
  let : NeZero n := ⟨by omega⟩
  intro i hi
  have alH := (hinj hi).symm
  have h1 : (1 : Fin n) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [finRotate_apply, add_zero] using alH)
  have hval := congrArg Fin.val h1
  change 1 % n = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega)] at hval
  exact Nat.one_ne_zero hval
theorem nkz {m n : ℕ} (u : Fin (m + 2) → ℝ × ℝ)
    (v : Fin (n + 2) → ℝ × ℝ)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside) :
    Disjoint (mk (Fin.snoc u (v 0))).inside (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.append u v)).inside =
        closure (mk (Fin.snoc u (v 0))).inside ∪ closure (mk (Fin.snoc v (u 0))).inside ∧
      closure (mk (Fin.snoc u (v 0))).inside ∩ closure (mk (Fin.snoc v (u 0))).inside =
        segment ℝ (u 0) (v 0) := by
  obtain ⟨e, he⟩ := (finite_range (Fin.append u v)).nkh
  let f := e.toLinearEquiv.toAffineEquiv.toAffineMap
  let u' := e ∘ u
  let v' := e ∘ v
  have hfun : Fin.append u' v' = e ∘ Fin.append u v := by
    funext i
    induction i using Fin.addCases <;> simp [u', v']
  have i1f : mk (Fin.append u' v') = (mk (Fin.append u v)).aUZ f :=
    congrArg mk hfun
  have dZD : mk (Fin.snoc u' (v' 0)) = (mk (Fin.snoc u (v 0))).aUZ f := by
    change mk (Fin.snoc (e ∘ u) (e (v 0))) = mk (e ∘ Fin.snoc u (v 0))
    rw [Fin.comp_snoc]
  have nlp : mk (Fin.snoc v' (u' 0)) = (mk (Fin.snoc v (u 0))).aUZ f := by
    change mk (Fin.snoc (e ∘ v) (e (u 0))) = mk (e ∘ Fin.snoc v (u 0))
    rw [Fin.comp_snoc]
  have hs : (mk (Fin.append u' v')).vH := by
    rw [i1f]
    exact dXC _ hP f e.injective
  have hi : Function.Injective (Fin.append u' v') := by
    rw [hfun]
    exact e.injective.comp hinj
  have hfst : Function.Injective (fun i => ((Fin.append u' v') i).1) := by
    intro i j hij
    rw [hfun] at hij
    exact hinj (he (mem_range_self i) (mem_range_self j) hij)
  have hv := rKz (mk (Fin.append u' v')) (by omega) hfst
  have hu : u 0 ∈ range (Fin.append u v) :=
    ⟨(0 : Fin (m + 2)).castAdd (n + 2), Fin.append_left u v 0⟩
  have hv0 : v 0 ∈ range (Fin.append u v) :=
    ⟨Fin.natAdd (m + 2) (0 : Fin (n + 2)), Fin.append_right u v 0⟩
  have hdv : (u' 0).1 ≠ (v' 0).1 := by
    intro h
    exact (Fin.append_injective_iff.mp hinj).2.2 0 0 (he hu hv0 h)
  have hd : openSegment ℝ (u' 0) (v' 0) ⊆ (mk (Fin.append u' v')).inside := by
    rw [i1f, dZp]
    change openSegment ℝ (f (u 0)) (f (v 0)) ⊆ f '' (mk (Fin.append u v)).inside
    rw [← image_openSegment ℝ f]
    exact image_mono hdiagonal
  obtain ⟨hdis, hcover, hinter⟩ := acVg u' v' hs hi hv hdv hd
  rw [dZD, nlp, dZp, dZp] at hdis
  rw [i1f, dZD, nlp, c5E,
    c5E, c5E] at hcover
  rw [dZD, nlp, c5E, c5E] at hinter
  refine ⟨(disjoint_image_iff e.injective).mp hdis, ?_, ?_⟩
  · apply (image_injective.mpr e.injective)
    simpa only [image_union] using hcover
  · apply (image_injective.mpr e.injective)
    rw [image_inter e.injective]
    have hegd : e '' segment ℝ (u 0) (v 0) = segment ℝ (u' 0) (v' 0) :=
      image_segment ℝ f _ _
    rw [hegd]
    exact hinter
end Polygon
end
section
open Set
namespace Polygon
open Fin.NatCast
private theorem kvp {n : ℕ} (i : Fin (n + 4)) (k : ℕ) (hk : k + 1 < n + 4) :
    i - 1 ≠ i + (↑k : Fin (n + 4)) := by
  intro heq
  have heq' := congrArg (fun x : Fin (n + 4) => x + 1) heq
  have hz : (↑k : Fin (n + 4)) + 1 = 0 := add_left_cancel
    (show i + ((↑k : Fin (n + 4)) + 1) = i + 0 by
      simpa only [sub_add_cancel, add_assoc, add_zero] using heq'.symm)
  have hval := congrArg Fin.val hz
  change (k % (n + 4) + 1 % (n + 4)) % (n + 4) = 0 at hval
  rw [Nat.mod_eq_of_lt (by omega : k < n + 4),
    Nat.mod_eq_of_lt (by omega : 1 < n + 4), Nat.mod_eq_of_lt hk] at hval
  omega
private theorem kvq {n : ℕ} (i j : Fin (n + 4)) :
    ¬ (((finRotate (n + 4)).symm i = j ∨ (finRotate (n + 4)).symm i = finRotate (n + 4) j) ∧
      (finRotate (n + 4) i = j ∨ finRotate (n + 4) i = finRotate (n + 4) j)) := by
  rintro ⟨hp | hp, hn | hn⟩
  · apply kvp i 1 (by omega)
    simpa only [finRotate_symm_apply, finRotate_apply, Nat.cast_one] using hp.trans hn.symm
  · have hji := (finRotate (n + 4)).injective hn
    apply kvp i 0 (by omega)
    simpa only [finRotate_symm_apply, Nat.cast_zero, add_zero] using hp.trans hji.symm
  · apply kvp i 2 (by omega)
    have heq := hp.trans (congrArg (finRotate (n + 4)) hn.symm)
    simpa only [finRotate_symm_apply, finRotate_apply, add_assoc, one_add_one_eq_two,
      Nat.cast_ofNat] using heq
  · apply kvp i 1 (by omega)
    simpa only [finRotate_symm_apply, finRotate_apply, Nat.cast_one] using hp.trans hn.symm
theorem acU9 {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 4))
    (aeH : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (aeu : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    Disjoint {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 = 1} (P.boundary ℝ) := by
  have hcap := P.rKE hP hinj i aeH hcenter hnext le_rfl
    (fun j hj => aeu j ⟨hj.1, hj.2.1, hj.2.2.le⟩)
  apply Set.disjoint_left.mpr
  intro q hq hqb
  have hqv : q ∉ range P := by
    rintro ⟨k, rfl⟩
    exact aeu k ⟨hq.1, hq.2.1, hq.2.2.le⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hqb
  have acW : segment ℝ (P j) (P (finRotate (n + 4) j)) = P.edgeSet ℝ j := by
    rw [edgeSet, affineSegment_eq_segment]
  have ce7 := acW.symm ▸ hj
  have etR : q ∈ openSegment ℝ (P j) (P (finRotate (n + 4) j)) :=
    mem_openSegment_of_ne_left_right
      (fun h => hqv ⟨j, h⟩) (fun h => hqv ⟨finRotate (n + 4) j, h⟩) ce7
  have aso : ∀ r ∈ segment ℝ (P j) (P (finRotate (n + 4) j)),
      ¬ (0 < r.1 ∧ 0 < r.2 ∧ r.1 + r.2 < 1) := by
    intro r hr hrc
    exact Set.disjoint_left.mp hcap hrc (mem_iUnion.mpr ⟨j, acW ▸ hr⟩)
  obtain ⟨hja, hjb⟩ := bbn.acLf etR hq.1 hq.2.1 hq.2.2 aso
  have hbase := bbn.acN2 hja hjb
    (fun h => aeu j ⟨h.1, h.2, hja.le⟩)
    (fun h => aeu (finRotate (n + 4) j) ⟨h.1, h.2, hjb.le⟩)
    ce7 hq.1 hq.2.1 hq.2.2
  have hpa : P ((finRotate (n + 4)).symm i) ∈ P.edgeSet ℝ j := by
    rw [aeH, ← acW]
    exact hbase (left_mem_segment ℝ _ _)
  have hpc : P (finRotate (n + 4) i) ∈ P.edgeSet ℝ j := by
    rw [hnext, ← acW]
    exact hbase (right_mem_segment ℝ _ _)
  exact kvq i j
    ⟨(P.aVV hP hinj _ j).mp hpa,
      (P.aVV hP hinj _ j).mp hpc⟩
theorem acVa {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 4))
    (aeH : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (aeu : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 = 1} ⊆ P.inside := by
  have hcap := P.rKD hP hinj i aeH hcenter hnext L hL hdir zero_lt_one le_rfl
    (fun j hj => aeu j ⟨hj.1, hj.2.1, hj.2.2.le⟩)
  have hbase := P.acU9 hP hinj i aeH hcenter hnext aeu
  intro q hq
  have ahG : openSegment ℝ (0, 0) q ⊆ P.inside := by
    have hsub := rKQ hq.1 hq.2.1
    rw [hq.2.2] at hsub
    exact hsub.trans hcap
  have bH5 : q ∈ closure P.inside := closure_mono ahG
    (segment_subset_closure_openSegment (right_mem_segment ℝ (0, 0) q))
  rw [closure_eq_self_union_frontier, P.aDc hP hinj] at bH5
  exact bH5.resolve_right (Set.disjoint_left.mp hbase hq)
theorem acVb {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 4)) (hP : P.vH)
    (hinj : Function.Injective P) (i : Fin (n + 4))
    (aeH : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1))
    (aeu : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1)) :
    openSegment ℝ (P ((finRotate (n + 4)).symm i)) (P (finRotate (n + 4) i)) ⊆ P.inside := by
  rw [aeH, hnext]
  intro q hq
  apply P.acVa hP hinj i aeH hcenter hnext L hL hdir aeu
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  change 0 < a * 1 + b * 0 ∧ 0 < a * 0 + b * 1 ∧
    (a * 1 + b * 0) + (a * 0 + b * 1) = 1
  simpa only [mul_one, mul_zero, add_zero, zero_add] using And.intro ha (And.intro hb hab)
theorem acU7 {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 4))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 4))
    (aeH : P ((finRotate (n + 4)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 4) i) = (0, 1))
    (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (hL : ∀ j, L (P j) ≤ 0) (hdir : 0 < L (-1, -1)) :
    ∃ a b : Fin (n + 4), a ≠ b ∧ b ≠ finRotate (n + 4) a ∧
      a ≠ finRotate (n + 4) b ∧ openSegment ℝ (P a) (P b) ⊆ P.inside := by
  by_cases hex : ∃ j, 0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 ≤ 1
  · obtain ⟨j, hji, kvr, b53, hd⟩ :=
      P.acVc hP hinj i aeH hcenter hnext L hL hdir hex
    refine ⟨i, j, hji.symm, b53, ?_, hd⟩
    intro hij
    apply kvr
    simpa only [Equiv.symm_apply_apply] using
      (congrArg (finRotate (n + 4)).symm hij).symm
  · have aeu := not_exists.mp hex
    refine ⟨(finRotate (n + 4)).symm i, finRotate (n + 4) i, ?_, ?_, ?_,
      P.acVb hP hinj i aeH hcenter hnext L hL hdir
        aeu⟩
    · intro heq
      exact kvq i ((finRotate (n + 4)).symm i) ⟨Or.inl rfl, Or.inl heq.symm⟩
    · intro heq
      exact kvq i ((finRotate (n + 4)).symm i) ⟨Or.inl rfl, Or.inr heq⟩
    · intro heq
      exact kvq i (finRotate (n + 4) i) ⟨Or.inr heq, Or.inl rfl⟩
end Polygon
end
section
open Set
namespace Geometry
variable {E F G M ι : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F]
  [Qa G] [Qb ℝ G] [Qe M]
structure e5 (e : ι → Qc M F)
    (f : E → M) (S : Set E) : Prop where
  continuousOn : Qn f S
  coordinates : ∀ x : S,
    ∃ (i : ι) (J : SimplicialComplex ℝ E) (V : Set S),
      J.faces.Finite ∧ J.space ⊆ S ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧ MapsTo f J.space (e i).source ∧
      fF ((e i) ∘ f) J.space
theorem e5.aQN
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : ι → Qc M F} {f : E → M}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hf : e5 e f K.space) {g : M → G}
    (hg : ∀ i, k7 (g ∘ (e i).symm) (e i).target) :
    fF (g ∘ f) K.space := by
  apply K.duf hK
  intro x
  obtain ⟨i, J, V, _, _, hV, hxV, hVJ, hfJ, aae⟩ := hf.coordinates x
  have hcomp : fF ((g ∘ (e i).symm) ∘ ((e i) ∘ f)) J.space :=
    (hg i).afH aae (fun y hy => (e i).mapsTo (hfJ hy))
  have hgf : fF (g ∘ f) J.space := hcomp.congr (by
    intro y hy
    exact congrArg g ((e i).left_inv (hfJ hy)))
  obtain ⟨L, hL, hLs, hgfL⟩ := hgf
  refine ⟨L, V, hL, hV, hxV, ?_, hgfL⟩
  intro y hy
  exact hLs.symm.subset (hVJ hy)
theorem fuR
    [FiniteDimensional ℝ E]
    (e : ι → Qc M F) (Fmap : M → G) (C : Set M)
    (abp : ∀ y ∈ C, ∃ (i : ι) (W : Set M) (a : G →ᴬ[ℝ] F),
      IsOpen W ∧ y ∈ W ∧ W ⊆ (e i).source ∧ EqOn (a ∘ Fmap) (e i) W)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {f : E → M} {g : E → G} (hf : Qn f K.space)
    (hfC : MapsTo f K.space C) (hg : fF g K.space)
    (hFg : EqOn (Fmap ∘ f) g K.space) : e5 e f K.space := by
  refine ⟨hf, ?_⟩
  intro x
  obtain ⟨i, W, a, hW, hxW, hWe, r8⟩ := abp (f x) (hfC x.property)
  let O : Set K.space := (fun y => f y) ⁻¹' W
  have hO : IsOpen O := hW.preimage
    (hf.comp_continuous continuous_subtype_val (fun y => y.property))
  obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJO⟩ :=
    K.a7f hK x hO hxW
  have hJW (y : E) (hy : y ∈ J.space) : f y ∈ W :=
    hJO (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
  refine ⟨i, J, V, hJ, hJK, hV, hxV, hVJ, fun y hy => hWe (hJW y hy), ?_⟩
  apply ((hg.postcomp a).restrict J hJ hJK).congr
  intro y hy
  change a (g y) = e i (f y)
  rw [← hFg (hJK hy)]
  exact r8 (hJW y hy)
end Geometry
end
section
open Set Geometry
namespace Set
variable (E : Type*) [Qa E] [Qb ℝ E]
  {X : Type*} [Qa X] [Qb ℝ X]
def c8 (s b : Set X) : Prop :=
  b ⊆ s ∧ ∃ c : Set E, Qh c ∧ Convex ℝ c ∧ (interior c).Nonempty ∧
    ∃ e : s ≃ₜ c, e.f8 ∧
      ∀ x : s, (x : X) ∈ b ↔ (e x : E) ∈ frontier c
variable {E}
theorem c8.bnm {Y : Type*}
    [Qa Y] [Qb ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t c : Set Y} (ht : c8 E t c)
    (hb : b ⊆ s) (H : s ≃ₜ t) (hH : H.f8)
    (hmem : ∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) : c8 E s b := by
  obtain ⟨_, C, hC, hcv, hne, e, he, heb⟩ := ht
  exact ⟨hb, C, hC, hcv, hne, H.trans e, hH.trans he, fun x => (hmem x).trans (heb (H x))⟩
theorem dtb {s : Set E}
    (hs : Qh s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (oD : K.space = s) :
    c8 E s (frontier s) := by
  refine ⟨hs.isClosed.frontier_subset, s, hs, hcv, hne, Homeomorph.refl s, ?_, fun _ => Iff.rfl⟩
  exact ⟨id, ⟨K, hK, oD, K.wY (ContinuousAffineMap.id ℝ E)⟩, fun _ => rfl⟩
theorem qWy (s : Finset E)
    (hind : AffineIndependent ℝ ((↑) : s → E))
    (hne : (interior (convexHull ℝ (s : Set E))).Nonempty) :
    c8 E (convexHull ℝ (s : Set E)) (frontier (convexHull ℝ (s : Set E))) := by
  have hi : ∀ r ∈ ({s} : Set (Finset E)), AffineIndependent ℝ ((↑) : r → E) := by
    rintro r rfl
    exact hind
  have hx : ∀ r ∈ ({s} : Set (Finset E)), ∀ t ∈ ({s} : Set (Finset E)),
      convexHull ℝ (r : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((r : Set E) ∩ t) := by
    rintro r rfl t rfl
    simp
  exact dtb (s.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) hne (SimplicialComplex.dYo {s} hi hx)
    (SimplicialComplex.gcD (finite_singleton s) hi hx)
    (by rw [SimplicialComplex.gXB]; simp)
theorem c8.exists_extension [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]
    {F Y : Type*} [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
    [Qa Y] [Qb ℝ Y] [FiniteDimensional ℝ Y]
    {s b : Set X} {t c : Set Y} (hs : c8 E s b)
    (ht : c8 F t c) (eb : b ≃ₜ c) (heb : eb.f8) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : b, H ⟨x, hs.1 x.property⟩ = ⟨eb x, ht.1 (eb x).property⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) := by
  obtain ⟨hb, S, hS, b3H, hSne, eX, heX, rNY⟩ := hs
  obtain ⟨hc, T, hT, bun, bqc, eY, heY, rNZ⟩ := ht
  have htri := heb
  have jgj := heb.symm
  obtain ⟨_, ⟨K, hK, hKb, _⟩, _⟩ := htri
  obtain ⟨_, ⟨L, hL, hLc, _⟩, _⟩ := jgj
  let a := eX.aqz hb hS.isClosed.frontier_subset rNY
  let b' := eY.aqz hc hT.isClosed.frontier_subset rNZ
  have ha : a.f8 := heX.aqz hb hS.isClosed.frontier_subset rNY K hK hKb
  have hb' : b'.f8 := heY.aqz hc hT.isClosed.frontier_subset rNZ L hL hLc
  let d := a.symm.trans (eb.trans b')
  have hd : d.f8 := ha.symm.trans (heb.trans hb')
  obtain ⟨H, hH, hHd, _⟩ := hd.nl2 hS hT b3H bun hSne bqc
  let G := eX.trans (H.trans eY.symm)
  have hG : G.f8 := heX.trans (hH.trans heY.symm)
  have hGb (x : b) : G ⟨x, hb x.property⟩ = ⟨eb x, hc (eb x).property⟩ := by
    change eY.symm (H (eX ⟨x, hb x.property⟩)) = _
    have hxa : eX ⟨x, hb x.property⟩ = ⟨a x, hS.isClosed.frontier_subset (a x).property⟩ :=
      Subtype.ext rfl
    rw [hxa, hHd]
    apply eY.injective
    rw [eY.apply_symm_apply]
    apply Subtype.ext
    change (b' (eb (a.symm (a x))) : F) = (eY ⟨eb x, hc (eb x).property⟩ : F)
    rw [a.symm_apply_apply]
    rfl
  exact ⟨G, hG, hGb, G.aH0 eb hb hc hGb⟩
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem f8.ac0A
    {S P : Set E} {D : Set F} {H : S ≃ₜ frontier D} (hH : H.f8)
    (brQ : Convex ℝ D) (asP : (0 : F) ∈ interior D)
    (A : E →ₗ[ℝ] ℝ) (B C : F →ₗ[ℝ] ℝ)
    (hpos : ∀ x : S, 0 ≤ A x ↔ 0 ≤ B (H x))
    (hneg : ∀ x : S, A x ≤ 0 ↔ B (H x) ≤ 0)
    (adH : ∀ x : S, (x : E) ∈ P ↔ C (H x) = 0)
    (J : SimplicialComplex ℝ F) (hJ : J.faces.Finite)
    (hJD : J.space ⊆ frontier D)
    (i40 : ∀ y : frontier D, (y : F) ∈ J.space → A (H.symm y) = B y) :
    ∃ (K : SimplicialComplex ℝ E) (f : E → F)
      (hf : K.n9 f) (hinj : InjOn f K.space),
      K.faces.Finite ∧ K.space = S ∧
      (∀ s ∈ (hf.afc hinj).faces, LinearIndependent ℝ ((↑) : s → F)) ∧
      InjOn (NormedSpace.normalize : F → F) (hf.afc hinj).space ∧
      NormedSpace.normalize '' (hf.afc hinj).space =
        NormedSpace.normalize '' frontier D ∧
      ∃ G : S ≃ₜ (hf.afc hinj).space, G.f8 ∧
        (∀ x : S, (G x : F) = f x) ∧
        (∀ x : S, B (G x) = A x) ∧
        (∀ x : S, C (G x) = 0 ↔ (x : E) ∈ P) ∧
        (∀ x : S, (H x : F) ∈ J.space → (G x : F) = H x) := by
  classical
  obtain ⟨g, ⟨T, hT, hTs, hgT⟩, hHg⟩ := hH.symm
  let N := hT.toFinset.sup Finset.card
  have hN (s : Finset F) (hs : s ∈ T.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hT.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨U, hU, hUT, _, hUC⟩ :=
    T.i4S hT hN C.toAffineMap
  have hUs : U.space = frontier D := hUT.aaN.trans hTs
  obtain ⟨L, M, hL, hLU, hML, hMs⟩ :=
    U.eCd J hU hJ (hJD.trans hUs.symm.subset)
  have hLT := hLU.trans hUT
  have hLC := hLU.eEk hUC
  have hLs : L.space = frontier D := hLT.aaN.trans hTs
  have hg : L.n9 g := hgT.cVI hLT.bDU
  have ag6 (y : L.space) : (H.symm ⟨y, hLs ▸ y.property⟩ : E) = g y :=
    hHg ⟨y, hLs ▸ y.property⟩
  have c0m : InjOn g L.space := by
    intro x hx y hy hxy
    have heq : H.symm ⟨x, hLs ▸ hx⟩ = H.symm ⟨y, hLs ▸ hy⟩ := by
      apply Subtype.ext
      simpa only [hHg] using hxy
    exact congrArg Subtype.val (H.symm.injective heq)
  have hlin := L.cLu brQ asP hLs.subset
  have hrad : InjOn (NormedSpace.normalize : F → F) L.space :=
    (brQ.bNb asP).mono hLs.subset
  have hscalar : L.n9 (A ∘ g) :=
    hg.postcomp A.toContinuousLinearMap.toContinuousAffineMap
  have ac41 (x : F) (hx : x ∈ L.vertices) : (A ∘ g) x < 0 ↔ B x < 0 := by
    let y : frontier D := ⟨x, hLs ▸ L.vertices_subset_space hx⟩
    have h := not_congr (hpos (H.symm y))
    simpa only [not_le, H.apply_symm_apply, hHg, Function.comp_apply] using h
  have ll8 (x : F) (hx : x ∈ L.vertices) : 0 < (A ∘ g) x ↔ 0 < B x := by
    let y : frontier D := ⟨x, hLs ▸ L.vertices_subset_space hx⟩
    have h := not_congr (hneg (H.symm y))
    simpa only [not_le, H.apply_symm_apply, hHg, Function.comp_apply] using h
  have ac42 : EqOn (A ∘ g) B M.vertices := by
    intro x hx
    let y : frontier D := ⟨x, hJD (hMs ▸ M.vertices_subset_space hx)⟩
    have h := i40 y (hMs ▸ M.vertices_subset_space hx)
    simpa only [hHg, Function.comp_apply] using h
  obtain ⟨r, hr, v, e, hv, hev, ac43, _, ju, hzero, hfix⟩ :=
    L.acQ8 M hML hL hlin hrad
      (A ∘ g) hscalar B C hLC ac41 ll8 ac42
  let R := L.cxv hlin hrad r hr
  have kv4 : InjOn v L.space := by
    intro x hx y hy hxy
    have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hev] using hxy
    exact congrArg Subtype.val (e.injective heq)
  have hRv : hv.afc kv4 = R := by
    have n8 (s : Finset F) (hs : s ∈ L.faces) :
        s.image v = s.image (fun x => r x • x) := by
      apply Finset.image_congr
      exact fun x hx => ac43 (L.ala hs hx)
    ext s
    rw [hv.aq0 kv4, L.acKe hlin hrad r hr]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, (n8 t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, n8 t ht⟩
  let K := hg.afc c0m
  have hK : K.faces.Finite := hg.apx c0m hL
  have hKs : K.space = S := by
    rw [hg.akX c0m, hLs]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hHg ⟨y, hy⟩]
      exact (H.symm ⟨y, hy⟩).property
    · intro hx
      refine ⟨H ⟨x, hx⟩, (H ⟨x, hx⟩).property, ?_⟩
      rw [← hHg, H.symm_apply_apply]
  let u := Function.invFunOn g L.space
  have hleft : LeftInvOn u g L.space := c0m.leftInvOn_invFunOn
  let f := v ∘ u
  have hf : K.n9 f := hg.fuV hv c0m hleft
  have hinj : InjOn f K.space := hg.gTO c0m kv4 hleft
  have a5l : hf.afc hinj = R :=
    (hg.acMp hv c0m kv4 hleft hf hinj).trans hRv
  let eg := hg.gTk c0m hL
  let G := (Homeomorph.setCongr hKs.symm).trans
    (eg.symm.trans (e.trans (Homeomorph.setCongr (congrArg SimplicialComplex.space a5l).symm)))
  have hG (x : S) : (G x : F) = f x := by
    let z : K.space := ⟨x, hKs.symm ▸ x.property⟩
    change (e (eg.symm z) : F) = v (u x)
    rw [hev, hg.ac0O c0m hL]
  refine ⟨K, f, hf, hinj, hK, hKs, ?_, ?_, ?_, G,
    ⟨f, ⟨K, hK, hKs, hf⟩, hG⟩, hG, ?_, ?_, ?_⟩
  · rw [a5l]
    exact fun _ hs => L.rFC hlin hrad r hr hs
  · rw [a5l]
    exact L.rFD hlin hrad r hr
  · rw [a5l, L.ge1 hlin hrad r hr, hLs]
  · intro x
    let z : K.space := ⟨x, hKs.symm ▸ x.property⟩
    have hgy : g (eg.symm z) = (x : E) :=
      congrArg Subtype.val (eg.apply_symm_apply z)
    change B (e (eg.symm z)) = A x
    rw [ju]
    exact congrArg A hgy
  · intro x
    let z : K.space := ⟨x, hKs.symm ▸ x.property⟩
    let y := eg.symm z
    have hgy : g y = (x : E) := congrArg Subtype.val (eg.apply_symm_apply z)
    have hpre : H.symm ⟨y, hLs ▸ y.property⟩ = x :=
      Subtype.ext ((ag6 y).trans hgy)
    have hy : (y : F) = (H x : F) := by
      have heq := congrArg H hpre
      rw [H.apply_symm_apply] at heq
      exact congrArg Subtype.val heq
    change C (e y) = 0 ↔ (x : E) ∈ P
    rw [hzero, hy]
    exact (adH x).symm
  · intro x hx
    let z : K.space := ⟨x, hKs.symm ▸ x.property⟩
    let y := eg.symm z
    have hgy : g y = (x : E) := congrArg Subtype.val (eg.apply_symm_apply z)
    have hpre : H.symm ⟨y, hLs ▸ y.property⟩ = x :=
      Subtype.ext ((ag6 y).trans hgy)
    have hy : (y : F) = (H x : F) := by
      have heq := congrArg H hpre
      rw [H.apply_symm_apply] at heq
      exact congrArg Subtype.val heq
    have hyJ : (y : F) ∈ J.space := hy.symm ▸ hx
    have hyM : (y : F) ∈ M.space := hMs.symm ▸ hyJ
    change (e y : F) = (H x : F)
    exact (hev y).trans ((hfix hyM).trans hy)
end Homeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E] [Qg E]
  {K : SimplicialComplex ℝ E} {s : Finset E} {g : E → ℝ × E}
theorem n9.acXs (hg : K.n9 g)
    (hgv : ∀ v ∈ K.vertices, g v = if v ∈ s then 0 else (1, v))
    {x y : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ (K.aaQ s).space)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    AffineMap.lineMap x y r ∈ (K.ags s).space ∧
      AffineMap.lineMap x y r ∉ affineSpan ℝ (s : Set E) ∧
      g (AffineMap.lineMap x y r) = (r, r • y) := by
  classical
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
  let u := s ∪ t
  have hu : u ∈ K.faces := ht.2.2
  obtain ⟨a, ha⟩ := hg u hu
  have hxU : x ∈ convexHull ℝ (u : Set E) := convexHull_mono Finset.subset_union_left hx
  have hyU : y ∈ convexHull ℝ (u : Set E) := convexHull_mono Finset.subset_union_right hyt
  have hzU : AffineMap.lineMap x y r ∈ convexHull ℝ (u : Set E) :=
    (convex_convexHull ℝ _).lineMap_mem hxU hyU ⟨hr.1.le, hr.2⟩
  have hvK (v : E) (hv : v ∈ u) : v ∈ K.vertices := by
    rw [vertices_eq]
    exact mem_biUnion hu hv
  have hazero : EqOn a.toAffineMap (AffineMap.const ℝ E (0 : ℝ × E)) (s : Set E) := by
    intro v hv
    change v ∈ s at hv
    have hvU : v ∈ u := Finset.mem_union_left t hv
    change a v = 0
    rw [← ha (subset_convexHull ℝ _ hvU), hgv v (hvK v hvU), if_pos hv]
  have hzero : ∀ z ∈ affineSpan ℝ (s : Set E), a z = 0 :=
    fun z hz => AffineMap.eqOn_affineSpan hazero hz
  let b : E →ᴬ[ℝ] ℝ × E :=
    (ContinuousAffineMap.const ℝ E (1 : ℝ)).prod (ContinuousAffineMap.id ℝ E)
  have acXt : EqOn a.toAffineMap b.toAffineMap (t : Set E) := by
    intro v hv
    have hvU : v ∈ u := Finset.mem_union_right s hv
    have hvs : v ∉ s := fun h => Finset.disjoint_left.mp ht.2.1 h hv
    change a v = (1, v)
    rw [← ha (subset_convexHull ℝ _ hvU), hgv v (hvK v hvU), if_neg hvs]
  have hay : a y = (1, y) :=
    AffineMap.eqOn_affineSpan acXt (convexHull_subset_affineSpan _ hyt)
  have oA : g (AffineMap.lineMap x y r) = (r, r • y) := by
    rw [ha hzU]
    change a.toAffineMap (AffineMap.lineMap x y r) = _
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (a x) (a y) r = _
    rw [hzero x (convexHull_subset_affineSpan _ hx), hay]
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  have acXu : u ∈ (K.ags s).faces := ⟨hu, by
    simpa only [u, ← Finset.union_assoc, Finset.union_self] using hu⟩
  refine ⟨(K.ags s).convexHull_subset_space acXu hzU, ?_, oA⟩
  intro acXv
  have he : (r, r • y) = (0 : ℝ × E) :=
    oA.symm.trans ((ha hzU).trans (hzero _ acXv))
  exact hr.1.ne' (congrArg Prod.fst he)
variable [FiniteDimensional ℝ E]
theorem kdw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (s : Finset E) :
    ∃ R : E → E,
      Qn R ((K.ags s).space \ (affineSpan ℝ (s : Set E) : Set E)) ∧
      MapsTo R ((K.ags s).space \ (affineSpan ℝ (s : Set E) : Set E))
        (K.aaQ s).space ∧
      ∀ x ∈ convexHull ℝ (s : Set E), ∀ y ∈ (K.aaQ s).space,
        ∀ r ∈ Ioc (0 : ℝ) 1,
          AffineMap.lineMap x y r ∈
            (K.ags s).space \ (affineSpan ℝ (s : Set E) : Set E) ∧
          R (AffineMap.lineMap x y r) = y := by
  classical
  obtain ⟨g, hg, hgv⟩ := K.cMj
    (fun v => if v ∈ s then (0 : ℝ × E) else (1, v))
  have cFh (v : E) (hv : v ∈ K.vertices) :
      g v = if v ∈ s then 0 else (1, v) := hgv hv
  let D := (K.ags s).space \ (affineSpan ℝ (s : Set E) : Set E)
  have hDK : D ⊆ K.space := by
    intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.1
    exact K.convexHull_subset_space ht.1 hxt
  let R : E → E := fun x => (g x).1⁻¹ • (g x).2
  have bK4 : Qn g D := (hg.continuousOn hK).mono hDK
  refine ⟨R, ?_, fun x hx => hg.acXw cFh hx.1 hx.2, ?_⟩
  · exact (bK4.fst.inv₀
      (fun x hx => (hg.rLS cFh (hDK hx) hx.2).ne')).smul bK4.snd
  · intro x hx y hy r hr
    obtain ⟨cje, cv8, oA⟩ := hg.acXs cFh hx hy hr
    refine ⟨⟨cje, cv8⟩, ?_⟩
    change (g (AffineMap.lineMap x y r)).1⁻¹ • (g (AffineMap.lineMap x y r)).2 = y
    rw [oA]
    simp only [smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
end Geometry.SimplicialComplex
end
section
open Set ContinuousLinearMap
open scoped Pointwise
namespace ContinuousLinearMap
variable {E F G : Type*} [Qa E] [Qb ℝ E]
  [Qa F] [Qb ℝ F] [Qa G] [Qb ℝ G]
theorem acYq (Q : E →L[ℝ] F) (e : E ≃L[ℝ] G) (p : E) (S : Set E) :
    InjOn (Q.comp e.symm.toContinuousLinearMap) ((fun x => e (x - p)) '' S) ↔
      InjOn Q S := by
  constructor
  · intro h x hx y hy he
    have he' : e (x - p) = e (y - p) := h (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy) (by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, map_sub] using
          congrArg (fun z => z - Q p) he)
    exact sub_left_inj.mp (e.injective he')
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    have he' : Q x - Q p = Q y - Q p := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, map_sub] using he
    rw [h hx hy (sub_left_inj.mp he')]
end ContinuousLinearMap
namespace Submodule
variable {E F : Type*} [Qa E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qb ℝ F]
noncomputable def cWO (L : Submodule ℝ E) (J : F →L[ℝ] ↥(Lᗮ)) :
    (F × L) →L[ℝ] E :=
  L.dKE.symm.toContinuousLinearMap.comp
    (J.prodMap (ContinuousLinearMap.id ℝ L))
theorem rLW (L : Submodule ℝ E) {J : F →L[ℝ] ↥(Lᗮ)}
    (hJ : Function.Injective J) : Function.Injective (L.cWO J) := by
  intro x y hxy
  have h := L.dKE.symm.injective hxy
  exact Prod.ext (hJ (congrArg (fun z : ↥(Lᗮ) × L => z.1) h))
    (congrArg (fun z : ↥(Lᗮ) × L => z.2) h)
end Submodule
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Qa F] [Qb ℝ F]
noncomputable def rLX (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (p : E)
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ)) :
    cjp ((affineSpan ℝ (s : Set E)).direction.cWO J)
        (K.ags s).space ≃ₜ
      g0w J
        ((affineSpan ℝ (s : Set E)).direction.cWN p ''
          (K.ags s).space) (affineSpan ℝ (s : Set E)).direction := by
  let L := (affineSpan ℝ (s : Set E)).direction
  let S := (K.ags s).space
  refine (L.dKE.arrowCongr
    (ContinuousLinearEquiv.refl ℝ (F × L))).toHomeomorph.subtype ?_
  intro Q
  change (Function.RightInverse (L.cWO J) Q ∧ InjOn Q S) ↔
    (Function.RightInverse (J.prodMap (ContinuousLinearMap.id ℝ L))
      (Q.comp L.dKE.symm.toContinuousLinearMap) ∧
      InjOn (Q.comp L.dKE.symm.toContinuousLinearMap)
        ((L.cWN p '' S) ×ˢ (univ : Set L)))
  apply and_congr Iff.rfl
  rw [← L.rL0 p S]
  exact ((Q.acYq L.dKE p (S + (L : Set E))).trans
    (K.acXA hs Q.toLinearMap)).symm
theorem acXX (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (p : E)
    (J : F →L[ℝ] ↥((affineSpan ℝ (s : Set E)).directionᗮ))
    [Qr (cjp J
      ((affineSpan ℝ (s : Set E)).direction.cWN p ''
        (K.ags s).space))] :
    Qr (cjp
      ((affineSpan ℝ (s : Set E)).direction.cWO J) (K.ags s).space) := by
  let := acYr J
    ((affineSpan ℝ (s : Set E)).direction.cWN p '' (K.ags s).space)
    (T := (affineSpan ℝ (s : Set E)).direction)
  exact (K.rLX hs p J).contractibleSpace
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem iYw
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (nZ : (convexHull ℝ (s : Set E) ∩ interior K.space).Nonempty) :
    ∃ t ∈ K.faces, s ⊆ t ∧ t.card = Module.finrank ℝ E + 1 := by
  obtain ⟨x, hxs, aga⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      isOpen_interior nZ
  obtain ⟨t, ht, htcard, hxt⟩ := K.dZM hK aga
  exact ⟨t, ht, K.aIr hs ht hxs hxt, htcard⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
theorem rgL
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : Module.finrank ℝ E = 2) (hcv : Convex ℝ K.space)
    (hne : (interior K.space).Nonempty) {x : E} (hx : x ∈ frontier K.space) :
    x ∈ K.vertices ∨ ∃ a b : E, a ≠ b ∧ ({a, b} : Finset E) ∈ K.faces ∧
      a ∈ frontier K.space ∧ b ∈ frontier K.space ∧ x ∈ openSegment ℝ a b := by
  have hxK : x ∈ K.space := (K.adC hK).isClosed.closure_eq ▸ hx.1
  obtain ⟨t, ht, htc, hxt⟩ := K.kmS hK hcv hne hxK
  have ht3 : t.card = 3 := by omega
  have hxf : x ∈ frontier (convexHull ℝ (t : Set E)) :=
    ⟨subset_closure hxt, fun h => hx.2 (interior_mono (K.convexHull_subset_space ht) h)⟩
  rw [K.kmU hdim ht ht3] at hxf
  obtain ⟨p, hp⟩ := mem_iUnion.mp hxf
  obtain ⟨he, hec, _⟩ := K.gWL ht ht3 p.property
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hec
  rw [heq] at he hp
  have acW : x ∈ segment ℝ a b := by simpa only [Finset.coe_pair, convexHull_pair] using hp
  have haK : a ∈ K.space := K.convexHull_subset_space he (subset_convexHull ℝ _ (by simp))
  have hbK : b ∈ K.space := K.convexHull_subset_space he (subset_convexHull ℝ _ (by simp))
  by_cases hax : a = x
  · exact Or.inl (hax ▸ K.down_closed he (by simp) (Finset.singleton_nonempty a))
  by_cases hbx : b = x
  · exact Or.inl (hbx ▸ K.down_closed he (by simp) (Finset.singleton_nonempty b))
  have hopen : x ∈ openSegment ℝ a b := mem_openSegment_of_ne_left_right hax hbx acW
  refine Or.inr ⟨a, b, hab, he, ⟨subset_closure haK, ?_⟩, ⟨subset_closure hbK, ?_⟩, hopen⟩
  · intro ha
    exact hx.2 (hcv.openSegment_interior_self_subset_interior ha hbK hopen)
  · intro hb
    exact hx.2 (hcv.openSegment_self_interior_subset_interior haK hb hopen)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem bNj (R Q : SimplicialComplex ℝ E)
    (hQR : Q ≤ R) {s : Finset E} (hs : s ∈ R.faces) {x : E}
    (hxs : x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hxQ : x ∈ Q.space) : s ∈ Q.faces := by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxQ
  exact Q.down_closed ht (R.aIr hs (hQR ht) hxs hxt)
    (R.nonempty_of_mem_faces hs)
variable [FiniteDimensional ℝ E]
theorem bYR (R B Q : SimplicialComplex ℝ E)
    (hBR : B ≤ R) (hQR : Q ≤ R) (oD : B.space ⊆ Q.space) : B ≤ Q := by
  intro s hs
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ (s : Set E))
    (Finset.coe_nonempty.mpr (B.nonempty_of_mem_faces hs)).convexHull
  exact R.bNj Q hQR (hBR hs) hx
    (oD (convexHull_subset_space hs (intrinsicInterior_subset hx)))
variable [Qg E]
theorem rL2 (J R B Q : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hdim : ∀ t ∈ J.faces, t.card ≤ 2)
    (hBR : B ≤ R) (hQR : Q ≤ R) (hB : B.space ⊆ J.space)
    {e : Finset E} (he : e ∈ J.faces) (bgi : e.card = 2)
    (hQ : Q.space = convexHull ℝ (e : Set E))
    {q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set E)))
    {s : Finset E} (hs : s ∈ B.faces) (hqs : q ∈ s) : s ∈ Q.faces := by
  classical
  let T := hJ.toFinset.filter (fun t => ¬ e ⊆ t)
  let D := ⋃ t ∈ T, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (T.finite_toSet.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hqD : q ∉ D := by
    intro h
    obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.mp h
    obtain ⟨htJ, hnot⟩ := Finset.mem_filter.mp ht
    exact hnot (J.aIr he (hJ.mem_toFinset.mp htJ) hq hqt)
  obtain ⟨x, hxs, hxD⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx
      hD.isOpen_compl ⟨q, subset_convexHull ℝ (s : Set E) hqs, hqD⟩
  have hxJ := hB (convexHull_subset_space hs (intrinsicInterior_subset hxs))
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hxJ
  have het : e ⊆ t := by
    by_contra h
    exact hxD (mem_iUnion₂.mpr ⟨t,
      Finset.mem_filter.mpr ⟨hJ.mem_toFinset.mpr ht, h⟩, hxt⟩)
  have eAR : e = t := Finset.eq_of_subset_of_card_le het (by rw [bgi]; exact hdim t ht)
  apply R.bNj Q hQR (hBR hs) hxs
  rw [hQ, eAR]
  exact hxt
theorem acYm (J R B Q : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hdim : ∀ t ∈ J.faces, t.card ≤ 2)
    (hBR : B ≤ R) (hQR : Q ≤ R) (hB : B.space = J.space)
    {e : Finset E} (he : e ∈ J.faces) (bgi : e.card = 2)
    (hQ : Q.space = convexHull ℝ (e : Set E))
    {q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set E))) :
    {s : Finset E | s ∈ B.faces ∧ q ∈ s} =
      {s : Finset E | s ∈ Q.faces ∧ q ∈ s} := by
  have hQB : Q ≤ B := R.bYR Q B hQR hBR (by
    rw [hQ, hB]
    exact convexHull_subset_space he)
  ext s
  exact ⟨fun hs => ⟨J.rL2 R B Q hJ hdim hBR hQR
    hB.subset he bgi hQ hq hs.1 hs.2, hs.2⟩,
    fun hs => ⟨hQB hs.1, hs.2⟩⟩
theorem acYb (J R B Q : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hdim : ∀ t ∈ J.faces, t.card ≤ 2)
    (hBR : B ≤ R) (hQR : Q ≤ R) (hB : B.space = J.space)
    {e : Finset E} (he : e ∈ J.faces) (bgi : e.card = 2)
    (hQ : Q.space = convexHull ℝ (e : Set E))
    {q : E} (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (e : Set E))) :
    {s : Finset E | s ∈ B.faces ∧ s.card = 2 ∧ q ∈ s} =
      {s : Finset E | s ∈ Q.faces ∧ s.card = 2 ∧ q ∈ s} := by
  have ab8 := J.acYm R B Q hJ hdim hBR hQR hB he bgi hQ hq
  ext s
  have hs := Set.ext_iff.mp ab8 s
  change (s ∈ B.faces ∧ q ∈ s) ↔ (s ∈ Q.faces ∧ q ∈ s) at hs
  exact ⟨fun h => ⟨(hs.mp ⟨h.1, h.2.2⟩).1, h.2⟩,
    fun h => ⟨(hs.mpr ⟨h.1, h.2.2⟩).1, h.2⟩⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aml.rGq
    {S X TX : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hX : IsClosed X)
    (hTX : TX ⊆ M.collar)
    (hmem : ∀ p : {p : E × ℝ | p.1 ∈ S ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)},
      (M.chart p : E) ∈ TX ↔ (p : E × ℝ).1 ∈ X) : Qh TX := by
  let D : Set (E × ℝ) :=
    {p | p.1 ∈ S ∩ {x | A x = 0} ∧ p.2 ∈ Icc 0 (M.upper p.1)}
  have hcopy := M.bG9
  obtain ⟨_, ⟨K, hK, hKD, _⟩, _⟩ := hcopy
  have hD : Qh D := by
    dsimp only [D]
    rw [← hKD]
    exact K.adC hK
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let B : Set D := {p | (p : E × ℝ).1 ∈ X}
  have hB : IsClosed B := hX.preimage (continuous_fst.comp continuous_subtype_val)
  let f : D → E := fun p => M.chart p
  have hf : Ql f := continuous_subtype_val.comp M.chart.continuous
  have himage : f '' B = TX := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hmem p).mpr hp
    · intro hx
      let p := M.chart.symm ⟨x, hTX hx⟩
      have hp : (M.chart p : E) = x := congrArg Subtype.val (M.chart.apply_symm_apply _)
      exact ⟨p, (hmem p).mp (hp.symm ▸ hx), hp⟩
  exact himage ▸ hB.isCompact.image hf
end Geometry
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem qUK
    {X Y : Type*} [Qe X] [Qe Y]
    {T V : Set X} (hVT : V ⊆ T)
    (hV : IsOpen ((Subtype.val : T → X) ⁻¹' V))
    (Q : Qc T Y) (p : V)
    (hp : (⟨p, hVT p.property⟩ : T) ∈ Q.source) :
    ∃ q : Qc V Y,
      q.source = (fun x : V => (⟨x, hVT x.property⟩ : T)) ⁻¹' Q.source ∧
      q.target = Q.target ∩ {y | (Q.symm y : X) ∈ V} ∧
      p ∈ q.source ∧
      (∀ x : V, q x = Q ⟨x, hVT x.property⟩) ∧
      ∀ y ∈ q.target, (q.symm y : X) = (Q.symm y : X) := by
  let U : TopologicalSpace.Opens T := ⟨(Subtype.val : T → X) ⁻¹' V, hV⟩
  let H : V ≃ₜ U := {
    toFun := fun x => ⟨⟨x, hVT x.property⟩, x.property⟩
    invFun := fun x => ⟨(x : T), x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let hU : Nonempty U := ⟨H p⟩
  let q := H.toOpenPartialHomeomorph.trans (Q.subtypeRestr hU)
  refine ⟨q, ?_, ?_, ?_, fun _ => rfl, ?_⟩
  · ext x
    change (x ∈ Set.univ ∧ H x ∈ (Q.subtypeRestr hU).source) ↔ _
    simp only [mem_univ, true_and, subtypeRestr_source, mem_preimage]
    rfl
  · ext y
    change (y ∈ (Q.subtypeRestr hU).target ∧
      (Q.subtypeRestr hU).symm y ∈ Set.univ) ↔ _
    simp only [mem_univ, and_true]
    simp only [subtypeRestr_def, trans_target,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    rfl
  · refine ⟨mem_univ _, ?_⟩
    change H p ∈ (Q.subtypeRestr hU).source
    rw [subtypeRestr_source]
    exact hp
  · intro y hy
    have hy' : y ∈ (Q.subtypeRestr hU).target := hy.1
    exact congrArg Subtype.val (Q.subtypeRestr_symm_apply hU hy')
variable {E F : Type*}
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
theorem aaLo
    {T V : Set E} (hVT : V ⊆ T)
    (hV : IsOpen ((Subtype.val : T → E) ⁻¹' V))
    (Q : V → Qc T F)
    (A : V → Set E) (C : V → Set F) (f : V → E → F) (g : V → F → E)
    (hp : ∀ p : V, (⟨p, hVT p.property⟩ : T) ∈ (Q p).source)
    (hf : ∀ p, fF (f p) (A p))
    (hg : ∀ p, fF (g p) (C p))
    (hQs : ∀ p x, x ∈ (Q p).source → (x : E) ∈ A p)
    (hQt : ∀ p, (Q p).target ⊆ interior (C p))
    (hQf : ∀ p x, x ∈ (Q p).source → Q p x = f p x)
    (hQg : ∀ p y, y ∈ (Q p).target → ((Q p).symm y : E) = g p y) :
    ∃ q : V → Qc V F,
      (∀ p, p ∈ (q p).source) ∧
      (∀ p r, (q p).symm.trans (q r) ∈ jz F) ∧
      (∀ p, (q p).source =
        (fun x : V => (⟨x, hVT x.property⟩ : T)) ⁻¹' (Q p).source) ∧
      (∀ p, (q p).target = (Q p).target ∩ {y | ((Q p).symm y : E) ∈ V}) ∧
      (∀ p x, x ∈ (q p).source → q p x = f p x) ∧
      ∀ p y, y ∈ (q p).target → ((q p).symm y : E) = g p y := by
  classical
  choose q hqs hqt hqp hqf hqg using
    fun p : V => qUK hVT hV (Q p) p (hp p)
  have yI (p : V) (x : V) (hx : x ∈ (q p).source) : q p x = f p x := by
    rw [hqf]
    rw [hqs p] at hx
    exact hQf p _ hx
  have yQ (p : V) (y : F) (hy : y ∈ (q p).target) :
      ((q p).symm y : E) = g p y :=
    (hqg p y hy).trans (hQg p y (((hqt p) ▸ hy).1))
  refine ⟨q, hqp, ?_, hqs, hqt, yI, yQ⟩
  intro p r
  apply (q p).aaLF
    (q r) (hf r) (hg p)
  · intro x hx
    exact hQs r _ ((hqs r) ▸ hx)
  · intro y hy
    exact hQt p (((hqt p) ▸ hy).1)
  · exact yI r
  · exact yQ p
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
theorem qQz
    {E : Type*} [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    [Qg E]
    (J M : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hM : M.faces.Finite)
    (hMJ : M.space ⊆ J.space) (hbound : ∀ a ∈ M.faces, a.card ≤ 3)
    {p : E} (hpM : p ∈ M.space) (hpJ : p ∈ interior J.space) :
    ∃ K L : SimplicialComplex ℝ E,
      K.faces.Finite ∧ K.aqi J ∧ K.space = J.space ∧
      L ≤ K ∧ L.faces.Finite ∧ L.space = M.space ∧
      (∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces) ∧
      p ∈ K.vertices ∧ p ∈ L.vertices ∧ p ∈ interior K.space ∧
      (∀ a ∈ L.faces, a.card ≤ 3) ∧ (L.link p).space ⊆ (K.link p).space := by
  classical
  obtain ⟨D, hD, hDs, _⟩ := dtt
    (fun _ : Unit => ({p} : Finset E)) (fun _ => affineIndependent_of_subsingleton ℝ _)
  have hDp : D.space = {p} := by simpa using hDs
  let B : Bool → SimplicialComplex ℝ E := fun b => if b then M else D
  have hB : ∀ b, (B b).faces.Finite := by
    intro b
    cases b <;> simp only [B, Bool.false_eq_true, ↓reduceIte]
    · exact hD
    · exact hM
  have hBJ : ∀ b, (B b).space ⊆ J.space := by
    intro b
    cases b <;> simp only [B, Bool.false_eq_true, ↓reduceIte]
    · rw [hDp]
      exact singleton_subset_iff.mpr (hMJ hpM)
    · exact hMJ
  obtain ⟨K, C, hK, hKJ, hC⟩ := J.b27 hJ B hB hBJ
  let L := C true
  have hLK : L ≤ K := (hC true).1
  have hL : L.faces.Finite := hK.subset hLK
  have hLM : L.space = M.space := by simpa only [B, ↓reduceIte] using (hC true).2.1
  have kL : ∀ a ∈ K.faces, (∀ v ∈ a, v ∈ L.vertices) → a ∈ L.faces := (hC true).2.2
  have hpoint : (C false).space = {p} := by
    simpa only [B, Bool.false_eq_true, ↓reduceIte, hDp] using (hC false).2.1
  have hpC : p ∈ (C false).space := hpoint.symm ▸ mem_singleton p
  obtain ⟨a, ha, _⟩ := mem_space_iff.mp hpC
  obtain ⟨v, hv⟩ := (C false).nonempty_of_mem_faces ha
  have hvp : v = p := hpoint.subset ((C false).subset_space ha hv)
  have hpK : p ∈ K.vertices := hvp ▸ K.down_closed ((hC false).1 ha)
    (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  have hpL : p ∈ L.vertices := by
    obtain ⟨a, ha, hpa⟩ := mem_space_iff.mp (hLM.symm.subset hpM)
    have b0E : p ∈ a := (K.vertex_mem_convexHull_iff hpK (hLK ha)).mp hpa
    exact L.down_closed ha (Finset.singleton_subset_iff.mpr b0E) (Finset.singleton_nonempty p)
  have hLb : ∀ a ∈ L.faces, a.card ≤ 3 := fun a ha =>
    L.dta M hM ha
      ((L.convexHull_subset_space ha).trans hLM.subset) hbound
  refine ⟨K, L, hK, hKJ, hKJ.aaN, hLK, hL, hLM, kL, hpK, hpL,
    by simpa only [hKJ.aaN] using hpJ, hLb, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_space_iff.mp hx
  exact (K.link p).convexHull_subset_space ⟨hLK ha.1, ha.2.1, hLK ha.2.2⟩ hxa
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem mE0
    {E X : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] [Qg E] [Qe X]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {s : Finset E} (hs : s ∈ K.faces) (hs3 : s.card = 3)
    (Q : Qc X V3) (A : E →ᴬ[ℝ] V3)
    (hmap : MapsTo g (convexHull ℝ (s : Set E)) Q.source)
    (hA : EqOn (Q ∘ g) A (convexHull ℝ (s : Set E))) :
    ∃ (F : (ℝ × ℝ) →ᴬ[ℝ] V3) (R : V3 →ᴬ[ℝ] (ℝ × ℝ)),
      Function.LeftInverse R F ∧
      EqOn (F ∘ R) id (affineSpan ℝ (A '' (s : Set E))) := by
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
  let T₀ := hf.afc hAi
  have ht : s.image A ∈ T₀.faces :=
    (hf.aq0 hAi).symm ▸ mem_image_of_mem (fun t : Finset E => t.image A) hs₀
  have ht3 : (s.image A).card = 3 := by
    rw [Finset.card_image_of_injOn (hAi.mono (K₀.subset_space hs₀)), hs3]
  obtain ⟨v0, v1, v2, h01, h02, h12, am4⟩ := Finset.card_eq_three.mp ht3
  have n8 : ({v0, v1, v2} : Set V3) = A '' (s : Set E) := by
    simpa only [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] using
      (congrArg (fun t : Finset V3 => (t : Set V3)) am4).symm
  obtain ⟨F, R, hRF, hFR, _⟩ := T₀.gRl h01 h02 h12 (by
    convert ht using 1
    ext x
    simp only [am4, Finset.mem_insert, Finset.mem_singleton])
  refine ⟨F, R, hRF, ?_⟩
  simpa only [n8] using hFR
end PoincareMT.aY
end
section
open Set Metric
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] [Qg E]
  [Qa F] [Qb ℝ F] [FiniteDimensional ℝ F]
  {ι κ : Type*} [Finite ι] [Finite κ]
theorem mHy
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (J : κ → SimplicialComplex ℝ E) (hJ : ∀ a, (J a).faces.Finite)
    (hJK : ∀ a, (J a).space ⊆ K.space)
    (N : ι → SimplicialComplex ℝ E)
    (hNK : ∀ i, (N i).space ⊆ K.space)
    (W : ι → Set K.space) (hW : ∀ i, IsOpen (W i))
    (hcover : ∀ x : K.space, ∃ i, x ∈ W i)
    (hWN : ∀ i, Subtype.val '' W i ⊆ (N i).space)
    (f : ι → E → F) (hf : ∀ i, fF (f i) (N i).space) :
    ∃ (R : SimplicialComplex ℝ E) (L : κ → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      (∀ a, L a ≤ R ∧ (L a).space = (J a).space ∧
        ∀ s ∈ R.faces, (∀ v ∈ s, v ∈ (L a).vertices) → s ∈ (L a).faces) ∧
      ∀ p ∈ R.vertices, ∃ i,
        (∀ x : K.space, (x : E) ∈ (R.jZ p).space → x ∈ W i) ∧
        (R.jZ p).space ⊆ (N i).space ∧
        (R.jZ p).n9 (f i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose g hg hgf _ _ using fun i =>
    (hf i).ds8 K hK (hNK i) isOpen_univ (subset_univ _)
  obtain ⟨T, hT, hTK, hgT⟩ := fF.f6J K hK hg
  obtain ⟨S, hS, hSK, hST⟩ := K.dgp T hK hT hTK.symm
  have hgS (i : ι) : S.n9 (g i) :=
    (hST.a50 hgT).postcomp
      (ContinuousLinearMap.proj i : (ι → F) →L[ℝ] F).toContinuousAffineMap
  obtain ⟨delta, hdelta, ac6⟩ := K.mHB hK W hW hcover
  let n := hS.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ S.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hS.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨A, hA, hAS, _, hdiam⟩ := S.gRL hS hn hdelta
  have hAK := hAS.trans hSK
  obtain ⟨R, L, hR, hRA, hL⟩ := A.b27 hA J hJ
    (fun a x hx => hAK.aaN.symm.subset (hJK a hx))
  have hRK := hRA.trans hAK
  have mHC (s : Finset E) (hs : s ∈ R.faces) :
      diam (convexHull ℝ (s : Set E)) ≤ delta := by
    obtain ⟨t, ht, hst⟩ := hRA.bDU s hs
    exact (diam_mono hst (t.finite_toSet.isCompact_convexHull ℝ).isBounded).trans
      (hdiam t ht)
  refine ⟨R, L, hR, hRK, hL, ?_⟩
  intro p hp
  have ab8 : R.ags {p} = R.jZ p := by
    ext s
    simp only [ags, jZ, Finset.singleton_union]
  obtain ⟨i, hi⟩ := ac6 R hRK mHC p hp
  have hWi (x : K.space) (hx : (x : E) ∈ (R.jZ p).space) : x ∈ W i :=
    hi x (ab8.symm ▸ hx)
  have hsub : (R.jZ p).space ⊆ (N i).space := by
    intro x hx
    have hxR : x ∈ R.space := by
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      exact R.convexHull_subset_space hs.1 hxs
    let xK : K.space := ⟨x, hRK.aaN.subset hxR⟩
    exact hWN i ⟨xK, hWi xK hx, rfl⟩
  have hgR : R.n9 (g i) := (hRA.trans hAS).a50 (hgS i)
  refine ⟨i, hWi, hsub, ?_⟩
  exact (show (R.jZ p).n9 (g i) from
    fun s hs => hgR s hs.1).congr (fun x hx => hgf i (hsub hx))
end Geometry.SimplicialComplex
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
universe u
namespace PoincareMT.aY.bGY
variable {X : Type u} [Qe X] (τ : X ≃ₜ X)
  (hτ : Function.Involutive τ)
def eB1 : Setoid X where
  r x y := x = y ∨ x = τ y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((congrArg τ h).trans (hτ y)).symm
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (hxy.trans (congrArg τ hyz))
      · exact Or.inl (hxy.trans ((congrArg τ hyz).trans (hτ z)))
abbrev Model := Quotient (eB1 τ hτ)
def projection : X → Model τ hτ := Quotient.mk (eB1 τ hτ)
theorem clW (x y : X) :
    projection τ hτ x = projection τ hτ y ↔ x = y ∨ x = τ y := Quotient.eq
theorem mHS (x : X) : projection τ hτ (τ x) = projection τ hτ x :=
  Quotient.sound (Or.inr rfl)
theorem continuous_projection : Ql (projection τ hτ) := continuous_quotient_mk'
theorem qQN : IsClosedMap (projection τ hτ) := by
  intro A hA
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  have he : projection τ hτ ⁻¹' (projection τ hτ '' A) = A ∪ τ ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rcases (clW τ hτ y x).mp he with he | he
      · exact Or.inl (he ▸ hy)
      · exact Or.inr (by change τ x ∈ A; exact he ▸ hy)
    · rintro (h | h)
      · exact ⟨x, h, rfl⟩
      · exact ⟨τ x, h, mHS τ hτ x⟩
  change IsClosed (projection τ hτ ⁻¹' (projection τ hτ '' A))
  rw [he]
  exact hA.union (hA.preimage τ.continuous)
instance [T2Space X] : T2Space (Model τ hτ) := by
  have hq := Poincare.Topology.fj6 (eB1 τ hτ) τ
    τ.continuous (fun _ _ => Iff.rfl)
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have he : {z : X × X | projection τ hτ z.1 = projection τ hτ z.2} =
      {z | z.1 = z.2} ∪ {z | z.1 = τ z.2} := by
    ext z
    exact clW τ hτ z.1 z.2
  change IsClosed {z : X × X | projection τ hτ z.1 = projection τ hτ z.2}
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (τ.continuous.comp continuous_snd))
theorem kdS [T2Space X] (hfree : ∀ x, τ x ≠ x) :
    IsCoveringMap (projection τ hτ) := by
  have hl := Poincare.Topology.Orientation.ProjectivePlane.mHT
    (eB1 τ hτ) τ hτ (fun x => (hfree x).symm) (fun _ _ => Iff.rfl)
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply (qQN τ hτ).isCoveringMapOn_of_isLocalHomeomorphOn
  · intro y _
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
    have he : projection τ hτ ⁻¹' {projection τ hτ a} = {a, τ a} := by
      ext x
      exact clW τ hτ x a
    change (projection τ hτ ⁻¹' {projection τ hτ a}).Finite
    rw [he]
    exact (finite_singleton _).insert _
  · rw [preimage_univ]
    exact hl.isLocalHomeomorphOn
end PoincareMT.aY.bGY
end
end
section
open CategoryTheory
open scoped BigOperators
universe u
namespace PoincareMT.aY.a2b
variable {V I : Type u} [Fintype V] [Fintype I] [Qg V] [Qg I]
noncomputable def qQQ (ends : I → Bool → V) (v : V) :=
  f5y ends ⟨vertex v, fsA ends v⟩
noncomputable def mHU (ends : I → Bool → V)
    (R : ModuleCat.{u} (ZMod 2)) :=
  qQR R (TopCat.of (dHI ends).asf)
    ends (qQQ ends) (iOa ends)
theorem qQS (ends : I → Bool → V)
    (R : ModuleCat.{u} (ZMod 2)) (w : I → ZMod 2)
    (z : LinearMap.ker (ccY (K := ZMod 2) ends)) :
    mHU ends R z ≫ (e07 ends w).e08 R =
      (∑ i, z.val i * w i) • 𝟙 R := by
  calc
    _ = (∑ i, z.val i * (e07 ends w).bpy (iOa ends i)) •
        𝟙 R := (e07 ends w).aazK R ends
          (qQQ ends) (iOa ends) z
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [aazL]
theorem aazM (ends : I → Bool → V) :
    Function.Injective (mHU ends
      (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))) := by
  intro z z' h
  apply Subtype.ext
  funext i
  let R := ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))
  have he := congrArg
    (fun f => f ≫ (e07 ends (Pi.single i 1)).e08 R) h
  rw [qQS, qQS] at he
  simp [Pi.single_apply] at he
  have hv := congrArg (fun f : R ⟶ R => (f (ULift.up 1)).down) he
  change z.val i * 1 = z'.val i * 1 at hv
  simpa using hv
noncomputable def qQT (ends : I → Bool → V) :
    LinearMap.ker (ccY (K := ZMod 2) ends) →ₗ[ZMod 2]
      ↑((TopCat.toSSet.obj (TopCat.of (dHI ends).asf)).homology
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) 1) where
  toFun z := mHU ends _ z (ULift.up 1)
  map_add' x y := by
    rw [map_add]
    rfl
  map_smul' a z := by
    rw [map_smul]
    rfl
theorem aazN (ends : I → Bool → V) :
    Function.Injective (qQT ends) := by
  intro z z' h
  apply aazM ends
  ext x
  have hx : x = x.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
    ext
    simp
  rw [hx, map_smul, map_smul]
  exact congrArg (x.down • ·) h
end PoincareMT.aY.a2b
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory Limits
open scoped Topology
namespace PoincareMT.aY.mIh
abbrev Cover := aZ × unitInterval
def a0O : Cover ≃ₜ Cover := (Homeomorph.neg aZ).prodCongr
  unitInterval.symmHomeomorph
theorem eai : Function.Involutive a0O := fun z =>
  Prod.ext (neg_neg z.1) (unitInterval.symm_symm z.2)
def eB1 : Setoid Cover where
  r x y := x = y ∨ x = a0O y
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · intro x y h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr ((congrArg a0O h).trans (eai y)).symm
    · intro x y z hxy hyz
      rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
      · exact Or.inl (hxy.trans hyz)
      · exact Or.inr (hxy.trans hyz)
      · exact Or.inr (hxy.trans (congrArg a0O hyz))
      · exact Or.inl (hxy.trans ((congrArg a0O hyz).trans (eai z)))
abbrev Model := _root_.Quotient eB1
def projection : Cover → Model := _root_.Quotient.mk eB1
theorem clW (x y : Cover) :
    projection x = projection y ↔ x = y ∨ x = a0O y := Quotient.eq
instance : T2Space Model := by
  have hq := Poincare.Topology.fj6 eB1 a0O
    a0O.continuous (fun _ _ => Iff.rfl)
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have he : {z : Cover × Cover | projection z.1 = projection z.2} =
      {z | z.1 = z.2} ∪ {z | z.1 = a0O z.2} := by
    ext z
    exact clW z.1 z.2
  change IsClosed {z : Cover × Cover | projection z.1 = projection z.2}
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst (a0O.continuous.comp continuous_snd))
def midpoint : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
theorem aaAG : unitInterval.symm midpoint = midpoint := by
  apply Subtype.ext
  norm_num [midpoint, unitInterval.symm]
end PoincareMT.aY.mIh
end
end
section
open Set
namespace PoincareMT.aY
theorem aamW
    {X κ : Type*} [Qe X] [Finite κ]
    {A : κ → Type*} [∀ i, Qe (A i)]
    (R Q : Set X) (O : κ → Set X)
    (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i, O i) (hcQ : IsClosed Q)
    (hCR : ∀ i, closure (O i) ⊆ R)
    (hdis : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (hO : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    ∃ F : C(unitInterval × b21 R W, b21 R W),
      (∀ x, F (0, x) = x) ∧
      (∀ x, ((F (1, x)).val : X) ∈ Q) ∧
      (∀ s x, (x.val : X) ∈ Q → F (s, x) = x) := by
  classical
  let U := b21 R W
  let P : Option κ → Set (unitInterval × U) := fun j => match j with
    | none => {z | (z.2.val : X) ∈ Q}
    | some i => {z | (z.2.val : X) ∈ closure (O i)}
  let coord (i : κ) (z : P (some i)) : A i × unitInterval :=
    (W i).symm ⟨z.val.2.val, z.property⟩
  have hc (i : κ) : Ql (coord i) :=
    (W i).symm.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  have ht (i : κ) (z : P (some i)) :
      ((coord i z).2 : ℝ) < 1 / 4 ∨ (3 / 4 : ℝ) < (coord i z).2 := by
    apply (kbN R W hCR hdis i (coord i z)).mp
    simpa only [coord, Homeomorph.apply_symm_apply] using z.val.2.property
  let tm (i : κ) (z : P (some i)) : dXr := ⟨(coord i z).2, ht i z⟩
  have htm (i : κ) : Ql (tm i) := ((hc i).snd).subtype_mk _
  let H : ∀ j, C(P j, X) := fun j => match j with
    | none => ⟨fun z => z.val.2.val,
        continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))⟩
    | some i => ⟨fun z => W i ((coord i z).1, dfY z.val.1 (tm i z)),
        continuous_subtype_val.comp ((W i).continuous.comp
          ((hc i).fst.prodMk (aalK.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk (htm i)))))⟩
  have hnot (i : κ) (x : closure (O i)) :
      (x : X) ∈ Q ↔ (x : X) ∉ O i := by
    rw [hQ]
    simp only [mem_sdiff, hCR i x.property, true_and]
    constructor
    · exact fun hx hi => hx (mem_iUnion.mpr ⟨i, hi⟩)
    · intro hx hf
      obtain ⟨j, hj⟩ := mem_iUnion.mp hf
      by_cases he : i = j
      · exact hx (he ▸ hj)
      · exact disjoint_left.mp (hdis he) x.property (subset_closure hj)
  have hfix (i : κ) (z : P (some i)) (hz : (z.val.2.val : X) ∈ Q) :
      H (some i) z = z.val.2.val := by
    have hn : ¬ ((0 : ℝ) < (coord i z).2 ∧ ((coord i z).2 : ℝ) < 1) := by
      rw [← hO i]
      simpa only [coord, Homeomorph.apply_symm_apply] using
        (hnot i ⟨z.val.2.val, z.property⟩).mp hz
    have he : (coord i z).2 = 0 ∨ (coord i z).2 = 1 := by
      by_cases hh : ((coord i z).2 : ℝ) = 0
      · exact Or.inl (Subtype.ext hh)
      · right
        apply Subtype.ext
        have := (coord i z).2.property
        have hp : (0 : ℝ) < (coord i z).2 := lt_of_le_of_ne this.1 (Ne.symm hh)
        have := not_lt.mp (fun hh => hn ⟨hp, hh⟩)
        exact le_antisymm (coord i z).2.property.2 this
    change (W i ((coord i z).1, dfY z.val.1 (tm i z)) : X) = _
    rw [aalO _ _ he]
    exact congrArg Subtype.val ((W i).apply_symm_apply _)
  have hagree : ∀ j k z (hj : z ∈ P j) (hk : z ∈ P k),
      H j ⟨z, hj⟩ = H k ⟨z, hk⟩ := by
    intro j k z hj hk
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some i => exact (hfix i ⟨z, hk⟩ hj).symm
    | some i =>
      cases k with
      | none => exact hfix i ⟨z, hj⟩ hk
      | some j =>
        by_cases he : i = j
        · subst j; rfl
        · exact False.elim (disjoint_left.mp (hdis he) hj hk)
  have hcover : ⋃ j, P j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    by_cases hz : (z.2.val : X) ∈ Q
    · exact ⟨none, hz⟩
    · have hx : (z.2.val : X) ∈ ⋃ i, O i := by
        by_contra hn
        exact hz (hQ ▸ ⟨z.2.val.property, hn⟩)
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨some i, subset_closure hi⟩
  let G := Set.liftCover P (fun j => H j) hagree hcover
  have hval (j : Option κ) (z : P j) : G z = H j z := Set.liftCover_coe z
  have hG : Ql G := by
    apply (locallyFinite_of_finite P).continuous hcover
    · intro j
      cases j with
      | none => exact hcQ.preimage (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))
      | some i => exact isClosed_closure.preimage (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_snd))
    · intro j
      rw [continuousOn_iff_continuous_domRestrict]
      have he : (P j).domRestrict G = H j := funext (hval j)
      rw [he]
      exact (H j).continuous
  have hGR (z : unitInterval × U) : G z ∈ R := by
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover z
    rw [hval j ⟨z, hj⟩]
    cases j with
    | none => exact z.2.val.property
    | some i => exact hCR i (W i _).property
  have hGU (z : unitInterval × U) : (⟨G z, hGR z⟩ : R) ∈ U := by
    change G z ∉ ⋃ i, dXs (W i)
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover z
    rw [hval j ⟨z, hj⟩]
    cases j with
    | none => exact z.2.property
    | some i =>
      exact (kbN R W hCR hdis i _).mpr
        (aalL z.1 (tm i ⟨z, hj⟩))
  let F : C(unitInterval × U, U) :=
    ⟨fun z => ⟨⟨G z, hGR z⟩, hGU z⟩, (hG.subtype_mk _).subtype_mk _⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover (0, x)
    change G (0, x) = (x.val : X)
    rw [hval j ⟨(0, x), hj⟩]
    cases j with
    | none => rfl
    | some i =>
      change (W i ((coord i ⟨(0, x), hj⟩).1,
        dfY 0 (tm i ⟨(0, x), hj⟩)) : X) = _
      rw [aalM]
      exact congrArg Subtype.val ((W i).apply_symm_apply _)
  · intro x
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hcover (1, x)
    change G (1, x) ∈ Q
    rw [hval j ⟨(1, x), hj⟩]
    cases j with
    | none => exact hj
    | some i =>
      apply (hnot i (W i _)).mpr
      rw [hO i]
      change ¬ ((0 : ℝ) < dfY 1 (tm i ⟨(1, x), hj⟩) ∧
        (dfY 1 (tm i ⟨(1, x), hj⟩) : ℝ) < 1)
      rw [aalN]
      unfold ds4
      split_ifs <;> norm_num
  · intro s x hx
    apply Subtype.ext
    apply Subtype.ext
    exact hval none ⟨(s, x), hx⟩
end PoincareMT.aY
end
section
open Set Module
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aakC
    (A T : SimplicialComplex ℝ E) (hA : A.faces.Finite) (hT : T.faces.Finite)
    (hdim : finrank ℝ E = 3) (hcard : ∀ s ∈ A.faces, s.card ≤ 3)
    (aeu : Disjoint A.space T.vertices) {Z : Set E}
    (arx : ∀ s ∈ A.faces,
      convexHull ℝ (s : Set E) ⊆ Z ∨
        ∀ t ∈ T.faces, affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ ∨
          Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
            (convexHull ℝ (t : Set E)))
    {t : Finset E} (ht : t ∈ T.faces) (htc : t.card = 2)
    {p : E} (hpA : p ∈ A.space) (hpt : p ∈ convexHull ℝ (t : Set E))
    (hpZ : p ∉ Z) :
    ∃ (U : Set E) (F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E),
      IsOpen U ∧ p ∈ U ∧ F 0 = p ∧
        (∀ z, F z ∈ U → (F z ∈ A.space ↔ z.2 = 0)) ∧
        ∀ z, F z ∈ U → (F z ∈ convexHull ℝ (t : Set E) ↔ z.1 = 0) := by
  classical
  obtain ⟨s, hs, hps⟩ := A.aYl hA hpA
  have hspan : affineSpan ℝ ((s : Set E) ∪ (t : Set E)) = ⊤ := by
    rcases arx s hs with hZ | hpos
    · exact (hpZ (hZ (intrinsicInterior_subset hps))).elim
    · rcases hpos t ht with hspan | hdisjoint
      · exact hspan
      · exact (Set.disjoint_left.mp hdisjoint hps hpt).elim
  let P := affineSpan ℝ (s : Set E)
  let Q := affineSpan ℝ (t : Set E)
  have hpP : p ∈ P :=
    convexHull_subset_affineSpan (s := (s : Set E)) (intrinsicInterior_subset hps)
  have hpQ : p ∈ Q := convexHull_subset_affineSpan (s := (t : Set E)) hpt
  have hPQ : P ⊔ Q = ⊤ := by
    rw [← AffineSubspace.span_union]
    exact hspan
  have c8f : finrank ℝ P.direction ≤ 2 :=
    cUY (A.nonempty_of_mem_faces hs) (hcard s hs)
  have bsX : finrank ℝ Q.direction ≤ 1 :=
    cUY (T.nonempty_of_mem_faces ht) (by omega)
  have hrank := P.f5w Q hpP hpQ hPQ
  have hP : finrank ℝ P.direction = 2 := by omega
  have hQ : finrank ℝ Q.direction = 1 := by omega
  have hsc : s.card = 3 := by
    have afxB := hcard s hs
    by_contra hne
    have jG : finrank ℝ P.direction ≤ 1 :=
      cUY (A.nonempty_of_mem_faces hs) (by omega)
    omega
  have hmax : ∀ b ∈ A.faces, s ⊆ b → b = s := by
    intro b hb hsb
    exact (Finset.eq_of_subset_of_card_le hsb (by have := hcard b hb; omega)).symm
  have aakD : p ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)) := by
    obtain ⟨u, hu, hpu⟩ := T.aYl hT
      (T.convexHull_subset_space ht hpt)
    have hut := T.aIr hu ht hpu hpt
    have afxC := Finset.card_le_card hut
    have afxD := Finset.card_pos.mpr (T.nonempty_of_mem_faces hu)
    have huc : u.card = 2 := by
      by_contra hne
      have hone : u.card = 1 := by omega
      obtain ⟨v, huv⟩ := Finset.card_eq_one.mp hone
      have hpv : p = v := by
        simpa only [huv, Finset.coe_singleton, convexHull_singleton,
          Set.mem_singleton_iff] using (intrinsicInterior_subset hpu)
      have hv : v ∈ T.vertices := by
        change {v} ∈ T.faces
        simpa only [huv] using hu
      exact Set.disjoint_left.mp aeu (hpv ▸ hpA) hv
    have aakE : u = t := Finset.eq_of_subset_of_card_le hut (by omega)
    simpa only [aakE] using hpu
  obtain ⟨U, hU, hpU, hUA⟩ := A.eZ0 hA hs hmax hps
  obtain ⟨V, hV, hpV, hVQ⟩ :=
    Set.mCJ aakD
  obtain ⟨F, hF, hFP, hFQ⟩ :=
    P.aakF Q hdim hP hQ hpP hpQ hPQ
  refine ⟨U ∩ V, F, hU.inter hV, ⟨hpU, hpV⟩, hF, ?_, ?_⟩
  · intro z hz
    exact (hUA (F z) hz.1).trans (hFP z)
  · intro z hz
    have hlocal : F z ∈ convexHull ℝ (t : Set E) ↔ F z ∈ Q := by
      simpa only [affineSpan_convexHull] using hVQ (F z) hz.2
    exact hlocal.trans (hFQ z)
end Geometry.SimplicialComplex
end
section
open Set Geometry Metric
namespace Geometry.SimplicialComplex
local notation "C3" => ((ℝ × ℝ) × ℝ)
private theorem aaGi
    (ell : C3 →ᴬ[ℝ] ℝ) (w : C3)
    (hw : ell.contLinear w = 1) (eB7 : w.2 = 0) (x : C3) :
    ∃ F : C3 ≃ᴬ[ℝ] C3,
      F x = ((0,0),x.2) ∧
      (∀z,(F z).1.1=ell z-ell x) ∧ ∀z,(F z).2=z.2 := by
  let a := ell.contLinear ((1,0),0)
  let b := ell.contLinear ((0,1),0)
  have hexpand (z : ℝ × ℝ) : ell.contLinear (z,0)=z.1*a+z.2*b := by
    have hz : (z,(0:ℝ))=z.1 • (((1,0),0):C3)+z.2 • (((0,1),0):C3) := by
      ext <;> simp
    rw [hz,map_add,map_smul,map_smul]
    rfl
  have hab : a≠0 ∨ b≠0 := by
    by_contra h
    push Not at h
    have hh := hexpand w.1
    rw [←eB7,hw,h.1,h.2] at hh
    norm_num at hh
  let side : C3 →ₗ[ℝ] ℝ := if a=0 then
    (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ×ℝ) ℝ) else
    (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ×ℝ) ℝ)
  let L := (ell.toAffineMap.linear.prod side).prod (LinearMap.snd ℝ (ℝ×ℝ) ℝ)
  have hLi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    have hzero : ell.contLinear z=0 := congrArg (fun q:C3 => q.1.1) hz
    have kH : side z=0 := congrArg (fun q:C3 => q.1.2) hz
    have hz2 : z.2=0 := congrArg Prod.snd hz
    have hx := hexpand z.1
    rw [←hz2,hzero] at hx
    apply Prod.ext _ hz2
    apply Prod.ext
    · by_cases ha : a=0
      · simpa [side,ha] using kH
      · have hzy : z.1.2=0 := by simpa [side,ha] using kH
        rw [hzy,zero_mul,add_zero] at hx
        exact (mul_eq_zero.mp hx.symm).resolve_right ha
    · by_cases ha : a=0
      · have hb : b≠0 := hab.resolve_left (not_not.mpr ha)
        rw [ha,mul_zero,zero_add] at hx
        exact (mul_eq_zero.mp hx.symm).resolve_right hb
      · simpa [side,ha] using kH
  let E := (LinearEquiv.ofBijective L
    ⟨hLi,LinearMap.injective_iff_surjective.mp hLi⟩).toContinuousLinearEquiv.toContinuousAffineEquiv
  let F := E.trans (ContinuousAffineEquiv.constVAdd ℝ C3 ((-ell.contLinear x,-side x),0))
  refine ⟨F,?_,?_,?_⟩
  · change ((-ell.contLinear x+ell.contLinear x,-side x+side x),0+x.2)=_
    simp
  · intro z
    change -ell.contLinear x+ell.contLinear z=ell z-ell x
    have hx := ell.contLinear_map_vsub x 0
    have hz := ell.contLinear_map_vsub z 0
    simp only [vsub_eq_sub,sub_zero] at hx hz
    rw [hx,hz]
    ring
  · intro z
    change 0+z.2=z.2
    exact zero_add _
theorem aaGj
    (K : SimplicialComplex ℝ C3) (hK : K.faces.Finite)
    {f : C3 → ℝ} (hf : K.n9 f) {x : C3}
    (hx : x ∈ interior K.space) (hreg : ∀v∈K.vertices,f v≠f x)
    (B : SimplicialComplex ℝ C3) (hBK : B≤K) (hxB : x∈B.space)
    (hzero : ∀z∈B.space,z.2=0) :
    ∃ H : Qc C3 C3,
      x∈H.source ∧ H x=0 ∧ H.source⊆interior K.space ∧
      H∈jz C3 ∧
      (∀z∈H.source,(H z).2=z.2) ∧
      ∀z∈H.source,(H z).1.1=f z-f x := by
  let psi := (ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).toContinuousAffineMap
  obtain ⟨ell,w,T,cVn,cpe,hxT,hTx,hTs,_,hT,ju,aad,_⟩ :=
    K.iOP hK hf hx hreg B hBK hxB psi
      (fun z hz => (hzero z hz).trans (hzero x hxB).symm)
  obtain ⟨F,hFx,bph,cVo⟩ :=
    aaGi ell w cVn cpe x
  let H := T.trans F.toHomeomorph.toOpenPartialHomeomorph
  have hHs : H.source=T.source := by
    change T.source∩T ⁻¹' univ=T.source
    simp
  have egM : ell x=f x := by simpa only [hTx] using ju x hxT
  refine ⟨H,hHs.symm.subset hxT,?_,hHs.subset.trans hTs,?_,?_,?_⟩
  · change F (T x)=0
    rw [hTx,hFx,hzero x hxB]
    rfl
  · exact (jz _).trans hT
      ⟨adV F.toContinuousAffineMap isOpen_univ,
        adV F.symm.toContinuousAffineMap isOpen_univ⟩
  · intro z _
    exact (cVo (T z)).trans (aad z)
  · intro z hz
    exact (bph (T z)).trans (by rw [ju z (hHs.subset hz),egM])
theorem aaGk
    {f : C3 → ℝ} {U : Set C3}
    (hf : k7 f U) {x : C3} (hx : x∈U) :
    ∃ (V : Set C3) (W : Set ℝ),
      IsOpen V ∧ x∈V ∧ V⊆U ∧ W.Finite ∧
      ∀y∈V,y.2=0 → f y∉W →
        ∃ H : Qc C3 C3,
          y∈H.source ∧ H y=0 ∧ H.source⊆V ∧
          H∈jz C3 ∧
          (∀z∈H.source,(H z).2=z.2) ∧
          ∀z∈H.source,(H z).1.1=f z-f y := by
  classical
  let a := (LinearMap.snd ℝ (ℝ×ℝ) ℝ).toAffineMap
  obtain ⟨K,hK,hxK,hKU,hfK⟩ := hf x hx
  let N := hK.toFinset.sup Finset.card
  have hN (s) (hs : s∈K.faces) : s.card≤N+1 :=
    (Finset.le_sup (hK.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨L,hL,hLK,_,aRQ⟩ :=
    K.bNi hK hN {a}
  have ha : L.aTV a := aRQ a (by simp)
  let B := L.f7b a
  have hBL : B≤L := fun _ hs => hs.1
  have hBs : B.space=L.space∩{z | a z=0} := L.gSh a ha
  refine ⟨interior L.space,f '' L.vertices,isOpen_interior,?_,?_,
    (L.asy hL).image f,?_⟩
  · rwa [hLK.aaN]
  · rw [hLK.aaN]
    exact interior_subset.trans hKU
  · intro y hy hyzero hyW
    have hyB : y∈B.space := hBs.symm.subset ⟨interior_subset hy,hyzero⟩
    exact L.aaGj hL
      (hLK.a50 hfK) hy (fun v hv h => hyW ⟨v,hv,h⟩)
      B hBL hyB (fun z hz => (hBs.subset hz).2)
end Geometry.SimplicialComplex
end
section
open Set Module
namespace ContinuousAffineMap
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem qML (F : (ℝ × ℝ) →ᴬ[ℝ] E)
    (hi : Function.Injective F) (h3 : Module.finrank ℝ E = 3) :
    ∃ T : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      (∀ z : ℝ × ℝ, T (z, 0) = F z) ∧
      (∀ z : ℝ × ℝ, T.symm (F z) = (z, 0)) ∧
      ∀ x : E, x ∈ range F ↔ (T.symm x).2 = 0 := by
  classical
  let L := F.toAffineMap.linear
  have hLi : Function.Injective L := F.toAffineMap.linear_injective_iff.mpr hi
  have kZ : L.range ≠ ⊤ := by
    intro htop
    have hrank := LinearMap.finrank_range_of_inj hLi
    rw [htop, finrank_top, h3] at hrank
    norm_num [Module.finrank_prod] at hrank
  have hex : ¬ ∀ n : E, n ∈ L.range := by
    intro h
    apply kZ
    exact top_unique (fun x _ => h x)
  obtain ⟨n, hn⟩ := not_forall.mp hex
  let g : ((ℝ × ℝ) × ℝ) →ᵃ[ℝ] E :=
    F.toAffineMap.comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ).toAffineMap +
      ((LinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight n).toAffineMap
  have hg (z : (ℝ × ℝ) × ℝ) : g z = F z.1 + z.2 • n := rfl
  have hgi : Function.Injective g := by
    intro p q hpq
    rw [hg, hg] at hpq
    have ht : p.2 = q.2 := by
      by_contra hne
      have hdiff : F p.1 - F q.1 ∈ L.range :=
        ⟨p.1 - q.1, F.toAffineMap.linearMap_vsub p.1 q.1⟩
      have heq : F p.1 - F q.1 = (q.2 - p.2) • n := by
        rw [sub_smul, sub_eq_sub_iff_add_eq_add]
        simpa only [add_comm (q.2 • n) (F q.1)] using hpq
      exact hn ((L.range.smul_mem_iff (sub_ne_zero.mpr (Ne.symm hne))).mp (heq ▸ hdiff))
    exact Prod.ext (hi (add_right_cancel (ht ▸ hpq))) ht
  have hgli : Function.Injective g.linear := g.linear_injective_iff.mpr hgi
  have cDv : g.linear.range = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj hgli, h3]
    norm_num [Module.finrank_prod])
  have hgs : Function.Surjective g :=
    g.linear_surjective_iff.mp (LinearMap.range_eq_top.mp cDv)
  let T := (AffineEquiv.ofBijective ⟨hgi, hgs⟩).toContinuousAffineEquiv
  have hzero (z : ℝ × ℝ) : T (z, 0) = F z := by
    change F z + (0 : ℝ) • n = F z
    rw [zero_smul, add_zero]
  have yQ (z : ℝ × ℝ) : T.symm (F z) = (z, 0) := by
    rw [← hzero z, T.symm_apply_apply]
  refine ⟨T, hzero, yQ, ?_⟩
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    rw [yQ]
  · intro hx
    refine ⟨(T.symm x).1, ?_⟩
    rw [← hzero]
    have hz : ((T.symm x).1, 0) = T.symm x := Prod.ext rfl hx.symm
    rw [hz, T.apply_symm_apply]
end ContinuousAffineMap
end
section
open Set Module
namespace Geometry.SimplicialComplex
theorem aao3
    {E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E]
    (P : SimplicialComplex ℝ E) (hP : P.faces.Finite) (t : Finset E)
    {Z : Set E} (hZ : IsClosed Z)
    {Ω : Set E} (hΩ : IsOpen Ω)
    (hZΩ : P.space ∩ Z ∩ convexHull ℝ (t : Set E) ⊆ Ω)
    (hlocal : ∀ x ∈ P.space ∩ Z ∩ convexHull ℝ (t : Set E),
      ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ Q : Finset (Qo ℝ E),
          (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
          ∀ y ∈ P.space ∩ convexHull ℝ (t : Set E) ∩ U, ∃ L ∈ Q, y ∈ L) :
    ∃ (P₀ : SimplicialComplex ℝ E) (V : Set P.space)
      (Q : Finset (Qo ℝ E)),
      P₀.faces.Finite ∧ P₀.space ⊆ P.space ∧ IsOpen V ∧
      (Subtype.val ⁻¹' Z : Set P.space) ⊆ V ∧ Subtype.val '' V ⊆ P₀.space ∧
      (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
      (∀ x ∈ P₀.space ∩ convexHull ℝ (t : Set E), ∃ L ∈ Q, x ∈ L) ∧
      P₀.space ∩ convexHull ℝ (t : Set E) ⊆ Ω := by
  classical
  have hPc := P.adC hP
  have bdF : IsClosed (convexHull ℝ (t : Set E)) :=
    (t.finite_toSet.isCompact_convexHull ℝ).isClosed
  let C := P.space ∩ Z ∩ convexHull ℝ (t : Set E)
  have hC : Qh C := (hPc.inter_right hZ).inter_right bdF
  have bbJ (x : C) : ∃ U : Set E, IsOpen U ∧ x.val ∈ U ∧ U ⊆ Ω ∧
      ∃ Q : Finset (Qo ℝ E),
        (∀ L ∈ Q, finrank ℝ L.direction ≤ 1) ∧
        ∀ y ∈ P.space ∩ convexHull ℝ (t : Set E) ∩ U, ∃ L ∈ Q, y ∈ L := by
    obtain ⟨U, hU, hxU, Q, hQ, hcover⟩ := hlocal x x.property
    exact ⟨U ∩ Ω, hU.inter hΩ, ⟨hxU, hZΩ x.property⟩, inter_subset_right,
      Q, hQ, fun y hy => hcover y ⟨hy.1, hy.2.1⟩⟩
  choose N hN hxN hNΩ Q hQ hcover using bbJ
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover N hN
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩)
  let O : Set E := ⋃ x ∈ s, N x
  have hO : IsOpen O := isOpen_iUnion (fun x => isOpen_iUnion (fun _ => hN x))
  let B : Set E := (P.space ∩ convexHull ℝ (t : Set E)) \ O
  have hBc : Qh B := (hPc.inter_right bdF).inter_right hO.isClosed_compl
  let W : Set P.space := Subtype.val ⁻¹' Bᶜ
  have hW : IsOpen W := hBc.isClosed.isOpen_compl.preimage continuous_subtype_val
  have hZW : (Subtype.val ⁻¹' Z : Set P.space) ⊆ W := by
    intro x hx hxB
    exact hxB.2 (hs ⟨⟨x.property, hx⟩, hxB.1.2⟩)
  let : CompactSpace P.space := isCompact_iff_compactSpace.mp hPc
  have hZc : Qh (Subtype.val ⁻¹' Z : Set P.space) :=
    (hZ.preimage continuous_subtype_val).isCompact
  obtain ⟨P₀, V, hP₀, aGq, hV, hZV, kcd, hP₀W⟩ :=
    P.kdB hP hZc hW hZW
  have qQc : P₀.space ∩ convexHull ℝ (t : Set E) ⊆ O := by
    rintro y ⟨ftc, hyt⟩
    by_contra hy
    exact hP₀W
      (show (⟨y, aGq ftc⟩ : P.space) ∈ Subtype.val ⁻¹' P₀.space from ftc)
      ⟨⟨aGq ftc, hyt⟩, hy⟩
  refine ⟨P₀, V, s.biUnion Q, hP₀, aGq, hV, hZV, kcd, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨x, _, hxL⟩ := Finset.mem_biUnion.mp hL
    exact hQ x L hxL
  · rintro y ⟨ftc, hyt⟩
    have hyP := aGq ftc
    have hyO : y ∈ O := qQc ⟨ftc, hyt⟩
    obtain ⟨x, hxs, hyN⟩ := mem_iUnion₂.mp hyO
    obtain ⟨L, hL, hyL⟩ := hcover x y ⟨⟨hyP, hyt⟩, hyN⟩
    exact ⟨L, Finset.mem_biUnion.mpr ⟨x, hxs, hL⟩, hyL⟩
  · intro y hy
    obtain ⟨x, _, hyN⟩ := mem_iUnion₂.mp (qQc hy)
    exact hNΩ x hyN
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
theorem aaxC
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ s ∈ K.faces, s.card ≤ 3)
    {a : Finset E} (ha : a ∈ K.faces) (hac : a.card = 3)
    {p : E} (hpa : p ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set E)))
    (A : E →ᵃ[ℝ] ℝ) (hpos : p ∈ closure (K.space ∩ {x | 0 < A x})) :
    ∃ v ∈ a, A v ≠ 0 := by
  by_contra! hzero
  have hspan : affineSpan ℝ (a : Set E) ≤
      (affineSpan ℝ ({0} : Set ℝ)).comap A := by
    apply affineSpan_le.mpr
    intro v hv
    change A v ∈ affineSpan ℝ ({0} : Set ℝ)
    simpa only [AffineSubspace.mem_affineSpan_singleton] using hzero v hv
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.fta hK hbound ha hac hpa
  obtain ⟨x, hxU, hxK, hxpos⟩ := mem_closure_iff.mp hpos U hU hpU
  have cEa := (hKU.subset ⟨hxK, hxU⟩).1
  have amE : A x = 0 := by
    simpa only [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
      using hspan cEa
  exact (ne_of_gt hxpos) amE
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
theorem aax8
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hbound : ∀ t ∈ K.faces, t.card ≤ 3) (hdim : Module.finrank ℝ E = 3)
    {t : Finset E} (ht : t ∈ K.faces) (ht3 : t.card = 3)
    (A : E →ᵃ[ℝ] ℝ) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (t : Set E)))
    (hpzero : A p = 0) (hne : ∃ v ∈ t, A v ≠ 0) :
    ∃ u v : E, u ≠ p ∧ v ≠ p ∧ segment ℝ p u ∩ segment ℝ p v = {p} ∧
      ∀ᶠ x in 𝓝 p, x ∈ K.space ∩ {y | A y = 0} ↔
        x ∈ segment ℝ p u ∪ segment ℝ p v := by
  let P := affineSpan ℝ (t : Set E)
  have hpP : p ∈ P := convexHull_subset_affineSpan _ (intrinsicInterior_subset hp)
  have hAP : ∃ u ∈ P, ∃ v ∈ P, A u ≠ A v := by
    obtain ⟨v, hv, hAv⟩ := hne
    exact ⟨v, mem_affineSpan ℝ hv, p, hpP, by simpa only [hpzero] using hAv⟩
  obtain ⟨f, hf0, hfA, hfP⟩ := P.eBV hdim
    (K.bzb ht ht3) A hAP hpP
  obtain ⟨U, hU, hpU, hKU⟩ :=
    K.fta hK hbound ht ht3 hp
  let l : ℝ →ᵃ[ℝ] E := f.toAffineEquiv.toAffineMap.comp
    (((AffineMap.const ℝ ℝ (0 : ℝ)).prod (AffineMap.id ℝ ℝ)).prod
      (AffineMap.const ℝ ℝ (0 : ℝ)))
  have hl (r : ℝ) : l r = f ((0, r), 0) := rfl
  have hl0 : l 0 = p := hf0
  have hli : Function.Injective l := by
    intro r s hrs
    exact congrArg (fun x : (ℝ × ℝ) × ℝ => x.1.2) (f.injective hrs)
  have hpos : segment ℝ p (l 1) = l '' Icc (0 : ℝ) 1 := by
    rw [← hl0, ← image_segment, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1)]
  have hneg : segment ℝ p (l (-1)) = l '' Icc (-1 : ℝ) 0 := by
    rw [segment_symm, ← hl0, ← image_segment,
      segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0)]
  have hinter : segment ℝ p (l 1) ∩ segment ℝ p (l (-1)) = {p} := by
    rw [hpos, hneg, ← image_inter hli]
    have hi : Icc (0 : ℝ) 1 ∩ Icc (-1 : ℝ) 0 = {0} := by
      ext r
      simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
      constructor
      · intro h
        exact le_antisymm h.2.2 h.1.1
      · rintro rfl
        norm_num
    rw [hi, image_singleton, hl0]
  have hnonzero (r : ℝ) (hr : r ≠ 0) : l r ≠ p := by
    intro h
    exact hr (hli (h.trans hl0.symm))
  let c : E → ℝ := fun x => (f.symm x).1.2
  have hc : Ql c := (continuous_snd.comp continuous_fst).comp f.symm.continuous
  have hpc : c p = 0 := by
    change (f.symm p).1.2 = 0
    rw [← hf0, f.symm_apply_apply]
    rfl
  have aa9 : c ⁻¹' Ioo (-1 : ℝ) 1 ∈ 𝓝 p :=
    (isOpen_Ioo.preimage hc).mem_nhds (by simp only [mem_preimage, hpc, mem_Ioo]; norm_num)
  refine ⟨l 1, l (-1), hnonzero 1 (by norm_num), hnonzero (-1) (by norm_num), hinter, ?_⟩
  filter_upwards [hU.mem_nhds hpU, aa9] with x hxU biw
  have f6G : x ∈ K.space ↔ x ∈ P :=
    ⟨fun hx => (hKU.subset ⟨hx, hxU⟩).1, fun hx => (hKU.symm.subset ⟨hx, hxU⟩).1⟩
  constructor
  · rintro ⟨hxK, hxA⟩
    change A x = 0 at hxA
    have hz : (f.symm x).2 = 0 := (hfP (f.symm x)).mp (by
      simpa only [f.apply_symm_apply] using f6G.mp hxK)
    have ha : (f.symm x).1.1 = 0 := by
      have h := hfA (f.symm x)
      simpa only [f.apply_symm_apply, hpzero, zero_add, hxA] using h.symm
    have hlx : l (c x) = x := by
      rw [hl]
      have heq : ((0, c x), 0) = f.symm x := by
        apply Prod.ext
        · exact Prod.ext ha.symm rfl
        · exact hz.symm
      rw [heq, f.apply_symm_apply]
    rcases le_total 0 (c x) with hcx | hcx
    · apply Or.inl
      rw [hpos]
      exact ⟨c x, ⟨hcx, biw.2.le⟩, hlx⟩
    · apply Or.inr
      rw [hneg]
      exact ⟨c x, ⟨biw.1.le, hcx⟩, hlx⟩
  · intro hx
    have mHg : ∃ r : ℝ, l r = x := by
      rcases hx with hx | hx
      · obtain ⟨r, _, hr⟩ := hpos.subset hx
        exact ⟨r, hr⟩
      · obtain ⟨r, _, hr⟩ := hneg.subset hx
        exact ⟨r, hr⟩
    obtain ⟨r, hr⟩ := mHg
    have hxP : x ∈ P := by
      rw [← hr, hl]
      exact (hfP ((0, r), 0)).mpr rfl
    refine ⟨f6G.mpr hxP, ?_⟩
    change A x = 0
    rw [← hr, hl, hfA, hpzero]
    simp only [zero_add]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem achd
    {M E ι : Type*} [Qe M]
    [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qc M E)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (p : ℝ) [Fact (0 < p)] (q : M → Qp p)
    (i : ι) (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → ℝ) (hw : K.n9 w) {x : M}
    (hx : x ∈ (e i).source) (hxK : e i x ∈ interior K.space)
    (hlift : ∀ z ∈ K.space, q ((e i).symm z) = (w z : Qp p))
    (hreg : ∀ z ∈ K.vertices, w z ≠ w (e i x)) :
    ∃ (a : ℝ) (ell : E →ᴬ[ℝ] ℝ) (v : E) (G : Qc M E),
      (a : Qp p) = q x ∧ ell.contLinear v = 1 ∧
      x ∈ G.source ∧ ell (G x) = 0 ∧
      (∀ j, (e j).symm.trans G ∈ jz E) ∧
      (∀ y ∈ G.source, q y = ((ell (G y) + a : ℝ) : Qp p)) ∧
      ∀ y ∈ G.source, q y = q x ↔ ell (G y) = 0 := by
  obtain ⟨ell, v, H, hell, hxH, _, hHs, _, apQ, ju⟩ :=
    K.m7K hK hw hxK hreg
  let a := w (e i x)
  let W : Set E := ell ⁻¹' Ioo (a - p / 2) (a + p / 2)
  have hW : IsOpen W := isOpen_Ioo.preimage ell.continuous
  let I := OpenPartialHomeomorph.ofSet W hW
  let G := ((e i).trans H).trans I
  let a0C := ell - ContinuousAffineMap.const ℝ E a
  have hp : 0 < p := Fact.out
  have hax : (a : Qp p) = q x := by
    have h := hlift (e i x) (interior_subset hxK)
    rw [(e i).left_inv hx] at h
    exact h.symm
  have hxG : x ∈ G.source := by
    refine ⟨⟨hx, hxH⟩, ?_⟩
    change ell (H (e i x)) ∈ Ioo (a - p / 2) (a + p / 2)
    rw [ju _ hxH]
    change a - p / 2 < a ∧ a < a + p / 2
    constructor <;> linarith
  have ceA : a0C.contLinear v = 1 := by
    simpa only [a0C, ContinuousAffineMap.sub_contLinear,
      ContinuousAffineMap.const_contLinear, sub_zero] using hell
  have hI : I ∈ jz E := by
    exact ⟨adV (ContinuousAffineMap.id ℝ E) hW,
      adV (ContinuousAffineMap.id ℝ E) hW⟩
  have hq (y : M) (hy : y ∈ G.source) :
      q y = ((ell (G y) : ℝ) : Qp p) := by
    have h := hlift (e i y) (interior_subset (hHs hy.1.2))
    rw [(e i).left_inv hy.1.1] at h
    change q y = ((ell (H (e i y)) : ℝ) : Qp p)
    rw [ju (e i y) hy.1.2]
    exact h
  refine ⟨a, a0C, v, G, hax, ceA, hxG, ?_, ?_, ?_, ?_⟩
  · change ell (H (e i x)) - a = 0
    rw [ju _ hxH]
    exact sub_self a
  · intro j
    simpa only [G, OpenPartialHomeomorph.trans_assoc] using
      (jz E).trans
        ((jz E).trans (lV j i) apQ) hI
  · intro y hy
    change q y = ((ell (G y) - a + a : ℝ) : Qp p)
    simpa only [sub_add_cancel] using hq y hy
  · intro y hy
    have hyW : ell (G y) ∈ Ioo (a - p / 2) (a + p / 2) := hy.2
    have hyI : ell (G y) ∈ Ico (a - p / 2) (a - p / 2 + p) := by
      exact ⟨hyW.1.le, by linarith [hyW.2]⟩
    have haI : a ∈ Ico (a - p / 2) (a - p / 2 + p) := by
      constructor <;> linarith
    rw [hq y hy, ← hax, AddCircle.coe_eq_coe_iff_of_mem_Ico hyI haI]
    change ell (G y) = a ↔ ell (G y) - a = 0
    exact sub_eq_zero.symm
end OpenPartialHomeomorph
end
section
open Set Geometry
namespace PoincareMT.aY.acr
variable {M E G : Type*} [Qe M]
  [Qa E] [Qb ℝ E] [FiniteDimensional ℝ E]
  [Qa G] [Qb ℝ G]
theorem abZf
    {S B : Set M} {F : M → G} (hinj : InjOn F S)
    (T : Qc M E)
    (hF : k7 (F ∘ T.symm) T.target)
    (cuts marks : Finset (E →ᵃ[ℝ] ℝ))
    {V : Set M} (hV : IsOpen V) (hVT : V ⊆ T.source)
    (hS : ∀ y ∈ V, y ∈ S ↔ ∀ a ∈ cuts, a (T y) ≤ 0)
    (hB : ∀ y ∈ V, y ∈ B ↔ ∀ a ∈ marks, a (T y) ≤ 0)
    {x : M} (hx : x ∈ V) :
    ∃ (U D : Set M) (K L : SimplicialComplex ℝ G),
      IsOpen U ∧ x ∈ U ∧ D ⊆ S ∧ U ∩ S ⊆ D ∧
      K.faces.Finite ∧ L.faces.Finite ∧
      K.space = F '' D ∧ L.space = F '' (D ∩ B) := by
  classical
  obtain ⟨J, hJ, hxJ, _, hFJ⟩ := hF (T x) (T.mapsTo (hVT hx))
  let W : Set E := T.target ∩ T.symm ⁻¹' V
  have hW : IsOpen W :=
    T.symm.continuousOn.isOpen_inter_preimage T.open_target hV
  have hxW : T x ∈ W := by
    exact ⟨T.mapsTo (hVT hx), by simpa only [mem_preimage, T.left_inv (hVT hx)] using hx⟩
  obtain ⟨J', hJ', mG3, rpx, hFJ'⟩ := hFJ.e3k hJ
    (isCompact_singleton (x := T x)) hW (singleton_subset_iff.mpr ⟨hxJ, hxW⟩)
  let n := hJ'.toFinset.sup Finset.card
  have hn (s : Finset E) (hs : s ∈ J'.faces) : s.card ≤ n + 1 :=
    (Finset.le_sup (hJ'.mem_toFinset.mpr hs)).trans (Nat.le_succ n)
  obtain ⟨A, hA, hAJ, _, ahw⟩ :=
    J'.bNi hJ' hn (cuts ∪ marks)
  let P := A.ehr cuts
  let Z := A.ehr (cuts ∪ marks)
  have hP : P.faces.Finite := A.gTM cuts hA
  have hZ : Z.faces.Finite := A.gTM _ hA
  have hPs : P.space = A.space ∩ {z | ∀ a ∈ cuts, a z ≤ 0} :=
    A.fuU cuts (fun a ha => ahw a (Finset.mem_union_left _ ha))
  have hZs : Z.space = A.space ∩ {z | ∀ a ∈ cuts ∪ marks, a z ≤ 0} :=
    A.fuU _ ahw
  have hAt : A.space ⊆ T.target := by
    rw [hAJ.aaN]
    exact fun _ hz => (rpx hz).2.1
  have hAV : MapsTo T.symm A.space V := by
    rw [hAJ.aaN]
    exact fun _ hz => (rpx hz).2.2
  have hPA : P.space ⊆ A.space := hPs.subset.trans inter_subset_left
  have hZP : Z.space ⊆ P.space := by
    intro z hz
    rw [hZs] at hz
    rw [hPs]
    exact ⟨hz.1, fun a ha => hz.2 a (Finset.mem_union_left _ ha)⟩
  have hPS : MapsTo T.symm P.space S := by
    intro z hz
    apply (hS _ (hAV (hPA hz))).mpr
    rw [T.right_inv (hAt (hPA hz))]
    exact (hPs ▸ hz).2
  have amM : InjOn (F ∘ T.symm) P.space := by
    intro y hy z hz heq
    exact T.symm.injOn (hAt (hPA hy)) (hAt (hPA hz))
      (hinj (hPS hy) (hPS hz) heq)
  have hFA := hAJ.a50 hFJ'
  have hFP : P.n9 (F ∘ T.symm) := fun s hs => hFA s hs.1
  have hFZ : Z.n9 (F ∘ T.symm) := fun s hs => hFA s hs.1
  let D : Set M := T.symm '' P.space
  let U : Set M := T.source ∩ T ⁻¹' interior J'.space
  have hU : IsOpen U :=
    T.continuousOn.isOpen_inter_preimage T.open_source isOpen_interior
  have hUV : U ⊆ V := by
    intro y hy
    have hz := hAV (hAJ.aaN.symm.subset (interior_subset hy.2))
    simpa only [T.left_inv hy.1] using hz
  have hUD : U ∩ S ⊆ D := by
    intro y hy
    refine ⟨T y, ?_, T.left_inv hy.1.1⟩
    rw [hPs, hAJ.aaN]
    exact ⟨interior_subset hy.1.2, (hS y (hUV hy.1)).mp hy.2⟩
  have hDB : T.symm '' Z.space = D ∩ B := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hZP hz, rfl⟩, (hB _ (hAV (hPA (hZP hz)))).mpr ?_⟩
      rw [T.right_inv (hAt (hPA (hZP hz)))]
      exact fun a ha => (hZs ▸ hz).2 a (Finset.mem_union_right _ ha)
    · rintro ⟨⟨z, hz, rfl⟩, hb⟩
      refine ⟨z, ?_, rfl⟩
      have hb' := (hB _ (hAV (hPA hz))).mp hb
      rw [T.right_inv (hAt (hPA hz))] at hb'
      rw [hZs]
      refine ⟨hPA hz, fun a ha => ?_⟩
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (hPs ▸ hz).2 a ha
      · exact hb' a ha
  refine ⟨U, D, hFP.afc amM, hFZ.afc (amM.mono hZP),
    hU, ⟨hVT hx, mG3 (mem_singleton _)⟩, ?_, hUD,
    hFP.apx amM hP,
    hFZ.apx (amM.mono hZP) hZ, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hPS hz
  · rw [hFP.akX]
    exact (image_image F T.symm P.space).symm
  · rw [hFZ.akX]
    exact (image_image F T.symm Z.space).symm.trans (congrArg (fun Q => F '' Q) hDB)
end PoincareMT.aY.acr
end
section
open Set Geometry
namespace PoincareMT.aY
theorem aes.ftG
    {X ι : Type*} [Qe X]
    {e : ι → Qc X (Fin 3 → ℝ)} {S T R : Set X} {y : X}
    (C : aes e S T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (cW : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔ (C.coordinates z).1.2 = 0) :
    ∃ C' : aes e T S y true,
      (∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ R ↔ 0 ≤ (C'.coordinates z).1.2) ∧
      ∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ frontier R ↔ (C'.coordinates z).1.2 = 0 := by
  exact ⟨C.swap, (fun z hz ↦ hR z hz.1), fun z hz ↦ cW z hz.1⟩
theorem aes.acwR
    {X ι : Type*} [Qe X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {S T S' T' W R : Set X} {y : X}
    (C : aes e S T y true)
    (hR : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔
      0 ≤ (C.coordinates z).1.2)
    (cW : ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ frontier R ↔
      (C.coordinates z).1.2 = 0)
    (hW : IsOpen W) (hyW : y ∈ W)
    (hS : ∀ z ∈ W, z ∈ S' ↔ z ∈ S)
    (hT : ∀ z ∈ W, z ∈ T' ↔ z ∈ T) :
    ∃ C' : aes e S' T' y true,
      (∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ R ↔
        0 ≤ (C'.coordinates z).1.2) ∧
      (∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ frontier R ↔
        (C'.coordinates z).1.2 = 0) ∧
      ∀ z ∈ C'.coordinates.source, C'.chart.symm z ∈ W := by
  let V := C.chart '' (C.chart.source ∩ W)
  have hV : IsOpen V := C.chart.isOpen_image_of_subset_source
    (C.chart.open_source.inter hW) inter_subset_left
  have hVW (z : Fin 3 → ℝ) (hz : z ∈ V) : C.chart.symm z ∈ W := by
    obtain ⟨x, hx, rfl⟩ := hz
    rw [C.chart.left_inv hx.1]
    exact hx.2
  let C' : aes e S' T' y true := {
    chart := C.chart
    coordinates := C.coordinates.restrOpen V hV
    compatible := C.compatible
    a3y := C.a3y
    bnt := ⟨C.bnt, ⟨y, ⟨C.a3y, hyW⟩, rfl⟩⟩
    center_zero := C.center_zero
    ayI := fun _ hz ↦ C.ayI hz.1
    bwO := C.bwO.mono (C.coordinates.restrOpen V hV).open_source inter_subset_left
    bQR := C.bQR.mono (C.coordinates.restrOpen V hV).open_target inter_subset_left
    bnu := fun z hz ↦ (hS _ (hVW z hz.2)).trans (C.bnu z hz.1)
    bpz := fun z hz ↦ (hT _ (hVW z hz.2)).trans (C.bpz z hz.1) }
  exact ⟨C', (fun z hz ↦ hR z hz.1), (fun z hz ↦ cW z hz.1), fun z hz ↦ hVW z hz.2⟩
theorem qUr
    {X ι E : Type*} [Qe X]
    {e : ι → Qc X (Fin 3 → ℝ)} {R W : Set X}
    {S T : Set E} {f g k : E → X}
    (hW : IsOpen W) (lU : (g '' T) ∩ (k '' S) ⊆ W)
    (hagree : ∀ z ∈ W, z ∈ k '' S ↔ z ∈ f '' S)
    (aas : EqOn k f (S ∩ k ⁻¹' (g '' T)))
    (fq : ∀ x ∈ S, f x ∈ g '' T → f x ∈ frontier R →
      ∃ B : aes e (f '' S) (g '' T) (f x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0)
    (hinterior : ∀ x ∈ S, f x ∈ g '' T → f x ∈ interior R →
      Nonempty (aes e (f '' S) (g '' T) (f x) false)) :
    (∀ x ∈ S, k x ∈ g '' T → k x ∈ frontier R →
      ∃ B : aes e (k '' S) (g '' T) (k x) true,
        (∀ z ∈ B.coordinates.source, B.chart.symm z ∈ R ↔ 0 ≤ (B.coordinates z).1.2) ∧
        ∀ z ∈ B.coordinates.source, B.chart.symm z ∈ frontier R ↔ (B.coordinates z).1.2 = 0) ∧
    ∀ x ∈ S, k x ∈ g '' T → k x ∈ interior R →
      Nonempty (aes e (k '' S) (g '' T) (k x) false) := by
  constructor
  · intro x hx hxg ag8
    have hv := aas ⟨hx, hxg⟩
    have hxW := lU ⟨hxg, ⟨x, hx, rfl⟩⟩
    rw [hv] at hxg ag8 hxW ⊢
    obtain ⟨B, hBR, hBF⟩ := fq x hx hxg ag8
    obtain ⟨B', iNC, ne7, _⟩ := B.acwR hBR hBF hW hxW
      hagree (fun _ _ ↦ Iff.rfl)
    exact ⟨B', iNC, ne7⟩
  · intro x hx hxg aga
    have hv := aas ⟨hx, hxg⟩
    have hxW := lU ⟨hxg, ⟨x, hx, rfl⟩⟩
    rw [hv] at hxg aga hxW ⊢
    obtain ⟨B⟩ := hinterior x hx hxg aga
    obtain ⟨B', _⟩ := B.rzH hW hxW hagree (fun _ _ ↦ Iff.rfl)
    exact ⟨B'⟩
end PoincareMT.aY
end
section
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aH2
theorem rzW
    {E X : Type*} [Qe E] [Qe X]
    {S : Set E} {R F : Set X} {f k : E → X}
    (hF : F ⊆ frontier R)
    (aBq : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (aRx : ∀ x ∈ S, k x ∈ frontier R ↔ x ∈ frontier S)
    (aas : EqOn k f (frontier S)) :
    ∀ x ∈ S, k x ∈ F ↔ f x ∈ F := by
  intro x hx
  constructor
  · intro hh
    rwa [aas ((aRx x hx).mp (hF hh))] at hh
  · intro hh
    rwa [aas ((aBq x hx).mp (hF hh))]
theorem rzX
    {E X : Type*} [Qe E] [Qe X]
    {S : Set E} {R F A : Set X} {f k : E → X}
    (hF : F ⊆ frontier R)
    (aBq : ∀ x ∈ S, f x ∈ frontier R ↔ x ∈ frontier S)
    (aRx : ∀ x ∈ S, k x ∈ frontier R ↔ x ∈ frontier S)
    (aas : EqOn k f (frontier S)) :
    ((k '' S) ∩ A) ∩ F = ((f '' S) ∩ A) ∩ F := by
  ext y
  constructor
  · rintro ⟨⟨⟨x,hx,rfl⟩,hyA⟩,hyF⟩
    have hv := aas ((aRx x hx).mp (hF hyF))
    exact ⟨⟨⟨x,hx,hv.symm⟩,hyA⟩,hyF⟩
  · rintro ⟨⟨⟨x,hx,rfl⟩,hyA⟩,hyF⟩
    have hv := aas ((aBq x hx).mp (hF hyF))
    exact ⟨⟨⟨x,hx,hv⟩,hyA⟩,hyF⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Geometry
namespace PoincareMT.aY
theorem acst
    {E X ι : Type*} [Qe E] [T2Space E]
    [Qe X] [T2Space X]
    {e : ι → Qc X (Fin 3 → ℝ)}
    {K rim : Set E} (hK : Qh K)
    {S R : Set X} {g : E → X} (hg : Qn g K) (hgi : InjOn g K)
    (hmap : MapsTo g K R)
    (kZ : ∀ x ∈ K, g x ∈ frontier R ↔ x ∈ rim)
    {height : E → ℝ} (ju : Ql height)
    {b c : ℝ} (hc : 0 < c) (hcb : c < b)
    (hzero : ∀ x ∈ K, height x = 0 ↔ x ∈ rim)
    (fq : ∀ x ∈ K ∩ rim, g x ∈ S →
      ∃ C : aes e S (g '' K) (g x) true,
        ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2)
    (hinterior : ∀ x ∈ K, height x ≤ b → x ∉ rim → g x ∈ S →
      Nonempty (aes e S (g '' K) (g x) false)) :
    ∃ W : Set X, IsOpen W ∧ g '' (K ∩ {x | height x ≤ c}) ⊆ W ∧
      g '' (K ∩ {x | height x = c}) ⊆ W ∩ interior R ∧
      ∀ y ∈ S, y ∈ g '' K → y ∈ W →
        (y ∈ interior R ∧ Nonempty (aes e S (g '' K) y false)) ∨
        ∃ C : aes e S (g '' K) y true,
          ∀ z ∈ C.coordinates.source, C.chart.symm z ∈ R ↔ 0 ≤ (C.coordinates z).1.2 := by
  let core := K ∩ {x | b ≤ height x}
  have lP : Qh core := hK.inter_right (isClosed_le continuous_const ju)
  let W := (g '' core)ᶜ
  have hW : IsOpen W := (lP.image_of_continuousOn (hg.mono inter_subset_left)).isClosed.isOpen_compl
  have cQ (x : E) (hxK : x ∈ K) (hxc : height x ≤ c) : g x ∈ W := by
    rintro ⟨z, hz, heq⟩
    have hzx : z = x := hgi hz.1 hxK heq
    have hxb : b ≤ height x := hzx ▸ hz.2
    exact hcb.not_ge (hxb.trans hxc)
  have hint (x : E) (hxK : x ∈ K) (hxr : x ∉ rim) : g x ∈ interior R := by
    by_contra hn
    exact hxr ((kZ x hxK).mp ⟨subset_closure (hmap hxK), hn⟩)
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact cQ x hx.1 hx.2
  · rintro y ⟨x, hx, rfl⟩
    refine ⟨cQ x hx.1 hx.2.le, hint x hx.1 ?_⟩
    intro hxr
    exact hc.ne' (hx.2.symm.trans ((hzero x hx.1).mpr hxr))
  · rintro y hyS ⟨x, hxK, rfl⟩ hyW
    by_cases hxr : x ∈ rim
    · exact Or.inr (fq x ⟨hxK, hxr⟩ hyS)
    · refine Or.inl ⟨hint x hxK hxr, hinterior x hxK ?_ hxr hyS⟩
      exact le_of_lt (lt_of_not_ge (fun h => hyW ⟨x, ⟨hxK, h⟩, rfl⟩))
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY.bh9
theorem actk
    {D : Type*} [Qa D] [Qb ℝ D] [FiniteDimensional ℝ D]
    (K M : SimplicialComplex ℝ D) (hMK : M ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ M.vertices) → s ∈ M.faces) :
    ∃ f : D → ℝ, K.n9 f ∧
      ∀ x ∈ K.space, 0 ≤ f x ∧ (f x = 0 ↔ x ∈ M.space) := by
  classical
  obtain ⟨f, hf, hfv⟩ := K.cMj
    (fun x => if x ∈ M.vertices then (0 : ℝ) else 1)
  have hfM : M.n9 f := fun s hs => hf s (hMK hs)
  have dZ0 : EqOn f (fun _ => 0) M.space := by
    apply hfM.c5b
      (M.wY (ContinuousAffineMap.const ℝ D (0 : ℝ)))
    intro v hv
    change f v = 0
    simpa only [if_pos hv] using hfv (hMK hv)
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨a, ha⟩ := hf s hs
  have hav (v : D) (hv : v ∈ s) : a v = if v ∈ M.vertices then 0 else 1 :=
    (ha (subset_convexHull ℝ _ hv)).symm.trans
      (hfv (K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)))
  have hnonneg (v : D) (hv : v ∈ s) : 0 ≤ a v := by
    rw [hav v hv]
    split_ifs <;> norm_num
  have hxnonneg : 0 ≤ a x :=
    convexHull_min (fun v hv => hnonneg v hv)
      (Convex.affine_preimage a.toAffineMap (convex_Ici 0)) hxs
  refine ⟨ha hxs ▸ hxnonneg, ?_⟩
  constructor
  · intro amE
    have hz := s.ciY a.toAffineMap hnonneg hxs
      ((ha hxs).symm.trans amE)
    let t := s.filter (fun v => v ∈ M.vertices)
    have ht : (t : Set D) = (s : Set D) ∩ {v | a v = 0} := by
      ext v
      simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hv, hvM⟩
        exact ⟨hv, by rw [hav v hv, if_pos hvM]⟩
      · rintro ⟨hv, hz⟩
        refine ⟨hv, ?_⟩
        by_contra hn
        rw [hav v hv, if_neg hn] at hz
        exact one_ne_zero hz
    have hxt : x ∈ convexHull ℝ (t : Set D) := ht.symm ▸ hz
    have htne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    have htK := K.down_closed hs (Finset.filter_subset _ _) htne
    exact M.convexHull_subset_space
      (kL t htK (fun v hv => (Finset.mem_filter.mp hv).2)) hxt
  · exact fun hxM => dZ0 hxM
theorem actl
    {D : Type*} [Qa D] [Qb ℝ D]
    (K : SimplicialComplex ℝ D) {f : D → ℝ}
    (hf : K.n9 f) (hpos : ∀ x ∈ K.space, 0 ≤ f x) :
    (K.ayT {x | f x = 0}).space = K.space ∩ {x | f x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs.1
    refine ⟨K.convexHull_subset_space hs.1 hxs, ?_⟩
    have heq : EqOn a.toAffineMap (AffineMap.const ℝ D 0) (s : Set D) := by
      intro v hv
      exact (ha (subset_convexHull ℝ _ hv)).symm.trans (hs.2 v hv)
    exact (ha hxs).trans
      ((AffineMap.eqOn_affineSpan heq) (convexHull_subset_affineSpan _ hxs))
  · rintro ⟨hx, amE⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs
    have hav (v : D) (hv : v ∈ s) : f v = a v := ha (subset_convexHull ℝ _ hv)
    have hz := s.ciY a.toAffineMap
      (fun v hv => (hav v hv) ▸ hpos v
        (K.convexHull_subset_space hs (subset_convexHull ℝ _ hv)))
      hxs ((ha hxs).symm.trans amE)
    let t := s.filter (fun v => f v = 0)
    have ht : (t : Set D) = (s : Set D) ∩ {v | a v = 0} := by
      ext v
      simp only [t, Finset.mem_coe, Finset.mem_filter, mem_inter_iff, mem_ofPred_eq]
      exact and_congr_right (fun hv => by rw [hav v hv])
    have hxt : x ∈ convexHull ℝ (t : Set D) := ht.symm ▸ hz
    have htne := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
    exact SimplicialComplex.mem_space_iff.mpr ⟨t,
      ⟨K.down_closed hs (Finset.filter_subset _ _) htne,
        fun v hv => (Finset.mem_filter.mp hv).2⟩, hxt⟩
theorem acsw
    {D : Type*} [Qa D] [Qb ℝ D] [FiniteDimensional ℝ D]
    (K M N : SimplicialComplex ℝ D) (hMK : M ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ M.vertices) → s ∈ M.faces)
    (hN : N.faces.Finite) (hNK : N.aqi K) :
    ∃ L : SimplicialComplex ℝ D, L ≤ N ∧ L.faces.Finite ∧ L.space = M.space ∧
      ∀ s ∈ N.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces := by
  obtain ⟨f, hf, hzero⟩ := actk K M hMK kL
  let L := N.ayT {x | f x = 0}
  have hLs : L.space = N.space ∩ {x | f x = 0} :=
    actl N (hNK.a50 hf)
      (fun x hx => (hzero x (hNK.aaN.subset hx)).1)
  refine ⟨L, N.ciX _, N.bUR _ hN, ?_, ?_⟩
  · rw [hLs]
    ext x
    constructor
    · exact fun hx => (hzero x (hNK.aaN.subset hx.1)).2.mp hx.2
    · intro hx
      have hxK : x ∈ K.space := by
        obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
        exact K.convexHull_subset_space (hMK hs) hxs
      exact ⟨hNK.aaN.symm.subset hxK, (hzero x hxK).2.mpr hx⟩
  · intro s hs am4
    refine ⟨hs, fun v hv => ?_⟩
    have hvL := am4 v hv
    rw [N.mK1] at hvL
    exact hvL.2
end PoincareMT.aY.bh9
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem rqg {X E : Type*}
    (F : X → E) (j : V2 → X) (u : E → V2)
    (hu : ∀ z : D, u (F (j z)) = (z : V2)) :
    InjOn u (F '' (j '' D)) ∧ u '' (F '' (j '' D)) = D := by
  constructor
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ h
    have hzv : z = v := (hu ⟨z, hz⟩).symm.trans (h.trans (hu ⟨v, hv⟩))
    exact congrArg (fun x => F (j x)) hzv
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      rw [hu ⟨z, hz⟩]
      exact hz
    · intro z hz
      exact ⟨F (j z), ⟨j z, ⟨z, hz, rfl⟩, rfl⟩, hu ⟨z, hz⟩⟩
theorem rqw
    {X E : Type*} [Qa E] [Qb ℝ E]
    [FiniteDimensional ℝ E] (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (F : X → E) (j : V2 → X) (u : E → V2)
    (oD : K.space = F '' (j '' D))
    (hu : ∀ z : D, u (F (j z)) = (z : V2)) (hf : K.n9 u) :
    (∀ s ∈ K.faces, s.card ≤ 3) ∧
      ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  classical
  obtain ⟨hinj, himage⟩ := rqg F j u hu
  have hi : InjOn u K.space := oD.symm ▸ hinj
  let L := hf.afc hi
  have hL : L.faces.Finite := hf.apx hi hK
  have hLs : L.space = D := by
    rw [hf.akX, oD, himage]
  refine ⟨?_, ?_⟩
  · intro s hs
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
      hf.cwR hi hs
  · intro s hs
    have hsL : s.image u ∈ L.faces :=
      (hf.aNm hi (K.subset_space hs)).mpr hs
    have hcv : Convex ℝ L.space := hLs.symm ▸ convex_closedBall (0 : V2) 1
    have hint : (interior L.space).Nonempty := by
      rw [hLs, interior_closedBall']
      exact ⟨0, mem_ball_self zero_lt_one⟩
    obtain ⟨t, ht, hst, htc⟩ := L.fxg hL hcv hint hsL
    obtain ⟨v, hv, hsv, hvc, _⟩ := hf.q1p hi hs ht hst
      (show t.card = 3 by simpa using htc)
    exact ⟨v, hv, hsv, hvc⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
theorem fF.acfF
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C : Set E} (hC : IsClosed C)
    {old f g : E → (ι → ℝ)}
    (hold : fF old K.space)
    (hf : fF f C) (hg : Qn g K.space)
    (aEK : EqOn g f (K.space ∩ C))
    (cpx : EqOn g old (K.space \ C)) :
    fF g K.space := by
  obtain ⟨v, W, _, hCW, hv, hvf⟩ := hf.dYf
  apply K.duf hK
  intro x
  have hlocal : ∃ (J : SimplicialComplex ℝ E) (V : Set K.space),
      J.faces.Finite ∧ IsOpen V ∧ x ∈ V ∧
      Subtype.val '' V ⊆ J.space ∧ fF g J.space := by
    by_cases hx : (x : E) ∈ C
    · obtain ⟨L, hL, hxL, _, hvL⟩ := hv x (hCW hx)
      obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJL⟩ :=
        K.a7f hK x
          (isOpen_interior.preimage continuous_subtype_val) hxL
      have hJL' : J.space ⊆ L.space := fun y hy =>
        interior_subset (hJL (show (⟨y, hJK hy⟩ : K.space) ∈
          (Subtype.val : K.space → E) ⁻¹' J.space from hy))
      refine ⟨J, V, hJ, hV, hxV, hVJ, ?_⟩
      apply (hold.restrict J hJ hJK).kp8
        ((hvL.afb hL).restrict J hJ hJL') (hg.mono hJK)
      intro y hy
      by_cases hyC : y ∈ C
      · exact Or.inr ((aEK ⟨hJK hy, hyC⟩).trans (hvf hyC).symm)
      · exact Or.inl (cpx ⟨hJK hy, hyC⟩)
    · obtain ⟨J, V, hJ, hJK, hV, hxV, hVJ, hJC⟩ :=
        K.a7f hK x
          (hC.isOpen_compl.preimage continuous_subtype_val) hx
      refine ⟨J, V, hJ, hV, hxV, hVJ, (hold.restrict J hJ hJK).congr ?_⟩
      intro y hy
      exact (cpx ⟨hJK hy, hJC (show (⟨y, hJK hy⟩ : K.space) ∈
        (Subtype.val : K.space → E) ⁻¹' J.space from hy)⟩).symm
  obtain ⟨J, V, _, hV, hxV, hVJ, L, hL, hLJ, hgL⟩ := hlocal
  exact ⟨L, V, hL, hV, hxV, fun y hy => hLJ.symm ▸ hVJ hy, hgL⟩
end Geometry
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qb ℝ E]
noncomputable def aiu (K : SimplicialComplex ℝ E) : ℤ :=
  (Nat.card (K.acf 1) : ℤ) - Nat.card (K.acf 2) + Nat.card (K.acf 3)
theorem dut (K : SimplicialComplex ℝ E) :
    K.aiu = (Nat.card K.vertices : ℤ) -
      Nat.card (PreAbstractSimplicialComplex.afK.Edge
        K.lJ.toPreAbstractSimplicialComplex) +
      Nat.card (PreAbstractSimplicialComplex.afK.Triangle
        K.lJ.toPreAbstractSimplicialComplex) := by
  rw [aiu, K.mXb,
    Nat.card_congr (K.aFD 2), Nat.card_congr (K.aFD 3)]
theorem kmI (K : SimplicialComplex ℝ E) {r : ℕ}
    (h : Nat.card K.vertices +
      Nat.card (PreAbstractSimplicialComplex.afK.Triangle
        K.lJ.toPreAbstractSimplicialComplex) + r =
      Nat.card (PreAbstractSimplicialComplex.afK.Edge
        K.lJ.toPreAbstractSimplicialComplex) + 2) :
    K.aiu = 2 - (r : ℤ) := by
  rw [K.dut]
  omega
theorem nb1 (K L U : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hU : U.faces = K.faces ∪ L.faces) (n : ℕ) :
    Nat.card (U.acf n) + Nat.card ((K ⊓ L).acf n) =
      Nat.card (K.acf n) + Nat.card (L.acf n) := by
  let A := {s : Finset E | s ∈ K.faces ∧ s.card = n}
  let B := {s : Finset E | s ∈ L.faces ∧ s.card = n}
  have hA : A.Finite := hK.subset (fun _ hs => hs.1)
  have hB : B.Finite := hL.subset (fun _ hs => hs.1)
  have hUnion : {s : Finset E | s ∈ U.faces ∧ s.card = n} = A ∪ B := by
    ext s
    simp only [hU, mem_ofPred_eq, mem_union, A, B]
    tauto
  have aDG : {s : Finset E | s ∈ (K ⊓ L).faces ∧ s.card = n} = A ∩ B := by
    ext s
    change ((s ∈ K.faces ∧ s ∈ L.faces) ∧ s.card = n) ↔
      (s ∈ K.faces ∧ s.card = n) ∧ (s ∈ L.faces ∧ s.card = n)
    tauto
  change {s : Finset E | s ∈ U.faces ∧ s.card = n}.ncard +
      {s : Finset E | s ∈ (K ⊓ L).faces ∧ s.card = n}.ncard = A.ncard + B.ncard
  rw [hUnion, aDG]
  exact Set.ncard_union_add_ncard_inter A B hA hB
theorem dgO (K L U : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hU : U.faces = K.faces ∪ L.faces) :
    U.aiu + (K ⊓ L).aiu =
      K.aiu + L.aiu := by
  have h1 := congrArg (fun n : ℕ => (n : ℤ))
    (nb1 K L U hK hL hU 1)
  have h2 := congrArg (fun n : ℕ => (n : ℤ))
    (nb1 K L U hK hL hU 2)
  have h3 := congrArg (fun n : ℕ => (n : ℤ))
    (nb1 K L U hK hL hU 3)
  simp only [Nat.cast_add] at h1 h2 h3
  dsimp only [aiu]
  omega
end Geometry.SimplicialComplex
end
section
open Set ContinuousLinearMap
namespace PoincareMT.aY.Smoothing
variable {E T : Type*} [Qa E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qa T] [Qb ℝ T]
noncomputable def abT8 (n : ℕ) (V : Submodule ℝ E)
    (b : Module.Basis (Fin (n + 3)) ℝ V) :
    cjp (V.subtypeL.comp (cWP b))
      (V.subtype '' ((bbA n).dva b).cone.space) ≃ₜ
      m7F n V b :=
  Homeomorph.setCongr (by
    ext Q
    exact and_congr Iff.rfl
      ((bbA n).abT9 V b Q).symm)
theorem abTy (n : ℕ) (V : Submodule ℝ E)
    (b : Module.Basis (Fin (n + 3)) ℝ V) :
    Qr (cjp (V.subtypeL.comp (cWP b))
      (V.subtype '' ((bbA n).dva b).cone.space)) := by
  let := abUa n V b
  exact (abT8 n V b).contractibleSpace
end PoincareMT.aY.Smoothing
end
section
open Set Geometry
open scoped Topology
namespace PoincareMT.aY.afP
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
private theorem abRf {β : Type*}
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    (label : {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1} → β)
    (hadj : ∀ s t, ∀ r : Finset E, r.card = Module.finrank ℝ E →
      r ⊆ s.val → r ⊆ t.val → label s = label t) :
    ∀ s t, label s = label t := by
  classical
  let Small : Set (Finset E) := {s | s ∈ K.faces ∧ s.card < Module.finrank ℝ E}
  have biS : Small.Finite := hK.subset (fun _ hs => hs.1)
  let : Finite Small := biS.to_subtype
  let A : Small → Qo ℝ E := fun s => affineSpan ℝ (s.val : Set E)
  have hcodim : ∀ s, Module.finrank ℝ (A s).direction + 1 < Module.finrank ℝ E := by
    intro s
    have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces s.property.1)
    have hc : s.val.card = (s.val.card - 1) + 1 := by omega
    change Module.finrank ℝ (affineSpan ℝ (s.val : Set E)).direction + 1 < _
    rw [K.bzb s.property.1 hc]
    have hslt := s.property.2
    omega
  have kZ : ∀ s, A s ≠ ⊤ := by
    intro s hs
    have h := hcodim s
    rw [hs, AffineSubspace.direction_top, finrank_top] at h
    omega
  let U : Set E := interior K.space \ ⋃ s, (A s : Set E)
  have hU : IsPathConnected U := AffineSubspace.gRD
    A hcodim isOpen_interior hcv.interior hne
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isConnected.isPreconnected
  let Full := {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1}
  have bmn (x : U) : ∃ s : Full, (x : E) ∈ convexHull ℝ (s.val : Set E) := by
    obtain ⟨s, hs, hcard, hxs⟩ := K.dZM hK x.property.1
    exact ⟨⟨s, hs, hcard⟩, hxs⟩
  choose piece aqP using bmn
  let value : U → β := fun x => label (piece x)
  have hlocal : IsLocallyConstant value := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨s, hs, hxs⟩ := K.aYl hK
      (interior_subset x.property.1)
    have hcard : Module.finrank ℝ E ≤ s.card := by
      by_contra hn
      apply x.property.2
      exact mem_iUnion.mpr ⟨⟨s, hs, not_le.mp hn⟩,
        convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs)⟩
    have hbase : s ⊆ (piece x).val := K.aIr
      hs (piece x).property.1 hxs (aqP x)
    have hpoint (t : Full) (hxt : (x : E) ∈ convexHull ℝ (t.val : Set E)) :
        label t = label (piece x) := by
      have hst : s ⊆ t.val := K.aIr hs t.property.1 hxs hxt
      have htcard := t.property.2
      have cpK := (piece x).property.2
      by_cases hc : s.card = Module.finrank ℝ E + 1
      · have ht : s = t.val := Finset.eq_of_subset_of_card_le hst (by omega)
        have hb : s = (piece x).val := Finset.eq_of_subset_of_card_le hbase (by omega)
        exact congrArg label (Subtype.ext (ht.symm.trans hb))
      · have hle := Finset.card_le_card hbase
        have hb := (piece x).property.2
        exact hadj t (piece x) s (by omega) hst hbase
    let Bad : Set (Finset E) := {t | t ∈ K.faces ∧ (x : E) ∉ convexHull ℝ (t : Set E)}
    let Z : Set E := ⋃ t ∈ Bad, convexHull ℝ (t : Set E)
    have cQm : Bad.Finite := hK.subset (fun _ ht => ht.1)
    have hZ : IsClosed Z :=
      (cQm.isCompact_biUnion (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
    have hxZ : (x : E) ∉ Z := by
      intro hx
      obtain ⟨t, abRg, hxt⟩ := mem_iUnion₂.mp hx
      exact abRg.2 hxt
    have iJ : ∀ᶠ y : U in 𝓝 x, (y : E) ∉ Z :=
      continuous_subtype_val.continuousAt.eventually (hZ.isOpen_compl.mem_nhds hxZ)
    filter_upwards [iJ] with y hy
    apply hpoint (piece y)
    by_contra hxy
    exact hy (mem_iUnion₂.mpr ⟨(piece y).val, ⟨(piece y).property.1, hxy⟩, aqP y⟩)
  have bbG (s : Full) : ∃ x : U, piece x = s := by
    have hint : (interior (convexHull ℝ (s.val : Set E))).Nonempty := by
      apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      simpa using ((K.indep s.property.1).bY5 s.property.2).tot
    obtain ⟨x, hxs, hxA⟩ := (AffineSubspace.eg1 A kZ).inter_open_nonempty
      (interior (convexHull ℝ (s.val : Set E))) isOpen_interior hint
    have hxU : x ∈ U :=
      ⟨interior_mono (K.convexHull_subset_space s.property.1) hxs, hxA⟩
    let y : U := ⟨x, hxU⟩
    have hsub : s.val ⊆ (piece y).val := K.aIr
      s.property.1 (piece y).property.1 (interior_subset_intrinsicInterior hxs) (aqP y)
    have he : s.val = (piece y).val := Finset.eq_of_subset_of_card_le hsub (by
      rw [s.property.2, (piece y).property.2])
    exact ⟨y, Subtype.ext he.symm⟩
  intro s t
  obtain ⟨x, hx⟩ := bbG s
  obtain ⟨y, hy⟩ := bbG t
  have h := hlocal.apply_eq_of_preconnectedSpace x y
  change label (piece x) = label (piece y) at h
  rwa [hx, hy] at h
theorem abRh
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : 0 < Module.finrank ℝ E)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    {f : E → E} (hf : InjOn f K.space)
    (A : {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1} → E ≃ᵃ[ℝ] E)
    (hA : ∀ s, EqOn (A s) f (convexHull ℝ (s.val : Set E))) :
    ∀ s t, 0 < LinearMap.det ((A s).linear : E →ₗ[ℝ] E) *
      LinearMap.det ((A t).linear : E →ₗ[ℝ] E) := by
  classical
  let label := fun s => 0 < LinearMap.det ((A s).linear : E →ₗ[ℝ] E)
  have hadj : ∀ s t, ∀ r : Finset E, r.card = Module.finrank ℝ E →
      r ⊆ s.val → r ⊆ t.val → label s = label t := by
    intro s t r hr hrs hrt
    by_cases hst : s = t
    · rw [hst]
    have abRi : s.val ≠ t.val := fun h => hst (Subtype.ext h)
    have hpos := abQw K hdim
      s.property.1 t.property.1 hr s.property.2 t.property.2 hrs hrt abRi hf
      (A s) (A t) (hA s) (hA t)
    apply propext
    constructor
    · intro hs
      by_contra ht
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt ht))) hpos
    · intro ht
      by_contra hs
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) ht.le)) hpos
  have hconst := abRf K hK hcv hne label hadj
  intro s t
  have hiff : label s ↔ label t := iff_of_eq (hconst s t)
  rcases lt_or_gt_of_ne (A s).linear.isUnit_det'.ne_zero with hs | hs
  · rcases lt_or_gt_of_ne (A t).linear.isUnit_det'.ne_zero with ht | ht
    · exact mul_pos_of_neg_of_neg hs ht
    · exact (not_lt_of_ge hs.le (hiff.mpr ht)).elim
  · exact mul_pos hs (hiff.mp hs)
theorem abFR
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hdim : 0 < Module.finrank ℝ E)
    (hcv : Convex ℝ K.space) (hne : (interior K.space).Nonempty)
    {f : E → E} (hf : K.n9 f) (hinj : InjOn f K.space) :
    ∃ A : {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1} → E ≃ᵃ[ℝ] E,
      (∀ s, EqOn (A s) f (convexHull ℝ (s.val : Set E))) ∧
      ∀ s t, 0 < LinearMap.det ((A s).linear : E →ₗ[ℝ] E) *
        LinearMap.det ((A t).linear : E →ₗ[ℝ] E) := by
  classical
  have aiE (s : {s : Finset E // s ∈ K.faces ∧ s.card = Module.finrank ℝ E + 1}) :
      ∃ A : E ≃ᵃ[ℝ] E, EqOn A f (convexHull ℝ (s.val : Set E)) := by
    obtain ⟨a, ha⟩ := hf s.val s.property.1
    have hia : InjOn a.toAffineMap (convexHull ℝ (s.val : Set E)) := by
      intro x hx y hy hxy
      exact hinj (K.convexHull_subset_space s.property.1 hx)
        (K.convexHull_subset_space s.property.1 hy) ((ha hx).trans (hxy.trans (ha hy).symm))
    obtain ⟨A, hAa⟩ := riF
      K s.property.1 s.property.2 a.toAffineMap hia
    refine ⟨A, fun x hx => ?_⟩
    change A.toAffineMap x = f x
    rw [hAa]
    exact (ha hx).symm
  choose A hA using aiE
  exact ⟨A, hA, abRh K hK hdim hcv hne hinj A hA⟩
end PoincareMT.aY.afP
end
section
open Set Metric Geometry
namespace PoincareMT.aY.afP
local notation "V2" => (Fin 2 → ℝ)
local notation "V" => ((ℝ × ℝ) × ℝ)
variable {E : Type*} [Qa E] [Qb ℝ E]
  [FiniteDimensional ℝ E]
structure kne (R D : Set E) where
  chart : Qc E V
  afd : k7 chart chart.source
  abFb : k7 chart.symm chart.target
  model :
    (chart.source ⊆ interior R ∧
      ∀ x ∈ chart.source, x ∈ D ↔ (chart x).2 = 0) ∨
    ((∀ x ∈ chart.source, x ∈ R ↔ 0 ≤ (chart x).1.1) ∧
      ∀ x ∈ chart.source, x ∈ D ↔ 0 ≤ (chart x).1.1 ∧ (chart x).2 = 0)
variable [Qg E]
structure aqk (R D : Set E)
    (b : closedBall (0 : V2) 1 ≃ₜ D) where
  ambient : SimplicialComplex ℝ E
  region : SimplicialComplex ℝ E
  disk : SimplicialComplex ℝ E
  boundary : SimplicialComplex ℝ E
  finite : ambient.faces.Finite
  gWV : region ≤ ambient
  aQa : disk ≤ ambient
  boundary_le : boundary ≤ ambient
  dZX : region.space = R
  beI : disk.space = D
  bh4 : boundary.space = frontier R
  cWG : R ⊆ interior ambient.space
  rhS : ∀ s ∈ ambient.faces,
    (∀ v ∈ s, v ∈ disk.vertices) → s ∈ disk.faces
  inverse : E → V2
  bzs : disk.n9 inverse
  inverse_eq : ∀ x : D, inverse x = b.symm x
  aB3 : disk.vertices → kne R D
  bKr : ∀ p : disk.vertices,
    (ambient.jZ p).space ⊆ (aB3 p).chart.source
  bBx : ∀ p : disk.vertices,
    (ambient.jZ p).n9 (aB3 p).chart
theorem abFg
    {R D : Set E} (hR : Qh R) (hreg : closure (interior R) = R)
    (hDR : D ⊆ R) (b : closedBall (0 : V2) 1 ≃ₜ D) (hb : b.f8)
    (JF : SimplicialComplex ℝ E) (hJF : JF.faces.Finite)
    (cW : JF.space = frontier R)
    (abp : ∀ p : D, ∃ H : kne R D,
      (p : E) ∈ H.chart.source) :
    Nonempty (aqk R D b) := by
  classical
  obtain ⟨JR, _, hJR, _, iYb, _⟩ :=
    SimplicialComplex.q80 hR hreg
      JF hJF cW
  obtain ⟨u, hu, hbu⟩ := hb.symm
  have m3x := hu
  obtain ⟨JD, hJD, rhT, _⟩ := m3x
  obtain ⟨K0, hK0, hRK0, _⟩ :=
    SimplicialComplex.a3s hR isOpen_univ (subset_univ R)
  obtain ⟨g, hg, hgu, _, _⟩ := hu.ds8 K0 hK0
    (hDR.trans (hRK0.trans interior_subset)) isOpen_univ (subset_univ D)
  obtain ⟨T, hT, hTK0, hgT⟩ := hg
  obtain ⟨K, hK, asp, hKT⟩ := K0.dgp T hK0 hT hTK0.symm
  have hgK : K.n9 g := hKT.a50 hgT
  have hRK : R ⊆ interior K.space := by rwa [asp.aaN]
  let J : Fin 3 → SimplicialComplex ℝ E := ![JR, JD, JF]
  have hJ (i : Fin 3) : (J i).faces.Finite := by
    fin_cases i
    · exact hJR
    · exact hJD
    · exact hJF
  have hJK (i : Fin 3) : (J i).space ⊆ K.space := by
    fin_cases i
    · change JR.space ⊆ K.space
      rw [iYb]
      exact hRK.trans interior_subset
    · change JD.space ⊆ K.space
      rw [rhT]
      exact hDR.trans (hRK.trans interior_subset)
    · change JF.space ⊆ K.space
      rw [cW]
      exact hR.isClosed.frontier_subset.trans (hRK.trans interior_subset)
  choose H hpH using abp
  obtain ⟨S, L, hS, hSK, hL, ac6⟩ :=
    K.abFj hK J hJ hJK hu.isCompact
      (hDR.trans hRK) (fun p => (H p).chart) (fun p => (H p).chart.source)
      (fun p => (H p).afd) hpH
  have hLD : (L 1).space = D := (hL 1).2.1.trans rhT
  have ao3 (p : (L 1).vertices) : ∃ q : D,
      (S.jZ p).space ⊆ (H q).chart.source ∧
      (S.jZ p).n9 (H q).chart := by
    have hpS : (p : E) ∈ S.vertices := (hL 1).1 p.property
    have hpD : (p : E) ∈ D := hLD.subset ((L 1).vertices_subset_space p.property)
    exact ac6 p hpS hpD
  choose q hsource axC using ao3
  refine ⟨{
    ambient := S
    region := L 0
    disk := L 1
    boundary := L 2
    finite := hS
    gWV := (hL 0).1
    aQa := (hL 1).1
    boundary_le := (hL 2).1
    dZX := (hL 0).2.1.trans iYb
    beI := hLD
    bh4 := (hL 2).2.1.trans cW
    cWG := ?_
    rhS := (hL 1).2.2
    inverse := g
    bzs := fun s hs => (hSK.a50 hgK) s ((hL 1).1 hs)
    inverse_eq := fun x => (hgu x.property).trans (hbu x).symm
    aB3 := fun p => H (q p)
    bKr := hsource
    bBx := axC }⟩
  rwa [hSK.aaN]
end PoincareMT.aY.afP
end
section
open Set Metric
open Geometry
namespace PoincareMT.aY
theorem abLH (ι : Type*) [Fintype ι] (J : Finset ι) :
    ∃ p : Qc (ι → ℝ) (ι → ℝ),
      p.source = univ ∧ p.target = ball 0 2 ∧
      (∀ x, ‖x‖ ≤ 1 → p x = x) ∧
      k7 p p.source ∧ k7 p.symm p.target ∧
      MapsTo p (ap1 J) (ap1 J) ∧
      ∀ (g : (ι → ℝ) ≃ₜ (ι → ℝ)) (C : ℝ), (∀ x, ‖g x - x‖ ≤ C) →
        ∃ H : (ι → ℝ) ≃ₜ (ι → ℝ),
          (∀ x, H (p x) = p (g x)) ∧ ∀ y ∉ ball (0 : ι → ℝ) 2, H y = y := by
  classical
  obtain ⟨K, B, _, btX, ei0, abRQ⟩ :=
    SimplicialComplex.abRR (ι → ℝ)
  have hN (s : Finset (ι → ℝ)) (hs : s ∈ K.faces) :
      s.card ≤ Module.finrank ℝ (ι → ℝ) + 1 := by
    have h := (K.indep hs).card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simpa only [Fintype.card_coe] using h
  obtain ⟨L, gCV, hLK, _, hLH⟩ :=
    K.rmP
      ei0 hN (koH J)
  obtain ⟨D, bJd, hDL, aus⟩ := L.rhx gCV
  have hDK := hDL.trans hLK
  have cMK : D.space = univ := hDK.aaN.trans btX
  have hDH : ∀ A ∈ koH J, D.aTV A :=
    fun A hA => hDL.eEk (hLH A hA)
  let e : Qc (ι → ℝ) (ι → ℝ) := OpenPartialHomeomorph.aU7
  have hs (s : Finset (ι → ℝ)) (hs : s ∈ D.faces) :=
    NormedSpace.rhy s (D.indep hs) (aus s hs)
  obtain ⟨p, hps, hpt, hp, aeu, asx, abw⟩ :=
    D.rhz e cMK (fun x _ => bJd x)
      (fun s hs' => (hs s hs').1) (fun s hs' => (hs s hs').2)
  have hfix (x : ι → ℝ) (hx : ‖x‖ ≤ 1) : p x = x := by
    apply hp.rhA aus _ x (cMK.symm ▸ mem_univ x) hx
    intro v hv aB7
    exact (aeu hv).trans (NormedSpace.fwH aB7)
  have m5E : MapsTo p (ap1 J) (ap1 J) := by
    intro x hx
    apply hp.koI (koH J) hDH
      (gXl J) _ x (cMK.symm ▸ mem_univ x)
      ((rmQ J x).mp hx)
    intro v hv hvH
    rw [aeu hv]
    exact abRS J ((rmQ J v).mpr hvH)
  refine ⟨p, hps, hpt, hfix, asx, abw, m5E, ?_⟩
  let q : (ι → ℝ) ≃ₜ ball (0 : ι → ℝ) 2 :=
    (Homeomorph.Set.univ (ι → ℝ)).symm.trans
      ((Homeomorph.setCongr hps.symm).trans
        (p.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hpt)))
  have hq (x : ι → ℝ) : (q x : ι → ℝ) = p x := rfl
  have yJ (x : ι → ℝ) :
      ‖(q x : ι → ℝ) - NormedSpace.aU7 x‖ ≤
        (2 * B) * (2 - ‖NormedSpace.aU7 x‖) := by
    rw [hq]
    exact hp.abRT aeu (hDK.diam_le abRQ)
      (cMK.symm ▸ mem_univ x)
  intro g C hC
  obtain ⟨H, hH, auH⟩ := q.abRU yJ g hC
  exact ⟨H, fun x => by simpa only [hq] using hH x, auH⟩
end PoincareMT.aY
end
section
universe u
namespace PoincareMT
theorem aakq : eOt.{u} := by
  refine ⟨fun _G54 {_A _B} _C E _hE foq => ?_⟩
  exact ⟨E.aakr foq⟩
end PoincareMT
end
section
open Set Topology Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}}
theorem aagv (B C : ahm A)
    (hcenter : B.map 0 = C.map 0) :
    ∃ r : ℝ, 0 < r ∧
      ∃ e : Qq (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
        (∀ x : cZ, ‖x‖ < r →
          e (B.map x) = C.map (f5p B C hcenter x)) ∧
        (∀ y : A.carrier, y ∉ C.map '' Metric.ball 0 2 → e y = y) := by
  let L := f5p B C hcenter
  let f := b7x B C
  let g := b7x C B
  let k : cZ → cZ := fun x => L (g x)
  have hk : ContDiffOn ℝ ∞ k (gQo C B) :=
    L.contDiff.comp_contDiffOn (gQp C B)
  have hk0 : k 0 = 0 := by
    change L (b7x C B 0) = 0
    rw [mBN C B hcenter.symm, map_zero]
  have hk' : fderiv ℝ k 0 = ContinuousLinearMap.id ℝ cZ :=
    aagm B C hcenter
  obtain ⟨δ, hδ, hδR, E, _, hinner, o9⟩ :=
    aacl k (f5n C B)
      (f5o C B hcenter.symm) hk hk0 hk' (3 / 2) (by norm_num)
  have fdQ : ∀ z : cZ, 3 / 2 ≤ ‖z‖ → E z = z :=
    fun z hz => o9 z (hδR.le.trans hz)
  let e := fsf E fdQ C
  have hf0 : f 0 = 0 := mBN B C hcenter
  have hfn : gQo B C ∈ 𝓝 (0 : cZ) :=
    (f5n B C).mem_nhds
      (f5o B C hcenter)
  have hfc : ContinuousAt f 0 := ((gQp B C).contDiffAt hfn).continuousAt
  have hpre : f ⁻¹' Metric.ball 0 (δ / 2) ∈ 𝓝 (0 : cZ) := by
    apply hfc
    rw [hf0]
    exact Metric.ball_mem_nhds 0 (by positivity)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hfn hpre)
  refine ⟨r, hr, e, ?_, ?_⟩
  · intro x hx
    have hx' := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hfx : ‖f x‖ ≤ δ / 2 := by
      exact le_of_lt (by simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hx'.2)
    change cDO C E (B.map x) = C.map (L x)
    rw [dHw C E hx'.1.2]
    change C.map (E (f x)) = C.map (L x)
    rw [hinner (f x) hfx]
    change C.map (L (b7x C B (b7x B C x))) = C.map (L x)
    rw [qJy B C hx'.1]
  · intro y hy
    change cDO C E y = y
    exact eBh C E hy
theorem aafd (B C : ahm A)
    (hBC : B.map 0 ∈ C.map '' Metric.ball 0 2)
    {O : Set A.carrier} (hO : IsOpen O) (hpO : B.map 0 ∈ O) :
    ∃ L : cZ ≃L[ℝ] cZ,
      (L : cZ →L[ℝ] cZ) =
        fderiv ℝ (fun x => C.inverse (B.map x)) 0 ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ e : Qq (𝓡 3) (𝓡 3) A.carrier A.carrier ∞,
          (∀ x : cZ, ‖x‖ < r →
            e (B.map x) = C.map (C.inverse (B.map 0) + L x)) ∧
          (∀ y : A.carrier, y ∉ O → e y = y) := by
  obtain ⟨t, ht, D, jwa, dmr, hD0, hDO⟩ :=
    aagw C (B.map 0) hBC hO hpO
  let LD := f5p B D hD0.symm
  let S : cZ ≃L[ℝ] cZ :=
    (LinearEquiv.smulOfNeZero ℝ cZ t ht.ne').toContinuousLinearEquiv
  let L : cZ ≃L[ℝ] cZ := LD.trans S
  have hL (x : cZ) : L x = t • LD x := rfl
  have aagx : (L : cZ →L[ℝ] cZ) =
      t • fderiv ℝ (b7x B D) 0 := by
    ext x
    rfl
  have hfd := ((gQp B D).contDiffAt
    ((f5n B D).mem_nhds
      (f5o B D hD0.symm))).differentiableAt (by simp)
  have axC : (fun x => C.inverse (B.map x)) =
      (fun x => C.inverse (B.map 0) + t • b7x B D x) := by
    funext x
    change C.inverse (B.map x) = C.inverse (B.map 0) + t • D.inverse (B.map x)
    rw [dmr, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  have aYO : HasFDerivAt (fun x => C.inverse (B.map x))
      (t • fderiv ℝ (b7x B D) 0) 0 := by
    rw [axC]
    exact (hfd.hasFDerivAt.const_smul t).const_add (C.inverse (B.map 0))
  obtain ⟨r, hr, e, he, mxl⟩ := aagv B D hD0.symm
  refine ⟨L, aagx.trans aYO.fderiv.symm, r, hr, e, ?_, ?_⟩
  · intro x hx
    rw [he x hx, jwa, hL]
  · intro y hy
    exact mxl y (fun hmem => hy (hDO hmem))
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aait
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] (i : Fin (F.event T hT).w6) :
    IsConnected ((F.event T hT).caps i).carrier := by
  have hr : 0 < F.n5.s9.radius + 4 := by
    linarith [F.n5.s9.radius_pos]
  have hball := (isPathConnected_ball F.n5.metric 0 hr).isConnected
  have hsubset :
      F.n5.metric.ball 0 (F.n5.s9.radius + 4) ⊆
      F.n5.metric.ball 0 (F.n5.s9.radius + 5) := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  have himage := hball.image ((F.event T hT).ah7 i).at6
    (((F.event T hT).ah7 i).c2I.continuousOn.mono hsubset)
  rw [← (F.event T hT).b6F i]
  exact himage.closure.image ((F.event T hT).atJ i)
    ((F.event T hT).bJh i).continuous.continuousOn
theorem aaiu
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (C : a8b
      (F.slice (F.event T hT).kQ) (F.slice T)) :
    qnk F T hT C where
  moO i := z8R C (aait F T hT i)
def aafJ
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (C : a8b
      (F.slice (F.event T hT).kQ) (F.slice T)) :
    fqC F T hT where
  conclusion := C
  gNx := aaiu F T hT C
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
variable {M Q : Type*} [Qe M] [Qe Q]
  [Qj (Qd ℝ (Fin 3)) M]
  [Qj (Qd ℝ (Fin 3)) Q]
  [Qi (𝓡 3) ∞ M] [Qi (𝓡 3) ∞ Q]
noncomputable def iK3 (g : RiemannianMetric 3 Q)
    (e : Qq (𝓡 3) (𝓡 3) M Q ∞) : RiemannianMetric 3 M :=
  g.atF e e.isLocalDiffeomorph
theorem aabH (g : RiemannianMetric 3 Q)
    (e : Qq (𝓡 3) (𝓡 3) M Q ∞) (y : Q)
    (u v : Qf (𝓡 3) y) :
    g.inner y u v = (iK3 g e).inner (e.symm y)
      (mfderiv (𝓡 3) (𝓡 3) e.symm y u) (mfderiv (𝓡 3) (𝓡 3) e.symm y v) := by
  have heq : e ∘ e.symm = id := funext e.apply_symm_apply
  have hd := mfderiv_comp y
    ((e.contMDiff (e.symm y)).mdifferentiableAt (by simp))
    ((e.symm.contMDiff y).mdifferentiableAt (by simp))
  rw [heq, mfderiv_id] at hd
  have hderiv (w : Qf (𝓡 3) y) :
      mfderiv (𝓡 3) (𝓡 3) e (e.symm y)
        (mfderiv (𝓡 3) (𝓡 3) e.symm y w) = w := by
    exact (congrArg (fun L => L w) hd).symm
  change g.inner y u v = g.inner (e (e.symm y))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y u))
    (mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (mfderiv (𝓡 3) (𝓡 3) e.symm y v))
  rw [hderiv, hderiv, e.apply_symm_apply]
noncomputable def kaF {g : RiemannianMetric 3 Q}
    (D : aO g) (e : Qq (𝓡 3) (𝓡 3) M Q ∞) :
    aO (iK3 g e) := by
  refine (iK3 g e).eJE
    (N := fun _ : Unit => Q) (fun _ => g) (fun _ => D) (fun _ => e.symm)
    (fun _ => e.symm.contMDiff) ?_
    (fun _ => aabH g e) ?_
  · intro _ y
    change (e.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) y).toContinuousLinearMap.IsInvertible
    exact ContinuousLinearMap.isInvertible_equiv
  · intro x
    exact ⟨(), e x, e.symm_apply_apply x⟩
theorem aabz {g : RiemannianMetric 3 Q}
    (D : aO g) (e : Qq (𝓡 3) (𝓡 3) M Q ∞)
    (aeV : aC7 g D) :
    aC7 (iK3 g e)
      (kaF D e) := by
  obtain ⟨c, hc, kq⟩ := aeV
  refine ⟨c, hc, ?_⟩
  intro x u v hu hv huv
  have ht := (kaF D e).bdj
    D isOpen_univ e.contMDiff.contMDiffOn (fun _ _ _ _ => rfl)
    (Set.mem_univ x) u v u v
  have hu' : g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
      (mfderiv (𝓡 3) (𝓡 3) e x u) = 1 := hu
  have hv' : g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x v)
      (mfderiv (𝓡 3) (𝓡 3) e x v) = 1 := hv
  have huv' : g.inner (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
      (mfderiv (𝓡 3) (𝓡 3) e x v) = 0 := huv
  calc
    (kaF D e).oH x u v =
        D.oH (e x) (mfderiv (𝓡 3) (𝓡 3) e x u)
          (mfderiv (𝓡 3) (𝓡 3) e x v) := by
      simp only [aO.oH, ht]
      rfl
    _ = c := kq (e x) _ _ hu' hv' huv'
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
noncomputable def dfD (c t : ℝ) : ℝ := (1 / 8) * bwD c (8 * t)
noncomputable def iKs (c t : ℝ) : ℝ :=
  (1 / 8) * cLg c (8 * t)
theorem z7z {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    iKs c (dfD c t) = t := by
  unfold iKs dfD
  rw [show 8 * ((1 / 8 : ℝ) * bwD c (8 * t)) =
    bwD c (8 * t) by ring, mzx hc hc1]
  ring
theorem z7A {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (t : ℝ) :
    dfD c (iKs c t) = t := by
  unfold iKs dfD
  rw [show 8 * ((1 / 8 : ℝ) * cLg c (8 * t)) =
    cLg c (8 * t) by ring, iKt hc hc1]
  ring
theorem qEM (c : ℝ) {t : ℝ} (ht : t ≤ 5 / 32) :
    dfD c t = c * t := by
  rw [dfD, eZy c (8 * t) (by linarith)]
  ring
theorem qEL (c : ℝ) {t : ℝ} (ht : 3 / 16 ≤ t) :
    dfD c t = t := by
  rw [dfD, j99 c (8 * t) (by linarith)]
  ring
theorem z7v {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    StrictMono (dfD c) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left
    (eZz hc hc1 (mul_lt_mul_of_pos_left hst (by norm_num)))
    (by norm_num)
@[simp] theorem z7t (c : ℝ) : dfD c 0 = 0 := by
  rw [qEM c (by norm_num : (0 : ℝ) ≤ 5 / 32)]
  ring
@[simp] theorem z7p (c : ℝ) : dfD c 1 = 1 :=
  qEL c (by norm_num)
variable (A : aZ → ℝ) (k : ℝ)
noncomputable def qEO (p : e8) : e8 :=
  (p.1, dfD (k / A p.1) p.2)
noncomputable def qEP (p : e8) : e8 :=
  (p.1, iKs (k / A p.1) p.2)
variable (hA : Qt (𝓡 2) 𝓘(ℝ, ℝ) ∞ A) (hk : 0 < k)
  (hAk : ∀ z : aZ, k < A z)
include hk hAk in
theorem f4J (z : aZ) : 0 < k / A z ∧ k / A z < 1 :=
  ⟨div_pos hk (hk.trans (hAk z)), (div_lt_one (hk.trans (hAk z))).mpr (hAk z)⟩
include hA hk hAk
theorem z7B :
    Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (qEO A k) := by
  have hc : Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : e8 => k / A p.1) := by
    intro p
    exact (contDiffAt_const.div contDiffAt_id (hk.trans (hAk p.1)).ne').contMDiffAt.comp
      p (hA.comp contMDiff_fst).contMDiffAt
  have hp := hc.prodMk_space
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd :
      Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : e8 => 8 * p.2))
  exact contMDiff_fst.prodMk
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (mzy.contMDiff.comp hp))
theorem z7C :
    Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (qEP A k) := by
  have hc : Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : e8 => k / A p.1) := by
    intro p
    exact (contDiffAt_const.div contDiffAt_id (hk.trans (hAk p.1)).ne').contMDiffAt.comp
      p (hA.comp contMDiff_fst).contMDiffAt
  have hp := hc.prodMk_space
    ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd :
      Qt ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : e8 => 8 * p.2))
  have hi := z7D.contMDiffOn.comp_contMDiff hp
    (fun p => ⟨f4J A k hk hAk p.1, Set.mem_univ _⟩)
  exact contMDiff_fst.prodMk ((contDiff_const.mul contDiff_id).contMDiff.comp hi)
noncomputable def z7l :
    Qq ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun := qEO A k
  invFun := qEP A k
  left_inv p := Prod.ext rfl (z7z
    (f4J A k hk hAk p.1).1
    (f4J A k hk hAk p.1).2 p.2)
  right_inv p := Prod.ext rfl (z7A
    (f4J A k hk hAk p.1).1
    (f4J A k hk hAk p.1).2 p.2)
  contMDiff_toFun := z7B A k hA hk hAk
  contMDiff_invFun := z7C A k hA hk hAk
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable (L : cZ ≃L[ℝ] cZ)
noncomputable def bhX : ℝ :=
  1 / (2 * (‖(L.symm : cZ →L[ℝ] cZ)‖ + 1))
theorem c4d : 0 < bhX L := by
  unfold bhX
  positivity
noncomputable def dHp (w : aZ) : ℝ :=
  bhX L * ‖L.symm w.val‖
theorem f4S (w : aZ) :
    0 < dHp L w ∧ dHp L w < 1 := by
  have jg := c4d L
  have hnorm := (L.symm : cZ →L[ℝ] cZ).le_opNorm w.val
  simp only [show ‖w.val‖ = 1 by simp, mul_one] at hnorm
  have kF : bhX L *
      (‖(L.symm : cZ →L[ℝ] cZ)‖ + 1) = 1 / 2 := by
    unfold bhX
    field_simp
  constructor
  · exact mul_pos jg (norm_pos_iff.mpr (cDJ L.symm w))
  · unfold dHp
    calc
      bhX L * ‖L.symm w.val‖ ≤ bhX L *
          ‖(L.symm : cZ →L[ℝ] cZ)‖ :=
        mul_le_mul_of_nonneg_left hnorm jg.le
      _ < 1 := by nlinarith
theorem mzY {x : cZ} (hx : x ≠ 0) :
    Qu ℝ ∞ (fun y : cZ => (aAq y).val) x := by
  have h : Qu ℝ ∞ (fun y : cZ => ‖y‖⁻¹ • y) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  apply h.congr_of_eventuallyEq
  have iJ : ∀ᶠ y : cZ in 𝓝 x, y ≠ 0 :=
    isOpen_compl_singleton.mem_nhds hx
  exact iJ.mono (fun y hy => iKC hy)
theorem qFn {x : cZ} (hx : x ≠ 0) :
    Qu ℝ ∞ (fun y => dHp L (aAq y)) x := by
  have hlin : Qu ℝ ∞
      (fun y : cZ => L.symm (aAq y).val) x :=
    L.symm.contDiff.contDiffAt.comp x (mzY hx)
  exact contDiffAt_const.mul ((contDiffAt_norm ℝ
    (cDJ L.symm (aAq x))).comp x hlin)
noncomputable def cDG (ρ : ℝ) (x : cZ) : cZ :=
  (ρ * bwD (dHp L (aAq x)) (‖x‖ / ρ)) •
    (aAq x).val
noncomputable def cDH (ρ : ℝ) (x : cZ) : cZ :=
  (ρ * cLg
    (dHp L (aAq x)) (‖x‖ / ρ)) •
      (aAq x).val
variable {ρ : ℝ} (hρ : 0 < ρ)
include hρ
theorem qFo {x : cZ} (hx : x ≠ 0) :
    0 < ρ * bwD (dHp L (aAq x))
      (‖x‖ / ρ) := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  apply mul_pos hρ
  simpa only [z8x] using
    (eZz hc hc1) (div_pos (norm_pos_iff.mpr hx) hρ)
theorem mzZ {x : cZ} (hx : x ≠ 0) :
    0 < ρ * cLg
      (dHp L (aAq x)) (‖x‖ / ρ) := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  exact mul_pos hρ (z8y hc hc1
    (div_pos (norm_pos_iff.mpr hx) hρ))
theorem z8z {x : cZ} (hx : x ≠ 0) :
    aAq (cDG L ρ x) = aAq x :=
  efF _ (qFo L hρ hx)
theorem z8A {x : cZ} (hx : x ≠ 0) :
    aAq (cDH L ρ x) = aAq x :=
  efF _ (mzZ L hρ hx)
theorem qFp {x : cZ} (hx : x ≠ 0) :
    ‖cDG L ρ x‖ =
      ρ * bwD (dHp L (aAq x))
        (‖x‖ / ρ) := by
  simp only [cDG, norm_smul, Real.norm_eq_abs,
    abs_of_pos (qFo L hρ hx),
    show ‖(aAq x).val‖ = 1 by simp, mul_one]
theorem qFq {x : cZ} (hx : x ≠ 0) :
    ‖cDH L ρ x‖ =
      ρ * cLg
        (dHp L (aAq x)) (‖x‖ / ρ) := by
  simp only [cDH, norm_smul, Real.norm_eq_abs,
    abs_of_pos (mzZ L hρ hx),
    show ‖(aAq x).val‖ = 1 by simp, mul_one]
theorem z8B {x : cZ} (hx : x ≠ 0) :
    cDH L ρ x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [qFq L hρ hx]
  exact mzZ L hρ hx
theorem z79 {x : cZ} (hx : x ≠ 0) :
    cDH L ρ (cDG L ρ x) = x := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  rw [cDH, z8z L hρ hx,
    qFp L hρ hx, mul_div_cancel_left₀ _ hρ.ne',
    mzx hc hc1, mul_div_cancel₀ _ hρ.ne',
    cLi]
theorem qE5 {x : cZ} (hx : x ≠ 0) :
    cDG L ρ (cDH L ρ x) = x := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  rw [cDG, z8A L hρ hx,
    qFq L hρ hx, mul_div_cancel_left₀ _ hρ.ne',
    iKt hc hc1, mul_div_cancel₀ _ hρ.ne',
    cLi]
omit hρ in
theorem z8a {x : cZ} (hx : x ≠ 0) :
    Qu ℝ ∞ (cDG L ρ) x := by
  exact (contDiffAt_const.mul (mzy.contDiffAt.comp x
    ((qFn L hx).prodMk
      ((contDiffAt_norm ℝ hx).div_const ρ)))).smul (mzY hx)
omit hρ in
theorem z8b {x : cZ} (hx : x ≠ 0) :
    Qu ℝ ∞ (cDH L ρ) x := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  exact (contDiffAt_const.mul
    ((qFr hc hc1 (‖x‖ / ρ)).comp x
      ((qFn L hx).prodMk
        ((contDiffAt_norm ℝ hx).div_const ρ)))).smul (mzY hx)
theorem z8i {x : cZ} (hx : (3 / 2) * ρ ≤ ‖x‖) :
    cDG L ρ x = x := by
  rw [cDG, j99 _ _ ((le_div_iff₀ hρ).mpr hx),
    mul_div_cancel₀ _ hρ.ne', cLi]
theorem z8k {x : cZ} (hx : (3 / 2) * ρ ≤ ‖x‖) :
    cDH L ρ x = x := by
  obtain ⟨hc, hc1⟩ := f4S L (aAq x)
  rw [cDH,
    z8C hc hc1 ((le_div_iff₀ hρ).mpr hx),
    mul_div_cancel₀ _ hρ.ne', cLi]
theorem z8D {x : cZ} (hx : ‖x‖ ≤ (5 / 4) * ρ) :
    cDG L ρ x =
      (bhX L * ‖L.symm x‖) • (aAq x).val := by
  rw [cDG, eZy _ _ ((div_le_iff₀ hρ).mpr hx)]
  have hnorm : ‖L.symm x‖ = ‖x‖ * ‖L.symm (aAq x).val‖ := by
    conv_lhs => rw [← cLi x]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  rw [hnorm, dHp]
  congr 1
  field_simp
theorem z8e (z : aZ) {t : ℝ} (ht : 0 < t)
    (hinner : ‖L (t • z.val)‖ ≤ (5 / 4) * ρ) :
    cDG L ρ (L (t • z.val)) =
      (bhX L * t) • (a4P L z).val := by
  rw [z8D L hρ hinner, L.symm_apply_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, show ‖z.val‖ = 1 by simp, mul_one]
  have hdir : aAq (L (t • z.val)) = a4P L z := by
    rw [qFs]
    exact efF _
      (mul_pos ht (norm_pos_iff.mpr (cDJ L z)))
  rw [hdir]
end PoincareMT.M38
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M38
theorem aBZ (N : aKf.{u})
    (F : kW.{u}) (h : 2 * F.parameters.epsilon ≤ N.l8) :
    F.parameters.epsilon ≤ N.l8 := by
  linarith [F.parameters.epsilon_pos]
theorem gPG
    (F : kW.{u}) {T t : ℝ} (hT : T ∈ F.lG)
    (ht : 0 ≤ t) (htT : t ≤ T) : t ∈ F.vO :=
  F.aJc.out F.zero_mem (F.aiI hT) ⟨ht, htT⟩
theorem qGv
    (F : kW.{u}) (hF : ayj F)
    (T : ℝ) (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] :
    ∃ t : Set.Ico (F.event T hT).kQ T,
      (F.event T hT).aRp < t.1 ∧
      t.1 ∈ F.vO ∧
      Qh (Set.univ : Set (F.slice t.1).carrier) ∧
      ∀ x : (F.slice (F.event T hT).kQ).carrier,
        x ∉ interior (F.event T hT).acu →
          ajR F t.1 ((F.event T hT).abr t x)
            F.parameters.epsilon F.parameters.C := by
  obtain ⟨t, ht, htT⟩ := exists_between (F.event T hT).bF7.2
  have bJj : (F.event T hT).kQ ≤ t :=
    ((F.event T hT).bF7.1.trans ht).le
  have f45 : t ∈ F.vO := gPG F hT
    ((F.event T hT).ayz.trans bJj) htT.le
  refine ⟨⟨t, bJj, htT⟩, ht, f45, F.aLV t f45, ?_⟩
  exact hF.eTf T hT ⟨t, bJj, htT⟩ ht.le
theorem aahw
    (F : kW.{u}) (hF : ayj F)
    (T : ℝ) (hT : T ∈ F.lG) [IsEmpty (F.slice T).carrier] :
    ∃ t : Set.Ico (F.aPe T hT).kQ T,
      (F.aPe T hT).aRp < t.1 ∧
      t.1 ∈ F.vO ∧
      Qh (Set.univ : Set (F.slice t.1).carrier) ∧
      ∀ x : (F.slice (F.aPe T hT).kQ).carrier,
        ajR F t.1 ((F.aPe T hT).abr t x)
          F.parameters.epsilon F.parameters.C := by
  obtain ⟨t, ht, htT⟩ :=
    exists_between (F.aPe T hT).bF7.2
  have bJj : (F.aPe T hT).kQ ≤ t :=
    ((F.aPe T hT).bF7.1.trans ht).le
  have f45 : t ∈ F.vO := gPG F hT
    ((F.aPe T hT).ayz.trans bJj) htT.le
  refine ⟨⟨t, bJj, htT⟩, ht, f45, F.aLV t f45, ?_⟩
  exact hF.fT3 T hT ⟨t, bJj, htT⟩ ht.le
end PoincareMT.M38
end
section
open Set
open scoped Topology Manifold ContDiff
namespace PoincareMT.Topology.Surface
namespace afO
universe u
variable {M : Type u} [Qe M]
  [Qj (Qd ℝ (Fin 2)) M] [Qi (𝓡 2) ∞ M]
variable (D : afO (M := M))
def afi (a : D.ajr) (terminal : Bool) : D.vertices :=
  if terminal then ⟨(D.edge a.1 a.2).map 1, (D.g2D a).2⟩
  else ⟨(D.edge a.1 a.2).map 0, (D.g2D a).1⟩
def ahk (a : D.ajr) (terminal : Bool) (t : ℝ) : M :=
  (D.edge a.1 a.2).map (if terminal then 1 - t else t)
@[simp] theorem r36 (a : D.ajr) (terminal : Bool) :
    D.ahk a terminal 0 = (D.afi a terminal : M) := by
  cases terminal <;> simp [ahk, afi]
theorem nxP (a : D.ajr) (terminal : Bool) (t : ℝ) :
    D.ahk a terminal t = (D.edge a.1 a.2).map
      ((if terminal then 1 else 0) + (if terminal then -1 else 1) * t) := by
  cases terminal <;> simp [ahk, sub_eq_add_neg]
theorem nxJ (a : D.ajr) (t : ℝ) :
    D.ahk a true '' Icc 0 t = (D.edge a.1 a.2).map '' Icc (1 - t) 1 := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    simp [ahk]
end afO
end PoincareMT.Topology.Surface
end
