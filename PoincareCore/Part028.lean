/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved. -/
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Tactic.Ring
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Perfect
import Mathlib.Tactic.Abel
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Homotopy.Lifting
import PoincareCore.Part023
import PoincareCore.Part022
import PoincareCore.Part024
import PoincareCore.Part025
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qi" => IsCompact
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => ContDiff
local notation:max "Ql" => Continuous
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => IsManifold
local notation:max "Qo" => Diffeomorph
local notation:max "Qp" => ContDiffOn
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => ContinuousOn
local notation:max "Qs" => IsContinuousRiemannianBundle
local notation:max "Qt" => LocallyPathConnectedSpace
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => LinearIndependent
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => AddCircle
local notation:max "Qy" => MeasurableSpace
local notation:max "Qz" => MDifferentiableAt
local notation:max "Ja" => HasCompactSupport
local notation:max "Jb" => InnerProductSpace
local notation:max "Jc" => IsPathConnected
local notation:max "Jd" => IsSimplyConnected
local notation:max "Je" => ConnectedSpace
local notation:max "Jf" => IsLocalDiffeomorphAt
local notation:max "Jg" => FundamentalGroup
local notation:max "Jh" => DecidableEq
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
def b4v.symm (r : b4v) :
    b4v where
  map := r.inverse
  inverse := r.map
  tA := r.z7
  z7 := r.tA
  continuous_map := r.bp3
  bp3 := r.continuous_map
def b4v.trans (r s : b4v) :
    b4v where
  map := s.map ∘ r.map
  inverse := r.inverse ∘ s.inverse
  tA := fun z =>
    (congrArg r.inverse (s.tA (r.map z))).trans (r.tA z)
  z7 := fun z =>
    (congrArg s.map (r.z7 (s.inverse z))).trans (s.z7 z)
  continuous_map := s.continuous_map.comp r.continuous_map
  bp3 := r.bp3.comp s.bp3
variable {M : Type u} [Qb M]
  [Qf lQ M] [Qn (𝓡 3) ∞ M]
theorem sGS {γ₁ γ₂ : yW (M := M)}
    (h : gl8 γ₁ γ₂) : gl8 γ₂ γ₁ := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r.symm, fun z => ?_⟩
  change γ₂ z = γ₁ (r.inverse z)
  rw [hr, r.z7]
def sGT {g : RiemannianMetric 3 M}
    {γ₁ γ₂ : yW (M := M)} (r : b4v)
    (h : ∀ z, γ₁ z = γ₂ (r.map z)) (D : aok g γ₁) :
    aok g γ₂ where
  map := D.map
  b4t := D.b4t
  beY := D.beY
  reparameterization := D.reparameterization.trans r
  aBy := fun z => (D.aBy z).trans (h _)
  axD := D.axD
  aLK := D.aLK
  bZR := D.bZR
  a2y := D.a2y
  bKV := D.bKV
theorem sGU (g : RiemannianMetric 3 M)
    {γ₁ γ₂ : yW (M := M)} (h : gl8 γ₁ γ₂) :
    Set.range (fun D : aok g γ₁ => D.area) =
      Set.range (fun D : aok g γ₂ => D.area) := by
  have forward {γ δ : yW (M := M)} (hγδ : gl8 γ δ) :
      Set.range (fun D : aok g γ => D.area) ⊆
        Set.range (fun D : aok g δ => D.area) := by
    obtain ⟨r, hr⟩ := hγδ
    rintro a ⟨D, rfl⟩
    exact ⟨sGT r hr D, rfl⟩
  exact Set.Subset.antisymm (forward h) (forward (sGS h))
theorem sGp (g : RiemannianMetric 3 M)
    {γ₁ γ₂ : yW (M := M)} (h : gl8 γ₁ γ₂) :
    als g γ₁ = als g γ₂ :=
  congrArg sInf (sGU g h)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
theorem PoincareMT.RiemannianMetric.g6Y
    {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [T3Space M] [T3Space N] [Qy M] [BorelSpace M]
    [Qy N] [BorelSpace N]
    [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
    [Qf (Qa ℝ (Fin n)) N] [Qn (𝓡 n) ∞ N]
    (g : PoincareMT.RiemannianMetric n M) (h : PoincareMT.RiemannianMetric n N)
    {f : M → N} {U s : Set M} (hU : IsOpen U) (hs : Qi s) (hsU : s ⊆ U)
    (hf : Qg (𝓡 n) (𝓡 n) 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qc (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ C * g.cV x v) :
    h.e6 (f '' s) ≤ ENNReal.ofReal C ^ n * g.e6 s := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let : Nonempty s := hne.to_subtype
  have hlocal (p : s) : ∃ V : Set M, IsOpen V ∧ (p : M) ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y :=
    g.jjn h (hU.mem_nhds (hsU p.2))
      (fun z hz => hf.contMDiffAt (hU.mem_nhds hz)) hC hbound
  choose V hVo hpV hVU hdist using hlocal
  obtain ⟨a, ha⟩ := hs.isLindelof.indexed_countable_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hpV ⟨x,hx⟩⟩)
  let W : ℕ → Set M := fun i => V (a i) ∩ s
  have hWm (i : ℕ) : MeasurableSet (W i) := (hVo _).measurableSet.inter hs.measurableSet
  have hcover : (⋃ i, W i) = s := by
    apply Subset.antisymm (iUnion_subset fun i => inter_subset_right)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ha hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have hDm (i : ℕ) : MeasurableSet (disjointed W i) := MeasurableSet.disjointed hWm i
  have hD (i : ℕ) : h.e6 (f '' disjointed W i) ≤
      ENNReal.ofReal C ^ n * g.e6 (disjointed W i) := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qs (Qa ℝ (Fin n))
        (Qc (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    let : Qs (Qa ℝ (Fin n))
        (Qc (𝓡 n) : N → Type _) :=
      ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
    let K : ℝ≥0 := ⟨C,hC.le⟩
    have hK : (K : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq K
    have zO : LipschitzOnWith K f (disjointed W i) := by
      intro x hx y hy
      change h.edist (f x) (f y) ≤ (K : ℝ≥0∞) * g.edist x y
      rw [hK]
      exact hdist (a i) x ((disjointed_le W i hx).1)
        y ((disjointed_le W i hy).1)
    change Measure.euclideanHausdorffMeasure n (f '' disjointed W i) ≤
      ENNReal.ofReal C ^ n * Measure.euclideanHausdorffMeasure n (disjointed W i)
    simpa only [hK] using
      Poincare.dx2.eJb zO n
  have asY : (⋃ i, disjointed W i) = s := (iUnion_disjointed).trans hcover
  calc
    h.e6 (f '' s) = h.e6 (⋃ i, f '' disjointed W i) := by
      rw [← image_iUnion, asY]
    _ ≤ ∑' i, h.e6 (f '' disjointed W i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal C ^ n * g.e6 (disjointed W i) :=
      ENNReal.tsum_le_tsum hD
    _ = ENNReal.ofReal C ^ n * g.e6 s := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed W) hDm, asY]
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
private theorem tx7
    {X : Type u} [Qb X] [T2Space X] [PreconnectedSpace X]
    [WeaklyLocallyCompactSpace X] [ParacompactSpace X] (p : X) :
    Nonempty (CompactExhaustion X) := by
  classical
  choose C hC hCn using fun x : X ↦ exists_compact_mem_nhds x
  obtain ⟨V, hVo, bV6, kVl, hVC⟩ := precise_refinement
    (fun x ↦ interior (C x)) (fun _ ↦ isOpen_interior)
    (iUnion_eq_univ_iff.mpr fun x ↦ ⟨x, mem_interior_iff_mem_nhds.mpr (hCn x)⟩)
  have cze (x : X) : Qi (closure (V x)) :=
    (hC x).of_isClosed_subset isClosed_closure
      (closure_minimal ((hVC x).trans interior_subset) (hC x).isClosed)
  let step (s : Set X) := ⋃ i ∈ {i | (V i ∩ s).Nonempty}, closure (V i)
  have tx8 {s : Set X} (hs : Qi s) : Qi (step s) :=
    (kVl.finite_nonempty_inter_compact hs).isCompact_biUnion
      (fun i _ ↦ cze i)
  have joc {s : Set X} {i : X} (hi : (V i ∩ s).Nonempty) :
      V i ⊆ step s := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨i, hi, subset_closure hx⟩
  have tx9 (s : Set X) : s ⊆ interior (step s) := by
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp bV6 x
    exact interior_mono (joc ⟨x, hi, hx⟩) ((hVo i).interior_eq.symm ▸ hi)
  let K : ℕ → Set X := fun j ↦ Nat.rec {p} (fun _ s ↦ step s) j
  have hKcompact : ∀ j, Qi (K j) := by
    intro j
    induction j with
    | zero => exact isCompact_singleton
    | succ j ih => exact tx8 ih
  have hM4 (j : ℕ) : K j ⊆ interior (K (j + 1)) := tx9 _
  have hSopen : IsOpen (⋃ j, K j) := by
    have heq : (⋃ j, K j) = ⋃ j, interior (K j) := by
      apply Subset.antisymm
      · exact iUnion_subset fun j ↦ (hM4 j).trans
          (subset_iUnion (fun k ↦ interior (K k)) (j + 1))
      · exact iUnion_mono fun _ ↦ interior_subset
    rw [heq]
    exact isOpen_iUnion fun _ ↦ isOpen_interior
  have aNE : IsClosed (⋃ j, K j) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp bV6 x
    apply Filter.mem_of_superset ((hVo i).mem_nhds hi)
    intro y hy hyS
    obtain ⟨j, hj⟩ := mem_iUnion.mp hyS
    exact hx (mem_iUnion.mpr ⟨j + 1, joc ⟨y, hy, hj⟩ hi⟩)
  have hcover : (⋃ j, K j) = univ :=
    (show IsClopen (⋃ j, K j) from ⟨aNE, hSopen⟩).eq_univ
      ⟨p, mem_iUnion.mpr ⟨0, mem_singleton p⟩⟩
  exact ⟨⟨K, hKcompact, hM4, hcover⟩⟩
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qn (𝓡 n) ∞ M] [PreconnectedSpace M]
theorem fbY (g : RiemannianMetric n M) :
    Nonempty (CompactExhaustion M) := by
  classical
  rcases isEmpty_or_nonempty M with h | h
  · exact ⟨⟨fun _ ↦ ∅, fun _ ↦ isCompact_empty,
      fun _ ↦ empty_subset _, by ext x; exact isEmptyElim x⟩⟩
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  exact tx7 (Classical.arbitrary M)
theorem secondCountableTopology (g : RiemannianMetric n M) :
    SecondCountableTopology M := by
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  exact ChartedSpace.secondCountable_of_sigmaCompact (Qa ℝ (Fin n)) M
variable [Qy M] [BorelSpace M]
instance aeZ4 (g : RiemannianMetric n M) :
    SigmaFinite (e6 g) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  exact tx4 g
end PoincareMT.RiemannianMetric
end
section
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem fb5
    (g : RiemannianMetric n M)
    (e : Qd (Qa ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (he' : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    {K : ℝ≥0} (hK : 1 < K)
    (hbound : ∀ᶠ z in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      ‖A v‖ ≤ (K : ℝ) * g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ∧
      g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ≤ (K : ℝ) * ‖A v‖) :
    ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
      ∀ z ∈ U, ∀ w ∈ U,
        g.edist (e z) (e w) ≤ (K : ℝ≥0∞) * EDist.edist (A z) (A w) ∧
        EDist.edist (A z) (A w) ≤ (K : ℝ≥0∞) * g.edist (e z) (e w) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  have bZS : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩
  let Φ : Qa ℝ (Fin n) → M := e ∘ A.symm
  let Ψ : M → Qa ℝ (Fin n) := A ∘ e.symm
  have hΦ (z : Qa ℝ (Fin n)) (hz : A.symm z ∈ e.source) :
      Qq (𝓡 n) (𝓡 n) 1 Φ z := by
    exact ((he.contMDiffAt (e.open_source.mem_nhds hz)).of_le (by simp)).comp z
      A.symm.contDiff.contMDiff.contMDiffAt
  have hΨ (q : M) (hq : q ∈ e.target) : Qq (𝓡 n) (𝓡 n) 1 Ψ q := by
    exact A.contDiff.contMDiff.contMDiffAt.comp q
      ((he'.contMDiffAt (e.open_target.mem_nhds hq)).of_le (by simp))
  have hdΦ (z : Qa ℝ (Fin n)) (hz : A.symm z ∈ e.source) :
      mfderiv (𝓡 n) (𝓡 n) Φ z =
        (mfderiv (𝓡 n) (𝓡 n) e (A.symm z)) ∘L A.symm.toContinuousLinearMap := by
    rw [show Φ = e ∘ A.symm from rfl,
      mfderiv_comp z (bZS.mdifferentiableAt hz) A.symm.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, A.symm.fderiv]
  have hdΨ (q : M) (hq : q ∈ e.target) :
      mfderiv (𝓡 n) (𝓡 n) Ψ q =
        A.toContinuousLinearMap ∘L mfderiv (𝓡 n) (𝓡 n) e.symm q := by
    rw [show Ψ = A ∘ e.symm from rfl,
      mfderiv_comp q A.differentiableAt.mdifferentiableAt (bZS.mdifferentiableAt_symm hq),
      mfderiv_eq_fderiv, A.fderiv]
  let S : Set (Qa ℝ (Fin n)) := e.source ∩ {z | ∀ v,
    ‖A v‖ ≤ (K : ℝ) * g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ∧
    g.cV (e z) (mfderiv (𝓡 n) (𝓡 n) e z v) ≤ (K : ℝ) * ‖A v‖}
  have hS : S ∈ 𝓝 x := inter_mem (e.open_source.mem_nhds hx) hbound
  let T : Set M := e.target ∩ e.symm ⁻¹' S
  have hT : T ∈ 𝓝 (e x) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hx)) ?_
    apply (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
    simpa only [e.left_inv hx] using hS
  have tyr (q : M) (hq : q ∈ T) :
      ‖mfderiv (𝓡 n) (𝓡 n) Ψ q‖ₑ ≤ K := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    have hinv : mfderiv (𝓡 n) (𝓡 n) e (e.symm q)
        (mfderiv (𝓡 n) (𝓡 n) e.symm q v) = v := by
      have h := bZS.comp_symm_deriv hq.1
      exact congr($h v)
    have hb := (hq.2.2 (mfderiv (𝓡 n) (𝓡 n) e.symm q v)).1
    rw [hinv, e.right_inv hq.1] at hb
    rw [hdΨ q hq.1]
    change ‖A (mfderiv (𝓡 n) (𝓡 n) e.symm q v)‖ ≤ (K : ℝ) * g.cV q v
    exact hb
  obtain ⟨V, hV, _, hM6⟩ :=
    Poincare.kNA
      hT (fun q hq ↦ hΨ q hq.1) (zero_lt_one.trans hK) tyr
  have hAS : A.symm ⁻¹' S ∈ 𝓝 (A x) := by
    apply A.symm.continuous.continuousAt.preimage_mem_nhds
    simpa only [A.symm_apply_apply] using hS
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hAS
  have kVq (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball (A x) r) :
      ‖mfderiv (𝓡 n) (𝓡 n) Φ z‖ₑ ≤ K := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    rw [hdΦ z (hball hz).1]
    change g.cV (e (A.symm z))
      (mfderiv (𝓡 n) (𝓡 n) e (A.symm z) (A.symm v)) ≤ (K : ℝ) * ‖v‖
    simpa only [A.apply_symm_apply] using ((hball hz).2 (A.symm v)).2
  have hN : (e.source ∩ A ⁻¹' Metric.ball (A x) r) ∩ e ⁻¹' V ∈ 𝓝 x :=
    inter_mem
      (inter_mem (e.open_source.mem_nhds hx)
        (A.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)))
      ((e.continuousAt hx).preimage_mem_nhds hV)
  obtain ⟨U, hUN, hUopen, hxU⟩ := mem_nhds_iff.mp hN
  refine ⟨U, hUopen, hxU, fun z hz ↦ (hUN hz).1.1, ?_⟩
  intro z hz w hw
  have hz' := hUN hz
  have hw' := hUN hw
  constructor
  · have hd := Poincare.dNp (convex_ball _ _)
      (fun q hq ↦ hΦ q (hball hq).1) kVq hz'.1.2 hw'.1.2
    simpa only [edist, Φ, Function.comp_apply, A.symm_apply_apply] using hd
  · have hd := hM6 (e z) hz'.2 (e w) hw'.2
    simpa only [edist, Ψ, Function.comp_apply, e.left_inv hz'.1.1, e.left_inv hw'.1.1] using hd
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  [T3Space M] [Qy M] [BorelSpace M] [SecondCountableTopology M]
theorem tx1 (g h : RiemannianMetric n M)
    (hinner : ∀ x : M, ∀ v : Qc (𝓡 n) x, h.inner x v v ≤ g.inner x v v)
    {A : Set M} (hA : MeasurableSet A) : h.e6 A ≤ g.e6 A := by
  have hbound : ∀ x ∈ (univ : Set M), ∀ v : Qc (𝓡 n) x,
      h.cV ((OpenPartialHomeomorph.refl M) x)
        (mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl M) x v) ≤
          (1 : ℝ) * g.cV x v := by
    intro x _ v
    change h.cV x (mfderiv (𝓡 n) (𝓡 n) id x v) ≤ 1 * g.cV x v
    simpa [RiemannianMetric.cV] using Real.sqrt_le_sqrt (hinner x v)
  simpa using g.ckW h
    (OpenPartialHomeomorph.refl M) isOpen_univ (subset_refl _)
    contMDiff_id.contMDiffOn zero_lt_one hbound hA (subset_univ _)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem kVn (g : RiemannianMetric n M) (a : M) :
    ∃ C : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target ∧
      ∀ z ∈ Metric.ball (extChartAt (𝓡 n) a a) r,
      ∀ w ∈ Metric.ball (extChartAt (𝓡 n) a a) r,
        g.edist ((extChartAt (𝓡 n) a).symm z) ((extChartAt (𝓡 n) a).symm w) ≤
          (C : ℝ≥0∞) * EDist.edist z w := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡 n) a
  have hbound : ∀ᶠ z in 𝓝 (extChartAt (𝓡 n) a a),
      ‖mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm z‖ₑ < C := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ,
      mfderivWithin_univ] using hC
  have htarget : (extChartAt (𝓡 n) a).target ∈ 𝓝 (extChartAt (𝓡 n) a a) := by
    simpa only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] using
      extChartAt_target_mem_nhdsWithin (I := 𝓡 n) a
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem htarget hbound)
  refine ⟨C, r, hr, fun z hz ↦ (hball hz).1, fun z hz w hw ↦ ?_⟩
  apply Poincare.dNp (convex_ball _ _) ?_ ?_ hz hw
  · intro y hy
    simpa only [modelWithCornersSelf_coe, range_id, contMDiffWithinAt_univ] using
      contMDiffWithinAt_extChartAt_symm_range (I := 𝓡 n) (n := 1) a (hball hy).1
  · exact fun y hy ↦ (hball hy).2.le
theorem sVq
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal) (a : M) :
    ∃ r : ℝ, 0 < r ∧
      Metric.ball (extChartAt (𝓡 n) a a) r ⊆ (extChartAt (𝓡 n) a).target ∧
      (∀ K, Qi K → K ⊆ Metric.ball (extChartAt (𝓡 n) a a) r →
        MemLp (fun x => f ((extChartAt (𝓡 n) a).symm x)) 2 (volume.restrict K)) ∧
      ∃ p : Fin n → Qa ℝ (Fin n) → ℝ,
        (∀ i K, Qi K → K ⊆ Metric.ball (extChartAt (𝓡 n) a a) r →
          MemLp (p i) 2 (volume.restrict K)) ∧
        ∀ i, Poincare.Analysis.Sobolev.Weak.aaK i (p i)
          (fun x => f ((extChartAt (𝓡 n) a).symm x))
          (Metric.ball (extChartAt (𝓡 n) a a) r) := by
  obtain ⟨C, r, hr, hball, hdist⟩ := g.kVn a
  have zO : LipschitzOnWith C (fun x => f ((extChartAt (𝓡 n) a).symm x))
      (Metric.ball (extChartAt (𝓡 n) a a) r) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hreal := ENNReal.toReal_mono (by finiteness) (hdist x hx y hy)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hreal
    exact (hf _ _).trans hreal
  obtain ⟨hL2, p, hp, hw⟩ :=
    Poincare.Analysis.Sobolev.Weak.tyg Metric.isOpen_ball zO
  exact ⟨r, hr, hball, hL2, p, hp, hw⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem tyk (g h : RiemannianMetric n M) :
    Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (g.cGX h) := by
  intro p
  let e := (chartAt (Qa ℝ (Fin n)) p).symm
  have he : Qg (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
  have hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
  have hp : p ∈ e.target := mem_chart_source _ p
  have hx : e.symm p ∈ e.source := e.map_target hp
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hg := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hh := h.aFq
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (hD.mfderiv_injective hx)
  have hquot := (hg.1.div hh.1 hh.2.ne').contMDiffAt.comp p
    (hei.contMDiffAt (e.open_target.mem_nhds hp))
  apply hquot.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hp] with y hy
  symm
  change g.zR e (e.symm y) /
    h.zR e (e.symm y) = g.cGX h y
  rw [← g.kVp h e (e.symm y)
    (hD.mfderiv_injective (e.map_target hy)), e.right_inv hy]
theorem ocv (g h : RiemannianMetric n M) :
    Ql (g.cGX h) :=
  (g.tyk h).continuous
end PoincareMT.RiemannianMetric
end
end
section
set_option autoImplicit true
open Set Topology PoincareMT Bundle
open scoped ContDiff Manifold Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Poincare.Gluing
universe u
variable {n : ℕ} {A : Type u}
variable (U : A → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
variable [∀ i, Nonempty (Piece U i)]
abbrev a7w (i : A) :=
  letI : Qf (Qa ℝ (Fin n)) (Piece U i) :=
    (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : Qn (𝓡 n) ∞ (Piece U i) :=
    (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  RiemannianMetric n (Piece U i)
def bK7 (D : avO (fun i => Piece U i))
    (g : ∀ i, a7w U hU i) : Prop := by
  letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : ∀ i, Qn (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  exact ∀ i j (p : Piece U i), p ∈ (D.transition i j).source →
    ∀ a b : Qc (𝓡 n) p,
      (g i).inner p a b = (g j).inner (D.transition i j p)
        (mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p a)
        (mfderiv (𝓡 n) (𝓡 n) (D.transition i j) p b)
def bof
    (D : avO (fun i => Piece U i))
    (hs : buN U hU D)
    (g : ∀ i, a7w U hU i)
    (hg : bK7 U hU D g) :
    letI := atE U hU D
    letI := aQU U hU D hs
    RiemannianMetric n (Quotient D.setoid) := by
  letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : ∀ i, Qn (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  letI := atE U hU D
  letI := aQU U hU D hs
  exact Classical.choose (D.jjg g
    (cxX U hU D hs) hs hg)
theorem faR
    (D : avO (fun i => Piece U i))
    (hs : buN U hU D)
    (g : ∀ i, a7w U hU i)
    (hg : bK7 U hU D g) (i : A) :
    letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI : ∀ i, Qn (𝓡 n) ∞ (Piece U i) :=
      fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
    letI := atE U hU D
    letI := aQU U hU D hs
    ∀ (p : Piece U i) (a b : Qc (𝓡 n) p),
      (g i).inner p a b =
        (bof U hU D hs g hg).inner (D.include i p)
          (mfderiv (𝓡 n) (𝓡 n) (D.include i) p a)
          (mfderiv (𝓡 n) (𝓡 n) (D.include i) p b) := by
  letI : ∀ i, Qf (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI : ∀ i, Qn (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  letI := atE U hU D
  letI := aQU U hU D hs
  exact (Classical.choose_spec (D.jjg g
    (cxX U hU D hs) hs hg)).1 i
end Poincare.Gluing
end
end
section
set_option autoImplicit true
open TopologicalSpace Function
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin (n + 1))) M]
  [Qn (𝓡 (n + 1)) ∞ M]
  {f : M → ℝ} (hf : Qm (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (c : ℝ)
local instance sW8 :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
def arI (g : RiemannianMetric (n + 1) M) :
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    RiemannianMetric n (akZ f U c) := by
  letI := ahu hf U hreg n c
  letI := alx hf U hreg n c
  exact Induced.aOU g (aai f U c)
    (aTb hf U hreg n c)
    (eGW hf U hreg n c)
@[simp] theorem d2y (g : RiemannianMetric (n + 1) M)
    (x : akZ f U c) (v w : Qa ℝ (Fin n)) :
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    (arI hf U hreg c g).inner x v w =
      g.inner (aai f U c x)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) x v)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) x w) := rfl
end PoincareMT.RiemannianMetric
end
end
section
open Complex Set MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {V : Type*} [Qe V] [Qj ℂ V]
  [Qj ℝ V] [IsScalarTower ℝ ℂ V]
omit [IsScalarTower ℝ ℂ V] in
theorem sPI {f : ℂ → V} (hf : Qk ℝ 1 f) :
    Ql (bbO f) := by
  have hd := hf.continuous_fderiv (by simp)
  exact ((hd.clm_apply continuous_const).add
    ((hd.clm_apply continuous_const).const_smul I)).const_smul (1 / 2 : ℝ)
variable [CompleteSpace V]
private theorem sPJ {f : ℂ → V}
    (hf : Qk ℝ 1 f) (z : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (∫ θ in (-Real.pi)..Real.pi,
      (circleMap 0 1 θ)⁻¹ • bbO f (z - circleMap 0 r θ)) =
      -(1 / 2 : ℝ) • (∫ θ in (-Real.pi)..Real.pi,
        deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r) := by
  have hrad := ((kL6 hf z).comp
    ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  have hang := ((nUS hf z).comp
    ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable
      (μ := volume) (-Real.pi) Real.pi
  dsimp only [Function.comp_def, id_eq] at hrad hang
  have h1 : IntervalIntegrable (fun θ => -(1 / 2 : ℝ) •
      deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r) volume (-Real.pi) Real.pi :=
    hrad.smul _
  have h2 : IntervalIntegrable (fun θ => (1 / (2 * r) : ℝ) • I •
      deriv (fun t : ℝ => f (z - circleMap 0 r t)) θ) volume (-Real.pi) Real.pi :=
    (hang.smul I).smul _
  simp_rw [sPy (hf.differentiable (by simp)) z hr]
  rw [intervalIntegral.integral_sub h1 h2]
  simp only [intervalIntegral.integral_smul, sOw hf,
    smul_zero, sub_zero]
theorem sPH {f : ℂ → V}
    (hf : Qk ℝ 1 f) (z : ℂ) :
    dkn (bbO f) z =
      -(1 / (2 * Real.pi) : ℝ) •
        (∫ θ in (-Real.pi)..Real.pi, f (z - circleMap 0 3 θ) - f z) := by
  rw [sPD (sPI hf)]
  simp_rw [intervalIntegral.integral_smul]
  have he : (∫ r in (0 : ℝ)..3, ∫ θ in (-Real.pi)..Real.pi,
      (circleMap 0 1 θ)⁻¹ • bbO f (z - circleMap 0 r θ)) =
      ∫ r in (0 : ℝ)..3, -(1 / 2 : ℝ) •
        (∫ θ in (-Real.pi)..Real.pi,
          deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r) := by
    rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 3 by norm_num),
      intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 3 by norm_num)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    exact sPJ hf z hr.1.ne'
  rw [he, intervalIntegral.integral_smul]
  have hint : IntegrableOn
      (fun p : ℝ × ℝ => deriv (fun s : ℝ => f (z - circleMap 0 s p.2)) p.1)
      (uIoc (0 : ℝ) 3 ×ˢ uIoc (-Real.pi) Real.pi) := by
    apply ((kL6 hf z).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    exact Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun r θ : ℝ => deriv (fun s : ℝ => f (z - circleMap 0 s θ)) r) hint]
  simp_rw [sOx hf z]
  rw [smul_smul]
  congr 1
  ring
end PoincareMT.q6
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.beW
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
noncomputable def kJJ (g : RiemannianMetric n M) (x : M) :
    (Qc (𝓡 n) x →L[ℝ] ℝ) →L[ℝ] Qc (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  ∑ i, (ContinuousLinearMap.apply ℝ ℝ (b i)).smulRight (b i)
theorem kJK (g : RiemannianMetric n M) (x : M)
    (φ : Qc (𝓡 n) x →L[ℝ] ℝ) (v : Qc (𝓡 n) x) :
    g.inner x (kJJ g x φ) v = φ v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  change inner ℝ
    ((∑ i, (ContinuousLinearMap.apply ℝ ℝ (b i)).smulRight (b i)) φ) v = φ v
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, sum_inner, real_inner_smul_left]
  calc
    (∑ i, φ (b i) * inner ℝ (b i) v) =
        ∑ i, inner ℝ (b i) v * φ (b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact mul_comm _ _
    _ = φ (∑ i, inner ℝ (b i) v • b i) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = φ v := congrArg φ (b.sum_repr' v)
theorem nQ8 (g : RiemannianMetric n M) (x : M) :
    (g.inner x).IsInvertible := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := kJJ g x)
  · apply ContinuousLinearMap.ext
    intro φ
    apply ContinuousLinearMap.ext
    intro v
    exact kJK g x φ v
  · apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_right ℝ
    intro w
    exact kJK g x (g.inner x v) w
end PoincareMT.beW
end
section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem jgo (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (x : M) (v : Qc (𝓡 n) x) :
    (ac3 g c hc).cV x v = Real.sqrt c * g.cV x v := by
  unfold RiemannianMetric.cV
  rw [a0l, Real.sqrt_mul hc.le]
theorem kJL (g : RiemannianMetric n M) (x : M)
    (v : Qc (𝓡 n) x) :
    (letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ) = ENNReal.ofReal (g.cV x v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
theorem gl1 (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (γ : ℝ → M) (a b : ℝ) :
    (ac3 g c hc).pathELength γ a b =
      ENNReal.ofReal (Real.sqrt c) * g.pathELength γ a b := by
  unfold RiemannianMetric.pathELength
  simp only [pathELength_eq_lintegral_mfderiv_Icc, kJL,
    jgo, ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
theorem beT (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (x y : M) :
    (ac3 g c hc).edist x y =
      ENNReal.ofReal (Real.sqrt c) * g.edist x y := by
  have hpos : ENNReal.ofReal (Real.sqrt c) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  unfold RiemannianMetric.edist
  simp only [riemannianEDist, kJL, jgo,
    ENNReal.ofReal_mul (Real.sqrt_nonneg c),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne hpos ENNReal.ofReal_ne_top]
end PoincareMT
end
section
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT
section
variable {E : Type*} [Qe E] [Qj ℝ E]
  {H : Type*} [Qb H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [Qb M] [Qf H M]
  [RiemannianBundle (fun x : M ↦ Qc I x)]
  [Qn I 1 M]
theorem sFD (x : M)
    (hcont : Qs E (fun x : M ↦ Qc I x))
    {s : Set E}
    (hs : Convex ℝ s) (hsub : s ⊆ (extChartAt I x).target) (C : ℝ≥0)
    (hC : ∀ z ∈ s,
      letI := normedAddCommGroupTangentSpaceVectorSpace z
      letI := normedSpaceTangentSpaceVectorSpace z
      letI : SeminormedAddCommGroup
          (Qc 𝓘(ℝ, E) z →L[ℝ] Qc I ((extChartAt I x).symm z)) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      ‖mfderiv[range I] (extChartAt I x).symm z‖ₑ ≤ C)
    {a b : E} (ha : a ∈ s) (hb : b ∈ s) :
    riemannianEDist I ((extChartAt I x).symm a) ((extChartAt I x).symm b) ≤
      C * edist a b := by
  let := hcont
  let (z : E) : Qe (Qc 𝓘(ℝ, E) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : E) : Qj ℝ (Qc 𝓘(ℝ, E) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let (z : E) (y : M) : SeminormedAddCommGroup
      (Qc 𝓘(ℝ, E) z →L[ℝ] Qc I y) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  let γ := (extChartAt I x).symm ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' s := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact hs.segment_subset ha hb
  have htarget := hη.trans (preimage_mono hsub)
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have uj : riemannianEDist I ((extChartAt I x).symm a)
      ((extChartAt I x).symm b) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm x).comp η_smooth htarget
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply uj.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hderiv : mfderiv[Icc 0 1] γ t =
      (mfderiv[range I] (extChartAt I x).symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (htarget ht)
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · exact htarget.trans (preimage_mono (extChartAt_target_subset_range x))
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have bdo : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv[range I] (extChartAt I x).symm (η t)) (mfderiv[Icc 0 1] η t 1) :=
    congr($hderiv 1)
  rw [bdo]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact hC _ (hη ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_rfl
end
section
variable {M : Type u} [Qb M] [Qy M] [BorelSpace M]
  [Qf (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M]
  [T3Space M]
theorem nRd :
    IsLocallyFiniteMeasure
      (Measure.hausdorffMeasure (3 : ℝ) : Measure (Qa ℝ (Fin 3))) := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [← hdim]
  infer_instance
theorem nRe :
    0 < e9x := by
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  unfold e9x
  rw [← hdim]
  exact isOpen_ball.measure_pos _ (Metric.nonempty_ball.mpr zero_lt_one)
theorem sFE : enk < ⊤ := by
  apply ENNReal.div_lt_top
  · exact Metric.isBounded_ball.measure_lt_top.ne
  · exact nRe.ne'
theorem sFF [CompactSpace M] (g : RiemannianMetric 3 M) :
    g.cOu Set.univ < ⊤ := by
  let (z : Qa ℝ (Fin 3)) :
      Qe (Qc 𝓘(ℝ, Qa ℝ (Fin 3)) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : Qa ℝ (Fin 3)) :
      Qj ℝ (Qc 𝓘(ℝ, Qa ℝ (Fin 3)) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qs (Qa ℝ (Fin 3))
      (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let (z : Qa ℝ (Fin 3)) (y : M) :
      SeminormedAddCommGroup
        (Qc 𝓘(ℝ, Qa ℝ (Fin 3)) z →L[ℝ] Qc (𝓡 3) y) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let := nRd
  change Measure.hausdorffMeasure (3 : ℝ) (Set.univ : Set M) < ⊤
  apply isCompact_univ.measure_lt_top_of_nhdsWithin
  intro x _
  rw [nhdsWithin_univ]
  obtain ⟨C, _, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt (𝓡 3) x
  simp only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at hC
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds (I := 𝓡 3) x) hC)
  let e := extChartAt (𝓡 3) x
  have htarget : Metric.ball (e x) r ⊆ e.target := fun y hy => (hball hy).1
  have zO : LipschitzOnWith C e.symm (Metric.ball (e x) r) := by
    intro a ha b hb
    exact sFD x (hcont := inferInstance)
      (convex_ball _ _) htarget C
      (fun z hz => by
        simpa only [ModelWithCorners.range_eq_univ] using (hball hz).2.le) ha hb
  refine ⟨e.symm '' Metric.ball (e x) r, ?_, ?_⟩
  · apply mem_of_superset (inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) x)
      ((continuousAt_extChartAt (I := 𝓡 3) x).preimage_mem_nhds (ball_mem_nhds _ hr)))
    intro y hy
    exact ⟨e y, hy.2, e.left_inv hy.1⟩
  · apply (zO.hausdorffMeasure_image_le (d := 3) (by norm_num)).trans_lt
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      Metric.isBounded_ball.measure_lt_top
theorem nQ3 [CompactSpace M] (g : RiemannianMetric 3 M) :
    dj0 g Set.univ < ⊤ := by
  change (enk • g.cOu) Set.univ < ⊤
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top sFE
    (sFF g)
end
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
open Bundle
namespace PoincareMT
universe u
namespace aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def gradient (D : aO g) (f : M → ℝ) (x : M) :
    Qc (𝓡 n) x :=
  (g.inner x).inverse (mvfderiv (𝓡 n) f x)
theorem aha (D : aO g) (f : M → ℝ) (x : M)
    (v : Qc (𝓡 n) x) :
    g.inner x (D.gradient f x) v = mvfderiv (𝓡 n) f x v := by
  have hi : mvfderiv (𝓡 n) f x = g.inner x (D.gradient f x) :=
    (g.akx x).inverse_apply_eq.mp
      (rfl : (g.inner x).inverse (mvfderiv (𝓡 n) f x) = D.gradient f x)
  exact (congrArg (fun q ↦ q v) hi).symm
theorem aH7 (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    Qq (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (D.gradient f)) x := by
  apply g.fDJ
  have heq (y : M) : g.inner y (D.gradient f y) = mvfderiv (𝓡 n) f y := by
    ext v
    exact D.aha f y v
  simp_rw [heq]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  convert hf.mfderiv_const (m := ∞) (by simp) using 1
  funext y
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv,
    NormedSpace.fromTangentSpace]
  rfl
theorem bp1 (D : aO g) {f : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (D.gradient f)) :=
  fun x => D.aH7 (hf x)
theorem gmg (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (X : (y : M) → Qc (𝓡 n) y)
    {Y : (y : M) → Qc (𝓡 n) y}
    (hY : Qz (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x) :
    D.axg f X Y x =
      g.inner x (D.connection (D.gradient f) x (X x)) (Y x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq X
    ((D.aH7 hf).mdifferentiableAt (by simp)) hY
  change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (Y y)) x (X x) =
    g.inner x (D.connection (D.gradient f) x (X x)) (Y x) +
      g.inner x (D.gradient f x) (D.connection Y x (X x)) at h
  simp only [D.aha] at h
  exact sub_eq_iff_eq_add.mpr h
theorem aHf (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (u v : Qc (𝓡 n) x) :
    D.k8 f x u v = g.inner x (D.connection (D.gradient f) x u) v := by
  unfold k8
  rw [D.gmg hf _
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) (EuclideanSpace ℝ (Fin n)) v)]
  simp
theorem g6h (D : aO g)
    {f : M → ℝ} {x : M}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    D.laplacian f x = ∑ i, g.inner x
      (D.connection (D.gradient f) x (g.orthonormalBasis x i))
      (g.orthonormalBasis x i) := by
  unfold laplacian
  simp_rw [D.aHf hf]
theorem b4x (D : aO g) (f : M → ℝ)
    (x : M) (v : Qc (𝓡 n) x) :
    |mvfderiv (𝓡 n) f x v| ≤ g.cV x (D.gradient f x) * g.cV x v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← D.aha]
  exact abs_real_inner_le_norm (D.gradient f x) v
theorem cq9 (D : aO g) (f : M → ℝ) (x : M)
    {A : ℝ} (hA : 0 ≤ A) :
    g.cV x (D.gradient f x) ≤ A ↔
      ∀ v : Qc (𝓡 n) x,
        |mvfderiv (𝓡 n) f x v| ≤ A * g.cV x v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  constructor
  · intro h v
    exact (D.b4x f x v).trans
      (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))
  · intro h
    have hh := h (D.gradient f x)
    rw [← D.aha] at hh
    change |inner ℝ (D.gradient f x) (D.gradient f x)| ≤ A * ‖D.gradient f x‖ at hh
    rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
    change ‖D.gradient f x‖ ≤ A
    nlinarith [norm_nonneg (D.gradient f x)]
theorem emE (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x v =
      2 * D.k8 f x v (D.gradient f x) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := (D.aH7 hf).mdifferentiableAt (by simp)
  have h := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) v) oR oR
  change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x
    (FiberBundle.extend (Qa ℝ (Fin n)) v x) =
      g.inner x (D.connection (D.gradient f) x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)) (D.gradient f x) +
      g.inner x (D.gradient f x) (D.connection (D.gradient f) x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)) at h
  simp only [FiberBundle.extend_apply_self] at h
  rw [D.aHf hf]
  rw [g.symm x (D.gradient f x)] at h
  linarith
end aO
end PoincareMT
end
section
open scoped Manifold ContDiff BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nSv (D : aO g)
    (f : M → ℝ) (x : M) :
    D.laplacian f x ^ 2 ≤ (n : ℝ) *
      ∑ i, ∑ j, D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2 := by
  have hdim : Module.finrank ℝ (Qc (𝓡 n) x) = n := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin n)), finrank_euclideanSpace]
    simp
  have hdiag : (∑ i, D.k8 f x (g.orthonormalBasis x i)
      (g.orthonormalBasis x i) ^ 2) ≤
      ∑ i, ∑ j, D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x j) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum
      (fun j _ => sq_nonneg (D.k8 f x (g.orthonormalBasis x i)
        (g.orthonormalBasis x j))) (Finset.mem_univ i)
  calc
    D.laplacian f x ^ 2 ≤ (n : ℝ) *
        ∑ i, D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x i) ^ 2 := by
      simpa [laplacian, hdim] using (sq_sum_le_card_mul_sum_sq
        (s := Finset.univ) (f := fun i =>
          D.k8 f x (g.orthonormalBasis x i) (g.orthonormalBasis x i)))
    _ ≤ _ := mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg n)
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sHM (D : aO g)
    {F : ℝ × M → ℝ} {dF : M → ℝ} {t : ℝ}
    (hF : ∀ x, Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (hdF : ∀ x, Qu (fun s => F (s, x)) (dF x) t)
    (x : M) (v w : Qc (𝓡 n) x) :
    Qu (fun s => D.k8 (fun y => F (s, y)) x v w)
      (D.k8 dF x v w) t := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) v
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) w
  have hY := FiberBundle.contMDiffAt_extend (𝓡 n) (Qa ℝ (Fin n))
    (k := ∞) w
  have hG := Poincare.Manifold.emB (hF x) hY
  have hdG := Poincare.Manifold.c64 hG
    (fun y => Poincare.Manifold.c64 (hF y) hdF (Y y)) (X x)
  have hC := Poincare.Manifold.c64 (hF x) hdF
    (D.connection Y x (X x))
  exact hdG.sub hC
theorem jgO (D : aO g)
    {F : ℝ × M → ℝ} {dF : M → ℝ} {t : ℝ}
    (hF : ∀ x, Qq (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (hdF : ∀ x, Qu (fun s => F (s, x)) (dF x) t) (x : M) :
    Qu (fun s => D.laplacian (fun y => F (s, y)) x)
      (D.laplacian dF x) t := by
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    D.sHM hF hdF x
      (g.orthonormalBasis x i) (g.orthonormalBasis x i))
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma dMH (D : aO g) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) (a b : Qc (𝓡 n) x) :
    D.k8 f x a b = D.k8 h x a b := by
  have hi : (fun y => mvfderiv (𝓡 n) f y
      (FiberBundle.extend (Qa ℝ (Fin n)) b y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 n) h y
        (FiberBundle.extend (Qa ℝ (Fin n)) b y)) := by
    filter_upwards [heq.eventually_nhds] with y hy
    rw [Poincare.aMc hy]
  simp only [k8, axg, Poincare.aMc hi,
    Poincare.aMc heq]
lemma aUf (D : aO g) {f h : M → ℝ} {x : M}
    (heq : f =ᶠ[𝓝 x] h) : D.laplacian f x = D.laplacian h x := by
  unfold laplacian
  exact Finset.sum_congr rfl fun _ _ => D.dMH heq _ _
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
omit [Qn (𝓡 n) ∞ M] in
lemma bsq (c : ℝ) (f : M → ℝ) (x : M)
    (v : Qc (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => c * f y) x v = c * mvfderiv (𝓡 n) f x v := by
  by_cases hf : Qz (𝓡 n) 𝓘(ℝ, ℝ) f x
  · rw [mvfderiv_fun_mul mdifferentiableAt_const hf]
    simp [mvfderiv]
  · by_cases hc : c = 0
    · subst c
      have he : (fun y => (0 : ℝ) * f y) = fun _ => (0 : ℝ) := funext fun _ => zero_mul _
      rw [he]
      simp [mvfderiv]
    · have hcf : ¬ Qz (𝓡 n) 𝓘(ℝ, ℝ) (fun y => c * f y) x := by
        intro h
        apply hf
        have h' : Qz (𝓡 n) 𝓘(ℝ, ℝ) (fun y => c⁻¹ * (c * f y)) x :=
          mdifferentiableAt_const.mul h
        simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h'
      simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
        mfderiv_zero_of_not_mdifferentiableAt hcf]
lemma aO.ceg {g : RiemannianMetric n M}
    (D : aO g) (c : ℝ) (f : M → ℝ) (x : M)
    (u v : Qc (𝓡 n) x) :
    D.k8 (fun y => c * f y) x u v = c * D.k8 f x u v := by
  simp only [aO.k8, aO.axg, bsq]
  ring
lemma aO.beZ {g : RiemannianMetric n M}
    (D : aO g) (c : ℝ) (f : M → ℝ) (x : M) :
    D.laplacian (fun y => c * f y) x = c * D.laplacian f x := by
  simp only [aO.laplacian, D.ceg, Finset.mul_sum]
end PoincareMT
end
section
open scoped BigOperators
namespace PoincareMT
variable {ι E : Type*} [Fintype ι] [Jh ι]
  [AddCommGroup E] [Module ℝ E]
lemma tzT
    (A : MultilinearMap ℝ (fun _ : ι => E) ℝ)
    (v B C D E' : ι → E) :
    (∑ i, ∑ j, A (Function.update (Function.update v i (B i)) j
      (if j = i then D i else C j))) -
      ∑ i, ∑ j, A (Function.update (Function.update v i (C i)) j
        (if j = i then E' i else B j)) =
      ∑ i, A (Function.update v i (D i - E' i)) := by
  classical
  let f : ι → ι → ℝ := fun i j ↦
    A (Function.update (Function.update v i (B i)) j (C j))
  let g : ι → ι → ℝ := fun i j ↦
    A (Function.update (Function.update v i (C i)) j (B j))
  have jov (i : ι) :
      A (Function.update (Function.update v i (B i)) i (D i)) =
        A (Function.update v i (D i)) := by
    simp
  have tzU (i : ι) :
      A (Function.update (Function.update v i (C i)) i (E' i)) =
        A (Function.update v i (E' i)) := by
    simp
  have hoff (i j : ι) (hij : i ≠ j) : g i j = f j i := by
    dsimp [f, g]
    rw [Function.update_comm hij]
  have tzV :
      (∑ i, ∑ j, if j = i then 0 else f i j) =
        ∑ i, ∑ j, if j = i then 0 else g i j := by
    calc
      (∑ i, ∑ j, if j = i then 0 else f i j) =
          ∑ i, ∑ j, if i = j then 0 else f i j := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            by_cases h : j = i
            · simp [h]
            · have h' : i ≠ j := Ne.symm h
              simp [h, h']
      _ = ∑ j, ∑ i, if i = j then 0 else f i j := by
            rw [Finset.sum_comm]
      _ = ∑ j, ∑ i, if i = j then 0 else g j i := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : i = j
            · simp [h]
            · have h' : j ≠ i := Ne.symm h
              simp only [h, ↓reduceIte]
              exact (hoff j i h').symm
      _ = ∑ i, ∑ j, if j = i then 0 else g i j := by
            simpa only [eq_comm] using
              (Finset.sum_comm (s := (Finset.univ : Finset ι))
                (t := (Finset.univ : Finset ι))
                (f := fun j i ↦ if i = j then 0 else g j i))
  have tzW :
      (∑ i, (A (Function.update v i (D i)) -
        A (Function.update v i (E' i)))) =
        ∑ i, A (Function.update v i (D i - E' i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [A.map_update_sub]
  have tzX (i : ι) :
      (∑ j, A (Function.update (Function.update v i (B i)) j
        (if j = i then D i else C j))) =
        A (Function.update v i (D i)) + ∑ j, if j = i then 0 else f i j := by
    calc
      _ = ∑ j, ((if j = i then A (Function.update v i (D i)) else 0) +
          (if j = i then 0 else f i j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases h : j = i
            · simp [h, jov]
            · simp [h, f]
      _ = (∑ j, if j = i then A (Function.update v i (D i)) else 0) +
          ∑ j, if j = i then 0 else f i j := by rw [Finset.sum_add_distrib]
      _ = _ := by simp
  have tzY (i : ι) :
      (∑ j, A (Function.update (Function.update v i (C i)) j
        (if j = i then E' i else B j))) =
        A (Function.update v i (E' i)) + ∑ j, if j = i then 0 else g i j := by
    calc
      _ = ∑ j, ((if j = i then A (Function.update v i (E' i)) else 0) +
          (if j = i then 0 else g i j)) := by
            apply Finset.sum_congr rfl
            intro j hj
            by_cases h : j = i
            · simp [h, tzU]
            · simp [h, g]
      _ = (∑ j, if j = i then A (Function.update v i (E' i)) else 0) +
          ∑ j, if j = i then 0 else g i j := by rw [Finset.sum_add_distrib]
      _ = _ := by simp
  simp_rw [tzX, tzY]
  calc
    _ = (∑ i, A (Function.update v i (D i)) -
          ∑ i, A (Function.update v i (E' i))) +
        ((∑ i, ∑ j, if j = i then 0 else f i j) -
          ∑ i, ∑ j, if j = i then 0 else g i j) := by
      simp only [Finset.sum_add_distrib]
      ring
    _ = ∑ i, A (Function.update v i (D i)) -
          ∑ i, A (Function.update v i (E' i)) := by
      rw [tzV]
      ring
    _ = _ := by rw [← Finset.sum_sub_distrib, tzW]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma n15 (D : aO g) {k : ℕ}
    (T : r6 n M k) (σ : Equiv.Perm (Fin k))
    (hT : ∀ x v, T x (v ∘ σ) = T x v)
    (x : M) (u : Qc (𝓡 n) x) (v : Fin k → Qc (𝓡 n) x) :
    D.j7 T x (Fin.cons u (v ∘ σ)) =
      D.j7 T x (Fin.cons u v) := by
  simp only [j7, Fin.cons_succ, Fin.cons_zero,
    Function.comp_apply]
  have hvalue : (fun y ↦ T y (fun i ↦
      FiberBundle.extend (Qa ℝ (Fin n)) (v (σ i)) y)) =
      (fun y ↦ T y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) := by
    funext y
    exact hT y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)
  rw [hvalue]
  congr 1
  calc
    _ = ∑ i, T x (Function.update v (σ i)
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n))
          (v (σ i))) x u)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hu (a : Qc (𝓡 n) x) :
          Function.update (fun j ↦ v (σ j)) i a = Function.update v (σ i) a ∘ σ := by
        funext j
        simp only [Function.comp_apply, Function.update_apply, σ.injective.eq_iff]
      have hp := hT x (Function.update v (σ i)
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (v (σ i))) x u))
      rw [hu]
      exact hp
    _ = _ := Equiv.sum_comp σ (fun i ↦ T x (Function.update v i
      (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) (v i)) x u)))
lemma tzC (D : aO g)
    (T : r6 n M 3)
    (hT : ∀ x a b c, T x ![a, b, c] = T x ![a, c, b])
    (x : M) (u v w z : Qc (𝓡 n) x) :
    D.j7 T x ![u, v, w, z] =
      D.j7 T x ![u, v, z, w] := by
  have hperm (y : M) (a : Fin 3 → Qc (𝓡 n) y) :
      T y (a ∘ Equiv.swap 1 2) = T y a := by
    have h₁ : a ∘ Equiv.swap 1 2 = ![a 0, a 2, a 1] := by
      ext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    have h₂ : a = ![a 0, a 1, a 2] := by
      ext i
      fin_cases i <;> rfl
    rw [h₁, hT, ← h₂]
  have htail : ![v, z, w] ∘ Equiv.swap (1 : Fin 3) 2 = ![v, w, z] := by
    ext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have aWX : Fin.cons u (![v, z, w] ∘ Equiv.swap 1 2) = ![u, v, w, z] := by
    rw [htail, Matrix.Fin.cons_vecCons]
  simpa only [aWX, Matrix.Fin.cons_vecCons] using
    D.n15 T (Equiv.swap 1 2) hperm x u ![v, z, w]
end PoincareMT.aO
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I K : mO}
structure bwn (F : ald n X time I)
    (D : ayA K) where
  adn : K.domain ⊆ I.domain
  curve : D.Point → F.Point
  smooth : Qm (𝓡∂ 1) (gI n) ∞ curve
  asE : ∀ t, F.rW (curve t) = t.val
  a5B : ∀ t,
    mfderiv (𝓡∂ 1) (gI n) curve t (D.apD t) =
      F.ajt (curve t)
structure a7V (F : ald n X time I)
    (D : ayA K) (C : Type v) [Qb C] where
  adn : K.domain ⊆ I.domain
  tol9 : D.Point × C → F.Point
  embedding : Topology.IsEmbedding tol9
  asE : ∀ p, F.rW (tol9 p) = p.1.val
  bAu : ∀ x, Qm (𝓡∂ 1) (gI n) ∞
    (fun t : D.Point ↦ tol9 (t, x))
  bqJ : ∀ t x,
    mfderiv (𝓡∂ 1) (gI n) (fun s : D.Point ↦ tol9 (s, x)) t
      (D.apD t) = F.ajt (tol9 (t, x))
structure auf (F : ald n X time I)
    (D : ayA K) (C : Type v) [Qb C]
    [Qf (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    extends a7V F D C where
  smooth : Qm (gI n) (gI n) ∞ tol9
  b09 : ∀ p,
    Function.Injective (mfderiv (gI n) (gI n) tol9 p)
def a7V.cvJ
    {F : ald n X time I} {D : ayA K}
    {C : Type v} [Qb C] (e : a7V F D C)
    (t : D.Point) (source : C → F.Point) : Prop :=
  ∀ x, e.tol9 (t, x) = source x
structure aPa {F : ald n X time I}
    {D : ayA K} {C : Type v} [Qb C]
    [Qf (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (e : auf F D C) where
  metric : ℝ → RiemannianMetric n C
  smooth : RiemannianMetric.ahF metric K.domain
  abS : ∀ t : D.Point, ∀ x : C,
    Qc (𝓡 n) x ≃L[ℝ] F.Horizontal (e.tol9 (t, x))
  abS_eq : ∀ t x v, (abS t x v).val =
    mfderiv (𝓡 n) (gI n) (fun y : C ↦ e.tol9 (t, y)) x v
  ahN : ∀ t : D.Point, ∀ x v w, (metric t.val).inner x v w =
    F.q8.inner (e.tol9 (t, x))
      (abS t x v) (abS t x w)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qb X] {time : X → ℝ}
  {I : mO}
abbrev as6 (F : ald n X time I) :=
  (p : F.Point) → F.Horizontal p
def a84 (F : ald n X time I)
    (V : as6 F) (p : F.Point) : Qc (gI n) p :=
  (V p).val
def aBV (F : ald n X time I)
    (V : as6 F) (U : Set F.Point) : Prop :=
  Qg (gI n)
    ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
    (fun p : F.Point ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
      (E := F.Horizontal) p (V p)) U
abbrev iGs (F : ald n X time I)
    (k : ℕ) :=
  (p : F.Point) → (Fin k → F.Horizontal p) → ℝ
def cC5 (F : ald n X time I)
    {k : ℕ} (T : iGs F k) : Prop :=
  (∀ p : F.Point, ∃ A : MultilinearMap ℝ (fun _ : Fin k ↦ F.Horizontal p) ℝ,
    ∀ v, T p v = A v) ∧
  ∀ U : Set F.Point, IsOpen U →
    ∀ V : Fin k → as6 F,
      (∀ i, aBV F (V i) U) →
      Qg (gI n) 𝓘(ℝ) ∞ (fun p ↦ T p (fun i ↦ V i p)) U
noncomputable def bqL (F : ald n X time I)
    (V : as6 F) (p : F.Point) : F.Horizontal p :=
  F.aou p
    (VectorField.mlieBracket (gI n)
      (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
      (a84 F V) p)
noncomputable def b6g
    (F : ald n X time I)
    (U V : as6 F) (p : F.Point) : ℝ :=
  mvfderiv (gI n)
      (fun q : F.Point ↦ F.q8.inner q (U q) (V q)) p (F.ajt p) -
    F.q8.inner p (bqL F U p) (V p) -
    F.q8.inner p (U p) (bqL F V p)
noncomputable def byf
    (F : ald n X time I)
    (p : F.Point) (u v : F.Horizontal p) : ℝ :=
  let U : as6 F := FiberBundle.extend (Qa ℝ (Fin n)) u
  let V : as6 F := FiberBundle.extend (Qa ℝ (Fin n)) v
  b6g F U V p
structure arj (F : ald n X time I)
    (S : ∀ t : ℝ, aFQ F t) where
  at1 : ∀ t : ℝ, aO (S t).abN
variable {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
def aOx (S : ∀ t : ℝ, aFQ F t) (p : F.Point) :
    (S (F.rW p)).Point :=
  ⟨p, rfl⟩
noncomputable def bqK
    (S : ∀ t : ℝ, aFQ F t) (t : ℝ) (V : as6 F) :
    (x : (S t).Point) → Qc (𝓡 n) x :=
  fun x ↦ ((S t).aoE x).symm (V x.val)
noncomputable def byg (D : arj F S)
    (p : F.Point) (u v w z : F.Horizontal p) : ℝ :=
  let t := F.rW p
  let x : (S t).Point := aOx S p
  let j := (S t).aoE x
  (D.at1 t).jW x (j.symm u) (j.symm v) (j.symm w) (j.symm z)
noncomputable def arB (D : arj F S)
    (p : F.Point) (u v : F.Horizontal p) : ℝ :=
  let t := F.rW p
  let x : (S t).Point := aOx S p
  let j := (S t).aoE x
  (D.at1 t).e4 x (j.symm u) (j.symm v)
noncomputable def afA (D : arj F S)
    (p : F.Point) : ℝ :=
  (D.at1 (F.rW p)).aF (aOx S p)
noncomputable def bfH (D : arj F S)
    (p : F.Point) : ℝ :=
  (D.at1 (F.rW p)).iQ (aOx S p)
noncomputable def cKL (D : arj F S)
    (p : F.Point) : ℝ :=
  bfH D p ^ 2
def a0G (D : arj F S) : Prop :=
  ∀ p : F.Point, ∀ u v : F.Horizontal p,
    byf F p u v = -2 * arB D p u v
noncomputable def aUw (D : arj F S)
    (V : as6 F) (p : F.Point) : F.Horizontal p →L[ℝ] F.Horizontal p :=
  let t := F.rW p
  let x : (S t).Point := aOx S p
  let j := (S t).aoE x
  j.toContinuousLinearMap.comp
    (((D.at1 t).connection (bqK S t V) x).comp
      j.symm.toContinuousLinearMap)
noncomputable def aYW (D : arj F S)
    (V : as6 F) (p : F.Point) :
    Qc (gI n) p →L[ℝ] F.Horizontal p :=
  (aUw D V p).comp (F.aou p) +
    (show TangentSpace (gI n) p →L[ℝ] ℝ from
      mfderiv (gI n) 𝓘(ℝ) F.rW p).smulRight
        (bqL F V p)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem gNg (I J : mO)
    (h : I.domain ⊆ J.domain) :
    Qm (𝓡∂ 1) (𝓡∂ 1) ∞
      (aGP (apO I) (apO J) h) := by
  let := aAo I
  let := aAo J
  let f := aGP (apO I) (apO J) h
  intro t
  let D := deQ J (f t)
  let : Fact (D.left < D.right) := ⟨D.lt⟩
  let S : Set (apO I).Point := {s | s.val ∈ D.window}
  have hS : S ∈ 𝓝 t :=
    (D.gNi.preimage continuous_subtype_val).mem_nhds (gNj J (f t))
  have r8 : Qg (𝓡∂ 1) (𝓡∂ 1) ∞ (D.toSegment ∘ f) S := by
    apply contMDiffOn_projIcc.comp (apO I).aBh.contMDiffOn
    intro s hs
    exact D.bwm ⟨hs, h s.property⟩
  apply contMDiffAt_iff_target.mpr
  refine ⟨?_, ?_⟩
  · change ContinuousAt (fun s : I.domain ↦ (⟨s.val, h s.property⟩ : J.domain)) t
    fun_prop
  change Qq (𝓡∂ 1) 𝓘(ℝ, Qa ℝ (Fin 1)) ∞
    (extChartAt (𝓡∂ 1) (D.toSegment (f t)) ∘ (D.toSegment ∘ f)) t
  exact (contMDiffAt_extChartAt (I := 𝓡∂ 1) (x := D.toSegment (f t))).comp t
    (r8.contMDiffAt hS)
theorem qld (I J : mO)
    (h : I.domain ⊆ J.domain) (t : (apO I).Point) :
    mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (aGP (apO I) (apO J) h) t
      ((apO I).apD t) =
      (apO J).apD
        (aGP (apO I) (apO J) h t) := by
  let := aAo I
  let := aAo J
  let f := aGP (apO I) (apO J) h
  apply ((apO J).aWs (f t)).injective
  have hchain := mfderiv_comp_apply t
    (((apO J).aBh (f t)).mdifferentiableAt (by simp))
    ((gNg I J h t).mdifferentiableAt (by simp))
    ((apO I).apD t)
  have hnorm : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val ∘ f) t
      ((apO I).apD t) = (1 : ℝ) :=
    ((apO I).aWs t).apply_symm_apply 1
  have a3U := ((apO J).aWs (f t)).apply_symm_apply (1 : ℝ)
  exact hchain.symm.trans (hnorm.trans a3U.symm)
noncomputable def dV5 : a83 where
  interval := apO
  aBh := gNg
  jZe := qld
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
noncomputable def bTp (g : ℝ → RiemannianMetric n M) (p : M)
    (q : ℝ × Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  let c := chartAt (Qa ℝ (Fin n)) p
  let B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
    (g q.1).inner (c.symm q.2)
  let D : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) c.symm q.2
  B.bilinearComp D D
theorem jFE (g : ℝ → RiemannianMetric n M) (p : M)
    (t : ℝ) (x v w : Qa ℝ (Fin n)) :
    bTp g p (t, x) v w = bTp g p (t, x) w v :=
  (g t).symm _ _ _
theorem p1N (g : ℝ → RiemannianMetric n M) (p : M)
    (t : ℝ) (x : Qa ℝ (Fin n)) (hx : x ∈ byu p)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < bTp g p (t, x) v v := by
  apply (g t).pos
  exact fun h ↦ hv ((zqJ p x hx).injective (h.trans (map_zero _).symm))
theorem dCs (g : ℝ → RiemannianMetric n M) (J : Set ℝ)
    (hg : RiemannianMetric.ahF g J) (p : M) :
    Qp ℝ ∞ (bTp g p)
      (J ×ˢ (byu (n := n) p : Set (Qa ℝ (Fin n)))) := by
  let c := chartAt (Qa ℝ (Fin n)) p
  let S := J ×ˢ c.target
  have hc : Qg (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : ℝ × Qa ℝ (Fin n) ↦ c.symm q.2) S :=
    contMDiffOn_chart_symm.comp contMDiffOn_snd (fun _ hx ↦ hx.2)
  have d7 := hg.comp (contMDiffOn_fst.prodMk hc) (fun _ hx ↦ ⟨hx.1, mem_univ _⟩)
  have bvj (v : Qa ℝ (Fin n)) :=
    (zqK p v).comp
      (contMDiffOn_snd (I := 𝓘(ℝ)) (J := 𝓡 n) (s := S)) (fun _ hx ↦ hx.2)
  have H : Qg (𝓘(ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞
      (bTp g p) S := by
    apply qlw
    intro v
    apply qlw
    intro w q hq
    have h := ContMDiffWithinAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
      (b := fun q : ℝ × Qa ℝ (Fin n) ↦ c.symm q.2)
      (ψ := fun q ↦ (g q.1).inner (c.symm q.2))
      (d7 q hq) (bvj v q hq) (bvj w q hq)
    convert! (contMDiffWithinAt_totalSpace.mp h).2 using 1
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact H
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
theorem f2u (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    (fun p : S.Point ↦ (show Submodule ℝ (ahC n) from
      bUp (n := n) S.rW p)) =
    (fun p : S.Point ↦ (show Submodule ℝ (ahC n) from
      bUp (n := n)
        (fun q : S.Point ↦ afw Q a (S.rW q)) p)) := by
  funext p
  exact (zsX S Q hQ a p).symm
noncomputable def qmB (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    cUi n S.Point
      (fun p ↦ bUp (n := n)
        (fun q : S.Point ↦ afw Q a (S.rW q)) p) :=
  (gNq S).transport (f2u S Q hQ a)
theorem qmC
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (Z : Qc (gI n) p) :
    ((qmB S Q hQ a).projection p Z).val =
      (S.aou p Z).val :=
  cUi.zs4 (gNq S)
    (f2u S Q hQ a) p Z
noncomputable def aLp (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    ald n X (fun p ↦ afw Q a (time p))
      (alD Q hQ a I) := by
  let : Qf (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n))) X :=
    S.chartedSpace
  let : Qn (gI n) ∞ X := S.isManifold
  let B := qmB S Q hQ a
  letI := B.topology
  letI := B.fiberBundle
  letI := B.vectorBundle
  letI := B.mol
  let g := ado B.metric Q hQ
  refine {
    chartedSpace := S.chartedSpace
    isManifold := S.isManifold
    t2Space := S.t2Space
    t3Space := S.t3Space
    abd := S.abd
    bdJ := zsW S Q a
    ct9 := zsY S Q hQ a
    aBy := zsZ S Q hQ a
    ajt := fun p ↦ (1 / Q : ℝ) • S.ajt p
    b1a := zs0 S Q
    ajt_normalized := zs3 S Q hQ a
    gNb := B.topology
    gNc := B.fiberBundle
    gNd := B.vectorBundle
    gNe := B.mol
    dR9 := B.aBh
    aou := B.projection
    cRj := ?_
    bIL := B.qmD
    eON := ?_
    b5W := B.a12
    metric := g }
  · intro p Z
    exact (qmC S Q hQ a p Z).trans
      (qmA S Q hQ a p Z).symm
  · intro p Z
    have hp := (qmC S Q hQ a p Z).trans
      (qmA S Q hQ a p Z).symm
    exact (sub_eq_iff_eq_add').1 hp.symm
theorem zsM (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) (p : S.Point) :
    (show ahC n from (aLp S Q hQ a).ajt p) =
      (1 / Q : ℝ) • S.ajt p := rfl
noncomputable def aB1
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) : S.Horizontal p ≃L[ℝ] (aLp S Q hQ a).Horizontal p :=
  cUi.fiberEquiv (f2u S Q hQ a) p
theorem ijz
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (v : S.Horizontal p) :
    (show ahC n from (aB1 S Q hQ a p v).val) =
      v.val := rfl
theorem jGi
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Qm ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) S.Horizontal ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := (aLp S Q hQ a).Horizontal) v.proj
          (aB1 S Q hQ a v.proj v.2)) :=
  cUi.zs5 (gNq S)
    (f2u S Q hQ a)
theorem qmt
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Qm ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n))
          (aLp S Q hQ a).Horizontal ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := S.Horizontal) v.proj
          ((aB1 S Q hQ a v.proj).symm v.2)) :=
  cUi.zs6 (gNq S)
    (f2u S Q hQ a)
theorem fQD
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (Z : Qc (gI n) p) :
    (aLp S Q hQ a).aou p Z =
      aB1 S Q hQ a p (S.aou p Z) :=
  cUi.qmE (gNq S)
    (f2u S Q hQ a) p Z
theorem dCC
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (v w : S.Horizontal p) :
    (aLp S Q hQ a).q8.inner p
      (aB1 S Q hQ a p v)
      (aB1 S Q hQ a p w) =
        Q * S.q8.inner p v w :=
  congrArg (Q * ·) (cUi.zs7 (gNq S)
    (f2u S Q hQ a) p v w)
noncomputable def gAx
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    Qo (gI n) (gI n)
      S.Point (aLp S Q hQ a).Point ∞ :=
  Diffeomorph.refl (gI n) S.Point ∞
theorem lw8
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) : gAx S Q hQ a p = p := rfl
theorem ijA
    (S : ald n X time I) (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (p : S.Point) (Z : Qc (gI n) p) :
    (show ahC n from
      mfderiv (gI n) (gI n)
        (gAx S Q hQ a) p Z) = Z := by
  change mfderiv (gI n) (gI n) (@id S.Point) p Z = Z
  rw [mfderiv_id]
  rfl
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qb X]
  {time : X → ℝ} {I : mO}
structure bQs (F : ald n X time I) (U : Set F.Point) where
  chartedSpace : Qf (Qa ℝ (Fin n)) U
  isManifold : Qn (𝓡 n) ∞ U
  t3Space : T3Space U
  abd : SecondCountableTopology U
  measurableSpace : Qy U
  borelSpace : BorelSpace U
  aBh : Qm (𝓡 n) (gI n) ∞ (Subtype.val : U → F.Point)
  flD : Topology.IsEmbedding (Subtype.val : U → F.Point)
  fNn : ∀ x : U,
    Function.Injective (mfderiv (𝓡 n) (gI n) (Subtype.val : U → F.Point) x)
  aoE : ∀ x : U, Qc (𝓡 n) x ≃L[ℝ] F.Horizontal x.val
  dQ2 : ∀ x v, (aoE x v).val =
    mfderiv (𝓡 n) (gI n) (Subtype.val : U → F.Point) x v
  metric : RiemannianMetric n U
  ahN : ∀ x v w, metric.inner x v w =
    F.q8.inner x.val (aoE x v) (aoE x w)
namespace bQs
variable {F : ald n X time I} {U V : Set F.Point}
abbrev Point (_D : bQs F U) := U
instance (D : bQs F U) : Qf (Qa ℝ (Fin n)) D.Point :=
  D.chartedSpace
instance (D : bQs F U) : Qn (𝓡 n) ∞ D.Point := D.isManifold
instance (D : bQs F U) : T3Space D.Point := D.t3Space
instance (D : bQs F U) : SecondCountableTopology D.Point := D.abd
instance (D : bQs F U) : Qy D.Point := D.measurableSpace
instance (D : bQs F U) : BorelSpace D.Point := D.borelSpace
noncomputable abbrev abN (D : bQs F U) : RiemannianMetric n D.Point :=
  D.metric
noncomputable def transport (D : bQs F U) (h : U = V) : bQs F V := h ▸ D
noncomputable def identification (D : bQs F U) (h : U = V) :
    Qo (𝓡 n) (𝓡 n) D.Point (D.transport h).Point ∞ := by
  subst V
  exact Diffeomorph.refl (𝓡 n) D.Point ∞
theorem qmw (D : bQs F U) (h : U = V) (x : D.Point) :
    (D.identification h x).val = x.val := by
  subst V
  rfl
theorem zsO (D : bQs F U) (h : U = V)
    (x : D.Point) (v : Qc (𝓡 n) x) :
    (show ahC n from
      ((D.transport h).aoE (D.identification h x)
        (mfderiv (𝓡 n) (𝓡 n) (D.identification h) x v)).val) =
      (D.aoE x v).val := by
  subst V
  change (D.aoE x (mfderiv (𝓡 n) (𝓡 n) (@id D.Point) x v)).val = _
  rw [mfderiv_id]
  rfl
theorem zsP (D : bQs F U) (h : U = V)
    (x : D.Point) (v w : Qc (𝓡 n) x) :
    (D.transport h).abN.inner (D.identification h x)
      (mfderiv (𝓡 n) (𝓡 n) (D.identification h) x v)
      (mfderiv (𝓡 n) (𝓡 n) (D.identification h) x w) =
        D.abN.inner x v w := by
  subst V
  change D.abN.inner x
    (mfderiv (𝓡 n) (𝓡 n) (@id D.Point) x v)
    (mfderiv (𝓡 n) (𝓡 n) (@id D.Point) x w) = _
  rw [mfderiv_id]
  rfl
noncomputable def toaXs {t : ℝ}
    (D : bQs F {p | F.rW p = t}) : aFQ F t where
  chartedSpace := D.chartedSpace
  isManifold := D.isManifold
  t3Space := D.t3Space
  abd := D.abd
  measurableSpace := D.measurableSpace
  borelSpace := D.borelSpace
  aBh := D.aBh
  flD := D.flD
  fNn := D.fNn
  aoE := D.aoE
  dQ2 := D.dQ2
  metric := D.metric
  ahN := D.ahN
end bQs
variable {F : ald n X time I}
noncomputable def eX2 (S : ∀ t, aFQ F t)
    {t t' : ℝ} (h : t = t') : Qo (𝓡 n) (𝓡 n) (S t).Point (S t').Point ∞ := by
  subst t'
  exact Diffeomorph.refl (𝓡 n) (S t).Point ∞
theorem zsQ (S : ∀ t, aFQ F t)
    {t t' : ℝ} (h : t = t') (x : (S t).Point) :
    (eX2 S h x).val = x.val := by
  subst t'
  rfl
theorem zsR (S : ∀ t, aFQ F t)
    {t t' : ℝ} (h : t = t') (x : (S t).Point) (v : Qc (𝓡 n) x) :
    (show ahC n from
      ((S t').aoE (eX2 S h x)
        (mfderiv (𝓡 n) (𝓡 n) (eX2 S h) x v)).val) =
      ((S t).aoE x v).val := by
  subst t'
  change ((S t).aoE x (mfderiv (𝓡 n) (𝓡 n) (@id (S t).Point) x v)).val = _
  rw [mfderiv_id]
  rfl
theorem zsS (S : ∀ t, aFQ F t)
    {t t' : ℝ} (h : t = t') (x : (S t).Point) (v w : Qc (𝓡 n) x) :
    (S t').abN.inner (eX2 S h x)
      (mfderiv (𝓡 n) (𝓡 n) (eX2 S h) x v)
      (mfderiv (𝓡 n) (𝓡 n) (eX2 S h) x w) =
        (S t).abN.inner x v w := by
  subst t'
  change (S t).abN.inner x
    (mfderiv (𝓡 n) (𝓡 n) (@id (S t).Point) x v)
    (mfderiv (𝓡 n) (𝓡 n) (@id (S t).Point) x w) = _
  rw [mfderiv_id]
  rfl
end PoincareMT.aNR
end
section
open scoped Topology
universe u
namespace PoincareMT.aNR
theorem j4U (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (K L : mO) :
    IsOpen {s : (alD Q hQ a K).domain |
        s.val ∈ (alD Q hQ a L).domain} ↔
      IsOpen {t : K.domain | t.val ∈ L.domain} := by
  rw [← (dns Q hQ a K).isOpen_preimage]
  change IsOpen {t : K.domain |
    afw Q a t.val ∈ (alD Q hQ a L).domain} ↔ _
  simp only [cmD]
theorem j4V (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (K : mO) (B : Type u) (J : B → mO) :
    (∀ s : (alD Q hQ a K).domain,
      ∃ b : B, s.val ∈ (alD Q hQ a (J b)).domain) ↔
      ∀ t : K.domain, ∃ b : B, t.val ∈ (J b).domain := by
  constructor
  · intro h t
    obtain ⟨b, hb⟩ := h (dns Q hQ a K t)
    exact ⟨b, (cmD Q hQ a (J b) t.val).1 hb⟩
  · intro h s
    obtain ⟨b, hb⟩ := h ((dns Q hQ a K).symm s)
    exact ⟨b, (a4i Q hQ a (J b) s.val).2 hb⟩
theorem moi (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (K : mO) (b c : ℝ) :
    (alD Q hQ a K).domain =
        Set.Icc (afw Q a b) (afw Q a c) ↔
      K.domain = Set.Icc b c := by
  change (bLZ Q hQ a) '' K.domain =
    Set.Icc ((bLZ Q hQ a) b) ((bLZ Q hQ a) c) ↔ _
  rw [← (bLZ Q hQ a).image_Icc b c]
  exact (Set.image_injective.mpr (bLZ Q hQ a).injective).eq_iff
theorem moj (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (K : mO) (t r : ℝ) :
    (alD Q hQ a K).domain =
        Set.Ioc (afw Q a t - (Real.sqrt Q * r) ^ 2) (afw Q a t) ↔
      K.domain = Set.Ioc (t - r ^ 2) t := by
  have hleft : afw Q a (t - r ^ 2) =
      afw Q a t - (Real.sqrt Q * r) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
    simp only [afw]
    ring
  rw [← hleft]
  change (bLZ Q hQ a) '' K.domain =
    Set.Ioc ((bLZ Q hQ a) (t - r ^ 2))
      ((bLZ Q hQ a) t) ↔ _
  rw [← (bLZ Q hQ a).image_Ioc (t - r ^ 2) t]
  exact (Set.image_injective.mpr (bLZ Q hQ a).injective).eq_iff
end PoincareMT.aNR
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adGY
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y] [PathConnectedSpace Y]
    {C : Set X} [_root_.Topology.CWComplex C]
    (eAO : ∀ y : Y, Subsingleton (HomotopyGroup.Pi 1 Y y))
    (efp : ∀ y : Y, Subsingleton (HomotopyGroup.Pi 2 Y y))
    (f : C(C, Y)) (y0 : Y)
    (arf : ∀ j : cell C 0, Path (f (⟨map 0 j 0,
      (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
        (closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩))⟩)) y0) :
    ∃ H : C(unitInterval × ↥(skeletonLT C 3), Y),
      (∀ x, H (0, x) = f ⟨x.val, (skeletonLT C 3).subset_complex x.property⟩) ∧
      (∀ x, H (1, x) = y0) ∧
      (∀ (t : unitInterval) (j : cell C 0), H (t, ⟨map 0 j 0,
        skeletonLT_mono (by norm_num)
          (closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩)⟩) = arf j t) := by
  classical
  let f2 : C(↥(skeletonLT C ((2 : Nat) : ℕ∞)), Y) :=
    f.comp ⟨fun x => ⟨x.val, (skeletonLT C 3).subset_complex
      (skeletonLT_mono (by norm_num) x.property)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let path (j : cell C 0) := arf j
  let G0 (j : cell C 0) : C(closedBall (0 : Fin 0 → ℝ) 1, C(unitInterval, Y)) :=
    ContinuousMap.const _ (path j).toContinuousMap
  let cxm : C(↥(skeletonLT C 0), C(unitInterval, Y)) :=
    ContinuousMap.const _ (Path.refl y0).toContinuousMap
  have hG0 : ∀ (j : cell C 0) (z : sphere (0 : Fin 0 → ℝ) 1),
      G0 j ⟨z.val, sphere_subset_closedBall z.property⟩ = cxm ⟨map 0 j z,
        cellFrontier_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩⟩ := by
    intro j z
    have hs : sphere (0 : Fin 0 → ℝ) 1 = ∅ := sphere_eq_empty_of_subsingleton one_ne_zero
    rw [hs] at z
    exact z.property.elim
  obtain ⟨K1, afEJ, adGZ⟩ := i8v C (∅ : Set X) 0 cxm G0 hG0
  have mMQ : ((0 : ℕ∞) + 1) = ((1 : Nat) : ℕ∞) := by norm_num
  let e01 : ↥(skeletonLT C ((0 : ℕ∞) + 1)) ≃ₜ ↥(skeletonLT C ((1 : Nat) : ℕ∞)) :=
    Homeomorph.setCongr (by rw [mMQ])
  let K1' : C(↥(skeletonLT C ((1 : Nat) : ℕ∞)), C(unitInterval, Y)) :=
    K1.comp ⟨e01.symm, e01.symm.continuous⟩
  let H1 : C(unitInterval × ↥(skeletonLT C ((1 : Nat) : ℕ∞)), Y) := by
    exact K1'.uncurry.comp
        (Homeomorph.prodComm unitInterval
          ↥(skeletonLT C ((1 : Nat) : ℕ∞)) : C(_, _))
  have adG0 (j : cell C 0) (z : closedBall (0 : Fin 0 → ℝ) 1) :
      K1' ⟨map 0 j z,
        (by
          apply skeletonLT_mono (show ((0 : ℕ∞) + 1) ≤ ((1 : Nat) : ℕ∞) by norm_num)
          exact closedCell_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩)⟩ = G0 j z := by
    dsimp only [K1', ContinuousMap.comp_apply]
    exact (congrArg K1 (Subtype.ext rfl)).trans (adGZ j z)
  have nwt (t : unitInterval) (x : ↥(skeletonLT C ((1 : Nat) : ℕ∞)))
      (j : cell C 0) (z : closedBall (0 : Fin 0 → ℝ) 1)
      (hzx : map 0 j z = x.val) : H1 (t, x) = (G0 j z) t := by
    have hx' : x = ⟨map 0 j z,
        (by
          apply skeletonLT_mono (show ((0 : ℕ∞) + 1) ≤ ((1 : Nat) : ℕ∞) by norm_num)
          exact closedCell_subset_skeletonLT 0 j ⟨z, z.property, rfl⟩)⟩ :=
      Subtype.ext hzx.symm
    rw [hx']
    change K1' ⟨map 0 j z, _⟩ t = (G0 j z) t
    exact congrArg (fun q : C(unitInterval, Y) => q t) (adG0 j z)
  have adG1 (x : ↥(skeletonLT C ((1 : Nat) : ℕ∞))) :
      H1 (0, x) = f2 ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩ := by
    rcases _root_.Topology.CWComplex.mem_skeletonLT_iff.mp x.property with ⟨k, hk, j, hxj⟩
    have adG2 : k < 1 := by exact_mod_cast hk
    have hk0 : k = 0 := by omega
    subst k
    obtain ⟨z, hz, hzx⟩ := hxj
    have hz0 : z = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    subst z
    have hv := nwt 0 x j ⟨0, by simp⟩ hzx
    rw [hv]
    change (arf j) 0 = f ⟨x.val, _⟩
    rw [(arf j).source]
    exact congrArg f (Subtype.ext hzx)
  have adG3 (x : ↥(skeletonLT C ((1 : Nat) : ℕ∞))) : H1 (1, x) = y0 := by
    rcases _root_.Topology.CWComplex.mem_skeletonLT_iff.mp x.property with ⟨k, hk, j, hxj⟩
    have adG2 : k < 1 := by exact_mod_cast hk
    have hk0 : k = 0 := by omega
    subst k
    obtain ⟨z, hz, hzx⟩ := hxj
    have hz0 : z = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    subst z
    have hv := nwt 1 x j ⟨0, by simp⟩ hzx
    rw [hv]
    simp [G0, path]
  let g2 : C(↥(skeletonLT C ((2 : Nat) : ℕ∞)), Y) := ContinuousMap.const _ y0
  obtain ⟨H2, hH20, hH21, adG6⟩ := r0V
    C (∅ : Set X) 0 eAO f2 g2 H1 adG1 adG3
  let f3 : C(↥(skeletonLT C ((3 : Nat) : ℕ∞)), Y) :=
    f.comp ⟨fun x => ⟨x.val, (skeletonLT C 3).subset_complex x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let g3 : C(↥(skeletonLT C ((3 : Nat) : ℕ∞)), Y) := ContinuousMap.const _ y0
  obtain ⟨H3, hH30, hH31, adG9⟩ := r0V
    C (∅ : Set X) 1 efp f3 g3 H2 hH20 hH21
  have hzero (t : unitInterval) (j : cell C 0) :
      H3 (t, ⟨map 0 j 0,
        skeletonLT_mono (by norm_num)
          (closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩)⟩) = (arf j) t := by
    let x1 : ↥(skeletonLT C ((1 : Nat) : ℕ∞)) :=
      ⟨map 0 j 0, closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩⟩
    let x2 : ↥(skeletonLT C ((2 : Nat) : ℕ∞)) :=
      ⟨map 0 j 0, skeletonLT_mono (by norm_num) x1.property⟩
    rw [adG9 t x2]
    rw [adG6 t x1]
    exact nwt t x1 j ⟨0, by simp⟩ rfl
  refine ⟨H3, ?_, hH31, hzero⟩
  intro x
  exact hH30 x
theorem adGI
    {X : Type u} [Qb X] [T2Space X]
    {Y : Type v} [Qb Y] [PathConnectedSpace Y]
    {C : Set X} [_root_.Topology.CWComplex C]
    (eAO : ∀ y : Y, Subsingleton (HomotopyGroup.Pi 1 Y y))
    (efp : ∀ y : Y, Subsingleton (HomotopyGroup.Pi 2 Y y))
    (f : C(C, Y)) (j0 : cell C 0) :
    ∃ H : C(unitInterval × ↥(skeletonLT C 3), Y),
      (∀ x, H (0, x) = f ⟨x.val, (skeletonLT C 3).subset_complex x.property⟩) ∧
      (∀ x, H (1, x) = f ⟨map 0 j0 0,
        (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
          (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩))⟩) ∧
      (∀ t : unitInterval, H (t, ⟨map 0 j0 0,
        skeletonLT_mono (by norm_num)
          (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩)⟩) =
        f ⟨map 0 j0 0,
          (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
            (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩))⟩) := by
  let y0 : Y := f ⟨map 0 j0 0,
    (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
      (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩))⟩
  let arf (j : cell C 0) : Path (f ⟨map 0 j 0,
      (skeletonLT C 3).subset_complex (skeletonLT_mono (by norm_num)
        (closedCell_subset_skeletonLT 0 j ⟨0, by simp, rfl⟩))⟩) y0 := by
    by_cases hj : j = j0
    · subst j
      exact Path.refl y0
    · exact PathConnectedSpace.somePath _ _
  obtain ⟨H, h0, h1, hzero⟩ := adGY
    eAO efp f y0 arf
  refine ⟨H, h0, ?_, ?_⟩
  · simpa [y0] using h1
  · intro t
    simpa [y0, arf] using hzero t j0
end
end Poincare.Topology
end
section
set_option autoImplicit true
namespace Poincare.Topology
open scoped unitInterval
open _root_.Topology
variable {X : Type*} [Qb X]
def aqH (x₀ : X) :=
  { γ : C(I, X) // γ 0 = x₀ }
namespace aqH
variable {x₀ : X}
instance : Qb (aqH x₀) :=
  inferInstanceAs (Qb { γ : C(I, X) // γ 0 = x₀ })
def endpoint (γ : aqH x₀) : X := γ.1 1
theorem i7I : Ql (endpoint (x₀ := x₀)) :=
  (continuous_eval_const (1 : I)).comp continuous_induced_dom
def toPath (γ : aqH x₀) : Path x₀ (endpoint γ) where
  toContinuousMap := γ.1
  source' := γ.2
  target' := rfl
theorem rXA (γ : aqH x₀) : endpoint γ = γ.1 1 := rfl
@[simp] theorem toPath_apply (γ : aqH x₀) (t : I) : toPath γ t = γ.1 t := rfl
@[ext] theorem ext {γ γ' : aqH x₀} (h : ∀ t, γ.1 t = γ'.1 t) : γ = γ' := by
  apply Subtype.ext
  ext t
  exact h t
def bBE {y : X} (γ : Path x₀ y) : aqH x₀ :=
  ⟨γ.toContinuousMap, γ.source⟩
@[simp] theorem toPath_ofPath {y : X} (γ : Path x₀ y) :
    (bBE γ).toPath = γ.cast rfl γ.target := by
  ext t
  rfl
@[simp] theorem g1N {y : X} (γ : Path x₀ y) : endpoint (bBE γ) = y :=
  γ.target
@[simp] theorem afDy (γ : aqH x₀) : bBE γ.toPath = γ := rfl
@[simp] theorem afDz {y y' : X} (γ : Path x₀ y) (h : y' = y) :
    bBE (γ.cast rfl h) = bBE γ := rfl
def refl (x₀ : X) : aqH x₀ :=
  bBE (Path.refl x₀)
@[simp] theorem afDA (x₀ : X) : endpoint (refl x₀) = x₀ :=
  g1N _
@[simp] theorem toPath_refl (x₀ : X) : (refl x₀).toPath = Path.refl x₀ := by
  apply Path.ext; funext t; rfl
@[simp] theorem afDB (x₀ : X) :
    bBE (Path.refl x₀) = refl x₀ := rfl
noncomputable def append {y : X} (γ : aqH x₀)
    (δ : Path (endpoint γ) y) : aqH x₀ :=
  bBE (γ.toPath.trans δ)
@[simp] theorem toPath_append {y : X} (γ : aqH x₀) (δ : Path (endpoint γ) y) :
    (append γ δ).toPath = (γ.toPath.trans δ).cast rfl (γ.toPath.trans δ).target := by
  simp [append, toPath_ofPath]
  rfl
@[simp] theorem kyD {y : X} (γ : aqH x₀) (δ : Path (endpoint γ) y) :
    endpoint (append γ δ) = y := g1N _
private noncomputable def g1O {u : X} (γ : aqH x₀)
    (hu : endpoint γ = u) (a : ℝ) (ha1 : a ≤ 1) :
    Path (γ.toPath.extend a) u :=
  (γ.toPath.truncateOfLE (t₀ := a) (t₁ := 1) ha1).cast rfl
    (by simpa using! hu.symm)
private noncomputable def fzY {u v : X} (γ : aqH x₀) (hu : endpoint γ = u)
    (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) : aqH x₀ := by
  let tail : Path (γ.toPath.extend a) u := g1O γ hu a (by linarith)
  let f : ℝ → X := fun t ↦
    if hta : t ≤ a then γ.toPath.extend t else
      if htb : t ≤ b then tail.extend ((t - a) / (b - a)) else δ.extend ((t - b) / (1 - b))
  have hf_cont : Ql f := by
    refine Continuous.if_le γ.toPath.continuous_extend ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le
        (tail.continuous_extend.comp (by fun_prop))
        (δ.continuous_extend.comp (by fun_prop))
        continuous_id continuous_const ?_
      · intro t htb
        have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne.symm
        subst t
        simp [tail, hba]
    · intro t hta
      subst t
      simp [tail, hab.le]
  refine ⟨ContinuousMap.mk
    (fun t : I ↦ f t)
    (hf_cont.comp continuous_subtype_val), ?_⟩
  change (if _ : (0 : ℝ) ≤ a then γ.toPath.extend 0 else
    if _ : (0 : ℝ) ≤ b then tail.extend ((0 - a) / (b - a))
    else δ.extend ((0 - b) / (1 - b))) = x₀
  rw [dif_pos ha, Path.extend_zero]
private theorem ntO {u v : X} (γ : aqH x₀) (hu : endpoint γ = u)
    (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (t : I) :
    (fzY γ hu δ ha hab hb).1 t =
      if _ : (t : ℝ) ≤ a then γ.toPath.extend t else
        if _ : (t : ℝ) ≤ b then
          (g1O γ hu a (by linarith)).extend (((t : ℝ) - a) / (b - a))
        else δ.extend (((t : ℝ) - b) / (1 - b)) :=
  rfl
private theorem adw7 {u v : X} (γ : aqH x₀) (hu : endpoint γ = u)
    (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (t : I) (ht : (t : ℝ) ≤ a) :
    (fzY γ hu δ ha hab hb).1 t = γ.toPath.extend t := by
  rw [ntO, dif_pos ht]
private theorem adw8 {u v : X} (γ : aqH x₀)
    (hu : endpoint γ = u) (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1)
    (t : I) (hta : a < (t : ℝ)) (htb : (t : ℝ) ≤ b) : (fzY γ hu δ ha hab hb).1 t =
      (g1O γ hu a (by linarith)).extend (((t : ℝ) - a) / (b - a)) := by
  rw [ntO, dif_neg (not_le_of_gt hta), dif_pos htb]
private theorem rXB {u v : X} (γ : aqH x₀) (hu : endpoint γ = u)
    (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (t : I) (ht : b < (t : ℝ)) :
    (fzY γ hu δ ha hab hb).1 t = δ.extend (((t : ℝ) - b) / (1 - b)) := by
  rw [ntO, dif_neg (not_le_of_gt (lt_trans hab ht)),
    dif_neg (not_le_of_gt ht)]
private theorem adw9 {u v : X} (γ : aqH x₀) (hu : endpoint γ = u)
    (δ : Path u v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    endpoint (fzY γ hu δ ha hab hb) = v := by
  simp only [rXA]
  rw [rXB γ hu δ ha hab hb 1 hb]
  have hbne : (1 : ℝ) - b ≠ 0 := sub_ne_zero.mpr hb.ne'
  have hone : (((1 : I) : ℝ) - b) / (1 - b) = 1 := by
    have : ((1 : I) : ℝ) = 1 := rfl
    rw [this]; field_simp
  rw [hone]
  simp [δ.extend_one]
theorem rXC {x₀ z : X}
    (γ : aqH x₀) (δ : Path (endpoint γ) z) :
    Ql fun t : I ↦ γ.append (Path.cNl δ t) := by
  apply Continuous.subtype_mk
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simpa using!
    Path.trans_continuous_family (fun _ : I ↦ γ.toPath)
      (Path.continuous_uncurry_iff.mpr continuous_const) (Path.cNl δ)
      (Path.rXD δ)
theorem adxa [Qt X]
    {x₀ : X} (γ : aqH x₀) (dvT cNm : Finset (Set I × Set X))
    (rXE : ∀ KU ∈ dvT, IsOpen KU.2 ∧ endpoint γ ∈ KU.2)
    (adxb : ∀ KU ∈ cNm, IsClosed KU.1) (adxc : ∀ KU ∈ cNm, (1 : I) ∉ KU.1) :
    ∃ (W : Set X) (a₀ : I) (a b : ℝ),
      IsOpen W ∧ endpoint γ ∈ W ∧ Jc W ∧
      (∀ KU ∈ dvT, W ⊆ KU.2) ∧
      Set.Ioc a₀ 1 ⊆ γ.toPath ⁻¹' W ∩ ⋂ KU ∈ cNm, KU.1ᶜ ∧
      ((a₀ : I) : ℝ) < a ∧ 0 ≤ a ∧ a ≤ 1 ∧ a < b ∧ b < 1 := by
  let O : Set X := ⋂ KU ∈ dvT, KU.2
  have bvf : IsOpen O :=
    isOpen_biInter_finset fun KU hKU ↦ (rXE KU hKU).1
  have huO : endpoint γ ∈ O := by
    simp only [O, Set.mem_iInter]
    exact fun KU hKU ↦ (rXE KU hKU).2
  rcases (isOpen_isPathConnected_basis (x := endpoint γ)).mem_iff.mp
      (bvf.mem_nhds huO) with ⟨W, ⟨amu, huW, f1L⟩, hWO⟩
  let N : Set I := γ.toPath ⁻¹' W ∩ ⋂ KU ∈ cNm, KU.1ᶜ
  have adxd : N ∈ 𝓝 (1 : I) := by
    refine Filter.inter_mem
      ((amu.preimage γ.toPath.continuous).mem_nhds (by simpa using! huW)) ?_
    refine (isOpen_biInter_finset ?_).mem_nhds ?_
    · exact fun KU hKU ↦ (adxb KU hKU).isOpen_compl
    · simp only [Set.mem_iInter]
      intro KU hKU
      exact adxc KU hKU
  rcases exists_Ioc_subset_of_mem_nhds' adxd (show (0 : I) < 1 by simp) with ⟨a₀, ha₀, hIoc⟩
  let a : ℝ := (((a₀ : I) : ℝ) + 1) / 2
  let b : ℝ := (a + 1) / 2
  have afDC : 0 ≤ ((a₀ : I) : ℝ) := a₀.2.1
  have afDD : ((a₀ : I) : ℝ) < 1 := ha₀.2
  have dKZ : ((a₀ : I) : ℝ) < a := by dsimp [a]; nlinarith
  have ha0 : 0 ≤ a := by dsimp [a]; nlinarith
  have ha1 : a ≤ 1 := by dsimp [a]; nlinarith
  have hab : a < b := by dsimp [a, b]; nlinarith
  have hb1 : b < 1 := by dsimp [a, b]; nlinarith
  refine ⟨W, a₀, a, b, amu, huW, f1L, ?_, hIoc, dKZ, ha0, ha1, hab, hb1⟩
  intro KU hKU z hz
  have hz' : ∀ KU ∈ dvT, z ∈ KU.2 := by simpa [O] using! hWO hz
  exact hz' KU hKU
private theorem adxe (γ : aqH x₀) {W : Set X} {a₀ : I} {a : ℝ}
    (adxf : Set.Ioc a₀ 1 ⊆ γ.toPath ⁻¹' W) (dKZ : ((a₀ : I) : ℝ) < a) (ha1 : a ≤ 1) :
    Set.range (g1O γ rfl a ha1) ⊆ W := by
  apply Path.adxg (h := ha1)
  intro s hs
  have ha0 : (0 : ℝ) ≤ a := (a₀.2.1.trans_lt dKZ).le
  have dh2 : s ∈ (Set.Icc 0 1 : Set ℝ) := ⟨le_trans ha0 hs.1, hs.2⟩
  simp only [Set.mem_preimage]
  rw [Path.extend_apply _ dh2]
  refine adxf ?_
  refine ⟨?_, ?_⟩
  ·
    change ((a₀ : I) : ℝ) < s
    exact lt_of_lt_of_le dKZ hs.1
  ·
    change s ≤ 1
    exact hs.2
private theorem adxh {v : X} (γ : aqH x₀)
    (δ : Path (endpoint γ) v) {W U : Set X} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b < 1)
    (ha1 : a ≤ 1) (hWU : W ⊆ U) (htail : Set.range (g1O γ rfl a ha1) ⊆ W)
    (hδW : Set.range δ ⊆ W) (t : I) (hat : a < (t : ℝ)) :
    (fzY γ rfl δ ha0 hab hb1).1 t ∈ U := by
  by_cases htb : (t : ℝ) ≤ b
  · have u7 : (((t : ℝ) - a) / (b - a)) ∈ (Set.Icc 0 1 : Set ℝ) :=
      unitInterval.div_mem (sub_nonneg.mpr hat.le) (sub_pos.mpr hab).le (sub_le_sub_right htb a)
    rw [adw8 γ rfl δ ha0 hab hb1 t hat htb,
      Path.extend_apply _ u7]
    exact hWU (htail ⟨⟨((t : ℝ) - a) / (b - a), u7⟩, rfl⟩)
  · have hbt : b < (t : ℝ) := lt_of_not_ge htb
    have u7 : (((t : ℝ) - b) / (1 - b)) ∈ (Set.Icc 0 1 : Set ℝ) :=
      unitInterval.div_mem (sub_nonneg.mpr hbt.le) (sub_pos.mpr hb1).le (sub_le_sub_right t.2.2 b)
    rw [rXB γ rfl δ ha0 hab hb1 t hbt, Path.extend_apply _ u7]
    exact hWU (hδW ⟨⟨((t : ℝ) - b) / (1 - b), u7⟩, rfl⟩)
omit [Qb X] in
private theorem adxi {cNm : Finset (Set I × Set X)} {a₀ : I} {a : ℝ}
    (adxj : Set.Ioc a₀ 1 ⊆ ⋂ KU ∈ cNm, KU.1ᶜ) (dKZ : ((a₀ : I) : ℝ) < a)
    {K : Set I} {U : Set X} (adxk : (K, U) ∈ cNm) {t : I} (ht : t ∈ K) : (t : ℝ) ≤ a := by
  have adxl : t ∉ Set.Ioc a₀ 1 := fun adxm ↦ by
    have rIQ : ∀ KU ∈ cNm, t ∉ KU.1 := by simpa using! adxj adxm
    exact rIQ (K, U) adxk ht
  by_contra hgt
  have lJs : ((a₀ : I) : ℝ) < t := lt_trans dKZ (lt_of_not_ge hgt)
  exact adxl ⟨lJs, t.2.2⟩
private theorem adxn {v : X} (γ : aqH x₀) (δ : Path (endpoint γ) v)
    {S : Set (Set I × Set X)} {T dvT cNm : Finset (Set I × Set X)}
    (i7J : ∀ KU, KU ∈ S → KU ∈ T) (ntP : ∀ KU, KU ∈ dvT ↔ KU ∈ T ∧ (1 : I) ∈ KU.1)
    (ntQ : ∀ KU, KU ∈ cNm ↔ KU ∈ T ∧ (1 : I) ∉ KU.1)
    {W : Set X} (i7K : ∀ KU ∈ dvT, W ⊆ KU.2) {a₀ : I} {a b : ℝ}
    (hIoc : Set.Ioc a₀ 1 ⊆ γ.toPath ⁻¹' W ∩ ⋂ KU ∈ cNm, KU.1ᶜ)
    (dKZ : ((a₀ : I) : ℝ) < a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hab : a < b) (hb1 : b < 1)
    (hδW : Set.range δ ⊆ W) {K : Set I} {U : Set X} (hKU : (K, U) ∈ S) (hγKU : Set.MapsTo γ.1 K U) :
    Set.MapsTo (fzY γ rfl δ ha0 hab hb1).1 K U := by
  classical
  have htail : Set.range (g1O γ rfl a ha1) ⊆ W :=
    adxe γ (hIoc.trans Set.inter_subset_left) dKZ ha1
  intro t ht
  have rXF : (K, U) ∈ T := i7J (K, U) hKU
  by_cases hta : (t : ℝ) ≤ a
  · rw [adw7 γ rfl δ ha0 hab hb1 t hta, Path.extend_apply _ t.2]
    exact hγKU ht
  · have hat : a < (t : ℝ) := lt_of_not_ge hta
    have h1K : (1 : I) ∈ K := by
      by_contra h1K
      exact absurd
        (adxi (hIoc.trans Set.inter_subset_right) dKZ
          ((ntQ (K, U)).2 ⟨rXF, h1K⟩) ht) (not_le.mpr hat)
    exact adxh γ δ ha0 hab hb1 ha1
      (i7K (K, U) ((ntP (K, U)).2 ⟨rXF, h1K⟩)) htail hδW t hat
theorem adxp
    {x₀ : X} (γ : aqH x₀) {V : Set (C(I, X))} {S : Set (Set I × Set X)}
    {T dvT cNm : Finset (Set I × Set X)}
    (g1P : ∀ K U, (K, U) ∈ S → Qi K ∧ IsOpen U ∧ Set.MapsTo γ.1 K U)
    (i7J : ∀ KU, KU ∈ S → KU ∈ T)
    (hSV : {g : C(I, X) | ∀ K U, (K, U) ∈ S → Set.MapsTo g K U} ⊆ V)
    (ntP : ∀ KU, KU ∈ dvT ↔ KU ∈ T ∧ (1 : I) ∈ KU.1)
    (ntQ : ∀ KU, KU ∈ cNm ↔ KU ∈ T ∧ (1 : I) ∉ KU.1)
    {W : Set X} (huW : endpoint γ ∈ W) (f1L : Jc W)
    (i7K : ∀ KU ∈ dvT, W ⊆ KU.2) {a₀ : I} {a b : ℝ}
    (hIoc : Set.Ioc a₀ 1 ⊆ γ.toPath ⁻¹' W ∩ ⋂ KU ∈ cNm, KU.1ᶜ)
    (dKZ : ((a₀ : I) : ℝ) < a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hab : a < b) (hb1 : b < 1) :
    ∀ v ∈ W, ∃ η : aqH x₀, η.1 ∈ V ∧ endpoint η = v := by
  intro v hvW
  obtain ⟨δ, hδ⟩ := f1L.joinedIn _ huW _ hvW
  refine ⟨fzY γ rfl δ ha0 hab hb1, ?_,
    adw9 γ rfl δ ha0 hab hb1⟩
  exact hSV fun K U hKU ↦ adxn γ δ i7J ntP ntQ
    i7K hIoc dKZ ha0 ha1 hab hb1 (Set.range_subset_iff.mpr hδ) hKU (g1P K U hKU).2.2
theorem kyE [Qt X] (x₀ : X) :
    IsOpenMap (endpoint (x₀ := x₀)) := by
  classical
  refine IsOpenMap.of_nhds_le ?_
  intro γ
  rw [Filter.le_def]
  intro s hs
  rw [Filter.mem_map'] at hs
  have hsub := mem_nhds_subtype (s := {γ : C(I, X) | γ 0 = x₀}) γ
    ({η : aqH x₀ | endpoint η ∈ s})
  rcases hsub.mp hs with ⟨V, hVγ, hVs⟩
  rcases ContinuousMap.mem_nhds_iff.1 hVγ with ⟨S, hSfin, g1P, hSV⟩
  let T : Finset (Set I × Set X) := hSfin.toFinset
  let dvT : Finset (Set I × Set X) := T.filter fun KU ↦ (1 : I) ∈ KU.1
  let cNm : Finset (Set I × Set X) := T.filter fun KU ↦ (1 : I) ∉ KU.1
  have rXG : ∀ KU, KU ∈ T → KU ∈ S := fun _ ↦ hSfin.mem_toFinset.mp
  have i7J : ∀ KU, KU ∈ S → KU ∈ T := fun _ ↦ hSfin.mem_toFinset.mpr
  have adX : ∀ KU ∈ dvT, KU ∈ S ∧ (1 : I) ∈ KU.1 := fun KU hKU ↦
    let ⟨hT, h1⟩ := Finset.mem_filter.mp hKU
    ⟨rXG KU hT, h1⟩
  have hbad : ∀ KU ∈ cNm, KU ∈ S ∧ (1 : I) ∉ KU.1 := fun KU hKU ↦
    let ⟨hT, h1⟩ := Finset.mem_filter.mp hKU
    ⟨rXG KU hT, h1⟩
  obtain ⟨W, a₀, a, b, amu, huW, f1L, i7K, hIoc, dKZ, ha0, ha1, hab, hb1⟩ :=
    adxa γ dvT cNm
      (fun KU hKU ↦ ⟨(g1P KU.1 KU.2 (adX KU hKU).1).2.1,
        (g1P KU.1 KU.2 (adX KU hKU).1).2.2 (adX KU hKU).2⟩)
      (fun KU hKU ↦ (g1P KU.1 KU.2 (hbad KU hKU).1).1.isClosed)
      (fun KU hKU ↦ (hbad KU hKU).2)
  refine mem_nhds_iff.mpr ⟨W, ?_, amu, huW⟩
  intro v hvW
  obtain ⟨η, hηV, j6⟩ :=
    adxp γ g1P i7J hSV
      (fun KU ↦ by simp [dvT])
      (fun KU ↦ by simp [cNm])
      huW f1L i7K hIoc dKZ ha0 ha1 hab hb1 v hvW
  have hηs : endpoint η ∈ s := hVs hηV
  rw [j6] at hηs
  exact hηs
variable {x₀ : X}
theorem ntR (x₀ : X) {y : X} {U : Set X}
    (hy : y ∈ U) {p q : Path x₀ y} (h : Path.Homotopic p q) :
    JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) (bBE p) (bBE q) := by
  rcases h with ⟨H⟩
  let γ : Path (bBE p) (bBE q) :=
    { toFun := fun t ↦ bBE (H.eval t)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_induced_dom.comp <| (Path.continuous_uncurry_iff.mp <| by
          change Ql fun ts : I × I ↦ H ts
          exact H.continuous)
      source' := by
        ext s
        simp
      target' := by
        ext s
        simp }
  refine ⟨γ, fun t ↦ ?_⟩
  change endpoint (bBE (H.eval t)) ∈ U
  rw [g1N]
  exact hy
theorem ntS {U : Set X} {z : X} (γ : aqH x₀)
    (δ : Path (endpoint γ) z) (hδU : Set.range δ ⊆ U) :
    JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) γ (append γ δ) := by
  have hγU : endpoint γ ∈ U := by
    simpa [δ.source] using hδU ⟨0, rfl⟩
  let g1Q : Path (endpoint γ) (endpoint γ) := Path.refl (endpoint γ)
  have h_start :
      JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) γ (append γ g1Q) := by
    simpa [g1Q] using!
      (ntR (x₀ := x₀) (U := U) hγU
        (p := γ.toPath.trans (Path.refl (endpoint γ))) (q := γ.toPath)
        (Path.Homotopic.trans_refl γ.toPath)).symm
  have adxq :
      JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) (append γ g1Q) (append γ δ) := by
    let η : Path (append γ g1Q) (append γ δ) := {
      toFun := fun t ↦ append γ (Path.cNl δ t)
      continuous_toFun := rXC γ δ
      source' := by
        rw [Path.ntT]
        ext s
        change (γ.toPath.trans ((Path.refl (endpoint γ)).cast _ _)) s =
          (γ.toPath.trans g1Q) s
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [g1Q, Path.cast_coe]
      target' := by
        rw [Path.ntU]
        ext s
        change (γ.toPath.trans (δ.cast _ _)) s = (γ.toPath.trans δ) s
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs <;> simp only [Path.cast_coe] }
    refine ⟨η, fun t ↦ ?_⟩
    change endpoint (append γ (Path.cNl δ t)) ∈ U
    rw [aqH.kyD]
    exact hδU ⟨t, rfl⟩
  exact h_start.trans adxq
theorem adxr [Qt X]
    {x₀ : X} {n' : ℕ} {U : Set X} (blW : IsOpen U) (α : aqH x₀) (hα : endpoint α ∈ U)
    (part : bHn (n' + 1)) (T : cNo X (n' + 1))
    (fzZ : d1f α.toPath part T) :
    ∃ dK0 : Set X,
      IsOpen dK0 ∧ Jc dK0 ∧ endpoint α ∈ dK0 ∧
      dK0 ⊆ T.V (Fin.last (n' + 1)) ∧ dK0 ⊆ U := by
  have ntV : α.toPath (part.t (Fin.last (n' + 1))) = endpoint α := by
    rw [part.eFt]
    exact α.toPath.target
  let rXH := T.V (Fin.last (n' + 1))
  have adxs : endpoint α ∈ rXH := ntV ▸ fzZ.g1R _
  let W : Set X := rXH ∩ U
  have hW_open : IsOpen W := (T.V_open _).inter blW
  have rXI : endpoint α ∈ W := ⟨adxs, hα⟩
  refine ⟨pathComponentIn W (endpoint α), hW_open.pathComponentIn _,
    isPathConnected_pathComponentIn rXI, mem_pathComponentIn_self rXI, ?_, ?_⟩
  · exact pathComponentIn_subset.trans Set.inter_subset_left
  · exact pathComponentIn_subset.trans Set.inter_subset_right
theorem adxt {x₀ : X} {n' : ℕ} (part : bHn (n' + 1))
    {U : Fin (n' + 1) → Set X} {V : Fin (n' + 2) → Set X}
    (blW : ∀ i, IsOpen (U i)) (hV_open : ∀ j, IsOpen (V j)) :
    IsOpen {β : aqH x₀ |
      (∀ (i : Fin (n' + 1)) (s : I),
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i) ∧
      (∀ j, β.1 (part.t j) ∈ V j)} := by
  have h_split : {β : aqH x₀ |
        (∀ (i : Fin (n' + 1)) (s : I),
            (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i) ∧
        (∀ j, β.1 (part.t j) ∈ V j)} =
      {β : aqH x₀ | ∀ (i : Fin (n' + 1)) (s : I),
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i} ∩
      {β : aqH x₀ | ∀ j, β.1 (part.t j) ∈ V j} := by ext β; simp
  rw [h_split]
  refine IsOpen.inter ?_ ?_
  · have adxu : {β : aqH x₀ | ∀ (i : Fin (n' + 1)) (s : I),
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i} =
        ⋂ i : Fin (n' + 1), {β : aqH x₀ | ∀ s : I,
            (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i} := by
      ext β; simp
    rw [adxu]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    have adxv : {β : aqH x₀ | ∀ s : I,
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ U i} =
        (fun β : aqH x₀ ↦ (β.1 : C(I, X))) ⁻¹'
          {f : C(I, X) | Set.MapsTo f
            (Set.Icc (part.t i.castSucc) (part.t i.succ) : Set I) (U i)} := by
      ext β; simp [Set.MapsTo, Set.mem_Icc]
    rw [adxv]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (blW i)).preimage
      continuous_subtype_val
  · have adxw : {β : aqH x₀ | ∀ j, β.1 (part.t j) ∈ V j} =
        ⋂ j : Fin (n' + 2), {β : aqH x₀ | β.1 (part.t j) ∈ V j} := by ext β; simp
    rw [adxw]
    exact isOpen_iInter_of_finite fun j ↦
      (hV_open j).preimage ((continuous_eval_const (part.t j)).comp continuous_subtype_val)
private theorem adxx {n' : ℕ} {part : bHn (n' + 1)}
    {T : cNo X (n' + 1)} {α : aqH x₀} (ntW : ∀ j, α.toPath (part.t j) ∈ T.V j)
    {dK0 : Set X} (i7L : IsOpen dK0) (i7M : Jc dK0)
    (ntX : endpoint α ∈ dK0) (ntY : dK0 ⊆ T.V (Fin.last (n' + 1))) :
    ∃ V' : Fin (n' + 2) → Set X,
      (∀ j, IsOpen (V' j)) ∧ (∀ j, Jc (V' j)) ∧ (∀ j, V' j ⊆ T.V j) ∧
        V' (Fin.last (n' + 1)) = dK0 ∧ ∀ j, α.toPath (part.t j) ∈ V' j := by
  have ntV : α.toPath (part.t (Fin.last (n' + 1))) = endpoint α := by
    rw [part.eFt]; exact α.toPath.target
  refine ⟨Fin.snoc (fun j : Fin (n' + 1) ↦ T.V j.castSucc) dK0, ?_, ?_, ?_,
    Fin.snoc_last .., ?_⟩
  · exact fun j ↦ by
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact i7L
      | cast k => rw [Fin.snoc_castSucc]; exact T.V_open _
  · exact fun j ↦ by
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact i7M
      | cast k => rw [Fin.snoc_castSucc]; exact T.kyF _
  · exact fun j ↦ by
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact ntY
      | cast k => rw [Fin.snoc_castSucc]
  · exact fun j ↦ by
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, ntV]; exact ntX
      | cast k => rw [Fin.snoc_castSucc]; exact ntW _
private theorem adxy {n' : ℕ} {U : Set X}
    {V' : Fin (n' + 2) → Set X} {part : bHn (n' + 1)}
    {T : cNo X (n' + 1)} (i7L : ∀ j, IsOpen (V' j))
    (i7M : ∀ j, Jc (V' j)) (kyG : ∀ j, V' j ⊆ T.V j)
    (i7N : V' (Fin.last (n' + 1)) ⊆ U) {α β : aqH x₀}
    (adxz : ∀ (i : Fin (n' + 1)) (s : I),
      (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → α.toPath s ∈ T.U i)
    (ntW : ∀ j, α.toPath (part.t j) ∈ V' j) (adxA : ∀ (i : Fin (n' + 1)) (s : I),
      (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ T.U i)
    (rXJ : ∀ j, β.1 (part.t j) ∈ V' j) :
    JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) α β := by
  let T' : cNo X (n' + 1) := {
    U := T.U
    V := V'
    U_open := T.U_open
    g1S := T.g1S
    V_open := i7L
    kyF := i7M
    kyH := fun i ↦ (kyG i.castSucc).trans (T.kyH i)
    i7O := fun i ↦ (kyG i.succ).trans (T.i7O i)
  }
  have ntZ : endpoint β ∈ U :=
    i7N (by simpa [part.eFt] using! rXJ (Fin.last (n' + 1)))
  obtain ⟨adxB, adxC, nt0⟩ :=
    Path.rXK α.toPath part T' ⟨adxz, ntW⟩
      β.toPath ⟨adxA, rXJ⟩
  refine (ntS α adxB
    (adxC.trans i7N)).trans ?_
  obtain ⟨γ, hγ⟩ :=
    (ntR (x₀ := x₀) (U := ({endpoint β} : Set X))
      (Set.mem_singleton _) nt0).mono
      (Set.preimage_mono (Set.singleton_subset_iff.mpr ntZ))
  exact ⟨γ.cast rfl (by ext t; rfl), hγ⟩
theorem adxD
    [Qt X] {U : Set X} (blW : IsOpen U)
    (α : aqH x₀) (e6P : ekZ (Set.range α.toPath))
    (hα : endpoint α ∈ U) :
    ∃ N : Set (aqH x₀), IsOpen N ∧ α ∈ N ∧
      N ⊆ endpoint (x₀ := x₀) ⁻¹' U ∧
      ∀ β ∈ N, JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) α β := by
  classical
  obtain ⟨n, part, T, fzZ⟩ :=
    α.toPath.rXL e6P
  match n, part, T, fzZ with
  | 0, part, _, _ => exact isEmptyElim part
  | n' + 1, part, T, fzZ =>
  obtain ⟨dK0, i7L, i7M, ntX, ntY, adxE⟩ :=
    adxr blW α hα part T fzZ
  obtain ⟨V', rXM, adxF, kyG, adxG, rXN⟩ :=
    adxx fzZ.g1R i7L i7M ntX
      ntY
  have i7N : V' (Fin.last (n' + 1)) ⊆ U := adxG ▸ adxE
  set N : Set (aqH x₀) := {β : aqH x₀ |
      (∀ (i : Fin (n' + 1)) (s : I),
          (part.t i.castSucc : ℝ) ≤ s ∧ s ≤ (part.t i.succ : ℝ) → β.1 s ∈ T.U i) ∧
      (∀ j, β.1 (part.t j) ∈ V' j)} with dK1
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · simpa [dK1] using! adxt part T.U_open rXM
  ·
    exact ⟨fzZ.i7P, rXN⟩
  ·
    exact fun β hβ ↦
      i7N (by simpa [part.eFt] using! hβ.2 (Fin.last (n' + 1)))
  ·
    exact fun β hβ ↦ adxy rXM adxF
      kyG i7N fzZ.i7P rXN hβ.1 hβ.2
theorem adxH
    [byC X] [Qt X]
    {U : Set X} (blW : IsOpen U) (α : aqH x₀) :
    IsOpen (pathComponentIn (endpoint (x₀ := x₀) ⁻¹' U) α) := by
  apply isOpen_iff_mem_nhds.mpr
  intro β hβ
  have ntZ : endpoint β ∈ U := hβ.target_mem
  obtain ⟨N, adxI, hβ_N, _, adxK⟩ :=
    adxD blW
      β
      (ekZ.i7Q (Set.range β.toPath))
      ntZ
  refine mem_nhds_iff.mpr ⟨N, ?_, adxI, hβ_N⟩
  intro γ hγ_N
  exact hβ.trans (adxK γ hγ_N)
section adxM
private def gg1 (ts : ℝ × ℝ) : ℝ :=
  ts.1 + max 0 (2 * ts.2 - 1) * (1 - ts.1)
private def g1T (ts : ℝ × ℝ) : ℝ :=
  min (2 * ts.2) 1
private theorem adxN (t s : I) :
    gg1 ((t : ℝ), (s : ℝ)) ∈ I := by
  simp only [gg1]
  have adxO : (0 : ℝ) ≤ max 0 (2 * (s : ℝ) - 1) := le_max_left _ _
  have i7R : max 0 (2 * (s : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [s.2.2])
  refine ⟨?_, ?_⟩
  · have h0 : 0 ≤ max 0 (2 * (s : ℝ) - 1) * (1 - (t : ℝ)) :=
      mul_nonneg adxO (by linarith [t.2.2])
    linarith [t.2.1]
  · nlinarith [t.2.1, t.2.2]
private theorem adxP (t s : I) :
    g1T ((t : ℝ), (s : ℝ)) ∈ I := by
  refine ⟨le_min (by linarith [s.2.1]) zero_le_one, min_le_right _ _⟩
private def d1g : I × I → I := fun ts ↦
  ⟨gg1 ((ts.1 : ℝ), (ts.2 : ℝ)), adxN ts.1 ts.2⟩
private def ek0 : I × I → I := fun ts ↦
  ⟨g1T ((ts.1 : ℝ), (ts.2 : ℝ)), adxP ts.1 ts.2⟩
private theorem adxQ : Ql d1g := by
  have hu_cont : Ql gg1 :=
    (continuous_fst).add <|
      (Continuous.max continuous_const (by fun_prop)).mul (by fun_prop)
  exact Continuous.subtype_mk (hu_cont.comp (by fun_prop)) _
private theorem adxR : Ql ek0 := by
  have adxS : Ql g1T :=
    Continuous.min (by fun_prop) continuous_const
  exact Continuous.subtype_mk (adxS.comp (by fun_prop)) _
private theorem adxT {α β : aqH x₀} (F : Path α β) :
    Ql fun ts : I × I ↦ (F ts.1).1 ts.2 := by
  have h1 : Ql (fun t : I ↦ ((F t).1 : C(I, X))) :=
    continuous_subtype_val.comp F.continuous
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, h1⟩
private theorem rXO (s : I) :
    (d1g (0, s) : ℝ) = max 0 (2 * (s : ℝ) - 1) := by
  simp [d1g, gg1]
private theorem adxU (s : I) : d1g (1, s) = 1 :=
  Subtype.ext (by simp [d1g, gg1])
private theorem adxV (t : I) : d1g (t, 1) = 1 :=
  Subtype.ext (by simp [d1g, gg1]; ring)
private theorem rXP (t s : I) :
    (ek0 (t, s) : ℝ) = min (2 * (s : ℝ)) 1 := by
  simp [ek0, g1T]
private theorem adxW (t : I) : ek0 (t, 0) = 0 :=
  Subtype.ext (by simp [ek0, g1T])
private theorem adxX (t : I) : ek0 (t, 1) = 1 :=
  Subtype.ext (by simp [ek0, g1T])
private theorem adxY {s : I}
    (hs : (s : ℝ) ≤ 1 / 2) : d1g (0, s) = 0 :=
  Subtype.ext <| by
    rw [rXO, max_eq_left (by linarith)]; rfl
private theorem adxZ
    {s : I} (hs : 1 / 2 ≤ (s : ℝ)) :
    d1g (0, s) =
      ⟨2 * (s : ℝ) - 1,
        unitInterval.two_mul_sub_one_mem_iff.2 ⟨hs, s.2.2⟩⟩ :=
  Subtype.ext <| by
    rw [rXO, max_eq_right (by linarith)]
private theorem rXQ {t s : I} (hs : (s : ℝ) ≤ 1 / 2) :
    ek0 (t, s) =
      ⟨2 * (s : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ :=
  Subtype.ext <| by rw [rXP, min_eq_left (by linarith)]
private theorem rXR {t s : I}
    (hs : 1 / 2 ≤ (s : ℝ)) : ek0 (t, s) = 1 :=
  Subtype.ext <| by
    rw [rXP, min_eq_right (by linarith)]; rfl
end adxM
theorem toPath_homotopic_of_joinedIn_pathHomotopyTrivial
    {U : Set X} (fz0 : dvU U) {α β : aqH x₀}
    (heq : endpoint α = endpoint β) (hAB : JoinedIn (endpoint (x₀ := x₀) ⁻¹' U) α β) :
    Path.Homotopic (α.toPath.cast rfl heq.symm) β.toPath := by
  obtain ⟨F, rXS⟩ := hAB
  set v : X := endpoint β with eFu
  have rXT := adxT F
  have rXU : (F (0 : I)).1 = α.1 := congrArg Subtype.val F.source
  have i7S : (F (1 : I)).1 = β.1 := congrArg Subtype.val F.target
  have hv : v ∈ U := by simpa [v, eFu, rXA, i7S] using rXS 1
  let L : Path v v :=
    { toFun := fun t ↦ (F t).1 1
      continuous_toFun := by
        simpa using! rXT.comp (continuous_id.prodMk (continuous_const (y := (1 : I))))
      source' := by rw [rXU]; exact heq
      target' := by rw [i7S]; rfl }
  have adx0 : L.Homotopic (Path.refl v) :=
    fz0.apply L (Path.refl v) (by rintro _ ⟨t, rfl⟩; exact rXS t) (by
      rintro _ ⟨_, rfl⟩; simpa using! hv)
  let α' : Path x₀ v := α.toPath.cast rfl heq.symm
  let gg2 : I × I → X := fun ts ↦ (F (d1g ts)).1 (ek0 ts)
  have kyI : ∀ ts : I × I, gg2 ts = (F (d1g ts)).1 (ek0 ts) :=
    fun _ ↦ rfl
  have nt1 : Ql gg2 :=
    rXT.comp (adxQ.prodMk adxR)
  have nt2 : ∀ s : I, gg2 (0, s) = (α'.trans L) s := fun s ↦ by
    rw [kyI, Path.trans_apply]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [dif_pos hs, adxY hs,
        rXQ hs, rXU]; rfl
    · rw [dif_neg hs,
        adxZ (not_le.mp hs).le,
        rXR (not_le.mp hs).le]; rfl
  have nt3 : ∀ s : I, gg2 (1, s) = (β.toPath.trans (Path.refl v)) s := fun s ↦ by
    rw [kyI, Path.trans_apply, adxU]
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · rw [dif_pos hs, rXQ hs, i7S]; rfl
    · rw [dif_neg hs, rXR (not_le.mp hs).le, i7S]; rfl
  have adx1 : ∀ t : I, gg2 (t, 0) = x₀ := fun t ↦ by
    rw [kyI, adxW]
    exact (F (d1g (t, 0))).2
  have adx2 : ∀ t : I, gg2 (t, 1) = v := fun t ↦ by
    rw [kyI, adxV, adxX, i7S]; rfl
  exact (Path.Homotopic.kyJ adx0).symm.trans
    ((Path.adx3 gg2 nt1 nt2 nt3 adx1 adx2).trans
      (Path.Homotopic.trans_refl β.toPath))
theorem rXV {U : Set X} {y : X} (hy : y ∈ U)
    {p q : Path x₀ y} (h : Path.Homotopic p q) :
    pathComponentIn (endpoint (x₀ := x₀) ⁻¹' U) (bBE p) =
      pathComponentIn (endpoint (x₀ := x₀) ⁻¹' U) (bBE q) :=
  pathComponentIn_congr (ntR x₀ hy h).symm
end aqH
end Poincare.Topology
end
section
open CategoryTheory Limits
open scoped Simplicial Topology unitInterval
universe w v u
namespace Poincare.Topology
theorem adST
    {N X : Type*} [Jh N] [Qb X] {x : X}
    (i : N) (p q : GenLoop N X x) :
    ∃ H : ContinuousMap.Homotopy p.val (GenLoop.transAt i p q).val,
      ∃ K : ContinuousMap.Homotopy (GenLoop.const : GenLoop N X x).val q.val,
        ∀ (t : unitInterval) (u : I^N), u ∈ Cube.boundary N →
          H (t, u) = K (t, u) := by
  let r := GenLoop.transAt i p q
  let half : unitInterval → unitInterval := fun t =>
    ⟨(1 + (t : ℝ)) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩
  have hcont : Continuous half := by unfold half; fun_prop
  have hone : half 1 = 1 := by apply Subtype.ext; norm_num [half]
  have hstart (u : I^N) : r (Function.update u i (half 0 * u i)) = p u := by
    have hle : ((half 0 * u i : unitInterval) : ℝ) ≤ 1 / 2 := by
      change ((1 + (0 : ℝ)) / 2) * (u i : ℝ) ≤ 1 / 2
      linarith [(u i).property.2]
    have jg : (2 : ℝ) * ((half 0 * u i : unitInterval) : ℝ) = (u i : ℝ) := by
      change 2 * (((1 + (0 : ℝ)) / 2) * (u i : ℝ)) = (u i : ℝ)
      ring
    have bqd : Set.projIcc 0 1 zero_le_one
        (2 * ((half 0 * u i : unitInterval) : ℝ)) = u i := by
      rw [jg, Set.projIcc_val]
    simp only [r, GenLoop.transAt, GenLoop.coe_copy, Function.update_self]
    rw [if_pos hle, bqd]
    simp only [Function.update_idem, Function.update_eq_self]
  have htrace (u : I^N) (t : unitInterval) :
      r (Function.update u i (half t)) = q (Function.update u i t) := by
    simp only [r, GenLoop.transAt, GenLoop.coe_copy, Function.update_self]
    split_ifs with hle
    · have ht : t = 0 := by
        apply Subtype.ext
        change (1 + (t : ℝ)) / 2 ≤ 1 / 2 at hle
        change (t : ℝ) = 0
        linarith [t.property.1]
      subst t
      have bqd : Set.projIcc 0 1 zero_le_one (2 * (half 0 : ℝ)) =
          (1 : unitInterval) := by norm_num [half]
      rw [bqd]
      exact (GenLoop.boundary p _ ⟨i, Or.inr (by simp)⟩).trans
        (GenLoop.boundary q _ ⟨i, Or.inl (by simp)⟩).symm
    · have jg : (2 : ℝ) * (half t : ℝ) - 1 = (t : ℝ) := by
        change 2 * ((1 + (t : ℝ)) / 2) - 1 = (t : ℝ)
        ring
      have bqd : Set.projIcc 0 1 zero_le_one (2 * (half t : ℝ) - 1) = t := by
        rw [jg, Set.projIcc_val]
      rw [bqd, Function.update_idem]
  let H : ContinuousMap.Homotopy p.val r.val := {
    toFun := fun z => r (Function.update z.2 i (half z.1 * z.2 i))
    continuous_toFun := r.val.continuous.comp
      (continuous_snd.update i ((hcont.comp continuous_fst).mul
        ((continuous_apply i).comp continuous_snd)))
    map_zero_left := hstart
    map_one_left := fun u => by
      simp only [hone, one_mul, Function.update_eq_self]
      rfl
  }
  let K : ContinuousMap.Homotopy (GenLoop.const : GenLoop N X x).val q.val := {
    toFun := fun z => q (Function.update z.2 i (z.1 * z.2 i))
    continuous_toFun := q.val.continuous.comp
      (continuous_snd.update i (continuous_fst.mul
        ((continuous_apply i).comp continuous_snd)))
    map_zero_left := fun u => by
      simp only [zero_mul]
      exact GenLoop.boundary q _ ⟨i, Or.inl (by simp)⟩
    map_one_left := fun u => by
      simp only [one_mul, Function.update_eq_self]
      rfl
  }
  refine ⟨H, K, ?_⟩
  rintro t u ⟨j, hj⟩
  change r (Function.update u i (half t * u i)) = q (Function.update u i (t * u i))
  by_cases hji : j = i
  · subst j
    rcases hj with hj | hj
    · rw [hj, mul_zero, mul_zero]
      exact (GenLoop.boundary r _ ⟨i, Or.inl (by simp)⟩).trans
        (GenLoop.boundary q _ ⟨i, Or.inl (by simp)⟩).symm
    · rw [hj, mul_one, mul_one]
      exact htrace u t
  · exact (GenLoop.boundary r _ ⟨j, by simpa only [Function.update_of_ne hji] using hj⟩).trans
      (GenLoop.boundary q _ ⟨j, by simpa only [Function.update_of_ne hji] using hj⟩).symm
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [CategoryWithHomology C]
theorem adSU (R : C)
    {A X : TopCat.{w}} {f g p q : A ⟶ X}
    (H : TopCat.Homotopy f g) (K : TopCat.Homotopy p q) {n : ℕ}
    (s : (TopCat.toSSet.obj A) _⦋n + 1⦌) (x : X)
    (hf : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map f).app _ s) =
        aPm X n x)
    (hg : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map g).app _ s) =
        aPm X n x)
    (hp : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map p).app _ s) =
        aPm X n x)
    (hq : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i ((TopCat.toSSet.map q).app _ s) =
        aPm X n x)
    (fq : ∀ (i : Fin (n + 2)) (t : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))),
      H (t, A.toSSetObjEquiv _ ((TopCat.toSSet.obj A).δ i s) z) =
        K (t, A.toSSetObjEquiv _ ((TopCat.toSSet.obj A).δ i s) z)) :
    bRy R X ((TopCat.toSSet.map f).app _ s) x hf -
      bRy R X ((TopCat.toSSet.map g).app _ s) x hg =
    bRy R X ((TopCat.toSSet.map p).app _ s) x hp -
      bRy R X ((TopCat.toSSet.map q).app _ s) x hq := by
  let Y := TopCat.toSSet.obj X
  let b := (TopCat.toSSet.obj A).ιChainComplex s ≫
      (H.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2) -
    (TopCat.toSSet.obj A).ιChainComplex s ≫
      (K.toSSet.toSimplicialObjectHomotopy.sSetChainComplexMap R).hom (n + 1) (n + 2)
  have hb := fAu R
    H.toSSet.toSimplicialObjectHomotopy K.toSSet.toSimplicialObjectHomotopy s
    (fun i j => fAv H K
      ((TopCat.toSSet.obj A).δ i s) (fq i) j)
  let L (a : A ⟶ X) (ha : ∀ i : Fin (n + 2),
      Y.δ i ((TopCat.toSSet.map a).app _ s) = aPm X n x) :=
    (Y.chainComplex R).liftCycles
      (Y.ιChainComplex ((TopCat.toSSet.map a).app _ s) -
        Y.ιChainComplex (aPm X (n + 1) x)) n (by simp)
      (r5J R X _ x ha)
  have hlift : (L f hf - L g hg) - (L p hp - L q hq) =
      b ≫ (Y.chainComplex R).toCycles (n + 2) (n + 1) := by
    apply (cancel_mono ((Y.chainComplex R).iCycles (n + 1))).mp
    simp only [L, Preadditive.sub_comp, HomologicalComplex.liftCycles_i,
      Category.assoc, HomologicalComplex.toCycles_i]
    rw [hb]
    abel
  change L f hf ≫ (Y.chainComplex R).homologyπ (n + 1) -
      L g hg ≫ (Y.chainComplex R).homologyπ (n + 1) =
    L p hp ≫ (Y.chainComplex R).homologyπ (n + 1) -
      L q hq ≫ (Y.chainComplex R).homologyπ (n + 1)
  apply sub_eq_zero.mp
  simp only [← Preadditive.sub_comp]
  rw [hlift, Category.assoc, HomologicalComplex.toCycles_comp_homologyπ, comp_zero]
theorem adSV (R : C) (X : TopCat.{w})
    {n : ℕ} {x : X} (i : Fin (n + 1)) (p q : GenLoop (Fin (n + 1)) X x) :
    b34 R X (GenLoop.transAt i p q) =
      b34 R X p + b34 R X q := by
  obtain ⟨H, K, htrace⟩ := adST i p q
  let r := GenLoop.transAt i p q
  let D : TopCat.{w} := SimplexCategory.toTop.obj ⦋n + 1⦌
  let s : (TopCat.toSSet.obj D) _⦋n + 1⦌ := ⟨𝟙 D⟩
  let e := Classical.choose (cFz (n + 1))
  let eD : C(D, I^(Fin (n + 1))) :=
    ⟨fun z => e z.down, e.continuous.comp Homeomorph.ulift.continuous⟩
  let lift (a : GenLoop (Fin (n + 1)) X x) : D ⟶ X := (bzB X a).down
  let H' : TopCat.Homotopy (lift p) (lift r) := H.compContinuousMap eD
  let K' : TopCat.Homotopy (lift GenLoop.const) (lift q) := K.compContinuousMap eD
  have himage (a : GenLoop (Fin (n + 1)) X x) :
      (TopCat.toSSet.map (lift a)).app _ s = bzB X a :=
    ULift.ext _ _ (Category.id_comp (lift a))
  have fq (j : Fin (n + 2)) (time : unitInterval)
      (z : stdSimplex ℝ (Fin (n + 1))) :
      H' (time, D.toSSetObjEquiv _ ((TopCat.toSSet.obj D).δ j s) z) =
        K' (time, D.toSSetObjEquiv _ ((TopCat.toSSet.obj D).δ j s) z) := by
    change H (time, e (stdSimplex.map j.succAbove z)) =
      K (time, e (stdSimplex.map j.succAbove z))
    apply htrace time
    apply (Classical.choose_spec (cFz (n + 1)) _).mp
    refine ⟨j, ?_⟩
    change FunOnFinite.linearMap ℝ ℝ j.succAbove (z : Fin (n + 1) → ℝ) j = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  have ctp := adSU R H' K' s x
    (fun j => by rw [himage]; exact cFA X p j)
    (fun j => by rw [himage]; exact cFA X r j)
    (fun j => by rw [himage]; exact cFA X GenLoop.const j)
    (fun j => by rw [himage]; exact cFA X q j) fq
  have hdiff : b34 R X p - b34 R X r =
      -b34 R X q := by
    simpa only [himage, fAs, ghM,
      b34, zero_sub] using ctp
  simpa only [sub_sub_cancel, sub_neg_eq_add] using
    congrArg (fun z => b34 R X p - z) hdiff
theorem adSW (R : C) (X : TopCat.{w})
    (n : ℕ) (x : X) (a b : HomotopyGroup.Pi (n + 1) X x) :
    bX4 R X n x (a * b) =
      bX4 R X n x a +
        bX4 R X n x b := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  let p' : HomotopyGroup.Pi (n + 1) X x := ⟦p⟧
  let q' : HomotopyGroup.Pi (n + 1) X x := ⟦q⟧
  change bX4 R X n x (p' * q') =
    bX4 R X n x p' +
      bX4 R X n x q'
  have hmul : p' * q' =
      (⟦GenLoop.transAt (0 : Fin (n + 1)) q p⟧ : HomotopyGroup.Pi (n + 1) X x) := by
    dsimp [p', q']
    exact HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
  rw [hmul]
  simp only [p', q', fAt,
    adSV]
  exact add_comm _ _
noncomputable def r5H (R : C) (X : TopCat.{w})
    (n : ℕ) (x : X) :
    HomotopyGroup.Pi (n + 1) X x →*
      Multiplicative (R ⟶ (TopCat.toSSet.obj X).homology R (n + 1)) where
  toFun a := Multiplicative.ofAdd (bX4 R X n x a)
  map_one' := congrArg Multiplicative.ofAdd (g2R R X n x)
  map_mul' a b :=
    congrArg Multiplicative.ofAdd (adSW R X n x a b)
end Poincare.Topology
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qb M]
  [Qf lQ M] [Qn (𝓡 3) ∞ M]
theorem adRZ (C : ℝ × (M × M) → M)
    (t : ℝ) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z)) :
    Qg (𝓡 2) (𝓡 3) 1
      (fun w => C (t, p, γ.extension (aCW w))) b84 := by
  intro w hw
  have hw0 : w ≠ 0 := by
    intro h
    have hpos := hw.1
    norm_num [h] at hpos
  let z : q9 := ⟨aCW w, dj2 hw0⟩
  have hγ : Qq (𝓡 2) (𝓡 3) 1 (γ.extension ∘ aCW) w :=
    (eIM γ w hw).contMDiffAt (fEm.mem_nhds hw)
  exact ((hC z).comp_of_eq
    (contMDiffAt_const.prodMk (contMDiffAt_const.prodMk hγ)) (by
      change (t, p, γ.extension z.val) = (t, p, γ z)
      rw [γ.boundary])).contMDiffWithinAt
noncomputable def dLa (C : ℝ × (M × M) → M)
    (t : ℝ) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z)) :
    yW (M := M) :=
  eIL (fun w => C (t, p, γ.extension (aCW w)))
    (adRZ C t p γ hC)
theorem g2J (C : ℝ × (M × M) → M)
    (t : ℝ) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z))
    (z : q9) : dLa C t p γ hC z = C (t, p, γ z) := by
  change C (t, p, γ.extension (aCW z.val)) = _
  rw [cYc z.property, γ.boundary]
theorem adR0 (C : ℝ × (M × M) → M)
    (t : ℝ) (p : M) (γ : yW (M := M)) (z : q9)
    (hC : Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
      (t, p, γ z)) :
    mfderiv (𝓡 2) (𝓡 3)
        (fun w => C (t, p, γ.extension (aCW w))) z.val
        (bdp z) =
      mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, p, γ z)
        (0, 0, mfderiv (𝓡 2) (𝓡 3) γ.extension z.val (bdp z)) := by
  have hγ : Qz (𝓡 2) (𝓡 3)
      (γ.extension ∘ aCW) z.val :=
    (dxP (eIM γ) z).mdifferentiableAt
      one_ne_zero
  have anc : Qz (𝓡 2)
      (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3)))
      (fun w => (t, p, γ.extension (aCW w))) z.val :=
    mdifferentiableAt_const.prodMk (mdifferentiableAt_const.prodMk hγ)
  have heq : (t, p, γ.extension (aCW z.val)) = (t, p, γ z) := by
    rw [cYc z.property, γ.boundary]
  have hchain := mfderiv_comp_apply_of_eq z.val (hC.mdifferentiableAt one_ne_zero)
    anc heq (bdp z)
  erw [mfderiv_prodMk mdifferentiableAt_const (mdifferentiableAt_const.prodMk hγ),
    mfderiv_prodMk mdifferentiableAt_const hγ] at hchain
  simp only [mfderiv_const] at hchain
  change mfderiv (𝓡 2) (𝓡 3)
      (fun w => C (t, p, γ.extension (aCW w))) z.val
      (bdp z) =
    mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, p, γ z)
      (0, 0, mfderiv (𝓡 2) (𝓡 3) (γ.extension ∘ aCW) z.val
        (bdp z)) at hchain
  erw [gnc γ z] at hchain
  exact hchain
theorem adRK (C : ℝ × (M × M) → M)
    (t : ℝ) (p : M) (γ : yW (M := M))
    (hC : ∀ z : q9,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, p, γ z))
    (z : q9) :
    aSw (dLa C t p γ hC) z =
      tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        ⟨(t, p, γ z), (0, 0, (aSw γ z).2)⟩ := by
  apply TotalSpace.ext
  · exact g2J C t p γ hC z
  · apply heq_of_eq
    exact adR0 C t p γ z (hC z)
end PoincareMT.LoopSpace
end
section
open Set Metric Topology
open scoped unitInterval
namespace PoincareMT.LoopSpace
theorem adRG
    {S X : Type*} [Qb S] [T2Space S] [Qb X]
    (n : ℕ) (q : C((Fin (n + 1) → I), S))
    (hq : Function.Surjective q)
    (aiS : ∀ a b, q a = q b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (x : X) (hpi : Subsingleton (HomotopyGroup.Pi (n + 1) X x))
    (f : C(S, X)) (p : Path (f (q (fun _ => 0))) x) :
    f.Homotopic (ContinuousMap.const S x) := by
  let a : Fin (n + 1) → I := fun _ => 0
  have ha : a ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  let h : C(I × Cube.boundary (Fin (n + 1)), X) :=
    ⟨fun z => p z.1, p.continuous.comp continuous_fst⟩
  have h0 (z : Cube.boundary (Fin (n + 1))) : h (0, z) = (f.comp q) z := by
    change p 0 = f (q z)
    rw [p.source]
    exact congrArg f ((aiS a z).mpr (Or.inr ⟨ha, z.property⟩))
  obtain ⟨H, hH⟩ := Poincare.Topology.r5q
    n x hpi (f.comp q) h h0 (fun _ => p.target)
  let Q : C(I × (Fin (n + 1) → I), I × S) :=
    ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := by
    apply IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨t, s⟩
    obtain ⟨z, rfl⟩ := hq s
    exact ⟨(t, z), rfl⟩
  have xg : Function.FactorsThrough H.toContinuousMap Q := by
    rintro ⟨t, b⟩ ⟨s, c⟩ heq
    have ht : t = s := congrArg Prod.fst heq
    have hbc : q b = q c := congrArg Prod.snd heq
    subst s
    rcases (aiS b c).mp hbc with rfl | ⟨hb, hc⟩
    · rfl
    · exact (hH t ⟨b, hb⟩).trans (hH t ⟨c, hc⟩).symm
  let F := hQ.lift H.toContinuousMap xg
  have hF (t : I) (b : Fin (n + 1) → I) : F (t, q b) = H (t, b) :=
    ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap xg) (t, b)
  refine ⟨{ toContinuousMap := F, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro s
    obtain ⟨b, rfl⟩ := hq s
    exact (hF 0 b).trans (H.apply_zero b)
  · intro s
    obtain ⟨b, rfl⟩ := hq s
    exact (hF 1 b).trans (H.apply_one b)
theorem adRE
    {X : Type*} [Qb X] [PathConnectedSpace X]
    (n : ℕ) (x : X) (hpi : Subsingleton (HomotopyGroup.Pi (n + 1) X x))
    (f : C(sphere (0 : Qa ℝ (Fin (n + 2))) 1, X)) :
    f.Homotopic (ContinuousMap.const _ x) := by
  obtain ⟨q, hq, aiS⟩ := Poincare.Topology.e67
    (N := Fin (n + 1)) (ι := Fin (n + 2)) (by simp)
  exact adRG n q hq.surjective aiS x hpi f
    (PathConnectedSpace.somePath _ _)
end PoincareMT.LoopSpace
end
section
open CategoryTheory Limits
open scoped Simplicial
universe w v u
namespace Poincare.Topology
theorem adS0
    {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    [CategoryWithHomology C] (R : C) (X : TopCat.{w}) (x : X) {n : ℕ}
    (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (H : ∀ s, ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (X.toSSetObjEquiv _ (r s)))
    (K : ∀ s : (TopCat.toSSet.obj X) _⦋n⦌,
      ContinuousMap.Homotopy (X.toSSetObjEquiv _ s) (ContinuousMap.const _ x))
    (n8 : ∀ s (i : Fin (n + 2)),
      (TopCat.toSSet.obj X).δ i (r s) = aPm X n x)
    (htrace : ∀ s (i : Fin (n + 2)) (t : unitInterval) (a : stdSimplex ℝ (Fin (n + 1))),
      H s (t, stdSimplex.map i.succAbove a) = K ((TopCat.toSSet.obj X).δ i s) (t, a))
    {A : C} (z : A ⟶ ((TopCat.toSSet.obj X).chainComplex R).X (n + 1))
    (hz : z ≫ ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n = 0) :
    ((TopCat.toSSet.obj X).chainComplex R).liftCycles z n (by simp) hz ≫
        ((TopCat.toSSet.obj X).chainComplex R).homologyπ (n + 1) =
      z ≫ _root_.CategoryTheory.Limits.Sigma.desc (fun s => bRy R X (r s) x (n8 s)) := by
  let Y := TopCat.toSSet.obj X
  let Cx := Y.chainComplex R
  let f : Y ⟶ Y := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const X x))
  let U : Cx ⟶ Cx := SSet.chainComplexMap f R
  let T := kAA R X r
  let L := Cx.liftCycles z n (by simp) hz
  let d (s : Y _⦋n + 1⦌) : R ⟶ Cx.cycles (n + 1) :=
    Cx.liftCycles (Y.ιChainComplex (r s) -
      Y.ιChainComplex (aPm X (n + 1) x)) n (by simp)
      (r5J R X (r s) x (n8 s))
  let D : Cx.X (n + 1) ⟶ Cx.cycles (n + 1) := _root_.CategoryTheory.Limits.Sigma.desc d
  have r5X (s : Y _⦋n + 1⦌) : Y.ιChainComplex s ≫ D = d s :=
    Sigma.ι_desc d s
  have adTo (s : Y _⦋n + 1⦌) : Y.ιChainComplex s ≫ T = Y.ιChainComplex (r s) :=
    Sigma.ι_desc (fun a => Y.ιChainComplex (r a)) s
  have hconst (s : Y _⦋n + 1⦌) : f.app _ s = aPm X (n + 1) x := by
    apply (X.toSSetObjEquiv _).injective
    ext a
    rfl
  have hD : D ≫ Cx.iCycles (n + 1) = T - U.f (n + 1) := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [← Category.assoc, r5X, Preadditive.comp_sub, adTo]
    simp only [d, HomologicalComplex.liftCycles_i, U,
      SSet.ι_chainComplexMap_f, hconst]
  have hDπ : D ≫ Cx.homologyπ (n + 1) =
      _root_.CategoryTheory.Limits.Sigma.desc (fun s => bRy R X (r s) x (n8 s)) := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [← Category.assoc, r5X]
    exact (Sigma.ι_desc
      (fun a => bRy R X (r a) x (n8 a)) s).symm
  let K' (s : Y _⦋n⦌) := (K s).cast rfl
    (show ContinuousMap.const _ x = X.toSSetObjEquiv _ (aPm X n x) by
      simp only [aPm, Equiv.apply_symm_apply])
  let B := z ≫ g22 R X r H
  have hB : z - z ≫ T = B ≫ Cx.d (n + 2) (n + 1) :=
    adTn R X r
      (fun _ => aPm X n x) H K' htrace z hz
  have hL : L - z ≫ D = B ≫ Cx.toCycles (n + 2) (n + 1) +
      L ≫ HomologicalComplex.cyclesMap U (n + 1) := by
    apply (cancel_mono (Cx.iCycles (n + 1))).mp
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, hD,
      Preadditive.comp_sub, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.toCycles_i, L, HomologicalComplex.liftCycles_i,
      HomologicalComplex.liftCycles_i_assoc]
    rw [← hB]
    abel
  have hzero : HomologicalComplex.homologyMap U (n + 1) = 0 :=
    adTq R X X n x
  have alR : L ≫ Cx.homologyπ (n + 1) -
      (z ≫ D) ≫ Cx.homologyπ (n + 1) = 0 := by
    rw [← Preadditive.sub_comp, hL, Preadditive.add_comp, Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ, comp_zero, zero_add,
      Category.assoc, ← HomologicalComplex.homologyπ_naturality]
    simp only [hzero, comp_zero]
  change L ≫ Cx.homologyπ (n + 1) = _
  rw [← hDπ, ← Category.assoc]
  exact sub_eq_zero.mp alR
end Poincare.Topology
end
section
open CategoryTheory Set Topology
open scoped Simplicial unitInterval
universe w
namespace Poincare.Topology
theorem fAx (n : ℕ) (i : Fin (n + 2)) :
    range (stdSimplex.map (S := ℝ) i.succAbove) =
      Set.ofPred (fun y : stdSimplex ℝ (Fin (n + 2)) => y i = 0) := by
  classical
  have hzero (z : stdSimplex ℝ (Fin (n + 1))) :
      stdSimplex.map i.succAbove z i = 0 := by
    change FunOnFinite.linearMap ℝ ℝ i.succAbove z i = 0
    simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact hzero z
  · intro hy
    change y i = 0 at hy
    have hsum : ∑ j : Fin (n + 1), y (i.succAbove j) = 1 := by
      have hs := Fin.sum_univ_succAbove (fun j => y j) i
      simpa only [stdSimplex.sum_eq_one, hy, zero_add] using hs.symm
    let z : stdSimplex ℝ (Fin (n + 1)) :=
      ⟨fun j => y (i.succAbove j), fun j => y.property.1 _, hsum⟩
    refine ⟨z, ?_⟩
    apply stdSimplex.ext
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · exact (hzero z).trans hy.symm
    · change FunOnFinite.linearMap ℝ ℝ i.succAbove z (i.succAbove k) = y _
      rw [FunOnFinite.linearMap_apply_apply]
      have hfilter : Finset.univ.filter (fun j => i.succAbove j = i.succAbove k) = {k} := by
        ext j
        simp
      rw [hfilter, Finset.sum_singleton]
      rfl
theorem adTc (X : TopCat.{w}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X) :
    (∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i s = aPm X n x) ↔
      ∀ y : stdSimplex ℝ (Fin (n + 2)), (∃ i, y i = 0) → X.toSSetObjEquiv _ s y = x := by
  constructor
  · intro n8 y hy
    obtain ⟨i, hi⟩ := hy
    have hy' : y ∈ range (stdSimplex.map (S := ℝ) i.succAbove) := by
      rw [fAx]
      exact hi
    obtain ⟨z, rfl⟩ := hy'
    have h := congrArg (fun u => X.toSSetObjEquiv (Opposite.op ⦋n⦌) u z) (n8 i)
    simpa only [TopCat.toSSetObjEquiv_δ_apply, aPm,
      Equiv.apply_symm_apply, ContinuousMap.const_apply] using h
  · intro fq i
    apply (X.toSSetObjEquiv _).injective
    ext z
    simp only [TopCat.toSSetObjEquiv_δ_apply, aPm,
      Equiv.apply_symm_apply, ContinuousMap.const_apply]
    apply fq _
    refine ⟨i, ?_⟩
    have hz : stdSimplex.map i.succAbove z ∈ range (stdSimplex.map (S := ℝ) i.succAbove) :=
      mem_range_self z
    rw [fAx] at hz
    exact hz
theorem adSY (X : TopCat.{w}) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X)
    (n8 : ∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i s = aPm X n x) :
    ∃ p : GenLoop (Fin (n + 1)) X x, bzB X p = s := by
  let e := Classical.choose (cFz (n + 1))
  have he (z : stdSimplex ℝ (Fin (n + 2))) :
      (∃ i, z i = 0) ↔ e z ∈ Cube.boundary (Fin (n + 1)) :=
    Classical.choose_spec (cFz (n + 1)) z
  let p : GenLoop (Fin (n + 1)) X x :=
    ⟨(X.toSSetObjEquiv _ s).comp ⟨e.symm, e.symm.continuous⟩, fun z hz => by
      apply (adTc X n s x).mp n8
      apply (he (e.symm z)).mpr
      simpa only [e.apply_symm_apply] using hz⟩
  refine ⟨p, ?_⟩
  apply (X.toSSetObjEquiv _).injective
  ext z
  simp only [bzB, Equiv.apply_symm_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  change X.toSSetObjEquiv _ s (e.symm (e z)) = X.toSSetObjEquiv _ s z
  exact congrArg (X.toSSetObjEquiv _ s) (e.symm_apply_apply z)
theorem yve (n : ℕ) {Q X : Type*}
    [Qb Q] [Qb X]
    (q : C(I^(Fin (n + 1)), Q)) (hq : IsQuotientMap q)
    (abD : ∀ z w, q z = q w ↔ z = w ∨
      (z ∈ Cube.boundary (Fin (n + 1)) ∧ w ∈ Cube.boundary (Fin (n + 1))))
    {x : X} (p : GenLoop (Fin (n + 1)) X x) :
    ∃ f : C(Q, X), f.comp q = p.val ∧ f (q (fun _ => 0)) = x := by
  have hp : Function.FactorsThrough p.val q := by
    intro z w hzw
    rcases (abD z w).mp hzw with hzw | ⟨hz, hw⟩
    · exact congrArg p hzw
    · exact (GenLoop.boundary p z hz).trans (GenLoop.boundary p w hw).symm
  let f := hq.lift p.val hp
  have hcomp : f.comp q = p.val := hq.lift_comp p.val hp
  refine ⟨f, hcomp, ?_⟩
  exact (ContinuousMap.congr_fun hcomp (fun _ => 0)).trans
    (GenLoop.boundary p (fun _ => 0) ⟨0, Or.inl rfl⟩)
end Poincare.Topology
end
section
universe u
namespace Poincare.Topology
theorem adSK {X : Type u} [Qb X]
    (n : Nat)
    (q : C((Fin (n + 1) -> unitInterval), stdSimplex Real (Fin (n + 2))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 1), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 1)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 1), if j < k then 1 - (t k : Real) else 1)
    (F : C(stdSimplex Real (Fin (n + 3)), X)) (x : X)
    (hF : forall j : Fin (n + 3), Ne j 0 -> Ne j 1 -> Ne j 2 ->
      forall z : stdSimplex Real (Fin (n + 2)), F (stdSimplex.map j.succAbove z) = x)
    (f g : GenLoop (Fin (n + 1)) X x)
    (hf : f.val = (F.comp (ContinuousMap.mk
      (stdSimplex.map (2 : Fin (n + 3)).succAbove) (stdSimplex.continuous_map _))).comp q)
    (hg : g.val = (F.comp (ContinuousMap.mk
      (stdSimplex.map (0 : Fin (n + 3)).succAbove) (stdSimplex.continuous_map _))).comp q) :
    ContinuousMap.HomotopicRel
      ((F.comp (ContinuousMap.mk (stdSimplex.map (1 : Fin (n + 3)).succAbove)
        (stdSimplex.continuous_map _))).comp q)
      (GenLoop.transAt (0 : Fin (n + 1)) f g).val
      (Cube.boundary (Fin (n + 1))) := by
  obtain ⟨w, hw0, hw1, hw2, hws⟩ := adS6 n
  obtain ⟨H⟩ := adS7 n w hw0 hw1 hw2 hws F x hF
  have yP : (F.comp w).comp q = (GenLoop.transAt (0 : Fin (n + 1)) f g).val := by
    ext z
    change F (w (q z)) = if (z 0 : Real) ≤ 1 / 2
      then f (Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * (z 0 : Real))))
      else g (Function.update z 0 (Set.projIcc 0 1 zero_le_one (2 * (z 0 : Real) - 1)))
    split_ifs with hz
    · have ha : 2 * (z 0 : Real) ∈ unitInterval :=
        (unitInterval.mul_pos_mem_iff zero_lt_two).mpr ⟨(z 0).property.1, hz⟩
      let a : unitInterval := ⟨2 * (z 0 : Real), ha⟩
      have hw := adS8 n q hq0 hqs w hw0 hw1 hw2 hws
        (z 0) a (Fin.tail z) rfl
      rw [Fin.cons_self_tail] at hw
      rw [hw, Set.projIcc_of_mem zero_le_one ha]
      have hu : Function.update z 0 a = Fin.cons a (Fin.tail z) := by
        rw [← Fin.cons_self_tail z, Fin.update_cons_zero]
        rfl
      change F (stdSimplex.map (2 : Fin (n + 3)).succAbove (q (Fin.cons a (Fin.tail z)))) =
        f (Function.update z 0 a)
      rw [hu]
      change _ = f.val _
      rw [hf]
      rfl
    · have ha : 2 * (z 0 : Real) - 1 ∈ unitInterval :=
        unitInterval.two_mul_sub_one_mem_iff.mpr ⟨(lt_of_not_ge hz).le, (z 0).property.2⟩
      let a : unitInterval := ⟨2 * (z 0 : Real) - 1, ha⟩
      have hw := adS9 n q hq0 hqs w hw0 hw1 hw2 hws
        (z 0) a (Fin.tail z) rfl
      rw [Fin.cons_self_tail] at hw
      rw [hw, Set.projIcc_of_mem zero_le_one ha]
      have hu : Function.update z 0 a = Fin.cons a (Fin.tail z) := by
        rw [← Fin.cons_self_tail z, Fin.update_cons_zero]
        rfl
      change F (stdSimplex.map (0 : Fin (n + 3)).succAbove (q (Fin.cons a (Fin.tail z)))) =
        g (Function.update z 0 a)
      rw [hu]
      change _ = g.val _
      rw [hg]
      rfl
  rw [← yP]
  exact ⟨{
    toHomotopy := H.toHomotopy.compContinuousMap q
    prop' := fun s z hz => H.eq_fst s
      ((i81 (n + 1) q hq0 hqs z).mpr hz) }⟩
end Poincare.Topology
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace Filter Classical
open scoped Manifold ContDiff Topology
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
private theorem z3g
    (U V : Opens E3) (D : Qo (𝓡 3) (𝓡 3) U V ∞) :
    ∃ e : Qd E3 E3,
      e.source = U ∧ e.target = V ∧
      Qg (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      (∀ x : U, e x = (D x : E3)) ∧
      ∀ y : V, e.symm y = (D.symm y : E3) := by
  let f : E3 → E3 := fun x => if hx : x ∈ U then D ⟨x, hx⟩ else 0
  let g : E3 → E3 := fun y => if hy : y ∈ V then D.symm ⟨y, hy⟩ else 0
  have hf (x : U) : f x = (D x : E3) := dif_pos x.property
  have hg (y : V) : g y = (D.symm y : E3) := dif_pos y.property
  have hfs : Qg (𝓡 3) (𝓡 3) ∞ f U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp
    rw [show (fun y : U => f y) = (fun y => (D y : E3)) from funext hf]
    exact (contMDiff_subtype_val.comp D.contMDiff).contMDiffAt
  have hgs : Qg (𝓡 3) (𝓡 3) ∞ g V := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : V))).mp
    rw [show (fun x : V => g x) = (fun x => (D.symm x : E3)) from funext hg]
    exact (contMDiff_subtype_val.comp D.symm.contMDiff).contMDiffAt
  let e : Qd E3 E3 := {
    toFun := f
    invFun := g
    source := U
    target := V
    map_source' := fun x hx => (hf ⟨x, hx⟩).symm ▸ (D ⟨x, hx⟩).property
    map_target' := fun y hy => (hg ⟨y, hy⟩).symm ▸ (D.symm ⟨y, hy⟩).property
    left_inv' := by
      intro x hx
      rw [hf ⟨x, hx⟩, hg (D ⟨x, hx⟩), D.symm_apply_apply]
    right_inv' := by
      intro y hy
      rw [hg ⟨y, hy⟩, hf (D.symm ⟨y, hy⟩), D.apply_symm_apply]
    open_source := U.isOpen
    open_target := V.isOpen
    continuousOn_toFun := hfs.continuousOn
    continuousOn_invFun := hgs.continuousOn }
  exact ⟨e, rfl, rfl, hfs, hgs, hf, hg⟩
theorem z3h {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : Qd E3 E3,
      e.source = ({0} : Set E3)ᶜ ∧ e.target = {x : E3 | 1 < ‖x‖} ∧
      Qg (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      (∀ x : E3, Real.exp δ ≤ ‖x‖ → e x = x) ∧
      (∀ x : E3, Real.exp δ ≤ ‖x‖ → e.symm x = x) ∧
      (∀ {R : ℝ}, Real.exp δ ≤ R → e.IsImage (ball 0 R) (ball 0 R)) ∧
      ∃ F : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞,
        StrictMono (fun t => (F t : ℝ)) ∧
        (∀ t, δ ≤ t → (F t : ℝ) = t) ∧
        ∀ (q : Metric.sphere (0 : E3) 1) (t : ℝ),
          e (Real.exp t • (q : E3)) = Real.exp (F t : ℝ) • (q : E3) := by
  obtain ⟨F, D, hmono, arE, ads, hfix⟩ := z3i hδ
  obtain ⟨e, hes, het, he, hei, hD, hDi⟩ :=
    z3g a4O eAS D
  have hR : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδ
  have nT (x : E3) (hx : Real.exp δ ≤ ‖x‖) : e x = x := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos δ).trans_le hx)
    exact (hD ⟨x, hx0⟩).trans (hfix ⟨x, hx0⟩ hx)
  have qCD (x : E3) (hx : Real.exp δ ≤ ‖x‖) : e.symm x = x := by
    have hx0 : x ∈ e.source := hes.symm ▸
      (show x ∈ a4O from norm_pos_iff.mp ((Real.exp_pos δ).trans_le hx))
    calc
      e.symm x = e.symm (e x) := congrArg e.symm (nT x hx).symm
      _ = x := e.left_inv hx0
  refine ⟨e, hes, het, he, hei, nT, qCD, ?_, F, hmono, arE, ?_⟩
  · intro R hδR x hx
    simp only [mem_ball_zero_iff]
    constructor
    · intro hex
      by_contra hxn
      have hxR := hδR.trans (le_of_not_gt hxn)
      rw [nT x hxR] at hex
      exact hxn hex
    · intro hxn
      by_contra hex
      have heR := hδR.trans (le_of_not_gt hex)
      have hxeq : e x = x := (qCD (e x) heR).symm.trans (e.left_inv hx)
      rw [hxeq] at hex
      exact hex hxn
  · intro q t
    exact (hD (bBi (q, t))).trans (ads (q, t))
section z3j
variable {E H M : Type*} [Qe E] [Qj ℝ E]
  [Qb H] [Qb M] [Qf H M]
  {I : ModelWithCorners ℝ E H}
private theorem z3k
    (b : Qd E3 M) (r : Qd E3 E3)
    (hs : r.source ⊆ b.source) (ht : r.target ⊆ b.source)
    (hb : Qg (𝓡 3) I ∞ b b.source)
    (hbi : Qg I (𝓡 3) ∞ b.symm b.target)
    (hr : Qg (𝓡 3) (𝓡 3) ∞ r r.source)
    (hri : Qg (𝓡 3) (𝓡 3) ∞ r.symm r.target) :
    ∃ e : Qd M M,
      e.source = b '' r.source ∧ e.target = b '' r.target ∧
      Qg I I ∞ e e.source ∧
      Qg I I ∞ e.symm e.target ∧
      (∀ x ∈ r.source, e (b x) = b (r x)) ∧
      ∀ x ∈ r.target, e.symm (b x) = b (r.symm x) := by
  let e := b.symm.trans (r.trans b)
  have hes : e.source = b '' r.source := by
    rw [OpenPartialHomeomorph.trans_source'', OpenPartialHomeomorph.trans_source]
    congr 1
    exact inter_eq_right.mpr (fun x hx => hs hx.1) |>.trans
      (inter_eq_left.mpr (fun x hx => ht (r.map_source hx)))
  have het : e.target = b '' r.target := by
    rw [OpenPartialHomeomorph.trans_target'', OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.coe_trans]
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hbx⟩, rfl⟩
      exact ⟨r x, r.map_source hx.1, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨r.symm x, ⟨⟨r.map_target hx, ht (r.map_source (r.map_target hx))⟩,
        hs (r.map_target hx)⟩, ?_⟩
      simp only [Function.comp_apply, r.right_inv hx]
  have oA (x : E3) (hx : x ∈ r.source) : e (b x) = b (r x) := by
    simp only [e, OpenPartialHomeomorph.trans_apply, b.left_inv (hs hx)]
  have z3l (x : E3) (hx : x ∈ r.target) : e.symm (b x) = b (r.symm x) := by
    simp only [e, OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply,
      b.left_inv (ht hx), OpenPartialHomeomorph.symm_symm]
  have he : Qg I I ∞ e e.source := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hes ▸ hx
    have myn := hbi.contMDiffAt (b.open_target.mem_nhds (b.map_source (hs hy)))
    have hry := hr.contMDiffAt (r.open_source.mem_nhds hy)
    have z3m := hb.contMDiffAt (b.open_source.mem_nhds (ht (r.map_source hy)))
    have f4z : Qq (𝓡 3) (𝓡 3) ∞ r (b.symm (b y)) :=
      (b.left_inv (hs hy)).symm ▸ hry
    have z3n : Qq (𝓡 3) I ∞ b (r (b.symm (b y))) :=
      (congrArg r (b.left_inv (hs hy))).symm ▸ z3m
    exact (z3n.comp (b y) (f4z.comp (b y) myn)).contMDiffWithinAt
  have hei : Qg I I ∞ e.symm e.target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := het ▸ hx
    have myn := hbi.contMDiffAt (b.open_target.mem_nhds (b.map_source (ht hy)))
    have z3o := hri.contMDiffAt (r.open_target.mem_nhds hy)
    have z3p := hb.contMDiffAt (b.open_source.mem_nhds (hs (r.map_target hy)))
    have z3q : Qq (𝓡 3) (𝓡 3) ∞ r.symm (b.symm (b y)) :=
      (b.left_inv (ht hy)).symm ▸ z3o
    have z3r : Qq (𝓡 3) I ∞ b (r.symm (b.symm (b y))) :=
      (congrArg r.symm (b.left_inv (ht hy))).symm ▸ z3p
    exact (z3r.comp (b y) (z3q.comp (b y) myn)).contMDiffWithinAt
  exact ⟨e, hes, het, he, hei, oA, z3l⟩
theorem z23
    (b : Qd E3 M)
    (hb : Qg (𝓡 3) I ∞ b b.source)
    (hbi : Qg I (𝓡 3) ∞ b.symm b.target)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : Real.exp δ < R)
    (hR : closedBall 0 R ⊆ b.source) :
    ∃ e : Qd M M,
      e.source = (b '' ball 0 R) \ {b 0} ∧
      e.target = (b '' ball 0 R) \ (b '' closedBall 0 1) ∧
      Qg I I ∞ e e.source ∧
      Qg I I ∞ e.symm e.target ∧
      (∀ x ∈ e.source, x ∉ b '' closedBall 0 (Real.exp δ) → e x = x) ∧
      (∀ x ∈ e.target, x ∉ b '' closedBall 0 (Real.exp δ) → e.symm x = x) ∧
      ∃ F : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞,
        StrictMono (fun t => (F t : ℝ)) ∧
        (∀ t, δ ≤ t → (F t : ℝ) = t) ∧
        ∀ (q : Metric.sphere (0 : E3) 1) (t : ℝ), Real.exp t < R →
          e (b (Real.exp t • (q : E3))) = b (Real.exp (F t : ℝ) • (q : E3)) := by
  obtain ⟨r, hrs, hrt, hr, hri, hfix, dsE, himage, F, hmono, arE, ads⟩ :=
    z3h hδ
  let q := (himage hδR.le).restr (r.open_source.inter isOpen_ball)
  have hqs : q.source = ({0} : Set E3)ᶜ ∩ ball 0 R := by
    change r.source ∩ ball 0 R = _
    rw [hrs]
  have hqt : q.target = {x : E3 | 1 < ‖x‖} ∩ ball 0 R := by
    change r.target ∩ ball 0 R = _
    rw [hrt]
  have hs : q.source ⊆ b.source := fun x hx => hR (ball_subset_closedBall hx.2)
  have ht : q.target ⊆ b.source := fun x hx => hR (ball_subset_closedBall hx.2)
  obtain ⟨e, hes, het, he, hei, hf, hif⟩ := z3k b q hs ht hb hbi
    (hr.mono inter_subset_left) (hri.mono inter_subset_left)
  have h1R : 1 < R := (Real.one_lt_exp_iff.mpr hδ).trans hδR
  have h0 : (0 : E3) ∈ b.source := hR (by simp [le_of_lt (zero_lt_one.trans h1R)])
  have hsource : e.source = (b '' ball 0 R) \ {b 0} := by
    rw [hes, hqs]
    ext x
    constructor
    · rintro ⟨y, ⟨hy0, hyR⟩, rfl⟩
      exact ⟨⟨y, hyR, rfl⟩, fun h => hy0
        (b.injOn (hR (ball_subset_closedBall hyR)) h0 h)⟩
    · rintro ⟨⟨y, hyR, rfl⟩, hy0⟩
      exact ⟨y, ⟨fun h => hy0 (congrArg b h), hyR⟩, rfl⟩
  have htarget : e.target = (b '' ball 0 R) \ (b '' closedBall 0 1) := by
    rw [het, hqt]
    ext x
    constructor
    · rintro ⟨y, ⟨hy1, hyR⟩, rfl⟩
      refine ⟨⟨y, hyR, rfl⟩, ?_⟩
      rintro ⟨z, hz, hz'⟩
      have hzy := b.injOn (hR (closedBall_subset_closedBall h1R.le hz))
        (hR (ball_subset_closedBall hyR)) hz'
      exact (not_le_of_gt hy1) (mem_closedBall_zero_iff.mp (hzy ▸ hz))
    · rintro ⟨⟨y, hyR, rfl⟩, hy1⟩
      refine ⟨y, ⟨?_, hyR⟩, rfl⟩
      exact lt_of_not_ge (fun h => hy1 ⟨y, mem_closedBall_zero_iff.mpr h, rfl⟩)
  refine ⟨e, hsource, htarget, he, hei, ?_, ?_, F, hmono, arE, ?_⟩
  · intro x hx hxK
    obtain ⟨y, hy, rfl⟩ := hes ▸ hx
    have hyr : Real.exp δ ≤ ‖y‖ := le_of_not_ge
      (fun h => hxK ⟨y, mem_closedBall_zero_iff.mpr h, rfl⟩)
    exact (hf y hy).trans (congrArg b (hfix y hyr))
  · intro x hx hxK
    obtain ⟨y, hy, rfl⟩ := het ▸ hx
    have hyr : Real.exp δ ≤ ‖y‖ := le_of_not_ge
      (fun h => hxK ⟨y, mem_closedBall_zero_iff.mpr h, rfl⟩)
    exact (hif y hy).trans (congrArg b (dsE y hyr))
  · intro y t htR
    have hyq : Real.exp t • (y : E3) ∈ q.source := by
      rw [hqs]
      refine ⟨smul_ne_zero (Real.exp_ne_zero _) (ne_zero_of_mem_unit_sphere y), ?_⟩
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t), norm_eq_of_mem_sphere y, mul_one] using htR
    exact (hf _ hyq).trans (congrArg b (ads y t))
end z3j
end Poincare
end
end
section
noncomputable section
open Set TopologicalSpace Classical
open scoped Manifold ContDiff Topology
namespace Poincare
open PoincareMT
local notation "S3" => vG
theorem z2S
    (O : Opens S3) (a : S3) (ha : a ∈ O)
    {B K : Set S3} (hB : Qi B) (hBO : B ⊆ O)
    (hK : Qi K) (hKO : K ⊆ O)
    (hdis : Disjoint (O : Set S3) (Neg.neg '' (O : Set S3)))
    (e : Qd S3 S3)
    (hes : e.source = (O : Set S3) \ {a})
    (het : e.target = (O : Set S3) \ B)
    (he : Qg (𝓡 3) (𝓡 3) ∞ e e.source)
    (hei : Qg (𝓡 3) (𝓡 3) ∞ e.symm e.target)
    (hfix : ∀ x ∈ e.source, x ∉ K → e x = x)
    (dsE : ∀ x ∈ e.target, x ∉ K → e.symm x = x) :
    ∃ U V : Opens S3,
      (U : Set S3) = {a, -a}ᶜ ∧ (V : Set S3) = (B ∪ Neg.neg '' B)ᶜ ∧
      ∃ D : Qo (𝓡 3) (𝓡 3) U V ∞,
        (∀ x : U, (D x : S3) =
          if (x : S3) ∈ O then e x else if -(x : S3) ∈ O then -e (-x) else x) ∧
        (∀ y : V, (D.symm y : S3) =
          if (y : S3) ∈ O then e.symm y else if -(y : S3) ∈ O then -e.symm (-y) else y) ∧
        (∀ x y : U, (y : S3) = -(x : S3) → (D y : S3) = -(D x : S3)) ∧
        ∀ x : U, (x : S3) ∉ K ∪ Neg.neg '' K → (D x : S3) = x := by
  have cv9 (T : Set S3) (x : S3) : x ∈ Neg.neg '' T ↔ -x ∈ T := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [neg_neg] using hy
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
  have hsep (x : S3) (hx : x ∈ O) : -x ∉ O := by
    intro hn
    exact disjoint_left.mp hdis hx ((cv9 _ _).mpr hn)
  have hpair (T : Set S3) (hTO : T ⊆ O) :
      ((O : Set S3) \ T) ∪ Neg.neg '' ((O : Set S3) \ T) =
        (T ∪ Neg.neg '' T)ᶜ ∩ ((O : Set S3) ∪ Neg.neg '' (O : Set S3)) := by
    ext x
    simp only [mem_union, mem_sdiff, cv9, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro (⟨xQ, hxT⟩ | ⟨hnO, hnT⟩)
      · exact ⟨fun h => h.elim hxT (fun hn => hsep x xQ (hTO hn)), Or.inl xQ⟩
      · refine ⟨fun h => h.elim (fun hx => ?_) hnT, Or.inr hnO⟩
        exact hsep x (hTO hx) hnO
    · rintro ⟨hxT, xQ | hnO⟩
      · exact Or.inl ⟨xQ, fun hx => hxT (Or.inl hx)⟩
      · exact Or.inr ⟨hnO, fun hx => hxT (Or.inr hx)⟩
  let U : Opens S3 := ⟨{a, -a}ᶜ, (isClosed_singleton.union isClosed_singleton).isOpen_compl⟩
  let V : Opens S3 := ⟨(B ∪ Neg.neg '' B)ᶜ,
    (hB.isClosed.union (hB.image continuous_neg).isClosed).isOpen_compl⟩
  let W : Opens S3 := ⟨(O : Set S3) ∪ Neg.neg '' (O : Set S3),
    O.isOpen.union ((Homeomorph.neg S3).isOpenMap _ O.isOpen)⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let J : Qo (𝓡 3) (𝓡 3) S3 S3 ∞ := {
    toEquiv := Equiv.neg S3
    contMDiff_toFun := contMDiff_neg_sphere
    contMDiff_invFun := contMDiff_neg_sphere }
  let n := (J.toHomeomorph.toOpenPartialHomeomorph.trans e).trans
    J.toHomeomorph.toOpenPartialHomeomorph
  have hns : n.source = Neg.neg '' e.source := by
    ext x
    simp [n, J]
    rfl
  have hnt : n.target = Neg.neg '' e.target := by
    ext x
    simp [n, J]
    rfl
  have hn (x : S3) : n x = -e (-x) := rfl
  have hni (x : S3) : n.symm x = -e.symm (-x) := rfl
  have hne : Qg (𝓡 3) (𝓡 3) ∞ n n.source :=
    J.contMDiff.comp_contMDiffOn (he.comp J.contMDiff.contMDiffOn (fun _ hx => hx.1.2))
  have z2T : Qg (𝓡 3) (𝓡 3) ∞ n.symm n.target :=
    J.symm.contMDiff.comp_contMDiffOn (hei.comp J.symm.contMDiff.contMDiffOn
      (fun _ hx => hx.2.1))
  have hds : Disjoint e.source n.source := by
    rw [hns]
    exact hdis.mono (hes ▸ sdiff_subset) (image_mono (hes ▸ sdiff_subset))
  have hdt : Disjoint e.target n.target := by
    rw [hnt]
    exact hdis.mono (het ▸ sdiff_subset) (image_mono (het ▸ sdiff_subset))
  let p := e.disjointUnion n hds hdt
  have hps : p.source = e.source ∪ n.source := rfl
  have hpt : p.target = e.target ∪ n.target := rfl
  have hpq (x : S3) : p x = if x ∈ e.source then e x else n x := rfl
  have gPp (x : S3) : p.symm x = if x ∈ e.target then e.symm x else n.symm x := rfl
  have hp : Qg (𝓡 3) (𝓡 3) ∞ p p.source := by
    rw [hps]
    apply ContMDiffOn.union_of_isOpen _ _ e.open_source n.open_source
    · exact he.congr (fun x hx => by rw [hpq, if_pos hx])
    · exact hne.congr (fun x hx => by rw [hpq, if_neg (fun h => disjoint_left.mp hds h hx)])
  have hpi : Qg (𝓡 3) (𝓡 3) ∞ p.symm p.target := by
    rw [hpt]
    apply ContMDiffOn.union_of_isOpen _ _ e.open_target n.open_target
    · exact hei.congr (fun x hx => by rw [gPp, if_pos hx])
    · exact z2T.congr (fun x hx => by rw [gPp, if_neg (fun h => disjoint_left.mp hdt h hx)])
  have hsource : p.source = (U : Set S3) ∩ W := by
    rw [hps, hns, hes, hpair {a} (singleton_subset_iff.mpr ha)]
    simp only [image_singleton]
    rfl
  have htarget : p.target = (V : Set S3) ∩ W := by
    rw [hpt, hnt, het, hpair B hBO]
    rfl
  have hsupport : K ∪ Neg.neg '' K ⊆ W :=
    union_subset_union hKO (image_mono hKO)
  have hout (x : S3) (hx : x ∉ W) : x ∈ U ↔ x ∈ V := by
    have xQ : x ∉ O := fun h => hx (Or.inl h)
    have dfA : -x ∉ O := fun h => hx (Or.inr ((cv9 _ _).mpr h))
    have hxa : x ≠ a := fun h => xQ (h.symm ▸ ha)
    have z2U : x ≠ -a := by intro h; apply dfA; simpa only [h, neg_neg] using ha
    have hxB : x ∉ B := fun h => xQ (hBO h)
    have j9e : -x ∉ B := fun h => dfA (hBO h)
    change (x ∉ {a, -a}) ↔ x ∉ B ∪ Neg.neg '' B
    simp only [mem_insert_iff, mem_singleton_iff, hxa, z2U, false_or, not_false_eq_true,
      mem_union, cv9, hxB, j9e]
  have bM6 (x : S3) (hx : x ∈ p.source) (hxK : x ∉ K ∪ Neg.neg '' K) : p x = x := by
    by_cases hxe : x ∈ e.source
    · rw [hpq, if_pos hxe]
      exact hfix x hxe (fun h => hxK (Or.inl h))
    · have hxn : -x ∈ e.source := (cv9 _ _).mp (hns ▸ (hps ▸ hx).resolve_left hxe)
      rw [hpq, if_neg hxe, hn, hfix (-x) hxn
        (fun h => hxK (Or.inr ((cv9 _ _).mpr h))), neg_neg]
  have z2V (x : S3) (hx : x ∈ p.target) (hxK : x ∉ K ∪ Neg.neg '' K) : p.symm x = x := by
    by_cases hxe : x ∈ e.target
    · rw [gPp, if_pos hxe]
      exact dsE x hxe (fun h => hxK (Or.inl h))
    · have hxn : -x ∈ e.target := (cv9 _ _).mp (hnt ▸ (hpt ▸ hx).resolve_left hxe)
      rw [gPp, if_neg hxe, hni, dsE (-x) hxn
        (fun h => hxK (Or.inr ((cv9 _ _).mpr h))), neg_neg]
  obtain ⟨D, hD, hDi, aUU⟩ := z2W U V W p hsource htarget hp hpi
    (hK.union (hK.image continuous_neg)) hsupport hout bM6 z2V
  have dFo (x : U) : (D x : S3) =
      if (x : S3) ∈ O then e x else if -(x : S3) ∈ O then -e (-x) else x := by
    rw [hD]
    by_cases xQ : (x : S3) ∈ O
    · have hxe : (x : S3) ∈ e.source := by
        rw [hes]
        exact ⟨xQ, fun h => x.property (Or.inl h)⟩
      rw [if_pos (show (x : S3) ∈ W from Or.inl xQ), hpq, if_pos hxe, if_pos xQ]
    · rw [if_neg xQ]
      by_cases dfA : -(x : S3) ∈ O
      · rw [if_pos dfA, if_pos (show (x : S3) ∈ W from Or.inr ((cv9 _ _).mpr dfA)),
          hpq, if_neg (fun h => xQ (hes.subset h).1), hn]
      · rw [if_neg dfA, if_neg (show (x : S3) ∉ W from
          fun h => h.elim xQ (fun hn => dfA ((cv9 _ _).mp hn)))]
  have z2X (x : V) : (D.symm x : S3) =
      if (x : S3) ∈ O then e.symm x else if -(x : S3) ∈ O then -e.symm (-x) else x := by
    rw [hDi]
    by_cases xQ : (x : S3) ∈ O
    · have hxe : (x : S3) ∈ e.target := by
        rw [het]
        exact ⟨xQ, fun h => x.property (Or.inl h)⟩
      rw [if_pos (show (x : S3) ∈ W from Or.inl xQ), gPp, if_pos hxe, if_pos xQ]
    · rw [if_neg xQ]
      by_cases dfA : -(x : S3) ∈ O
      · rw [if_pos dfA, if_pos (show (x : S3) ∈ W from Or.inr ((cv9 _ _).mpr dfA)),
          gPp, if_neg (fun h => xQ (het.subset h).1), hni]
      · rw [if_neg dfA, if_neg (show (x : S3) ∉ W from
          fun h => h.elim xQ (fun hn => dfA ((cv9 _ _).mp hn)))]
  refine ⟨U, V, rfl, rfl, D, dFo, z2X, ?_, aUU⟩
  intro x y hy
  rw [dFo, dFo, hy, neg_neg]
  by_cases xQ : (x : S3) ∈ O
  · simp only [if_pos xQ, if_neg (hsep _ xQ)]
  · by_cases dfA : -(x : S3) ∈ O
    · simp only [if_neg xQ, if_pos dfA, neg_neg]
    · simp only [if_neg xQ, if_neg dfA]
end Poincare
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric IsManifold
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.bUE
private abbrev E3 := Qa ℝ (Fin 3)
private abbrev E4 := Qa ℝ (Fin 4)
attribute [-simp] AddSubgroupClass.coe_norm Submodule.coe_norm in
private theorem z25 {v : E4} (hv : ‖v‖ = 1)
    (w : (ℝ ∙ v)ᗮ) (hw : w ≠ 0) :
    stereoToFun v (-(stereoInvFun hv w : E4)) = -(4 / ‖w‖ ^ 2) • w := by
  have hn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hd : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
  have h₁ : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto v = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero v
  have h₂ : ⟪v, w⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have h₃ : ⟪v, v⟫_ℝ = 1 := by simp [hv]
  simp only [stereoToFun, stereoInvFun_apply, map_neg, innerSL_apply_apply,
    smul_add, map_add, map_smul,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, h₁, h₂, h₃,
    smul_zero, add_zero]
  match_scalars
  simp only [smul_eq_mul, mul_one, zero_add, sub_neg_eq_add]
  field_simp [hn, hd, norm_ne_zero_iff.mpr hw]
  ring_nf
private theorem z26 (v : vG)
    (x : E3) (hx : x ≠ 0) :
    aK0 v (-((aK0 v).symm x)) =
      -(4 / ‖x‖ ^ 2) • x := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  let U : (ℝ ∙ (v : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3
      (ne_zero_of_mem_unit_sphere v)).repr
  have hu : U.symm x ≠ 0 := by
    intro h
    apply hx
    simpa using congrArg U h
  change U (stereoToFun (v : E4)
    (-(stereoInvFun (norm_eq_of_mem_sphere v) (U.symm x) : E4))) = _
  rw [z25 _ _ hu]
  simp
private noncomputable def myk : E3 ≃ₜ E3 :=
  Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)
noncomputable def bhW (v : vG) :
    Qd vG E3 :=
  (aK0 v).trans myk.toOpenPartialHomeomorph
noncomputable def b7t (v : vG) :
    Qd vG E3 :=
  ((Homeomorph.neg vG).toOpenPartialHomeomorph.trans
    (bhW v)).trans (Homeomorph.neg E3).toOpenPartialHomeomorph
@[simp] theorem z27 (v : vG) :
    (bhW v).source = {v}ᶜ := by
  simp [bhW]
@[simp] theorem iJ5 (v : vG) :
    (bhW v).target = univ := by
  simp [bhW, myk]
@[simp] theorem z28 (v x : vG) :
    bhW v x = (1 / 2 : ℝ) • aK0 v x := rfl
@[simp] theorem qCv (v : vG) (x : E3) :
    (bhW v).symm x = (aK0 v).symm ((2 : ℝ) • x) := by
  simp [bhW, myk]
@[simp] theorem z29 (v x : vG) :
    b7t v x = -(bhW v (-x)) := rfl
@[simp] theorem qCw (v : vG) :
    (b7t v).source = {-v}ᶜ := by
  ext x
  simp [b7t]
@[simp] theorem z3a (v : vG) :
    (b7t v).target = univ := by
  simp [b7t]
theorem qCx (v : vG) (x : E3) (hx : x ≠ 0) :
    b7t v ((bhW v).symm x) =
      (‖x‖ ^ 2)⁻¹ • x := by
  have htwo : (2 : ℝ) • x ≠ 0 := smul_ne_zero (by norm_num) hx
  rw [z29, z28,
    qCv, z26 v _ htwo]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  match_scalars
  field_simp
  ring
theorem myl (v : vG)
    (x : E3) (hx : x ≠ 0) :
    ‖b7t v ((bhW v).symm x)‖ = ‖x‖⁻¹ := by
  rw [qCx v x hx, norm_smul]
  simp only [Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  field_simp
@[simp] theorem z3b (v : vG) :
    (bhW v).symm 0 = -v := by simp
theorem qCy (v : vG) :
    ((bhW v).symm.trans (b7t v)).source =
      ({0} : Set E3)ᶜ := by
  ext x
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    iJ5, qCw, mem_inter_iff,
    mem_univ, true_and, mem_preimage, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro hx hzero
    exact hx (hzero ▸ z3b v)
  · intro hx heq
    apply hx
    have h := congrArg (bhW v) heq
    rw [(bhW v).right_inv (by simp)] at h
    simpa using h
theorem myf (v : vG) :
    Qg (𝓡 3) (𝓡 3) ∞ (bhW v)
      (bhW v).source := by
  have h := contMDiffOn_of_mem_maximalAtlas
    (c37 v)
  have hs : Qm (𝓡 3) (𝓡 3) ∞ (fun x : E3 => (1 / 2 : ℝ) • x) :=
    (contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff
  rw [show ⇑(bhW v) =
    (fun x => (1 / 2 : ℝ) • aK0 v x) from rfl,
    z27]
  simpa only [Function.comp_def, cUG] using
    hs.comp_contMDiffOn h
theorem mye (v : vG) :
    Qg (𝓡 3) (𝓡 3) ∞ (bhW v).symm
      (bhW v).target := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas
    (c37 v)
  rw [c36, contMDiffOn_univ] at h
  have hs : Qm (𝓡 3) (𝓡 3) ∞ (fun x : E3 => (2 : ℝ) • x) :=
    (contDiff_id.const_smul (2 : ℝ)).contMDiff
  rw [show ⇑(bhW v).symm =
    (fun x => (aK0 v).symm ((2 : ℝ) • x)) from
      funext (qCv v), iJ5,
    contMDiffOn_univ]
  exact h.comp hs
theorem z3c (v : vG) :
    Qg (𝓡 3) (𝓡 3) ∞ (b7t v)
      (b7t v).source := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have hn : Qm (𝓡 3) (𝓡 3) ∞ (fun x : vG => -x) :=
    contMDiff_neg_sphere
  have hm : MapsTo (fun x : vG => -x)
      (b7t v).source (bhW v).source := by
    intro x hx
    simpa [neg_eq_iff_eq_neg] using hx
  exact (contDiff_neg.contMDiff.comp_contMDiffOn
    ((myf v).comp hn.contMDiffOn hm))
theorem z3d (v : vG) :
    Qg (𝓡 3) (𝓡 3) ∞ (b7t v).symm
      (b7t v).target := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have h := mye v
  rw [iJ5, contMDiffOn_univ] at h
  have hn : Qm (𝓡 3) (𝓡 3) ∞ (fun x : vG => -x) :=
    contMDiff_neg_sphere
  rw [z3a, contMDiffOn_univ]
  exact hn.comp (h.comp contDiff_neg.contMDiff)
private theorem qCz {X Y : Type*} [Qb X] [Qb Y]
    (e : Qd X Y) (s : Set Y) (hs : IsOpen s) (x : X) :
    (e.trans (OpenPartialHomeomorph.ofSet s hs)) x = e x := rfl
private theorem qCA {X Y : Type*} [Qb X]
    [Qb Y] (e : Qd X Y) (s : Set Y) (hs : IsOpen s)
    (x : Y) : (e.trans (OpenPartialHomeomorph.ofSet s hs)).symm x = e.symm x := rfl
noncomputable def c38 (v : vG) (r : ℝ) :
    Qd vG E3 :=
  (bhW v).trans (OpenPartialHomeomorph.ofSet (ball 0 (Real.exp r)) isOpen_ball)
noncomputable def c39 (v : vG) (r : ℝ) :
    Qd vG E3 :=
  (b7t v).trans
    (OpenPartialHomeomorph.ofSet (ball 0 (Real.exp r)) isOpen_ball)
@[simp] theorem qCB (v : vG) (r : ℝ) :
    (c38 v r).source =
      (bhW v).source ∩ (bhW v) ⁻¹' ball 0 (Real.exp r) :=
  rfl
@[simp] theorem qCs (v : vG) (r : ℝ) :
    (c38 v r).target = ball 0 (Real.exp r) := by
  simp [c38]
@[simp] theorem j9h (v : vG) (r : ℝ) :
    (c39 v r).source =
      (b7t v).source ∩
        (b7t v) ⁻¹' ball 0 (Real.exp r) := rfl
@[simp] theorem z22 (v : vG) (r : ℝ) :
    (c39 v r).target = ball 0 (Real.exp r) := by
  simp [c39]
@[simp] theorem z3e (v x : vG) (r : ℝ) :
    c38 v r x = bhW v x :=
  qCz _ _ _ x
@[simp] theorem mym (v : vG) (r : ℝ)
    (x : E3) : (c38 v r).symm x = (bhW v).symm x :=
  qCA _ _ _ x
@[simp] theorem qCC (v x : vG) (r : ℝ) :
    c39 v r x = b7t v x :=
  qCz _ _ _ x
@[simp] theorem z3f (v : vG) (r : ℝ)
    (x : E3) :
    (c39 v r).symm x =
      (b7t v).symm x :=
  qCA _ _ _ x
theorem z21 (v : vG) (r : ℝ) (hr : 0 < r) :
    (c38 v r).source ∪
      (c39 v r).source = univ := by
  have hR : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  apply eq_univ_of_forall
  intro p
  by_cases hp : p = v
  · right
    subst p
    simp only [j9h, qCw,
      mem_inter_iff, mem_compl_iff, mem_singleton_iff, mem_preimage]
    refine ⟨ne_neg_of_mem_unit_sphere ℝ v, ?_⟩
    simpa using Real.exp_pos r
  have hps : p ∈ (bhW v).source := by simpa using hp
  by_cases hy : ‖bhW v p‖ < Real.exp r
  · left
    rw [qCB]
    exact ⟨hps, mem_ball_zero_iff.mpr hy⟩
  right
  rw [j9h]
  have hyn : Real.exp r ≤ ‖bhW v p‖ := le_of_not_gt hy
  have hy0 : bhW v p ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos r).trans_le hyn))
  have abZ : p ∈ (b7t v).source := by
    have ht : bhW v p ∈
        ((bhW v).symm.trans (b7t v)).source := by
      rw [qCy]
      exact hy0
    simpa only [OpenPartialHomeomorph.symm_symm, mem_preimage,
      (bhW v).left_inv hps] using ht.2
  refine ⟨abZ, mem_ball_zero_iff.mpr ?_⟩
  have hn : ‖b7t v p‖ = ‖bhW v p‖⁻¹ := by
    simpa only [(bhW v).left_inv hps] using
      myl v (bhW v p) hy0
  rw [hn]
  have hyle : 1 ≤ ‖bhW v p‖ := hR.le.trans hyn
  exact ((inv_le_one₀ ((Real.exp_pos r).trans_le hyn)).mpr hyle).trans_lt hR
theorem z2Z (v : vG) (r : ℝ) :
    ((c38 v r).symm.trans
      (c39 v r)).source =
        {x : E3 | Real.exp (-r) < ‖x‖ ∧ ‖x‖ < Real.exp r} := by
  ext x
  have kL : (bhW v).symm x ∈ (b7t v).source ↔
      x ≠ 0 := by
    have := congrArg (fun s : Set E3 => x ∈ s) (qCy v)
    simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      iJ5, mem_inter_iff, mem_univ, true_and, mem_preimage,
      mem_compl_iff, mem_singleton_iff] using this.to_iff
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    qCs, j9h,
    mym, mem_inter_iff, mem_preimage,
    mem_ball_zero_iff, mem_ofPred_eq, kL]
  constructor
  · rintro ⟨hxR, hx0, hxinv⟩
    rw [myl v x hx0] at hxinv
    refine ⟨?_, hxR⟩
    rw [Real.exp_neg]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hx0) (Real.exp_pos r)).mp hxinv
  · rintro ⟨hxr, hxR⟩
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ((Real.exp_pos (-r)).trans hxr))
    refine ⟨hxR, hx0, ?_⟩
    rw [myl v x hx0]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hx0) (Real.exp_pos r)).mpr
      (by simpa only [Real.exp_neg] using hxr)
theorem z20 (v : vG) (r : ℝ)
    (x : E3) (hx : x ≠ 0) :
    c39 v r ((c38 v r).symm x) =
      (‖x‖ ^ 2)⁻¹ • x :=
  by simpa only [qCC, mym]
    using qCx v x hx
theorem qCt (v : vG) (r : ℝ) :
    Qg (𝓡 3) (𝓡 3) ∞ (c38 v r)
      (c38 v r).source ∧
    Qg (𝓡 3) (𝓡 3) ∞ (c38 v r).symm
      (c38 v r).target := by
  constructor
  · rw [show ⇑(c38 v r) = bhW v from
      funext (fun x => z3e v x r), qCB]
    exact (myf v).mono inter_subset_left
  · rw [show ⇑(c38 v r).symm = (bhW v).symm from
      funext (mym v r)]
    exact (mye v).mono (by simp)
theorem qCu (v : vG) (r : ℝ) :
    Qg (𝓡 3) (𝓡 3) ∞ (c39 v r)
      (c39 v r).source ∧
    Qg (𝓡 3) (𝓡 3) ∞ (c39 v r).symm
      (c39 v r).target := by
  constructor
  · rw [show ⇑(c39 v r) = b7t v from
      funext (fun x => qCC v x r),
      j9h]
    exact (z3c v).mono inter_subset_left
  · rw [show ⇑(c39 v r).symm =
      (b7t v).symm from
        funext (z3f v r)]
    exact (z3d v).mono (by simp)
end PoincareMT.bUE
end
section
noncomputable section
open Set Metric
open scoped unitInterval ContinuousMap
universe u
namespace PoincareMT.Topology.a41
variable {E : Type u} [Qe E]
theorem fzx
    (K : Set (E × ℝ)) (c : ℝ) (hc : 0 < c)
    (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) :
    {y : E × ℝ | y.2 = 0} ∪ Kᶜ ⊆ ({((0 : E), c)} ∪ {(0, -c)})ᶜ := by
  intro y hy hq
  rcases hq with hq | hq
  · have he : y = (0, c) := hq
    subst y
    rcases hy with hz | hy
    · exact hc.ne' hz
    · exact hy hp
  · have he : y = (0, -c) := hq
    subst y
    rcases hy with hz | hy
    · exact (neg_ne_zero.mpr hc.ne') hz
    · exact hy hm
def rOy
    (K : Set (E × ℝ)) (c : ℝ) (hc : 0 < c)
    (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) :
    C(({y : E × ℝ | y.2 = 0} ∪ Kᶜ : Set (E × ℝ)),
      (({((0 : E), c)} ∪ {(0, -c)})ᶜ : Set (E × ℝ))) :=
  ⟨fun y => ⟨y.val, fzx K c hc hp hm y.property⟩,
    continuous_subtype_val.subtype_mk _⟩
variable [Qj ℝ E]
def ac50
    (K : Set (E × ℝ)) (hK : Qi K) (hconv : Convex ℝ K)
    (c : ℝ) (hc : 0 < c) (hp : ((0 : E), c) ∈ K) (hm : ((0 : E), -c) ∈ K) :
    ({y : E × ℝ | y.2 = 0} ∪ Kᶜ : Set (E × ℝ)) ≃ₕ
      (({((0 : E), c)} ∪ {(0, -c)})ᶜ : Set (E × ℝ)) := by
  let A : Set (E × ℝ) := {y | y.2 = 0} ∪ Kᶜ
  let Q : Set (E × ℝ) := ({((0 : E), c)} ∪ {(0, -c)})ᶜ
  let Rp := (hK.isBounded.subset_ball_lt 0 ((0 : E), c)).choose
  let Rm := (hK.isBounded.subset_ball_lt 0 ((0 : E), -c)).choose
  have hRp : 0 < Rp := (hK.isBounded.subset_ball_lt 0 ((0 : E), c)).choose_spec.1
  have hRm : 0 < Rm := (hK.isBounded.subset_ball_lt 0 ((0 : E), -c)).choose_spec.1
  have hKp : K ⊆ ball ((0 : E), c) Rp :=
    (hK.isBounded.subset_ball_lt 0 ((0 : E), c)).choose_spec.2
  have hKm : K ⊆ ball ((0 : E), -c) Rm :=
    (hK.isBounded.subset_ball_lt 0 ((0 : E), -c)).choose_spec.2
  let ep : C(Q, ({((0 : E), c)}ᶜ : Set (E × ℝ))) :=
    ⟨fun y => ⟨y.val, fun hy => y.property (Or.inl hy)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let em : C(Q, ({((0 : E), -c)}ᶜ : Set (E × ℝ))) :=
    ⟨fun y => ⟨y.val, fun hy => y.property (Or.inr hy)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let upper : C(unitInterval × Q, E × ℝ) :=
    ⟨fun z => diC c Rp hRp (z.1, ep z.2),
      (diC c Rp hRp).continuous.comp
        (continuous_fst.prodMk (ep.continuous.comp continuous_snd))⟩
  let lower : C(unitInterval × Q, E × ℝ) :=
    ⟨fun z => diC (-c) Rm hRm (z.1, em z.2),
      (diC (-c) Rm hRm).continuous.comp
        (continuous_fst.prodMk (em.continuous.comp continuous_snd))⟩
  let H : C(unitInterval × Q, E × ℝ) :=
    ⟨fun z => if 0 ≤ z.2.val.2 then upper z else lower z, by
      apply upper.continuous.if_le lower.continuous continuous_const
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      intro z hz
      exact (nmO c Rp hRp z.1 (ep z.2) hz.symm).trans
        (nmO (-c) Rm hRm z.1 (em z.2) hz.symm).symm⟩
  have hHQ (s : unitInterval) (y : Q) : H (s, y) ∈ Q := by
    change (if 0 ≤ y.val.2 then upper (s, y) else lower (s, y)) ∉
      {((0 : E), c)} ∪ {(0, -c)}
    split_ifs with hy
    · have hh := rOt c Rp hc.ne' hRp s (ep y)
        (div_nonneg hy hc.le)
      rintro (hq | hq)
      · exact rOr c Rp hRp s (ep y) hq
      · have he : diC c Rp hRp (s, ep y) = (0, -c) := hq
        rw [he] at hh
        norm_num [neg_div, hc.ne'] at hh
    · have hh := rOt (-c) Rm (neg_ne_zero.mpr hc.ne') hRm s (em y)
        (div_nonneg_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr hc.le))
      rintro (hq | hq)
      · have he : diC (-c) Rm hRm (s, em y) = (0, c) := hq
        rw [he] at hh
        norm_num [div_neg, hc.ne'] at hh
      · exact rOr (-c) Rm hRm s (em y) hq
  have hH0 (y : Q) : H (0, y) ∈ A := by
    change (if 0 ≤ y.val.2 then upper (0, y) else lower (0, y)) ∈ A
    split_ifs with hy
    · rcases rOu c Rp hc.ne' hRp (ep y)
        (div_nonneg hy hc.le) with hz | hn
      · exact Or.inl hz
      · right
        intro hmem
        have hb := hKp hmem
        rw [mem_ball, dist_eq_norm] at hb
        exact (not_lt_of_ge hn) hb
    · rcases rOu (-c) Rm (neg_ne_zero.mpr hc.ne') hRm (em y)
        (div_nonneg_of_nonpos (le_of_not_ge hy) (neg_nonpos.mpr hc.le)) with hz | hn
      · exact Or.inl hz
      · right
        intro hmem
        have hb := hKm hmem
        rw [mem_ball, dist_eq_norm] at hb
        exact (not_lt_of_ge hn) hb
  have hH1 (y : Q) : H (1, y) = y.val := by
    change (if 0 ≤ y.val.2 then upper (1, y) else lower (1, y)) = y.val
    split_ifs
    · exact rOs c Rp hRp (ep y)
    · exact rOs (-c) Rm hRm (em y)
  let i : C(A, Q) := rOy K c hc hp hm
  have hHA (s : unitInterval) (y : A) : H (s, i y) ∈ A := by
    change (if 0 ≤ y.val.2 then upper (s, i y) else lower (s, i y)) ∈ A
    rcases y.property with hz | hy
    · rw [if_pos (by rw [hz])]
      left
      change (diC c Rp hRp (s, ep (i y))).2 = 0
      rw [nmO c Rp hRp s (ep (i y)) hz]
      exact hz
    · split_ifs
      · exact Or.inr (rOv c Rp hRp K hconv hp s (ep (i y)) hy)
      · exact Or.inr (rOv (-c) Rm hRm K hconv hm s (em (i y)) hy)
  let j : C(Q, A) :=
    ⟨fun y => ⟨H (0, y), hH0 y⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let HA : (j.comp i).Homotopy (ContinuousMap.id A) :=
    { toFun := fun z => ⟨H (z.1, i z.2), hHA z.1 z.2⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (i.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left _ := rfl
      map_one_left y := Subtype.ext (hH1 (i y)) }
  let HQ : (i.comp j).Homotopy (ContinuousMap.id Q) :=
    { toFun := fun z => ⟨H z, hHQ z.1 z.2⟩
      continuous_toFun := H.continuous.subtype_mk _
      map_zero_left _ := rfl
      map_one_left y := Subtype.ext (hH1 y) }
  exact ⟨i, j, ⟨HA⟩, ⟨HQ⟩⟩
end PoincareMT.Topology.a41
end
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.ae2
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  {U : Set M} (T : ae2 U)
theorem dpf {z : e8} (hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1) :
    T.coordinate z ∈ U := by
  have h := (T.homeomorph (z.1, ⟨z.2, hz.2⟩)).property
  rwa [T.aLn] at h
theorem a3d (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {x : M} :
    x ∈ T.tail side a ↔ x ∈ U ∧
      if side then a < (T.inverse x).2 else (T.inverse x).2 < a := by
  cases side
  · change x ∈ T.coordinate '' (univ ×ˢ Ioo 0 a) ↔ x ∈ U ∧ (T.inverse x).2 < a
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hdom : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, hz.2.1, hz.2.2.trans ha.2⟩
      refine ⟨T.dpf hdom, ?_⟩
      rw [T.tA hdom]
      exact hz.2.2
    · rintro ⟨hx, hlt⟩
      exact ⟨T.inverse x, ⟨mem_univ _, (T.auh x hx).2.1, hlt⟩,
        T.z7 hx⟩
  · change x ∈ T.coordinate '' (univ ×ˢ Ioo a 1) ↔ x ∈ U ∧ a < (T.inverse x).2
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hdom : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨mem_univ _, ha.1.trans hz.2.1, hz.2.2⟩
      refine ⟨T.dpf hdom, ?_⟩
      rw [T.tA hdom]
      exact hz.2.1
    · rintro ⟨hx, hlt⟩
      exact ⟨T.inverse x, ⟨mem_univ _, hlt, (T.auh x hx).2.2⟩,
        T.z7 hx⟩
theorem tail_subset (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    T.tail side a ⊆ U := fun _ hx => ((T.a3d side ha).mp hx).1
private instance : Je aZ := by
  apply isConnected_iff_connectedSpace.mp
  exact isConnected_sphere
    (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num)
include T in
theorem aNT : IsConnected U := by
  have heq : T.coordinate '' (univ ×ˢ Ioo (0 : ℝ) 1) = U := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact T.dpf hz
    · intro x hx
      exact ⟨T.inverse x, T.auh x hx, T.z7 hx⟩
  rw [← heq]
  exact (isConnected_univ.prod (isConnected_Ioo (by norm_num : (0 : ℝ) < 1))).image
    T.coordinate T.av5.continuousOn
theorem bJe (side : Bool) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    IsConnected (T.tail side a) := by
  cases side
  · apply (isConnected_univ.prod (isConnected_Ioo ha.1)).image
    apply T.av5.continuousOn.mono
    exact fun _ hz => ⟨mem_univ _, hz.2.1, hz.2.2.trans ha.2⟩
  · apply (isConnected_univ.prod (isConnected_Ioo ha.2)).image
    apply T.av5.continuousOn.mono
    exact fun _ hz => ⟨mem_univ _, ha.1.trans hz.2.1, hz.2.2⟩
theorem eSt {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    T.coordinate '' (univ ×ˢ Icc a b) ⊆ U := by
  rintro _ ⟨z, hz, rfl⟩
  exact T.dpf ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem aOz {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    Qi (T.coordinate '' (univ ×ˢ Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply T.av5.continuousOn.mono
  exact fun _ hz => ⟨mem_univ _, ha.trans_le hz.2.1, hz.2.2.trans_lt hb⟩
theorem ac6O {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    U \ (T.tail false a ∪ T.tail true (1 - a)) ⊆
      T.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
  have bTa : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have bMd : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
  rintro x ⟨hx, hout⟩
  refine ⟨T.inverse x, ⟨mem_univ _, ?_, ?_⟩, T.z7 hx⟩
  · by_contra h
    exact hout (Or.inl ((T.a3d false bTa).mpr ⟨hx, lt_of_not_ge h⟩))
  · by_contra h
    exact hout (Or.inr ((T.a3d true bMd).mpr ⟨hx, lt_of_not_ge h⟩))
theorem cSx {K : Set M} (hK : Qi K) (hKU : K ⊆ U) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2),
      Disjoint (T.tail false a) K ∧ Disjoint (T.tail true (1 - a)) K ∧
      Qi (T.coordinate '' (univ ×ˢ Icc a (1 - a))) ∧
      U \ (T.tail false a ∪ T.tail true (1 - a)) ⊆
        T.coordinate '' (univ ×ˢ Icc a (1 - a)) := by
  have hcont : Qr (fun x => (T.inverse x).2) K :=
    T.yF.continuousOn.snd.mono hKU
  obtain ⟨l, hl, jG⟩ := hK.exists_forall_le' hcont
    (fun x hx => (T.auh x (hKU hx)).2.1)
  obtain ⟨r, hr, j4⟩ := hK.exists_forall_le' (continuousOn_const.sub hcont)
    (fun x hx => sub_pos.mpr (T.auh x (hKU hx)).2.2)
  obtain ⟨a, ha, ham⟩ := exists_between
    (lt_min (lt_min hl hr) (by norm_num : (0 : ℝ) < 1 / 2))
  have hal : a < l := ham.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have har : a < r := ham.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ct3 : a < 1 / 2 := ham.trans_le (min_le_right _ _)
  have bTa : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have bMd : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith
  refine ⟨a, ⟨ha, ct3⟩, ?_, ?_, T.aOz ha bMd.2,
    T.ac6O ⟨ha, ct3⟩⟩
  · rw [disjoint_left]
    intro x eWa hxK
    have hlt := ((T.a3d false bTa).mp eWa).2
    have hle := jG x hxK
    change (T.inverse x).2 < a at hlt
    linarith
  · rw [disjoint_left]
    intro x eWa hxK
    have hlt := ((T.a3d true bMd).mp eWa).2
    have hle := j4 x hxK
    change r ≤ 1 - (T.inverse x).2 at hle
    change 1 - a < (T.inverse x).2 at hlt
    linarith
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
namespace PoincareMT
local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
noncomputable def dLX :
    Qo (𝓡 1) (𝓡 1) Circle auS ∞ where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z, by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
      using z.norm_coe⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z, by
    change Complex.orthonormalBasisOneI.repr.symm z ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
      using z.property⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z)
  contMDiff_toFun := (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff.comp
    (contMDiff_coe_sphere (n := 1))).codRestrict_sphere (n := 1) (fun z => by
      simpa only [comp_apply, Metric.mem_sphere, dist_zero_right,
        ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.norm_map] using z.property)
  contMDiff_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := 1))).codRestrict_sphere (n := 1) (fun z => by
        simpa only [comp_apply, Metric.mem_sphere, dist_zero_right,
          ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          LinearIsometryEquiv.norm_map] using z.property)
noncomputable def asV (t : ℝ) : auS :=
  dLX (Circle.exp ((2 * Real.pi) * t))
theorem cvV : Qm 𝓘(ℝ, ℝ) (𝓡 1) ∞ asV :=
  dLX.contMDiff.comp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
theorem eSq : Surjective asV := by
  intro z
  obtain ⟨t, ht⟩ := Circle.exp_surjective (dLX.symm z)
  refine ⟨t / (2 * Real.pi), ?_⟩
  dsimp [asV]
  rw [mul_div_cancel₀ _ (ne_of_gt Real.two_pi_pos), ht,
    dLX.apply_symm_apply]
theorem dG2 {s t : ℝ} :
    asV s = asV t ↔ ∃ n : ℤ, s = t + n := by
  change dLX.toEquiv (Circle.exp ((2 * Real.pi) * s)) =
    dLX.toEquiv (Circle.exp ((2 * Real.pi) * t)) ↔ _
  rw [dLX.toEquiv.injective.eq_iff, Circle.exp_eq_exp]
  apply exists_congr
  intro n
  constructor
  · intro h
    nlinarith [Real.pi_pos]
  · intro h
    rw [h]
    ring
theorem iIw : Periodic asV 1 := by
  intro t
  exact dG2.mpr ⟨1, by simp⟩
theorem dW7 (t : ℝ) (n : ℤ) :
    asV (t + n) = asV t :=
  dG2.mpr ⟨n, rfl⟩
theorem c17 : IsCoveringMap asV := by
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (2 * Real.pi) (ne_of_gt Real.two_pi_pos))
  exact (Circle.isCoveringMap_exp.comp_homeomorph e).homeomorph_comp
    dLX.toHomeomorph
theorem adrz : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := by
  intro a
  let V : Set Circle := {z | ((z / Circle.exp a : Circle) : ℂ) ∈ Complex.slitPlane}
  have cHf : Qm (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (fun z : Circle => (z : ℂ) / (Circle.exp a : ℂ)) :=
    (contDiff_id.div_const _).contMDiff.comp (contMDiff_coe_sphere (n := 1))
  let P : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞ := {
    toFun := Circle.exp
    invFun := fun z => a + Complex.arg (z / Circle.exp a : Circle)
    source := Ioo (a - Real.pi) (a + Real.pi)
    target := V
    map_source' := by
      intro t ht
      change ((Circle.exp t / Circle.exp a : Circle) : ℂ) ∈ Complex.slitPlane
      rw [← Circle.exp_sub, Circle.coe_exp]
      apply Complex.expOpenPartialHomeomorph.map_source
      change (-(Real.pi) < (((t - a : ℝ) : ℂ) * Complex.I).im) ∧
        ((((t - a : ℝ) : ℂ) * Complex.I).im < Real.pi)
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
      constructor <;> linarith [ht.1, ht.2]
    map_target' := by
      intro z hz
      have hlo := Complex.neg_pi_lt_arg ((z / Circle.exp a : Circle) : ℂ)
      have hhi := lt_of_le_of_ne (Complex.arg_le_pi ((z / Circle.exp a : Circle) : ℂ))
        (Complex.slitPlane_arg_ne_pi hz)
      constructor <;> linarith
    left_inv' := by
      intro t ht
      rw [← Circle.exp_sub, Circle.arg_exp (by linarith [ht.1]) (by linarith [ht.2])]
      ring
    right_inv' := by
      intro z _
      rw [Circle.exp_add, Circle.exp_arg]
      simp [div_eq_mul_inv, mul_left_comm]
    open_source := isOpen_Ioo
    open_target := Complex.isOpen_slitPlane.preimage cHf.continuous
    contMDiffOn_toFun := contMDiff_circleExp.contMDiffOn
    contMDiffOn_invFun := by
      intro z hz
      have hlog : Qq (𝓡 1) 𝓘(ℝ, ℂ) ∞
          (fun z : Circle => Complex.log ((z : ℂ) / (Circle.exp a : ℂ))) z :=
        ((Complex.contDiffAt_log hz).restrict_scalars ℝ).contMDiffAt.comp z (cHf z)
      have him := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp z hlog
      have harg : Qq (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun z : Circle => Complex.arg (z / Circle.exp a : Circle)) z := by
        change Qq (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun z : Circle => (Complex.log ((z : ℂ) / (Circle.exp a : ℂ))).im) z at him
        simpa only [Complex.log_im, Circle.coe_div] using him
      exact ((contDiff_const.add contDiff_id).contMDiff.contMDiffAt.comp z harg).contMDiffWithinAt }
  exact ⟨P, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    fun _ _ => rfl⟩
theorem g53 :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ asV := by
  let e : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ := {
    toEquiv := Equiv.mulLeft₀ (2 * Real.pi) (ne_of_gt Real.two_pi_pos)
    contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
    contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  intro t
  exact ((e.isLocalDiffeomorph t).comp (𝓡 1) Circle
    (adrz (e t))).comp (𝓡 1) auS
      (dLX.isLocalDiffeomorph (Circle.exp (e t)))
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.at2
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  {U S₀ S₁ S₂ : Set M}
theorem symm (h : at2 U S₀ S₁) :
    at2 U S₁ S₀ := by
  obtain ⟨H, hH, aQ8, hzero, hone⟩ := h
  have htime {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨fun z => H (1 - z.1, z.2), ?_, ?_, ?_, ?_⟩
  · exact hH.comp
      ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (fun z hz => ⟨htime hz.1, mem_univ _⟩)
  · intro t ht
    exact aQ8 (1 - t) (htime ht)
  · simpa only [sub_zero] using hone
  · simpa only [sub_self] using hzero
theorem trans (h₀₁ : at2 U S₀ S₁)
    (h₁₂ : at2 U S₁ S₂) :
    at2 U S₀ S₂ := by
  classical
  obtain ⟨H₁, hH₁, rT4, adjN, adjO⟩ := h₀₁
  obtain ⟨H₂, hH₂, rT5, adjP, adjQ⟩ := h₁₂
  obtain ⟨e, he⟩ := (rT4 1 (by norm_num)).1.nL8
    (rT5 0 (by norm_num)).1 (adjO.trans adjP.symm)
  let L : ℝ × aZ → M :=
    fun z => H₁ (Real.smoothTransition (4 * z.1), z.2)
  let R : ℝ × aZ → M :=
    fun z => H₂ (Real.smoothTransition (4 * z.1 - 3), e z.2)
  have fhk : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ L :=
    hH₁.comp_contMDiff
      ((Real.smoothTransition.contDiff.contMDiff.comp
        (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
      (fun _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        mem_univ _⟩)
  have fTL : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ R :=
    hH₂.comp_contMDiff
      ((Real.smoothTransition.contDiff.contMDiff.comp
        ((contMDiff_const.mul contMDiff_fst).sub contMDiff_const)).prodMk
        (e.contMDiff.comp contMDiff_snd))
      (fun _ => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
        mem_univ _⟩)
  have adjR (t : ℝ) :
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => L (t, q)) ∧
        range (fun q => L (t, q)) ⊆ U :=
    rT4 (Real.smoothTransition (4 * t))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have adjS (t : ℝ) :
      Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q => R (t, q)) ∧
        range (fun q => R (t, q)) ⊆ U := by
    have h := rT5 (Real.smoothTransition (4 * t - 3))
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    refine ⟨h.1.kGa e, ?_⟩
    rintro x ⟨q, rfl⟩
    exact h.2 ⟨e q, rfl⟩
  have adq (z : ℝ × aZ) (hlo : 1 / 4 < z.1) (hhi : z.1 < 3 / 4) :
      L z = R z := by
    dsimp [L, R]
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact (he z.2).symm
  let P : ℝ × aZ → M :=
    fun z => if z.1 ≤ 1 / 2 then L z else R z
  have hlocal (z : ℝ × aZ) :
      (P =ᶠ[𝓝 z] L) ∨ (P =ᶠ[𝓝 z] R) := by
    by_cases hz : z.1 < 3 / 4
    · left
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
      dsimp only [P]
      split_ifs with kF
      · rfl
      · exact (adq w (by linarith) hw).symm
    · right
      have c4X : 1 / 2 < z.1 := by linarith
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds c4X] with w hw
      exact if_neg (not_le_of_gt hw)
  have dzi : Qm (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ P := by
    intro z
    rcases hlocal z with h | h
    · exact fhk.contMDiffAt.congr_of_eventuallyEq h
    · exact fTL.contMDiffAt.congr_of_eventuallyEq h
  refine ⟨P, dzi.contMDiffOn, ?_, ?_, ?_⟩
  · intro t _
    by_cases ht : t ≤ 1 / 2
    · simpa only [P, if_pos ht] using adjR t
    · simpa only [P, if_neg ht] using adjS t
  · have heq : (fun q => P (0, q)) = fun q => H₁ (0, q) := by
      funext q
      change (if (0 : ℝ) ≤ 1 / 2 then L (0, q) else R (0, q)) = _
      rw [if_pos (by norm_num)]
      change H₁ (Real.smoothTransition (4 * 0), q) = _
      rw [mul_zero, Real.smoothTransition.zero]
    rw [heq]
    exact adjN
  · have heq : (fun q => P (1, q)) = fun q => H₂ (1, e q) := by
      funext q
      change (if (1 : ℝ) ≤ 1 / 2 then L (1, q) else R (1, q)) = _
      rw [if_neg (by norm_num)]
      change H₂ (Real.smoothTransition (4 * 1 - 3), e q) = _
      rw [show (4 : ℝ) * 1 - 3 = 1 by norm_num, Real.smoothTransition.one]
    rw [heq]
    apply Eq.trans _ adjQ
    ext x
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨e q, hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨e.symm q, by simpa only [e.apply_symm_apply] using hq⟩
end PoincareMT.at2
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (mlu ijc)
end PoincareMT.Proofs.M09
end
section
open Set Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
private theorem rUl (f : (ℝ × ℝ) → ℝ × ℝ)
    {K : Set (ℝ × ℝ)} (hK : Qi K)
    (hfix : ∀ x, x ∉ K → f x = x) {x : ℝ × ℝ} (hx : x ∉ K) :
    fderiv ℝ f x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have heq : f =ᶠ[𝓝 x] id := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hfix y hy
  rw [heq.fderiv_eq, fderiv_id]
theorem rUm (f : (ℝ × ℝ) → ℝ × ℝ)
    (hf : Differentiable ℝ f) (hfix : ∀ u, f (u, 0) = (u, 0)) (u : ℝ) :
    fderiv ℝ f (u, 0) (1, 0) = (1, 0) := by
  have w8 : Qu (fun s : ℝ => (s, (0 : ℝ))) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ))
  have hd := (hf (u, 0)).hasFDerivAt.comp_hasDerivAt u w8
  have heq : f ∘ (fun s : ℝ => (s, (0 : ℝ))) = (fun s => (s, (0 : ℝ))) :=
    funext hfix
  rw [heq] at hd
  exact hd.unique w8
theorem adk7 (F : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    {K : Set (ℝ × ℝ)} (hK : Qi K)
    (hfix : ∀ x, x ∉ K → F x = x) (mJ : ∀ u, F (u, 0) = (u, 0))
    (u : ℝ) : 0 < (fderiv ℝ F (u, 0) (0, 1)).2 := by
  let c : ℝ → ℝ := fun s => (fderiv ℝ F (s, 0) (0, 1)).2
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := F.contDiff.fderiv_right (by simp)
  have hc : Qk ℝ ∞ c :=
    ((hD.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const).snd
  have hne (s : ℝ) : c s ≠ 0 := by
    let A := fderiv ℝ F (s, 0)
    have hcomp : (fderiv ℝ F.symm (F (s, 0))).comp A =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp (s, 0) (F.symm.contDiff.differentiable (by simp) _)
        (F.contDiff.differentiable (by simp) _)]
      have heq : (F.symm : (ℝ × ℝ) → ℝ × ℝ) ∘ F = id :=
        funext F.symm_apply_apply
      rw [heq, fderiv_id]
    have hi : Injective A := by
      intro v w hvw
      have hh := congrArg (fderiv ℝ F.symm (F (s, 0))) hvw
      simpa only [← ContinuousLinearMap.comp_apply, hcomp,
        ContinuousLinearMap.id_apply] using hh
    have dAn : A (1, 0) = (1, 0) :=
      rUm F (F.contDiff.differentiable (by simp)) mJ s
    intro hz
    let a := (A (0, 1)).1
    have heq : A (0, 1) = a • ((1, 0) : ℝ × ℝ) := by
      apply Prod.ext
      · simp [a]
      · simpa [c, A] using hz
    have hh : A (((0, 1) : ℝ × ℝ) - a • (1, 0)) = A 0 := by
      rw [map_sub, map_smul, dAn, heq, sub_self, map_zero]
    have hv := congrArg (Prod.snd : ℝ × ℝ → ℝ) (hi hh)
    norm_num at hv
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let v := max R u + 1
  have hvR : R < v := by dsimp [v]; linarith [le_max_left R u]
  have huv : u < v := by dsimp [v]; linarith [le_max_right R u]
  have hvK : (v, (0 : ℝ)) ∉ K := by
    intro hv
    have hh := (norm_fst_le (v, (0 : ℝ))).trans_lt (hbound _ hv)
    rw [Real.norm_eq_abs, abs_of_pos (hR.trans hvR)] at hh
    exact (not_lt_of_ge hvR.le) hh
  have hcv : c v = 1 := by
    dsimp only [c]
    rw [rUl F hK hfix hvK]
    rfl
  change 0 < c u
  by_contra hn
  have hzero : (0 : ℝ) ∈ Icc (c u) (c v) := ⟨le_of_not_gt hn, by rw [hcv]; norm_num⟩
  obtain ⟨w, _, hw⟩ := intermediate_value_Icc huv.le hc.continuous.continuousOn hzero
  exact hne w hw
theorem adk8
    (F : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hF : Qk ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2))
    {K : Set (ℝ × ℝ)} (hK : Qi K)
    (hfix : ∀ z x, x ∉ K → F z x = x)
    (mJ : ∀ z u, F z (u, 0) = (u, 0)) {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x : ℝ × ℝ, |x.2| < ε → F z x = x) :
    ∃ (a c : ℝ × ℝ → ℝ) (R m M : ℝ), 0 < R ∧ 0 < m ∧
      Qk ℝ ∞ a ∧ Qk ℝ ∞ c ∧
      (∀ z u w, fderiv ℝ (F z) (u, 0) w =
        (w.1 + a (z, u) * w.2, c (z, u) * w.2)) ∧
      (∀ p, m ≤ c p ∧ c p ≤ M) ∧
      (∀ z u, z ≤ 0 ∨ 1 ≤ z → a (z, u) = 0 ∧ c (z, u) = 1) ∧
      (∀ z u, R ≤ |u| → a (z, u) = 0 ∧ c (z, u) = 1) ∧
      Ja a ∧ Ja (fun p => c p - 1) := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p => fderiv ℝ (F p.1) (p.2, 0) (0, 1)
  have hunc : Qk ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1.1 q.2) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hV : Qk ℝ ∞ V := hunc.fderiv_apply
    (contDiff_snd.prodMk contDiff_const) contDiff_const (by simp)
  let a : ℝ × ℝ → ℝ := fun p => (V p).1
  let c : ℝ × ℝ → ℝ := fun p => (V p).2
  have ha : Qk ℝ ∞ a := hV.fst
  have hc : Qk ℝ ∞ c := hV.snd
  have hpos (p : ℝ × ℝ) : 0 < c p :=
    adk7 (F p.1) hK (hfix p.1) (mJ p.1) p.2
  have oA (z u : ℝ) (w : ℝ × ℝ) : fderiv ℝ (F z) (u, 0) w =
      (w.1 + a (z, u) * w.2, c (z, u) * w.2) := by
    have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul,
      rUm (F z) ((F z).contDiff.differentiable (by simp))
        (mJ z) u]
    ext <;> simp [a, c, V, mul_comm]
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  have oD (z u : ℝ) (hu : R ≤ |u|) : a (z, u) = 0 ∧ c (z, u) = 1 := by
    have huK : (u, (0 : ℝ)) ∉ K := by
      intro hp
      have hh := (norm_fst_le (u, (0 : ℝ))).trans_lt (hbound _ hp)
      rw [Real.norm_eq_abs] at hh
      exact (not_lt_of_ge hu) hh
    have hd := rUl (F z) hK (hfix z) huK
    simp [a, c, V, hd]
  have htime (z u : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) : a (z, u) = 0 ∧ c (z, u) = 1 := by
    have heq : (F z : (ℝ × ℝ) → ℝ × ℝ) =ᶠ[𝓝 (u, 0)] id := by
      have hn : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, 0), |x.2| < ε :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (by simpa using hε)
      filter_upwards [hn] with x hx
      exact aa9 z hz x hx
    have hd : fderiv ℝ (F z) (u, 0) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [heq.fderiv_eq, fderiv_id]
    simp [a, c, V, hd]
  let J : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-R) R
  have hJ : Qi J := isCompact_Icc.prod isCompact_Icc
  have hout (p : ℝ × ℝ) (hp : p ∉ J) : a p = 0 ∧ c p = 1 := by
    by_cases ht : p.1 ≤ 0 ∨ 1 ≤ p.1
    · exact htime p.1 p.2 ht
    · apply oD
      by_contra hs
      have hh := abs_lt.mp (lt_of_not_ge hs)
      exact hp ⟨⟨(lt_of_not_ge (not_or.mp ht).1).le,
        (lt_of_not_ge (not_or.mp ht).2).le⟩, ⟨hh.1.le, hh.2.le⟩⟩
  obtain ⟨m, hm, hmin⟩ := hJ.exists_forall_le' hc.continuous.continuousOn
    (fun p _ => hpos p)
  obtain ⟨M, _, hmax⟩ := (hJ.image hc.continuous).isBounded.exists_pos_norm_lt
  refine ⟨a, c, R, min m 1, max M 1, hR, lt_min hm zero_lt_one, ha, hc,
    oA, ?_, htime, oD, HasCompactSupport.intro hJ (fun p hp => (hout p hp).1),
    HasCompactSupport.intro hJ (fun p hp => sub_eq_zero.mpr (hout p hp).2)⟩
  intro p
  by_cases hp : p ∈ J
  · refine ⟨(min_le_left m 1).trans (hmin p hp), ?_⟩
    have hh := hmax (c p) ⟨p, hp, rfl⟩
    rw [Real.norm_eq_abs] at hh
    exact ((le_abs_self (c p)).trans hh.le).trans (le_max_left M 1)
  · rw [(hout p hp).2]
    exact ⟨min_le_right m 1, le_max_right M 1⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adkO
    (T : Qd
      ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)))
    {U V K : Set (ℝ × ℝ)} (hV : IsOpen V) (hVU : V ⊆ U)
    (hK : Qi K) (hKV : K ⊆ V)
    {w A R : ℝ} (hA : 0 < A) (hAw : A < w) (hR : 0 < R)
    (hsource : T.source = U ×ˢ {q : ℝ × ℝ | |q.2| < w})
    (apA : ∀ p, (T p).1 = p.1)
    (hT : Qp ℝ ∞ T T.source) (hInv : Qp ℝ ∞ T.symm T.target)
    (γ : (ℝ × ℝ) × ℝ → ℝ × ℝ) (hγ : Qk ℝ ∞ γ)
    (iJ : ∀ z ∈ V, ∀ u : ℝ, (z, γ (z, u)) ∈ T.target ∧
      0 < fderiv ℝ (fun p : (ℝ × ℝ) × ℝ => (T.symm (p.1, γ p)).2.1)
        (z, u) (0, 1) ∧ |(T.symm (z, γ (z, u))).2.2| < A)
    (htail : ∀ z ∈ V, ∀ u : ℝ, R ≤ |u| →
      T.symm (z, γ (z, u)) = (z, (u, 0)))
    (τ : ℝ × ℝ → ℝ) (hτ : Qk ℝ ∞ τ)
    (nrP : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1) (i61 : ∀ z, z ∉ K → τ z = 0) :
    ∃ F : (ℝ × ℝ) → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
      Qk ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => F p.1 p.2) ∧
      Qk ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (F p.1).symm p.2) ∧
      (∃ Q : Set (ℝ × ℝ), Qi Q ∧
        ∀ z x, x ∉ Q → F z x = x ∧ (F z).symm x = x) ∧
      (∀ z, Ja (fun x => F z x - x) ∧
        Ja (fun x => (F z).symm x - x)) ∧
      (∀ z, (∀ u, γ (z, u) = (T (z, (u, 0))).2) →
        ∀ x, F z x = x ∧ (F z).symm x = x) ∧
      ∀ z ∈ V, τ z = 1 →
        range (fun u : ℝ => F z (T (z, (u, 0))).2) =
          range (fun u : ℝ => γ (z, u)) := by
  let H : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.1, γ p)
  let ξ : (ℝ × ℝ) × ℝ → ℝ := fun p => (T.symm (H p)).2.1
  let η : (ℝ × ℝ) × ℝ → ℝ := fun p => (T.symm (H p)).2.2
  let D : (ℝ × ℝ) × ℝ → ℝ := fun p => fderiv ℝ ξ p (0, 1)
  have aae : Qp ℝ ∞ (fun p => T.symm (H p)) (V ×ˢ univ) :=
    hInv.comp (contDiff_fst.prodMk hγ).contDiffOn (fun p hp => (iJ p.1 hp.1 p.2).1)
  have hξ : Qp ℝ ∞ ξ (V ×ˢ univ) := aae.snd.fst
  have hη : Qp ℝ ∞ η (V ×ˢ univ) := aae.snd.snd
  have hder (z : ℝ × ℝ) (hz : z ∈ V) (u : ℝ) :
      Qu (fun v => ξ (z, v)) (D (z, u)) u :=
    j6P ((hξ.contDiffAt ((hV.prod isOpen_univ).mem_nhds
      ⟨hz, mem_univ _⟩)).differentiableAt (by simp)).hasFDerivAt
  have aix (f : (ℝ × ℝ) × ℝ → ℝ)
      (hf : Qp ℝ ∞ f (V ×ˢ univ)) :
      Qk ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => τ p.1 * f p) := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p.1 ∈ V
    · exact (hτ.comp contDiff_fst).contDiffAt.mul
        (hf.contDiffAt ((hV.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩))
    · have hpK : p.1 ∉ K := fun h => hp (hKV h)
      have hn : ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 p, q.1 ∉ K :=
        (hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hpK
      have hconst : Qw ℝ ∞ (fun _ : (ℝ × ℝ) × ℝ => (0 : ℝ)) p :=
        contDiffAt_const
      apply hconst.congr_of_eventuallyEq
      filter_upwards [hn] with q hq
      simp only [i61 q.1 hq, zero_mul]
  let P : (ℝ × ℝ) × ℝ → ℝ := fun p => p.2 + τ p.1 * (ξ p - p.2)
  have hP : Qk ℝ ∞ P :=
    contDiff_snd.add (aix (fun p => ξ p - p.2) (hξ.sub contDiffOn_snd))
  have ggp (z : ℝ × ℝ) (hz : z ∉ V) (u : ℝ) : P (z, u) = u := by
    simp only [P, i61 z (fun h => hz (hKV h)), zero_mul, add_zero]
  have ggK (z : ℝ × ℝ) (u : ℝ) (hu : R ≤ |u|) : P (z, u) = u := by
    by_cases hz : z ∈ V
    · have adkP : ξ (z, u) = u := congrArg (fun p => p.2.1) (htail z hz u hu)
      simp only [P, adkP, sub_self, mul_zero, add_zero]
    · exact ggp z hz u
  have hPpos (z : ℝ × ℝ) (u : ℝ) : 0 < deriv (fun v => P (z, v)) u := by
    by_cases hz : z ∈ V
    · have hdP : Qu (fun v => P (z, v))
          (1 + τ z * (D (z, u) - 1)) u := by
        convert! (hasDerivAt_id u).add (((hder z hz u).sub (hasDerivAt_id u)).const_mul (τ z))
      rw [hdP.deriv]
      convert iId (iJ z hz u).2.1 (nrP z) using 1
      ring
    · have heq : (fun v => P (z, v)) = id := funext (ggp z hz)
      rw [heq, deriv_id]
      exact zero_lt_one
  have f5L (z : ℝ × ℝ) : Surjective (fun u => P (z, u)) := by
    apply f3u
      (hP.continuous.comp (continuous_const.prodMk continuous_id)) (-R) R
    intro u hu
    apply ggK
    rcases hu with hl | hr
    · exact (by linarith : R ≤ -u).trans (neg_le_abs u)
    · exact hr.trans (le_abs_self u)
  let cXt := ez5 hP hPpos f5L
  have ggL (p : (ℝ × ℝ) × ℝ) : cXt p = (p.1, P p) :=
    mr7 hP hPpos f5L p
  have nrL (p : (ℝ × ℝ) × ℝ) : (cXt.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (cXt.apply_symm_apply p)
    simpa only [ggL] using h
  let G : (ℝ × ℝ) × ℝ → ℝ := fun p => (cXt.symm p).2
  have hG : Qk ℝ ∞ G := cXt.symm.contDiff.snd
  have bU0 (z : ℝ × ℝ) (u : ℝ) : P (z, G (z, u)) = u := by
    have h := congrArg Prod.snd (cXt.apply_symm_apply (z, u))
    rw [ggL] at h
    have hp : cXt.symm (z, u) = (z, G (z, u)) := Prod.ext (nrL _) rfl
    rw [hp] at h
    exact h
  have i60 (z : ℝ × ℝ) (u : ℝ) : G (z, P (z, u)) = u := by
    have h := congrArg Prod.snd (cXt.symm_apply_apply (z, u))
    rw [ggL] at h
    exact h
  have dh4 (z : ℝ × ℝ) (u : ℝ) (hu : R ≤ |u|) : G (z, u) = u := by
    simpa only [ggK z u hu] using i60 z u
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p => τ p.1 * η (p.1, G p)
  have hg : Qk ℝ ∞ g := aix (fun p => η (p.1, G p))
    (hη.comp (contDiff_fst.prodMk hG).contDiffOn (fun _ hp => ⟨hp.1, mem_univ _⟩))
  have fHJ (p : (ℝ × ℝ) × ℝ) : |g p| < A := by
    by_cases hz : p.1 ∈ V
    · simp only [g, abs_mul, abs_of_nonneg (nrP p.1).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (nrP p.1).2).trans_lt
        (iJ p.1 hz (G p)).2.2
    · simp only [g, i61 p.1 (fun h => hz (hKV h)), zero_mul, abs_zero]
      exact hA
  have ehJ (z : ℝ × ℝ) (u : ℝ) (hu : z ∉ K ∨ R ≤ |u|) : g (z, u) = 0 := by
    rcases hu with hz | hu
    · simp only [g, i61 z hz, zero_mul]
    · by_cases hz : z ∈ V
      · have adkQ : η (z, u) = 0 := congrArg (fun p => p.2.2) (htail z hz u hu)
        simp only [g, dh4 z u hu, adkQ, mul_zero]
      · simp only [g, i61 z (fun h => hz (hKV h)), zero_mul]
  obtain ⟨F, hF, hFi, hQ, b9W, nrM, nrN⟩ :=
    rUc T hK (fun _ hz => hVU (hKV hz)) hA hAw hR
      hsource apA hT hInv g hg fHJ ehJ
  refine ⟨F, hF, hFi, hQ, b9W, ?_, ?_⟩
  · intro z a8G x
    apply nrM z ?_ x
    intro u
    by_cases hz : z ∈ V
    · have hs : (z, (G (z, u), (0 : ℝ))) ∈ T.source := by
        rw [hsource]
        exact ⟨hVU hz, by change |(0 : ℝ)| < w; simpa using hA.trans hAw⟩
      have hf : H (z, G (z, u)) = T (z, (G (z, u), 0)) :=
        Prod.ext (apA (z, (G (z, u), 0))).symm (a8G _)
      have he : η (z, G (z, u)) = 0 := by
        dsimp only [η]
        rw [hf, T.left_inv hs]
      simp only [g, he, mul_zero]
    · exact ehJ z u (Or.inl (fun h => hz (hKV h)))
  · intro z hz fqM
    have hPξ (v : ℝ) : P (z, v) = ξ (z, v) := by
      dsimp only [P]
      rw [fqM]
      ring
    have afT (u : ℝ) : F z (T (z, (u, 0))).2 = γ (z, G (z, u)) := by
      have hp : H (z, G (z, u)) ∈ T.target := (iJ z hz _).1
      have nrO : (T.symm (H (z, G (z, u)))).1 = z := by
        have h := congrArg Prod.fst (T.right_inv hp)
        simpa only [apA, H] using h
      have hξG : ξ (z, G (z, u)) = u := by
        rw [← hPξ]
        exact bU0 z u
      have aEK : g (z, u) = η (z, G (z, u)) := by
        simp only [g, fqM, one_mul]
      have hinv : T.symm (H (z, G (z, u))) = (z, (u, g (z, u))) :=
        Prod.ext nrO (Prod.ext hξG aEK.symm)
      have hout : (T (z, (u, g (z, u)))).2 = γ (z, G (z, u)) := by
        rw [← hinv]
        exact congrArg Prod.snd (T.right_inv hp)
      exact (nrN z (hVU hz) u).trans hout
    apply Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨G (z, u), (afT u).symm⟩
    · rintro _ ⟨u, rfl⟩
      refine ⟨P (z, u), ?_⟩
      change F z (T (z, (P (z, u), 0))).2 = γ (z, u)
      rw [afT, i60]
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Metric Function Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
private theorem rUj
    (c : ℝ → ℝ × ℝ) (ρ : ℝ → ℝ) {a0 h u : ℝ}
    (hh : 0 < h) (kF : h < 1 / 2)
    (hc : ∀ v, |v - u| < 1 → c v = (v, 0)) :
    aFU ρ (fun i : ℤ => c (a0 + h * i)) ((u - a0) / h) = (u, 0) := by
  let j : ℤ := ⌊(u - a0) / h + 1 / 2⌋
  let B : ℝ := a0 + h * j
  have cku : (j : ℝ) ≤ (u - a0) / h + 1 / 2 := Int.floor_le _
  have cGq : (u - a0) / h + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have gut : u - h / 2 < B := by
    have hd := (div_lt_iff₀ hh).mp
      (show (u - a0) / h < (j : ℝ) + 1 / 2 by linarith)
    dsimp [B]
    nlinarith
  have jvg : B ≤ u + h / 2 := by
    have hd := (le_div_iff₀ hh).mp
      (show (j : ℝ) - 1 / 2 ≤ (u - a0) / h by linarith)
    dsimp [B]
    nlinarith
  have iJ (v : ℝ) (hv : v ∈ Icc (B - h) (B + h)) : |v - u| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hv.1, hv.2]
  have aeH : a0 + h * ((j - 1 : ℤ) : ℝ) = B - h := by
    simp only [Int.cast_sub, Int.cast_one]
    dsimp [B]
    ring
  have hnext : a0 + h * ((j + 1 : ℤ) : ℝ) = B + h := by
    simp only [Int.cast_add, Int.cast_one]
    dsimp [B]
    ring
  have hc0 := hc B (iJ B ⟨by linarith, by linarith⟩)
  have hcm := hc (B - h) (iJ (B - h) ⟨le_rfl, by linarith⟩)
  have hcp := hc (B + h) (iJ (B + h) ⟨by linarith, le_rfl⟩)
  change aIp ρ (c B) (c B - c (a0 + h * ((j - 1 : ℤ) : ℝ)))
    (c (a0 + h * ((j + 1 : ℤ) : ℝ)) - c B) ((u - a0) / h - j) = (u, 0)
  rw [aeH, hnext, hc0, hcm, hcp]
  ext <;> dsimp [aIp, B] <;> field_simp <;> ring
theorem adk6
    (C : (ℝ × ℝ) × ℝ → ℝ × ℝ) (hC : Qk ℝ ∞ C)
    {R : ℝ} (_hR : 0 < R)
    (hTail : ∀ z u, R ≤ |u| → C (z, u) = (u, 0))
    (T : Qd
      ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)))
    (hInv : Qp ℝ ∞ T.symm T.target)
    {K : Set (ℝ × ℝ)} (hK : Qi K)
    (bGD : ∀ z ∈ K, ∀ u, (z, C (z, u)) ∈ T.target)
    (rUk : ∀ z ∈ K, ∀ u, T.symm (z, C (z, u)) = (z, (u, 0)))
    {A : ℝ} (hA : 0 < A) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ a0 h : ℝ, 0 < h → h < η → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ ρ : ℝ → ℝ, Qk ℝ ∞ ρ →
          (∀ s, δ ≤ |s| → ρ s = |s|) →
          (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
          (∀ s, |deriv ρ s| ≤ 1) →
          let G : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p =>
            aFU ρ (fun i : ℤ => C (p.1, a0 + h * i))
              ((p.2 - a0) / h)
          Qk ℝ ∞ G ∧
            (∀ z u, R + 2 ≤ |u| → G (z, u) = (u, 0)) ∧
            (∀ z, (∀ u, C (z, u) = (u, 0)) → ∀ u, G (z, u) = (u, 0)) ∧
            ∀ z ∈ K, ∀ u,
              (z, G (z, u)) ∈ T.target ∧
                0 < fderiv ℝ
                  (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (T.symm p).2.1)
                  (z, G (z, u)) (0, deriv (fun v => G (z, v)) u) ∧
                |(T.symm (z, G (z, u))).2.2| < A := by
  let D : (ℝ × ℝ) × ℝ → ℝ × ℝ :=
    fun p => fderiv ℝ (fun v => C (p.1, v)) p.2 1
  have hD : Qk ℝ ∞ D := by
    have hunc : Qk ℝ ∞
        (Function.uncurry (fun p : (ℝ × ℝ) × ℝ => fun u => C (p.1, u))) :=
      hC.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hunc.fderiv_apply (n := ∞) contDiff_snd contDiff_const (by simp)
  have hd (z : ℝ × ℝ) (u : ℝ) : Qu (fun v => C (z, v)) (D (z, u)) u :=
    ((hC.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) u).hasFDerivAt.hasDerivAt
  let P : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => (T.symm p).2.1
  let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => (T.symm p).2.2
  have hP : Qp ℝ ∞ P T.target := hInv.snd.fst
  have hH : Qp ℝ ∞ H T.target := hInv.snd.snd
  have atI (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) :
      fderiv ℝ P (z, C (z, u)) (0, D (z, u)) = 1 := by
    have hp : HasFDerivAt P (fderiv ℝ P (z, C (z, u))) (z, C (z, u)) :=
      (hP.contDiffAt (T.open_target.mem_nhds (bGD z hz u))).differentiableAt
        (by simp) |>.hasFDerivAt
    have hconst : HasFDerivAt (fun _ : ℝ => z)
        (0 : ℝ →L[ℝ] (ℝ × ℝ)) u := hasFDerivAt_const z u
    have hcomp : Qu (fun v => P (z, C (z, v)))
        (fderiv ℝ P (z, C (z, u)) (0, D (z, u))) u := by
      simpa [Function.comp_def] using
        (hp.comp u (hconst.prodMk (hd z u).hasFDerivAt)).hasDerivAt
    have r8 (v : ℝ) : P (z, C (z, v)) = v :=
      congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) (rUk z hz v)
    have hid : Qu (fun v : ℝ => v) 1 u := hasDerivAt_id u
    exact (hid.unique (by simpa only [r8] using hcomp)).symm
  let S : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) →
      (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.1.1, p.2.1)
  let B := S ⁻¹' T.target
  let J : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ :=
    fun p => fderiv ℝ P (S p) (0, p.2.2)
  let N : ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun p => H (S p)
  have hS : Qk ℝ ∞ S := contDiff_fst.fst.prodMk contDiff_snd.fst
  have hB : IsOpen B := T.open_target.preimage hS.continuous
  have hfd : Qr (fun p => fderiv ℝ P p) T.target :=
    hP.continuousOn_fderiv_of_isOpen T.open_target (by simp)
  have hJ : Qr J B :=
    (hfd.comp hS.continuous.continuousOn (fun _ hp => hp)).clm_apply
      (continuous_const.prodMk continuous_snd.snd).continuousOn
  have hN : Qr N B :=
    hH.continuousOn.comp hS.continuous.continuousOn (fun _ hp => hp)
  let W := (B ∩ J ⁻¹' Ioi 0) ∩ (B ∩ N ⁻¹' Ioo (-A) A)
  have hW : IsOpen W :=
    (hJ.isOpen_inter_preimage hB isOpen_Ioi).inter
      (hN.isOpen_inter_preimage hB isOpen_Ioo)
  have hbase (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) :
      ((z, u), (C (z, u), D (z, u))) ∈ W := by
    have hzero : H (z, C (z, u)) = 0 :=
      congrArg (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) (rUk z hz u)
    refine ⟨⟨bGD z hz u, ?_⟩, ⟨bGD z hz u, ?_⟩⟩
    · change 0 < fderiv ℝ P (z, C (z, u)) (0, D (z, u))
      rw [atI z hz u]
      norm_num
    · change -A < H (z, C (z, u)) ∧ H (z, C (z, u)) < A
      rw [hzero]
      exact ⟨by linarith, hA⟩
  let M : ℝ := R + 2
  let F : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p => (p, (C p, D p))
  have hF : Ql F := continuous_id.prodMk (hC.continuous.prodMk hD.continuous)
  have hcompact : Qi (F '' (K ×ˢ Icc (-M) M)) :=
    (hK.prod isCompact_Icc).image hF
  have lU : F '' (K ×ˢ Icc (-M) M) ⊆ W := by
    rintro q ⟨⟨z, u⟩, ⟨hz, _⟩, rfl⟩
    exact hbase z hz u
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_thickening_subset_open hW lU
  obtain ⟨η, hη, cP6, aWf⟩ :=
    adkI hK (l := -M) (u := M)
      (c := fun z u => C (z, u)) (d := fun z u => D (z, u))
      hC.continuous.continuousOn (fun z _ u _ => hd z u) hD.continuous.continuousOn hε
  refine ⟨η, hη, cP6, ?_⟩
  intro a0 h hh cQ δ hδ aqE ρ hρ htail hbound hder
  dsimp only
  let G : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun p =>
    aFU ρ (fun i : ℤ => C (p.1, a0 + h * i)) ((p.2 - a0) / h)
  have kF : h < 1 / 2 := cQ.trans cP6
  have aeu (i : ℤ) : Qk ℝ ∞ (fun z => C (z, a0 + h * i)) :=
    hC.comp (contDiff_id.prodMk contDiff_const)
  have hG : Qk ℝ ∞ G :=
    (gNE hδ aqE htail hbound hρ aeu).comp
      (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const h))
  have mJ (z : ℝ × ℝ) (u : ℝ) (hu : R + 1 < |u|) : G (z, u) = (u, 0) := by
    apply rUj (fun v => C (z, v)) ρ hh kF
    intro v hv
    apply hTail z v
    have hsum : |u| ≤ |v - u| + |v| := by
      simpa only [sub_zero, abs_sub_comm] using (_root_.abs_sub_le u v 0)
    linarith
  have hmem (z : ℝ × ℝ) (hz : z ∈ K) (u : ℝ) :
      ((z, u), (G (z, u), deriv (fun v => G (z, v)) u)) ∈ W := by
    by_cases hu : u ∈ Icc (-M) M
    · have lZ := aWf a0 h hh cQ δ hδ aqE ρ
        (hρ.differentiable (by simp)) htail hbound hder z hz u hu
      apply hthick
      apply Metric.mem_thickening_iff.mpr
      refine ⟨F (z, u), ⟨(z, u), ⟨hz, hu⟩, rfl⟩, ?_⟩
      change dist ((z, u), (G (z, u), deriv (fun v => G (z, v)) u))
        ((z, u), (C (z, u), D (z, u))) < ε
      rw [dist_prod_same_left, Prod.dist_eq]
      exact max_lt lZ.1 (by simpa only [dist_eq_norm] using lZ.2)
    · have abo : R + 2 < |u| := lt_of_not_ge (fun h => hu (abs_le.mp h))
      have hopen : IsOpen {v : ℝ | R + 1 < |v|} :=
        isOpen_lt continuous_const continuous_abs
      have hn : ∀ᶠ v : ℝ in 𝓝 u, R + 1 < |v| :=
        hopen.mem_nhds (show R + 1 < |u| by linarith)
      have heq : (fun v => G (z, v)) =ᶠ[𝓝 u] (fun v => C (z, v)) := by
        filter_upwards [hn] with v hv
        rw [mJ z v hv, hTail z v (by linarith)]
      have hv : G (z, u) = C (z, u) := heq.eq_of_nhds
      have hdG : deriv (fun v => G (z, v)) u = D (z, u) :=
        heq.deriv_eq.trans (hd z u).deriv
      rw [hv, hdG]
      exact hbase z hz u
  refine ⟨hG, ?_, ?_, ?_⟩
  · intro z u hu
    exact mJ z u (by linarith)
  · intro z a8G u
    exact rUj (fun v => C (z, v)) ρ hh kF
      (fun v _ => a8G v)
  · intro z hz u
    have hq := hmem z hz u
    exact ⟨hq.1.1, hq.1.2, abs_lt.mpr hq.2.2⟩
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qe E] [Qj ℝ E] {n : ℕ}
def cNj (p : Polygon E n) (a b : Fin n) : Set E :=
  ⋃ i : Fin (atr a b),
    p.edgeSet ℝ (aN4 a (atr a b) i.castSucc)
theorem g1y (p : Polygon E n) (a b : Fin n) :
    cNj p a b ⊆ p.boundary ℝ := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact bGN p _ hi
theorem adoN (p : Polygon E n) (a b : Fin n) :
    Qi (cNj p a b) :=
  isCompact_iUnion (fun _ => eYH p _)
private theorem adoO (a b : Fin n) (hab : b ≠ a) :
    0 < atr a b := by
  by_contra h
  have hz : atr a b = 0 := by omega
  have hreach := cUs a b
  rw [hz] at hreach
  exact hab hreach.symm
private theorem nsD (p : Polygon E n) (a b : Fin n) (hab : b ≠ a)
    (i : Fin (atr a b + 1)) :
    p (aN4 a (atr a b) i) ∈ cNj p a b := by
  have hd := adoO a b hab
  refine Fin.lastCases ?_ (fun j => ?_) i
  · let j : Fin (atr a b) := ⟨atr a b - 1, by omega⟩
    have hj : j.succ = Fin.last (atr a b) := by
      apply Fin.ext
      dsimp [j]
      omega
    apply mem_iUnion.mpr
    refine ⟨j, ?_⟩
    rw [← hj, ez6]
    exact msf p _
  · exact mem_iUnion.mpr ⟨j, iIg p _⟩
theorem rVj (p : Polygon E n) (a b : Fin n)
    (hab : b ≠ a) :
    p a ∈ cNj p a b ∧ p b ∈ cNj p a b := by
  have ha := nsD p a b hab 0
  have hb := nsD p a b hab (Fin.last (atr a b))
  constructor
  · simpa only [msk] using ha
  · simpa only [f3w, cUs] using hb
theorem adoP (p : Polygon E n) (a b : Fin n) (hab : b ≠ a) :
    cNj p a b ∪ cNj p b a = p.boundary ℝ := by
  apply subset_antisymm
  · exact union_subset (g1y p a b)
      (g1y p b a)
  · intro x hx
    obtain ⟨i, hi⟩ := (cK0 p x).mp hx
    have hindex : i ∈
        range (fun j : Fin (atr a b) =>
          aN4 a (atr a b) j.castSucc) ∪
        range (fun j : Fin (atr b a) =>
          aN4 b (atr b a) j.castSucc) :=
      (msm a b hab).2.symm ▸ mem_univ i
    rcases hindex with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, hi⟩)
theorem amq.polygonCyclicPathBoundary_inter {p : Polygon E n}
    (hp : amq p) (a b : Fin n) (hab : b ≠ a) :
    cNj p a b ∩ cNj p b a = {p a, p b} := by
  have j6 (c d : Fin n) (i : Fin (atr c d)) {x : E}
      (hx : x ∈ ({p (aN4 c (atr c d) i.castSucc),
        p (finRotate n (aN4 c (atr c d) i.castSucc))} : Set E)) :
      ∃ l, l ∈ range (aN4 c (atr c d)) ∧ x = p l := by
    rcases hx with hx | hx
    · exact ⟨_, ⟨i.castSucc, rfl⟩, hx⟩
    · refine ⟨_, ⟨i.succ, rfl⟩, ?_⟩
      rw [ez6]
      exact hx
  apply subset_antisymm
  · rintro x ⟨hxA, hxB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxA
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxB
    have hij : aN4 a (atr a b) i.castSucc ≠
        aN4 b (atr b a) j.castSucc := by
      intro h
      exact Set.disjoint_left.mp (msm a b hab).1
        ⟨i, rfl⟩ ⟨j, h.symm⟩
    have rP := hp.bt3 _ _ hij ⟨hi, hj⟩
    obtain ⟨l, hl, hxl⟩ := j6 a b i rP.1
    obtain ⟨r, hr, hxr⟩ := j6 b a j rP.2
    have hlr : l = r := hp.aTP (hxl.symm.trans hxr)
    subst r
    have cxW : l ∈ ({a, b} : Set (Fin n)) :=
      (qst a b hab) ▸ ⟨hl, hr⟩
    rcases cxW with rfl | rfl
    · exact Or.inl hxl
    · exact Or.inr hxl
  · have hA := rVj p a b hab
    have hB := rVj p b a hab.symm
    rintro x (rfl | rfl)
    · exact ⟨hA.1, hB.2⟩
    · exact ⟨hA.2, hB.1⟩
theorem amq.vertex_mem_polygonCyclicPathBoundary_iff {p : Polygon E n}
    (hp : amq p) (a b : Fin n) (hab : b ≠ a) (i : Fin n) :
    p i ∈ cNj p a b ↔ atr a i ≤ atr a b := by
  constructor
  · intro hi
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    apply (j6S a _ (cK1 a b) i).mp
    rcases (hp.aVV i _).mp hj with hi | hi
    · exact ⟨j.castSucc, hi.symm⟩
    · refine ⟨j.succ, ?_⟩
      rw [ez6]
      exact hi.symm
  · intro hi
    obtain ⟨j, hj⟩ :=
      (j6S a _ (cK1 a b) i).mpr hi
    rw [← hj]
    exact nsD p a b hab j
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Function Set
open scoped ContDiff Manifold Topology NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qe E] [Qj ℝ E]
variable [FiniteDimensional ℝ E]
theorem nrY (D : ℝ → E ≃ₘ[ℝ] E)
    (hD : Qk ℝ ∞ (fun p : ℝ × E => D p.1 p.2)) :
    Qk ℝ ∞ (fun p : ℝ × E => (D p.1).symm p.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let x := (D p.1).symm p.2
  have hcomp : (fderiv ℝ (D p.1).symm (D p.1 x)).comp
      (fderiv ℝ (D p.1) x) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp x ((D p.1).symm.contDiff.differentiable (by simp) _)
      ((D p.1).contDiff.differentiable (by simp) _)]
    have heq : (D p.1).symm ∘ D p.1 = id := funext (D p.1).symm_apply_apply
    rw [heq, fderiv_id]
  have hi : Injective (fderiv ℝ (D p.1) x) := by
    intro u v huv
    have h := congrArg (fderiv ℝ (D p.1).symm (D p.1 x)) huv
    simpa only [← ContinuousLinearMap.comp_apply, hcomp,
      ContinuousLinearMap.id_apply] using h
  obtain ⟨e, hsource, he, hInv⟩ := qsU
    (fun q : ℝ × E => D q.1 q.2) (p.1, x) hD.contDiffAt hi
  have hep : e (p.1, x) = p := by
    rw [he]
    simp only [x, (D p.1).apply_symm_apply, Prod.mk.eta]
  have iFJ : Qw ℝ ∞ e.symm p := by
    simpa only [x, (D p.1).apply_symm_apply, Prod.mk.eta] using hInv
  apply (contDiffAt_snd.comp p iFJ).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds (hep ▸ e.map_source hsource)] with y hy
  have hright := e.right_inv hy
  rw [he] at hright
  have htime : (e.symm y).1 = y.1 := by
    simpa only using congrArg (Prod.fst : ℝ × E → ℝ) hright
  have hvalue : D (e.symm y).1 (e.symm y).2 = y.2 := congrArg Prod.snd hright
  rw [htime] at hvalue
  apply (D y.1).injective
  change D y.1 ((D y.1).symm y.2) = D y.1 (e.symm y).2
  rw [(D y.1).apply_symm_apply]
  exact hvalue.symm
theorem rUr
    (F : ℝ × E → E) (hF : Qk ℝ ∞ F) {c : ℝ≥0} (hc : c < 1)
    (lZ : ∀ t x,
      ‖fderiv ℝ (fun y => F (t, y)) x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ D : ℝ → E ≃ₘ[ℝ] E,
      (∀ t x, D t x = F (t, x)) ∧
      Qk ℝ ∞ (fun p : ℝ × E => D p.1 p.2) ∧
      Qk ℝ ∞ (fun p : ℝ × E => (D p.1).symm p.2) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hexists (t : ℝ) : ∃ e : E ≃ₜ E,
      (e : E → E) = (fun x => F (t, x)) ∧
      Qk ℝ ∞ e ∧ Qk ℝ ∞ e.symm :=
    Poincare.Analysis.Calculus.guL
      (hF.comp (contDiff_const.prodMk contDiff_id)) hc (lZ t)
  choose e he hs hi using hexists
  let D : ℝ → E ≃ₘ[ℝ] E := fun t =>
    { toEquiv := (e t).toEquiv
      contMDiff_toFun := (hs t).contMDiff
      contMDiff_invFun := (hi t).contMDiff }
  have hvalue (t : ℝ) (x : E) : D t x = F (t, x) := congrFun (he t) x
  have hD : Qk ℝ ∞ (fun p : ℝ × E => D p.1 p.2) := by
    have heq : (fun p : ℝ × E => D p.1 p.2) = F := funext fun p => hvalue p.1 p.2
    rw [heq]
    exact hF
  exact ⟨D, hvalue, hD, nrY D hD⟩
end PoincareMT.M25.abJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem l5E (a : ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d) :
    ∃ D : Qo CylModel CylModel e8 e8 ∞,
      (∀ p : e8,
        D p = (p.1, p.2 + d * Real.smoothTransition ((p.2 - a) / δ))) ∧
      (∀ q : aZ, StrictMono (fun t : ℝ => (D (q, t)).2)) := by
  let k : ℝ → ℝ := fun t => t + d * Real.smoothTransition ((t - a) / δ)
  have hk : Qk ℝ ∞ k := contDiff_id.add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ)))
  have dU9 : StrictMono k := by
    intro s t hst
    have hstep := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right hδ).mpr (sub_le_sub_right hst.le a))
    exact add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_left hstep hd)
  have eVQ : Function.Surjective k := by
    intro y
    have hleft : k (y - d) ≤ y := by
      have hstep := mul_le_mul_of_nonneg_left
        (Real.smoothTransition.le_one ((y - d - a) / δ)) hd
      dsimp [k]
      linarith
    have hright : y ≤ k y :=
      le_add_of_nonneg_right (mul_nonneg hd (Real.smoothTransition.nonneg _))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (sub_le_self y hd)
      hk.continuous.continuousOn ⟨hleft, hright⟩
    exact ⟨t, ht⟩
  have czG (t : ℝ) : Qu k
      (1 + d * (deriv Real.smoothTransition ((t - a) / δ) / δ)) t := by
    have hs := (((Real.smoothTransition.contDiff :
      ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp))
      ((t - a) / δ)).hasDerivAt
    convert (hasDerivAt_id t).add ((hs.comp t
      (((hasDerivAt_id t).sub_const a).div_const δ)).const_mul d) using 1 <;>
      first | rfl | simp [div_eq_mul_inv]
  have hkpos (t : ℝ) :
      0 < 1 + d * (deriv Real.smoothTransition ((t - a) / δ) / δ) := by
    have hnonneg := Real.smoothTransition.monotone.deriv_nonneg (x := (t - a) / δ)
    positivity
  obtain ⟨D, hD⟩ := izj (fun p : e8 => k p.2)
    (hk.contMDiff.comp contMDiff_snd) (fun _ => ⟨dU9.injective, eVQ⟩)
    (fun p => ⟨_, (hkpos p.2).ne', czG p.2⟩)
  refine ⟨D, hD, ?_⟩
  intro q s t hst
  simpa only [hD] using dU9 hst
theorem adu8 {l b c r : ℝ}
    (hlb : l < b) (hbc : b < c) (hcr : c < r) :
    ∃ (ρ : ℝ) (D : Qo CylModel CylModel e8 e8 ∞),
      0 < ρ ∧
      (∀ p : e8, (D p).1 = p.1) ∧
      (∀ q : aZ, StrictMono (fun t : ℝ => (D (q, t)).2)) ∧
      (∀ p : e8, p.2 ≤ l ∨ r ≤ p.2 → D p = p) ∧
      (∀ p : e8, |p.2 - b| < ρ → D p = (p.1, p.2 + (c - b))) := by
  let δL := (b - l) / 2
  let aR := (c + r) / 2
  let δR := (r - c) / 2
  have hδL : 0 < δL := by dsimp [δL]; linarith
  have hδR : 0 < δR := by dsimp [δR]; linarith
  have hcR : c < aR := by dsimp [aR]; linarith
  obtain ⟨L, hL, ntp⟩ := l5E l hδL (sub_pos.mpr hbc).le
  obtain ⟨R, hR, fe5⟩ := l5E aR hδR (sub_pos.mpr hbc).le
  have l4T (p : e8) (hp : p.2 ≤ l) : L p = p := by
    rw [hL, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hδL.le)]
    simp only [mul_zero, add_zero, Prod.eta]
  have fXO (p : e8) (hp : p.2 ≤ aR) : R p = p := by
    rw [hR, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hδR.le)]
    simp only [mul_zero, add_zero, Prod.eta]
  have eVR (p : e8) (hp : l + δL ≤ p.2) :
      L p = (p.1, p.2 + (c - b)) := by
    rw [hL, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδL).mpr (by linarith)), mul_one]
  have fgF (p : e8) (hp : r ≤ p.2) :
      R p = (p.1, p.2 + (c - b)) := by
    rw [hR, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδR).mpr (by dsimp [δR, aR]; linarith)), mul_one]
  have izk (p : e8) : (R.symm p).1 = p.1 := by
    have h := R.apply_symm_apply p
    rw [hR] at h
    simpa only using congrArg Prod.fst h
  have adu9 (q : aZ) : StrictMono (fun t : ℝ => (R.symm (q, t)).2) := by
    intro s t hst
    apply (fe5 q).lt_iff_lt.mp
    have hs : R (q, (R.symm (q, s)).2) = (q, s) := by
      rw [show (q, (R.symm (q, s)).2) = R.symm (q, s) from
        Prod.ext (izk (q, s)).symm rfl, R.apply_symm_apply]
    have ht : R (q, (R.symm (q, t)).2) = (q, t) := by
      rw [show (q, (R.symm (q, t)).2) = R.symm (q, t) from
        Prod.ext (izk (q, t)).symm rfl, R.apply_symm_apply]
    simpa only [hs, ht] using hst
  let ρ := min δL δR
  have hρ : 0 < ρ := lt_min hδL hδR
  refine ⟨ρ, L.trans R.symm, hρ, ?_, ?_, ?_, ?_⟩
  · intro p
    change (R.symm (L p)).1 = p.1
    rw [izk, hL]
  · intro q s t hst
    have hs := adu9 q ((ntp q) hst)
    change (R.symm (L (q, s))).2 < (R.symm (L (q, t))).2
    simpa only [hL] using hs
  · intro p hp
    change R.symm (L p) = p
    apply R.injective
    change R (R.symm (L p)) = R p
    rw [R.apply_symm_apply]
    rcases hp with hp | hp
    · rw [l4T p hp, fXO p (hp.trans (by linarith))]
    · rw [eVR p (by dsimp [δL]; linarith), fgF p hp]
  · intro p hp
    have hlo := (abs_lt.mp hp).1
    have hhi := (abs_lt.mp hp).2
    have hρL : ρ ≤ δL := min_le_left _ _
    have hρR : ρ ≤ δR := min_le_right _ _
    change R.symm (L p) = (p.1, p.2 + (c - b))
    apply R.injective
    change R (R.symm (L p)) = R (p.1, p.2 + (c - b))
    rw [R.apply_symm_apply, eVR p (by dsimp [δL] at *; linarith),
      fXO _ (by dsimp [aR, δR] at *; linarith)]
end PoincareMT.aOB
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.ae2
abbrev domain : Opens e8 :=
  ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
noncomputable def dCe (U : Opens M)
    (e : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) domain U ∞)
    (q₀ : aZ) : ae2 (U : Set M) := by
  classical
  let z₀ : domain := ⟨(q₀, 1 / 2), mem_univ _, by norm_num⟩
  let f : e8 → M :=
    Subtype.val.extend (fun z : domain => (e z : M)) (fun _ => (e z₀ : M))
  let g : M → e8 :=
    Subtype.val.extend (fun x : U => (e.symm x : e8)) (fun _ => z₀)
  have hf (z : domain) : f z = (e z : M) := Subtype.val_injective.extend_apply _ _ z
  have hg (x : U) : g x = (e.symm x : e8) :=
    Subtype.val_injective.extend_apply _ _ x
  let h : (aZ × Ioo (0 : ℝ) 1) ≃ₜ domain :=
    (((Homeomorph.Set.univ aZ).symm).prodCongr
      (Homeomorph.refl (Ioo (0 : ℝ) 1))).trans
      (Homeomorph.Set.prod (univ : Set aZ) (Ioo (0 : ℝ) 1)).symm
  refine { homeomorph := h.trans e.toHomeomorph
           coordinate := f
           aLn := fun z => (hf (h z)).symm
           av5 := ?_
           inverse := g
           auh := ?_
           tA := ?_
           z7 := ?_
           yF := ?_ }
  · intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := (⟨z, hz⟩ : domain))).mp
    have heq : (fun w : domain => f w) = (fun w => (e w : M)) := funext hf
    rw [heq]
    exact (contMDiff_subtype_val.comp e.contMDiff).contMDiffAt
  · intro x hx
    rw [hg ⟨x, hx⟩]
    exact (e.symm ⟨x, hx⟩).property
  · intro z hz
    rw [hf ⟨z, hz⟩, hg (e ⟨z, hz⟩)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)
  · intro x hx
    rw [hg ⟨x, hx⟩, hf (e.symm ⟨x, hx⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp
    have heq : (fun y : U => g y) = (fun y => (e.symm y : e8)) :=
      funext hg
    rw [heq]
    exact (contMDiff_subtype_val.comp e.symm.contMDiff).contMDiffAt
@[simp] theorem rWX (U : Opens M)
    (e : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) domain U ∞)
    (q₀ : aZ) (z : domain) :
    (dCe U e q₀).coordinate z = e z := by
  simp only [dCe, Subtype.val_injective.extend_apply]
@[simp] theorem afDi (U : Opens M)
    (e : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) domain U ∞)
    (q₀ : aZ) (x : U) :
    (dCe U e q₀).inverse x = e.symm x := by
  simp only [dCe, Subtype.val_injective.extend_apply]
theorem fPw (U : Opens M)
    (e : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) domain U ∞)
    (q₀ : aZ) :
    (dCe U e q₀).asu =
      range (fun q : aZ => (e ⟨(q, 1 / 2), mem_univ _, by norm_num⟩ : M)) := by
  ext x
  constructor
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, h⟩
    have ht' : t = 1 / 2 := ht
    subst t
    exact ⟨q, (rWX U e q₀
      ⟨(q, 1 / 2), mem_univ _, by norm_num⟩).symm.trans h⟩
  · rintro ⟨q, rfl⟩
    exact ⟨(q, 1 / 2), ⟨mem_univ _, rfl⟩,
      rWX U e q₀ ⟨(q, 1 / 2), mem_univ _, by norm_num⟩⟩
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
theorem ntk (h : e8 → ℝ)
    (hh : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (hpos : ∀ q : aZ, 0 < deriv (fun t : ℝ => h (q, t)) 0) :
    ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ (∀ p : e8, (F p).1 = p.1) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, h (q, t)) := by
  have aIm (f : e8 → ℝ)
      (hf : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) :
      Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : e8 => deriv (fun t : ℝ => f (p.1, t)) p.2) := by
    intro p
    let a : e8 → ℝ → ℝ := fun z t => f (z.1, t)
    have ha : Qm (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry a) :=
      hf.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
    have hd := ha.contMDiffAt.mfderiv a Prod.snd
      (contMDiff_snd.contMDiffAt (x := p)) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    rw [inTangentCoordinates_model_space] at hd
    have hv := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
    simpa only [mfderiv_eq_fderiv, fderiv_eq_deriv_mul, mul_one, a] using hv
  let α : aZ → ℝ := fun q => deriv (fun t : ℝ => h (q, t)) 0
  let β : aZ → ℝ := fun q => h (q, 0)
  have deW (q : aZ) : 0 < α q := hpos q
  have hα : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ α :=
    (aIm h hh).comp (contMDiff_id.prodMk contMDiff_const)
  have hβ : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ β :=
    hh.comp (contMDiff_id.prodMk contMDiff_const)
  let e : e8 → ℝ := fun p => (h p - β p.1) / α p.1 - p.2
  have he : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ e :=
    ((hh.sub (hβ.comp contMDiff_fst)).div₀ (hα.comp contMDiff_fst)
      (fun p => (hpos p.1).ne')).sub contMDiff_snd
  have he0 (q : aZ) : e (q, 0) = 0 := by simp [e, β]
  have he1 (q : aZ) : deriv (fun t : ℝ => e (q, t)) 0 = 0 := by
    have hdh : Qu (fun t : ℝ => h (q, t)) (α q) 0 :=
      (((hh.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
        (by simp)) 0).hasDerivAt
    have hd := ((hdh.sub_const (β q)).div_const (α q)).sub (hasDerivAt_id (0 : ℝ))
    have hde := hd.deriv
    change deriv (fun t => e (q, t)) 0 = α q / α q - 1 at hde
    rw [div_self (deW q).ne', sub_self] at hde
    exact hde
  let a : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have ha : Qk ℝ ∞ (a : ℝ → ℝ) := a.contDiff
  obtain ⟨C, hC⟩ := a.hasCompactSupport.deriv.exists_bound_of_continuous
    (ha.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let δ := (2 * (C + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let U : Set e8 :=
    {p | |deriv (fun t : ℝ => e (p.1, t)) p.2| < δ}
  have hU : IsOpen U := isOpen_lt ((aIm e he).continuous.abs) continuous_const
  have hzero : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    change |deriv (fun t : ℝ => e (q, t)) 0| < δ
    rw [he1, abs_zero]
    exact hδ
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qi (univ : Set aZ))
    (isCompact_singleton : Qi ({0} : Set ℝ)) hU hzero
  obtain ⟨d, hd, hdv⟩ := Metric.isOpen_iff.mp hv 0 (hz (by simp))
  have hed (q : aZ) (t : ℝ) (ht : |t| < d) :
      |deriv (fun s : ℝ => e (q, s)) t| ≤ δ := by
    have hqt : (q, t) ∈ U := huv ⟨hu (mem_univ q),
      hdv (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
    exact hqt.le
  let r := d / 2
  have hr : 0 < r := half_pos hd
  have hrd : r < d := half_lt_self hd
  let b : ℝ → ℝ := fun t => a (t / r)
  have hb : Qk ℝ ∞ b := ha.comp (contDiff_id.div_const r)
  have hb0 (t : ℝ) (ht : r ≤ |t|) : b t = 0 := by
    apply a.zero_of_le_dist
    change 1 ≤ dist (t / r) 0
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr (by simpa using ht)
  have hb1 (t : ℝ) (ht : |t| < r / 2) : b t = 1 := by
    apply a.one_of_mem_closedBall
    change dist (t / r) 0 ≤ 1 / 2
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr (by linarith)
  have hbd (t : ℝ) : |deriv b t| ≤ C / r := by
    have hd := ((ha.differentiable (by simp) (t / r)).hasDerivAt).comp t
      ((hasDerivAt_id t).div_const r)
    have heq : deriv b t = deriv a (t / r) / r := by
      convert hd.deriv using 1 <;> simp [b, div_eq_mul_inv, Function.comp_def]
    rw [heq, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using hC (t / r)) hr.le
  have gwb (q : aZ) (t : ℝ) (ht : |t| ≤ r) : |e (q, t)| ≤ δ * r := by
    have hdiff : ∀ t ∈ Metric.ball (0 : ℝ) d,
        DifferentiableAt ℝ (fun s => e (q, s)) t := fun t _ =>
      ((he.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable (by simp)) t
    have hbound : ∀ t ∈ Metric.ball (0 : ℝ) d,
        ‖deriv (fun s => e (q, s)) t‖ ≤ δ := by
      intro t ht
      exact hed q t (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    have hmv := (convex_ball (0 : ℝ) d).norm_image_sub_le_of_norm_deriv_le
      hdiff hbound (Metric.mem_ball_self hd)
      (show t ∈ Metric.ball (0 : ℝ) d by
        simpa [Metric.mem_ball, Real.dist_eq] using ht.trans_lt hrd)
    rw [he0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left ht hδ.le)
  let k : e8 → ℝ := fun p => p.2 + b p.2 * e p
  have hk : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ k :=
    contMDiff_snd.add ((hb.contMDiff.comp contMDiff_snd).mul he)
  have czG (q : aZ) (t : ℝ) :
      Qu (fun s => k (q, s))
        (1 + (deriv b t * e (q, t) + b t * deriv (fun s => e (q, s)) t)) t := by
    exact (hasDerivAt_id t).add (((hb.differentiable (by simp) t).hasDerivAt).mul
      (((he.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
        (by simp) t).hasDerivAt))
  have hkeq (q : aZ) (t : ℝ) (ht : r ≤ |t|) : k (q, t) = t := by
    simp [k, hb0 t ht]
  have hkpos (q : aZ) (t : ℝ) : 0 < deriv (fun s => k (q, s)) t := by
    by_cases ht : |t| ≤ r
    · have yJ : |deriv b t * e (q, t) + b t * deriv (fun s => e (q, s)) t| ≤ 1 / 2 := by
        calc
          _ ≤ |deriv b t| * |e (q, t)| + |b t| * |deriv (fun s => e (q, s)) t| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ (C / r) * (δ * r) + 1 * δ := by
            exact add_le_add
              (mul_le_mul (hbd t) (gwb q t ht) (abs_nonneg _) (div_nonneg hC0 hr.le))
              (mul_le_mul
                (by simpa only [b, abs_of_nonneg a.nonneg] using a.le_one (x := t / r))
                (hed q t (ht.trans_lt hrd)) (abs_nonneg _) zero_le_one)
          _ = 1 / 2 := by
            dsimp [δ]
            field_simp [hr.ne', ne_of_gt (show 0 < C + 1 by linarith)]
      rw [(czG q t).deriv]
      have hl := (abs_le.mp yJ).1
      linarith
    · have hloc : (fun s => k (q, s)) =ᶠ[𝓝 t] id := by
        have hn : ∀ᶠ z in 𝓝 t, r < |z| := continuous_abs.continuousAt.eventually
          (lt_mem_nhds (lt_of_not_ge ht))
        filter_upwards [hn] with z hz using hkeq q z hz.le
      rw [((hasDerivAt_id t).congr_of_eventuallyEq hloc).deriv]
      norm_num
  have eVQ (q : aZ) : Function.Surjective (fun t : ℝ => k (q, t)) := by
    intro y
    let T := r + |y| + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hrT : r ≤ T := by dsimp [T]; linarith [abs_nonneg y]
    have hneg : k (q, -T) = -T :=
      hkeq q (-T) (by simpa [abs_neg, abs_of_pos hT] using hrT)
    have aeB : k (q, T) = T := hkeq q T (by simpa [abs_of_pos hT] using hrT)
    have hy : y ∈ Icc (k (q, -T)) (k (q, T)) := by
      rw [hneg, aeB]
      constructor <;> dsimp [T] <;> linarith [neg_abs_le y, le_abs_self y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (neg_le_self hT.le)
      (hk.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hy
    exact ⟨t, ht⟩
  obtain ⟨K, hK⟩ := izj k hk
    (fun q => ⟨(strictMono_of_deriv_pos (hkpos q)).injective, eVQ q⟩)
    (fun p => ⟨deriv (fun t => k (p.1, t)) p.2, (hkpos p.1 p.2).ne',
      (((hk.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
        (by simp)) p.2).hasDerivAt⟩)
  let L : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ := {
    toFun := fun p => (p.1, α p.1 * p.2 + β p.1)
    invFun := fun p => (p.1, (p.2 - β p.1) / α p.1)
    left_inv := by
      intro p
      refine Prod.ext rfl ?_
      dsimp
      field_simp [(deW p.1).ne']; ring
    right_inv := by
      intro p
      refine Prod.ext rfl ?_
      dsimp
      field_simp [(deW p.1).ne']; ring
    contMDiff_toFun := contMDiff_fst.prodMk
      (((hα.comp contMDiff_fst).mul contMDiff_snd).add (hβ.comp contMDiff_fst))
    contMDiff_invFun := contMDiff_fst.prodMk
      ((contMDiff_snd.sub (hβ.comp contMDiff_fst)).div₀
        (hα.comp contMDiff_fst) (fun p => (hpos p.1).ne')) }
  refine ⟨r / 2, K.trans L, half_pos hr, ?_, ?_⟩
  · intro p
    change (K p).1 = p.1
    rw [hK]
  · intro q t ht
    change L (K (q, t)) = (q, h (q, t))
    rw [hK]
    refine Prod.ext ?_ ?_
    · rfl
    change α q * (t + b t * ((h (q, t) - β q) / α q - t)) + β q = h (q, t)
    rw [hb1 t ht, one_mul]
    field_simp [(deW q).ne']; ring
end PoincareMT.aOB
end
section
universe u
namespace PoincareMT
theorem advB : advC.{u} := by
  intro h75 h79
  exact ⟨{ smooth := h75, topological := h79 }⟩
end PoincareMT
end
section
universe u
namespace PoincareMT
def advU : Prop :=
  ∀ (_A : ntw.{u}), Nonempty (rXc.{u})
def advV : Prop := Nonempty (rXc.{u})
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def qK8 : Prop :=
  ∀ (M : Type u) [Qb M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [Qf (Qa ℝ (Fin 3)) M]
    (P : dsW (M := M)),
    gQy P
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def rXb : Prop :=
  ∀ (M : Type u) [Qb M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [Qf (Qa ℝ (Fin 3)) M]
    [SimplyConnectedSpace M]
    (P : dsW (M := M))
    (S : gQx P),
    Nonempty (ntv P S)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
structure advL {M : Type u} [Qb M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [Qf (Qa ℝ (Fin 3)) M]
    (P : dsW (M := M))
    (S : gQx P)
    (T : ntv P S) where
  identification : M ≃ₜ aBi
end PoincareMT
end
section
open Set Metric
namespace OpenPartialHomeomorph
variable {E : Type*} [Qe E] [Qj Real E]
  [ProperSpace E] [Nontrivial E]
omit [Nontrivial E] in
theorem cnm (e : Qd E E)
    (hs : closedBall (0 : E) 1 ⊆ e.source) :
    closure (e '' ball (0 : E) 1) = e '' closedBall (0 : E) 1 := by
  have hK : Qi (e '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn.mono hs)
  refine Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hK.isClosed) ?_
  have hf : Qr e (closure (ball (0 : E) 1)) := by
    rw [closure_ball (0 : E) (by norm_num : (1 : Real) ≠ 0)]
    exact e.continuousOn.mono hs
  simpa only [closure_ball (0 : E) (by norm_num : (1 : Real) ≠ 0)] using hf.image_closure
theorem qnw
    (e : Qd E E) (hdim : 1 < Module.rank Real E)
    (hs : closedBall (0 : E) 1 ⊆ e.source)
    {Omega : Set E} (aoV : IsOpen Omega) (hconn : IsConnected Omega)
    (hbounded : Bornology.IsBounded Omega)
    (cW : e '' sphere (0 : E) 1 = frontier Omega) :
    e '' closedBall (0 : E) 1 = closure Omega := by
  let K := e '' closedBall (0 : E) 1
  have hK : Qi K :=
    (isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn.mono hs)
  have hinner : e '' ball (0 : E) 1 = interior K := e.cbD hs rfl
  have arA : frontier Omega = frontier K :=
    cW.symm.trans (e.bF5 hs rfl)
  have zuC : IsPreconnected (interior K) := by
    rw [← hinner]
    exact (convex_ball (0 : E) 1).isPreconnected.image e
      (e.continuousOn.mono (ball_subset_closedBall.trans hs))
  have zuD : IsConnected Kᶜ := e.moQ hdim hs
  have zuE : ¬Bornology.IsBounded Kᶜ := by
    intro h
    apply NormedSpace.unbounded_univ Real E
    simpa only [union_compl_self] using hK.isBounded.union h
  have hcover : interior K ∪ Kᶜ = (frontier K)ᶜ := by
    rw [compl_frontier_eq_union_interior, hK.isClosed.isOpen_compl.interior_eq]
  have zuF : Omega = interior K :=
    Poincare.Topology.zuG aoV hconn hbounded arA
      isOpen_interior hK.isClosed.isOpen_compl zuC zuD.isPreconnected
      (disjoint_left.mpr fun x hx hx' => hx' (interior_subset hx)) hcover zuE
  rw [zuF, ← hinner]
  exact (e.cnm hs).symm
end OpenPartialHomeomorph
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
theorem zJG {b s : Real} (hb : 0 < b) (hs : 0 < s) :
    ∃ H : Real ≃ₘ[Real] Real, StrictMono H ∧
      (∀ t ≤ -1, H t = t) ∧ (∀ t, 0 ≤ t → H t = b + s * t) := by
  let d := min (1 : Real) (b / (s + 1))
  have hd : 0 < d := lt_min zero_lt_one (div_pos hb (by linarith))
  have hd1 : d ≤ 1 := min_le_left _ _
  have hds : d * (s + 1) ≤ b :=
    (le_div_iff₀ (show 0 < s + 1 by linarith)).mp (min_le_right _ _)
  have hab : -d / 2 ≤ b - s * d / 2 := by nlinarith
  let A : Real ≃ₘ[Real] Real := {
    toEquiv := {
      toFun := fun t => t / d + 1 / 2
      invFun := fun t => (t - 1 / 2) * d
      left_inv := by intro t; field_simp; ring
      right_inv := by intro t; field_simp; ring }
    contMDiff_toFun := ((contDiff_id.div_const d).add contDiff_const).contMDiff
    contMDiff_invFun := ((contDiff_id.sub contDiff_const).mul contDiff_const).contMDiff }
  let D := dfe.mtB hab hd (mul_pos hs hd)
  let H := A.trans D
  have hH (t : Real) : H t =
      dfe.dff (-d / 2) (b - s * d / 2) d (s * d) (t / d + 1 / 2) := rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · apply (dfe.qt8 hab hd (mul_pos hs hd)).comp
    intro x y hxy
    change x / d + 1 / 2 < y / d + 1 / 2
    linarith [(div_lt_div_iff_of_pos_right hd).mpr hxy]
  · intro t ht
    rw [hH, dfe.mtC]
    · field_simp
      ring
    · have hdiv : t / d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
      linarith
  · intro t ht
    rw [hH, dfe.mtD]
    · field_simp
      ring
    · have hdiv : 0 ≤ t / d := div_nonneg ht hd.le
      linarith
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
def bYp (x : E3) : S2 := by
  classical
  exact if hx : x = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
    else ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
theorem gOU {x : E3} (hx : x ≠ 0) :
    (bYp x : E3) = ‖x‖⁻¹ • x := by simp [bYp, hx]
@[simp] theorem zQH (p : S2) : bYp p = p := by
  apply Subtype.ext
  rw [gOU (ne_zero_of_mem_unit_sphere p), norm_eq_of_mem_sphere p]
  simp
theorem iJe {x : E3} (hx : x ≠ 0) :
    Qq (𝓡 3) (𝓡 2) ∞ bYp x := by
  let U : Opens E3 := ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩
  have hn : Qm (𝓡 3) 𝓘(Real, Real) ∞ (fun y : U => ‖(y : E3)‖) := by
    intro y
    exact (contDiffAt_norm Real y.property).contMDiffAt.comp y (contMDiff_subtype_val y)
  have hs : Qm (𝓡 3) (𝓡 3) ∞ (fun y : U => ‖(y : E3)‖⁻¹ • (y : E3)) :=
    (hn.inv₀ (fun y => norm_ne_zero_iff.mpr y.property)).smul contMDiff_subtype_val
  have hd : Qm (𝓡 3) (𝓡 2) ∞ (fun y : U => bYp y) := by
    have ht := hs.codRestrict_sphere (n := 2) (fun y => by
      rw [← gOU y.property]
      exact (bYp y).property)
    apply ht.congr
    intro y
    exact Subtype.ext (gOU y.property)
  exact (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp (hd ⟨x, hx⟩)
theorem zQI
    {F : E2 → E3} {r : Real} (hr : 1 < r)
    (o9 : MapsTo F (closedBall (0 : E2) r \ ball 0 1) (sphere (0 : E3) 1))
    {q : E2} (hq : q ∈ sphere (0 : E2) 1) (hF : DifferentiableAt Real F q) :
    fderiv Real (fun x => (bYp (F x) : E3)) q = fderiv Real F q := by
  have iJh : q ∈ closedBall (0 : E2) r \ ball 0 1 := by
    refine ⟨closedBall_subset_closedBall hr.le (sphere_subset_closedBall hq), ?_⟩
    exact fun h => (ne_of_lt (mem_ball.mp h)) (mem_sphere.mp hq)
  have hFq : F q ≠ 0 := ne_zero_of_mem_unit_sphere ⟨F q, o9 iJh⟩
  have r8 : Qw Real ∞ (fun y : E3 => (bYp y : E3)) (F q) :=
    ((contMDiff_coe_sphere (n := 2) (m := ∞)).contMDiffAt.comp (F q)
      (iJe hFq)).contDiffAt
  have hdiff := (r8.differentiableAt (by simp)).comp q hF
  have heq : EqOn (fun x => (bYp (F x) : E3)) F
      (closedBall (0 : E2) r \ ball 0 1) := by
    intro x hx
    exact congrArg Subtype.val (zQH ⟨F x, o9 hx⟩)
  exact zQA hr heq hq hdiff hF
theorem zQJ
    {F : E2 → E3} {r : Real} (hr : 1 < r)
    (o9 : MapsTo F (closedBall (0 : E2) r \ ball 0 1) (sphere (0 : E3) 1))
    {q : E2} (hq : q ∈ sphere (0 : E2) 1) (hF : Qw Real ∞ F q)
    (hinj : Injective (fderiv Real F q)) :
    Injective (mfderiv (𝓡 2) (𝓡 2) (bYp ∘ F) q) := by
  have iJh : q ∈ closedBall (0 : E2) r \ ball 0 1 := by
    refine ⟨closedBall_subset_closedBall hr.le (sphere_subset_closedBall hq), ?_⟩
    exact fun h => (ne_of_lt (mem_ball.mp h)) (mem_sphere.mp hq)
  have hFq : F q ≠ 0 := ne_zero_of_mem_unit_sphere ⟨F q, o9 iJh⟩
  have r8 := (iJe hFq).comp q hF.contMDiffAt
  have hcoe := contMDiff_coe_sphere (n := 2) (m := ∞) (E := E3)
  have hchain := mfderiv_comp q (hcoe.mdifferentiable (by simp) _)
    (r8.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hchain
  have hder : fderiv Real (Subtype.val ∘ (bYp ∘ F)) q =
      fderiv Real F q := zQI hr o9 hq
        (hF.differentiableAt (by simp))
  rw [hder] at hchain
  intro v w hvw
  apply hinj
  rw [hchain]
  exact congrArg (mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3)
    ((bYp ∘ F) q)) hvw
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing.Model
private abbrev E2 := Qa Real (Fin 2)
theorem mvi
    {U : Set E2} (hU : IsOpen U) (h0 : (0 : E2) ∈ U)
    {a b H : E2 → Real} {c : Real}
    (ha : Qp Real ∞ a U) (hb : Qp Real ∞ b U)
    (ha0 : a 0 ≠ 0) (hb0 : b 0 ≠ 0)
    (zF : ∀ q ∈ U, H q = c + a q * (q 0)^2 + b q * (q 1)^2) :
    ∃ e : Qd E2 E2, ∃ s t : Real,
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧
      0 ∈ e.source ∧ e 0 = 0 ∧ MapsTo e e.source U ∧
      Qp Real ∞ e e.source ∧ Qp Real ∞ e.symm e.target ∧
      ∀ x ∈ e.source, H (e x) = c + s * (x 0)^2 + t * (x 1)^2 := by
  obtain ⟨s, hs, hsa⟩ : ∃ s : Real, (s = -1 ∨ s = 1) ∧ 0 < s * a 0 := by
    rcases lt_or_gt_of_ne ha0 with hn | hp
    · exact ⟨-1, Or.inl rfl, by nlinarith⟩
    · exact ⟨1, Or.inr rfl, by nlinarith⟩
  obtain ⟨t, ht, htb⟩ : ∃ t : Real, (t = -1 ∨ t = 1) ∧ 0 < t * b 0 := by
    rcases lt_or_gt_of_ne hb0 with hn | hp
    · exact ⟨-1, Or.inl rfl, by nlinarith⟩
    · exact ⟨1, Or.inr rfl, by nlinarith⟩
  have has : Qp Real ∞ (fun q => s * a q) U := contDiffOn_const.mul ha
  have hbt : Qp Real ∞ (fun q => t * b q) U := contDiffOn_const.mul hb
  have zOG : {q | 0 < s * a q} ∈ 𝓝 (0 : E2) :=
    (has.continuousOn 0 h0).continuousAt (hU.mem_nhds h0) |>.preimage_mem_nhds
      (Ioi_mem_nhds hsa)
  have zOH : {q | 0 < t * b q} ∈ 𝓝 (0 : E2) :=
    (hbt.continuousOn 0 h0).continuousAt (hU.mem_nhds h0) |>.preimage_mem_nhds
      (Ioi_mem_nhds htb)
  let V := U ∩ (interior {q | 0 < s * a q} ∩ interior {q | 0 < t * b q})
  have hV : IsOpen V := hU.inter (isOpen_interior.inter isOpen_interior)
  have h0V : (0 : E2) ∈ V :=
    ⟨h0, mem_interior_iff_mem_nhds.mpr zOG, mem_interior_iff_mem_nhds.mpr zOH⟩
  have haV (q : E2) (hq : q ∈ V) : 0 < s * a q :=
    interior_subset (s := {q | 0 < s * a q}) hq.2.1
  have hbV (q : E2) (hq : q ∈ V) : 0 < t * b q :=
    interior_subset (s := {q | 0 < t * b q}) hq.2.2
  obtain ⟨e, he0, hez, heV, he, hei, aae⟩ :=
    Poincare.Analysis.Calculus.Morse.qvi hV h0V
      ((has.mono inter_subset_left).sqrt (fun q hq => (haV q hq).ne'))
      ((hbt.mono inter_subset_left).sqrt (fun q hq => (hbV q hq).ne'))
      (Real.sqrt_pos.mpr hsa).ne' (Real.sqrt_pos.mpr htb).ne'
  refine ⟨e, s, t, hs, ht, he0, hez, fun x hx => (heV hx).1, he, hei, ?_⟩
  intro x hx
  obtain ⟨hae, hbe⟩ := aae x hx
  have ha2 : (s * a (e x)) * (e x 0)^2 = (x 0)^2 := by
    simpa only [mul_pow, Real.sq_sqrt (haV _ (heV hx)).le] using
      congrArg (fun y : Real => y^(2 : Nat)) hae
  have hb2 : (t * b (e x)) * (e x 1)^2 = (x 1)^2 := by
    simpa only [mul_pow, Real.sq_sqrt (hbV _ (heV hx)).le] using
      congrArg (fun y : Real => y^(2 : Nat)) hbe
  rw [zF _ (heV hx).1]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> nlinarith
end Poincare.Manifold.kG.Saddle.af4.Closing.Model
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev P2 := Real × E2
def toE2 (y : E3) : E2 := WithLp.toLp 2 ![y 0, y 1]
def toE3 (x : E2) (c : Real) : E3 := WithLp.toLp 2 ![x 0, x 1, c]
private theorem toE2_toE3 (x : E2) (c : Real) : toE2 (toE3 x c) = x := by
  ext i
  fin_cases i <;> rfl
private theorem toE3_toE2 (y : E3) : toE3 (toE2 y) (y 2) = y := by
  ext i
  fin_cases i <;> rfl
private theorem toE3_height (x : E2) (c : Real) : (toE3 x c) 2 = c := rfl
def slice (S : Set E2) (c : Real) : Set E3 :=
  {y | toE2 y ∈ S ∧ y 2 = c}
private def iIX : E3 ≃L[Real] (Real × E2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => (y 2, toE2 y)
      invFun := fun z => toE3 z.2 z.1
      left_inv := by
        intro y
        ext i
        fin_cases i <;> rfl
      right_inv := by
        intro z
        apply Prod.ext
        · rfl
        · ext i
          fin_cases i <;> rfl
      map_add' := by
        intro y z
        apply Prod.ext
        · simp
        · ext i
          fin_cases i <;> simp [toE2]
      map_smul' := by
        intro c y
        apply Prod.ext
        · simp
        · ext i
          fin_cases i <;> simp [toE2] }
private theorem zMN (y : E3) :
    iIX y = (y 2, toE2 y) := by
  rfl
private theorem zMO (z : P2) :
    iIX.symm z = toE3 z.2 z.1 := by
  rfl
theorem j6j
    (Φ : Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hΦ : Qk Real ∞ (fun z : Real × E2 => Φ z.1 z.2))
    (hΦinv : Qk Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2)) :
    ∃ H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y : E3, H y = toE3 (Φ (y 2) (toE2 y)) (y 2)) ∧
      (∀ y : E3, H.symm y = toE3 ((Φ (y 2)).symm (toE2 y)) (y 2)) ∧
      (∀ y : E3, (H y) 2 = y 2) ∧
      (∀ (S : Set E2) (c : Real), H '' (slice S c) =
        slice (Φ c '' S) c) := by
  let P : Qo
      𝓘(Real, P2) 𝓘(Real, P2) P2 P2 ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, Φ z.1 z.2)
      invFun := fun z => (z.1, (Φ z.1).symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
    contMDiff_toFun := by
      apply ContDiff.contMDiff
      exact contDiff_fst.prodMk hΦ
    contMDiff_invFun := by
      apply ContDiff.contMDiff
      exact contDiff_fst.prodMk hΦinv }
  let C : Qo 𝓘(Real, P2) (𝓡 3) P2 E3 ∞ :=
    iIX.symm.toDiffeomorph
  let H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞ := (C.symm.trans P).trans C
  have hC (z : P2) : C z = toE3 z.2 z.1 := by
    change iIX.symm z = _
    exact zMO z
  have hCs (y : E3) : C.symm y = (y 2, toE2 y) := by
    change iIX y = _
    exact zMN y
  have hH (y : E3) : H y =
      toE3 (Φ (y 2) (toE2 y)) (y 2) := by
    change C (P (C.symm y)) = _
    rw [hCs]
    exact hC _
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · intro y
    change C (P.symm (C.symm y)) = _
    rw [hCs]
    exact hC _
  · intro y
    rw [hH]
    rfl
  · intro S c
    ext y
    constructor
    · rintro ⟨x, ⟨hxS, hxc⟩, rfl⟩
      rw [hH]
      rw [hxc]
      refine ⟨⟨toE2 x, hxS, ?_⟩, ?_⟩
      · exact (toE2_toE3 _ _).symm
      · rfl
    · rintro ⟨hy, hyc⟩
      obtain ⟨x, hx, hxy⟩ := hy
      refine ⟨toE3 x c, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · simpa only [toE2_toE3] using hx
        · exact toE3_height x c
      · rw [hH]
        simp only [toE3_height, toE2_toE3]
        rw [hxy, ← hyc]
        exact toE3_toE2 y
theorem zMP
    (Φ : Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) {I : Set Real} (L : Real → Set E2)
    (H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ (S : Set E2) (c : Real), H '' slice S c =
      slice (Φ (χ c) '' S) c) :
    H '' (⋃ c ∈ I, slice (L c) c) =
      ⋃ c ∈ I, slice (Φ (χ c) '' L c) c := by
  rw [image_iUnion]
  apply iUnion_congr
  intro c
  rw [image_iUnion]
  apply iUnion_congr
  intro hc
  exact hH (L c) c
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
theorem zKo : Qi dr4 :=
  (isCompact_Icc.image (fro 1)).union
    (isCompact_Icc.image (fro (-1)))
theorem zKq : Qi ezE :=
  (isCompact_Icc.image (fro 1)).union
    (isCompact_Icc.image (fro (-1)))
theorem zKl : IsConnected dr4 := by
  have hab : bUB ≤ (3 / 5 : Real) := le_of_lt
    (f3N.2.trans (by norm_num))
  apply ((isConnected_Icc hab).image _ (fro 1).continuousOn).union
    ?_ ((isConnected_Icc hab).image _ (fro (-1)).continuousOn)
  exact ⟨bM4 1 bUB, ⟨bUB, ⟨le_rfl, hab⟩, rfl⟩,
    ⟨bUB, ⟨le_rfl, hab⟩, qu3 zKw (-1) 1⟩⟩
theorem zKm : IsConnected ezE := by
  have hab : bt6 ≤ (1 : Real) := eAe.2.le
  apply ((isConnected_Icc hab).image _ (fro 1).continuousOn).union
    ?_ ((isConnected_Icc hab).image _ (fro (-1)).continuousOn)
  exact ⟨bM4 1 bt6, ⟨bt6, ⟨le_rfl, hab⟩, rfl⟩,
    ⟨bt6, ⟨le_rfl, hab⟩, qu3 zKx (-1) 1⟩⟩
theorem qvb {q : E2} (hq : q ∈ dr4) :
    a68 q ∈ Icc bUB (3 / 5) := by
  rcases hq with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · rwa [gOD (by norm_num) ((ee8 z).mpr (Or.inl hz))]
  · rwa [gOD (by norm_num) ((ee8 z).mpr (Or.inl hz))]
theorem quS {q : E2} (hq : q ∈ ezE) :
    a68 q ∈ Icc bt6 1 := by
  rcases hq with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · rwa [gOD (by norm_num) ((ee8 z).mpr (Or.inr hz))]
  · rwa [gOD (by norm_num) ((ee8 z).mpr (Or.inr hz))]
theorem zKv {q : E2} (hq : q ∈ dr4) : (4 / 5 : Real) ≤ ‖q‖ := by
  have hz := qvb hq
  have hl := f3N.1
  have he := (frm q).mp (fqT ▸ Or.inl hq)
  have hprod : 0 ≤ ((3 / 5 : Real) - a68 q) *
      ((3 / 5 : Real) + a68 q) := mul_nonneg (by linarith [hz.2]) (by linarith [hz.1])
  nlinarith [norm_nonneg q]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
def height (p : S2) : Real := shear (3 / 10) p 2
theorem bga (p : S2) : height p =
    (p : E3) 2 + ((p : E3) 0)^2 + ((p : E3) 1)^2 + (3 / 10) * (p : E3) 0 :=
  mtO _ _
private def f3J (p : E3) : E3 →L[Real] Real :=
  EuclideanSpace.proj (𝕜 := Real) 2 + (2 * p 0) • EuclideanSpace.proj (𝕜 := Real) 0 +
    (2 * p 1) • EuclideanSpace.proj (𝕜 := Real) 1 +
    (3 / 10 : Real) • EuclideanSpace.proj (𝕜 := Real) 0
private theorem iIN (p : E3) :
    HasFDerivAt (fun p : E3 => p 2 + (p 0)^2 + (p 1)^2 + (3 / 10) * p 0)
      (f3J p) p := by
  convert! (((EuclideanSpace.proj (𝕜 := Real) (2 : Fin 3)).hasFDerivAt.add
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).hasFDerivAt.pow 2)).add
    ((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 3)).hasFDerivAt.pow 2)).add
    ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 3)).hasFDerivAt.const_mul (3 / 10 : Real)) using 1
  simp [f3J]
theorem bYb : Qm (𝓡 2) 𝓘(Real, Real) ∞ height := by
  have hs : Qk Real ∞
      (fun p : E3 => p 2 + (p 0)^2 + (p 1)^2 + (3 / 10) * p 0) := by fun_prop
  rw [show height =
    (fun p : E3 => p 2 + (p 0)^2 + (p 1)^2 + (3 / 10) * p 0) ∘
      (Subtype.val : S2 → E3) from funext bga]
  exact hs.contMDiff.comp (contMDiff_coe_sphere (n := 2))
theorem iIO (p : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ↔
      ∀ w : E3, inner Real (p : E3) w = 0 →
        w 2 + 2 * (p : E3) 0 * w 0 + 2 * (p : E3) 1 * w 1 + (3 / 10) * w 0 = 0 := by
  let D := mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → E3) p
  have hrange : D.range = (Real ∙ (p : E3))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have hcomp : mfderiv (𝓡 2) 𝓘(Real, Real) height p =
      (f3J p).comp D := by
    have heq : height =
        (fun p : E3 => p 2 + (p 0)^2 + (p 1)^2 + (3 / 10) * p 0) ∘ Subtype.val :=
      funext bga
    rw [heq, mfderiv_comp p (iIN p).differentiableAt.mdifferentiableAt
      ((contMDiff_coe_sphere (n := 2) (m := ∞) p).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, (iIN p).fderiv]
  rw [hcomp]
  constructor
  · intro hp w hw
    have hw' : w ∈ D.range := hrange ▸
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw)
    obtain ⟨u, rfl⟩ := hw'
    exact congrArg (fun L : Qc (𝓡 2) p →L[Real] Real => L u) hp
  · intro hw
    ext u
    have hmem : D u ∈ (Real ∙ (p : E3))ᗮ := hrange ▸ (show D u ∈ D.range from ⟨u, rfl⟩)
    exact hw (D u) (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem)
private theorem f3K (p w : E3) :
    inner Real p w = p 0 * w 0 + p 1 * w 1 + p 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
theorem c3K {p : S2}
    (hp : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0) :
    (p : E3) 1 = 0 ∧
      (p : E3) 0 * (2 * (p : E3) 2 - 1) + (3 / 10) * (p : E3) 2 = 0 := by
  have hy := (iIO p).mp hp (vector (-(p : E3) 1) ((p : E3) 0) 0)
    (by rw [f3K]; simp; ring)
  have hx := (iIO p).mp hp (vector ((p : E3) 2) 0 (-(p : E3) 0))
    (by rw [f3K]; simp; ring)
  simp only [c3L, drX, cKR] at hy hx
  constructor <;> nlinarith
theorem mrv (p : S2) (hp : height p = 1) :
    mfderiv (𝓡 2) 𝓘(Real, Real) height p ≠ 0 := by
  intro hc
  obtain ⟨hy, qu6⟩ := c3K hc
  have hn : ((p : E3) 0)^2 + ((p : E3) 1)^2 + ((p : E3) 2)^2 = 1 := by
    have hn := EuclideanSpace.norm_sq_eq (p : E3)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    exact hn.symm
  rw [bga] at hp
  have hx : (p : E3) 0 = bUA ((p : E3) 2) := by
    dsimp [bUA]
    nlinarith
  have hrad : bjH ((p : E3) 2) = 0 := by
    dsimp [bjH]
    rw [← hx]
    rw [hy] at hn
    nlinarith
  have hzc : (p : E3) 2 * (200 * ((p : E3) 2)^2 - 300 * (p : E3) 2 + 109) = 0 := by
    rw [hx] at qu6
    dsimp [bUA] at qu6
    nlinarith
  have hz0 : (p : E3) 2 ≠ 0 := by
    intro hz
    simp [hz, bjH, bUA] at hrad
  have afR := (mul_eq_zero.mp hzc).resolve_left hz0
  rcases (zKi _).mp hrad with hz | hz | hz | hz
  · have bLR : (p : E3) 2 < 0 := hz ▸ f3N.2
    nlinarith [sq_nonneg ((p : E3) 2)]
  · rw [hz] at afR
    norm_num at afR
  · have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 19)
    rw [hz] at afR
    dsimp [bt6] at afR
    nlinarith
  · rw [hz] at afR
    norm_num at afR
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
open Poincare.LinearAlgebra
theorem zIb
    (f : S2 -> E3) (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ N : S2 -> S2, Qm (𝓡 2) (𝓡 2) ∞ N ∧
      ∀ (p : S2) (w : E3),
        (∀ u, inner Real w (mfderiv (𝓡 2) (𝓡 3) f p u) = 0) ↔
          ∃ c : Real, w = c • (N p : E3) := by
  obtain ⟨G, hG, arT⟩ := qnE f hf.contMDiff
  let n : S2 -> E3 := fun p => eYa (fderiv Real G p) p
  have hn : Qm (𝓡 2) (𝓡 3) ∞ n :=
    (qnD hG).contMDiff.comp contMDiff_coe_sphere
  have hn0 (p : S2) : n p ≠ 0 := zIc _ _ (by simp)
    (moY hf hG arT p)
  let N : S2 -> S2 := fun p => ⟨‖n p‖⁻¹ • n p, by
    simp [norm_smul, norm_ne_zero_iff.mpr (hn0 p)]⟩
  have hnorm : Qm (𝓡 2) 𝓘(Real, Real) ∞ (fun p => ‖n p‖) := by
    intro p
    exact (contDiffAt_norm Real (hn0 p)).contMDiffAt.comp p (hn p)
  have hN : Qm (𝓡 2) (𝓡 2) ∞ N :=
    ((hnorm.inv₀ (fun p => norm_ne_zero_iff.mpr (hn0 p))).smul hn).codRestrict_sphere _
  refine ⟨N, hN, ?_⟩
  intro p w
  let L : Qc (𝓡 2) p →L[Real] E3 :=
    mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 -> E3) p
  have hrange : L.range = (Real ∙ (p : E3))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have hchain : mfderiv (𝓡 2) (𝓡 3) f p = (fderiv Real G p).comp L := by
    have heq : f = G ∘ (Subtype.val : S2 -> E3) := funext fun y => (arT y).symm
    rw [heq, mfderiv_comp _ (hG.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_coe_sphere (n := 2) p).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)), mfderiv_eq_fderiv]
  have iIG (u) : mfderiv (𝓡 2) (𝓡 3) f p u = fderiv Real G p (L u) :=
    congrArg (fun A : Qc (𝓡 2) p →L[Real] E3 => A u) hchain
  have hL (u) : inner Real (p : E3) (L u) = 0 := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    rw [← hrange]
    exact ⟨u, rfl⟩
  constructor
  · intro hw
    have ha : ∀ v, inner Real (p : E3) v = 0 -> inner Real w (fderiv Real G p v) = 0 := by
      intro v hv
      have hvL : v ∈ L.range := by
        rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hv
      obtain ⟨u, rfl⟩ := hvL
      change inner Real w (fderiv Real G p (L u)) = 0
      rw [← iIG]
      exact hw u
    obtain ⟨c, hc⟩ := (zId
      (fderiv Real G p) p w (by simp)
      (moY hf hG arT p)).mp ha
    refine ⟨c * ‖n p‖, ?_⟩
    change w = (c * ‖n p‖) • (‖n p‖⁻¹ • n p)
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn0 p)), mul_one]
    exact hc
  · rintro ⟨c, rfl⟩ u
    change inner Real (c • (‖n p‖⁻¹ • n p)) _ = 0
    rw [inner_smul_left, inner_smul_left, iIG,
      mtq _ _ _ (hL u), mul_zero, mul_zero]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter IsManifold
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zIp
    {f : S2 -> S2} (hf : Qm (𝓡 2) (𝓡 2) ∞ f)
    {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U, ∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x) := by
  obtain ⟨p, hp⟩ := hne
  let : Je S2 := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num [E3]) (0 : E3)
      (by norm_num : (0 : Real) ≤ 1))
  let : Nontrivial S2 := ⟨⟨p, -p, ne_neg_of_mem_unit_sphere Real p⟩⟩
  have hUne : (U \ {f p}).Nonempty :=
    ((infinite_of_mem_nhds p (hU.mem_nhds hp)).sdiff (finite_singleton (f p))).nonempty
  let e := stereographic' 2 p
  have zIq : e ∈ maximalAtlas (𝓡 2) ∞ S2 := by
    apply IsManifold.subset_maximalAtlas
    exact ⟨p, rfl⟩
  have hei : Qm (𝓡 2) (𝓡 2) ∞ e.symm := by
    rw [← contMDiffOn_univ]
    simpa only [e, stereographic'_target] using
      contMDiffOn_symm_of_mem_maximalAtlas zIq
  obtain ⟨q, hq, hreg⟩ := kGh
    (hf.comp hei) (hU.sdiff isClosed_singleton) hUne
  refine ⟨q, hq.1, ?_⟩
  intro x hx
  have hxp : x ≠ p := by
    intro h
    exact hq.2 (by simpa only [mem_singleton_iff, h] using hx.symm)
  have hxe : x ∈ e.source := by simpa only [e, stereographic'_source, mem_compl_iff,
    mem_singleton_iff] using hxp
  have heq : e.symm (e x) = x := e.left_inv hxe
  have hc := hreg (e x) (by simpa only [Function.comp_apply, heq] using hx)
  have hchain := mfderiv_comp (e x)
    ((hf (e.symm (e x))).mdifferentiableAt (by simp))
    ((hei (e x)).mdifferentiableAt (by simp))
  rw [heq] at hchain
  have hsurj : Function.Surjective (mfderiv (𝓡 2) (𝓡 2) f x) := by
    intro v
    obtain ⟨w, hw⟩ := hc.surjective v
    refine ⟨mfderiv (𝓡 2) (𝓡 2) e.symm (e x) w, ?_⟩
    rw [hchain] at hw
    exact hw
  exact ⟨(LinearMap.injective_iff_surjective
    (V := Qa Real (Fin 2))).mpr hsurj, hsurj⟩
theorem zIr
    {f : S2 -> S2} (hf : Qm (𝓡 2) (𝓡 2) ∞ f) :
    IsOpen {q | ∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)} := by
  have hiff (x : S2) : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x) ↔
      Jf (𝓡 2) (𝓡 2) ∞ f x := by
    constructor
    · exact Poincare.mtt
        isOpen_univ hf.contMDiffOn (mem_univ x)
    · intro h
      exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective
  have heq : {q | ∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)} =
      (f '' {x | ¬ Jf (𝓡 2) (𝓡 2) ∞ f x})ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro h x hx he
      exact hx ((hiff x).mp (h x he))
    · intro h x hx
      apply (hiff x).mpr
      by_contra hn
      exact h x hn hx
  rw [heq]
  exact (((Poincare.moR (f := f)).isClosed_compl.isCompact).image
    hf.continuous).isClosed.isOpen_compl
theorem qtN
    {f : S2 -> S2} (hf : Qm (𝓡 2) (𝓡 2) ∞ f) {q : S2}
    (hq : ∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)) :
    (f ⁻¹' {q}).Finite := by
  have hcompact : Qi (f ⁻¹' {q}) :=
    (isClosed_singleton.preimage hf.continuous).isCompact
  apply hcompact.finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro x hx
  have hloc := Poincare.mtt
    isOpen_univ hf.contMDiffOn (mem_univ x) (hq x hx)
  obtain ⟨e, he, heq⟩ := hloc
  refine ⟨e.source, e.open_source, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hfy⟩
    apply mem_singleton_iff.mpr
    apply e.toPartialEquiv.injOn hy he
    exact (heq hy).symm.trans (hfy.trans (hx.symm.trans (heq he)))
  · rintro rfl
    exact ⟨he, hx⟩
theorem zIk
    {f : S2 -> S2} (hf : Qm (𝓡 2) (𝓡 2) ∞ f)
    {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ q ∈ U,
      (∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)) ∧
      (∀ x, f x = -q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)) := by
  let R := {q | ∀ x, f x = q -> Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f x)}
  have hRo : IsOpen R := zIr hf
  have hRd : Dense R := by
    apply dense_iff_inter_open.mpr
    intro V hV hVne
    obtain ⟨q, hqV, hq⟩ := zIp hf hV hVne
    exact ⟨q, hqV, hq⟩
  have hn : Ql (fun q : S2 => -q) := by
    exact (continuous_subtype_val.neg).subtype_mk _
  have zIs : ((fun q : S2 => -q) ⁻¹' U).Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨-p, by simpa using hp⟩
  obtain ⟨p, hpU, hpR⟩ := hRd.inter_open_nonempty _ (hU.preimage hn) zIs
  have hVne : (U ∩ (fun q : S2 => -q) ⁻¹' R).Nonempty :=
    ⟨-p, hpU, by simpa using hpR⟩
  obtain ⟨q, hq, hqR⟩ := hRd.inter_open_nonempty _ (hU.inter (hRo.preimage hn)) hVne
  exact ⟨q, hq.1, hqR, hq.2⟩
end Poincare.Manifold
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qzm
    (B : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : Qk Real ∞ g)
    (hgi : InjOn g (closedBall (0 : E2) 1))
    (hgd : ∀ x ∈ closedBall (0 : E2) 1, Injective (fderiv Real g x))
    (hsub : g '' closedBall (0 : E2) 1 ⊆ B '' sphere (0 : E3) 1)
    (p0 : S2) :
    ∃ m : E2 → S2, InjOn m (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : E2) 1,
        Jf (𝓡 2) (𝓡 2) ∞ m x) ∧
      ∀ x ∈ closedBall (0 : E2) 1, B (m x : E3) = g x := by
  let G : E2 → E3 := B.symm ∘ g
  have hG : Qk Real ∞ G := B.symm.contDiff.comp hg
  have hGi : InjOn G (closedBall (0 : E2) 1) := by
    intro x hx y hy heq
    exact hgi hx hy (B.symm.injective heq)
  have hGd (x : E2) (hx : x ∈ closedBall (0 : E2) 1) :
      Injective (fderiv Real G x) := by
    have hBd : Injective (fderiv Real B.symm (g x)) := by
      have h := (B.symm.mfderivToContinuousLinearEquiv (by simp) (g x)).injective
      change Injective (mfderiv (𝓡 3) (𝓡 3) B.symm (g x)) at h
      simpa only [mfderiv_eq_fderiv, TangentSpace] using h
    rw [show G = B.symm ∘ g from rfl, fderiv_comp x
      (B.symm.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) x)]
    exact hBd.comp (hgd x hx)
  have hmem (x : E2) (hx : x ∈ closedBall (0 : E2) 1) : G x ∈ sphere (0 : E3) 1 := by
    obtain ⟨z, hz, heq⟩ := hsub (mem_image_of_mem g hx)
    change B.symm (g x) ∈ _
    rw [← heq, B.symm_apply_apply]
    exact hz
  obtain ⟨m, hm, hmi, hml⟩ := zTZ G hG hGi hGd hmem p0
  refine ⟨m, hmi, hml, ?_⟩
  intro x hx
  rw [hm x hx]
  exact B.apply_symm_apply (g x)
theorem frs
    (B : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (g : E2 → E3) (hg : Qk Real ∞ g) (hgi : Injective g)
    (hgd : ∀ x, Injective (fderiv Real g x))
    {r : Real} (hr : 0 < r)
    (hsub : g '' closedBall (0 : E2) r ⊆ B '' sphere (0 : E3) 1)
    (p0 : S2) :
    ∃ m : E2 → S2, InjOn m (closedBall 0 1) ∧
      (∀ x ∈ closedBall (0 : E2) 1,
        Jf (𝓡 2) (𝓡 2) ∞ m x) ∧
      (∀ x ∈ closedBall (0 : E2) 1, B (m x : E3) = g (r • x)) ∧
      (fun x => B (m x : E3)) '' closedBall (0 : E2) 1 =
        g '' closedBall (0 : E2) r := by
  let L : E2 ≃L[Real] E2 :=
    (LinearEquiv.smulOfNeZero Real E2 r hr.ne').toContinuousLinearEquiv
  have frg : L '' closedBall (0 : E2) 1 = closedBall 0 r := by
    change (fun x : E2 => r • x) '' closedBall 0 1 = _
    rw [image_smul, _root_.smul_closedBall' hr.ne', smul_zero, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  have hd (x : E2) : Injective (fderiv Real (g ∘ L) x) := by
    rw [fderiv_comp x (hg.differentiable (by simp) _) (L.differentiableAt),
      L.fderiv]
    exact (hgd (L x)).comp L.injective
  obtain ⟨m, hmi, hml, hm⟩ := qzm B (g ∘ L)
    (hg.comp L.contDiff) (hgi.comp L.injective).injOn (fun x _ => hd x)
    (by rw [image_comp, frg]; exact hsub) p0
  refine ⟨m, hmi, hml, hm, ?_⟩
  calc
    (fun x => B (m x : E3)) '' closedBall (0 : E2) 1 =
        (g ∘ L) '' closedBall (0 : E2) 1 := image_congr hm
    _ = g '' closedBall (0 : E2) r := by rw [image_comp, frg]
end Poincare.Manifold.kG.Reverse
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Manifold.kG.akl
private abbrev E2 := Qa Real (Fin 2)
theorem zEg {r : Real} (hr : 0 < r)
    (α β : Real → E2)
    (hα : Qr α (Icc (0 : Real) 1))
    (hβ : Qr β (Icc (0 : Real) 1))
    (iIb : ∀ t ∈ Icc (0 : Real) 1, r ≤ bJT (α t))
    (iIc : ∀ t ∈ Icc (0 : Real) 1, r ≤ bJT (β t))
    (jEd : bJT (α 0) = r ∧ bJT (α 1) = r)
    (qr5 : bJT (β 0) = r ∧ bJT (β 1) = r)
    (hα0 : α 0 0 = -r) (hα1 : α 1 0 = r)
    (hβ0 : β 0 1 = -r) (hβ1 : β 1 1 = r) :
    ∃ s ∈ Icc (0 : Real) 1, ∃ t ∈ Icc (0 : Real) 1, α s = β t := by
  let θ : Real → Real := fun t => (t + 1) / 2
  have hθ : Ql θ := (continuous_id.add continuous_const).div_const 2
  have hθI : MapsTo θ (Icc (-1 : Real) 1) (Icc (0 : Real) 1) := by
    intro t ht
    dsimp [θ]
    constructor <;> linarith [ht.1, ht.2]
  let A : Real → E2 := fun t => de7 r (α (θ t))
  let B : Real → E2 := fun t => de7 r (β (θ t))
  have hA : Qr A (Icc (-1 : Real) 1) :=
    ((qr3 hr).comp hα iIb).comp hθ.continuousOn hθI
  have hB : Qr B (Icc (-1 : Real) 1) :=
    ((qr3 hr).comp hβ iIc).comp hθ.continuousOn hθI
  have hAE : ∀ t ∈ Icc (-1 : Real) 1,
      A t 0 ∈ Icc (-r) r ∧ A t 1 ∈ Icc (-r) r := by
    intro t ht
    have hh := qr4 hr (iIb _ (hθI ht))
    exact ⟨abs_le.mp hh.1, abs_le.mp hh.2⟩
  have hBE : ∀ t ∈ Icc (-1 : Real) 1,
      B t 0 ∈ Icc (-r) r ∧ B t 1 ∈ Icc (-r) r := by
    intro t ht
    have hh := qr4 hr (iIc _ (hθI ht))
    exact ⟨abs_le.mp hh.1, abs_le.mp hh.2⟩
  have hA0 : A (-1) 0 = -r := by
    simpa [A, θ, j6M hr jEd.1] using hα0
  have hA1 : A 1 0 = r := by
    simpa [A, θ, j6M hr jEd.2] using hα1
  have hB0 : B (-1) 1 = -r := by
    simpa [B, θ, j6M hr qr5.1] using hβ0
  have hB1 : B 1 1 = r := by
    simpa [B, θ, j6M hr qr5.2] using hβ1
  obtain ⟨s, hs, t, ht, heq⟩ := Poincare.Topology.Plane.Jordan.crossing
    Poincare.Topology.Plane.Jordan.Brouwer.gOh
      (by linarith : -r ≤ r) (by linarith : -r ≤ r)
      A B hA hB hAE hBE hA0 hA1 hB0 hB1
  exact ⟨θ s, hθI hs, θ t, hθI ht,
    zEf hr (hr.trans_le (iIb _ (hθI hs)))
      (hr.trans_le (iIc _ (hθI ht))) heq⟩
def eeX (r : Real) (i : Fin 2 × Fin 2) : E2 :=
  WithLp.toLp 2 ![if i.1 = 0 then r else -r, if i.2 = 0 then r else -r]
theorem qr6 {r : Real} (hr : 0 < r) (i : Fin 2 × Fin 2) :
    bJT (eeX r i) = r := by
  rcases i with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [bJT, eeX, abs_of_pos hr]
theorem zEh {r : Real} (hr : 0 < r)
    (α β : Real → E2)
    (hα : Qr α (Icc (0 : Real) 1))
    (hβ : Qr β (Icc (0 : Real) 1))
    (iIb : ∀ t ∈ Icc (0 : Real) 1, r ≤ bJT (α t))
    (iIc : ∀ t ∈ Icc (0 : Real) 1, r ≤ bJT (β t))
    (hα0 : α 0 = eeX r (1, 1)) (hα1 : α 1 = eeX r (0, 0))
    (hβ0 : β 0 = eeX r (0, 1)) (hβ1 : β 1 = eeX r (1, 0)) :
    ¬ Disjoint (α '' Icc (0 : Real) 1) (β '' Icc (0 : Real) 1) := by
  obtain ⟨s, hs, t, ht, heq⟩ := zEg hr α β hα hβ iIb iIc
    (by simp [hα0, hα1, qr6 hr])
    (by simp [hβ0, hβ1, qr6 hr])
    (by simp [hα0, eeX]) (by simp [hα1, eeX])
    (by simp [hβ0, eeX]) (by simp [hβ1, eeX])
  intro hd
  exact disjoint_left.mp hd ⟨s, hs, rfl⟩ ⟨t, ht, heq.symm⟩
end Poincare.Manifold.kG.akl
end
end
section
open Set Metric Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem zwi
    {E : Type*} [Qe E] [Jb ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
    (c : ℝ → sphere (0 : E) 1 → E)
    (T : Qd (ℝ × E) (ℝ × E))
    {L U w : ℝ} (hw : w < 1)
    (hs : T.source = Ioo L U ×ˢ {x : E | |‖x‖ - 1| < w})
    (he : ∀ p : ℝ × E, T p = (p.1, bGF o q0 c p))
    (hfwd : Qp ℝ ∞ T T.source) (hInv : Qp ℝ ∞ T.symm T.target)
    (β : ℝ → ℝ) (hβ : Qk ℝ ∞ β) (hβ0 : β 0 = 1)
    (a d : ℝ × E → ℝ) (ha : Qk ℝ ∞ a) (hd : Qk ℝ ∞ d)
    {A B r l u : ℝ} (hderiv : ∀ x, |deriv β x| ≤ B)
    (cQ : ∀ v, B * |d v| < 1) (hcenter : ∀ v, |a v| ≤ A)
    (hsupport : ∀ x, r ≤ |x| → β x = 0) (hr : 0 < r) (oT : A + r < w)
    (hl : L < l) (hu : u < U) (htime : ∀ v : ℝ × E, v.1 ∉ Icc l u → d v = 0) :
    ∃ Ψ : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      (∀ p, (Ψ p).1 = p.1 ∧ (Ψ.symm p).1 = p.1) ∧
      Ja (fun p => Ψ p - p) ∧
      Ja (fun p => Ψ.symm p - p) ∧
      (∀ p, p ∉ T '' (Icc l u ×ˢ {x : E | |‖x‖ - 1| ≤ A + r}) →
        Ψ p = p ∧ Ψ.symm p = p) ∧
      ∀ z ∈ Ioo L U, ∀ q : sphere (0 : E) 1, |a (z, (q : E)) + d (z, (q : E))| < w →
        Ψ (z, c z q + a (z, (q : E)) •
          bMY o (a14 q0 c) (z, (q : E))) =
        (z, c z q + (a (z, (q : E)) + d (z, (q : E))) •
          bMY o (a14 q0 c) (z, (q : E))) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ E = 2)]
    norm_num)
  obtain ⟨R, _, er9, bfi, mpt, _, _⟩ :=
    zwj β hβ hβ0 a d ha hd hderiv cQ hcenter
      hsupport hr (oT.trans hw) htime
  let K : Set (ℝ × E) := Icc l u ×ˢ {x : E | |‖x‖ - 1| ≤ A + r}
  have hK : Qi K := mpu l u (A + r)
  have hKs : K ⊆ T.source := by
    intro p hp
    rw [hs]
    exact ⟨⟨hl.trans_le hp.1.1, hp.1.2.trans_lt hu⟩, hp.2.trans_lt oT⟩
  have cDa (p : ℝ × E) (hp : p ∉ K) : R p = p := by
    apply bfi
    by_cases hz : p.1 ∈ Icc l u
    · right
      have hn : ¬ |‖p.2‖ - 1| ≤ A + r := fun h => hp ⟨hz, h⟩
      exact (lt_of_not_ge hn).le
    · exact Or.inl hz
  obtain ⟨Ψ, hΨ, _, drU, mpv, zwk, zwl⟩ :=
    mpw T hfwd hInv R hK hKs cDa
  have qoG (p : ℝ × E) : (T p).1 = p.1 := by rw [he]
  have mpx (p : ℝ × E) (hp : p ∈ T.target) : (T.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (T.right_inv hp)
    rwa [qoG] at h
  have iGV (p : ℝ × E) : (Ψ p).1 = p.1 := by
    by_cases hp : p ∈ T.target
    · rw [hΨ p hp, qoG, (er9 _).1, mpx p hp]
    · have hn : p ∉ T '' K := by
        rintro ⟨x, hx, rfl⟩
        exact hp (T.map_source (hKs hx))
      rw [drU p hn]
  have zwm (p : ℝ × E) : (Ψ.symm p).1 = p.1 := by
    simpa only [Ψ.apply_symm_apply] using (iGV (Ψ.symm p)).symm
  refine ⟨Ψ, (fun p => ⟨iGV p, zwm p⟩), zwk, zwl,
    (fun p hp => ⟨drU p hp, mpv p hp⟩), ?_⟩
  intro z hz q htarget
  have aHQ : |a (z, (q : E))| < w := (hcenter _).trans_lt (by linarith)
  have hapos : -1 < a (z, (q : E)) := by linarith [(abs_lt.mp aHQ).1]
  have zwn : -1 < a (z, (q : E)) + d (z, (q : E)) := by
    linarith [(abs_lt.mp htarget).1]
  have hsource : (z, (1 + a (z, (q : E))) • (q : E)) ∈ T.source := by
    rw [hs]
    refine ⟨hz, ?_⟩
    change |‖(1 + a (z, (q : E))) • (q : E)‖ - 1| < w
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + a (z, (q : E))),
      norm_eq_of_mem_sphere q, mul_one, add_sub_cancel_left] using aHQ
  have cKQ (t : ℝ) (ht : -1 < t) :
      T (z, (1 + t) • (q : E)) =
        (z, c z q + t • bMY o (a14 q0 c) (z, (q : E))) := by
    rw [he, mpy o q0 c z q ht]
  calc
    Ψ (z, c z q + a (z, (q : E)) •
        bMY o (a14 q0 c) (z, (q : E))) =
        Ψ (T (z, (1 + a (z, (q : E))) • (q : E))) :=
      congrArg Ψ (cKQ _ hapos).symm
    _ = T (R (z, (1 + a (z, (q : E))) • (q : E))) := by
      rw [hΨ _ (T.map_source hsource), T.left_inv hsource]
    _ = T (z, (1 + (a (z, (q : E)) + d (z, (q : E)))) • (q : E)) := by
      simpa only [add_assoc] using congrArg T (mpt z (q : E) (norm_eq_of_mem_sphere q))
    _ = _ := cKQ _ zwn
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {n : ℕ}
def ez8 {E : Type*} (p : Polygon E n) (a b : Fin n) :
    Polygon E (atr a b + 1) := bM3 p a (atr a b)
variable {E : Type*} [Qe E] [Qj ℝ E]
theorem zET (p : Polygon E n) (a b : Fin n) :
    (ez8 p a b).boundary ℝ =
      (⋃ (i : Fin n) (_ : atr a i < atr a b), p.edgeSet ℝ i) ∪
        segment ℝ (p a) (p b) := by
  unfold ez8
  rw [zER, cUs, segment_symm]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨aN4 a (atr a b) j.castSucc,
      mem_iUnion.mpr ⟨?_, hj⟩⟩
    exact (fre a _ (cK1 a b) _).mp ⟨j, rfl⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hindex, biI⟩ := mem_iUnion.mp hi
    obtain ⟨j, rfl⟩ :=
      (fre a _ (cK1 a b) i).mpr hindex
    exact mem_iUnion.mpr ⟨j, biI⟩
theorem amq.zEU {p : Polygon E n} (hp : amq p)
    (a b : Fin n) (hab : b ≠ a) (hs : b ≠ finRotate n a)
    (hp' : b ≠ (finRotate n).symm a)
    (hdiag : Disjoint (openSegment ℝ (p a) (p b)) (p.boundary ℝ)) :
    atr a b + 1 < n ∧ atr b a + 1 < n ∧
      amq (ez8 p a b) ∧ amq (ez8 p b a) := by
  have hbs : a ≠ finRotate n b := by
    intro h
    apply hp'
    simpa only [Equiv.symm_apply_apply] using (congrArg (finRotate n).symm h).symm
  have hbp : a ≠ (finRotate n).symm b := by
    intro h
    apply hs
    simpa only [Equiv.apply_symm_apply] using (congrArg (finRotate n) h).symm
  obtain ⟨hm2, hmn⟩ := qss a b hab hs hp'
  obtain ⟨hl2, hln⟩ := qss b a hab.symm hbs hbp
  refine ⟨hmn, hln, ?_, ?_⟩
  · apply hp.msl a _ hm2 (cK1 a b)
    simpa only [cUs] using hdiag
  · apply hp.msl b _ hl2 (cK1 b a)
    simpa only [cUs, openSegment_symm] using hdiag
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem j5e {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (finRotate n).symm i ≠ finRotate n i := by
  have : NeZero n := ⟨by omega⟩
  intro he
  simp only [finRotate_symm_apply, finRotate_apply] at he
  have hsum : (1 : Fin n) + 1 = 0 := by
    calc
      (1 : Fin n) + 1 = (i + 1) - (i - 1) := by abel
      _ = 0 := by rw [he, sub_self]
  have hval : (1 % n + 1 % n) % n = 0 := congrArg Fin.val hsum
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : 2 % n = 2 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at hval
  change 2 % n = 0 at hval
  omega
variable {E : Type*} [Qe E] [Qj ℝ E] {n : ℕ}
theorem amq.qsg {p : Polygon E n}
    (hp : amq p) (q : E) (hq : q ∈ p.boundary ℝ) :
    ∃ a b : E, a ≠ q ∧ b ≠ q ∧ segment ℝ q a ∩ segment ℝ q b ⊆ {q} ∧
      ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U,
        z ∈ p.boundary ℝ ↔ z ∈ segment ℝ q a ∪ segment ℝ q b := by
  classical
  have hclosed (i : Fin n) : IsClosed (p.edgeSet ℝ i) :=
    (eYH p i).isClosed
  by_cases agu : ∃ k, p k = q
  · obtain ⟨k, rfl⟩ := agu
    let j := (finRotate n).symm k
    have hjk : finRotate n j = k := (finRotate n).apply_symm_apply k
    have ha : p j ≠ p k := by simpa only [hjk] using hp.hasNondegenerateEdges j
    have hb : p (finRotate n k) ≠ p k := (hp.hasNondegenerateEdges k).symm
    have hne : j ≠ k := fun he => ha (congrArg p he)
    have ccA : j ≠ finRotate n k := j5e hp.three_le k
    have fqH : segment ℝ (p k) (p j) = p.edgeSet ℝ j := by
      rw [aRu, hjk, segment_symm]
    have fqI : segment ℝ (p k) (p (finRotate n k)) = p.edgeSet ℝ k :=
      (aRu p k).symm
    have hinter : segment ℝ (p k) (p j) ∩ segment ℝ (p k) (p (finRotate n k)) ⊆ {p k} := by
      rw [fqH, fqI]
      intro z hz
      have rP := hp.bt3 j k hne hz
      rw [hjk] at rP
      rcases rP.1 with hzj | hzk
      · rcases rP.2 with hzk | hzl
        · exact hzk
        · exact False.elim (ccA (hp.aTP (hzj.symm.trans hzl)))
      · exact hzk
    obtain ⟨U, hU, hkU, hlocal⟩ := gOj
      (p.edgeSet ℝ) hclosed {j, k} (p k) (by
        intro i hi
        rcases (hp.aVV k i).mp hi with hki | hki
        · exact Or.inr hki.symm
        · apply Or.inl
          exact (finRotate n).injective (hki.symm.trans hjk.symm))
    refine ⟨p j, p (finRotate n k), ha, hb, hinter, U, hU, hkU, ?_⟩
    intro z hz
    change z ∈ ⋃ i, p.edgeSet ℝ i ↔ _
    rw [hlocal z hz, fqH, fqI]
    simp only [mem_insert_iff, mem_singleton_iff, exists_eq_or_imp, exists_eq_left, mem_union]
  · obtain ⟨i, hqi⟩ := (cK0 p q).mp hq
    have ha : p i ≠ q := fun he => agu ⟨i, he⟩
    have hb : p (finRotate n i) ≠ q := fun he => agu ⟨_, he⟩
    have hsplit := gOk ((aRu p i) ▸ hqi)
    obtain ⟨U, hU, hqU, hlocal⟩ := gOj
      (p.edgeSet ℝ) hclosed {i} q (by
        intro j hqj
        by_contra hji
        have rP := (hp.bt3 i j (Ne.symm hji) ⟨hqi, hqj⟩).1
        rcases rP with he | he
        · exact ha he.symm
        · exact hb he.symm)
    refine ⟨p i, p (finRotate n i), ha, hb, hsplit.2.subset, U, hU, hqU, ?_⟩
    intro z hz
    change z ∈ ⋃ j, p.edgeSet ℝ j ↔ _
    rw [hlocal z hz, hsplit.1, ← aRu]
    simp only [mem_singleton_iff, exists_eq_left]
theorem amq.qsh [FiniteDimensional ℝ E] {p : Polygon E n}
    (hp : amq p) (hdim : Module.finrank ℝ E = 2) :
    ezu (p.boundary ℝ) :=
  zED hdim hp.qsg
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
open scoped Topology BigOperators
namespace Poincare.Manifold.kG.Plane
theorem zFn
    {E : Type*} [Qe E] [Qj ℝ E] {n : ℕ}
    (p : Polygon E n) (X H : E →ₗ[ℝ] ℝ) (hX : Ql X) (hH : Ql H)
    (aae : Function.Injective (fun x => (X x, H x)))
    (he : ∀ j, H (p j) ≠ H (p (finRotate n j))) (i : Fin n) {q v : E}
    (hq : q ∈ p.edgeSet ℝ i) (abZ : ∀ j, j ≠ i → q ∉ p.edgeSet ℝ j)
    (am4 : ∀ j, H (p j) ≠ H q) (hvX : X v = 1) (hvH : H v = 0)
    {U : Set E} (hU : U ∈ 𝓝 q) :
    ∃ t : ℝ, 0 < t ∧ q - t • v ∈ U ∧ q + t • v ∈ U ∧
      q - t • v ∉ p.boundary ℝ ∧ q + t • v ∉ p.boundary ℝ ∧
      dsh p X H (q - t • v) +
        dsh p X H (q + t • v) = 1 := by
  classical
  have ce7 : q ∈ segment ℝ (p i) (p (finRotate n i)) := by
    rwa [← aRu]
  have jEg := f2O H (he i) ce7
  have hbounds : H q ∈ uIcc (H (p i)) (H (p (finRotate n i))) :=
    (j5z H (he i) (H q)).mp (by rwa [jEg])
  have sW : ee2 (H (p i)) (H (p (finRotate n i))) (H q) := by
    refine ⟨hbounds.1, ?_⟩
    rcases le_total (H (p i)) (H (p (finRotate n i))) with hle | hle
    · rw [max_eq_right hle]
      exact lt_of_le_of_ne (by simpa only [max_eq_right hle] using hbounds.2)
        (am4 (finRotate n i)).symm
    · rw [max_eq_left hle]
      exact lt_of_le_of_ne (by simpa only [max_eq_left hle] using hbounds.2) (am4 i).symm
  have cUt : ∀ᶠ z in 𝓝 q, ∀ j, j ≠ i → z ∉ p.edgeSet ℝ j ∧
      cvU X H (p j) (p (finRotate n j)) z =
        cvU X H (p j) (p (finRotate n j)) q := by
    apply eventually_all.mpr
    intro j
    by_cases hji : j = i
    · exact Eventually.of_forall fun _ hj => (hj hji).elim
    · have kO : ∀ᶠ z in 𝓝 q, z ∉ p.edgeSet ℝ j :=
        (eYH p j).isClosed.isOpen_compl.mem_nhds (abZ j hji)
      have hconst := zFo X H hX hH aae (he j)
        (by simpa only [aRu] using abZ j hji)
        (am4 j) (am4 (finRotate n j))
      filter_upwards [kO, hconst] with z hz hc
      exact fun _ => ⟨hz, hc⟩
  have iJ := (show ∀ᶠ z in 𝓝 q, z ∈ U from hU).and cUt
  have hleft : Tendsto (fun t : ℝ => q - t • v) (𝓝 0) (𝓝 q) := by
    simpa only [zero_smul, sub_zero] using
      (continuous_const.fun_sub (continuous_id.smul continuous_const) :
        Ql (fun t : ℝ => q - t • v)).tendsto 0
  have hright : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) := by
    simpa only [zero_smul, add_zero] using
      (continuous_const.fun_add (continuous_id.smul continuous_const) :
        Ql (fun t : ℝ => q + t • v)).tendsto 0
  have u7 := (hleft.eventually iJ).and (hright.eventually iJ)
  obtain ⟨r, hr, hrN⟩ := Metric.eventually_nhds_iff.mp u7
  have ht : 0 < r / 2 := half_pos hr
  have hd : dist (r / 2) (0 : ℝ) < r := by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using half_lt_self hr
  have adX := hrN hd
  have aso (t : ℝ) (ht : t ≠ 0) : q + t • v ∉ p.edgeSet ℝ i := by
    intro hmem
    rw [aRu] at hmem
    have aMW := f2O H (he i) hmem
    rw [map_add, map_smul, hvH, smul_zero, add_zero, jEg] at aMW
    have yI := congrArg X aMW
    simp only [map_add, map_smul, hvX, smul_eq_mul, mul_one] at yI
    exact ht (by linarith)
  refine ⟨r / 2, ht, adX.1.1, adX.2.1, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨j, hj⟩ := (cK0 p _).mp hmem
    by_cases hji : j = i
    · subst j
      apply aso (-(r / 2)) (neg_ne_zero.mpr ht.ne')
      simpa only [neg_smul, sub_eq_add_neg] using hj
    · exact (adX.1.2 j hji).1 hj
  · intro hmem
    obtain ⟨j, hj⟩ := (cK0 p _).mp hmem
    by_cases hji : j = i
    · subst j
      exact aso (r / 2) ht.ne' hj
    · exact (adX.2.2 j hji).1 hj
  · calc
      dsh p X H (q - (r / 2) • v) +
          dsh p X H (q + (r / 2) • v) =
          ∑ j, (cvU X H (p j) (p (finRotate n j)) (q - (r / 2) • v) +
            cvU X H (p j) (p (finRotate n j)) (q + (r / 2) • v)) :=
        Finset.sum_add_distrib.symm
      _ = cvU X H (p i) (p (finRotate n i)) (q - (r / 2) • v) +
          cvU X H (p i) (p (finRotate n i)) (q + (r / 2) • v) := by
        apply Finset.sum_eq_single i
        · intro j _ hji
          rw [(adX.1.2 j hji).2, (adX.2.2 j hji).2]
          exact CharTwo.add_self_eq_zero _
        · simp
      _ = 1 := by
        rw [zFp X H ce7 sW hvX hvH ht,
          zFq X H (he i) ce7 hvX hvH ht.le, add_zero]
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function Filter
open scoped Topology Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
theorem qsX
    {E F : Type*} [Qe E] [Qj ℝ E]
    [Qe F] [Qj ℝ F]
    (f : E → F) (U : Set E) (hU : IsOpen U) (hc : Qr f U)
    (hi : InjOn f U)
    (hl : ∀ x ∈ U, ∃ l : Qd E F, x ∈ l.source ∧
      (∀ y : E, l y = f y) ∧ Qw ℝ ∞ l.symm (f x)) :
    ∃ e : Qd E F, e.source = U ∧
      (∀ x : E, e x = f x) ∧ Qp ℝ ∞ e.symm e.target := by
  have hopen : ∀ V : Set E, IsOpen V → V ⊆ U → IsOpen (f '' V) := by
    intro V hV hVU
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨l, hxl, hlf, _⟩ := hl x (hVU hx)
    have hf : (l : E → F) = f := funext hlf
    have hn : l '' (l.source ∩ V) ∈ 𝓝 (f x) := by
      rw [← hlf x]
      exact (l.isOpen_image_source_inter hV).mem_nhds ⟨x, ⟨hxl, hx⟩, rfl⟩
    exact mem_of_superset hn (by
      rw [hf]
      exact image_mono inter_subset_right)
  have arT : IsOpenMap (U.domRestrict f) := by
    intro V hV
    have hval : IsOpen ((Subtype.val : U → E) '' V) := hU.isOpenMap_subtype_val V hV
    have hsub : (Subtype.val : U → E) '' V ⊆ U := by
      rintro x ⟨y, _, rfl⟩
      exact y.property
    have h := hopen ((Subtype.val : U → E) '' V) hval hsub
    change IsOpen ((f ∘ (Subtype.val : U → E)) '' V)
    rw [image_image] at h
    exact h
  let e : Qd E F :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U) hc arT hU
  have he : ∀ x : E, e x = f x := fun _ => rfl
  have hsource : e.source = U := rfl
  refine ⟨e, hsource, he, ?_⟩
  intro y hy
  have hx : e.symm y ∈ U := hsource ▸ e.map_target hy
  obtain ⟨l, hxl, hlf, qsY⟩ := hl (e.symm y) hx
  have hfy : f (e.symm y) = y := (he _).symm.trans (e.right_inv hy)
  rw [hfy] at qsY
  have hn : ∀ᶠ y' in 𝓝 y, e.symm y' ∈ l.source :=
    (e.continuousAt_symm hy) (l.open_source.mem_nhds hxl)
  have hEq : (e.symm : F → E) =ᶠ[𝓝 y] (l.symm : F → E) := by
    filter_upwards [hn, e.open_target.mem_nhds hy] with y' hyl hye
    calc
      e.symm y' = l.symm (l (e.symm y')) := (l.left_inv hyl).symm
      _ = l.symm y' := by rw [hlf, ← he, e.right_inv hye]
  exact (qsY.congr_of_eventuallyEq hEq).contDiffWithinAt
variable {E : Type*} [Qe E] [Jb ℝ E]
variable [Fact (Module.finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
variable (c : ℝ → sphere (0 : E) 1 → E)
variable (hc : Qm (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, E) ∞
  (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2))
variable {a b : ℝ} (hab : a ≤ b)
variable (hi : ∀ z ∈ Icc a b, Injective (c z))
variable (hm : ∀ z ∈ Icc a b, ∀ q : sphere (0 : E) 1,
  Injective (mfderiv (𝓡 1) 𝓘(ℝ, E) (c z) q))
include hc hab hi hm
theorem zFX :
    ∃ m : ℝ, 0 < m ∧ ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      InjOn (fun p : ℝ × E => (p.1, bGF o q0 c p))
        (Ioo (a - m) (b + m) ×ˢ {x : E | |‖x‖ - 1| < w}) ∧
      (∀ p ∈ Ioo (a - m) (b + m) ×ˢ {x : E | |‖x‖ - 1| < w},
        p.2 ≠ 0 ∧ Qw ℝ ∞ (bGF o q0 c) p ∧
          Injective (fderiv ℝ (fun x => bGF o q0 c (p.1, x)) p.2)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  let A := bGF o q0 c
  let T : ℝ × E → ℝ × E := fun p => (p.1, A p)
  let K : Set (ℝ × E) := Icc a b ×ˢ sphere (0 : E) 1
  have hv : ∀ z ∈ Icc a b, ∀ q : sphere (0 : E) 1,
      cDo o (a14 q0 c) (z, (q : E)) ≠ 0 :=
    fun z hz q => zFY o q0 c hc z q (hm z hz q)
  have hinj : InjOn T K := by
    rintro ⟨z, x⟩ hx ⟨z', y⟩ hy h
    have hz : z = z' := congrArg Prod.fst h
    subst z'
    have hxy : c z ⟨x, hx.2⟩ = c z ⟨y, hy.2⟩ :=
      (iGY o q0 c z ⟨x, hx.2⟩).symm.trans
        ((congrArg Prod.snd h).trans (iGY o q0 c z ⟨y, hy.2⟩))
    exact Prod.ext rfl (congrArg Subtype.val (hi z hx.1 hxy))
  have hcont : ∀ p ∈ K, ContinuousAt T p := by
    intro p hp
    have hA := qsZ o q0 c hc p.1 ⟨p.2, hp.2⟩
      (hv p.1 hp.1 ⟨p.2, hp.2⟩)
    exact (contDiffAt_fst.prodMk hA).continuousAt
  have hlocal : ∀ p ∈ K, ∃ W ∈ 𝓝 p, InjOn T W := by
    intro p hp
    obtain ⟨e, he, hf, _⟩ := zFZ o q0 c hc p.1
      ⟨p.2, hp.2⟩ (hv p.1 hp.1 ⟨p.2, hp.2⟩)
    have hfun : (e : ℝ × E → ℝ × E) = T := funext hf
    refine ⟨e.source, e.open_source.mem_nhds he, ?_⟩
    rw [← hfun]
    exact e.injOn
  obtain ⟨W, hW, hKW, dls⟩ :=
    hinj.exists_isOpen_superset (isCompact_Icc.prod (isCompact_sphere 0 1)) hcont hlocal
  obtain ⟨U, hU, agO, l7⟩ :=
    zFW o q0 c hc
  have hKU : K ⊆ U := fun p hp =>
    agO p.1 ⟨p.2, hp.2⟩ (hv p.1 hp.1 ⟨p.2, hp.2⟩)
  let dQ : (ℝ × sphere (0 : E) 1) × ℝ → ℝ × E :=
    fun p => (p.1.1, (1 + p.2) • (p.1.2 : E))
  have aaV : Ql dQ :=
    continuous_fst.fst.prodMk ((continuous_const.add continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst.snd))
  have hzero : (Icc a b ×ˢ (univ : Set (sphere (0 : E) 1))) ×ˢ ({0} : Set ℝ) ⊆
      dQ ⁻¹' (W ∩ U) := by
    rintro ⟨⟨z, q⟩, r⟩ ⟨⟨hz, _⟩, hr⟩
    have hr0 : r = 0 := hr
    subst r
    have hq : (z, (q : E)) ∈ W ∩ U := ⟨hKW ⟨hz, q.property⟩, hKU ⟨hz, q.property⟩⟩
    simpa only [mem_preimage, dQ, add_zero, one_smul] using hq
  obtain ⟨m, hm0, w0, hw0, agg⟩ :=
    zF0 hab ((hW.inter hU).preimage aaV) hzero
  let w := min w0 (1 / 2 : ℝ)
  have hw : 0 < w := lt_min hw0 (by norm_num)
  have hw1 : w < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have zF1 : w ≤ w0 := min_le_left _ _
  have hsubset : Ioo (a - m) (b + m) ×ˢ {x : E | |‖x‖ - 1| < w} ⊆ W ∩ U := by
    rintro ⟨z, x⟩ ⟨hz, hx⟩
    change |‖x‖ - 1| < w at hx
    have hb := abs_lt.mp hx
    have hnorm : 0 < ‖x‖ := by linarith [hb.1]
    have hx0 : x ≠ 0 := norm_pos_iff.mp hnorm
    let q := aNj q0 x
    let r := ‖x‖ - 1
    have hr : r ∈ Ioo (-w0) w0 := ⟨by dsimp [r]; linarith [hb.1],
      by dsimp [r]; linarith [hb.2]⟩
    have aMW : dQ ((z, q), r) = (z, x) := by
      apply Prod.ext
      · rfl
      · change (1 + (‖x‖ - 1)) • (aNj q0 x : E) = x
        rw [eeY q0 hx0, smul_smul,
          show 1 + (‖x‖ - 1) = ‖x‖ by ring, mul_inv_cancel₀ (ne_of_gt hnorm), one_smul]
    have hmem : dQ ((z, q), r) ∈ W ∩ U := agg ⟨⟨hz, mem_univ q⟩, hr⟩
    exact aMW ▸ hmem
  exact ⟨m, hm0, w, hw, hw1, dls.mono (hsubset.trans inter_subset_left),
    fun p hp => l7 p (hsubset hp).2⟩
theorem qnM :
    ∃ m : ℝ, 0 < m ∧ ∃ w : ℝ, 0 < w ∧ w < 1 ∧
      ∃ e : Qd (ℝ × E) (ℝ × E),
        e.source = Ioo (a - m) (b + m) ×ˢ {x : E | |‖x‖ - 1| < w} ∧
        (∀ p : ℝ × E, e p = (p.1, bGF o q0 c p)) ∧
        Qp ℝ ∞ e e.source ∧ Qp ℝ ∞ e.symm e.target := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 from Fact.out]
    norm_num)
  obtain ⟨m, hm0, w, hw, hw1, hinj, l7⟩ :=
    zFX o q0 c hc hab hi hm
  let B := Ioo (a - m) (b + m) ×ˢ {x : E | |‖x‖ - 1| < w}
  let T : ℝ × E → ℝ × E := fun p => (p.1, bGF o q0 c p)
  have hB : IsOpen B := isOpen_Ioo.prod
    (isOpen_lt ((continuous_norm.sub continuous_const).abs) continuous_const)
  have hT : ∀ p ∈ B, Qw ℝ ∞ T p := fun p hp =>
    contDiffAt_fst.prodMk (l7 p hp).2.1
  have hlocal : ∀ p ∈ B, ∃ l : Qd (ℝ × E) (ℝ × E),
      p ∈ l.source ∧ (∀ y : ℝ × E, l y = T y) ∧ Qw ℝ ∞ l.symm (T p) := by
    intro p hp
    exact qsU (bGF o q0 c) p
      (l7 p hp).2.1 (l7 p hp).2.2
  obtain ⟨e, hsource, he, yQ⟩ :=
    qsX T B hB
      (fun p hp => (hT p hp).continuousAt.continuousWithinAt) hinj hlocal
  refine ⟨m, hm0, w, hw, hw1, e, hsource, he, ?_, yQ⟩
  have heq : (e : ℝ × E → ℝ × E) = T := funext he
  rw [heq, hsource]
  exact fun p hp => (hT p hp).contDiffWithinAt
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qe E] [Qj ℝ E]
noncomputable def bBc (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E)) (p : (ℝ × ℝ) × E) : ℝ :=
  ccB e (p.1.2, (bUw q0 T (p.1.1, p.2) : E))
noncomputable def cKP (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E)) : Set ((ℝ × ℝ) × E) :=
  {p | (p.1.1, p.2) ∈ T.target ∧
    e.symm (bUw q0 T (p.1.1, p.2) : E) *
      (Circle.exp (-p.1.2) : ℂ) ∈ Complex.slitPlane}
theorem j5k (e : ℂ ≃ₗᵢ[ℝ] E)
    (q0 : sphere (0 : E) 1) (T : Qd (ℝ × E) (ℝ × E))
    (p : (ℝ × ℝ) × E) :
    aSl e (bBc e q0 T p) =
      bUw q0 T (p.1.1, p.2) :=
  j6N e p.1.2 _
theorem msj (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E)) (z a b : ℝ) (y : E)
    (hp : bUw q0 T (z, y) = aSl e b)
    (hab : b - a ∈ Ioc (-Real.pi) Real.pi) :
    bBc e q0 T ((z, a), y) = b := by
  unfold bBc
  rw [hp]
  exact zEj e a b hab
theorem mo6 (e : ℂ ≃ₗᵢ[ℝ] E)
    (q0 : sphere (0 : E) 1) (T : Qd (ℝ × E) (ℝ × E))
    (z a b : ℝ) (y : E) (hy : (z, y) ∈ T.target)
    (hp : bUw q0 T (z, y) = aSl e b)
    (hab : b - a ∈ Ioo (-Real.pi) Real.pi) :
    ((z, a), y) ∈ cKP e q0 T := by
  refine ⟨hy, ?_⟩
  change e.symm (bUw q0 T (z, y) : E) * (Circle.exp (-a) : ℂ) ∈
    Complex.slitPlane
  rw [hp]
  exact mr6 e a b hab
end Normed
section InnerProduct
variable {E : Type*} [Qe E] [Jb ℝ E]
theorem f2J (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E)) {k : ℕ∞ω}
    (hInv : Qp ℝ k T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0) :
    IsOpen (cKP e q0 T) ∧
      Qp ℝ k (bBc e q0 T) (cKP e q0 T) := by
  let H : Set ((ℝ × ℝ) × E) := {p | (p.1.1, p.2) ∈ T.target}
  let R : (ℝ × ℝ) × E → ℝ × E := fun p =>
    (p.1.2, (bUw q0 T (p.1.1, p.2) : E))
  have hH : IsOpen H := T.open_target.preimage (continuous_fst.fst.prodMk continuous_snd)
  have hR : ∀ p ∈ H, Qw ℝ k R p := by
    intro p hp
    have hI := (hInv.contDiffAt (T.open_target.mem_nhds hp)).comp p
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hP := (iIe q0 (hx _ hp)).comp p hI.snd
    exact contDiffAt_fst.snd.prodMk hP
  have hV : IsOpen (cKP e q0 T) := by
    change IsOpen (H ∩ R ⁻¹'
      {p : ℝ × E | e.symm p.2 * (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane})
    exact (show ContinuousOn R H from fun p hp =>
      (hR p hp).continuousAt.continuousWithinAt).isOpen_inter_preimage hH
        (j5n e)
  refine ⟨hV, ?_⟩
  intro p hp
  have hpR : R p ∈
      {p : ℝ × E | e.symm p.2 * (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane} := hp.2
  have hA : Qw ℝ k (ccB e) (R p) :=
    (mpc e (k := k)).contDiffAt
      ((j5n e).mem_nhds hpR)
  exact (ContDiffAt.comp (g := ccB e) (f := R) p hA
    (hR p hp.1)).contDiffWithinAt
theorem qnR (e : ℂ ≃ₗᵢ[ℝ] E)
    (q0 : sphere (0 : E) 1) (T : Qd (ℝ × E) (ℝ × E))
    (hInv : Qp ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0) :
    Qp ℝ ∞ (fun p : (ℝ × ℝ) × E =>
      fderiv ℝ (fun y : E => bBc e q0 T (p.1, y)) p.2)
        (cKP e q0 T) := by
  obtain ⟨hV, hA⟩ := f2J e q0 T hInv hx
  intro p hp
  have hcomp : Qw ℝ ∞
      (fun y : ((ℝ × ℝ) × E) × E => bBc e q0 T (y.1.1, y.2))
      (p, p.2) :=
    ContDiffAt.comp (g := bBc e q0 T)
      (f := fun y : ((ℝ × ℝ) × E) × E => (y.1.1, y.2)) (p, p.2)
      (hA.contDiffAt (hV.mem_nhds hp)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (ContDiffAt.fderiv
    (f := fun p : (ℝ × ℝ) × E => fun y : E => bBc e q0 T (p.1, y))
    (g := (Prod.snd : (ℝ × ℝ) × E → E)) hcomp contDiffAt_snd (by simp)).contDiffWithinAt
theorem qnS (e : ℂ ≃ₗᵢ[ℝ] E)
    (q0 : sphere (0 : E) 1) (T : Qd (ℝ × E) (ℝ × E))
    (hInv : Qp ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    (gamma : ℝ → E) (z s : ℝ) (hc : DifferentiableAt ℝ gamma s)
    (hy : (z, gamma s) ∈ T.target)
    (hp : ∀ t : ℝ, bUw q0 T (z, gamma t) = aSl e t) :
    fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (gamma s) (deriv gamma s) = 1 := by
  obtain ⟨hV, hA⟩ := f2J e q0 T hInv hx
  have hmem := mo6 e q0 T z s s (gamma s) hy (hp s)
    (show s - s ∈ Ioo (-Real.pi) Real.pi by simp [Real.pi_pos])
  have sO : DifferentiableAt ℝ (fun y : E => bBc e q0 T ((z, s), y))
      (gamma s) :=
    ((hA.contDiffAt (hV.mem_nhds hmem)).comp (gamma s)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have heq : ((fun y : E => bBc e q0 T ((z, s), y)) ∘ gamma) =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show s ∈ Ioo (s - Real.pi) (s + Real.pi) by constructor <;> linarith [Real.pi_pos])]
      with t ht
    exact msj e q0 T z s t (gamma t) (hp t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (sO.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).unique
    ((hasDerivAt_id s).congr_of_eventuallyEq heq)
end InnerProduct
end Poincare.Manifold.kG.Plane
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aY
variable {M : Type u} [Qb M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [Qf (Qa ℝ (Fin 3)) M]
def aaks (P : dsW (M := M))
    (a : Qf (Qa ℝ (Fin 3)) M)
    (ha : letI := a; Qn (𝓡 3) ∞ M) : gQx P where
  model := M
  az6 := inferInstance
  aEV := a
  aKT := ha
  mCF := inferInstance
  mCG := inferInstance
  bSX := inferInstance
  ctt := P.connected
  iLT := Homeomorph.refl M
theorem aakt (P : dsW (M := M)) :
    gQy P ↔
      ∃ a : Qf (Qa ℝ (Fin 3)) M,
        letI := a; Qn (𝓡 3) ∞ M := by
  constructor
  · rintro ⟨S⟩
    let := S.az6
    let := S.aEV
    let := S.aKT
    exact ⟨S.iLT.dHE,
      S.iLT.qK7 (𝓡 3) ∞⟩
  · rintro ⟨a, ha⟩
    exact ⟨aaks P a ha⟩
end PoincareMT.aY
end
section
open Set
namespace Geometry
variable {X Y α T : Type*} [Qb X]
theorem aa2Q
    (p : X → Y) (H : X ≃ₜ X) (A S : Set X)
    (hfix : EqOn H id (A \ S)) (B : Set X) :
    p '' (H '' A ∩ B) \ p '' (S ∪ H '' S) =
      p '' (A ∩ B) \ p '' (S ∪ H '' S) := by
  ext y
  constructor
  · rintro ⟨⟨_, ⟨⟨x, hx, rfl⟩, hxB⟩, rfl⟩, hy⟩
    have hxS : x ∉ S := fun hs ↦ hy ⟨H x, Or.inr ⟨x, hs, rfl⟩, rfl⟩
    have heq : H x = x := hfix ⟨hx, hxS⟩
    exact ⟨⟨x, ⟨hx, heq ▸ hxB⟩, congrArg p heq.symm⟩, hy⟩
  · rintro ⟨⟨x, ⟨hx, hxB⟩, rfl⟩, hy⟩
    have hxS : x ∉ S := fun hs ↦ hy ⟨x, Or.inl hs, rfl⟩
    have heq : H x = x := hfix ⟨hx, hxS⟩
    exact ⟨⟨x, ⟨⟨x, hx, heq⟩, hxB⟩, rfl⟩, hy⟩
theorem mPu
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (l : List α) (hl : l.Nodup) (t : T) {a : α} (ha : a ∈ l) {x : X}
    (hx : p (F a t x) ∈ V a ∨ p (a7j F l t x) ∈ V a) :
    a7j F l t x = F a t x := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := mP4 F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t a ha
  rcases hx with hx | hx
  · apply heq
    by_contra hn
    have hv : F a t x = x := hfix a t hn
    exact hn (hv ▸ hx)
  · exact aa2R _ _ heq (hfix a t) hx
theorem q1n
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (l : List α) (hl : l.Nodup) (t : T) :
    a7j F l t '' (⋃ a ∈ l, S a) =
      ⋃ a ∈ l, F a t '' S a := by
  have hpre : Pairwise (fun a b ↦ Disjoint (p ⁻¹' V a) (p ⁻¹' V b)) :=
    fun a b hne ↦ (hdis hne).preimage p
  have heq := mP4 F (fun a ↦ p ⁻¹' V a)
    hfix hpre l hl t
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, hzS⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨a, ha, z, hzS, (heq a ha (hSV a hzS)).symm⟩
  · intro hx
    obtain ⟨a, ha, z, hzS, rfl⟩ := mem_iUnion₂.mp hx
    exact ⟨z, mem_iUnion₂.mpr ⟨a, ha, hzS⟩, heq a ha (hSV a hzS)⟩
theorem q1o
    (F : α → T → X ≃ₜ X) (A : Set X) (S : α → Set X)
    (hfix : ∀ a t, EqOn (F a t) id (A \ S a)) (l : List α) (t : T) :
    EqOn (a7j F l t) id (A \ ⋃ a ∈ l, S a) := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons a l ih =>
    intro x hx
    have hxS : x ∉ S a := fun h ↦ hx.2 (mem_iUnion₂.mpr ⟨a, List.mem_cons_self, h⟩)
    have hxl : x ∉ ⋃ b ∈ l, S b := by
      intro h
      obtain ⟨b, hb, hxB⟩ := mem_iUnion₂.mp h
      exact hx.2 (mem_iUnion₂.mpr ⟨b, List.mem_cons_of_mem a hb, hxB⟩)
    change F a t (a7j F l t x) = x
    rw [ih ⟨hx.1, hxl⟩]
    exact hfix a t ⟨hx.1, hxS⟩
theorem mPy
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (A : Set X) (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (aj9 : ∀ a t, EqOn (F a t) id (A \ S a))
    (l : List α) (hl : l.Nodup) (t : T) (B : Set X) :
    p '' (a7j F l t '' A ∩ B) \
        (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) =
      p '' (A ∩ B) \ (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) := by
  have h := aa2Q p (a7j F l t)
    A (⋃ a ∈ l, S a) (q1o F A S aj9 l t) B
  rw [q1n p F V hfix hdis S hSV l hl t] at h
  simpa only [image_union, image_iUnion, iUnion_union_distrib] using h
theorem mPx
    (p : X → Y) (F : α → T → X ≃ₜ X) (V : α → Set Y)
    (hfix : ∀ a t, EqOn (F a t) id (p ⁻¹' V a)ᶜ)
    (hdis : Pairwise (fun a b ↦ Disjoint (V a) (V b)))
    (A : Set X) (S : α → Set X) (hSV : ∀ a, S a ⊆ p ⁻¹' V a)
    (aj9 : ∀ a t, EqOn (F a t) id (A \ S a))
    (l : List α) (hl : l.Nodup) (t : T) {x : X} (hx : x ∈ A)
    (hy : p x ∉ ⋃ a ∈ l, p '' (S a ∪ F a t '' S a) ∨
      p (a7j F l t x) ∉ ⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) :
    a7j F l t x = x := by
  apply q1o F A S aj9 l t
  refine ⟨hx, ?_⟩
  intro hxS
  obtain ⟨a, ha, hxA⟩ := mem_iUnion₂.mp hxS
  rcases hy with hy | hy
  · exact hy (mem_iUnion₂.mpr ⟨a, ha, x, Or.inl hxA, rfl⟩)
  · have himage := q1n p F V hfix hdis S hSV l hl t
    have hm := himage.subset (mem_image_of_mem (a7j F l t)
      (mem_iUnion₂.mpr ⟨a, ha, hxA⟩))
    obtain ⟨b, hb, hz⟩ := mem_iUnion₂.mp hm
    exact hy (mem_iUnion₂.mpr ⟨b, hb, _, Or.inr hz, rfl⟩)
theorem mPw [Qb Y] [T2Space Y]
    (p : X → Y) (hp : Ql p) (F : α → T → X ≃ₜ X)
    (S : α → Set X) (hS : ∀ a, Qi (S a)) (l : List α) (t : T) :
    IsClosed (⋃ a ∈ l, p '' (S a ∪ F a t '' S a)) :=
  l.finite_toSet.isClosed_biUnion (fun a _ ↦
    ((hS a).union ((hS a).image (F a t).continuous)).image hp |>.isClosed)
end Geometry
end
section
open Set
namespace Polygon
variable {E : Type*} [Qe E] [Qj ℝ E] {n : ℕ}
  (P : Polygon E (n + 3))
def cpL : Fin (n + 4) → P.boundary ℝ :=
  Fin.snoc (fun i => ⟨P i, P.aWK i⟩) ⟨P 0, P.aWK 0⟩
theorem iUr (i : Fin (n + 3)) :
    (P.cpL i.castSucc : E) = P i := by
  simp [cpL]
theorem q7V :
    P.cpL 0 = ⟨P 0, P.aWK 0⟩ := by
  simp [cpL]
theorem kkk :
    P.cpL (Fin.last (n + 3)) = ⟨P 0, P.aWK 0⟩ := by
  simp [cpL]
theorem q7W (i : Fin (n + 3)) :
    (P.cpL i.succ : E) = P (finRotate (n + 3) i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [cpL]
  · have alH : finRotate (n + 3) j.castSucc = j.succ := finRotate_of_lt (by omega)
    rw [alH]
    exact P.iUr j.succ
noncomputable def gVg (i : Fin (n + 3)) :
    Path (P.cpL i.castSucc) (P.cpL i.succ) :=
  Path.cU9 (P.boundary ℝ) _ _ (by
    rw [P.iUr, P.q7W]
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨i, by simpa only [edgeSet, affineSegment_eq_segment] using hx⟩)
noncomputable def e1F :
    Path (⟨P 0, P.aWK 0⟩ : P.boundary ℝ)
      ⟨P 0, P.aWK 0⟩ :=
  (Path.concat P.cpL P.gVg).cast
    P.q7V.symm P.kkk.symm
end Polygon
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (bQA dWQ eft dWR gPi qBf qBn qBm)
end PoincareMT.Proofs.M02.Topology
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (qBy f4k)
end PoincareMT.Proofs.M02.Topology
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def bBC (A : E →ᵃ[ℝ] ℝ) (v u : E) : E :=
  (A u - A v)⁻¹ • (u - v)
theorem kve (A : E →ᵃ[ℝ] ℝ) {v u : E} (h : A u ≠ A v) :
    A.linear (A.bBC v u) = 1 := by
  have hsub : A.linear (u - v) = A u - A v := A.linearMap_vsub u v
  rw [bBC, map_smul, hsub]
  change (A u - A v)⁻¹ * (A u - A v) = 1
  exact inv_mul_cancel₀ (sub_ne_zero.mpr h)
noncomputable def as1 (A : E →ᵃ[ℝ] ℝ) (v u : E) (c : ℝ) : E :=
  (c - A v) • A.bBC v u + v
theorem d0W (A : E →ᵃ[ℝ] ℝ) (v u : E) (c : ℝ) :
    A.as1 v u c = lineMap v u ((c - A v) / (A u - A v)) := by
  simp only [as1, bBC, lineMap_apply_module', div_eq_mul_inv, mul_smul]
theorem fy9 (A : E →ᵃ[ℝ] ℝ) {v u : E} (h : A u ≠ A v) (c : ℝ) :
    A (A.as1 v u c) = c := by
  change A ((c - A v) • A.bBC v u +ᵥ v) = c
  rw [map_vadd, map_smul, kve A h]
  change (c - A v) * 1 + A v = c
  ring
theorem njd (A : E →ᵃ[ℝ] ℝ) {v u : E} {c : ℝ}
    (hv : A v < c) (hu : c < A u) : A.as1 v u c ∈ openSegment ℝ v u := by
  rw [d0W]
  apply lineMap_mem_openSegment
  have o8 : 0 < A u - A v := sub_pos.mpr (hv.trans hu)
  exact ⟨div_pos (sub_pos.mpr hv) o8, (div_lt_one o8).mpr (by linarith)⟩
theorem g0k (A : E →ᵃ[ℝ] ℝ) {v u w : E} {c : ℝ}
    (hv : A v < c) (hu : c < A u) (hw : c < A w) :
    convexHull ℝ (insert v ({u, w} : Set E)) ∩ {x | A x = c} =
      segment ℝ (A.as1 v u c) (A.as1 v w c) := by
  let B : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E c - A
  have hBu : B u < 0 := sub_neg.mpr hu
  have hBw : B w < 0 := sub_neg.mpr hw
  have hBv : 0 < B v := sub_pos.mpr hv
  have heq (z : E) (hz : c < A z) : A.as1 v z c = B.aHA z v := by
    apply B.eBm (ne_of_lt ((sub_neg.mpr hz).trans hBv))
    · rw [d0W, Set.pair_comm]
      exact lineMap_mem_affineSpan_pair _ v z
    · change c - A (A.as1 v z c) = 0
      rw [fy9 A (ne_of_gt (hv.trans hz)), sub_self]
  rw [heq u hu, heq w hw]
  convert B.kds hBu hBw hBv using 2
  ext x
  change A x = c ↔ c - A x = 0
  exact eq_comm.trans sub_eq_zero.symm
theorem rJU (A : E →ᵃ[ℝ] ℝ) {v u w : E}
    (hi : AffineIndependent ℝ ![v, u, w]) (hu : A u ≠ A v) :
    A.bBC v u ≠ A.bBC v w := by
  have hlin := (affineIndependent_iff_linearIndependent_vsub ℝ ![v, u, w] 0).mp hi
  let i : {j : Fin 3 // j ≠ 0} := ⟨1, by decide⟩
  let j : {j : Fin 3 // j ≠ 0} := ⟨2, by decide⟩
  intro h
  have hij := hlin.eq_of_smul_apply_eq_smul_apply
    (A u - A v)⁻¹ (A w - A v)⁻¹ i j (inv_ne_zero (sub_ne_zero.mpr hu)) h
  have : (1 : Fin 3) = 2 := congrArg Subtype.val hij
  exact (by decide : (1 : Fin 3) ≠ 2) this
end AffineMap
end
section
open Set Metric
variable {E : Type*} [Qe E] [Qj ℝ E]
theorem IsCompact.riK {C : Set E}
    (hC : Qi C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (x : frontier C) : ∃ p : frontier C, p ≠ x := by
  obtain ⟨_, e, _⟩ := hC.gUs hcv hne
  let v : E := e x
  have hv : ‖v‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using (e x).property
  let y : sphere (0 : E) 1 :=
    ⟨-v, by simpa only [mem_sphere, dist_zero_right, norm_neg] using hv⟩
  refine ⟨e.symm y, ?_⟩
  intro h
  have hneg : -v = v := by
    have heq := congrArg (fun z : frontier C => (e z : E)) h
    simpa only [e.apply_symm_apply] using heq
  have htwo : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun z : E => z + v) hneg.symm).trans (neg_add_cancel v)
  have aom : v = 0 := (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [aom, norm_zero] at hv
  exact zero_ne_one hv
end
section
open Set Metric
open scoped unitInterval
variable {E : Type*} [Qe E] [Qj ℝ E]
theorem StarConvex.ac18 {C : Set E} (hC : StarConvex ℝ 0 C)
    {x : E} (hx : x ∉ C) {a : ℝ} (ha : 1 ≤ a) : a • x ∉ C := by
  intro hax
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have wL := hC.smul_mem hax (inv_nonneg.mpr ha0.le) (inv_le_one_of_one_le₀ ha)
  apply hx
  simpa only [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul] using wL
theorem ac19
    {C : Set E} (hC : StarConvex ℝ 0 C) (h0 : (0 : E) ∈ C)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hbound : C ⊆ ball (0 : E) ρ) :
    ∃ e : ContinuousMap.HomotopyEquiv (ball (0 : E) R \ C : Set E)
      (ball (0 : E) R \ {0} : Set E),
      (∀ x, (e x : E) = (x : E)) ∧
      ∀ x, (e.symm x : E) = max 1 (ρ / ‖(x : E)‖) • (x : E) := by
  let U : Set E := ball (0 : E) R \ C
  let V : Set E := ball (0 : E) R \ {0}
  have aF3 (x : V) : (x : E) ≠ 0 := x.property.2
  have hxnorm (x : V) : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr (aF3 x)
  let s : V → ℝ := fun x => max 1 (ρ / ‖(x : E)‖)
  let r : V → E := fun x => s x • (x : E)
  have hsone (x : V) : 1 ≤ s x := le_max_left _ _
  have hs : Ql s :=
    continuous_const.max (continuous_const.div continuous_subtype_val.norm hxnorm)
  have hr : Ql r := hs.smul continuous_subtype_val
  have jkc (x : V) : ‖r x‖ = max ‖(x : E)‖ ρ := by
    change ‖s x • (x : E)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (hsone x))]
    change max 1 (ρ / ‖(x : E)‖) * ‖(x : E)‖ = _
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul,
      div_mul_cancel₀ _ (hxnorm x)]
  have ckX (x : V) : r x ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff, jkc]
    exact max_lt_iff.mpr ⟨mem_ball_zero_iff.mp x.property.1, hρR⟩
  have hrC (x : V) : r x ∉ C := by
    intro hxC
    have hlt : ‖r x‖ < ρ := mem_ball_zero_iff.mp (hbound hxC)
    rw [jkc] at hlt
    exact (not_lt_of_ge (le_max_right _ _)) hlt
  let f : C(U, V) :=
    ⟨fun x => ⟨x, x.property.1, fun hx0 => x.property.2 (hx0.symm ▸ h0)⟩,
      continuous_subtype_val.subtype_mk _⟩
  let g : C(V, U) := ⟨fun x => ⟨r x, ckX x, hrC x⟩, hr.subtype_mk _⟩
  let T : I × V → E := fun tx => ((1 - (tx.1 : ℝ)) * s tx.2 + (tx.1 : ℝ)) •
    (tx.2 : E)
  have htime : Ql (fun tx : I × V => (tx.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hT : Ql T :=
    (((continuous_const.sub htime).mul (hs.comp continuous_snd)).add htime).smul
      (continuous_subtype_val.comp continuous_snd)
  have hscalar (t : I) (x : V) :
      1 ≤ (1 - (t : ℝ)) * s x + (t : ℝ) ∧
      (1 - (t : ℝ)) * s x + (t : ℝ) ≤ s x := by
    have hs0 : 0 ≤ s x - 1 := sub_nonneg.mpr (hsone x)
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) hs0]
    · nlinarith [mul_nonneg t.property.1 hs0]
  have gve (t : I) (x : V) : T (t, x) ∈ ball (0 : E) R := by
    have hle : ‖T (t, x)‖ ≤ ‖r x‖ := by
      change ‖((1 - (t : ℝ)) * s x + (t : ℝ)) • (x : E)‖ ≤ ‖s x • (x : E)‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (hscalar t x).1),
        abs_of_nonneg (zero_le_one.trans (hsone x))]
      exact mul_le_mul_of_nonneg_right (hscalar t x).2 (norm_nonneg _)
    exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp (ckX x)))
  have hTC (t : I) (x : V) (hxC : (x : E) ∉ C) : T (t, x) ∉ C :=
    hC.ac18 hxC (hscalar t x).1
  have aGz (t : I) (x : V) : T (t, x) ≠ 0 :=
    smul_ne_zero (ne_of_gt (zero_lt_one.trans_le (hscalar t x).1)) (aF3 x)
  have hT0 (x : V) : T (0, x) = r x := by simp [T, r]
  have hT1 (x : V) : T (1, x) = (x : E) := by simp [T]
  let HU : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id U) :=
    { toFun := fun tx => ⟨T (tx.1, f tx.2), gve tx.1 (f tx.2),
        hTC tx.1 (f tx.2) tx.2.property.2⟩
      continuous_toFun :=
        (hT.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hT0 (f x))
      map_one_left := fun x => Subtype.ext (hT1 (f x)) }
  let HV : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id V) :=
    { toFun := fun tx => ⟨T tx, gve tx.1 tx.2, aGz tx.1 tx.2⟩
      continuous_toFun := hT.subtype_mk _
      map_zero_left := fun x => Subtype.ext (hT0 x)
      map_one_left := fun x => Subtype.ext (hT1 x) }
  exact ⟨⟨f, g, ⟨HU⟩, ⟨HV⟩⟩, fun _ => rfl, fun _ => rfl⟩
theorem ac2a
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    {C : Set E} (hC : StarConvex ℝ 0 C) (h0 : (0 : E) ∈ C)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (hbound : C ⊆ ball (0 : E) ρ) :
    Jd (ball (0 : E) R \ C) := by
  obtain ⟨e, _, _⟩ := ac19 hC h0 hρ hρR hbound
  let : SimplyConnectedSpace (ball (0 : E) R \ {0} : Set E) :=
    rLI hdim 0 (hρ.trans hρR)
  exact e.simplyConnectedSpace
theorem ac2b
    [FiniteDimensional ℝ E] (hdim : 2 < Module.finrank ℝ E)
    {C : Set E} (hC : Qi C) (hconv : Convex ℝ C) (h0 : (0 : E) ∈ C)
    {R : ℝ} (hbound : C ⊆ ball (0 : E) R) :
    Jd (ball (0 : E) R \ C) := by
  have hR : 0 < R := by simpa only [mem_ball, dist_self] using hbound h0
  obtain ⟨ρ, hρ, hρC⟩ := exists_pos_lt_subset_ball hR hC.isClosed hbound
  exact ac2a hdim
    (hconv.starConvex h0) h0 hρ.1 hρ.2 hρC
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qj ℝ E] [Jh E]
  {K : SimplicialComplex ℝ E}
theorem kt1
    (hlin : ∀ s ∈ K.faces, Qv ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.aNl hlin hinj).vertices = insert (0 : E) K.vertices := by
  ext x
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hbase := hx.2
      have hnot : (0 : E) ∉ ({x} : Finset E) := by simpa using Ne.symm hx0
      rw [Finset.erase_eq_of_notMem hnot] at hbase
      exact hbase.resolve_left (Finset.singleton_nonempty x).ne_empty
  · rintro (hx | hx)
    · subst x
      exact dJm hlin hinj
    · exact dhh hlin hinj hx
theorem e29
    (hlin : ∀ s ∈ K.faces, Qv ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    {s : Finset E} (hs : s ∈ K.faces) : insert (0 : E) s ∈ (K.aNl hlin hinj).faces := by
  have hs0 : (0 : E) ∉ s := fun h =>
    (hlin s hs).b8f (subset_convexHull ℝ _ h)
  exact ⟨Finset.insert_nonempty _ _, Or.inr (by rwa [Finset.erase_insert hs0])⟩
theorem cU2 (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, Qv ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space) :
    (K.aNl hlin hinj).faces.Finite := by
  apply ((hK.union (hK.image (fun s => insert (0 : E) s))).union
    (Set.finite_singleton ({0} : Finset E))).subset
  intro s hs
  rcases hs.2 with he | n8
  · right
    rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
    · exact (hs.1.ne_empty he).elim
    · exact he
  · left
    by_cases hs0 : (0 : E) ∈ s
    · exact Or.inr ⟨s.erase 0, n8, Finset.insert_erase hs0⟩
    · exact Or.inl (by simpa only [Finset.erase_eq_of_notMem hs0] using n8)
theorem fsy (K : SimplicialComplex ℝ E)
    (hzero : (0 : E) ∈ K.vertices) :
    (K.link 0).aNl (fun _ hs => cLt hs)
      (ciF K) = K.jZ 0 := by
  ext s
  constructor
  · intro hs
    rcases hs.2 with he | ace
    · rcases (Finset.erase_eq_empty_iff s 0).mp he with he | he
      · exact (hs.1.ne_empty he).elim
      · subst s
        refine ⟨hzero, ?_⟩
        rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self (0 : E))]
        exact hzero
    · have hsubset : s ⊆ insert (0 : E) (s.erase 0) := Finset.insert_erase_subset _ _
      refine ⟨K.down_closed ace.2.2 hsubset hs.1, ?_⟩
      exact K.down_closed ace.2.2
        ((Finset.insert_subset_insert 0 hsubset).trans (by simp)) (Finset.insert_nonempty _ _)
  · intro hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    by_cases he : s.erase 0 = ∅
    · exact Or.inl he
    · right
      exact ⟨K.down_closed hs.1 (Finset.erase_subset _ _) (Finset.nonempty_iff_ne_empty.mpr he),
        Finset.notMem_erase _ _,
        K.down_closed hs.2 (Finset.insert_subset_insert 0 (Finset.erase_subset _ _))
          (Finset.insert_nonempty _ _)⟩
end Geometry.SimplicialComplex
end
section
namespace bnj
variable {ι : Type*} [Jh ι]
noncomputable def e5S (s : Finset ι) (η : ℝ) (q : ι → ℝ) : ℝ :=
  ∑ i ∈ s, (q i - η)
noncomputable def cFr (s : Finset ι) (η : ℝ) (q : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ s then
    η + (q i - η) * (1 - (s.card : ℝ) * η) / e5S s η q else 0
theorem acOi (s : Finset ι) (η : ℝ) (q : ι → ℝ)
    (hm : e5S s η q ≠ 0) : ∑ i ∈ s, cFr s η q i = 1 := by
  have he : (∑ i ∈ s, cFr s η q i) =
      ∑ i ∈ s, (η + (q i - η) * (1 - (s.card : ℝ) * η) / e5S s η q) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [cFr, if_pos hi]
  rw [he, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  change (∑ _i ∈ s, η) + e5S s η q * (1 - (s.card : ℝ) * η) /
    e5S s η q = 1
  rw [mul_div_cancel_left₀ _ hm]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring
theorem acOj (s : Finset ι) (η : ℝ) (q : ι → ℝ)
    (hsum : ∑ i ∈ s, q i = 1) (hsupport : ∀ i ∉ s, q i = 0)
    (hden : 1 - (s.card : ℝ) * η ≠ 0) : cFr s η q = q := by
  have hm : e5S s η q = 1 - (s.card : ℝ) * η := by
    simp only [e5S, Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul]
  funext i
  by_cases hi : i ∈ s
  · simp only [cFr, if_pos hi, hm, mul_div_cancel_right₀ _ hden]
    ring
  · simp only [cFr, if_neg hi, hsupport i hi]
end bnj
end
section
open Set Filter
open scoped Topology
namespace ContinuousMap
variable {E B Z : Type*} [Qe E] [Qj ℝ E] [ProperSpace E]
  [Qb B] [LocallyCompactSpace B] [Qb Z]
theorem acMk {D : Set E}
    (hD : Qi D) (hc : Convex ℝ D) (hi : (interior D).Nonempty)
    (f : C(E × B, Z)) (T : Set Z) [ContractibleSpace T]
    (cW : ∀ x ∈ frontier D, ∀ b : B, f (x, b) ∈ T) :
    ∃ g : C(E × B, Z),
      (∀ x ∉ interior D, ∀ b : B, g (x, b) = f (x, b)) ∧
      ∀ x ∈ D, ∀ b : B, g (x, b) ∈ T := by
  classical
  let b : C(frontier D × B, T) :=
    ⟨fun z => ⟨f (z.1, z.2), cW z.1 z.1.property z.2⟩,
      (f.continuous.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk _⟩
  obtain ⟨e, he⟩ := acMl hD.isClosed hc hi hD.isBounded b
  let g : E × B → Z := fun z =>
    if hx : z.1 ∈ D then (e (⟨z.1, hx⟩, z.2) : Z) else f z
  have hfix : EqOn g f (Prod.fst ⁻¹' (interior D)ᶜ) := by
    intro z hz
    by_cases hzd : z.1 ∈ D
    · have hzf : z.1 ∈ frontier D := by
        rw [frontier, hD.isClosed.closure_eq]
        exact ⟨hzd, hz⟩
      change (if hx : z.1 ∈ D then (e (⟨z.1, hx⟩, z.2) : Z) else f z) = f z
      rw [dif_pos hzd]
      exact congrArg Subtype.val (he ⟨z.1, hzf⟩ z.2)
    · simp only [g, dif_neg hzd]
  have hhG : Qr g (Prod.fst ⁻¹' D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : (Prod.fst ⁻¹' D : Set (E × B)) → D × B :=
      fun z => (⟨z.1.1, z.2⟩, z.1.2)
    have hk : Ql k :=
      (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
    convert (continuous_subtype_val.comp e.continuous).comp hk using 1
    ext z
    have hz : z.1.1 ∈ D := z.property
    simp only [domRestrict_apply, g, dif_pos hz]
    rfl
  have hcover : (Prod.fst ⁻¹' D : Set (E × B)) ∪
      Prod.fst ⁻¹' (interior D)ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.1 ∈ D
    · exact Or.inl hz
    · exact Or.inr (fun h => hz (interior_subset h))
  have hg : Ql g := by
    have h := hhG.union_of_isClosed (f.continuous.continuousOn.congr hfix)
      (hD.isClosed.preimage continuous_fst) (isOpen_interior.isClosed_compl.preimage
        continuous_fst)
    rw [hcover] at h
    exact continuousOn_univ.mp h
  refine ⟨⟨g, hg⟩, fun x hx b => hfix hx, ?_⟩
  intro x hx b
  change (if hy : x ∈ D then (e (⟨x, hy⟩, b) : Z) else f (x, b)) ∈ T
  rw [dif_pos hx]
  exact (e (⟨x, hx⟩, b)).property
theorem acIt {C U : Set E}
    (hC : Qi C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    (hU : IsOpen U) (cW : frontier C ⊆ U)
    (f : C(E × B, Z)) (T : Set Z) [ContractibleSpace T]
    (hmem : ∀ x ∈ C ∩ U, ∀ b : B, f (x, b) ∈ T) :
    ∃ g : C(E × B, Z),
      (∀ᶠ x in 𝓝ˢ ((interior C)ᶜ), ∀ b : B, g (x, b) = f (x, b)) ∧
      ∀ x ∈ C, ∀ b : B, g (x, b) ∈ T := by
  obtain ⟨D, hD, hDc, hDi, hDC, ad6⟩ := hC.rHE hc hi hU cW
  have hDf : frontier D ⊆ C ∩ U := by
    intro x hx
    have hxd : x ∈ D := hD.isClosed.frontier_subset hx
    have hxc : x ∈ C := interior_subset (hDC hxd)
    exact ⟨hxc, ad6 ⟨hxc, hx.2⟩⟩
  obtain ⟨g, hfix, hgm⟩ := f.acMk hD hDc hDi T
    (fun x hx => hmem x (hDf hx))
  refine ⟨g, ?_, ?_⟩
  · have iJ : Dᶜ ∈ 𝓝ˢ ((interior C)ᶜ) :=
      hD.isClosed.isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr hDC)
    filter_upwards [iJ] with x hx b
    exact hfix x (fun hxi => hx (interior_subset hxi)) b
  · intro x hx b
    by_cases hxd : x ∈ D
    · exact hgm x hxd b
    · have hxi : x ∉ interior D := fun h => hxd (interior_subset h)
      rw [hfix x hxi b]
      exact hmem x ⟨hx, ad6 ⟨hx, hxi⟩⟩ b
end ContinuousMap
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [AddCommGroup E] [Module ℝ E]
def fzw (G : SimpleGraph V) : Set G.ConnectedComponent :=
  {C | ∃ v ∈ C.supp, v ∈ G.support}
theorem ac4o (G : SimpleGraph V)
    (C : G.fzw) (v : C.val) : v.val ∈ G.support := by
  obtain ⟨a, ha, has⟩ := C.property
  by_cases h : v.val = a
  · exact h ▸ has
  · exact mem_support_of_reachable h (C.val.reachable_of_mem_supp v.property ha)
theorem IsCycles.ac4p {G : SimpleGraph V} (hG : G.IsCycles)
    (C : G.fzw) (v : C.val) :
    (C.val.toSimpleGraph.neighborSet v).ncard = 2 := by
  rw [C.val.co0]
  exact hG (G.mem_support.mp (G.ac4o C v))
theorem ac4q (G : SimpleGraph V) (p : V → E) :
    G.akK p = ⋃ C : G.fzw,
      C.val.toSimpleGraph.akK (fun v => p v.val) := by
  ext x
  constructor
  · rintro ⟨v, w, hvw, hx⟩
    let C := G.connectedComponentMk v
    have hv : v ∈ C := rfl
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hv hvw
    let C' : G.fzw := ⟨C, v, hv, hvw.mem_support_left⟩
    exact mem_iUnion.mpr ⟨C', ⟨v, hv⟩, ⟨w, hw⟩, hvw, hx⟩
  · intro hx
    obtain ⟨C, v, w, hvw, hx⟩ := mem_iUnion.mp hx
    exact ⟨v.val, w.val, hvw, hx⟩
theorem IsCycles.ac31 [Finite V] {G : SimpleGraph V}
    (hG : G.IsCycles) (p : V → E) (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (n : G.fzw → ℕ) (P : ∀ C, Polygon E (n C + 3)),
      (∀ C, Function.Injective (P C) ∧ (P C).vH ∧
        (P C).boundary ℝ = C.val.toSimpleGraph.akK (fun v => p v.val)) ∧
      G.akK p = ⋃ C, (P C).boundary ℝ ∧
      Pairwise (fun C D => Disjoint ((P C).boundary ℝ) ((P D).boundary ℝ)) := by
  have hex (C : G.fzw) :=
    C.val.toSimpleGraph.f7p (fun v => p v.val)
      C.val.connected_toSimpleGraph (hG.ac4p C)
      (hinj.comp Subtype.val_injective) (fun {_ _ _ _} hvw hab => hinter hvw hab)
  choose n P amM nmC hbound using hex
  refine ⟨n, P, fun C => ⟨amM C, nmC C, hbound C⟩, ?_, ?_⟩
  · simp only [hbound, G.ac4q p]
  · intro C D hCD
    rw [hbound, hbound]
    exact G.e04 p hinj hinter
      (fun h => hCD (Subtype.ext h))
end SimpleGraph
end
section
open Set
open scoped ContDiff
namespace ContinuousAffineMap
variable {E F : Type*} [Qe E] [Qj ℝ E] [CompleteSpace E]
  [Qe F] [Qj ℝ F] [FiniteDimensional ℝ F]
theorem acHu (a : F →ᴬ[ℝ] E)
    {Q : F → E →L[ℝ] F} (hQ : Qk ℝ ∞ Q)
    (hnorm : ∀ x, Function.RightInverse a.contLinear (Q x))
    (x0 : F) {C : Set F} (hC : Qi C) :
    ∃ e : Qd (F × (Q x0).ker) E,
      (e : F × (Q x0).ker → E) = a.b3U Q x0 ∧
      (∀ x ∈ C, (x, 0) ∈ e.source) ∧ Qp ℝ ∞ e.symm e.target := by
  obtain ⟨r, hCr⟩ := hC.isBounded.subset_ball (0 : F)
  obtain ⟨ε, hε, hinj⟩ := a.acHt Q x0 (hnorm x0)
    (isCompact_closedBall (0 : F) r) (convex_closedBall (0 : F) r)
    ((hQ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn)
  let f := a.b3U Q x0
  have hf : Qk ℝ ∞ f := a.acHv hQ x0
  let V := {z : F × (Q x0).ker | (fderiv ℝ f z).IsInvertible}
  have hV : IsOpen V := ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  let U := (Metric.ball (0 : F) r ×ˢ Metric.ball (0 : (Q x0).ker) ε) ∩ V
  have hU : IsOpen U := (Metric.isOpen_ball.prod Metric.isOpen_ball).inter hV
  have hi : InjOn f U := by
    apply hinj.mono
    intro z hz
    exact ⟨Metric.ball_subset_closedBall hz.1.1, hz.1.2⟩
  obtain ⟨e, he, hes, hei⟩ := hf.acHw
    (by simp) hU hi (fun z hz => hz.2)
  refine ⟨e, he, ?_, hei⟩
  intro x hx
  rw [hes]
  refine ⟨⟨hCr hx, Metric.mem_ball_self hε⟩, ?_⟩
  exact a.acHx x0 x
    (hQ.differentiable (by simp)).differentiableAt (hnorm x0) (hnorm x)
end ContinuousAffineMap
end
section
open Set ContinuousLinearMap
open scoped Topology ContDiff
variable {X E F : Type*} [Qe X] [Qj ℝ X]
  [FiniteDimensional ℝ X] [Qe E] [Jb ℝ E]
  [FiniteDimensional ℝ E] [Qe F] [Jb ℝ F]
  [FiniteDimensional ℝ F]
theorem Continuous.acH4
    {f : X → E →L[ℝ] F} (hf : Ql f) (J : F →L[ℝ] E)
    (hframe : ∀ x, Function.RightInverse J (f x)) (n : ℕ∞)
    {C S U : Set X} (hC : Qi C) (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : Qp ℝ n f U) (A : Set E)
    (adx : ∀ x ∈ C, (f x).ker.aHD A) :
    ∃ g : X → E →L[ℝ] F, Qk ℝ n g ∧
      (∀ x, Function.RightInverse J (g x)) ∧ EqOn g f S ∧
      ∀ x ∈ C, (g x).ker.aHD A := by
  let Q0 := f 0
  let T : Set (E →L[ℝ] F) := {Q | (cXg J Q0 Q).ker.aHD A}
  have hT : IsOpen T := niA J Q0 (hframe 0) A
  have hmem : MapsTo f C T := by
    intro x hx
    change (cXg J Q0 (f x)).ker.aHD A
    rw [gZU J Q0 (f x) (hframe x)]
    exact adx x hx
  obtain ⟨g, hg, heq, _, hgt⟩ := hf.acH5 n hC hS hU hfU hT hmem
    (ε := 1) zero_lt_one
  refine ⟨fun x => cXg J Q0 (g x),
    (niD J Q0 n).comp hg,
    fun x => niE J Q0 (hframe 0) (g x), ?_, hgt⟩
  intro x hx
  change cXg J Q0 (g x) = f x
  rw [heq hx, gZU J Q0 (f x) (hframe x)]
end
section
open Set Filter
open scoped Topology
namespace Geometry.aLx
variable {E : Type*} [Qe E] [Jb ℝ E]
  [FiniteDimensional ℝ E]
theorem a9G.rFh {P Q : E → aLx E}
    {A B U V : Set E} (hP : a9G P U) (hQ : a9G Q V)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsClosed A) (hB : IsClosed B)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (heq : P =ᶠ[𝓝ˢ (A ∩ B)] Q) :
    ∃ W : Set E, IsOpen W ∧ A ∪ B ⊆ W ∧
      ∃ R : E → aLx E, a9G R W ∧
        (∀ x ∈ W, (x ∈ U ∧ R x = P x) ∨ (x ∈ V ∧ R x = Q x)) ∧
        R =ᶠ[𝓝ˢ A] P ∧ R =ᶠ[𝓝ˢ B] Q := by
  classical
  obtain ⟨O, hO, hABO, bnl⟩ := eventually_nhdsSet_iff_exists.mp heq
  obtain ⟨U', V', hU', hV', klR, klS, hU'U, hV'V, acIc⟩ :=
    hA.acId hB hU hV hO hAU hBV hABO
  let R : E → aLx E := U'.piecewise P Q
  have hRP : EqOn R P U' := U'.piecewise_eqOn P Q
  have hRQ : EqOn R Q V' := by
    intro x hx
    by_cases hxu : x ∈ U'
    · exact (hRP hxu).trans (bnl x (acIc ⟨hxu, hx⟩))
    · exact piecewise_eq_of_notMem U' P Q hxu
  refine ⟨U' ∪ V', hU'.union hV', union_subset_union klR klS, R,
    ((hP.mono hU'U).congr hU' hRP).union ((hQ.mono hV'V).congr hV' hRQ) hU' hV',
    ?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact Or.inl ⟨hU'U hx, hRP hx⟩
    · exact Or.inr ⟨hV'V hx, hRQ hx⟩
  · filter_upwards [hU'.mem_nhdsSet.mpr klR] with x hx
    exact hRP hx
  · filter_upwards [hV'.mem_nhdsSet.mpr klS] with x hx
    exact hRQ hx
end Geometry.aLx
end
section
open Set ContinuousLinearMap
namespace ContinuousMap
variable {X E F : Type*} [Qb X] [NormalSpace X]
  [Qe E] [Qj ℝ E] [FiniteDimensional ℝ E]
  [Qe F] [Qj ℝ F] [FiniteDimensional ℝ F]
theorem rFz {s : Set X} (hs : IsClosed s)
    (f : C(s, E →L[ℝ] F)) (J : F →L[ℝ] E) (Q0 : E →L[ℝ] F)
    (h0 : Function.RightInverse J Q0) (hf : ∀ x, Function.RightInverse J (f x)) :
    ∃ g : C(X, E →L[ℝ] F), (∀ x, Function.RightInverse J (g x)) ∧
      ∀ x : s, g x = f x := by
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hs
  refine ⟨⟨fun x => cXg J Q0 (g x),
    (niD J Q0 0).continuous.comp g.continuous⟩,
    fun x => niE J Q0 h0 (g x), ?_⟩
  intro x
  have hx : g x = f x := congrArg (fun k : C(s, E →L[ℝ] F) => k x) hg
  change cXg J Q0 (g x) = f x
  rw [hx, gZU J Q0 (f x) (hf x)]
end ContinuousMap
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qj ℝ E]
  {K : SimplicialComplex ℝ E}
theorem rFB
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    InjOn (fun x => r x • x) K.vertices := by
  intro x hx y hy hxy
  apply hinj (vertices_subset_space hx) (vertices_subset_space hy)
  have h := congrArg NormedSpace.normalize hxy
  simpa only [normalize_smul_of_pos (hr x hx), normalize_smul_of_pos (hr y hy)] using h
variable [Jh E]
theorem acIP
    (hlin : ∀ s ∈ K.faces, Qv ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    (K.cxv hlin hinj r hr).vertices = (fun x => r x • x) '' K.vertices := by
  ext y
  constructor
  · intro hy
    obtain ⟨s, hs, he⟩ := hy
    change s.image (fun x => r x • x) = {y} at he
    have caD : y ∈ s.image (fun x => r x • x) := by rw [he]; simp
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp caD
    exact ⟨x, ala hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨{x}, hx, by simp⟩
variable [FiniteDimensional ℝ E]
theorem geW (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite)
    (hlin : ∀ s ∈ K.faces, Qv ℝ ((↑) : s → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (r : E → ℝ) (hr : ∀ x ∈ K.vertices, 0 < r x) :
    ∃ (f g : E → E) (e : K.space ≃ₜ (K.cxv hlin hinj r hr).space),
      K.n9 f ∧ (K.cxv hlin hinj r hr).n9 g ∧
      EqOn f (fun x => r x • x) K.vertices ∧
      (∀ x : K.space, (e x : E) = f x) ∧
      (∀ y : (K.cxv hlin hinj r hr).space, (e.symm y : E) = g y) := by
  let v : E → E := fun x => r x • x
  let w : E → E := Function.invFunOn v K.vertices
  have hv := rFB hinj r hr
  obtain ⟨f, g, e, hf, hg, hfv, _, hef, heg⟩ :=
    K.gWJ (K.cxv hlin hinj r hr) hK v w
      (fun s hs => ⟨s.image v, ⟨s, hs, rfl⟩, by simp⟩)
      (by
        rintro _ ⟨s, hs, rfl⟩
        refine ⟨s, hs, ?_⟩
        rw [Finset.coe_image]
        exact (hv.invFunOn_image (ala hs)).subset)
      hv.leftInvOn_invFunOn
      (by
        rw [acIP]
        exact (surjOn_image v K.vertices).rightInvOn_invFunOn)
  exact ⟨f, g, e, hf, hg, hfv, hef, heg⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Jh E]
theorem acTe (A : E →ᵃ[ℝ] ℝ) {s : Finset E}
    (hs : s.card = 3) {q : E} (hqs : q ∈ s) (hq : A q = 0)
    (hreg : ∀ z ∈ s, z ≠ q → A z ≠ 0)
    (hnontriv : ∃ x ∈ convexHull ℝ (s : Set E) ∩ {x | A x = 0}, x ≠ q) :
    ∃ u v : E, s = {q, u, v} ∧ A u < 0 ∧ 0 < A v := by
  rcases A.nj6 hs hqs hq hreg with h | h
  · obtain ⟨x, hx, hxq⟩ := hnontriv
    rw [h] at hx
    exact (hxq hx).elim
  · obtain ⟨he, _⟩ := h
    obtain ⟨u, v, hu, hv, hpair⟩ := he
    have heq : s.erase q = {u, v} := Finset.coe_injective (by
      simpa only [Finset.coe_pair] using hpair)
    refine ⟨u, v, ?_, hu, hv⟩
    rw [← heq, Finset.insert_erase hqs]
end AffineMap
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {E : Type*} [Qe E] [Qj ℝ E] {n : ℕ}
theorem kvh (P : Polygon E n) (i : Fin n) : IsClosed (P.edgeSet ℝ i) := by
  rw [P.brM]
  exact (P.aq4 i).finite_toSet.isClosed_convexHull ℝ
theorem isClosed_boundary (P : Polygon E n) : IsClosed (P.boundary ℝ) :=
  isClosed_iUnion_of_finite P.kvh
theorem rKo (P : Polygon E n) (q : E) :
    ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ ∃ i, q ∈ P.edgeSet ℝ i ∧ x ∈ P.edgeSet ℝ i := by
  have h (i : Fin n) : ∀ᶠ x in 𝓝 q, x ∈ P.edgeSet ℝ i → q ∈ P.edgeSet ℝ i := by
    by_cases hq : q ∈ P.edgeSet ℝ i
    · exact Eventually.of_forall fun _ _ => hq
    · filter_upwards [(P.kvh i).isOpen_compl.mem_nhds hq] with x hx
      exact fun hi => (hx hi).elim
  filter_upwards [Filter.eventually_all.mpr h] with x hx
  constructor
  · intro hxb
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxb
    exact ⟨i, hx i hi, hi⟩
  · rintro ⟨i, _, hi⟩
    exact mem_iUnion.mpr ⟨i, hi⟩
theorem aVV (P : Polygon E n) (hP : P.vH)
    (hinj : Function.Injective P) (i j : Fin n) :
    P i ∈ P.edgeSet ℝ j ↔ i = j ∨ i = finRotate n j := by
  have hv : P i ∈ (P.aSn hP).vertices := by
    rw [P.i4G]
    exact mem_range_self i
  rw [P.brM,
    (P.aSn hP).vertex_mem_convexHull_iff hv (P.nlb hP j)]
  simp only [aq4, Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff]
theorem nk9 (P : Polygon E n)
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin n) :
    ∀ᶠ x in 𝓝 (P i), x ∈ P.boundary ℝ ↔
      x ∈ P.edgeSet ℝ ((finRotate n).symm i) ∪ P.edgeSet ℝ i := by
  filter_upwards [P.rKo (P i)] with x hx
  rw [hx]
  constructor
  · rintro ⟨j, hj, hxj⟩
    rw [P.aVV hP hinj] at hj
    rcases hj with rfl | hj
    · exact Or.inr hxj
    · have hji : j = (finRotate n).symm i := by rw [hj, Equiv.symm_apply_apply]
      exact Or.inl (hji ▸ hxj)
  · rintro (hp | hn)
    · refine ⟨_, ?_, hp⟩
      exact (P.aVV hP hinj i _).mpr
        (Or.inr (Equiv.apply_symm_apply _ _).symm)
    · exact ⟨i, (P.aVV hP hinj i i).mpr (Or.inl rfl), hn⟩
theorem kvg (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) {q : E}
    (hqv : q ∉ range P) {i : Fin (n + 3)} (hqi : q ∈ P.edgeSet ℝ i) :
    ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ x ∈ P.edgeSet ℝ i := by
  filter_upwards [P.rKo q] with x hx
  rw [hx]
  constructor
  · rintro ⟨j, hqj, hxj⟩
    have hji := P.dKD hP hinj hqv hqj hqi
    exact hji ▸ hxj
  · intro hxi
    exact ⟨i, hqi, hxi⟩
end Polygon
end
section
open Set
namespace Polygon
theorem acUY {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (hnv : P.cjG) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.aV3 a ≠ P.aV3 b := by
  obtain ⟨q, hq, hreg, abZ⟩ := P.rKr hP hinj hnv 0
  exact P.acUZ hnv hq hreg abZ
theorem acU0 {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (hnv : P.cjG) :
    ¬ IsPreconnected (P.boundary ℝ)ᶜ := by
  intro h
  let : PreconnectedSpace ↥((P.boundary ℝ)ᶜ) := isPreconnected_iff_preconnectedSpace.mp h
  obtain ⟨a, ha, b, hb, hne⟩ := P.acUY hP hinj hnv
  exact hne ((P.rKI hnv).apply_eq_of_preconnectedSpace
    (⟨a, ha⟩ : ↥((P.boundary ℝ)ᶜ)) ⟨b, hb⟩)
end Polygon
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem mIv (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : e.card = 2) (hreg : ∀ u ∈ e, A u ≠ 0) {x : E}
    (hx : x ∈ convexHull ℝ (e : Set E)) (hAx : A x = 0) : A.aJR e := by
  classical
  obtain ⟨u, hu, v, hv, hAu, hAv⟩ := A.nla hreg hx hAx
  have huv : u ≠ v := fun h => (h ▸ hAu).not_gt hAv
  have hsub : ({u, v} : Finset E) ⊆ e :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [he, Finset.card_pair huv])
  exact ⟨u, v, hAu, hAv, by rw [← heq, Finset.coe_pair]⟩
theorem njV (A : E →ᵃ[ℝ] ℝ)
    {e f t : Finset E} (he : A.aJR e) (hf : A.aJR f)
    (ht : t.card = 3) (hreg : ∀ u ∈ t, A u ≠ 0)
    (het : e ⊆ t) (hft : f ⊆ t) (hne : e ≠ f) :
    segment ℝ (A.bum e he) (A.bum f hf) =
      convexHull ℝ (t : Set E) ∩ {x | A x = 0} := by
  classical
  have hpoint := A.dix e he
  obtain ⟨e', f', he', hf', fN9, hf't, hne', sO⟩ :=
    A.iOh ht hreg
      ⟨A.bum e he, convexHull_mono het hpoint.1, hpoint.2⟩
  have dmY {g : Finset E} (hg : A.aJR g) (hgt : g ⊆ t) :
      g.cwz (fun u => decide (0 < A u)) :=
    (A.dtw g (fun u hu => hreg u (hgt hu))).mp hg
  have dmx {g : Finset E} (hg : A.aJR g) (hgt : g ⊆ t) : g = e ∨ g = f :=
    (dmY he het).rG2 (dmY hf hft) (dmY hg hgt)
      ht het hft hgt hne
  rcases dmx he' fN9 with rfl | rfl <;>
    rcases dmx hf' hf't with rfl | rfl
  · exact (hne' rfl).elim
  · exact sO.symm
  · exact (segment_symm ℝ _ _).trans sO.symm
  · exact (hne' rfl).elim
end AffineMap
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem acKX
    (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) {t u : Finset E}
    (ht : t ∈ K.faces) (hu : u ∈ K.faces) (htcard : t.card = 3) (hucard : u.card = 3)
    (hne : t ≠ u) {x : E} (hxt : x ∈ convexHull ℝ (t : Set E))
    (hxu : x ∈ convexHull ℝ (u : Set E)) (hAx : A x = 0) :
    ∃ (e : Finset E) (he : A.aJR e), e ∈ K.faces ∧ e ⊆ t ∧ e ⊆ u ∧
      A.bum e he = x := by
  classical
  have hx : x ∈ convexHull ℝ ((t ∩ u : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull ht hu]
    exact ⟨hxt, hxu⟩
  have dmI : ∀ v ∈ t ∩ u, A v ≠ 0 := by
    intro v hv
    exact hreg v (K.down_closed ht
      (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1) (Finset.singleton_nonempty v))
  obtain ⟨a, ha, b, hb, hAa, hAb⟩ := A.nla dmI hx hAx
  have hab : a ≠ b := fun h => (h ▸ hAa).not_gt hAb
  have hsub : ({a, b} : Finset E) ⊆ t ∩ u :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hlo := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at hlo
  have gfv : t ∩ u ≠ t := fun heq => hne
    (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by omega))
  have hhi := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, gfv⟩)
  have hcard : (t ∩ u).card = 2 := by omega
  have he := A.mIv hcard dmI hx hAx
  refine ⟨t ∩ u, he, K.down_closed ht Finset.inter_subset_left
    (Finset.card_pos.mp (by omega)), Finset.inter_subset_left, Finset.inter_subset_right, ?_⟩
  exact (AffineMap.aJR.existsUnique A he).unique
    (A.dix _ he) ⟨hx, hAx⟩
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Homeomorph
variable {X Y : Type*} [Qb X] [Qb Y]
  {s b : Set X} {t c : Set Y}
def aqz (e : s ≃ₜ t) (hb : b ⊆ s) (hc : c ⊆ t)
    (he : ∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ c) : b ≃ₜ c where
  toFun x := ⟨e ⟨x, hb x.property⟩, (he ⟨x, hb x.property⟩).mp x.property⟩
  invFun y := ⟨e.symm ⟨y, hc y.property⟩,
    (he (e.symm ⟨y, hc y.property⟩)).mpr (by simp)⟩
  left_inv x := Subtype.ext (congrArg (fun z : s => (z : X)) (e.symm_apply_apply _))
  right_inv y := Subtype.ext (congrArg (fun z : t => (z : Y)) (e.apply_symm_apply _))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem aH0 (e : s ≃ₜ t) (eb : b ≃ₜ c)
    (hb : b ⊆ s) (hc : c ⊆ t)
    (he : ∀ x : b, e ⟨x, hb x.property⟩ = ⟨eb x, hc (eb x).property⟩)
    (x : s) : (x : X) ∈ b ↔ (e x : Y) ∈ c := by
  constructor
  · intro hx
    have h := congrArg (fun z : t => (z : Y)) (he ⟨x, hx⟩)
    exact h.symm ▸ (eb ⟨x, hx⟩).property
  · intro hx
    let y : b := eb.symm ⟨e x, hx⟩
    have hy : e ⟨y, hb y.property⟩ = e x := by
      rw [he]
      apply Subtype.ext
      exact congrArg (fun z : c => (z : Y)) (eb.apply_symm_apply ⟨e x, hx⟩)
    have hv := congrArg (fun z : s => (z : X)) (e.injective hy)
    exact hv ▸ y.property
end Homeomorph
namespace Set
variable (E : Type*) [Qe E]
  {X : Type*} [Qb X]
def aPk (s b : Set X) : Prop :=
  b ⊆ s ∧ ∃ e : s ≃ₜ closedBall (0 : E) 1,
    ∀ x : s, (x : X) ∈ b ↔ (e x : E) ∈ sphere (0 : E) 1
variable {E}
theorem aPk.bnm {Y : Type*} [Qb Y]
    {s b : Set X} {t c : Set Y} (ht : aPk E t c)
    (hb : b ⊆ s) (H : s ≃ₜ t)
    (hH : ∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ c) : aPk E s b := by
  obtain ⟨_, e, he⟩ := ht
  exact ⟨hb, H.trans e, fun x => (hH x).trans (he (H x))⟩
theorem mHc [Qj ℝ E] {s : Set E}
    (hs : Qi s) (hcv : Convex ℝ s) (hne : (interior s).Nonempty) :
    aPk E s (frontier s) := by
  obtain ⟨e, eb, he⟩ := hs.gUs hcv hne
  exact ⟨hs.isClosed.frontier_subset, e, fun x =>
    e.aH0 eb hs.isClosed.frontier_subset sphere_subset_closedBall he x⟩
theorem aPk.exists_extension [Qj ℝ E] [ProperSpace E] [Nontrivial E]
    {F Y : Type*} [Qe F] [Qj ℝ F] [ProperSpace F] [Nontrivial F]
    [Qb Y] {s b : Set X} {t c : Set Y}
    (hs : aPk E s b) (ht : aPk F t c) (eb : b ≃ₜ c) :
    ∃ e : s ≃ₜ t,
      (∀ x : b, e ⟨x, hs.1 x.property⟩ = ⟨eb x, ht.1 (eb x).property⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (e x : Y) ∈ c) := by
  obtain ⟨hb, hX, hXb⟩ := hs
  obtain ⟨hc, hY, hYc⟩ := ht
  let hA := hX.aqz hb sphere_subset_closedBall hXb
  let hB := hY.aqz hc sphere_subset_closedBall hYc
  obtain ⟨e, he⟩ := Homeomorph.ac4W
    (fun x : b => (⟨x, hb x.property⟩ : s))
    (fun y : c => (⟨y, hc y.property⟩ : t)) hX hY hA hB
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl) eb
  exact ⟨e, he, e.aH0 eb hb hc he⟩
end Set
end
section
open Set
namespace Module.Basis
variable {ι E F : Type*} [Qe E] [Qj ℝ E]
  [Qe F] [Qj ℝ F]
theorem acX7 (b : Basis ι ℝ E) (s : Set ι) :
    b.gfa s s = (Submodule.span ℝ (b '' s) : Set E) := by
  ext x
  constructor
  · intro hx
    apply b.mem_span_image.mpr
    intro i hi
    by_contra his
    exact Finsupp.mem_support_iff.mp hi (le_antisymm (hx.2 i his) (hx.1 i his))
  · intro hx
    have hs := b.mem_span_image.mp hx
    have hz : ∀ i ∉ s, b.repr x i = 0 := by
      intro i hi
      exact Finsupp.notMem_support_iff.mp (fun h => hi (hs h))
    exact ⟨fun i hi => (hz i hi).ge, fun i hi => (hz i hi).le⟩
theorem acKn [Finite ι] (b : Basis ι ℝ E) {s : Set ι}
    (Q : E →L[ℝ] F) (hQ : InjOn Q (convexHull ℝ (insert 0 (b '' s)))) :
    InjOn Q (Submodule.span ℝ (b '' s)) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  apply b.nje (s := s) (t := s) Q
    (by simpa only [union_self] using hQ)
  · rw [b.acX7]
    exact (Submodule.span ℝ (b '' s)).sub_mem hx hy
  · rw [map_sub, he, sub_self]
end Module.Basis
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qe E] [Qj ℝ E] [Jh E]
theorem gSk (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (x : K.space) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      (∀ t ∈ K.faces, (x : E) ∈ convexHull ℝ (t : Set E) → s ⊆ t) ∧
      ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧
        Subtype.val '' V ⊆ (K.ags s).space := by
  classical
  let T := hfinite.toFinset.filter (fun s : Finset E => (x : E) ∈ convexHull ℝ (s : Set E))
  have hT : T.Nonempty := by
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp x.property
    exact ⟨s, Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hs, hxs⟩⟩
  obtain ⟨s, hsT, hmin⟩ := T.exists_min_image (fun t => t.card) hT
  obtain ⟨gRP, hxs⟩ := Finset.mem_filter.mp hsT
  have hsK := hfinite.mem_toFinset.mp gRP
  have hsub : ∀ t ∈ K.faces, (x : E) ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
    intro t ht hxt
    have hxi : (x : E) ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      simpa only [Finset.coe_inter] using K.inter_subset_convexHull hsK ht ⟨hxs, hxt⟩
    have hne : (s ∩ t).Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he] at hxi
    have hiK := K.down_closed hsK Finset.inter_subset_left hne
    have hiT : s ∩ t ∈ T :=
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr hiK, hxi⟩
    have he : s ∩ t = s :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ hiT)
    exact he ▸ Finset.inter_subset_right
  let F := hfinite.toFinset.filter (fun t => ¬s ⊆ t)
  let D := ⋃ t ∈ F, convexHull ℝ (t : Set E)
  have hD : IsClosed D :=
    (F.finite_toSet.isCompact_biUnion
      (fun t _ => t.finite_toSet.isCompact_convexHull ℝ)).isClosed
  have hxD : (x : E) ∉ D := by
    intro hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
    obtain ⟨htK, hst⟩ := Finset.mem_filter.mp ht
    exact hst (hsub t (hfinite.mem_toFinset.mp htK) hxt)
  let V : Set K.space := Subtype.val ⁻¹' Dᶜ
  refine ⟨s, hsK, hxs, hsub, V, hD.isOpen_compl.preimage continuous_subtype_val, hxD, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp y.property
  have hst : s ⊆ t := by
    by_contra h
    exact hy (mem_iUnion₂.mpr ⟨t,
      Finset.mem_filter.mpr ⟨hfinite.mem_toFinset.mpr ht, h⟩, hyt⟩)
  exact convexHull_subset_space
    (show t ∈ (K.ags s).faces from
      ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩) hyt
theorem acWx (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (x : K.space) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      ∃ V : Set K.space, IsOpen V ∧ x ∈ V ∧
        Subtype.val '' V ⊆ (K.ags s).space := by
  obtain ⟨s, hs, hxs, _, V, hV, hxV, e1o⟩ :=
    K.gSk hfinite x
  exact ⟨s, hs, hxs, V, hV, hxV, e1o⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped Pointwise Topology
namespace Set
variable {E : Type*} [Qe E] [Qj ℝ E]
theorem f6M {C : Set E} {p l : E}
    (hp : p ∈ intrinsicInterior ℝ C) (hl : l ∈ (affineSpan ℝ C).direction) :
    ∃ r : ℝ, 0 < r ∧ r • l + p ∈ C := by
  obtain ⟨q, hq, rfl⟩ := mem_intrinsicInterior.mp hp
  let f : ℝ → affineSpan ℝ C := fun r =>
    ⟨r • l + (q : E), (affineSpan ℝ C).vadd_mem_of_mem_direction
      ((affineSpan ℝ C).direction.smul_mem r hl) q.property⟩
  have hf : Ql f :=
    ((continuous_id.smul continuous_const).add continuous_const).subtype_mk _
  have hzero : f 0 = q := by apply Subtype.ext; simp [f]
  have hpre : f ⁻¹' ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ∈ 𝓝 (0 : ℝ) :=
    hf.continuousAt.preimage_mem_nhds (hzero ▸ mem_interior_iff_mem_nhds.mp hq)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r / 2, half_pos hr, hb ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    using half_lt_self hr
theorem acXz {C S : Set E} {p : E}
    (hp : p ∈ intrinsicInterior ℝ C) (ab8 : ∀ q ∈ C, StarConvex ℝ q S)
    {x y : E} (hx : x ∈ S + ((affineSpan ℝ C).direction : Set E))
    (hy : y ∈ S + ((affineSpan ℝ C).direction : Set E)) :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y) := by
  obtain ⟨x, hx, l, hl, rfl⟩ := hx
  obtain ⟨y, hy, m, hm, rfl⟩ := hy
  obtain ⟨t, ht, htc⟩ := f6M hp
    ((affineSpan ℝ C).direction.sub_mem hl hm)
  have hden : 0 < 1 + t := by linarith
  let a : ℝ := 1 / (1 + t)
  let r : ℝ := t / (1 + t)
  have ha : 0 < a := div_pos one_pos hden
  have hr : 0 < r := div_pos ht hden
  have hsum : a + r = 1 := by
    dsimp only [a, r]
    rw [← add_div, div_self hden.ne']
  have har : a * t = r := by dsimp only [a, r]; ring
  refine ⟨r, hr, a • (t • (l - m) + p) + r • x,
    ab8 _ htc hx ha.le hr.le hsum, a • p + r • y,
    ab8 _ (intrinsicInterior_subset hp) hy ha.le hr.le hsum, ?_⟩
  rw [smul_add, smul_smul, har]
  simp only [smul_add, smul_sub]
  abel
end Set
namespace Submodule
end Submodule
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem acW7
    {E X : Type*} [Qe E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X]
    (hdim : 2 < Module.finrank ℝ E) (Q : Qd E X)
    (h0 : (0 : E) ∈ Q.source) {W : Set X} (hW : IsOpen W) (hW0 : Q 0 ∈ W) :
    ∃ V : Set X, IsOpen V ∧ Q 0 ∈ V ∧ closure V ⊆ W ∧
      Qi (closure V) ∧ Jd (V \ {Q 0}) := by
  have hD : IsOpen (Q.source ∩ Q ⁻¹' W) :=
    Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source hW
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.mp hD 0 ⟨h0, hW0⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hclosed : closedBall (0 : E) r ⊆ Q.source ∩ Q ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεD
  have hball : ball (0 : E) r ⊆ Q.source :=
    ball_subset_closedBall.trans (hclosed.trans inter_subset_left)
  let V := Q '' ball (0 : E) r
  let C := Q '' closedBall (0 : E) r
  have hC : Qi C := (isCompact_closedBall (0 : E) r).image_of_continuousOn
    (Q.continuousOn_toFun.mono (hclosed.trans inter_subset_left))
  have hVC : closure V ⊆ C :=
    closure_minimal (image_mono ball_subset_closedBall) hC.isClosed
  refine ⟨V, Q.isOpen_image_of_subset_source isOpen_ball hball,
    ⟨0, mem_ball_self hr, rfl⟩, ?_, hC.of_isClosed_subset isClosed_closure hVC, ?_⟩
  · rintro x hx
    obtain ⟨z, hz, rfl⟩ := hVC hx
    exact (hclosed hz).2
  · change Jd ((Q '' ball (0 : E) r) \ {Q 0})
    rw [← Q.rLH hball h0]
    exact Q.nlN (sdiff_subset.trans hball)
      (rLI hdim 0 hr)
theorem abNp
    {E X : Type*} [Qe E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [T2Space X] [CompactSpace X]
    (hdim : 2 < Module.finrank ℝ E) (Q : Qd E X)
    (h0 : (0 : E) ∈ Q.source) {A : Set X} (hA : Qi A) (hqA : Q 0 ∉ A) :
    ∃ K : Set X, Qi K ∧ A ⊆ interior K ∧ Q 0 ∉ K ∧
      Jd (Kᶜ \ {Q 0}) := by
  obtain ⟨V, hV, hqV, hVA, _, hsc⟩ :=
    Q.acW7 hdim h0 hA.isClosed.isOpen_compl hqA
  refine ⟨Vᶜ, hV.isClosed_compl.isCompact, ?_, ?_, ?_⟩
  · rw [interior_compl]
    intro x hx hxV
    exact hVA hxV hx
  · exact fun hq => hq hqV
  · simpa only [compl_compl] using hsc
end OpenPartialHomeomorph
end
section
open Set
namespace PoincareMT.aY
theorem qL3
    {A X : Type*} [Qb A] [T2Space A]
    [Qb X] [T2Space X]
    {N : Set A} (hN : Qi N) (c : A × ℝ → X)
    (hc : Qr c (N ×ˢ Icc (-1 : ℝ) 1))
    (hi : InjOn c (N ×ˢ Icc (-1 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε ≤ 1) {S : Set X}
    (hS : S = c '' (N ×ˢ ({0} : Set ℝ))) :
    let O := c '' (N ×ˢ Ioo (-ε) ε)
    ∃ W : (N × unitInterval) ≃ₜ closure O,
      (∀ z, (W z : X) = c (z.1,(2 * (z.2 : ℝ) - 1) * ε)) ∧
      (∀ z, (W z : X) ∈ O ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) ∧
      (∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1 / 2) ∧ S ⊆ closure O := by
  let O := c '' (N ×ˢ Ioo (-ε) ε)
  have hclosure : closure O = c '' (N ×ˢ Icc (-ε) ε) :=
    hc.eBr hN hε au7
  obtain ⟨W₀,hW₀⟩ := qL4 hN c hc hi hε au7
  let W := W₀.trans (Homeomorph.setCongr hclosure.symm)
  have hval (z : N × unitInterval) :
      (W z : X) = c (z.1,(2 * (z.2 : ℝ) - 1) * ε) := hW₀ z
  have kL (z : N × unitInterval) :
      ((z.1 : A),(2 * (z.2 : ℝ) - 1) * ε) ∈ N ×ˢ Icc (-1 : ℝ) 1 := by
    refine ⟨z.1.property,?_,?_⟩ <;> nlinarith [z.2.property.1,z.2.property.2]
  refine ⟨W,hval,?_,?_,?_⟩
  · intro z
    rw [hval]
    constructor
    · rintro ⟨w,hw,heq⟩
      have bYA : w ∈ N ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hw.1,by linarith [hw.2.1],by linarith [hw.2.2]⟩
      have ht := congrArg Prod.snd (hi bYA (kL z) heq)
      dsimp at ht
      constructor <;> nlinarith [hw.2.1,hw.2.2]
    · intro hz
      exact ⟨((z.1 : A),(2 * (z.2 : ℝ) - 1) * ε),
        ⟨z.1.property,by nlinarith [hz.1],by nlinarith [hz.2]⟩,rfl⟩
  · intro z
    rw [hval,hS]
    constructor
    · rintro ⟨w,hw,heq⟩
      have hw0 : w.2 = 0 := hw.2
      have bYA : w ∈ N ×ˢ Icc (-1 : ℝ) 1 := ⟨hw.1,by rw [hw0]; norm_num⟩
      have ht := congrArg Prod.snd (hi bYA (kL z) heq)
      dsimp at ht
      nlinarith
    · intro hz
      refine ⟨((z.1 : A),0),⟨z.1.property,rfl⟩,?_⟩
      simp only [hz]
      congr 1
      ext
      · rfl
      · ring
  · rw [hS,hclosure]
    exact image_mono (prod_mono subset_rfl (by
      intro t ht
      have ht0 : t = 0 := ht
      rw [ht0]
      exact ⟨by linarith,hε.le⟩))
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "I" => Icc (-1 : ℝ) 1
theorem aaod
    {E X : Type*} [Qb E] [Qb X]
    {A : Set E} (hA : IsConnected A) (R : Set X) (c : E × ℝ → X)
    (hc : Qr c (A ×ˢ I)) (hi : InjOn c (A ×ˢ I))
    {ε : ℝ} (hε : 0 < ε) (au7 : ε ≤ 1)
    (hR : MapsTo c (A ×ˢ Icc (-ε) ε) R) (positive : Bool) :
    let Q := R \ c '' (A ×ˢ Ioo (-ε) ε)
    let Qh := R \ c '' (A ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε))
    let D := c '' (A ×ˢ (if positive then Icc 0 ε else Icc (-ε) 0))
    Qh = Q ∪ D ∧ IsConnected D ∧
      Q ∩ D = c '' (A ×ˢ {if positive then ε else -ε}) ∧ (Q ∩ D).Nonempty := by
  let Q := R \ c '' (A ×ˢ Ioo (-ε) ε)
  let Qh := R \ c '' (A ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε))
  let D := c '' (A ×ˢ (if positive then Icc 0 ε else Icc (-ε) 0))
  have hsub : A ×ˢ Icc (-ε) ε ⊆ A ×ˢ I :=
    prod_mono subset_rfl (Icc_subset_Icc (neg_le_neg au7) au7)
  have aBz : A ×ˢ (if positive then Icc 0 ε else Icc (-ε) 0) ⊆ A ×ˢ Icc (-ε) ε := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
      exact prod_mono subset_rfl (Icc_subset_Icc (by linarith) (by linarith))
  have gzp : A ×ˢ (if positive then Ioo (-ε) 0 else Ioo 0 ε) ⊆ A ×ˢ Ioo (-ε) ε := by
    rintro z hz
    refine ⟨hz.1,?_⟩
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz <;>
      constructor <;> linarith [hz.2.1,hz.2.2]
  have hDi : IsConnected (if positive then Icc (0 : ℝ) ε else Icc (-ε) 0) := by
    cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
      exact isConnected_Icc (by linarith)
  have hDc : IsConnected D := (hA.prod hDi).image c (hc.mono (aBz.trans hsub))
  have aaoe : Qh = Q ∪ D := by
    apply Subset.antisymm
    · rintro x ⟨hxR,hxnot⟩
      by_cases hx : x ∈ c '' (A ×ˢ Ioo (-ε) ε)
      · right
        obtain ⟨z,hz,rfl⟩ := hx
        refine ⟨z,⟨hz.1,?_⟩,rfl⟩
        have htime : ¬ z.2 ∈ if positive then Ioo (-ε) 0 else Ioo 0 ε :=
          fun ht => hxnot ⟨z,⟨hz.1,ht⟩,rfl⟩
        cases positive <;> simp only [Bool.false_eq_true,reduceIte,mem_Ioo] at htime ⊢
        · exact ⟨hz.2.1.le,by by_contra h; exact htime ⟨lt_of_not_ge h,hz.2.2⟩⟩
        · exact ⟨by by_contra h; exact htime ⟨hz.2.1,lt_of_not_ge h⟩,hz.2.2.le⟩
      · exact Or.inl ⟨hxR,hx⟩
    · rintro x (hx | ⟨z,hz,rfl⟩)
      · exact ⟨hx.1,fun h => hx.2 (image_mono gzp h)⟩
      · refine ⟨hR (aBz hz),?_⟩
        rintro ⟨w,hw,heq⟩
        have bYA := gzp hw
        have hzw := hi (hsub ⟨bYA.1,bYA.2.1.le,bYA.2.2.le⟩)
          (hsub (aBz hz)) heq
        have ht := congrArg Prod.snd hzw
        cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz hw <;>
          linarith [hz.2.1,hz.2.2,hw.2.1,hw.2.2]
  have kS : Q ∩ D = c '' (A ×ˢ {if positive then ε else -ε}) := by
    apply Subset.antisymm
    · rintro x ⟨hx,⟨z,hz,rfl⟩⟩
      refine ⟨z,⟨hz.1,?_⟩,rfl⟩
      have hnot : ¬ (-ε < z.2 ∧ z.2 < ε) := fun ht => hx.2 ⟨z,⟨hz.1,ht⟩,rfl⟩
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at hz ⊢
      · change z.2 = -ε
        by_contra ht
        exact hnot ⟨lt_of_le_of_ne hz.2.1 (Ne.symm ht),by linarith [hz.2.2]⟩
      · change z.2 = ε
        by_contra ht
        exact hnot ⟨by linarith [hz.2.1],lt_of_le_of_ne hz.2.2 ht⟩
    · rintro _ ⟨z,hz,rfl⟩
      have htd : z.2 ∈ if positive then Icc 0 ε else Icc (-ε) 0 := by
        have ht : z.2 = if positive then ε else -ε := hz.2
        rw [ht]
        cases positive <;> simp only [Bool.false_eq_true,reduceIte] <;>
          exact ⟨by linarith,by linarith⟩
      refine ⟨⟨hR (aBz ⟨hz.1,htd⟩),?_⟩,⟨z,⟨hz.1,htd⟩,rfl⟩⟩
      rintro ⟨w,hw,heq⟩
      have hzw := hi (hsub ⟨hw.1,hw.2.1.le,hw.2.2.le⟩) (hsub (aBz ⟨hz.1,htd⟩)) heq
      have ht := congrArg Prod.snd hzw
      have cuF : z.2 = if positive then ε else -ε := hz.2
      cases positive <;> simp only [Bool.false_eq_true,reduceIte] at cuF <;>
        linarith [hw.2.1,hw.2.2]
  refine ⟨aaoe,hDc,kS,?_⟩
  obtain ⟨x,hx⟩ := hA.nonempty
  rw [kS]
  exact ⟨c (x,if positive then ε else -ε),⟨(x,if positive then ε else -ε),⟨hx,rfl⟩,rfl⟩⟩
end PoincareMT.aY
end
section
open Set
namespace AffineMap
variable {E : Type*} [Qe E] [Qj ℝ E]
private theorem qPO
    (P : AffineSubspace ℝ E) {u w x : E} (hu : u ∈ P) (hw : w ∉ P)
    (hx : x ∈ openSegment ℝ u w) : x ∉ P := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  intro hxP
  have h := P.smul_vsub_vadd_mem t⁻¹ hxP hu hu
  apply hw
  simpa only [lineMap_apply_module', vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
    smul_smul, inv_mul_cancel₀ ht.1.ne', one_smul, sub_add_cancel] using h
theorem qPP (A : E →ᵃ[ℝ] ℝ) {u v w : E}
    (hu : A u < 0) (hv : 0 < A v) (hw : w ∉ affineSpan ℝ ({u, v} : Set E)) :
    ∃ z : E, z ≠ A.aHA u v ∧
      convexHull ℝ (insert w ({u, v} : Set E)) ∩ {x | A x = 0} =
        segment ℝ (A.aHA u v) z := by
  have hy : A.aHA u v ∈ affineSpan ℝ ({u, v} : Set E) :=
    lineMap_mem_affineSpan_pair _ _ _
  rcases lt_trichotomy (A w) 0 with hwn | hwz | hwp
  · let z := A.aHA w v
    have hz : z ∉ affineSpan ℝ ({u, v} : Set E) := by
      apply qPO _ (right_mem_affineSpan_pair ℝ u v) hw
      rw [openSegment_symm]
      exact A.fs7 hwn hv
    refine ⟨z, (fun h => hz (h.symm ▸ hy)), ?_⟩
    have hset : insert w ({u, v} : Set E) = insert v {u, w} := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    rw [hset]
    exact A.kds hu hwn hv
  · refine ⟨w, (fun h => hw (h.symm ▸ hy)), ?_⟩
    rw [A.f6A hwz hu hv, segment_symm]
  · let z := (-A).aHA w u
    have hz : z ∉ affineSpan ℝ ({u, v} : Set E) := by
      apply qPO _ (left_mem_affineSpan_pair ℝ u v) hw
      rw [openSegment_symm]
      exact (-A).fs7 (neg_neg_of_pos hwp) (neg_pos.mpr hu)
    have hy' : (-A).aHA v u = A.aHA u v := by
      apply A.eBm (hu.trans hv).ne
      · rw [pair_comm]
        exact lineMap_mem_affineSpan_pair _ _ _
      · have hzero := (-A).e0W
          (ne_of_lt ((neg_neg_of_pos hv).trans (neg_pos.mpr hu)))
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hzero
    refine ⟨z, (fun h => hz (h.symm ▸ hy)), ?_⟩
    have hset : insert w ({u, v} : Set E) = insert u {v, w} := by
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    have sO := (-A).kds
      (neg_neg_of_pos hv) (neg_neg_of_pos hwp) (neg_pos.mpr hu)
    rw [hy'] at sO
    simpa only [hset, AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using sO
theorem qLb (A : E →ᵃ[ℝ] ℝ) {u v w : E}
    (hu : A u < 0) (hv : 0 < A v) (hw : w ∉ affineSpan ℝ ({u, v} : Set E))
    {U : Set E} (hU : IsOpen U) (hyU : A.aHA u v ∈ U) :
    let y := A.aHA u v
    ∃ (z : E) (r : ℝ), z ≠ y ∧ 0 < r ∧ r < dist y z ∧ Metric.ball y r ⊆ U ∧
      (convexHull ℝ (insert w ({u, v} : Set E)) ∩ {x | A x = 0}) ∩ Metric.ball y r =
        lineMap y z '' Ico (0 : ℝ) (r / dist y z) ∧
      Topology.IsEmbedding (lineMap y z : ℝ → E) ∧
      ∀ t ∈ Ico (0 : ℝ) (r / dist y z),
        lineMap y z t ∈ segment ℝ u v ↔ t = 0 := by
  obtain ⟨z, hzy, sO⟩ := A.qPP hu hv hw
  let y := A.aHA u v
  have hdist : 0 < dist y z := dist_pos.mpr hzy.symm
  obtain ⟨delta, hdelta, fNJ⟩ := Metric.isOpen_iff.mp hU y hyU
  let r := min delta (dist y z / 2)
  have hr : 0 < r := lt_min hdelta (half_pos hdist)
  have hrlt : r < dist y z := (min_le_right _ _).trans_lt (half_lt_self hdist)
  have hfrac : r / dist y z < 1 := (div_lt_one hdist).mpr hrlt
  have hlocal : segment ℝ y z ∩ Metric.ball y r =
      lineMap y z '' Ico (0 : ℝ) (r / dist y z) := by
    ext x
    constructor
    · rintro ⟨hx, apn⟩
      rw [segment_eq_image_lineMap] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      refine ⟨t, ⟨ht.1, ?_⟩, rfl⟩
      apply (lt_div_iff₀ hdist).mpr
      simpa only [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs,
        abs_of_nonneg ht.1] using apn
    · rintro ⟨t, ht, rfl⟩
      refine ⟨lineMap_mem_segment ℝ y z ⟨ht.1, (ht.2.trans hfrac).le⟩, ?_⟩
      rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (lt_div_iff₀ hdist).mp ht.2
  refine ⟨z, r, hzy, hr, hrlt, (Metric.ball_subset_ball (min_le_left _ _)).trans fNJ,
    sO ▸ hlocal, (antilipschitzWith_lineMap hzy.symm).isEmbedding
      (lipschitzWith_lineMap y z).continuous, ?_⟩
  intro t ht
  have aaxc : lineMap y z t ∈
      convexHull ℝ (insert w ({u, v} : Set E)) ∩ {x | A x = 0} := by
    rw [sO]
    exact lineMap_mem_segment ℝ y z ⟨ht.1, (ht.2.trans hfrac).le⟩
  constructor
  · intro hxe
    have hxy : lineMap y z t = y := by
      have hmem : lineMap y z t ∈ convexHull ℝ ({u, v} : Set E) ∩ {x | A x = 0} :=
        ⟨by simpa only [convexHull_pair] using hxe, aaxc.2⟩
      simpa only [A.kdt hu hv, mem_singleton_iff] using hmem
    exact lineMap_injective ℝ hzy.symm (hxy.trans (lineMap_apply_zero y z).symm)
  · rintro rfl
    rw [lineMap_apply_zero]
    exact openSegment_subset_segment ℝ u v (A.fs7 hu hv)
end AffineMap
end
section
open Set Metric Bornology
namespace PoincareMT.aY
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D" => closedBall (0 : Plane) 1
local notation "Q" => sphere (0 : Plane) 1
theorem aaPJ
    {f : Plane → Plane} (hf : Ql f) {K : Set Plane}
    (hK : Qi K) (hfix : EqOn f id Kᶜ) : Function.Surjective f := by
  intro a
  let g : Plane → Plane := fun x => x - f x + a
  have hg : Ql g := (continuous_id.sub hf).add continuous_const
  have hC : Qi (g '' K ∪ {a}) := (hK.image hg).union (isCompact_singleton)
  obtain ⟨r, hr⟩ := hC.isBounded.subset_closedBall (0 : Plane)
  have hgr : ∀ x, g x ∈ closedBall (0 : Plane) (max r 0 + 1) := by
    intro x
    apply closedBall_subset_closedBall (by linarith [le_max_left r 0]) (hr ?_)
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    · right
      simpa [g, hfix hx]
  let F : C(closedBall (0 : Plane) (max r 0 + 1), closedBall (0 : Plane) (max r 0 + 1)) :=
    ⟨fun x => ⟨g x, hgr x⟩, (hg.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨x, hx⟩ := Poincare.Topology.Plane.Jordan.Brouwer.gOh
    (closedBall (0 : Plane) (max r 0 + 1)) (convex_closedBall _ _)
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self (by positivity)⟩ F
  refine ⟨x, ?_⟩
  have hh : (x : Plane) - f x + a = x := congrArg Subtype.val hx
  exact (sub_eq_zero.mp (by
    calc f x - a = (x : Plane) - ((x : Plane) - f x + a) := by abel
         _ = 0 := by rw [hh]; abel))
theorem aaGu
    {Z : Type} [Qb Z] [TietzeExtension.{0, 0} Z]
    (g : C(Z, Plane))
    (r : C(Q, Plane)) (hr : Function.Injective r)
    (inc : C(Q, Z)) (fq : ∀ z, g (inc z) = r z)
    {U : Set Plane} (hUb : IsBounded U)
    (cW : frontier U = range r) : U ⊆ range g := by
  classical
  let H : Q ≃ₜ range r := (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective r hr) (r.continuous.subtype_mk _))
  let b : C(range r, Z) := inc.comp ⟨H.symm, H.symm.continuous⟩
  obtain ⟨e, he⟩ := ContinuousMap.exists_restrict_eq
    (isCompact_range r.continuous).isClosed b
  let rho : Plane → Plane := fun x => g (e x)
  have jD : Ql rho := g.continuous.comp e.continuous
  have aaPK : EqOn rho id (frontier U) := by
    intro x hx
    have hxR : x ∈ range r := cW ▸ hx
    have heq : e x = b ⟨x, hxR⟩ := DFunLike.congr_fun he ⟨x, hxR⟩
    change g (e x) = x
    rw [heq]
    change g (inc (H.symm ⟨x, hxR⟩)) = x
    exact (fq (H.symm ⟨x, hxR⟩)).trans
      (congrArg Subtype.val (H.apply_symm_apply ⟨x, hxR⟩))
  let f : Plane → Plane := U.piecewise rho id
  have hf : Ql f := Continuous.piecewise aaPK jD continuous_id
  have hfix : EqOn f id (closure U)ᶜ := by
    intro x hx
    exact piecewise_eq_of_notMem _ _ _ (fun h => hx (subset_closure h))
  have hsurj := aaPJ hf hUb.isCompact_closure hfix
  intro x hx
  obtain ⟨y, hy⟩ := hsurj x
  by_cases hyU : y ∈ U
  · exact ⟨e y, (piecewise_eq_of_mem U rho id hyU).symm.trans hy⟩
  · have hyx : y = x := (piecewise_eq_of_notMem U rho id hyU).symm.trans hy
    exact False.elim (hyU (hyx ▸ hx))
end PoincareMT.aY
end
section
namespace PoincareMT.aY
open buA
theorem acGW {S : Type*} [Qb S]
    (p : ℝ) (hp : 0 < p) (h : (Qx p × Qx p) ≃ₜ S)
    (f : C(S, Qx p × Qx p))
    (hf : Function.Injective (FundamentalGroup.map f (h 0))) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℤ) (g : C(S, Qx p × Qx p)),
      A.det ≠ 0 ∧ IsCoveringMap g ∧
      (∀ x, g x = cFm p A (f (h 0)) (h.symm x)) ∧
      Nonempty (f.HomotopyRel g {h 0}) := by
  let f' : C(Qx p × Qx p, Qx p × Qx p) :=
    f.comp ⟨h, h.continuous⟩
  have hf' : Function.Injective (FundamentalGroup.map f' 0) := by
    rw [show f' = f.comp ⟨h, h.continuous⟩ from rfl, FundamentalGroup.map_comp]
    exact hf.comp (h.bjn 0).injective
  obtain ⟨A, hA, hcover, ⟨H⟩⟩ := acGX p hp f' hf'
  let g : C(S, Qx p × Qx p) :=
    (cFm p A (f (h 0))).comp ⟨h.symm, h.symm.continuous⟩
  refine ⟨A, g, hA, hcover.comp_homeomorph h.symm, fun _ => rfl, ?_⟩
  refine ⟨{
    toFun := fun z => H (z.1, h.symm z.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk
      (h.symm.continuous.comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro x
    rw [H.apply_zero]
    change f (h (h.symm x)) = f x
    rw [h.apply_symm_apply]
  · intro x
    exact H.apply_one (h.symm x)
  · intro t x hx
    obtain rfl : x = h 0 := Set.mem_singleton_iff.mp hx
    change H (t, h.symm (h 0)) = f (h 0)
    rw [h.symm_apply_apply]
    exact H.prop t 0 (Set.mem_singleton 0)
end PoincareMT.aY
end
section
open Set
namespace Poincare.Topology
theorem ab76
    {E X Y : Type*} [Qb E] [Qb X] [T2Space X]
    [Qb Y]
    {K : Set E} (hK : Qi K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X)
    (hc : Qr c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    {R : Set X} (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (q q' : C(X, Y))
    (zW : ∀ z ∈ K ×ˢ Icc (-r) r, q (c z) = q (c (z.1, 0)))
    {A : Set X} (hA : Qi A) (hAR : A ⊆ interior R)
    (nT : ∀ x ∉ A, q' x = q x) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ r / 2 ∧
      ContinuousOn c (K ×ˢ Icc (-delta) delta) ∧
      Topology.IsEmbedding
        (fun z : (K ×ˢ Icc (-delta) delta : Set (E × ℝ)) => c z) ∧
      IsOpen (c '' (K ×ˢ Ioo (-delta) delta)) ∧
      (∀ z ∈ K ×ˢ Icc (-delta) delta, c z ∈ R ↔ 0 ≤ z.2) ∧
      (∀ z ∈ K ×ˢ Icc (-delta) delta, q' (c z) = q' (c (z.1, 0))) := by
  have gQP (x : E) (hx : x ∈ K) : c (x, 0) ∈ Aᶜ := by
    intro h
    have hz : c (x, 0) ∈ frontier R := hzero ▸ mem_image_of_mem c ⟨hx, rfl⟩
    exact disjoint_left.mp disjoint_interior_frontier (hAR h) hz
  obtain ⟨delta, hd, hdr, kO, hopen⟩ :=
    ab77 hK c hr hc hi ho hA.isClosed.isOpen_compl gQP
  have bOo : delta ≤ r := by linarith
  have hsub : K ×ˢ Icc (-delta) delta ⊆ K ×ˢ Icc (-r) r := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], le_trans hz.2.2 bOo⟩
  refine ⟨delta, hd, hdr, hc.mono hsub,
    hi.comp (Topology.IsEmbedding.inclusion hsub), hopen delta hd le_rfl,
    fun z hz => kH z (hsub hz), ?_⟩
  intro z hz
  rw [nT (c z) (kO hz), nT (c (z.1, 0)) (gQP z.1 hz.1)]
  exact zW z (hsub hz)
end Poincare.Topology
end
section
open Set CategoryTheory
namespace PoincareMT.aY.acr
private theorem abVz
    {X Y : Type*} [Qb X] [Qb Y]
    {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (hf : Function.Injective (FundamentalGroup.map f x)) :
    Function.Injective (FundamentalGroup.map g x) := by
  let N := FundamentalGroupoidFunctor.homotopicMapsNatIso H
  intro u v huv
  apply hf
  apply (cancel_mono (N.app ⟨x⟩)).mp
  exact (N.naturality u).trans ((congrArg (fun q => N.app ⟨x⟩ ≫ q) huv).trans
    (N.naturality v).symm)
theorem abVu
    {X Y Z : Type*} [Qb X] [Qb Y] [Qb Z]
    (f : C(X, Y)) (g : C(X, Z)) {A : Set X}
    (D : C(unitInterval × X, X)) (hzero : ∀ x, D (0, x) = x)
    (hA : ∀ t, MapsTo (fun x => D (t, x)) A A)
    (j6 : ∀ x, D (1, x) ∈ A)
    (hg : ∀ x, Function.Injective (FundamentalGroup.map g x))
    (hker : ∀ x : A, ∀ c : Jg A x,
      FundamentalGroup.map (f.comp ⟨Subtype.val, continuous_subtype_val⟩) x c = 1 →
        FundamentalGroup.map (g.comp ⟨Subtype.val, continuous_subtype_val⟩) x c = 1)
    (x : X) : Function.Injective (FundamentalGroup.map f x) := by
  let i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(X, A) := ⟨fun y => ⟨D (1, y), j6 y⟩,
    (D.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let HX : (ContinuousMap.id X).HomotopyRel (i.comp r) ∅ := {
    toFun := D
    continuous_toFun := D.continuous
    map_zero_left := hzero
    map_one_left := fun _ => rfl
    prop' := by simp }
  let HA : (ContinuousMap.id A).HomotopyRel (r.comp i) ∅ := {
    toFun := fun z => ⟨D (z.1, z.2), hA z.1 z.2.property⟩
    continuous_toFun := (D.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
    map_zero_left := fun y => Subtype.ext (hzero y)
    map_one_left := fun _ => rfl
    prop' := by simp }
  have hi (a : A) : Function.Injective (FundamentalGroup.map i a) := by
    intro u v huv
    apply (HA.eji a).1
    simpa only [FundamentalGroup.map_comp_apply] using
      congrArg (FundamentalGroup.map r (i a)) huv
  have hr : Function.Injective (FundamentalGroup.map r x) := by
    intro u v huv
    apply (HX.eji x).1
    simpa only [FundamentalGroup.map_comp_apply] using
      congrArg (FundamentalGroup.map i (r x)) huv
  have hfi (a : A) : Function.Injective (FundamentalGroup.map (f.comp i) a) := by
    apply (injective_iff_map_eq_one _).mpr
    intro c hc
    apply hi a
    apply hg (i a)
    simpa only [FundamentalGroup.map_comp_apply, map_one] using hker a c hc
  have hfr : Function.Injective (FundamentalGroup.map ((f.comp i).comp r) x) := by
    intro u v huv
    apply hr
    apply hfi (r x)
    simpa only [FundamentalGroup.map_comp_apply] using huv
  have Hf : f.Homotopy ((f.comp i).comp r) :=
    (ContinuousMap.Homotopy.refl f).comp HX.toHomotopy
  exact abVz Hf.symm x hfr
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY.eEP
local notation "P2" => (ℝ × ℝ)
theorem acug
    {u v : P2} (h : Qv ℝ ![u, v]) (p : P2) :
    ∃ F : P2 ≃ᴬ[ℝ] P2, F 0 = p ∧ ∀ z, F z = z.1 • u + z.2 • v + p := by
  let L : P2 →ₗ[ℝ] P2 :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL (z : P2) : L z = z.1 • u + z.2 • v := rfl
  have hi : Function.Injective L := by
    intro x y hxy
    have hh : (x.1 - y.1) • u + (x.2 - y.2) • v = 0 := by
      calc
        _ = L x - L y := by rw [hL, hL]; module
        _ = 0 := sub_eq_zero.mpr hxy
    have hz := LinearIndependent.pair_iff.mp h _ _ hh
    exact Prod.ext (sub_eq_zero.mp hz.1) (sub_eq_zero.mp hz.2)
  let B := (LinearEquiv.ofBijective L ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  let F := B.toLinearEquiv.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ P2 p)
  have hF (z : P2) : F z = z.1 • u + z.2 • v + p := add_comm _ _
  exact ⟨F, by rw [hF]; simp, hF⟩
theorem acuf
    {a b c d p : P2} (h : Qv ℝ ![b - a, d - c])
    (hp : p ∈ openSegment ℝ a b ∩ openSegment ℝ c d)
    {O : Set P2} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (F : P2 ≃ᴬ[ℝ] P2) (U : Set P2),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ F 0 = p ∧
      (∀ z, F z ∈ U → (F z ∈ segment ℝ a b ↔ z.2 = 0)) ∧
      ∀ z, F z ∈ U → (F z ∈ segment ℝ c d ↔ z.1 = 0) := by
  obtain ⟨t, ht, htp⟩ := (openSegment_eq_image_lineMap ℝ a b).subset hp.1
  obtain ⟨s, hs, hsp⟩ := (openSegment_eq_image_lineMap ℝ c d).subset hp.2
  obtain ⟨F, avB, hF⟩ := acug h p
  have fO (r : ℝ) : F (r - t, 0) = AffineMap.lineMap a b r := by
    rw [hF, ← htp, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have kJ (r : ℝ) : F (0, r - s) = AffineMap.lineMap c d r := by
    rw [hF, ← hsp, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  let U := O ∩ F.symm ⁻¹' (Ioo (-t) (1 - t) ×ˢ Ioo (-s) (1 - s))
  have hU : IsOpen U := hO.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage F.symm.continuous)
  have hpU : p ∈ U := by
    refine ⟨hpO, ?_⟩
    have mr4 : F.symm p = 0 := by rw [← avB, F.symm_apply_apply]
    change F.symm p ∈ Ioo (-t) (1 - t) ×ˢ Ioo (-s) (1 - s)
    rw [mr4]
    change (-t < 0 ∧ 0 < 1 - t) ∧ (-s < 0 ∧ 0 < 1 - s)
    exact ⟨⟨by simpa using ht.1, by linarith [ht.2]⟩,
      ⟨by simpa using hs.1, by linarith [hs.2]⟩⟩
  refine ⟨F, U, hU, hpU, inter_subset_left, avB, ?_, ?_⟩
  · intro z hz
    constructor
    · intro acW
      obtain ⟨r, _, hr⟩ := (segment_eq_image_lineMap ℝ a b).subset acW
      exact congrArg Prod.snd (F.injective ((fO r).trans hr)).symm
    · intro hz0
      have gem : z ∈ Ioo (-t) (1 - t) ×ˢ Ioo (-s) (1 - s) := by
        simpa only [Set.mem_preimage, F.symm_apply_apply] using hz.2
      have hr : z.1 + t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [gem.1.1], by linarith [gem.1.2]⟩
      have heq : F z = AffineMap.lineMap a b (z.1 + t) := by
        exact (congrArg F (Prod.ext (by simp : z.1 = z.1 + t - t) hz0)).trans
          (fO (z.1 + t))
      rw [heq]
      exact lineMap_mem_segment ℝ a b hr
  · intro z hz
    constructor
    · intro acW
      obtain ⟨r, _, hr⟩ := (segment_eq_image_lineMap ℝ c d).subset acW
      exact congrArg Prod.fst (F.injective ((kJ r).trans hr)).symm
    · intro hz0
      have gem : z ∈ Ioo (-t) (1 - t) ×ˢ Ioo (-s) (1 - s) := by
        simpa only [Set.mem_preimage, F.symm_apply_apply] using hz.2
      have hr : z.2 + s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [gem.2.1], by linarith [gem.2.2]⟩
      have heq : F z = AffineMap.lineMap c d (z.2 + s) := by
        exact (congrArg F (Prod.ext hz0 (by simp : z.2 = z.2 + s - s))).trans
          (kJ (z.2 + s))
      rw [heq]
      exact lineMap_mem_segment ℝ c d hr
end PoincareMT.aY.eEP
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY.dh7
open Path.Homotopic.Quotient
variable {X Y : Type*} [Qb X] [Qb Y]
noncomputable def nca (f : C(X, Y)) (a : X) {b : Y}
    (t : Path.Homotopic.Quotient b (f a)) :
    (Jg X a)ᵐᵒᵖ →* (Jg Y b)ᵐᵒᵖ :=
  (nb4 t).toMonoidHom.comp (MonoidHom.op (FundamentalGroup.map f a))
theorem accv (f : C(X, Y)) (a : X) {b : Y}
    (t : Path.Homotopic.Quotient b (f a))
    (hf : Function.Injective (FundamentalGroup.map f a)) :
    Function.Injective (nca f a t) := by
  apply (nb4 t).injective.comp
  intro p q hpq
  apply MulOpposite.unop_injective
  exact hf (congrArg MulOpposite.unop hpq)
noncomputable def ncb (f : C(X, Y)) {a x : X} {b : Y}
    (t : Path.Homotopic.Quotient b (f a))
    (s : Path.Homotopic.Quotient a x) (r : Path.Homotopic.Quotient b (f x)) :
    (Jg Y b)ᵐᵒᵖ :=
  MulOpposite.op (r.trans ((s.map f).symm.trans t.symm))
theorem accx (f : C(X, Y)) {a x y : X} {b : Y}
    (t : Path.Homotopic.Quotient b (f a))
    (s₀ : Path.Homotopic.Quotient a x) (s₁ : Path.Homotopic.Quotient a y)
    (r₀ : Path.Homotopic.Quotient b (f x)) (r₁ : Path.Homotopic.Quotient b (f y))
    (p : Path.Homotopic.Quotient x y) :
    (MulOpposite.op (r₀.trans ((p.map f).trans r₁.symm)) :
        (Jg Y b)ᵐᵒᵖ) *
        ncb f t s₁ r₁ =
      ncb f t s₀ r₀ *
        nca f a t (MulOpposite.op (s₀.trans (p.trans s₁.symm))) := by
  apply MulOpposite.unop_injective
  change (r₀.trans ((p.map f).trans r₁.symm)).trans
      (r₁.trans ((s₁.map f).symm.trans t.symm)) =
    (r₀.trans ((s₀.map f).symm.trans t.symm)).trans
      (t.trans (((s₀.trans (p.trans s₁.symm)).map f).trans t.symm))
  simp only [map_trans, map_symm, trans_assoc, nb5]
variable {A : Type*} [Group A]
noncomputable def accz
    (L : buB (fun _ : Unit => (univ : Set X)) A)
    (frame : X → A) : buB (fun _ : Unit => (univ : Set X)) A where
  value p := frame (p 0) * L.value p * (frame (p 1))⁻¹
  map_const x := by simp [L.map_const]
  square S _ _ := by
    have hS := L.square S () (fun _ => mem_univ _)
    dsimp
    simp only [mul_assoc, inv_mul_cancel_left]
    simpa only [mul_assoc] using
      congrArg (fun a : A => frame (S (0, 0)) * a * (frame (S (1, 1)))⁻¹) hS
end PoincareMT.aY.dh7
end
section
open Set
namespace amA
variable {X : Type*} [Qb X] {S C : Set X}
def fwB (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (z : S × Ioo (0 : ℝ) 1) : X :=
  H (z.1, ⟨z.2.val, lt_trans (by norm_num) z.2.property.1, z.2.property.2⟩)
def eDR (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (z : S × Ioo (-1 : ℝ) 0) : X :=
  H (z.1, ⟨z.2.val, z.2.property.1, lt_trans z.2.property.2 (by norm_num)⟩)
theorem abrj (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) :
    Ql (fwB H) :=
  continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
theorem abrk (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) :
    Ql (eDR H) :=
  continuous_subtype_val.comp (H.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
theorem gWa (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (z : S × Ioo (-1 : ℝ) 1) (hz : 0 < (z.2 : ℝ)) :
    (H z : X) ∈ range (fwB H) := by
  exact ⟨(z.1, ⟨z.2.val, hz, z.2.property.2⟩), rfl⟩
theorem ga4 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (z : S × Ioo (-1 : ℝ) 1) (hz : (z.2 : ℝ) < 0) :
    (H z : X) ∈ range (eDR H) := by
  exact ⟨(z.1, ⟨z.2.val, z.2.property.1, hz⟩), rfl⟩
theorem rcS (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    range (fwB H) ⊆ Sᶜ := by
  rintro _ ⟨z, rfl⟩
  exact (e3J H hbase _ (ne_of_gt z.2.property.1)).1
theorem rcT (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    range (eDR H) ⊆ Sᶜ := by
  rintro _ ⟨z, rfl⟩
  exact (e3J H hbase _ (ne_of_lt z.2.property.2)).1
theorem rcR [Je S]
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) : IsConnected (range (fwB H)) := by
  let : Je (Ioo (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  exact isConnected_range (abrj H)
theorem mZ2 [Je S]
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) : IsConnected (range (eDR H)) := by
  let : Je (Ioo (-1 : ℝ) 0) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  exact isConnected_range (abrk H)
theorem abrg (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    S ⊆ closure (range (fwB H)) := by
  intro x hx
  let s : S := ⟨x, hx⟩
  let t0 : Ioo (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let T : Set (Ioo (-1 : ℝ) 1) := {t | 0 < (t : ℝ)}
  have himage : (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) '' T = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, u.property.2⟩
    · intro ht
      exact ⟨⟨t, lt_trans (by norm_num) ht.1, ht.2⟩, ht.1, rfl⟩
  have hzero : t0 ∈ closure T := by
    rw [closure_subtype, himage, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, by norm_num⟩
  have hv : Ql (fun t : Ioo (-1 : ℝ) 1 => (H (s, t) : X)) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hmem := hv.continuousAt.continuousWithinAt.mem_closure hzero
    (fun t ht => gWa H (s, t) ht)
  change (H (aT1 s) : X) ∈ closure (range (fwB H)) at hmem
  simpa only [hbase] using hmem
theorem mZ3 (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    S ⊆ closure (range (eDR H)) := by
  intro x hx
  let s : S := ⟨x, hx⟩
  let t0 : Ioo (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
  let T : Set (Ioo (-1 : ℝ) 1) := {t | (t : ℝ) < 0}
  have himage : (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) '' T = Ioo (-1) 0 := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro ht
      exact ⟨⟨t, ht.1, lt_trans ht.2 (by norm_num)⟩, ht.2, rfl⟩
  have hzero : t0 ∈ closure T := by
    rw [closure_subtype, himage, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    exact ⟨by norm_num, le_rfl⟩
  have hv : Ql (fun t : Ioo (-1 : ℝ) 1 => (H (s, t) : X)) :=
    continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))
  have hmem := hv.continuousAt.continuousWithinAt.mem_closure hzero
    (fun t ht => ga4 H (s, t) ht)
  change (H (aT1 s) : X) ∈ closure (range (eDR H)) at hmem
  simpa only [hbase] using hmem
end amA
end
section
open Set Bundle
namespace amA.bBp
variable {X P ι : Type*} [Qb X] [Qe P]
  [Qj ℝ P] {S : Set X} (A : bBp P S ι)
  [SimplyConnectedSpace S] [Qt S] [Nonempty S]
theorem abqT :
    ∃ sigma : C(S, A.duI.TotalSpace),
      ∀ x, A.duI.proj (sigma x) = x := by
  let x0 : S := Classical.choice inferInstance
  let e0 : A.duI.TotalSpace := ⟨x0, (1 : SignTypeˣ)⟩
  obtain ⟨sigma, ⟨_, oO⟩, _⟩ :=
    A.abqK.existsUnique_continuousMap_lifts
      (ContinuousMap.id S) x0 e0 rfl
  exact ⟨sigma, fun x => congrFun oO x⟩
theorem kcI :
    ∃ a : ι → S → SignTypeˣ,
      (∀ i, Qr (a i) (A.baseSet i)) ∧
      ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
        a j x = A.dtc i j x * a i x := by
  obtain ⟨sigma, oO⟩ := A.abqT
  let a : ι → S → SignTypeˣ := fun i x => (A.duI.localTriv i (sigma x)).2
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hsource : ∀ x ∈ A.baseSet i,
        sigma x ∈ (A.duI.localTriv i).source := by
      intro x hx
      change (sigma x).proj ∈ A.baseSet i
      have hp : (sigma x).proj = x := oO x
      rwa [hp]
    exact ((A.duI.localTriv i).continuousOn.comp
      sigma.continuous.continuousOn hsource).snd
  · intro i j x hx
    have hp : (sigma x).proj = x := oO x
    change A.duI.coordChange
        (A.duI.indexAt (sigma x).proj) j (sigma x).proj (sigma x).snd =
      A.dtc i j x * A.duI.coordChange
        (A.duI.indexAt (sigma x).proj) i (sigma x).proj (sigma x).snd
    rw [hp]
    exact (A.duI.coordChange_comp (A.duI.indexAt x) i j x
      ⟨⟨A.duI.mem_baseSet_at x, hx.1⟩, hx.2⟩ (sigma x).snd).symm
end amA.bBp
end
section
set_option autoImplicit true
open Set Filter Metric
noncomputable section
namespace Poincare.GromovHausdorff
universe u
namespace aQW
theorem kzD
    (S : aQW.{u}) {n m : ℕ} (hnm : n ≤ m) :
    Set.range (S.bjX n) ⊆ Set.range (S.bjX m) := by
  induction hnm with
  | refl => exact Set.Subset.rfl
  | @step m hnm ih =>
      exact ih.trans (S.adJb m)
end aQW
end Poincare.GromovHausdorff
end
end
