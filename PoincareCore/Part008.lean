/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.Finset.Range
import Mathlib.Tactic
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Image
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Algebra.Notation.Support
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega
import Mathlib.Topology.ContinuousOn
import Mathlib.Logic.Equiv.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Constructions
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Polygon.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Closure
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Topology.LocallyFinite
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Data.Set.Function
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation
import Mathlib.Data.Bool.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Tactic.NormNum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Piecewise
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.End
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => AddCircle
local notation:max "Qc" => Continuous
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => ContinuousOn
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => IsCompact
local notation:max "Qh" => NormedSpace
local notation:max "Qi" => DecidableEq
local notation:max "Qj" => IsLocalHomeomorph
local notation:max "Qk" => IsCoveringMap
local notation:max "Ql" => AffineIndependent
local notation:max "Qm" => FundamentalGroup
local notation:max "Qn" => PathConnectedSpace
local notation:max "Qo" => LocallyConnectedSpace
local notation:max "Qp" => ContinuousAt
local notation:max "Qq" => PreconnectedSpace
local notation:max "Qr" => NontriviallyNormedField
local notation:max "Qs" => IsLocalHomeomorphOn
local notation:max "Qt" => ContMDiffOn
local notation:max "Qu" => LinearOrder
local notation:max "Qv" => PseudoMetricSpace
local notation:max "Qw" => SimpleGraph
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := EuclideanSpace Real (Fin 2)
variable {M : Type*} [Qa M] [ChartedSpace E2 M]
theorem zSo
    {h g : M -> Real} {p : M} {c : Real}
    (e : Qf E2 M) (sigma : Fin 2 -> Real)
    (he0 : 0 ∈ e.source) (hep : e 0 = p)
    (he : Qt (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qt (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (zF : ∀ x ∈ e.source,
      h (e x) = h p + ∑ i : Fin 2, sigma i * x i ^ 2)
    (hg : g =ᶠ[𝓝 p] fun q => h q + c) :
    ∃ d : Qf E2 M,
      0 ∈ d.source ∧ d 0 = p ∧ d.source ⊆ e.source ∧
      (∀ x, d x = e x) ∧ (∀ q, d.symm q = e.symm q) ∧
      Qt (𝓡 2) (𝓡 2) ∞ d d.source ∧
      Qt (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
      ∀ x ∈ d.source, g (d x) = g p + ∑ i : Fin 2, sigma i * x i ^ 2 := by
  have bZ3 : Qp e 0 := e.continuousOn.continuousAt
    (e.open_source.mem_nhds he0)
  have hlocal : (fun x => g (e x)) =ᶠ[𝓝 (0 : E2)] (fun x => h (e x) + c) :=
    hg.comp_tendsto (hep ▸ bZ3)
  obtain ⟨s, hs, hsopen, hs0⟩ := _root_.mem_nhds_iff.mp hlocal
  let d := e.restrOpen s hsopen
  refine ⟨d, ⟨he0, hs0⟩, hep, inter_subset_left, (fun _ => rfl),
    (fun _ => rfl), he.mono inter_subset_left, hei.mono inter_subset_left, ?_⟩
  intro x hx
  change g (e x) = g p + ∑ i : Fin 2, sigma i * x i ^ 2
  have hxg : g (e x) = h (e x) + c := hs hx.2
  have hpg : g p = h p + c := hg.eq_of_nhds
  rw [hxg, zF x hx.1, hpg]
  ring
theorem qyU
    {h g : M -> Real}
    (aM4 : ∀ p : M, mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0 ->
      ∃ (e : Qf E2 M) (sigma : Fin 2 -> Real),
        (∀ i, sigma i = -1 ∨ sigma i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
        Qt (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qt (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        ∀ x ∈ e.source, h (e x) = h p + ∑ i : Fin 2, sigma i * x i ^ 2)
    (aFj : ∀ p : M, mfderiv (𝓡 2) 𝓘(Real, Real) g p = 0 ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0)
    (hlocal : ∀ p : M, mfderiv (𝓡 2) 𝓘(Real, Real) g p = 0 ->
      ∃ c : Real, g =ᶠ[𝓝 p] fun q => h q + c) :
    ∀ p : M, mfderiv (𝓡 2) 𝓘(Real, Real) g p = 0 ->
      ∃ (e : Qf E2 M) (sigma : Fin 2 -> Real),
        (∀ i, sigma i = -1 ∨ sigma i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
        Qt (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qt (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        ∀ x ∈ e.source, g (e x) = g p + ∑ i : Fin 2, sigma i * x i ^ 2 := by
  intro p hp
  obtain ⟨e, sigma, oO, he0, hep, he, hei, zF⟩ :=
    aM4 p (aFj p hp)
  obtain ⟨c, hc⟩ := hlocal p hp
  obtain ⟨d, hd0, hdp, _, _, _, hd, hdi, fq6⟩ :=
    zSo
      e sigma he0 hep he hei zF hc
  exact ⟨d, sigma, oO, hd0, hdp, hd, hdi, fq6⟩
end Poincare.Manifold.kG
end
end
section
open Set
theorem IsOpen.acSw {X : Type*} [Qa X]
    {S : Set X} (hS : IsOpen S) {V : Set (Set.compl S)} (hV : IsOpen V) :
    IsOpen (S ∪ (Subtype.val : Set.compl S → X) '' V) := by
  have hclosed : IsClosed ((Subtype.val : Set.compl S → X) '' Vᶜ) :=
    hS.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _ hV.isClosed_compl
  have heq : (S ∪ (Subtype.val : Set.compl S → X) '' V)ᶜ =
      (Subtype.val : Set.compl S → X) '' Vᶜ := by
    ext x
    constructor
    · intro hx
      have hxS : x ∉ S := fun h => hx (Or.inl h)
      refine ⟨⟨x, hxS⟩, ?_, rfl⟩
      intro hxV
      exact hx (Or.inr ⟨⟨x, hxS⟩, hxV, rfl⟩)
    · rintro ⟨x, hx, rfl⟩ (hs | hv)
      · exact x.property hs
      · obtain ⟨y, hy, he⟩ := hv
        have hyx : y = x := Subtype.ext he
        exact hx (hyx ▸ hy)
  exact isClosed_compl_iff.mp (heq ▸ hclosed)
end
section
open scoped Manifold ContDiff
namespace Homeomorph
variable {H M N : Type*} [Qa H] [Qa M]
  [Qa N]
theorem ac0f (e : M ≃ₜ N) (c d : Qf N H) :
    (e.transOpenPartialHomeomorph c).symm.trans (e.transOpenPartialHomeomorph d) =
      c.symm.trans d := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change d (e (e.symm (c.symm x))) = d (c.symm x)
    rw [e.apply_symm_apply]
  · intro x
    change c (e (e.symm (d.symm x))) = c (d.symm x)
    rw [e.apply_symm_apply]
  · ext x
    change (x ∈ c.target ∧ e (e.symm (c.symm x)) ∈ d.source) ↔
      (x ∈ c.target ∧ c.symm x ∈ d.source)
    rw [e.apply_symm_apply]
variable [ChartedSpace H N]
@[instance_reducible]
def dHE (e : M ≃ₜ N) : ChartedSpace H M where
  atlas := e.transOpenPartialHomeomorph '' atlas H N
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := mem_chart_source H (e x)
  chart_mem_atlas x := ⟨chartAt H (e x), chart_mem_atlas H (e x), rfl⟩
theorem ac0g (e : M ≃ₜ N) (G : StructureGroupoid H)
    [HasGroupoid N G] :
    letI := e.dHE (H := H)
    HasGroupoid M G := by
  let := e.dHE (H := H)
  constructor
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  rw [e.ac0f]
  exact G.compatible hc hd
theorem qK7
    {𝕜 E : Type*} [Qr 𝕜] [Qd E]
    [Qh 𝕜 E] (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) (n : ℕ∞ω)
    [IsManifold I n N] :
    letI := e.dHE (H := H)
    IsManifold I n M := by
  let := e.dHE (H := H)
  let := e.ac0g (contDiffGroupoid n I)
  exact IsManifold.mk' I n M
end Homeomorph
end
section
open Set Topology
open scoped NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty X]
  {f : X → Y} {S : Set X} {K : ℝ≥0}
theorem ContinuousOn.acZT
    (hf : Qe f S) (hS : IsOpen S) (himage : IsOpen (f '' S))
    (hbound : AntilipschitzWith K (S.domRestrict f)) :
    ∃ e : Qf X Y,
      (e : X → Y) = f ∧ e.source = S ∧ e.target = f '' S := by
  have hopen : IsOpen (range (S.domRestrict f)) := by
    have he : range (S.domRestrict f) = f '' S := by ext y; simp
    rw [he]
    exact himage
  have hemb : IsOpenEmbedding (S.domRestrict f) :=
    ⟨hbound.isEmbedding hf.domRestrict, hopen⟩
  have hinj : InjOn f S := injOn_iff_injective.mpr hbound.injective
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hinj.toPartialEquiv f S) hf hemb.isOpenMap hS, rfl, rfl, rfl⟩
theorem Continuous.acZU
    (hf : Qc f) {a : X} (hS : S ∈ 𝓝 a)
    (hbound : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ K * dist (f x) (f y))
    (himage : f a ∈ interior (f '' S)) {V : Set X} (hV : V ∈ 𝓝 a) :
    ∃ e : Qf X Y, (e : X → Y) = f ∧
      a ∈ e.source ∧ e.source ⊆ S ∩ V := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hS hV)
  let δ : ℝ := r / ((K : ℝ) + 1)
  have hK : 0 < (K : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hr hK
  let T := Metric.ball (f a) δ ∩ interior (f '' S)
  have hT : IsOpen T := Metric.isOpen_ball.inter isOpen_interior
  have haT : f a ∈ T := ⟨Metric.mem_ball_self hδ, himage⟩
  let U := Metric.ball a r ∩ f ⁻¹' T
  have hU : IsOpen U := Metric.isOpen_ball.inter (hT.preimage hf)
  have haU : a ∈ U := ⟨Metric.mem_ball_self hr, haT⟩
  have rMA : U ⊆ S ∩ V := fun _ hx => hball hx.1
  have hUS : U ⊆ S := rMA.trans inter_subset_left
  have edZ : f '' U = T := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    · intro y hy
      obtain ⟨x, hxS, rfl⟩ := interior_subset hy.2
      refine ⟨x, ⟨?_, hy⟩, rfl⟩
      have hdist : dist (f x) (f a) < δ := hy.1
      change dist x a < r
      calc
        dist x a ≤ K * dist (f x) (f a) := hbound x hxS a (mem_of_mem_nhds hS)
        _ ≤ ((K : ℝ) + 1) * dist (f x) (f a) := by
          nlinarith [show 0 ≤ dist (f x) (f a) from dist_nonneg]
        _ < ((K : ℝ) + 1) * δ := mul_lt_mul_of_pos_left hdist hK
        _ = r := mul_div_cancel₀ _ hK.ne'
  have hanti : AntilipschitzWith K (U.domRestrict f) :=
    AntilipschitzWith.of_le_mul_dist (fun x y =>
      hbound x (hUS x.property) y (hUS y.property))
  obtain ⟨e, he, hsource, _⟩ := hf.continuousOn.acZT
    hU (edZ ▸ hT) hanti
  exact ⟨e, he, hsource ▸ haU, hsource ▸ rMA⟩
end
section
open Set Filter
open scoped Topology
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem ac0e
    {s d a : Set X} {C : Set Y} (e : d ≃ₜ C) (f : X → Y)
    (he : ∀ x : d, (e x : Y) = f x) (hds : d ⊆ s) (had : a ⊆ d)
    {p : X} (hp : p ∈ d)
    (hint : (e ⟨p, hp⟩ : Y) ∈ interior C)
    (ha : (Subtype.val ⁻¹' a : Set s) ∈ 𝓝 (⟨p, hds hp⟩ : s)) :
    InjOn f a ∧ f p ∈ interior (f '' a) := by
  let j : d → s := fun x => ⟨x, hds x.property⟩
  have hj : Qc j := continuous_subtype_val.subtype_mk _
  have hjp : Tendsto j (𝓝 (⟨p, hp⟩ : d)) (𝓝 (⟨p, hds hp⟩ : s)) :=
    hj.continuousAt
  have hna : (Subtype.val ⁻¹' a : Set d) ∈ 𝓝 (⟨p, hp⟩ : d) :=
    hjp.eventually ha
  have hmap : map (fun x : d => (e x : Y)) (𝓝 (⟨p, hp⟩ : d)) =
      𝓝 (e ⟨p, hp⟩ : Y) := by
    change map (Subtype.val ∘ e) (𝓝 (⟨p, hp⟩ : d)) = _
    rw [← map_map, e.map_nhds_eq, map_nhds_subtype_val,
      nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hxy' : e ⟨x, had hx⟩ = e ⟨y, had hy⟩ := by
      apply Subtype.ext
      simpa only [he] using hxy
    exact congrArg Subtype.val (e.injective hxy')
  · have him : f '' a ∈ map (fun x : d => (e x : Y)) (𝓝 (⟨p, hp⟩ : d)) := by
      change {x : d | (e x : Y) ∈ f '' a} ∈ 𝓝 (⟨p, hp⟩ : d)
      exact mem_of_superset hna (fun x hx => ⟨x, hx, (he x).symm⟩)
    rw [hmap, he] at him
    exact mem_interior_iff_mem_nhds.mpr him
end Homeomorph
end
section
open Set
namespace bc6
def bHh (i : Bool) (r : ℝ) : Prop := if i then r ≤ 0 else 0 ≤ r
def arc (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ {x | if i.1 then x.2 = 0 ∧ bHh i.2 x.1.1
    else x.1.1 = 0 ∧ bHh i.2 x.2}
def region (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ {x | bHh i.1 x.1.1 ∧ bHh i.2 x.2}
def graph (F : Set ((ℝ × ℝ) × ℝ)) : Set ((ℝ × ℝ) × ℝ) :=
  F ∩ ({x | x.1.1 = 0} ∪ {x | x.2 = 0})
private theorem kvM (i : Bool) : bHh i 0 := by
  cases i <;> exact le_rfl
private theorem kvN {i j : Bool} (hij : i ≠ j) {r : ℝ}
    (hi : bHh i r) (hj : bHh j r) : r = 0 := by
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact le_antisymm hj hi
  · exact le_antisymm hi hj
  · exact (hij rfl).elim
private theorem rMz (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) :
    F ∩ {x | x.1.1 = 0 ∧ x.2 = 0} ⊆ arc F i := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  rcases i with ⟨i, j⟩
  cases i
  · exact ⟨hx.2.1, hx.2.2 ▸ kvM j⟩
  · exact ⟨hx.2.2, hx.2.1 ▸ kvM j⟩
theorem rbN (F : Set ((ℝ × ℝ) × ℝ)) {i j : Bool × Bool}
    (hij : i ≠ j) : arc F i ∩ arc F j = F ∩ {x | x.1.1 = 0 ∧ x.2 = 0} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    refine ⟨hx.1, ?_⟩
    rcases i with ⟨i₀, i₁⟩
    rcases j with ⟨j₀, j₁⟩
    cases i₀ <;> cases j₀
    · have kH : i₁ ≠ j₁ := fun h => hij (Prod.ext rfl h)
      exact ⟨hx.2.1, kvN kH hx.2.2 hy.2.2⟩
    · exact ⟨hx.2.1, hy.2.1⟩
    · exact ⟨hy.2.1, hx.2.1⟩
    · have kH : i₁ ≠ j₁ := fun h => hij (Prod.ext rfl h)
      exact ⟨kvN kH hx.2.2 hy.2.2, hx.2.1⟩
  · exact fun x hx => ⟨rMz F i hx, rMz F j hx⟩
theorem m7b (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool × Bool) :
    region F i ∩ graph F = arc F (false, i.2) ∪ arc F (true, i.1) := by
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    rcases hy.2 with ju | awY
    · exact Or.inl ⟨hx.1, ju, hx.2.2⟩
    · exact Or.inr ⟨hx.1, awY, hx.2.1⟩
  · rintro x (hx | hx)
    · exact ⟨⟨hx.1, hx.2.1 ▸ kvM i.1, hx.2.2⟩,
        hx.1, Or.inl hx.2.1⟩
    · exact ⟨⟨hx.1, hx.2.2, hx.2.1 ▸ kvM i.2⟩,
        hx.1, Or.inr hx.2.1⟩
theorem mY5 (F : Set ((ℝ × ℝ) × ℝ)) :
    Pairwise (fun i j => region F i ∩ region F j ⊆
      arc F (false, i.2) ∪ arc F (true, i.1)) := by
  intro i j hij x hx
  by_cases ju : i.1 = j.1
  · have awY : i.2 ≠ j.2 := fun h => hij (Prod.ext ju h)
    exact Or.inr ⟨hx.1.1,
      kvN awY hx.1.2.2 hx.2.2.2, hx.1.2.1⟩
  · exact Or.inl ⟨hx.1.1,
      kvN ju hx.1.2.1 hx.2.2.1, hx.1.2.2⟩
theorem klr (F : Set ((ℝ × ℝ) × ℝ)) : (⋃ i, region F i) = F := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    exact hxi.1
  · intro x hx
    rcases le_total 0 x.1.1 with ht | ht <;> rcases le_total 0 x.2 with hz | hz
    · exact mem_iUnion.mpr ⟨(false, false), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(false, true), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(true, false), hx, ht, hz⟩
    · exact mem_iUnion.mpr ⟨(true, true), hx, ht, hz⟩
theorem rl6 (F : Set ((ℝ × ℝ) × ℝ)) : (⋃ i, arc F i) = graph F := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨⟨i, j⟩, hxi⟩ := mem_iUnion.mp hx
    refine ⟨hxi.1, ?_⟩
    cases i
    · exact Or.inl hxi.2.1
    · exact Or.inr hxi.2.1
  · rintro x ⟨hx, hzero⟩
    rcases hzero with ht | hz
    · rcases le_total 0 x.2 with h | h
      · exact mem_iUnion.mpr ⟨(false, false), hx, ht, h⟩
      · exact mem_iUnion.mpr ⟨(false, true), hx, ht, h⟩
    · rcases le_total 0 x.1.1 with h | h
      · exact mem_iUnion.mpr ⟨(true, false), hx, hz, h⟩
      · exact mem_iUnion.mpr ⟨(true, true), hx, hz, h⟩
theorem mY6 (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool) :
    arc F (i, false) ∪ arc F (i, true) =
      F ∩ {x | if i then x.2 = 0 else x.1.1 = 0} := by
  cases i
  · ext x
    change ((x ∈ F ∧ x.1.1 = 0 ∧ 0 ≤ x.2) ∨ (x ∈ F ∧ x.1.1 = 0 ∧ x.2 ≤ 0)) ↔
      (x ∈ F ∧ x.1.1 = 0)
    constructor
    · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
    · intro hx
      exact (le_total 0 x.2).elim
        (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)
  · ext x
    change ((x ∈ F ∧ x.2 = 0 ∧ 0 ≤ x.1.1) ∨ (x ∈ F ∧ x.2 = 0 ∧ x.1.1 ≤ 0)) ↔
      (x ∈ F ∧ x.2 = 0)
    constructor
    · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
    · intro hx
      exact (le_total 0 x.1.1).elim
        (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)
theorem rbP (F : Set ((ℝ × ℝ) × ℝ)) (i : Bool) :
    region F (i, false) ∪ region F (i, true) = F ∩ {x | bHh i x.1.1} := by
  ext x
  change ((x ∈ F ∧ bHh i x.1.1 ∧ 0 ≤ x.2) ∨
    (x ∈ F ∧ bHh i x.1.1 ∧ x.2 ≤ 0)) ↔ (x ∈ F ∧ bHh i x.1.1)
  constructor
  · exact fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  · intro hx
    exact (le_total 0 x.2).elim
      (fun h => Or.inl ⟨hx.1, hx.2, h⟩) (fun h => Or.inr ⟨hx.1, hx.2, h⟩)
end bc6
end
section
open Set Topology
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
theorem gak {Z : Type*} {f : ℝ → Z}
    (hf : f 0 = f p) {x : ℝ} (hx : x ∈ Icc 0 p) :
    liftIco p 0 f (x : Qb p) = f x := by
  by_cases hxp : x < p
  · exact liftIco_zero_coe_apply ⟨hx.1, hxp⟩
  · have hxeq : x = p := le_antisymm hx.2 (not_lt.mp hxp)
    rw [hxeq, coe_period]
    have hzero := liftIco_zero_coe_apply (f := f)
      (show (0 : ℝ) ∈ Ico 0 p from ⟨le_rfl, Fact.out⟩)
    have hz : liftIco p 0 f (0 : Qb p) = f 0 := by
      simpa only [coe_zero] using hzero
    exact hz.trans hf
theorem ac5H :
    IsQuotientMap (fun x : Icc (0 : ℝ) p => ((x : ℝ) : Qb p)) := by
  let q : Icc (0 : ℝ) p → Qb p := fun x => ((x : ℝ) : Qb p)
  have hc : Qc q := (AddCircle.continuous_mk' p).comp continuous_subtype_val
  have hs : Function.Surjective q := by
    intro z
    have hcover : ((↑) : ℝ → Qb p) '' Icc 0 p = univ := by
      simpa only [zero_add] using coe_image_Icc_eq p 0
    have hz : z ∈ ((↑) : ℝ → Qb p) '' Icc 0 p := by
      rw [hcover]
      exact mem_univ z
    obtain ⟨x, hx, he⟩ := hz
    exact ⟨⟨x, hx⟩, he⟩
  exact hc.isClosedMap.isQuotientMap hc hs
variable {Y Z : Type*} [Qa Y] [Qa Z]
  [LocallyCompactSpace Y]
theorem gVx (f : ℝ × Y → Z)
    (hf : Qc (fun q : Icc (0 : ℝ) p × Y => f (q.1, q.2)))
    (j6 : ∀ y, f (0, y) = f (p, y)) :
    Qc (fun q : Qb p × Y => liftIco p 0 (fun s => f (s, q.2)) q.1) := by
  apply ac5H.continuous_lift_prod_left
  apply hf.congr
  intro q
  exact (gak (f := fun s => f (s, q.2))
    (j6 q.2) q.1.property).symm
end AddCircle
end
section
open scoped Manifold ContDiff
namespace ChartedSpace
variable {ι H M : Type*} [Qa H] [Qa M]
@[instance_reducible]
noncomputable def cwj (c : ι → Qf M H)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) : ChartedSpace H M where
  atlas := Set.range c
  chartAt x := c (Classical.choose (hcover x))
  mem_chart_source x := Classical.choose_spec (hcover x)
  chart_mem_atlas x := ⟨Classical.choose (hcover x), rfl⟩
theorem rgQ (c : ι → Qf M H)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) (G : StructureGroupoid H)
    (lV : ∀ i j, (c i).symm.trans (c j) ∈ G) :
    letI := cwj c hcover
    HasGroupoid M G := by
  let := cwj c hcover
  constructor
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  exact lV i j
variable {𝕜 E : Type*} [Qr 𝕜] [Qd E]
  [Qh 𝕜 E]
theorem abTT (c : ι → Qf M E)
    (hcover : ∀ x : M, ∃ i, x ∈ (c i).source) (n : ℕ∞ω)
    (lV : ∀ i j, ContDiffOn 𝕜 n ((c i).symm.trans (c j))
      ((c i).symm.trans (c j)).source) :
    letI := cwj c hcover
    IsManifold (𝓘(𝕜, E)) n M := by
  let := cwj c hcover
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simpa only [mfld_simps] using lV i j
end ChartedSpace
end
section
namespace Set
variable {E : Type*}
theorem i3H {S s T R : Set E} {A : E → ℝ} {β c : ℝ}
    (hs : s ⊆ S) (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (hc : c ∈ Icc 0 β) :
    ((T ∩ s) ∪ (R ∩ s)) ∩ {x | A x = c} = s ∩ {x | A x = c} := by
  ext x
  constructor
  · rintro ⟨hx | hx, hxA⟩ <;> exact ⟨hx.2, hxA⟩
  · intro hx
    have e5I : x ∈ T ∪ R := abC.symm.subset
      ⟨hs hx.1, by change A x ∈ Icc 0 β; rwa [hx.2]⟩
    exact ⟨e5I.imp (fun h => ⟨h, hx.1⟩) (fun h => ⟨h, hx.1⟩), hx.2⟩
theorem gZZ {S s d T R : Set E} {A : E → ℝ} {β c : ℝ}
    (hs : s ⊆ S) (abC : T ∪ R = S ∩ {x | A x ∈ Icc 0 β})
    (f : E → E) (aD3 : ∀ x ∈ s, A x ≤ A (f x))
    (hneg : ∀ x ∈ s, A x < 0 → f x = x) (hR : ∀ x ∈ R, f x = x)
    (hc : c ∈ Ioc 0 β) :
    (f '' (s ∪ d)) ∩ {x | A x = c} =
      ((f '' (d ∪ (T ∩ s))) ∪ (R ∩ s)) ∩ {x | A x = c} := by
  ext y
  constructor
  · rintro ⟨⟨x, hxs | hxd, rfl⟩, hxA⟩
    · have hxnonneg : 0 ≤ A x := by
        by_contra hn
        have hfix := hneg x hxs (lt_of_not_ge hn)
        rw [hfix] at hxA
        exact (not_le_of_gt hc.1) (hxA ▸ le_of_lt (lt_of_not_ge hn))
      have d8r : A x ≤ β := (aD3 x hxs).trans (hxA ▸ hc.2)
      have e5I : x ∈ T ∪ R := abC.symm.subset ⟨hs hxs, hxnonneg, d8r⟩
      rcases e5I with hxT | hxR
      · exact ⟨Or.inl ⟨x, Or.inr ⟨hxT, hxs⟩, rfl⟩, hxA⟩
      · exact ⟨Or.inr ((hR x hxR).symm ▸ And.intro hxR hxs), hxA⟩
    · exact ⟨Or.inl ⟨x, Or.inl hxd, rfl⟩, hxA⟩
  · rintro ⟨hy | hy, hyA⟩
    · obtain ⟨x, hxd | hxT, rfl⟩ := hy
      · exact ⟨⟨x, Or.inr hxd, rfl⟩, hyA⟩
      · exact ⟨⟨x, Or.inl hxT.2, rfl⟩, hyA⟩
    · exact ⟨⟨y, Or.inl hy.2, hR y hy.1⟩, hyA⟩
end Set
end
section
open Function unitInterval
namespace IsCoveringMap
variable {E X : Type*} [Qa E] [Qa X]
  {p : E → X} (hp : Qk p)
noncomputable def cXl {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) : C(I × E, E) :=
  hp.liftHomotopy
    ⟨fun te => H (te.1, p te.2),
      H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
    (ContinuousMap.id E) (fun e => H.apply_zero (p e))
theorem e52 {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) (t : I) (e : E) :
    p (hp.cXl H (t, e)) = H (t, p e) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, e)
theorem gfJ {f : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy f) (e : E) :
    hp.cXl H (0, e) = e :=
  hp.liftHomotopy_zero _ _ _ e
theorem rOo
    {g : X ≃ₜ X} (H : (ContinuousMap.id X).Homotopy ⟨g, g.continuous⟩)
    (R : (ContinuousMap.id X).Homotopy ⟨g.symm, g.symm.continuous⟩)
    (hR : ∀ t x, R (t, x) = H (σ t, g.symm x)) (e : E) :
    hp.cXl R (1, hp.cXl H (1, e)) = e := by
  let L := hp.cXl H
  let K := hp.cXl R
  have he : p (L (1, e)) = g (p e) :=
    (hp.e52 H 1 e).trans (H.apply_one _)
  have arf : (fun t : I => K (t, L (1, e))) = fun t => L (σ t, e) := by
    refine hp.eq_of_comp_eq
      (K.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_symm.prodMk continuous_const)) ?_ 0 ?_
    · funext t
      change p (K (t, L (1, e))) = p (L (σ t, e))
      rw [hp.e52 R, hp.e52 H (σ t) e,
        hR, he, g.symm_apply_apply]
    · rw [hp.gfJ R, symm_zero]
  have h := congrFun arf 1
  simpa only [symm_one, gfJ, L, K] using h
theorem ac5k
    (g : X ≃ₜ X) (H : (ContinuousMap.id X).Homotopy ⟨g, g.continuous⟩) :
    ∃ G : E ≃ₜ E, ∀ e, G e = hp.cXl H (1, e) := by
  let R : (ContinuousMap.id X).Homotopy ⟨g.symm, g.symm.continuous⟩ :=
    { toFun tx := H (σ tx.1, g.symm tx.2)
      continuous_toFun := H.continuous.comp
        ((continuous_symm.comp continuous_fst).prodMk
          (g.symm.continuous.comp continuous_snd))
      map_zero_left := fun x => by
        rw [symm_zero, H.apply_one]
        exact g.apply_symm_apply x
      map_one_left := fun x => by
        change H (σ 1, g.symm x) = g.symm x
        rw [symm_one]
        exact H.apply_zero (g.symm x) }
  let L := hp.cXl H
  let K := hp.cXl R
  refine ⟨{ toFun := fun e => L (1, e)
            invFun := fun e => K (1, e)
            left_inv := hp.rOo H R (fun _ _ => rfl)
            right_inv := ?_
            continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id)
            continuous_invFun := K.continuous.comp (continuous_const.prodMk continuous_id) },
    fun _ => rfl⟩
  apply hp.rOo R H
  intro t x
  change H (t, x) = H (σ (σ t), g.symm (g x))
  rw [symm_symm, g.symm_apply_apply]
end IsCoveringMap
end
section
open Set
variable {E X A : Type*} [Qa E] [Qa X]
  [Qa A] {p : E → X}
theorem IsEvenlyCovered.id_prod {x : X} {F : Type*} [Qa F]
    (h : IsEvenlyCovered p x F) (a : A) :
    IsEvenlyCovered (Prod.map id p) (a, x) F := by
  obtain ⟨hF, U, hxU, hU, hpU, H, hH⟩ := h
  let V : Set (A × X) := Prod.snd ⁻¹' U
  let e₀ : (Prod.map id p ⁻¹' V) ≃ₜ (A × (p ⁻¹' U)) :=
    { toFun y := (y.1.1, ⟨y.1.2, y.2⟩)
      invFun y := ⟨(y.1, y.2.1), y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₁ : (A × U) ≃ₜ V :=
    { toFun y := ⟨(y.1, y.2.1), y.2.2⟩
      invFun y := (y.1.1, ⟨y.1.2, y.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨hF, V, hxU, hU.preimage continuous_snd, hpU.preimage continuous_snd,
    e₀.trans (((Homeomorph.refl A).prodCongr H).trans
      ((Homeomorph.prodAssoc A U F).symm.trans
        (e₁.prodCongr (Homeomorph.refl F)))), ?_⟩
  intro y
  exact Prod.ext rfl (hH ⟨y.1.2, y.2⟩)
theorem IsCoveringMap.id_prod (hp : Qk p) :
    Qk (Prod.map (id : A → A) p) :=
  fun y => ((hp y.2).id_prod y.1).to_isEvenlyCovered_preimage
end
section
open Set Filter Topology
namespace StrictAnti
theorem gZX {α : Type*} [Qu α] {a : ℕ → α}
    (ha : StrictAnti a) {n m : ℕ} {x : α} (hx : x ∈ Icc (a (n + 1)) (a n)) :
    x ∈ Icc (a (m + 1)) (a m) ↔
      n = m ∨ (m + 1 = n ∧ x = a n) ∨ (n + 1 = m ∧ x = a (n + 1)) := by
  constructor
  · intro hm
    rcases lt_trichotomy m n with hmn | hmn | hnm
    · have hi : m + 1 = n := ha.injective
        (le_antisymm (hm.1.trans hx.2) (ha.antitone (by omega)))
      exact Or.inr (Or.inl ⟨hi, le_antisymm hx.2 (by simpa only [hi] using hm.1)⟩)
    · exact Or.inl hmn.symm
    · have hi : n + 1 = m := ha.injective
        (le_antisymm (hx.1.trans hm.2) (ha.antitone (by omega)))
      exact Or.inr (Or.inr ⟨hi, le_antisymm (by simpa only [hi] using hm.2) hx.1⟩)
  · rintro (h | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · simpa only [← h] using hx
    · subst n
      exact ⟨le_rfl, ha.antitone (Nat.le_succ m)⟩
    · subst m
      exact ⟨ha.antitone (Nat.le_succ (n + 1)), le_rfl⟩
theorem nj7 {α : Type*} [Qu α] {a : ℕ → α}
    (ha : StrictAnti a) (N : ℕ) :
    (⋃ i ∈ Finset.range (N + 1), Icc (a (i + 1)) (a i)) = Icc (a (N + 1)) (a 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : (⋃ i ∈ Finset.range (N + 1 + 1), Icc (a (i + 1)) (a i)) =
        Icc (a (N + 1 + 1)) (a (N + 1)) ∪
          ⋃ i ∈ Finset.range (N + 1), Icc (a (i + 1)) (a i) := by
      ext x
      simp only [mem_iUnion, Finset.mem_range, mem_union]
      constructor
      · rintro ⟨i, hi, hx⟩
        by_cases he : i = N + 1
        · exact Or.inl (he ▸ hx)
        · exact Or.inr ⟨i, by omega, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨N + 1, by omega, hx⟩
        · exact ⟨i, by omega, hx⟩
    rw [hsplit, ih]
    exact Icc_union_Icc_eq_Icc (ha.antitone (Nat.le_succ _))
      (ha.antitone (Nat.zero_le _))
theorem rH9 {a : ℕ → ℝ} {c : ℝ}
    (ha : StrictAnti a) (hc : ∀ n, c < a n) (hlim : Tendsto a atTop (𝓝 c)) :
    (⋃ n, Icc (a (n + 1)) (a n)) = Ioc c (a 0) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨(hc (n + 1)).trans_le hn.1, hn.2.trans (ha.antitone (Nat.zero_le n))⟩
  · intro hx
    have ae3 := hlim.eventually (isOpen_Iio.mem_nhds hx.1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ae3
    have hmem : x ∈ Icc (a (N + 1)) (a 0) :=
      ⟨(hN (N + 1) (Nat.le_succ N)).le, hx.2⟩
    rw [← ha.nj7 N] at hmem
    simp only [mem_iUnion] at hmem
    obtain ⟨n, _, hn⟩ := hmem
    exact mem_iUnion.mpr ⟨n, hn⟩
end StrictAnti
end
section
open Set
open scoped Topology
namespace ChartedSpace
variable (H : Type*) {M : Type*} [Qa H] [Qa M]
  [ChartedSpace H M] [CompactSpace M]
variable [T2Space M]
theorem acTU :
    ∃ t : Finset M, ∃ V : M → Set M,
      (∀ x, x ∈ V x) ∧ (∀ x, IsOpen (V x)) ∧
      (∀ x, closure (V x) ⊆ (chartAt H x).source) ∧
      (∀ x, Qg (closure (V x))) ∧ ⋃ x ∈ t, V x = univ := by
  have h : ∀ x : M, ∃ V : Set M,
      (x ∈ V ∧ IsOpen V) ∧ closure V ⊆ (chartAt H x).source :=
    fun x => (hasBasis_opens_closure x).mem_iff.mp (chart_source_mem_nhds H x)
  choose V hV hVs using h
  obtain ⟨t, ht⟩ := finite_cover_nhds (fun x => (hV x).2.mem_nhds (hV x).1)
  exact ⟨t, V, fun x => (hV x).1, fun x => (hV x).2, hVs,
    fun _ => isClosed_closure.isCompact, ht⟩
end ChartedSpace
end
section
open Set Filter
open scoped Topology NNReal
theorem ac5v {F : Type*} [Qv F]
    {f : ℝ → F} {a b C : ℝ} (hab : a ≤ b) (hf : Qe f (Icc a b))
    (hlocal : ∀ x ∈ Ico a b, ∀ᶠ y in 𝓝[>] x, dist (f y) (f x) ≤ C * (y - x)) :
    dist (f b) (f a) ≤ C * (b - a) := by
  have hB (x : ℝ) : HasDerivAt (fun t : ℝ => C * (t - a)) C x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul C
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (continuous_dist.comp_continuousOn (hf.prodMk continuousOn_const)) (by simp) (by fun_prop)
    (fun x _ => (hB x).hasDerivWithinAt) ?_ ⟨hab, le_rfl⟩
  intro x hx r hr
  apply Filter.Eventually.frequently
  filter_upwards [hlocal x hx, self_mem_nhdsWithin] with y hy hyx
  have hpos : 0 < y - x := sub_pos.mpr hyx
  have htri := dist_triangle (f y) (f x) (f a)
  rw [slope_def_field]
  apply lt_of_le_of_lt ((div_le_iff₀ hpos).mpr ?_) hr
  change dist (f y) (f a) - dist (f x) (f a) ≤ C * (y - x)
  linarith
theorem Convex.ac5w {E F : Type*}
    [Qd E] [Qh ℝ E] [Qv F]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hs : Convex ℝ s) (hf : Qe f s)
    (hlocal : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, dist (f y) (f x) ≤ K * dist y x) :
    LipschitzOnWith K f s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let a : ℝ → E := AffineMap.lineMap y x
  have hac : Qc a := (lipschitzWith_lineMap y x).continuous
  have ham : MapsTo a (Icc (0 : ℝ) 1) s := hs.mapsTo_lineMap hy hx
  have hfac : Qe (f ∘ a) (Icc (0 : ℝ) 1) :=
    hf.comp hac.continuousOn ham
  have hb := ac5v zero_le_one hfac
    (C := (K : ℝ) * dist x y) (fun t ht => ?_)
  · simpa [a] using hb
  have htm : a t ∈ s := ham (Ico_subset_Icc_self ht)
  have hev := (hac.continuousWithinAt.tendsto_nhdsWithin ham) (hlocal (a t) htm)
  have d3q : ∀ᶠ z in 𝓝[>] t, dist (f (a z)) (f (a t)) ≤ K * dist (a z) (a t) :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem ht) hev
  filter_upwards [d3q, self_mem_nhdsWithin] with z hz hzt
  change dist (f (a z)) (f (a t)) ≤ (K : ℝ) * dist x y * (z - t)
  have hd : dist (a z) (a t) = (z - t) * dist x y := by
    rw [show a = AffineMap.lineMap y x from rfl, dist_lineMap_lineMap,
      Real.dist_eq, abs_of_pos (sub_pos.mpr hzt), dist_comm y x]
  calc
    _ ≤ (K : ℝ) * dist (a z) (a t) := hz
    _ = _ := by rw [hd]; ring
theorem Convex.niT {E F ι : Type*}
    [Qd E] [Qh ℝ E] [Qv F] [Finite ι]
    {s : Set E} {f : E → F} {K : ℝ≥0} (hs : Convex ℝ s) (hf : Qe f s)
    (u : ι → Set E) (hu : ∀ i, IsClosed (u i)) (hcover : s ⊆ ⋃ i, u i)
    (hbound : ∀ i, LipschitzOnWith K f (s ∩ u i)) : LipschitzOnWith K f s := by
  apply hs.ac5w hf
  intro x hx
  have hall : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ u i → x ∈ u i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hxi : x ∈ u i
    · exact Filter.Eventually.of_forall fun _ _ => hxi
    · have he : ∀ᶠ y in 𝓝 x, y ∉ u i := (hu i).isOpen_compl.mem_nhds hxi
      exact he.mono fun _ hy hyi => (hy hyi).elim
  have ac5x : ∀ᶠ y in 𝓝[s] x, ∀ i, y ∈ u i → x ∈ u i := nhdsWithin_le_nhds hall
  filter_upwards [ac5x, self_mem_nhdsWithin] with y hy hys
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover hys)
  exact (hbound i).dist_le_mul y ⟨hys, hyi⟩ x ⟨hx, hy i hyi⟩
end
section
namespace Set
theorem ac5B
    {A E X : Type*} {s : Set A} (hs : s.Finite)
    {p : E → X} {f : A → X} {g : A → E}
    (r8 : ∀ a ∈ s, p (g a) = f a)
    {a b : A} (ha : a ∈ s) (hb : b ∈ s) (hne : g a ≠ g b) (heq : f a = f b) :
    (f '' s).ncard < (g '' s).ncard ∧ (g '' s).ncard ≤ s.ncard ∧
      s.ncard - (g '' s).ncard < s.ncard - (f '' s).ncard := by
  have himage : p '' (g '' s) = f '' s := by
    ext x
    constructor
    · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (r8 u hu).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨g u, ⟨u, hu, rfl⟩, r8 u hu⟩
  have hle : (f '' s).ncard ≤ (g '' s).ncard := by
    rw [← himage]
    exact ncard_image_le (hs.image g)
  have ac5C : (f '' s).ncard ≠ (g '' s).ncard := by
    intro h
    have hcard : (p '' (g '' s)).ncard = (g '' s).ncard := by rw [himage, h]
    have hinj : InjOn p (g '' s) := injOn_of_ncard_image_eq hcard (hs.image g)
    exact hne (hinj ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      ((r8 a ha).trans (heq.trans (r8 b hb).symm)))
  have hlt : (f '' s).ncard < (g '' s).ncard := lt_of_le_of_ne hle ac5C
  have hbound : (g '' s).ncard ≤ s.ncard := ncard_image_le hs
  refine ⟨hlt, hbound, ?_⟩
  omega
end Set
end
section
open Set
namespace IsCoveringMap
theorem ac5E
    {E X : Type*} [Qa E] [Qa X]
    {p : E → X} (hp : Qk p)
    (hcard : ∀ x : X, (p ⁻¹' {x}).ncard = 2) :
    ∃ T : E ≃ₜ E, (∀ e, p (T e) = p e) ∧
      (∀ e, T (T e) = e) ∧ ∀ e, T e ≠ e := by
  classical
  have abZ (e : E) : ∃! d : E, p d = p e ∧ d ≠ e := by
    obtain ⟨a, b, hab, aiS⟩ := ncard_eq_two.mp (hcard (p e))
    have ha : p a = p e := by
      have h : a ∈ p ⁻¹' {p e} := aiS.symm ▸ (by simp)
      exact h
    have hb : p b = p e := by
      have h : b ∈ p ⁻¹' {p e} := aiS.symm ▸ (by simp)
      exact h
    have he : e = a ∨ e = b := by
      have h : e ∈ ({a, b} : Set E) := aiS ▸ (show e ∈ p ⁻¹' {p e} from rfl)
      simpa only [mem_insert_iff, mem_singleton_iff] using h
    have hmem (d : E) (hd : p d = p e) : d = a ∨ d = b := by
      have h : d ∈ ({a, b} : Set E) := aiS ▸ (show d ∈ p ⁻¹' {p e} from hd)
      simpa only [mem_insert_iff, mem_singleton_iff] using h
    rcases he with he | he
    · refine ⟨b, ⟨hb, fun h => hab ((h.trans he).symm)⟩, ?_⟩
      intro d hd
      rcases hmem d hd.1 with hda | hdb
      · exact (hd.2 (hda.trans he.symm)).elim
      · exact hdb
    · refine ⟨a, ⟨ha, fun h => hab (h.trans he)⟩, ?_⟩
      intro d hd
      rcases hmem d hd.1 with hda | hdb
      · exact hda
      · exact (hd.2 (hdb.trans he.symm)).elim
  choose tau hspec huniq using abZ
  have hinv (e : E) : tau (tau e) = e :=
    (huniq (tau e) e ⟨(hspec e).1.symm, (hspec e).2.symm⟩).symm
  have hcont : Qc tau := by
    apply continuous_iff_continuousAt.mpr
    intro e
    obtain ⟨hdisc, U, heU, _, hpU, H, hH⟩ := hp (p e)
    let B := p ⁻¹' {p e}
    let : DiscreteTopology B := hdisc
    let h9S : B → B := fun b => ⟨tau b, (hspec (b : E)).1.trans b.property⟩
    have bka : Qc h9S := continuous_of_discreteTopology
    let F : p ⁻¹' U → p ⁻¹' U := fun y => H.symm ((H y).1, h9S (H y).2)
    have bzN : Qc (fun y : p ⁻¹' U => (F y : E)) :=
      continuous_subtype_val.comp (H.symm.continuous.comp
        ((continuous_fst.prodMk (bka.comp continuous_snd)).comp H.continuous))
    have hHF (y : p ⁻¹' U) : H (F y) = ((H y).1, h9S (H y).2) :=
      H.apply_symm_apply _
    have hFp (y : p ⁻¹' U) : p (F y) = p y := by
      calc
        p (F y) = (H (F y)).1.1 := (hH (F y)).symm
        _ = (H y).1.1 := congrArg (fun z => z.1.1) (hHF y)
        _ = p y := hH y
    have hFne (y : p ⁻¹' U) : (F y : E) ≠ y := by
      intro heq
      have hy : F y = y := Subtype.ext heq
      have cx6 : h9S (H y).2 = (H y).2 := by
        simpa only [hHF y] using congrArg (fun z => (H z).2) hy
      exact (hspec ((H y).2 : E)).2 (congrArg Subtype.val cx6)
    have ac5F (y : p ⁻¹' U) : (F y : E) = tau y :=
      huniq (y : E) (F y) ⟨hFp y, hFne y⟩
    have hlocal : Qc (fun y : p ⁻¹' U => tau (y : E)) := bzN.congr ac5F
    have hOn : Qe tau (p ⁻¹' U) :=
      continuousOn_iff_continuous_domRestrict.mpr hlocal
    exact hOn.continuousAt (hpU.mem_nhds heU)
  let T : E ≃ₜ E :=
    { toFun := tau
      invFun := tau
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := hcont
      continuous_invFun := hcont }
  exact ⟨T, fun e => (hspec e).1, hinv, fun e => (hspec e).2⟩
end IsCoveringMap
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def aHA (A : E →ᵃ[ℝ] ℝ) (u v : E) : E :=
  lineMap u v (-A u / (A v - A u))
theorem e0W (A : E →ᵃ[ℝ] ℝ) {u v : E} (h : A u ≠ A v) :
    A (A.aHA u v) = 0 := by
  rw [aHA, apply_lineMap, lineMap_apply_ring']
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.symm), neg_add_cancel]
theorem fs7 (A : E →ᵃ[ℝ] ℝ) {u v : E}
    (hu : A u < 0) (hv : 0 < A v) : A.aHA u v ∈ openSegment ℝ u v := by
  apply lineMap_mem_openSegment
  have o8 : 0 < A v - A u := by linarith
  exact ⟨div_pos (neg_pos.mpr hu) o8, (div_lt_one o8).mpr (by linarith)⟩
theorem eBm (A : E →ᵃ[ℝ] ℝ) {u v x : E}
    (h : A u ≠ A v) (hx : x ∈ affineSpan ℝ ({u, v} : Set E)) (hAx : A x = 0) :
    x = A.aHA u v := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [apply_lineMap, lineMap_apply_ring'] at hAx
  have ht : t = -A u / (A v - A u) := by
    apply (eq_div_iff (sub_ne_zero.mpr h.symm)).mpr
    linarith
  rw [aHA, ht]
theorem kdt (A : E →ᵃ[ℝ] ℝ) {u v : E}
    (hu : A u < 0) (hv : 0 < A v) :
    convexHull ℝ ({u, v} : Set E) ∩ {x | A x = 0} = {A.aHA u v} := by
  have hne : A u ≠ A v := ne_of_lt (hu.trans hv)
  ext x
  constructor
  · intro hx
    exact A.eBm hne (convexHull_subset_affineSpan _ hx.1) hx.2
  · intro hx
    rw [mem_singleton_iff] at hx
    subst x
    refine ⟨?_, A.e0W hne⟩
    rw [convexHull_pair]
    exact openSegment_subset_segment ℝ u v (A.fs7 hu hv)
def aJR (A : E →ᵃ[ℝ] ℝ) (e : Finset E) : Prop :=
  ∃ u v, A u < 0 ∧ 0 < A v ∧ (e : Set E) = {u, v}
theorem aJR.existsUnique (A : E →ᵃ[ℝ] ℝ) {e : Finset E}
    (he : A.aJR e) : ∃! x, x ∈ convexHull ℝ (e : Set E) ∧ A x = 0 := by
  obtain ⟨u, v, hu, hv, he⟩ := he
  have hset : convexHull ℝ (e : Set E) ∩ {x | A x = 0} = {A.aHA u v} := by
    rw [he]
    exact A.kdt hu hv
  refine ⟨A.aHA u v, ?_, ?_⟩
  · change A.aHA u v ∈ convexHull ℝ (e : Set E) ∩ {x | A x = 0}
    rw [hset]
    exact mem_singleton _
  · intro x hx
    exact mem_singleton_iff.mp (hset ▸ hx)
end AffineMap
end
section
open Set
namespace Set
variable {X ι κ : Type*} [Qa X]
theorem IsPreconnected.closure_sdiff_singleton_eq [T1Space X] {s : Set X}
    (hs : IsPreconnected s) (hclosed : IsClosed s) (q : X)
    (hne : (s \ {q}).Nonempty) : closure (s \ {q}) = s := by
  refine Subset.antisymm (closure_minimal sdiff_subset hclosed) ?_
  by_cases hq : q ∈ closure (s \ {q})
  · intro x hx
    by_cases hxq : x = q
    · exact hxq.symm ▸ hq
    · exact subset_closure ⟨hx, hxq⟩
  · have hcover : s ⊆ {q} ∪ closure (s \ {q}) := by
      intro x hx
      by_cases hxq : x = q
      · exact Or.inl hxq
      · exact Or.inr (subset_closure ⟨hx, hxq⟩)
    have hinter : s ∩ ({q} ∩ closure (s \ {q})) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hq ((show x = q from hx.2.1) ▸ hx.2.2)
    have kH := isPreconnected_iff_subset_of_disjoint_closed.mp hs
      {q} (closure (s \ {q})) isClosed_singleton isClosed_closure hcover hinter
    exact kH.resolve_left (fun h => by
      obtain ⟨x, hx⟩ := hne
      exact hx.2 (h hx.1))
end Set
end
section
open Set
namespace Set
variable {X Y ι : Type*}
noncomputable def aJW [Finite ι] (D : ι → Set X) : ℕ := by
  classical
  exact if Pairwise (fun i j => Disjoint (D i) (D j)) then 0 else Nat.card ι
variable [Finite ι]
theorem kur (D : ι → Set X) :
    aJW D ≤ Nat.card ι := by
  classical
  unfold aJW
  split_ifs <;> omega
theorem gbP (D : ι → Set X) :
    aJW D = 0 ↔ Pairwise (fun i j => Disjoint (D i) (D j)) := by
  classical
  constructor
  · intro hz i j hij
    by_contra hdisj
    have ajQ : ¬ Pairwise (fun i j => Disjoint (D i) (D j)) :=
      fun h => hdisj (h hij)
    have hcount : aJW D = Nat.card ι := by
      simp only [aJW, if_neg ajQ]
    have hpos : 0 < Nat.card ι := Nat.card_pos_iff.mpr ⟨⟨i⟩, inferInstance⟩
    omega
  · intro h
    simp only [aJW, if_pos h]
theorem i34 (D : ι → Set X) {s : Set X}
    (hD : ∀ i, D i ⊆ s) (f : X → Y) (hf : InjOn f s) :
    aJW (fun i => f '' D i) = aJW D := by
  classical
  have hdisj : Pairwise (fun i j => Disjoint (f '' D i) (f '' D j)) ↔
      Pairwise (fun i j => Disjoint (D i) (D j)) := by
    constructor
    · intro h i j hij
      refine disjoint_left.mpr ?_
      intro x hxi hxj
      exact disjoint_left.mp (h hij) ⟨x, hxi, rfl⟩ ⟨x, hxj, rfl⟩
    · intro h i j hij
      refine disjoint_left.mpr ?_
      intro y hyi hyj
      obtain ⟨x, hxi, hxy⟩ := hyi
      obtain ⟨z, hzj, hzy⟩ := hyj
      have hxz : x = z := hf (hD i hxi) (hD j hzj) (hxy.trans hzy.symm)
      exact disjoint_left.mp (h hij) hxi (hxz.symm ▸ hzj)
  simp only [aJW, hdisj]
theorem acL8 (D : ι → Set X) (I : Set ι) :
    aJW (fun i : I => D i) +
      aJW (fun i : (Iᶜ : Set ι) => D i) ≤ aJW D := by
  classical
  by_cases h : Pairwise (fun i j => Disjoint (D i) (D j))
  · have h₀ : Pairwise (fun i j : I => Disjoint (D i) (D j)) := by
      intro i j hij
      exact h (fun heq => hij (Subtype.ext heq))
    have h₁ : Pairwise (fun i j : (Iᶜ : Set ι) => Disjoint (D i) (D j)) := by
      intro i j hij
      exact h (fun heq => hij (Subtype.ext heq))
    simp only [aJW, if_pos h, if_pos h₀, if_pos h₁, add_zero, le_refl]
  · have h₀ := kur (fun i : I => D i)
    have h₁ := kur (fun i : (Iᶜ : Set ι) => D i)
    have hcard : Nat.card I + Nat.card (Iᶜ : Set ι) = Nat.card ι := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.Set.sumCompl I)
    have hcount : aJW D = Nat.card ι := by
      simp only [aJW, if_neg h]
    rw [hcount]
    omega
theorem rHx
    (D : ι → Set X) (ajQ : ¬ Pairwise (fun i j => Disjoint (D i) (D j)))
    (p : ι) (I : Set {i : ι // i ≠ p}) :
    aJW (fun i : I => D i.val.val) +
        aJW (fun i : (Iᶜ : Set {i : ι // i ≠ p}) => D i.val.val) + 1 ≤
        aJW D ∧
      aJW (fun i : I => D i.val.val) < aJW D ∧
      aJW (fun i : (Iᶜ : Set {i : ι // i ≠ p}) => D i.val.val) <
        aJW D := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have asY : Nat.card I + Nat.card (Iᶜ : Set {i : ι // i ≠ p}) =
      Nat.card {i : ι // i ≠ p} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl I)
  have blA : Nat.card {i : ι // i ≠ p} = Nat.card ι - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa only [Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun i : ι => i = p))
  have hpos : 0 < Nat.card ι := Nat.card_pos_iff.mpr ⟨⟨p⟩, inferInstance⟩
  have h₀ := kur (fun i : I => D i.val.val)
  have h₁ := kur
    (fun i : (Iᶜ : Set {i : ι // i ≠ p}) => D i.val.val)
  have hcount : aJW D = Nat.card ι := by
    simp only [aJW, if_neg ajQ]
  rw [hcount]
  exact ⟨by omega, by omega, by omega⟩
end Set
namespace Homeomorph
variable {X Y ι : Type*} [Qa X] [Qa Y] [Finite ι]
theorem i34 {s : Set X} {t : Set Y} (e : s ≃ₜ t)
    (D : ι → Set X) (hD : ∀ i, D i ⊆ s) (f : X → Y)
    (hrep : ∀ x : s, (e x : Y) = f x) :
    Set.aJW (fun i => f '' D i) = Set.aJW D := by
  apply Set.i34 D hD f
  intro x hx y hy hxy
  have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
    apply Subtype.ext
    simpa only [hrep] using hxy
  exact congrArg Subtype.val (e.injective hexy)
end Homeomorph
end
section
open Set
namespace Nat
variable {L : Type*} [Fintype L]
theorem acKE {X : Type*}
    (n n₀ n₁ : X → ℕ) (hn : (Function.support n).Finite)
    (h : ∀ x, n₀ x + n₁ x ≤ n x) (j : X) (hj : n₀ j + n₁ j < n j) :
    ∃ h₀ : (Function.support n₀).Finite, ∃ h₁ : (Function.support n₁).Finite,
      (∑ x ∈ h₀.toFinset, n₀ x) + (∑ x ∈ h₁.toFinset, n₁ x) <
          ∑ x ∈ hn.toFinset, n x ∧
        (∑ x ∈ h₀.toFinset, n₀ x) < ∑ x ∈ hn.toFinset, n x ∧
        (∑ x ∈ h₁.toFinset, n₁ x) < ∑ x ∈ hn.toFinset, n x := by
  classical
  have hs₀ : Function.support n₀ ⊆ Function.support n := by
    intro x hx
    change n₀ x ≠ 0 at hx
    change n x ≠ 0
    intro hz
    have hbound := h x
    exact hx (by omega)
  have hs₁ : Function.support n₁ ⊆ Function.support n := by
    intro x hx
    change n₁ x ≠ 0 at hx
    change n x ≠ 0
    intro hz
    have hbound := h x
    exact hx (by omega)
  have h₀ := hn.subset hs₀
  have h₁ := hn.subset hs₁
  have hsum₀ : (∑ x ∈ h₀.toFinset, n₀ x) = ∑ x ∈ hn.toFinset, n₀ x := by
    apply Finset.sum_subset
    · intro x hx
      exact hn.mem_toFinset.mpr (hs₀ (h₀.mem_toFinset.mp hx))
    · intro x _ hx
      by_contra hne
      exact hx (h₀.mem_toFinset.mpr hne)
  have hsum₁ : (∑ x ∈ h₁.toFinset, n₁ x) = ∑ x ∈ hn.toFinset, n₁ x := by
    apply Finset.sum_subset
    · intro x hx
      exact hn.mem_toFinset.mpr (hs₁ (h₁.mem_toFinset.mp hx))
    · intro x _ hx
      by_contra hne
      exact hx (h₁.mem_toFinset.mpr hne)
  have b5h : j ∈ hn.toFinset := by
    apply hn.mem_toFinset.mpr
    change n j ≠ 0
    omega
  have hsum : (∑ x ∈ hn.toFinset, (n₀ x + n₁ x)) < ∑ x ∈ hn.toFinset, n x :=
    Finset.sum_lt_sum (fun x _ => h x) ⟨j, b5h, hj⟩
  rw [Finset.sum_add_distrib, ← hsum₀, ← hsum₁] at hsum
  exact ⟨h₀, h₁, hsum, by omega, by omega⟩
end Nat
end
section
namespace Module.Basis
variable {𝕜 ι E F : Type*} [Qr 𝕜] [CompleteSpace 𝕜]
  [Fintype ι] [Qi ι] [Qd E] [Qh 𝕜 E]
  [Qd F] [Qh 𝕜 F]
noncomputable def fy4 (b : Basis ι 𝕜 E) :
    (E →L[𝕜] F) ≃L[𝕜] (ι → F) :=
  (b.equivFunL.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)).trans
    (ContinuousLinearEquiv.piRing ι)
@[simp] theorem niY (b : Basis ι 𝕜 E)
    (Q : E →L[𝕜] F) (i : ι) : b.fy4 Q i = Q (b i) := by
  change Q (b.equivFunL.symm (Pi.single i 1)) = Q (b i)
  congr 1
  apply b.equivFunL.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext j
  simp only [equivFunL_apply, repr_self_apply, Pi.single_apply, eq_comm]
@[simp] theorem afBO (b : Basis ι 𝕜 E)
    (v : ι → F) (i : ι) : b.fy4.symm v (b i) = v i := by
  rw [← niY]
  exact congrFun (b.fy4.apply_symm_apply v) i
end Module.Basis
end
section
namespace Set
theorem rIj {X : Type*} {s s' b d R Z : Set X}
    (adi : (s ∪ s') ∩ Z = b ∪ R) (hbd : b ⊆ d)
    (q : X) (hqd : q ∈ d) (hdR : d ∩ R ⊆ {q}) :
    (((s ∪ d) ∩ Z) \ d) ∪ (d ∩ {q}) = (R ∩ s) ∪ {q} := by
  ext x
  constructor
  · rintro (⟨⟨hxs | hxd, hxZ⟩, fzc⟩ | hx)
    · have hxR : x ∈ R := (adi.subset ⟨Or.inl hxs, hxZ⟩).resolve_left
        (fun hxb => fzc (hbd hxb))
      exact Or.inl ⟨hxR, hxs⟩
    · exact (fzc hxd).elim
    · exact Or.inr hx.2
  · rintro (hx | hx)
    · by_cases hxd : x ∈ d
      · exact Or.inr ⟨hxd, hdR ⟨hxd, hx.1⟩⟩
      · exact Or.inl ⟨⟨Or.inl hx.2, (adi.symm.subset (Or.inr hx.1)).2⟩, hxd⟩
    · exact Or.inr ⟨(show x = q from hx).symm ▸ hqd, hx⟩
end Set
end
section
open Set Metric
open scoped BigOperators
namespace Finset
variable {ι E : Type*} [Qd E] [Qh ℝ E]
theorem e33 (s : Finset ι) (hs : s.Nonempty) (p : ι → E) :
    s.centroid ℝ p = (s.card : ℝ)⁻¹ • ∑ i ∈ s, p i := by
  rw [centroid_def, affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp only [centroidWeights_apply, smul_sum]
theorem acPc [Qi E] {s t : Finset E}
    (hs : s.Nonempty) (hst : s ⊆ t) {D : ℝ}
    (hdiam : diam (convexHull ℝ (t : Set E)) ≤ D) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤
      ((t \ s).card : ℝ) / (t.card : ℝ) * D := by
  have ht : t.Nonempty := hs.mono hst
  have hsc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  have htc : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  have mVF : ∑ v ∈ s, (v - s.centroid ℝ id) = 0 := by
    rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      s.e33 hs, smul_smul, mul_inv_cancel₀ hsc, one_smul]
    simp only [id_eq, sub_self]
  have hdiff : t.centroid ℝ id - s.centroid ℝ id =
      (t.card : ℝ)⁻¹ • ∑ v ∈ t \ s, (v - s.centroid ℝ id) := by
    have he : ∑ v ∈ t, (v - s.centroid ℝ id) =
        ∑ v ∈ t \ s, (v - s.centroid ℝ id) := by
      rw [← sum_sdiff hst, mVF, add_zero]
    rw [← he, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub, smul_smul, inv_mul_cancel₀ htc, one_smul,
      t.e33 ht]
    rfl
  have hcs : s.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono hst (s.centroid_mem_convexHull hs)
  have hnorm : ∀ v ∈ t \ s, ‖v - s.centroid ℝ id‖ ≤ D := by
    intro v hv
    rw [← dist_eq_norm]
    exact (dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ (mem_sdiff.mp hv).1) hcs).trans hdiam
  calc
    dist (s.centroid ℝ id) (t.centroid ℝ id) =
        ‖t.centroid ℝ id - s.centroid ℝ id‖ := by rw [dist_comm, dist_eq_norm]
    _ = (t.card : ℝ)⁻¹ * ‖∑ v ∈ t \ s, (v - s.centroid ℝ id)‖ := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    _ ≤ (t.card : ℝ)⁻¹ * ∑ v ∈ t \ s, ‖v - s.centroid ℝ id‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (t.card : ℝ)⁻¹ * ∑ _v ∈ t \ s, D :=
      mul_le_mul_of_nonneg_left (sum_le_sum hnorm) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((t \ s).card : ℝ) / (t.card : ℝ) * D := by
      simp only [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      ring
theorem rIP {s t : Finset E}
    (hs : s.Nonempty) (hst : s ⊆ t) {N : ℕ} (htN : t.card ≤ N + 1)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : diam (convexHull ℝ (t : Set E)) ≤ D) :
    dist (s.centroid ℝ id) (t.centroid ℝ id) ≤
      (N : ℝ) / ((N : ℝ) + 1) * D := by
  classical
  have ht : t.Nonempty := hs.mono hst
  have htc : (0 : ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hNc : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
  have hcard : ((t \ s).card : ℝ) = (t.card : ℝ) - (s.card : ℝ) := by
    rw [card_sdiff_of_subset hst, Nat.cast_sub (card_le_card hst)]
  have rIQ : (t.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast htN
  have hratio : ((t \ s).card : ℝ) / (t.card : ℝ) ≤ (N : ℝ) / ((N : ℝ) + 1) := by
    rw [div_le_div_iff₀ htc hNc, hcard]
    nlinarith
  exact (acPc hs hst hdiam).trans (mul_le_mul_of_nonneg_right hratio hD)
end Finset
end
section
open Filter
open scoped Topology NNReal
namespace Homeomorph
theorem acL6 {T X Y : Type*}
    [Qa T] [Qv X] [Qv Y]
    (H : T → X ≃ₜ Y) (hH : Qc (fun p : T × X => H p.1 p.2))
    {K : ℝ≥0} (hK : ∀ t, AntilipschitzWith K (H t)) :
    Qc (fun p : T × Y => (H p.1).symm p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let x : X := (H p.1).symm p.2
  have hc : Qc (fun q : T × Y => (K : ℝ) * dist q.2 (H q.1 x)) :=
    continuous_const.mul (continuous_snd.dist (hH.comp (continuous_fst.prodMk continuous_const)))
  have ht : Tendsto (fun q : T × Y => (K : ℝ) * dist q.2 (H q.1 x)) (𝓝 p) (𝓝 0) := by
    simpa [x] using hc.continuousAt.tendsto (x := p)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) ?_ ht
  intro q
  simpa only [Homeomorph.apply_symm_apply] using (hK q.1).le_mul_dist ((H q.1).symm q.2) x
end Homeomorph
end
section
open Set Metric
namespace NormedSpace
variable {E : Type*} [Qd E] [Qh ℝ E]
noncomputable def aU7 (x : E) : E :=
  (2 / (1 + max 1 ‖x‖)) • x
noncomputable def eE0 (y : E) : E :=
  (2 - max 1 ‖y‖)⁻¹ • y
theorem fwH {x : E} (hx : ‖x‖ ≤ 1) :
    aU7 x = x := by
  norm_num [aU7, max_eq_left hx]
theorem gZ8 {x : E} (hx : 1 ≤ ‖x‖) :
    aU7 x = (2 / (1 + ‖x‖)) • x := by
  rw [aU7, max_eq_right hx]
theorem rHC {y : E} (hy : ‖y‖ ≤ 1) :
    eE0 y = y := by
  norm_num [eE0, max_eq_left hy]
theorem njI {y : E} (hy : 1 ≤ ‖y‖) :
    eE0 y = (2 - ‖y‖)⁻¹ • y := by
  rw [eE0, max_eq_right hy]
theorem rGj (x : E) : ‖aU7 x‖ < 2 := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [fwH hx]
    linarith
  · have hd : 0 < 1 + ‖x‖ := by positivity
    rw [gZ8 (le_of_not_ge hx), norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hd)]
    have he : (2 / (1 + ‖x‖)) * ‖x‖ = (2 * ‖x‖) / (1 + ‖x‖) := by ring
    rw [he]
    exact (div_lt_iff₀ hd).mpr (by linarith)
private theorem acMg (x : E) :
    eE0 (aU7 x) = x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [fwH hx, rHC hx]
  · have hr : 1 ≤ ‖x‖ := le_of_not_ge hx
    have hd : 0 < 1 + ‖x‖ := by positivity
    have hn : ‖aU7 x‖ = (2 / (1 + ‖x‖)) * ‖x‖ := by
      rw [gZ8 hr, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (by norm_num) hd)]
    have hr' : 1 ≤ ‖aU7 x‖ := by
      rw [hn]
      have he : (2 / (1 + ‖x‖)) * ‖x‖ = (2 * ‖x‖) / (1 + ‖x‖) := by ring
      rw [he]
      exact (le_div_iff₀ hd).mpr (by linarith)
    rw [njI hr', hn, gZ8 hr, smul_smul]
    have he : (2 - (2 / (1 + ‖x‖)) * ‖x‖)⁻¹ * (2 / (1 + ‖x‖)) = 1 := by
      have hd' : 2 - (2 / (1 + ‖x‖)) * ‖x‖ = 2 / (1 + ‖x‖) := by
        field_simp
        ring
      rw [hd', inv_mul_cancel₀ (div_ne_zero (by norm_num) hd.ne')]
    rw [he, one_smul]
private theorem acMh {y : E} (hy : ‖y‖ < 2) :
    aU7 (eE0 y) = y := by
  by_cases hy1 : ‖y‖ ≤ 1
  · rw [rHC hy1, fwH hy1]
  · have hr : 1 ≤ ‖y‖ := le_of_not_ge hy1
    have hd : 0 < 2 - ‖y‖ := sub_pos.mpr hy
    have hn : ‖eE0 y‖ = ‖y‖ / (2 - ‖y‖) := by
      rw [njI hr, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
    have hr' : 1 ≤ ‖eE0 y‖ := by
      rw [hn]
      exact (le_div_iff₀ hd).mpr (by linarith)
    rw [gZ8 hr', hn, njI hr, smul_smul]
    have he : (2 / (1 + ‖y‖ / (2 - ‖y‖))) * (2 - ‖y‖)⁻¹ = 1 := by
      have hd' : 1 + ‖y‖ / (2 - ‖y‖) = 2 / (2 - ‖y‖) := by
        field_simp
        ring
      rw [hd']
      field_simp
    rw [he, one_smul]
theorem acMi : Qc (aU7 : E → E) := by
  change Qc (fun x : E => (2 / (1 + max 1 ‖x‖)) • x)
  apply Continuous.smul _ continuous_id
  apply Continuous.div continuous_const
    (continuous_const.add (continuous_const.max continuous_norm))
  intro x
  change 1 + max 1 ‖x‖ ≠ 0
  have h := le_max_left (1 : ℝ) ‖x‖
  linarith
theorem acMj : Qe (eE0 : E → E) (ball 0 2) := by
  apply ContinuousOn.smul _ continuousOn_id
  apply ContinuousOn.inv₀
    (continuousOn_const.sub (continuous_const.max continuous_norm).continuousOn)
  intro y hy
  have hnorm : ‖y‖ < 2 := mem_ball_zero_iff.mp hy
  exact (sub_pos.mpr (max_lt (by norm_num) hnorm)).ne'
end NormedSpace
namespace OpenPartialHomeomorph
variable {E : Type*} [Qd E] [Qh ℝ E]
noncomputable def aU7 : Qf E E where
  toFun := NormedSpace.aU7
  invFun := NormedSpace.eE0
  source := univ
  target := ball 0 2
  map_source' x _ := mem_ball_zero_iff.mpr (NormedSpace.rGj x)
  map_target' _ _ := mem_univ _
  left_inv' x _ := NormedSpace.acMg x
  right_inv' _ hy := NormedSpace.acMh (mem_ball_zero_iff.mp hy)
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := NormedSpace.acMi.continuousOn
  continuousOn_invFun := NormedSpace.acMj
end OpenPartialHomeomorph
end
section
private theorem acLT {m n : ℕ} (h : m = n) (i : Fin m) :
    finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
  subst n
  rfl
theorem Fin.rHo {N : ℕ} (a b : Fin (N + 4))
    (hab : a ≠ b) (hba : b ≠ finRotate (N + 4) a)
    (hab' : a ≠ finRotate (N + 4) b) :
    ∃ (m n : ℕ) (e : Fin ((m + 2) + (n + 2)) ≃ Fin (N + 4)),
      m + 3 < N + 4 ∧ n + 3 < N + 4 ∧
      (∀ i, e (finRotate _ i) = finRotate _ (e i)) ∧
      e ((0 : Fin (m + 2)).castAdd (n + 2)) = a ∧
      e (Fin.natAdd (m + 2) (0 : Fin (n + 2))) = b := by
  let k := b - a
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hab.symm
  have hk1 : k ≠ 1 := by
    intro h
    apply hba
    rw [finRotate_apply]
    simpa only [add_comm] using (sub_eq_iff_eq_add.mp h)
  have nfI : k + 1 ≠ 0 := by
    intro h
    apply hab'
    rw [finRotate_apply]
    have heq : b + 1 = (k + 1) + a := by dsimp [k]; abel
    rw [h, zero_add] at heq
    exact heq.symm
  have gmz : 2 ≤ k.val := by
    have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    have h1 : k.val ≠ 1 := by
      intro h
      apply hk1
      apply Fin.ext
      simpa only [Fin.val_one] using h
    omega
  have kK7 : k.val + 2 ≤ N + 4 := by
    by_contra h
    apply nfI
    apply Fin.ext
    change (k.val + 1 % (N + 4)) % (N + 4) = 0
    rw [Nat.mod_eq_of_lt (by omega : 1 < N + 4)]
    have heq : k.val + 1 = N + 4 := by have := k.isLt; omega
    rw [heq, Nat.mod_self]
  let m := k.val - 2
  let n := N + 4 - k.val - 2
  have hm : m + 2 = k.val := by dsimp [m]; omega
  have hsize : (m + 2) + (n + 2) = N + 4 := by dsimp [m, n]; omega
  let e := (finCongr hsize).trans (finCycle a)
  refine ⟨m, n, e, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [m]
    omega
  · dsimp [n]
    omega
  · intro i
    change finCycle a (finCongr hsize (finRotate _ i)) =
      finRotate _ (finCycle a (finCongr hsize i))
    rw [acLT]
    simp only [finCycle_apply, finRotate_apply]
    ac_rfl
  · change finCongr hsize ((0 : Fin (m + 2)).castAdd (n + 2)) + a = a
    have hz : finCongr hsize ((0 : Fin (m + 2)).castAdd (n + 2)) = 0 := by
      apply Fin.ext
      rfl
    rw [hz, zero_add]
  · change finCongr hsize (Fin.natAdd (m + 2) (0 : Fin (n + 2))) + a = b
    have heq : finCongr hsize (Fin.natAdd (m + 2) (0 : Fin (n + 2))) = k := by
      apply Fin.ext
      change m + 2 + 0 = k.val
      omega
    rw [heq]
    exact sub_add_cancel b a
end
section
open scoped BigOperators
namespace Fin
variable {E G : Type*} [AddCommMonoid G] {m n : ℕ}
def ekt (w : E → E → G) (v : Fin n → E) : G :=
  ∑ i, w (v i) (v (finRotate n i))
private theorem acNz {n : ℕ} (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem rH6 (w : E → E → G) (u : Fin (n + 1) → E) (z : E) :
    ekt w (snoc u z) =
      (∑ i, w (u i) (snoc (α := fun _ => E) u z i.succ)) + w z (u 0) := by
  unfold ekt
  rw [sum_univ_castSucc]
  simp only [acNz, snoc_castSucc, finRotate_last, snoc_last, snoc_apply_zero]
theorem kuD (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (m + 1)) :
    append u v (finRotate ((m + 1) + (n + 1)) (i.castAdd (n + 1))) =
      snoc (α := fun _ => E) u (v 0) i.succ := by
  have alH (j : Fin (m + 1)) :
      finRotate ((m + 1) + (n + 1)) (j.castAdd (n + 1)) =
        ⟨j.val + 1, by omega⟩ :=
    finRotate_of_lt     (n := (m + 1) + n) (show j.val < (m + 1) + n by omega)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [alH]
    change append u v (Fin.natAdd (m + 1) 0) =
      snoc (α := fun _ => E) u (v 0) (Fin.last (m + 1))
    rw [append_right, snoc_last]
  · rw [alH]
    change append u v (j.succ.castAdd (n + 1)) =
      snoc (α := fun _ => E) u (v 0) j.succ.castSucc
    rw [append_left, snoc_castSucc]
theorem kuE (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (i : Fin (n + 1)) :
    append u v (finRotate ((m + 1) + (n + 1)) (Fin.natAdd (m + 1) i)) =
      snoc (α := fun _ => E) v (u 0) i.succ := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.natAdd_last]
    change append u v (finRotate (((m + 1) + n) + 1) (Fin.last ((m + 1) + n))) =
      snoc (α := fun _ => E) v (u 0) (Fin.last (n + 1))
    rw [finRotate_last]
    change append u v ((0 : Fin (m + 1)).castAdd (n + 1)) =
      snoc (α := fun _ => E) v (u 0) (Fin.last (n + 1))
    rw [append_left, snoc_last]
  · have alH : finRotate ((m + 1) + (n + 1)) (Fin.natAdd (m + 1) j.castSucc) =
        Fin.natAdd (m + 1) j.succ :=
      finRotate_of_lt (Nat.add_lt_add_left j.isLt (m + 1))
    rw [alH]
    change append u v (Fin.natAdd (m + 1) j.succ) =
      snoc (α := fun _ => E) v (u 0) j.succ.castSucc
    rw [append_right, snoc_castSucc]
theorem rHY (w : E → E → G)
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E) :
    ekt w (append u v) =
      (∑ i, w (u i) (snoc (α := fun _ => E) u (v 0) i.succ)) +
        ∑ i, w (v i) (snoc (α := fun _ => E) v (u 0) i.succ) := by
  unfold ekt
  rw [sum_univ_add]
  simp only [append_left, append_right, kuD, kuE]
theorem acNA (w : E → E → G)
    (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hcancel : w (u 0) (v 0) + w (v 0) (u 0) = 0) :
    ekt w (append u v) =
      ekt w (snoc u (v 0)) + ekt w (snoc v (u 0)) := by
  rw [rHY, rH6, rH6,
    add_add_add_comm, add_comm (w (v 0) (u 0)), hcancel, add_zero]
end Fin
end
section
theorem Fin.acKs {N : ℕ} (a b : Fin (N + 3)) (hab : a ≠ b) :
    ∃ (m n : ℕ) (e : Fin ((m + 1) + (n + 1)) ≃ Fin (N + 3)),
      (∀ i, e (finRotate _ i) = finRotate _ (e i)) ∧
      e ((0 : Fin (m + 1)).castAdd (n + 1)) = a ∧
      e (Fin.natAdd (m + 1) (0 : Fin (n + 1))) = b := by
  let k := b - a
  have hk0 : k ≠ 0 := sub_ne_zero.mpr hab.symm
  have gmz : 1 ≤ k.val := by
    have h0 : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
    omega
  let m := k.val - 1
  let n := N + 3 - k.val - 1
  have hm : m + 1 = k.val := by dsimp [m]; omega
  have hsize : (m + 1) + (n + 1) = N + 3 := by
    have := k.isLt
    dsimp [m, n]
    omega
  let e := (finCongr hsize).trans (finCycle a)
  refine ⟨m, n, e, ?_, ?_, ?_⟩
  · intro i
    change finCycle a (finCongr hsize (finRotate _ i)) =
      finRotate _ (finCycle a (finCongr hsize i))
    have alH {r s : ℕ} (h : r = s) (j : Fin r) :
        finCongr h (finRotate r j) = finRotate s (finCongr h j) := by
      subst s
      rfl
    rw [alH]
    simp only [finCycle_apply, finRotate_apply]
    ac_rfl
  · change finCongr hsize ((0 : Fin (m + 1)).castAdd (n + 1)) + a = a
    have hz : finCongr hsize ((0 : Fin (m + 1)).castAdd (n + 1)) = 0 := by
      apply Fin.ext
      rfl
    rw [hz, zero_add]
  · change finCongr hsize (Fin.natAdd (m + 1) (0 : Fin (n + 1))) + a = b
    have heq : finCongr hsize (Fin.natAdd (m + 1) (0 : Fin (n + 1))) = k := by
      apply Fin.ext
      change m + 1 + 0 = k.val
      omega
    rw [heq]
    exact sub_add_cancel b a
end
section
open Set
namespace Homeomorph
variable {X : Type*} [Qa X] {U K : Set X}
theorem acN6 (e : U ≃ₜ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) :
    ∀ x : U, (x : X) ∉ K → e.symm x = x := by
  intro x hx
  apply e.injective
  rw [e.apply_symm_apply, he x hx]
private theorem rIo (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) :
    letI := Classical.propDecidable
    Qc (Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U) : X → X) := by
  classical
  let f : X → X := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
  have hfU : Qe f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl U) x.property
  have hfK : EqOn f id Kᶜ := by
    intro x hx
    by_cases hxU : x ∈ U
    · simpa [f, Equiv.Perm.extendDomain_apply_subtype _ _ hxU] using
        congrArg Subtype.val (he ⟨x, hxU⟩ hx)
    · simp [f, Equiv.Perm.extendDomain_apply_not_subtype _ _ hxU]
  have hcover : U ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  have hf := hfU.union_of_isOpen (continuous_id.continuousOn.congr hfK) hU hK.isOpen_compl
  rw [hcover] at hf
  exact continuousOn_univ.mp hf
noncomputable def nkc (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) : X ≃ₜ X := by
  classical
  exact
    { toEquiv := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
      continuous_toFun := rIo e hU hK hKU he
      continuous_invFun := rIo e.symm hU hK hKU (e.acN6 he) }
theorem rIp (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∈ U) :
    e.nkc hU hK hKU he x = (e ⟨x, hx⟩ : X) := by
  classical
  exact Equiv.Perm.extendDomain_apply_subtype _ _ hx
theorem acN7 (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (he : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∉ K) :
    e.nkc hU hK hKU he x = x := by
  classical
  by_cases hxU : x ∈ U
  · rw [e.rIp hU hK hKU he hxU]
    exact congrArg Subtype.val (he ⟨x, hxU⟩ hx)
  · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxU
end Homeomorph
end
section
open Set
variable {E : Type*} [Qd E] [Qh ℝ E]
theorem rIg {a b c d : E}
    (hleft : IsExtreme ℝ (segment ℝ a b) (segment ℝ a b ∩ segment ℝ c d))
    (hright : IsExtreme ℝ (segment ℝ c d) (segment ℝ a b ∩ segment ℝ c d)) :
    segment ℝ a b ∩ segment ℝ c d ⊆
      convexHull ℝ (({a, b} : Set E) ∩ {c, d}) := by
  have hext : (segment ℝ a b ∩ segment ℝ c d).extremePoints ℝ ⊆
      ({a, b} : Set E) ∩ {c, d} := by
    intro x hx
    constructor
    · apply extremePoints_convexHull_subset (𝕜 := ℝ)
      rw [convexHull_pair]
      exact hleft.extremePoints_subset_extremePoints hx
    · apply extremePoints_convexHull_subset (𝕜 := ℝ)
      rw [convexHull_pair]
      exact hright.extremePoints_subset_extremePoints hx
  have hab : Qg (segment ℝ a b) := by
    rw [← convexHull_pair]
    exact ((finite_singleton b).insert a).isCompact_convexHull ℝ
  have hcd : Qg (segment ℝ c d) := by
    rw [← convexHull_pair]
    exact ((finite_singleton d).insert c).isCompact_convexHull ℝ
  have hcomp : Qg (segment ℝ a b ∩ segment ℝ c d) := hab.inter_right hcd.isClosed
  have hconv := (convex_segment (𝕜 := ℝ) a b).inter (convex_segment c d)
  have hclosed := (((finite_singleton b).insert a).inter_of_left {c, d}).isClosed_convexHull ℝ
  calc
    segment ℝ a b ∩ segment ℝ c d =
        closure (convexHull ℝ ((segment ℝ a b ∩ segment ℝ c d).extremePoints ℝ)) :=
      (closure_convexHull_extremePoints hcomp hconv).symm
    _ ⊆ closure (convexHull ℝ (({a, b} : Set E) ∩ {c, d})) :=
      closure_mono (convexHull_mono hext)
    _ = _ := hclosed.closure_eq
end
section
open Set
namespace Submodule
set_option maxHeartbeats 800000 in
theorem acJg
    {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (hdim : 2 < Module.finrank ℝ E) (a b : ι → E) :
    ∃ y : E, y ≠ 0 ∧ ∀ i, y ∉ span ℝ ({a i, b i} : Set E) := by
  classical
  have kZ (x z : E) : span ℝ ({x, z} : Set E) ≠ ⊤ := by
    have acJh : Module.finrank ℝ (span ℝ ({x, z} : Set E)) ≤ 2 := by
      have hcard := finrank_span_finset_le_card (R := ℝ) ({x, z} : Finset E)
      simp only [Finset.coe_pair] at hcard
      exact hcard.trans Finset.card_le_two
    intro heq
    rw [heq, finrank_top] at acJh
    omega
  let S : Option ι → Submodule ℝ E := fun i =>
    match i with
    | none => span ℝ ({0, 0} : Set E)
    | some j => span ℝ ({a j, b j} : Set E)
  obtain ⟨y, hy⟩ := exists_forall_notMem_of_forall_ne_top S (fun i => by
    cases i with
    | none => exact kZ 0 0
    | some j => exact kZ (a j) (b j))
  refine ⟨y, ?_, fun i => hy (some i)⟩
  intro hy0
  apply hy none
  rw [hy0]
  exact (S none).zero_mem
end Submodule
theorem rF7
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b y : E} (u6 : (0 : E) ∉ segment ℝ a b)
    (hy : y ∉ Submodule.span ℝ ({a, b} : Set E)) :
    (0 : E) ∉ convexHull ℝ ({y, a, b} : Set E) := by
  intro hzero
  rw [← convexJoin_singleton_segment] at hzero
  obtain ⟨z, hz, x, hx, acW⟩ := mem_convexJoin.mp hzero
  have hzy : z = y := mem_singleton_iff.mp hz
  subst z
  obtain ⟨s, t, _, _, hst, heq⟩ := acW
  by_cases hs : s = 0
  · have ht : t = 1 := by simpa [hs] using hst
    have hx0 : x = 0 := by simpa [hs, ht] using heq
    exact u6 (hx0 ▸ hx)
  · let S := Submodule.span ℝ ({a, b} : Set E)
    have hxS : x ∈ S := S.convex.segment_subset
      (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp)) hx
    have hsy : s • y = 0 - t • x := by
      rw [eq_sub_iff_add_eq]
      exact heq
    have hsyS : s • y ∈ S := by
      rw [hsy]
      exact S.sub_mem S.zero_mem (S.smul_mem t hxS)
    exact hy ((S.smul_mem_iff hs).mp hsyS)
end
section
open Set
namespace Finset
theorem iUL {α : Type*} [Qu α]
    (T : Finset α) {l u : α} (hlu : l < u) (hT : (T : Set α) ⊆ Set.Icc l u)
    (hl : l ∈ T) (hu : u ∈ T) :
    ∃ (n : ℕ) (t : Fin (n + 2) → α), StrictMono t ∧ t 0 = l ∧
      t (Fin.last (n + 1)) = u ∧ Set.range t = T ∧
      ∀ i : Fin (n + 1), Disjoint (Set.Ioo (t i.castSucc) (t i.succ)) (T : Set α) := by
  classical
  have hcard : 2 ≤ T.card := by
    have hpair : ({l, u} : Finset α) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hl
      · exact Finset.mem_singleton.mp hx ▸ hu
    have h := Finset.card_le_card hpair
    simpa [hlu.ne] using h
  obtain ⟨n, hn⟩ : ∃ n, T.card = n + 2 := ⟨T.card - 2, by omega⟩
  let t := T.orderEmbOfFin hn
  have hmono : StrictMono t := t.strictMono
  have hrange : Set.range t = T := T.range_orderEmbOfFin hn
  have hmem (i : Fin (n + 2)) : t i ∈ T := T.orderEmbOfFin_mem hn i
  have fO : t 0 = l := by
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show l ∈ (T : Set α) from hl)
    exact le_antisymm (hi ▸ hmono.monotone (Fin.zero_le i)) (hT (hmem 0)).1
  have hlast : t (Fin.last (n + 1)) = u := by
    obtain ⟨i, hi⟩ := hrange.symm ▸ (show u ∈ (T : Set α) from hu)
    exact le_antisymm (hT (hmem _)).2 (hi ▸ hmono.monotone (Fin.le_last i))
  refine ⟨n, t, hmono, fO, hlast, hrange, fun i => Set.disjoint_left.mpr ?_⟩
  intro x hx hxT
  obtain ⟨j, rfl⟩ := hrange.symm ▸ hxT
  have hleft := hmono.lt_iff_lt.mp hx.1
  have hright := hmono.lt_iff_lt.mp hx.2
  have aaqy : i.val < j.val := hleft
  have qNr : j.val < i.val + 1 := hright
  omega
end Finset
theorem Monotone.bpv {α : Type*} [Qu α]
    {n : ℕ} {t : Fin (n + 2) → α} (ht : Monotone t) {x : α}
    (hx : x ∈ _root_.Set.Icc (t 0) (t (Fin.last (n + 1)))) :
    ∃ j : Fin (n + 1), x ∈ _root_.Set.Icc (t j.castSucc) (t j.succ) := by
  classical
  let H : Finset (Fin (n + 2)) := Finset.univ.filter fun i => t i ≤ x
  have hH : H.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
  let i := H.max' hH
  have hi : t i ≤ x := (Finset.mem_filter.mp (H.max'_mem hH)).2
  by_cases c0s : i = Fin.last (n + 1)
  · refine ⟨Fin.last n, ?_, hx.2⟩
    exact (ht (Fin.le_last _)).trans (c0s ▸ hi)
  · obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last c0s
    refine ⟨j, hj ▸ hi, ?_⟩
    by_contra h
    have hmem : j.succ ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge h⟩
    have hle : j.succ ≤ i := Finset.le_max' H _ hmem
    have hi' : i = j.castSucc := hj.symm
    rw [hi'] at hle
    exact (not_le_of_gt Fin.castSucc_lt_succ) hle
theorem StrictMono.mXP {α : Type*} [Qu α]
    {n : ℕ} {t : Fin (n + 2) → α} (ht : StrictMono t)
    {j k : Fin (n + 1)} (hjk : j ≠ k) {x : α}
    (hj : x ∈ Icc (t j.castSucc) (t j.succ))
    (hk : x ∈ Icc (t k.castSucc) (t k.succ)) :
    (x = t j.castSucc ∨ x = t j.succ) ∧ (x = t k.castSucc ∨ x = t k.succ) := by
  have aj4 {a b : Fin (n + 1)} (hab : a < b)
      (ha : x ∈ Icc (t a.castSucc) (t a.succ))
      (hb : x ∈ Icc (t b.castSucc) (t b.succ)) : x = t a.succ ∧ x = t b.castSucc := by
    have hab' : a.succ ≤ b.castSucc := by
      change a.val + 1 ≤ b.val
      exact Nat.succ_le_of_lt hab
    have hle := ht.monotone hab'
    exact ⟨le_antisymm ha.2 (hle.trans hb.1), le_antisymm (ha.2.trans hle) hb.1⟩
  rcases lt_or_gt_of_ne hjk with h | h
  · obtain ⟨h1, h2⟩ := aj4 h hj hk
    exact ⟨Or.inr h1, Or.inl h2⟩
  · obtain ⟨h1, h2⟩ := aj4 h hk hj
    exact ⟨Or.inl h2, Or.inr h1⟩
end
section
open Set
namespace SimpleGraph
variable {V : Type*} [Finite V]
theorem acKy (G : Qw V) (a : V) :
    ∃ (b : V) (p : G.Walk a b), p.IsPath ∧
      ∀ (c : V) (r : G.Walk a c), r.IsPath → r.length ≤ p.length := by
  classical
  let := Fintype.ofFinite G.edgeSet
  let s : Set ℕ := {n | ∃ (b : V) (p : G.Walk a b), p.IsPath ∧ p.length = n}
  have hs : s.Finite := (finite_le_nat G.edgeFinset.card).subset
    (fun _ ⟨_, _, hp, hn⟩ => hn ▸ hp.isTrail.length_le_card_edgeFinset)
  obtain ⟨_, ⟨⟨b, p, hp, rfl⟩, hmax⟩⟩ :=
    hs.exists_maximal ⟨0, a, Walk.nil, by simp⟩
  refine ⟨b, p, hp, ?_⟩
  intro c r hr
  have h := hmax (show r.length ∈ s from ⟨c, r, hr, rfl⟩)
  omega
theorem acKz (G : Qw V) (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2) {a : V}
    (ha : (G.neighborSet a).ncard = 1) :
    ∃ (b : V) (p : G.Walk a b), p.IsPath ∧ ¬p.Nil ∧
      (∀ v, v ∈ p.support) ∧ ∀ v w, G.Adj v w ↔ p.toSubgraph.Adj v w := by
  classical
  obtain ⟨b, p, hp, hmax⟩ := G.acKy a
  obtain ⟨z, hz⟩ := ncard_eq_one.mp ha
  have haz : G.Adj a z := hz.symm.subset (mem_singleton z)
  have hpos : 0 < p.length := by
    have h := hmax z haz.toWalk (Walk.IsPath.of_adj haz)
    have : 1 ≤ p.length := by simpa using h
    omega
  have hnil : ¬p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
  have hstart : p.toSubgraph.neighborSet a = G.neighborSet a := by
    apply eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset a)
    rw [hp.neighborSet_toSubgraph_startpoint hnil, ncard_singleton, ha]
  have dAF (i : ℕ) (hi : i ≠ 0) (hil : i < p.length) :
      p.toSubgraph.neighborSet (p.getVert i) = G.neighborSet (p.getVert i) := by
    apply eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset _)
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi hil]
    exact hdegree _
  have j6 (w : V) (hw : G.Adj b w) : w ∈ p.support := by
    by_contra hwp
    have h := hmax w (p.concat hw) (hp.concat hwp hw)
    simp only [Walk.length_concat] at h
    omega
  have hclosed (v w : V) (hv : v ∈ p.support) (hvw : G.Adj v w) :
      w ∈ p.support := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    by_cases hi0 : i = 0
    · have hwa : G.Adj a w := by simpa only [hi0, Walk.getVert_zero] using hvw
      exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert
        (show p.toSubgraph.Adj a w from hstart.symm.subset hwa).symm)
    by_cases hil : i = p.length
    · exact j6 w (by simpa only [hil, Walk.getVert_length] using hvw)
    have acKA : p.toSubgraph.Adj (p.getVert i) w :=
      (dAF i hi0 (by omega)).symm.subset hvw
    exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert acKA.symm)
  have hall (v : V) : v ∈ p.support := by
    have hreach := (G.reachable_iff_reflTransGen a v).mp (hconn a v)
    induction hreach with
    | refl => exact p.start_mem_support
    | tail _ h ih => exact hclosed _ _ ih h
  have rGQ (v w : V) (hv : v ≠ b) (hvw : G.Adj v w) :
      p.toSubgraph.Adj v w := by
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    by_cases hi0 : i = 0
    · simpa only [hi0, Walk.getVert_zero] using
        (show p.toSubgraph.Adj a w from hstart.symm.subset
          (show G.Adj a w by simpa only [hi0, Walk.getVert_zero] using hvw))
    have hil : i < p.length := by
      by_contra h
      exact hv (by rw [show i = p.length by omega, Walk.getVert_length])
    exact (dAF i hi0 hil).symm.subset hvw
  refine ⟨b, p, hp, hnil, hall, ?_⟩
  intro v w
  constructor
  · intro hvw
    by_cases hv : v = b
    · subst v
      exact (rGQ w b hvw.ne.symm hvw.symm).symm
    · exact rGQ v w hv hvw
  · exact p.toSubgraph.adj_sub
omit [Finite V] in
theorem Walk.IsPath.acKB {G : Qw V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hnil : ¬p.Nil)
    (hall : ∀ v, v ∈ p.support)
    (hadj : ∀ v w, G.Adj v w ↔ p.toSubgraph.Adj v w) (v : V) :
    (G.neighborSet v).ncard = 1 ↔ v = a ∨ v = b := by
  have hset (w : V) : G.neighborSet w = p.toSubgraph.neighborSet w :=
    Set.ext (fun z => hadj w z)
  constructor
  · intro hv
    by_contra h
    push Not at h
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    have hi0 : i ≠ 0 := by
      intro hi0
      exact h.1 (by rw [hi0, Walk.getVert_zero])
    have hil : i < p.length := by
      by_contra hil
      exact h.2 (by rw [show i = p.length by omega, Walk.getVert_length])
    rw [hset, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hil] at hv
    omega
  · rintro (rfl | rfl)
    · rw [hset, hp.neighborSet_toSubgraph_startpoint hnil, ncard_singleton]
    · rw [hset, hp.neighborSet_toSubgraph_endpoint hnil, ncard_singleton]
theorem qQi
    (G : Qw V) (hconn : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard ≤ 2) {a : V}
    (ha : (G.neighborSet a).ncard = 1) :
    ∃ (n : ℕ) (e : Fin (n + 2) ≃ V), e 0 = a ∧ (∀ v w,
      G.Adj v w ↔ ∃ i : Fin (n + 1),
        (e i.castSucc = v ∧ e i.succ = w) ∨
        (e i.castSucc = w ∧ e i.succ = v)) ∧
      ∀ v, (G.neighborSet v).ncard = 1 ↔ v = e 0 ∨ v = e (Fin.last (n + 1)) := by
  obtain ⟨b, p, hp, hnil, hall, hadj⟩ :=
    G.acKz hconn hdegree ha
  let n := p.length - 1
  have uj : n + 1 = p.length :=
    Nat.sub_add_cancel (Walk.not_nil_iff_lt_length.mp hnil)
  let f : Fin (n + 2) → V := fun i => p.getVert i.val
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn (by change i.val ≤ p.length; omega)
      (by change j.val ≤ p.length; omega) h
  have hfs : Function.Surjective f := by
    intro v
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp (hall v)
    exact ⟨⟨i, by omega⟩, hi⟩
  let e : Fin (n + 2) ≃ V := Equiv.ofBijective f ⟨hfi, hfs⟩
  refine ⟨n, e, p.getVert_zero, ?_, ?_⟩
  · intro v w
    rw [hadj v w, p.toSubgraph_adj_iff]
    constructor
    · rintro ⟨i, hi, hil⟩
      exact ⟨⟨i, by omega⟩, Sym2.eq_iff.mp hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨i.val, Sym2.eq_iff.mpr hi, by omega⟩
  · intro v
    change (G.neighborSet v).ncard = 1 ↔
      v = p.getVert 0 ∨ v = p.getVert (n + 1)
    rw [uj, Walk.getVert_zero, Walk.getVert_length]
    exact hp.acKB hnil hall hadj v
end SimpleGraph
end
section
open Set
theorem Set.Finite.nkh
    {s : Set (ℝ × ℝ)} (hs : s.Finite) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), InjOn (fun x => (e x).1) s := by
  let slope : (ℝ × ℝ) × (ℝ × ℝ) → ℝ :=
    fun p => (p.2.1 - p.1.1) / (p.1.2 - p.2.2)
  obtain ⟨t, ht⟩ := ((hs.prod hs).image slope).exists_notMem
  let swap := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  let skew := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd
    (ContinuousLinearEquiv.refl ℝ ℝ) (t • ContinuousLinearMap.id ℝ ℝ)
  let e := (swap.trans skew).trans swap
  have he (q : ℝ × ℝ) : (e q).1 = q.1 + t * q.2 := rfl
  refine ⟨e, ?_⟩
  intro x hx y hy hxy
  change (e x).1 = (e y).1 at hxy
  rw [he, he] at hxy
  by_cases h : x.2 = y.2
  · apply Prod.ext _ h
    rw [h] at hxy
    exact add_right_cancel hxy
  · exfalso
    apply ht
    refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
    change (y.1 - x.1) / (x.2 - y.2) = t
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    nlinarith [hxy]
end
section
open Set
variable {E K F : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qa K] [CompactSpace K] [T2Space K]
  [Qa F]
theorem IsZLattice.acO9 (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : K × E → F) (hf : Qc f)
    (aDY : ∀ k x z, z ∈ L → f (k, x + z) = f (k, x)) :
    Qg (range f) := by
  let g : C(E, C(K, F)) :=
    (⟨fun p : E × K => f (p.2, p.1), hf.comp continuous_swap⟩ : C(E × K, F)).curry
  have hg : Qg (range g) :=
    IsZLattice.isCompact_range_of_periodic L g g.continuous fun x z hz => by
      ext k
      exact aDY k x z hz
  have hcompact := (hg.prod (isCompact_univ : Qg (univ : Set K))).image
    (continuous_eval : Qc (fun p : C(K, F) × K => p.1 p.2))
  have himage : (fun p : C(K, F) × K => p.1 p.2) '' (range g ×ˢ univ) = range f := by
    ext y
    constructor
    · rintro ⟨⟨a, k⟩, ⟨⟨x, rfl⟩, _⟩, rfl⟩
      exact ⟨(k, x), rfl⟩
    · rintro ⟨⟨k, x⟩, rfl⟩
      exact ⟨(g x, k), ⟨⟨x, rfl⟩, mem_univ k⟩, rfl⟩
  rwa [himage] at hcompact
theorem IsZLattice.acPa (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (f : K × E → E) (hf : Qc f)
    (hequiv : ∀ k x z, z ∈ L → f (k, x + z) = f (k, x) + z) :
    ∃ C > 0, ∀ k x, ‖f (k, x) - x‖ ≤ C := by
  have hc : Qg (range (fun p : K × E => f p - p.2)) :=
    IsZLattice.acO9 L _ (hf.sub continuous_snd) fun k x z hz => by
      rw [hequiv k x z hz, add_sub_add_right_eq_sub]
  obtain ⟨C, hC, hbound⟩ := hc.isBounded.exists_pos_norm_le
  exact ⟨C, hC, fun k x => hbound _ ⟨(k, x), rfl⟩⟩
end
section
open Set Topology
variable {X : Type*} [Qa X]
def Set.fy8 (A : Set X) : Prop :=
  ∀ a ∈ A, ∃ U L R : Set X, IsOpen U ∧ a ∈ U ∧
    IsPreconnected L ∧ IsPreconnected R ∧ U \ A = L ∪ R ∧
    A ∩ U ⊆ closure L ∧ A ∩ U ⊆ closure R
theorem IsPreconnected.rH4
    {A S : Set X} {x : X} (hS : IsPreconnected S) (hSA : S ⊆ A)
    (hinter : (S ∩ _root_.connectedComponentIn A x).Nonempty) :
    S ⊆ _root_.connectedComponentIn A x := by
  obtain ⟨y, hyS, hyC⟩ := hinter
  rw [connectedComponentIn_eq hyC]
  exact hS.subset_connectedComponentIn hyS hSA
variable [Qo X]
theorem IsClosed.gbx {A : Set X}
    (hA : IsClosed A) (x : X) : frontier (connectedComponentIn Aᶜ x) ⊆ A := by
  intro q hq
  by_contra hqa
  have hC : IsOpen (connectedComponentIn Aᶜ x) := hA.isOpen_compl.connectedComponentIn
  have hD : IsOpen (connectedComponentIn Aᶜ q) := hA.isOpen_compl.connectedComponentIn
  obtain ⟨y, hyD, hyC⟩ := mem_closure_iff.mp hq.1 _ hD (mem_connectedComponentIn hqa)
  have heq : connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ q :=
    (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyD).symm
  exact hq.2 (by rw [hC.interior_eq, heq]; exact mem_connectedComponentIn hqa)
omit [Qo X] in
theorem Set.fy8.acNx
    {A : Set X} (ao6 : A.fy8) (x : X) :
    IsOpen {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} := by
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  obtain ⟨U, L, R, hU, haU, hL, hR, hcover, dXg, cU6⟩ := ao6 a.val a.property
  have hLR : L ∪ R ⊆ Aᶜ := by
    rw [← hcover]
    exact fun _ h => h.2
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp ha.1 U hU haU
  have g0f : y ∈ L ∪ R := hcover ▸ ⟨hyU, connectedComponentIn_subset Aᶜ x hyC⟩
  have a85 (S : Set X) (hS : IsPreconnected S) (hSA : S ⊆ Aᶜ)
      (hyS : y ∈ S) (hcl : A ∩ U ⊆ closure S) :
      A ∩ U ⊆ frontier (connectedComponentIn Aᶜ x) := by
    have hSC := hS.rH4 hSA ⟨y, hyS, hyC⟩
    intro b hb
    refine ⟨closure_mono hSC (hcl hb), ?_⟩
    intro hi
    exact connectedComponentIn_subset Aᶜ x (interior_subset hi) hb.1
  have cW : A ∩ U ⊆ frontier (connectedComponentIn Aᶜ x) := by
    rcases g0f with hyL | hyR
    · exact a85 L hL (subset_union_left.trans hLR) hyL dXg
    · exact a85 R hR (subset_union_right.trans hLR) hyR cU6
  exact ⟨Subtype.val ⁻¹' U, fun b hb => cW ⟨b.property, hb⟩,
    hU.preimage continuous_subtype_val, haU⟩
variable [Qq X]
theorem Set.fy8.rH5
    {A : Set X} (ao6 : A.fy8) (hA : IsClosed A)
    (hconn : IsConnected A) {x : X} (hx : x ∈ Aᶜ) :
    frontier (connectedComponentIn Aᶜ x) = A := by
  let : Qq A := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  have hsub := hA.gbx x
  have kZ : connectedComponentIn Aᶜ x ≠ univ := by
    obtain ⟨a, ha⟩ := hconn.nonempty
    intro heq
    exact connectedComponentIn_subset Aᶜ x (by rw [heq]; trivial) ha
  obtain ⟨a, ha⟩ := nonempty_frontier_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩, kZ⟩
  have hcl : IsClopen {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} :=
    ⟨isClosed_frontier.preimage continuous_subtype_val, ao6.acNx x⟩
  have hall := hcl.eq_univ ⟨⟨a, hsub ha⟩, ha⟩
  apply hsub.antisymm
  intro b hb
  have hm : (⟨b, hb⟩ : A) ∈ {a : A | a.val ∈ frontier (connectedComponentIn Aᶜ x)} := by
    rw [hall]
    trivial
  exact hm
theorem Set.fy8.acNy
    {A : Set X} (ao6 : A.fy8) (hA : IsClosed A)
    (hconn : IsConnected A) :
    ∃ l ∈ Aᶜ, ∃ r ∈ Aᶜ, ∀ x ∈ Aᶜ,
      connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ l ∨
      connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ r := by
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨U, L, R, hU, haU, hL, hR, hcover, dXg, cU6⟩ := ao6 a ha
  have hLR : L ∪ R ⊆ Aᶜ := by
    rw [← hcover]
    exact fun _ h => h.2
  obtain ⟨l, hl⟩ := closure_nonempty_iff.mp (show (closure L).Nonempty from ⟨a, dXg ⟨ha, haU⟩⟩)
  obtain ⟨r, hr⟩ := closure_nonempty_iff.mp (show (closure R).Nonempty from ⟨a, cU6 ⟨ha, haU⟩⟩)
  refine ⟨l, hLR (Or.inl hl), r, hLR (Or.inr hr), ?_⟩
  intro x hx
  have haC : a ∈ closure (connectedComponentIn Aᶜ x) :=
    frontier_subset_closure (by rw [ao6.rH5 hA hconn hx]; exact ha)
  obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.mp haC U hU haU
  have g0f : y ∈ L ∪ R := hcover ▸ ⟨hyU, connectedComponentIn_subset Aᶜ x hyC⟩
  rcases g0f with hyL | hyR
  · have hy := hL.subset_connectedComponentIn hl (subset_union_left.trans hLR) hyL
    exact Or.inl ((connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm)
  · have hy := hR.subset_connectedComponentIn hr (subset_union_right.trans hLR) hyR
    exact Or.inr ((connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hy).symm)
end
section
open Set
namespace ContinuousLinearMap
variable {E F : Type*} [Qd E] [InnerProductSpace ℝ E]
  [Qd F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem njE (Q : E →L[ℝ] F)
    (hQ : Function.Surjective Q) : (Q.comp (adjoint Q)).IsInvertible := by
  have hker : (Q.comp (adjoint Q)).ker = ⊥ := by
    rw [ker_self_comp_adjoint, ← orthogonal_range,
      LinearMap.range_eq_top.mpr hQ, Submodule.top_orthogonal_eq_bot]
  have hinj : Function.Injective (Q.comp (adjoint Q)) := LinearMap.ker_eq_bot.mp hker
  have hsurj : Function.Surjective (Q.comp (adjoint Q)) :=
    LinearMap.injective_iff_surjective.mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective (Q.comp (adjoint Q)) hker
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
noncomputable def g0d (Q : E →L[ℝ] F) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ((adjoint Q).comp (Q.comp (adjoint Q)).inverse).comp Q
theorem njG (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    Q.ker.starProjection = Q.g0d := by
  have hS := Q.njE hQ
  ext x
  change Q.ker.starProjection x = x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change Q (x - (adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = 0
    have he := hS.self_apply_inverse (Q x)
    change Q ((adjoint Q) ((Q.comp (adjoint Q)).inverse (Q x))) = Q x at he
    rw [map_sub, he, sub_self]
  · intro w hw
    have hw' : Q w = 0 := hw
    rw [sub_sub_cancel, adjoint_inner_left, hw', inner_zero_right]
theorem rH0 (Q : E →L[ℝ] F) (hQ : Function.Surjective Q) :
    Qp (g0d : (E →L[ℝ] F) → E →L[ℝ] E) Q := by
  have hadj : Qp (adjoint : (E →L[ℝ] F) → F →L[ℝ] E) Q :=
    adjoint.continuous.continuousAt
  have hS : Qp (fun R : E →L[ℝ] F => R.comp (adjoint R)) Q :=
    continuousAt_id.clm_comp hadj
  have yQ : Qp (inverse : (F →L[ℝ] F) → F →L[ℝ] F)
      (Q.comp (adjoint Q)) :=
    (Q.njE hQ).contDiffAt_map_inverse
      (n := 0) |>.continuousAt
  have hi : Qp (fun R : E →L[ℝ] F => (R.comp (adjoint R)).inverse) Q :=
    yQ.comp (f := fun R : E →L[ℝ] F => R.comp (adjoint R)) hS
  exact continuousAt_const.sub ((hadj.clm_comp hi).clm_comp continuousAt_id)
theorem acNs :
    Qc (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) := by
  have he : (fun Q : {Q : E →L[ℝ] F // Function.Surjective Q} => Q.val.ker.starProjection) =
      (fun Q => Q.val.g0d) :=
    funext (fun Q => Q.val.njG Q.property)
  rw [he]
  exact continuous_iff_continuousAt.mpr (fun Q =>
    (Q.val.rH0 Q.property).comp
      continuous_subtype_val.continuousAt)
end ContinuousLinearMap
end
section
open Set
namespace bbn
private theorem rIb {a b q : ℝ × ℝ} (hq : q ∈ segment ℝ a b) :
    q.1 + q.2 ∈ uIcc (a.1 + a.2) (b.1 + b.2) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have h := mem_image_of_mem L.toAffineMap hq
  rw [image_segment, segment_eq_uIcc] at h
  exact h
private theorem rIc {a b q : ℝ × ℝ} {h : ℝ}
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 < h) (hah : a.1 + a.2 < h)
    (kO : ∀ r ∈ segment ℝ a b,
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h))) :
    0 < a.1 ∧ 0 < a.2 := by
  by_contra hpos
  have hmin : min a.1 a.2 ≤ 0 := by
    simpa only [not_and_or, not_lt, min_le_iff] using hpos
  have hcont : Qc (fun r : ℝ × ℝ => min r.1 r.2) := continuous_fst.min continuous_snd
  obtain ⟨r, hr, hzero⟩ := (convex_segment (𝕜 := ℝ) a q).isPreconnected.intermediate_value
    (left_mem_segment ℝ a q) (right_mem_segment ℝ a q) hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (min a.1 a.2) (min q.1 q.2) from
      ⟨hmin, le_min hqx.le hqy.le⟩)
  change min r.1 r.2 = 0 at hzero
  have cld : r ∈ segment ℝ a b :=
    (convex_segment (𝕜 := ℝ) a b).segment_subset (left_mem_segment ℝ a b) hq hr
  have hrh : r.1 + r.2 < h :=
    lt_of_le_of_lt (rIb hr).2 (max_lt hah hqh)
  have gaZ : 0 ≤ r.1 ∧ 0 ≤ r.2 := le_min_iff.mp hzero.ge
  have mJ : r.1 = 0 ∨ r.2 = 0 := by
    rcases le_total r.1 r.2 with hle | hle
    · exact Or.inl (by rwa [min_eq_left hle] at hzero)
    · exact Or.inr (by rwa [min_eq_right hle] at hzero)
  apply kO r cld
  rcases mJ with hx | hy
  · exact Or.inl ⟨hx, gaZ.2, by simpa only [hx, zero_add] using hrh⟩
  · exact Or.inr ⟨hy, gaZ.1, by simpa only [hy, add_zero] using hrh⟩
theorem acNS {a b q : ℝ × ℝ} {h : ℝ}
    (hq : q ∈ segment ℝ a b) (hqx : 0 < q.1) (hqy : 0 < q.2)
    (hqh : q.1 + q.2 < h)
    (kO : ∀ r ∈ segment ℝ a b,
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h))) :
    (0 < a.1 ∧ 0 < a.2 ∧ a.1 + a.2 < h) ∨
      (0 < b.1 ∧ 0 < b.2 ∧ b.1 + b.2 < h) := by
  have nW := min_le_iff.mp (rIb hq).1
  rcases nW with ha | hb
  · have hh := ha.trans_lt hqh
    have hp := rIc hq hqx hqy hqh hh kO
    exact Or.inl ⟨hp.1, hp.2, hh⟩
  · have hh := hb.trans_lt hqh
    have hp := rIc (by rwa [segment_symm]) hqx hqy hqh hh
      (fun r hr => kO r (by rwa [segment_symm] at hr))
    exact Or.inr ⟨hp.1, hp.2, hh⟩
end bbn
end
section
namespace bD2
def b7O (a b x : ℝ) : ℝ := a * min x 0 + b * max x 0
theorem e1G (a b : ℝ) {x : ℝ} (hx : x ≤ 0) : b7O a b x = a * x := by
  simp [b7O, min_eq_left hx, max_eq_right hx]
theorem e1H (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) : b7O a b x = b * x := by
  simp [b7O, min_eq_right hx, max_eq_left hx]
theorem mLF (a b : ℝ) : Qc (b7O a b) :=
  (continuous_const.mul (continuous_id.min continuous_const)).add
    (continuous_const.mul (continuous_id.max continuous_const))
theorem qV3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMono (b7O a b) := by
  intro x y hxy
  by_cases hy : y ≤ 0
  · rw [e1G a b (hxy.le.trans hy), e1G a b hy]
    exact mul_lt_mul_of_pos_left hxy ha
  · by_cases hx : 0 ≤ x
    · rw [e1H a b hx, e1H a b (hx.trans hxy.le)]
      exact mul_lt_mul_of_pos_left hxy hb
    · rw [e1G a b (le_of_not_ge hx), e1H a b (le_of_not_ge hy)]
      exact lt_trans (mul_neg_of_pos_of_neg ha (lt_of_not_ge hx))
        (mul_pos hb (lt_of_not_ge hy))
theorem rIy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    b7O a⁻¹ b⁻¹ (b7O a b x) = x := by
  by_cases hx : x ≤ 0
  · rw [e1G a b hx,
      e1G a⁻¹ b⁻¹ (mul_nonpos_of_nonneg_of_nonpos ha.le hx)]
    simp [ha.ne']
  · have hx' : 0 ≤ x := le_of_not_ge hx
    rw [e1H a b hx', e1H a⁻¹ b⁻¹ (mul_nonneg hb.le hx')]
    simp [hb.ne']
end bD2
end
section
open Set
open scoped NNReal
namespace ApproximatesLinearOn
variable {𝕜 E F : Type*} [Qr 𝕜]
  [Qd E] [Qh 𝕜 E]
  [Qd F] [Qh 𝕜 F]
  {f : E → F} {Q : E →L[𝕜] F} {S : Set E} {T : Set F} {c K : ℝ≥0}
theorem acPm (hf : ApproximatesLinearOn f Q S c)
    (g : F → E) (hgS : MapsTo g T S) (hQg : ∀ u ∈ T, Q (g u) = u)
    (hg : ∀ u ∈ T, ∀ v ∈ T, ‖g u - g v‖ ≤ K * ‖u - v‖) :
    ApproximatesLinearOn (f ∘ g) (ContinuousLinearMap.id 𝕜 F) T (c * K) := by
  intro u hu v hv
  have h := hf (g u) (hgS hu) (g v) (hgS hv)
  rw [map_sub, hQg u hu, hQg v hv] at h
  change ‖f (g u) - f (g v) - (u - v)‖ ≤ (c * K : ℝ≥0) * ‖u - v‖
  calc
    _ ≤ c * ‖g u - g v‖ := h
    _ ≤ c * (K * ‖u - v‖) := mul_le_mul_of_nonneg_left (hg u hu v hv) c.coe_nonneg
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]
end ApproximatesLinearOn
end
section
open Set
open scoped BigOperators
namespace LinearMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
noncomputable def bNP (L : E →ₗ[ℝ] ℝ) (x : E) : E :=
  (1 + L x)⁻¹ • x
theorem rHz (L : E →ₗ[ℝ] ℝ) {x : E}
    (hx : 1 + L x ≠ 0) :
    1 + (-L) (L.bNP x) = (1 + L x)⁻¹ := by
  simp only [bNP, LinearMap.neg_apply, map_smul, smul_eq_mul]
  field_simp [hx]
  ring
theorem rHA (L : E →ₗ[ℝ] ℝ) {x : E}
    (hx : 1 + L x ≠ 0) : (-L).bNP (L.bNP x) = x := by
  change (1 + (-L) (L.bNP x))⁻¹ • L.bNP x = x
  rw [L.rHz hx]
  simp only [inv_inv, bNP, smul_smul, mul_inv_cancel₀ hx, one_smul]
theorem acKv (L : E →ₗ[ℝ] ℝ)
    {ι : Type*} {p : ι → E} (hp : Ql ℝ p)
    (hd : ∀ i, 1 + L (p i) ≠ 0) :
    Ql ℝ (L.bNP ∘ p) := by
  classical
  apply affineIndependent_iff.mpr
  intro s w hw hwv
  have hv : ∑ i ∈ s, (w i / (1 + L (p i))) • p i = 0 := by
    simpa only [Function.comp_apply, bNP, smul_smul, div_eq_mul_inv] using hwv
  have hL : ∑ i ∈ s, (w i / (1 + L (p i))) * L (p i) = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using congrArg L hv
  have hsum : ∑ i ∈ s, w i / (1 + L (p i)) = 0 := by
    have he : (∑ i ∈ s, w i / (1 + L (p i))) +
        (∑ i ∈ s, w i / (1 + L (p i)) * L (p i)) = ∑ i ∈ s, w i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hd i]
    simpa only [hL, hw, add_zero] using he
  intro i hi
  have he := hp.eq_zero_of_sum_eq_zero hsum hv i hi
  exact (div_eq_zero_iff.mp he).resolve_right (hd i)
end LinearMap
end
section
open Set
namespace Set
variable {X : Type*} [Qa X]
theorem acJj {s d u a : Set X}
    (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u)) (hau : a ⊆ u) (hud : u ⊆ d)
    (ha : IsOpen ((Subtype.val : d → X) ⁻¹' a)) :
    IsOpen ((Subtype.val : s → X) ⁻¹' a) := by
  obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp ha
  have hmem (x : d) : (x : X) ∈ v ↔ (x : X) ∈ a := by
    exact Set.ext_iff.mp he x
  have heq : (Subtype.val : s → X) ⁻¹' a =
      ((Subtype.val : s → X) ⁻¹' u) ∩ ((Subtype.val : s → X) ⁻¹' v) := by
    ext x
    constructor
    · intro hx
      exact ⟨hau hx, (hmem ⟨x, hud (hau hx)⟩).mpr hx⟩
    · intro hx
      exact (hmem ⟨x, hud hx.1⟩).mp hx.2
  rw [heq]
  exact hu.inter (hv.preimage continuous_subtype_val)
theorem niZ {d a : Set X}
    (ha : a ⊆ interior d) :
    interior ((Subtype.val : d → X) ⁻¹' a) = (Subtype.val : d → X) ⁻¹' interior a := by
  apply Subset.antisymm
  · intro x hx
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : d → X) ⁻¹' a)
    obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : d → X) ⁻¹' a)))
    have hmem (y : d) : (y : X) ∈ v ↔ y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      Set.ext_iff.mp he y
    apply mem_interior.mpr
    refine ⟨v ∩ interior d, ?_, hv.inter isOpen_interior,
      ⟨(hmem x).mpr hx, ha hxa⟩⟩
    intro y hy
    have hyi := (hmem ⟨y, interior_subset hy.2⟩).mp hy.1
    exact (interior_subset hyi : (⟨y, interior_subset hy.2⟩ : d) ∈
      (Subtype.val : d → X) ⁻¹' a)
  · exact preimage_interior_subset_interior_preimage continuous_subtype_val
theorem rmu {s d u a b : Set X}
    (hds : d ⊆ s) (had : a ⊆ d) (hba : b ⊆ a)
    (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u)) (hbu : b ⊆ u) (hud : u ⊆ d)
    (hint : interior ((Subtype.val : d → X) ⁻¹' a) =
      (Subtype.val : d → X) ⁻¹' b) :
    interior ((Subtype.val : s → X) ⁻¹' a) = (Subtype.val : s → X) ⁻¹' b := by
  have hb : IsOpen ((Subtype.val : d → X) ⁻¹' b) := hint ▸ isOpen_interior
  have hbs := acJj hu hbu hud hb
  apply Subset.antisymm
  · intro x hx
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : s → X) ⁻¹' a)
    let y : d := ⟨x, had hxa⟩
    have hc : Qc (Set.inclusion hds) := continuous_subtype_val.subtype_mk _
    have hy : y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      preimage_interior_subset_interior_preimage hc
        (t := (Subtype.val : s → X) ⁻¹' a) (a := y) hx
    rwa [hint] at hy
  · exact interior_maximal (preimage_mono hba) hbs
theorem abRb {s d u a : Set X}
    (hds : d ⊆ s) (hu : IsOpen ((Subtype.val : s → X) ⁻¹' u))
    (hau : a ⊆ u) (hud : u ⊆ d) :
    interior ((Subtype.val : d → X) ⁻¹' a) =
      Set.inclusion hds ⁻¹' interior ((Subtype.val : s → X) ⁻¹' a) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨v, hv, he⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior ((Subtype.val : d → X) ⁻¹' a)))
    have hmem (y : d) : (y : X) ∈ v ↔ y ∈ interior ((Subtype.val : d → X) ⁻¹' a) :=
      Set.ext_iff.mp he y
    have hxa : (x : X) ∈ a := (interior_subset hx : x ∈ (Subtype.val : d → X) ⁻¹' a)
    apply mem_interior.mpr
    refine ⟨((Subtype.val : s → X) ⁻¹' u) ∩ ((Subtype.val : s → X) ⁻¹' v), ?_,
      hu.inter (hv.preimage continuous_subtype_val), ⟨hau hxa, (hmem x).mpr hx⟩⟩
    intro y hy
    have hyi := (hmem ⟨y, hud hy.1⟩).mp hy.2
    exact (interior_subset hyi : (⟨y, hud hy.1⟩ : d) ∈ (Subtype.val : d → X) ⁻¹' a)
  · have hc : Qc (Set.inclusion hds) := continuous_subtype_val.subtype_mk _
    exact preimage_interior_subset_interior_preimage hc
end Set
theorem IsClosed.abQ8 {X : Type*} [Qa X]
    {s a b : Set X} (hs : IsClosed s) (ha : a ⊆ s) (hb : b ⊆ s)
    (hcl : closure ((Subtype.val : s → X) ⁻¹' a) = (Subtype.val : s → X) ⁻¹' b) :
    closure a = b := by
  have hca : closure a ⊆ s := closure_minimal ha hs
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_of_subset (by simpa using ha)] at hcl
  apply Subset.antisymm
  · intro x hx
    exact Set.ext_iff.mp hcl ⟨x, hca hx⟩ |>.mp hx
  · intro x hx
    exact Set.ext_iff.mp hcl ⟨x, hb hx⟩ |>.mpr hx
end
section
open Set
namespace Function.Injective
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {s : Set E} {f : s → F} {a b : E} {c d : F}
theorem acL9 (hf : Function.Injective f) (hs : segment ℝ a b ⊆ s)
    (u7 : ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap a b t ∈ s), f ⟨AffineMap.lineMap a b t, hx⟩ = AffineMap.lineMap c d t)
    (x : s) : (x : E) ∈ segment ℝ a b ↔ f x ∈ segment ℝ c d := by
  rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, htx⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht)
    have he := u7 t ht hx
    have hsub : (⟨AffineMap.lineMap a b t, hx⟩ : s) = x := Subtype.ext htx
    rw [hsub] at he
    exact ⟨t, ht, he.symm⟩
  · rintro ⟨t, ht, htx⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht)
    have he := hf ((u7 t ht hx).trans htx)
    exact ⟨t, ht, congrArg (fun z : s => (z : E)) he⟩
theorem rHy (hf : Function.Injective f) (hs : segment ℝ a b ⊆ s)
    (u7 : ∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
      (hx : AffineMap.lineMap a b t ∈ s), f ⟨AffineMap.lineMap a b t, hx⟩ = AffineMap.lineMap c d t)
    (x : s) : (x : E) ∈ openSegment ℝ a b ↔ f x ∈ openSegment ℝ c d := by
  rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, htx⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht')
    have he := u7 t ht' hx
    have hsub : (⟨AffineMap.lineMap a b t, hx⟩ : s) = x := Subtype.ext htx
    rw [hsub] at he
    exact ⟨t, ht, he.symm⟩
  · rintro ⟨t, ht, htx⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hx := hs (lineMap_mem_segment ℝ a b ht')
    have he := hf ((u7 t ht' hx).trans htx)
    exact ⟨t, ht, congrArg (fun z : s => (z : E)) he⟩
end Function.Injective
end
section
open Set
open scoped Topology ContDiff
namespace ContDiff
variable {E F : Type*} [Qd E] [Qh ℝ E] [CompleteSpace E]
  [Qd F] [Qh ℝ F]
theorem acHw {f : E → F} {n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hn : n ≠ 0) {U : Set E} (hU : IsOpen U)
    (hinj : InjOn f U) (hderiv : ∀ x ∈ U, (fderiv ℝ f x).IsInvertible) :
    ∃ e : Qf E F, (e : E → F) = f ∧ e.source = U ∧
      ContDiffOn ℝ n e.symm e.target := by
  have hopen : IsOpenMap (U.domRestrict f) := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    obtain ⟨A, hA⟩ := hderiv x x.property
    have hd : HasFDerivAt f (A : E →L[ℝ] F) x := by
      rw [hA]
      exact (hf.differentiable hn).differentiableAt.hasFDerivAt
    have hs := hf.contDiffAt.hasStrictFDerivAt' hd hn
    change 𝓝 (f x) ≤ Filter.map (f ∘ Subtype.val) (𝓝 x)
    rw [← Filter.map_map, hU.isOpenEmbedding_subtypeVal.map_nhds_eq,
      hs.map_nhds_eq_of_equiv]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U)
    hf.continuous.continuousOn hopen hU
  refine ⟨e, rfl, rfl, ?_⟩
  intro y hy
  obtain ⟨B, hB⟩ := hderiv (e.symm y) (e.map_target hy)
  apply ContDiffAt.contDiffWithinAt
  apply e.contDiffAt_symm (f₀' := B) hy
  · change HasFDerivAt f (B : E →L[ℝ] F) (e.symm y)
    rw [hB]
    exact (hf.differentiable hn).differentiableAt.hasFDerivAt
  · exact hf.contDiffAt
end ContDiff
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def ayT (K : SimplicialComplex ℝ E) (V : Set E) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∀ v ∈ s, v ∈ V}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun v hv => hs.2 v (hts hv)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem ciX (K : SimplicialComplex ℝ E) (V : Set E) :
    K.ayT V ≤ K := fun _ hs => hs.1
theorem mK1 (K : SimplicialComplex ℝ E) (V : Set E) :
    (K.ayT V).vertices = K.vertices ∩ V := by
  ext v
  change ({v} ∈ K.faces ∧ ∀ x ∈ ({v} : Finset E), x ∈ V) ↔
    ({v} ∈ K.faces ∧ v ∈ V)
  simp only [Finset.mem_singleton, forall_eq]
theorem bUR (K : SimplicialComplex ℝ E) (V : Set E)
    (hK : K.faces.Finite) : (K.ayT V).faces.Finite :=
  hK.subset (K.ciX V)
theorem acNL {K L : SimplicialComplex ℝ E} {V : Set E}
    (hLK : L ≤ K) (hLV : L.vertices ⊆ V) : L ≤ K.ayT V := by
  intro s hs
  refine ⟨hLK hs, fun v hv => ?_⟩
  apply hLV
  exact L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
end Geometry.SimplicialComplex
end
section
open Set Metric
theorem ru6
    {E : Type*} [Qd E] [Qh ℝ E]
    {a b : E} {W : Set E} (hW : IsOpen W) (hab : segment ℝ a b ⊆ W) :
    ∃ (δ : ℝ) (V : Set E), 0 < δ ∧ IsOpen V ∧ Convex ℝ V ∧
      segment ℝ a b ⊆ V ∧ V ⊆ W ∧ ball a δ ⊆ V ∧ ball b δ ⊆ V := by
  have hc : Qg (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hW hab
  refine ⟨δ, thickening δ (segment ℝ a b), hδ, isOpen_thickening,
    (convex_segment a b).thickening δ, self_subset_thickening hδ _, hsub, ?_, ?_⟩
  · intro x hx
    exact mem_thickening_iff.mpr ⟨a, left_mem_segment ℝ a b, hx⟩
  · intro x hx
    exact mem_thickening_iff.mpr ⟨b, right_mem_segment ℝ a b, hx⟩
end
section
open Set
theorem Set.Finite.actv
    {V : Type*} {S : Set V} (hS : S.Finite) (h rho : V → ℝ)
    (nT : ∀ v ∈ S, rho v = 0 → h v ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta ∈ Ioo (0 : ℝ) epsilon, ∀ v ∈ S, h v + delta * rho v ≠ 0 := by
  let bad : Set ℝ := (fun v => -(h v) / rho v) '' S
  have hbad : bad.Finite := hS.image _
  obtain ⟨delta, hdelta, hnot⟩ := (Ioo_infinite hepsilon).exists_notMem_finite hbad
  refine ⟨delta, hdelta, ?_⟩
  intro v hv he
  by_cases jD : rho v = 0
  · apply nT v hv jD
    simpa only [jD, mul_zero, add_zero] using he
  · apply hnot
    refine ⟨v, hv, ?_⟩
    apply (div_eq_iff jD).mpr
    linarith
end
section
def Homeomorph.kt7 {X G : Type*} [Qa X]
    [Qa G] [AddGroup G] [IsTopologicalAddGroup G]
    (f : X → G) (hf : Qc f) : X × G ≃ₜ X × G where
  toFun q := (q.1, q.2 - f q.1)
  invFun q := (q.1, q.2 + f q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hf.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hf.comp continuous_fst))
theorem Homeomorph.rGb {X G : Type*} [Qa X]
    [Qa G] [AddGroup G] [IsTopologicalAddGroup G]
    (f : X → G) (hf : Qc f) (q : X × G) :
    ((Homeomorph.kt7 f hf) q).2 = 0 ↔ q.2 = f q.1 := sub_eq_zero
end
section
open Set
namespace SimpleGraph
variable {V : Type*} [Finite V]
theorem mX1 (G : Qw V) (hc : G.Connected)
    (hdegree : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ (n : ℕ) (e : Fin (n + 3) ≃ V), ∀ x y,
      G.Adj x y ↔ ∃ i, (e i = x ∧ e (i + 1) = y) ∨
        (e i = y ∧ e (i + 1) = x) := by
  classical
  let := Fintype.ofFinite V
  let := hc.nonempty
  let a : V := Classical.arbitrary V
  have hcycles : G.IsCycles := fun {v} _ => hdegree v
  have ha : (G.neighborSet a).Nonempty :=
    nonempty_of_ncard_ne_zero (by rw [hdegree]; norm_num)
  obtain ⟨p, hp, aeu⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk a) (show a ∈ (G.connectedComponentMk a).supp from rfl) ha
  have hall : ∀ x, x ∈ p.toSubgraph.verts := by
    intro x
    rw [aeu, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hc x a)
  let n := p.length - 3
  have uj : n + 3 = p.length := Nat.sub_add_cancel hp.three_le_length
  let v : Fin (n + 3) → V := fun i => p.getVert i.val
  have cLA : Function.Injective v := by
    intro i j hij
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) hij
  have ac4b : Function.Surjective v := by
    intro x
    obtain ⟨i, hi, gx6⟩ := Walk.mem_support_iff_exists_getVert.mp
      (p.mem_verts_toSubgraph.mp (hall x))
    by_cases hilt : i < p.length
    · exact ⟨⟨i, by omega⟩, hi⟩
    · have hieq : i = p.length := by omega
      have hax : a = x := by simpa only [hieq, Walk.getVert_length] using hi
      exact ⟨0, (p.getVert_zero).trans hax⟩
  have hnext : ∀ i : Fin (n + 3), v (i + 1) = p.getVert (i.val + 1) := by
    intro i
    by_cases hi : i.val + 1 < n + 3
    · change p.getVert (i + 1).val = p.getVert (i.val + 1)
      rw [Fin.val_add_one_of_lt' hi]
    · have he : i.val + 1 = p.length := by omega
      have hzero : i + 1 = 0 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_one, Fin.val_zero]
        rw [he, ← uj, Nat.mod_self]
      rw [hzero, he, Walk.getVert_length]
      exact p.getVert_zero
  let e : Fin (n + 3) ≃ V := Equiv.ofBijective v ⟨cLA, ac4b⟩
  refine ⟨n, e, ?_⟩
  intro x y
  rw [← hp.adj_toSubgraph_iff_of_isCycles hcycles (hall x) y, p.toSubgraph_adj_iff]
  constructor
  · rintro ⟨i, hi, hil⟩
    refine ⟨⟨i, by omega⟩, ?_⟩
    change (v ⟨i, by omega⟩ = x ∧ v (⟨i, by omega⟩ + 1) = y) ∨
      (v ⟨i, by omega⟩ = y ∧ v (⟨i, by omega⟩ + 1) = x)
    rw [hnext]
    exact Sym2.eq_iff.mp hi
  · rintro ⟨i, hi⟩
    refine ⟨i.val, ?_, by omega⟩
    apply Sym2.eq_iff.mpr
    change (v i = x ∧ v (i + 1) = y) ∨ (v i = y ∧ v (i + 1) = x) at hi
    rwa [hnext] at hi
end SimpleGraph
end
section
open Set
namespace SimpleGraph
theorem Preconnected.acYJ
    {V : Type*} {G : Qw V} {s t : Set V}
    (hG : (G.induce s).Preconnected) (hst : s ⊆ t)
    (aph : ∀ x ∈ t, x ∉ s → ∃ y ∈ s, G.Adj x y) :
    (G.induce t).Preconnected := by
  have axB (x : t) : ∃ y : s,
      (G.induce t).Reachable x ⟨y, hst y.property⟩ := by
    by_cases hx : (x : V) ∈ s
    · exact ⟨⟨x, hx⟩, Reachable.rfl⟩
    · obtain ⟨y, hy, hxy⟩ := aph x x.property hx
      exact ⟨⟨y, hy⟩, (show (G.induce t).Adj x ⟨y, hst hy⟩ from hxy).reachable⟩
  intro a b
  obtain ⟨u, hau⟩ := axB a
  obtain ⟨v, hbv⟩ := axB b
  exact hau.trans (((hG u v).map (G.induceHomOfLE hst).toHom).trans hbv.symm)
end SimpleGraph
end
section
open Set
namespace SimpleGraph
variable {V : Type*} {G : Qw V}
theorem Preconnected.ac4a
    {s : Set V} (hG : (G.induce s).Preconnected) {v : V} (hv : v ∈ s)
    (ccA : ∀ (a : V) (ha : a ∈ s) (hva : G.Adj v a)
      (b : V) (hb : b ∈ s) (hvb : G.Adj v b),
      (G.induce (s \ {v})).Reachable ⟨a, ha, hva.ne.symm⟩ ⟨b, hb, hvb.ne.symm⟩) :
    (G.induce (s \ {v})).Preconnected := by
  classical
  by_cases hne : ∃ w ∈ s, G.Adj v w
  · obtain ⟨w, hw, hvw⟩ := hne
    let r : s → (s \ {v} : Set V) := fun x =>
      if hx : (x : V) = v then ⟨w, hw, hvw.ne.symm⟩ else ⟨x, x.property, hx⟩
    have u6 {x y : s} (hxy : (G.induce s).Adj x y) :
        (G.induce (s \ {v})).Reachable (r x) (r y) := by
      by_cases hx : (x : V) = v
      · have hyv : G.Adj v y := hx ▸ hxy
        have hy : (y : V) ≠ v := hyv.ne.symm
        simpa only [r, dif_pos hx, dif_neg hy] using
          ccA w hw hvw y y.property hyv
      · by_cases hy : (y : V) = v
        · have hxv : G.Adj v x := hy ▸ hxy.symm
          simpa only [r, dif_neg hx, dif_pos hy] using
            ccA x x.property hxv w hw hvw
        · simp only [r, dif_neg hx, dif_neg hy]
          exact (show (G.induce (s \ {v})).Adj
            ⟨x, x.property, hx⟩ ⟨y, y.property, hy⟩ from hxy).reachable
    have coW {x y : s} (p : (G.induce s).Walk x y) :
        (G.induce (s \ {v})).Reachable (r x) (r y) := by
      induction p with
      | nil => exact Reachable.rfl
      | cons h _ ih => exact (u6 h).trans ih
    intro a b
    obtain ⟨p⟩ := hG ⟨a, a.property.1⟩ ⟨b, b.property.1⟩
    have hav : (a : V) ≠ v := a.property.2
    have hbv : (b : V) ≠ v := b.property.2
    simpa only [r, dif_neg hav, dif_neg hbv] using coW p
  · intro a b
    have hva : (⟨v, hv⟩ : s) ≠ ⟨a, a.property.1⟩ := by
      intro h
      exact a.property.2 (congrArg Subtype.val h).symm
    obtain ⟨w, hw⟩ := (hG ⟨v, hv⟩ ⟨a, a.property.1⟩).nonempty_neighborSet_left hva
    exact (hne ⟨w, w.property, hw⟩).elim
theorem Preconnected.ac3Q
    [Finite V] {R : Type*} [Qu R]
    (hG : G.Preconnected) (A : V → R) (hA : Function.Injective A)
    (hjoin : ∀ (v a b : V), G.Adj v a → G.Adj v b →
      ∀ (ha : A a < A v) (hb : A b < A v),
        (G.induce {x | A x < A v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (c : R) : (G.induce {x | A x < c}).Preconnected := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hrec (s : Finset V) : (G.induce (s : Set V)).Preconnected →
      (∀ x ∈ s, ∀ y, A y < A x → y ∈ s) →
      (G.induce {x | x ∈ s ∧ A x < c}).Preconnected := by
    refine Finset.strongInductionOn s ?_
    intro s ih hpre hclosed
    rcases s.eq_empty_or_nonempty with rfl | hs
    · intro a
      exact (Finset.notMem_empty _ a.property.1).elim
    obtain ⟨v, hv, hmax⟩ := s.exists_max_image A hs
    by_cases hvc : A v < c
    · let f : G.induce (s : Set V) →g G.induce {x | x ∈ s ∧ A x < c} :=
        { toFun := fun x => ⟨x, x.property, (hmax x x.property).trans_lt hvc⟩
          map_rel' := fun h => h }
      exact hpre.map f (fun x => ⟨⟨x, x.property.1⟩, Subtype.ext rfl⟩)
    have blA : (G.induce ((s : Set V) \ {v})).Preconnected := by
      apply hpre.ac4a hv
      intro a ha hva b hb hvb
      have ha' : A a < A v := lt_of_le_of_ne (hmax a ha)
        (fun h => hva.ne (hA h).symm)
      have hb' : A b < A v := lt_of_le_of_ne (hmax b hb)
        (fun h => hvb.ne (hA h).symm)
      let f : G.induce {x | A x < A v} →g G.induce ((s : Set V) \ {v}) :=
        { toFun := fun x => ⟨x, hclosed v hv x x.property,
            fun h => (ne_of_lt x.property) (congrArg A h)⟩
          map_rel' := fun h => h }
      exact (hjoin v a b hva hvb ha' hb').map f
    have cyK : (G.induce (↑(s.erase v) : Set V)).Preconnected := by
      exact (Finset.coe_erase v s).symm ▸ blA
    have cTi : ∀ x ∈ s.erase v, ∀ y, A y < A x → y ∈ s.erase v := by
      intro x hx y hy
      have hxs := Finset.mem_of_mem_erase hx
      refine Finset.mem_erase.mpr ⟨?_, hclosed x hxs y hy⟩
      intro hyv
      exact (not_lt_of_ge (hmax x hxs)) (hyv ▸ hy)
    have akj := ih (s.erase v) (Finset.erase_ssubset hv) cyK cTi
    have hset : {x | x ∈ s.erase v ∧ A x < c} = {x | x ∈ s ∧ A x < c} := by
      ext x
      constructor
      · exact fun hx => ⟨Finset.mem_of_mem_erase hx.1, hx.2⟩
      · intro hx
        exact ⟨Finset.mem_erase.mpr ⟨fun h => hvc (h ▸ hx.2), hx.1⟩, hx.2⟩
    exact hset ▸ akj
  have huniv : (G.induce (↑(Finset.univ : Finset V) : Set V)).Preconnected := by
    exact (Finset.coe_univ : (↑(Finset.univ : Finset V) : Set V) = univ).symm ▸
      hG.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
  have hset : {x | x ∈ (Finset.univ : Finset V) ∧ A x < c} = {x | A x < c} := by
    ext x
    simp only [mem_ofPred_eq, Finset.mem_univ, true_and]
  exact hset ▸ hrec Finset.univ huniv (fun _ _ _ _ => Finset.mem_univ _)
end SimpleGraph
end
section
open Set
namespace Set
variable {X : Type*} [Qa X] [T2Space X]
theorem IsCompact.acTQ
    {A B U V N : Set X} (hA : Qg A) (hB : Qg B)
    (hU : IsOpen U) (hV : IsOpen V) (hN : IsOpen N)
    (hAU : A ⊆ U) (hBV : B ⊆ V) (hAB : A ∩ B ⊆ N) :
    ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ A ⊆ U' ∧ B ⊆ V' ∧
      U' ⊆ U ∧ V' ⊆ V ∧ U' ∩ V' ⊆ N := by
  have hAN : Qg (A \ N) := hA.inter_right hN.isClosed_compl
  have hBN : Qg (B \ N) := hB.inter_right hN.isClosed_compl
  have hdis : Disjoint (A \ N) (B \ N) := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact hxA.2 (hAB ⟨hxA.1, hxB.1⟩)
  obtain ⟨O, P, hO, hP, hAO, hBP, hOP⟩ :=
    SeparatedNhds.of_isCompact_isCompact hAN hBN hdis
  refine ⟨U ∩ (N ∪ O), V ∩ (N ∪ P), hU.inter (hN.union hO),
    hV.inter (hN.union hP), ?_, ?_, inter_subset_left, inter_subset_left, ?_⟩
  · intro x hx
    refine ⟨hAU hx, ?_⟩
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr (hAO ⟨hx, hxN⟩)
  · intro x hx
    refine ⟨hBV hx, ?_⟩
    by_cases hxN : x ∈ N
    · exact Or.inl hxN
    · exact Or.inr (hBP ⟨hx, hxN⟩)
  · rintro x ⟨hxU, hxV⟩
    by_contra hxN
    exact disjoint_left.mp hOP (hxU.2.resolve_left hxN) (hxV.2.resolve_left hxN)
end Set
end
section
open Filter Set
open scoped Topology
namespace Homeomorph
variable {E : Type*} [Qd E] [Qh ℝ E]
noncomputable def buC (e : E ≃ₜ E) (t : ℝ) : E ≃ₜ E := by
  classical
  exact if ht : t = 0 then Homeomorph.refl E else
    (Homeomorph.smulOfNeZero t ht).symm.trans (e.trans (Homeomorph.smulOfNeZero t ht))
@[simp] theorem afB3 (e : E ≃ₜ E) :
    e.buC 0 = Homeomorph.refl E := by
  simp [buC]
theorem gdL (e : E ≃ₜ E) {t : ℝ} (ht : t ≠ 0) (x : E) :
    e.buC t x = t • e (t⁻¹ • x) := by
  simp [buC, ht]
@[simp] theorem acdh (e : E ≃ₜ E) : e.buC 1 = e := by
  ext x
  simp [gdL e one_ne_zero]
theorem acdo (e : E ≃ₜ E) (t : ℝ) :
    (e.buC t).symm = e.symm.buC t := by
  by_cases ht : t = 0
  · simp [ht]
  · ext x
    simp [buC, ht]
theorem acYU (e : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖e x - x‖ ≤ C) (t : ℝ) (x : E) :
    ‖e.buC t x - x‖ ≤ ‖t‖ * C := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [e.gdL ht]
    calc
      ‖t • e (t⁻¹ • x) - x‖ = ‖t • (e (t⁻¹ • x) - t⁻¹ • x)‖ := by
        rw [smul_sub, smul_inv_smul₀ ht]
      _ = ‖t‖ * ‖e (t⁻¹ • x) - t⁻¹ • x‖ := norm_smul _ _
      _ ≤ ‖t‖ * C := mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
theorem acYT (e : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖e x - x‖ ≤ C) :
    Qc (fun p : ℝ × E => e.buC p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 = 0
  · have hnorm : Tendsto (fun q : ℝ × E => ‖q.1‖ * C) (𝓝 p) (𝓝 0) := by
      simpa [hp] using (continuous_fst.norm.mul_const C).continuousAt.tendsto (x := p)
    have hdelta : Tendsto (fun q : ℝ × E => e.buC q.1 q.2 - q.2)
        (𝓝 p) (𝓝 0) :=
      squeeze_zero_norm (fun q => e.acYU hC q.1 q.2) hnorm
    simpa [ContinuousAt, hp] using hdelta.add continuous_snd.continuousAt
  · have oA : Qp (fun q : ℝ × E => q.1 • e (q.1⁻¹ • q.2)) p :=
      continuous_fst.continuousAt.smul (e.continuous.continuousAt.comp
        ((continuous_fst.continuousAt.inv₀ hp).smul continuous_snd.continuousAt))
    apply oA.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with q hq
    exact e.gdL hq q.2
end Homeomorph
end
section
open Set
namespace ContinuousMap.Homotopy
theorem mPo
    {X : Type*} [Qa X] {r : C(X, X)}
    (H : (ContinuousMap.id X).Homotopy r) (hr : IsPathConnected (range r)) :
    Qn X := by
  obtain ⟨x, hx⟩ := hr.nonempty
  refine ⟨⟨x⟩, fun a b => ?_⟩
  exact (show Joined a (r a) from ⟨H.evalAt a⟩).trans
    ((hr.joinedIn (r a) (mem_range_self a) (r b) (mem_range_self b)).joined.trans
      (show Joined b (r b) from ⟨H.evalAt b⟩).symm)
end ContinuousMap.Homotopy
end
section
open Set Filter unitInterval
open scoped Topology
variable {E F : Type*} [Qd E] [Qh ℝ E]
  [Qd F] [Qh ℝ F]
theorem ContinuousOn.rFi {G : E → E →L[ℝ] F}
    {V : Set E} (hG : Qe G V) (hV : Convex ℝ V)
    (aSm : ∀ z ∈ V, ∀ᶠ w in 𝓝 z, w - z ∈ (G z).ker → G w = G z)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) (hxy : y - x ∈ (G x).ker) :
    G y = G x := by
  let c : I → E := fun t => AffineMap.lineMap x y (t : ℝ)
  have hc : Qc c := by
    simp only [c, AffineMap.lineMap_apply_module']
    fun_prop
  have hcV (t : I) : c t ∈ V := hV.lineMap_mem hx hy t.property
  have hcont : Qc (fun t : I => G (c t)) := hG.comp_continuous hc hcV
  let S : Set I := {t | G (c t) = G x}
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have iJ := hc.continuousAt.eventually (aSm (c t) (hcV t))
    filter_upwards [iJ] with u hu
    change G (c u) = G x
    rw [hu, ht]
    rw [ht]
    have heq : c u - c t = ((u : ℝ) - (t : ℝ)) • (y - x) := by
      simp only [c, AffineMap.lineMap_apply_module', sub_smul]
      abel
    rw [heq]
    exact (G x).ker.smul_mem _ hxy
  have hnonempty : S.Nonempty := ⟨0, by simp [S, c]⟩
  have hall : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ hnonempty
  have h1 : (1 : I) ∈ S := hall.symm ▸ mem_univ _
  simpa [S, c] using h1
end
section
open scoped ContDiff
namespace ContinuousAffineMap
variable {𝕜 E F : Type*} [Qr 𝕜]
  [Qd E] [Qh 𝕜 E]
  [Qd F] [Qh 𝕜 F]
noncomputable def koO (b : F →ᴬ[𝕜] E) (Q : E →L[𝕜] F) (x : E) : F :=
  (Q.comp b.contLinear).inverse (Q (x - b 0))
theorem abTV (b : F →ᴬ[𝕜] E) (Q : E →L[𝕜] F)
    (hQ : (Q.comp b.contLinear).IsInvertible) (x : E) (y : F) :
    b.koO Q x = y ↔ Q (b y - x) = 0 := by
  have hlin : b.contLinear y = b y - b 0 := by
    simpa using b.contLinear_map_vsub y 0
  rw [koO, hQ.inverse_apply_eq, ContinuousLinearMap.comp_apply, hlin]
  simp only [map_sub, sub_left_inj, sub_eq_zero]
  exact eq_comm
variable [CompleteSpace F] {X : Type*} [Qd X] [Qh 𝕜 X]
  {r : ℕ∞ω} {P : X → E →L[𝕜] F} {v : X → E} {x : X}
theorem abTU (b : F →ᴬ[𝕜] E)
    (hP : ContDiffAt 𝕜 r P x) (hv : ContDiffAt 𝕜 r v x)
    (adx : ((P x).comp b.contLinear).IsInvertible) :
    ContDiffAt 𝕜 r (fun y => b.koO (P y) (v y)) x := by
  have hA : ContDiffAt 𝕜 r (fun y => (P y).comp b.contLinear) x :=
    hP.clm_comp contDiffAt_const
  have hinv := adx.contDiffAt_map_inverse.comp x hA
  exact hinv.clm_apply (hP.clm_apply (hv.sub contDiffAt_const))
end ContinuousAffineMap
end
section
open Set
namespace Set
variable {X ι : Type*} [Qa X]
theorem njy {s₀ s₁ : Set X}
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁)
    (D : ι → Set X) (hD : ∀ i, IsPreconnected (D i))
    (hcover : ∀ i, D i ⊆ s₀ ∪ s₁)
    (hinter : ∀ i, D i ∩ (s₀ ∩ s₁) = ∅) :
    ∃ I : Set ι,
      (∀ i ∈ I, D i ⊆ s₀ ∧ Disjoint (D i) s₁) ∧
      (∀ i ∉ I, D i ⊆ s₁ ∧ Disjoint (D i) s₀) ∧
      (⋃ i, D i) ∩ s₀ = ⋃ i : I, D i ∧
      (⋃ i, D i) ∩ s₁ = ⋃ i : (Iᶜ : Set ι), D i := by
  have kH (i : ι) : D i ⊆ s₀ ∨ D i ⊆ s₁ :=
    isPreconnected_iff_subset_of_disjoint_closed.mp (hD i)
      s₀ s₁ hs₀ hs₁ (hcover i) (hinter i)
  let I : Set ι := {i | D i ⊆ s₀}
  have hleft (i : ι) (hi : i ∈ I) : D i ⊆ s₀ ∧ Disjoint (D i) s₁ := by
    refine ⟨hi, disjoint_left.mpr ?_⟩
    intro x hx hx₁
    have h : x ∈ D i ∩ (s₀ ∩ s₁) := ⟨hx, hi hx, hx₁⟩
    simp only [hinter i, mem_empty_iff_false] at h
  have hright (i : ι) (hi : i ∉ I) : D i ⊆ s₁ ∧ Disjoint (D i) s₀ := by
    have hs := (kH i).resolve_left hi
    refine ⟨hs, disjoint_left.mpr ?_⟩
    intro x hx hx₀
    have h : x ∈ D i ∩ (s₀ ∩ s₁) := ⟨hx, hx₀, hs hx⟩
    simp only [hinter i, mem_empty_iff_false] at h
  refine ⟨I, hleft, hright, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hx₀⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      by_cases hi : i ∈ I
      · exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
      · exact ((disjoint_left.mp (hright i hi).2) hxi hx₀).elim
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i.val, hxi⟩, (hleft i i.property).1 hxi⟩
  · ext x
    constructor
    · rintro ⟨hx, hx₁⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      by_cases hi : i ∈ I
      · exact ((disjoint_left.mp (hleft i hi).2) hxi hx₁).elim
      · exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion.mpr ⟨i.val, hxi⟩, (hright i i.property).1 hxi⟩
end Set
end
section
open Set
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qa F]
theorem acQo
    {R : Set E} {R' : Set F} (H : R ≃ₜ R') (A : E → ℝ) (B : F → ℝ)
    (ju : ∀ y : R, B (H y) = A y) (x : R)
    (hlo : (x : E) ∈ closure (R ∩ {y | A y < A x}))
    (hhi : (x : E) ∈ closure (R ∩ {y | A x < A y})) :
    (H x : F) ∈ closure (R' ∩ {y | B y < B (H x)}) ∧
      (H x : F) ∈ closure (R' ∩ {y | B (H x) < B y}) := by
  have a1i : x ∈ closure ((Subtype.val : R → E) ⁻¹' {y | A y < A x}) := by
    rwa [closure_subtype, Subtype.image_preimage_val]
  have bn4 : x ∈ closure ((Subtype.val : R → E) ⁻¹' {y | A x < A y}) := by
    rwa [closure_subtype, Subtype.image_preimage_val]
  have hcont : Qc (fun y : R => (H y : F)) :=
    continuous_subtype_val.comp H.continuous
  constructor
  · apply hcont.continuousWithinAt.mem_closure a1i
    intro y hy
    refine ⟨(H y).property, ?_⟩
    change B (H y) < B (H x)
    rw [ju y, ju x]
    exact hy
  · apply hcont.continuousWithinAt.mem_closure bn4
    intro y hy
    refine ⟨(H y).property, ?_⟩
    change B (H x) < B (H y)
    rw [ju y, ju x]
    exact hy
end Homeomorph
end
section
open Set
namespace Set
variable {X : Type*} [Qa X]
theorem IsCompact.acMe
    {S : Set X} (hS : Qg S) (hconn : IsConnected S)
    {f : X → ℝ} (hf : Qe f S) (hzero : ∀ x ∈ S, f x ≠ 0) :
    ∃ η : ℝ, 0 < η ∧
      ((∀ x ∈ S, η ≤ f x) ∨ ∀ x ∈ S, f x ≤ -η) := by
  have horder := (hconn.isPreconnected.image f hf).ordConnected
  have hnot : (0 : ℝ) ∉ f '' S := by
    rintro ⟨x, hx, amE⟩
    exact hzero x hx amE
  obtain ⟨a, ha⟩ := hconn.nonempty
  obtain ⟨η, hη, hbound⟩ := hS.exists_forall_le' hf.abs
    (a := (0 : ℝ)) (fun x hx => abs_pos.mpr (hzero x hx))
  refine ⟨η, hη, ?_⟩
  rcases lt_or_gt_of_ne (hzero a ha) with hneg | hpos
  · right
    intro x hx
    have hxneg : f x < 0 := by
      by_contra h
      exact hnot (horder.out (mem_image_of_mem f ha) (mem_image_of_mem f hx)
        ⟨hneg.le, le_of_not_gt h⟩)
    have h := hbound x hx
    rw [abs_of_neg hxneg] at h
    linarith
  · left
    intro x hx
    have hxpos : 0 < f x := by
      by_contra h
      exact hnot (horder.out (mem_image_of_mem f hx) (mem_image_of_mem f ha)
        ⟨le_of_not_gt h, hpos.le⟩)
    simpa only [abs_of_pos hxpos] using hbound x hx
end Set
end
section
open Set
theorem Set.Finite.m6x {K E : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E] {s : Set E} (hs : s.Finite) :
    ∃ L : E →ₗ[K] K, InjOn L s := by
  let : Finite s := hs.to_subtype
  let I := {p : s × s // p.1 ≠ p.2}
  let d : I → E := fun p => p.val.1.val - p.val.2.val
  have hd : ∀ p, d p ≠ 0 := fun p => sub_ne_zero.mpr
    (fun h => p.property (Subtype.ext h))
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) d hd
  refine ⟨L, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  let p : I := ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩
  have hp := hL p
  exact hp (by change L (x - y) = 0; rw [map_sub, hxy, sub_self])
theorem Polygon.acRk {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (P : Polygon E (n + 3)) (hinj : Function.Injective P) :
    ∃ (L : E →ₗ[ℝ] ℝ) (i : Fin (n + 3)),
      Function.Injective (fun j => L (P j)) ∧ ∀ j, j ≠ i → L (P j) < L (P i) := by
  obtain ⟨L, hL⟩ := (finite_range P).m6x (K := ℝ)
  have hi : Function.Injective (fun j => L (P j)) :=
    fun i j hij => hinj (hL (mem_range_self i) (mem_range_self j) hij)
  obtain ⟨i, _, hmax⟩ := Finset.univ.exists_max_image (fun j => L (P j))
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 3))).Nonempty)
  exact ⟨L, i, hi, fun j hji => lt_of_le_of_ne (hmax j (Finset.mem_univ _))
    (fun h => hji (hi h))⟩
end
section
open Set
theorem Function.Injective.rJC {E : Type*} {f : E → E}
    (hf : Function.Injective f) {s t : Set E} (hfix : ∀ x ∈ t, f x = x) :
    (f '' s) ∩ t = s ∩ t := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hyt⟩
    have heq : x = y := hf (hxy.trans (hfix y hyt).symm)
    exact ⟨heq ▸ hx, hyt⟩
  · intro hy
    exact ⟨⟨y, hy.1, hfix y hy.2⟩, hy.2⟩
namespace Set
theorem rJD {E : Type*} {S : Set E} (A : E → ℝ)
    (f : E → E) (aD3 : ∀ x ∈ S, A x ≤ A (f x))
    (hfix : ∀ x ∈ S, A x < 0 → f x = x) {c : ℝ} (hc : c < 0) :
    (f '' S) ∩ {x | A x = c} = S ∩ {x | A x = c} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hxA⟩
    have hxneg : A x < 0 := (aD3 x hx).trans_lt (hxA ▸ hc)
    exact ⟨(hfix x hx hxneg).symm ▸ hx, hxA⟩
  · intro hy
    exact ⟨⟨y, hy.1, hfix y hy.1 (hy.2 ▸ hc)⟩, hy.2⟩
end Set
end
section
open Set
namespace Homeomorph
theorem rJL {E : Type*} [Qa E]
    {B S C : Set E} {I : Set ℝ} (H : (B ×ˢ I : Set (E × ℝ)) ≃ₜ S)
    (A : E → ℝ) {α : ℝ} (hbase : ∀ x ∈ B, A x = α)
    (ju : ∀ p, A (H p) = (p : E × ℝ).2) (hC : InjOn A C)
    {l : E} (hlB : l ∈ B) (hlC : l ∈ C)
    (abf : ∀ (t : ℝ) (ht : t ∈ I), (H ⟨(l, t), ⟨hlB, ht⟩⟩ : E) ∈ C)
    (p : (B ×ˢ I : Set (E × ℝ))) : (p : E × ℝ).1 ∈ C ↔ (H p : E) ∈ C := by
  let q : (B ×ˢ I : Set (E × ℝ)) := ⟨(l, (p : E × ℝ).2), ⟨hlB, p.property.2⟩⟩
  constructor
  · intro hpC
    have hpl : (p : E × ℝ).1 = l := hC hpC hlC
      ((hbase _ p.property.1).trans (hbase l hlB).symm)
    have hpq : p = q := Subtype.ext (Prod.ext hpl rfl)
    rw [hpq]
    exact abf _ p.property.2
  · intro hpC
    have hH : H p = H q := Subtype.ext (hC hpC (abf _ p.property.2)
      ((ju p).trans (ju q).symm))
    have hpl : (p : E × ℝ).1 = l :=
      congrArg (fun z : (B ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) (H.injective hH)
    exact hpl.symm ▸ hlC
end Homeomorph
end
section
namespace Set
variable {X α : Type*} [PartialOrder α]
theorem abR7 (A : X → α) {c : α} {B T d : Set X}
    (hB : B ⊆ {x | A x ≤ c}) (hT : T ⊆ {x | c ≤ A x})
    (j8 : T ∩ {x | A x = c} = d) (hdB : d ⊆ B) : B ∩ T = d := by
  apply Subset.antisymm
  · intro x hx
    exact j8.subset ⟨hx.2, le_antisymm (hB hx.1) (hT hx.2)⟩
  · intro x hx
    exact ⟨hdB hx, (j8.symm.subset hx).1⟩
end Set
end
section
open Set AffineMap
namespace bbn
noncomputable def height (a b : ℝ × ℝ) (x : ℝ) : ℝ :=
  lineMap a.2 b.2 ((x - a.1) / (b.1 - a.1))
theorem eA6 (a b : ℝ × ℝ) : Qc (height a b) := by
  unfold height
  simp only [lineMap_apply_module', smul_eq_mul]
  fun_prop
theorem rF8 (a b : ℝ × ℝ) : height a b a.1 = a.2 := by
  simp [height]
theorem rF9 {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) :
    height a b b.1 = b.2 := by
  simp [height, sub_ne_zero.mpr hab.symm]
private theorem c8C {a b x : ℝ} (hab : a ≠ b) :
    lineMap a b ((x - a) / (b - a)) = x := by
  rw [lineMap_apply_module']
  simp only [smul_eq_mul]
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)]
  ring
private theorem acRp {a b t : ℝ} (hab : a ≠ b) :
    (lineMap a b t - a) / (b - a) = t := by
  rw [lineMap_apply_module']
  simp only [smul_eq_mul, add_sub_cancel_right]
  exact mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)
theorem acRq {a b : ℝ × ℝ} (hab : a.1 ≠ b.1) (x : ℝ) :
    (x, height a b x) = lineMap a b ((x - a.1) / (b.1 - a.1)) := by
  apply Prod.ext
  · exact (c8C hab).symm
  · exact (snd_lineMap _ _ _).symm
theorem ccR {a b q : ℝ × ℝ} (hab : a.1 ≠ b.1) :
    q ∈ segment ℝ a b ↔ q.1 ∈ uIcc a.1 b.1 ∧ q.2 = height a b q.1 := by
  constructor
  · intro hq
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    constructor
    · rw [fst_lineMap, ← segment_eq_uIcc, segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    · rw [snd_lineMap, height, fst_lineMap, acRp hab]
  · rintro ⟨hq, ju⟩
    have ht : (q.1 - a.1) / (b.1 - a.1) ∈ Icc (0 : ℝ) 1 := by
      rcases lt_or_gt_of_ne hab with hab | hba
      · rw [uIcc_of_le hab.le] at hq
        exact ⟨div_nonneg (sub_nonneg.mpr hq.1) (sub_pos.mpr hab).le,
          (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hq.2 _)⟩
      · rw [uIcc_of_ge hba.le] at hq
        exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hq.2) (sub_neg.mpr hba).le,
          (div_le_one_of_neg (sub_neg.mpr hba)).mpr (sub_le_sub_right hq.1 _)⟩
    rw [segment_eq_image_lineMap]
    refine ⟨_, ht, ?_⟩
    rw [← acRq hab, ← ju]
end bbn
end
section
open Set
namespace Set
variable {X ι : Type*} [Qa X]
theorem acRx {s₀ s₁ : Set X}
    (hs₀ : IsClosed s₀) (hs₁ : IsClosed s₁) (q : X) (hq : q ∈ s₀ ∩ s₁)
    (D : ι → Set X) (hD : ∀ i, IsPreconnected (D i \ {q}))
    (hcover : ∀ i, D i ⊆ s₀ ∪ s₁)
    (hinter : ∀ i, D i ∩ (s₀ ∩ s₁) ⊆ {q}) :
    ∃ I : Set ι,
      (∀ i ∈ I, D i ⊆ s₀ ∧ D i ∩ s₁ ⊆ {q}) ∧
      (∀ i ∉ I, D i ⊆ s₁ ∧ D i ∩ s₀ ⊆ {q}) ∧
      (((⋃ i, D i) ∩ s₀) ∪ {q}) = (⋃ i : I, D i) ∪ {q} ∧
      (((⋃ i, D i) ∩ s₁) ∪ {q}) = (⋃ i : (Iᶜ : Set ι), D i) ∪ {q} := by
  have kH (i : ι) : D i \ {q} ⊆ s₀ \ s₁ ∨ D i \ {q} ⊆ s₁ \ s₀ := by
    have hdisj : (D i \ {q}) ∩ (s₀ ∩ s₁) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hx.1.2 (hinter i ⟨hx.1.1, hx.2⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp (hD i) s₀ s₁ hs₀ hs₁
        (sdiff_subset.trans (hcover i)) hdisj with h | h
    · exact Or.inl (fun x hx => ⟨h hx, fun hx₁ => hx.2 (hinter i ⟨hx.1, h hx, hx₁⟩)⟩)
    · exact Or.inr (fun x hx => ⟨h hx, fun hx₀ => hx.2 (hinter i ⟨hx.1, hx₀, h hx⟩)⟩)
  let I : Set ι := {i | D i \ {q} ⊆ s₀ \ s₁}
  have hleft (i : ι) (hi : i ∈ I) : D i ⊆ s₀ ∧ D i ∩ s₁ ⊆ {q} := by
    constructor
    · intro x hx
      by_cases hxq : x = q
      · exact hxq.symm ▸ hq.1
      · exact (hi ⟨hx, hxq⟩).1
    · intro x hx
      by_contra hxq
      exact (hi ⟨hx.1, hxq⟩).2 hx.2
  have hright (i : ι) (hi : i ∉ I) : D i ⊆ s₁ ∧ D i ∩ s₀ ⊆ {q} := by
    have h := (kH i).resolve_left hi
    constructor
    · intro x hx
      by_cases hxq : x = q
      · exact hxq.symm ▸ hq.2
      · exact (h ⟨hx, hxq⟩).1
    · intro x hx
      by_contra hxq
      exact (h ⟨hx.1, hxq⟩).2 hx.2
  refine ⟨I, hleft, hright, ?_, ?_⟩
  · ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.1
        by_cases hi : i ∈ I
        · exact Or.inl (mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
        · exact Or.inr ((hright i hi).2 ⟨hxi, hx.2⟩)
      · exact Or.inr hx
    · rintro (hx | hx)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        exact Or.inl ⟨mem_iUnion.mpr ⟨i.val, hxi⟩, (hleft i i.property).1 hxi⟩
      · exact Or.inr hx
  · ext x
    constructor
    · rintro (hx | hx)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx.1
        by_cases hi : i ∈ I
        · exact Or.inr ((hleft i hi).2 ⟨hxi, hx.2⟩)
        · exact Or.inl (mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩)
      · exact Or.inr hx
    · rintro (hx | hx)
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
        exact Or.inl ⟨mem_iUnion.mpr ⟨i.val, hxi⟩, (hright i i.property).1 hxi⟩
      · exact Or.inr hx
end Set
end
section
open Set
namespace Set
end Set
namespace Homeomorph
variable {X : Type*} [Qa X]
theorem acRg (H : X ≃ₜ X) {R s d : Set X} {A : X → ℝ}
    (hfix : ∀ x ∈ R, H x = x) (hd : d ⊆ {x | A x = 0}) {c : ℝ} (hc : c ≠ 0) :
    (R ∩ {x | A x = c}) ∩ (H '' (s ∪ d)) = (R ∩ {x | A x = c}) ∩ s := by
  ext y
  constructor
  · rintro ⟨hy, x, hx, hxy⟩
    have hxy' : x = y := H.injective (hxy.trans (hfix y hy.1).symm)
    subst x
    rcases hx with hys | hyd
    · exact ⟨hy, hys⟩
    · exact (hc (hy.2.symm.trans (hd hyd))).elim
  · intro hy
    exact ⟨hy.1, y, Or.inl hy.2, hfix y hy.1.1⟩
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {E : Type*} [Qa E]
theorem acR1
    {S s s' d : Set E} (H : E ≃ₜ E) (A : E → ℝ)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {y | A y = 0})
    (aD3 : ∀ y ∈ s, A y ≤ A (H y))
    {x : E} (hxs : x ∈ s) (hxA : 0 < A x) (hfix : H x = x)
    (hsource : x ∈ closure (S ∩ {y | A x < A y})) :
    x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hxnot : x ∉ s' := fun hx => hxA.ne' (j8 ⟨hxs, hx⟩)
  have hlocal : x ∈ closure (s ∩ {y | A x < A y}) := by
    apply closure_mono _ (hs'.isOpen_compl.inter_closure ⟨hxnot, hsource⟩)
    intro y hy
    exact ⟨(hunion.symm.subset hy.2.1).resolve_right hy.1, hy.2.2⟩
  have hmap : MapsTo H (s ∩ {y | A x < A y})
      ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
    intro y hy
    exact ⟨⟨y, Or.inl hy.1, rfl⟩, hy.2.trans_le (aD3 y hy.1)⟩
  have h := H.continuous.continuousWithinAt.mem_closure hlocal hmap
  rwa [hfix] at h
end Homeomorph
end
section
open Set
namespace Homeomorph
variable {X : Type*} [Qa X] {S : Set X}
private theorem rFv (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) :
    letI := Classical.propDecidable
    Qc (Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S) : X → X) := by
  classical
  let f : X → X := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S)
  have hfS : Qe f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl S) x.property
  have hfix : EqOn f id (closure Sᶜ) := by
    intro x hx
    by_cases hxS : x ∈ S
    · have cW : x ∈ frontier S := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨subset_closure hxS, hx⟩
      simpa [f, Equiv.Perm.extendDomain_apply_subtype _ _ hxS] using
        congrArg Subtype.val (he ⟨x, hxS⟩ cW)
    · exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hxS
  have hcover : S ∪ closure Sᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  have hcont := hfS.union_of_isClosed (continuous_id.continuousOn.congr hfix)
    hS isClosed_closure
  rw [hcover] at hcont
  exact continuousOn_univ.mp hcont
noncomputable def aY7 (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) : X ≃ₜ X := by
  classical
  refine
    { toEquiv := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl S)
      continuous_toFun := rFv e hS he
      continuous_invFun := rFv e.symm hS ?_ }
  intro x hx
  apply e.injective
  rw [e.apply_symm_apply, he x hx]
theorem bBo (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∈ S) :
    e.aY7 hS he x = (e ⟨x, hx⟩ : X) := by
  classical
  exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl S) hx
theorem b7E (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∉ S) :
    e.aY7 hS he x = x := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype _ _ hx
theorem ga1 (e : S ≃ₜ S) (hS : IsClosed S)
    (he : ∀ x : S, (x : X) ∈ frontier S → e x = x) {x : X} (hx : x ∈ frontier S) :
    e.aY7 hS he x = x := by
  rw [e.bBo hS he (hS.frontier_subset hx)]
  exact congrArg Subtype.val (he _ hx)
end Homeomorph
end
section
open Set
namespace Homeomorph
theorem ftN {X Y : Type*} [Qa X] [T2Space X]
    [Qa Y] [T2Space Y] {s u : Set X} {t v : Set Y}
    (hs : Qg s) (hu : Qg u) (e : s ≃ₜ t) (f : u ≃ₜ v)
    (adq : ∀ x : s, (x : X) ∈ u ↔ (e x : Y) ∈ v)
    (hagree : ∀ (x : X) (hxs : x ∈ s) (hxu : x ∈ u),
      (e ⟨x, hxs⟩ : Y) = (f ⟨x, hxu⟩ : Y)) :
    ∃ H : (s ∪ u : Set X) ≃ₜ (t ∪ v : Set Y),
      (∀ x : s, (H ⟨x, Or.inl x.property⟩ : Y) = e x) ∧
      (∀ x : u, (H ⟨x, Or.inr x.property⟩ : Y) = f x) := by
  classical
  let F : (s ∪ u : Set X) → (t ∪ v : Set Y) := fun x =>
    if hx : (x : X) ∈ s then ⟨e ⟨x, hx⟩, Or.inl (e ⟨x, hx⟩).property⟩
    else ⟨f ⟨x, x.property.resolve_left hx⟩,
      Or.inr (f ⟨x, x.property.resolve_left hx⟩).property⟩
  have hFs (x : s) : F ⟨x, Or.inl x.property⟩ =
      ⟨e x, Or.inl (e x).property⟩ := by
    simp only [F, dif_pos x.property]
  have hFu (x : u) : F ⟨x, Or.inr x.property⟩ =
      ⟨f x, Or.inr (f x).property⟩ := by
    by_cases hx : (x : X) ∈ s
    · apply Subtype.ext
      simpa only [F, dif_pos hx] using hagree x hx x.property
    · simp only [F, dif_neg hx]
  let S : Set (s ∪ u : Set X) := {x | (x : X) ∈ s}
  let U : Set (s ∪ u : Set X) := {x | (x : X) ∈ u}
  have hcS : Qe F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qc (fun x : S =>
        (⟨e ⟨x.val.val, x.property⟩, Or.inl (e ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFs ⟨x.val.val, x.property⟩
  have hcU : Qe F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qc (fun x : U =>
        (⟨f ⟨x.val.val, x.property⟩, Or.inr (f ⟨x.val.val, x.property⟩).property⟩ :
          (t ∪ v : Set Y))) := by fun_prop
    convert hc using 1
    funext x
    exact hFu ⟨x.val.val, x.property⟩
  have hcover : S ∪ U = univ := by
    apply eq_univ_of_forall
    intro x
    exact x.property
  have hc : Qc F := by
    have h := hcS.union_of_isClosed hcU
      (hs.isClosed.preimage continuous_subtype_val) (hu.isClosed.preimage continuous_subtype_val)
    rw [hcover] at h
    exact continuousOn_univ.mp h
  have mD (x : s) (y : u) (hxy : (e x : Y) = f y) : (x : X) = y := by
    have hxu : (x : X) ∈ u := (adq x).mpr (hxy.symm ▸ (f y).property)
    have heq : f ⟨x, hxu⟩ = f y := Subtype.ext ((hagree x x.property hxu).symm.trans hxy)
    exact congrArg Subtype.val (f.injective heq)
  have hinj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact congrArg (fun z : s => (z : X)) (e.injective (Subtype.ext heq))
    · have heq := congrArg Subtype.val hxy
      rw [hFs ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact mD ⟨x, hx⟩ ⟨y, hy⟩ heq
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFs ⟨y, hy⟩] at heq
      exact (mD ⟨y, hy⟩ ⟨x, hx⟩ heq.symm).symm
    · have heq := congrArg Subtype.val hxy
      rw [hFu ⟨x, hx⟩, hFu ⟨y, hy⟩] at heq
      exact congrArg (fun z : u => (z : X)) (f.injective (Subtype.ext heq))
  have hsurj : Function.Surjective F := by
    intro y
    rcases y.property with hy | hy
    · let x := e.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inl x.property⟩, ?_⟩
      rw [hFs]
      apply Subtype.ext
      exact congrArg (fun z : t => (z : Y)) (e.apply_symm_apply ⟨y, hy⟩)
    · let x := f.symm ⟨y, hy⟩
      refine ⟨⟨x, Or.inr x.property⟩, ?_⟩
      rw [hFu]
      apply Subtype.ext
      exact congrArg (fun z : v => (z : Y)) (f.apply_symm_apply ⟨y, hy⟩)
  let : CompactSpace (s ∪ u : Set X) := isCompact_iff_compactSpace.mp (hs.union hu)
  let H := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)
  exact ⟨H, fun x => congrArg Subtype.val (hFs x), fun x => congrArg Subtype.val (hFu x)⟩
end Homeomorph
end
section
open unitInterval
namespace ContinuousMap
theorem acIm (B Y : Type*) [Qa B]
    [LocallyCompactSpace B] [Qa Y] [ContractibleSpace Y] :
    ContractibleSpace C(B, Y) := by
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic Y
  apply (contractible_iff_id_nullhomotopic C(B, Y)).mpr
  refine ⟨ContinuousMap.const B y, ⟨{
    toFun := fun z => ⟨fun b => H (z.1, z.2 b),
      H.continuous.comp (continuous_const.prodMk z.2.continuous)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · apply continuous_of_continuous_uncurry
    exact H.continuous.comp (continuous_fst.fst.prodMk
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
  · intro f
    ext b
    exact H.apply_zero (f b)
  · intro f
    ext b
    exact H.apply_one (f b)
end ContinuousMap
end
section
open Set
open scoped NNReal
theorem LipschitzWith.iY9 {E : Type*}
    [Qd E] [Qh ℝ E] [CompleteSpace E]
    {u : E → E} {L : ℝ≥0} (hu : LipschitzWith L u) (hL : L < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + u x := by
  let e := ContinuousLinearEquiv.refl ℝ E
  have ha : ApproximatesLinearOn (fun x => x + u x) (e : E →L[ℝ] E) univ L := by
    intro x _ y _
    change ‖x + u x - (y + u y) - (x - y)‖ ≤ (L : ℝ) * ‖x - y‖
    rw [show x + u x - (y + u y) - (x - y) = u x - u y by abel]
    exact hu.norm_sub_le x y
  have cQ : Subsingleton E ∨ L < ‖(e.symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [e] using hL)
  exact ⟨ha.toHomeomorph (fun x => x + u x) cQ, fun _ => rfl⟩
theorem LipschitzWith.acIM {E : Type*}
    [Qd E] [Qh ℝ E]
    {u : E → E} {L : ℝ≥0} (hu : LipschitzWith L u) {t : ℝ}
    (ht : |t| * (L : ℝ) ≤ 1 / 2) :
    AntilipschitzWith 2 (fun x => x + t • u x) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  have yJ : ‖t • (u x - u y)‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |t| * ((L : ℝ) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hu.norm_sub_le x y) (abs_nonneg t)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have htri : ‖x - y‖ ≤ ‖(x + t • u x) - (y + t • u y)‖ + ‖t • (u x - u y)‖ := by
    calc
      _ = ‖((x + t • u x) - (y + t • u y)) - t • (u x - u y)‖ := by
        congr 1
        simp only [smul_sub]
        abel
      _ ≤ _ := _root_.norm_sub_le _ _
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  linarith
end
section
open Set Topology
namespace Homeomorph
variable {E : Type*} [Qd E] {U : Set E}
theorem niI (e : U ≃ₜ U) (hU : IsOpen U)
    {b : E → ℝ} (hb : Qc b) (aDA : EqOn b (fun _ => 0) Uᶜ)
    (hbound : ∀ x : U, ‖(e x : E) - x‖ ≤ b x) :
    letI := Classical.propDecidable
    Qc (Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U) : E → E) := by
  classical
  let f : E → E := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
  have hfU : Qe f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp e.continuous using 1
    ext x
    exact Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl U) x.property
  have ahv (x : E) : ‖f x - x‖ ≤ b x := by
    by_cases hx : x ∈ U
    · rw [show f x = (e ⟨x, hx⟩ : E) from
        Equiv.Perm.extendDomain_apply_subtype e.toEquiv (Equiv.refl U) hx]
      exact hbound ⟨x, hx⟩
    · have hfix : f x = x :=
        Equiv.Perm.extendDomain_apply_not_subtype e.toEquiv (Equiv.refl U) hx
      simp only [hfix, sub_self, norm_zero, aDA hx, le_refl]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact hfU.continuousAt (hU.mem_nhds hx)
  · have hfix : f x = x :=
      Equiv.Perm.extendDomain_apply_not_subtype e.toEquiv (Equiv.refl U) hx
    have hb0 : Filter.Tendsto b (𝓝 x) (𝓝 0) := by
      simpa only [aDA hx] using hb.continuousAt.tendsto (x := x)
    have hdelta : Filter.Tendsto (fun y => f y - y) (𝓝 x) (𝓝 0) :=
      squeeze_zero_norm ahv hb0
    change Filter.Tendsto f (𝓝 x) (𝓝 (f x))
    rw [hfix]
    simpa only [id_eq, sub_add_cancel, zero_add] using hdelta.add continuous_id.continuousAt
noncomputable def acIu (e : U ≃ₜ U) (hU : IsOpen U)
    {b : E → ℝ} (hb : Qc b) (aDA : EqOn b (fun _ => 0) Uᶜ)
    (hbound : ∀ x : U, ‖(e x : E) - x‖ ≤ b x)
    (eS2 : ∀ x : U, ‖(e.symm x : E) - x‖ ≤ b x) : E ≃ₜ E := by
  classical
  exact
    { toEquiv := Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
      continuous_toFun := e.niI hU hb aDA hbound
      continuous_invFun :=
        e.symm.niI hU hb aDA eS2 }
end Homeomorph
end
section
namespace Finset
variable {V : Type*} [Qi V]
def cwz (c : V → Bool) (e : Finset V) : Prop :=
  ∃ x y, c x ≠ c y ∧ e = {x, y}
theorem cwz.card {c : V → Bool} {e : Finset V}
    (he : cwz c e) : e.card = 2 := by
  obtain ⟨x, y, hxy, rfl⟩ := he
  exact card_pair (fun h => hxy (congrArg c h))
theorem gfe {e f t : Finset V} (he : e.card = 2) (hf : f.card = 2)
    (ht : t.card = 3) (het : e ⊆ t) (hft : f ⊆ t) (hne : e ≠ f) : e ∪ f = t := by
  have hfne : ¬f ⊆ e := by
    intro hfe
    exact hne (eq_of_subset_of_card_le hfe (by omega)).symm
  have hes : e ⊂ e ∪ f := ssubset_iff_subset_ne.mpr ⟨subset_union_left, by
    intro heq
    exact hfne (heq.symm ▸ subset_union_right)⟩
  have hcard := card_lt_card hes
  exact eq_of_subset_of_card_le (union_subset het hft) (by omega)
private theorem rLa (c : V → Bool) {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dmY : c x ≠ c y) (hcz : c z = c x) :
    ∃! f : Finset V, cwz c f ∧ f ⊆ {x, y, z} ∧ f ≠ {x, y} := by
  refine ⟨{z, y}, ⟨⟨z, y, by simpa only [hcz] using dmY, rfl⟩, ?_, ?_⟩, ?_⟩
  · simp [insert_subset_iff]
  · intro heq
    have hz : z ∈ ({x, y} : Finset V) := heq ▸ mem_insert_self z {y}
    simp only [mem_insert, mem_singleton] at hz
    exact hz.elim (Ne.symm hxz) (Ne.symm hyz)
  · rintro f ⟨⟨u, v, huv, rfl⟩, hf, hne⟩
    have hu : u = x ∨ u = y ∨ u = z := by
      simpa only [mem_insert, mem_singleton] using hf (mem_insert_self u {v})
    have hv : v = x ∨ v = y ∨ v = z := by
      simpa only [mem_insert, mem_singleton] using hf (mem_insert_of_mem (mem_singleton_self v))
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all only [ne_eq, not_true_eq_false, not_false_eq_true, pair_comm]
theorem cwz.i4L {c : V → Bool} {e t : Finset V}
    (he : cwz c e) (ht : t.card = 3) (het : e ⊆ t) :
    ∃! f : Finset V, cwz c f ∧ f ⊆ t ∧ f ≠ e := by
  have hdiff : (t \ e).card = 1 := by
    rw [card_sdiff_of_subset het, ht, he.card]
  obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
  have hzt : z ∈ t \ e := hz ▸ mem_singleton_self z
  have hte : t = insert z e := by
    rw [← union_sdiff_of_subset het, hz, union_singleton]
  obtain ⟨x, y, dmY, rfl⟩ := he
  have hxy : x ≠ y := fun h => dmY (congrArg c h)
  have hxz : x ≠ z := by
    intro heq
    exact (mem_sdiff.mp hzt).2 (heq ▸ mem_insert_self x {y})
  have hyz : y ≠ z := by
    intro heq
    exact (mem_sdiff.mp hzt).2 (heq ▸ mem_insert_of_mem (mem_singleton_self y))
  have mYi : c z = c x ∨ c z = c y := by
    cases hx : c x <;> cases hy : c y <;> cases hz : c z <;> simp_all
  rcases mYi with nlx | nlx
  · have acVJ : t = {x, y, z} := by
      rw [hte]
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    simpa only [← acVJ] using
      rLa c hxy hxz hyz dmY nlx
  · have acVK : t = {y, x, z} := by
      rw [hte]
      ext v
      simp only [mem_insert, mem_singleton]
      tauto
    rw [pair_comm x y]
    simpa only [← acVK] using
      rLa c hxy.symm hyz hxz dmY.symm nlx
theorem cwz.rG2 {c : V → Bool} {e f g t : Finset V}
    (he : cwz c e) (hf : cwz c f)
    (hg : cwz c g) (ht : t.card = 3)
    (het : e ⊆ t) (hft : f ⊆ t) (hgt : g ⊆ t) (hne : e ≠ f) : g = e ∨ g = f := by
  by_cases hge : g = e
  · exact Or.inl hge
  · exact Or.inr ((he.i4L ht het).unique
      ⟨hg, hgt, hge⟩ ⟨hf, hft, hne.symm⟩)
end Finset
end
section
open Set Filter
open scoped Topology
theorem acUI {A U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hdis : Disjoint U V) (hcover : Aᶜ = U ∪ V)
    (hzero : (0, 0) ∈ closure V)
    (hlocal : ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      q ∈ A ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0))
    (abH : ∀ t : ℝ, 0 < t → (-t, -t) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo 0 δ ×ˢ Ioo 0 δ ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let B : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) δ
  let L : Set (ℝ × ℝ) := Ioo (-δ) 0 ×ˢ Ioo (-δ) δ
  let D : Set (ℝ × ℝ) := Ioo (-δ) δ ×ˢ Ioo (-δ) 0
  let R : Set (ℝ × ℝ) := Ioo 0 δ ×ˢ Ioo 0 δ
  have oq (q : ℝ × ℝ) (hq : q ∈ B) :
      q ∈ A ↔ 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (q.1 = 0 ∨ q.2 = 0) := by
    apply hball
    simpa only [B, ← ball_prod_same, Real.ball_eq_Ioo, zero_sub, zero_add] using hq
  have nk0 : L ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B := ⟨⟨hq.1.1, hq.1.2.trans hδ⟩, hq.2⟩
    exact (not_le_of_gt hq.1.2) ((oq q hqb).mp hqa).1
  have dlG : D ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B := ⟨hq.1, hq.2.1, hq.2.2.trans hδ⟩
    exact (not_le_of_gt hq.2.2) ((oq q hqb).mp hqa).2.1
  have nk1 : R ⊆ Aᶜ := by
    intro q hq hqa
    have hqb : q ∈ B :=
      ⟨⟨(neg_lt_zero.mpr hδ).trans hq.1.1, hq.1.2⟩,
        (neg_lt_zero.mpr hδ).trans hq.2.1, hq.2.2⟩
    rcases ((oq q hqb).mp hqa).2.2 with hx | hy
    · exact hq.1.1.ne' hx
    · exact hq.2.1.ne' hy
  have hpoint : (-δ / 2, -δ / 2) ∈ U := by
    simpa only [neg_div] using abH (δ / 2) (half_pos hδ)
  have hL : L ⊆ U :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_left_of_subset_union hU hV hdis
      (nk0.trans (by rw [hcover]))
      ⟨(-δ / 2, -δ / 2), by dsimp [L]; constructor <;> constructor <;> linarith, hpoint⟩
  have hD : D ⊆ U :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_left_of_subset_union hU hV hdis
      (dlG.trans (by rw [hcover]))
      ⟨(-δ / 2, -δ / 2), by dsimp [D]; constructor <;> constructor <;> linarith, hpoint⟩
  obtain ⟨q, hqB, hqV⟩ := mem_closure_iff.mp hzero B (isOpen_Ioo.prod isOpen_Ioo)
    (by dsimp [B]; exact ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, neg_lt_zero.mpr hδ, hδ⟩)
  have hqx : 0 ≤ q.1 := by
    by_contra h
    exact Set.disjoint_left.mp hdis (hL ⟨⟨hqB.1.1, lt_of_not_ge h⟩, hqB.2⟩) hqV
  have hqy : 0 ≤ q.2 := by
    by_contra h
    exact Set.disjoint_left.mp hdis (hD ⟨hqB.1, hqB.2.1, lt_of_not_ge h⟩) hqV
  have rKW : q ∉ A := by
    have : q ∈ Aᶜ := by rw [hcover]; exact Or.inr hqV
    exact this
  have aF3 : q.1 ≠ 0 := fun hx => rKW ((oq q hqB).mpr ⟨hqx, hqy, Or.inl hx⟩)
  have hyne : q.2 ≠ 0 := fun hy => rKW ((oq q hqB).mpr ⟨hqx, hqy, Or.inr hy⟩)
  refine ⟨δ, hδ, ?_⟩
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).subset_right_of_subset_union hU hV hdis
    (nk1.trans (by rw [hcover]))
    ⟨q, ⟨⟨lt_of_le_of_ne hqx aF3.symm, hqB.1.2⟩,
      lt_of_le_of_ne hqy hyne.symm, hqB.2.2⟩, hqV⟩
end
section
open Set
namespace Homeomorph
variable {X : Type*} [Qa X]
theorem ac23 (H : X ≃ₜ X) {s V : Set X}
    (hfix : ∀ x ∈ V, H x = x) : (H '' s) ∩ V = s ∩ V := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hyV⟩
    have hxy' : x = y := H.injective (hxy.trans (hfix y hyV).symm)
    exact ⟨hxy' ▸ hx, hyV⟩
  · intro hy
    exact ⟨⟨y, hy.1, hfix y hy.2⟩, hy.2⟩
theorem ku5 (H : X ≃ₜ X) {s d V : Set X}
    (hfix : ∀ x ∈ V, H x = x) (hdV : Disjoint d V) :
    (H '' (s ∪ d)) ∩ V = s ∩ V := by
  rw [H.ac23 hfix, union_inter_distrib_right,
    hdV.inter_eq, union_empty]
theorem acQy (H : X ≃ₜ X) (A : X → ℝ)
    {s d : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ x, δ ≤ |A x| → H x = x) (hd : d ⊆ {x | A x = 0})
    (I : Set ℝ) (hI : ∀ c ∈ I, δ ≤ |c|) :
    (H '' (s ∪ d)) ∩ A ⁻¹' I = s ∩ A ⁻¹' I := by
  apply H.ku5 (fun x hx => hfix x (hI (A x) hx))
  apply disjoint_left.mpr
  intro x hxd hxI
  have h := hI (A x) hxI
  rw [hd hxd, abs_zero] at h
  exact (not_le_of_gt hδ) h
end Homeomorph
end
section
open Set
namespace dKA
theorem acZd {X : Type*} [Qa X] [CompactSpace X]
    (v : X × ℝ → ℝ) (hv : Qe v (univ ×ˢ Ioo (-1) 1))
    (hunit : ∀ z ∈ univ ×ˢ Ioo (-1) 1, |v z| < 1)
    {delta : ℝ} (_hd : 0 < delta) (hd1 : delta < 1) :
    ∃ a : ℝ, delta < a ∧ a < 1 ∧
      ∀ z ∈ univ ×ˢ Icc (-delta) delta, |v z| < a := by
  let K : Set (X × ℝ) := univ ×ˢ Icc (-delta) delta
  have hK : Qg K := isCompact_univ.prod isCompact_Icc
  have hKU : K ⊆ univ ×ˢ Ioo (-1) 1 := by
    intro z hz
    refine ⟨mem_univ _, ?_⟩
    constructor <;> linarith [hz.2.1, hz.2.2]
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨(delta + 1) / 2, by linarith, by linarith, ?_⟩
    intro z hz
    exact (show z ∈ (∅ : Set (X × ℝ)) from hKe ▸ hz).elim
  · obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn hKne ((hv.mono hKU).abs)
    have hm : max delta |v z| < 1 := max_lt hd1 (hunit z (hKU hz))
    let a := (max delta |v z| + 1) / 2
    have hma : max delta |v z| < a := by dsimp only [a]; linarith
    refine ⟨a, (le_max_left _ _).trans_lt hma, ?_, ?_⟩
    · dsimp only [a]
      linarith
    · intro y hy
      exact (hmax hy).trans_lt ((le_max_right _ _).trans_lt hma)
end dKA
end
section
open Set
open scoped Topology
namespace Set
variable {X : Type*} [Qa X]
theorem IsCompact.kol
    {K U : Set X} (hK : Qg K) (hU : IsOpen U) {f : X → ℝ}
    (hf : Qe f K) (hzero : K ∩ {x | f x = 0} ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, |f x| ≤ δ → x ∈ U := by
  have hcompact : Qg (f '' (K \ U)) :=
    (hK.diff hU).image_of_continuousOn (hf.mono sdiff_subset)
  have hnot : (0 : ℝ) ∉ f '' (K \ U) := by
    rintro ⟨x, hx, hfx⟩
    exact hx.2 (hzero ⟨hx.1, hfx⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hcompact.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨ε / 2, by positivity, ?_⟩
  intro x hx hfx
  by_contra hxU
  have hb : f x ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  exact hball hb ⟨x, ⟨hx, hxU⟩, rfl⟩
end Set
end
section
open Set Metric unitInterval
namespace Geometry.bzq
abbrev Plane := Fin 2 → ℝ
def block : Set (Plane × ℝ) := closedBall (0 : Plane) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
def arn : Set (Plane × ℝ) := sphere (0 : Plane) 1 ×ˢ Ioo (-3 / 4 : ℝ) (3 / 4)
def core : Set (Plane × ℝ) := closedBall (0 : Plane) (1 / 2) ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
def cover : Set (Plane × ℝ) := block ∪ arn
private noncomputable def clamp (t : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) t)
private theorem nml (t : ℝ) : clamp t ∈ Icc (-1 / 2 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
private theorem ac2K {z : Plane × ℝ} (hz : z ∈ cover) : z.1 ∈ closedBall 0 1 := by
  rcases hz with hz | hz
  · exact hz.1
  · exact sphere_subset_closedBall hz.1
theorem abzw : ContractibleSpace cover := by
  let r : C(cover, block) :=
    ⟨fun z => ⟨((z : Plane × ℝ).1, clamp (z : Plane × ℝ).2),
      ac2K (z := (z : Plane × ℝ)) z.property, nml _⟩, by unfold clamp; fun_prop⟩
  let inc : C(block, cover) := ContinuousMap.inclusion subset_union_left
  let H : (ContinuousMap.id cover).Homotopy (inc.comp r) := {
    toFun := fun z => ⟨((z.2 : Plane × ℝ).1,
      (1 - (z.1 : ℝ)) * (z.2 : Plane × ℝ).2 + (z.1 : ℝ) * clamp (z.2 : Plane × ℝ).2), by
      rcases z.2.property with hb | hl
      · exact Or.inl ⟨hb.1, (convex_Icc (-1 / 2 : ℝ) (1 / 2)) hb.2 (nml _)
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)⟩
      · have hc : clamp (z.2 : Plane × ℝ).2 ∈ Ioo (-3 / 4 : ℝ) (3 / 4) := by
          have hh := nml (z.2 : Plane × ℝ).2
          constructor <;> linarith [hh.1, hh.2]
        exact Or.inr ⟨hl.1, (convex_Ioo (-3 / 4 : ℝ) (3 / 4)) hl.2 hc
          (sub_nonneg.mpr z.1.property.2) z.1.property.1 (by ring)⟩⟩
    continuous_toFun := by unfold clamp; fun_prop
    map_zero_left := by intro z; apply Subtype.ext; simp
    map_one_left := by
      intro z
      apply Subtype.ext
      change ((z : Plane × ℝ).1, (1 - (1 : ℝ)) * (z : Plane × ℝ).2 +
        1 * clamp (z : Plane × ℝ).2) = ((z : Plane × ℝ).1, clamp (z : Plane × ℝ).2)
      simp }
  have hcv : Convex ℝ block := (convex_closedBall (0 : Plane) 1).prod
    (convex_Icc (-1 / 2 : ℝ) (1 / 2))
  let : ContractibleSpace block := hcv.contractibleSpace ⟨(0, 0), by
    constructor <;> norm_num [mem_closedBall]⟩
  have aag : (inc.comp r).Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using ((id_nullhomotopic block).comp_left r).comp_right inc
  obtain ⟨p, hp⟩ := aag
  exact (contractible_iff_id_nullhomotopic cover).mpr ⟨p, (show
    (ContinuousMap.id cover).Homotopic (inc.comp r) from ⟨H⟩).trans hp⟩
theorem ac2L :
    closedBall (0 : Plane) 1 \ closedBall (0 : Plane) (1 / 2) =
      (fun z : Plane × ℝ => z.2 • z.1) ''
        (sphere (0 : Plane) 1 ×ˢ Ioc (1 / 2 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨hx, hnot⟩
    have crL : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have rNq : (1 / 2 : ℝ) < ‖x‖ := by
      simpa only [mem_closedBall, dist_zero_right, not_le] using hnot
    have hxpos : 0 < ‖x‖ := by linarith
    refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, rNq, crL⟩, smul_inv_smul₀ (ne_of_gt hxpos) x⟩
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ (ne_of_gt hxpos)]
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have hun : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
    have htn : ‖t • u‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1]), hun, mul_one]
    simp only [mem_sdiff, mem_closedBall, dist_zero_right, htn, not_le]
    exact ⟨ht.2, ht.1⟩
theorem ac2M :
    IsPathConnected (closedBall (0 : Plane) 1 \ closedBall (0 : Plane) (1 / 2)) := by
  rw [ac2L]
  exact ((isPathConnected_sphere (by simp [Plane]) (0 : Plane) zero_le_one).prod
    ((convex_Ioc (1 / 2 : ℝ) 1).isPathConnected ⟨1, by constructor <;> norm_num⟩)).image
      (by fun_prop)
theorem ac2N :
    cover \ core =
      ((closedBall (0 : Plane) 1 \ closedBall (0 : Plane) (1 / 2)) ×ˢ
        Icc (-1 / 2 : ℝ) (1 / 2)) ∪ arn := by
  have ayS : Disjoint arn core := by
    apply Set.disjoint_left.mpr
    intro z hz hc
    have hn : ‖z.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
    have hle : ‖z.1‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hc.1
    linarith
  ext z
  constructor
  · rintro ⟨hz | hz, hnot⟩
    · exact Or.inl ⟨⟨hz.1, fun hx => hnot ⟨hx, hz.2⟩⟩, hz.2⟩
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨Or.inl ⟨hz.1.1, hz.2⟩, fun hc => hz.1.2 hc.1⟩
    · exact ⟨Or.inr hz, fun hc => Set.disjoint_left.mp ayS hz hc⟩
theorem abzx : IsPathConnected (cover \ core) := by
  rw [ac2N]
  have hs : IsPathConnected (sphere (0 : Plane) 1) :=
    isPathConnected_sphere (by simp [Plane]) 0 zero_le_one
  apply (ac2M.prod ((convex_Icc (-1 / 2 : ℝ) (1 / 2)).isPathConnected
    ⟨0, by constructor <;> norm_num⟩)).union
      (hs.prod ((convex_Ioo (-3 / 4 : ℝ) (3 / 4)).isPathConnected
        ⟨0, by constructor <;> norm_num⟩))
  obtain ⟨u, hu⟩ := hs.nonempty
  refine ⟨(u, 0), ⟨⟨⟨sphere_subset_closedBall hu, ?_⟩, by constructor <;> norm_num⟩,
    ⟨hu, by constructor <;> norm_num⟩⟩⟩
  intro hh
  have hn : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
  have hle : ‖u‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hh
  linarith
end Geometry.bzq
end
section
theorem rK5 {n m : ℕ} (i : Fin n) (j : Fin m) :
    finRotate (n * (m + 1)) (finProdFinEquiv (i, j.castSucc)) =
      finProdFinEquiv (i, j.succ) := by
  let := i.neZero
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', finProdFinEquiv_apply_val,
    Fin.val_castSucc, Fin.val_succ]
  rw [Nat.add_mod_mod]
  have hb := (finProdFinEquiv (i, j.succ)).isLt
  change j.val + 1 + (m + 1) * i.val < n * (m + 1) at hb
  rw [Nat.mod_eq_of_lt (by omega)]
  omega
theorem rK6 {n m : ℕ} (i : Fin n) :
    finRotate (n * (m + 1)) (finProdFinEquiv (i, Fin.last m)) =
      finProdFinEquiv (finRotate n i, (0 : Fin (m + 1))) := by
  let := i.neZero
  apply Fin.ext
  simp only [finRotate_apply, Fin.val_add, Fin.val_one', finProdFinEquiv_apply_val,
    Fin.val_last, Fin.val_zero, zero_add, Nat.add_mod_mod]
  calc
    (m + (m + 1) * i.val + 1) % (n * (m + 1)) =
        ((m + 1) * (i.val + 1)) % ((m + 1) * n) := by
      congr 1 <;> ring
    _ = (m + 1) * ((i.val + 1) % n) := Nat.mul_mod_mul_left _ _ _
end
section
open Set Topology
namespace IsLocallyInjective
theorem comp {A B C : Type*} [Qa A] [Qa B]
    {p : B → C} {q : A → B} (hp : IsLocallyInjective p) (hq : IsLocallyInjective q)
    (hcont : Qc q) : IsLocallyInjective (p ∘ q) := by
  intro x
  obtain ⟨U, hU, hxU, iRI⟩ := hp (q x)
  obtain ⟨W, hW, hxW, dls⟩ := hq x
  refine ⟨W ∩ q ⁻¹' U, hW.inter (hU.preimage hcont), ⟨hxW, hxU⟩, ?_⟩
  intro a ha b hb heq
  exact dls ha.1 hb.1 (iRI ha.2 hb.2 heq)
theorem ac1x
    {A B E X : Type*} [Qa A] [Qa B]
    [Qa E] [T2Space E]
    {p : E → X} (hp : IsLocallyInjective p)
    (a : C(A, B)) (ha : IsQuotientMap a)
    (aiS : ∀ b, IsPreconnected (a ⁻¹' {b}))
    (q : B → X) (g : C(A, E)) (hg : ∀ u, p (g u) = q (a u)) :
    ∃ k : C(B, E), (∀ v, p (k v) = q v) ∧
      (∀ u, k (a u) = g u) ∧ range k = range g := by
  classical
  choose r hr using ha.surjective
  have hconst {u v : A} (huv : a u = a v) : g u = g v := by
    apply (T2Space.isSeparatedMap p).constOn_of_comp hp (aiS (a u))
      g.continuous.continuousOn _ (show u ∈ a ⁻¹' {a u} from rfl)
      (show v ∈ a ⁻¹' {a u} from huv.symm)
    intro x hx y hy
    change a x = a u at hx
    change a y = a u at hy
    exact (hg x).trans ((congrArg q (hx.trans hy.symm)).trans (hg y).symm)
  let nmm : B → E := fun b => g (r b)
  have hkg (u : A) : nmm (a u) = g u := hconst (hr (a u))
  have c9r : Qc nmm := ha.continuous_iff.mpr
    (g.continuous.congr (fun u => (hkg u).symm))
  let k : C(B, E) := ⟨nmm, c9r⟩
  refine ⟨k, fun v => (hg (r v)).trans (congrArg q (hr v)), hkg, ?_⟩
  ext e
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := ha.surjective v
    exact ⟨u, (hkg u).symm.trans (congrArg k hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨a u, hkg u⟩
end IsLocallyInjective
end
section
open Set
namespace Set
variable {X : Type*} [Qa X]
theorem rka {E C U D : Set X}
    (hE : IsClosed E) (hC : IsClosed C) (hCE : C ⊆ E)
    (hUC : U ⊆ C) (hCU : interior C ⊆ U)
    (ndq : closure (interior C) = C)
    (hU : IsOpen ((Subtype.val : E → X) ⁻¹' U))
    (htrace : C \ U = D) :
    IsClosed (E \ U) ∧
      interior (E \ U) = interior E \ C ∧
      frontier (E \ U) = (frontier E \ U) ∪ D ∧
      C ∩ (E \ U) = D ∧ C ∪ (E \ U) = E := by
  have himage : (Subtype.val : E → X) ''
      (((Subtype.val : E → X) ⁻¹' U)ᶜ) = E \ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  have hK : IsClosed (E \ U) := by
    rw [← himage]
    exact hE.isClosedEmbedding_subtypeVal.isClosedMap _ hU.isClosed_compl
  have hint : interior (E \ U) = interior E \ C := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨interior_mono sdiff_subset hx, ?_⟩
      intro hxC
      have an3 : x ∈ closure (interior C) := ndq.symm ▸ hxC
      obtain ⟨y, hyK, hyC⟩ := mem_closure_iff.mp an3
        (interior (E \ U)) isOpen_interior hx
      exact (interior_subset hyK).2 (hCU hyC)
    · apply (isOpen_interior.sdiff hC).subset_interior_iff.mpr
      exact fun _ hx => ⟨interior_subset hx.1, fun hu => hx.2 (hUC hu)⟩
  have cW : frontier (E \ U) = (frontier E \ U) ∪ D := by
    rw [← htrace, frontier, hK.closure_eq, hint]
    ext x
    constructor
    · intro hx
      by_cases hxi : x ∈ interior E
      · exact Or.inr ⟨by
          by_contra hxc
          exact hx.2 ⟨hxi, hxc⟩, hx.1.2⟩
      · exact Or.inl ⟨⟨subset_closure hx.1.1, hxi⟩, hx.1.2⟩
    · rintro (hx | hx)
      · exact ⟨⟨hE.frontier_subset hx.1, hx.2⟩, fun hi => hx.1.2 hi.1⟩
      · exact ⟨⟨hCE hx.1, hx.2⟩, fun hi => hi.2 hx.1⟩
  refine ⟨hK, hint, cW, ?_, ?_⟩
  · rw [← htrace]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hCE hx.1, hx.2⟩⟩
  · apply Subset.antisymm (union_subset hCE sdiff_subset)
    intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl (hUC hxU)
    · exact Or.inr ⟨hx, hxU⟩
end Set
end
section
namespace Set
theorem fuZ {X : Type*} {s u b c d q : Set X}
    (hcu : c ⊆ u) (hqb : q ⊆ b) (hsu : s ∩ u = d) (hcd : c ∩ d = q)
    {x : X} (hx : x ∈ s) : x ∈ b ∪ c ↔ x ∈ b := by
  constructor
  · rintro (hxb | hxc)
    · exact hxb
    · have hxd : x ∈ d := hsu ▸ And.intro hx (hcu hxc)
      exact hqb (hcd ▸ And.intro hxc hxd)
  · exact Or.inl
end Set
end
section
open Set
variable {X : Type*} [Qa X] {A U V : Set X}
theorem e1v
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V) (cW : frontier U = A) :
    closure U = Vᶜ := by
  rw [closure_eq_self_union_frontier, cW]
  apply Subset.antisymm
  · rintro x (hxU | hxA) hxV
    · exact Set.disjoint_left.mp hdis hxU hxV
    · have hx : x ∈ Aᶜ := hcover.symm ▸ (Or.inr hxV : x ∈ U ∪ V)
      exact hx hxA
  · intro x hxV
    by_cases hxA : x ∈ A
    · exact Or.inr hxA
    · have hx : x ∈ U ∪ V := hcover ▸ hxA
      exact Or.inl (hx.resolve_right hxV)
theorem acV6
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V)
    (hU : frontier U = A) (hV : frontier V = A) : interior (closure U) = U := by
  have asK : Aᶜ = V ∪ U := hcover.trans (union_comm _ _)
  rw [e1v hcover hdis hU, interior_compl,
    e1v asK hdis.symm hV, compl_compl]
theorem acV7
    (hcover : Aᶜ = U ∪ V) (hdis : Disjoint U V)
    (hU : frontier U = A) (hV : frontier V = A) : frontier (closure U) = A := by
  rw [e1v hcover hdis hU, frontier_compl, hV]
end
section
open Set Metric
variable {E : Type*} [Qd E] [Qh ℝ E]
theorem rIC (hdim : 1 < Module.rank ℝ E) (r : ℝ) :
    IsConnected (closedBall (0 : E) r)ᶜ := by
  by_cases hr : 0 ≤ r
  · let f : ℝ × E → E := fun p => p.1 • p.2
    have hconn : IsConnected (Ioi r ×ˢ sphere (0 : E) 1) :=
      isConnected_Ioi.prod (isConnected_sphere hdim 0 zero_le_one)
    have himage : f '' (Ioi r ×ˢ sphere (0 : E) 1) = (closedBall (0 : E) r)ᶜ := by
      ext y
      constructor
      · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
        have hnorm : ‖u‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hu
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right]
        change ¬ ‖t • u‖ ≤ r
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hr.trans ht.le), hnorm, mul_one]
        exact not_le.mpr ht
      · intro hy
        have cRs : r < ‖y‖ := by
          simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hy
        have hpos : 0 < ‖y‖ := hr.trans_lt cRs
        refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨cRs, ?_⟩, ?_⟩
        · simp only [mem_sphere, dist_zero_right]
          change ‖‖y‖⁻¹ • y‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le),
            inv_mul_cancel₀ hpos.ne']
        · change ‖y‖ • (‖y‖⁻¹ • y) = y
          rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    rw [← himage]
    exact hconn.image f (continuous_fst.smul continuous_snd).continuousOn
  · rw [closedBall_eq_empty.mpr (lt_of_not_ge hr), compl_empty]
    exact isConnected_univ
end
section
open Set
theorem kuP {X : Type*} [Qa X]
    {s t d : Set X} (hts : t ⊆ s) (cW : frontier t ⊆ frontier s ∪ d)
    (hd : d ⊆ interior s) {x : X} (hx : x ∈ t) :
    x ∈ frontier s ↔ x ∈ frontier t ∧ x ∉ d := by
  constructor
  · intro hxs
    exact ⟨⟨subset_closure hx, fun hxt => hxs.2 (interior_mono hts hxt)⟩,
      fun hxd => hxs.2 (hd hxd)⟩
  · rintro ⟨hxt, hxd⟩
    exact (cW hxt).resolve_right hxd
end
section
open Set
namespace Set
theorem abRG {X : Type*}
    (arc disk : Bool × Bool → Set X) {P marks : Set X} (f : X → ℝ)
    (lW : ∀ i, arc (false, i.2) ∪ arc (true, i.1) ⊆ disk i)
    (ace : arc (true, false) ∪ arc (true, true) = P)
    (hpos : disk (false, false) ∪ disk (false, true) ⊆ {x | 0 ≤ f x})
    (hneg : disk (true, false) ∪ disk (true, true) ⊆ {x | f x ≤ 0})
    (hzero : P ∩ {x | f x = 0} ⊆ marks)
    (hmarks : ∀ i : Bool, marks ⊆ arc (true, i)) :
    arc (true, false) = P ∩ {x | 0 ≤ f x} ∧
      arc (true, true) = P ∩ {x | f x ≤ 0} := by
  have hapos : arc (true, false) ⊆ {x | 0 ≤ f x} :=
    fun x hx => hpos (Or.inl (lW (false, false) (Or.inr hx)))
  have eaM : arc (true, true) ⊆ {x | f x ≤ 0} :=
    fun x hx => hneg (Or.inl (lW (true, false) (Or.inr hx)))
  constructor
  · apply Subset.antisymm
    · exact fun x hx => ⟨ace.subset (Or.inl hx), hapos hx⟩
    · intro x hx
      rcases ace.symm.subset hx.1 with hp | hn
      · exact hp
      · exact hmarks false (hzero ⟨hx.1, le_antisymm (eaM hn) hx.2⟩)
  · apply Subset.antisymm
    · exact fun x hx => ⟨ace.subset (Or.inr hx), eaM hx⟩
    · intro x hx
      rcases ace.symm.subset hx.1 with hp | hn
      · exact hmarks true (hzero ⟨hx.1, le_antisymm hx.2 (hapos hp)⟩)
      · exact hn
end Set
end
section
open Set Metric unitInterval
namespace NormedSpace
variable (E : Type*) [Qd E] [Qh ℝ E]
noncomputable def a07 : C(I × sphere (0 : E) 1, closedBall (0 : E) 1) := by
  refine ⟨fun z => ⟨(z.1 : ℝ) • (z.2 : E), ?_⟩, ?_⟩
  · rename_i z
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg z.1.property.1,
      norm_eq_of_mem_sphere z.2, mul_one]
    exact z.1.property.2
  · fun_prop
theorem iWj (z : I × sphere (0 : E) 1) :
    ‖(a07 E z : E)‖ = (z.1 : ℝ) := by
  change ‖(z.1 : ℝ) • (z.2 : E)‖ = (z.1 : ℝ)
  rw [norm_smul, Real.norm_of_nonneg z.1.property.1, norm_eq_of_mem_sphere z.2, mul_one]
theorem gWs (z w : I × sphere (0 : E) 1) :
    a07 E z = a07 E w ↔
      z.1 = w.1 ∧ (z.1 = 0 ∨ z.2 = w.2) := by
  constructor
  · intro h
    have ht : z.1 = w.1 := Subtype.ext (by
      simpa only [iWj] using
        congrArg (fun x : closedBall (0 : E) 1 => ‖(x : E)‖) h)
    refine ⟨ht, ?_⟩
    by_cases hz : z.1 = 0
    · exact Or.inl hz
    · apply Or.inr
      apply Subtype.ext
      have htz : (z.1 : ℝ) ≠ 0 := fun h => hz (Subtype.ext h)
      apply smul_right_injective E htz
      have hv := congrArg Subtype.val h
      change (z.1 : ℝ) • (z.2 : E) = (w.1 : ℝ) • (w.2 : E) at hv
      rwa [← ht] at hv
  · rintro ⟨ht, hz | hu⟩
    · apply Subtype.ext
      change (z.1 : ℝ) • (z.2 : E) = (w.1 : ℝ) • (w.2 : E)
      rw [← ht, hz]
      simp
    · exact congrArg (a07 E) (Prod.ext ht hu)
variable [Nontrivial E]
theorem gbk : Function.Surjective (a07 E) := by
  intro x
  by_cases hx : (x : E) = 0
  · obtain ⟨u, hu⟩ := (sphere_nonempty (E := E) (x := 0) (r := 1)).mpr zero_le_one
    refine ⟨(0, ⟨u, hu⟩), Subtype.ext ?_⟩
    change (0 : ℝ) • u = (x : E)
    rw [zero_smul, hx]
  · have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let t : I := ⟨‖(x : E)‖, norm_nonneg _, by
      simpa only [mem_closedBall, dist_zero_right] using x.property⟩
    let u : sphere (0 : E) 1 := ⟨‖(x : E)‖⁻¹ • (x : E), by
      rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
    refine ⟨(t, u), Subtype.ext ?_⟩
    change ‖(x : E)‖ • (‖(x : E)‖⁻¹ • (x : E)) = (x : E)
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
variable [ProperSpace E]
theorem iWi : Topology.IsQuotientMap (a07 E) :=
  Topology.IsQuotientMap.of_surjective_continuous (gbk E)
    (a07 E).continuous
end NormedSpace
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F G : Type*} [Qd E] [Qh ℝ E]
  [Qd F] [Qh ℝ F]
  [Qd G] [Qh ℝ G]
def n9 (K : SimplicialComplex ℝ E) (f : E → F) : Prop :=
  ∀ s ∈ K.faces, ∃ a : E →ᴬ[ℝ] F, EqOn f a (convexHull ℝ (s : Set E))
variable {K L : SimplicialComplex ℝ E} {f g : E → F}
theorem wY (K : SimplicialComplex ℝ E) (a : E →ᴬ[ℝ] F) :
    K.n9 a :=
  fun _ _ => ⟨a, fun _ _ => rfl⟩
theorem n9.congr (hf : K.n9 f) (hfg : EqOn f g K.space) :
    K.n9 g := by
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs
  exact ⟨a, fun _ hx => (hfg (convexHull_subset_space hs hx)).symm.trans (ha hx)⟩
theorem n9.cVI (hf : K.n9 f)
    (hLK : ∀ s ∈ L.faces, ∃ t ∈ K.faces,
      convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) : L.n9 f := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hLK s hs
  obtain ⟨a, ha⟩ := hf t ht
  exact ⟨a, fun _ hx => ha (hst hx)⟩
theorem n9.postcomp (hf : K.n9 f) (b : F →ᴬ[ℝ] G) :
    K.n9 (b ∘ f) := by
  intro s hs
  obtain ⟨a, ha⟩ := hf s hs
  exact ⟨b.comp a, fun _ hx => congrArg b (ha hx)⟩
theorem n9.acYf (hf : K.n9 f)
    (hlocal : LocallyFinite (fun s : K.faces => convexHull ℝ (s.val : Set E))) :
    Qe f K.space := by
  have hcont : Qe f (⋃ s : K.faces, convexHull ℝ (s.val : Set E)) := by
    apply hlocal.continuousOn_iUnion
    · intro s
      exact s.val.finite_toSet.isClosed_convexHull ℝ
    · intro s
      obtain ⟨a, ha⟩ := hf s.val s.property
      exact a.continuous.continuousOn.congr ha
  simpa only [space, iUnion_subtype] using hcont
theorem n9.continuousOn (hf : K.n9 f) (hfinite : K.faces.Finite) :
    Qe f K.space := by
  let := hfinite.fintype
  exact hf.acYf (locallyFinite_of_finite _)
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem ciY (s : Finset E) (A : E →ᵃ[ℝ] ℝ)
    (hA : ∀ v ∈ s, 0 ≤ A v) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hAx : A x = 0) :
    x ∈ convexHull ℝ ((s : Set E) ∩ {v | A v = 0}) := by
  classical
  obtain ⟨w, hw, hsum, hval⟩ := mem_convexHull'.mp hx
  have hmap := map_affineCombination (s := s) id w hsum A
  simp only [affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply, smul_eq_mul] at hmap
  rw [hval, hAx] at hmap
  have hzero : ∀ v ∈ s, w v * A v = 0 :=
    (sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hw v hv) (hA v hv)).mp hmap.symm
  let t := s.filter (fun v => A v = 0)
  have ht : (t : Set E) = (s : Set E) ∩ {v | A v = 0} := by
    ext v
    simp only [t, mem_coe, mem_filter, mem_inter_iff, mem_ofPred_eq]
  have ara (v : E) (hvs : v ∈ s) (hvt : v ∉ t) : w v = 0 := by
    apply (mul_eq_zero.mp (hzero v hvs)).resolve_right
    intro he
    exact hvt (mem_filter.mpr ⟨hvs, he⟩)
  rw [← ht]
  apply mem_convexHull'.mpr
  refine ⟨w, fun v hv => hw v (filter_subset _ _ hv), ?_, ?_⟩
  · exact (sum_subset (filter_subset _ _) ara).trans hsum
  · exact (sum_subset (filter_subset _ _) (fun v hvs hvt => by
      rw [ara v hvs hvt, zero_smul])).trans hval
end Finset
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qi E]
omit [Qi E] in
theorem kvH (K : SimplicialComplex ℝ E) {c : E}
    (hc : c ∉ K.vertices) {s : Finset E} (hs : s ∈ K.faces) : c ∉ s := by
  intro hcs
  exact hc (K.down_closed hs (Finset.singleton_subset_iff.mpr hcs)
    (Finset.singleton_nonempty c))
theorem nlZ (K L : SimplicialComplex ℝ E) {c : E}
    (hc : c ∉ K.vertices)
    (q7 : ∀ s, s ∈ L.faces ↔ s.Nonempty ∧ (s.erase c = ∅ ∨ s.erase c ∈ K.faces))
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) (t : Finset E) :
    t ∈ L.faces ∧ t.card = 3 ↔ ∃ e ∈ K.faces, e.card = 2 ∧ t = insert c e := by
  constructor
  · rintro ⟨ht, htc⟩
    have cPq := (q7 t).mp ht
    have hct : c ∈ t := by
      by_contra hct
      rw [Finset.erase_eq_of_notMem hct] at cPq
      rcases cPq.2 with aBR | htK
      · simp [aBR] at htc
      · have hle := hdim t htK
        omega
    have bgi : (t.erase c).card = 2 := by rw [Finset.card_erase_of_mem hct, htc]
    have heK : t.erase c ∈ K.faces := cPq.2.resolve_left (by
      intro h
      simp [h] at bgi)
    exact ⟨t.erase c, heK, bgi, (Finset.insert_erase hct).symm⟩
  · rintro ⟨e, he, hec, rfl⟩
    have hce := K.kvH hc he
    refine ⟨(q7 _).mpr ⟨Finset.insert_nonempty _ _, Or.inr ?_⟩, ?_⟩
    · simpa only [Finset.erase_insert hce] using he
    · rw [Finset.card_insert_of_notMem hce, hec]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {ι 𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
  [AddCommGroup E] [Module 𝕜 E]
def i4n (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K) :
    SimplicialComplex 𝕜 E where
  faces := ⋃ i, (K i).faces
  indep := by
    rintro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact (K i).indep hi
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    refine ⟨(K i).nonempty_of_mem_faces hi, fun t hts ht => ?_⟩
    exact mem_iUnion.mpr ⟨i, (K i).down_closed hi hts ht⟩
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht
    obtain ⟨k, hik, hjk⟩ := hK i j
    exact (K k).inter_subset_convexHull (hik hi) (hjk hj)
theorem rIM (K : ι → SimplicialComplex 𝕜 E) (hK : Directed (· ≤ ·) K) :
    (i4n K hK).space = ⋃ i, (K i).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    exact mem_iUnion.mpr ⟨i, mem_space_iff.mpr ⟨s, hi, hxs⟩⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hi
    exact mem_space_iff.mpr ⟨s, mem_iUnion.mpr ⟨i, hs⟩, hxs⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Field 𝕜] [Qu 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Qi E]
theorem acYp (K : SimplicialComplex 𝕜 E)
    {a b c d : E} (hab : {a, b} ∈ K.faces) (hcd : {c, d} ∈ K.faces)
    (hne : ({a, b} : Finset E) ≠ {c, d}) :
    segment 𝕜 a b ∩ segment 𝕜 c d = ({a, b} : Set E) ∩ {c, d} := by
  have hsub : (({a, b} : Set E) ∩ {c, d}).Subsingleton := by
    intro u hu v hv
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hu with ⟨hua | hub, huc | hud⟩ <;>
      rcases hv with ⟨hva | hvb, hvc | hvd⟩ <;>
      subst_vars <;> simp_all [Finset.pair_comm]
  have heq := K.convexHull_inter_convexHull hab hcd
  simp only [Finset.coe_pair, convexHull_pair] at heq
  exact heq.trans hsub.convex.convexHull_eq
theorem rgG (K : SimplicialComplex 𝕜 E)
    {a b c d x : E} (hab : {a, b} ∈ K.faces) (hcd : {c, d} ∈ K.faces)
    (hne : ({a, b} : Finset E) ≠ {c, d})
    (hx : x ∈ segment 𝕜 a b ∩ segment 𝕜 c d) :
    (x = a ∨ x = b) ∧ (x = c ∨ x = d) := by
  rw [K.acYp hab hcd hne] at hx
  exact hx
end Geometry.SimplicialComplex
end
section
namespace Geometry.SimplicialComplex
theorem abBr
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Qi E]
    (K : SimplicialComplex ℝ E) :
    ∃ (a b : {s : K.faces // s.val.card = 2} → K.vertices),
      (∀ k, (a k : E) ≠ b k) ∧
      (∀ k, ({(a k : E), (b k : E)} : Finset E) = k.val.val) ∧
      Function.Injective (fun k => ({(a k : E), (b k : E)} : Finset E)) := by
  classical
  choose x y hxy n8 using fun k : {s : K.faces // s.val.card = 2} =>
    Finset.card_eq_two.mp k.property
  have hx (k : {s : K.faces // s.val.card = 2}) : x k ∈ K.vertices := by
    apply K.down_closed k.val.property (Finset.singleton_subset_iff.mpr ?_)
      (Finset.singleton_nonempty _)
    rw [n8 k]
    simp
  have hy (k : {s : K.faces // s.val.card = 2}) : y k ∈ K.vertices := by
    apply K.down_closed k.val.property (Finset.singleton_subset_iff.mpr ?_)
      (Finset.singleton_nonempty _)
    rw [n8 k]
    simp
  refine ⟨fun k => ⟨x k, hx k⟩, fun k => ⟨y k, hy k⟩, hxy,
    fun k => (n8 k).symm, ?_⟩
  intro i j hij
  apply Subtype.ext
  apply Subtype.ext
  exact (n8 i).trans (hij.trans (n8 j).symm)
end Geometry.SimplicialComplex
end
section
open Set Affine
namespace AffineIndependent
variable {𝕜 E P : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AffineSpace E P] [FiniteDimensional 𝕜 E] {s : Finset P}
noncomputable def bY5 (hs : Ql 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) : AffineBasis s 𝕜 P where
  toFun := Subtype.val
  ind' := hs
  tot' := hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simpa using hcard)
@[simp] theorem afBY (hs : AffineIndependent 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) (i : s) :
    hs.bY5 hcard i = (i : P) := rfl
@[simp] theorem iZh (hs : AffineIndependent 𝕜 ((↑) : s → P))
    (hcard : s.card = Module.finrank 𝕜 E + 1) :
    range (hs.bY5 hcard) = (s : Set P) := Subtype.range_coe
end AffineIndependent
end
section
open Set NormedSpace
section LinearExtension
variable {𝕜 E F ι : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] {v : ι → E}
theorem LinearIndependent.acXo (hv : LinearIndependent 𝕜 v) (f : ι → F) :
    ∃ L : E →ₗ[𝕜] F, ∀ i, L (v i) = f i := by
  classical
  let b := Module.Basis.span hv
  obtain ⟨L, hL⟩ := (b.constr ℤ f).exists_extend
  refine ⟨L, fun i => ?_⟩
  have h := LinearMap.congr_fun hL (b i)
  rw [Module.Basis.constr_basis] at h
  simpa [b] using h
end LinearExtension
variable {E : Type*} [Qd E] [Qh ℝ E]
theorem LinearMap.g0v (L : E →ₗ[ℝ] ℝ) {s : Set E} {c : ℝ}
    (hs : ∀ x ∈ s, L x = c) : ∀ x ∈ convexHull ℝ s, L x = c :=
  convexHull_min hs ((convex_singleton c).linear_preimage L)
theorem LinearIndependent.nlR {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    ∃ L : E →ₗ[ℝ] ℝ, ∀ x ∈ convexHull ℝ s, L x = 1 := by
  obtain ⟨L, hL⟩ := hs.acXo (fun _ => (1 : ℝ))
  exact ⟨L, L.g0v (fun x hx => hL ⟨x, hx⟩)⟩
theorem LinearIndependent.b8f {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) : (0 : E) ∉ convexHull ℝ s := by
  obtain ⟨L, hL⟩ := hs.nlR
  intro hzero
  simpa using hL 0 hzero
theorem khb {x : E} (hx : x ≠ 0) :
    Qp (normalize : E → E) x :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
theorem LinearMap.rLN (L : E →ₗ[ℝ] ℝ) {s : Set E}
    (hs : ∀ x ∈ s, L x = 1) : InjOn (normalize : E → E) s := by
  intro x hx y hy hxy
  have hnorm : ‖x‖ = ‖y‖ := by
    have h := congrArg L hxy
    simp only [NormedSpace.normalize, map_smul, hs x hx, hs y hy, smul_eq_mul, mul_one] at h
    exact inv_injective h
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y
theorem LinearIndependent.iZr {s : Set E}
    (hs : LinearIndependent ℝ ((↑) : s → E)) :
    InjOn (normalize : E → E) (convexHull ℝ s) := by
  obtain ⟨L, hL⟩ := hs.nlR
  exact L.rLN hL
end
section
open Set
namespace AffineBasis
variable {ι E : Type*} [Finite ι] [Qi ι] [AddCommGroup E] [Module ℝ E]
theorem rLT (b : AffineBasis ι ℝ E) (i : ι) (q y : E)
    (hqi : b.coord i q ≠ 0) (hc : 0 ≤ b.coord i y / b.coord i q)
    (hw : ∀ j, j ≠ i → 0 ≤ b.coord j y - (b.coord i y / b.coord i q) * b.coord j q) :
    y ∈ convexHull ℝ (range (Function.update b i q)) := by
  let : Fintype ι := Fintype.ofFinite ι
  let c := b.coord i y / b.coord i q
  let d : ι → ℝ := fun j => b.coord j y - c * b.coord j q
  have hdi : d i = 0 := by
    dsimp only [d, c]
    rw [div_mul_cancel₀ _ hqi, sub_self]
  let w : ι → ℝ := fun j => d j + if j = i then c else 0
  have acYw : ∑ j, d j = 1 - c := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_coord_apply_eq_one, mul_one]
  have f4n : ∑ j, w j = 1 := by
    simp only [w, Finset.sum_add_distrib, acYw, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [w, hdi, ite_true, zero_add] using hc
    · simpa only [w, if_neg hji, add_zero] using hw j hji
  have he (j : ι) : w j • Function.update b i q j =
      d j • b j + if j = i then c • q else 0 := by
    by_cases hji : j = i
    · subst j
      simp only [w, hdi, ite_true, zero_add, zero_smul, Function.update_self]
    · simp only [w, if_neg hji, add_zero, Function.update_of_ne hji]
  have hsum : ∑ j, w j • Function.update b i q j = y := by
    simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [d, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      b.linear_combination_coord_eq_self, sub_add_cancel]
  exact mem_convexHull_of_exists_fintype w (Function.update b i q) hw0 f4n
    (fun j => mem_range_self j) hsum
end AffineBasis
end
section
open Set
namespace AffineBasis
variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]
theorem gcs (b : AffineBasis ι ℝ E)
    {s : Set ι} {i : ι} (hi : i ∉ s) {x : E}
    (hx : x ∈ affineSpan ℝ (b '' s)) : b.coord i x = 0 := by
  refine affineSpan_induction hx ?_ ?_
  · rintro _ ⟨j, hj, rfl⟩
    exact b.coord_apply_ne (fun h => hi (h.symm ▸ hj))
  · intro c u v w hu hv hw
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub]
    simp only [hu, hv, hw, vsub_self, smul_zero, zero_vadd]
theorem rL5 [Finite ι]
    (b : AffineBasis ι ℝ E) (s : Set ι) (x : E) :
    x ∈ affineSpan ℝ (b '' s) ↔ ∀ i, i ∉ s → b.coord i x = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  constructor
  · exact fun hx i hi => b.gcs hi hx
  · intro hx
    simpa only [b.affineCombination_coord_eq_self] using
      affineCombination_mem_affineSpan_image (b.sum_coord_apply_eq_one x)
        (fun i _ hi => hx i hi) b
theorem nlV [Finite ι]
    (b : AffineBasis ι ℝ E) (s : Set ι) (x : E) :
    x ∈ convexHull ℝ (b '' s) ↔
      (∀ i, 0 ≤ b.coord i x) ∧ (∀ i, i ∉ s → b.coord i x = 0) := by
  classical
  constructor
  · intro hx
    have gQr := convexHull_mono (image_subset_range b s) hx
    rw [b.convexHull_eq_nonneg_coord] at gQr
    exact ⟨gQr, fun i hi => b.gcs hi
      (convexHull_subset_affineSpan _ hx)⟩
  · rintro ⟨hnonneg, hzero⟩
    obtain ⟨t, w, ht, hw, djW⟩ := eq_affineCombination_of_mem_affineSpan_image
      ((b.rL5 s x).mpr hzero)
    rw [djW, affineCombination_eq_centerMass hw]
    apply t.centerMass_mem_convexHull
    · intro i hi
      simpa only [djW, b.coord_apply_combination_of_mem hi hw] using hnonneg i
    · rw [hw]
      exact one_pos
    · intro i hi
      exact mem_image_of_mem b (ht hi)
end AffineBasis
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Field 𝕜] [Qu 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] {F : Set (Finset E)}
private theorem acX0
    (hind : ∀ S ∈ F, Ql 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T))
    {s t S T : Finset E} (hS : S ∈ F) (hs : s ⊆ S) (hT : T ∈ F) (ht : t ⊆ T) :
    convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
      convexHull 𝕜 ((s : Set E) ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hxST := hinter S hS T hT ⟨convexHull_mono hs hxs, convexHull_mono ht hxt⟩
  have acX2 : x ∈ convexHull 𝕜 (s ∩ (S ∩ T) : Set E) := by
    have he := (hind S hS).convexHull_inter hs (t₂ := S ∩ T) Finset.inter_subset_left
    simp only [Finset.coe_inter] at he
    rw [he]
    exact ⟨hxs, hxST⟩
  have hxsT : s ∩ (S ∩ T) ⊆ T :=
    Finset.inter_subset_right.trans Finset.inter_subset_right
  have mVE : x ∈ convexHull 𝕜 ((s ∩ (S ∩ T)) ∩ t : Set E) := by
    have he := (hind T hT).convexHull_inter hxsT ht
    simp only [Finset.coe_inter] at he
    rw [he]
    exact ⟨acX2, hxt⟩
  have hsub : ((s : Set E) ∩ ((S : Set E) ∩ T)) ∩ t ⊆ (s : Set E) ∩ t :=
    fun _ hx => ⟨hx.1.1, hx.2⟩
  exact convexHull_mono hsub mVE
def dYo (F : Set (Finset E))
    (hind : ∀ S ∈ F, Ql 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) : SimplicialComplex 𝕜 E where
  faces := {s | s.Nonempty ∧ ∃ S ∈ F, s ⊆ S}
  isRelLowerSet_faces := by
    rintro s ⟨hs, S, hS, hsS⟩
    exact ⟨hs, fun t hts ht => ⟨ht, S, hS, hts.trans hsS⟩⟩
  indep := by
    rintro s ⟨_, S, hS, hsS⟩
    exact (hind S hS).mono hsS
  inter_subset_convexHull := by
    rintro s t ⟨_, S, hS, hsS⟩ ⟨_, T, hT, htT⟩
    exact acX0 hind hinter hS hsS hT htT
theorem acVA
    (hind : ∀ S ∈ F, Ql 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) (s : Finset E) :
    s ∈ (dYo F hind hinter).faces ↔ s.Nonempty ∧ ∃ S ∈ F, s ⊆ S := Iff.rfl
theorem gXB
    (hind : ∀ S ∈ F, Ql 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) :
    (dYo F hind hinter).space = ⋃ S ∈ F, convexHull 𝕜 (S : Set E) := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, ⟨_, S, hS, hsS⟩, hxs⟩ := mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨S, hS, convexHull_mono hsS hxs⟩
  · intro hx
    obtain ⟨S, hS, hxS⟩ := mem_iUnion₂.mp hx
    have hne : S.Nonempty := by
      by_contra h
      simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty,
        convexHull_empty, notMem_empty] at hxS
    exact mem_space_iff.mpr ⟨S, ⟨hne, S, hS, Finset.Subset.refl _⟩, hxS⟩
theorem gcD (hF : F.Finite)
    (hind : ∀ S ∈ F, Ql 𝕜 ((↑) : S → E))
    (hinter : ∀ S ∈ F, ∀ T ∈ F, convexHull 𝕜 (S : Set E) ∩ convexHull 𝕜 (T : Set E) ⊆
      convexHull 𝕜 ((S : Set E) ∩ T)) :
    (dYo F hind hinter).faces.Finite := by
  classical
  apply (hF.biUnion (fun S _ => S.powerset.finite_toSet)).subset
  rintro s ⟨_, S, hS, hsS⟩
  exact mem_iUnion₂.mpr ⟨S, hS, Finset.mem_powerset.mpr hsS⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  (K : SimplicialComplex ℝ E) (f : E → F)
  (hinj : InjOn f K.space)
  (hind : ∀ s ∈ K.faces, Ql ℝ ((↑) : ↥(f '' (s : Set E)) → F))
  (aJQ : ∀ s ∈ K.faces,
    f '' convexHull ℝ (s : Set E) = convexHull ℝ (f '' (s : Set E)))
noncomputable def eEW : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map f with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    change Ql ℝ ((↑) : ↥((s.image f : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact hind s hs
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ y ⟨hys, hyt⟩
    simp only [Finset.coe_image] at hys hyt ⊢
    rw [← aJQ s hs] at hys
    rw [← aJQ t ht] at hyt
    obtain ⟨x, hx, hxy⟩ := hys
    obtain ⟨z, hz, hzy⟩ := hyt
    have he : x = z := hinj (K.convexHull_subset_space hs hx)
      (K.convexHull_subset_space ht hz) (hxy.trans hzy.symm)
    have hxi := K.inter_subset_convexHull hs ht ⟨hx, he.symm ▸ hz⟩
    have hsint : s ∩ t ∈ K.faces := K.down_closed hs Finset.inter_subset_left
      (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, by simpa using hxi⟩))
    have hyi : y ∈ convexHull ℝ (f '' ((s : Set E) ∩ t)) := by
      rw [← Finset.coe_inter, ← aJQ (s ∩ t) hsint]
      exact ⟨x, by simpa using hxi, hxy⟩
    exact convexHull_mono (Set.image_inter_subset _ _ _) hyi
theorem gZ1 [Qi F] :
    (K.eEW f hinj hind aJQ).faces =
      (fun s : Finset E => s.image f) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) f s) '' K.faces = _
  congr 1
  funext s
  ext y
  simp only [Finset.mem_image]
theorem kt8 : (K.eEW f hinj hind aJQ).space = f '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [K.gZ1 f hinj hind aJQ] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← aJQ s hs] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image f)
      (show s.image f ∈ (K.eEW f hinj hind aJQ).faces from
        (K.gZ1 f hinj hind aJQ) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← aJQ s hs]
    exact mem_image_of_mem f hxs
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Qi E]
def jZ (K : SimplicialComplex 𝕜 E) (p : E) : SimplicialComplex 𝕜 E where
  faces := {s | s ∈ K.faces ∧ insert p s ∈ K.faces}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht,
      K.down_closed hs.2 (Finset.insert_subset_insert p hts) (Finset.insert_nonempty p t)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
def link (K : SimplicialComplex 𝕜 E) (p : E) : SimplicialComplex 𝕜 E where
  faces := {s | s ∈ K.faces ∧ p ∉ s ∧ insert p s ∈ K.faces}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro t hts ht
    exact ⟨K.down_closed hs.1 hts ht, fun hp => hs.2.1 (hts hp),
      K.down_closed hs.2.2 (Finset.insert_subset_insert p hts) (Finset.insert_nonempty p t)⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem bnr {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) (p : E) :
    (K.jZ p).faces.Finite := hK.subset (fun _ hs => hs.1)
theorem bGT {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) (p : E) :
    (K.link p).faces.Finite := hK.subset (fun _ hs => hs.1)
theorem c4x (K : SimplicialComplex 𝕜 E) (p : E) :
    K.link p ≤ K.jZ p := fun _ hs => ⟨hs.1, hs.2.2⟩
end Geometry.SimplicialComplex
end
section
namespace Finset
variable {V : Type*}
theorem acYl {a : Finset (Finset V)} (ha : a.Nonempty)
    (hchain : ∀ s ∈ a, ∀ u ∈ a, s ⊆ u ∨ u ⊆ s)
    {t : Finset V} (ht : t.card = 3)
    (q7 : ∀ s ∈ a, s.Nonempty ∧ s ⊆ t) :
    ∃ p e, e ⊆ t ∧ e.card = 2 ∧ p ∈ e ∧
      ∀ s ∈ a, s = {p} ∨ s = e ∨ s = t := by
  classical
  obtain ⟨m, hm, hmin⟩ := exists_minimal ha
  have hms (s : Finset V) (hs : s ∈ a) : m ⊆ s := by
    rcases hchain m hm s hs with h | h
    · exact h
    · exact hmin hs h
  obtain ⟨p, hp⟩ := (q7 m hm).1
  have hpt : p ∈ t := (q7 m hm).2 hp
  have u6 : ∃ e, e ⊆ t ∧ e.card = 2 ∧ p ∈ e ∧
      ∀ s ∈ a, s.card = 2 → s = e := by
    by_cases htwo : ∃ e ∈ a, e.card = 2
    · obtain ⟨e, he, hec⟩ := htwo
      refine ⟨e, (q7 e he).2, hec, hms e he hp, ?_⟩
      intro s hs hsc
      rcases hchain s hs e he with h | h
      · exact eq_of_subset_of_card_le h (by omega)
      · exact (eq_of_subset_of_card_le h (by omega)).symm
    · obtain ⟨e, hpe, het, hec⟩ :=
        exists_subsuperset_card_eq (singleton_subset_iff.mpr hpt)
          (show ({p} : Finset V).card ≤ 2 by simp) (show 2 ≤ t.card by omega)
      refine ⟨e, het, hec, hpe (mem_singleton_self p), ?_⟩
      intro s hs hsc
      exact (htwo ⟨s, hs, hsc⟩).elim
  obtain ⟨e, het, hec, hpe, he⟩ := u6
  refine ⟨p, e, het, hec, hpe, ?_⟩
  intro s hs
  have hpos := (q7 s hs).1.card_pos
  have hle := card_le_card (q7 s hs).2
  by_cases hs1 : s.card = 1
  · exact Or.inl ((eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hms s hs hp)) (by simp [hs1])).symm)
  · by_cases hs2 : s.card = 2
    · exact Or.inr (Or.inl (he s hs hs2))
    · exact Or.inr (Or.inr (eq_of_subset_of_card_le (q7 s hs).2 (by omega)))
end Finset
end
section
open Set
variable {X : Type*} [Qa X] [NormalSpace X]
theorem IsClosed.acId {A B U V W : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hU : IsOpen U) (hV : IsOpen V)
    (hW : IsOpen W) (hAU : A ⊆ U) (hBV : B ⊆ V) (hAB : A ∩ B ⊆ W) :
    ∃ U' V' : Set X, IsOpen U' ∧ IsOpen V' ∧ A ⊆ U' ∧ B ⊆ V' ∧
      U' ⊆ U ∧ V' ⊆ V ∧ U' ∩ V' ⊆ W := by
  have hd : Disjoint (A \ W) (B \ W) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hAB ⟨hx.1, hy.1⟩)
  obtain ⟨U0, V0, hU0, hV0, hAU0, lhx, hdisj⟩ :=
    normal_separation (hA.inter hW.isClosed_compl) (hB.inter hW.isClosed_compl) hd
  refine ⟨U ∩ (W ∪ U0), V ∩ (W ∪ V0), hU.inter (hW.union hU0),
    hV.inter (hW.union hV0), ?_, ?_, inter_subset_left, inter_subset_left, ?_⟩
  · intro x hx
    refine ⟨hAU hx, ?_⟩
    by_cases hxw : x ∈ W
    · exact Or.inl hxw
    · exact Or.inr (hAU0 ⟨hx, hxw⟩)
  · intro x hx
    refine ⟨hBV hx, ?_⟩
    by_cases hxw : x ∈ W
    · exact Or.inl hxw
    · exact Or.inr (lhx ⟨hx, hxw⟩)
  · rintro x ⟨⟨_, hx | hx⟩, ⟨_, hy | hy⟩⟩
    · exact hx
    · exact hx
    · exact hy
    · exact (disjoint_left.mp hdisj hx hy).elim
end
section
open Set
namespace Set
variable {X Y : Type*} [Qa X] [Qa Y] [T2Space Y]
theorem IsCompact.rLG {a b : Set X} {c d : Set Y} {f : X → Y}
    (ha : Qg a) (hf : Qe f a)
    (hcover : c ⊆ f '' (a ∪ b)) (hfa : MapsTo f a c) (hfb : MapsTo f b d)
    (hdense : closure (c \ d) = c) : f '' a = c := by
  apply Subset.antisymm hfa.image_subset
  rw [← hdense]
  apply closure_minimal ?_ (ha.image_of_continuousOn hf).isClosed
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hcover hy.1
  rcases hx with hx | hx
  · exact ⟨x, hx, hxy⟩
  · exact (hy.2 (hxy ▸ hfb hx)).elim
end Set
end
section
open Set
open scoped Topology
variable {X Y Z : Type*} [Qa X] [Qd Y] [Qa Z]
theorem Continuous.kgF {f : X × Y → Z} (hf : Qc f)
    {C : Set X} (hC : Qg C) {U : Set Z} (hU : IsOpen U)
    (hzero : ∀ x ∈ C, f (x, 0) ∈ U) :
    ∃ r : ℝ, 0 < r ∧ MapsTo f (C ×ˢ Metric.closedBall (0 : Y) r) U := by
  have hz : C ×ˢ ({0} : Set Y) ⊆ f ⁻¹' U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_singleton_iff] at hy
    change y = 0 at hy
    subst y
    exact hzero x hx
  obtain ⟨O, V, _, hV, hCO, h0V, hOV⟩ :=
    generalized_tube_lemma hC isCompact_singleton (hU.preimage hf) hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (h0V (mem_singleton 0)))
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro z hz
  exact hOV ⟨hCO hz.1, hball (Metric.closedBall_subset_ball (half_lt_self hr) hz.2)⟩
end
section
open Set unitInterval
namespace ContinuousMap
theorem acRs
    {M : Type*} [Qa M] {z : M → ℝ} (hz : Qc z)
    {c : ℝ} (hc : c < 1) {A : Set M} (hzA : ∀ x ∈ A, z x = 1)
    (T : C(I × {x : M | c ≤ z x}, M))
    (hT0 : ∀ x : {x : M | c ≤ z x}, T (0, x) = (x : M))
    (hT1 : ∀ x : {x : M | c ≤ z x}, T (1, x) ∈ A)
    (hfix : ∀ (t : I) (x : {x : M | c ≤ z x}),
      (x : M) ∈ A → T (t, x) = (x : M))
    (al5 : ∀ (t : I) (x : {x : M | c ≤ z x}),
      z (T (t, x)) = (1 - (t : ℝ)) * z x + (t : ℝ)) :
    let O : Set M := {x | c < z x}
    IsOpen O ∧ A ⊆ O ∧
      ∃ (r : C(O, O)) (H : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A}),
        (∀ (t : I) (x : O), (H (t, x) : M) =
          T (t, ⟨x, (show c < z x from x.property).le⟩)) ∧
        range r = {x | (x : M) ∈ A} := by
  let P : Set M := {x | c ≤ z x}
  let O : Set M := {x | c < z x}
  let j : O → P := fun x => ⟨x, (show c < z x from x.property).le⟩
  have hj : Qc j := continuous_subtype_val.subtype_mk _
  have hTO (t : I) (x : O) : T (t, j x) ∈ O := by
    change c < z (T (t, j x))
    rw [al5]
    have hstrict := (convex_Ioi (𝕜 := ℝ) c) x.property hc
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
    simpa only [smul_eq_mul, mul_one, mem_Ioi, j] using hstrict
  let L : I × O → O := fun p => ⟨T (p.1, j p.2), hTO p.1 p.2⟩
  have hL : Qc L := (T.continuous.comp
    (continuous_fst.prodMk (hj.comp continuous_snd))).subtype_mk _
  let r : C(O, O) :=
    ⟨fun x => L (1, x), hL.comp (continuous_const.prodMk continuous_id)⟩
  let H : (ContinuousMap.id O).HomotopyRel r {x | (x : M) ∈ A} :=
    { toContinuousMap := ⟨L, hL⟩
      map_zero_left := fun x => Subtype.ext (hT0 (j x))
      map_one_left := fun _ => rfl
      prop' := fun t x hx => Subtype.ext (hfix t (j x) hx) }
  refine ⟨isOpen_lt continuous_const hz, ?_, r, H, fun _ _ => rfl, ?_⟩
  · intro x hx
    change c < z x
    rw [hzA x hx]
    exact hc
  · change Subtype.val '' range r = A
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact hT1 (j y)
    · intro hx
      have xQ : x ∈ O := by
        change c < z x
        rw [hzA x hx]
        exact hc
      exact ⟨⟨x, xQ⟩, ⟨⟨x, xQ⟩, H.eq_fst 1 hx⟩, rfl⟩
end ContinuousMap
end
section
open Set
open scoped Topology ContDiff
variable {E F : Type*} [Qd E] [Qh ℝ E]
  [FiniteDimensional ℝ E] [Qd F] [Qh ℝ F]
theorem Continuous.acH5 {f : E → F} (hf : Qc f)
    (n : ℕ∞) {C S U : Set E} (hC : Qg C) (hS : IsClosed S)
    (hU : U ∈ 𝓝ˢ S) (hfU : ContDiffOn ℝ n f U)
    {T : Set F} (hT : IsOpen T) (hmem : MapsTo f C T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, ContDiff ℝ n g ∧ EqOn g f S ∧
      (∀ x, dist (g x) (f x) < ε) ∧ MapsTo g C T := by
  obtain ⟨δ, hδ, hthick⟩ := (hC.image hf).exists_thickening_subset_open hT
    (image_subset_iff.mpr hmem)
  obtain ⟨g, hg, akM, heq, _⟩ := hf.exists_contDiff_approx_and_eqOn n
    (show Continuous (fun _ : E => min ε δ) from continuous_const)
    (fun _ => lt_min hε hδ) hS hU hfU
  refine ⟨g, hg, heq, fun x => (akM x).trans_le (min_le_left ε δ), fun x hx => ?_⟩
  apply hthick
  exact Metric.mem_thickening_iff.mpr
    ⟨f x, mem_image_of_mem f hx, (akM x).trans_le (min_le_right ε δ)⟩
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem aaLP {T W C : Set X}
    (q : Qf T Y) (hTW : T ⊆ W) (hcover : W ⊆ T ∪ C)
    (hC : IsClosed C) (p : T) (hp : p ∈ q.source) (hpC : (p : X) ∉ C) :
    ∃ e : Qf W Y,
      e.source = (Subtype.val : W → X) ⁻¹'
        (((Subtype.val : T → X) '' q.source) \ C) ∧
      e.target = q.target ∩ {y | (q.symm y : X) ∉ C} ∧
      (⟨p, hTW p.property⟩ : W) ∈ e.source ∧
      (∀ x : T, e ⟨x, hTW x.property⟩ = q x) ∧
      ∀ y : Y, (e.symm y : X) = (q.symm y : X) := by
  classical
  let r : W → T := fun w => if hw : (w : X) ∈ T then ⟨w, hw⟩ else p
  have hr (w : W) (hw : (w : X) ∈ T) : (r w : X) = w := by
    dsimp only [r]
    rw [dif_pos hw]
  have abY (w : W) (hw : (w : X) ∉ C) : (w : X) ∈ T :=
    (hcover w.property).resolve_right hw
  let j : Qf W T := {
    toFun := r
    invFun := fun x => ⟨x, hTW x.property⟩
    source := (Subtype.val : W → X) ⁻¹' Cᶜ
    target := (Subtype.val : T → X) ⁻¹' Cᶜ
    map_source' := by
      intro w hw
      change (r w : X) ∉ C
      rw [hr w (abY w hw)]
      exact hw
    map_target' := fun _ hx => hx
    left_inv' := by
      intro w hw
      exact Subtype.ext (hr w (abY w hw))
    right_inv' := by
      intro x hx
      exact Subtype.ext (hr ⟨x, hTW x.property⟩ x.property)
    continuousOn_toFun := Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      (continuous_subtype_val.continuousOn.congr (fun w hw => hr w (abY w hw)))
    continuousOn_invFun :=
      (continuous_subtype_val.subtype_mk (fun x => hTW x.property)).continuousOn
    open_source := hC.isOpen_compl.preimage continuous_subtype_val
    open_target := hC.isOpen_compl.preimage continuous_subtype_val }
  let e := j.trans q
  have gyt : e.source = (Subtype.val : W → X) ⁻¹'
      (((Subtype.val : T → X) '' q.source) \ C) := by
    rw [show e.source = j.source ∩ j ⁻¹' q.source from j.trans_source q]
    ext w
    constructor
    · rintro ⟨hw, hq⟩
      exact ⟨⟨r w, hq, hr w (abY w hw)⟩, hw⟩
    · rintro ⟨⟨x, hx, hval⟩, hw⟩
      refine ⟨hw, ?_⟩
      have hrx : r w = x := Subtype.ext ((hr w (abY w hw)).trans hval.symm)
      change r w ∈ q.source
      rwa [hrx]
  refine ⟨e, gyt, rfl, ?_, ?_, fun _ => rfl⟩
  · rw [gyt]
    exact ⟨⟨p, hp, rfl⟩, hpC⟩
  · intro x
    change q (r ⟨x, hTW x.property⟩) = q x
    exact congrArg q (Subtype.ext (hr ⟨x, hTW x.property⟩ x.property))
end OpenPartialHomeomorph
end
section
open Set
namespace PoincareMT.aY
theorem aaKC
    {X Y κ : Type*} {Q A : Set X} {K : Set Y}
    (f : X → Y) (B : κ → Set X) (caps : κ → Set Y)
    (hfi : InjOn f Q) (hK : K = f '' Q) (hBQ : ∀ b, B b ⊆ Q)
    (aph : ∀ b, caps b ∩ K = f '' B b)
    (hAQ : A ⊆ Q) (hAB : Disjoint A (⋃ b, B b)) :
    Disjoint (f '' A) (⋃ b, caps b) := by
  apply disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hy
  obtain ⟨b, hb⟩ := mem_iUnion.mp hy
  have hxK : f x ∈ K := hK.symm ▸ mem_image_of_mem f (hAQ hx)
  obtain ⟨z, hz, hzx⟩ := (aph b).subset ⟨hb, hxK⟩
  have bcz : z = x := hfi (hBQ b hz) (hAQ hx) hzx
  exact disjoint_left.mp hAB hx (mem_iUnion.mpr ⟨b, bcz ▸ hz⟩)
end PoincareMT.aY
end
section
open Set
namespace Topology
variable {X : Type*} [Qa X]
theorem kgm {P D : Set X}
    (hP : IsClosed P) (hD : IsClosed D) (hDc : IsConnected D)
    (hPD : IsConnected (P ∩ D)) :
    ∃ H : ConnectedComponents P ≃ₜ ConnectedComponents (P ∪ D : Set X),
      ∀ x : P, H (ConnectedComponents.mk x) =
        ConnectedComponents.mk (⟨x, Or.inl x.property⟩ : (P ∪ D : Set X)) := by
  classical
  let W := P ∪ D
  obtain ⟨b, hbP, hbD⟩ := hPD.nonempty
  let bP : P := ⟨b, hbP⟩
  let inc : P → W := fun x => ⟨x, Or.inl x.property⟩
  have hinc : Qc inc := continuous_subtype_val.subtype_mk _
  have hpre : IsPreconnected ((Subtype.val : P → X) ⁻¹' (P ∩ D)) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_val,
      inter_eq_left.mpr inter_subset_left]
    exact hPD.isPreconnected
  have hmark (x : P) (hx : (x : X) ∈ D) :
      ConnectedComponents.mk x = ConnectedComponents.mk bP := by
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact hpre.subset_connectedComponent (show bP ∈
      (Subtype.val : P → X) ⁻¹' (P ∩ D) from ⟨hbP, hbD⟩) ⟨x.property, hx⟩
  let label : W → ConnectedComponents P := fun x =>
    if hx : (x : X) ∈ P then ConnectedComponents.mk (⟨x, hx⟩ : P)
    else ConnectedComponents.mk bP
  have qZU (x : P) : label (inc x) = ConnectedComponents.mk x := by
    dsimp only [label, inc]
    rw [dif_pos x.property]
  have aaYF (x : W) (hx : (x : X) ∈ D) :
      label x = ConnectedComponents.mk bP := by
    dsimp only [label]
    split_ifs with hxP
    · exact hmark ⟨x, hxP⟩ hx
    · rfl
  have hlP : Qe label ((Subtype.val : W → X) ⁻¹' P) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let a : ((Subtype.val : W → X) ⁻¹' P) → P := fun x => ⟨x.val, x.property⟩
    have ha : Qc a :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    apply (ConnectedComponents.continuous_coe.comp ha).congr
    intro x
    exact (qZU (a x)).symm
  have hlD : Qe label ((Subtype.val : W → X) ⁻¹' D) :=
    continuousOn_const.congr (fun x hx => aaYF x hx)
  have hl : Qc label := by
    have h := hlP.union_of_isClosed hlD (hP.preimage continuous_subtype_val)
      (hD.preimage continuous_subtype_val)
    have hcover : ((Subtype.val : W → X) ⁻¹' P) ∪
        ((Subtype.val : W → X) ⁻¹' D) = univ := by
      ext x
      simp only [mem_union, mem_preimage, mem_univ, iff_true]
      exact x.property
    rw [hcover] at h
    exact continuousOn_univ.mp h
  let M := hinc.connectedComponentsMap
  let R := hl.connectedComponentsLift
  have hleft : Function.LeftInverse R M := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    exact qZU x
  have mNV : IsPreconnected ((Subtype.val : W → X) ⁻¹' D) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, Subtype.range_val,
      inter_eq_left.mpr (show D ⊆ W from subset_union_right)]
    exact hDc.isPreconnected
  have hsurj : Function.Surjective M := by
    intro z
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe z
    rcases x.property with hxP | hxD
    · exact ⟨ConnectedComponents.mk (⟨x, hxP⟩ : P), rfl⟩
    · refine ⟨ConnectedComponents.mk bP, ?_⟩
      change ConnectedComponents.mk (inc bP) = ConnectedComponents.mk x
      apply Eq.symm
      apply ConnectedComponents.coe_eq_coe'.mpr
      exact mNV.subset_connectedComponent (show inc bP ∈
        (Subtype.val : W → X) ⁻¹' D from hbD) hxD
  have hright : Function.RightInverse R M := by
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    rw [hleft]
  refine ⟨{
    toFun := M
    invFun := R
    left_inv := hleft
    right_inv := hright
    continuous_toFun := hinc.connectedComponentsMap_continuous
    continuous_invFun := hl.connectedComponentsLift_continuous }, fun _ => rfl⟩
end Topology
end
section
open Set
variable {X : Type*} [Qa X]
theorem IsPreconnected.qZQ
    {s A r : Set X} (hs : IsPreconnected s) (hA : IsClosed A)
    (hopen : IsOpen (A \ r)) (aso : Disjoint s r) :
    s ⊆ A \ r ∨ s ⊆ Aᶜ := by
  classical
  by_cases hdis : Disjoint s A
  · exact Or.inr fun x hx hxa => disjoint_left.mp hdis hx hxa
  · left
    obtain ⟨y,hys,hya⟩ := not_disjoint_iff.mp hdis
    intro x hx
    by_contra hxo
    have hcover : s ⊆ A ∪ (A \ r)ᶜ := by
      intro z _
      by_cases hz : z ∈ A
      · exact Or.inl hz
      · exact Or.inr fun ho => hz ho.1
    obtain ⟨z,hzs,hzA,hzO⟩ := isPreconnected_closed_iff.mp hs A (A \ r)ᶜ
      hA hopen.isClosed_compl hcover ⟨y,hys,hya⟩ ⟨x,hx,hxo⟩
    exact hzO ⟨hzA,fun hzr => disjoint_left.mp aso hzs hzr⟩
namespace Set
theorem qZR
    {U O : Set X} (hO : IsOpen O) (aso : Disjoint O U) : closure U ⊆ Oᶜ :=
  closure_minimal (fun _ hx ho => disjoint_left.mp aso ho hx) hO.isClosed_compl
theorem aaYA {ι : Type*}
    (A r : ι → Set X) {U : Set X}
    (cy4 : ∀ i, IsClosed (A i)) (ds9 : ∀ i, IsPreconnected (A i))
    (hopen : ∀ i, IsOpen (A i \ r i))
    (hrA : ∀ i, r i ⊆ A i) (hrne : ∀ i, (r i).Nonempty)
    (qZS : ∀ i, r i ⊆ closure U)
    (dEL : ∀ i, Disjoint (A i \ r i) U)
    (kf0 : Pairwise fun i j => Disjoint (r i) (r j)) :
    Pairwise fun i j => Disjoint (A i) (A j) := by
  have hclosure (i : ι) : closure U ⊆ (A i \ r i)ᶜ :=
    qZR (hopen i) (dEL i)
  have aso (i j : ι) (hij : i ≠ j) : Disjoint (A i) (r j) := by
    apply disjoint_left.mpr
    intro x hx hrj
    have hnri : x ∉ r i := fun hri => disjoint_left.mp (kf0 hij) hri hrj
    exact hclosure i (qZS j hrj) ⟨hx,hnri⟩
  intro i j hij
  rcases (ds9 i).qZQ
      (cy4 j) (hopen j) (aso i j hij) with lU | abY
  · obtain ⟨x,hxr⟩ := hrne i
    exact False.elim (hclosure j (qZS i hxr) (lU (hrA i hxr)))
  · exact disjoint_left.mpr fun x hx hj => abY hx hj
end Set
end
section
open Set
namespace Topology
variable {X : Type*} [Qa X]
theorem mDw {P D : Set X}
    [Qo P] (hP : IsClosed P) (hD : IsClosed D)
    (hDc : IsConnected D) {a b : X} (ha : a ∈ P ∩ D) (hb : b ∈ P ∩ D)
    (aph : P ∩ D ⊆ connectedComponentIn P a ∪ connectedComponentIn P b) :
    connectedComponentIn (P ∪ D) a =
      (connectedComponentIn P a ∪ connectedComponentIn P b) ∪ D := by
  classical
  let A := connectedComponentIn P a ∪ connectedComponentIn P b
  have cy4 : IsClosed A := by
    dsimp only [A]
    rw [connectedComponentIn_eq_image ha.1, connectedComponentIn_eq_image hb.1]
    exact (hP.isClosedMap_subtype_val _ isClosed_connectedComponent).union
      (hP.isClosedMap_subtype_val _ isClosed_connectedComponent)
  have bGO : IsClosed (P \ A) := by
    have hsub : (Subtype.val : P → X) ''
        (connectedComponent (⟨a, ha.1⟩ : P) ∪
          connectedComponent (⟨b, hb.1⟩ : P))ᶜ = P \ A := by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective,
        Subtype.range_val, image_union, ← connectedComponentIn_eq_image ha.1,
        ← connectedComponentIn_eq_image hb.1]
    rw [← hsub]
    exact hP.isClosedMap_subtype_val _
      ((isOpen_connectedComponent.union isOpen_connectedComponent).isClosed_compl)
  have hcover : P ∪ D ⊆ (A ∪ D) ∪ (P \ A) := by
    intro x hx
    rcases hx with hx | hx
    · by_cases hxA : x ∈ A
      · exact Or.inl (Or.inl hxA)
      · exact Or.inr ⟨hx, hxA⟩
    · exact Or.inl (Or.inr hx)
  have hsep : Disjoint (A ∪ D) (P \ A) := by
    apply disjoint_left.mpr
    rintro x (hxA | hxD) hx
    · exact hx.2 hxA
    · exact hx.2 (aph ⟨hx.1, hxD⟩)
  have j4 : connectedComponentIn (P ∪ D) a ⊆ A ∪ D := by
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (F := P ∪ D) (x := a))
      (A ∪ D) (P \ A) (cy4.union hD) bGO
      ((connectedComponentIn_subset (P ∪ D) a).trans hcover)
      (by rw [hsep.inter_eq, inter_empty])
    rcases h with h | h
    · exact h
    · exact False.elim ((h (mem_connectedComponentIn (Or.inl ha.1))).2
        (Or.inl (mem_connectedComponentIn ha.1)))
  have hDa : D ⊆ connectedComponentIn (P ∪ D) a :=
    hDc.isPreconnected.subset_connectedComponentIn ha.2 subset_union_right
  have hba : b ∈ connectedComponentIn (P ∪ D) a := hDa hb.2
  apply Subset.antisymm j4
  apply union_subset _ hDa
  apply union_subset (connectedComponentIn_mono a subset_union_left)
  have hB := connectedComponentIn_mono b (show P ⊆ P ∪ D from subset_union_left)
  rwa [connectedComponentIn_eq hba] at *
theorem mDv {P D : Set X}
    [Qo P] (hP : IsClosed P) (hD : IsClosed D)
    (hDc : IsConnected D) {a b x : X} (ha : a ∈ P ∩ D) (hb : b ∈ P ∩ D)
    (aph : P ∩ D ⊆ connectedComponentIn P a ∪ connectedComponentIn P b)
    (hx : x ∈ P)
    (iQj : x ∉ connectedComponentIn P a ∪ connectedComponentIn P b) :
    connectedComponentIn (P ∪ D) x = connectedComponentIn P x := by
  have heq := mDw hP hD hDc ha hb aph
  have hnot : x ∉ connectedComponentIn (P ∪ D) a := by
    rw [heq]
    rintro (hxA | hxD)
    · exact iQj hxA
    · exact iQj (aph ⟨hx, hxD⟩)
  have hsub : connectedComponentIn (P ∪ D) x ⊆ P := by
    intro y hy
    rcases connectedComponentIn_subset (P ∪ D) x hy with hyP | hyD
    · exact hyP
    · have hya : y ∈ connectedComponentIn (P ∪ D) a := heq.symm ▸ Or.inr hyD
      have aap := (connectedComponentIn_eq hy).trans (connectedComponentIn_eq hya).symm
      exact False.elim (hnot (aap ▸ mem_connectedComponentIn (Or.inl hx)))
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn (Or.inl hx)) hsub)
    (connectedComponentIn_mono x subset_union_left)
theorem gQC {P D p q : Set X}
    [Qo P] (hP : IsClosed P) (hD : IsClosed D)
    (hDc : IsConnected D) (hp : IsConnected p) (hq : IsConnected q)
    (bwI : P ∩ D = p ∪ q) {a b : X} (ha : a ∈ p) (hb : b ∈ q) :
    connectedComponentIn (P ∪ D) a =
        (connectedComponentIn P a ∪ connectedComponentIn P b) ∪ D ∧
      ∀ x ∈ P, x ∉ connectedComponentIn P a ∪ connectedComponentIn P b →
        connectedComponentIn (P ∪ D) x = connectedComponentIn P x := by
  have hpP : p ⊆ P := subset_union_left.trans (bwI.symm.subset.trans inter_subset_left)
  have hqP : q ⊆ P := subset_union_right.trans (bwI.symm.subset.trans inter_subset_left)
  have ha' : a ∈ P ∩ D := bwI.symm ▸ Or.inl ha
  have hb' : b ∈ P ∩ D := bwI.symm ▸ Or.inr hb
  have aph : P ∩ D ⊆ connectedComponentIn P a ∪ connectedComponentIn P b := by
    rw [bwI]
    exact union_subset_union (hp.isPreconnected.subset_connectedComponentIn ha hpP)
      (hq.isPreconnected.subset_connectedComponentIn hb hqP)
  exact ⟨mDw hP hD hDc ha' hb' aph,
    fun _ hx aso => mDv
      hP hD hDc ha' hb' aph hx aso⟩
end Topology
end
section
open Module
namespace ContinuousAffineEquiv
theorem aayJ
    {E : Type*} [Qd E] [Qh ℝ E]
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 3)
    (p q : E) (hpq : p ≠ q) :
    ∃ F : ((ℝ × ℝ) × ℝ) ≃ᴬ[ℝ] E,
      ∀ t : ℝ, F ((0, 0), t) = AffineMap.lineMap p q t := by
  classical
  have hv : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  let Q : Submodule ℝ E := ℝ ∙ (q - p)
  let eQ : ℝ ≃ₗ[ℝ] Q := LinearEquiv.toSpanNonzeroSingleton ℝ E (q - p) hv
  have hQ : finrank ℝ Q = 1 := by simpa using eQ.symm.finrank_eq
  obtain ⟨P, hQP⟩ := Q.exists_isCompl
  let L := P.prodEquivOfIsCompl Q hQP.symm
  have hP : finrank ℝ P = 2 := by
    have hd := L.finrank_eq
    rw [finrank_prod, hQ, hdim] at hd
    omega
  let eP : (ℝ × ℝ) ≃ₗ[ℝ] P := LinearEquiv.ofFinrankEq _ _ (by
    simp [finrank_prod, hP])
  let e := (eP.prodCongr eQ).trans L
  have he (t : ℝ) : e ((0, 0), t) = t • (q - p) := by
    change (↑(eP 0) : E) + ↑(eQ t) = _
    simp only [map_zero, Submodule.coe_zero, zero_add]
    rfl
  let F := e.toAffineEquiv.toContinuousAffineEquiv.trans
    (ContinuousAffineEquiv.constVAdd ℝ E p)
  have hF (z : (ℝ × ℝ) × ℝ) : F z = e z + p := add_comm _ _
  exact ⟨F, fun t => by rw [hF, he, AffineMap.lineMap_apply_module']⟩
end ContinuousAffineEquiv
end
section
open scoped BigOperators
namespace PoincareMT.aY.a2b
variable {K V I : Type*} [Field K] [Fintype V] [Fintype I]
  [Qi V] [Qi I]
noncomputable def ccY (ends : I → Bool → V) : (I → K) →ₗ[K] (V → K) :=
  ∑ i, (LinearMap.proj i).smulRight
    (Pi.single (ends i true) 1 - Pi.single (ends i false) 1)
noncomputable def gRR : (V → K) →ₗ[K] K :=
  ∑ v, LinearMap.proj v
omit [Fintype V] [Qi I] in
@[simp] theorem mHQ (ends : I → Bool → V) (c : I → K) :
    ccY ends c =
      ∑ i, c i • (Pi.single (ends i true) 1 - Pi.single (ends i false) 1) := by
  simp [ccY, LinearMap.sum_apply]
omit [Qi V] in
@[simp] theorem qQJ (c : V → K) :
    gRR c = ∑ v, c v := by
  simp [gRR, LinearMap.sum_apply]
omit [Fintype V] in
@[simp] theorem aazu (ends : I → Bool → V) (i : I) :
    ccY ends (Pi.single i (1 : K)) =
      Pi.single (ends i true) 1 - Pi.single (ends i false) 1 := by
  simp [mHQ, Pi.single_apply]
omit [Qi I] in
theorem aazv :
    ∀ ends : I → Bool → V, LinearMap.range (ccY (K := K) ends) ≤
      LinearMap.ker gRR := by
  intro ends x hx
  obtain ⟨c, rfl⟩ := hx
  rw [LinearMap.mem_ker, mHQ, map_sum]
  simp only [map_smul, map_sub, qQJ]
  simp
omit [Fintype V] in
theorem aazw (ends : I → Bool → V) {v w : V}
    (h : Relation.EqvGen
      (fun a b => ∃ i, ends i false = a ∧ ends i true = b) v w) :
    (Pi.single w 1 : V → K) - Pi.single v 1 ∈
      LinearMap.range (ccY ends) := by
  induction h with
  | rel a b hab =>
      obtain ⟨i, rfl, rfl⟩ := hab
      exact ⟨Pi.single i 1, aazu ends i⟩
  | refl a => simp
  | symm a b _ ih =>
      simpa only [neg_sub] using
        (LinearMap.range (ccY (K := K) ends)).neg_mem ih
  | trans a b c _ _ hab hbc =>
      convert (LinearMap.range (ccY (K := K) ends)).add_mem hab hbc
        using 1
      abel
theorem aazx [Nonempty V] (ends : I → Bool → V)
    (hconn : ∀ v w, Relation.EqvGen
      (fun a b => ∃ i, ends i false = a ∧ ends i true = b) v w) :
    LinearMap.range (ccY (K := K) ends) =
      LinearMap.ker gRR := by
  apply le_antisymm (aazv ends)
  intro c hc
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hc0 : ∑ v, c v = 0 := by
    simpa only [LinearMap.mem_ker, qQJ] using hc
  have heq : c = ∑ v, c v • (Pi.single v 1 - Pi.single v₀ (1 : K)) := by
    rw [Finset.sum_congr rfl (fun v _ => smul_sub (c v) _ _), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hc0, zero_smul, sub_zero]
    exact pi_eq_sum_univ' c
  rw [heq]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _
    (aazw ends (hconn v₀ v))
theorem aazy [Nonempty V] (ends : I → Bool → V)
    (hconn : ∀ v w, Relation.EqvGen
      (fun a b => ∃ i, ends i false = a ∧ ends i true = b) v w) :
    Module.finrank K (LinearMap.ker (ccY (K := K) ends)) +
      Fintype.card V = Fintype.card I + 1 := by
  have hsurj : Function.Surjective (gRR (K := K) (V := V)) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    intro a
    exact ⟨Pi.single v a, by simp⟩
  have hsum := (gRR (K := K) (V := V)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, CommSemiring.finrank_self,
    Module.finrank_pi] at hsum
  have fq := (ccY (K := K) ends).finrank_range_add_finrank_ker
  rw [aazx ends hconn, Module.finrank_pi] at fq
  omega
end PoincareMT.aY.a2b
end
section
open Set
namespace PoincareMT.aY
theorem aamg
    {X A : Type*} [Qa X] [Qa A] {N S : Set X}
    (W : (A × unitInterval) ≃ₜ N) (hSN : S ⊆ N)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2) :
    ∃ H : A ≃ₜ S, ∀ a, (H a : X) = W (a,⟨1/2,by norm_num⟩) := by
  let mid : unitInterval := ⟨1/2,by norm_num⟩
  let f : A → S := fun a => ⟨W (a,mid),(hcenter (a,mid)).mpr rfl⟩
  let g : S → A := fun s => ((W.symm ⟨s,hSN s.property⟩)).1
  have hleft : Function.LeftInverse g f := by
    intro a
    change (W.symm (W (a,mid))).1 = a
    rw [W.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro s
    have ht : (W.symm ⟨s,hSN s.property⟩).2 = mid := by
      apply Subtype.ext
      apply (hcenter _).mp
      simpa only [W.apply_symm_apply] using s.property
    apply Subtype.ext
    change (W ((W.symm ⟨s,hSN s.property⟩).1,mid) : X) = s
    rw [← ht,Prod.mk.eta,W.apply_symm_apply]
  let H : A ≃ₜ S :=
    { toEquiv := ⟨f,g,hleft,hright⟩
      continuous_toFun := by unfold f; fun_prop
      continuous_invFun := by unfold g; fun_prop }
  exact ⟨H,fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem eBq
    {X : Type*} [Qa X] [T2Space X] {R U : Set X}
    (hR : Qg R) (hU : IsOpen U) (hUR : closure U ⊆ interior R) :
    Qg (R \ U) ∧
      interior (R \ U) = interior R \ closure U ∧
      frontier (R \ U) = frontier R ∪ frontier U ∧
      closure U ∩ (R \ U) = frontier U ∧
      closure U ∪ (R \ U) = R ∧
      Disjoint (frontier R) (frontier U) := by
  have hclosed : IsClosed (R \ U) := hR.isClosed.inter hU.isClosed_compl
  have hUC : U ⊆ closure U := subset_closure
  have hCR : closure U ⊆ R := hUR.trans interior_subset
  have hint : interior (R \ U) = interior R \ closure U := by
    rw [sdiff_eq, interior_inter, interior_compl]
    rfl
  have a6F : frontier U = closure U \ U := by
    rw [frontier, hU.interior_eq]
  refine ⟨hR.of_isClosed_subset hclosed sdiff_subset, hint, ?_, ?_, ?_, ?_⟩
  · rw [frontier, hclosed.closure_eq, hint, a6F]
    ext x
    constructor
    · rintro ⟨⟨hxR, hxU⟩, aga⟩
      by_cases hi : x ∈ interior R
      · exact Or.inr ⟨by
          by_contra hc
          exact aga ⟨hi, hc⟩, hxU⟩
      · exact Or.inl ⟨subset_closure hxR, hi⟩
    · rintro (hx | hx)
      · refine ⟨⟨hR.isClosed.frontier_subset hx, ?_⟩, fun hi => hx.2 hi.1⟩
        intro hu
        exact hx.2 (hUR (hUC hu))
      · exact ⟨⟨hCR hx.1, hx.2⟩, fun hi => hi.2 hx.1⟩
  · rw [a6F]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hCR hx.1, hx.2⟩⟩
  · apply Subset.antisymm (union_subset hCR sdiff_subset)
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl (hUC hu)
    · exact Or.inr ⟨hx, hu⟩
  · apply disjoint_left.mpr
    intro x hxR hxU
    exact hxR.2 (hUR (frontier_subset_closure hxU))
theorem qLz
    {E X : Type*} [Qa E] [Qa X] [T2Space X]
    {A : Set E} (hA : Qg A) (c : E × ℝ → X)
    (hc : Topology.IsEmbedding
      (fun z : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {r : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) :
    ∃ H : A ≃ₜ c '' (A ×ˢ ({r} : Set ℝ)),
      (∀ x : A, (H x : X) = c ((x : E), r)) ∧
      Qg (c '' (A ×ˢ ({r} : Set ℝ))) := by
  let f : A → X := fun x => c ((x : E), r)
  have hf : Qc f := hc.continuous.comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk
      (fun x => ⟨x.property, hr⟩))
  have hfi : Function.Injective f := by
    intro x y hxy
    have he : (⟨((x : E), r), ⟨x.property, hr⟩⟩ :
        (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) = ⟨((y : E), r), ⟨y.property, hr⟩⟩ := hc.injective
      (show c (⟨((x : E), r), ⟨x.property, hr⟩⟩ :
        (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) =
        c (⟨((y : E), r), ⟨y.property, hr⟩⟩ :
          (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) from hxy)
    exact Subtype.ext (congrArg Prod.fst (congrArg Subtype.val he))
  have hrange : range f = c '' (A ×ˢ ({r} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨((x : E), r), ⟨x.property, rfl⟩, rfl⟩
    · rintro ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩
      have hur : u = r := hu
      subst u
      exact ⟨⟨x, hx⟩, rfl⟩
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let H := (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hrange)
  refine ⟨H, fun _ => rfl, ?_⟩
  rw [← hrange]
  exact isCompact_range hf
theorem mC8
    {E X : Type*} [Qa E] [Qa X]
    {A : Set E} (c : E × ℝ → X)
    (hc : Topology.IsEmbedding
      (fun z : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ)) => c z))
    {r q : ℝ} (hr : r ∈ Icc (-1 : ℝ) 1) (hq : q ∈ Icc (-1 : ℝ) 1)
    (hrq : r ≠ q) :
    Disjoint (c '' (A ×ˢ ({r} : Set ℝ))) (c '' (A ×ˢ ({q} : Set ℝ))) := by
  apply disjoint_left.mpr
  rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ ⟨⟨y, v⟩, ⟨hy, hv⟩, he⟩
  have hur : u = r := hu
  have hvq : v = q := hv
  subst u
  subst v
  have hpair : (⟨(y, q), ⟨hy, hq⟩⟩ : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) =
      ⟨(x, r), ⟨hx, hr⟩⟩ := hc.injective
    (show c (⟨(y, q), ⟨hy, hq⟩⟩ : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) =
      c (⟨(x, r), ⟨hx, hr⟩⟩ : (A ×ˢ Icc (-1 : ℝ) 1 : Set (E × ℝ))) from he)
  exact hrq (congrArg Prod.snd (congrArg Subtype.val hpair)).symm
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem aani
    {X A : Type*} [Qa X] [Qa A] {N : Set X}
    (W : (A × unitInterval) ≃ₜ N) (t : unitInterval) :
    ∃ (B : Set X) (H : A ≃ₜ B), ∀ a, (H a : X) = W (a,t) := by
  let B := range (fun a => (W (a,t) : X))
  let f : A → B := fun a => ⟨W (a,t),⟨a,rfl⟩⟩
  have hBN : B ⊆ N := by rintro _ ⟨a,rfl⟩; exact (W (a,t)).property
  let g : B → A := fun x => (W.symm ⟨x,hBN x.property⟩).1
  have hleft : Function.LeftInverse g f := by
    intro a
    change (W.symm (W (a,t))).1 = a
    rw [W.symm_apply_apply]
  have hright : Function.RightInverse g f := by
    intro x
    obtain ⟨a,ha⟩ := x.property
    have he : f a = x := Subtype.ext ha
    rw [← he,hleft]
  let H : A ≃ₜ B :=
    { toEquiv := ⟨f,g,hleft,hright⟩
      continuous_toFun := by unfold f; fun_prop
      continuous_invFun := by unfold g; fun_prop }
  exact ⟨B,H,fun _ => rfl⟩
theorem aanj
    {X κ : Type*} [Qa X]
    {A : κ → Type*} [∀ i, Qa (A i)] {R Q : Set X}
    (O : κ → Set X) (W : ∀ i, (A i × unitInterval) ≃ₜ closure (O i))
    (hQ : Q = R \ ⋃ i,O i) (hCR : ∀ i, closure (O i) ⊆ R)
    (hCC : Pairwise fun i j => Disjoint (closure (O i)) (closure (O j)))
    (aa9 : ∀ i z, (W i z : X) ∈ O i ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1) :
    ∃ (B : κ × Bool → Set X) (H : ∀ i b, A i ≃ₜ B (i,b)),
      (∀ i a, (W i (a,0) : X) = H i false a ∧ (W i (a,1) : X) = H i true a) ∧
      (∀ i, closure (O i) ∩ Q = B (i,false) ∪ B (i,true)) ∧
      (∀ b, B b ⊆ frontier Q) ∧ (⋃ i,closure (O i)) ∪ Q = R := by
  classical
  choose B H hH using fun b : κ × Bool =>
    aani (W b.1) (if b.2 then 1 else 0)
  have hBN (i) (b) : B (i,b) ⊆ closure (O i) := by
    intro x hx
    obtain ⟨a,ha⟩ := (H (i,b)).surjective ⟨x,hx⟩
    have he : (W i (a,if b then 1 else 0) : X) = x :=
      (hH (i,b) a).symm.trans (congrArg Subtype.val ha)
    exact he ▸ (W i _).property
  have hBQ (i) (b) : B (i,b) ⊆ Q := by
    intro x hx
    apply hQ.symm.subset
    refine ⟨hCR i (hBN i b hx),?_⟩
    intro xQ
    obtain ⟨j,hj⟩ := mem_iUnion.mp xQ
    by_cases hij : i = j
    · subst j
      obtain ⟨a,ha⟩ := (H (i,b)).surjective ⟨x,hx⟩
      have he : (W i (a,if b then 1 else 0) : X) = x :=
        (hH (i,b) a).symm.trans (congrArg Subtype.val ha)
      have ht := (aa9 i _).mp (he.symm ▸ hj)
      cases b <;> norm_num at ht
    · exact disjoint_left.mp (hCC hij) (hBN i b hx) (subset_closure hj)
  refine ⟨B,fun i b => H (i,b),?_,?_,?_,?_⟩
  · intro i a
    exact ⟨(hH (i,false) a).symm,(hH (i,true) a).symm⟩
  · intro i
    apply subset_antisymm
    · rintro x ⟨hxN,hxQ⟩
      let z := (W i).symm ⟨x,hxN⟩
      have hz : (W i z : X) = x := congrArg Subtype.val ((W i).apply_symm_apply _)
      have hn : ¬ (0 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) := by
        intro ht
        exact (hQ.subset hxQ).2 (mem_iUnion.mpr ⟨i,hz ▸ (aa9 i z).mpr ht⟩)
      have j6 : z.2 = 0 ∨ z.2 = 1 := by
        have hb := z.2.property
        by_cases he : (z.2 : ℝ) = 0
        · exact Or.inl (Subtype.ext he)
        · have hpos : 0 < (z.2 : ℝ) := lt_of_le_of_ne hb.1 (Ne.symm he)
          have hge : 1 ≤ (z.2 : ℝ) := not_lt.mp (fun ht => hn ⟨hpos,ht⟩)
          exact Or.inr (Subtype.ext (le_antisymm hb.2 hge))
      have hmem (b : Bool) (ht : z.2 = if b then 1 else 0) : x ∈ B (i,b) := by
        have he : (H (i,b) z.1 : X) = x := by rw [hH,← ht]; exact hz
        exact he ▸ (H (i,b) z.1).property
      rcases j6 with ht | ht
      · exact Or.inl (hmem false ht)
      · exact Or.inr (hmem true ht)
    · intro x hx
      rcases hx with hx | hx
      · exact ⟨hBN i false hx,hBQ i false hx⟩
      · exact ⟨hBN i true hx,hBQ i true hx⟩
  · intro b x hx
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure (hBQ b.1 b.2 hx),?_⟩
    apply closure_mono (show O b.1 ⊆ Qᶜ from fun y hy hq =>
      (hQ.subset hq).2 (mem_iUnion.mpr ⟨b.1,hy⟩)) (hBN b.1 b.2 hx)
  · apply subset_antisymm
    · exact union_subset (iUnion_subset hCR) (hQ ▸ sdiff_subset)
    · intro x hx
      by_cases ho : x ∈ ⋃ i,O i
      · exact Or.inl (iUnion_mono (fun _ => subset_closure) ho)
      · exact Or.inr (hQ.symm.subset ⟨hx,ho⟩)
end PoincareMT.aY
end
section
namespace PoincareMT.aY
theorem aalF
    {A : Type*} (M : A → Prop) (C : A) (D : Bool → A)
    (aDB : D false ≠ D true → ¬ (M (D false) ∧ M (D true)))
    (abZ : C ≠ D false → C ≠ D true → ¬ M C) :
    ∃ b : Bool, (C = D b ∨ ¬ M C ∨ ¬ M (D b)) ∧
      (D (!b) = C ∨ D (!b) = D b ∨ ¬ M (D (!b))) := by
  classical
  by_cases h0 : C = D false
  · by_cases h1 : C = D true
    · exact ⟨false, Or.inl h0, Or.inl h1.symm⟩
    · refine ⟨true, ?_, Or.inl h0.symm⟩
      by_cases hm : M C
      · exact Or.inr (Or.inr (fun hmt => aDB (by simpa [← h0] using h1)
          ⟨h0 ▸ hm, hmt⟩))
      · exact Or.inr (Or.inl hm)
  · by_cases h1 : C = D true
    · refine ⟨false, ?_, Or.inl h1.symm⟩
      by_cases hm : M C
      · exact Or.inr (Or.inr (fun hmf => aDB (by
          intro h; exact h0 (h1.trans h.symm)) ⟨hmf, h1 ▸ hm⟩))
      · exact Or.inr (Or.inl hm)
    · have hn := abZ h0 h1
      by_cases hd : D false = D true
      · exact ⟨false, Or.inr (Or.inl hn), Or.inr (Or.inl hd.symm)⟩
      · by_cases hm : M (D false)
        · exact ⟨false, Or.inr (Or.inl hn), Or.inr (Or.inr
            (fun hmt => aDB hd ⟨hm, hmt⟩))⟩
        · exact ⟨true, Or.inr (Or.inl hn), Or.inr (Or.inr hm)⟩
end PoincareMT.aY
end
section
open Set Metric
open scoped Topology
namespace PoincareMT.aY
theorem aaor {S : Set ℝ} (hS : S.Finite)
    {u v : ℝ} (kS : Icc u v ∩ S = {u, v}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ,
      u - δ < a → a ≤ u → v ≤ b → b < v + δ →
      Icc a b ∩ S = {u, v} := by
  have hclosed : IsClosed (S \ {u, v}) := hS.sdiff.isClosed
  have hu : u ∈ (S \ {u, v})ᶜ := by simp
  have hv : v ∈ (S \ {u, v})ᶜ := by simp
  obtain ⟨εu, hεu, aaos⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl u hu
  obtain ⟨εv, hεv, aaot⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl v hv
  refine ⟨min εu εv, lt_min hεu hεv, ?_⟩
  intro a b ha hau hvb hb
  apply Subset.antisymm
  · rintro x ⟨hx, hxS⟩
    by_cases hxu : x < u
    · have hdist : dist x u < εu := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxu)]
        linarith [min_le_left εu εv, hx.1]
      by_contra hn
      exact aaos hdist ⟨hxS, hn⟩
    · by_cases hvx : v < x
      · have hdist : dist x v < εv := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hvx)]
          linarith [min_le_right εu εv, hx.2]
        by_contra hn
        exact aaot hdist ⟨hxS, hn⟩
      · exact kS.subset ⟨⟨le_of_not_gt hxu, le_of_not_gt hvx⟩, hxS⟩
  · intro x hx
    have hxi := kS.symm.subset hx
    exact ⟨⟨hau.trans hxi.1.1, hxi.1.2.trans hvb⟩, hxi.2⟩
theorem aaom {S : Set ℝ} (hS : S.Finite)
    {f g : ℝ → ℝ} (hf : Qp f 0) (hg : Qp g 0)
    (kS : Icc (f 0) (g 0) ∩ S = {f 0, g 0}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c : ℝ, |c| < ε →
      f c ≤ f 0 → g 0 ≤ g c → Icc (f c) (g c) ∩ S = {f 0, g 0} := by
  obtain ⟨δ, hδ, adr⟩ := aaor hS kS
  have hlo : ∀ᶠ c in 𝓝 (0 : ℝ), f 0 - δ < f c :=
    hf.eventually (lt_mem_nhds (by linarith))
  have hhi : ∀ᶠ c in 𝓝 (0 : ℝ), g c < g 0 + δ :=
    hg.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, iJ⟩ := Metric.eventually_nhds_iff.mp (hlo.and hhi)
  refine ⟨ε, hε, ?_⟩
  intro c hc hfc hgc
  have h := iJ (by simpa only [Real.dist_eq, sub_zero] using hc)
  exact adr (f c) (g c) h.1 hfc hgc h.2
end PoincareMT.aY
end
section
open Set Metric
open scoped Topology
namespace Set.Finite
theorem aao7
    {E : Type*} [MetricSpace E] {V : Set E} (hV : V.Finite)
    {f : E → ℝ} (hf : Qc f) :
    ∃ δ > 0, ∀ v ∈ V, ∀ y, dist y v < δ →
      (f v < 0 → f y < 0) ∧ (0 < f v → 0 < f y) := by
  have hpoint (v : E) : ∃ δ > 0, ∀ y, dist y v < δ →
      (f v < 0 → f y < 0) ∧ (0 < f v → 0 < f y) := by
    rcases lt_trichotomy (f v) 0 with hn | hz | hp
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt hf continuous_const).mem_nhds hn)
      exact ⟨δ, hδ, fun y hy => ⟨fun _ => hball hy, fun h => (hn.not_gt h).elim⟩⟩
    · exact ⟨1, zero_lt_one, fun y _ => ⟨fun h => ((hz ▸ h).false).elim,
        fun h => ((hz ▸ h).false).elim⟩⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_lt continuous_const hf).mem_nhds hp)
      exact ⟨δ, hδ, fun y hy => ⟨fun h => (hp.not_gt h).elim, fun _ => hball hy⟩⟩
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
  | @insert v V hv hV ih =>
    obtain ⟨δ, hδ, eMs⟩ := ih
    obtain ⟨η, hη, aao8⟩ := hpoint v
    refine ⟨min δ η, lt_min hδ hη, ?_⟩
    intro x hx y hy
    rcases hx with rfl | hx
    · exact aao8 y (hy.trans_le (min_le_right _ _))
    · exact eMs x hx y (hy.trans_le (min_le_left _ _))
end Set.Finite
end
section
namespace PoincareMT.aY
theorem aanz
    (r : Fin 3 → Fin 3 → Prop)
    (hrefl : ∀ i, r i i)
    (hsymm : ∀ ⦃i j⦄, r i j → r j i)
    (adx : ∀ ⦃i j k⦄, r i j → r j k → r i k) :
    (∀ i j, r i j) ∨
      (r 0 1 ∧ ¬ r 0 2 ∧ ¬ r 1 2) ∨
      (r 0 2 ∧ ¬ r 0 1 ∧ ¬ r 1 2) ∨
      (r 1 2 ∧ ¬ r 0 1 ∧ ¬ r 0 2) ∨
      (¬ r 0 1 ∧ ¬ r 0 2 ∧ ¬ r 1 2) := by
  by_cases h01 : r 0 1
  · by_cases h02 : r 0 2
    · left
      intro i j
      fin_cases i <;> fin_cases j
      · exact hrefl 0
      · exact h01
      · exact h02
      · exact hsymm h01
      · exact hrefl 1
      · exact adx (hsymm h01) h02
      · exact hsymm h02
      · exact adx (hsymm h02) h01
      · exact hrefl 2
    · right
      left
      refine ⟨h01, h02, ?_⟩
      intro h12
      exact h02 (adx h01 h12)
  · by_cases h02 : r 0 2
    · right
      right
      left
      refine ⟨h02, h01, ?_⟩
      intro h12
      exact h01 (adx h02 (hsymm h12))
    · by_cases h12 : r 1 2
      · right
        right
        right
        left
        exact ⟨h12, h01, h02⟩
      · right
        right
        right
        right
        exact ⟨h01, h02, h12⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
local notation "V" => (ℝ × ℝ)
local notation "Z" => (Prod.snd : V → ℝ) ⁻¹' ({0} : Set ℝ)
theorem aao2
    {E : Type*} {G triangle base boundary : Set E}
    (R : E → V) (hG : G ⊆ triangle)
    (mJ : ∀ x ∈ triangle, (R x).2 = 0 ↔ x ∈ base)
    (hbase : base ⊆ boundary) (hfinite : (G ∩ boundary).Finite) :
    (R '' G) ∩ Z = R '' (G ∩ base) ∧ ((R '' G) ∩ Z).Finite := by
  have heq : (R '' G) ∩ Z = R '' (G ∩ base) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (mJ x (hG hx)).mp hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, brx⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (mJ x (hG hx)).mpr brx⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact (hfinite.subset (inter_subset_inter_right G hbase)).image R
end PoincareMT.aY
end
section
open Set
open scoped Topology
namespace PoincareMT.aY
private theorem qV4
    {f g : ℝ → ℝ} (hf : Qe f (Icc 0 1))
    (hg : Qe g (Icc 0 1)) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf1 : 0 < f 1) (hg1 : 0 < g 1) :
    ¬ Disjoint (f '' Ioc 0 1) (g '' Ioc 0 1) := by
  let y := min (f 1) (g 1) / 2
  have hy : 0 < y := half_pos (lt_min hf1 hg1)
  have hyf : y ≤ f 1 := (half_le_self (le_of_lt (lt_min hf1 hg1))).trans (min_le_left _ _)
  have hyg : y ≤ g 1 := (half_le_self (le_of_lt (lt_min hf1 hg1))).trans (min_le_right _ _)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hf
    (show y ∈ Icc (f 0) (f 1) by rw [hf0]; exact ⟨hy.le, hyf⟩)
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hg
    (show y ∈ Icc (g 0) (g 1) by rw [hg0]; exact ⟨hy.le, hyg⟩)
  have agR : 0 < s := lt_of_le_of_ne hs.1 (by
    intro h; have := hfs; rw [← h, hf0] at this; linarith)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (by
    intro h; have := hgt; rw [← h, hg0] at this; linarith)
  intro hdis
  exact disjoint_left.mp hdis ⟨s, ⟨agR, hs.2⟩, hfs⟩ ⟨t, ⟨htpos, ht.2⟩, hgt⟩
theorem aaPm
    {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Qe (f i) (Icc 0 1))
    (hzero : ∀ i, f i 0 = 0) (j6 : ∀ i, f i 1 ≠ 0)
    (hdis : Pairwise fun i j => Disjoint (f i '' Ioc 0 1) (f j '' Ioc 0 1)) :
    Fintype.card ι ≤ 2 := by
  classical
  let sign : ι → Bool := fun i => decide (0 < f i 1)
  have hinj : Function.Injective sign := by
    intro i j hij
    by_contra hne
    have hequiv : (0 < f i 1) ↔ (0 < f j 1) := by
      simpa only [sign, decide_eq_decide] using hij
    by_cases hi : 0 < f i 1
    · exact qV4 (hf i) (hf j) (hzero i) (hzero j)
        hi (hequiv.mp hi) (hdis hne)
    · have hj := mt hequiv.mpr hi
      have hi' : f i 1 < 0 := lt_of_le_of_ne (le_of_not_gt hi) (j6 i)
      have hj' : f j 1 < 0 := lt_of_le_of_ne (le_of_not_gt hj) (j6 j)
      have hneg : Disjoint ((fun t => -(f i t)) '' Ioc 0 1)
          ((fun t => -(f j t)) '' Ioc 0 1) := by
        apply disjoint_left.mpr
        rintro y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
        exact disjoint_left.mp (hdis hne) ⟨s, hs, rfl⟩
          ⟨t, ht, neg_injective (hty.trans hsy.symm)⟩
      exact qV4 (hf i).neg (hf j).neg
        (by simp only [Pi.neg_apply, hzero i, neg_zero])
        (by simp only [Pi.neg_apply, hzero j, neg_zero])
        (neg_pos.mpr hi') (neg_pos.mpr hj') hneg
  simpa using Fintype.card_le_of_injective sign hinj
theorem aaO7
    {X ι : Type*} [Qa X] [Fintype ι]
    (f : ι → ℝ → X) (p : X)
    (hf : ∀ i, Qe (f i) (Icc 0 1)) (hzero : ∀ i, f i 0 = p)
    (bHC : ∀ i t, t ∈ Ioc 0 1 → f i t ≠ p)
    (hdis : Pairwise fun i j => Disjoint (f i '' Ioc 0 1) (f j '' Ioc 0 1))
    (q : Qf X ℝ) (hp : p ∈ q.source) :
    Fintype.card ι ≤ 2 := by
  have ae3 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0, ∀ i, f i t ∈ q.source := by
    apply Filter.eventually_all.mpr
    intro i
    exact (hf i 0 (by simp)).preimage_mem_nhdsWithin
      (q.open_source.mem_nhds (by rw [hzero]; exact hp))
  obtain ⟨ε, hε, aaPn⟩ := Metric.mem_nhdsWithin_iff.mp ae3
  let r := min (ε / 2) 1
  have hr : 0 < r := lt_min (half_pos hε) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have htime {t : ℝ} (ht : t ∈ Icc 0 1) : r * t ∈ Icc 0 1 :=
    ⟨mul_nonneg hr.le ht.1, (mul_le_of_le_one_right hr.le ht.2).trans hr1⟩
  have aI4 {t : ℝ} (ht : t ∈ Ioc 0 1) : r * t ∈ Ioc 0 1 :=
    ⟨mul_pos hr ht.1, (htime ⟨ht.1.le,ht.2⟩).2⟩
  have hsource (i : ι) {t : ℝ} (ht : t ∈ Icc 0 1) : f i (r * t) ∈ q.source := by
    apply aaPn ⟨?_, htime ht⟩ i
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (htime ht).1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hr.le ht.2) hrε
  let g : ι → ℝ → ℝ := fun i t => q (f i (r * t)) - q p
  apply aaPm g
  · intro i
    exact (q.continuousOn.comp ((hf i).comp
      (continuous_const.mul continuous_id).continuousOn (fun _ ht => htime ht))
      (fun _ ht => hsource i ht)).sub continuousOn_const
  · intro i
    simp only [g, mul_zero, hzero, sub_self]
  · intro i h
    have heq : q (f i r) = q p := by simpa only [g, mul_one, sub_eq_zero] using h
    exact bHC i r ⟨hr,hr1⟩ (q.injOn (by simpa using hsource i (show (1 : ℝ) ∈ Icc 0 1 by simp)) hp heq)
  · intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨s, hs, hsy⟩ ⟨t, ht, hty⟩
    have heq : f i (r * s) = f j (r * t) := q.injOn
      (hsource i ⟨hs.1.le,hs.2⟩) (hsource j ⟨ht.1.le,ht.2⟩)
      (sub_left_injective (hsy.trans hty.symm))
    exact disjoint_left.mp (hdis hij) ⟨r*s,aI4 hs,rfl⟩ ⟨r*t,aI4 ht,heq.symm⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qRk
    {X κ : Type*} [Qa X] [Qi κ]
    (S : κ → Set X) (i : κ)
    (hdis : Pairwise fun j k => Disjoint (S j) (S k))
    (N : Bool → Set X) (czr : ∀ b, IsClosed (N b))
    (coO : Disjoint (N true) (N false))
    (C F : Set X) (hC : IsClosed C)
    (fLL : ∀ j, j ≠ i → Disjoint C (S j))
    (abY : (N true ∪ N false) \ C = S i \ C)
    (bqs : ∀ b, N b ⊆ S i ∪ C)
    (jXx : ∀ b, Disjoint (N b ∩ F) C) :
    ∀ b, ∃ G : Set X, IsOpen G ∧
      ((⋃ j, Function.update S i (N b) j) ∩ F) ⊆ G ∧
      ∀ x ∈ G, (x ∈ ⋃ j, Function.update S i (N b) j) ↔ x ∈ ⋃ j, S j := by
  intro b
  have hpair : Disjoint (N b) (N (!b)) := by
    cases b
    · exact coO.symm
    · exact coO
  have abZ (j : κ) (hji : j ≠ i) : Disjoint (S j) (N (!b)) := by
    apply disjoint_left.mpr
    intro x hx hn
    rcases bqs (!b) hn with hs | hc
    · exact disjoint_left.mp (hdis hji) hx hs
    · exact disjoint_left.mp (fLL j hji) hc hx
  refine ⟨(C ∪ N (!b))ᶜ,(hC.union (czr (!b))).isOpen_compl,?_,?_⟩
  · rintro x ⟨hx,hxF⟩ (hc | hn)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self] at hj
        exact disjoint_left.mp (jXx b) ⟨hj,hxF⟩ hc
      · simp only [Function.update_of_ne hji] at hj
        exact disjoint_left.mp (fLL j hji) hc hj
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self] at hj
        exact disjoint_left.mp hpair hj hn
      · simp only [Function.update_of_ne hji] at hj
        exact disjoint_left.mp (abZ j hji) hj hn
  · intro x hx
    have hxC : x ∉ C := fun hc => hx (Or.inl hc)
    have hxN : x ∉ N (!b) := fun hn => hx (Or.inr hn)
    constructor
    · intro hnew
      obtain ⟨j,hj⟩ := mem_iUnion.mp hnew
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self] at hj
        apply mem_iUnion_of_mem i
        apply (abY.subset ⟨?_,hxC⟩).1
        cases b
        · exact Or.inr hj
        · exact Or.inl hj
      · exact mem_iUnion_of_mem j (by simpa only [Function.update_of_ne hji] using hj)
    · intro hold
      obtain ⟨j,hj⟩ := mem_iUnion.mp hold
      by_cases hji : j = i
      · subst j
        have hn := (abY.superset ⟨hj,hxC⟩).1
        apply mem_iUnion_of_mem i
        simp only [Function.update_self]
        cases b <;> simp only [Bool.not_false,Bool.not_true] at hxN
        · exact hn.resolve_left hxN
        · exact hn.resolve_right hxN
      · exact mem_iUnion_of_mem j (by simpa only [Function.update_of_ne hji] using hj)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem qNB
    {X E : Type*} [Qa X] [Qa E]
    {U : Set X} [Nonempty U] (hU : IsOpen U)
    {V W : Set E} (hVW : V ⊆ W)
    (hV : IsOpen ((Subtype.val : W → E) ⁻¹' V)) (H : U ≃ₜ V) :
    ∃ M : Qf X W,M.source = U ∧
      M.target = (Subtype.val : W → E) ⁻¹' V ∧
      ∀ x : U,(M x : E) = H x := by
  let A := (Subtype.val : W → E) ⁻¹' V
  let K : V ≃ₜ A := {
    toFun := fun x => ⟨⟨x,hVW x.property⟩,x.property⟩
    invFun := fun x => ⟨x.val.val,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let f : U → W := fun x => ⟨H x,hVW (H x).property⟩
  have hf : Topology.IsOpenEmbedding f :=
    hV.isOpenEmbedding_subtypeVal.comp (H.trans K).isOpenEmbedding
  let j := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → X)
  let k := hf.toOpenPartialHomeomorph f
  let M := j.symm.trans k
  have hrange : range f = (Subtype.val : W → E) ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (H x).property
    · intro hy
      obtain ⟨x,hx⟩ := H.surjective ⟨y,hy⟩
      exact ⟨x,Subtype.ext (congrArg (fun z : V => (z : E)) hx)⟩
  refine ⟨M,?_,?_,?_⟩
  · simp only [M,OpenPartialHomeomorph.trans_source,j,k,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.symm_source,preimage_univ,inter_univ,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,Subtype.range_coe]
  · simpa only [M,OpenPartialHomeomorph.trans_target,j,k,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source,
      OpenPartialHomeomorph.symm_target,preimage_univ,inter_univ,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,image_univ] using hrange
  · intro x
    have hx : j.symm (x : X) = x := j.left_inv (mem_univ x)
    change (H (j.symm x) : E) = H x
    rw [hx]
theorem qNC
    {X E : Type*} [Qa X] [Qa E]
    {U R : Set X} {V W T : Set E}
    (H : U ≃ₜ V) (M : Qf X W)
    (ae5 : ∀ x : U,(M x : E) = H x)
    (hRU : R ⊆ U) (hTV : T ⊆ V)
    (hmark : ∀ x : U,(x : X) ∈ R ↔ (H x : E) ∈ T) :
    M '' R = (Subtype.val : W → E) ⁻¹' T := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (M x : E) ∈ T
    rw [ae5 ⟨x,hRU hx⟩]
    exact (hmark ⟨x,hRU hx⟩).mp hx
  · intro hy
    let x : U := H.symm ⟨y,hTV hy⟩
    have hHx : (H x : E) = y := congrArg Subtype.val (H.apply_symm_apply ⟨y,hTV hy⟩)
    refine ⟨x,(hmark x).mpr (hHx.symm ▸ hy),?_⟩
    exact Subtype.ext ((ae5 x).trans hHx)
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
theorem mNs
    {E X : Type*} [Qa E] [Qa X]
    {R : Set X} {A T : Set E} (hAT : A ⊆ T) (hFR : frontier R ⊆ R)
    (H : R ≃ₜ T) (g : E → R)
    (hg : ∀ z : T, (g z : X) = (H.symm z : X))
    (fq : ∀ z ∈ T, (g z : X) ∈ frontier R ↔ z ∈ A) :
    ∃ HB : A ≃ₜ frontier R,
      (∀ z : A, (HB z : X) = (g z : X)) ∧
      ∀ x : frontier R, (HB.symm x : E) = (H ⟨x, hFR x.property⟩ : E) := by
  have hgm (x : R) : g (H x) = x := by
    apply Subtype.ext
    rw [hg (H x), H.symm_apply_apply]
  let f : A → frontier R := fun z =>
    ⟨H.symm (Set.inclusion hAT z), by
      rw [← hg (Set.inclusion hAT z)]
      exact (fq z (hAT z.property)).mpr z.property⟩
  let k : frontier R → A := fun x =>
    ⟨H ⟨x, hFR x.property⟩, by
      apply (fq _ (H ⟨x, hFR x.property⟩).property).mp
      rw [hgm]
      exact x.property⟩
  let HB : A ≃ₜ frontier R :=
    { toFun := f
      invFun := k
      left_inv := by
        intro z
        apply Subtype.ext
        change (H (H.symm (Set.inclusion hAT z)) : E) = (z : E)
        exact congrArg (fun y : T => (y : E)) (H.apply_symm_apply (Set.inclusion hAT z))
      right_inv := by
        intro x
        apply Subtype.ext
        change (H.symm (H ⟨x, hFR x.property⟩) : X) = (x : X)
        exact congrArg (fun y : R => (y : X)) (H.symm_apply_apply ⟨x, hFR x.property⟩)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp
          (H.symm.continuous.comp (continuous_inclusion hAT))
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp
          (H.continuous.comp (continuous_inclusion hFR)) }
  exact ⟨HB, fun z => (hg (Set.inclusion hAT z)).symm, fun _ => rfl⟩
end PoincareMT.aY
end
section
namespace PoincareMT.aY
theorem aaR5
    {ρ α : Type*} [Qi ρ] [Qi α]
    (aia retained : Finset ρ) (ana : retained ⊆ aia) (owner : ρ → α) :
    retained.card - (retained.image owner).card ≤ aia.card - (aia.image owner).card := by
  have hcover : aia.image owner ⊆ retained.image owner ∪ (aia \ retained).image owner := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    by_cases hir : i ∈ retained
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem owner hir)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem owner (Finset.mem_sdiff.mpr ⟨hi,hir⟩))
  have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hdiff := Finset.card_image_le (s := aia \ retained) (f := owner)
  have hsub := Finset.card_sdiff_add_card_eq_card ana
  have hbound := Finset.card_image_le (s := retained) (f := owner)
  omega
theorem aaR0
    {ρ α β : Type*} [Qi ρ] [Qi α] [Qi β]
    (aia retained : Finset ρ) (ana : retained ⊆ aia)
    (old : ρ → α) (new : ρ → β)
    (dpR : ∀ i ∈ retained, ∀ j ∈ retained, new i = new j → old i = old j) :
    retained.card - (retained.image new).card ≤ aia.card - (aia.image old).card := by
  classical
  by_cases hne : retained.Nonempty
  · obtain ⟨a,ha⟩ := hne
    let parent : β → α := fun d => if h : ∃ i ∈ retained, new i = d then old h.choose else old a
    have bkd (i : ρ) (hi : i ∈ retained) : parent (new i) = old i := by
      have h : ∃ j ∈ retained, new j = new i := ⟨i,hi,rfl⟩
      simp only [parent,dif_pos h]
      exact dpR h.choose h.choose_spec.1 i hi h.choose_spec.2
    have himage : (retained.image new).image parent = retained.image old := by
      rw [Finset.image_image]
      exact Finset.image_congr (fun i hi => bkd i hi)
    have hle := Finset.card_image_le (s := retained.image new) (f := parent)
    rw [himage] at hle
    exact (Nat.sub_le_sub_left hle _).trans (aaR5 aia retained ana old)
  · simp only [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne]
theorem aaR6
    {ρ α β : Type*} [Qi α] [Qi β]
    (aia : Finset ρ) (old : ρ → α) (new : ρ → β)
    (dpR : ∀ i ∈ aia, ∀ j ∈ aia, new i = new j → old i = old j)
    {a b : ρ} (ha : a ∈ aia) (hb : b ∈ aia)
    (aap : old a = old b) (hsplit : new a ≠ new b) :
    aia.card - (aia.image new).card < aia.card - (aia.image old).card := by
  classical
  let parent : β → α := fun d => if h : ∃ i ∈ aia, new i = d then
    old h.choose else old a
  have bkd (i : ρ) (hi : i ∈ aia) : parent (new i) = old i := by
    have h : ∃ j ∈ aia, new j = new i := ⟨i,hi,rfl⟩
    simp only [parent,dif_pos h]
    exact dpR h.choose h.choose_spec.1 i hi h.choose_spec.2
  have himage : (aia.image new).image parent = aia.image old := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun i hi => bkd i hi)
  have hne : ((aia.image new).image parent).card ≠ (aia.image new).card := by
    intro hcard
    have hinj := Finset.card_image_iff.mp hcard
    apply hsplit
    exact hinj (Finset.mem_image_of_mem new ha) (Finset.mem_image_of_mem new hb)
      ((bkd a ha).trans (aap.trans (bkd b hb).symm))
  have hle := Finset.card_image_le (s := aia.image new) (f := parent)
  have hbound := Finset.card_image_le (s := aia) (f := new)
  rw [himage] at hne hle
  omega
theorem aaRZ
    {ρ α β : Type*} [Qi ρ] [Qi α] [Qi β]
    (aia retained : Finset ρ) (ana : retained ⊆ aia)
    (old : ρ → α) (new : ρ → β)
    (dpR : ∀ i ∈ retained, ∀ j ∈ retained, new i = new j → old i = old j)
    {a b : ρ} (ha : a ∈ aia) (hb : b ∈ aia) (hab : a ≠ b)
    (aap : old a = old b)
    (aZ6 : a ∈ retained → ∀ i ∈ retained, new i = new a → i = a) :
    retained.card - (retained.image new).card < aia.card - (aia.image old).card := by
  classical
  let extended : ρ → β ⊕ ρ := fun i => if i ∈ retained then .inl (new i) else .inr i
  have aaR7 : ∀ i ∈ aia, ∀ j ∈ aia, extended i = extended j → old i = old j := by
    intro i hi j hj hij
    by_cases hir : i ∈ retained <;> by_cases hjr : j ∈ retained
    · exact dpR i hir j hjr (by simpa [extended,hir,hjr] using hij)
    · simp [extended,hir,hjr] at hij
    · simp [extended,hir,hjr] at hij
    · have heq : i = j := by simpa [extended,hir,hjr] using hij
      rw [heq]
  have aaR8 : extended a ≠ extended b := by
    intro heq
    by_cases har : a ∈ retained <;> by_cases hbr : b ∈ retained
    · have hn : new b = new a := by simpa [extended,har,hbr] using heq.symm
      exact hab (aZ6 har b hbr hn).symm
    · simp [extended,har,hbr] at heq
    · simp [extended,har,hbr] at heq
    · exact hab (by simpa [extended,har,hbr] using heq)
  have hlt := aaR6 aia old extended aaR7 ha hb aap aaR8
  have aqU : aia.image extended =
      (retained.image new).image Sum.inl ∪ (aia \ retained).image Sum.inr := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      by_cases hir : i ∈ retained
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨new i,Finset.mem_image_of_mem new hir,by simp [extended,hir]⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨hi,hir⟩,by simp [extended,hir]⟩
    · intro hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_image.mpr ⟨i,ana hi,by simp [extended,hi]⟩
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
        have hi' := Finset.mem_sdiff.mp hi
        exact Finset.mem_image.mpr ⟨i,hi'.1,by simp [extended,hi'.2]⟩
  have hdis : Disjoint ((retained.image new).image (Sum.inl : β → β ⊕ ρ))
      ((aia \ retained).image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp hz'
    exact Sum.inl_ne_inr (hx.trans hy.symm)
  have hcount : (aia.image extended).card = (retained.image new).card + (aia \ retained).card := by
    rw [aqU,Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have hsub := Finset.card_sdiff_add_card_eq_card ana
  have hbound := Finset.card_image_le (s := retained) (f := new)
  rw [hcount] at hlt
  omega
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem aaUr
    {X ι α : Type*} [Qa X] [Finite ι]
    (C : ι → Set X) (hC : ∀ i, IsClosed (C i)) (hne : ∀ i, (C i).Nonempty)
    (hconn : IsPreconnected (⋃ i, C i))
    (label : ι → α)
    (kS : ∀ i j, (C i ∩ C j).Nonempty → label i = label j) :
    ∀ i j, label i = label j := by
  classical
  intro i j
  by_contra hij
  let P := ⋃ k : {k // label k = label i}, C k
  let Q := ⋃ k : {k // label k ≠ label i}, C k
  have hP : IsClosed P := isClosed_iUnion_of_finite (fun k : {k // label k = label i} => hC k)
  have hQ : IsClosed Q := isClosed_iUnion_of_finite (fun k : {k // label k ≠ label i} => hC k)
  have hcover : (⋃ k, C k) ⊆ P ∪ Q := by
    intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    by_cases heq : label k = label i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨k,heq⟩,hk⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,heq⟩,hk⟩)
  obtain ⟨x,hxi⟩ := hne i
  obtain ⟨y,hyj⟩ := hne j
  obtain ⟨z,_,hzP,hzQ⟩ := isPreconnected_closed_iff.mp hconn P Q hP hQ hcover
    ⟨x,mem_iUnion.mpr ⟨i,hxi⟩,mem_iUnion.mpr ⟨⟨i,rfl⟩,hxi⟩⟩
    ⟨y,mem_iUnion.mpr ⟨j,hyj⟩,mem_iUnion.mpr ⟨⟨j,Ne.symm hij⟩,hyj⟩⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp hzP
  obtain ⟨l,hl⟩ := mem_iUnion.mp hzQ
  exact l.2 ((kS k l ⟨z,hk,hl⟩).symm.trans k.2)
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem aaVg
    {E : Type*} [Qa E] [T2Space E]
    (A B S : Set E) (hA : Qg A) (r : E → E)
    (hr : Qe r A) (himage : r '' A = B)
    (hinj : InjOn r (A \ r ⁻¹' S)) :
    ∃ T : (A \ r ⁻¹' S : Set E) ≃ₜ (B \ S : Set E), ∀x, (T x : E) = r x := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : A → B := fun x => ⟨r x, himage ▸ mem_image_of_mem r x.property⟩
  have hf : Qc f := hr.domRestrict.codRestrict _
  let V : Set B := {y | (y : E) ∉ S}
  have hbij : Function.Bijective (V.restrictPreimage f) := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact hinj ⟨x.val.property,x.property⟩ ⟨y.val.property,y.property⟩
        (congrArg (fun z : V => (z.val : E)) h)
    · intro y
      obtain ⟨x,hx,hxy⟩ := show (y.val : E) ∈ r '' A by rw [himage]; exact y.val.property
      refine ⟨⟨⟨x,hx⟩,?_⟩,?_⟩
      · change r x ∉ S
        rw [hxy]
        exact y.property
      · apply Subtype.ext
        exact Subtype.ext hxy
  let e := (Equiv.ofBijective (V.restrictPreimage f) hbij).toHomeomorphOfContinuousClosed
    hf.restrictPreimage (hf.isClosedMap.restrictPreimage V)
  let a : (A \ r ⁻¹' S : Set E) ≃ₜ (f ⁻¹' V) :=
    { toFun := fun x => ⟨⟨x,x.property.1⟩,x.property.2⟩
      invFun := fun x => ⟨x.val, x.val.property,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let b : V ≃ₜ (B \ S : Set E) :=
    { toFun := fun x => ⟨x.val,x.val.property,x.property⟩
      invFun := fun x => ⟨⟨x,x.property.1⟩,x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨a.trans (e.trans b),fun _ => rfl⟩
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem aaU6
    {P X : Type*} [Qa P] [Qq P] [Qa X]
    (Γ : C(P × unitInterval,X)) {V : Set X}
    (az2 : ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → Γ (p,t) ∈ V)
    (p₀ : P) :
    ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 →
      Γ (p,t) ∈ connectedComponentIn V (Γ (p₀,⟨1/2,by norm_num,by norm_num⟩)) := by
  have hconn : IsPreconnected (Γ '' (univ ×ˢ Ioo (0 : unitInterval) 1)) :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image Γ Γ.continuous.continuousOn
  have hsub : Γ '' (univ ×ˢ Ioo (0 : unitInterval) 1) ⊆ V := by
    rintro _ ⟨⟨p,t⟩,⟨_,ht⟩,rfl⟩
    exact az2 p t ht.1 ht.2
  have hbase : Γ (p₀,⟨1/2,by norm_num,by norm_num⟩) ∈
      Γ '' (univ ×ˢ Ioo (0 : unitInterval) 1) := by
    apply mem_image_of_mem
    exact ⟨mem_univ _,show (0 : ℝ) < 1/2 ∧ 1/2 < (1 : ℝ) by norm_num⟩
  intro p t ht ht1
  exact hconn.subset_connectedComponentIn hbase hsub
    (mem_image_of_mem Γ ⟨mem_univ _,ht,ht1⟩)
end PoincareMT.aY.aeQ
end
section
open Set
namespace PoincareMT.aY.aeQ
theorem mNa
    {X Y : Type*} [Qa X] [T2Space X] [CompactSpace X]
    [Qa Y] [T2Space Y]
    {f : X → Y} (hf : Qc f) {y : Y} (hfinite : (f ⁻¹' {y}).Finite)
    {a b : X} (_ha : f a = y) (hb : f b = y)
    (kH : ∀ V : Set Y, IsOpen V → y ∈ V →
      ∃ C : Set X, IsPreconnected C ∧ C ⊆ f ⁻¹' V ∧ a ∈ closure C ∧ b ∈ closure C) :
    a = b := by
  classical
  by_contra hab
  have hclosed : IsClosed ((f ⁻¹' {y}) \ {a}) := hfinite.sdiff.isClosed
  have kFz : ({a} : Set X) ⊆ ((f ⁻¹' {y}) \ {a})ᶜ := by
    rintro x rfl
    exact fun hx => hx.2 rfl
  obtain ⟨U,hU,haU,hUc⟩ := normal_exists_closure_subset isClosed_singleton hclosed.isOpen_compl kFz
  have qYZ : a ∈ U := haU (mem_singleton a)
  have hbUc : b ∉ closure U := by
    intro h
    exact hUc h ⟨hb,fun he => hab he.symm⟩
  have cW : ∀ x ∈ frontier U, f x ≠ y := by
    intro x hx hxy
    by_cases hxa : x = a
    · subst x
      exact hx.2 (hU.interior_eq.symm ▸ qYZ)
    · exact hUc (frontier_subset_closure hx) ⟨hxy,hxa⟩
  let V := (f '' frontier U)ᶜ
  have hV : IsOpen V := (hf.isClosedMap _ isClosed_frontier).isOpen_compl
  have hyV : y ∈ V := by
    rintro ⟨x,hx,he⟩
    exact cW x hx he
  obtain ⟨C,hC,hCV,haC,hbC⟩ := kH V hV hyV
  have hsep : C ∩ (closure U ∩ Uᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,hxc,hxu⟩
    have hxf : x ∈ frontier U := ⟨hxc,by
      change x ∉ U at hxu
      rw [hU.interior_eq]
      exact hxu⟩
    exact hCV hx ⟨x,hxf,rfl⟩
  have hcover : C ⊆ closure U ∪ Uᶜ := by
    intro x _
    by_cases hx : x ∈ U
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC
    (closure U) Uᶜ isClosed_closure hU.isClosed_compl hcover hsep with hc | hc
  · exact hbUc ((closure_minimal hc isClosed_closure) hbC)
  · exact (closure_minimal hc hU.isClosed_compl haC) qYZ
end PoincareMT.aY.aeQ
end
section
open Set
namespace Homeomorph
theorem aaSA
    {X Y : Type*} [Qa X] [Qa Y]
    {A T : Set X} {B U : Set Y} (H : A ≃ₜ B)
    (hmark : ∀ x : A, (H x : Y) ∈ U ↔ (x : X) ∈ T) :
    ∃ G : (A ∩ T : Set X) ≃ₜ (B ∩ U : Set Y),
      ∀ x : (A ∩ T : Set X), (G x : Y) = H ⟨x,x.property.1⟩ := by
  let f : (A ∩ T : Set X) → (B ∩ U : Set Y) := fun x =>
    ⟨H ⟨x,x.property.1⟩,⟨(H ⟨x,x.property.1⟩).property,
      (hmark ⟨x,x.property.1⟩).mpr x.property.2⟩⟩
  have hinv (y : (B ∩ U : Set Y)) : (H.symm ⟨y,y.property.1⟩ : X) ∈ T := by
    apply (hmark (H.symm ⟨y,y.property.1⟩)).mp
    simpa only [H.apply_symm_apply] using y.property.2
  let q : (B ∩ U : Set Y) → (A ∩ T : Set X) := fun y =>
    ⟨H.symm ⟨y,y.property.1⟩,⟨(H.symm ⟨y,y.property.1⟩).property,hinv y⟩⟩
  let G : (A ∩ T : Set X) ≃ₜ (B ∩ U : Set Y) := {
    toFun := f
    invFun := q
    left_inv := by
      intro x
      apply Subtype.ext
      change (H.symm (H ⟨x,x.property.1⟩) : X) = x
      exact congrArg Subtype.val (H.symm_apply_apply _)
    right_inv := by
      intro y
      apply Subtype.ext
      change (H (H.symm ⟨y,y.property.1⟩) : Y) = y
      exact congrArg Subtype.val (H.apply_symm_apply _)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (H.continuous.comp
        (continuous_subtype_val.subtype_mk (fun x => x.property.1)))
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp (H.symm.continuous.comp
        (continuous_subtype_val.subtype_mk (fun y => y.property.1))) }
  exact ⟨G,fun _ => rfl⟩
theorem gRY
    {X Y : Type*} [Qa X] [Qa Y]
    {A : Set X} {B : Set Y} (H : A ≃ₜ B) {f : X → Y}
    (hval : ∀ x : A, f x = (H x : Y))
    {U : Set X} (hUA : U ⊆ A) {x : X} (hx : x ∈ U) :
    f '' connectedComponentIn U x = connectedComponentIn (f '' U) (f x) := by
  classical
  have hf : Qe f A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp H.continuous).congr (fun z => (hval z).symm)
  let q : Y → X := fun y => if hy : y ∈ B then (H.symm ⟨y,hy⟩ : X) else x
  have abR (y : B) : q y = (H.symm y : X) := by simp only [q,dif_pos y.property]
  have hq : Qe q B := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp H.symm.continuous).congr
      (fun y => (abR y).symm)
  have hfB (z : X) (hz : z ∈ A) : f z ∈ B := by
    rw [hval ⟨z,hz⟩]
    exact (H ⟨z,hz⟩).property
  have hleft (z : X) (hz : z ∈ A) : q (f z) = z := by
    rw [hval ⟨z,hz⟩,abR,H.symm_apply_apply]
  have hright (y : Y) (hy : y ∈ B) : f (q y) = y := by
    rw [abR ⟨y,hy⟩,hval,H.apply_symm_apply]
  have mMz : q '' (f '' U) = U := by
    rw [←image_comp]
    exact image_congr (fun z hz => hleft z (hUA hz)) |>.trans (image_id U)
  apply Subset.antisymm ((hf.mono hUA).image_connectedComponentIn_subset hx)
  intro y hy
  have gvn : f '' U ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    exact hfB z (hUA hz)
  have qXs := (hq.mono gvn).image_connectedComponentIn_subset (mem_image_of_mem f hx)
  rw [mMz,hleft x (hUA hx)] at qXs
  exact ⟨q y,qXs (mem_image_of_mem q hy),
    hright y (gvn (connectedComponentIn_subset _ _ hy))⟩
end Homeomorph
end
section
open Set unitInterval
namespace PoincareMT.aY
variable {X : Type*} [Qa X] {R C : Set X} {V : Set C}
theorem abtK
    (hC : IsClosed C) (hCR : C ⊆ interior R)
    (G : C(I × C, X)) (hGR : ∀ z, G z ∈ interior R)
    (hG0 : ∀ x : C, G (0, x) = (x : X))
    (hV : IsOpen V) (cW : (Subtype.val : C → X) ⁻¹' frontier C ⊆ V)
    (hfix : ∀ (t : I) (x : C), x ∈ V → G (t, x) = (x : X)) :
    ∃ (T : C(I × R, R)) (W : Set X),
      IsOpen W ∧ (interior C)ᶜ ⊆ W ∧
      (∀ (t : I) (x : C),
        (T (t, ⟨x, interior_subset (hCR x.property)⟩) : X) = G (t, x)) ∧
      (∀ (t : I) (x : R), (x : X) ∈ W → T (t, x) = x) ∧
      (∀ x : R, T (0, x) = x) ∧
      ∀ t : I,
        (fun x : R => T (t, x)) ⁻¹' ((Subtype.val : R → X) ⁻¹' frontier R) =
          (Subtype.val : R → X) ⁻¹' frontier R := by
  classical
  let f : I × R → X := fun z =>
    if hx : (z.2 : X) ∈ C then G (z.1, ⟨z.2, hx⟩) else z.2
  have hfC (t : I) (x : R) (hx : (x : X) ∈ C) :
      f (t, x) = G (t, ⟨x, hx⟩) := dif_pos hx
  have bpa (t : I) (x : R) (hx : (x : X) ∉ interior C) : f (t, x) = x := by
    by_cases hxC : (x : X) ∈ C
    · rw [hfC t x hxC]
      apply hfix
      apply cW
      rw [frontier, hC.closure_eq]
      exact ⟨hxC, hx⟩
    · exact dif_neg hxC
  let A : Set (I × R) := (fun z => (z.2 : X)) ⁻¹' C
  let B : Set (I × R) := (fun z => (z.2 : X)) ⁻¹' (interior C)ᶜ
  have hfA : Qe f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : A → I × C := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
    have hk : Qc k := continuous_subtype_val.fst.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val.snd).subtype_mk _)
    convert G.continuous.comp hk using 1
    ext z
    exact hfC z.1.1 z.1.2 z.2
  have hfB : Qe f B :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr
      (fun z hz => bpa z.1 z.2 hz)
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : (z.2 : X) ∈ C
    · exact Or.inl hz
    · exact Or.inr (fun h => hz (interior_subset h))
  have hfc : Qc f := by
    have h := hfA.union_of_isClosed hfB
      (hC.preimage (continuous_subtype_val.comp continuous_snd))
      (isOpen_interior.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd))
    rw [hcover] at h
    exact continuousOn_univ.mp h
  have hfR (z : I × R) : f z ∈ R := by
    by_cases hx : (z.2 : X) ∈ C
    · rw [show f z = G (z.1, ⟨z.2, hx⟩) from hfC z.1 z.2 hx]
      exact interior_subset (hGR _)
    · simpa only [f, dif_neg hx] using z.2.property
  let T : C(I × R, R) := ⟨fun z => ⟨f z, hfR z⟩, hfc.subtype_mk _⟩
  obtain ⟨O, hO, hVO⟩ := isOpen_induced_iff.mp hV
  refine ⟨T, O ∪ Cᶜ, hO.union hC.isOpen_compl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxC : x ∈ C
    · left
      have hxV : (⟨x, hxC⟩ : C) ∈ V := cW (by
        rw [frontier, hC.closure_eq]
        exact ⟨hxC, hx⟩)
      rwa [← hVO] at hxV
    · exact Or.inr hxC
  · intro t x
    exact hfC t ⟨x, interior_subset (hCR x.property)⟩ x.property
  · intro t x hx
    apply Subtype.ext
    change f (t, x) = (x : X)
    by_cases hxC : (x : X) ∈ C
    · rw [hfC t x hxC]
      apply hfix
      rw [← hVO]
      exact hx.resolve_right (fun h => h hxC)
    · exact dif_neg hxC
  · intro x
    apply Subtype.ext
    change f (0, x) = (x : X)
    by_cases hxC : (x : X) ∈ C
    · rw [hfC 0 x hxC, hG0]
    · exact dif_neg hxC
  · intro t
    ext x
    change f (t, x) ∈ frontier R ↔ (x : X) ∈ frontier R
    by_cases hxC : (x : X) ∈ C
    · rw [hfC t x hxC]
      exact iff_of_false (fun h => h.2 (hGR _)) (fun h => h.2 (hCR hxC))
    · rw [show f (t, x) = (x : X) from dif_neg hxC]
end PoincareMT.aY
end
section
open Set unitInterval
variable {E : Type*} [Qd E] [Qh ℝ E]
  {C : Set E} {A : Set C}
theorem Convex.achU (hC : Convex ℝ C)
    (hA : IsPreconnected A) (b : C) (hb : b ∈ A)
    (p : ℝ) [Fact (0 < p)] (f : C(C × Qb p, Qb p))
    (hf : ∀ x ∈ A, ∀ z : Qb p, f (x, z) = z) :
    ∃ l : C(C × Qb p, ℝ),
      (∀ w, (l w : Qb p) = f w - w.2) ∧
      ∀ x ∈ A, ∀ z : Qb p, l (x, z) = 0 := by
  let c : C(I × C, C) :=
    ⟨fun w => ⟨(1 - (w.1 : ℝ)) • (b : E) + (w.1 : ℝ) • (w.2 : E),
      hC b.property w.2.property (sub_nonneg.mpr w.1.property.2)
        w.1.property.1 (sub_add_cancel _ _)⟩, by fun_prop⟩
  have hc0 (x : C) : c (0, x) = b := by
    apply Subtype.ext
    simp [c]
  have hc1 (x : C) : c (1, x) = x := by
    apply Subtype.ext
    simp [c]
  have hcb (s : I) : c (s, b) = b := by
    apply Subtype.ext
    change (1 - (s : ℝ)) • (b : E) + (s : ℝ) • (b : E) = b
    rw [← add_smul, sub_add_cancel, one_smul]
  let H : C(I × (C × Qb p), Qb p) :=
    ⟨fun w => f (c (w.1, w.2.1), w.2.2) - w.2.2, by fun_prop⟩
  let z : C(C × Qb p, ℝ) := ContinuousMap.const _ 0
  have hH0 (w : C × Qb p) : H (0, w) = (z w : Qb p) := by
    change f (c (0, w.1), w.2) - w.2 = 0
    rw [hc0, hf b hb, sub_self]
  let cov := AddCircle.isCoveringMap_coe p
  let T := cov.liftHomotopy H z hH0
  have hT (s : I) (w : C × Qb p) :
      (T (s, w) : Qb p) = H (s, w) :=
    congr_fun (cov.liftHomotopy_lifts H z hH0) (s, w)
  have hT0 (w : C × Qb p) : T (0, w) = 0 :=
    cov.liftHomotopy_zero H z hH0 w
  have hTb (s : I) (y : Qb p) : T (s, (b, y)) = 0 := by
    have hcont : Qc (fun t : I => T (t, (b, y))) :=
      T.continuous.comp (continuous_id.prodMk continuous_const)
    have hconst := cov.const_of_comp hcont (fun t t' => by
      rw [hT, hT]
      change f (c (t, b), y) - y = f (c (t', b), y) - y
      rw [hcb, hcb]) s 0
    exact hconst.trans (hT0 (b, y))
  let l : C(C × Qb p, ℝ) :=
    T.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _))
  have hl (w : C × Qb p) : (l w : Qb p) = f w - w.2 := by
    change (T (1, w) : Qb p) = _
    rw [hT]
    change f (c (1, w.1), w.2) - w.2 = f w - w.2
    rw [hc1]
  refine ⟨l, hl, ?_⟩
  intro x hx y
  have hcont : Qc (fun a : C => l (a, y)) :=
    l.continuous.comp (continuous_id.prodMk continuous_const)
  have hconst := cov.constOn_of_comp hA hcont.continuousOn
    (fun a ha a' ha' => by rw [hl, hl, hf a ha, hf a' ha']) hx hb
  exact hconst.trans (hTb 1 y)
theorem Convex.acgU (hC : Convex ℝ C)
    (hA : IsPreconnected A) (b : C) (hb : b ∈ A)
    (p : ℝ) [Fact (0 < p)] (f : C(C × Qb p, C × Qb p))
    (hf : ∀ x ∈ A, ∀ z : Qb p, f (x, z) = (x, z)) :
    Nonempty ((ContinuousMap.id (C × Qb p)).HomotopyRel f (A ×ˢ univ)) := by
  let f2 : C(C × Qb p, Qb p) :=
    ⟨fun w => (f w).2, continuous_snd.comp f.continuous⟩
  obtain ⟨l, hl, hlA⟩ := hC.achU hA b hb p f2
    (fun x hx z => congrArg Prod.snd (hf x hx z))
  refine ⟨{
    toFun := fun w =>
      (⟨(1 - (w.1 : ℝ)) • (w.2.1 : E) + (w.1 : ℝ) • ((f w.2).1 : E),
        hC w.2.1.property (f w.2).1.property (sub_nonneg.mpr w.1.property.2)
          w.1.property.1 (sub_add_cancel _ _)⟩,
        w.2.2 + (((w.1 : ℝ) * l w.2 : ℝ) : Qb p))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro w
    apply Prod.ext
    · apply Subtype.ext
      simp
    · simp
  · intro w
    apply Prod.ext
    · apply Subtype.ext
      simp
    · change w.2 + (((1 : ℝ) * l w : ℝ) : Qb p) = (f w).2
      rw [one_mul, hl]
      change w.2 + ((f w).2 - w.2) = (f w).2
      abel
  · intro t w hw
    apply Prod.ext
    · apply Subtype.ext
      change (1 - (t : ℝ)) • (w.1 : E) + (t : ℝ) • ((f w).1 : E) = w.1
      rw [hf w.1 hw.1 w.2]
      rw [← add_smul, sub_add_cancel, one_smul]
    · change w.2 + (((t : ℝ) * l w : ℝ) : Qb p) = w.2
      rw [hlA w.1 hw.1 w.2, mul_zero]
      simp
end
section
open Set Metric
namespace OpenPartialHomeomorph
variable {X E : Type*} [Qa X]
  [Qd E] [Qh ℝ E]
theorem eBu (H : Qf X E)
    {p : X} (hp : p ∈ H.source) (hzero : H p = 0)
    {S : Set X} (hS : IsClosed S) (hpS : p ∉ S) :
    ∃ G : Qf X E,
      p ∈ G.source ∧ G p = 0 ∧ Convex ℝ G.target ∧
      G.source ⊆ H.source ∧ G.target ⊆ H.target ∧ Disjoint G.source S ∧
      (∀ x, G x = H x) ∧ ∀ y, G.symm y = H.symm y := by
  have hopen : IsOpen (H.target ∩ H.symm ⁻¹' Sᶜ) :=
    H.isOpen_inter_preimage_symm hS.isOpen_compl
  have hmem : (0 : E) ∈ H.target ∩ H.symm ⁻¹' Sᶜ := by
    have hzT : (0 : E) ∈ H.target := hzero ▸ H.map_source hp
    refine ⟨hzT, ?_⟩
    change H.symm 0 ∉ S
    rw [← hzero, H.left_inv hp]
    exact hpS
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  let G := H.trans (OpenPartialHomeomorph.ofSet (ball (0 : E) ρ) isOpen_ball)
  have hGt : G.target = ball (0 : E) ρ := by
    change ball (0 : E) ρ ∩ H.target = ball (0 : E) ρ
    exact inter_eq_left.mpr (fun y hy => (hball hy).1)
  have hpG : p ∈ G.source := by
    refine ⟨hp, ?_⟩
    change H p ∈ ball (0 : E) ρ
    rw [hzero]
    exact mem_ball_self hρ
  refine ⟨G, hpG, hzero, hGt.symm ▸ convex_ball (0 : E) ρ,
    (fun _ hx => hx.1), ?_, ?_, (fun _ => rfl), fun _ => rfl⟩
  · intro y hy
    exact (hball (hGt.subset hy)).1
  · apply disjoint_left.mpr
    intro x hx hxS
    have kO := (hball hx.2).2
    change H.symm (H x) ∉ S at kO
    rw [H.left_inv hx.1] at kO
    exact kO hxS
end OpenPartialHomeomorph
end
section
open Set SignType
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem acgO
    (a b : E →ᵃ[ℝ] ℝ) {s : Finset E} {v : E}
    (hzero : ∀ z ∈ s, z ≠ v → a z = 0 ∧ b z = 0)
    {w : E} (hw : w ∈ convexHull ℝ (s : Set E)) (hpos : 0 < a w * b w) :
    EqOn (fun x => sign (a x)) (fun x => sign (b x)) (convexHull ℝ (s : Set E)) := by
  have haw : a w ≠ 0 := (mul_ne_zero_iff.mp hpos.ne').1
  have hav : a v ≠ 0 := by
    intro hv
    have ha : EqOn a (AffineMap.const ℝ E 0) (s : Set E) := by
      intro z hz
      by_cases hzv : z = v
      · simpa only [hzv, const_apply] using hv
      · exact (hzero z hz hzv).1
    exact haw (AffineMap.eqOn_affineSpan ha (convexHull_subset_affineSpan _ hw))
  let r : ℝ := b v / a v
  have heq : EqOn b (r • a) (s : Set E) := by
    intro z hz
    change b z = r * a z
    by_cases hzv : z = v
    · rw [hzv]
      exact (div_mul_cancel₀ (b v) hav).symm
    · obtain ⟨haz, hbz⟩ := hzero z hz hzv
      rw [haz, hbz, mul_zero]
  have rwE (x : E) (hx : x ∈ convexHull ℝ (s : Set E)) : b x = r * a x := by
    change b x = (r • a) x
    exact AffineMap.eqOn_affineSpan (f := b) (g := r • a) heq
      (convexHull_subset_affineSpan _ hx)
  have hr : 0 < r := by
    have hprod : 0 < (a w * a w) * r := by
      rw [rwE w hw] at hpos
      convert hpos using 1
      ring
    exact (mul_pos_iff_of_pos_left (mul_self_pos.mpr haw)).mp hprod
  intro x hx
  change sign (a x) = sign (b x)
  rw [rwE x hx, sign_mul, sign_pos hr, one_mul]
end AffineMap
end
section
open Set
namespace AddCircle
def nV (p a b : ℝ) : Set (Qb p) :=
  (fun t : ℝ => (t : Qb p)) '' Icc a b
theorem br5 (p a b : ℝ) :
    Qg (nV p a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' p)
theorem dve (p : ℝ) [Fact (0 < p)]
    {a b z : ℝ} (ha : 0 ≤ a) (hb : b < p) (hz : z ∈ Ico 0 p) :
    (z : Qb p) ∈ nV p a b ↔ z ∈ Icc a b := by
  constructor
  · rintro ⟨t, ht, htz⟩
    have htI : t ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨ha.trans ht.1, by simpa only [zero_add] using ht.2.trans_lt hb⟩
    have hzI : z ∈ Ico (0 : ℝ) (0 + p) := by simpa only [zero_add] using hz
    have i1P : t = z := (coe_eq_coe_iff_of_mem_Ico htI hzI).mp htz
    exact i1P ▸ ht
  · exact fun h => ⟨z, h, rfl⟩
theorem rwo (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 ≤ a) (hb : b < p) :
    (openPartialHomeomorphCoe p 0).IsImage (Icc a b) (nV p a b) := by
  intro z hz
  have hzI : z ∈ Ico (0 : ℝ) p := by
    change z ∈ Ioo 0 (0 + p) at hz
    exact ⟨hz.1.le, by simpa only [zero_add] using hz.2⟩
  exact dve p ha hb hzI
theorem m95 (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 < a) (hb : b < p) :
    interior (nV p a b) =
      (fun t : ℝ => (t : Qb p)) '' Ioo a b := by
  let J := openPartialHomeomorphCoe p 0
  have hJ := rwo p ha.le hb
  have hsource {t : ℝ} (ht : t ∈ Icc a b) : t ∈ J.source := by
    change t ∈ Ioo 0 (0 + p)
    exact ⟨ha.trans_le ht.1, by simpa only [zero_add] using ht.2.trans_lt hb⟩
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := interior_subset hc
    have ht' := (hJ.interior.apply_mem_iff (hsource ht)).mp hc
    rw [interior_Icc] at ht'
    exact ⟨t, ht', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    apply (hJ.interior.apply_mem_iff (hsource ⟨ht.1.le, ht.2.le⟩)).mpr
    simpa only [interior_Icc] using ht
theorem dJZ (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < p) :
    frontier (nV p a b) = {(a : Qb p), (b : Qb p)} := by
  let J := openPartialHomeomorphCoe p 0
  have hJ := rwo p ha.le hb
  have hsource {t : ℝ} (ht : t ∈ Icc a b) : t ∈ J.source := by
    change t ∈ Ioo 0 (0 + p)
    exact ⟨ha.trans_le ht.1, by simpa only [zero_add] using ht.2.trans_lt hb⟩
  ext c
  constructor
  · intro hc
    obtain ⟨t, ht, rfl⟩ := (br5 p a b).isClosed.frontier_subset hc
    have ht' := (hJ.frontier.apply_mem_iff (hsource ht)).mp hc
    rw [frontier_Icc hab] at ht'
    rcases ht' with ht' | ht'
    · exact Or.inl (congrArg (fun t : ℝ => (t : Qb p)) ht')
    · exact Or.inr (congrArg (fun t : ℝ => (t : Qb p)) ht')
  · intro hc
    rcases hc with hc | hc
    · rw [hc]
      apply (hJ.frontier.apply_mem_iff (hsource ⟨le_rfl, hab⟩)).mpr
      rw [frontier_Icc hab]
      exact Or.inl rfl
    · rw [hc]
      apply (hJ.frontier.apply_mem_iff (hsource ⟨hab, le_rfl⟩)).mpr
      rw [frontier_Icc hab]
      exact Or.inr rfl
theorem ko2 (p : ℝ) [Fact (0 < p)]
    {a b : ℝ} (ha : 0 < a) (hb : b < p) :
    (0 : Qb p) ∉ nV p a b := by
  have hp : 0 < p := Fact.out
  have h := dve p ha.le hb (z := 0) ⟨le_rfl, hp⟩
  intro hz
  have hza : a ≤ 0 := (h.mp hz).1
  exact (not_le_of_gt ha) hza
theorem gc6 (p : ℝ) [Fact (0 < p)]
    {rm rp u : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (hsum : rm + rp < p) (hu : -rm ≤ u ∧ u ≤ rp) (a : ℝ) :
    (a : Qb p) + (u : Qb p) = a ↔ u = 0 := by
  have huI : u ∈ Ico (-rm) (-rm + p) := by constructor <;> linarith [hu.1, hu.2]
  have hzI : (0 : ℝ) ∈ Ico (-rm) (-rm + p) := by constructor <;> linarith
  constructor
  · intro h
    apply (coe_eq_coe_iff_of_mem_Ico huI hzI).mp
    apply add_left_cancel (a := (a : Qb p))
    simpa using h
  · rintro rfl
    simp
theorem gXY (p : ℝ) [Fact (0 < p)]
    {rm rp u : ℝ} (hm : 0 < rm) (hp : 0 < rp)
    (hsum : rm + rp < p) (hu : -rm ≤ u ∧ u ≤ rp) (b : ℝ) :
    (b : Qb p) - (u : Qb p) = b ↔ u = 0 := by
  simpa using gc6 p hm hp hsum hu 0
theorem m86 (p : ℝ) [Fact (0 < p)]
    {rm rp u a b : ℝ} (hm : 0 < rm) (hu : -rm ≤ u ∧ u ≤ rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a)) :
    (a : Qb p) + (u : Qb p) ∈ nV p a b ↔ 0 ≤ u := by
  have huI : a + u ∈ Ico (a - rm) (a - rm + p) := by
    constructor <;> linarith [hu.1, hu.2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have htI : t ∈ Ico (a - rm) (a - rm + p) := by
      constructor <;> linarith [ht.1, ht.2]
    rw [← coe_add] at htu
    have heq := (coe_eq_coe_iff_of_mem_Ico htI huI).mp htu
    linarith [ht.1]
  · intro h
    exact ⟨a + u, ⟨by linarith, by linarith [hu.2]⟩, coe_add _ _ _⟩
theorem m88 (p : ℝ) [Fact (0 < p)]
    {rm rp u a b : ℝ} (hm : 0 < rm) (hu : -rm ≤ u ∧ u ≤ rp)
    (dJ8 : rp < b - a) (dJ9 : rm < p - (b - a)) :
    (b : Qb p) - (u : Qb p) ∈ nV p a b ↔ 0 ≤ u := by
  have huI : b - u ∈ Ioc (b + rm - p) (b + rm - p + p) := by
    constructor <;> linarith [hu.1, hu.2]
  constructor
  · rintro ⟨t, ht, htu⟩
    have htI : t ∈ Ioc (b + rm - p) (b + rm - p + p) := by
      constructor <;> linarith [ht.1, ht.2]
    rw [← coe_sub] at htu
    have heq := (coe_eq_coe_iff_of_mem_Ioc htI huI).mp htu
    linarith [ht.2]
  · intro h
    exact ⟨b - u, ⟨by linarith [hu.2], by linarith⟩, coe_sub _ _ _⟩
end AddCircle
end
section
open Set Metric
local notation "I" => Icc (-1 : ℝ) 1
variable {A X : Type*} [Qa A] [CompactSpace A] [Qa X]
theorem Continuous.ciJ {f : A × I → X} (hf : Qc f)
    {W : Set X} (hW : IsOpen W)
    (hzero : ∀ a : A, f (a, ⟨0, by norm_num⟩) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (a : A) (t : I), |(t : ℝ)| ≤ δ → f (a, t) ∈ W := by
  let i0 : I := ⟨0, by norm_num⟩
  have hbase : (univ : Set A) ×ˢ {i0} ⊆ f ⁻¹' W := by
    rintro ⟨a, t⟩ ⟨_, ht⟩
    have ht' : t = i0 := ht
    subst t
    exact hzero a
  obtain ⟨u, v, _, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hW.preimage hf) hbase
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv i0 (h0v (mem_singleton i0))
  let δ := min (r / 2) (1 / 2 : ℝ)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  refine ⟨δ, hδ, min_le_right _ _, ?_⟩
  intro a t ht
  have htv : t ∈ v := hrv (by
    change dist (t : ℝ) (0 : ℝ) < r
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt hδr)
  exact huv ⟨hu (mem_univ a), htv⟩
end
section
open Set
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
theorem rnZ {a : ℝ} (ha : 0 < a) :
    InjOn (fun t : ℝ => (t : Qb p)) (Icc a (p - a)) := by
  intro t ht u hu heq
  apply (coe_eq_coe_iff_of_mem_Ico (a := 0) (p := p) ?_ ?_).mp heq
  · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
theorem rn0 {a : ℝ}
    (ha : 0 < a) (hap : a < p / 2) :
    (fun t : ℝ => (t : Qb p)) '' Icc a (p - a) =
      ((fun t : ℝ => (t : Qb p)) '' Ioo (-a) a)ᶜ := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩ ⟨u, hu, heq⟩
    have htI : t ∈ Ico (0 : ℝ) (0 + p) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hu0 : 0 ≤ u
    · have huI : u ∈ Ico (0 : ℝ) (0 + p) :=
        ⟨hu0, by linarith [hu.2]⟩
      have hut : u = t := (coe_eq_coe_iff_of_mem_Ico huI htI).mp heq
      linarith [hu.2, ht.1]
    · have huI : u + p ∈ Ico (0 : ℝ) (0 + p) :=
        ⟨by linarith [hu.1], by linarith⟩
      have heq' : ((u + p : ℝ) : Qb p) = (t : Qb p) :=
        (coe_add_period p u).trans heq
      have hut : u + p = t := (coe_eq_coe_iff_of_mem_Ico huI htI).mp heq'
      linarith [hu.1, ht.2]
  · intro hz
    obtain ⟨t, ht, htz⟩ := eq_coe_Ico z
    have hat : a ≤ t := by
      by_contra! hta
      exact hz ⟨t, ⟨by linarith [ht.1], hta⟩, htz⟩
    have hta : t ≤ p - a := by
      by_contra! hat
      apply hz
      refine ⟨t - p, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      change ((t - p : ℝ) : Qb p) = z
      rw [coe_sub, coe_period, sub_zero]
      exact htz
    exact ⟨t, ⟨hat, hta⟩, htz⟩
omit [Fact (0 < p)] in
theorem rn1 (a : ℝ) :
    ((p - a : ℝ) : Qb p) = ((-a : ℝ) : Qb p) := by
  rw [coe_sub, coe_period, zero_sub, coe_neg]
end AddCircle
end
section
open Set
open scoped unitInterval
namespace AddCircle
variable (p : ℝ)
def bGW : Path (0 : Qb p) 0 where
  toFun t := (((t : ℝ) * p : ℝ) : Qb p)
  continuous_toFun := (AddCircle.continuous_mk' p).comp (continuous_subtype_val.mul_const p)
  source' := by
    change (((0 : ℝ) * p : ℝ) : Qb p) = 0
    rw [zero_mul, coe_zero]
  target' := by
    change (((1 : ℝ) * p : ℝ) : Qb p) = 0
    rw [one_mul, coe_period]
variable [Fact (0 < p)]
theorem f55 :
    ¬ (bGW p).Homotopic (Path.refl (0 : Qb p)) := by
  intro h
  let cov := isCoveringMap_coe p
  let f : C(unitInterval, ℝ) :=
    ⟨fun t => (t : ℝ) * p, continuous_subtype_val.mul_const p⟩
  have h0 : (bGW p) 0 = ((0 : ℝ) : Qb p) := by
    simp only [Path.source, coe_zero]
  have h1 : (Path.refl (0 : Qb p)) 0 = ((0 : ℝ) : Qb p) := rfl
  have hf : f = cov.liftPath (bGW p).toContinuousMap 0 h0 := by
    apply (cov.eq_liftPath_iff' h0).mpr
    refine ⟨rfl, ?_⟩
    exact zero_mul p
  have hc : cov.liftPath (Path.refl (0 : Qb p)).toContinuousMap 0 h1 =
      ContinuousMap.const unitInterval (0 : ℝ) := by
    change cov.liftPath (ContinuousMap.const unitInterval (0 : Qb p)) 0 _ = _
    exact cov.liftPath_const rfl
  have he := cov.liftPath_apply_one_eq_of_homotopicRel h 0 h0 h1
  rw [← hf, hc] at he
  have hp : p = 0 := by
    change (1 : ℝ) * p = 0 at he
    simpa only [one_mul] using he
  exact (Fact.out : 0 < p).ne' hp
theorem nch :
    Path.Homotopic.Quotient.mk (bGW p) ≠
      (1 : Qm (Qb p) 0) := by
  intro h
  exact f55 p (Path.Homotopic.Quotient.exact h)
theorem abZO :
    Nontrivial (Qm (Qb p) 0) :=
  ⟨⟨Path.Homotopic.Quotient.mk (bGW p), 1, nch p⟩⟩
end AddCircle
end
section
open Set
variable {E X : Type*} [Qa E] [T2Space E]
  [Qa X] [T2Space X]
theorem nbC {B : Set E} {K : Set X}
    (hB : Qg B) (HB : B ≃ₜ frontier K) (c : E × ℝ → X)
    (hc : Qe c (B ×ˢ Icc 0 1)) (hi : InjOn c (B ×ˢ Icc 0 1))
    (lU : MapsTo c (B ×ˢ Icc 0 1) K)
    (hbase : ∀ z : B, c ((z : E), 0) = HB z)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Qg (c '' (B ×ˢ Icc 0 ε)) ∧ c '' (B ×ˢ Icc 0 ε) ⊆ K ∧
      c '' (B ×ˢ Ico 0 ε) ⊆ c '' (B ×ˢ Icc 0 ε) ∧
      closure (c '' (B ×ˢ Ico 0 ε)) = c '' (B ×ˢ Icc 0 ε) ∧
      (c '' (B ×ˢ Icc 0 ε)) \ (c '' (B ×ˢ Ico 0 ε)) = c '' (B ×ˢ {ε}) ∧
      frontier K ⊆ c '' (B ×ˢ Ico 0 ε) := by
  have hsub : B ×ˢ Icc (0 : ℝ) ε ⊆ B ×ˢ Icc 0 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.trans hε1⟩
  have hcompact : Qg (c '' (B ×ˢ Icc 0 ε)) :=
    (hB.prod isCompact_Icc).image_of_continuousOn (hc.mono hsub)
  have hUN : c '' (B ×ˢ Ico 0 ε) ⊆ c '' (B ×ˢ Icc 0 ε) :=
    image_mono (prod_mono Subset.rfl Ico_subset_Icc_self)
  have hsource : closure (B ×ˢ Ico (0 : ℝ) ε) = B ×ˢ Icc 0 ε := by
    rw [closure_prod_eq, hB.isClosed.closure_eq, closure_Ico hε.ne]
  refine ⟨hcompact, ?_, hUN, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact lU (hsub hz)
  · apply Subset.antisymm (closure_minimal hUN hcompact.isClosed)
    have hcont : Qe c (closure (B ×ˢ Ico (0 : ℝ) ε)) := by
      rw [hsource]
      exact hc.mono hsub
    simpa only [hsource] using hcont.image_closure
  · ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hnot⟩
      have ht : z.2 = ε := le_antisymm hz.2.2 (le_of_not_gt (fun h =>
        hnot ⟨z, ⟨hz.1, hz.2.1, h⟩, rfl⟩))
      exact ⟨z, ⟨hz.1, ht⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      have ht : z.2 = ε := mem_singleton_iff.mp hz.2
      have hzN : z ∈ B ×ˢ Icc (0 : ℝ) ε := by
        refine ⟨hz.1, ?_⟩
        rw [ht]
        exact ⟨hε.le, le_rfl⟩
      refine ⟨⟨z, hzN, rfl⟩, ?_⟩
      rintro ⟨w, hw, heq⟩
      have hwN : w ∈ B ×ˢ Icc (0 : ℝ) ε :=
        ⟨hw.1, hw.2.1, hw.2.2.le⟩
      have hwz : w = z := hi (hsub hwN) (hsub hzN) heq
      have hwt : w.2 = ε := (congrArg Prod.snd hwz).trans ht
      exact (lt_irrefl ε) (hwt ▸ hw.2.2)
  · intro x hx
    let z : B := HB.symm ⟨x, hx⟩
    refine ⟨((z : E), 0), ⟨z.property, le_rfl, hε⟩, ?_⟩
    exact (hbase z).trans (congrArg Subtype.val (HB.apply_symm_apply ⟨x, hx⟩))
end
section
open Set Topology
namespace Poincare.Topology
variable {E F X : Type*} [Qa E] [Qa F] [Qa X]
def kqp (K0 : Set E) (K1 : Set F) : K0 ⊕ K1 → E ⊕ F :=
  Sum.elim (fun x => Sum.inl (x : E)) (fun x => Sum.inr (x : F))
theorem ab94 (K0 : Set E) (K1 : Set F) :
    IsEmbedding (kqp K0 K1) := by
  have h0 : range (fun x : K0 => (Sum.inl (x : E) : E ⊕ F)) ⊆ range Sum.inl := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have h1 : range (fun x : K1 => (Sum.inr (x : F) : E ⊕ F)) ⊆ range Sum.inr := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have hdis : Disjoint (range (Sum.inl : E → E ⊕ F)) (range (Sum.inr : F → E ⊕ F)) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    cases h
  exact (IsEmbedding.inl.comp IsEmbedding.subtypeVal).sumElim
    (IsEmbedding.inr.comp IsEmbedding.subtypeVal)
    (hdis.mono (closure_minimal h0 isClosed_range_inl) h1)
    (hdis.mono h0 (closure_minimal h1 isClosed_range_inr))
omit [Qa E] [Qa F] in
theorem ab95 (K0 : Set E) (K1 : Set F) :
    range (kqp K0 K1) = Sum.inl '' K0 ∪ Sum.inr '' K1 := by
  ext z
  simp only [kqp, Set.Sum.elim_range, mem_union, mem_range, mem_image,
    Subtype.exists, exists_prop]
noncomputable def nbp (K0 : Set E) (K1 : Set F) :
    K0 ⊕ K1 ≃ₜ ↥(Sum.inl '' K0 ∪ Sum.inr '' K1) :=
  (ab94 K0 K1).toHomeomorph.trans
    (Homeomorph.setCongr (ab95 K0 K1))
@[simp] theorem afAJ (K0 : Set E) (K1 : Set F) (x : K0 ⊕ K1) :
    (nbp K0 K1 x : E ⊕ F) = kqp K0 K1 x := rfl
theorem ab96 {f : E → X} {g : F → X}
    (hf : Qj f) (hg : Qj g) :
    Qj (Sum.elim f g) := by
  have hleft : Qs (Sum.elim f g) ((Sum.inl : E → E ⊕ F) '' univ) :=
    (show IsLocalHomeomorphOn ((Sum.elim f g) ∘ Sum.inl) univ from hf.isLocalHomeomorphOn).of_comp_right
      IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn
  have hright : Qs (Sum.elim f g) ((Sum.inr : F → E ⊕ F) '' univ) :=
    (show IsLocalHomeomorphOn ((Sum.elim f g) ∘ Sum.inr) univ from hg.isLocalHomeomorphOn).of_comp_right
      IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn
  intro z
  cases z with
  | inl x => exact hleft _ ⟨x, mem_univ _, rfl⟩
  | inr x => exact hright _ ⟨x, mem_univ _, rfl⟩
theorem ab8d [T2Space E] [T2Space F] [T2Space X]
    [CompactSpace E] [CompactSpace F] {f : E → X} {g : F → X}
    (hf : Qk f) (hg : Qk g) : Qk (Sum.elim f g) :=
  isLocalHomeomorph_iff_isCoveringMap.mp
    (ab96 hf.isLocalHomeomorph hg.isLocalHomeomorph)
variable {T : Type*} [Qa T]
def gYg (c0 : E × T → X) (c1 : F × T → X) : (E ⊕ F) × T → X :=
  fun z => Sum.elim (fun x => c0 (x, z.2)) (fun x => c1 (x, z.2)) z.1
noncomputable def ab97 (K0 : Set E) (K1 : Set F) (J : Set T) :
    ↥(K0 ×ˢ J) ⊕ ↥(K1 ×ˢ J) ≃ₜ ↥((Sum.inl '' K0 ∪ Sum.inr '' K1) ×ˢ J) :=
  ((Homeomorph.sumCongr (Homeomorph.Set.prod K0 J) (Homeomorph.Set.prod K1 J)).trans
    Homeomorph.sumProdDistrib.symm).trans
      (((nbp K0 K1).prodCongr (Homeomorph.refl J)).trans
        (Homeomorph.Set.prod (Sum.inl '' K0 ∪ Sum.inr '' K1) J).symm)
omit [Qa E] [Qa F] [Qa X] [Qa T] in
theorem rtg (c0 : E × T → X) (c1 : F × T → X)
    (K0 : Set E) (K1 : Set F) (J : Set T) :
    gYg c0 c1 '' ((Sum.inl '' K0 ∪ Sum.inr '' K1) ×ˢ J) =
      c0 '' (K0 ×ˢ J) ∪ c1 '' (K1 ×ˢ J) := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    rcases hz with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact Or.inl ⟨(a, t), ⟨ha, ht⟩, rfl⟩
    · exact Or.inr ⟨(a, t), ⟨ha, ht⟩, rfl⟩
  · rintro (⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩)
    · exact ⟨(Sum.inl a, t), ⟨Or.inl ⟨a, ha, rfl⟩, ht⟩, rfl⟩
    · exact ⟨(Sum.inr a, t), ⟨Or.inr ⟨a, ha, rfl⟩, ht⟩, rfl⟩
theorem ab8a [T2Space X]
    {K0 : Set E} {K1 : Set F} {J : Set T}
    (hK0 : Qg K0) (hK1 : Qg K1) (hJ : Qg J)
    (c0 : E × T → X) (c1 : F × T → X)
    (hi0 : IsEmbedding (fun z : (K0 ×ˢ J : Set (E × T)) => c0 z))
    (hi1 : IsEmbedding (fun z : (K1 ×ˢ J : Set (F × T)) => c1 z))
    (hdis : Disjoint (c0 '' (K0 ×ˢ J)) (c1 '' (K1 ×ˢ J))) :
    IsEmbedding (fun z : ((Sum.inl '' K0 ∪ Sum.inr '' K1) ×ˢ J : Set ((E ⊕ F) × T)) =>
      gYg c0 c1 z) := by
  let : CompactSpace ↥(K0 ×ˢ J) := isCompact_iff_compactSpace.mp (hK0.prod hJ)
  let : CompactSpace ↥(K1 ×ˢ J) := isCompact_iff_compactSpace.mp (hK1.prod hJ)
  have h0 : IsClosed (range (fun z : (K0 ×ˢ J : Set (E × T)) => c0 z)) :=
    (isCompact_range hi0.continuous).isClosed
  have h1 : IsClosed (range (fun z : (K1 ×ˢ J : Set (F × T)) => c1 z)) :=
    (isCompact_range hi1.continuous).isClosed
  have hd : Disjoint (range (fun z : (K0 ×ˢ J : Set (E × T)) => c0 z))
      (range (fun z : (K1 ×ˢ J : Set (F × T)) => c1 z)) := by
    exact hdis.mono (by rintro _ ⟨z, rfl⟩; exact ⟨z, z.property, rfl⟩)
      (by rintro _ ⟨z, rfl⟩; exact ⟨z, z.property, rfl⟩)
  have hs := hi0.sumElim hi1 (by simpa only [h0.closure_eq] using hd)
    (by simpa only [h1.closure_eq] using hd)
  let H := ab97 K0 K1 J
  convert hs.comp H.symm.isEmbedding using 1
  funext z
  obtain ⟨w, rfl⟩ := H.surjective z
  simp only [Function.comp_apply, H.symm_apply_apply]
  cases w <;> rfl
end Poincare.Topology
end
section
open Set
variable {E X : Type*} [Qa X]
theorem ab1b {B : Set E} {K : Set X} (c : E × ℝ → X)
    (lU : MapsTo c (B ×ˢ Icc 0 1) K)
    (kZ : ∀ z : (B ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)),
      c z ∈ frontier K ↔ (z : E × ℝ).2 = 0)
    {δ : ℝ} (hδ1 : δ ≤ 1)
    (hopen : IsOpen ((Subtype.val : K → X) ⁻¹' (c '' (B ×ˢ Ico 0 δ)))) :
    IsOpen (c '' (B ×ˢ Ioo 0 δ)) ∧
      c '' (B ×ˢ Ioo 0 δ) = (c '' (B ×ˢ Ico 0 δ)) ∩ interior K := by
  have kL : B ×ˢ Ico (0 : ℝ) δ ⊆ B ×ˢ Icc 0 1 := by
    intro z hz
    exact ⟨hz.1, hz.2.1, hz.2.2.le.trans hδ1⟩
  have heq : c '' (B ×ˢ Ioo 0 δ) = (c '' (B ×ˢ Ico 0 δ)) ∩ interior K := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzU : z ∈ B ×ˢ Ico (0 : ℝ) δ := ⟨hz.1, hz.2.1.le, hz.2.2⟩
      refine ⟨⟨z, hzU, rfl⟩, (mem_interior_iff_notMem_frontier (lU (kL hzU))).mpr ?_⟩
      exact fun h => hz.2.1.ne' ((kZ ⟨z, kL hzU⟩).mp h)
    · rintro ⟨⟨z, hz, rfl⟩, aga⟩
      have ht : z.2 ≠ 0 := by
        intro ht
        exact ((kZ ⟨z, kL hz⟩).mpr ht).2 aga
      exact ⟨z, ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm ht), hz.2.2⟩, rfl⟩
  refine ⟨?_, heq⟩
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hopen
  have hlocal : (c '' (B ×ˢ Ico 0 δ)) ∩ interior K = O ∩ interior K := by
    ext x
    constructor
    · intro hx
      exact ⟨(Set.ext_iff.mp hOU ⟨x, interior_subset hx.2⟩).mpr hx.1, hx.2⟩
    · intro hx
      exact ⟨(Set.ext_iff.mp hOU ⟨x, interior_subset hx.2⟩).mp hx.1, hx.2⟩
  rw [heq, hlocal]
  exact hO.inter isOpen_interior
end
section
open Set
variable {X : Type*} [Qa X] [T2Space X]
theorem acab {K N U S : Set X}
    (hK : Qg K) (hNK : N ⊆ K) (hUN : U ⊆ N)
    (hopen : IsOpen ((Subtype.val : K → X) ⁻¹' U))
    (hclosure : closure U = N) (oW : N \ U = S)
    (cW : frontier K ⊆ U) :
    Qg (K \ U) ∧ interior (K \ U) = interior K \ N ∧
      frontier (K \ U) = S ∧ K \ U ⊆ interior K ∧
      N ∩ (K \ U) = S ∧ N ∪ (K \ U) = K := by
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hopen
  have lP : K \ U = K \ O := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, fun xQ => hx.2 ((Set.ext_iff.mp hOU ⟨x, hx.1⟩).mp xQ)⟩
    · intro hx
      exact ⟨hx.1, fun hxU => hx.2 ((Set.ext_iff.mp hOU ⟨x, hx.1⟩).mpr hxU)⟩
  have hclosed : IsClosed (K \ U) := by
    rw [lP]
    exact hK.isClosed.sdiff hO
  have hint : interior (K \ U) = interior K \ N := by
    rw [Set.sdiff_eq, interior_inter, interior_compl, hclosure]
    rfl
  have rt0 : K \ U ⊆ interior K := by
    intro x hx
    exact (mem_interior_iff_notMem_frontier hx.1).mpr (fun h => hx.2 (cW h))
  have hNS : N ∩ (K \ U) = S := by
    rw [← oW]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hNK hx.1, hx.2⟩⟩
  refine ⟨hK.of_isClosed_subset hclosed sdiff_subset, hint, ?_, rt0, hNS, ?_⟩
  · rw [frontier, hclosed.closure_eq, hint, ← hNS]
    ext x
    constructor
    · intro hx
      have hxN : x ∈ N := by
        by_contra h
        exact hx.2 ⟨rt0 hx.1, h⟩
      exact ⟨hxN, hx.1⟩
    · intro hx
      exact ⟨hx.2, fun h => h.2 hx.1⟩
  · ext x
    constructor
    · exact fun hx => hx.elim (fun h => hNK h) (fun h => h.1)
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inl (hUN hxU)
      · exact Or.inr ⟨hx, hxU⟩
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem IsImage.kfd
    {e : Qf X Y} {A : Set X} {B : Set Y}
    (h : e.IsImage A B) (x : A) (hx : (x : X) ∈ e.source) :
    ∃ r : Qf A B,
      r.source = (Subtype.val : A → X) ⁻¹' e.source ∧
      r.target = (Subtype.val : B → Y) ⁻¹' e.target ∧
      (∀ a ∈ r.source, (r a : Y) = e a) ∧
      ∀ b ∈ r.target, (r.symm b : X) = e.symm b := by
  let U : TopologicalSpace.Opens A :=
    ⟨(Subtype.val : A → X) ⁻¹' e.source,
      e.open_source.preimage continuous_subtype_val⟩
  let V : TopologicalSpace.Opens B :=
    ⟨(Subtype.val : B → Y) ⁻¹' e.target,
      e.open_target.preimage continuous_subtype_val⟩
  let f : U ≃ₜ V :=
    { toFun := fun a =>
        ⟨⟨e (a.val : X), (h.apply_mem_iff a.property).mpr a.val.property⟩,
          e.map_source a.property⟩
      invFun := fun b =>
        ⟨⟨e.symm (b.val : Y), (h.symm_apply_mem_iff b.property).mpr b.val.property⟩,
          e.map_target b.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Subtype.ext
        exact e.left_inv a.property
      right_inv := by
        intro b
        apply Subtype.ext
        apply Subtype.ext
        exact e.right_inv b.property
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun a => a.property)
      continuous_invFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact e.symm.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) (fun b => b.property) }
  let u0 : U := ⟨x, hx⟩
  let iu := U.openPartialHomeomorphSubtypeCoe ⟨u0⟩
  let iv := V.openPartialHomeomorphSubtypeCoe ⟨f u0⟩
  have hiuS : iu.source = univ := rfl
  have hiuT : iu.target = (U : Set A) := U.openPartialHomeomorphSubtypeCoe_target ⟨u0⟩
  have hivS : iv.source = univ := rfl
  have hivT : iv.target = (V : Set B) := V.openPartialHomeomorphSubtypeCoe_target ⟨f u0⟩
  let r := iu.symm.trans (f.toOpenPartialHomeomorph.trans iv)
  have hrS : r.source = (Subtype.val : A → X) ⁻¹' e.source := by
    dsimp only [r]
    simp only [trans_source, symm_source, Homeomorph.toOpenPartialHomeomorph_source,
      hivS, preimage_univ, inter_univ, hiuT]
    rfl
  have hrT : r.target = (Subtype.val : B → Y) ⁻¹' e.target := by
    dsimp only [r]
    simp only [trans_target, symm_target, Homeomorph.toOpenPartialHomeomorph_target,
      hiuS, preimage_univ, inter_univ, hivT]
    rfl
  refine ⟨r, hrS, hrT, ?_, ?_⟩
  · intro a ha
    let u : U := ⟨a, by rwa [hrS] at ha⟩
    have hiu : iu.symm a = u := iu.left_inv (x := u) (mem_univ u)
    change (f (iu.symm a) : Y) = e a
    rw [hiu]
    rfl
  · intro b hb
    let v : V := ⟨b, by rwa [hrT] at hb⟩
    have hiv : iv.symm b = v := iv.left_inv (x := v) (mem_univ v)
    change (f.symm (iv.symm b) : X) = e.symm b
    rw [hiv]
    rfl
end OpenPartialHomeomorph
end
section
open Set Topology
namespace PoincareMT.aY.buA
variable (p : ℝ) (A : Matrix (Fin 2) (Fin 2) ℤ)
def ekj : (Qb p × Qb p) →+ (Qb p × Qb p) where
  toFun x := (A 0 0 • x.1 + A 0 1 • x.2, A 1 0 • x.1 + A 1 1 • x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> abel
@[simp] theorem afBK (x : AddCircle p × AddCircle p) :
    ekj p A x =
      (A 0 0 • x.1 + A 0 1 • x.2, A 1 0 • x.1 + A 1 1 • x.2) := rfl
theorem rE7 : Qc (ekj p A) := by
  change Qc (fun x : Qb p × Qb p =>
    (A 0 0 • x.1 + A 0 1 • x.2, A 1 0 • x.1 + A 1 1 • x.2))
  fun_prop
def cFn : C(Qb p × Qb p, Qb p × Qb p) :=
  ⟨ekj p A, rE7 p A⟩
@[simp] theorem rE8 (x : AddCircle p × AddCircle p) :
    cFn p A x =
      (A 0 0 • x.1 + A 0 1 • x.2, A 1 0 • x.1 + A 1 1 • x.2) := rfl
@[simp] theorem afBL (x y : ℝ) :
    cFn p A ((x : Qb p), (y : Qb p)) =
      ((((A 0 0 : ℝ) * x + (A 0 1 : ℝ) * y : ℝ) : Qb p),
       (((A 1 0 : ℝ) * x + (A 1 1 : ℝ) * y : ℝ) : Qb p)) := by
  simp [rE8, ← zsmul_eq_mul]
theorem acHd (x : Qb p × Qb p) :
    ekj p A (ekj p A.adjugate x) = A.det • x := by
  ext <;> simp [Matrix.adjugate_fin_two, Matrix.det_fin_two] <;> module
theorem acHe (x : Qb p × Qb p) :
    ekj p A.adjugate (ekj p A x) = A.det • x := by
  ext <;> simp [Matrix.adjugate_fin_two, Matrix.det_fin_two] <;> module
theorem acHf (hA : A.det ≠ 0) :
    Function.Surjective (ekj p A) := by
  have hd : IsUnit (A.det : ℝ) := isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hA)
  have hs := (AddCircle.isAddQuotientCoveringMap_zsmul p hd).surjective
  intro y
  obtain ⟨x₁, hx₁⟩ := hs y.1
  obtain ⟨x₂, hx₂⟩ := hs y.2
  refine ⟨ekj p A.adjugate (x₁, x₂), ?_⟩
  rw [acHd]
  exact Prod.ext hx₁ hx₂
theorem acHg (hA : A.det ≠ 0) :
    Set.Finite ((ekj p A).ker : Set (Qb p × Qb p)) := by
  have hd : IsSMulRegular ℝ A.det := by
    intro x y h
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hA) (by simpa only [zsmul_eq_mul] using h)
  have ht := AddCircle.finite_torsion_of_isSMulRegular_int p A.det hd
  apply (ht.prod ht).subset
  intro x hx
  have h := acHe p A x
  rw [AddMonoidHom.mem_ker.mp hx, map_zero] at h
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
theorem acHb (hp : 0 < p) (hA : A.det ≠ 0) :
    Qk (cFn p A) := by
  let : Fact (0 < p) := ⟨hp⟩
  have hq : IsQuotientMap (ekj p A) :=
    .of_surjective_continuous (acHf p A hA)
      (rE7 p A)
  exact (hq.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (acHg p A hA).isDiscrete).isCoveringMap
end PoincareMT.aY.buA
end
section
open Set Topology
namespace PoincareMT.aY.buA
variable (p : ℝ)
def quotientMap : C(ℝ × ℝ, Qb p × Qb p) :=
  ⟨fun x => ((x.1 : Qb p), (x.2 : Qb p)),
    (AddCircle.continuous_mk' p).prodMap (AddCircle.continuous_mk' p)⟩
@[simp] theorem rFa (x : ℝ × ℝ) :
    quotientMap p x = ((x.1 : Qb p), (x.2 : Qb p)) := rfl
@[simp] theorem rFc : quotientMap p 0 = 0 := by simp
theorem niu : IsOpenQuotientMap (quotientMap p) :=
  (AddCircle.isAddQuotientCoveringMap_coe p).isOpenQuotientMap.prodMap
    (AddCircle.isAddQuotientCoveringMap_coe p).isOpenQuotientMap
theorem acHo (f : C(Qb p × Qb p, Qb p)) :
    ∃ F : C(ℝ × ℝ, ℝ), ∀ x, (F x : Qb p) = f (quotientMap p x) := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (f (quotientMap p 0))
  obtain ⟨F, ⟨_, hF⟩, _⟩ := (AddCircle.isCoveringMap_coe p).existsUnique_continuousMap_lifts
    (f.comp (quotientMap p)) 0 c hc
  exact ⟨F, fun x => congrFun hF x⟩
theorem rFd
    (f : C(Qb p × Qb p, Qb p)) (F : C(ℝ × ℝ, ℝ))
    (hF : ∀ x, (F x : Qb p) = f (quotientMap p x))
    (v : ℝ × ℝ) (hv : quotientMap p v = 0) (x : ℝ × ℝ) :
    F (x + v) - F x = F v - F 0 := by
  have hq (y : ℝ × ℝ) : quotientMap p (y + v) = quotientMap p y := by
    have hv₁ : (v.1 : Qb p) = 0 := congrArg Prod.fst hv
    have hv₂ : (v.2 : Qb p) = 0 := congrArg Prod.snd hv
    change ((↑(y.1 + v.1) : Qb p), (↑(y.2 + v.2) : Qb p)) = _
    simp only [AddCircle.coe_add, hv₁, hv₂, add_zero, rFa]
  exact (AddCircle.isCoveringMap_coe p).const_of_comp
    (F.continuous.comp (continuous_id.add continuous_const) |>.sub F.continuous)
    (fun y z => by simp [hF, hq]) x 0 |>.trans (by simp)
theorem acHp
    (f : C(Qb p × Qb p, Qb p)) (F : C(ℝ × ℝ, ℝ))
    (hF : ∀ x, (F x : Qb p) = f (quotientMap p x)) :
    ∃ n m : ℤ,
      (∀ x y, F (x + p, y) = F (x, y) + n • p) ∧
      (∀ x y, F (x, y + p) = F (x, y) + m • p) := by
  have hp₁ : quotientMap p (p, 0) = 0 := by simp
  have hp₂ : quotientMap p (0, p) = 0 := by simp
  have hn : ((F (p, 0) - F 0 : ℝ) : Qb p) = 0 := by
    rw [AddCircle.coe_sub, hF, hF, hp₁, rFc, sub_self]
  have hm : ((F (0, p) - F 0 : ℝ) : Qb p) = 0 := by
    rw [AddCircle.coe_sub, hF, hF, hp₂, rFc, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff p).mp hn
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff p).mp hm
  refine ⟨n, m, ?_, ?_⟩
  · intro x y
    have h := rFd p f F hF (p, 0) hp₁ (x, y)
    simpa [← hn, sub_eq_iff_eq_add, add_comm] using h
  · intro x y
    have h := rFd p f F hF (0, p) hp₂ (x, y)
    simpa [← hm, sub_eq_iff_eq_add, add_comm] using h
end PoincareMT.aY.buA
end
section
open Set
theorem ab9B
    {X : Type*} [Qa X] {R T A B : Set X}
    (hR : IsClosed R) (hT : IsClosed T) (hcover : R ∪ T = univ)
    (hA : A ⊆ R) (hB : B ⊆ T) (htrace : R ∩ T ⊆ A ∩ B)
    (hAo : IsOpen ((Subtype.val : R → X) ⁻¹' A))
    (hBo : IsOpen ((Subtype.val : T → X) ⁻¹' B)) :
    IsOpen (A ∪ B) := by
  have hAc := hR.isClosedMap_subtype_val _ hAo.isClosed_compl
  have hBc := hT.isClosedMap_subtype_val _ hBo.isClosed_compl
  have heq : (A ∪ B)ᶜ =
      (Subtype.val : R → X) '' ((Subtype.val : R → X) ⁻¹' A)ᶜ ∪
      (Subtype.val : T → X) '' ((Subtype.val : T → X) ⁻¹' B)ᶜ := by
    ext x
    constructor
    · intro hx
      have hxc : x ∈ R ∪ T := hcover.symm.subset (mem_univ x)
      rcases hxc with hxR | hxT
      · exact Or.inl ⟨⟨x, hxR⟩, fun h => hx (Or.inl h), rfl⟩
      · exact Or.inr ⟨⟨x, hxT⟩, fun h => hx (Or.inr h), rfl⟩
    · rintro (hx | hx)
      · rcases hx with ⟨x, hx, rfl⟩
        rintro (hxa | hxb)
        · exact hx hxa
        · exact hx (htrace ⟨x.property, hB hxb⟩).1
      · rcases hx with ⟨x, hx, rfl⟩
        rintro (hxa | hxb)
        · exact hx (htrace ⟨hA hxa, x.property⟩).2
        · exact hx hxb
  apply isClosed_compl_iff.mp
  rw [heq]
  exact hAc.union hBc
end
section
namespace IsCoveringMap
set_option backward.isDefEq.respectTransparency.types false in
theorem acGF
    {E X : Type*} [Qa E] [Qa X]
    {p : E → X} (hp : Qk p) (e : E)
    [Finite (p ⁻¹' {p e})] [Infinite (Qm X (p e))] :
    Nontrivial (Qm E e) := by
  classical
  by_contra h
  let : Subsingleton (Qm E e) := not_nontrivial_iff_subsingleton.mp h
  have hinj : Function.Injective (hp.monodromyPerm (p e)) := by
    apply (injective_iff_map_eq_one (hp.monodromyPerm (p e))).mpr
    intro gamma kN
    have hfix : hp.monodromy gamma ⟨e, rfl⟩ = ⟨e, rfl⟩ := by
      exact congrArg (fun f : Equiv.Perm (p ⁻¹' {p e}) => f ⟨e, rfl⟩) kN
    let delta : FundamentalGroup E e :=
      (hp.liftPathQuotient gamma ⟨e, rfl⟩).cast rfl (congrArg Subtype.val hfix).symm
    have hmap : Path.Homotopic.Quotient.map delta ⟨p, hp.continuous⟩ = gamma := by
      simp only [delta, Path.Homotopic.Quotient.map_cast, hp.map_liftPathQuotient,
        Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
    have hdelta : delta = 1 := Subsingleton.elim _ _
    have hh := congrArg (FundamentalGroup.map ⟨p, hp.continuous⟩ e) hdelta
    change Path.Homotopic.Quotient.map delta ⟨p, hp.continuous⟩ = _ at hh
    simpa only [hmap, map_one] using hh
  exact (Finite.of_injective (hp.monodromyPerm (p e)) hinj).false
theorem ab8K
    {E X : Type*} [Qa E] [Qa X]
    [CompactSpace E] [T1Space X]
    {p : E → X} (hp : Qk p) (e : E)
    [Infinite (Qm X (p e))] :
    Nontrivial (Qm E e) := by
  let : CompactSpace (p ⁻¹' {p e}) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hp.continuous).isCompact
  let : DiscreteTopology (p ⁻¹' {p e}) := (hp (p e)).discreteTopology_fiber
  let : Finite (p ⁻¹' {p e}) := finite_of_compact_of_discrete
  exact hp.acGF e
end IsCoveringMap
end
section
set_option autoImplicit true
noncomputable section
namespace IsCoveringMap
variable {E X : Type*} [Qa E] [Qa X]
  {p : E → X} (hp : Qk p)
set_option backward.isDefEq.respectTransparency.types false in
theorem rEZ [Qn E]
    (e : E) (hsurj : Function.Surjective (FundamentalGroup.map ⟨p, hp.continuous⟩ e))
    {y : E} (hy : p y = p e) : y = e := by
  let Γ : Path.Homotopic.Quotient e y := .mk (PathConnectedSpace.somePath e y)
  let γ : Qm X (p e) := (Γ.map ⟨p, hp.continuous⟩).cast rfl hy.symm
  have hΓ : hp.monodromy γ ⟨e, rfl⟩ = ⟨y, hy⟩ := by
    apply hp.monodromy_eq_of_map_eq Γ
    dsimp [γ]
    rw [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
  obtain ⟨δ, hδ⟩ := hsurj γ
  have hδ' : Path.Homotopic.Quotient.map δ ⟨p, hp.continuous⟩ = γ := hδ
  rw [← hδ', hp.monodromy_map] at hΓ
  exact (congrArg Subtype.val hΓ).symm
theorem rE0
    [Qn E] [Qn X]
    (e : E) (hsurj : Function.Surjective (FundamentalGroup.map ⟨p, hp.continuous⟩ e)) :
    Function.Bijective p := by
  have aiS : Subsingleton (p ⁻¹' {p e}) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    exact (hp.rEZ e hsurj a.2).trans
      (hp.rEZ e hsurj b.2).symm
  constructor
  · intro a b hab
    let γ : Path.Homotopic.Quotient (p a) (p e) :=
      .mk (PathConnectedSpace.somePath (p a) (p e))
    have h := (hp.monodromy_bijective γ).1
      (aiS.elim (hp.monodromy γ ⟨a, rfl⟩) (hp.monodromy γ ⟨b, hab.symm⟩))
    exact congrArg Subtype.val h
  · intro x
    let γ : Path.Homotopic.Quotient (p e) x :=
      .mk (PathConnectedSpace.somePath (p e) x)
    exact ⟨(hp.monodromy γ ⟨e, rfl⟩).1, (hp.monodromy γ ⟨e, rfl⟩).2⟩
def rsk
    [Qn E] [Qn X]
    (e : E) (hsurj : Function.Surjective (FundamentalGroup.map ⟨p, hp.continuous⟩ e)) :
    E ≃ₜ X :=
  hp.isLocalHomeomorph.toHomeomorphOfBijective
    (hp.rE0 e hsurj)
@[simp] theorem afBD
    [Qn E] [Qn X]
    (e : E) (hsurj : Function.Surjective (FundamentalGroup.map ⟨p, hp.continuous⟩ e))
    (y : E) : hp.rsk e hsurj y = p y := rfl
end IsCoveringMap
end
end
section
open Set Topology
namespace PoincareMT.aY.dKg
theorem acG5
    {A B C D : Type*} [Qa A] [Qa B]
    [Qa C] [Qa D] {f : A → B} {g : C → D}
    (hf : Qj f) (hg : Qj g) :
    Qj (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨e, he, hfe⟩ := hf x
  obtain ⟨k, hk, hgk⟩ := hg y
  refine ⟨e.prod k, ⟨he, hk⟩, ?_⟩
  rw [hfe, hgk]
  rfl
theorem acG6 (p : ℝ) (theta : Qb p)
    {sigma : ℝ} (oO : sigma ≠ 0) :
    Qj (fun t : ℝ => theta + ((sigma * t : ℝ) : Qb p)) := by
  exact (Homeomorph.addLeft theta).isLocalHomeomorph.comp
    ((AddCircle.isLocalHomeomorph_coe p).comp (Homeomorph.mulLeft₀ sigma oO).isLocalHomeomorph)
theorem acGZ
    {E X Y T : Type*} [Qa E] [Qa X]
    [Qa Y] [Qa T]
    (p : ℝ) (Q : Y ≃ₜ T × Qb p) {S : Set E} {r : ℝ}
    (c : E × ℝ → X)
    (hi : IsEmbedding (fun z : S ×ˢ Icc (-r) r => c z))
    (hopen : IsOpen (c '' (S ×ˢ Ioo (-r) r)))
    (f : X → Y) (g : C(S, T)) (hg : Qk g)
    (theta : Qb p) {sigma : ℝ} (oO : sigma ≠ 0)
    (ad7 : ∀ x : S, ∀ t ∈ Icc (-r) r,
      Q (f (c (x, t))) = (g x, theta + ((sigma * t : ℝ) : Qb p))) :
    Qs f (c '' (S ×ˢ Ioo (-r) r)) := by
  let I := Ioo (-r) r
  let k : S × I → X := fun z => c (z.1, z.2)
  have hsub : S ×ˢ I ⊆ S ×ˢ Icc (-r) r :=
    fun z hz => ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hk : IsEmbedding k :=
    (hi.comp (IsEmbedding.inclusion hsub)).comp (Homeomorph.Set.prod S I).symm.isEmbedding
  have eAd : range k = c '' (S ×ˢ Ioo (-r) r) := by
    ext y
    constructor
    · rintro ⟨⟨x, t⟩, rfl⟩
      exact ⟨(x, t), ⟨x.property, t.property⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨t, ht⟩), rfl⟩
  have nio : IsOpenEmbedding k :=
    (isOpenEmbedding_iff k).mpr ⟨hk, eAd.symm ▸ hopen⟩
  have hnormal : Qj
      (fun t : I => theta + ((sigma * (t : ℝ) : ℝ) : Qb p)) :=
    (acG6 p theta oO).comp
      isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have aM4 : Qj
      (fun z : S × I => (g z.1, theta + ((sigma * (z.2 : ℝ) : ℝ) : Qb p))) :=
    acG5 hg.isLocalHomeomorph hnormal
  have hcomp : Qj (f ∘ k) := by
    have heq : f ∘ k = (Q.symm : T × Qb p → Y) ∘
        (fun z : S × I => (g z.1, theta + ((sigma * (z.2 : ℝ) : ℝ) : Qb p))) := by
      funext z
      apply Q.injective
      simp only [Function.comp_apply, Q.apply_symm_apply]
      exact ad7 z.1 z.2 ⟨z.2.property.1.le, z.2.property.2.le⟩
    rw [heq]
    exact Q.symm.isLocalHomeomorph.comp aM4
  have h := (hcomp.isLocalHomeomorphOn (s := univ)).of_comp_right
    nio.isLocalHomeomorph.isLocalHomeomorphOn
  simpa only [image_univ, eAd] using h
end PoincareMT.aY.dKg
end
section
open Set Topology
namespace PoincareMT.aY.dKg
variable {ι Y : Type*} {X : ι → Type*}
  [∀ i, Qa (X i)] [Qa Y]
theorem acG4 (g : ∀ i, C(X i, Y))
    (hg : ∀ i, Qj (g i)) : Qj (ContinuousMap.sigma g) := by
  rintro ⟨i, x⟩
  have hcomp : Qs ((ContinuousMap.sigma g) ∘ Sigma.mk i) univ :=
    (hg i).isLocalHomeomorphOn
  have hmk : Qs (@Sigma.mk ι X i) univ :=
    Topology.IsOpenEmbedding.sigmaMk.isLocalHomeomorph.isLocalHomeomorphOn
  exact hcomp.of_comp_right hmk _ ⟨x, mem_univ x, rfl⟩
theorem acGR [Finite ι] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] [T2Space Y]
    (g : ∀ i, C(X i, Y)) (hg : ∀ i, Qk (g i)) :
    Qk (ContinuousMap.sigma g) :=
  isLocalHomeomorph_iff_isCoveringMap.mp
    (acG4 g fun i => (hg i).isLocalHomeomorph)
def gZT {f g : ∀ i, C(X i, Y)} (H : ∀ i, (f i).Homotopy (g i)) :
    (ContinuousMap.sigma f).Homotopy (ContinuousMap.sigma g) where
  toFun z := H z.2.1 (z.1, z.2.2)
  continuous_toFun := by
    have hc : Qc (fun z : Σ i, X i × unitInterval => H z.1 (z.2.2, z.2.1)) :=
      continuous_sigma fun i => (H i).continuous.comp (continuous_snd.prodMk continuous_fst)
    exact hc.comp (Homeomorph.sigmaProdDistrib.continuous.comp
      (continuous_snd.prodMk continuous_fst))
  map_zero_left z := (H z.1).apply_zero z.2
  map_one_left z := (H z.1).apply_one z.2
@[simp] theorem afBI {f g : ∀ i, C(X i, Y)}
    (H : ∀ i, (f i).Homotopy (g i)) (t : unitInterval) (i : ι) (x : X i) :
    gZT H (t, ⟨i, x⟩) = H i (t, x) := rfl
end PoincareMT.aY.dKg
end
section
namespace FundamentalGroup
variable {X Y : Type*} [Qa X] [Qa Y]
  [TotallyDisconnectedSpace X]
theorem abZv (x : X × Y) :
    Function.Injective (map (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y)) x) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  have hfst (p : Path x x) (t : unitInterval) : (p t).1 = x.1 := by
    have h := TotallyDisconnectedSpace.eq_of_continuous (fun s => (p s).1)
      (continuous_fst.comp p.continuous) t 0
    exact h.trans (congrArg Prod.fst p.source)
  obtain ⟨H⟩ : (a.map continuous_snd).Homotopic (b.map continuous_snd) :=
    Path.Homotopic.Quotient.exact hab
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun z => (x.1, H z)
    continuous_toFun := continuous_const.prodMk H.continuous
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    exact Prod.ext (hfst a t).symm (H.apply_zero t)
  · intro t
    exact Prod.ext (hfst b t).symm (H.apply_one t)
  · intro t s hs
    exact Prod.ext (hfst a s).symm (H.eq_fst t hs)
end FundamentalGroup
end
section
open Set
namespace Topology.IsEmbedding
variable {E X : Type*} [Qa E] [Qa X] [Zero E]
theorem dth {f : E → X} {S : Set E}
    (hf : IsEmbedding (fun z : S => f z)) :
    ∃ k : X → E, Qe k (f '' S) ∧
      (∀ z ∈ S, k (f z) = z) ∧
      (∀ y ∈ f '' S, f (k y) = y) ∧ MapsTo k (f '' S) S := by
  classical
  let H := hf.toHomeomorph
  let k : X → E := fun y => if hy : y ∈ range (fun z : S => f z) then
    (H.symm ⟨y, hy⟩ : E) else 0
  have hvalue (y : range (fun z : S => f z)) : k y = (H.symm y : E) := by
    simp only [k, dif_pos y.property]
  have himage : range (fun z : S => f z) = f '' S := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hleft (z : E) (hz : z ∈ S) : k (f z) = z := by
    have h := hvalue (H ⟨z, hz⟩)
    rw [H.symm_apply_apply] at h
    exact h
  refine ⟨k, ?_, hleft, ?_, ?_⟩
  · rw [← himage]
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp H.symm.continuous).congr (fun y => (hvalue y).symm)
  · rintro y ⟨z, hz, rfl⟩
    rw [hleft z hz]
  · rintro y ⟨z, hz, rfl⟩
    rwa [hleft z hz]
end Topology.IsEmbedding
end
section
open Set
namespace Topology.IsEmbedding
variable {E X V : Type*} [Qa E] [Qa X]
  [Qa V] {S N : Set E} {f : E → X}
theorem kke
    (hf : IsEmbedding (fun z : S => f z))
    (G : Qf X V) (hNS : N ⊆ S)
    (hNG : MapsTo f N G.source)
    (z : S) (W : Set S) (hW : IsOpen W) (hzW : z ∈ W)
    (hWN : Subtype.val '' W ⊆ N) :
    ∃ O : Set V, IsOpen O ∧ G (f z) ∈ O ∧ O ⊆ G.target ∧
      (G '' (f '' S ∩ G.source)) ∩ O = ((G ∘ f) '' N) ∩ O := by
  obtain ⟨U, hU, hWU⟩ := hf.isInducing.image_eq_isOpen_inter_range hW
  let O := G '' (U ∩ G.source)
  have hO : IsOpen O := G.isOpen_image_of_subset_source
    (hU.inter G.open_source) inter_subset_right
  have f9W : f z ∈ U := (hWU.subset ⟨z, hzW, rfl⟩).1
  have hfzG : f z ∈ G.source := hNG (hWN ⟨z, hzW, rfl⟩)
  refine ⟨O, hO, ⟨f z, ⟨f9W, hfzG⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact G.map_source hx.2
  · ext y
    constructor
    · rintro ⟨⟨x, ⟨⟨u, hu, hux⟩, hxG⟩, hxy⟩, hyO⟩
      obtain ⟨x', ⟨hx'U, rqf⟩, kdQ⟩ := hyO
      have hx'x : x' = x := G.injOn rqf hxG (kdQ.trans hxy.symm)
      have hxU : x ∈ U := hx'x ▸ hx'U
      have da1 : x ∈ range (fun v : S => f v) := ⟨⟨u, hu⟩, hux⟩
      obtain ⟨w, hw, hwx⟩ := hWU.symm.subset ⟨hxU, da1⟩
      refine ⟨⟨w, hWN ⟨w, hw, rfl⟩, ?_⟩, ⟨x', ⟨hx'U, rqf⟩, kdQ⟩⟩
      exact (congrArg G hwx).trans hxy
    · rintro ⟨⟨u, hu, rfl⟩, hyO⟩
      exact ⟨⟨f u, ⟨mem_image_of_mem f (hNS hu), hNG hu⟩, rfl⟩, hyO⟩
end Topology.IsEmbedding
end
section
open Set
variable {X : Type*} [Qa X]
theorem qPc {K N U S : Set X}
    (hN : IsClosed N) (hNK : N ⊆ K) (hUN : U ⊆ N)
    (hopen : IsOpen ((Subtype.val : K → X) ⁻¹' U)) (oW : N \ U = S)
    (r0 : X → X) (hr0 : Qe r0 N) (hmap : MapsTo r0 N S)
    (hfix : EqOn r0 id S) :
    ∃ r : K → X, Qc r ∧ range r = K \ U ∧
      ∀ x : K, (x : X) ∈ K \ U → r x = x := by
  classical
  let r : K → X := fun x => if (x : X) ∈ N then r0 x else x
  have rqc : IsClosed ((Subtype.val : K → X) ⁻¹' N) :=
    hN.preimage continuous_subtype_val
  have hcont : Qc r := by
    apply continuous_if
    · intro x hx
      have hxN : (x : X) ∈ N := rqc.frontier_subset hx
      have hxU : (x : X) ∉ U := by
        intro hxU
        exact hx.2 (interior_maximal (preimage_mono hUN) hopen hxU)
      exact hfix (oW.subset ⟨hxN, hxU⟩)
    · change Qe (r0 ∘ (Subtype.val : K → X))
        (closure ((Subtype.val : K → X) ⁻¹' N))
      rw [rqc.closure_eq]
      exact hr0.comp continuous_subtype_val.continuousOn (fun _ hx => hx)
    · exact continuous_subtype_val.continuousOn
  have hmaps (x : K) : r x ∈ K \ U := by
    dsimp [r]
    split_ifs with hxN
    · have h := oW.symm.subset (hmap hxN)
      exact ⟨hNK h.1, h.2⟩
    · exact ⟨x.property, fun hxU => hxN (hUN hxU)⟩
  have aro (x : K) (hx : (x : X) ∈ K \ U) : r x = x := by
    dsimp [r]
    split_ifs with hxN
    · exact hfix (oW.subset ⟨hxN, hx.2⟩)
    · rfl
  refine ⟨r, hcont, ?_, aro⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact hmaps y
  · intro hx
    exact ⟨⟨x, hx.1⟩, aro ⟨x, hx.1⟩ hx⟩
end
section
namespace FundamentalGroup
variable {X Y : Type*} [Qa X] [Qa Y]
theorem dJ2 (f : C(X, Y)) (r : C(Y, X))
    (h : Function.LeftInverse r f) (x : X) :
    Function.Injective (map f x) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective b
  have hmaps : (a.map f.continuous).Homotopic (b.map f.continuous) :=
    Path.Homotopic.Quotient.exact hab
  have hr := (hmaps.map r).pathCast (h x).symm (h x).symm
  have ha : ((a.map f.continuous).map r.continuous).cast
      (h x).symm (h x).symm = a := by
    ext t
    exact h (a t)
  have hb : ((b.map f.continuous).map r.continuous).cast
      (h x).symm (h x).symm = b := by
    ext t
    exact h (b t)
  rw [ha, hb] at hr
  exact Path.Homotopic.Quotient.eq.mpr hr
theorem rnS (y : Y) (x : X) :
    Function.Injective (map
      (⟨fun z : X => (z, y), continuous_id.prodMk continuous_const⟩ : C(X, X × Y)) x) :=
  dJ2 _ ⟨Prod.fst, continuous_fst⟩ (fun _ => rfl) x
end FundamentalGroup
end
section
open Set
namespace PoincareMT.aY
theorem ab58
    {X Y ι κ : Type*} [Qa X] [Finite ι]
    {S B : Set X} (P : ι → Set X) (label : ι → κ)
    (T D : κ → Set Y) (g : X → Y)
    (hP : ∀ i, IsClosed (P i)) (hB : IsClosed B)
    (hcover : S ⊆ ⋃ i, P i)
    (blK : ∀ i j, i ≠ j → label i = label j → Disjoint (P i) (P j))
    (hmap : ∀ i, MapsTo g (P i) (T (label i)))
    (fq : ∀ i, ∀ x ∈ P i, g x ∈ D (label i) ↔ x ∈ B)
    (q7 : ∀ i j, i ≠ j → T i ∩ T j ⊆ D i)
    (hinj : ∀ i, InjOn g (P i))
    (kpT : IsLocallyInjective (fun x : B => g x)) :
    IsLocallyInjective (fun x : S => g x) := by
  classical
  intro x
  obtain ⟨U, hU, hxU, hiU⟩ :
      ∃ U : Set X, IsOpen U ∧ (x : X) ∈ U ∧ InjOn g (U ∩ B) := by
    by_cases hxB : (x : X) ∈ B
    · obtain ⟨V, hV, hxV, hiV⟩ := kpT ⟨x, hxB⟩
      obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.mp hV
      refine ⟨U, hU, hxV, ?_⟩
      intro y hy z hz heq
      exact congrArg Subtype.val (hiV
        (show (⟨y, hy.2⟩ : B) ∈ Subtype.val ⁻¹' U from hy.1)
        (show (⟨z, hz.2⟩ : B) ∈ Subtype.val ⁻¹' U from hz.1) heq)
    · refine ⟨Bᶜ, hB.isOpen_compl, hxB, ?_⟩
      intro y hy
      exact (hy.1 hy.2).elim
  let bad : Set X := ⋃ i : {i : ι // (x : X) ∉ P i}, P i
  have hbad : IsClosed bad := isClosed_iUnion_of_finite (fun i => hP i)
  have exP : (x : X) ∉ bad := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i.property hi
  have a2U {y : X} (hy : y ∉ bad) {i : ι} (hyi : y ∈ P i) :
      (x : X) ∈ P i := by
    by_contra hxi
    exact hy (mem_iUnion.mpr ⟨⟨i, hxi⟩, hyi⟩)
  refine ⟨Subtype.val ⁻¹' (U ∩ badᶜ),
    (hU.inter hbad.isOpen_compl).preimage continuous_subtype_val,
    ⟨hxU, exP⟩, ?_⟩
  intro y hy z hz heq
  change g (y : X) = g (z : X) at heq
  obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover y.property)
  obtain ⟨j, hzj⟩ := mem_iUnion.mp (hcover z.property)
  apply Subtype.ext
  by_cases hij : label i = label j
  · have afAA : i = j := by
      by_contra hne
      exact disjoint_left.mp (blK i j hne hij)
        (a2U hy.2 hyi) (a2U hz.2 hzj)
    subst j
    exact hinj i hyi hzj heq
  · have hyB : (y : X) ∈ B := (fq i y hyi).mp
      (q7 (label i) (label j) hij ⟨hmap i hyi, heq.symm ▸ hmap j hzj⟩)
    have hzB : (z : X) ∈ B := (fq j z hzj).mp
      (q7 (label j) (label i) (Ne.symm hij) ⟨hmap j hzj, heq ▸ hmap i hyi⟩)
    exact hiU ⟨hy.1, hyB⟩ ⟨hz.1, hzB⟩ heq
end PoincareMT.aY
end
section
open Set
namespace ContinuousMap
theorem roJ
    {T X Y : Type*} [Qa T] [Qa X] [Qa Y]
    {S U : Set X} (hS : IsClosed S) (hU : IsClosed U)
    (G : C(T × S, Y)) (H : C(T × U, Y))
    (hagree : ∀ (t : T) (x : X) (hxS : x ∈ S) (hxU : x ∈ U),
      G (t, ⟨x, hxS⟩) = H (t, ⟨x, hxU⟩)) :
    ∃ F : C(T × ↥(S ∪ U), Y),
      (∀ (t : T) (x : S), F (t, ⟨x, Or.inl x.property⟩) = G (t, x)) ∧
      (∀ (t : T) (x : U), F (t, ⟨x, Or.inr x.property⟩) = H (t, x)) := by
  classical
  let f : T × ↥(S ∪ U) → Y := fun z =>
    if hx : (z.2 : X) ∈ S then G (z.1, ⟨z.2, hx⟩)
    else H (z.1, ⟨z.2, z.2.property.resolve_left hx⟩)
  have hfs (t : T) (x : S) : f (t, ⟨x, Or.inl x.property⟩) = G (t, x) := dif_pos x.property
  have hfu (t : T) (x : U) : f (t, ⟨x, Or.inr x.property⟩) = H (t, x) := by
    by_cases hx : (x : X) ∈ S
    · exact (dif_pos hx).trans (hagree t x hx x.property)
    · exact dif_neg hx
  let V : Set (T × ↥(S ∪ U)) := {z | (z.2 : X) ∈ S}
  let W : Set (T × ↥(S ∪ U)) := {z | (z.2 : X) ∈ U}
  have hfV : Qe f V := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : V → T × S := fun z => (z.1.1, ⟨z.1.2, z.property⟩)
    have hk : Continuous k := by fun_prop
    convert G.continuous.comp hk using 1
    funext z
    exact hfs z.val.1 ⟨z.val.2, z.property⟩
  have hfW : Qe f W := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : W → T × U := fun z => (z.1.1, ⟨z.1.2, z.property⟩)
    have hk : Continuous k := by fun_prop
    convert H.continuous.comp hk using 1
    funext z
    exact hfu z.val.1 ⟨z.val.2, z.property⟩
  have hcover : V ∪ W = univ := eq_univ_of_forall fun z => z.2.property
  have hc : Qc f := by
    have hh := hfV.union_of_isClosed hfW
      (hS.preimage (continuous_subtype_val.comp continuous_snd))
      (hU.preimage (continuous_subtype_val.comp continuous_snd))
    rw [hcover] at hh
    exact continuousOn_univ.mp hh
  exact ⟨⟨f, hc⟩, hfs, hfu⟩
end ContinuousMap
end
section
open Set
namespace AddCircle
variable {Y : Type*} [Qa Y]
theorem m8M (period : ℝ) [Fact (0 < period)]
    (f : C(Y, Qb period)) (lower upper : ℝ)
    (jG : 0 < lower) (j4 : upper < period)
    (hrange : ∀ y, f y ∈ ((↑) : ℝ → Qb period) '' Icc lower upper) :
    ∃ lift : C(Y, ℝ), (∀ y, (lift y : Qb period) = f y) ∧
      ∀ y, lift y ∈ Icc lower upper := by
  let chart := openPartialHomeomorphCoe period (0 : ℝ)
  have hsource {z : ℝ} (hz : z ∈ Icc lower upper) : z ∈ chart.source := by
    change 0 < z ∧ z < 0 + period
    exact ⟨jG.trans_le hz.1, by simpa using hz.2.trans_lt j4⟩
  have htarget (y : Y) : f y ∈ chart.target := by
    obtain ⟨z, hz, hzy⟩ := hrange y
    rw [← hzy]
    exact chart.mapsTo (hsource hz)
  let lift : C(Y, ℝ) := ⟨fun y => chart.symm (f y),
    chart.symm.continuousOn.comp_continuous f.continuous htarget⟩
  refine ⟨lift, fun y => chart.right_inv (htarget y), ?_⟩
  intro y
  obtain ⟨z, hz, hzy⟩ := hrange y
  change chart.symm (f y) ∈ Icc lower upper
  rw [← hzy]
  change chart.symm (chart z) ∈ Icc lower upper
  rw [chart.left_inv (hsource hz)]
  exact hz
end AddCircle
end
section
open Set
namespace PoincareMT.aY.acr
noncomputable def abYl (p : ℝ) (hp : 0 < p) :
    ℤ ≃+ AddSubgroup.zmultiples p := by
  let f : ℤ →+ AddSubgroup.zmultiples p :=
    { toFun := fun n => ⟨n • p, AddSubgroup.zsmul_mem_zmultiples p n⟩
      map_zero' := Subtype.ext (zero_zsmul p)
      map_add' := fun n m => Subtype.ext (add_zsmul p n m) }
  apply AddEquiv.ofBijective f
  constructor
  · intro n m h
    have hs : n • p = m • p := congrArg Subtype.val h
    have hr : (n : ℝ) * p = (m : ℝ) * p := by
      simpa only [zsmul_eq_mul] using hs
    exact Int.cast_injective (mul_right_cancel₀ hp.ne' hr)
  · intro z
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
    exact ⟨n, Subtype.ext hn⟩
noncomputable def gcR (p : ℝ) (hp : 0 < p)
    (x : Qb p) : Qm (Qb p) x ≃* Multiplicative ℤ := by
  classical
  let cov := AddCircle.isAddQuotientCoveringMap_coe p
  let e : ((↑) : ℝ → Qb p) ⁻¹' {x} :=
    ⟨(cov.surjective x).choose, (cov.surjective x).choose_spec⟩
  exact (cov.fundamentalGroupEquiv e).trans
    ((MulOpposite.opMulEquiv : Multiplicative (AddSubgroup.zmultiples p) ≃* _).symm.trans
      (AddEquiv.toMultiplicative (abYl p hp).symm))
theorem iZV (p : ℝ) (hp : 0 < p) (x : Qb p) :
    IsCyclic (Qm (Qb p) x) :=
  (gcR p hp x).isCyclic.mpr inferInstance
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY.acr
theorem abYe
    {X : Type*} [Qa X] {F G : Set X}
    [Qo F] (hF : IsClosed F) (hG : IsClosed G)
    {x : X} (hx : x ∈ F)
    (hdis : Disjoint (connectedComponentIn F x) G) :
    connectedComponentIn (F ∪ G) x = connectedComponentIn F x := by
  let S := connectedComponentIn F x
  have hSF : S ⊆ F := connectedComponentIn_subset F x
  have hpre : (Subtype.val : F → X) ⁻¹' S = connectedComponent (⟨x, hx⟩ : F) := by
    dsimp [S]
    rw [connectedComponentIn_eq_image hx,
      preimage_image_eq _ Subtype.val_injective]
  have hSc : IsClosed S := by
    dsimp [S]
    rw [connectedComponentIn_eq_image hx]
    exact hF.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hSo : IsOpen ((Subtype.val : F → X) ⁻¹' S) := by
    rw [hpre]
    exact isOpen_connectedComponent
  obtain ⟨U, hU, hUS⟩ := isOpen_induced_iff.mp hSo
  have hU' : IsOpen U := hU
  have hrel : (Subtype.val : ↥(F ∪ G) → X) ⁻¹' S =
      (Subtype.val : ↥(F ∪ G) → X) ⁻¹' (U \ G) := by
    ext y
    constructor
    · intro hy
      refine ⟨?_, fun h => disjoint_left.mp hdis hy h⟩
      have h := congrArg (fun W : Set F => (⟨y, hSF hy⟩ : F) ∈ W) hUS
      exact h.mpr hy
    · rintro ⟨hyU, hyG⟩
      have hyF : (y : X) ∈ F := y.property.resolve_right hyG
      have h := congrArg (fun W : Set F => (⟨y, hyF⟩ : F) ∈ W) hUS
      exact h.mp hyU
  have hclopen : IsClopen ((Subtype.val : ↥(F ∪ G) → X) ⁻¹' S) :=
    ⟨hSc.preimage continuous_subtype_val, hrel ▸ (hU'.sdiff hG).preimage continuous_subtype_val⟩
  apply Subset.antisymm
  · rw [connectedComponentIn_eq_image (show x ∈ F ∪ G from Or.inl hx)]
    rintro y ⟨z, hz, rfl⟩
    exact hclopen.connectedComponent_subset (mem_connectedComponentIn hx) hz
  · exact connectedComponentIn_mono x subset_union_left
end PoincareMT.aY.acr
end
section
open Set
namespace ContinuousMap.HomotopyRel
variable {X Y : Type*} [Qa X] [Qa Y]
def rwi
    {f₀ f₁ : C(Y, Y)} {g₀ g₁ : C(X, X)} {S : Set Y}
    (F : f₀.HomotopyRel f₁ S) (h : X ≃ₜ Y)
    (h₀ : ∀ x, h (g₀ x) = f₀ (h x))
    (h₁ : ∀ x, h (g₁ x) = f₁ (h x)) :
    g₀.HomotopyRel g₁ (h ⁻¹' S) where
  toFun z := h.symm (F (z.1, h z.2))
  continuous_toFun := h.symm.continuous.comp
    (F.continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd)))
  map_zero_left x := by
    rw [F.apply_zero, ← h₀, h.symm_apply_apply]
  map_one_left x := by
    rw [F.apply_one, ← h₁, h.symm_apply_apply]
  prop' t x hx := by
    change h.symm (F (t, h x)) = g₀ x
    rw [F.eq_fst t hx, ← h₀, h.symm_apply_apply]
end ContinuousMap.HomotopyRel
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem acgX (h : X ≃ₜ Y)
    {f : Y → Y} {g : X → X} {S : Set Y}
    (hf : f ⁻¹' S = S) (hmap : ∀ x, h (g x) = f (h x)) :
    g ⁻¹' (h ⁻¹' S) = h ⁻¹' S := by
  ext x
  change h (g x) ∈ S ↔ h x ∈ S
  rw [hmap]
  exact Iff.of_eq (congrArg (fun T : Set Y => h x ∈ T) hf)
end Homeomorph
end
section
open Set
namespace ContinuousMap
variable {X Y : Type*} [Qa X] [Qa Y]
theorem acgY
    (H : C(unitInterval × X, Y)) {A : Set Y} (hA : IsClosed A)
    (cW : ∀ t : unitInterval,
      (fun x => H (t, x)) ⁻¹' frontier A = (fun x => H (0, x)) ⁻¹' frontier A)
    (t : unitInterval) :
    (fun x => H (t, x)) ⁻¹' A = (fun x => H (0, x)) ⁻¹' A := by
  ext x
  by_cases hx : H (0, x) ∈ frontier A
  · have hxt : H (t, x) ∈ frontier A := by
      change x ∈ (fun y => H (t, y)) ⁻¹' frontier A
      rw [cW t]
      exact hx
    exact iff_of_true (hA.frontier_subset hxt) (hA.frontier_subset hx)
  · let h : C(unitInterval, Y) :=
      ⟨fun u => H (u, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have fq : frontier (h ⁻¹' A) = ∅ := by
      apply subset_empty_iff.mp
      intro u hu
      have huA : H (u, x) ∈ frontier A := h.continuous.frontier_preimage_subset A hu
      have rwj : x ∈ (fun y => H (u, y)) ⁻¹' frontier A := huA
      rw [cW u] at rwj
      exact hx rwj
    have hcl : IsClopen (h ⁻¹' A) := isClopen_iff_frontier_eq_empty.mpr fq
    change t ∈ h ⁻¹' A ↔ (0 : unitInterval) ∈ h ⁻¹' A
    rcases isClopen_iff.mp hcl with he | he
    · simp only [he, mem_empty_iff_false]
    · simp only [he, mem_univ]
end ContinuousMap
end
section
universe u
namespace ContinuousMap.HomotopyRel
variable {X : Type u} [Qa X] {f : C(X, X)} {S : Set X}
def nc6 (F : (ContinuousMap.id X).HomotopyRel f S) :
    ContinuousMap.HomotopyEquiv X X where
  toFun := f
  invFun := ContinuousMap.id X
  left_inv := by
    simpa only [ContinuousMap.id_comp] using
      (show f.Homotopic (ContinuousMap.id X) from ⟨F.toHomotopy.symm⟩)
  right_inv := by
    simpa only [ContinuousMap.comp_id] using
      (show f.Homotopic (ContinuousMap.id X) from ⟨F.toHomotopy.symm⟩)
@[simp]
theorem afA6 (F : (ContinuousMap.id X).HomotopyRel f S) :
    F.nc6.toFun = f := rfl
@[simp]
theorem afA7 (F : (ContinuousMap.id X).HomotopyRel f S) :
    F.nc6.invFun = ContinuousMap.id X := rfl
end ContinuousMap.HomotopyRel
end
section
open Set
namespace AddCircle
variable {Y : Type*} [Qa Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
theorem acgW (p : ℝ) [Fact (0 < p)]
    (f : C(Y, Qb p)) {A : Set Y} (hA : IsConnected A)
    (theta : ℝ) (hf : ∀ y ∈ A, f y = (theta : Qb p)) :
    ∃ l : C(Y, ℝ), (∀ y, (l y : Qb p) = f y) ∧
      ∀ y ∈ A, l y = theta := by
  obtain ⟨y0, hy0⟩ := hA.nonempty
  let cov := isCoveringMap_coe p
  obtain ⟨l, ⟨hl0, hl⟩, _⟩ := cov.existsUnique_continuousMap_lifts f y0 theta
    (hf y0 hy0).symm
  refine ⟨l, fun y => congrFun hl y, ?_⟩
  intro y hy
  have hconst := cov.constOn_of_comp hA.isPreconnected l.continuous.continuousOn
    (fun x hx z hz => (congrFun hl x).trans ((hf x hx).trans
      ((hf z hz).symm.trans (congrFun hl z).symm))) hy hy0
  exact hconst.trans hl0
theorem acaB (p : ℝ) [Fact (0 < p)]
    (f : C(Y, Qb p)) {A : Set Y} (hA : IsConnected A)
    (theta : ℝ) (hf : ∀ y ∈ A, f y = (theta : Qb p)) :
    ∃ (l : C(Y, ℝ)) (H : f.HomotopyRel (ContinuousMap.const Y (theta : Qb p)) A),
      (∀ y, (l y : Qb p) = f y) ∧ (∀ y ∈ A, l y = theta) ∧
      ∀ (t : unitInterval) (y : Y),
        H (t, y) = (((1 - (t : ℝ)) * l y + (t : ℝ) * theta : ℝ) : Qb p) := by
  obtain ⟨l, hl, hlA⟩ := acgW p f hA theta hf
  refine ⟨l, {
    toFun := fun z => (((1 - (z.1 : ℝ)) * l z.2 + (z.1 : ℝ) * theta : ℝ) : Qb p)
    continuous_toFun := by fun_prop
    map_zero_left := by intro y; simpa using hl y
    map_one_left := by intro y; simp
    prop' := by
      intro t y hy
      change (((1 - (t : ℝ)) * l y + (t : ℝ) * theta : ℝ) : Qb p) = f y
      rw [hlA y hy, hf y hy]
      congr 1
      ring }, hl, hlA, fun _ _ => rfl⟩
end AddCircle
end
section
open Set
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
theorem kqo {t : ℝ} (ht : t ∈ Icc 0 p) :
    (t : Qb p) = 0 ↔ t = 0 ∨ t = p := by
  by_cases htp : t = p
  · subst t
    simp only [coe_period, or_true]
  · rw [coe_eq_zero_iff_of_mem_Ico ⟨ht.1, lt_of_le_of_ne ht.2 htp⟩]
    simp only [htp, or_false]
theorem coR {t u : ℝ}
    (ht : t ∈ Icc 0 p) (hu : u ∈ Icc 0 p) :
    (t : Qb p) = (u : Qb p) ↔
      t = u ∨ (t = 0 ∧ u = p) ∨ (t = p ∧ u = 0) := by
  constructor
  · intro h
    by_cases htp : t = p
    · subst t
      have hu0 : u = 0 ∨ u = p :=
        (kqo hu).mp (h.symm.trans (coe_period p))
      rcases hu0 with hu0 | hup
      · exact Or.inr (Or.inr ⟨rfl, hu0⟩)
      · exact Or.inl hup.symm
    · by_cases hup : u = p
      · subst u
        have ht0 : t = 0 ∨ t = p :=
          (kqo ht).mp (h.trans (coe_period p))
        exact Or.inr (Or.inl ⟨ht0.resolve_right htp, rfl⟩)
      · left
        apply (coe_eq_coe_iff_of_mem_Ico
          (a := 0) (p := p) ?_ ?_).mp h
        · simpa only [zero_add] using
            (show t ∈ Ico 0 p from ⟨ht.1, lt_of_le_of_ne ht.2 htp⟩)
        · simpa only [zero_add] using
            (show u ∈ Ico 0 p from ⟨hu.1, lt_of_le_of_ne hu.2 hup⟩)
  · rintro (htu | ⟨ht0, hup⟩ | ⟨htp, hu0⟩)
    · rw [htu]
    · rw [ht0, hup, coe_period, coe_zero]
    · rw [htp, hu0, coe_period, coe_zero]
end AddCircle
end
section
open Set unitInterval
namespace PoincareMT.aY
theorem acwZ
    {X Y : Type*} [Qa X] [Qa Y]
    {A : Set X} (F : Bool → Set X) (hF : ∀ b, F b ⊆ A)
    (hopen : ∀ b, IsOpen ((Subtype.val : A → X) ⁻¹' F b))
    (hdis : Disjoint (F false) (F true))
    (b : Bool) (f : C(Y, F b)) (H : C(I × Y, ↥(F false ∪ F true)))
    (hzero : ∀ y, (H (0, y) : X) = (f y : X)) :
    ∃ (g : C(Y, F b)) (eta : f.Homotopy g),
      ∀ s y, (eta (s, y) : X) = (H (s, y) : X) := by
  let inclusion : C(↥(F false ∪ F true), A) :=
    ContinuousMap.inclusion (union_subset (hF false) (hF true))
  have hopen' (c : Bool) : IsOpen
      ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F c) :=
    (hopen c).preimage inclusion.continuous
  have hcompl : ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b)ᶜ =
      (Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F (!b) := by
    ext x
    change ((x : X) ∉ F b) ↔ (x : X) ∈ F (!b)
    cases b
    · exact ⟨fun hn ↦ x.property.resolve_left hn,
        fun hx hn ↦ disjoint_left.mp hdis hn hx⟩
    · exact ⟨fun hn ↦ x.property.resolve_right hn,
        fun hx hn ↦ disjoint_left.mp hdis hx hn⟩
  have hclopen : IsClopen ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b) :=
    ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hopen' (!b)), hopen' b⟩
  have b8U (s : I) (y : Y) : (H (s, y) : X) ∈ F b := by
    let trace : C(I, ↥(F false ∪ F true)) :=
      H.comp ⟨fun t ↦ (t, y), continuous_id.prodMk continuous_const⟩
    have hstart : trace 0 ∈ (Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b := by
      change (H (0, y) : X) ∈ F b
      rw [hzero]
      exact (f y).property
    have hall := (hclopen.preimage trace.continuous).eq_univ ⟨0, hstart⟩
    exact (show s ∈ trace ⁻¹' ((Subtype.val : ↥(F false ∪ F true) → X) ⁻¹' F b) from
      hall.symm ▸ mem_univ s)
  let g : C(Y, F b) := ⟨fun y ↦ ⟨H (1, y), b8U 1 y⟩,
    (continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  refine ⟨g, {
    toFun := fun z ↦ ⟨H z, b8U z.1 z.2⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
    map_zero_left := fun y ↦ Subtype.ext (hzero y)
    map_one_left := fun _ ↦ rfl }, fun _ _ ↦ rfl⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
noncomputable def cqb
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    (G : X → X) (f : ℝ × Z → X) (a : ℝ) (z : ℝ × Z) : X :=
  if z.1 ≤ -1 then c (rim false z.2, a * (z.1 + 2))
  else if 1 ≤ z.1 then c (rim true z.2, a * (2 - z.1))
  else G (f z)
theorem acuH
    {E X Z : Type*} (c : E × ℝ → X) (rim : Bool → Z → E)
    {K : Set E} {A : Set Z} {a : ℝ} (ha : 0 < a)
    (hc : InjOn c (K ×ˢ Icc (0 : ℝ) a))
    (lW : ∀ b, MapsTo (rim b) A K)
    (G : X → X) (hG : Function.Injective G)
    (f : ℝ × Z → X) (hf : InjOn f (Icc (-1 : ℝ) 1 ×ˢ A))
    (hbase : ∀ b z, z ∈ A → c (rim b z, 0) = f (if b then 1 else -1, z))
    (oW : ∀ b z, z ∈ A → G (c (rim b z, 0)) = c (rim b z, a))
    (o8 : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ A, G (f z) ∉ c '' (K ×ˢ Ico (0 : ℝ) a)) :
    InjOn (cqb c rim G f a) (Icc (-2 : ℝ) 2 ×ˢ A) := by
  have hzero {b : Bool} {z : Z} (hz : z ∈ A) : (rim b z, (0 : ℝ)) ∈ K ×ˢ Icc (0 : ℝ) a :=
    ⟨lW b hz, le_rfl, ha.le⟩
  have eEA {b d : Bool} {z w : Z} (hz : z ∈ A) (hw : w ∈ A)
      (heq : rim b z = rim d w) : (b, z) = (d, w) := by
    have hv : f (if b then 1 else -1, z) = f (if d then 1 else -1, w) := by
      rw [← hbase b z hz, ← hbase d w hw, heq]
    have he := hf (x₁ := (if b then 1 else -1, z)) (x₂ := (if d then 1 else -1, w))
      ⟨by cases b <;> norm_num, hz⟩ ⟨by cases d <;> norm_num, hw⟩ hv
    have hb := congrArg Prod.fst he
    have hz' := congrArg Prod.snd he
    cases b <;> cases d
    · exact Prod.ext rfl hz'
    · norm_num at hb
    · norm_num at hb
    · exact Prod.ext rfl hz'
  have nW {z : ℝ × Z} (hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ A) (ht : z.1 ≤ -1) :
      (rim false z.2, a * (z.1 + 2)) ∈ K ×ˢ Icc (0 : ℝ) a := by
    refine ⟨lW false hz.2, mul_nonneg ha.le (by linarith [hz.1.1]), ?_⟩
    nlinarith
  have tW {z : ℝ × Z} (hz : z ∈ Icc (-2 : ℝ) 2 ×ˢ A) (ht : 1 ≤ z.1) :
      (rim true z.2, a * (2 - z.1)) ∈ K ×ˢ Icc (0 : ℝ) a := by
    refine ⟨lW true hz.2, mul_nonneg ha.le (by linarith [hz.1.2]), ?_⟩
    nlinarith
  have mD {b : Bool} {z w : Z} {s t : ℝ}
      (hz : z ∈ A) (hw : w ∈ A) (hs : s ∈ Icc (0 : ℝ) a)
      (ht : t ∈ Ioo (-1 : ℝ) 1) : c (rim b z, s) ≠ G (f (t, w)) := by
    intro heq
    have fZv : s = a := by
      apply le_antisymm hs.2
      by_contra hn
      exact o8 (t, w) ⟨⟨ht.1.le, ht.2.le⟩, hw⟩
        ⟨(rim b z, s), ⟨lW b hz, hs.1, lt_of_not_ge hn⟩, heq⟩
    rw [fZv, ← oW b z hz, hbase b z hz] at heq
    have hv := hf (x₁ := (if b then 1 else -1, z)) (x₂ := (t, w))
      ⟨by cases b <;> norm_num, hz⟩ ⟨⟨ht.1.le, ht.2.le⟩, hw⟩ (hG heq)
    have hh := congrArg Prod.fst hv
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hh <;> linarith [ht.1, ht.2]
  intro z hz w hw heq
  unfold cqb at heq
  by_cases eiW : z.1 ≤ -1 <;> by_cases geo : 1 ≤ z.1 <;>
    by_cases ftM : w.1 ≤ -1 <;> by_cases gep : 1 ≤ w.1
  all_goals try (exfalso; linarith)
  all_goals simp only [if_pos, eiW, geo, ftM, gep] at heq
  · have aap := hc (nW hz eiW) (nW hw ftM) heq
    have hh := congrArg Prod.snd aap
    have hz' := congrArg Prod.snd (eEA hz.2 hw.2 (congrArg Prod.fst aap))
    refine Prod.ext ?_ hz'
    change a * (z.1 + 2) = a * (w.1 + 2) at hh
    nlinarith
  · have aap := hc (nW hz eiW) (tW hw gep) heq
    have hbad := congrArg Prod.fst (eEA hz.2 hw.2 (congrArg Prod.fst aap))
    contradiction
  · exact (mD hz.2 hw.2 (nW hz eiW).2
      ⟨lt_of_not_ge ftM, lt_of_not_ge gep⟩ heq).elim
  · have aap := hc (tW hz geo) (nW hw ftM) heq
    have hbad := congrArg Prod.fst (eEA hz.2 hw.2 (congrArg Prod.fst aap))
    contradiction
  · have aap := hc (tW hz geo) (tW hw gep) heq
    have hh := congrArg Prod.snd aap
    have hz' := congrArg Prod.snd (eEA hz.2 hw.2 (congrArg Prod.fst aap))
    refine Prod.ext ?_ hz'
    change a * (2 - z.1) = a * (2 - w.1) at hh
    nlinarith
  · exact (mD hz.2 hw.2 (tW hz geo).2
      ⟨lt_of_not_ge ftM, lt_of_not_ge gep⟩ heq).elim
  · exact (mD hw.2 hz.2 (nW hw ftM).2
      ⟨lt_of_not_ge eiW, lt_of_not_ge geo⟩ heq.symm).elim
  · exact (mD hw.2 hz.2 (tW hw gep).2
      ⟨lt_of_not_ge eiW, lt_of_not_ge geo⟩ heq.symm).elim
  · exact hf ⟨⟨(lt_of_not_ge eiW).le, (lt_of_not_ge geo).le⟩, hz.2⟩
      ⟨⟨(lt_of_not_ge ftM).le, (lt_of_not_ge gep).le⟩, hw.2⟩ (hG heq)
end PoincareMT.aY
end
section
set_option autoImplicit true
namespace PoincareMT.aY.rAz
open Set
variable {X P : Type*}
noncomputable def ej7 (S : Set X) (f : S → S) (x : X) : X := by
  classical
  exact if hx : x ∈ S then f ⟨x, hx⟩ else x
@[simp] theorem gZi {S : Set X} (f : S → S) {x : X} (hx : x ∈ S) :
    ej7 S f x = f ⟨x, hx⟩ := by
  simp [ej7, hx]
@[simp] theorem ksn {S : Set X} (f : S → S) {x : X}
    (hx : x ∉ S) : ej7 S f x = x := by
  simp [ej7, hx]
variable [Qa X] [Qa P]
theorem kso {S : Set X} (hS : IsClopen S)
    (f : P → S → S) (hf : Qc fun z : P × S => f z.1 z.2) :
    Qc fun z : P × X => ej7 S (f z.1) z.2 := by
  let A : Set (P × X) := Prod.snd ⁻¹' S
  have hA : IsOpen A := hS.2.preimage continuous_snd
  have hAc : IsOpen Aᶜ := hS.1.isOpen_compl.preimage continuous_snd
  have hOn : Qe (fun z : P × X => ej7 S (f z.1) z.2) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Qc fun z : A => (z.val.1, (⟨z.val.2, z.property⟩ : S)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    apply (continuous_subtype_val.comp (hf.comp hc)).congr
    intro z
    exact (gZi (f z.val.1) (show z.val.2 ∈ S from z.property)).symm
  have hOff : Qe (fun z : P × X => ej7 S (f z.1) z.2) Aᶜ := by
    apply continuous_snd.continuousOn.congr
    intro z hz
    exact ksn _ hz
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ A
  · exact hOn.continuousAt (hA.mem_nhds hz)
  · exact hOff.continuousAt (hAc.mem_nhds hz)
noncomputable def act0 {S : Set X} (hS : IsClopen S)
    (g : S ≃ₜ S) : X ≃ₜ X where
  toFun := ej7 S g
  invFun := ej7 S g.symm
  left_inv x := by
    by_cases hx : x ∈ S
    · simp only [gZi _ hx, gZi _ (g ⟨x, hx⟩).property]
      exact congrArg Subtype.val (g.symm_apply_apply ⟨x, hx⟩)
    · simp [ksn _ hx]
  right_inv x := by
    by_cases hx : x ∈ S
    · simp only [gZi _ hx,
        gZi _ (g.symm ⟨x, hx⟩).property]
      exact congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)
    · simp [ksn _ hx]
  continuous_toFun := by
    have hc := kso (P := Unit) hS (fun _ => g)
      (g.continuous.comp continuous_snd)
    exact hc.comp ((continuous_const (y := ())).prodMk continuous_id)
  continuous_invFun := by
    have hc := kso (P := Unit) hS (fun _ => g.symm)
      (g.symm.continuous.comp continuous_snd)
    exact hc.comp ((continuous_const (y := ())).prodMk continuous_id)
theorem actT {S : Set X} (hS : IsClopen S)
    (G : P → S ≃ₜ S)
    (hG : Qc fun z : P × S => G z.1 z.2)
    (hGi : Qc fun z : P × S => (G z.1).symm z.2)
    (t₀ : P) (hzero : G t₀ = Homeomorph.refl S) :
    ∃ H : P → X ≃ₜ X,
      Qc (fun z : P × X => H z.1 z.2) ∧
      Qc (fun z : P × X => (H z.1).symm z.2) ∧
      H t₀ = Homeomorph.refl X ∧
      (∀ t (x : S), H t x = G t x) ∧
      (∀ t x, x ∉ S → H t x = x) := by
  refine ⟨fun t => act0 hS (G t),
    kso hS (fun t => G t) hG,
    kso hS (fun t => (G t).symm) hGi, ?_, ?_, ?_⟩
  · ext x
    change ej7 S (G t₀) x = x
    rw [hzero]
    by_cases hx : x ∈ S <;> simp [ej7, hx]
  · intro t x
    exact gZi _ x.property
  · intro t x hx
    exact ksn _ hx
end PoincareMT.aY.rAz
end
section
open Set
namespace PoincareMT.aY.aqa
private theorem ksp {p x y : ℝ} :
    (x : Qb p) = (y : Qb p) ↔
      ∃ n : ℤ, x = y + (n : ℝ) * p := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    linarith
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul]
    linarith
theorem acuk
    {p : ℝ} (hp : 0 < p) {S W : Set (ℝ × ℝ)}
    (hS : Qg S) (hW : Qg W) :
    ∃ J : Finset (ℤ × ℤ), ∀ z ∈ W,
      ((z.1 : Qb p), (z.2 : Qb p)) ∈
        (fun x : ℝ × ℝ => ((x.1 : Qb p), (x.2 : Qb p))) '' S ↔
      z ∈ ⋃ n : J, (fun x : ℝ × ℝ =>
        (x.1 + (n.val.1 : ℝ) * p, x.2 + (n.val.2 : ℝ) * p)) '' S := by
  classical
  obtain ⟨B, hB⟩ := hS.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hW.isBounded.exists_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt ((B + C) / p)
  let J := (Finset.Icc (-(m : ℤ)) m) ×ˢ (Finset.Icc (-(m : ℤ)) m)
  refine ⟨J, ?_⟩
  intro z hz
  constructor
  · rintro ⟨x, hx, heq⟩
    obtain ⟨a, ha⟩ := ksp.mp (congrArg Prod.fst heq).symm
    obtain ⟨b, hb⟩ := ksp.mp (congrArg Prod.snd heq).symm
    have hbound {u v : ℝ} {n : ℤ} (hu : |u| ≤ C) (hv : |v| ≤ B)
        (hn : u = v + (n : ℝ) * p) : n ∈ Finset.Icc (-(m : ℤ)) m := by
      have hm' : B + C < (m : ℝ) * p := (div_lt_iff₀ hp).mp hm
      have hnp : |(n : ℝ) * p| ≤ B + C := by
        calc
          |(n : ℝ) * p| = |u - v| := by congr 1; linarith
          _ ≤ |u| + |v| := abs_sub u v
          _ ≤ B + C := by linarith
      rw [abs_mul, abs_of_pos hp] at hnp
      have habs : |(n : ℝ)| < m := by nlinarith
      have nW : (-(m : ℤ) : ℝ) ≤ (n : ℝ) := by
        push_cast
        linarith [abs_le.mp (le_of_lt habs)]
      have tW : (n : ℝ) ≤ (m : ℤ) := by
        exact le_trans (le_abs_self _) (le_of_lt habs)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast nW, by exact_mod_cast tW⟩
    have haJ := hbound ((Real.norm_eq_abs _).symm ▸ (norm_fst_le z).trans (hC z hz))
      ((Real.norm_eq_abs _).symm ▸ (norm_fst_le x).trans (hB x hx)) ha
    have hbJ := hbound ((Real.norm_eq_abs _).symm ▸ (norm_snd_le z).trans (hC z hz))
      ((Real.norm_eq_abs _).symm ▸ (norm_snd_le x).trans (hB x hx)) hb
    exact mem_iUnion.mpr ⟨⟨(a, b), Finset.mem_product.mpr ⟨haJ, hbJ⟩⟩,
      x, hx, Prod.ext ha.symm hb.symm⟩
  · intro hzJ
    obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp hzJ
    refine ⟨x, hx, Prod.ext ?_ ?_⟩
    · exact (ksp.mpr ⟨n.val.1, rfl⟩).symm
    · exact (ksp.mpr ⟨n.val.2, rfl⟩).symm
end PoincareMT.aY.aqa
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bw8
theorem acmQ
    {X : Type*} [Qa X] [Qq X] {B : Set X}
    (hB : IsClosed B) (cW : IsPreconnected (frontier B)) : IsPreconnected B := by
  apply isPreconnected_closed_iff.mpr
  intro U V hU hV hcover hBU hBV
  by_contra nZ
  have hdis : Disjoint (B ∩ U) (B ∩ V) := by
    apply disjoint_left.mpr
    exact fun x hx hy => nZ ⟨x, hx.1, hx.2, hy.2⟩
  have a6D : frontier B ⊆ B := hB.frontier_subset
  have kH (U V : Set X) (hU : IsClosed U) (hV : IsClosed V)
      (hcover : B ⊆ U ∪ V) (hBU : (B ∩ U).Nonempty) (hBV : (B ∩ V).Nonempty)
      (hdis : Disjoint (B ∩ U) (B ∩ V))
      (hno : ¬ (frontier B ∩ V).Nonempty) : False := by
    have heq : B ∩ V = interior B ∩ Uᶜ := by
      ext x
      constructor
      · intro hx
        refine ⟨?_, fun hu => disjoint_left.mp hdis ⟨hx.1, hu⟩ hx⟩
        exact not_not.mp ((mem_frontier_iff_notMem_interior hx.1).not.mp
          (fun hf => hno ⟨x, hf, hx.2⟩))
      · intro hx
        exact ⟨interior_subset hx.1, (hcover (interior_subset hx.1)).resolve_left hx.2⟩
    have hclopen : IsClopen (B ∩ V) :=
      ⟨hB.inter hV, heq ▸ isOpen_interior.inter hU.isOpen_compl⟩
    have hall := hclopen.eq_univ hBV
    obtain ⟨x, hx⟩ := hBU
    exact disjoint_left.mp hdis hx (hall.symm ▸ mem_univ x)
  by_cases hv : (frontier B ∩ V).Nonempty
  · have hu : ¬ (frontier B ∩ U).Nonempty := by
      intro hu
      obtain ⟨x, hx, hxU, hxV⟩ := isPreconnected_closed_iff.mp cW U V hU hV
        (a6D.trans hcover) hu hv
      exact nZ ⟨x, a6D hx, hxU, hxV⟩
    exact kH V U hV hU (union_comm U V ▸ hcover) hBV hBU hdis.symm hu
  · exact kH U V hU hV hcover hBU hBV hdis hv
theorem acmR
    {X : Type*} [Qa X] [Qq X] {O : Set X}
    (hO : IsOpen O) (cW : IsPreconnected (frontier O)) : IsPreconnected Oᶜ := by
  apply acmQ hO.isClosed_compl
  rwa [frontier_compl]
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bw8
theorem nei
    {X : Type*} [Qa X] {O : Set X} (hO : IsOpen O)
    (hout : frontier O ⊆ closure (closure O)ᶜ) : interior (closure O) = O := by
  apply Subset.antisymm
  · intro x hx
    by_contra xQ
    have hf : x ∈ frontier O := by
      rw [hO.frontier_eq]
      exact ⟨interior_subset hx, xQ⟩
    have hc := hout hf
    rw [closure_compl] at hc
    exact hc hx
  · exact hO.subset_interior_iff.mpr subset_closure
theorem acnH
    {X : Type*} [Qa X] {O : Set X} (hO : IsOpen O)
    (hout : frontier O ⊆ closure (closure O)ᶜ) : frontier (closure O) = frontier O := by
  rw [isClosed_closure.frontier_eq, hO.frontier_eq,
    nei hO hout]
theorem acnI
    {X : Type*} [Qa X] {O : Set X} (hO : IsOpen O)
    (hout : frontier O ⊆ closure (closure O)ᶜ) : closure (closure O)ᶜ = Oᶜ := by
  rw [closure_compl, nei hO hout]
end PoincareMT.aY.dO.Annuli.bw8
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bRq
local notation "I" => Icc (0 : ℝ) 1
theorem rza
    {X σ : Type*} [Qa X] [T2Space X] [Finite σ]
    (C : σ → Type*) [∀ i, Qa (C i)] [∀ i, CompactSpace (C i)]
    (b : ∀ i, C i → X) (f : ∀ i, C i × I → X)
    (hf : ∀ i, Qc (f i))
    (hzero : ∀ i x, f i (x,⟨0,by norm_num⟩) = b i x)
    (biL : ∀ i j (x : C i) (y : C j) (s t : I),
      f i (x,s) = f j (y,t) ↔ b i x = b j y ∧ s = t) :
    ∃ H : (⋃ i, range (b i)) × I ≃ₜ (⋃ i, range (f i)),
      (∀ i x t, (H (⟨b i x,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩,t) : X) = f i (x,t)) ∧
      ∀ x, (H (x,⟨0,by norm_num⟩) : X) = x := by
  classical
  let B : Set X := ⋃ i, range (b i)
  let R : Set X := ⋃ i, range (f i)
  have hb (i : σ) : Qc (b i) := by
    have hc : Continuous (fun x => f i (x,⟨0,by norm_num⟩)) :=
      (hf                                        i).comp (continuous_id.prodMk continuous_const)
    exact hc.congr (fun x => hzero i x)
  have hB : Qg B := isCompact_iUnion fun i => isCompact_range (hb i)
  letI := isCompact_iff_compactSpace.mp hB
  have hchoose (x : B) : ∃ i, ∃ y : C i, b i y = x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
    obtain ⟨y,hy⟩ := hi
    exact ⟨i,y,hy⟩
  choose index point hpoint using hchoose
  let g : B × I → R := fun z =>
    ⟨f (index z.1) (point z.1,z.2),mem_iUnion.mpr ⟨index z.1,mem_range_self _⟩⟩
  have hvalue (i : σ) (x : C i) (t : I) :
      (g (⟨b i x,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩,t) : X) = f i (x,t) := by
    exact (biL _ i _ x t t).mpr ⟨hpoint _,rfl⟩
  let q : (Σ i, C i × I) → B × I := fun z =>
    (⟨b z.1 z.2.1,mem_iUnion.mpr ⟨z.1,mem_range_self _⟩⟩,z.2.2)
  have hqc : Qc q := continuous_sigma fun i =>
    ((hb i).comp continuous_fst |>.subtype_mk _).prodMk continuous_snd
  have bTD : Function.Surjective q := by
    rintro ⟨x,t⟩
    refine ⟨⟨index x,point x,t⟩,?_⟩
    exact Prod.ext (Subtype.ext (hpoint x)) rfl
  have hquot : IsQuotientMap q := .of_surjective_continuous bTD hqc
  have hgc : Qc g := hquot.continuous_iff.mpr (continuous_sigma fun i => by
    have hc : Qc (fun z : C i × I =>
        (⟨f i z,mem_iUnion.mpr ⟨i,mem_range_self z⟩⟩ : R)) := (hf i).subtype_mk _
    apply hc.congr
    intro z
    exact Subtype.ext (hvalue i z.1 z.2).symm)
  have d0v : Function.Bijective g := by
    constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ hxy
      have h := (biL (index x) (index y) (point x) (point y) s t).mp
        (congrArg Subtype.val hxy)
      exact Prod.ext (Subtype.ext ((hpoint x).symm.trans (h.1.trans (hpoint y)))) h.2
    · intro y
      obtain ⟨i,hi⟩ := mem_iUnion.mp y.property
      obtain ⟨⟨x,t⟩,hxy⟩ := hi
      refine ⟨(⟨b i x,mem_iUnion.mpr ⟨i,mem_range_self x⟩⟩,t),?_⟩
      exact Subtype.ext ((hvalue i x t).trans hxy)
  let H := (show Continuous (Equiv.ofBijective g d0v) from hgc).homeoOfEquivCompactToT2
  refine ⟨H,hvalue,?_⟩
  intro x
  exact (hzero (index x) (point x)).trans (hpoint x)
end PoincareMT.aY.dO.Annuli.bRq
end
section
open Set Topology
namespace PoincareMT.aY.dO.Annuli.bRq
private theorem ry7
    {X : Type*} [Qa X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hdis : Disjoint A B)
    (hconn : IsPreconnected A) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = A := by
  apply subset_antisymm
  · have hsplit := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (x := x) (F := A ∪ B)) A B hA hB
      (connectedComponentIn_subset _ _) (by rw [hdis.inter_eq, inter_empty])
    rcases hsplit with h | h
    · exact h
    · exact False.elim (disjoint_left.mp hdis hx
        (h (mem_connectedComponentIn (Or.inl hx))))
  · exact hconn.subset_connectedComponentIn hx subset_union_left
theorem acnJ
    {X C : Type*} [Qa X] [T2Space X] [Qa C]
    {R : Set X} (hR : Qg R) (hconn : IsPreconnected R)
    (H : (C × Icc (0 : ℝ) 1) ≃ₜ R)
    (cW : ∀ x t, (H (x, t) : X) ∈ frontier R ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
    let A := range (fun x => (H (x, ⟨0, by norm_num⟩) : X))
    let B := range (fun x => (H (x, ⟨1, by norm_num⟩) : X))
    frontier R = A ∪ B ∧ Disjoint A B ∧
      (∀ x, connectedComponentIn (frontier R) (H (x, ⟨0, by norm_num⟩) : X) = A) ∧
      ∀ x, connectedComponentIn (frontier R) (H (x, ⟨1, by norm_num⟩) : X) = B := by
  dsimp only
  let : CompactSpace R := isCompact_iff_compactSpace.mp hR
  let : Qq R := isPreconnected_iff_preconnectedSpace.mp hconn
  let endpoint (t : Icc (0 : ℝ) 1) : R → X := fun y => H ((H.symm y).1, t)
  have hc (t : Icc (0 : ℝ) 1) : Qc (endpoint t) :=
    continuous_subtype_val.comp (H.continuous.comp
      ((continuous_fst.comp H.symm.continuous).prodMk continuous_const))
  have hrange (t : Icc (0 : ℝ) 1) : range (endpoint t) =
      range (fun x => (H (x, t) : X)) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(H.symm y).1, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨H (x, t), by simp [endpoint]⟩
  have hcompact (t : Icc (0 : ℝ) 1) : Qg (range (fun x => (H (x, t) : X))) :=
    hrange t ▸ isCompact_range (hc t)
  have hconnected (t : Icc (0 : ℝ) 1) : IsPreconnected (range (fun x => (H (x, t) : X))) :=
    hrange t ▸ isPreconnected_range (hc t)
  have hdis : Disjoint (range (fun x => (H (x, ⟨0, by norm_num⟩) : X)))
      (range (fun x => (H (x, ⟨1, by norm_num⟩) : X))) := by
    apply disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have ht := congrArg (fun p : C × Icc (0 : ℝ) 1 => (p.2 : ℝ))
      (H.injective (Subtype.ext hy))
    norm_num at ht
  have fq : frontier R =
      range (fun x => (H (x, ⟨0, by norm_num⟩) : X)) ∪
      range (fun x => (H (x, ⟨1, by norm_num⟩) : X)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, t⟩, hxt⟩ := H.surjective ⟨z, hR.isClosed.frontier_subset hz⟩
      have hval := congrArg Subtype.val hxt
      rcases (cW x t).mp (hval.symm ▸ hz) with ht | ht
      · have ht' : t = ⟨0, by norm_num⟩ := Subtype.ext ht
        exact Or.inl ⟨x, ht' ▸ hval⟩
      · have ht' : t = ⟨1, by norm_num⟩ := Subtype.ext ht
        exact Or.inr ⟨x, ht' ▸ hval⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact (cW x _).mpr (Or.inl rfl)
      · exact (cW x _).mpr (Or.inr rfl)
  refine ⟨fq, hdis, ?_, ?_⟩
  · intro x
    rw [fq]
    exact ry7 (hcompact _).isClosed (hcompact _).isClosed hdis
      (hconnected _) (mem_range_self x)
  · intro x
    rw [fq, union_comm]
    exact ry7 (hcompact _).isClosed (hcompact _).isClosed hdis.symm
      (hconnected _) (mem_range_self x)
end PoincareMT.aY.dO.Annuli.bRq
end
section
open Set
namespace ContinuousMap
variable {T X Y : Type*} [Qa T] [Qa X]
  [Qa Y]
theorem e4J {C : Set X} (hC : IsClosed C)
    (G : C(T × C, Y)) (H : C(T × X, Y))
    (cW : ∀ (t : T) (x : C), (x : X) ∈ frontier C → G (t, x) = H (t, x)) :
    ∃ F : C(T × X, Y),
      (∀ (t : T) (x : C), F (t, x) = G (t, x)) ∧
      ∀ (t : T) (x : X), x ∉ interior C → F (t, x) = H (t, x) := by
  classical
  let f : T × X → Y := fun z =>
    if hx : z.2 ∈ C then G (z.1, ⟨z.2, hx⟩) else H z
  have hfC (t : T) (x : X) (hx : x ∈ C) :
      f (t, x) = G (t, ⟨x, hx⟩) := dif_pos hx
  have bpa (t : T) (x : X) (hx : x ∉ interior C) : f (t, x) = H (t, x) := by
    by_cases hxC : x ∈ C
    · rw [hfC t x hxC]
      apply cW
      rw [frontier, hC.closure_eq]
      exact ⟨hxC, hx⟩
    · exact dif_neg hxC
  let A : Set (T × X) := Prod.snd ⁻¹' C
  let B : Set (T × X) := Prod.snd ⁻¹' (interior C)ᶜ
  have hfA : Qe f A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let k : A → T × C := fun z => (z.1.1, ⟨z.1.2, z.2⟩)
    have hk : Qc k := continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    convert G.continuous.comp hk using 1
    ext z
    exact hfC z.1.1 z.1.2 z.2
  have hfB : Qe f B :=
    H.continuous.continuousOn.congr (fun z hz => bpa z.1 z.2 hz)
  have hcover : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.2 ∈ C
    · exact Or.inl hz
    · exact Or.inr (fun h => hz (interior_subset h))
  have hfc : Qc f := by
    have h := hfA.union_of_isClosed hfB (hC.preimage continuous_snd)
      (isOpen_interior.isClosed_compl.preimage continuous_snd)
    rw [hcover] at h
    exact continuousOn_univ.mp h
  exact ⟨⟨f, hfc⟩, fun t x => hfC t x x.property, bpa⟩
end ContinuousMap
end
section
namespace Topology.IsQuotientMap
variable {S X Y : Type*} [Qa S] [Qa X]
  [Qa Y] {q : C(S, X)} {r : C(S, Y)}
theorem m0y (hq : IsQuotientMap q)
    (hr : IsQuotientMap r)
    (abD : ∀ a b : S, q a = q b ↔ r a = r b) :
    ∃ g : X ≃ₜ Y, ∀ a : S, g (q a) = r a := by
  let hf : Function.FactorsThrough r q := fun a b h => (abD a b).mp h
  let hb : Function.FactorsThrough q r := fun a b h => (abD a b).mpr h
  let f : C(X, Y) := hq.lift r hf
  let b : C(Y, X) := hr.lift q hb
  have hfq (a : S) : f (q a) = r a := by
    exact congrArg (fun k : C(S, Y) => k a) (hq.lift_comp r hf)
  have hbr (a : S) : b (r a) = q a := by
    exact congrArg (fun k : C(S, X) => k a) (hr.lift_comp q hb)
  refine ⟨{
    toFun := f
    invFun := b
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := f.continuous
    continuous_invFun := b.continuous }, hfq⟩
  · intro x
    obtain ⟨a, rfl⟩ := hq.surjective x
    rw [hfq, hbr]
  · intro y
    obtain ⟨a, rfl⟩ := hr.surjective y
    rw [hbr, hfq]
end Topology.IsQuotientMap
end
section
open Set
variable {E X : Type*} [Qa E] [Qa X] [T2Space X]
theorem rtQ {B : Set E} (hB : Qg B)
    {a b : ℝ} {f : E × ℝ → X} (hc : Qe f (B ×ˢ Icc a b))
    (ho : IsOpen (f '' (B ×ˢ Ioo a b))) :
    frontier (f '' (B ×ˢ Icc a b)) ⊆ f '' (B ×ˢ ({a, b} : Set ℝ)) := by
  have hcompact : Qg (f '' (B ×ˢ Icc a b)) :=
    (hB.prod isCompact_Icc).image_of_continuousOn hc
  have hsub : f '' (B ×ˢ Ioo a b) ⊆ f '' (B ×ˢ Icc a b) :=
    image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self)
  intro x hx
  have aIa : x ∈ f '' (B ×ˢ Icc a b) := by
    simpa only [hcompact.isClosed.closure_eq] using frontier_subset_closure hx
  obtain ⟨z, hz, rfl⟩ := aIa
  have hnot : ¬ (a < z.2 ∧ z.2 < b) := by
    intro ht
    exact hx.2 (interior_maximal hsub ho ⟨z, ⟨hz.1, ht⟩, rfl⟩)
  refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
  by_cases ha : z.2 = a
  · exact Or.inl ha
  · right
    have ha' : a < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm ha)
    exact le_antisymm hz.2.2 (le_of_not_gt (fun hb => hnot ⟨ha', hb⟩))
end
section
open Set
variable {X : Type*} [Qa X] [Qq X]
theorem IsClosed.acay {K : Set X}
    (hK : IsClosed K) (cW : IsConnected (frontier K)) : IsConnected K := by
  have kH (u v : Set X) (hu : IsClosed u) (hv : IsClosed v)
      (hcover : K ⊆ u ∪ v) (hdis : Disjoint u v) (hfu : frontier K ⊆ u) :
      K ⊆ u ∨ K ⊆ v := by
    have heq : K ∩ v = interior K ∩ uᶜ := by
      ext x
      constructor
      · intro hx
        have hxu : x ∉ u := fun h => disjoint_left.mp hdis h hx.2
        exact ⟨(mem_interior_iff_notMem_frontier hx.1).mpr
          (fun h => hxu (hfu h)), hxu⟩
      · intro hx
        have hxK := interior_subset hx.1
        exact ⟨hxK, (hcover hxK).resolve_left hx.2⟩
    have hclopen : IsClopen (K ∩ v) := ⟨hK.inter hv, by
      rw [heq]
      exact isOpen_interior.inter hu.isOpen_compl⟩
    rcases isClopen_iff.mp hclopen with hempty | hall
    · left
      intro x hx
      rcases hcover hx with hxu | hxv
      · exact hxu
      · have h : x ∈ K ∩ v := ⟨hx, hxv⟩
        rw [hempty] at h
        exact h.elim
    · right
      intro x _
      have h : x ∈ K ∩ v := hall.symm ▸ mem_univ x
      exact h.2
  refine ⟨cW.nonempty.mono hK.frontier_subset,
    (isPreconnected_iff_subset_of_fully_disjoint_closed hK).mpr ?_⟩
  intro u v hu hv hcover hdis
  have fq := (isPreconnected_iff_subset_of_disjoint_closed.mp cW.isPreconnected)
    u v hu hv (hK.frontier_subset.trans hcover) (by rw [hdis.inter_eq, inter_empty])
  rcases fq with hfu | hfv
  · exact kH u v hu hv hcover hdis hfu
  · exact (kH v u hv hu (by simpa only [union_comm] using hcover) hdis.symm hfv).symm
end
section
open Set
namespace PoincareMT.aY
variable {X : Type*} [Qa X]
theorem mND {R S : Set X} (hSR : S ⊆ R) :
    closure ((Subtype.val : R → X) ⁻¹' S) =
      (Subtype.val : R → X) ⁻¹' closure S := by
  have himage : (Subtype.val : R → X) '' ((Subtype.val : R → X) ⁻¹' S) = S := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy
    · intro x hx
      exact ⟨⟨x, hSR hx⟩, hx, rfl⟩
  ext x
  rw [closure_subtype, himage]
  rfl
theorem kfy {R K : Set X}
    (hK : IsClosed K) (hKR : K ⊆ R) (hreg : closure (interior K) = K) :
    closure (interior ((Subtype.val : R → X) ⁻¹' K)) =
      (Subtype.val : R → X) ⁻¹' K := by
  have cQ : (Subtype.val : R → X) ⁻¹' interior K ⊆
      interior ((Subtype.val : R → X) ⁻¹' K) :=
    preimage_interior_subset_interior_preimage continuous_subtype_val
  have hcl : closure ((Subtype.val : R → X) ⁻¹' interior K) =
      (Subtype.val : R → X) ⁻¹' K := by
    rw [mND (interior_subset.trans hKR), hreg]
  apply Subset.antisymm
  · exact closure_minimal interior_subset (hK.preimage continuous_subtype_val)
  · exact hcl.symm.subset.trans (closure_mono cQ)
theorem rxV {R U C : Set X}
    (hUR : U ⊆ R) (hopen : IsOpen ((Subtype.val : R → X) ⁻¹' U))
    (hclosure : closure U = C) :
    frontier ((Subtype.val : R → X) ⁻¹' (R \ U)) =
      (Subtype.val : R → X) ⁻¹' (C \ U) := by
  have j8 : (Subtype.val : R → X) ⁻¹' (R \ U) =
      ((Subtype.val : R → X) ⁻¹' U)ᶜ := by
    ext x
    exact and_iff_right x.property
  rw [j8, frontier_compl, frontier, hopen.interior_eq,
    mND hUR, hclosure]
  rfl
end PoincareMT.aY
end
section
namespace PoincareMT.aY.ash
def fy2 (pair : Fin 4 → Fin 4) (i j : Fin 4) : Prop :=
  j = pair i + 1
private theorem acEr {α : Type*} (f : α → α)
    (hf : Function.Injective f) {c : α} (hc : f c = c)
    {a b : α} (h : Relation.EqvGen (fun x y ↦ y = f x) a b) :
    a = c ↔ b = c := by
  induction h with
  | rel x y hxy =>
      rw [hxy]
      constructor
      · rintro rfl
        exact hc
      · intro h
        exact hf (h.trans hc.symm)
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc nhU nhV => exact nhU.trans nhV
theorem acEs (pair : Fin 4 → Fin 4)
    (hpair : Function.Involutive pair) (i : Fin 4) (hi : pair i = i + 1)
    {j : Fin 4} (h : Relation.EqvGen (fy2 pair) (i + 1) j) :
    j = i + 1 := by
  have hnext : pair (i + 1) = i := by rw [← hi, hpair]
  have hinj : Function.Injective (fun x ↦ pair x + (1 : Fin 4)) := by
    intro x y hxy
    exact hpair.injective (add_right_cancel hxy)
  exact (acEr (fun x ↦ pair x + (1 : Fin 4)) hinj
    (by rw [hnext]) h).mp rfl
theorem acEt (pair : Fin 4 → Fin 4)
    (hpair : Function.Involutive pair)
    (aCa : ∀ i j, Relation.EqvGen (fy2 pair) i j) :
    ∀ i, pair i ≠ i + 1 := by
  intro i hi
  have he := acEs pair hpair i hi
    (aCa (i + 1) i)
  fin_cases i <;> norm_num at he
theorem acEu (pair : Fin 4 → Fin 4)
    (hpair : Function.Involutive pair) (nT : ∀ i, pair i ≠ i)
    (aCa : ∀ i j, Relation.EqvGen (fy2 pair) i j) :
    ∀ i, pair i = i + 2 := by
  have hnext := acEt pair hpair aCa
  have aeH (i : Fin 4) : pair i ≠ i + 3 := by
    intro hi
    have hpi : pair (i + 3) = i := by rw [← hi, hpair]
    have hn := hnext (i + 3)
    rw [hpi] at hn
    apply hn
    rw [add_assoc, show (3 : Fin 4) + 1 = 0 from rfl, add_zero]
  intro i
  have h0 := nT i
  have h1 := hnext i
  have h3 := aeH i
  generalize he : pair i = j at h0 h1 h3 ⊢
  fin_cases i <;> fin_cases j <;>
    first | exact (h0 rfl).elim | exact (h1 rfl).elim | exact (h3 rfl).elim | rfl
end PoincareMT.aY.ash
end
section
open Set
namespace PoincareMT.aY.ash
theorem rCW
    {f : ℝ → ℝ} {a b : ℝ} (hc : Qe f (Icc a b))
    (hm : StrictMonoOn f (Ioo a b)) : StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨u, hxu, huy⟩ := exists_between hxy
  obtain ⟨v, huv, hvy⟩ := exists_between huy
  have hu : u ∈ Ioo a b := ⟨hx.1.trans_lt hxu, huy.trans_le hy.2⟩
  have hv : v ∈ Ioo a b := ⟨hu.1.trans huv, hvy.trans_le hy.2⟩
  have hleft : f x ≤ f u := by
    apply ContinuousWithinAt.closure_le (s := Ioo x u)
    · rw [closure_Ioo hxu.ne]
      exact ⟨le_rfl, hxu.le⟩
    · exact (hc x hx).mono (fun z hz ↦
        ⟨hx.1.trans hz.1.le, hz.2.le.trans hu.2.le⟩)
    · exact continuousWithinAt_const
    · intro z hz
      exact (hm ⟨hx.1.trans_lt hz.1, hz.2.trans hu.2⟩ hu hz.2).le
  have hright : f v ≤ f y := by
    apply ContinuousWithinAt.closure_le (f := fun _ ↦ f v) (g := f) (x := y)
      (s := Ioo v y)
    · rw [closure_Ioo hvy.ne]
      exact ⟨hvy.le, le_rfl⟩
    · exact continuousWithinAt_const
    · exact (hc y hy).mono (fun z hz ↦
        ⟨hv.1.le.trans hz.1.le, hz.2.le.trans hy.2⟩)
    · intro z hz
      exact (hm hv ⟨hv.1.trans hz.1, hz.2.trans_le hy.2⟩ hz.1).le
  exact hleft.trans_lt ((hm hu hv huv).trans_le hright)
theorem acB1
    {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Qe f (Icc a b)) (hi : InjOn f (Ioo a b)) :
    InjOn f (Icc a b) := by
  rcases (hc.mono Ioo_subset_Icc_self).strictMonoOn_of_injOn_Ioo hab hi with hm | hm
  · exact (rCW hc hm).injOn
  · have hn : StrictMonoOn (fun x ↦ -f x) (Ioo a b) := by
      intro x hx y hy hxy
      exact neg_lt_neg (hm hx hy hxy)
    have hni := (rCW hc.neg hn).injOn
    intro x hx y hy hxy
    exact hni hx hy (congrArg Neg.neg hxy)
end PoincareMT.aY.ash
end
section
open Set
namespace PoincareMT.aY
theorem ruK
    {C Q X : Type*} [Qa C] [Qa Q] [Qa X]
    {S : Set X} (h : (C × C) ≃ₜ S) (q : Bool → Q ≃ₜ C) (a : C)
    (rim : Bool → Q → X)
    (hfalse : ∀ z, rim false z = (h (q false z, a) : X))
    (aRU : ∀ z, rim true z = (h (a, q true z) : X)) :
    range (rim false) ∩ range (rim true) = {(h (a, a) : X)} ∧
      ∃! z : Q × Q, rim false z.1 = rim true z.2 := by
  have heq (x y : Q) : rim false x = rim true y ↔
      x = (q false).symm a ∧ y = (q true).symm a := by
    rw [hfalse, aRU]
    constructor
    · intro hxy
      have hpair := h.injective (Subtype.ext hxy)
      exact ⟨(q false).injective ((congrArg Prod.fst hpair).trans
        ((q false).apply_symm_apply a).symm),
        (q true).injective ((congrArg Prod.snd hpair).symm.trans
        ((q true).apply_symm_apply a).symm)⟩
    · rintro ⟨rfl, rfl⟩
      rw [(q false).apply_symm_apply, (q true).apply_symm_apply]
  constructor
  · apply Subset.antisymm
    · rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      have huv := (heq u v).mp (hu.trans hv.symm)
      rw [← hu, hfalse, huv.1, (q false).apply_symm_apply]
      exact mem_singleton _
    · intro x hx
      rcases mem_singleton_iff.mp hx with rfl
      exact ⟨⟨(q false).symm a, by rw [hfalse, (q false).apply_symm_apply]⟩,
        ⟨(q true).symm a, by rw [aRU, (q true).apply_symm_apply]⟩⟩
  · refine ⟨((q false).symm a, (q true).symm a), (heq _ _).mpr ⟨rfl, rfl⟩, ?_⟩
    intro z hz
    exact Prod.ext ((heq z.1 z.2).mp hz).1 ((heq z.1 z.2).mp hz).2
end PoincareMT.aY
end
section
open Set Topology unitInterval
namespace PoincareMT.aY.br8
def cutoff (t r : I) : I :=
  ⟨min (t : ℝ) (1 - (r : ℝ)),
    le_min t.property.1 (sub_nonneg.mpr r.property.2),
    (min_le_left _ _).trans t.property.2⟩
theorem kqX : Qc (fun z : I × I => cutoff z.1 z.2) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).min
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
@[simp] theorem rvl (t : I) : cutoff t 0 = t := by
  apply Subtype.ext
  exact (show min (t : ℝ) (1 - 0) = (t : ℝ) by
    rw [sub_zero, min_eq_left t.property.2])
@[simp] theorem acep (t : I) : cutoff t 1 = 0 := by
  apply Subtype.ext
  change min (t : ℝ) (1 - 1) = 0
  rw [sub_self, min_eq_right t.property.1]
@[simp] theorem ph3 (r : I) : cutoff 0 r = 0 := by
  apply Subtype.ext
  exact min_eq_left (sub_nonneg.mpr r.property.2)
variable {S : Type*} [Qa S]
def gYI (H : I → S ≃ₜ S)
    (hc : Qc (fun z : I × S => H z.1 z.2))
    (hci : Qc (fun z : I × S => (H z.1).symm z.2))
    (t : I) : (I × S) ≃ₜ (I × S) where
  toFun z := (z.1, H (cutoff t z.1) z.2)
  invFun z := (z.1, (H (cutoff t z.1)).symm z.2)
  left_inv z := Prod.ext rfl ((H (cutoff t z.1)).symm_apply_apply z.2)
  right_inv z := Prod.ext rfl ((H (cutoff t z.1)).apply_symm_apply z.2)
  continuous_toFun := continuous_fst.prodMk (hc.comp
    ((kqX.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk (hci.comp
    ((kqX.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd))
variable (H : I → S ≃ₜ S)
  (hc : Qc (fun z : I × S => H z.1 z.2))
  (hci : Qc (fun z : I × S => (H z.1).symm z.2))
@[simp] theorem acev (t r : I) (x : S) :
    gYI H hc hci t (r, x) = (r, H (cutoff t r) x) := rfl
@[simp] theorem afAZ (t r : I) (x : S) :
    (gYI H hc hci t).symm (r, x) = (r, (H (cutoff t r)).symm x) := rfl
theorem aces :
    Qc (fun z : I × (I × S) => gYI H hc hci z.1 z.2) := by
  exact (continuous_fst.comp continuous_snd).prodMk (hc.comp
    ((kqX.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
theorem aceu :
    Qc (fun z : I × (I × S) => (gYI H hc hci z.1).symm z.2) := by
  exact (continuous_fst.comp continuous_snd).prodMk (hci.comp
    ((kqX.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
@[simp] theorem afA0 (t : I) (x : S) :
    gYI H hc hci t (0, x) = (0, H t x) := by
  rw [acev, rvl]
end PoincareMT.aY.br8
end
section
open Set
namespace Poincare.Topology
variable {X σ : Type*} [Qa X] [Fintype σ]
theorem dXM {M D : Set X}
    (hM : IsPreconnected M) (hD : IsClosed D)
    (cW : Disjoint M (frontier D)) : M ⊆ interior D ∨ Disjoint M D := by
  by_cases nZ : (M ∩ D).Nonempty
  · left
    have lU : M ∩ D ⊆ interior D := by
      intro x hx
      by_contra hi
      exact Set.disjoint_left.mp cW hx.1
        (by rw [frontier, hD.closure_eq]; exact ⟨hx.2, hi⟩)
    apply hM.subset_of_closure_inter_subset isOpen_interior
    · obtain ⟨x, hx⟩ := nZ
      exact ⟨x, hx.1, lU hx⟩
    · intro x hx
      exact lU ⟨hx.2, (closure_mono interior_subset).trans_eq hD.closure_eq hx.1⟩
  · right
    exact Set.disjoint_left.mpr (fun _ hx hy => nZ ⟨_, hx, hy⟩)
theorem acaY (M : σ → Set X) {D : Set X}
    (hD : IsClosed D) (hconn : ∀ i, IsPreconnected (M i))
    (cW : ∀ i, Disjoint (M i) (frontier D))
    (hcomp : ∀ i, ∀ x ∈ M i, connectedComponentIn (⋃ j, M j) x = M i)
    (nZ : ((⋃ i, M i) ∩ D).Nonempty) :
    ∃ J : Finset σ,
      J.card < Fintype.card σ ∧
      (∀ i, i ∈ J ↔ Disjoint (M i) D) ∧
      (⋃ i, M i) \ interior D = ⋃ i ∈ J, M i ∧
      (∀ i ∈ J, ∀ x ∈ M i,
        connectedComponentIn ((⋃ j, M j) \ interior D) x = M i) := by
  classical
  let J := Finset.univ.filter (fun i => Disjoint (M i) D)
  have hmem (i : σ) : i ∈ J ↔ Disjoint (M i) D := by simp [J]
  have hsub (i : σ) (hi : i ∈ J) : M i ⊆ (⋃ j, M j) \ interior D := by
    intro x hx
    exact ⟨mem_iUnion.mpr ⟨i, hx⟩,
      fun hxi => Set.disjoint_left.mp ((hmem i).mp hi) hx (interior_subset hxi)⟩
  refine ⟨J, ?_, hmem, ?_, ?_⟩
  · obtain ⟨x, hx, hxD⟩ := nZ
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    have hi : i ∉ J := fun hi => Set.disjoint_left.mp ((hmem i).mp hi) hxi hxD
    have kZ : J ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hi (h.symm ▸ Finset.mem_univ i)⟩
    simpa only [Finset.card_univ] using Finset.card_lt_card kZ
  · ext x
    constructor
    · rintro ⟨hx, atQ⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      have hi : i ∈ J := by
        apply (hmem i).mpr
        rcases dXM
            (hconn i) hD (cW i) with hin | hout
        · exact (atQ (hin hxi)).elim
        · exact hout
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxi⟩⟩
    · intro hx
      obtain ⟨i, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hi, hxi⟩ := mem_iUnion.mp hx
      exact hsub i hi hxi
  · intro i hi x hx
    apply Set.Subset.antisymm
    · exact (connectedComponentIn_mono x sdiff_subset).trans_eq (hcomp i x hx)
    · exact (hconn i).subset_connectedComponentIn hx (hsub i hi)
end Poincare.Topology
end
section
open Set
namespace PoincareMT.aY
theorem acbl
    {E X : Type*} [Qa E] [Qa X]
    {K : Set E} {R : Set X} (c : E × ℝ → X) {r : ℝ}
    (hc : Qe c (K ×ˢ Icc (-r) r))
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    {x : X} {z : E} (hz : z ∈ K)
    (hbase : c (z, 0) ∈ connectedComponentIn R x)
    {t : ℝ} (ht : t ∈ Icc (-r) r) :
    c (z, t) ∈ connectedComponentIn R x ↔ 0 ≤ t := by
  constructor
  · intro h
    exact (kH (z, t) ⟨hz, ht⟩).mp (connectedComponentIn_subset R x h)
  · intro ht0
    have hmap : MapsTo (fun s : ℝ => (z, s)) (Icc 0 t) (K ×ˢ Icc (-r) r) := by
      intro s hs
      exact ⟨hz, by linarith [hs.1, ht.2], hs.2.trans ht.2⟩
    have hcont : Qe (fun s : ℝ => c (z, s)) (Icc 0 t) :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    have hconn : IsPreconnected ((fun s : ℝ => c (z, s)) '' Icc 0 t) :=
      isPreconnected_Icc.image _ hcont
    have lU : (fun s : ℝ => c (z, s)) '' Icc 0 t ⊆ R := by
      rintro _ ⟨s, hs, rfl⟩
      exact (kH (z, s) (hmap hs)).mpr hs.1
    have hsub := hconn.subset_connectedComponentIn
      (mem_image_of_mem (fun s : ℝ => c (z, s)) (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht0⟩))
      lU
    rw [← connectedComponentIn_eq hbase] at hsub
    exact hsub (mem_image_of_mem (fun s : ℝ => c (z, s)) ⟨ht0, le_rfl⟩)
theorem acbm
    {E X : Type*} [Qa E] [Qa X]
    {K : Set E} {R : Set X} (c : E × ℝ → X) {r : ℝ}
    (hc : Qe c (K ×ˢ Icc (-r) r))
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    {x : X} (hbase : ∀ z ∈ K, c (z, 0) ∈ connectedComponentIn R x) :
    ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ connectedComponentIn R x ↔ 0 ≤ z.2 := by
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  exact acbl c hc kH hz (hbase z hz) ht
end PoincareMT.aY
end
section
namespace PoincareMT.aY
namespace dh7
universe u v
variable {H G : Type u} [Group H] [Group G]
private theorem accr (f : H →* G) (h : H) (g : G) :
    (Quotient.mk'' (f h * g) : Quotient (QuotientGroup.rightRel f.range)) =
      Quotient.mk'' g := by
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have heq : g * (f h * g)⁻¹ = f h⁻¹ := by
    simp [mul_inv_rev]
  rw [heq]
  exact ⟨h⁻¹, rfl⟩
private theorem accs (f : H →* G)
    (hf : Function.Injective f) :
    Function.Bijective
      (fun p : H × Quotient (QuotientGroup.rightRel f.range) => f p.1 * p.2.out) := by
  constructor
  · rintro ⟨h, q⟩ ⟨h', q'⟩ heq
    have hq : q = q' := by
      have := congrArg (fun g : G =>
        (Quotient.mk'' g : Quotient (QuotientGroup.rightRel f.range))) heq
      simpa only [accr, Quotient.out_eq'] using this
    subst q'
    exact Prod.ext (hf (mul_right_cancel heq)) rfl
  · intro g
    let q : Quotient (QuotientGroup.rightRel f.range) := Quotient.mk'' g
    have hmem : g * q.out⁻¹ ∈ f.range := by
      exact QuotientGroup.rightRel_apply.mp (Quotient.exact (Quotient.out_eq' q))
    obtain ⟨h, hh⟩ := hmem
    refine ⟨(h, q), ?_⟩
    change f h * q.out = g
    rw [hh]
    simp [mul_assoc]
private noncomputable def i1x (f : H →* G)
    (hf : Function.Injective f) :
    H × Quotient (QuotientGroup.rightRel f.range) ≃ G :=
  Equiv.ofBijective _ (accs f hf)
private theorem ruA (f : H →* G)
    (hf : Function.Injective f) (h : H)
    (p : H × Quotient (QuotientGroup.rightRel f.range)) :
    i1x f hf (h * p.1, p.2) =
      f h * i1x f hf p := by
  change f (h * p.1) * p.2.out = f h * (f p.1 * p.2.out)
  rw [map_mul, mul_assoc]
def gdI (G : Type u) [Group G] (K : Type v) :
    G →* Equiv.Perm (G × K) where
  toFun g := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl K)
  map_one' := by ext p <;> simp
  map_mul' g h := by ext p <;> simp [mul_assoc]
theorem acct (K : Type v) [Nonempty K] :
    Function.Injective (gdI G K) := by
  intro g h heq
  obtain ⟨k⟩ := ‹Nonempty K›
  have := congrArg (fun e : Equiv.Perm (G × K) => (e (1, k)).1) heq
  simpa [gdI] using this
private def accu {A B C : Type u} :
    (A × B) × (A × C) ≃ (A × C) × (A × B) where
  toFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  invFun p := ((p.1.1, p.2.2), (p.2.1, p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl
theorem acco {J : Type u} [Group J]
    (f : H →* G) (g : H →* J)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ c : Equiv.Perm (G × J), ∀ h (p : G × J),
      c (f h * p.1, p.2) = ((c p).1, g h * (c p).2) := by
  classical
  let Q₀ := Quotient (QuotientGroup.rightRel f.range)
  let Q₁ := Quotient (QuotientGroup.rightRel g.range)
  let e₀ : H × Q₀ ≃ G := i1x f hf
  let e₁ : H × Q₁ ≃ J := i1x g hg
  let E : (H × Q₀) × (H × Q₁) ≃ G × J := Equiv.prodCongr e₀ e₁
  let c : Equiv.Perm (G × J) := E.symm.trans
    (accu.trans
      ((Equiv.prodCongr e₁ e₀).trans (Equiv.prodComm J G)))
  refine ⟨c, ?_⟩
  intro h p
  have he₀ : e₀.symm (f h * p.1) =
      (h * (e₀.symm p.1).1, (e₀.symm p.1).2) := by
    apply e₀.injective
    rw [e₀.apply_symm_apply, ruA,
      show i1x f hf (e₀.symm p.1) = p.1 from e₀.apply_symm_apply _]
  change (e₀ ((e₁.symm p.2).1, (e₀.symm (f h * p.1)).2),
      e₁ ((e₀.symm (f h * p.1)).1, (e₁.symm p.2).2)) =
    (e₀ ((e₁.symm p.2).1, (e₀.symm p.1).2),
      g h * e₁ ((e₀.symm p.1).1, (e₁.symm p.2).2))
  rw [he₀]
  exact Prod.ext rfl
    (ruA g hg h ((e₀.symm p.1).1, (e₁.symm p.2).2))
end dh7
end PoincareMT.aY
end
