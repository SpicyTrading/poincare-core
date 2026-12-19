/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Clopen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Path
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Set.Function
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Closure
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.AffineSpace.Combination
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.ConstantSpeed
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.MetricSpace.GromovHausdorff
import Mathlib.Order.Zorn
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Finite.Sum
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Convex.Between
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Separation.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Relation
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.LocallyCompact
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => IsCompact
local notation:max "Qe" => Continuous
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ContinuousOn
local notation:max "Qh" => AffineIndependent
local notation:max "Qi" => MetricSpace
local notation:max "Qj" => TendstoUniformlyOn
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => IsPathConnected
local notation:max "Qn" => PseudoMetricSpace
local notation:max "Qo" => StrictMono
local notation:max "Qp" => LipschitzOnWith
local notation:max "Qq" => PseudoEMetricSpace
local notation:max "Qr" => AffineBasis
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
noncomputable section
open Set Metric
open scoped Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
variable {M : Type*} [Qb M] [T2Space M]
theorem zRY
    {h : M → Real} (hh : Qe h)
    (e : Qc E2 M) {r c a b δ : Real}
    (hr : 0 < r) (hrs : closedBall (0 : E2) r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c + ‖x‖ ^ 2)
    (ha : a = c + r ^ 2) (hab : a < b) (hδ : 0 < δ)
    (F : Qc (S1 × Real) M)
    (hsource : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t)
    (acR : range (fun q : S1 => F (q, a)) = e '' sphere (0 : E2) r) :
    IsClopen ((Subtype.val : (h ⁻¹' Iic b) → M) ⁻¹'
      (e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc a b))) := by
  let K := e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc a b)
  let B := h ⁻¹' Iic b
  have aa9 : univ ×ˢ Icc a b ⊆ F.source := by
    rw [hsource]
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    exact ⟨hq, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have hcompact : Qd K :=
    ((isCompact_closedBall 0 r).image_of_continuousOn (e.continuousOn.mono hrs)).union
      ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
        (F.continuousOn.mono aa9))
  have sW (y : M) (hy : y ∈ F.target) (hyt : h y ∈ Icc a b) :
      y ∈ F '' (univ ×ˢ Icc a b) := by
    have hx := F.map_target hy
    rw [hsource] at hx
    have heq : h y = (F.symm y).2 := by
      simpa only [F.right_inv hy] using ju (F.symm y).1 (F.symm y).2 hx.2
    exact ⟨F.symm y, ⟨mem_univ _, heq ▸ hyt⟩, F.right_inv hy⟩
  have aj9 (y : M) (hy : y ∈ e.target) (hyt : h y ≤ a) :
      y ∈ e '' closedBall (0 : E2) r := by
    have heq := zF (e.symm y) (e.map_target hy)
    rw [e.right_inv hy] at heq
    refine ⟨e.symm y, mem_closedBall_zero_iff.mpr ?_, e.right_inv hy⟩
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    rw [ha] at hyt
    linarith
  have zRZ : e '' sphere (0 : E2) r ⊆ F.target := by
    rw [← acR]
    rintro y ⟨q, rfl⟩
    exact F.map_source (aa9 ⟨mem_univ _, le_rfl, hab.le⟩)
  have zR0 : range (fun q : S1 => F (q, a)) ⊆ e.target := by
    rw [acR]
    rintro y ⟨x, hx, rfl⟩
    exact e.map_source (hrs (sphere_subset_closedBall hx))
  let U := e '' ball (0 : E2) r ∪ (e.target ∩ F.target) ∪
    (F.target ∩ h ⁻¹' Ioi a)
  have hU : IsOpen U :=
    ((e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hrs)).union
      (e.open_target.inter F.open_target)).union
      (F.open_target.inter (isOpen_Ioi.preimage hh))
  have hKU : K ⊆ U := by
    rintro y (⟨x, hx, rfl⟩ | ⟨⟨q, t⟩, hqt, rfl⟩)
    · by_cases hxr : ‖x‖ < r
      · exact Or.inl (Or.inl ⟨x, mem_ball_zero_iff.mpr hxr, rfl⟩)
      · have hxs : x ∈ sphere (0 : E2) r := mem_sphere_zero_iff_norm.mpr
          (le_antisymm (mem_closedBall_zero_iff.mp hx) (le_of_not_gt hxr))
        exact Or.inl (Or.inr ⟨e.map_source (hrs hx), zRZ ⟨x, hxs, rfl⟩⟩)
    · by_cases hat : a = t
      · subst t
        exact Or.inl (Or.inr ⟨zR0 ⟨q, rfl⟩, F.map_source (aa9 hqt)⟩)
      · refine Or.inr ⟨F.map_source (aa9 hqt), ?_⟩
        change a < h (F (q, t))
        rw [ju q t (by rw [hsource] at aa9; exact (aa9 hqt).2)]
        exact lt_of_le_of_ne hqt.2.1 hat
  have hUB : U ∩ B ⊆ K := by
    rintro y ⟨(hy | hy) | hy, hyb⟩
    · exact Or.inl (image_mono ball_subset_closedBall hy)
    · by_cases hya : h y ≤ a
      · exact Or.inl (aj9 y hy.1 hya)
      · exact Or.inr (sW y hy.2 ⟨(lt_of_not_ge hya).le, hyb⟩)
    · exact Or.inr (sW y hy.1 ⟨hy.2.le, hyb⟩)
  have heq : (Subtype.val : B → M) ⁻¹' K = Subtype.val ⁻¹' U := by
    ext y
    exact ⟨fun hy => hKU hy, fun hy => hUB ⟨hy, y.property⟩⟩
  change IsClopen ((Subtype.val : B → M) ⁻¹' K)
  refine ⟨hcompact.isClosed.preimage continuous_subtype_val, ?_⟩
  rw [heq]
  exact hU.preimage continuous_subtype_val
theorem qyJ
    {h : M → Real} (hh : Qe h)
    (e : Qc E2 M) {r c a b δ : Real}
    (hr : 0 < r) (hrs : closedBall (0 : E2) r ⊆ e.source)
    (zF : ∀ x ∈ e.source, h (e x) = c + ‖x‖ ^ 2)
    (ha : a = c + r ^ 2) (hab : a < b) (hδ : 0 < δ)
    (F : Qc (S1 × Real) M)
    (hsource : F.source = univ ×ˢ Ioo (a - δ) (b + δ))
    (ju : ∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t)
    (acR : range (fun q : S1 => F (q, a)) = e '' sphere (0 : E2) r)
    {C : Set M} (hC : IsPreconnected C) (hCb : C ⊆ h ⁻¹' Iic b)
    (hpC : e 0 ∈ C) :
    C ⊆ e '' closedBall (0 : E2) r ∪ F '' (univ ×ˢ Icc a b) := by
  have hclopen := zRY hh e hr hrs zF ha hab hδ
    F hsource ju acR
  have hsub := hC.subset_connectedComponentIn hpC hCb
  intro y hy
  have dWH := hsub hy
  rw [connectedComponentIn_eq_image (hCb hpC)] at dWH
  obtain ⟨q, hq, rfl⟩ := dWH
  exact hclopen.connectedComponent_subset
    (Or.inl ⟨0, mem_closedBall_self hr.le, rfl⟩) hq
end Poincare.Manifold.kG
end
end
section
open Set
namespace AddCircle
variable {p : ℝ} [Fact (0 < p)]
theorem acbJ {f : AddCircle p → ℝ}
    (hf : Qe f) : ¬ Function.Injective f := by
  let a : AddCircle p := (p / 2 : ℝ)
  have hp : 0 < p := Fact.out
  have ha : a ≠ 0 := by
    have hm : p / 2 ∈ Ico (0 : ℝ) p := ⟨by linarith, by linarith⟩
    have h := coe_eq_zero_iff_of_mem_Ico hm
    exact fun hz => (by linarith : p / 2 ≠ 0) (h.mp hz)
  have haa : a + a = 0 := by
    change (↑(p / 2) : AddCircle p) + ↑(p / 2) = 0
    rw [← coe_add, show p / 2 + p / 2 = p by ring, coe_period]
  have hshift : Qe (fun x => f (x + a)) := hf.comp (continuous_id.add continuous_const)
  have hex : ∃ x, f x = f (x + a) := by
    rcases le_total (f 0) (f a) with h | h
    · exact intermediate_value_univ₂ hf hshift
        (a := 0) (b := a) (by simpa using h) (by simpa [haa] using h)
    · exact intermediate_value_univ₂ hf hshift
        (a := a) (b := 0) (by simpa [haa] using h) (by simpa using h)
  rintro hi
  obtain ⟨x, hx⟩ := hex
  exact ha (add_left_cancel (show x + a = x + 0 by simpa using (hi hx).symm))
theorem qRU {f : AddCircle p → AddCircle p}
    (hf : Qe f) (hi : Function.Injective f) : Function.Surjective f := by
  intro y
  by_contra hy
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  let J := openPartialHomeomorphCoe p a
  have htarget (x : AddCircle p) : f x ∈ J.target := by
    change f x ∈ ({(a : AddCircle p)}ᶜ : Set (AddCircle p))
    exact fun hx => hy ⟨x, hx⟩
  have hcont : Qe (J.symm ∘ f) := J.continuousOn_symm.comp_continuous hf htarget
  apply acbJ hcont
  intro x z hxz
  apply hi
  exact (J.right_inv (htarget x)).symm.trans
    ((congrArg J hxz).trans (J.right_inv (htarget z)))
end AddCircle
end
section
open Set
namespace Set.InjOn
variable {E X : Type*} [Qb E] [Qb X] [T2Space X]
theorem rpZ {A : Set E} (hA : Qd A)
    {F : E × ℝ → X} (hFi : InjOn F (A ×ˢ Icc (-1 : ℝ) 1))
    (hF : Qg F (A ×ˢ Icc (-1 : ℝ) 1)) {B : Set X}
    (hopen : IsOpen ((Subtype.val : B → X) ⁻¹'
      (F '' (A ×ˢ Ioo (-1 : ℝ) 1)))) {a : ℝ} (ha1 : a ≤ 1) :
    IsOpen ((Subtype.val : B → X) ⁻¹' (F '' (A ×ˢ Ioo (-a) a))) := by
  let Z := F '' (A ×ˢ (Icc (-1 : ℝ) 1 \ Ioo (-a) a))
  have hZ : Qd Z :=
    (hA.prod (isCompact_Icc.diff isOpen_Ioo)).image_of_continuousOn
      (hF.mono (fun _ hz => ⟨hz.1, hz.2.1⟩))
  have cQ : A ×ˢ Ioo (-a) a ⊆ A ×ˢ Ioo (-1 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have heq : F '' (A ×ˢ Ioo (-a) a) =
      (F '' (A ×ˢ Ioo (-1 : ℝ) 1)) \ Z := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨⟨z, cQ hz, rfl⟩, ?_⟩
      rintro ⟨w, hw, hwz⟩
      have he := hFi ⟨hw.1, hw.2.1⟩
        ⟨hz.1, Ioo_subset_Icc_self (cQ hz).2⟩ hwz
      apply hw.2.2
      rw [he]
      exact hz.2
    · rintro _ ⟨⟨z, hz, rfl⟩, hnot⟩
      refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
      by_contra ht
      exact hnot ⟨z, ⟨hz.1, Ioo_subset_Icc_self hz.2, ht⟩, rfl⟩
  rw [heq, preimage_sdiff]
  exact hopen.sdiff (hZ.isClosed.preimage continuous_subtype_val)
end Set.InjOn
end
section
open Set
namespace Topology.IsEmbedding
variable {P X S : Type*} [Qb P] [Qb X]
  [Qb S] [DiscreteTopology S]
theorem ab1s {b : P → X} (hb : IsEmbedding b)
    {a : P → S} {B : Set P} (hB : IsOpen B) (ha : Qg a B)
    {x : P} (hx : x ∈ B) {O : Set X} (hO : IsOpen O) (xQ : b x ∈ O) :
    ∃ U : Set X, IsOpen U ∧ b x ∈ U ∧ U ⊆ O ∧
      ∀ y, b y ∈ U → y ∈ B ∧ a y = a x := by
  let V := B ∩ a ⁻¹' {a x}
  have hV : IsOpen V := ha.isOpen_inter_preimage hB (isOpen_discrete _)
  obtain ⟨W, hW, hWV⟩ := hb.isInducing.isOpen_iff.mp hV
  have hxW : b x ∈ W := by
    change x ∈ b ⁻¹' W
    rw [hWV]
    exact ⟨hx, rfl⟩
  refine ⟨W ∩ O, hW.inter hO, ⟨hxW, xQ⟩, inter_subset_right, ?_⟩
  intro y hy
  have hyV : y ∈ V := by
    rw [← hWV]
    exact hy.1
  exact hyV
end Topology.IsEmbedding
end
section
open Set
namespace Poincare.Topology
theorem i09
    {X σ : Type*} [Qb X] [Finite σ]
    (M : σ → Set X) (hclosed : ∀ i, IsClosed (M i))
    (hdisjoint : Pairwise fun i j => Disjoint (M i) (M j)) (i : σ) :
    IsClopen ((Subtype.val : (⋃ j, M j) → X) ⁻¹' M i) := by
  refine ⟨(hclosed i).preimage continuous_subtype_val, ?_⟩
  have abZ : IsClosed (⋃ j : {j : σ // j ≠ i}, M j) :=
    isClosed_iUnion_of_finite (fun j => hclosed j)
  have heq : ((Subtype.val : (⋃ j, M j) → X) ⁻¹' M i) =
      ((Subtype.val : (⋃ j, M j) → X) ⁻¹' (⋃ j : {j : σ // j ≠ i}, M j))ᶜ := by
    ext x
    constructor
    · intro hx abZ
      obtain ⟨j, hj⟩ := mem_iUnion.mp abZ
      exact disjoint_left.mp (hdisjoint j.property) hj hx
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp x.property
      by_cases hji : j = i
      · exact hji ▸ hj
      · exact (hx (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)).elim
  rw [heq]
  exact (abZ.preimage continuous_subtype_val).isOpen_compl
end Poincare.Topology
end
section
open Set
namespace Topology.IsInducing
variable {X Y : Type*} [Qb X] [Qb Y]
  {f : X → Y}
theorem df1 (hf : IsInducing f)
    {S : Set X} (hS : IsOpen S) {W : Set Y} (hW : IsOpen W)
    (hSW : f '' S ⊆ W) (hWf : W ⊆ range f) : IsOpen (f '' S) := by
  obtain ⟨V, hV, hVS⟩ := hf.image_eq_isOpen_inter_range hS
  have heq : f '' S = V ∩ W := by
    apply Subset.antisymm
    · intro y hy
      exact ⟨(hVS.subset hy).1, hSW hy⟩
    · intro y hy
      exact hVS.symm.subset ⟨hy.1, hWf hy.2⟩
  rw [heq]
  exact hV.inter hW
end Topology.IsInducing
end
section
open scoped BigOperators
namespace PoincareMT.aY
private theorem gYB {ι A : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid A]
    (f : ι → A) (a : ι) :
    ∑ i, f i = f a + ∑ i : {i : ι // i ≠ a}, f i := by
  classical
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [Finset.sum_subtype (p := fun i => i ≠ a) _ (by simp) f] at h
  simpa only [add_comm] using h.symm
private theorem ruh {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommMonoid A] (f : ι → A) (a b : ι) (hab : a ≠ b) :
    ∑ i, f i = f a + f b + ∑ i : {i : ι // i ≠ a ∧ i ≠ b}, f i := by
  classical
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have h' := Finset.sum_erase_add (Finset.univ.erase a) f
    (show b ∈ Finset.univ.erase a by simp [hab.symm])
  rw [Finset.sum_subtype (p := fun i => i ≠ a ∧ i ≠ b) _
    (by simp [and_comm]) f] at h'
  rw [← h, ← h']
  ac_rfl
theorem ab1Z
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (dh3 : ι → ℕ) (cFc : κ → ℕ)
    (bD5 : ι) (buy : Bool → κ)
    (same : {i : ι // i ≠ bD5} ≃
      {k : κ // k ≠ buy false ∧ k ≠ buy true})
    (dJC : ∀ i : {i : ι // i ≠ bD5}, dh3 i = cFc (same i))
    (mo : buy false ≠ buy true → ∀ b, 0 < cFc (buy b))
    (aCz : (∑ k, (2 - (cFc k : ℤ))) =
      (∑ i, (2 - (dh3 i : ℤ))) + 2) :
    (∑ k, (cFc k - 1)) < ∑ i, (dh3 i - 1) := by
  classical
  by_cases adJ : buy false = buy true
  · let collapse : {k : κ // k ≠ buy false ∧ k ≠ buy true} ≃
        {k : κ // k ≠ buy false} :=
      Equiv.subtypeEquivRight (fun k => by rw [← adJ]; exact and_self_iff)
    let single := same.trans collapse
    have af9 (i : {i : ι // i ≠ bD5}) :
        dh3 i = cFc (single i) := dJC i
    have hrest := Fintype.sum_equiv single
      (fun i => 2 - (dh3 i : ℤ))
      (fun k => 2 - (cFc k : ℤ)) (fun i => by rw [af9 i])
    rw [gYB _ (buy false),
      gYB _ bD5] at aCz
    have hcount : dh3 bD5 = cFc (buy false) + 2 := by omega
    have bKX := Fintype.sum_equiv single
      (fun i => dh3 i - 1) (fun k => cFc k - 1)
      (fun i => by rw [af9 i])
    rw [gYB _ (buy false),
      gYB _ bD5]
    omega
  · have hrest := Fintype.sum_equiv same
      (fun i => 2 - (dh3 i : ℤ))
      (fun k => 2 - (cFc k : ℤ)) (fun i => by rw [dJC i])
    rw [ruh _ (buy false) (buy true) adJ,
      gYB _ bD5] at aCz
    have hcount : dh3 bD5 =
        cFc (buy false) + cFc (buy true) := by omega
    have bKX := Fintype.sum_equiv same
      (fun i => dh3 i - 1) (fun k => cFc k - 1)
      (fun i => by rw [dJC i])
    rw [ruh _ (buy false) (buy true) adJ,
      gYB _ bD5]
    have hl := mo adJ false
    have hr := mo adJ true
    omega
end PoincareMT.aY
end
section
open Set
open scoped Topology
variable {E X : Type*} [Qf E] [Qk ℝ E]
  [Qb X]
theorem ContinuousOn.aca0
    {S : Set E} {f : E → X} (hf : Qg f S) (hS : Convex ℝ S)
    {b v : E} (hb : b ∈ S) (hv : v ∈ S) {U : Set X}
    (hU : IsOpen U) (hbU : f b ∈ U) :
    ∃ r ∈ Ioo (0 : ℝ) 1, f (AffineMap.lineMap b v r) ∈ U := by
  let c : ℝ → E := AffineMap.lineMap b v
  have hc : Qe c := AffineMap.lineMap_continuous
  have hmap : MapsTo c (Icc 0 1) S :=
    fun _ hr => hS.segment_subset hb hv (lineMap_mem_segment ℝ b v hr)
  have hfc : Qg (f ∘ c) (Icc 0 1) := hf.comp hc.continuousOn hmap
  have dav : (f ∘ c) 0 ∈ U := by
    simpa only [Function.comp_apply, c, AffineMap.lineMap_apply_zero] using hbU
  have hpre : (f ∘ c) ⁻¹' U ∈ 𝓝[Icc 0 1] (0 : ℝ) :=
    (hfc 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (hU.mem_nhds dav)
  obtain ⟨W, hW, aTp, hWU⟩ := mem_nhdsWithin.mp hpre
  have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨r, hrW, hr⟩ := mem_closure_iff.mp hzero W hW aTp
  exact ⟨r, hr, hWU ⟨hrW, hr.1.le, hr.2.le⟩⟩
end
section
open Set unitInterval
namespace Path
theorem acgE
    {X : Type*} [Qb X] {a b c : X}
    (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (nZ : range p ∩ range q ⊆ {b}) :
    Function.Injective (p.trans q) := by
  intro s t hst
  rw [trans_apply, trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h := congrArg Subtype.val (hp hst)
    apply Subtype.ext
    dsimp at h
    linarith
  · have hb : p ⟨2 * s, (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ = b :=
      nZ ⟨⟨_, rfl⟩, ⟨_, hst.symm⟩⟩
    have h := congrArg Subtype.val (hq (hst.symm.trans (hb.trans q.source.symm)))
    dsimp at h
    exfalso
    linarith
  · have hb : q ⟨2 * s - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hs).le, s.2.2⟩⟩ = b :=
      nZ ⟨⟨_, hst.symm⟩, ⟨_, rfl⟩⟩
    have h := congrArg Subtype.val (hq (hb.trans q.source.symm))
    dsimp at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (hq hst)
    apply Subtype.ext
    dsimp at h
    linarith
theorem rv9
    {X : Type*} [Qb X] [T2Space X] {a b c : X}
    (p : Path a b) (q : Path b c)
    (hp : Topology.IsEmbedding p) (hq : Topology.IsEmbedding q)
    (nZ : range p ∩ range q ⊆ {b}) :
    Topology.IsEmbedding (p.trans q) :=
  ((p.trans q).continuous.isClosedEmbedding
    (p.acgE q hp.injective hq.injective nZ)).isEmbedding
theorem ab4y
    {X : Type*} [Qb X] [T2Space X] {a b c d : X}
    (p : Path a b) (q : Path b c) (r : Path c d)
    (hp : Topology.IsEmbedding p) (hq : Topology.IsEmbedding q)
    (hr : Topology.IsEmbedding r)
    (hpq : range p ∩ range q ⊆ {b})
    (hqr : range q ∩ range r ⊆ {c}) (hpr : Disjoint (range p) (range r)) :
    Topology.IsEmbedding ((p.trans q).trans r) := by
  apply (p.trans q).rv9 r
    (p.rv9 q hp hq hpq) hr
  rintro x ⟨hx, hxr⟩
  rw [trans_range] at hx
  rcases hx with hxp | hxq
  · exact False.elim (Set.disjoint_left.mp hpr hxp hxr)
  · exact hqr ⟨hxq, hxr⟩
theorem ab4w
    {X : Type*} [Qb X] {R : Set X} {a b c : X}
    (p : Path a b) (q : Path b c)
    (hp : range p ⊆ frontier R)
    (hq : ∀ t, q t ∈ frontier R → t = 0 ∨ t = 1)
    (hc : c ∉ range p) : range p ∩ range q ⊆ {b} := by
  rintro x ⟨hxp, t, rfl⟩
  rcases hq t (hp hxp) with ht | ht
  · simp [ht]
  · exact False.elim (hc (by simpa [ht] using hxp))
end Path
end
section
open Set
namespace amA
noncomputable def dJB (a t : ℝ) : ℝ := max 0 (min t (2 * t - a))
noncomputable def eiL (a t : ℝ) : ℝ := max t ((t + a) / 2)
theorem absB (a t : ℝ) : 0 ≤ dJB a t := le_max_left _ _
theorem rcG {a t : ℝ} (ht : 0 ≤ t) : dJB a t ≤ t :=
  max_le ht (min_le_left _ _)
theorem absC {a t : ℝ} (ht : 0 ≤ t) : 0 ≤ eiL a t :=
  ht.trans (le_max_left _ _)
theorem absD {a t : ℝ} (ht : 0 ≤ t) : a / 2 ≤ eiL a t := by
  exact (by linarith : a / 2 ≤ (t + a) / 2).trans (le_max_right _ _)
theorem absE {a t : ℝ} (ha : a ≤ 1) (ht : t < 1) :
    eiL a t < 1 := max_lt ht (by linarith)
theorem m0n {a t : ℝ} (ht : 0 ≤ t) (hat : a ≤ t) :
    dJB a t = t := by
  rw [dJB, min_eq_left (by linarith), max_eq_right ht]
theorem m0o {a t : ℝ} (hat : a ≤ t) : eiL a t = t := by
  rw [eiL, max_eq_left (by linarith)]
theorem absF {a t : ℝ} (ht : 0 ≤ t) :
    dJB a (eiL a t) = t := by
  by_cases hat : a ≤ t
  · rw [m0o hat, m0n ht hat]
  · have hta : t ≤ a := le_of_not_ge hat
    rw [eiL, max_eq_right (by linarith), dJB,
      min_eq_right (by linarith), max_eq_right (by linarith)]
    ring
theorem absG {a t : ℝ} (ht : 0 ≤ t) (hat : a / 2 ≤ t) :
    eiL a (dJB a t) = t := by
  by_cases hat' : a ≤ t
  · rw [m0n ht hat', m0o hat']
  · have hta : t ≤ a := le_of_not_ge hat'
    rw [dJB, min_eq_right (by linarith), max_eq_right (by linarith),
      eiL, max_eq_right (by linarith)]
    ring
theorem abqR {a : ℝ} (ha : 0 ≤ a) : dJB a (a / 2) = 0 := by
  simp only [dJB, show 2 * (a / 2) - a = 0 by ring,
    min_eq_right (by linarith : (0 : ℝ) ≤ a / 2), max_self]
variable {B : Type*} [Qb B]
def ga0 (height : B → ℝ) : Set (B × Ico (0 : ℝ) 1) :=
  {z | height z.1 / 2 ≤ (z.2 : ℝ)}
private theorem absH (height : B → ℝ) (hc : Qe height) :
    Qe (fun z : B × Ico (0 : ℝ) 1 => dJB (height z.1) z.2) := by
  have ht : Qe (fun z : B × Ico (0 : ℝ) 1 => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_const.max (ht.min ((continuous_const.mul ht).sub
    (hc.comp continuous_fst)))
private theorem absI (height : B → ℝ) (hc : Qe height) :
    Qe (fun z : B × Ico (0 : ℝ) 1 => eiL (height z.1) z.2) := by
  have ht : Qe (fun z : B × Ico (0 : ℝ) 1 => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact ht.max ((ht.add (hc.comp continuous_fst)).div_const 2)
noncomputable def iVN (height : B → ℝ) (hc : Qe height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1) :
    ga0 height ≃ₜ B × Ico (0 : ℝ) 1 where
  toFun z := (z.val.1, ⟨dJB (height z.val.1) z.val.2,
    absB _ _, (rcG z.val.2.property.1).trans_lt
      z.val.2.property.2⟩)
  invFun z := ⟨(z.1, ⟨eiL (height z.1) z.2, absC z.2.property.1,
    absE (hbounds z.1).2 z.2.property.2⟩),
    absD z.2.property.1⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext (absG z.val.2.property.1 z.property)
  right_inv z := by
    apply Prod.ext
    · rfl
    · exact Subtype.ext (absF z.2.property.1)
  continuous_toFun := by
    apply Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
    apply Continuous.subtype_mk
    exact (absH height hc).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_fst
    apply Continuous.subtype_mk
    exact absI height hc
theorem rcH (height : B → ℝ) (hc : Qe height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1)
    (z : ga0 height) (hz : height z.val.1 ≤ (z.val.2 : ℝ)) :
    iVN height hc hbounds z = z.val := by
  apply Prod.ext
  · rfl
  · exact Subtype.ext (m0n z.val.2.property.1 hz)
theorem abqS (height : B → ℝ) (hc : Qe height)
    (hbounds : ∀ b, height b ∈ Icc (0 : ℝ) 1)
    (z : B × Ico (0 : ℝ) 1) (hz : height z.1 ≤ (z.2 : ℝ)) :
    ((iVN height hc hbounds).symm z).val = z := by
  apply Prod.ext
  · rfl
  · exact Subtype.ext (m0o hz)
end amA
end
section
open Set
namespace amA
variable {X P : Type*} [Qb X] [Qb P]
noncomputable def gWk
    (e : Qc X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0) :
    ↥((Subtype.val : S → X) ⁻¹' e.source) ≃ₜ
      ↥((fun p : P => (p, (0 : ℝ))) ⁻¹' e.target) := by
  let W := (Subtype.val : S → X) ⁻¹' e.source
  let T := (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target
  have hzero (z : W) : (e (z.val : X)).2 = 0 :=
    (hpair _ z.property).mp z.val.property
  have jU (z : W) : ((e (z.val : X)).1, (0 : ℝ)) = e (z.val : X) :=
    Prod.ext rfl (hzero z).symm
  have hinv (p : T) : e.symm (p.val, 0) ∈ S := by
    apply (hpair _ (e.map_target p.property)).mpr
    rw [e.right_inv p.property]
  refine
    { toFun := fun z => ⟨(e (z.val : X)).1, by
        change ((e (z.val : X)).1, (0 : ℝ)) ∈ e.target
        rw [jU z]
        exact e.map_source z.property⟩
      invFun := fun p => ⟨⟨e.symm (p.val, 0), hinv p⟩, e.map_target p.property⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    change e.symm ((e (z.val : X)).1, 0) = (z.val : X)
    rw [jU z]
    exact e.left_inv z.property
  · intro p
    apply Subtype.ext
    exact congrArg Prod.fst (e.right_inv p.property)
  · apply Continuous.subtype_mk
    exact continuous_fst.comp (e.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property))
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact e.symm.continuousOn.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) (fun p => p.property)
theorem absv
    (e : Qc X (P × ℝ)) (S : Set X)
    (hpair : ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0)
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ phi : Qc S P,
      phi.source = (Subtype.val : S → X) ⁻¹' e.source ∧
      phi.target = (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target ∧
      ∀ s ∈ phi.source, phi s = (e (s : X)).1 := by
  let W : TopologicalSpace.Opens S :=
    ⟨(Subtype.val : S → X) ⁻¹' e.source, e.open_source.preimage continuous_subtype_val⟩
  let T : TopologicalSpace.Opens P :=
    ⟨(fun p : P => (p, (0 : ℝ))) ⁻¹' e.target,
      e.open_target.preimage (continuous_id.prodMk continuous_const)⟩
  let f : W ≃ₜ T := gWk e S hpair
  let w0 : W := ⟨x, hx⟩
  let iw := W.openPartialHomeomorphSubtypeCoe ⟨w0⟩
  let it := T.openPartialHomeomorphSubtypeCoe ⟨f w0⟩
  have hiwS : iw.source = univ := rfl
  have hiwT : iw.target = (W : Set S) := W.openPartialHomeomorphSubtypeCoe_target ⟨w0⟩
  have m0k : it.source = univ := rfl
  have m0l : it.target = (T : Set P) := T.openPartialHomeomorphSubtypeCoe_target ⟨f w0⟩
  let phi := iw.symm.trans (f.toOpenPartialHomeomorph.trans it)
  have eNq : phi.source = (Subtype.val : S → X) ⁻¹' e.source := by
    dsimp only [phi]
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, m0k, preimage_univ, inter_univ, hiwT]
    rfl
  have eLV : phi.target = (fun p : P => (p, (0 : ℝ))) ⁻¹' e.target := by
    dsimp only [phi]
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
      Homeomorph.toOpenPartialHomeomorph_target, hiwS, preimage_univ, inter_univ, m0l]
    rfl
  refine ⟨phi, eNq, eLV, ?_⟩
  intro s hs
  let w : W := ⟨s, by
    change s ∈ (Subtype.val : S → X) ⁻¹' e.source
    rw [← eNq]
    exact hs⟩
  have absz : iw.symm s = w := iw.left_inv (x := w) (mem_univ w)
  change (f (iw.symm s) : P) = (e (s : X)).1
  rw [absz]
  rfl
end amA
end
section
open Set Bundle
namespace amA
theorem abty (s : SignTypeˣ) : s * s = 1 := by
  apply Units.ext
  exact mul_inv_cancel₀ s.ne_zero
variable {X : Type*} [Qb X]
noncomputable def rdB (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (c : X → SignTypeˣ) (hc : Qg c (A ∩ B)) :
    FiberBundleCore Bool X SignTypeˣ := by
  classical
  exact
    { baseSet := fun i => cond i B A
      isOpen_baseSet := by
        intro i
        cases i
        · exact hA
        · exact hB
      indexAt := fun x => if x ∈ A then false else true
      mem_baseSet_at := by
        intro x
        split_ifs with hx
        · exact hx
        · have ee3 : x ∈ A ∪ B := by rw [hcover]; exact mem_univ x
          exact ee3.resolve_left hx
      coordChange := fun i j x v => if i = j then v else c x * v
      coordChange_self := fun i _ _ _ => if_pos rfl
      continuousOn_coordChange := by
        intro i j
        cases i <;> cases j
        · exact continuous_snd.continuousOn
        · exact (hc.comp continuous_fst.continuousOn (fun _ h => h.1)).mul
            continuous_snd.continuousOn
        · exact ((hc.mono (by intro x hx; exact ⟨hx.2, hx.1⟩)).comp
            continuous_fst.continuousOn (fun _ h => h.1)).mul continuous_snd.continuousOn
        · exact continuous_snd.continuousOn
      coordChange_comp := by
        intro i j k x _ v
        cases i <;> cases j <;> cases k <;> dsimp <;>
          first | rfl | rw [← mul_assoc, abty, one_mul] }
theorem abtz (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (c : X → SignTypeˣ) (hc : Qg c (A ∩ B)) :
    IsCoveringMap (rdB A B hA hB hcover c hc).proj :=
  FiberBundle.isCoveringMap
theorem abra [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [Nonempty X] (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = univ) (c : X → SignTypeˣ) (hc : Qg c (A ∩ B)) :
    ∃ a0 a1 : X → SignTypeˣ, Qg a0 A ∧ Qg a1 B ∧
      ∀ x ∈ A ∩ B, a1 x = c x * a0 x := by
  let Z := rdB A B hA hB hcover c hc
  let x0 : X := Classical.choice inferInstance
  let e0 : Z.TotalSpace := ⟨x0, (1 : SignTypeˣ)⟩
  obtain ⟨sigma, ⟨_, oO⟩, _⟩ :=
    (abtz A B hA hB hcover c hc).existsUnique_continuousMap_lifts
      (ContinuousMap.id X) x0 e0 rfl
  have hs (x : X) : (sigma x).proj = x := congrFun oO x
  let a0 : X → SignTypeˣ := fun x => (Z.localTriv false (sigma x)).2
  let a1 : X → SignTypeˣ := fun x => (Z.localTriv true (sigma x)).2
  refine ⟨a0, a1, ?_, ?_, ?_⟩
  · have hsource : ∀ x ∈ A, sigma x ∈ (Z.localTriv false).source := by
      intro x hx
      change (sigma x).proj ∈ A
      rwa [hs]
    exact ((Z.localTriv false).continuousOn.comp sigma.continuous.continuousOn hsource).snd
  · have hsource : ∀ x ∈ B, sigma x ∈ (Z.localTriv true).source := by
      intro x hx
      change (sigma x).proj ∈ B
      rwa [hs]
    exact ((Z.localTriv true).continuousOn.comp sigma.continuous.continuousOn hsource).snd
  · intro x hx
    change Z.coordChange (Z.indexAt (sigma x).proj) true (sigma x).proj (sigma x).snd =
      c x * Z.coordChange (Z.indexAt (sigma x).proj) false (sigma x).proj (sigma x).snd
    rw [hs]
    exact (Z.coordChange_comp (Z.indexAt x) false true x
      ⟨⟨Z.mem_baseSet_at x, hx.1⟩, hx.2⟩ (sigma x).snd).symm
end amA
end
section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
namespace Homeomorph
variable {X : Type*} [Qi X] [CompactSpace X]
theorem abqL
    (K : ℕ → Set X) (hclosed : ∀ n, IsClosed (K n)) (aF5 : Antitone K)
    (H : ℕ → X ≃ₜ X)
    (hstep : ∀ n, EqOn (H (n + 1)) (H n) (K n)ᶜ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (cQ : ∀ n x, x ∈ K n → ∀ y, y ∈ K n →
      dist (H n x) (H n y) ≤ ε n) :
    ∃ f : C(X, X),
      TendstoUniformly (fun n x => H n x) f atTop ∧ Function.Surjective f ∧
      (∀ x y, f x = f y ↔ x = y ∨ (x ∈ ⋂ n, K n) ∧ (y ∈ ⋂ n, K n)) ∧
      ∀ x, (∀ n, H n x = x) → f x = x := by
  have abY (n m : ℕ) (hnm : n ≤ m) : EqOn (H m) (H n) (K n)ᶜ := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
        intro x hx
        calc
          H (m + 1) x = H m x := hstep m (fun hxm => hx (aF5 hnm hxm))
          _ = H n x := ih hx
  have himage (n m : ℕ) (hnm : n ≤ m) : H m '' K n = H n '' K n := by
    apply compl_injective
    rw [← (H m).image_compl, ← (H n).image_compl]
    exact image_congr (abY n m hnm)
  have htail (n m : ℕ) (hnm : n ≤ m) (x : X) :
      dist (H n x) (H m x) ≤ ε n := by
    by_cases hx : x ∈ K n
    · have hm : H m x ∈ H n '' K n := by
        rw [← himage n m hnm]
        exact mem_image_of_mem (H m) hx
      obtain ⟨y, hy, he⟩ := hm
      rw [← he]
      exact cQ n x hx y hy
    · rw [abY n m hnm hx, dist_self]
      exact hε n
  let F : ℕ → X →ᵇ X := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨H n, (H n).continuous⟩
  have hF : CauchySeq F := by
    apply cauchySeq_of_le_tendsto_0' ε _ hε0
    intro n m hnm
    exact (BoundedContinuousFunction.dist_le (hε n)).mpr (htail n m hnm)
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hF
  have huniform : TendstoUniformly (fun n x => H n x) f atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hf
  have hpoint (x : X) : Tendsto (fun n => H n x) atTop (𝓝 (f x)) :=
    huniform.tendsto_at x
  have nT (x : X) (hx : ∀ n, H n x = x) : f x = x := by
    exact tendsto_nhds_unique (hpoint x)
      (tendsto_const_nhds.congr (fun n => (hx n).symm))
  have hvalue (n : ℕ) (x : X) (hx : x ∉ K n) : f x = H n x := by
    apply tendsto_nhds_unique (hpoint x)
    apply tendsto_const_nhds.congr'
    exact eventually_atTop.mpr ⟨n, fun m hnm => (abY n m hnm hx).symm⟩
  have hmem (n : ℕ) (x : X) (hx : x ∈ ⋂ j, K j) : f x ∈ H n '' K n := by
    apply ((hclosed n).isCompact.image (H n).continuous).isClosed.mem_of_tendsto (hpoint x)
    refine eventually_atTop.mpr ⟨n, fun m hnm => ?_⟩
    rw [← himage n m hnm]
    exact mem_image_of_mem (H m) (mem_iInter.mp hx n)
  have aDB (x y : X) (hx : x ∉ ⋂ n, K n) (hy : y ∈ ⋂ n, K n) :
      f x ≠ f y := by
    obtain ⟨n, hn⟩ : ∃ n, x ∉ K n := by
      simpa only [mem_iInter, not_forall] using hx
    intro he
    have aIa : H n x ∈ H n '' K n := by
      rw [← hvalue n x hn, he]
      exact hmem n y hy
    obtain ⟨z, hz, hzx⟩ := aIa
    exact hn ((H n).injective hzx ▸ hz)
  have hsurj : Function.Surjective f := by
    intro y
    by_contra hy
    have mZR : y ∉ range f := by simpa only [mem_range] using hy
    have abqM : IsClosed (range f) := (isCompact_range f.continuous).isClosed
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp abqM.isOpen_compl y mZR
    obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp huniform) r hr).exists
    obtain ⟨x, hx⟩ := (H n).surjective y
    have dWU : f x ∈ ball y r := by
      rw [mem_ball, ← hx]
      exact hn x
    exact (hball dWU) (mem_range_self x)
  refine ⟨f.toContinuousMap, huniform, hsurj, ?_, nT⟩
  intro x y
  constructor
  · intro he
    by_cases hx : x ∈ ⋂ n, K n
    · by_cases hy : y ∈ ⋂ n, K n
      · exact Or.inr ⟨hx, hy⟩
      · exact False.elim (aDB y x hy hx he.symm)
    · by_cases hy : y ∈ ⋂ n, K n
      · exact False.elim (aDB x y hx hy he)
      · obtain ⟨n, hn⟩ : ∃ n, x ∉ K n := by
          simpa only [mem_iInter, not_forall] using hx
        obtain ⟨m, hm⟩ : ∃ m, y ∉ K m := by
          simpa only [mem_iInter, not_forall] using hy
        have hxn : x ∉ K (max n m) := fun h => hn (aF5 (le_max_left n m) h)
        have hym : y ∉ K (max n m) := fun h => hm (aF5 (le_max_right n m) h)
        exact Or.inl ((H (max n m)).injective
          ((hvalue (max n m) x hxn).symm.trans (he.trans (hvalue (max n m) y hym))))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · apply eq_of_dist_eq_zero
      apply le_antisymm _ dist_nonneg
      exact le_of_tendsto_of_tendsto ((hpoint x).dist (hpoint y)) hε0
        (Eventually.of_forall (fun n => cQ n x (mem_iInter.mp hx n)
          y (mem_iInter.mp hy n)))
end Homeomorph
end
section
open Set Filter
open scoped Topology
namespace OpenPartialHomeomorph
variable {X : Type*} [Qb X]
theorem abq3 (e : Qc X X)
    {A C T : Set X} (hsource : e.source = Aᶜ) (htarget : e.target = T \ A)
    (hC : IsClosed C) (hAC : A ⊆ interior C) (hCT : C ⊆ T)
    (hfix : EqOn e id (C \ A)) :
    ∃ H : Qc X X, H.source = univ ∧ H.target = T ∧
      EqOn H id C ∧ EqOn H e Cᶜ := by
  classical
  have hCA : ∀ x ∈ frontier C, x ∉ A := by
    intro x hx hxA
    exact hx.2 (hAC hxA)
  have himage : e.IsImage C C := by
    intro x hx
    have hxA : x ∈ Aᶜ := by simpa only [hsource] using hx
    constructor
    · intro gV7
      have ga2 : e x ∉ A := (htarget ▸ e.map_source hx).2
      have iLX : e (e x) = e x := hfix ⟨gV7, ga2⟩
      have mZX : x = e x := e.injOn hx (hsource.symm ▸ ga2) iLX.symm
      exact mZX.symm ▸ gV7
    · intro hxC
      simpa only [hfix ⟨hxC, hxA⟩, id_eq] using hxC
  have cW : (OpenPartialHomeomorph.refl X).source ∩ frontier C =
      e.source ∩ frontier C := by
    change univ ∩ frontier C = e.source ∩ frontier C
    rw [univ_inter, hsource]
    ext x
    exact ⟨fun hx => ⟨hCA x hx, hx⟩, fun hx => hx.2⟩
  have dYA : EqOn (OpenPartialHomeomorph.refl X) e
      ((OpenPartialHomeomorph.refl X).source ∩ frontier C) := by
    intro x hx
    exact (hfix ⟨hC.frontier_subset hx.2, hCA x hx.2⟩).symm
  let H := (OpenPartialHomeomorph.refl X).piecewise e C C
    (fun _ _ => Iff.rfl) himage cW dYA
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · change C.ite univ e.source = univ
    rw [hsource]
    ext x
    by_cases hx : x ∈ C
    · simp [Set.ite, hx]
    · have hxA : x ∉ A := fun h => hx (interior_subset (hAC h))
      simp [Set.ite, hx, hxA]
  · change C.ite univ e.target = T
    rw [htarget]
    ext x
    by_cases hx : x ∈ C
    · simp [Set.ite, hx, hCT hx]
    · have hxA : x ∉ A := fun h => hx (interior_subset (hAC h))
      simp [Set.ite, hx, hxA]
  · intro x hx
    change C.piecewise (OpenPartialHomeomorph.refl X) e x = x
    simp only [piecewise_eq_of_mem C _ _ hx, refl_apply, id_eq]
  · intro x hx
    change C.piecewise (OpenPartialHomeomorph.refl X) e x = e x
    exact piecewise_eq_of_notMem C _ _ hx
variable {Y : Type*} [Qb Y] [RegularSpace Y]
theorem mZY {q : X → Y} (hq : Qe q)
    (c : Y) {V : Set Y} (hV : IsOpen V) (hc : c ∈ V) :
    ∃ C : Set X, IsClosed C ∧ q ⁻¹' {c} ⊆ interior C ∧ C ⊆ q ⁻¹' V := by
  obtain ⟨D, hDn, hD, hDV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hc)
  refine ⟨q ⁻¹' D, hD.preimage hq, ?_, preimage_mono hDV⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  apply hq.continuousAt.preimage_mem_nhds
  change q x = c at hx
  rw [hx]
  exact hDn
end OpenPartialHomeomorph
end
section
open Set
namespace OpenPartialHomeomorph
variable {X : Type*} [Qb X]
theorem abq2 (e : Qc X X)
    {U A C T : Set X} (hU : IsOpen U)
    (hsource : e.source = U \ A) (htarget : e.target = T \ A)
    (hC : IsClosed C) (hAC : A ⊆ interior C) (hCU : C ⊆ U) (hCT : C ⊆ T)
    (hfix : EqOn e id (C \ A)) :
    ∃ H : Qc X X, H.source = U ∧ H.target = T ∧
      EqOn H id C ∧ EqOn H e Cᶜ := by
  classical
  have hCA : ∀ x ∈ frontier C, x ∉ A := by
    intro x hx hxA
    exact hx.2 (hAC hxA)
  have himage : e.IsImage C C := by
    intro x hx
    have hxA : x ∉ A := (hsource ▸ hx).2
    constructor
    · intro gV7
      have ga2 : e x ∉ A := (htarget ▸ e.map_source hx).2
      have h7t : e x ∈ e.source := hsource.symm ▸ ⟨hCU gV7, ga2⟩
      have iLX : e (e x) = e x := hfix ⟨gV7, ga2⟩
      have mZX : x = e x := e.injOn hx h7t iLX.symm
      exact mZX.symm ▸ gV7
    · intro hxC
      simpa only [hfix ⟨hxC, hxA⟩, id_eq] using hxC
  have cW : (ofSet U hU).source ∩ frontier C = e.source ∩ frontier C := by
    change U ∩ frontier C = e.source ∩ frontier C
    rw [hsource]
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, hCA x hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  have dYA : EqOn (ofSet U hU) e ((ofSet U hU).source ∩ frontier C) := by
    intro x hx
    exact (hfix ⟨hC.frontier_subset hx.2, hCA x hx.2⟩).symm
  let H := (ofSet U hU).piecewise e C C
    (fun _ _ => Iff.rfl) himage cW dYA
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · change C.ite U e.source = U
    rw [hsource]
    ext x
    by_cases hx : x ∈ C
    · simp [Set.ite, hx]
    · have hxA : x ∉ A := fun h => hx (interior_subset (hAC h))
      simp [Set.ite, hx, hxA]
  · change C.ite U e.target = T
    rw [htarget]
    ext x
    by_cases hx : x ∈ C
    · simp [Set.ite, hx, hCU hx, hCT hx]
    · have hxA : x ∉ A := fun h => hx (interior_subset (hAC h))
      simp [Set.ite, hx, hxA]
  · intro x hx
    change C.piecewise (ofSet U hU) e x = x
    rw [piecewise_eq_of_mem C _ _ hx]
    rfl
  · intro x hx
    change C.piecewise (ofSet U hU) e x = e x
    exact piecewise_eq_of_notMem C _ _ hx
end OpenPartialHomeomorph
end
section
open Set
namespace amA
variable {X Y ι : Type*} [Qb X]
theorem abqV [Finite ι]
    (S : Set X) (O U : ι → Set X) (g : ι → X → Y)
    (hclosure : ∀ i, closure (U i) ⊆ O i)
    (hlocal : ∀ i j x, x ∈ S → x ∈ O i ∩ O j →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ EqOn (g i) (g j) V) :
    ∃ N : Set X, IsOpen N ∧ S ⊆ N ∧
      ∀ i j, EqOn (g i) (g j) (N ∩ U i ∩ U j) := by
  let bad : ι → ι → Set X := fun i j => U i ∩ U j ∩ {x | g i x ≠ g j x}
  have hnot (i j : ι) (x : X) (hx : x ∈ S) : x ∉ closure (bad i j) := by
    intro hxb
    have hbi : bad i j ⊆ U i := fun _ h => h.1.1
    have hbj : bad i j ⊆ U j := fun _ h => h.1.2
    have hxi : x ∈ O i := hclosure i (closure_mono hbi hxb)
    have hxj : x ∈ O j := hclosure j (closure_mono hbj hxb)
    obtain ⟨V, hV, hxV, hEq⟩ := hlocal i j x hx ⟨hxi, hxj⟩
    obtain ⟨y, hyV, hyb⟩ := mem_closure_iff.mp hxb V hV hxV
    exact hyb.2 (hEq hyV)
  let N := (⋃ i, ⋃ j, closure (bad i j))ᶜ
  have hN : IsOpen N :=
    (isClosed_iUnion_of_finite (fun i : ι =>
      isClosed_iUnion_of_finite (fun j : ι =>
        isClosed_closure (s := bad i j)))).isOpen_compl
  refine ⟨N, hN, ?_, ?_⟩
  · intro x hx hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    exact hnot i j x hx hj
  · intro i j x hx
    by_contra hne
    have hxb : x ∈ bad i j := ⟨⟨hx.1.2, hx.2⟩, hne⟩
    exact hx.1.1 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, subset_closure hxb⟩⟩)
theorem abqW [T1Space X] [NormalSpace X]
    {S : Set X} (hS : Qd S) (O : ι → Set X) (hO : ∀ i, IsOpen (O i))
    (a : S → ι) (ha : ∀ x : S, (x : X) ∈ O (a x)) :
    ∃ (U : S → Set X) (t : Finset S),
      (∀ x, IsOpen (U x) ∧ (x : X) ∈ U x ∧ closure (U x) ⊆ O (a x)) ∧
      S ⊆ ⋃ x ∈ t, U x := by
  classical
  have haux (x : S) : ∃ U : Set X,
      IsOpen U ∧ (x : X) ∈ U ∧ closure U ⊆ O (a x) := by
    obtain ⟨U, hU, hxU, hcl⟩ := normal_exists_closure_subset
      (isClosed_singleton (x := (x : X))) (hO (a x)) (singleton_subset_iff.mpr (ha x))
    exact ⟨U, hU, hxU (mem_singleton _), hcl⟩
  choose U hU hxU hcl using haux
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU (fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  exact ⟨U, t, fun x => ⟨hU x, hxU x, hcl x⟩, ht⟩
end amA
end
section
open Set Metric SignType
namespace amA
variable {P Q R : Type*} [Qb P] [Qb Q]
  [Qb R]
def bwU (e : Qc (P × ℝ) (Q × ℝ))
    (p : P) (s : SignType) : Prop :=
  s ≠ 0 ∧ ∃ U : Set (P × ℝ), IsOpen U ∧ (p, (0 : ℝ)) ∈ U ∧
    U ⊆ e.source ∧ ∀ z ∈ U, sign (e z).2 = s * sign z.2
namespace bwU
variable {e : Qc (P × ℝ) (Q × ℝ)} {p : P} {s : SignType}
theorem abqN (h : bwU e p s) : (e (p, (0 : ℝ))).2 = 0 := by
  obtain ⟨_, U, _, hp, _, hsign⟩ := h
  apply sign_eq_zero_iff.mp
  simpa only [sign_zero, mul_zero] using hsign (p, 0) hp
theorem exists_open (h : bwU e p s) :
    ∃ W : Set P, IsOpen W ∧ p ∈ W ∧ ∀ q ∈ W, bwU e q s := by
  obtain ⟨hs, U, hU, hp, hUs, hsign⟩ := h
  refine ⟨(fun q : P => (q, (0 : ℝ))) ⁻¹' U,
    hU.preimage (continuous_id.prodMk continuous_const), hp, ?_⟩
  intro q hq
  exact ⟨hs, U, hU, hq, hUs, hsign⟩
theorem trans {f : Qc (Q × ℝ) (R × ℝ)} {t : SignType}
    (he : bwU e p s) (hf : bwU f (e (p, 0)).1 t) :
    bwU (e.trans f) p (t * s) := by
  have hbase : ((e (p, (0 : ℝ))).1, (0 : ℝ)) = e (p, 0) := by
    apply Prod.ext
    · rfl
    · exact he.abqN.symm
  obtain ⟨hs, U, hU, hp, hUs, iVM⟩ := he
  obtain ⟨ht, V, hV, hq, hVs, gV5⟩ := hf
  refine ⟨mul_ne_zero ht hs, U ∩ e ⁻¹' V,
    (e.continuousOn.mono hUs).isOpen_inter_preimage hU hV,
    ⟨hp, ?_⟩, ?_, ?_⟩
  · change e (p, 0) ∈ V
    rwa [← hbase]
  · intro z hz
    exact ⟨hUs hz.1, hVs hz.2⟩
  · intro z hz
    change sign (f (e z)).2 = (t * s) * sign z.2
    rw [gV5 (e z) hz.2, iVM z hz.1, mul_assoc]
end bwU
theorem bwU.unique {e : Qc (P × ℝ) (Q × ℝ)}
    {p : P} {s t : SignType} (hs : bwU e p s) (ht : bwU e p t) :
    s = t := by
  obtain ⟨_, U, hU, hpU, _, iVM⟩ := hs
  obtain ⟨_, V, hV, hpV, _, gV5⟩ := ht
  have hopen : IsOpen ((fun a : ℝ => (p, a)) ⁻¹' (U ∩ V)) :=
    (hU.inter hV).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hpU, hpV⟩
  have hr2 : 0 < r / 2 := by positivity
  have hpoint : (p, r / 2) ∈ U ∩ V := by
    apply hball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2]
    linarith
  have hs' := iVM (p, r / 2) hpoint.1
  have ht' := gV5 (p, r / 2) hpoint.2
  rw [sign_pos hr2, mul_one] at hs' ht'
  exact hs'.symm.trans ht'
end amA
end
section
open Set Metric Filter
open scoped Topology OnePoint
namespace cxa
noncomputable def cML (t : ℝ) : ℝ := (1 + t) / (1 - t)
theorem abqD {t : ℝ} (ht : -1 ≤ t) (ht' : t < 1) :
    0 ≤ cML t :=
  div_nonneg (by linarith) (sub_pos.mpr ht').le
variable {E : Type*} [Qf E] [Qk ℝ E]
noncomputable def bux (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1) :
    OnePoint E :=
  if (z.2 : ℝ) = 1 then ∞ else ((cML z.2) • (z.1 : E) : E)
theorem klC (z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1)
    (hz : (z.2 : ℝ) < 1) :
    ‖(cML z.2) • (z.1 : E)‖ = cML z.2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (abqD z.2.property.1 hz),
    mem_sphere_zero_iff_norm.mp z.1.property, mul_one]
theorem abqE :
    Qe (bux : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 → OnePoint E) := by
  have ht : Qe (fun z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hu : Qe (fun z : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 => (z.1 : E)) :=
    continuous_subtype_val.comp continuous_fst
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : (z.2 : ℝ) = 1
  · change Tendsto bux (𝓝 z) (𝓝 (bux z))
    rw [show bux z = ∞ by simp only [bux, hz, if_true]]
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro K hK
    obtain ⟨R, hR, hKR⟩ := hK.2.isBounded.subset_ball_lt 0 (0 : E)
    have hRp : 0 < R + 1 := by linarith
    have ha : (R - 1) / (R + 1) < (1 : ℝ) :=
      (div_lt_iff₀ hRp).mpr (by linarith)
    have hn : ∀ᶠ w : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 in 𝓝 z,
        (R - 1) / (R + 1) < (w.2 : ℝ) :=
      (isOpen_lt continuous_const ht).mem_nhds (by
        change (R - 1) / (R + 1) < (z.2 : ℝ)
        rw [hz]
        exact ha)
    filter_upwards [hn] with w hw
    by_cases exw : (w.2 : ℝ) = 1
    · exact Or.inr (by simp only [bux, exw, if_true, mem_singleton_iff])
    · have hwt : (w.2 : ℝ) < 1 := lt_of_le_of_ne w.2.property.2 exw
      have abo : R < cML w.2 := by
        apply (lt_div_iff₀ (sub_pos.mpr hwt)).mpr
        have hmul := (div_lt_iff₀ hRp).mp hw
        nlinarith
      refine Or.inl ⟨(cML w.2) • (w.1 : E), ?_, ?_⟩
      · intro hm
        have cQ := mem_ball_zero_iff.mp (hKR hm)
        rw [klC w hwt] at cQ
        exact lt_asymm abo cQ
      · simp only [bux, exw, if_false]
  · have hden : (1 : ℝ) - (z.2 : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hr : ContinuousAt
        (fun w : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 => cML w.2) z :=
      (continuous_const.add ht).continuousAt.div (continuous_const.sub ht).continuousAt hden
    have hf : ContinuousAt
        (fun w : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 =>
          (((cML w.2) • (w.1 : E) : E) : OnePoint E)) z :=
      OnePoint.continuous_coe.continuousAt.comp (hr.smul hu.continuousAt)
    apply hf.congr_of_eventuallyEq
    have hn : ∀ᶠ w : sphere (0 : E) 1 × Icc (-1 : ℝ) 1 in 𝓝 z, (w.2 : ℝ) ≠ 1 :=
      ((isOpen_ne : IsOpen {t : ℝ | t ≠ 1}).preimage ht).mem_nhds hz
    filter_upwards [hn] with w hw
    simp only [bux, hw, if_false]
end cxa
end
section
open Set
namespace Function
variable {X : Type*}
theorem rdm (g : X → X)
    {A D : Set X} (hAD : A ⊆ D)
    (abD : ∀ x y, g x = g y ↔ x = y ∨ (x ∈ A ∧ y ∈ A))
    (hfix : EqOn g id Dᶜ) : ∀ x, g x ∈ D ↔ x ∈ D := by
  classical
  intro x
  constructor
  · intro hgx
    by_contra hx
    have he : g x = x := hfix hx
    exact hx (he ▸ hgx)
  · intro hx
    by_contra hgx
    have he : g (g x) = g x := hfix hgx
    rcases (abD x (g x)).mp he.symm with hxx | ⟨_, hA⟩
    · exact hgx (hxx ▸ hx)
    · exact hgx (hAD hA)
end Function
end
section
open Set Metric
namespace NormedSpace
variable {E : Type*} [Qf E] [Qk ℝ E]
noncomputable def cWs (d : ℝ) (x : E) : E :=
  (d / (1 + (d - 1) * ‖x‖)) • x
omit [Qk ℝ E] in
theorem iV5 {d : ℝ} (hd : 0 < d)
    {x : E} (hx : ‖x‖ ≤ 1) : 0 < 1 + (d - 1) * ‖x‖ := by
  by_cases hx0 : ‖x‖ = 0
  · simp only [hx0, mul_zero, add_zero, zero_lt_one]
  · have hp := mul_pos hd (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0))
    nlinarith
theorem m0u {d : ℝ} (hd : 0 < d)
    {x : E} (hx : ‖x‖ ≤ 1) :
    ‖cWs d x‖ = (d / (1 + (d - 1) * ‖x‖)) * ‖x‖ := by
  rw [cWs, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hd (iV5 hd hx))]
theorem rdr {d : ℝ} (hd : 0 < d)
    {x : E} (hx : ‖x‖ ≤ 1) : ‖cWs d x‖ ≤ 1 := by
  rw [m0u hd hx, div_mul_eq_mul_div,
    div_le_iff₀ (iV5 hd hx)]
  nlinarith
theorem abtp {d : ℝ} (hd : 0 < d)
    {x : E} (hx : ‖x‖ = 1) : cWs d x = x := by
  simp [cWs, hx, hd.ne']
theorem rds {d : ℝ} (hd : 0 < d)
    {x : E} (hx : ‖x‖ ≤ 1) :
    cWs d⁻¹ (cWs d x) = x := by
  have hden := (iV5 hd hx).ne'
  have he : 1 + (d⁻¹ - 1) * ‖cWs d x‖ =
      (1 + (d - 1) * ‖x‖)⁻¹ := by
    rw [m0u hd hx]
    field_simp [hden, hd.ne']
    ring
  rw [cWs, he, cWs, smul_smul]
  have hc : d⁻¹ / (1 + (d - 1) * ‖x‖)⁻¹ *
      (d / (1 + (d - 1) * ‖x‖)) = 1 := by
    field_simp [hden, hd.ne']
  rw [hc, one_smul]
theorem rdt {d : ℝ} (hd : 0 < d) :
    Qg (cWs d : E → E) (closedBall 0 1) := by
  apply ContinuousOn.smul _ continuousOn_id
  apply ContinuousOn.div continuousOn_const
    (continuousOn_const.add (continuousOn_const.mul continuous_norm.continuousOn))
  intro x hx
  exact (iV5 hd (mem_closedBall_zero_iff.mp hx)).ne'
theorem abtq {r d η : ℝ} (hr : r < 1)
    (hd : 0 < d) (hη : 0 < η)
    (hdη : d ≤ η * (1 - r) / 2) {x : E} (hx : ‖x‖ ≤ r) :
    ‖cWs d x‖ < η := by
  have hx1 : ‖x‖ ≤ 1 := hx.trans hr.le
  have hden := iV5 hd hx1
  have abtr : 1 - r ≤ 1 + (d - 1) * ‖x‖ := by
    have hp := mul_nonneg hd.le (norm_nonneg x)
    nlinarith
  have hn : d * ‖x‖ ≤ d := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hx1 hd.le
  rw [m0u hd hx1, div_mul_eq_mul_div, div_lt_iff₀ hden]
  have hpos : 0 < η * (1 - r) := mul_pos hη (sub_pos.mpr hr)
  have hmul := mul_le_mul_of_nonneg_left abtr hη.le
  linarith
end NormedSpace
namespace Homeomorph
variable {E : Type*} [Qf E] [Qk ℝ E]
noncomputable def cWs (d : ℝ) (hd : 0 < d) :
    closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 where
  toFun x := ⟨NormedSpace.cWs d x,
    mem_closedBall_zero_iff.mpr (NormedSpace.rdr hd
      (mem_closedBall_zero_iff.mp x.property))⟩
  invFun x := ⟨NormedSpace.cWs d⁻¹ x,
    mem_closedBall_zero_iff.mpr (NormedSpace.rdr
      (inv_pos.mpr hd) (mem_closedBall_zero_iff.mp x.property))⟩
  left_inv x := Subtype.ext (NormedSpace.rds hd
    (mem_closedBall_zero_iff.mp x.property))
  right_inv x := Subtype.ext (by
    simpa only [inv_inv] using NormedSpace.rds (inv_pos.mpr hd)
      (mem_closedBall_zero_iff.mp x.property))
  continuous_toFun := (NormedSpace.rdt hd).domRestrict.codRestrict _
  continuous_invFun :=
    (NormedSpace.rdt (inv_pos.mpr hd)).domRestrict.codRestrict _
theorem abts (d : ℝ) (hd : 0 < d)
    (x : closedBall (0 : E) 1) (hx : (x : E) ∈ sphere 0 1) :
    cWs d hd x = x := by
  apply Subtype.ext
  exact NormedSpace.abtp hd
    (mem_sphere_zero_iff_norm.mp hx)
theorem abqZ {r η : ℝ} (hr : r < 1) (hη : 0 < η) :
    ∃ h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1,
      (∀ x : closedBall (0 : E) 1, (x : E) ∈ sphere 0 1 → h x = x) ∧
      ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ ≤ r → ‖(h x : E)‖ < η := by
  let d := min (1 / 2 : ℝ) (η * (1 - r) / 2)
  have hd : 0 < d := lt_min (by norm_num)
    (div_pos (mul_pos hη (sub_pos.mpr hr)) (by norm_num))
  refine ⟨cWs d hd, abts d hd, ?_⟩
  intro x hx
  exact NormedSpace.abtq hr hd hη (min_le_right _ _) hx
end Homeomorph
end
section
open Set
namespace amA
variable {X : Type*} [Qb X] {S U V : Set X}
theorem mZZ (hdis : Disjoint U V) (hunion : U ∪ V = Sᶜ)
    (cW : frontier U = S) : closure U = Vᶜ := by
  rw [closure_eq_self_union_frontier, cW]
  ext x
  constructor
  · rintro (hxU | hxS) hxV
    · exact Set.disjoint_left.mp hdis hxU hxV
    · exact (hunion.subset (Or.inr hxV)) hxS
  · intro hxV
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl ((hunion.symm.subset hxS).resolve_right hxV)
theorem abtu (hdis : Disjoint U V) (hunion : U ∪ V = Sᶜ)
    (a6F : frontier U = S) (a80 : frontier V = S) : interior (closure U) = U := by
  have hUV : closure U = Vᶜ := mZZ hdis hunion a6F
  have hVU : closure V = Uᶜ :=
    mZZ hdis.symm ((union_comm V U).trans hunion) a80
  rw [hUV, interior_compl, hVU, compl_compl]
theorem rdy (hU : IsOpen U) (hdis : Disjoint U V)
    (hunion : U ∪ V = Sᶜ) (a6F : frontier U = S) (a80 : frontier V = S) :
    frontier (closure U) = S := by
  calc
    frontier (closure U) = closure U \ U := by
      rw [frontier, closure_closure, abtu hdis hunion a6F a80]
    _ = frontier U := by rw [frontier, hU.interior_eq]
    _ = S := a6F
end amA
end
section
open Set Metric
namespace Homeomorph
variable {X : Type*} [Qb X]
theorem rdb
    (e : X ≃ₜ sphere (0 : Qa ℝ (Fin 4)) 1) (p : X) :
    ∃ C : Qc X (Fin 3 → ℝ),
      C.source = {p}ᶜ ∧ C.target = univ := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := Fin 3 → ℝ) (by simp)
  let S := stereographic' 3 (e p)
  let C := e.transOpenPartialHomeomorph (S.transHomeomorph L.toHomeomorph)
  refine ⟨C, ?_, ?_⟩
  · change e ⁻¹' S.source = {p}ᶜ
    rw [stereographic'_source]
    ext x
    change (e x ≠ e p) ↔ x ≠ p
    exact not_congr e.injective.eq_iff
  · change L.toHomeomorph.symm ⁻¹' S.target = univ
    rw [stereographic'_target, preimage_univ]
end Homeomorph
end
section
open Set
namespace amA
variable {X : Type*} [Qb X] {S C : Set X}
theorem rde {x : X} (hx : x ∈ Sᶜ) :
    ∃ F : Set X, IsClosed F ∧ connectedComponentIn Sᶜ x = F ∩ Sᶜ := by
  obtain ⟨F, hF, hrep⟩ :=
    (isClosed_connectedComponent (x := (⟨x, hx⟩ : ↥(Sᶜ)))).image_val
  exact ⟨F, hF, (connectedComponentIn_eq_image hx).trans hrep⟩
theorem abrf [PreconnectedSpace X]
    [LocallyConnectedSpace X] (hS : IsClosed S) (hne : S.Nonempty)
    (hC : IsOpen C) (hSC : S ⊆ C) {x : X} (hx : x ∈ Sᶜ) :
    (connectedComponentIn Sᶜ x ∩ C).Nonempty := by
  classical
  by_contra aso
  have hout {y : X} (hy : y ∈ connectedComponentIn Sᶜ x) : y ∉ C :=
    fun hyC => aso ⟨y, hy, hyC⟩
  obtain ⟨F, hF, hrep⟩ := rde hx
  have heq : connectedComponentIn Sᶜ x = F ∩ Cᶜ := by
    ext y
    constructor
    · intro hy
      exact ⟨(hrep.subset hy).1, hout hy⟩
    · intro hy
      exact hrep.symm.subset ⟨hy.1, fun hyS => hy.2 (hSC hyS)⟩
  have hclosed : IsClosed (connectedComponentIn Sᶜ x) :=
    heq.symm ▸ hF.inter hC.isClosed_compl
  have hopen : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
  have hall : connectedComponentIn Sᶜ x = univ :=
    (show IsClopen (connectedComponentIn Sᶜ x) from ⟨hclosed, hopen⟩).eq_univ
      ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨s, hs⟩ := hne
  have hsD : s ∈ connectedComponentIn Sᶜ x := hall.symm ▸ mem_univ s
  exact (connectedComponentIn_subset Sᶜ x hsD) hs
theorem rcV [LocallyConnectedSpace X]
    (hS : IsClosed S) {x : X} (hx : x ∈ Sᶜ) :
    frontier (connectedComponentIn Sᶜ x) ⊆ S := by
  obtain ⟨F, hF, hrep⟩ := rde hx
  have hopen : IsOpen (connectedComponentIn Sᶜ x) := hS.isOpen_compl.connectedComponentIn
  intro y hy
  by_contra hyS
  rw [frontier, hopen.interior_eq] at hy
  have hDF : connectedComponentIn Sᶜ x ⊆ F := fun _ h => (hrep.subset h).1
  have hyF : y ∈ F := closure_minimal hDF hF hy.1
  exact hy.2 (hrep.symm.subset ⟨hyF, hyS⟩)
end amA
end
section
open Set
namespace ContinuousMap
variable {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
theorem absq (g : C(X, Y)) {Q U : Set X}
    (hQ : Qd Q) (hU : IsOpen U) (hUQ : U ⊆ interior Q)
    (hsat : g ⁻¹' (g '' U) = U) (himage : IsOpen (g '' interior Q)) :
    IsOpen (g '' U) := by
  have he : g '' U = (g '' interior Q) \ (g '' (Q \ U)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, hUQ hx, rfl⟩, ?_⟩
      rintro ⟨z, hz, he⟩
      apply hz.2
      have hm : z ∈ g ⁻¹' (g '' U) := ⟨x, hx, he.symm⟩
      rwa [hsat] at hm
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      have hxU : x ∈ U := by
        by_contra h
        exact hn ⟨x, ⟨interior_subset hx, h⟩, rfl⟩
      exact ⟨x, hxU, rfl⟩
  rw [he]
  exact IsOpen.sdiff himage ((hQ.diff hU).image g.continuous).isClosed
end ContinuousMap
end
section
open Set Topology
namespace Topology.IsQuotientMap
variable {X Y : Type*} [Qb X] [Qb Y]
theorem absp {q : X → Y} (hq : IsQuotientMap q)
    {T : Set Y} (hT : IsOpen T) (hinj : InjOn q (q ⁻¹' T)) :
    ∃ R : (q ⁻¹' T) ≃ₜ T, ∀ x, (R x : Y) = q x := by
  let r := T.restrictPreimage q
  have hqr : IsQuotientMap r := hq.restrictPreimage_isOpen hT
  have hir : Function.Injective r := by
    intro x y h
    exact Subtype.ext (hinj x.property y.property (congrArg Subtype.val h))
  have hr : IsHomeomorph r := isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hqr, hir⟩
  exact ⟨hr.homeomorph r, fun _ => rfl⟩
theorem rdf {q : X → Y} (hq : IsQuotientMap q)
    {U : Set X} (hU : IsOpen U) (hsat : q ⁻¹' (q '' U) = U) :
    IsOpen (q '' U) := by
  apply hq.isOpen_preimage.mp
  rwa [hsat]
end Topology.IsQuotientMap
namespace ContinuousMap
end ContinuousMap
end
section
open Set
namespace PoincareMT.aY.Smoothing
def a0f (n : ℕ) (theta : ℝ) : Set (Fin (n + 3) → ℝ) :=
  {w | (∀ i, w i ∈ Ioo (0 : ℝ) Real.pi) ∧
    (∑ i, w i) = 2 * Real.pi ∧ w 0 = theta}
theorem abTz (n : ℕ) (theta : ℝ) :
    Convex ℝ (a0f n theta) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact (convex_Ioo (0 : ℝ) Real.pi) (hx.1 i) (hy.1 i) ha hb hab
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2.1, hy.2.1, ← add_mul, hab, one_mul]
  · change a * x 0 + b * y 0 = theta
    rw [hx.2.2, hy.2.2, ← add_mul, hab, one_mul]
theorem rm0 (n : ℕ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) : (a0f n theta).Nonempty := by
  let r : ℝ := (2 * Real.pi - theta) / (n + 2)
  have hn : (0 : ℝ) < n + 2 := by positivity
  have hr0 : 0 < r := div_pos (by linarith [Real.pi_pos, lX.2]) hn
  have fMg : r < Real.pi := by
    rw [div_lt_iff₀ hn]
    nlinarith [lX.1, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨Fin.cons theta (fun _ : Fin (n + 2) => r), ?_, ?_, by simp⟩
  · intro i
    exact Fin.cases lX (fun _ => ⟨hr0, fMg⟩) i
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
    dsimp only [r]
    field_simp [ne_of_gt hn]
    ring
theorem abTA (n : ℕ) {theta : ℝ}
    (lX : theta ∈ Ioo (0 : ℝ) Real.pi) :
    ContractibleSpace (a0f n theta) :=
  (abTz n theta).contractibleSpace (rm0 n lX)
end PoincareMT.aY.Smoothing
end
section
open Set unitInterval
namespace PoincareMT.aY.afP
section abSD
variable {L : ℝ}
local notation "Q" => AddCircle L
theorem abRY (hL : 0 < L)
    (rho : C(I × Q, Q))
    (hzero : ∀ z : Q, rho (0, z) = z)
    (hone : ∀ z : Q, rho (1, z) = z) :
    ∃ (theta : C(I × ℝ, ℝ)) (m : ℤ),
      (∀ p : I × ℝ, (theta p : Q) = rho (p.1, (p.2 : Q))) ∧
      (∀ t : ℝ, theta (0, t) = t) ∧
      (∀ t : ℝ, theta (1, t) = t + L * (m : ℝ)) ∧
      (∀ (s : I) (t : ℝ), theta (s, t + L) = theta (s, t) + L) ∧
      ∀ t : ℝ, theta (1, t - L * (m : ℝ)) = t := by
  let : Fact (0 < L) := ⟨hL⟩
  let q : C(ℝ, Q) := ⟨fun t => (t : Q), AddCircle.continuous_mk' L⟩
  let H : C(I × ℝ, Q) :=
    ⟨fun p => rho (p.1, (p.2 : Q)),
      rho.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))⟩
  have hH0 (t : ℝ) : H (0, t) = ((ContinuousMap.id ℝ) t : Q) := hzero _
  let cov := AddCircle.isCoveringMap_coe L
  let theta := cov.liftHomotopy H (ContinuousMap.id ℝ) hH0
  have lX (p : I × ℝ) : (theta p : Q) = rho (p.1, (p.2 : Q)) :=
    congrFun (cov.liftHomotopy_lifts H (ContinuousMap.id ℝ) hH0) p
  have aWv (t : ℝ) : theta (0, t) = t :=
    cov.liftHomotopy_zero H (ContinuousMap.id ℝ) hH0 t
  have j6 (t : ℝ) : (theta (1, t) : Q) = (t : Q) :=
    (lX (1, t)).trans (hone _)
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff L).mp
    (by simpa only [AddCircle.coe_zero] using j6 0)
  have hm' : theta (1, 0) = L * (m : ℝ) := by
    rw [zsmul_eq_mul] at hm
    simpa only [mul_comm] using hm.symm
  have a4a (t : ℝ) : theta (1, t) = t + L * (m : ℝ) := by
    have heq := cov.eq_of_comp_eq
      (theta.continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_id.add continuous_const)
      (g₁ := fun u : ℝ => theta (1, u))
      (g₂ := fun u : ℝ => u + L * (m : ℝ))
      (by
        funext u
        change (theta (1, u) : Q) = ((u + L * (m : ℝ) : ℝ) : Q)
        rw [j6, AddCircle.coe_add, ← hm']
        simp only [j6, AddCircle.coe_zero, add_zero])
      0 (by simpa only [zero_add] using hm')
    exact congrFun heq t
  have p8 (s : I) (t : ℝ) : theta (s, t + L) = theta (s, t) + L := by
    have heq := cov.eq_of_comp_eq
      (theta.continuous.comp (continuous_id.prodMk continuous_const))
      ((theta.continuous.comp (continuous_id.prodMk continuous_const)).add
        continuous_const)
      (g₁ := fun a : I => theta (a, t + L))
      (g₂ := fun a : I => theta (a, t) + L)
      (by
        funext a
        change (theta (a, t + L) : Q) = ((theta (a, t) + L : ℝ) : Q)
        simp only [AddCircle.coe_add_period, lX])
      0 (by rw [aWv, aWv])
    exact congrFun heq s
  refine ⟨theta, m, lX, aWv, a4a, p8, ?_⟩
  intro t
  rw [a4a]
  ring
end abSD
end PoincareMT.aY.afP
end
section
open Set Topology
namespace PoincareMT.M38
variable {X : Type*} [Qb X] {B C S : Set X}
theorem f4M
    (hB : IsClosed B) (hS : IsPreconnected S)
    (hdisjoint : Disjoint S (frontier B)) :
    S ⊆ interior B ∨ S ⊆ Bᶜ := by
  apply IsPreconnected.subset_or_subset isOpen_interior hB.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) ?_ hS
  intro x hx
  by_cases hxB : x ∈ B
  · left
    by_contra hxI
    exact Set.disjoint_left.mp hdisjoint hx (hB.frontier_eq ▸ ⟨hxB, hxI⟩)
  · exact Or.inr hxB
theorem qEY
    (hB : IsClosed B) (hC : IsClosed C)
    (dWg : IsPreconnected B) (de3 : IsPreconnected Bᶜ)
    (fq : IsPreconnected (frontier C))
    (hdisjoint : Disjoint (frontier B) (frontier C)) :
    Disjoint B C ∨ B ⊆ C ∨ C ⊆ B ∨ B ∪ C = Set.univ := by
  rcases f4M hB fq hdisjoint.symm with
    lU | abY
  · have kO : Disjoint Bᶜ (frontier C) := by
      apply Set.disjoint_left.mpr
      intro x hx afW
      exact hx (interior_subset (lU afW))
    rcases f4M hC de3 kO with hcover | hsubset
    · right; right; right
      apply Set.eq_univ_of_forall
      intro x
      by_cases hx : x ∈ B
      · exact Or.inl hx
      · exact Or.inr (interior_subset (hcover hx))
    · right; right; left
      intro x hx
      by_contra hxB
      exact hsubset hxB hx
  · have kO : Disjoint B (frontier C) := by
      apply Set.disjoint_left.mpr
      intro x hx afW
      exact abY afW hx
    rcases f4M hC dWg kO with hsubset | hsep
    · exact Or.inr (Or.inl (hsubset.trans interior_subset))
    · exact Or.inl (Set.disjoint_left.mpr (fun _ hx hy => hsep hx hy))
theorem qEZ
    (hB : IsClosed B) (hC : IsClosed C)
    (dWg : IsPreconnected B) (de3 : IsPreconnected Bᶜ)
    (fq : IsPreconnected (frontier C))
    (hdisjoint : Disjoint (frontier B) (frontier C))
    (p : X) (hpB : p ∉ B) (hpC : p ∉ C) :
    Disjoint B C ∨ B ⊆ C ∨ C ⊆ B := by
  rcases qEY hB hC dWg de3
    fq hdisjoint with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · have hp : p ∈ B ∪ C := h.symm ▸ Set.mem_univ p
    exact (hp.elim hpB hpC).elim
theorem iKv
    (hB : IsClosed B) (hsubset : B ⊆ C)
    (hdisjoint : Disjoint (frontier B) (frontier C)) :
    B ⊆ interior C := by
  intro x hx
  by_cases hxI : x ∈ interior B
  · exact interior_mono hsubset hxI
  · by_contra hxC
    have z7X : x ∈ frontier B := hB.frontier_eq ▸ ⟨hx, hxI⟩
    have qE0 : x ∈ frontier C := ⟨subset_closure (hsubset hx), hxC⟩
    exact Set.disjoint_left.mp hdisjoint z7X qE0
end PoincareMT.M38
end
section
open Set Filter Topology Function
namespace PoincareMT.M38
theorem aab3
    {X E : Type*} [Qb X] [CompactSpace X] [Qn E]
    {U : Set (X × E)} (hU : IsOpen U) (p : E)
    (hp : ∀ x : X, (x, p) ∈ U) :
    ∃ δ > 0, univ ×ˢ Metric.ball p δ ⊆ U := by
  have sO : (univ : Set X) ×ˢ {p} ⊆ U := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    have hy' : y = p := hy
    subst y
    exact hp x
  obtain ⟨V, W, _, hW, hV, hpW, hprod⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU sO
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (hpW (mem_singleton p)))
  exact ⟨δ, hδ, fun z hz => hprod ⟨hV hz.1, hball hz.2⟩⟩
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
variable {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
theorem gP3 (e : Qc X Y)
    {U : Set X} (hcompact : Qd (closure U)) (hsource : closure U ⊆ e.source) :
    e '' closure U = closure (e '' U) := by
  apply Subset.antisymm
  · exact (e.continuousOn.mono hsource).image_closure
  · exact closure_minimal (image_mono subset_closure)
      (hcompact.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
theorem aab4 (e : Qc X Y)
    {U : Set X} (hcompact : Qd (closure U)) (hsource : closure U ⊆ e.source) :
    e '' frontier U = frontier (e '' U) := by
  have himage : e.IsImage U (e '' U) := by
    intro x hx
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact e.injOn (hsource (subset_closure hy)) hx hyx ▸ hy
    · exact mem_image_of_mem _
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (himage.frontier (hsource (frontier_subset_closure hx))).mpr hx
  · intro y hy
    have cl5 : y ∈ e '' closure U := by
      rw [gP3 e hcompact hsource]
      exact frontier_subset_closure hy
    obtain ⟨x, hx, rfl⟩ := cl5
    exact ⟨x, (himage.frontier (hsource hx)).mp hy, rfl⟩
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
variable {A : Type*} [Qb A] {O : Set A}
  (hlocal : ∀ z ∈ closure O, ∃ U : Set A,
    IsOpen U ∧ z ∈ U ∧ IsPreconnected (U ∩ O))
theorem qHd {x : A} {U : Set A}
    (hconnected : IsPreconnected (U ∩ O))
    (iK4 : (U ∩ connectedComponentIn O x).Nonempty) :
    U ∩ O ⊆ connectedComponentIn O x := by
  obtain ⟨y, hyU, hyC⟩ := iK4
  have h := hconnected.subset_connectedComponentIn
    ⟨hyU, connectedComponentIn_subset O x hyC⟩ Set.inter_subset_right
  rwa [← connectedComponentIn_eq hyC] at h
include hlocal
theorem aabF (x : A) :
    IsClopen ((Subtype.val : closure O → A) ⁻¹'
      closure (connectedComponentIn O x)) := by
  refine ⟨isClosed_closure.preimage continuous_subtype_val, ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨U, hU, hzU, hconnected⟩ := hlocal z.val z.property
  have hsub := qHd hconnected
    (mem_closure_iff.mp hz U hU hzU)
  have hn : (Subtype.val : closure O → A) ⁻¹' U ∈ 𝓝 z :=
    (hU.preimage continuous_subtype_val).mem_nhds hzU
  filter_upwards [hn] with w hw
  exact closure_mono hsub (hU.inter_closure ⟨hw, w.property⟩)
theorem aabG (x : A) (hx : x ∈ O) :
    closure (connectedComponentIn O x) = connectedComponentIn (closure O) x := by
  have hsub : closure (connectedComponentIn O x) ⊆ closure O :=
    closure_mono (connectedComponentIn_subset O x)
  apply Set.Subset.antisymm
  · exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) hsub
  · have hcc := (aabF hlocal x).connectedComponent_subset
      (x := (⟨x, subset_closure hx⟩ : closure O))
      (subset_closure (mem_connectedComponentIn hx))
    rw [connectedComponentIn_eq_image (subset_closure hx)]
    rintro y ⟨z, hz, rfl⟩
    exact hcc hz
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
variable {A : Type*} [Qb A] {O : Set A} {x y : A}
theorem mAJ (hx : x ∈ O) (hy : y ∈ O)
    (h : y ∈ closure (connectedComponentIn O x)) : y ∈ connectedComponentIn O x := by
  rw [connectedComponentIn_eq_image hx] at h ⊢
  have hc : (⟨y, hy⟩ : O) ∈ closure (connectedComponent (⟨x, hx⟩ : O)) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    exact h
  rw [isClosed_connectedComponent.closure_eq] at hc
  exact ⟨⟨y, hy⟩, hc, rfl⟩
variable [LocallyConnectedSpace A]
theorem aabE (hO : IsOpen O) (hx : x ∈ O) :
    frontier (connectedComponentIn O x) ⊆ frontier O := by
  rw [hO.connectedComponentIn.frontier_eq, hO.frontier_eq]
  intro y hy
  exact ⟨closure_mono (connectedComponentIn_subset O x) hy.1,
    fun hyO => hy.2 (mAJ hx hyO hy.1)⟩
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
theorem qEz
    {S A : Type*} [Qb S] [ConnectedSpace S] [Qb A]
    (T D : (S × ℝ) ≃ₜ A) (h : A → ℝ) (kZ : IsProperMap h)
    (hT : ∀ p, h (T p) = p.2)
    {l r : ℝ} (hbound : ∀ z, h (D (z, 0)) ∈ Icc l r)
    {C : Set A} (hC : IsPreconnected C)
    (kO : Disjoint C (range (fun z : S => D (z, 0))))
    {a : A} (ha : a ∈ C) (hal : h a < l) : ∀ b ∈ C, h b ≤ r := by
  classical
  intro b hb
  by_contra hbr
  have glj : r < h b := lt_of_not_ge hbr
  let L := T '' (univ ×ˢ Iio l)
  let R := T '' (univ ×ˢ Ioi r)
  have hL : IsPreconnected L :=
    (isPreconnected_univ.prod isPreconnected_Iio).image T T.continuous.continuousOn
  have hR : IsPreconnected R :=
    (isPreconnected_univ.prod isPreconnected_Ioi).image T T.continuous.continuousOn
  have ju (x : A) : (T.symm x).2 = h x := by
    rw [← hT (T.symm x), T.apply_symm_apply]
  have qEA (x : A) (hx : h x < l) : x ∈ L :=
    ⟨T.symm x, ⟨mem_univ _, (ju x).trans_lt hx⟩, T.apply_symm_apply x⟩
  have qEB (x : A) (hx : r < h x) : x ∈ R :=
    ⟨T.symm x, ⟨mem_univ _, hx.trans_eq (ju x).symm⟩, T.apply_symm_apply x⟩
  let W := (C ∪ L) ∪ R
  have hW : IsPreconnected W :=
    (hC.union a ha (qEA a hal) hL).union b (Or.inl hb) (qEB b glj) hR
  have fr0 : Disjoint W (range (fun z : S => D (z, 0))) := by
    apply disjoint_left.mpr
    rintro x ((hx | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) ⟨z, hz⟩
    · exact disjoint_left.mp kO hx ⟨z, hz⟩
    · have hh : h (T p) < l := (hT p).trans_lt hp.2
      rw [← hz] at hh
      exact hh.not_ge (hbound z).1
    · have hh : r < h (T p) := hp.2.trans_eq (hT p).symm
      rw [← hz] at hh
      exact hh.not_ge (hbound z).2
  let u : A → ℝ := fun x => (D.symm x).2
  have hu : Qe u := continuous_snd.comp D.symm.continuous
  have c0i (x : A) (hx : x ∈ W) : u x ≠ 0 := by
    intro hz
    apply disjoint_left.mp fr0 hx
    refine ⟨(D.symm x).1, ?_⟩
    have hp : ((D.symm x).1, (0 : ℝ)) = D.symm x := Prod.ext rfl hz.symm
    exact (congrArg D hp).trans (D.apply_symm_apply x)
  have hsign : (∀ x ∈ W, u x < 0) ∨ (∀ x ∈ W, 0 < u x) := by
    have hc := hW.image u hu.continuousOn
    have hs : u '' W ⊆ Iio 0 ∪ Ioi 0 := by
      rintro _ ⟨x, hx, rfl⟩
      exact lt_or_gt_of_ne (c0i x hx)
    rcases hc.subset_or_subset isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr fun _ hl hr => lt_asymm hl hr) hs with hn | hp
    · exact Or.inl fun x hx => hn (mem_image_of_mem u hx)
    · exact Or.inr fun x hx => hp (mem_image_of_mem u hx)
  let K := h ⁻¹' Icc l r
  have hK : Qd K := kZ.isCompact_preimage isCompact_Icc
  have hout (x : A) (hx : x ∉ W) : x ∈ K := by
    constructor
    · by_contra hh
      exact hx (Or.inl (Or.inr (qEA x (lt_of_not_ge hh))))
    · by_contra hh
      exact hx (Or.inr (qEB x (lt_of_not_ge hh)))
  let z : S := Classical.choice inferInstance
  rcases hsign with hn | hp
  · obtain ⟨m, hm⟩ := (hK.image hu).bddAbove
    let x := D (z, max m 0 + 1)
    have hux : u x = max m 0 + 1 := congrArg Prod.snd (D.symm_apply_apply _)
    have hx : x ∉ W := by
      intro hx
      have hh := hn x hx
      rw [hux] at hh
      linarith [le_max_right m 0]
    have hh := hm (mem_image_of_mem u (hout x hx))
    rw [hux] at hh
    linarith [le_max_left m 0]
  · obtain ⟨m, hm⟩ := (hK.image hu).bddBelow
    let x := D (z, min m 0 - 1)
    have hux : u x = min m 0 - 1 := congrArg Prod.snd (D.symm_apply_apply _)
    have hx : x ∉ W := by
      intro hx
      have hh := hp x hx
      rw [hux] at hh
      linarith [min_le_right m 0]
    have hh := hm (mem_image_of_mem u (hout x hx))
    rw [hux] at hh
    linarith [min_le_left m 0]
theorem qEC
    {S A : Type*} [Qb S] [ConnectedSpace S] [CompactSpace S]
    [Qb A]
    (T D : (S × ℝ) ≃ₜ A) (h : A → ℝ) (kZ : IsProperMap h)
    (hT : ∀ p, h (T p) = p.2)
    (τ : ℤ → A ≃ₜ A) (hτ : ∀ n x, h (τ n x) = h x + n)
    {C : Set A} (hC : IsPreconnected C)
    (kO : ∀ n, Disjoint C (range (fun z : S => τ n (D (z, 0))))) :
    Qd (closure C) := by
  classical
  rcases C.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · simpa only [he, closure_empty] using isCompact_empty
  have hk : Qd (range (fun z : S => h (D (z, 0)))) :=
    isCompact_range (kZ.continuous.comp
      (D.continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨r, hr⟩ := hk.bddAbove
  have hbound (n : ℤ) (z : S) : h ((D.trans (τ n)) (z, 0)) ∈ Icc (l + n) (r + n) := by
    change h (τ n (D (z, 0))) ∈ Icc (l + n) (r + n)
    rw [hτ]
    constructor <;> linarith [hl (mem_range_self z), hr (mem_range_self z)]
  obtain ⟨n, hn⟩ := exists_int_gt (h a - l)
  obtain ⟨m, hm⟩ := exists_int_lt (h a - r)
  have j4 : ∀ b ∈ C, h b ≤ r + n :=
    qEz T (D.trans (τ n)) h kZ hT
      (hbound n) hC (kO n) ha (by linarith)
  have jG : ∀ b ∈ C, l + m ≤ h b := by
    intro b hb
    by_contra hbl
    have hh := qEz T (D.trans (τ m)) h kZ hT
      (hbound m) hC (kO m) hb (lt_of_not_ge hbl) a ha
    linarith
  have hsub : C ⊆ h ⁻¹' Icc (l + m) (r + n) :=
    fun b hb => ⟨jG b hb, j4 b hb⟩
  exact (kZ.isCompact_preimage isCompact_Icc).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_Icc.preimage kZ.continuous))
end PoincareMT.M38
end
section
open Set Topology
namespace PoincareMT.M38
variable {X : Type*} [Qb X] [T2Space X]
theorem aaha {K : Set X}
    (hK : Qd K) (f : X → X) (hf : Qe f)
    (hdisjoint : Disjoint K (f '' K)) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ Disjoint U (f '' U) := by
  obtain ⟨U, V, hU, hV, hKU, hfKV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK (hK.image hf) hdisjoint
  refine ⟨U ∩ f ⁻¹' V, hU.inter (hV.preimage hf), ?_, ?_⟩
  · intro x hx
    exact ⟨hKU hx, hfKV (Set.mem_image_of_mem _ hx)⟩
  · apply Set.disjoint_left.mpr
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.mp hUV hx.1 hy.2
theorem qJg
    {I : Type*} [Finite I] {K : Set X} (hK : Qd K)
    (f : I → X → X) (hf : ∀ i, Qe (f i))
    (hdisjoint : ∀ i, Disjoint K (f i '' K)) :
    ∃ U : Set X, IsOpen U ∧ K ⊆ U ∧ ∀ i, Disjoint U (f i '' U) := by
  choose U hU hKU hsep using fun i =>
    aaha hK (f i) (hf i) (hdisjoint i)
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite hU, ?_, ?_⟩
  · intro x hx
    exact Set.mem_iInter.mpr (fun i => hKU i hx)
  · intro i
    exact (hsep i).mono (Set.iInter_subset U i) (Set.image_mono (Set.iInter_subset U i))
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace PoincareMT.M38
noncomputable def bDN (r c t : ℝ) : ℝ :=
  c * t + (r - c) * Real.smoothTransition (4 * t - 1)
theorem iLk (r c : ℝ) : ContDiff ℝ ∞ (bDN r c) := by
  unfold bDN
  exact (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))
theorem kaU (r c t : ℝ) (ht : t ≤ 1 / 4) :
    bDN r c t = c * t := by
  simp [bDN, Real.smoothTransition.zero_of_nonpos (by linarith :
    4 * t - 1 ≤ 0)]
theorem kaV (r c t : ℝ) (ht : 1 / 2 ≤ t) :
    bDN r c t = r + c * (t - 1) := by
  rw [bDN, Real.smoothTransition.one_of_one_le (by linarith)]
  ring
@[simp] theorem afxi (r c : ℝ) : bDN r c 0 = 0 := by
  rw [kaU r c 0 (by norm_num), mul_zero]
@[simp] theorem mAz (r c : ℝ) : bDN r c 1 = r := by
  rw [kaV r c 1 (by norm_num)]
  ring
theorem iKZ {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    Qo (bDN r c) := by
  intro a b hab
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hc)
    (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith))
      (sub_nonneg.mpr hcr.le))
theorem aadk {r c : ℝ} (hc : 0 < c) (hcr : c < r) (t : ℝ) :
    0 < deriv (bDN r c) t := by
  let q : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 1)
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hmono : Monotone q := fun a b hab => Real.smoothTransition.monotone (by linarith)
  have hd := ((hasDerivAt_id t).const_mul c).add
    (((hq.differentiable (by simp)) t).hasDerivAt.const_mul (r - c))
  have hderiv : deriv (bDN r c) t = c + (r - c) * deriv q t := by
    convert hd.deriv using 1 <;> first | rfl | simp only [mul_one]
  rw [hderiv]
  exact add_pos_of_pos_of_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hcr.le) hmono.deriv_nonneg)
theorem aadl {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    Function.Surjective (bDN r c) := by
  intro y
  have hab : (y - (r - c)) / c ≤ y / c :=
    (div_le_div_iff_of_pos_right hc).mpr (by linarith)
  have hlo : bDN r c ((y - (r - c)) / c) ≤ y := by
    have h := mul_le_mul_of_nonneg_left
      (Real.smoothTransition.le_one (4 * ((y - (r - c)) / c) - 1))
      (sub_nonneg.mpr hcr.le)
    dsimp [bDN]
    rw [mul_div_cancel₀ _ hc.ne']
    linarith
  have hhi : y ≤ bDN r c (y / c) := by
    have h := mul_nonneg (sub_nonneg.mpr hcr.le)
      (Real.smoothTransition.nonneg (4 * (y / c) - 1))
    dsimp [bDN]
    rw [mul_div_cancel₀ _ hc.ne']
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab
    (iLk r c).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht⟩
noncomputable def dfO (r c : ℝ) (hc : 0 < c) (hcr : c < r) : ℝ ≃o ℝ :=
  (iKZ hc hcr).orderIsoOfSurjective _
    (aadl hc hcr)
@[simp] theorem qH4 (r c : ℝ) (hc : 0 < c) (hcr : c < r) (t : ℝ) :
    dfO r c hc hcr t = bDN r c t := rfl
theorem qH5 {r c : ℝ} (hc : 0 < c) (hcr : c < r) :
    ContDiff ℝ ∞ (dfO r c hc hcr).symm := by
  apply (dfO r c hc hcr).toHomeomorph.contDiff_symm_deriv
    (fun t => (aadk hc hcr t).ne')
    (fun t => ((iLk r c).differentiable (by simp) t).hasDerivAt)
    (iLk r c)
theorem aadm {r c : ℝ} (hc : 0 < c) (hcr : c < r)
    (t : ℝ) (ht : t ≤ c / 4) :
    (dfO r c hc hcr).symm t = t / c := by
  apply (dfO r c hc hcr).injective
  rw [OrderIso.apply_symm_apply, qH4,
    kaU r c (t / c) ((div_le_iff₀ hc).mpr (by linarith))]
  exact (mul_div_cancel₀ t hc.ne').symm
end PoincareMT.M38
end
section
namespace PoincareMT.M38
theorem aadh {E : Type*} [Qf E]
    [Qk ℝ E] [Nontrivial E] {U : Set E}
    (hopen : IsOpen U) (hconnected : IsConnected U) (hzero : (0 : E) ∈ U)
    (hbounded : Bornology.IsBounded U)
    (ads : ∀ x ∈ U, ∀ y : E, ‖y‖ = ‖x‖ → y ∈ U) :
    ∃ r : ℝ, 0 < r ∧ U = Metric.ball 0 r := by
  let R : Set ℝ := (fun x : E => ‖x‖) '' U
  have mA7 : R.Nonempty := ⟨0, ⟨0, hzero, norm_zero⟩⟩
  have aadi : BddAbove R := by
    obtain ⟨b, hb⟩ := hbounded.exists_norm_le
    exact ⟨b, fun _ ⟨x, hx, heq⟩ => heq ▸ hb x hx⟩
  let r := sSup R
  have hclosed : U ⊆ Metric.closedBall 0 r := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_csSup aadi ⟨x, hx, rfl⟩
  have hball : U ⊆ Metric.ball 0 r := by
    rw [← interior_closedBall']
    exact hopen.subset_interior_iff.mpr hclosed
  have hr : 0 < r := by
    simpa only [Metric.mem_ball, dist_self] using hball hzero
  refine ⟨r, hr, Set.Subset.antisymm hball ?_⟩
  intro x hx
  have hxr : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup mA7 hxr
  have aadj : IsConnected R := hconnected.image _ continuous_norm.continuousOn
  have hxR : ‖x‖ ∈ R := aadj.Icc_subset ⟨0, hzero, norm_zero⟩ hb
    ⟨norm_nonneg x, hxb.le⟩
  obtain ⟨y, hy, heq⟩ := hxR
  exact ads y hy x heq.symm
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace TopologicalSpace.Opens
section Sets
variable {X Y : Type*} [Qb Y] (U : Opens Y) (y0 : U) (f : X → Y)
noncomputable def liftMap : X → U := by
  classical
  exact fun x => if h : f x ∈ U then ⟨f x, h⟩ else y0
theorem cDA {x : X} (hx : f x ∈ U) :
    (U.liftMap y0 f x).val = f x := by
  simp only [liftMap, dif_pos hx]
theorem qDh {s : Set X} (h : MapsTo f s U) :
    U.liftMap y0 f '' s = Subtype.val ⁻¹' (f '' s) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (U.cDA y0 f (h hx)).symm⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Subtype.ext ((U.cDA y0 f (h hx)).trans hxy)⟩
end Sets
section Smoothness
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' : Type*} [Qf E] [Qk 𝕜 E]
  [Qf E'] [Qk 𝕜 E']
  {H H' : Type*} [Qb H] [Qb H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M N : Type*} [Qb M] [Qb N]
  [ChartedSpace H M] [ChartedSpace H' N]
  (U : Opens N) (y0 : U) {f : M → N} {s : Set M} {n : ℕ∞ω}
theorem j9z (hf : ContMDiffOn I J n f s) (h : MapsTo f s U) :
    ContMDiffOn I J n (U.liftMap y0 f) s := by
  intro x hx
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (U.liftMap y0 f) s x).mp
  exact (hf x hx).congr
    (fun y hy => U.cDA y0 f (h hy))
    (U.cDA y0 f (h hx))
end Smoothness
end TopologicalSpace.Opens
end
section
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
structure eKF (M : Type u) [Qb M]
    [ChartedSpace (Qa ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] where
  frK :
    ∀ e : {e : Qc M (Qa ℝ (Fin 3)) //
      e ∈ atlas (Qa ℝ (Fin 3)) M}, e.1.source → Bool
  mxt :
    ∀ e, IsLocallyConstant (frK e)
  mxu :
    ∀ (e e' : {e : Qc M (Qa ℝ (Fin 3)) //
      e ∈ atlas (Qa ℝ (Fin 3)) M}) (x : M),
      ∀ (hx : x ∈ e.1.source) (hx' : x ∈ e'.1.source),
      0 < (if frK e ⟨x, hx⟩ = frK e' ⟨x, hx'⟩
        then (1 : ℝ) else -1) *
        LinearMap.det
          ((mfderiv (𝓡 3) (𝓡 3)
            (fun y : Qa ℝ (Fin 3) ↦ e'.1 (e.1.symm y))
            (e.1 x)).toLinearMap)
end PoincareMT
end
section
noncomputable section
open scoped BigOperators
namespace Poincare.Topology
variable {N m : Nat}
noncomputable def cv6
    (c : Qa Real (Fin N)) (r : Real)
    (a : Fin N -> Fin (m + 1)) : Qa Real (Fin N) :=
  c + (EuclideanSpace.equiv (Fin N) Real).symm (fun i =>
    r / (N + 1 : Real) *
      ((2 * ((a i).val : Real) + 1) / (m + 1 : Real) - 1))
set_option maxHeartbeats 2000000 in
theorem z0E (hN : 0 < N)
    (c u : Qa Real (Fin N)) (hu : ‖u‖ = 1)
    (r : Real) (hr : 0 < r) (b t : Real) (ht : 0 ≤ t)
    (ht' : t ≤ r / (4 * (N + 1 : Real) ^ 2 * (m + 1 : Real))) :
    Set.ncard {a : Fin N -> Fin (m + 1) |
      |inner Real u (cv6 c r a) - b| ≤ t} ≤
      (m + 1) ^ (N - 1) := by
  classical
  have _ := ht
  have hn : (0 : Real) < N + 1 := by positivity
  have hm : (0 : Real) < m + 1 := by positivity
  have hul1 : ‖u‖ ≤ ∑ i, |u i| := by
    have hs : (∑ i, EuclideanSpace.single i (u i)) = u := by
      ext i
      simp [EuclideanSpace.single]
    have hh := norm_sum_le Finset.univ (fun i => EuclideanSpace.single i (u i))
    simpa [hs, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] using hh
  obtain ⟨j, hj⟩ : ∃ j : Fin N, 1 / (N + 1 : Real) ≤ |u j| := by
    by_contra! h
    have hh := Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin N))) =>
      (h i).le)
    have hsum : (∑ i, |u i|) ≤ (N : Real) * (1 / (N + 1 : Real)) := by
      simpa using hh
    have hlt : (N : Real) * (1 / (N + 1 : Real)) < 1 := by
      rw [mul_one_div, div_lt_iff₀ hn]
      linarith
    linarith
  let A : Set (Fin N -> Fin (m + 1)) :=
    {a | |inner Real u (cv6 c r a) - b| ≤ t}
  let drop (a : Fin N -> Fin (m + 1)) : {i : Fin N // i ≠ j} -> Fin (m + 1) :=
    fun i => a i
  have hinj : Set.InjOn drop A := by
    intro a ha a' ha' haa'
    have hrest (i : Fin N) (hi : i ≠ j) : a i = a' i :=
      congrFun haa' ⟨i, hi⟩
    by_contra hne
    have hne' : a j ≠ a' j := by
      intro heq
      apply hne
      funext i
      by_cases hi : i = j
      · simpa [hi] using heq
      · exact hrest i hi
    have hone : (1 : Real) ≤ |((a j).val : Real) - ((a' j).val : Real)| := by
      have hv : (a j).val ≠ (a' j).val := fun h => hne' (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hh | hh
      · have hc : ((a j).val : Real) + 1 ≤ ((a' j).val : Real) := by
          exact_mod_cast Nat.succ_le_of_lt hh
        linarith [neg_le_abs (((a j).val : Real) - ((a' j).val : Real))]
      · have hc : ((a' j).val : Real) + 1 ≤ ((a j).val : Real) := by
          exact_mod_cast Nat.succ_le_of_lt hh
        linarith [le_abs_self (((a j).val : Real) - ((a' j).val : Real))]
    let s : Real := r / (N + 1 : Real) * (2 / (m + 1 : Real))
    have hs : 0 < s := by dsimp [s]; positivity
    have hdiff : cv6 c r a - cv6 c r a' =
        EuclideanSpace.single j (s * (((a j).val : Real) - ((a' j).val : Real))) := by
      ext i
      simp only [EuclideanSpace.single, PiLp.single_apply]
      change (c i + r / (N + 1 : Real) *
          ((2 * ((a i).val : Real) + 1) / (m + 1 : Real) - 1)) -
          (c i + r / (N + 1 : Real) *
          ((2 * ((a' i).val : Real) + 1) / (m + 1 : Real) - 1)) =
        if i = j then s * (((a j).val : Real) - ((a' j).val : Real)) else 0
      by_cases hi : i = j
      · subst i
        simp only [ite_true]
        dsimp [s]
        ring
      · rw [if_neg hi, hrest i hi]
        ring
    have o8 : s * (1 / (N + 1 : Real)) ≤
        |inner Real u (cv6 c r a) -
          inner Real u (cv6 c r a')| := by
      calc
        s * (1 / (N + 1 : Real)) ≤ s * |u j| := mul_le_mul_of_nonneg_left hj hs.le
        _ ≤ s * |((a j).val : Real) - ((a' j).val : Real)| * |u j| := by
          simpa using mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hone hs.le) (abs_nonneg (u j))
        _ = |inner Real u (cv6 c r a) -
            inner Real u (cv6 c r a')| := by
          rw [← inner_sub_right, hdiff]
          simp [EuclideanSpace.inner_single_right, abs_mul, abs_of_pos hs]
    have lZ : |inner Real u (cv6 c r a) -
        inner Real u (cv6 c r a')| ≤ 2 * t := by
      calc
        _ = |(inner Real u (cv6 c r a) - b) -
            (inner Real u (cv6 c r a') - b)| := by congr 1; ring
        _ ≤ |inner Real u (cv6 c r a) - b| +
            |inner Real u (cv6 c r a') - b| := abs_sub _ _
        _ ≤ t + t := add_le_add ha ha'
        _ = 2 * t := by ring
    have jh : 0 < r / (4 * (N + 1 : Real) ^ 2 * (m + 1 : Real)) := by positivity
    have heq : s * (1 / (N + 1 : Real)) =
        8 * (r / (4 * (N + 1 : Real) ^ 2 * (m + 1 : Real))) := by
      dsimp [s]
      field_simp
      ring
    linarith
  have hcard : Fintype.card {i : Fin N // i ≠ j} = N - 1 := by
    simp
  calc
    A.ncard ≤ (Set.univ : Set ({i : Fin N // i ≠ j} -> Fin (m + 1))).ncard :=
      Set.ncard_le_ncard_of_injOn drop (fun _ _ => Set.mem_univ _) hinj
    _ = (m + 1) ^ (N - 1) := by simp [Nat.card_eq_fintype_card, hcard]
set_option maxHeartbeats 2000000 in
theorem zYG (hN : 0 < N)
    (c : Qa Real (Fin N)) (r : Real) (hr : 0 < r)
    (P : Fin m -> AffineSubspace Real (Qa Real (Fin N)))
    (hP : ∀ i, (P i : Set (Qa Real (Fin N))).Nonempty)
    (hdim : ∀ i, Module.finrank Real (P i).direction < N) :
    ∃ a : Fin N -> Fin (m + 1),
      let x := cv6 c r a
      x ∈ Metric.ball c r ∧
      ∀ i, r / (4 * (N + 1 : Real) ^ 2 * (m + 1 : Real)) <
        Metric.infDist x (P i : Set (Qa Real (Fin N))) := by
  classical
  have hn : (0 : Real) < N + 1 := by positivity
  have hm : (0 : Real) < m + 1 := by positivity
  let eta : Real := r / (4 * (N + 1 : Real) ^ 2 * (m + 1 : Real))
  have jh : 0 < eta := by dsimp [eta]; positivity
  have z0F (i : Fin m) : ∃ u : Qa Real (Fin N),
      ‖u‖ = 1 ∧ u ∈ (P i).directionᗮ := by
    have bsr : Module.finrank Real (P i).direction +
        Module.finrank Real ((P i).directionᗮ) = N := by
      simpa only [finrank_euclideanSpace_fin] using
        (P i).direction.finrank_add_finrank_orthogonal
    have hd : 0 < Module.finrank Real ((P i).directionᗮ) := by
      have hi := hdim i
      omega
    let : Nontrivial ((P i).directionᗮ) := Module.nontrivial_of_finrank_pos hd
    obtain ⟨v, hv⟩ := exists_ne (0 : (P i).directionᗮ)
    have hvo : (v : Qa Real (Fin N)) ≠ 0 := fun h => hv (Subtype.ext h)
    refine ⟨‖(v : Qa Real (Fin N))‖⁻¹ • (v : Qa Real (Fin N)),
      ?_, (P i).directionᗮ.smul_mem _ v.property⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvo)]
  choose u hu huo using z0F
  choose p hp using hP
  let b (i : Fin m) := inner Real (u i) (p i)
  have component (i : Fin m) (x : Qa Real (Fin N)) :
      |inner Real (u i) x - b i| ≤
        Metric.infDist x (P i : Set (Qa Real (Fin N))) := by
    apply (Metric.le_infDist ⟨p i, hp i⟩).mpr
    intro y hy
    have horth := Submodule.inner_left_of_mem_orthogonal
      ((P i).vsub_mem_direction hy (hp i)) (huo i)
    have hconstant : inner Real (u i) y = b i := by
      dsimp [b]
      simpa only [vsub_eq_sub, inner_sub_right, sub_eq_zero] using horth
    calc
      |inner Real (u i) x - b i| = |inner Real (u i) (x - y)| := by
        rw [inner_sub_right, hconstant]
      _ ≤ ‖u i‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = dist x y := by rw [hu, one_mul, dist_eq_norm]
  let B (i : Fin m) : Finset (Fin N -> Fin (m + 1)) :=
    Finset.univ.filter (fun a => |inner Real (u i) (cv6 c r a) - b i| ≤ eta)
  have hB (i : Fin m) : (B i).card ≤ (m + 1) ^ (N - 1) := by
    calc
      (B i).card = Set.ncard {a : Fin N -> Fin (m + 1) |
          |inner Real (u i) (cv6 c r a) - b i| ≤ eta} := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext a
        simp [B]
      _ ≤ (m + 1) ^ (N - 1) :=
        z0E hN c (u i) (hu i) r hr (b i) eta jh.le le_rfl
  let bad := Finset.univ.biUnion B
  have hbad : bad.card ≤ m * (m + 1) ^ (N - 1) := by
    calc
      bad.card ≤ ∑ i : Fin m, (B i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin m, (m + 1) ^ (N - 1) := Finset.sum_le_sum (fun i _ => hB i)
      _ = m * (m + 1) ^ (N - 1) := by simp
  have hlt : m * (m + 1) ^ (N - 1) < (m + 1) ^ N := by
    calc
      m * (m + 1) ^ (N - 1) < (m + 1) * (m + 1) ^ (N - 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self m) (pow_pos (Nat.zero_lt_succ m) _)
      _ = (m + 1) ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
  have ajC : bad.card < (Finset.univ : Finset (Fin N -> Fin (m + 1))).card := by
    simpa using hbad.trans_lt hlt
  obtain ⟨a, _ha, z0G⟩ := Finset.exists_mem_notMem_of_card_lt_card ajC
  refine ⟨a, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    let v := cv6 c r a - c
    have hv (i : Fin N) : |v i| < r / (N + 1 : Real) := by
      have ha0 : (0 : Real) ≤ (a i).val := by positivity
      have ha1 : ((a i).val : Real) < m + 1 := by exact_mod_cast (a i).isLt
      have habs : |(2 * ((a i).val : Real) + 1) / (m + 1 : Real) - 1| < 1 := by
        rw [abs_lt]
        constructor
        · have hp : 0 < (2 * ((a i).val : Real) + 1) / (m + 1 : Real) := by positivity
          linarith
        · have ha2 : ((a i).val : Real) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
          have hp : (2 * ((a i).val : Real) + 1) / (m + 1 : Real) < 2 :=
            (div_lt_iff₀ hm).mpr (by linarith)
          linarith
      change |c i + r / (N + 1 : Real) *
          ((2 * ((a i).val : Real) + 1) / (m + 1 : Real) - 1) - c i| < _
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hr hn)]
      nlinarith [div_pos hr hn]
    have hl1 : ‖v‖ ≤ ∑ i, |v i| := by
      have hs : (∑ i, EuclideanSpace.single i (v i)) = v := by
        ext i
        simp [EuclideanSpace.single]
      have hh := norm_sum_le Finset.univ (fun i => EuclideanSpace.single i (v i))
      simpa [hs, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs] using hh
    have hsum : (∑ i, |v i|) ≤ (N : Real) * (r / (N + 1 : Real)) := by
      simpa using Finset.sum_le_sum (fun i (_hi : i ∈ (Finset.univ : Finset (Fin N))) => (hv i).le)
    have hnr : (N : Real) * (r / (N + 1 : Real)) < r := by
      rw [← mul_div_assoc, div_lt_iff₀ hn]
      nlinarith
    exact (hl1.trans hsum).trans_lt hnr
  · intro i
    have hi : ¬ |inner Real (u i) (cv6 c r a) - b i| ≤ eta := by
      intro hh
      apply z0G
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [B] using hh⟩
    exact (lt_of_not_ge hi).trans_le (component i _)
set_option maxHeartbeats 1000000 in
theorem zYK
    (P dfx : AffineSubspace Real (Qa Real (Fin N)))
    (hP : (P : Set (Qa Real (Fin N))).Nonempty) (hPP : P ≤ dfx)
    (Q : Finset (Qa Real (Fin N))) (hQ : Q.Nonempty)
    (hQP : ∀ q ∈ Q, q ∈ dfx)
    (z : Qa Real (Fin N)) (d t D : Real)
    (hd : 0 < d) (ht : 0 < t) (hD : 0 < D)
    (hsep : ∀ q ∈ convexHull Real (Q : Set (Qa Real (Fin N))),
      d ≤ Metric.infDist q (P : Set (Qa Real (Fin N))))
    (hz : t ≤ Metric.infDist z (dfx : Set (Qa Real (Fin N))))
    (hdiam : ∀ q ∈ convexHull Real (Q : Set (Qa Real (Fin N))),
      dist z q ≤ D) :
    ∀ x ∈ convexHull Real ((insert z Q : Finset (Qa Real (Fin N))) :
      Set (Qa Real (Fin N))),
      d * t / (D + t) ≤ Metric.infDist x (P : Set (Qa Real (Fin N))) := by
  classical
  have _ := hd
  let : Nonempty dfx := (hP.mono hPP).to_subtype
  let R : Qa Real (Fin N) →ᵃ[Real] Qa Real (Fin N) :=
    dfx.subtype.comp (EuclideanGeometry.orthogonalProjection dfx).toAffineMap
  have hR (y : Qa Real (Fin N)) :
      dist y (R y) = Metric.infDist y (dfx : Set (Qa Real (Fin N))) :=
    EuclideanGeometry.dist_orthogonalProjection_eq_infDist dfx y
  have hRh (q : Qa Real (Fin N)) (hq : q ∈ dfx) : R q = q :=
    EuclideanGeometry.orthogonalProjection_eq_self_iff.mpr hq
  have hconv : convexHull Real (Q : Set (Qa Real (Fin N))) ⊆ dfx :=
    convexHull_min hQP dfx.convex
  intro x hx
  rw [Finset.coe_insert, convexHull_insert hQ] at hx
  obtain ⟨z', hz', q, hq, hx⟩ := mem_convexJoin.mp hx
  have hez : z' = z := hz'
  subst z'
  rw [segment_symm, segment_eq_image_lineMap] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  have ha0 : 0 ≤ a := ha.1
  have hRq : R q = q := hRh q (hconv hq)
  have azo : Metric.infDist (AffineMap.lineMap q z a)
      (dfx : Set (Qa Real (Fin N))) =
      a * Metric.infDist z (dfx : Set (Qa Real (Fin N))) := by
    rw [← hR, R.apply_lineMap, hRq, ← hR z]
    simp only [dist_eq_norm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    have heq : a • (z - q) + q - (a • (R z - q) + q) = a • (z - R z) := by module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
  have hmono := Metric.infDist_le_infDist_of_subset
    (x := AffineMap.lineMap q z a) hPP hP
  have fO : a * t ≤ Metric.infDist (AffineMap.lineMap q z a)
      (P : Set (Qa Real (Fin N))) := by
    calc
      a * t ≤ a * Metric.infDist z (dfx : Set (Qa Real (Fin N))) :=
        mul_le_mul_of_nonneg_left hz ha0
      _ = Metric.infDist (AffineMap.lineMap q z a) (dfx : Set (Qa Real (Fin N))) :=
        azo.symm
      _ ≤ _ := hmono
  have hqd : dist q (AffineMap.lineMap q z a) ≤ a * D := by
    rw [dist_left_lineMap, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (by simpa [dist_comm] using hdiam q hq) ha0
  have kJ : d - a * D ≤ Metric.infDist (AffineMap.lineMap q z a)
      (P : Set (Qa Real (Fin N))) := by
    have hh := Metric.infDist_le_infDist_add_dist
      (s := (P : Set (Qa Real (Fin N)))) (x := q) (y := AffineMap.lineMap q z a)
    linarith [hsep q hq]
  have hdt : 0 < D + t := by positivity
  apply (div_le_iff₀ hdt).mpr
  by_cases h : d ≤ a * (D + t)
  · have hm := mul_le_mul_of_nonneg_right fO hdt.le
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  · have hh : a * (D + t) < d := lt_of_not_ge h
    have hm := mul_le_mul_of_nonneg_right kJ hdt.le
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hh.le)]
end Poincare.Topology
end
end
section
open scoped BigOperators
namespace Poincare.Topology
variable {N : Nat}
noncomputable def by7 (h : Real) (z : Fin N → Int) :
    Qa Real (Fin N) :=
  (EuclideanSpace.equiv (Fin N) Real).symm (fun i => h * (z i : Real))
noncomputable def bgf (h : Real) (z : Fin N → Int)
    (pi : Equiv.Perm (Fin N)) (k : Fin (N + 1)) :
    Qa Real (Fin N) :=
  by7 h (fun i => z i + if (pi.symm i).val < k.val then 1 else 0)
noncomputable def bhV (h : Real) (z : Fin N → Int)
    (pi : Equiv.Perm (Fin N)) : Finset (Qa Real (Fin N)) :=
  Finset.univ.image (bgf h z pi)
def dsz (h : Real) (B : Nat) :
    Set (Finset (Qa Real (Fin N))) :=
  {s | s.Nonempty ∧ ∃ (z : Fin N → Int) (pi : Equiv.Perm (Fin N)),
    (∀ i, -(B : Int) ≤ z i ∧ z i < (B : Int)) ∧ s ⊆ bhV h z pi}
def dHg (N : Nat) : Nat :=
  2 ^ (2 * N + 2) * (Nat.factorial N + 1)
set_option maxHeartbeats 4000000 in
theorem f4i (h : Real) (hh : 0 < h)
    (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
    (s : Finset (Qa Real (Fin N))) (hs : s.Nonempty)
    (hsub : s ⊆ bhV h z pi) :
    Qh Real ((↑) : s → Qa Real (Fin N)) ∧
    s.card ≤ N + 1 ∧
    Metric.diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
      (N + 1 : Real) * h ∧
    (2 ≤ s.card → ∀ v ∈ s,
      h / 2 ≤ Metric.infDist v
        (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
          Set (Qa Real (Fin N))) : Set (Qa Real (Fin N)))) := by
  classical
  have _ := hs
  let E := Qa Real (Fin N)
  let c := bgf h z pi
  have hc (k : Fin (N + 1)) (i : Fin N) :
      c k i = h * ((z i : Real) + if (pi.symm i).val < k.val then 1 else 0) := by
    change h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) = _
    split_ifs <;> simp
  let b (i : Fin N) : E →ᵃ[Real] Real :=
    (EuclideanSpace.projₗ (pi i)).toAffineMap - AffineMap.const Real E (h * (z (pi i) : Real))
  let L (k : Fin (N + 1)) : E →ᵃ[Real] Real :=
    (if hk : 0 < k.val then b ⟨k.val - 1, by omega⟩ else AffineMap.const Real E h) -
      (if hk : k.val < N then b ⟨k.val, hk⟩ else 0)
  have atC (i : Fin N) (j : Fin (N + 1)) :
      b i (c j) = if i.val < j.val then h else 0 := by
    change c j (pi i) - h * (z (pi i) : Real) = _
    rw [hc]
    simp only [Equiv.symm_apply_apply]
    split_ifs <;> ring
  have hcoeff (k j : Fin (N + 1)) :
      (if 0 < k.val then (if k.val - 1 < j.val then h else 0) else h) -
        (if k.val < N then (if k.val < j.val then h else 0) else 0) =
          if k = j then h else 0 := by
    by_cases hkj : k = j
    · subst j
      by_cases hk : 0 < k.val
      · have hpred : k.val - 1 < k.val := by omega
        simp only [if_pos hk, if_pos hpred, lt_self_iff_false, if_false, ite_self,
          if_true, sub_zero]
      · simp only [if_neg hk, lt_self_iff_false, if_false, ite_self,
          if_true, sub_zero]
    · have hne : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      split_ifs <;> simp_all only [sub_zero, sub_self] <;> omega
  have hL (k j : Fin (N + 1)) : L k (c j) = if k = j then h else 0 := by
    by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
    · simpa only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
        atC, Fin.val_mk, if_pos hp, if_pos hn] using hcoeff k j
    · simpa only [L, dif_pos hp, dif_neg hn, sub_zero, atC, Fin.val_mk,
        if_pos hp, if_neg hn] using hcoeff k j
    · simpa only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
        AffineMap.const_apply, atC, Fin.val_mk, if_neg hp, if_pos hn] using hcoeff k j
    · simpa only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
        if_neg hp, if_neg hn] using hcoeff k j
  have hind : Qh Real c := by
    rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
    intro w w' hw hw' heq
    funext k
    have he := congrArg (L k) heq
    rw [Finset.univ.map_affineCombination c w hw (L k),
      Finset.univ.map_affineCombination c w' hw' (L k),
      Finset.affineCombination_eq_linear_combination _ _ _ hw,
      Finset.affineCombination_eq_linear_combination _ _ _ hw'] at he
    simp only [Function.comp_apply, hL, smul_eq_mul, mul_ite, mul_zero] at he
    simpa [Finset.sum_ite_eq', hh.ne'] using he
  have dfw : (s : Set E) ⊆ Set.range c := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hx)
    exact ⟨k, hk⟩
  refine ⟨hind.range.mono dfw, ?_, ?_, ?_⟩
  · exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by simp))
  · rw [convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    intro x hx y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hsub hy)
    have hsq : ‖c j - c k‖ ^ 2 ≤ (N : Real) * h ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ i, ((c j - c k) i) ^ 2 ≤ ∑ _i : Fin N, h ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          change (c j i - c k i) ^ 2 ≤ h ^ 2
          rw [hc, hc]
          split_ifs <;> nlinarith [sq_nonneg h]
        _ = (N : Real) * h ^ 2 := by simp
    have hn : (0 : Real) ≤ N := Nat.cast_nonneg N
    change ‖c j - c k‖ ≤ (N + 1 : Real) * h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (N + 1 : Real) * h)).1
    calc
      ‖c j - c k‖ ^ 2 ≤ (N : Real) * h ^ 2 := hsq
      _ ≤ (N + 1 : Real) ^ 2 * h ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg h)
      _ = ((N + 1 : Real) * h) ^ 2 := by ring
  · intro hcard v hv
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hv)
    have hdist (x y : E) : |L k x - L k y| ≤ 2 * dist x y := by
      have hb (i : Fin N) : |b i x - b i y| ≤ dist x y := by
        change |(x (pi i) - h * (z (pi i) : Real)) -
          (y (pi i) - h * (z (pi i) : Real))| ≤ dist x y
        simpa only [sub_sub_sub_cancel_right, Real.dist_eq] using
          (PiLp.dist_apply_le x y (pi i))
      by_cases hp : 0 < k.val <;> by_cases hn : k.val < N
      · simp only [L, dif_pos hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply]
        change |(b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
          (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y)| ≤ _
        rw [show (b ⟨k.val - 1, _⟩ x - b ⟨k.val, _⟩ x) -
            (b ⟨k.val - 1, _⟩ y - b ⟨k.val, _⟩ y) =
            (b ⟨k.val - 1, _⟩ x - b ⟨k.val - 1, _⟩ y) -
              (b ⟨k.val, _⟩ x - b ⟨k.val, _⟩ y) by ring]
        exact (abs_sub _ _).trans (by linarith [hb ⟨k.val - 1, by omega⟩, hb ⟨k.val, hn⟩])
      · simp only [L, dif_pos hp, dif_neg hn, sub_zero]
        exact (hb ⟨k.val - 1, by omega⟩).trans
          (by linarith [show 0 ≤ dist x y from dist_nonneg])
      · simp only [L, dif_neg hp, dif_pos hn, AffineMap.coe_sub, Pi.sub_apply,
          AffineMap.const_apply]
        rw [sub_sub_sub_cancel_left, abs_sub_comm]
        exact (hb ⟨k.val, hn⟩).trans
          (by linarith [show 0 ≤ dist x y from dist_nonneg])
      · simp only [L, dif_neg hp, dif_neg hn, sub_zero, AffineMap.const_apply,
          sub_self, abs_zero]
        positivity
    have hzero : ∀ x ∈ affineSpan Real ((s.erase v : Finset E) : Set E), L k x = 0 := by
      intro x hx
      refine affineSpan_induction hx ?_ ?_
      · intro x hx
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub (Finset.mem_erase.mp hx).2)
        have hjk : k ≠ j := by
          intro hkj
          apply (Finset.mem_erase.mp hx).1
          rw [← hj, ← hkj, hk]
        rw [← hj, hL, if_neg hjk]
      · intro a x y w hx hy hw
        rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub]
        simp [hx, hy, hw]
    have hne : (s.erase v).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
      omega
    obtain ⟨w, hw⟩ := hne
    apply (Metric.le_infDist ⟨w, subset_affineSpan Real _ hw⟩).2
    intro x hx
    have hd := hdist v x
    have hvL : L k v = h := by rw [← hk, hL, if_pos rfl]
    rw [hvL, hzero x hx, sub_zero, abs_of_pos hh] at hd
    linarith
set_option maxHeartbeats 4000000 in
theorem mxw (h : Real) (hh : 0 < h)
    (v : Qa Real (Fin N)) :
    Set.Finite {s : Finset (Qa Real (Fin N)) |
      s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ bhV h z pi} ∧
    Set.ncard {s : Finset (Qa Real (Fin N)) |
      s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ bhV h z pi} ≤
        dHg N := by
  classical
  let S := {s : Finset (Qa Real (Fin N)) |
    s.Nonempty ∧ v ∈ s ∧ ∃ z pi, s ⊆ bhV h z pi}
  change S.Finite ∧ S.ncard ≤ dHg N
  by_cases hempty : S = ∅
  · simp only [hempty, Set.finite_empty, Set.ncard_empty, Nat.zero_le, and_self]
  obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨z, pi, hsub⟩ := hs.2.2
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hsub hs.2.1)
  let a : Fin N → Int := fun i => z i + if (pi.symm i).val < k.val then 1 else 0
  have hva : v = by7 h a := hk.symm
  let Z : Finset (Fin N → Int) := Fintype.piFinset (fun i => {a i - 1, a i})
  let Q : Finset (Finset (Qa Real (Fin N))) :=
    Z.biUnion fun z => Finset.univ.biUnion fun pi : Equiv.Perm (Fin N) =>
      (bhV h z pi).powerset
  have hSQ : S ⊆ Q := by
    intro t ht
    obtain ⟨z', pi', hsub'⟩ := ht.2.2
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.mp (hsub' ht.2.1)
    have hz' : z' ∈ Z := by
      rw [Fintype.mem_piFinset]
      intro i
      have he := congrArg (fun x : Qa Real (Fin N) => x i) (hk'.trans hva)
      change h * ((z' i + if (pi'.symm i).val < k'.val then 1 else 0 : Int) : Real) =
        h * (a i : Real) at he
      have hi := mul_left_cancel₀ hh.ne' he
      have hi' : z' i + (if (pi'.symm i).val < k'.val then 1 else 0) = a i := by
        exact_mod_cast hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      split_ifs at hi' <;> omega
    exact Finset.mem_biUnion.mpr ⟨z', hz',
      Finset.mem_biUnion.mpr ⟨pi', Finset.mem_univ _, Finset.mem_powerset.mpr hsub'⟩⟩
  have hZ : Z.card = 2 ^ N := by
    simp [Z, Fintype.card_piFinset, show ∀ i : Fin N, a i - 1 ≠ a i by intro i; omega]
  have hQ : Q.card ≤ 2 ^ N * Nat.factorial N * 2 ^ (N + 1) := by
    calc
      Q.card ≤ ∑ z' ∈ Z, (Finset.univ.biUnion fun pi' : Equiv.Perm (Fin N) =>
          (bhV h z' pi').powerset).card := Finset.card_biUnion_le
      _ ≤ ∑ _z' ∈ Z, ∑ _pi' : Equiv.Perm (Fin N), 2 ^ (N + 1) := by
        apply Finset.sum_le_sum
        intro z' _
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
        intro pi' _
        rw [Finset.card_powerset]
        apply Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
        exact (Finset.card_image_le).trans (by simp)
      _ = 2 ^ N * Nat.factorial N * 2 ^ (N + 1) := by
        simp [hZ, Fintype.card_perm, Nat.mul_assoc]
  refine ⟨Q.finite_toSet.subset hSQ, (Set.ncard_le_ncard hSQ Q.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset]
  refine hQ.trans ?_
  have hp : 2 ^ N * 2 ^ (N + 1) = 2 ^ (2 * N + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hp' : 2 ^ (2 * N + 2) = 2 ^ (2 * N + 1) * 2 := by
    rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega, pow_succ]
  dsimp only [dHg]
  rw [mul_right_comm, hp, hp']
  nlinarith [Nat.zero_le (2 ^ (2 * N + 1))]
set_option maxHeartbeats 4000000 in
theorem j8S (h : Real) (hh : 0 < h)
    (c : Qa Real (Fin N)) (R : Real) :
    Set.Finite {q : (Fin N → Int) × Equiv.Perm (Fin N) |
      (convexHull Real (bhV h q.1 q.2 :
        Set (Qa Real (Fin N))) ∩ Metric.closedBall c R).Nonempty} := by
  classical
  let Z : Finset (Fin N → Int) := Fintype.piFinset (fun i =>
    Finset.Icc (⌊(c i - R) / h⌋ - 1) ⌈(c i + R) / h⌉)
  apply (Z.finite_toSet.prod (Set.finite_univ :
    (Set.univ : Set (Equiv.Perm (Fin N))).Finite)).subset
  rintro ⟨z, pi⟩ ⟨x, hx, hball⟩
  refine ⟨?_, Set.mem_univ _⟩
  change z ∈ Fintype.piFinset _
  rw [Fintype.mem_piFinset]
  intro i
  have agg : h * (z i : Real) ≤ x i ∧ x i ≤ h * ((z i : Real) + 1) := by
    apply convexHull_min (t := (EuclideanSpace.projₗ i) ⁻¹'
      Set.Icc (h * (z i : Real)) (h * ((z i : Real) + 1))) ?_
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ i)) hx
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    change h * (z i : Real) ≤
        h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) ∧
      h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) ≤
        h * ((z i : Real) + 1)
    split_ifs <;> push_cast <;> constructor <;> nlinarith
  have hd : |x i - c i| ≤ R := by
    exact (show |x i - c i| ≤ dist x c by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le x c i).trans hball
  have hl : ((⌊(c i - R) / h⌋ - 1 : Int) : Real) ≤ (z i : Real) := by
    have hf := Int.floor_le ((c i - R) / h)
    have hb : (c i - R) / h ≤ (z i : Real) + 1 :=
      (div_le_iff₀ hh).2 (by nlinarith [(abs_le.mp hd).1])
    push_cast
    linarith
  have hu : (z i : Real) ≤ (⌈(c i + R) / h⌉ : Int) := by
    have hf := Int.le_ceil ((c i + R) / h)
    have hb : (z i : Real) ≤ (c i + R) / h :=
      (le_div_iff₀ hh).2 (by nlinarith [(abs_le.mp hd).2])
    exact hb.trans hf
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩
set_option maxHeartbeats 4000000 in
theorem gPk (h : Real) (hh : 0 < h)
    (B : Nat) (hB : 0 < B) :
    ∃ K : Geometry.SimplicialComplex Real (Qa Real (Fin N)),
      K.faces = dsz h B ∧ Set.Finite K.faces ∧
      K.space = {x | ∀ i : Fin N, -(B : Real) * h ≤ x i ∧ x i ≤ (B : Real) * h} := by
  classical
  let E := Qa Real (Fin N)
  have hc (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (k : Fin (N + 1)) (i : Fin N) :
      bgf h z pi k i =
        h * ((z i : Real) + if (pi.symm i).val < k.val then 1 else 0) := by
    change h * ((z i + if (pi.symm i).val < k.val then 1 else 0 : Int) : Real) = _
    split_ifs <;> simp
  have hinj (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) :
      Function.Injective (bgf h z pi) := by
    have hlt (k l : Fin (N + 1)) (hkl : k.val < l.val) :
        bgf h z pi k ≠ bgf h z pi l := by
      intro heq
      let i : Fin N := ⟨k.val, by omega⟩
      have hi := congrArg (fun x : E => x (pi i)) heq
      rw [hc, hc] at hi
      simp only [Equiv.symm_apply_apply, i, lt_self_iff_false, if_false,
        if_pos hkl] at hi
      nlinarith
    intro k l heq
    apply Fin.ext
    rcases lt_trichotomy k.val l.val with hkl | hkl | hkl
    · exact False.elim (hlt k l hkl heq)
    · exact hkl
    · exact False.elim (hlt l k hkl heq.symm)
  have agg (z : Fin N → Int) (pi : Equiv.Perm (Fin N)) (x : E)
      (hx : x ∈ convexHull Real (bhV h z pi : Set E)) (i : Fin N) :
      h * (z i : Real) ≤ x i ∧ x i ≤ h * ((z i : Real) + 1) := by
    apply convexHull_min (t := (EuclideanSpace.projₗ i) ⁻¹'
      Set.Icc (h * (z i : Real)) (h * ((z i : Real) + 1))) ?_
      ((convex_Icc _ _).linear_preimage (EuclideanSpace.projₗ i)) hx
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    change h * (z i : Real) ≤ bgf h z pi k i ∧
      bgf h z pi k i ≤ h * ((z i : Real) + 1)
    rw [hc]
    split_ifs <;> constructor <;> linarith
  have aJx (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (w : Fin (N + 1) → Real) (hw : ∑ k, w k = 1) (i : Fin N) :
      (∑ k, w k • bgf h z pi k) i =
        h * ((z i : Real) + ∑ k, if (pi.symm i).val < k.val then w k else 0) := by
    change (EuclideanSpace.projₗ i) (∑ k, w k • bgf h z pi k) = _
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    calc
      ∑ k, w k * bgf h z pi k i =
          ∑ k, (h * (z i : Real) * w k +
            h * (if (pi.symm i).val < k.val then w k else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [hc]
        split_ifs <;> ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]; ring
  have ewB (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (s : Finset E) (hsub : s ⊆ bhV h z pi) (x : E)
      (hx : x ∈ convexHull Real (s : Set E)) :
      ∃ w : Fin (N + 1) → Real, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        (∑ k, w k • bgf h z pi k) = x ∧
        ∀ k, 0 < w k → bgf h z pi k ∈ s := by
    obtain ⟨a, ha, ha1, hax⟩ := Finset.mem_convexHull'.mp hx
    let w k := if bgf h z pi k ∈ s then a (bgf h z pi k) else 0
    have hf : (bhV h z pi).filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hv => ⟨hsub hv, hv⟩⟩
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only [w]
      split_ifs with hk
      · exact ha _ hk
      · exact le_rfl
    · change ∑ k, (if bgf h z pi k ∈ s then
        a (bgf h z pi k) else 0) = 1
      rw [← Finset.sum_image (s := Finset.univ) (g := bgf h z pi)
        (f := fun v : E => if v ∈ s then a v else 0) (hinj z pi).injOn,
        ← Finset.sum_filter]
      change ∑ v ∈ (bhV h z pi).filter (fun v => v ∈ s), a v = 1
      rw [hf]
      exact ha1
    · change (∑ k, (if bgf h z pi k ∈ s then
        a (bgf h z pi k) else 0) • bgf h z pi k) = x
      simp only [ite_smul, zero_smul]
      rw [← Finset.sum_image (s := Finset.univ) (g := bgf h z pi)
        (f := fun v : E => if v ∈ s then a v • v else 0) (hinj z pi).injOn,
        ← Finset.sum_filter]
      change (∑ v ∈ (bhV h z pi).filter (fun v => v ∈ s), a v • v) = x
      rw [hf]
      exact hax
    · intro k hk
      by_contra hn
      simp [w, hn] at hk
  have aeV (z : Fin N → Int) (pi : Equiv.Perm (Fin N))
      (w : Fin (N + 1) → Real) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
      (x : E) (hwx : ∑ k, w k • bgf h z pi k = x)
      (k : Fin (N + 1)) (t : Real) (ht0 : 0 < t) (ht1 : t < 1)
      (ha : (∑ l, if k < l then w l else 0) ≤ t)
      (hb : t < ∑ l, if k ≤ l then w l else 0) :
      bgf h z pi k = by7 h (fun i => ⌈x i / h - t⌉) := by
    ext i
    let p : Real := ∑ l, if (pi.symm i).val < l.val then w l else 0
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact hw0 l
      · exact le_rfl
    have hp1 : p ≤ 1 := by
      rw [← hw1]
      exact Finset.sum_le_sum fun l _ => by split_ifs <;> simp [hw0]
    have hxp : x i / h = (z i : Real) + p := by
      have hm := aJx z pi w hw1 i
      rw [hwx] at hm
      apply (div_eq_iff hh.ne').2
      dsimp only [p]
      nlinarith [hm]
    by_cases hik : (pi.symm i).val < k.val
    · have hpt : t < p := hb.trans_le (Finset.sum_le_sum fun l _ => by
        split_ifs <;> try exact le_rfl
        · omega
        · exact hw0 l)
      have hz : ⌈x i / h - t⌉ = z i + 1 := by
        apply Int.ceil_eq_iff.mpr
        rw [hxp]
        push_cast
        constructor <;> linarith
      change bgf h z pi k i = h * (⌈x i / h - t⌉ : Int)
      rw [hc, if_pos hik, hz]
      push_cast
      rfl
    · have hpt : p ≤ t := (Finset.sum_le_sum fun l _ => by
        split_ifs <;> try exact le_rfl
        · omega
        · exact hw0 l).trans ha
      have hz : ⌈x i / h - t⌉ = z i := by
        apply Int.ceil_eq_iff.mpr
        rw [hxp]
        constructor <;> linarith
      change bgf h z pi k i = h * (⌈x i / h - t⌉ : Int)
      rw [hc, if_neg hik, hz, add_zero]
  have ap3 (w : Fin (N + 1) → Real) (hw0 : ∀ k, 0 ≤ w k)
      (hw1 : ∑ k, w k = 1) (t : Real) (ht0 : 0 < t) (ht1 : t < 1) :
      ∃ k : Fin (N + 1), 0 < w k ∧
        (∑ l, if k < l then w l else 0) ≤ t ∧ t < ∑ l, if k ≤ l then w l else 0 := by
    let Q := Finset.univ.filter (fun k : Fin (N + 1) => t < ∑ l, if k ≤ l then w l else 0)
    have hQ : Q.Nonempty := ⟨0, by simp [Q, hw1, ht1]⟩
    let k := Q.max' hQ
    have hk : k ∈ Q := Finset.max'_mem Q hQ
    have hb : t < ∑ l, if k ≤ l then w l else 0 := (Finset.mem_filter.mp hk).2
    have ha : (∑ l, if k < l then w l else 0) ≤ t := by
      by_cases hkN : k.val < N
      · let k' : Fin (N + 1) := ⟨k.val + 1, by omega⟩
        have hn : k' ∉ Q := by
          intro hq
          have hm := Finset.le_max' Q k' hq
          change k'.val ≤ k.val at hm
          dsimp [k'] at hm
          omega
        have ht : (∑ l, if k' ≤ l then w l else 0) ≤ t := by
          simpa only [Q, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hn
        convert ht using 1
        apply Finset.sum_congr rfl
        intro l _
        have he : k < l ↔ k' ≤ l := by change k.val < l.val ↔ k.val + 1 ≤ l.val; omega
        simp only [he]
      · have he : ∀ l : Fin (N + 1), ¬k < l := by intro l; change ¬k.val < l.val; omega
        simp only [he, if_false, Finset.sum_const_zero]
        exact ht0.le
    have hsplit : (∑ l, if k ≤ l then w l else 0) =
        w k + ∑ l, if k < l then w l else 0 := by
      calc
        _ = ∑ l, ((if l = k then w k else 0) + if k < l then w l else 0) := by
          apply Finset.sum_congr rfl
          intro l _
          split_ifs <;> simp_all <;> omega
        _ = _ := by simp [Finset.sum_add_distrib]
    exact ⟨k, by linarith, ha, hb⟩
  have hinter (s t : Finset E) (hs : s ∈ dsz h B)
      (ht : t ∈ dsz h B) :
      convexHull Real (s : Set E) ∩ convexHull Real (t : Set E) ⊆
        convexHull Real (s ∩ t : Set E) := by
    obtain ⟨_, z, pi, _, hsub⟩ := hs
    obtain ⟨_, z', pi', _, hsub'⟩ := ht
    rintro x ⟨hxs, hxt⟩
    obtain ⟨w, hw0, hw1, hwx, hws⟩ := ewB z pi s hsub x hxs
    obtain ⟨w', qBA, hw1', hwx', hwt⟩ := ewB z' pi' t hsub' x hxt
    have agh (k : Fin (N + 1)) (hk : 0 < w k) :
        bgf h z pi k ∈ (s ∩ t : Set E) := by
      let a : Real := ∑ l, if k < l then w l else 0
      let r : Real := a + w k / 2
      have ha0 : 0 ≤ a := Finset.sum_nonneg fun l _ => by
        split_ifs
        · exact hw0 l
        · exact le_rfl
      have hb1 : a + w k ≤ 1 := by
        rw [← hw1]
        calc
          a + w k = ∑ l, ((if k < l then w l else 0) + if l = k then w k else 0) := by
            simp [a, Finset.sum_add_distrib]
          _ ≤ ∑ l, w l := Finset.sum_le_sum fun l _ => by
            split_ifs <;> simp_all
      have hr0 : 0 < r := by dsimp [r]; linarith
      have hr1 : r < 1 := by dsimp [r]; linarith
      have hra : a ≤ r := by dsimp [r]; linarith
      have hrb : r < ∑ l, if k ≤ l then w l else 0 := by
        have he : (∑ l, if k ≤ l then w l else 0) = a + w k := by
          calc
            _ = ∑ l, ((if k < l then w l else 0) + if l = k then w k else 0) := by
              apply Finset.sum_congr rfl
              intro l _
              split_ifs <;> simp_all <;> omega
            _ = _ := by simp [a, Finset.sum_add_distrib]
        rw [he]
        dsimp [r]
        linarith
      obtain ⟨j, hj, hja, hjb⟩ := ap3 w' qBA hw1' r hr0 hr1
      have he := (aeV z pi w hw0 hw1 x hwx k r hr0 hr1 hra hrb).trans
        (aeV z' pi' w' qBA hw1' x hwx' j r hr0 hr1 hja hjb).symm
      exact ⟨hws k hk, he.symm ▸ hwt j hj⟩
    let I := Finset.univ.filter (fun k : Fin (N + 1) => 0 < w k)
    have ara (k : Fin (N + 1)) (hk : k ∉ I) : w k = 0 := by
      have hn : ¬0 < w k := by simpa [I] using hk
      exact le_antisymm (le_of_not_gt hn) (hw0 k)
    have hsum : ∑ k ∈ I, w k = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ I) fun k _ hk => ara k hk
    have z0D : ∑ k ∈ I, w k • bgf h z pi k = x := by
      rw [← hwx]
      exact Finset.sum_subset (Finset.subset_univ I) fun k _ hk => by rw [ara k hk, zero_smul]
    apply mem_convexHull_of_exists_fintype (fun k : I => w k)
      (fun k : I => bgf h z pi k) (fun k => hw0 k)
    · simpa only [Finset.univ_eq_attach, Finset.sum_attach] using hsum
    · intro k
      exact agh k (Finset.mem_filter.mp k.property).2
    · rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach I
        (fun k : Fin (N + 1) => w k • bgf h z pi k)).trans z0D
  let K : Geometry.SimplicialComplex Real E :=
    { faces := dsz h B
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts htn
        obtain ⟨_, z, pi, hz, hsub⟩ := hs
        exact ⟨htn, z, pi, hz, hts.trans hsub⟩
      indep := by
        intro s hs
        obtain ⟨hs, z, pi, _, hsub⟩ := hs
        exact (f4i h hh z pi s hs hsub).1
      inter_subset_convexHull := fun hs ht => hinter _ _ hs ht }
  refine ⟨K, rfl, ?_, ?_⟩
  · let Z := Fintype.piFinset (fun _ : Fin N => Finset.Ico (-(B : Int)) B)
    let Q : Finset (Finset E) := Z.biUnion fun z =>
      Finset.univ.biUnion fun pi : Equiv.Perm (Fin N) => (bhV h z pi).powerset
    apply Q.finite_toSet.subset
    rintro s ⟨_, z, pi, hz, hsub⟩
    exact Finset.mem_biUnion.mpr ⟨z, Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Ico.mpr (hz i), Finset.mem_biUnion.mpr
        ⟨pi, Finset.mem_univ _, Finset.mem_powerset.mpr hsub⟩⟩
  · ext x
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, ⟨_, z, pi, hz, hsub⟩, hx⟩ i
      have hb := agg z pi x (convexHull_mono hsub hx) i
      have hl : -(B : Real) ≤ (z i : Real) := by exact_mod_cast (hz i).1
      have hu : (z i : Real) + 1 ≤ (B : Real) := by
        exact_mod_cast (show z i + 1 ≤ (B : Int) from Int.add_one_le_iff.mpr (hz i).2)
      constructor <;> nlinarith
    · intro hx
      have hdiv (i : Fin N) : -(B : Real) ≤ x i / h ∧ x i / h ≤ (B : Real) := by
        constructor
        · exact (le_div_iff₀ hh).2 (by nlinarith [(hx i).1])
        · exact (div_le_iff₀ hh).2 (by nlinarith [(hx i).2])
      let z (i : Fin N) : Int := if x i / h = (B : Real) then (B : Int) - 1 else ⌊x i / h⌋
      let t (i : Fin N) : Real := x i / h - (z i : Real)
      have hz (i : Fin N) : -(B : Int) ≤ z i ∧ z i < B := by
        dsimp only [z]
        split_ifs with hi
        · constructor <;> omega
        · exact ⟨Int.le_floor.mpr (by simpa using (hdiv i).1),
            Int.floor_lt.mpr (lt_of_le_of_ne (hdiv i).2 hi)⟩
      have ht (i : Fin N) : 0 ≤ t i ∧ t i ≤ 1 := by
        dsimp only [t, z]
        split_ifs with hi
        · rw [hi]
          push_cast
          constructor <;> linarith
        · constructor
          · exact sub_nonneg.mpr (Int.floor_le _)
          · linarith [Int.lt_floor_add_one (x i / h)]
      let r (i j : Fin N) := t j < t i ∨ (t i = t j ∧ i ≤ j)
      let : IsTrans (Fin N) r := ⟨by
        intro i j k hij hjk
        dsimp only [r] at *
        rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hjk with hjk | ⟨hjk, hjk'⟩
        · exact Or.inl (hjk.trans hij)
        · exact Or.inl (hjk ▸ hij)
        · exact Or.inl (hij.symm ▸ hjk)
        · exact Or.inr ⟨hij.trans hjk, hij'.trans hjk'⟩⟩
      let : Std.Antisymm r := ⟨by
        intro i j hij hji
        dsimp only [r] at *
        rcases hij with hij | ⟨hij, hij'⟩ <;> rcases hji with hji | ⟨hji, hji'⟩
        · linarith
        · linarith
        · linarith
        · exact le_antisymm hij' hji'⟩
      let : Std.Total r := ⟨by
        intro i j
        rcases lt_trichotomy (t i) (t j) with hij | hij | hij
        · exact Or.inr (Or.inl hij)
        · rcases le_total i j with hij' | hji'
          · exact Or.inl (Or.inr ⟨hij, hij'⟩)
          · exact Or.inr (Or.inr ⟨hij.symm, hji'⟩)
        · exact Or.inl (Or.inl hij)⟩
      let l := Finset.univ.sort r
      have hlen : l.length = N := by simp [l]
      let f (k : Fin N) : Fin N := l.get (Fin.cast hlen.symm k)
      have hf : Function.Bijective f := by
        constructor
        · intro i j hij
          have he := (Finset.sort_nodup Finset.univ r).get_inj_iff.mp hij
          exact Fin.ext (congrArg (fun q : Fin l.length => q.val) he)
        · intro i
          have hi : i ∈ l := (Finset.mem_sort r).2 (Finset.mem_univ i)
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hi
          exact ⟨Fin.cast hlen j, by simpa [f] using hj⟩
      let pi := Equiv.ofBijective f hf
      have hpi (i j : Fin N) (hij : i ≤ j) : t (pi j) ≤ t (pi i) := by
        rcases eq_or_lt_of_le hij with rfl | hij
        · exact le_rfl
        have hr := (Finset.pairwise_sort Finset.univ r).rel_get_of_lt
          (a := Fin.cast hlen.symm i) (b := Fin.cast hlen.symm j) hij
        exact hr.elim le_of_lt (fun h => h.1.ge)
      have bH9 (m : Nat) (a : Fin (m + 1) → Real) :
          (∑ k : Fin m, (a k.castSucc - a k.succ)) = a 0 - a (Fin.last m) := by
        rw [Finset.sum_sub_distrib]
        have h1 := Fin.sum_univ_succ a
        have h2 := Fin.sum_univ_castSucc a
        linarith
      have htail (m : Nat) (a : Fin (m + 1) → Real) (j : Fin m) :
          (∑ k : Fin m, if j < k then a k.castSucc - a k.succ else 0) =
            a j.succ - a (Fin.last m) := by
        let a' (k : Fin (m + 1)) := if k.val ≤ j.val then a j.succ else a k
        have he (k : Fin m) : a' k.castSucc - a' k.succ =
            if j < k then a k.castSucc - a k.succ else 0 := by
          dsimp only [a']
          simp only [Fin.val_castSucc, Fin.val_succ]
          by_cases hkj : k < j
          · have hle : k.val ≤ j.val := (show k.val < j.val from hkj).le
            have hle' : k.val + 1 ≤ j.val := by change k.val < j.val at hkj; omega
            simp only [if_pos hle, if_pos hle', if_neg (not_lt_of_ge hkj.le), sub_self]
          · by_cases heq : k = j
            · subst k
              simp
            · have hlt : j < k := lt_of_le_of_ne (le_of_not_gt hkj) (Ne.symm heq)
              have hnot : ¬k.val ≤ j.val := not_le_of_gt hlt
              have cF2 : ¬k.val + 1 ≤ j.val := by change j.val < k.val at hlt; omega
              simp only [if_neg hnot, if_neg cF2, if_pos hlt]
        have hg := bH9 m a'
        simp only [he] at hg
        simpa [a', show ¬m ≤ j.val by omega] using hg
      let a (k : Fin (N + 2)) : Real :=
        if hk : k.val = 0 then 1 else
          if hk' : k.val ≤ N then t (pi ⟨k.val - 1, by omega⟩) else 0
      let w (k : Fin (N + 1)) : Real := a k.castSucc - a k.succ
      have ha0 : a 0 = 1 := by simp [a]
      have haN : a (Fin.last (N + 1)) = 0 := by simp [a]
      have hw0 (k : Fin (N + 1)) : 0 ≤ w k := by
        by_cases hk0 : k.val = 0
        · have he : k = 0 := Fin.ext hk0
          subst k
          by_cases hn : 0 < N
          · simpa [w, a, hn, show 1 ≤ N by omega] using sub_nonneg.mpr (ht (pi ⟨0, hn⟩)).2
          · have hN : N = 0 := by omega
            subst N
            simp [w, a]
        · by_cases hkN : k.val < N
          · have hp := hpi ⟨k.val - 1, by omega⟩ ⟨k.val, hkN⟩ (by change k.val - 1 ≤ k.val; omega)
            simpa [w, a, hk0, show k ≠ 0 from fun he => hk0 (congrArg Fin.val he),
              hkN, show k.val ≤ N by omega,
              show k.val + 1 ≠ 0 by omega, show k.val + 1 ≤ N by omega] using sub_nonneg.mpr hp
          · have he : k.val = N := by omega
            simpa [w, a, hk0, show k ≠ 0 from fun he => hk0 (congrArg Fin.val he),
              he, show N ≠ 0 by omega,
              show ¬N + 1 ≤ N by omega] using (ht (pi ⟨N - 1, by omega⟩)).1
      have hw1 : ∑ k, w k = 1 := by
        simpa only [w, ha0, haN, sub_zero] using bH9 (N + 1) a
      have hwt (i : Fin N) :
          (∑ k : Fin (N + 1), if (pi.symm i).val < k.val then w k else 0) = t i := by
        have he := htail (N + 1) a (pi.symm i).castSucc
        simpa [w, a, Fin.lt_def, show (pi.symm i).val + 1 ≠ 0 by omega,
          show (pi.symm i).val + 1 ≤ N by omega] using he
      have hwx : ∑ k, w k • bgf h z pi k = x := by
        ext i
        rw [aJx z pi w hw1 i, hwt]
        dsimp only [t]
        field_simp
        ring
      refine ⟨bhV h z pi, ⟨?_, z, pi, hz, Finset.Subset.refl _⟩, ?_⟩
      · exact ⟨bgf h z pi 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · exact mem_convexHull_of_exists_fintype w (bgf h z pi) hw0 hw1
          (fun k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩) hwx
end Poincare.Topology
end
section
universe u v w
namespace Poincare.Topology
theorem z0w
    {E : Type u} {F : Type v} {I : Type w}
    [Qf E] [Qk Real E] [Qn F] [Finite I]
    (C : I -> Set E) (hclosed : forall i, IsClosed (C i))
    (hconvex : forall i, Convex Real (C i))
    (U : Set E) (hU : Convex Real U) (hcover : U ⊆ ⋃ i, C i)
    (k : NNReal) (f : E -> F)
    (hf : forall i, Qp k f (C i)) :
    Qp k f U := by
  classical
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let g := AffineMap.lineMap (k := Real) x y
  have hg : Qe g := (_root_.lipschitzWith_lineMap x y).continuous
  have hgU {t : Real} (ht : t ∈ Set.Icc (0 : Real) 1) : g t ∈ U := by
    apply hU.segment_subset hx hy
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  let J (i : I) : Set Real := Set.Icc 0 1 ∩ g ⁻¹' C i
  have dsD (i : I) : Qd (J i) :=
    isCompact_Icc.inter_right ((hclosed i).preimage hg)
  have z0P (i : I) : Convex Real (J i) :=
    (convex_Icc 0 1).inter ((hconvex i).affine_preimage g)
  let S := {i : I | (J i).Nonempty}
  have hS : S.Finite := Set.toFinite S
  let lo (i : I) := sInf (J i)
  let hi (i : I) := sSup (J i)
  have hlo (i : I) (his : i ∈ S) : lo i ∈ J i :=
    (dsD i).sInf_mem his
  have hhi (i : I) (his : i ∈ S) : hi i ∈ J i :=
    (dsD i).sSup_mem his
  have aAb (i : I) (his : i ∈ S) {t : Real}
      (ht : lo i ≤ t ∧ t ≤ hi i) : t ∈ J i :=
    (z0P i).ordConnected.out (hlo i his) (hhi i his) ht
  let T : Finset Real := {0, 1} ∪ hS.toFinset.biUnion (fun i => {lo i, hi i})
  have hT0 : (0 : Real) ∈ T := by simp [T]
  have hT1 : (1 : Real) ∈ T := by simp [T]
  have rP (i : I) (his : i ∈ S) : lo i ∈ T ∧ hi i ∈ T := by
    constructor <;> apply Finset.mem_union_right _ <;>
      apply Finset.mem_biUnion.mpr <;>
      exact ⟨i, hS.mem_toFinset.mpr his, by simp⟩
  have hT (t : Real) (ht : t ∈ T) : t ∈ Set.Icc (0 : Real) 1 := by
    rcases Finset.mem_union.mp ht with ht | ht
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    · obtain ⟨i, his, ht⟩ := Finset.mem_biUnion.mp ht
      have hiS := hS.mem_toFinset.mp his
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact (hlo i hiS).1
      · exact (hhi i hiS).1
  let D : Real := (k : Real) * dist x y
  have hstep (a b : Real) (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
      (hempty : ∀ c ∈ T, ¬(a < c ∧ c < b)) :
      dist (f (g a)) (f (g b)) ≤ (b - a) * D := by
    let t : Real := (a + b) / 2
    have ht : t ∈ Set.Icc (0 : Real) 1 := by
      have ha0 := (hT a ha).1
      have hb1 := (hT b hb).2
      constructor <;> dsimp [t] <;> linarith only [ha0, hb1, hab]
    obtain ⟨i, hit⟩ := Set.mem_iUnion.mp (hcover (hgU ht))
    have hiS : i ∈ S := ⟨t, ht, hit⟩
    have qBD : lo i ≤ t := csInf_le (dsD i).bddBelow ⟨ht, hit⟩
    have bPg : t ≤ hi i := le_csSup (dsD i).bddAbove ⟨ht, hit⟩
    have hla : lo i ≤ a := by
      by_contra hn
      apply hempty (lo i) (rP i hiS).1
      refine ⟨lt_of_not_ge hn, ?_⟩
      dsimp [t] at qBD
      linarith only [qBD, hab]
    have hbh : b ≤ hi i := by
      by_contra hn
      apply hempty (hi i) (rP i hiS).2
      refine ⟨?_, lt_of_not_ge hn⟩
      dsimp [t] at bPg
      linarith only [bPg, hab]
    have hai := (aAb i hiS ⟨hla, hab.le.trans hbh⟩).2
    have hbi := (aAb i hiS ⟨hla.trans hab.le, hbh⟩).2
    have hbound := (hf i).dist_le_mul _ hai _ hbi
    rw [_root_.dist_lineMap_lineMap, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hab.le), neg_sub] at hbound
    simpa only [D, mul_assoc, mul_left_comm] using hbound
  have hchain : ∀ m : Nat, ∀ a b : Real, a ∈ T → b ∈ T → a ≤ b →
      (T.filter (fun t => a < t ∧ t < b)).card = m →
      dist (f (g a)) (f (g b)) ≤ (b - a) * D := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b ha hb hab hm
      rcases eq_or_lt_of_le hab with rfl | hab
      · simp only [dist_self, sub_self, zero_mul, le_refl]
      by_cases he : (T.filter (fun t => a < t ∧ t < b)).Nonempty
      · obtain ⟨c, hc⟩ := he
        have hcT := (Finset.mem_filter.mp hc).1
        have hac := (Finset.mem_filter.mp hc).2.1
        have hcb := (Finset.mem_filter.mp hc).2.2
        have hl : (T.filter (fun t => a < t ∧ t < c)).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
              (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2.trans hcb⟩
          · intro heq
            have hmem := heq.symm ▸ hc
            exact (lt_irrefl c) (Finset.mem_filter.mp hmem).2.2
        have hr : (T.filter (fun t => c < t ∧ t < b)).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro t ht
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
              hac.trans (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2⟩
          · intro heq
            have hmem := heq.symm ▸ hc
            exact (lt_irrefl c) (Finset.mem_filter.mp hmem).2.1
        have hl' := ih _ hl a c ha hcT hac.le rfl
        have hr' := ih _ hr c b hcT hb hcb.le rfl
        have hd := dist_triangle (f (g a)) (f (g c)) (f (g b))
        nlinarith only [hl', hr', hd]
      · apply hstep a b ha hb hab
        intro c hc hmid
        exact he ⟨c, Finset.mem_filter.mpr ⟨hc, hmid⟩⟩
  have hbound := hchain _ 0 1 hT0 hT1 zero_le_one rfl
  simpa only [g, D, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, one_mul] using hbound
end Poincare.Topology
end
section
open Set
open scoped BigOperators InnerProductSpace
universe u v
namespace Poincare.Topology
theorem z0K
    {E : Type u} [Qf E] [InnerProductSpace Real E]
    [FiniteDimensional Real E]
    (s : Finset E) {x : E} (hx : x ∈ convexHull Real (s : Set E))
    (hzero : (0 : E) ∉ convexHull Real (s : Set E)) :
    ∃ t : Finset E, t ⊆ s ∧ t.Nonempty ∧ t.card ≤ Module.finrank Real E ∧
      ∃ y ∈ convexHull Real (t : Set E), ‖y‖ ≤ ‖x‖ := by
  classical
  let C := convexHull Real (s : Set E)
  have hC : Qd C := s.finite_toSet.isCompact_convexHull Real
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show C.Nonempty from ⟨x, hx⟩) hC.isComplete (convex_convexHull Real _) (0 : E)
  have hyne : y ≠ 0 := by
    intro h
    exact hzero (h ▸ hy)
  have hyx : ‖y‖ ≤ ‖x‖ := by
    have hbound : BddBelow (Set.range (fun z : C => ‖(0 : E) - z‖)) :=
      ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩
    have h := hmin.trans_le (ciInf_le hbound (⟨x, hx⟩ : C))
    simpa only [zero_sub, norm_neg] using h
  have hsupport (z : E) (hz : z ∈ C) : ‖y‖ ^ 2 ≤ ⟪y, z⟫_Real := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull Real _) hy).mp
      hmin z hz
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  obtain ⟨I, hI, z, w, hz, hind, ar3, bDH, hwz⟩ :=
    eq_pos_convex_span_of_mem_convexHull hy
  let := hI
  let l : E →ₗ[Real] Real := (innerSL Real y).toLinearMap
  have hly : l y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  have nW (i : I) : l y ≤ l (z i) := by
    rw [hly]
    exact hsupport (z i) (subset_convexHull Real _ (hz (mem_range_self i)))
  have aqO : ∑ i, w i * l (z i) = l y := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l hwz
  have cGi : ∑ i, w i * (l (z i) - l y) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, aqO, bDH,
      one_mul, sub_self]
  have oW (i : I) : l (z i) = l y := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
        mul_nonneg (ar3 j).le (sub_nonneg.mpr (nW j)))).mp cGi i
        (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (ar3 i).ne')
  have z0L : l y ≠ 0 := by
    rw [hly]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hyne)
  have aj7 : LinearIndependent Real z := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hsum : (∑ j, a j) * l y = 0 := by
      have h := congrArg l ha
      simpa only [map_sum, map_smul, smul_eq_mul, oW, ← Finset.sum_mul,
        map_zero] using h
    have ha0 : ∑ j, a j = 0 := (mul_eq_zero.mp hsum).resolve_right z0L
    exact hind.eq_zero_of_sum_eq_zero ha0 ha i (Finset.mem_univ i)
  let t : Finset E := Finset.univ.image z
  have hts : t ⊆ s := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hz (mem_range_self i)
  have hyt : y ∈ convexHull Real (t : Set E) :=
    mem_convexHull_of_exists_fintype w z (fun i => (ar3 i).le) bDH
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hwz
  have htne : t.Nonempty := by
    by_contra h
    have ht : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [ht, Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hyt
  refine ⟨t, hts, htne, ?_, y, hyt, hyx⟩
  calc
    t.card = Fintype.card I := by
      rw [Finset.card_image_of_injective _ hind.injective, Finset.card_univ]
    _ ≤ Module.finrank Real E := aj7.fintype_card_le_finrank
theorem zZP
    {E : Type u} [AddCommGroup E] [Module Real E]
    {F : Type v} [Qf F] [InnerProductSpace Real F]
    [FiniteDimensional Real F]
    (A : E →ᵃ[Real] F) (s : Finset E) (a : Real)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real F →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖)
    (iJ : ∃ x ∈ convexHull Real (s : Set E), ‖A x‖ < a) :
    ∃ x ∈ convexHull Real (s : Set E), A x = 0 := by
  classical
  have hzero : (0 : F) ∈ convexHull Real (↑(s.image A) : Set F) := by
    by_contra hzero
    obtain ⟨x, hx, hxa⟩ := iJ
    have hxA : A x ∈ convexHull Real (↑(s.image A) : Set F) := by
      rw [Finset.coe_image, ← A.image_convexHull]
      exact mem_image_of_mem A hx
    obtain ⟨t, hts, _htne, htcard, y, hyt, hyx⟩ :=
      z0K (s.image A) hxA hzero
    have hpre (q : t) : ∃ p ∈ s, A p = (q : F) :=
      Finset.mem_image.mp (hts q.property)
    choose p hps hpA using hpre
    let r : Finset E := Finset.univ.image p
    have hrs : r ⊆ s := by
      intro z hz
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
      exact hps q
    have cv7 : r.card ≤ Module.finrank Real F := by
      calc
        r.card ≤ Fintype.card t := Finset.card_image_le
        _ = t.card := Fintype.card_coe _
        _ ≤ Module.finrank Real F := htcard
    have f4m : A '' (r : Set E) = (t : Set F) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hw
        rw [hpA q]
        exact q.property
      · intro hz
        exact ⟨p ⟨z, hz⟩, Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_univ _, rfl⟩,
          hpA ⟨z, hz⟩⟩
    have caD : y ∈ A '' convexHull Real (r : Set E) := by
      rw [A.image_convexHull, f4m]
      exact hyt
    obtain ⟨z, hz, hzy⟩ := caD
    have qBB := o8 r hrs cv7 z hz
    rw [hzy] at qBB
    exact (not_lt_of_ge qBB) (hyx.trans_lt hxa)
  rw [Finset.coe_image, ← A.image_convexHull] at hzero
  exact hzero
end Poincare.Topology
end
section
open scoped BigOperators
universe u v
namespace Poincare.Topology
noncomputable def aJm (I : Type u) [PartialOrder I] [Fintype I] :
    Geometry.SimplicialComplex Real (I -> Real) := by
  classical
  let A : PreAbstractSimplicialComplex I :=
    { faces := {s | s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i}
      isRelLowerSet_faces := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        intro t hts ht
        exact ⟨ht, fun i hi j hj => hs.2 i (hts hi) j (hts hj)⟩ }
  refine Geometry.SimplicialComplex.ofAffineIndependent
    (A.map (fun i => Pi.single i (1 : Real))) ?_
  apply (Pi.linearIndependent_single_one I Real).affineIndependent.range.mono
  intro z hz
  simp only [Set.mem_iUnion, Finset.mem_coe] at hz
  obtain ⟨t, ⟨s, hs, rfl⟩, hz⟩ := hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨i, rfl⟩
open scoped Classical in
theorem c33
    (I : Type u) [PartialOrder I] [Fintype I] (t : Finset (I -> Real)) :
    t ∈ (aJm I).faces ↔
      Exists fun s : Finset I => s.Nonempty ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧
        t = s.image (fun i => Pi.single i (1 : Real)) := by
  classical
  change (∃ s : Finset I,
    (s.Nonempty ∧ ∀ i ∈ s, ∀ j ∈ s, i ≤ j ∨ j ≤ i) ∧
      s.image (fun i => Pi.single i (1 : Real)) = t) ↔ _
  constructor
  · rintro ⟨s, ⟨hs, hc⟩, hst⟩
    exact ⟨s, hs, hc, hst.symm⟩
  · rintro ⟨s, hs, hc, hts⟩
    exact ⟨s, ⟨hs, hc⟩, hts.symm⟩
theorem eZj
    (I : Type u) [PartialOrder I] [Fintype I] :
    (aJm I).faces.Finite := by
  classical
  refine (Set.finite_range (fun s : Finset I =>
    s.image (fun i => Pi.single i (1 : Real)))).subset ?_
  intro t ht
  obtain ⟨s, hs, hc, rfl⟩ := (c33 I t).mp ht
  exact Set.mem_range_self s
theorem bQB
    (I : Type u) [PartialOrder I] [Fintype I] (z : I -> Real) :
    z ∈ (aJm I).space ↔
      (forall i, 0 ≤ z i) ∧ (∑ i, z i) = 1 ∧
        (forall i j, z i ≠ 0 -> z j ≠ 0 -> i ≤ j ∨ j ≤ i) := by
  classical
  constructor
  · intro hz
    obtain ⟨t, ht, hzt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨s, hs, hc, rfl⟩ := (c33 I t).mp ht
    have frN : z ∈ stdSimplex Real I := by
      apply convexHull_min _ (convex_stdSimplex Real I) hzt
      intro q hq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      exact single_mem_stdSimplex Real i
    have hsupport (i : I) (hi : z i ≠ 0) : i ∈ s := by
      by_contra his
      apply hi
      have hzero : Convex Real {q : I -> Real | q i = 0} := by
        intro a ha b hb c d hc hd hcd
        change c * a i + d * b i = 0
        rw [ha, hb]
        simp
      apply convexHull_min _ hzero hzt
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      have hij : i ≠ j := fun h => his (h ▸ hj)
      simp only [Set.mem_ofPred_eq, Pi.single_apply, if_neg hij]
    exact ⟨frN.1, frN.2,
      fun i j hi hj => hc i (hsupport i hi) j (hsupport j hj)⟩
  · rintro ⟨hz, hsum, hc⟩
    let s : Finset I := Finset.univ.filter (fun i => z i ≠ 0)
    have hs : s.Nonempty := by
      by_contra hn
      have hz0 : ∀ i, z i = 0 := by
        intro i
        by_contra hi
        exact hn ⟨i, by simp [s, hi]⟩
      simp only [hz0, Finset.sum_const_zero] at hsum
      exact zero_ne_one hsum
    have qBE : ∑ i ∈ s, z i = 1 := by
      calc
        ∑ i ∈ s, z i = ∑ i, z i := by
          apply Finset.sum_subset (Finset.subset_univ s)
          intro i hi his
          simpa only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using his
        _ = 1 := hsum
    have bvj : ∑ i ∈ s, z i • Pi.single i (1 : Real) = z := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero]
      by_cases hj : z j = 0
      · simp [s, hj]
      · simp [s, hj]
    apply Geometry.SimplicialComplex.mem_space_iff.mpr
    refine ⟨s.image (fun i => Pi.single i (1 : Real)), ?_, ?_⟩
    · apply (c33 I _).mpr
      refine ⟨s, hs, ?_, rfl⟩
      intro i hi j hj
      exact hc i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    · rw [← bvj, ← Finset.centerMass_eq_of_sum_1 _ _ qBE]
      apply Finset.centerMass_mem_convexHull
      · exact fun i hi => hz i
      · rw [qBE]
        exact zero_lt_one
      · intro i hi
        exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
theorem f4o
    (I : Type u) [PartialOrder I] [Fintype I]
    (r : I -> Nat) (hr : Qo r) (a b : Nat)
    (hb : forall i, a ≤ r i ∧ r i ≤ b) :
    ∀ t ∈ (aJm I).faces, t.card ≤ b + 1 - a := by
  classical
  intro t ht
  obtain ⟨s, hs, hc, rfl⟩ := (c33 I t).mp ht
  have hinj : Set.InjOn r (s : Set I) := by
    intro i hi j hj hij
    rcases hc i hi j hj with hle | hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · exact ((ne_of_lt (hr hlt)) hij).elim
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq.symm
      · exact ((ne_of_lt (hr hlt)) hij.symm).elim
  calc
    (s.image (fun i => Pi.single i (1 : Real))).card = s.card :=
      Finset.card_image_of_injective s (Pi.linearIndependent_single_one I Real).injective
    _ = (s.image r).card := (Finset.card_image_iff.mpr hinj).symm
    _ ≤ (Finset.Icc a b).card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr (hb i)
    _ = b + 1 - a := Nat.card_Icc a b
noncomputable def a3o
    (I : Type u) [PartialOrder I] [Fintype I]
    {E : Type v} [Qf E] [Qk Real E] (c : I -> E) :
    C((aJm I).space, E) where
  toFun z := ∑ i, z.val i • c i
  continuous_toFun := continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
end Poincare.Topology
end
section
open Set Metric
open scoped BigOperators
universe u
namespace Poincare.Topology
open scoped Classical in
theorem zZ4
    {E : Type u} [Qf E] [Qk Real E]
    (s : Finset E) (v : E) (hv : v ∈ s) (a : Real) (ha : 0 < a)
    (halt : a ≤ infDist v (affineSpan Real ((s.erase v : Finset E) : Set E) : Set E))
    (w : E → Real) (hsum : ∑ x ∈ s, w x = 0) :
    |w v| ≤ ‖∑ x ∈ s, w x • x‖ / a := by
  classical
  by_cases hwv : w v = 0
  · rw [hwv, abs_zero]
    exact div_nonneg (norm_nonneg _) ha.le
  have hrest : ∑ x ∈ s.erase v, w x = -w v := by
    have h := Finset.add_sum_erase s w hv
    rw [hsum] at h
    linarith
  let c (x : E) : Real := -(w v)⁻¹ * w x
  have qBF : ∑ x ∈ s.erase v, c x = 1 := by
    simp only [c, ← Finset.mul_sum, hrest, neg_mul_neg, inv_mul_cancel₀ hwv]
  let y : E := ∑ x ∈ s.erase v, c x • x
  have hy : y ∈ affineSpan Real ((s.erase v : Finset E) : Set E) := by
    have h := affineCombination_mem_affineSpan_image qBF
      (s' := (s.erase v : Set E)) (fun x hx hnot => (hnot hx).elim) (fun x : E => x)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ qBF] at h
    simpa only [Set.image_id'] using h
  have hwy : w v • y = -(∑ x ∈ s.erase v, w x • x) := by
    dsimp [y]
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [smul_smul]
    have hcoef : w v * c x = -w x := by
      dsimp [c]
      field_simp
    rw [hcoef, neg_smul]
  have hu : ∑ x ∈ s, w x • x = w v • (v - y) := by
    rw [smul_sub, hwy, sub_neg_eq_add, Finset.add_sum_erase s (fun x => w x • x) hv]
  have hdist : a ≤ ‖v - y‖ :=
    halt.trans ((infDist_le_dist_of_mem hy).trans_eq (dist_eq_norm _ _))
  apply (le_div_iff₀ ha).mpr
  calc
    |w v| * a ≤ |w v| * ‖v - y‖ := mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
    _ = ‖∑ x ∈ s, w x • x‖ := by rw [hu, norm_smul, Real.norm_eq_abs]
end Poincare.Topology
end
section
open scoped NNReal Topology
namespace Poincare.Topology
theorem zZN {N : Nat}
    (T : Submodule Real (Qa Real (Fin N)))
    (F : Qa Real (Fin 3) -> Qa Real (Fin N))
    (L : Qa Real (Fin 3) ≃L[Real] T)
    (c : Qa Real (Fin 3)) (R : Real) (hR : 0 < R)
    (a : NNReal)
    (ha : a < ‖(L.symm : T →L[Real] Qa Real (Fin 3))‖₊⁻¹)
    (hF : ApproximatesLinearOn F
      (T.subtypeL.comp (L : Qa Real (Fin 3) →L[Real] T))
      (Metric.ball c (2 * R)) a) :
    let b : NNReal := ‖(L.symm : T →L[Real] Qa Real (Fin 3))‖₊⁻¹ - a
    ∃ g : Qc T (Qa Real (Fin 3)),
      g.source = Metric.ball 0 ((b : Real) * R) ∧
      g 0 = c ∧
      g.target ⊆ Metric.ball c (2 * R) ∧
      (∀ v ∈ g.source, T.orthogonalProjectionOnto (F (g v) - F c) = v) ∧
      Qp (a * b⁻¹)
        (fun v : T => F (g v) - F c - (v : Qa Real (Fin N))) g.source ∧
      (∀ q ∈ Metric.ball c (2 * R),
        ‖T.orthogonalProjectionOnto (F q - F c)‖ < (b : Real) * R → q ∈ g.target) := by
  classical
  let b : NNReal := ‖(L.symm : T →L[Real] Qa Real (Fin 3))‖₊⁻¹ - a
  let Q : Qa Real (Fin 3) -> T :=
    fun z => T.orthogonalProjectionOnto (F z - F c)
  have hQc : Q c = 0 := by simp [Q]
  have hQ : ApproximatesLinearOn Q
      (L : Qa Real (Fin 3) →L[Real] T) (Metric.ball c (2 * R)) a := by
    intro z hz w hw
    have heq : Q z - Q w - L (z - w) =
        T.orthogonalProjectionOnto (F z - F w - (L (z - w) : Qa Real (Fin N))) := by
      simp only [Q, map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
      abel
    change ‖Q z - Q w - L (z - w)‖ ≤ (a : Real) * ‖z - w‖
    rw [heq]
    exact (T.norm_orthogonalProjectionOnto_apply_le _).trans (hF z hz w hw)
  let e := hQ.toOpenPartialHomeomorph Q (Metric.ball c (2 * R)) (Or.inr ha)
    Metric.isOpen_ball
  let B : Set T := Metric.ball 0 ((b : Real) * R)
  have hc : c ∈ e.source := by
    change c ∈ Metric.ball c (2 * R)
    exact Metric.mem_ball_self (by linarith)
  have hB : B ⊆ e.target := by
    have hclosed : Metric.closedBall c R ⊆ Metric.ball c (2 * R) := by
      intro z hz
      change dist z c < 2 * R
      exact (Metric.mem_closedBall.mp hz).trans_lt (by linarith)
    have hin := hQ.closedBall_subset_target (Or.inr ha) Metric.isOpen_ball hR.le hclosed
    have cTi : Metric.closedBall (0 : T) ((b : Real) * R) ⊆ e.target := by
      simpa only [hQc, b, NNReal.coe_sub ha.le] using hin
    exact Set.Subset.trans Metric.ball_subset_closedBall cTi
  let g : Qc T (Qa Real (Fin 3)) :=
    e.symm.restrOpen B Metric.isOpen_ball
  have hsource : g.source = B := by
    change e.target ∩ B = B
    exact Set.inter_eq_right.mpr hB
  have htarget : g.target ⊆ Metric.ball c (2 * R) := by
    intro z hz
    exact hz.1
  have aAt (v : T) (hv : v ∈ g.source) : Q (g v) = v := by
    apply e.right_inv
    exact hv.1
  refine ⟨g, hsource, ?_, htarget, aAt, ?_, ?_⟩
  · change e.symm 0 = c
    rw [← hQc]
    exact e.left_inv hc
  · rw [lipschitzOnWith_iff_norm_sub_le]
    intro v hv w hw
    have hx := htarget (g.map_source hv)
    have hy := htarget (g.map_source hw)
    have hdist : ‖g v - g w‖ ≤ (b⁻¹ : NNReal) * ‖v - w‖ := by
      have h := (hQ.antilipschitz (Or.inr ha)).le_mul_dist ⟨g v, hx⟩ ⟨g w, hy⟩
      change dist (g v) (g w) ≤ (b⁻¹ : NNReal) * dist (Q (g v)) (Q (g w)) at h
      simpa only [aAt v hv, aAt w hw, dist_eq_norm] using h
    have hv' : T.starProjection (F (g v) - F c) = (v : Qa Real (Fin N)) :=
      congrArg Subtype.val (aAt v hv)
    have hw' : T.starProjection (F (g w) - F c) = (w : Qa Real (Fin N)) :=
      congrArg Subtype.val (aAt w hw)
    have hdiff : T.starProjection (F (g v) - F (g w)) =
        (v : Qa Real (Fin N)) - (w : Qa Real (Fin N)) := by
      calc
        T.starProjection (F (g v) - F (g w)) =
            T.starProjection ((F (g v) - F c) - (F (g w) - F c)) := by
          congr 1
          abel
        _ = _ := by rw [map_sub, hv', hw']
    have hL : Tᗮ.starProjection (L (g v - g w) : Qa Real (Fin N)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (L (g v - g w)).property
    have zL :
        (F (g v) - F c - (v : Qa Real (Fin N))) -
          (F (g w) - F c - (w : Qa Real (Fin N))) =
        Tᗮ.starProjection
          (F (g v) - F (g w) - (L (g v - g w) : Qa Real (Fin N))) := by
      rw [map_sub, hL, sub_zero, Submodule.starProjection_orthogonal_val, hdiff]
      abel
    calc
      ‖(F (g v) - F c - (v : Qa Real (Fin N))) -
          (F (g w) - F c - (w : Qa Real (Fin N)))‖ =
          ‖Tᗮ.starProjection
            (F (g v) - F (g w) - (L (g v - g w) : EuclideanSpace Real (Fin N)))‖ := by rw [zL]
      _ ≤ ‖F (g v) - F (g w) - (L (g v - g w) : Qa Real (Fin N))‖ :=
        Tᗮ.norm_starProjection_apply_le _
      _ ≤ (a : Real) * ‖g v - g w‖ := hF (g v) hx (g w) hy
      _ ≤ (a : Real) * ((b⁻¹ : NNReal) * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left hdist a.coe_nonneg
      _ = ((a * b⁻¹ : NNReal) : Real) * ‖v - w‖ := by
        simp only [NNReal.coe_mul, mul_assoc]
  · intro q hq hnorm
    change q ∈ Metric.ball c (2 * R) ∧ Q q ∈ B
    exact ⟨hq, by simpa only [B, Metric.mem_ball, dist_zero_right] using hnorm⟩
end Poincare.Topology
end
section
open Set Metric
open scoped BigOperators
universe u
namespace Poincare.Topology
open scoped Classical in
theorem zZn
    {E : Type u} [Qf E] [Qk Real E]
    (s : Finset E) (hs : 2 ≤ s.card) (S : Set E) (z : E) (hzS : z ∈ S)
    (w : E → Real) (hw : ∀ v ∈ s, 0 ≤ w v) (bDH : ∑ v ∈ s, w v = 1)
    (hwz : ∑ v ∈ s, w v • v = z)
    (a D : Real) (hD : 0 < D)
    (hdiam : diam (convexHull Real (s : Set E)) ≤ D)
    (o8 : ∀ v ∈ s, ∀ y ∈ convexHull Real ((s.erase v : Finset E) : Set E),
      a ≤ infDist y S) :
    ∀ v ∈ s, a / D ≤ w v := by
  classical
  have hz : z ∈ convexHull Real (s : Set E) :=
    Finset.mem_convexHull'.mpr ⟨w, hw, bDH, hwz⟩
  have hbounded := (s.finite_toSet.isCompact_convexHull Real).isBounded
  intro v hv
  have hwv : 0 ≤ w v := hw v hv
  have hsum : w v + ∑ u ∈ s.erase v, w u = 1 := by
    rw [Finset.add_sum_erase _ _ hv, bDH]
  have afv6 : 0 ≤ ∑ u ∈ s.erase v, w u :=
    Finset.sum_nonneg (fun u hu => hw u (Finset.mem_of_mem_erase hu))
  have zZo : w v ≤ 1 := by linarith
  have zZp : ∑ u ∈ s.erase v, w u = 1 - w v := by linarith
  have n8 (y : E) (hy : y ∈ convexHull Real ((s.erase v : Finset E) : Set E)) :
      y ∈ convexHull Real (s : Set E) := convexHull_mono (Finset.erase_subset _ _) hy
  have f4l : v ∈ convexHull Real (s : Set E) := subset_convexHull Real _ hv
  apply (div_le_iff₀ hD).mpr
  rcases eq_or_lt_of_le zZo with dnz | kUA
  · have ibf : ∑ u ∈ s.erase v, w u = 0 := by linarith
    have hzero : ∀ u ∈ s.erase v, w u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun u hu => hw u (Finset.mem_of_mem_erase hu))).mp ibf
    have zZq : ∑ u ∈ s.erase v, w u • u = 0 :=
      Finset.sum_eq_zero (fun u hu => by rw [hzero u hu, zero_smul])
    have hzv : z = v := by
      rw [← hwz, ← Finset.add_sum_erase _ _ hv, zZq, dnz, one_smul, add_zero]
    have hne : (s.erase v).Nonempty := by
      apply Finset.card_pos.mp
      have hcard := Finset.card_erase_add_one hv
      omega
    obtain ⟨y, hy⟩ := hne
    have gPe := subset_convexHull Real (s.erase v : Set E) hy
    calc
      a ≤ infDist y S := o8 v hv y gPe
      _ ≤ dist y z := infDist_le_dist_of_mem hzS
      _ ≤ D := (dist_le_diam_of_mem hbounded (n8 y gPe) hz).trans hdiam
      _ = w v * D := by rw [dnz, one_mul]
  · have zZr : 0 < ∑ u ∈ s.erase v, w u := by linarith
    let y : E := (s.erase v).centerMass w id
    have hy : y ∈ convexHull Real ((s.erase v : Finset E) : Set E) :=
      (s.erase v).centerMass_mem_convexHull
        (fun u hu => hw u (Finset.mem_of_mem_erase hu)) zZr (fun u hu => hu)
    have al5 : (1 - w v) • y = ∑ u ∈ s.erase v, w u • u := by
      dsimp [y, Finset.centerMass]
      rw [zZp, smul_smul, mul_inv_cancel₀ (by linarith : 1 - w v ≠ 0), one_smul]
    have zZs : z = w v • v + (1 - w v) • y := by
      rw [al5]
      exact hwz.symm.trans (Finset.add_sum_erase s (fun u => w u • u) hv).symm
    have hyz : y - z = w v • (y - v) := by
      rw [zZs]
      module
    have hdist : dist y z = w v * dist y v := by
      rw [dist_eq_norm, hyz, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hwv, dist_eq_norm]
    calc
      a ≤ infDist y S := o8 v hv y hy
      _ ≤ dist y z := infDist_le_dist_of_mem hzS
      _ = w v * dist y v := hdist
      _ ≤ w v * D := mul_le_mul_of_nonneg_left
        ((dist_le_diam_of_mem hbounded (n8 y hy) f4l).trans hdiam) hwv
open scoped Classical in
theorem zZt
    {E : Type u} [Qf E] [Qk Real E]
    (s : Finset E) (hs : 2 ≤ s.card) (S : Set E) (z : E)
    (hz : z ∈ convexHull Real (s : Set E)) (hzS : z ∈ S)
    (a D : Real) (hD : 0 < D)
    (hdiam : diam (convexHull Real (s : Set E)) ≤ D)
    (o8 : ∀ v ∈ s, ∀ y ∈ convexHull Real ((s.erase v : Finset E) : Set E),
      a ≤ infDist y S) :
    ∃ w : E → Real, (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v) = 1 ∧
      (∑ v ∈ s, w v • v) = z ∧ ∀ v ∈ s, a / D ≤ w v := by
  obtain ⟨w, hw, bDH, hwz⟩ := Finset.mem_convexHull'.mp hz
  exact ⟨w, hw, bDH, hwz,
    zZn s hs S z hzS w hw bDH hwz
      a D hD hdiam o8⟩
end Poincare.Topology
end
section
noncomputable section
open Set Metric
open scoped NNReal
universe u
namespace Poincare.Topology
theorem zZf
    {E : Type u} [Qf E] [InnerProductSpace Real E]
    [FiniteDimensional Real E]
    (T : Submodule Real E) [T.HasOrthogonalProjection]
    (p : E) (r R : Real) (hr : 0 < r) (hrR : r ≤ R)
    (f : T → E) (kappa : NNReal) (aaS : kappa < 1)
    (zL : ∀ v : T, ‖v‖ ≤ R → ‖f v - p - (v : E)‖ ≤ r)
    (hlip : Qp kappa
      (fun v : T => f v - p - (v : E)) (closedBall 0 R)) :
    ∃ v : T, ‖v‖ ≤ r ∧ T.orthogonalProjectionOnto (f v - p) = 0 ∧
      ∀ w : T, ‖w‖ ≤ R → T.orthogonalProjectionOnto (f w - p) = 0 → w = v := by
  let error (v : T) : E := f v - p - (v : E)
  let S : Set T := closedBall 0 r
  have r8 (v : T) : T.orthogonalProjectionOnto (error v) =
      T.orthogonalProjectionOnto (f v - p) - v := by
    simp only [error, map_sub, T.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hsource (v : S) : ‖(v : T)‖ ≤ R :=
    (mem_closedBall_zero_iff.mp v.property).trans hrR
  let H : S → S := fun v => ⟨-T.orthogonalProjectionOnto (error v), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_neg]
    exact (T.norm_orthogonalProjectionOnto_apply_le _).trans (zL v (hsource v))⟩
  have hH : ContractingWith kappa H := by
    refine ⟨aaS, LipschitzWith.of_dist_le_mul ?_⟩
    intro v w
    change dist (-T.orthogonalProjectionOnto (error v))
      (-T.orthogonalProjectionOnto (error w)) ≤ (kappa : Real) * dist (v : T) (w : T)
    rw [dist_neg_neg]
    calc
      dist (T.orthogonalProjectionOnto (error v))
          (T.orthogonalProjectionOnto (error w)) ≤ dist (error v) (error w) := by
        rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact T.norm_orthogonalProjectionOnto_apply_le _
      _ ≤ (kappa : Real) * dist (v : T) (w : T) :=
        hlip.dist_le_mul v (mem_closedBall_zero_iff.mpr (hsource v))
          w (mem_closedBall_zero_iff.mpr (hsource w))
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let v0 : S := ⟨0, mem_closedBall_self hr.le⟩
  obtain ⟨v, hv, _⟩ := hH.exists_fixedPoint v0 (edist_ne_top _ _)
  have nT : -T.orthogonalProjectionOnto (error v) = (v : T) :=
    congrArg Subtype.val hv
  have heq : T.orthogonalProjectionOnto (f (v : T) - p) = 0 := by
    have h : T.orthogonalProjectionOnto (error v) = -(v : T) :=
      (neg_eq_iff_eq_neg).mp nT
    rw [r8] at h
    exact sub_eq_neg_self.mp h
  refine ⟨v, mem_closedBall_zero_iff.mp v.property, heq, ?_⟩
  intro w hw hweq
  have hwp : -T.orthogonalProjectionOnto (error w) = w := by
    rw [r8, hweq, zero_sub, neg_neg]
  have hwr : ‖w‖ ≤ r := by
    rw [← hwp, norm_neg]
    exact (T.norm_orthogonalProjectionOnto_apply_le _).trans (zL w hw)
  let w' : S := ⟨w, mem_closedBall_zero_iff.mpr hwr⟩
  have mxJ : Function.IsFixedPt H w' := Subtype.ext hwp
  exact congrArg Subtype.val (hH.fixedPoint_unique' mxJ hv)
end Poincare.Topology
end
end
section
open Set
namespace Continuous
variable {X : Type*} [Qb X] [T2Space X] {K : Set X} {f : X → X}
theorem adwZ (hf : Qe f) (hK : Qd K)
    (hfix : ∀ x, x ∉ K → f x = x) : IsClosedMap f := by
  intro F hF
  have nT : IsClosed {x | f x = x} := isClosed_eq hf continuous_id
  have himage : f '' F = f '' (F ∩ K) ∪ (F ∩ {x | f x = x}) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
      · right
        rw [hfix x hxK]
        exact ⟨hx, hfix x hxK⟩
    · rintro (⟨x, ⟨hx, _⟩, rfl⟩ | ⟨hy, hfy⟩)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, hfy⟩
  rw [himage]
  exact ((hK.inter_left hF).image hf).isClosed.union (hF.inter nT)
end Continuous
namespace Homeomorph
variable {X : Type*} [Qb X] {U K : Set X}
theorem l4L (e : X ≃ₜ X)
    (hU : IsPreconnected U) (hfix : ∀ x, x ∉ U → e x = x) (x : X) :
    e '' connectedComponent x = connectedComponent x := by
  have xO : connectedComponent (e x) = connectedComponent x := by
    by_cases hx : x ∈ U
    · have hex : e x ∈ U := by
        by_contra he
        have heq : e x = x := e.injective (hfix (e x) he)
        exact he (heq.symm ▸ hx)
      exact (connectedComponent_eq (hU.subset_connectedComponent hx hex)).symm
    · rw [hfix x hx]
  have hi := e.image_connectedComponentIn (s := univ) (x := x) (mem_univ x)
  simpa only [image_univ, e.surjective.range_eq, connectedComponentIn_univ, xO] using hi
private noncomputable def extendEquiv (e : U ≃ₜ U) : Equiv.Perm X := by
  classical
  exact Equiv.Perm.extendDomain e.toEquiv (Equiv.refl U)
private theorem extendEquiv_apply (e : U ≃ₜ U) (x : U) :
    extendEquiv e x = (e x : X) := by
  classical
  exact Equiv.Perm.extendDomain_apply_image e.toEquiv (Equiv.refl U) x
private theorem adw0 (e : U ≃ₜ U) {x : X} (hx : x ∉ U) :
    extendEquiv e x = x := by
  classical
  exact Equiv.Perm.extendDomain_apply_not_subtype e.toEquiv (Equiv.refl U) hx
private theorem rXy (e : U ≃ₜ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∉ K) :
    extendEquiv e x = x := by
  by_cases hU : x ∈ U
  · rw [show x = ((⟨x, hU⟩ : U) : X) from rfl, extendEquiv_apply, hfix _ hx]
  · exact adw0 e hU
private theorem rXz (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) :
    Qe (extendEquiv e) := by
  have lU : Qg (extendEquiv e) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : U.domRestrict (extendEquiv e) = fun x : U => (e x : X) := by
      funext x
      exact extendEquiv_apply e x
    rw [heq]
    exact continuous_subtype_val.comp e.continuous
  have abY : Qg (extendEquiv e) Kᶜ := by
    apply continuous_id.continuousOn.congr
    intro x hx
    exact rXy e hfix hx
  have hcover : U ∪ Kᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    exact or_iff_not_imp_right.mpr (fun hx => hKU (not_not.mp hx))
  rw [← continuousOn_univ, ← hcover]
  exact lU.union_of_isOpen abY hU hK.isOpen_compl
noncomputable def ntL (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) : X ≃ₜ X where
  toEquiv := extendEquiv e
  continuous_toFun := rXz e hU hK hKU hfix
  continuous_invFun := by
    change Qe (extendEquiv e.symm)
    apply rXz e.symm hU hK hKU
    intro x hx
    apply e.injective
    rw [e.apply_symm_apply, hfix x hx]
@[simp] theorem adw1 (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) (x : U) :
    e.ntL hU hK hKU hfix x = (e x : X) :=
  extendEquiv_apply e x
theorem adw2 (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∉ K) :
    e.ntL hU hK hKU hfix x = x :=
  rXy e hfix hx
noncomputable def j83 [T2Space X] (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : Qd K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) : X ≃ₜ X :=
  e.ntL hU hK.isClosed hKU hfix
@[simp] theorem qBG [T2Space X] (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : Qd K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) (x : U) :
    e.j83 hU hK hKU hfix x = (e x : X) :=
  adw1 e hU hK.isClosed hKU hfix x
theorem qBH [T2Space X] (e : U ≃ₜ U) (hU : IsOpen U)
    (hK : Qd K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : X) ∉ K → e x = x) {x : X} (hx : x ∉ K) :
    e.j83 hU hK hKU hfix x = x :=
  adw2 e hU hK.isClosed hKU hfix hx
end Homeomorph
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qb X] [Qb Y]
    (e : Qc X Y) {D : Set X}
theorem dUd (hD : D ⊆ e.source) : e.IsImage D (e '' D) := by
  intro z hz
  rw [e.image_eq_target_inter_inv_preimage hD]
  simp only [mem_inter_iff, mem_preimage, e.left_inv hz, e.map_source hz, true_and]
theorem gRr (hD : closure D ⊆ e.source) :
    e '' frontier D = e.target ∩ frontier (e '' D) := by
  have hh := (e.dUd (subset_closure.trans hD)).frontier.image_eq
  rwa [inter_eq_right.mpr (frontier_subset_closure.trans hD)] at hh
theorem fqD [T2Space Y] (hD : IsOpen D)
    (hcompact : Qd (closure D)) (hsource : closure D ⊆ e.source) :
    IsOpen (e '' D) ∧ Qd (closure (e '' D)) ∧
      closure (e '' D) = e '' closure D ∧ frontier (e '' D) = e '' frontier D := by
  have hs : D ⊆ e.source := subset_closure.trans hsource
  have hi := e.dUd hs
  have hc := hcompact.image_of_continuousOn (e.continuousOn.mono hsource)
  have hct : closure (e '' D) ⊆ e.target := by
    apply Subset.trans (b := e '' closure D) _
      (image_subset_iff.mpr fun _ hz => e.map_source (hsource hz))
    exact closure_minimal (image_mono subset_closure) hc.isClosed
  have hcl : closure (e '' D) = e '' closure D := by
    have hh := hi.closure.image_eq
    rw [inter_eq_right.mpr hsource, inter_eq_right.mpr hct] at hh
    exact hh.symm
  have cW : frontier (e '' D) = e '' frontier D := by
    have hh := hi.frontier.image_eq
    rw [inter_eq_right.mpr (frontier_subset_closure.trans hsource),
      inter_eq_right.mpr (frontier_subset_closure.trans hct)] at hh
    exact hh.symm
  exact ⟨e.isOpen_image_of_subset_source hD hs, hcl.symm ▸ hc, hcl, cW⟩
end OpenPartialHomeomorph
end
section
open Set Topology
namespace Poincare
theorem adwY
    {X Y : Type*} [Qb X] [Qb Y] [T2Space Y]
    {f : X → Y} (hf : Qe f) (I : Set Y) [CompactlyCoherentSpace I]
    {K : Set X} (hK : Qd K) (hsub : f ⁻¹' I ⊆ K) :
    IsProperMap (I.restrictPreimage f) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨hf.restrictPreimage, fun C hC => ?_⟩
  rw [IsEmbedding.subtypeVal.isCompact_iff, image_val_preimage_restrictPreimage]
  apply hK.of_isClosed_subset ((hC.image continuous_subtype_val).isClosed.preimage hf)
  rintro x ⟨y, hy, heq⟩
  apply hsub
  change f x ∈ I
  rw [← heq]
  exact y.property
theorem kF2
    {X : Type*} [Qb X] {f : X → ℝ}
    (hf : Qe f) (I : Set ℝ) {K : Set X}
    (hK : Qd K) (hsub : f ⁻¹' I ⊆ K) :
    IsProperMap (I.restrictPreimage f) :=
  adwY hf I hK hsub
end Poincare
end
section
open Set Metric Topology
open scoped NNReal
namespace Poincare.Topology
theorem wwO
    {X : Type*} [Qi X] [ProperSpace X] {U : Set X}
    (o : U) {r : ℝ} (hsub : closedBall o.val r ⊆ U) :
    Qd (closedBall o r) := by
  exact IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall o.val r)
    (by simpa only [Subtype.range_coe_subtype, ofPred_mem_eq] using hsub)
theorem wv2
    {X Y ι : Type*} [Qb X] [Qi Y]
    {Z : ι → Type*} [∀ i, Qi (Z i)]
    {f : X → Y} (hf : IsOpenEmbedding f)
    {V : Set X} (hV : IsOpen V) {K : Set Y} (hK : Qd K)
    (hKV : K ⊆ f '' V)
    (e : ∀ i, Z i → X) (o : ∀ i, Z i) {C : ℝ≥0}
    (he : ∀ i, LipschitzWith C (f ∘ e i)) (hcenter : ∀ i, f (e i (o i)) ∈ K) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, e i '' closedBall (o i) r ⊆ V := by
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open (hf.isOpenMap V hV) hKV
  let r := δ / (2 * ((C : ℝ) + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hCr : (C : ℝ) * r < δ := by
    have hpos : 0 < 2 * ((C : ℝ) + 1) := by positivity
    dsimp [r]
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    nlinarith [C.coe_nonneg]
  refine ⟨r, hr, ?_⟩
  rintro i _ ⟨z, hz, rfl⟩
  have hdist : dist (f (e i z)) (f (e i (o i))) < δ :=
    ((he i).dist_le_mul z (o i)).trans_lt
      ((mul_le_mul_of_nonneg_left hz C.coe_nonneg).trans_lt hCr)
  obtain ⟨x, hx, heq⟩ := hδV (mem_thickening_iff.mpr ⟨_, hcenter i, hdist⟩)
  exact hf.injective heq ▸ hx
end Poincare.Topology
end
section
noncomputable section
open Set TopologicalSpace
universe u
namespace Poincare.Topology
def bZj (a b : Fin 3 → ℝ) :
    Set (Qa ℝ (Fin 3)) :=
  {x | ∀ i, a i < x i ∧ x i < b i}
theorem adHp (a b : Fin 3 → ℝ) :
    IsOpen (bZj a b) := by
  have heq : bZj a b =
      ⋂ i : Fin 3, (fun x : Qa ℝ (Fin 3) => x i) ⁻¹'
        Ioo (a i) (b i) := by
    ext x
    simp [bZj]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
theorem adHq (a b : Fin 3 → ℝ) :
    (bZj a b).Nonempty ↔ ∀ i, a i < b i := by
  constructor
  · rintro ⟨x, hx⟩ i
    exact (hx i).1.trans (hx i).2
  · intro h
    refine ⟨WithLp.toLp 2 (fun i => (a i + b i) / 2), ?_⟩
    intro i
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
    constructor <;> linarith [h i]
private def adHr (a b : ℝ) (hab : a < b) : Ioo a b ≃ₜ ℝ := by
  have hp : 0 < (b - a) / 2 := by linarith
  let e := affineHomeomorph ((b - a) / 2) ((a + b) / 2) hp.ne'
  have he : e '' Ioo (-1 : ℝ) 1 = Ioo a b := by
    convert affineHomeomorph_image_Ioo ((b - a) / 2) ((a + b) / 2) (-1) 1 hp using 1
    congr 1 <;> ring
  exact ((e.image (Ioo (-1 : ℝ) 1)).trans (Homeomorph.setCongr he)).symm.trans
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm
private def adHs (a b : Fin 3 → ℝ) :
    bZj a b ≃ₜ (∀ i : Fin 3, Ioo (a i) (b i)) where
  toFun x i := ⟨x.val i, x.property i⟩
  invFun y := ⟨WithLp.toLp 2 (fun i => (y i : ℝ)), fun i => (y i).property⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    funext i
    rfl
  continuous_toFun := continuous_pi fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous.comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
def adHt (a b : Fin 3 → ℝ)
    (h : (bZj a b).Nonempty) :
    bZj a b ≃ₜ Qa ℝ (Fin 3) :=
  (adHs a b).trans
    ((Homeomorph.piCongrRight fun i => adHr (a i) (b i)
      ((adHq a b).mp h i)).trans
      (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm)
theorem r06 (a b c d : Fin 3 → ℝ) :
    bZj a b ∩ bZj c d =
      bZj (fun i => max (a i) (c i)) (fun i => min (b i) (d i)) := by
  ext x
  simp only [bZj, mem_inter_iff, mem_ofPred_eq, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨hab, hcd⟩ i
    exact ⟨⟨(hab i).1, (hcd i).1⟩, ⟨(hab i).2, (hcd i).2⟩⟩
  · intro h
    exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩
theorem adHu {U : Set (Qa ℝ (Fin 3))}
    (hU : IsOpen U) {x : Qa ℝ (Fin 3)} (hx : x ∈ U) :
    ∃ a b : Fin 3 → ℝ, x ∈ bZj a b ∧
      bZj a b ⊆ U := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hn : e '' U ∈ nhds (e x) := (e.isOpenMap U hU).mem_nhds ⟨x, hx, rfl⟩
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨s, t, ht, hsub⟩ := hn
  have ahM : ∀ i : Fin 3, ∃ l r : ℝ, e x i ∈ Ioo l r ∧ Ioo l r ⊆ t i :=
    fun i => mem_nhds_iff_exists_Ioo_subset.mp (ht i)
  choose a b hab cQ using ahM
  refine ⟨a, b, hab, ?_⟩
  intro y hy
  have hy' : e y ∈ e '' U := hsub fun i _ => cQ i (hy i)
  exact e.injective.mem_set_image.mp hy'
end Poincare.Topology
end
end
section
open Set Metric
namespace Poincare
theorem r07
    {X : Type*} [Qi X] {f : X → ℝ} {x : X} {T c : ℝ}
    (hcompact : Qd (closedBall x T)) (hT : 0 < T) (hc : 0 ≤ c)
    (hf : Qg f (closedBall x T))
    (aLC : ∀ y ∈ ball x T, ∀ s : ℝ, 0 < s →
      ∃ z, dist y z < s ∧ c * dist y z < f z - f y) :
    ∃ q, dist x q = T ∧ c * T ≤ f q - f x := by
  have hx : x ∈ closedBall x T := mem_closedBall_self hT.le
  have nwz : Qg (fun y => f y - c * dist x y) (closedBall x T) :=
    hf.sub ((continuous_const.mul (continuous_const.dist continuous_id)).continuousOn)
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn ⟨x, hx⟩ nwz
  have hqle : dist x q ≤ T := by simpa only [mem_closedBall, dist_comm] using hq
  have fq : dist x q = T := by
    apply le_antisymm hqle
    by_contra! hlt
    obtain ⟨z, hqz, nwA⟩ := aLC q
      (by simpa only [mem_ball, dist_comm] using hlt) (T - dist x q) (sub_pos.mpr hlt)
    have hz : z ∈ closedBall x T := by
      rw [mem_closedBall, dist_comm]
      have htri := dist_triangle x q z
      linarith
    have nwB : f z - c * dist x z ≤ f q - c * dist x q := hmax hz
    have htri : dist x z - dist x q ≤ dist q z := by
      linarith only [dist_triangle x q z]
    have hmul := mul_le_mul_of_nonneg_left htri hc
    nlinarith only [nwB, hmul, nwA]
  refine ⟨q, fq, ?_⟩
  have hvalue : f x - c * dist x x ≤ f q - c * dist x q := hmax hx
  simp only [dist_self, mul_zero, sub_zero, fq] at hvalue
  linarith only [hvalue]
theorem kT6
    {X : Type*} [Qi X] (p : X) {x : X} {T c : ℝ}
    (hcompact : Qd (closedBall x T)) (hT : 0 < T) (hc : 0 ≤ c)
    (aLC : ∀ y ∈ ball x T, ∀ s : ℝ, 0 < s →
      ∃ z, dist y z < s ∧ c * dist y z < dist p z - dist p y) :
    ∃ q, dist x q = T ∧ dist p x + dist x q - dist p q ≤ (1 - c) * T := by
  obtain ⟨q, hq, hvalue⟩ := r07
    (f := fun y => dist p y) hcompact hT hc
    (continuous_const.dist continuous_id).continuousOn aLC
  refine ⟨q, hq, ?_⟩
  rw [hq]
  nlinarith only [hvalue]
end Poincare
end
section
open Set Metric Filter
open scoped Topology
namespace Poincare.Topology
theorem f2Q
    {X : Type*} [Qb X] [CompactSpace X]
    {h : X → Real} (hh : Qe h) {c : Real}
    {U : Set X} (hU : IsOpen U) (oW : h ⁻¹' {c} ⊆ U) :
    ∃ δ : Real, 0 < δ ∧ h ⁻¹' Icc (c - δ) (c + δ) ⊆ U := by
  have ae3 : ∀ᶠ t in 𝓝 c, ∀ x ∈ h ⁻¹' {t}, x ∈ U :=
    hh.isClosedMap.eventually_nhds_fiber c (fun x hx => hU.mem_nhds (oW hx))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ae3
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx
  apply hball (show h x ∈ ball c ε from ?_) x rfl
  rw [mem_ball, Real.dist_eq]
  have habs : |h x - c| ≤ ε / 2 :=
    abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact habs.trans_lt (by linarith)
end Poincare.Topology
end
section
set_option autoImplicit true
namespace Poincare
open Filter Set
open scoped ENNReal NNReal
universe u
variable {X : Type u}
theorem cOd [Qq X] [PreconnectedSpace X]
    (x y : X) : edist x y ≠ ∞ := by
  have hclopen : IsClopen (Metric.eball y ∞) :=
    ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have huniv : Metric.eball y ∞ = univ :=
    hclopen.eq_univ ⟨y, Metric.mem_eball_self ENNReal.coe_lt_top⟩
  have hx : x ∈ Metric.eball y ∞ := by rw [huniv]; trivial
  exact hx.ne
theorem ibk
    (d₀ d₁ : Qq X) (p : X)
    (hcomplete : @CompleteSpace X d₀.toUniformSpace)
    (afe : @Continuous X X d₀.toUniformSpace.toTopologicalSpace
      d₁.toUniformSpace.toTopologicalSpace id)
    (hfinite : ∀ x : X, d₁.edist x p ≠ ∞)
    (acM : ∀ R : ℝ≥0, ∃ C : ℝ≥0, ∀ x y : X,
      d₁.edist x p ≤ R → d₁.edist y p ≤ R →
      d₀.edist x y ≤ C * d₁.edist x y) :
    @CompleteSpace X d₁.toUniformSpace := by
  let : Qq X := d₁
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨N₀, hN₀⟩ := EMetric.cauchySeq_iff'.mp hu 1 zero_lt_one
  let R : ℝ≥0 := 1 + (d₁.edist (u N₀) p).toNNReal
  have huR : ∀ n ≥ N₀, d₁.edist (u n) p ≤ R := by
    intro n hn
    calc
      d₁.edist (u n) p ≤ d₁.edist (u n) (u N₀) + d₁.edist (u N₀) p :=
        d₁.edist_triangle _ _ _
      _ ≤ 1 + d₁.edist (u N₀) p := add_le_add (hN₀ n hn).le le_rfl
      _ = R := by simp [R, ENNReal.coe_toNNReal (hfinite (u N₀))]
  obtain ⟨C, hC⟩ := acM R
  have lRa := EMetric.cauchySeq_iff.mp hu
  have abE : ∃ x, Tendsto u atTop
      (@nhds X d₀.toUniformSpace.toTopologicalSpace x) := by
    let : Qq X := d₀
    let : CompleteSpace X := hcomplete
    apply cauchySeq_tendsto_of_complete
    rw [EMetric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := lRa (ε / C) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
    refine ⟨max N₀ N, fun m hm n hn ↦ ?_⟩
    apply lt_of_le_of_lt (hC _ _ (huR m ((le_max_left _ _).trans hm))
      (huR n ((le_max_left _ _).trans hn)))
    exact ENNReal.mul_lt_of_lt_div' (hN m ((le_max_right _ _).trans hm)
      n ((le_max_right _ _).trans hn))
  obtain ⟨x, hx⟩ := abE
  exact ⟨x, (@Continuous.tendsto X X d₀.toUniformSpace.toTopologicalSpace
    d₁.toUniformSpace.toTopologicalSpace id afe x).comp hx⟩
end Poincare
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Poincare.b9C
variable {M : Type*} [Qi M]
theorem adHB
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : Qg γ (Icc a b)) (hv : BoundedVariationOn γ (Icc a b)) :
    Qg (variationOnFromTo γ (Icc a b) a) (Icc a b) := by
  intro t ht
  apply continuousWithinAt_iff_continuous_left'_right'.mpr
  constructor
  · simpa only [ContinuousWithinAt, dist_self, sub_zero] using
      variationOnFromTo.tendsto_left (left_mem_Icc.mpr hab) ht
        hv.locallyBoundedVariationOn ((hc t ht).mono inter_subset_left)
  · simpa only [ContinuousWithinAt, dist_self, add_zero] using
      variationOnFromTo.tendsto_right (left_mem_Icc.mpr hab) ht
        hv.locallyBoundedVariationOn ((hc t ht).mono inter_subset_left)
theorem lgl
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : Qg γ (Icc a b)) (hv : BoundedVariationOn γ (Icc a b)) :
    ∃ η : ℝ → M,
      η 0 = γ a ∧ η (eVariationOn γ (Icc a b)).toReal = γ b ∧
      η '' Icc 0 (eVariationOn γ (Icc a b)).toReal = γ '' Icc a b ∧
      HasUnitSpeedOn η (Icc 0 (eVariationOn γ (Icc a b)).toReal) ∧
      Qp 1 η (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
  let η := naturalParameterization γ (Icc a b) a
  let v := variationOnFromTo γ (Icc a b) a
  have hv0 : v a = 0 := variationOnFromTo.self _ _ _
  have hv1 : v b = (eVariationOn γ (Icc a b)).toReal := by
    simp only [v, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  have himage : v '' Icc a b = Icc 0 (eVariationOn γ (Icc a b)).toReal := by
    rw [← hv0, ← hv1]
    exact (adHB hab hc hv).image_Icc_of_monotoneOn hab
      (variationOnFromTo.monotoneOn hv.locallyBoundedVariationOn (left_mem_Icc.mpr hab))
  have yA : ∀ t ∈ Icc a b, η (v t) = γ t := fun t ht =>
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hv.locallyBoundedVariationOn
      (left_mem_Icc.mpr hab) ht)
  have hunit : HasUnitSpeedOn η (Icc 0 (eVariationOn γ (Icc a b)).toReal) := by
    rw [← himage]
    exact has_unit_speed_naturalParameterization γ hv.locallyBoundedVariationOn
      (left_mem_Icc.mpr hab)
  refine ⟨η, ?_, ?_, ?_, hunit, ?_⟩
  · rw [← hv0]
    exact yA a (left_mem_Icc.mpr hab)
  · rw [← hv1]
    exact yA b (right_mem_Icc.mpr hab)
  · rw [← himage, image_image]
    exact image_congr yA
  · intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · simpa only [edist_comm] using this ht hs (le_of_not_ge hst)
    have hbound := eVariationOn.edist_le η
      (show s ∈ Icc 0 (eVariationOn γ (Icc a b)).toReal ∩ Icc s t from ⟨hs, le_rfl, hst⟩)
      (show t ∈ Icc 0 (eVariationOn γ (Icc a b)).toReal ∩ Icc s t from ⟨ht, hst, le_rfl⟩)
    have aRK := hunit hs ht
    dsimp only [HasUnitSpeedOn, HasConstantSpeedOnWith] at hunit
    simpa only [aRK, NNReal.coe_one, ENNReal.coe_one, one_mul, edist_dist,
      Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] using hbound
theorem adHC
    {η : ℝ → M} {L : ℝ} (hL : 0 ≤ L)
    (hlip : Qp 1 η (Icc 0 L))
    (j6 : dist (η 0) (η L) = L) :
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, dist (η s) (η t) = |s - t| := by
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this t ht s hs (le_of_not_ge hst)
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have h1 : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hst' := hlip.dist_le_mul s hs t ht
  have hleft := hlip.dist_le_mul 0 h0 s hs
  have hright := hlip.dist_le_mul t ht L h1
  simp only [NNReal.coe_one, one_mul, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hst), neg_sub] at hst'
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg hs.1] at hleft
  simp only [NNReal.coe_one, one_mul, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at hright
  have htri := dist_triangle (η 0) (η s) (η L)
  have jgj := dist_triangle (η s) (η t) (η L)
  rw [j6] at htri
  rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  linarith
theorem adHA
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hc : Qg γ (Icc a b))
    (hmin : eVariationOn γ (Icc a b) = edist (γ a) (γ b)) :
    ∃ η : ℝ → M,
      η 0 = γ a ∧ η (dist (γ a) (γ b)) = γ b ∧
      η '' Icc 0 (dist (γ a) (γ b)) = γ '' Icc a b ∧
      HasUnitSpeedOn η (Icc 0 (dist (γ a) (γ b))) ∧
      (∀ s ∈ Icc 0 (dist (γ a) (γ b)), ∀ t ∈ Icc 0 (dist (γ a) (γ b)),
        dist (η s) (η t) = |s - t|) := by
  have hv : BoundedVariationOn γ (Icc a b) := by
    rw [BoundedVariationOn, hmin]
    exact edist_ne_top _ _
  obtain ⟨η, h0, h1, himage, hunit, hlip⟩ := lgl hab hc hv
  have hL : (eVariationOn γ (Icc a b)).toReal = dist (γ a) (γ b) := by
    rw [hmin, ← dist_edist]
  rw [hL] at h1 himage hunit hlip
  refine ⟨η, h0, h1, himage, hunit,
    adHC dist_nonneg hlip ?_⟩
  rw [h0, h1]
end Poincare.b9C
end
end
section
set_option autoImplicit true
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Poincare.b9C
variable {X : Type*} [Qi X]
private theorem adHw
    (hsplit : ∀ x y : X, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
      ∃ z : X, dist x z = r ∧ dist z y = dist x y - r)
    (n : ℕ) (x y : X) (r : ℝ) (hr : 0 ≤ r) (hxy : dist x y = n * r) :
    ∃ f : ℕ → X, f 0 = x ∧ f n = y ∧
      ∀ i ≤ n, ∀ j ≤ n, dist (f i) (f j) = |(i : ℝ) - j| * r := by
  induction n generalizing x y with
  | zero =>
    have h : x = y := dist_eq_zero.mp (by simpa using hxy)
    refine ⟨fun _ => x, rfl, h, ?_⟩
    intro i hi j hj
    have : i = 0 := Nat.eq_zero_of_le_zero hi
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    simp_all
  | succ n ih =>
    obtain ⟨z, hxz, hzy⟩ := hsplit x y (n * r) (mul_nonneg (by positivity) hr)
      (by rw [hxy, Nat.cast_succ]; nlinarith)
    have eaB : dist z y = r := by rw [hxy, Nat.cast_succ] at hzy; nlinarith
    obtain ⟨f, hf0, hfn, hf⟩ := ih x z hxz
    let g : ℕ → X := fun i => if i ≤ n then f i else y
    have mD (i : ℕ) (hi : i ≤ n) :
        dist (f i) y = ((n + 1 : ℕ) - (i : ℝ)) * r := by
      have hin : (i : ℝ) ≤ n := by exact_mod_cast hi
      have hix := hf 0 (Nat.zero_le n) i hi
      have hiz := hf i hi n le_rfl
      simp only [hf0, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i)] at hix
      rw [hfn, abs_of_nonpos (sub_nonpos.mpr hin)] at hiz
      have hu := dist_triangle (f i) z y
      have hl := dist_triangle x (f i) y
      rw [hiz, eaB] at hu
      rw [hxy, hix, Nat.cast_succ] at hl
      norm_num only [Nat.cast_add, Nat.cast_one]
      nlinarith
    refine ⟨g, by simp [g, hf0], by simp [g], ?_⟩
    intro i hi j hj
    by_cases hin : i ≤ n <;> by_cases hjn : j ≤ n
    · simpa [g, hin, hjn] using hf i hin j hjn
    · have hj' : j = n + 1 := le_antisymm hj (Nat.succ_le_of_lt (Nat.lt_of_not_ge hjn))
      subst j
      have hir : (i : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hi
      simp only [g, if_pos hin, Nat.add_one_le_iff, lt_self_iff_false, if_false]
      rw [abs_of_nonpos (sub_nonpos.mpr hir), neg_sub]
      exact mD i hin
    · have hi' : i = n + 1 := le_antisymm hi (Nat.succ_le_of_lt (Nat.lt_of_not_ge hin))
      subst i
      have hjr : (j : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hj
      simp only [g, if_pos hjn, Nat.add_one_le_iff, lt_self_iff_false, if_false]
      rw [abs_of_nonneg (sub_nonneg.mpr hjr), dist_comm]
      exact mD j hjn
    · have hi' : i = n + 1 := le_antisymm hi (Nat.succ_le_of_lt (Nat.lt_of_not_ge hin))
      have hj' : j = n + 1 := le_antisymm hj (Nat.succ_le_of_lt (Nat.lt_of_not_ge hjn))
      simp [hi', hj']
theorem pkw [ProperSpace X]
    (hsplit : ∀ x y : X, ∀ r : ℝ, 0 ≤ r → r ≤ dist x y →
      ∃ z : X, dist x z = r ∧ dist z y = dist x y - r)
    (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ s) (γ t) = |s - t| * dist x y := by
  classical
  have fjW (n : ℕ) := adHw hsplit (n + 1) x y
    (dist x y / (n + 1)) (div_nonneg dist_nonneg (by positivity))
    (by push_cast; field_simp)
  choose f hf0 hf1 lIM using fjW
  let σ : ℕ → ℝ → X := fun n t => f n ⌊t * (n + 1)⌋₊
  have hindex (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ⌊t * (n + 1)⌋₊ ≤ n + 1 := by
    apply Nat.floor_le_of_le
    push_cast
    nlinarith [ht.2]
  have r08 (n : ℕ) (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
      (ht : t ∈ Icc (0 : ℝ) 1) :
      dist (σ n s) (σ n t) =
        |(⌊s * (n + 1)⌋₊ : ℝ) / (n + 1) -
          (⌊t * (n + 1)⌋₊ : ℝ) / (n + 1)| * dist x y := by
    change dist (f n _) (f n _) = _
    rw [lIM n _ (hindex n s hs) _ (hindex n t ht)]
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    ring
  have hσ0 (n : ℕ) : σ n 0 = x := by simpa [σ] using hf0 n
  have hσ1 (n : ℕ) : σ n 1 = y := by
    simpa only [σ, one_mul, ← Nat.cast_add_one, Nat.floor_natCast] using hf1 n
  have abP (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      σ n t ∈ closedBall x (dist x y) := by
    rw [mem_closedBall]
    conv_lhs => rw [← hσ0 n, r08 n t 0 ht (by norm_num)]
    simp only [zero_mul, Nat.floor_zero, Nat.cast_zero, zero_div, sub_zero]
    rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
    apply mul_le_of_le_one_left dist_nonneg
    apply (div_le_one (by positivity)).mpr
    have := hindex n t ht
    exact_mod_cast this
  have hlim : ∀ t : ℝ, ∃ a : X, t ∈ Icc (0 : ℝ) 1 →
      Tendsto (fun n => σ n t) (hyperfilter ℕ : Filter ℕ) (𝓝 a) := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have hmem : closedBall x (dist x y) ∈ (hyperfilter ℕ).map (fun n => σ n t) := by
        change ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), σ n t ∈ closedBall x (dist x y)
        exact Eventually.of_forall (fun n => abP n t ht)
      obtain ⟨a, _, ha⟩ := (isCompact_closedBall x (dist x y)).ultrafilter_le_nhds' _ hmem
      rw [Ultrafilter.coe_map] at ha
      exact ⟨a, fun _ => ha⟩
    · exact ⟨x, fun h => (ht h).elim⟩
  choose γ hγ using hlim
  have hfloor (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun n : ℕ => (⌊t * (n + 1)⌋₊ : ℝ) / (n + 1))
        (hyperfilter ℕ : Filter ℕ) (𝓝 t) := by
    exact (tendsto_nat_floor_mul_div_atTop ht).comp
      ((tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop (R := ℝ))).mono_left Nat.hyperfilter_le_atTop)
  refine ⟨γ, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique ((hγ 0 (by norm_num)).congr (fun n => hσ0 n))
      tendsto_const_nhds
  · exact tendsto_nhds_unique ((hγ 1 (by norm_num)).congr (fun n => hσ1 n))
      tendsto_const_nhds
  · intro s hs t ht
    have h₁ := (hγ s hs).dist (hγ t ht)
    have h₂ := ((hfloor s hs.1).sub (hfloor t ht.1)).abs.mul_const (dist x y)
    exact tendsto_nhds_unique h₁ (h₂.congr (fun n => (r08 n s t hs ht).symm))
end Poincare.b9C
end
end
section
open Set
open scoped ENNReal
namespace Poincare
theorem jno
    {X : Type*} [Qq X] (s : Set X) {ε : ℝ≥0∞}
    (hε : 0 < ε) (N : ℕ)
    (hbound : ∀ S : Finset X, (↑S : Set X) ⊆ s →
      (↑S : Set X).Pairwise (fun x y => ε ≤ edist x y) → S.card ≤ N) :
    ∃ S : Finset X, (↑S : Set X) ⊆ s ∧ S.card ≤ N ∧
      (↑S : Set X).Pairwise (fun x y => ε ≤ edist x y) ∧
      ∀ x ∈ s, ∃ y ∈ S, edist x y < ε := by
  classical
  let A : Set (Finset X) := {S | (↑S : Set X) ⊆ s ∧
    (↑S : Set X).Pairwise (fun x y => ε ≤ edist x y)}
  have hfinite : (Finset.card '' A).Finite := by
    apply (Set.finite_le_nat N).subset
    rintro _ ⟨S, hS, rfl⟩
    exact hbound S hS.1 hS.2
  obtain ⟨S, hS, hmax⟩ := hfinite.exists_maximalFor' Finset.card A
    ⟨∅, by simp [A]⟩
  refine ⟨S, hS.1, hbound S hS.1 hS.2, hS.2, ?_⟩
  intro x hx
  by_contra! hcover
  have hxS : x ∉ S := by
    intro hxS
    have h := hcover x hxS
    exact hε.not_ge (by simpa using h)
  have hins : insert x S ∈ A := by
    refine ⟨?_, ?_⟩
    · simpa only [Finset.coe_insert, insert_subset_iff] using ⟨hx, hS.1⟩
    · rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hS.2, fun y hy _ => ⟨hcover y hy,
        by simpa only [edist_comm] using hcover y hy⟩⟩
  have hc := hmax hins (Finset.card_le_card (Finset.subset_insert x S))
  rw [Finset.card_insert_of_notMem hxS] at hc
  omega
end Poincare
end
section
set_option autoImplicit true
open Set Filter Topology
open scoped Topology
namespace Poincare.GromovHausdorff
universe u
theorem r1b {X : Type*} [Qi X]
    (δ : ℝ) (hδ : 0 < δ) (x : X) :
    ∃ L : Set X,
      x ∈ L ∧
      (∀ y : X, ∃ z ∈ L, dist y z < δ) ∧
      (∀ ⦃u v : X⦄, u ∈ L → v ∈ L → u ≠ v → δ ≤ dist u v) := by
  let P : Set (Set X) :=
    {L | x ∈ L ∧ ∀ ⦃u v : X⦄, u ∈ L → v ∈ L → u ≠ v → δ ≤ dist u v}
  have hstart : ({x} : Set X) ∈ P := by
    constructor
    · exact mem_singleton x
    · intro u v hu hv huv
      have hu' : u = x := mem_singleton_iff.mp hu
      have hv' : v = x := mem_singleton_iff.mp hv
      exact (huv (hu'.trans hv'.symm)).elim
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc hcn
    let ub : Set X := ⋃₀ c
    refine ⟨ub, ?_, ?_⟩
    · constructor
      · obtain ⟨s, hs⟩ := hcn
        exact mem_sUnion_of_mem ((hc hs).1) hs
      · intro u v hu hv huv
        obtain ⟨s, hs, hus⟩ := mem_sUnion.mp hu
        obtain ⟨t, ht, hvt⟩ := mem_sUnion.mp hv
        have horder : s ⊆ t ∨ t ⊆ s := by
          by_cases hst : s = t
          · exact Or.inl (hst ▸ Subset.rfl)
          · exact hcc hs ht hst
        rcases horder with hst | hts
        · exact (hc ht).2 (hst hus) hvt huv
        · exact (hc hs).2 hus (hts hvt) huv
    · intro s hs
      exact subset_sUnion_of_mem hs
  obtain ⟨L, hsub, hmax⟩ := zorn_subset_nonempty P hchain ({x} : Set X) hstart
  have hLP : L ∈ P := hmax.prop
  refine ⟨L, hLP.1, ?_, hLP.2⟩
  intro y
  by_contra hnot
  have acH : ∀ z ∈ L, δ ≤ dist y z := by
    intro z hz
    exact le_of_not_gt (fun hlt => hnot ⟨z, hz, hlt⟩)
  have bVI : insert y L ∈ P := by
    refine ⟨mem_insert_of_mem y hLP.1, ?_⟩
    intro u v hu hv huv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact (huv rfl).elim
      · exact acH v hv
    · rcases hv with rfl | hv
      · rw [dist_comm]
        exact acH u hu
      · exact hLP.2 hu hv huv
  have hEq : insert y L = L := hmax.eq_of_superset bVI (subset_insert y L)
  have hyL : y ∈ L := by
    rw [← hEq]
    exact mem_insert y L
  exact hnot ⟨y, hyL, by simpa using hδ⟩
structure r1c where
  carrier : Type*
  metric : Qi carrier
instance (X : r1c) : Qi X.carrier := X.metric
structure axe where
  carrier : Type u
  metric : Qi carrier
  base : carrier
instance (X : axe) : Qi X.carrier := X.metric
structure cdS where
  carrier : Type*
  metric : Qi carrier
  compact : CompactSpace carrier
  nonempty : Nonempty carrier
  base : carrier
namespace cdS
instance (X : cdS) : Qi X.carrier := X.metric
instance (X : cdS) : CompactSpace X.carrier := X.compact
instance (X : cdS) : Nonempty X.carrier := X.nonempty
end cdS
structure beS
    (X : ℕ → axe.{u}) (Y : axe.{u}) where
  ambient : ℕ → r1c.{u}
  left : ∀ k, (X k).carrier → (ambient k).carrier
  right : ∀ k, Y.carrier → (ambient k).carrier
  bgE : ∀ k, Isometry (left k)
  beU : ∀ k, Isometry (right k)
  dL5 : ∀ k, left k (X k).base = right k Y.base
  e6X :
    Tendsto (fun k => @Metric.hausdorffDist (ambient k).carrier inferInstance
      (Set.range (left k)) (Set.range (right k))) atTop (𝓝 0)
end Poincare.GromovHausdorff
end
section
open Set Metric
namespace Poincare
theorem tov {X : Type*} [Qi X]
    [CompleteSpace X] [LocallyCompactSpace X]
    (hsplit : ∀ x y : X, ∀ r ε : ℝ, 0 < r → 0 < ε → r < dist x y →
      ∃ z, dist x z ≤ r ∧ dist z y < dist x y - r + ε) : ProperSpace X := by
  constructor
  intro x R
  let S : Set ℝ := {r | Qd (closedBall x r)}
  obtain ⟨r₀, hr₀, hc₀⟩ := exists_isCompact_closedBall x
  have hS : S.Nonempty := ⟨r₀, hc₀⟩
  have aFo : ¬ BddAbove S := by
    intro hb
    let a := sSup S
    have hr₀a : r₀ ≤ a := le_csSup hb hc₀
    have ha : 0 < a := hr₀.trans_le hr₀a
    have hca : Qd (closedBall x a) := by
      apply TotallyBounded.isCompact_of_isClosed _ isClosed_closedBall
      apply Metric.totallyBounded_iff.mpr
      intro ε hε
      have hmax : max (a - ε / 3) (r₀ / 2) < a := by
        apply max_lt <;> linarith
      obtain ⟨r, hcr, hr⟩ := (lt_csSup_iff hb hS).mp hmax
      have hrpos : 0 < r := by
        have := (le_max_right (a - ε / 3) (r₀ / 2)).trans_lt hr
        linarith
      have har : a - ε / 3 < r := (le_max_left _ _).trans_lt hr
      obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp hcr.totallyBounded
        (ε / 3) (by linarith)
      refine ⟨t, ht, ?_⟩
      intro y hy
      have hxy : dist x y ≤ a := by simpa [dist_comm] using hy
      have iJ : ∃ z ∈ closedBall x r, dist y z < 2 * ε / 3 := by
        by_cases hyr : dist x y ≤ r
        · exact ⟨y, by simpa [dist_comm] using hyr, by simp; linarith⟩
        · obtain ⟨z, hxz, hzy⟩ := hsplit x y r (ε / 3) hrpos (by linarith)
            (lt_of_not_ge hyr)
          refine ⟨z, by simpa [dist_comm] using hxz, ?_⟩
          rw [dist_comm]
          linarith
      obtain ⟨z, hz, hyz⟩ := iJ
      obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.mp (hcover hz)
      refine mem_iUnion₂.mpr ⟨w, hwt, ?_⟩
      have y8H : dist z w < ε / 3 := hzw
      have := dist_triangle y z w
      change dist y w < ε
      linarith
    obtain ⟨δ, hδ, hcδ⟩ := hca.exists_isCompact_cthickening
    have abo : Qd (closedBall x (a + δ / 2)) := by
      refine hcδ.of_isClosed_subset isClosed_closedBall ?_
      intro y hy
      have hxy : dist x y ≤ a + δ / 2 := by simpa [dist_comm] using hy
      by_cases hya : dist x y ≤ a
      · apply self_subset_cthickening (closedBall x a)
        simpa [dist_comm] using hya
      · obtain ⟨z, hxz, hzy⟩ := hsplit x y a (δ / 2) ha (by linarith)
          (lt_of_not_ge hya)
        apply mem_cthickening_of_dist_le y z δ (closedBall x a)
        · simpa [dist_comm] using hxz
        · rw [dist_comm]
          linarith
    have hle : a + δ / 2 ≤ a := le_csSup hb abo
    linarith
  obtain ⟨r, hcr, hRr⟩ := not_bddAbove_iff.mp aFo R
  exact hcr.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hRr.le)
end Poincare
end
section
set_option autoImplicit true
open Set
namespace Metric
theorem sxY
    {X : Type*} [Qn X] {A E U : Set X}
    (hU : IsOpen U) (hAE : A ⊆ E) (hAU : A ⊆ U)
    {b q : ℝ} (hb : 0 < b) (hq : 0 < q)
    (hsep : ∀ x ∈ A, ∀ y ∈ E, dist x y < q → y ∈ A)
    (adr : ∀ x ∈ A, closedBall x b ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ V ⊆ U ∧ V ∩ E = A ∧
      ∀ x ∈ A, closedBall x (min (b / 2) (q / 8)) ⊆ V := by
  refine ⟨U ∩ thickening (q / 4) A, hU.inter isOpen_thickening, inter_subset_left, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨hyV, hyE⟩
      obtain ⟨x, hx, hxy⟩ := mem_thickening_iff.mp hyV.2
      exact hsep x hx y hyE (by rw [dist_comm]; linarith)
    · intro x hx
      exact ⟨⟨hAU hx, self_subset_thickening (by positivity) A hx⟩, hAE hx⟩
  · intro x hx y hy
    have hxy := mem_closedBall.mp hy
    refine ⟨adr x hx (mem_closedBall.mpr ?_), mem_thickening_iff.mpr ⟨x, hx, ?_⟩⟩
    · exact hxy.trans ((min_le_left _ _).trans (by linarith))
    · exact hxy.trans_lt ((min_le_right _ _).trans_lt (by linarith))
end Metric
end
section
open Set
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qb X]
omit [Qb X] in
theorem nxI {f g : ℝ → X}
    (hf : InjOn f (Icc (0 : ℝ) 1))
    (hfg : f '' Icc (0 : ℝ) 1 ∩ g '' Icc (0 : ℝ) 1 ⊆ {f 0, f 1}) :
    Disjoint (f '' Ioo (0 : ℝ) 1) (g '' Icc (0 : ℝ) 1) := by
  apply disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ hg
  rcases Set.mem_insert_iff.mp (hfg ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, hg⟩) with h | h
  · have heq := hf ⟨ht.1.le, ht.2.le⟩ (by norm_num) h
    exact ht.1.ne' heq
  · have heq := hf ⟨ht.1.le, ht.2.le⟩ (by norm_num) (mem_singleton_iff.mp h)
    exact ht.2.ne heq
end Poincare.Topology
end
section
open Set
open scoped Matrix
namespace Poincare.Topology.Plane
theorem dQE (p q : Qa ℝ (Fin 2)) :
    ∃ l : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ,
      Function.Surjective l ∧ segment ℝ p q ⊆ {z | l z = 0} := by
  let coordinate (i : Fin 2) : Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap).toAffineMap
  by_cases hx : q 0 = p 0
  · let l := coordinate 0 - AffineMap.const ℝ (Qa ℝ (Fin 2)) (p 0)
    refine ⟨l, ?_, ?_⟩
    · intro y
      refine ⟨WithLp.toLp 2 ![y + p 0, 0], ?_⟩
      simp [l, coordinate]
    · apply (convex_singleton (0 : ℝ)).affine_preimage l |>.segment_subset
      · simp [l, coordinate]
      · simp [l, coordinate, hx]
  · let m : ℝ := (q 1 - p 1) / (q 0 - p 0)
    let l := coordinate 1 - AffineMap.const ℝ (Qa ℝ (Fin 2)) (p 1) -
      m • (coordinate 0 - AffineMap.const ℝ (Qa ℝ (Fin 2)) (p 0))
    have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨l, ?_, ?_⟩
    · intro y
      refine ⟨WithLp.toLp 2 ![p 0, y + p 1], ?_⟩
      simp [l, coordinate]
    · apply (convex_singleton (0 : ℝ)).affine_preimage l |>.segment_subset
      · simp [l, coordinate]
      · simp [l, coordinate, m, div_mul_cancel₀ _ hne]
theorem jw8 {I : Type*} [Finite I]
    (a b : I → Qa ℝ (Fin 2)) {s : Set (Qa ℝ (Fin 2))}
    (hs : s ⊆ ⋃ i, segment ℝ (a i) (b i)) :
    ∃ lines : List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧ s ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
  classical
  let := Fintype.ofFinite I
  choose l hl hcover using fun i => dQE (a i) (b i)
  refine ⟨Finset.univ.toList.map l, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
    exact hl i
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hz)
    exact mem_iUnion.mpr ⟨l i, mem_iUnion.mpr
      ⟨List.mem_map.mpr ⟨i, by simp, rfl⟩, hcover i hi⟩⟩
theorem gvZ {I : Type*} [Finite I]
    (s : I → Set (Qa ℝ (Fin 2)))
    (h : ∀ i, ∃ lines : List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ),
      (∀ l ∈ lines, Function.Surjective l) ∧ s i ⊆ ⋃ l ∈ lines, {z | l z = 0}) :
    ∃ lines : List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ), (∀ l ∈ lines, Function.Surjective l) ∧
      (⋃ i, s i) ⊆ ⋃ l ∈ lines, {z | l z = 0} := by
  classical
  let := Fintype.ofFinite I
  choose lines hsurj hcover using h
  refine ⟨Finset.univ.toList.flatMap lines, ?_, ?_⟩
  · intro l hl
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hl
    exact hsurj i l hi
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp (hcover i hi)
    obtain ⟨hl, hz⟩ := mem_iUnion.mp hl
    exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr
      ⟨List.mem_flatMap.mpr ⟨i, by simp, hl⟩, hz⟩⟩
end Poincare.Topology.Plane
end
section
open Set
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
noncomputable def g19 (f : ℝ → ℝ) (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := f a + ((f b - f a) / (b - a)) * (t - a)
  linear := ((f b - f a) / (b - a)) • LinearMap.id
  map_vadd' := by
    intro t s
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring
theorem adEF (f : ℝ → ℝ) (a b t : ℝ) :
    g19 f a b t =
      AffineMap.lineMap (f a) (f b) ((t - a) / (b - a)) := by
  simp only [g19, AffineMap.coe_mk, AffineMap.lineMap_apply,
    smul_eq_mul, vadd_eq_add, vsub_eq_sub]
  ring
@[simp] theorem adEG (f : ℝ → ℝ) (a b : ℝ) :
    (g19 f a b).linear 1 = (f b - f a) / (b - a) := by
  simp [g19]
theorem adEH
    {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hf : Ql ℝ 1 f U)
    {a b : ℝ} (hab : a < b) (hI : Icc a b ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ) (piece : Fin n → ℝ →ᵃ[ℝ] ℝ),
      0 < n ∧ Qo c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      (∀ i, piece i (c i.castSucc) = f (c i.castSucc) ∧
        piece i (c i.succ) = f (c i.succ)) ∧
      (∀ i t, piece i t = f (c i.castSucc) +
        ((f (c i.succ) - f (c i.castSucc)) / (c i.succ - c i.castSucc)) *
          (t - c i.castSucc)) ∧
      (∀ i t, t ∈ Icc (c i.castSucc) (c i.succ) →
        |piece i t - f t| < ε ∧ |(piece i).linear 1 - deriv f t| < ε) := by
  have hfc : Qg f (Icc a b) := hf.continuousOn.mono hI
  have hdc : Qg (deriv f) (Icc a b) :=
    (hf.continuousOn_deriv_of_isOpen hU (by norm_num)).mono hI
  obtain ⟨δf, hδf, adEJ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hfc) ε hε
  obtain ⟨δd, hδd, lbr⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hdc) ε hε
  let δ := min δf δd
  have hδ : 0 < δ := lt_min hδf hδd
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hnpos : (0 : ℝ) < n := (div_pos (sub_pos.mpr hab) hδ).trans hn
  have hnzero : (n : ℝ) ≠ 0 := hnpos.ne'
  let d : ℝ := (b - a) / n
  have akF : 0 < d := div_pos (sub_pos.mpr hab) hnpos
  have hdδ : d < δ := by
    apply (div_lt_iff₀ hnpos).mpr
    have h := (div_lt_iff₀ hδ).mp hn
    nlinarith
  let c (i : Fin (n + 1)) : ℝ := a + (i : ℝ) * d
  have hc : Qo c := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    simpa only [c, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_right hcast akF) a
  have hca : c 0 = a := by simp [c]
  have hcb : c (Fin.last n) = b := by
    dsimp [c, d]
    field_simp
    ring
  have hcell (i : Fin n) : Icc (c i.castSucc) (c i.succ) ⊆ Icc a b := by
    intro t ht
    constructor
    · rw [← hca]
      exact (hc.monotone (Fin.zero_le i.castSucc)).trans ht.1
    · rw [← hcb]
      exact ht.2.trans (hc.monotone (Fin.le_last i.succ))
  have hstep (i : Fin n) : c i.succ - c i.castSucc = d := by
    simp only [c, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hdist (i : Fin n) {s t : ℝ}
      (hs : s ∈ Icc (c i.castSucc) (c i.succ))
      (ht : t ∈ Icc (c i.castSucc) (c i.succ)) : dist s t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hstep i, hdδ, hs.1, hs.2, ht.1, ht.2]
  let piece (i : Fin n) := g19 f (c i.castSucc) (c i.succ)
  refine ⟨n, c, piece, by exact_mod_cast hnpos, hc, hca, hcb, ?_, fun _ _ => rfl, ?_⟩
  · intro i
    constructor
    · simp [piece, g19]
    · change f (c i.castSucc) +
        ((f (c i.succ) - f (c i.castSucc)) / (c i.succ - c i.castSucc)) *
          (c i.succ - c i.castSucc) = f (c i.succ)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hc Fin.castSucc_lt_succ).ne')]
      ring
  · intro i t ht
    have hlt := hc (Fin.castSucc_lt_succ (i := i))
    have hleft : c i.castSucc ∈ Icc (c i.castSucc) (c i.succ) := left_mem_Icc.mpr hlt.le
    have hright : c i.succ ∈ Icc (c i.castSucc) (c i.succ) := right_mem_Icc.mpr hlt.le
    constructor
    · have j6 {s : ℝ} (hs : s ∈ Icc (c i.castSucc) (c i.succ)) :
          f s ∈ Ioo (f t - ε) (f t + ε) := by
        have he := adEJ s (hcell i hs) t (hcell i ht)
          ((hdist i hs ht).trans_le (min_le_left _ _))
        rw [Real.dist_eq, abs_lt] at he
        constructor <;> linarith [he.1, he.2]
      have aqP : piece i t ∈ Ioo (f t - ε) (f t + ε) := by
        rw [show piece i t = AffineMap.lineMap (f (c i.castSucc)) (f (c i.succ))
          ((t - c i.castSucc) / (c i.succ - c i.castSucc)) from
            adEF f _ _ t]
        apply (convex_Ioo (f t - ε) (f t + ε)).lineMap_mem (j6 hleft) (j6 hright)
        have hp : 0 < c i.succ - c i.castSucc := sub_pos.mpr hlt
        exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hp.le,
          (div_le_one hp).mpr (sub_le_sub_right ht.2 _)⟩
      rw [abs_lt]
      constructor <;> linarith [aqP.1, aqP.2]
    · obtain ⟨s, hs, hslope⟩ := exists_deriv_eq_slope f hlt
        (hfc.mono (hcell i))
        ((hf.differentiableOn (by norm_num)).mono
          ((Ioo_subset_Icc_self.trans (hcell i)).trans hI))
      have he := lbr s (hcell i (Ioo_subset_Icc_self hs)) t (hcell i ht)
        ((hdist i (Ioo_subset_Icc_self hs) ht).trans_le (min_le_right _ _))
      simpa only [Real.dist_eq, hslope, piece, adEG] using he
end Poincare.Topology.Plane.Curves
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology
namespace Poincare.Topology.Plane.Curves
theorem d6M {ι : Type*} [Finite ι]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) : ∃ δ > 0, ∀ i, δ ≤ r i := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : Nonempty ι
  · let := h
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
    exact ⟨r i, hr i, fun j => hi j (Finset.mem_univ j)⟩
  · exact ⟨1, zero_lt_one, fun i => False.elim (h ⟨i⟩)⟩
variable {E : Type*} [Qb E]
theorem fe0 (F : Qc (ℝ × ℝ) E)
    (mJ : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ F.source) :
    ∃ δ > 0, Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ ⊆ F.source := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)} ⊆ F.source := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have hz0 : z = 0 := hz
    subst z
    exact mJ t ht
  obtain ⟨U, V, _, hV, hIU, h0V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton F.open_source hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hV.mem_nhds (h0V (mem_singleton (0 : ℝ))))
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  apply hUV ⟨hIU ht, hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using abs_lt.mpr hz
variable [T2Space E]
theorem adEx
    (F G : Qc (ℝ × ℝ) E)
    (hFs : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ F.source)
    (hGs : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ G.source)
    (hbase : Disjoint ((fun t => F (t, 0)) '' Icc (0 : ℝ) 1)
      ((fun t => G (t, 0)) '' Icc (0 : ℝ) 1)) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (t, z) ∈ F.source ∧ (s, w) ∈ G.source ∧ F (t, z) ≠ G (s, w) := by
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {q | (q.1.1, q.2.1) ∈ F.source ∧ (q.1.2, q.2.2) ∈ G.source}
  have hU : IsOpen U :=
    (F.open_source.preimage (by fun_prop)).inter (G.open_source.preimage (by fun_prop))
  have hFc : Qg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F (q.1.1, q.2.1)) U :=
    F.continuousOn.comp (by fun_prop) (fun _ hq => hq.1)
  have hGc : Qg (fun q : (ℝ × ℝ) × (ℝ × ℝ) => G (q.1.2, q.2.2)) U :=
    G.continuousOn.comp (by fun_prop) (fun _ hq => hq.2)
  let W : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    U ∩ (fun q => (F (q.1.1, q.2.1), G (q.1.2, q.2.2))) ⁻¹' (diagonal E)ᶜ
  have hW : IsOpen W := (hFc.prodMk hGc).isOpen_inter_preimage hU isClosed_diagonal.isOpen_compl
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {(0 : ℝ × ℝ)} ⊆ W := by
    rintro ⟨⟨t, s⟩, v⟩ ⟨⟨ht, hs⟩, hv⟩
    have hv0 : v = 0 := hv
    subst v
    refine ⟨⟨hFs t ht, hGs s hs⟩, ?_⟩
    change F (t, 0) ≠ G (s, 0)
    intro he
    exact disjoint_left.mp hbase ⟨t, ht, he⟩ ⟨s, hs, rfl⟩
  obtain ⟨V, Z, _, hZ, hIV, h0Z, hVZ⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) isCompact_singleton hW hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hZ.mem_nhds (h0Z (mem_singleton (0 : ℝ × ℝ))))
  refine ⟨δ, hδ, fun t ht s hs z w hz hw => ?_⟩
  have hzw : (z, w) ∈ Z := hball (by
    simpa only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
      using And.intro hz hw)
  have hmem : ((t, s), (z, w)) ∈ W := hVZ ⟨hIV ⟨ht, hs⟩, hzw⟩
  exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩
theorem oDq
    {ι : Type*} [Finite ι] (F : ι → Qc (ℝ × ℝ) E)
    (mJ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ (F i).source)
    (separate : ι → ι → Prop)
    (hbase : ∀ i j, separate i j →
      Disjoint ((fun t => F i (t, 0)) '' Icc (0 : ℝ) 1)
        ((fun t => F j (t, 0)) '' Icc (0 : ℝ) 1))
    (bound : ι → ℝ) (hbound : ∀ i, 0 < bound i) :
    ∃ δ > 0, (∀ i, δ ≤ bound i) ∧
      (∀ i, Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ ⊆ (F i).source) ∧
      ∀ i j, separate i j →
        Disjoint (F i '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ))
          (F j '' (Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ)) := by
  classical
  let J := {p : ι × ι // separate p.1 p.2}
  have dnY : ∀ i, ∃ δ > 0, Icc (0 : ℝ) 1 ×ˢ Ioo (-δ) δ ⊆ (F i).source :=
    fun i => fe0 (F i) (mJ i)
  choose source adEy hsource using dnY
  have aqI : ∀ p : J, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ z w : ℝ, |z| < δ → |w| < δ →
        (t, z) ∈ (F p.1.1).source ∧ (s, w) ∈ (F p.1.2).source ∧
          F p.1.1 (t, z) ≠ F p.1.2 (s, w) :=
    fun p => adEx (F p.1.1) (F p.1.2)
      (mJ p.1.1) (mJ p.1.2) (hbase p.1.1 p.1.2 p.2)
  choose pair adEz hpair using aqI
  let bounds : ι ⊕ J → ℝ := Sum.elim (fun i => min (bound i) (source i)) pair
  have hbounds : ∀ i, 0 < bounds i := by
    rintro (i | p)
    · exact lt_min (hbound i) (adEy i)
    · exact adEz p
  obtain ⟨δ, hδ, hle⟩ := d6M bounds hbounds
  refine ⟨δ, hδ, fun i => (hle (Sum.inl i)).trans (min_le_left _ _), ?_, ?_⟩
  · intro i q hq
    have hδs : δ ≤ source i := (hle (Sum.inl i)).trans (min_le_right _ _)
    exact hsource i ⟨hq.1, ⟨by linarith [hq.2.1], hq.2.2.trans_le hδs⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro y ⟨⟨t, z⟩, ⟨ht, hz⟩, hty⟩ ⟨⟨s, w⟩, ⟨hs, hw⟩, hsy⟩
    let p : J := ⟨(i, j), hij⟩
    have hδp : δ ≤ pair p := hle (Sum.inr p)
    exact (hpair p t ht s hs z w ((abs_lt.mpr hz).trans_le hδp)
      ((abs_lt.mpr hw).trans_le hδp)).2.2 (hty.trans hsy.symm)
end Poincare.Topology.Plane.Curves
end
section
open Set
open scoped ContDiff
namespace Poincare.Topology.Plane.Curves
def a5k (lo hi : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, lo q.1 + q.2 * (hi q.1 - lo q.1))
noncomputable def erY (lo hi : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, (q.2 - lo q.1) / (hi q.1 - lo q.1))
@[simp] theorem kRW (lo hi : ℝ → ℝ) (t : ℝ) :
    a5k lo hi (t, 0) = (t, lo t) := by simp [a5k]
@[simp] theorem r0e (lo hi : ℝ → ℝ) (t : ℝ) :
    a5k lo hi (t, 1) = (t, hi t) := by simp [a5k]
theorem jyj {lo hi : ℝ → ℝ} {U : Set ℝ}
    (hlo : Ql ℝ ∞ lo U) (hhi : Ql ℝ ∞ hi U) :
    Ql ℝ ∞ (a5k lo hi) (U ×ˢ (univ : Set ℝ)) := by
  have hl : Ql ℝ ∞ (fun q : ℝ × ℝ => lo q.1) (U ×ˢ univ) :=
    hlo.comp contDiffOn_fst (fun _ h => h.1)
  have hh : Ql ℝ ∞ (fun q : ℝ × ℝ => hi q.1) (U ×ˢ univ) :=
    hhi.comp contDiffOn_fst (fun _ h => h.1)
  exact contDiffOn_fst.prodMk (hl.add (contDiffOn_snd.mul (hh.sub hl)))
theorem jyk {lo hi : ℝ → ℝ} {U : Set ℝ}
    (hlo : Ql ℝ ∞ lo U) (hhi : Ql ℝ ∞ hi U)
    (o8 : ∀ t ∈ U, lo t < hi t) :
    Ql ℝ ∞ (erY lo hi) (U ×ˢ (univ : Set ℝ)) := by
  have hl : Ql ℝ ∞ (fun q : ℝ × ℝ => lo q.1) (U ×ˢ univ) :=
    hlo.comp contDiffOn_fst (fun _ h => h.1)
  have hh : Ql ℝ ∞ (fun q : ℝ × ℝ => hi q.1) (U ×ˢ univ) :=
    hhi.comp contDiffOn_fst (fun _ h => h.1)
  exact contDiffOn_fst.prodMk ((contDiffOn_snd.sub hl).div (hh.sub hl)
    (fun q hq => ne_of_gt (sub_pos.mpr (o8 q.1 hq.1))))
noncomputable def dm8 {lo hi : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hlo : Ql ℝ ∞ lo U) (hhi : Ql ℝ ∞ hi U)
    (o8 : ∀ t ∈ U, lo t < hi t) : Qc (ℝ × ℝ) (ℝ × ℝ) where
  toFun := a5k lo hi
  invFun := erY lo hi
  source := U ×ˢ univ
  target := U ×ˢ univ
  map_source' q hq := ⟨hq.1, mem_univ _⟩
  map_target' q hq := ⟨hq.1, mem_univ _⟩
  left_inv' q hq := by
    refine Prod.ext rfl ?_
    dsimp [erY, a5k]
    have hn : hi q.1 - lo q.1 ≠ 0 := ne_of_gt (sub_pos.mpr (o8 q.1 hq.1))
    field_simp [hn]
    ring
  right_inv' q hq := by
    refine Prod.ext rfl ?_
    dsimp [erY, a5k]
    have hn : hi q.1 - lo q.1 ≠ 0 := ne_of_gt (sub_pos.mpr (o8 q.1 hq.1))
    rw [div_mul_cancel₀ _ hn]
    ring
  open_source := hU.prod isOpen_univ
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := (jyj hlo hhi).continuousOn
  continuousOn_invFun := (jyk hlo hhi o8).continuousOn
theorem i8p {lo hi : ℝ → ℝ} {a b : ℝ}
    (o8 : ∀ t ∈ Icc a b, lo t < hi t) :
    a5k lo hi '' (Icc a b ×ˢ Icc (0 : ℝ) 1) =
      {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ lo q.1 ≤ q.2 ∧ q.2 ≤ hi q.1} := by
  ext q
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    dsimp [a5k]
    have hg := o8 t ht
    exact ⟨ht, by nlinarith [mul_nonneg hs.1 (sub_pos.mpr hg).le],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_pos.mpr hg).le]⟩
  · rintro ⟨ht, nW, apz⟩
    have hg : 0 < hi q.1 - lo q.1 := sub_pos.mpr (o8 q.1 ht)
    refine ⟨erY lo hi q, ⟨ht, ?_⟩, ?_⟩
    · exact ⟨div_nonneg (sub_nonneg.mpr nW) hg.le,
        (div_le_one hg).mpr (sub_le_sub_right apz _)⟩
    · refine Prod.ext rfl ?_
      dsimp [a5k, erY]
      rw [div_mul_cancel₀ _ (ne_of_gt hg)]
      ring
end Poincare.Topology.Plane.Curves
end
section
open Set Metric
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
theorem oDw
    {f : ℝ → Qa ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    {a b : ℝ} (hab : a < b) (l7 : ∀ t ∈ Icc a b, deriv f t ≠ 0) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ) (v : Fin n → Qa ℝ (Fin 2)),
      0 < n ∧ Qo c ∧ c 0 = a ∧ c (Fin.last n) = b ∧
      ∀ i, v i ≠ 0 ∧ (∃ s ∈ Icc a b, v i = deriv f s) ∧
        (∀ t ∈ Icc (c i.castSucc) (c i.succ), 0 < inner ℝ (v i) (deriv f t)) ∧
        StrictMonoOn (fun t => inner ℝ (v i) (f t)) (Icc (c i.castSucc) (c i.succ)) := by
  have hderiv : Qe (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  let U (s : Icc a b) : Set ℝ := {t | 0 < inner ℝ (deriv f s) (deriv f t)}
  have hopen (s : Icc a b) : IsOpen (U s) :=
    isOpen_lt continuous_const (continuous_const.inner hderiv)
  have hcover : Icc a b ⊆ ⋃ s, U s := by
    intro t ht
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, real_inner_self_pos.mpr (l7 t ht)⟩
  obtain ⟨δ, hδ, hsub⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hnpos : (0 : ℝ) < n := (div_pos (sub_pos.mpr hab) hδ).trans hn
  have hnzero : (n : ℝ) ≠ 0 := ne_of_gt hnpos
  let d : ℝ := (b - a) / n
  have akF : 0 < d := div_pos (sub_pos.mpr hab) hnpos
  have hdδ : d < δ := by
    apply (div_lt_iff₀ hnpos).mpr
    have h := (div_lt_iff₀ hδ).mp hn
    nlinarith
  let c (i : Fin (n + 1)) : ℝ := a + (i : ℝ) * d
  have f1A : Qo c := by
    intro i j hij
    have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    simpa only [c, add_comm] using add_lt_add_left (mul_lt_mul_of_pos_right hcast akF) a
  have cSI : c 0 = a := by simp [c]
  have cyj : c (Fin.last n) = b := by
    dsimp [c, d]
    field_simp
    ring
  have eFA (i : Fin (n + 1)) : c i ∈ Icc a b := by
    constructor
    · rw [← cSI]
      exact f1A.monotone (Fin.zero_le i)
    · rw [← cyj]
      exact f1A.monotone (Fin.le_last i)
  have hstep (i : Fin n) : c i.succ - c i.castSucc = d := by
    simp only [c, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  have hcell (i : Fin n) : ∃ s : Icc a b,
      Icc (c i.castSucc) (c i.succ) ⊆ U s := by
    obtain ⟨s, hs⟩ := hsub (c i.castSucc) (eFA i.castSucc)
    refine ⟨s, fun t ht => hs ?_⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have htd : t - c i.castSucc ≤ d := by linarith [hstep i, ht.2]
    exact htd.trans_lt hdδ
  choose sample bE4 using hcell
  let v (i : Fin n) := deriv f (sample i)
  refine ⟨n, c, v, by exact_mod_cast hnpos, f1A, cSI, cyj, ?_⟩
  intro i
  have mo : ∀ t ∈ Icc (c i.castSucc) (c i.succ),
      0 < inner ℝ (v i) (deriv f t) := bE4 i
  refine ⟨l7 _ (sample i).property, ⟨sample i, (sample i).property, rfl⟩,
    mo, ?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_const.inner hf.continuous).continuousOn
  intro t ht
  have hscalar : deriv (fun s => inner ℝ (v i) (f s)) t =
      inner ℝ (v i) (deriv f t) := by
    simpa using ((hasDerivAt_const t (v i)).inner ℝ
      ((hf.differentiable (by simp)) t).hasDerivAt).deriv
  rw [hscalar]
  exact mo t (interior_subset ht)
end Poincare.Topology.Plane.Curves
end
section
open scoped ContDiff Topology
namespace Poincare.Topology.Plane.Curves
theorem adEf
    {f : ℝ → Qa ℝ (Fin 2)} {t : ℝ}
    (hf : ContDiffAt ℝ ∞ f t) (l7 : deriv f t ≠ 0) :
    ∃ w : Qa ℝ (Fin 2),
      w ≠ 0 ∧ inner ℝ (deriv f t) w = 0 ∧
      ∃ F : Qc (ℝ × ℝ) (Qa ℝ (Fin 2)),
        (t, 0) ∈ F.source ∧
        (∀ q : ℝ × ℝ, F q = f q.1 + q.2 • w) ∧
        ContDiffAt ℝ ∞ F (t, 0) ∧ ContDiffAt ℝ ∞ F.symm (f t) := by
  let E := Complex.orthonormalBasisOneI.repr
  let z : ℂ := E.symm (deriv f t)
  have hz : z ≠ 0 := by
    intro h
    apply l7
    have := congrArg E h
    simpa [z] using this
  let w := E (Complex.I * z)
  have hw : w ≠ 0 := by
    intro h
    apply mul_ne_zero Complex.I_ne_zero hz
    exact E.injective (by simpa [w] using h)
  have bLH : E z = deriv f t := E.apply_symm_apply _
  have kKY : inner ℝ (deriv f t) w = 0 := by
    rw [← bLH]
    change inner ℝ (E z) (E (Complex.I * z)) = 0
    rw [E.inner_map_map]
    exact real_inner_I_smul_self ℂ z
  let L : (ℝ × ℝ) ≃L[ℝ] Qa ℝ (Fin 2) :=
    (Complex.equivRealProdCLM.symm.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 z hz))).trans E.toContinuousLinearEquiv
  have hL (q : ℝ × ℝ) : L q = q.1 • deriv f t + q.2 • w := by
    change E (z * Complex.equivRealProdCLM.symm q) = _
    have hmul : z * Complex.equivRealProdCLM.symm q =
        q.1 • z + q.2 • (Complex.I * z) := by
      rw [Complex.equivRealProdCLM_symm_apply]
      simp only [Complex.real_smul]
      ring
    rw [hmul, map_add, map_smul, map_smul, bLH]
  let G : ℝ × ℝ → Qa ℝ (Fin 2) := fun q => f q.1 + q.2 • w
  have hG : ContDiffAt ℝ ∞ G (t, 0) :=
    (hf.comp (t, 0) contDiffAt_fst).add (contDiffAt_snd.smul contDiffAt_const)
  have hdG : HasStrictFDerivAt G (L : (ℝ × ℝ) →L[ℝ] Qa ℝ (Fin 2))
      (t, 0) := by
    convert! ((hf.hasStrictDerivAt (by simp)).hasStrictFDerivAt.comp (t, 0)
      hasStrictFDerivAt_fst).add
      ((hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul_const w) using 1
    exact ContinuousLinearMap.ext hL
  let F := hdG.toOpenPartialHomeomorph G
  have hsource : (t, 0) ∈ F.source := hdG.mem_toOpenPartialHomeomorph_source
  have hbase : F (t, 0) = f t := by simp [F, G]
  have yQ : F.symm (f t) = (t, 0) := by
    rw [← hbase]
    exact F.left_inv hsource
  refine ⟨w, hw, kKY, F, hsource, fun _ => rfl, hG, ?_⟩
  apply F.contDiffAt_symm (hbase ▸ F.map_source hsource)
  · rw [yQ]
    exact hdG.hasFDerivAt
  · rw [yQ]
    exact hG
end Poincare.Topology.Plane.Curves
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.Jordan.d6K
open Metric Set Function Real
abbrev Plane := Qa ℝ (Fin 2)
noncomputable def dvV : ℂ ≃ₗᵢ[ℝ] Plane :=
  Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)
noncomputable def adC4 : Circle ≃ sphere (0 : Plane) 1 where
  toFun z := ⟨dvV z, by
    rw [mem_sphere_zero_iff_norm, dvV.norm_map]; exact z.norm_coe⟩
  invFun w := ⟨dvV.symm w, by
    show dvV.symm w ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, dvV.symm.norm_map, ← mem_sphere_zero_iff_norm]
    exact w.2⟩
  left_inv z := by ext; simp [dvV.symm_apply_apply]
  right_inv w := by ext; simp [dvV.apply_symm_apply]
noncomputable def fz4 : Circle ≃ₜ sphere (0 : Plane) 1 :=
  Continuous.homeoOfEquivCompactToT2 (f := adC4) <| by
    apply Continuous.subtype_mk
    exact dvV.continuous.comp continuous_subtype_val
noncomputable def uCz : sphere (0 : Plane) 1 ≃ₜ Circle :=
  fz4.symm
@[simp] lemma afD6 (z : Circle) :
    (fz4 z : Plane) = dvV z := rfl
noncomputable def param (θ : ℝ) : sphere (0 : Plane) 1 := fz4 (Circle.exp θ)
@[continuity, fun_prop]
lemma nvt : Qe param :=
  fz4.continuous.comp Circle.exp.continuous
lemma g15 {s t : ℝ} : param s = param t ↔ ∃ m : ℤ, s = t + m * (2 * π) := by
  unfold param
  rw [fz4.injective.eq_iff, Circle.exp_eq_exp]
lemma i8h : Surjective param :=
  fz4.surjective.comp Circle.exp_surjective
lemma i8i : Function.Periodic param (2 * π) := by
  intro θ
  rw [g15]
  exact ⟨1, by push_cast; ring⟩
lemma adC5 {a b : ℝ} (h : b - a < 2 * π) : InjOn param (Icc a b) := by
  intro s hs t ht hst
  obtain ⟨m, hm⟩ := g15.1 hst
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨hαs, hsβ⟩ := hs
  obtain ⟨hat, htb⟩ := ht
  have e : s - t = (m : ℝ) * (2 * π) := by linarith
  have hlt : (m : ℝ) * (2 * π) < 1 * (2 * π) := by rw [one_mul, ← e]; linarith
  have hgt : (-1 : ℝ) * (2 * π) < (m : ℝ) * (2 * π) := by rw [neg_one_mul, ← e]; linarith
  have u1 : (m : ℝ) < 1 := lt_of_mul_lt_mul_right hlt hp.le
  have u2 : (-1 : ℝ) < (m : ℝ) := lt_of_mul_lt_mul_right hgt hp.le
  have hm0 : m = 0 := by
    have b1 : m < (1 : ℤ) := by exact_mod_cast u1
    have b2 : (-1 : ℤ) < m := by exact_mod_cast u2
    omega
  rw [hm0] at hm; push_cast at hm; linarith
lemma nvu (a b : ℝ) : IsClosed (param '' Icc a b) :=
  (isCompact_Icc.image nvt).isClosed
noncomputable def ghb {a b : ℝ} (h : b - a < 2 * π) :
    (Icc a b) ≃ₜ (param '' Icc a b) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn param (Icc a b) (adC5 h))
    (continuous_induced_rng.2 (nvt.comp continuous_subtype_val))
noncomputable def ek4 {a b : ℝ} (hab : a < b) (h : b - a < 2 * π) :
    (param '' Icc a b) ≃ₜ unitInterval :=
  (ghb h).symm.trans (iccHomeoI a b hab)
lemma rZw {a b : ℝ} (hab : a < b) (h : b - a < 2 * π)
    (hmem : param a ∈ param '' Icc a b) :
    ek4 hab h ⟨param a, hmem⟩ = 0 := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have key : (ghb h) ⟨a, ha⟩ = ⟨param a, hmem⟩ := Subtype.ext rfl
  have hsymm : (ghb h).symm ⟨param a, hmem⟩ = ⟨a, ha⟩ := by
    rw [← key, Homeomorph.symm_apply_apply]
  apply Subtype.ext
  show ((ghb h).symm.trans (iccHomeoI a b hab) ⟨param a, hmem⟩ : ℝ)
      = ((0 : unitInterval) : ℝ)
  rw [Homeomorph.trans_apply, hsymm, iccHomeoI_apply_coe, Set.Icc.coe_zero]
  show (a - a) / (b - a) = 0
  rw [sub_self, zero_div]
lemma rZx {a b : ℝ} (hab : a < b) (h : b - a < 2 * π)
    (hmem : param b ∈ param '' Icc a b) :
    ek4 hab h ⟨param b, hmem⟩ = 1 := by
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have key : (ghb h) ⟨b, hb⟩ = ⟨param b, hmem⟩ := Subtype.ext rfl
  have hsymm : (ghb h).symm ⟨param b, hmem⟩ = ⟨b, hb⟩ := by
    rw [← key, Homeomorph.symm_apply_apply]
  apply Subtype.ext
  show ((ghb h).symm.trans (iccHomeoI a b hab) ⟨param b, hmem⟩ : ℝ)
      = ((1 : unitInterval) : ℝ)
  rw [Homeomorph.trans_apply, hsymm, iccHomeoI_apply_coe, Set.Icc.coe_one]
  show (b - a) / (b - a) = 1
  rw [div_self (by linarith : b - a ≠ 0)]
theorem rZy {X : Type*} [Qb X] {A : Set X}
    (e : A ≃ₜ unitInterval) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    (he : ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) = {0, 1}) :
    Qm (A \ {x, y}) := by
  have hmx : e ⟨x, hx⟩ ∈ ({0, 1} : Set unitInterval) := by
    rw [← he]; exact Set.mem_insert _ _
  have hmy : e ⟨y, hy⟩ ∈ ({0, 1} : Set unitInterval) := by
    rw [← he]; exact Set.mem_insert_of_mem _ rfl
  have h0 : (0 : unitInterval) ∈ ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) := by
    rw [he]; exact Set.mem_insert _ _
  have h1 : (1 : unitInterval) ∈ ({e ⟨x, hx⟩, e ⟨y, hy⟩} : Set unitInterval) := by
    rw [he]; exact Set.mem_insert_of_mem _ rfl
  set g : ℝ → X := fun s => ((e.symm (Set.projIcc 0 1 (by norm_num) s) : A) : X) with hg
  have bK4 : Qe g :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hIoo : Qm (Set.Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩
  have himg : g '' Set.Ioo (0 : ℝ) 1 = A \ {x, y} := by
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
      have r8 : Set.projIcc (0 : ℝ) 1 (by norm_num) s = ⟨s, hsI⟩ :=
        Set.projIcc_of_mem                 _ hsI
      refine ⟨(e.symm _).2, ?_⟩
      rintro (hgx | hgy)
      ·
        have heq : e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) s) = ⟨x, hx⟩ :=
          Subtype.ext                                 hgx
        have hval : Set.projIcc (0 : ℝ) 1 (by norm_num) s = e ⟨x, hx⟩ := by
          rw [← heq, Homeomorph.apply_symm_apply]
        rw [r8] at hval
        rcases hmx with hxe | hxe
        · rw [hxe] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.1.ne')
        · rw [Set.mem_singleton_iff] at hxe; rw [hxe] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.2.ne)
      ·
        have heq : e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) s) = ⟨y, hy⟩ :=
          Subtype.ext                                 hgy
        have hval : Set.projIcc (0 : ℝ) 1 (by norm_num) s = e ⟨y, hy⟩ := by
          rw [← heq, Homeomorph.apply_symm_apply]
        rw [r8] at hval
        rcases hmy with hye | hye
        · rw [hye] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.1.ne')
        · rw [Set.mem_singleton_iff] at hye; rw [hye] at hval
          exact absurd (congrArg Subtype.val hval) (by simpa using hs.2.ne)
    · rintro ⟨hpA, hpxy⟩
      have hpx : p ≠ x := fun h => hpxy (Or.inl h)
      have hpy : p ≠ y := fun h => hpxy (Or.inr h)
      set t : unitInterval := e ⟨p, hpA⟩ with ht
      have adC6 : t ≠ 0 := by
        intro h; apply hpx
        rcases h0 with h0e | h0e
        · have : e ⟨p, hpA⟩ = e ⟨x, hx⟩ := by rw [← ht, h, h0e]
          exact congrArg Subtype.val (e.injective this)
        · rw [Set.mem_singleton_iff] at h0e
          have : e ⟨p, hpA⟩ = e ⟨y, hy⟩ := by rw [← ht, h, h0e]
          exact absurd (congrArg Subtype.val (e.injective this)) hpy
      have adC7 : t ≠ 1 := by
        intro h; apply hpx
        rcases h1 with h1e | h1e
        · have : e ⟨p, hpA⟩ = e ⟨x, hx⟩ := by rw [← ht, h, h1e]
          exact congrArg Subtype.val (e.injective this)
        · rw [Set.mem_singleton_iff] at h1e
          have : e ⟨p, hpA⟩ = e ⟨y, hy⟩ := by rw [← ht, h, h1e]
          exact absurd (congrArg Subtype.val (e.injective this)) hpy
      have htmem : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne t.2.1 ?_, lt_of_le_of_ne t.2.2 ?_⟩
        · intro h; exact adC6 (Subtype.ext h.symm)
        · intro h; exact adC7 (Subtype.ext h)
      refine ⟨(t : ℝ), htmem, ?_⟩
      have r8 : Set.projIcc (0 : ℝ) 1 (by norm_num) (t : ℝ) = t :=
        Set.projIcc_val                    _ t
      show ((e.symm (Set.projIcc (0 : ℝ) 1 (by norm_num) (t : ℝ)) : A) : X) = p
      rw [r8, ht, Homeomorph.symm_apply_apply]
  rw [← himg]
  exact hIoo.image bK4
theorem adC8 {x y : sphere (0 : Plane) 1} (hxy : x ≠ y) :
    ∃ A₁ A₂ : Set (sphere (0 : Plane) 1),
      IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∪ A₂ = univ ∧ A₁ ∩ A₂ = {x, y} ∧
      Nonempty (A₁ ≃ₜ unitInterval) ∧ Nonempty (A₂ ≃ₜ unitInterval) ∧
      Qm (A₁ \ {x, y}) ∧ Qm (A₂ \ {x, y}) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨α, hα⟩ := i8h x
  obtain ⟨β₀, hβ₀⟩ := i8h y
  set β := toIocMod hp α β₀ with afD7
  have cFx : β ∈ Ioc α (α + 2 * π) := toIocMod_mem_Ioc hp α β₀
  have fz8 : param β = y := by
    have hz : β₀ - β = (toIocDiv hp α β₀ : ℤ) • (2 * π) := self_sub_toIocMod hp α β₀
    rw [zsmul_eq_mul] at hz
    have hpp : param β = param β₀ := by
      rw [g15]; exact ⟨-(toIocDiv hp α β₀), by push_cast; linarith⟩
    rw [hpp, hβ₀]
  have d1i : β < α + 2 * π := by
    rcases lt_or_eq_of_le cFx.2 with h | h
    · exact h
    · exact absurd (by rw [← fz8, h, i8i, hα] : y = x).symm hxy
  have cOM : β - α < 2 * π := by linarith [d1i]
  have g16 : (α + 2 * π) - β < 2 * π := by linarith [cFx.1]
  have hunion : (param '' Icc α β) ∪ (param '' Icc β (α + 2 * π)) = univ := by
    rw [← image_union, Icc_union_Icc_eq_Icc cFx.1.le d1i.le,
      i8i.image_Icc hp α, i8h.range_eq]
  have hinter : (param '' Icc α β) ∩ (param '' Icc β (α + 2 * π)) = {x, y} := by
    ext z
    simp only [mem_inter_iff, mem_image, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨s, hs, hsz⟩, ⟨t, ht, htz⟩⟩
      have hst : param s = param t := hsz.trans htz.symm
      obtain ⟨m, hm⟩ := g15.1 hst
      obtain ⟨hαs, hsβ⟩ := hs
      obtain ⟨hβt, htα⟩ := ht
      have e : s - t = (m : ℝ) * (2 * π) := by linarith
      have adC9 : (m : ℝ) ≤ 0 := by
        have h2 : (m : ℝ) * (2 * π) ≤ 0 * (2 * π) := by rw [zero_mul, ← e]; linarith
        exact le_of_mul_le_mul_right h2 hp
      have adDa : (-1 : ℝ) ≤ (m : ℝ) := by
        have h2 : (-1 : ℝ) * (2 * π) ≤ (m : ℝ) * (2 * π) := by
          rw [neg_one_mul, ← e]; linarith
        exact le_of_mul_le_mul_right h2 hp
      have hcase : m = 0 ∨ m = -1 := by
        have a0 : m ≤ (0 : ℤ) := by exact_mod_cast adC9
        have a1 : (-1 : ℤ) ≤ m := by exact_mod_cast adDa
        omega
      rcases hcase with h0 | h1
      · right
        have nvv : s = t := by rw [h0] at hm; push_cast at hm; linarith
        have adDb : s = β := le_antisymm hsβ (by rw [nvv]; exact hβt)
        rw [← hsz, adDb]; exact fz8
      · left
        have nvv : s = t - 2 * π := by rw [h1] at hm; push_cast at hm; linarith
        have adDc : s = α := le_antisymm (by rw [nvv]; linarith) hαs
        rw [← hsz, adDc]; exact hα
    · rintro (rfl | rfl)
      · exact ⟨⟨α, ⟨le_refl α, cFx.1.le⟩, hα⟩,
          ⟨α + 2 * π, ⟨d1i.le, le_refl _⟩, by rw [i8i]; exact hα⟩⟩
      · exact ⟨⟨β, ⟨cFx.1.le, le_refl β⟩, fz8⟩,
          ⟨β, ⟨le_refl β, d1i.le⟩, fz8⟩⟩
  have nvw : param α ∈ param '' Icc α β := ⟨α, left_mem_Icc.2 cFx.1.le, rfl⟩
  have nvx : param β ∈ param '' Icc α β := ⟨β, right_mem_Icc.2 cFx.1.le, rfl⟩
  have nvy : x ∈ param '' Icc α β := hα ▸ nvw
  have nvz : y ∈ param '' Icc α β := fz8 ▸ nvx
  have nvA : Qm (param '' Icc α β \ {x, y}) := by
    refine rZy (ek4 cFx.1 cOM) nvy nvz ?_
    have hex : ek4 cFx.1 cOM ⟨x, nvy⟩ = 0 := by
      rw [show (⟨x, nvy⟩ : ↥(param '' Icc α β)) = ⟨param α, nvw⟩ from
        Subtype.ext hα.symm]
      exact rZw cFx.1 cOM nvw
    have hey : ek4 cFx.1 cOM ⟨y, nvz⟩ = 1 := by
      rw [show (⟨y, nvz⟩ : ↥(param '' Icc α β)) = ⟨param β, nvx⟩ from
        Subtype.ext fz8.symm]
      exact rZx cFx.1 cOM nvx
    rw [hex, hey]
  have nvB : param β ∈ param '' Icc β (α + 2 * π) :=
    ⟨β, left_mem_Icc.2 d1i.le, rfl⟩
  have nvC : param (α + 2 * π) ∈ param '' Icc β (α + 2 * π) :=
    ⟨α + 2 * π, right_mem_Icc.2 d1i.le, rfl⟩
  have hxeq : param (α + 2 * π) = x := by rw [i8i]; exact hα
  have nvD : x ∈ param '' Icc β (α + 2 * π) := hxeq ▸ nvC
  have nvE : y ∈ param '' Icc β (α + 2 * π) := fz8 ▸ nvB
  have nvF : Qm (param '' Icc β (α + 2 * π) \ {x, y}) := by
    refine rZy (ek4 d1i g16) nvD nvE ?_
    have hex : ek4 d1i g16 ⟨x, nvD⟩ = 1 := by
      rw [show (⟨x, nvD⟩ : ↥(param '' Icc β (α + 2 * π))) = ⟨param (α + 2 * π), nvC⟩
        from Subtype.ext hxeq.symm]
      exact rZx d1i g16 nvC
    have hey : ek4 d1i g16 ⟨y, nvE⟩ = 0 := by
      rw [show (⟨y, nvE⟩ : ↥(param '' Icc β (α + 2 * π))) = ⟨param β, nvB⟩ from
        Subtype.ext fz8.symm]
      exact rZw d1i g16 nvB
    rw [hex, hey]; exact Set.pair_comm 1 0
  exact ⟨param '' Icc α β, param '' Icc β (α + 2 * π),
    nvu α β, nvu β (α + 2 * π), hunion, hinter,
    ⟨ek4 cFx.1 cOM⟩, ⟨ek4 d1i g16⟩, nvA, nvF⟩
theorem adAk {K : Type*} [Qb K]
    (f : sphere (0 : Plane) 1 ≃ₜ K) {x y : sphere (0 : Plane) 1} (hxy : x ≠ y) :
    ∃ A₁ A₂ : Set K,
      IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∪ A₂ = univ ∧ A₁ ∩ A₂ = {f x, f y} ∧
      Nonempty (A₁ ≃ₜ unitInterval) ∧ Nonempty (A₂ ≃ₜ unitInterval) ∧
      Qm (A₁ \ {f x, f y}) ∧ Qm (A₂ \ {f x, f y}) := by
  obtain ⟨A₁, A₂, hc1, hc2, hu, hi, ⟨e1⟩, ⟨e2⟩, nvA, nvF⟩ := adC8 hxy
  have adDd : f '' (A₁ \ {x, y}) = f '' A₁ \ {f x, f y} := by
    rw [Set.image_sdiff f.injective, Set.image_insert_eq, Set.image_singleton]
  have adDe : f '' (A₂ \ {x, y}) = f '' A₂ \ {f x, f y} := by
    rw [Set.image_sdiff f.injective, Set.image_insert_eq, Set.image_singleton]
  refine ⟨f '' A₁, f '' A₂, f.isClosedMap _ hc1, f.isClosedMap _ hc2, ?_, ?_,
    ⟨(f.image A₁).symm.trans e1⟩, ⟨(f.image A₂).symm.trans e2⟩,
    adDd ▸ nvA.image f.continuous, adDe ▸ nvF.image f.continuous⟩
  · rw [← image_union, hu, image_univ, f.surjective.range_eq]
  · rw [← Set.image_inter f.injective, hi, Set.image_insert_eq, Set.image_singleton]
theorem adzV {C : Set (sphere (0 : Plane) 1)}
    (hC : IsClosed C) (aYC : C ≠ univ) :
    ∃ A : Set (sphere (0 : Plane) 1),
      C ⊆ A ∧ A ≠ univ ∧ IsClosed A ∧ Nonempty (A ≃ₜ unitInterval) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem C).1 aYC
  obtain ⟨γ, hγ⟩ := i8h z
  have hopen : IsOpen (param ⁻¹' Cᶜ) := hC.isOpen_compl.preimage nvt
  have nvG : γ ∈ param ⁻¹' Cᶜ := by rw [mem_preimage, hγ]; exact hz
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.1 hopen γ nvG
  set δ := min (ε / 2) (π / 2) with afD8
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδπ : δ < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have hδε : δ ≤ ε := le_trans (min_le_left _ _) (by linarith)
  have hsub : Ioo (γ - δ) (γ + δ) ⊆ param ⁻¹' Cᶜ := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨hw1, hw2⟩ := hw
    constructor <;> linarith
  have hzA : z ∉ param '' Icc (γ + δ) (γ + 2 * π - δ) := by
    rintro ⟨θ, hθ, hθz⟩
    have hpe : param θ = param γ := by rw [hθz, hγ]
    obtain ⟨m, hm⟩ := g15.1 hpe
    obtain ⟨hθ1, hθ2⟩ := hθ
    have e : (m : ℝ) * (2 * π) = θ - γ := by linarith
    have hpos : (0 : ℝ) < (m : ℝ) * (2 * π) := by rw [e]; linarith
    have hlt : (m : ℝ) * (2 * π) < 2 * π := by rw [e]; linarith
    have m1 : (0 : ℝ) < (m : ℝ) :=
      lt_of_mul_lt_mul_right (by rw [zero_mul]; exact hpos) hp.le
    have m2 : (m : ℝ) < 1 :=
      lt_of_mul_lt_mul_right (by rw [one_mul]; exact hlt) hp.le
    have a0 : (0 : ℤ) < m := by exact_mod_cast m1
    have a1 : m < (1 : ℤ) := by exact_mod_cast m2
    omega
  refine ⟨param '' Icc (γ + δ) (γ + 2 * π - δ), ?_,
    (Set.ne_univ_iff_exists_notMem _).2 ⟨z, hzA⟩, nvu _ _,
    ⟨ek4 (by linarith) (by linarith)⟩⟩
  intro c hc
  obtain ⟨θc, hθc⟩ := i8h c
  set θ' := toIcoMod hp (γ + δ) θc with afEb
  have hmem' : θ' ∈ Ico (γ + δ) (γ + δ + 2 * π) := toIcoMod_mem_Ico hp (γ + δ) θc
  have nvH : param θ' = c := by
    have hz2 : θc - θ' = (toIcoDiv hp (γ + δ) θc : ℤ) • (2 * π) :=
      self_sub_toIcoMod hp (γ + δ) θc
    rw [zsmul_eq_mul] at hz2
    have : param θ' = param θc := by
      rw [g15]; exact ⟨-(toIcoDiv hp (γ + δ) θc), by push_cast; linarith⟩
    rw [this, hθc]
  have adDg : θ' ≤ γ + 2 * π - δ := by
    by_contra h
    rw [not_le] at h
    have hmem2 : θ' - 2 * π ∈ Ioo (γ - δ) (γ + δ) := by
      constructor
      · linarith
      · linarith [hmem'.2]
    have hpre : (θ' - 2 * π) ∈ param ⁻¹' Cᶜ := hsub hmem2
    rw [mem_preimage] at hpre
    have hpc : param (θ' - 2 * π) = c := by
      rw [show θ' = (θ' - 2 * π) + 2 * π by ring, i8i] at nvH
      exact nvH
    rw [hpc] at hpre
    exact hpre hc
  exact ⟨θ', ⟨hmem'.1, adDg⟩, nvH⟩
end Poincare.Topology.Plane.Jordan.d6K
end
section
set_option autoImplicit true
namespace Poincare.Topology.Plane.anf
abbrev Plane : Type :=
  Qa ℝ (Fin 2)
theorem adFe {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
structure bzA where
  Vertex : Type
  [nwa : Fintype Vertex]
  [nwb : DecidableEq Vertex]
  position : Vertex → Plane
  be9 : Function.Injective position
  bxK : Finset (Finset Vertex)
  nonempty_of_mem : ∀ s ∈ bxK, s.Nonempty
  card_le_three : ∀ s ∈ bxK, s.card ≤ 3
  down_closed : ∀ s ∈ bxK, ∀ s' ⊆ s, s'.Nonempty → s' ∈ bxK
  affineIndependent : ∀ s ∈ bxK, Qh ℝ fun v : s => position v
  dNR : ∀ s ∈ bxK, ∀ t ∈ bxK,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))
structure vE where
  Vertex : Type
  [nwa : Fintype Vertex]
  [nwb : DecidableEq Vertex]
  position : Vertex → Plane
  be9 : Function.Injective position
  triangles : Finset (Finset Vertex)
  bkc : ∀ t ∈ triangles, t.card = 3
  bRu : ∀ t ∈ triangles,
    Qh ℝ fun v : t => position v
  b0j : ∀ s ∈ triangles, ∀ t ∈ triangles,
    convexHull ℝ (position '' s) ∩ convexHull ℝ (position '' t) =
      convexHull ℝ (position '' ((s ∩ t : Finset Vertex) : Set Vertex))
attribute [instance] bzA.nwa
attribute [instance] bzA.nwb
attribute [instance] vE.nwa
attribute [instance] vE.nwb
namespace vE
variable (M : vE)
noncomputable def single (p : Fin 3 → Plane) (hp : Qh ℝ p) : vE where
  Vertex := Fin 3
  position := p
  be9 := hp.injective
  triangles := {Finset.univ}
  bkc := by simp
  bRu := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    subst t
    exact hp.comp_embedding (Function.Embedding.subtype _)
  b0j := by
    intro s hs t ht
    simp only [Finset.mem_singleton] at hs ht
    subst s
    subst t
    simp
noncomputable def diU (e : Plane ≃ᵃ[ℝ] Plane) : vE where
  Vertex := M.Vertex
  position := e ∘ M.position
  be9 := e.injective.comp M.be9
  triangles := M.triangles
  bkc := M.bkc
  bRu := by
    intro t ht
    exact (M.bRu t ht).map' e.toAffineMap e.injective
  b0j := by
    intro s hs t ht
    have hinter := M.b0j s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (s : Set M.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      convexHull ℝ (e.toAffineMap '' (M.position '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    have hinj : Function.Injective e.toAffineMap := e.injective
    rw [← Set.image_inter hinj, hinter]
noncomputable def reposition (b8s : M.Vertex → Plane)
    (ghg : Function.Injective b8s)
    (nwc : ∀ t ∈ M.triangles,
      Qh ℝ fun v : t => b8s v)
    (nwd : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (b8s '' s) ∩ convexHull ℝ (b8s '' t) =
        convexHull ℝ (b8s '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    vE where
  Vertex := M.Vertex
  position := b8s
  be9 := ghg
  triangles := M.triangles
  bkc := M.bkc
  bRu := nwc
  b0j := nwd
@[simp] theorem afEn (b8s : M.Vertex → Plane)
    (ghg : Function.Injective b8s)
    (nwc : ∀ t ∈ M.triangles,
      Qh ℝ fun v : t => b8s v)
    (nwd : ∀ s ∈ M.triangles, ∀ t ∈ M.triangles,
      convexHull ℝ (b8s '' s) ∩ convexHull ℝ (b8s '' t) =
        convexHull ℝ (b8s '' ((s ∩ t : Finset M.Vertex) : Set M.Vertex))) :
    (M.reposition b8s ghg nwc nwd).triangles =
      M.triangles := rfl
noncomputable def adFf (t : Finset M.Vertex) : vE where
  Vertex := M.Vertex
  position := M.position
  be9 := M.be9
  triangles := M.triangles.erase t
  bkc := by
    intro s hs
    exact M.bkc s (Finset.mem_of_mem_erase hs)
  bRu := by
    intro s hs
    exact M.bRu s (Finset.mem_of_mem_erase hs)
  b0j := by
    intro s hs u hu
    exact M.b0j s (Finset.mem_of_mem_erase hs) u (Finset.mem_of_mem_erase hu)
@[simp] theorem afEo (t : Finset M.Vertex) :
    (M.adFf t).triangles = M.triangles.erase t := rfl
noncomputable def reindex {V' : Type} [Fintype V'] [DecidableEq V']
    (b8s : V' → Plane) (ghg : Function.Injective b8s)
    (e : M.Vertex ↪ V')
    (arx : ∀ v, b8s (e v) = M.position v) : vE where
  Vertex := V'
  position := b8s
  be9 := ghg
  triangles := M.triangles.image fun t => t.map e
  bkc := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [Finset.card_map, M.bkc s hs]
  bRu := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    let es : s ≃ s.map e := Equiv.ofBijective
      (fun v => ⟨e v, Finset.mem_map.mpr ⟨v, v.2, rfl⟩⟩)
      ⟨fun u v huv => Subtype.ext (e.injective (congrArg Subtype.val huv)), by
        rintro ⟨v', hv'⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hv'
        exact ⟨⟨v, hv⟩, rfl⟩⟩
    apply (affineIndependent_equiv es).mp
    have h := M.bRu s hs
    convert h using 1
    funext v
    exact arx v
  b0j := by
    intro s hs t ht
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ht
    have hinter := M.b0j S hS T hT
    have himage (A : Finset M.Vertex) :
        b8s '' ((A.map e : Finset V') : Set V') = M.position '' (A : Set M.Vertex) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
      constructor
      · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, (arx v).symm⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨e v, ⟨v, hv, rfl⟩, arx v⟩
    rw [himage, himage]
    rw [← Finset.map_inter, himage]
    exact hinter
noncomputable def amV (p : Finset M.Vertex → Prop) [DecidablePred p] :
    vE where
  Vertex := M.Vertex
  position := M.position
  be9 := M.be9
  triangles := M.triangles.filter p
  bkc := fun t ht => M.bkc t (Finset.mem_filter.mp ht).1
  bRu := fun t ht =>
    M.bRu t (Finset.mem_filter.mp ht).1
  b0j := fun s hs t ht =>
    M.b0j s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
@[simp] theorem bOy (p : Finset M.Vertex → Prop)
    [DecidablePred p] {t : Finset M.Vertex} :
    t ∈ (M.amV p).triangles ↔ t ∈ M.triangles ∧ p t := by
  change t ∈ M.triangles.filter p ↔ t ∈ M.triangles ∧ p t
  rw [Finset.mem_filter]
def faces : Finset (Finset M.Vertex) :=
  M.triangles.biUnion fun t => t.powerset.filter (·.Nonempty)
theorem cPp {s : Finset M.Vertex} :
    s ∈ M.faces ↔ s.Nonempty ∧ ∃ t ∈ M.triangles, s ⊆ t := by
  simp only [faces, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  aesop
noncomputable def tobzA : bzA where
  Vertex := M.Vertex
  position := M.position
  be9 := M.be9
  bxK := M.faces
  nonempty_of_mem := fun _ hs => (M.cPp.mp hs).1
  card_le_three := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.cPp.mp hs
    exact (Finset.card_le_card hst).trans (M.bkc t ht).le
  down_closed := by
    intro s hs s' hs's adFg
    obtain ⟨-, t, ht, hst⟩ := M.cPp.mp hs
    exact M.cPp.mpr ⟨adFg, t, ht, hs's.trans hst⟩
  affineIndependent := by
    intro s hs
    obtain ⟨-, t, ht, hst⟩ := M.cPp.mp hs
    exact (M.bRu t ht).comp_embedding
      ⟨fun v : s => (⟨v.1, hst v.2⟩ : t), by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun q : t => q.1) h⟩
  dNR := by
    intro s hs t ht
    obtain ⟨-, S, hS, hsS⟩ := M.cPp.mp hs
    obtain ⟨-, T, hT, htT⟩ := M.cPp.mp ht
    have bkd := M.b0j S hS T hT
    have d8c : M.position '' (s : Set M.Vertex) ⊆ M.position '' (S : Set M.Vertex) :=
      Set.image_mono hsS
    have nq5 : M.position '' (t : Set M.Vertex) ⊆ M.position '' (T : Set M.Vertex) :=
      Set.image_mono htT
    apply Set.Subset.antisymm
    · intro x hx
      have daD : x ∈ convexHull ℝ (M.position '' (S : Set M.Vertex)) ∩
          convexHull ℝ (M.position '' (T : Set M.Vertex)) :=
        ⟨convexHull_mono d8c hx.1, convexHull_mono nq5 hx.2⟩
      rw [bkd] at daD
      have hSI : Qh ℝ
          ((↑) : (S.image M.position) → Plane) := by
        let e : S ≃ S.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.be9 (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (S.image M.position) → Plane) ∘ e =
            (fun v : S => M.position v) := by rfl
        have hmono : Qh ℝ (((↑) : (S.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.bRu S hS
        exact (affineIndependent_equiv e).mp hmono
      have hTI : Qh ℝ
          ((↑) : (T.image M.position) → Plane) := by
        let e : T ≃ T.image M.position := Equiv.ofBijective
          (fun v => ⟨M.position v, Finset.mem_image.mpr ⟨v, v.2, rfl⟩⟩)
          ⟨fun a b hab => Subtype.ext (M.be9 (congrArg Subtype.val hab)), by
            rintro ⟨p, hp⟩
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
            exact ⟨⟨v, hv⟩, rfl⟩⟩
        have heq : ((↑) : (T.image M.position) → Plane) ∘ e =
            (fun v : T => M.position v) := by rfl
        have hmono : Qh ℝ (((↑) : (T.image M.position) → Plane) ∘ e) := by
          rw [heq]
          exact M.bRu T hT
        exact (affineIndependent_equiv e).mp hmono
      have le6 : s.image M.position ⊆ S.image M.position :=
        Finset.image_subset_image hsS
      have adFh : (S ∩ T).image M.position ⊆ S.image M.position :=
        Finset.image_subset_image Finset.inter_subset_left
      have fO := hSI.convexHull_inter le6 adFh
      rw [← Finset.coe_inter] at fO
      have gZh : x ∈ convexHull ℝ ((s ∩ (S ∩ T)).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.be9, fO]
        constructor
        · simpa only [Finset.coe_image] using hx.1
        · simpa only [Finset.coe_image] using daD
      have jWU : s ∩ (S ∩ T) = s ∩ T := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [jWU] at gZh
      have adFi : (s ∩ T).image M.position ⊆ T.image M.position :=
        Finset.image_subset_image Finset.inter_subset_right
      have le4 : t.image M.position ⊆ T.image M.position :=
        Finset.image_subset_image htT
      have kJ := hTI.convexHull_inter adFi le4
      rw [← Finset.coe_inter] at kJ
      have r0h : x ∈ convexHull ℝ (((s ∩ T) ∩ t).image M.position : Set Plane) := by
        rw [Finset.image_inter _ _ M.be9, kJ]
        exact ⟨gZh, by simpa only [Finset.coe_image] using hx.2⟩
      have hinter : (s ∩ T) ∩ t = s ∩ t := by
        ext v
        simp only [Finset.mem_inter]
        aesop
      rw [hinter] at r0h
      simpa only [Finset.coe_image] using r0h
    · intro x hx
      exact ⟨convexHull_mono (Set.image_mono Finset.inter_subset_left) hx,
        convexHull_mono (Set.image_mono Finset.inter_subset_right) hx⟩
end vE
namespace bzA
variable (K : bzA)
def cxE (s : Finset K.Vertex) : Set Plane :=
  convexHull ℝ (K.position '' s)
def support : Set Plane :=
  ⋃ s ∈ K.bxK, K.cxE s
theorem adFj (s : Finset K.Vertex) : Qd (K.cxE s) :=
  Set.Finite.isCompact_convexHull (𝕜 := ℝ) (s.finite_toSet.image K.position)
theorem fbC : Qd K.support :=
  K.bxK.finite_toSet.isCompact_biUnion fun s _ => K.adFj s
noncomputable def diU (e : Plane ≃ᵃ[ℝ] Plane) : bzA where
  Vertex := K.Vertex
  position := e ∘ K.position
  be9 := e.injective.comp K.be9
  bxK := K.bxK
  nonempty_of_mem := K.nonempty_of_mem
  card_le_three := K.card_le_three
  down_closed := K.down_closed
  affineIndependent := by
    intro s hs
    exact (K.affineIndependent s hs).map' e.toAffineMap e.injective
  dNR := by
    intro s hs t ht
    have hinter := K.dNR s hs t ht
    simp only [Function.comp_apply, ← Set.image_image]
    change convexHull ℝ (e.toAffineMap '' (K.position '' (s : Set K.Vertex))) ∩
        convexHull ℝ (e.toAffineMap '' (K.position '' (t : Set K.Vertex))) =
      convexHull ℝ
        (e.toAffineMap '' (K.position '' ((s ∩ t : Finset K.Vertex) : Set K.Vertex)))
    rw [← e.toAffineMap.image_convexHull, ← e.toAffineMap.image_convexHull,
      ← e.toAffineMap.image_convexHull]
    rw [← Set.image_inter (f := e.toAffineMap) e.injective, hinter]
@[simp] theorem afEp (e : Plane ≃ᵃ[ℝ] Plane) :
    (K.diU e).bxK = K.bxK := rfl
def cells : Finset (Finset K.Vertex) :=
  K.bxK.filter fun s => s.card = 3
noncomputable def nwe : bzA where
  Vertex := K.Vertex
  position := K.position
  be9 := K.be9
  bxK := K.bxK.filter fun s => s.card ≤ 2
  nonempty_of_mem := by
    intro s hs
    exact K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
  card_le_three := by
    intro s hs
    exact (Finset.mem_filter.mp hs).2.trans (by omega)
  down_closed := by
    intro s hs t hts ht
    apply Finset.mem_filter.mpr
    exact ⟨K.down_closed s (Finset.mem_filter.mp hs).1 t hts ht,
      (Finset.card_le_card hts).trans (Finset.mem_filter.mp hs).2⟩
  affineIndependent := by
    intro s hs
    exact K.affineIndependent s (Finset.mem_filter.mp hs).1
  dNR := by
    intro s hs t ht
    exact K.dNR s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
@[simp] theorem afEq {s : Finset K.Vertex} :
    s ∈ K.nwe.bxK ↔ s ∈ K.bxK ∧ s.card ≤ 2 := by
  classical
  exact Finset.mem_filter
@[simp] theorem afEr : K.nwe.position = K.position := rfl
@[simp] theorem afEs (s : Finset K.Vertex) :
    K.nwe.cxE s = K.cxE s := rfl
noncomputable def r0i (L K : bzA) : bzA := by
  classical
  exact {
    Vertex := L.Vertex
    position := L.position
    be9 := L.be9
    bxK := L.bxK.filter fun s =>
      ∃ t ∈ K.bxK, L.cxE s ⊆ K.cxE t
    nonempty_of_mem := by
      intro s hs
      exact L.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := by
      intro s hs
      exact L.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs u hus hu
      obtain ⟨hsL, t, htK, hst⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      refine ⟨L.down_closed s hsL u hus hu, t, htK, ?_⟩
      exact (convexHull_mono (Set.image_mono hus)).trans hst
    affineIndependent := by
      intro s hs
      exact L.affineIndependent s (Finset.mem_filter.mp hs).1
    dNR := by
      intro s hs t ht
      exact L.dNR s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }
@[simp] theorem afEt (L K : bzA) :
    (L.r0i K).position = L.position := rfl
@[simp] theorem afEu (L K : bzA) (s : Finset L.Vertex) :
    (L.r0i K).cxE s = L.cxE s := rfl
noncomputable def r0j (K : bzA) (A : Set Plane) : bzA := by
  classical
  exact {
    Vertex := K.Vertex
    position := K.position
    be9 := K.be9
    bxK := K.bxK.filter fun s => K.cxE s ⊆ A
    nonempty_of_mem := fun s hs => K.nonempty_of_mem s (Finset.mem_filter.mp hs).1
    card_le_three := fun s hs => K.card_le_three s (Finset.mem_filter.mp hs).1
    down_closed := by
      intro s hs t hts ht
      obtain ⟨hsK, hsA⟩ := Finset.mem_filter.mp hs
      apply Finset.mem_filter.mpr
      exact ⟨K.down_closed s hsK t hts ht,
        (convexHull_mono (Set.image_mono hts)).trans hsA⟩
    affineIndependent := fun s hs => K.affineIndependent s (Finset.mem_filter.mp hs).1
    dNR := fun s hs t ht =>
      K.dNR s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }
@[simp] theorem afEv (K : bzA) (A : Set Plane)
    {s : Finset K.Vertex} :
    s ∈ (K.r0j A).bxK ↔ s ∈ K.bxK ∧ K.cxE s ⊆ A := by
  classical
  exact Finset.mem_filter
@[simp] theorem afEw (K : bzA) (A : Set Plane)
    (s : Finset K.Vertex) :
    (K.r0j A).cxE s = K.cxE s := rfl
end bzA
namespace vE
variable (M : vE)
theorem toPlaneComplex_support :
    M.tobzA.support = ⋃ t ∈ M.triangles,
      convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
  ext x
  rw [bzA.support]
  simp only [tobzA, bzA.cxE, Set.mem_iUnion]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨-, t, ht, hst⟩ := M.cPp.mp hs
    exact ⟨t, ht, convexHull_mono (Set.image_mono hst) hxs⟩
  · rintro ⟨t, ht, hxt⟩
    refine ⟨t, ?_, hxt⟩
    exact M.cPp.mpr ⟨Finset.card_pos.mp (by rw [M.bkc t ht]; omega),
      t, ht, subset_rfl⟩
theorem bH4 (p : Fin 3 → Plane) (hp : Qh ℝ p) :
    (single p hp).tobzA.support = convexHull ℝ (Set.range p) := by
  rw [toPlaneComplex_support]
  ext x
  simp only [Set.mem_iUnion]
  unfold single
  constructor
  · rintro ⟨t, ht, hxt⟩
    change t ∈ ({Finset.univ} : Finset (Finset (Fin 3))) at ht
    have ht' : t = Finset.univ := Finset.mem_singleton.mp ht
    subst t
    change x ∈ convexHull ℝ
      (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3))) at hxt
    simpa using hxt
  · intro hx
    refine ⟨Finset.univ, ?_, ?_⟩
    · change (Finset.univ : Finset (Fin 3)) ∈
        ({Finset.univ} : Finset (Finset (Fin 3)))
      exact Finset.mem_singleton_self _
    · change x ∈ convexHull ℝ
        (p '' (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)))
      simpa using hx
theorem r0k (e : Plane ≃ᵃ[ℝ] Plane) :
    (M.diU e).tobzA.support = e '' M.tobzA.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles,
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex))) =
    e '' (⋃ t ∈ M.triangles, convexHull ℝ (M.position '' (t : Set M.Vertex)))
  have o7 (t : Finset M.Vertex) :
      convexHull ℝ ((fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex)) =
        e '' convexHull ℝ (M.position '' (t : Set M.Vertex)) := by
    have himage : (fun a : M.Vertex => e (M.position a)) '' (t : Set M.Vertex) =
        e '' (M.position '' (t : Set M.Vertex)) := by
      exact (Set.image_image e M.position (t : Set M.Vertex)).symm
    rw [himage]
    change convexHull ℝ (e.toAffineMap '' (M.position '' (t : Set M.Vertex))) =
      e.toAffineMap '' convexHull ℝ (M.position '' (t : Set M.Vertex))
    exact (e.toAffineMap.image_convexHull _).symm
  ext x
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨t, ht, hxt⟩
    rw [o7] at hxt
    obtain ⟨y, hyt, rfl⟩ := hxt
    exact ⟨y, ⟨t, ht, hyt⟩, rfl⟩
  · rintro ⟨y, ⟨t, ht, hyt⟩, rfl⟩
    exact ⟨t, ht, by rw [o7]; exact ⟨y, hyt, rfl⟩⟩
theorem i8q {V' : Type} [Fintype V'] [DecidableEq V']
    (b8s : V' → Plane) (ghg : Function.Injective b8s)
    (e : M.Vertex ↪ V') (arx : ∀ v, b8s (e v) = M.position v) :
    (M.reindex b8s ghg e arx).tobzA.support =
      M.tobzA.support := by
  rw [toPlaneComplex_support, toPlaneComplex_support]
  change (⋃ t ∈ M.triangles.image fun s => s.map e,
      convexHull ℝ (b8s '' (t : Set V'))) =
    ⋃ s ∈ M.triangles, convexHull ℝ (M.position '' (s : Set M.Vertex))
  have himage (s : Finset M.Vertex) :
      b8s '' ((s.map e : Finset V') : Set V') = M.position '' (s : Set M.Vertex) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_map]
    constructor
    · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, (arx v).symm⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, ⟨v, hv, rfl⟩, arx v⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, ht, hxt⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨s, hs, by rw [← himage]; exact hxt⟩
  · rintro ⟨s, hs, hxs⟩
    exact ⟨s.map e, Finset.mem_image.mpr ⟨s, hs, rfl⟩,
      by rw [himage]; exact hxs⟩
end vE
namespace bzA
variable (K : bzA)
def caI (K' K : bzA) : Prop :=
  K'.support = K.support ∧
    ∀ s' ∈ K'.bxK, ∃ s ∈ K.bxK, K'.cxE s' ⊆ K.cxE s
theorem caI.refl (K : bzA) : K.caI K :=
  ⟨rfl, fun s hs => ⟨s, hs, subset_rfl⟩⟩
theorem caI.trans {K₂ K₁ K₀ : bzA}
    (h₂₁ : K₂.caI K₁) (h₁₀ : K₁.caI K₀) :
    K₂.caI K₀ := by
  constructor
  · exact h₂₁.1.trans h₁₀.1
  · intro s hs
    obtain ⟨t, ht, hst⟩ := h₂₁.2 s hs
    obtain ⟨u, hu, htu⟩ := h₁₀.2 t ht
    exact ⟨u, hu, hst.trans htu⟩
end bzA
namespace adFk
end adFk
namespace adFl
end adFl
namespace bzA
variable (K : bzA)
theorem nwf {t : Finset K.Vertex} (ht : t ∈ K.cells) :
    t ∈ K.bxK :=
  (Finset.mem_filter.mp ht).1
theorem adFm {t : Finset K.Vertex} (ht : t ∈ K.cells) : t.card = 3 :=
  (Finset.mem_filter.mp ht).2
noncomputable def tovE : vE where
  Vertex := K.Vertex
  position := K.position
  be9 := K.be9
  triangles := K.cells
  bkc := fun _ ht => K.adFm ht
  bRu := fun t ht => K.affineIndependent t (K.nwf ht)
  b0j := fun s hs t ht =>
    K.dNR s (K.nwf hs) t (K.nwf ht)
@[simp] theorem toTriangleMesh_position : K.tovE.position = K.position := rfl
@[simp] theorem toTriangleMesh_triangles : K.tovE.triangles = K.cells := rfl
end bzA
end Poincare.Topology.Plane.anf
end
section
open Set Bornology
namespace Poincare.Topology.Plane
theorem adzl
    {U : Set (Qa ℝ (Fin 2))} (hbounded : IsBounded U)
    (hne : (interior U).Nonempty) : (frontier U).Infinite := by
  intro hfinite
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn := hfinite.countable.isConnected_compl_of_one_lt_rank hrank
  have hout : (closure U)ᶜ.Nonempty := nonempty_compl.mpr fun heq =>
    NormedSpace.unbounded_univ ℝ (Qa ℝ (Fin 2)) (heq ▸ hbounded.closure)
  have hdisjoint : Disjoint (interior U) (interior Uᶜ) :=
    disjoint_left.mpr fun x hx hx' => (interior_subset hx') (interior_subset hx)
  rcases hconn.isPreconnected.subset_or_subset isOpen_interior isOpen_interior hdisjoint
    (by rw [compl_frontier_eq_union_interior]) with lU | abY
  · obtain ⟨x, hx⟩ := hout
    have ag8 : x ∈ (frontier U)ᶜ := fun h => hx (frontier_subset_closure h)
    exact hx (subset_closure (interior_subset (lU ag8)))
  · obtain ⟨x, hx⟩ := hne
    have ag8 : x ∈ (frontier U)ᶜ := by
      rw [compl_frontier_eq_union_interior]
      exact Or.inl hx
    exact (interior_subset (abY ag8)) (interior_subset hx)
theorem adzm
    {U : Set (Qa ℝ (Fin 2))} (hU : IsOpen U)
    (hbounded : IsBounded U) (hne : U.Nonempty) : (frontier U).Infinite :=
  adzl hbounded (hU.interior_eq.symm ▸ hne)
end Poincare.Topology.Plane
end
section
open Set
open scoped Matrix Convex
namespace Poincare.Topology.Plane.Triangles
noncomputable section
private abbrev E2 := Qa ℝ (Fin 2)
variable {a b c d : ℝ}
private theorem rZJ (hab : a < b) (hcd : c < d) :
    Qh ℝ (![!₂[a, c], !₂[b, c], !₂[b, d]] : Fin 3 → E2) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  have h0 := congrArg (fun z : E2 => z 0) hsum
  have h1 := congrArg (fun z : E2 => z 1) hsum
  simp [Fin.sum_univ_succ] at hw h0 h1
  have hw2 : w 2 = 0 := by
    apply (mul_eq_zero.mp (show w 2 * (d - c) = 0 by
      nlinarith [congrArg (fun q : ℝ => q * c) hw])).resolve_right
    exact sub_ne_zero.mpr (ne_of_gt hcd)
  have hw0 : w 0 = 0 := by
    apply (mul_eq_zero.mp (show w 0 * (a - b) = 0 by
      nlinarith [congrArg (fun q : ℝ => q * b) hw])).resolve_right
    exact sub_ne_zero.mpr (ne_of_lt hab)
  fin_cases i <;> simp_all
private theorem rZK (hab : a < b) (hcd : c < d) :
    Qh ℝ (![!₂[a, c], !₂[a, d], !₂[b, d]] : Fin 3 → E2) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
  have h0 := congrArg (fun z : E2 => z 0) hsum
  have h1 := congrArg (fun z : E2 => z 1) hsum
  simp [Fin.sum_univ_succ] at hw h0 h1
  have hw2 : w 2 = 0 := by
    apply (mul_eq_zero.mp (show w 2 * (b - a) = 0 by
      nlinarith [congrArg (fun q : ℝ => q * a) hw])).resolve_right
    exact sub_ne_zero.mpr (ne_of_gt hab)
  have hw0 : w 0 = 0 := by
    apply (mul_eq_zero.mp (show w 0 * (c - d) = 0 by
      nlinarith [congrArg (fun q : ℝ => q * d) hw])).resolve_right
    exact sub_ne_zero.mpr (ne_of_lt hcd)
  fin_cases i <;> simp_all
def bdz (hab : a < b) (hcd : c < d) : Qr (Fin 3) ℝ E2 :=
  ⟨![!₂[a, c], !₂[b, c], !₂[b, d]], rZJ hab hcd,
    (rZJ hab hcd).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [E2, finrank_euclideanSpace])⟩
def bmf (hab : a < b) (hcd : c < d) : Qr (Fin 3) ℝ E2 :=
  ⟨![!₂[a, c], !₂[a, d], !₂[b, d]], rZK hab hcd,
    (rZK hab hcd).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
      (by simp [E2, finrank_euclideanSpace])⟩
@[simp] theorem afEe (hab : a < b) (hcd : c < d) (i : Fin 3) :
    bdz hab hcd i = ![!₂[a, c], !₂[b, c], !₂[b, d]] i := rfl
@[simp] theorem afEf (hab : a < b) (hcd : c < d) (i : Fin 3) :
    bmf hab hcd i = ![!₂[a, c], !₂[a, d], !₂[b, d]] i := rfl
private theorem rZL (B : Qr (Fin 3) ℝ E2)
    (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) {z : E2}
    (hz : ∑ i, w i • B i = z) (i : Fin 3) : B.coord i z = w i := by
  rw [← Finset.affineCombination_eq_linear_combination _ _ _ hw] at hz
  rw [← hz]
  exact B.coord_apply_combination_of_mem (Finset.mem_univ i) hw
theorem adDN (hab : a < b) (hcd : c < d) (z : E2) (i : Fin 3) :
    (bdz hab hcd).coord i z =
      ![1 - (z 0 - a) / (b - a),
        (z 0 - a) / (b - a) - (z 1 - c) / (d - c),
        (z 1 - c) / (d - c)] i := by
  apply rZL
  · simp [Fin.sum_univ_succ]
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_succ] <;>
      field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hcd)] <;> ring
theorem adDO (hab : a < b) (hcd : c < d) (z : E2) (i : Fin 3) :
    (bmf hab hcd).coord i z =
      ![1 - (z 1 - c) / (d - c),
        (z 1 - c) / (d - c) - (z 0 - a) / (b - a),
        (z 0 - a) / (b - a)] i := by
  apply rZL
  · simp [Fin.sum_univ_succ]
  · ext j
    fin_cases j <;> simp [Fin.sum_univ_succ] <;>
      field_simp [ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hcd)] <;> ring
theorem fGm (hab : a < b) (hcd : c < d) (z : E2) :
    z ∈ convexHull ℝ (range (bdz hab hcd)) ↔
      0 ≤ (z 1 - c) / (d - c) ∧
      (z 1 - c) / (d - c) ≤ (z 0 - a) / (b - a) ∧
      (z 0 - a) / (b - a) ≤ 1 := by
  rw [AffineBasis.convexHull_eq_nonneg_coord]
  simp only [mem_ofPred_eq, adDN, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero,
    and_true]
  constructor <;> intro h <;> rcases h with ⟨h0, h1, h2⟩ <;> constructor <;> try linarith
  all_goals constructor <;> linarith
theorem gpO (hab : a < b) (hcd : c < d) (z : E2) :
    z ∈ convexHull ℝ (range (bmf hab hcd)) ↔
      0 ≤ (z 0 - a) / (b - a) ∧
      (z 0 - a) / (b - a) ≤ (z 1 - c) / (d - c) ∧
      (z 1 - c) / (d - c) ≤ 1 := by
  rw [AffineBasis.convexHull_eq_nonneg_coord]
  simp only [mem_ofPred_eq, adDO, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero,
    and_true]
  constructor <;> intro h <;> rcases h with ⟨h0, h1, h2⟩ <;> constructor <;> try linarith
  all_goals constructor <;> linarith
private theorem rZM (hab : a < b) (x : ℝ) :
    (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 ↔ x ∈ Icc a b := by
  simp only [mem_Icc, le_div_iff₀ (sub_pos.mpr hab),
    div_le_iff₀ (sub_pos.mpr hab), zero_mul, one_mul]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
theorem dNS (hab : a < b) (hcd : c < d) :
    convexHull ℝ (range (bdz hab hcd)) ∪
      convexHull ℝ (range (bmf hab hcd)) =
      {z : E2 | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} := by
  ext z
  simp only [mem_union, mem_ofPred_eq, fGm,
    gpO]
  rw [← rZM hab, ← rZM hcd]
  simp only [mem_Icc]
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩) <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases le_total ((z 1 - c) / (d - c)) ((z 0 - a) / (b - a)) with h | h
    · exact Or.inl ⟨hy0, h, hx1⟩
    · exact Or.inr ⟨hx0, h, hy1⟩
theorem rZN (hab : a < b) (hcd : c < d) :
    convexHull ℝ (range (bdz hab hcd)) ∩
      convexHull ℝ (range (bmf hab hcd)) =
      affineSegment ℝ (!₂[a, c] : E2) !₂[b, d] := by
  rw [affineSegment_eq_segment]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨hy0, hyx, hx1⟩ := (fGm hab hcd z).mp hz.1
    obtain ⟨hx0, hxy, hy1⟩ := (gpO hab hcd z).mp hz.2
    have heq := le_antisymm hxy hyx
    rw [segment_eq_image]
    refine ⟨(z 0 - a) / (b - a), ⟨hx0, hx1⟩, ?_⟩
    have hX : (z 0 - a) / (b - a) * (b - a) = z 0 - a :=
      div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hab))
    have hY : (z 0 - a) / (b - a) * (d - c) = z 1 - c := by
      rw [heq]
      exact div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hcd))
    ext i
    fin_cases i <;> simp <;> nlinarith
  · intro z hz
    constructor
    · exact segment_subset_convexHull
        (show (!₂[a, c] : E2) ∈ range (bdz hab hcd) from ⟨0, rfl⟩)
        (show (!₂[b, d] : E2) ∈ range (bdz hab hcd) from ⟨2, rfl⟩) hz
    · exact segment_subset_convexHull
        (show (!₂[a, c] : E2) ∈ range (bmf hab hcd) from ⟨0, rfl⟩)
        (show (!₂[b, d] : E2) ∈ range (bmf hab hcd) from ⟨2, rfl⟩) hz
end
end Poincare.Topology.Plane.Triangles
end
section
open scoped Topology
namespace Topology.IsQuotientMap
variable {X Y Z : Type*} [Qb X] [Qb Y]
  [Qb Z] {f : C(X, Y)} {g : C(X, Z)}
noncomputable def fj7 (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') : Y ≃ₜ Z where
  toFun := hf.lift g (fun {x x'} hx ↦ (h x x').mp hx)
  invFun := hg.lift f (fun {x x'} hx ↦ (h x x').mpr hx)
  left_inv := by
    intro y
    obtain ⟨x, rfl⟩ := hf.surjective y
    have hfg := congrArg (fun k : C(X, Z) ↦ k x) (hf.lift_comp g (fun {x x'} hx ↦ (h x x').mp hx))
    have hgf := congrArg (fun k : C(X, Y) ↦ k x) (hg.lift_comp f (fun {x x'} hx ↦ (h x x').mpr hx))
    change (hg.lift f _) ((hf.lift g _) (f x)) = f x
    simp only [ContinuousMap.comp_apply] at hfg hgf
    rw [hfg]
    exact hgf
  right_inv := by
    intro z
    obtain ⟨x, rfl⟩ := hg.surjective z
    have hfg := congrArg (fun k : C(X, Z) ↦ k x) (hf.lift_comp g (fun {x x'} hx ↦ (h x x').mp hx))
    have hgf := congrArg (fun k : C(X, Y) ↦ k x) (hg.lift_comp f (fun {x x'} hx ↦ (h x x').mpr hx))
    change (hf.lift g _) ((hg.lift f _) (g x)) = g x
    simp only [ContinuousMap.comp_apply] at hfg hgf
    rw [hgf]
    exact hfg
  continuous_toFun := (hf.lift g _).continuous
  continuous_invFun := (hg.lift f _).continuous
@[simp]
theorem fSQ (hf : IsQuotientMap f) (hg : IsQuotientMap g)
    (h : ∀ x x', f x = f x' ↔ g x = g x') (x : X) :
    hf.fj7 hg h (f x) = g x :=
  congrArg (fun k : C(X, Z) ↦ k x)
    (hf.lift_comp g (fun {x x'} hx ↦ (h x x').mp hx))
end Topology.IsQuotientMap
namespace IsOpenQuotientMap
variable {X Y : Type*} [Qb X] [Qb Y] {f : X → Y}
theorem qhI (hf : IsOpenQuotientMap f) (s : Set Y)
    (hs : IsOpen (f ⁻¹' s)) : IsOpenQuotientMap (s.restrictPreimage f) :=
  ⟨hf.surjective.restrictPreimage s, hf.continuous.restrictPreimage,
    hf.isOpenMap.mapsToRestrict hs (Set.mapsTo_preimage f s)⟩
end IsOpenQuotientMap
namespace Poincare.Topology
variable {X : Type*} [Qb X]
theorem fj6 (r : Setoid X) (τ : X → X)
    (hτ : Qe τ) (hr : ∀ x y, r x y ↔ x = y ∨ x = τ y) :
    IsOpenQuotientMap (@Quotient.mk' X r) := by
  refine ⟨Quotient.mk'_surjective, continuous_quotient_mk', ?_⟩
  intro U hU
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  have hsat : (@Quotient.mk' X r) ⁻¹' ((@Quotient.mk' X r) '' U) =
      U ∪ τ ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y, hy, heq⟩
      rcases (hr y x).mp (Quotient.exact heq) with h | h
      · exact Or.inl (h ▸ hy)
      · exact Or.inr (show τ x ∈ U from h ▸ hy)
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨τ x, hx, Quotient.sound ((hr (τ x) x).mpr (Or.inr rfl))⟩
  rw [hsat]
  exact hU.union (hU.preimage hτ)
end Poincare.Topology
end
section
set_option autoImplicit true
universe u
namespace Poincare.Topology.SecondCountable
variable (X : Type u) [Qb X] [T0Space X] [SecondCountableTopology X]
theorem adQ5 :
    Exists fun f : X -> Set Nat => Function.Injective f := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis X
  refine ⟨fun x => {i | x ∈ b i}, ?_⟩
  intro x y hxy
  apply hb.eq_iff.mpr
  rintro s ⟨i, rfl⟩
  exact Set.ext_iff.mp hxy i
theorem small : Small.{0} X := by
  obtain ⟨f, hf⟩ := adQ5 X
  exact small_of_injective hf
noncomputable def bBI :
    letI : Small.{0} X := small X
    Homeomorph X (Shrink.{0} X) := by
  letI : Small.{0} X := small X
  exact Shrink.homeomorph X
end Poincare.Topology.SecondCountable
end
section
set_option autoImplicit true
namespace Poincare
open Filter Set
open scoped _root_.Topology
theorem dBC
    {P : ℕ → ℕ → Prop} (hP : ∀ j, ∀ᶠ k in atTop, P j k) :
    ∃ φ : ℕ → ℕ, Qo φ ∧ ∀ k j, j ≤ k → P j (φ k) := by
  classical
  choose N hN using fun j => eventually_atTop.1 (hP j)
  let φ : ℕ → ℕ := fun k => Nat.rec (N 0) (fun j m => max (m + 1) (N (j + 1))) k
  have hφ : Qo φ := strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hNφ (k : ℕ) : N k ≤ φ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  exact ⟨φ, hφ, fun k j hjk => hN j (φ k) ((hNφ j).trans (hφ.monotone hjk))⟩
theorem lHI
    {X : ℕ → Type*} [∀ j, Qb (X j)]
    [∀ j, FirstCountableTopology (X j)]
    (u : ∀ j, ℕ → X j) (K : ∀ j, Set (X j))
    (hK : ∀ j, Qd (K j))
    (hu : ∀ j, ∀ᶠ k in atTop, u j k ∈ K j) :
    ∃ a : ∀ j, X j, (∀ j, a j ∈ K j) ∧ ∃ φ : ℕ → ℕ,
      Qo φ ∧ ∀ j, Tendsto (u j ∘ φ) atTop (𝓝 (a j)) := by
  choose N hN using fun j => eventually_atTop.1 (hu j)
  let v : ℕ → ∀ j, X j := fun k j => u j (max k (N j))
  have hv : ∀ k, v k ∈ {f : ∀ j, X j | ∀ j, f j ∈ K j} :=
    fun k j => hN j _ (le_max_right k (N j))
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_pi_infinite hK).tendsto_subseq hv
  refine ⟨a, ha, φ, hφ, fun j => ?_⟩
  apply ((tendsto_pi_nhds.mp hlim) j).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (N j))] with k hk
  simp only [v, Function.comp_apply, max_eq_left hk]
end Poincare
end
section
set_option autoImplicit true
noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology
namespace Poincare.Topology
universe u v
variable {X : TopCat.{max u v}} {T : X → Type v} (P : TopCat.LocalPredicate T)
theorem adQ4
    (l : C(X, (TopCat.subsheafToTypes P).presheaf.EtaleSpace))
    (hl : ∀ x, (l x).base = x) :
    ∃ f : (TopCat.subsheafToTypes P).presheaf.obj (op ⊤),
      ∀ x, l x = ⟨x, (TopCat.subsheafToTypes P).presheaf.germ ⊤ x (by trivial) f⟩ := by
  let F := (TopCat.subsheafToTypes P).presheaf
  have adi (x : X) : ∃ a : F.stalk x, l x = ⟨x, a⟩ := by
    generalize he : l x = z
    have hz : z.base = x := he ▸ hl x
    rcases z with ⟨y, a⟩
    dsimp at hz
    subst y
    exact ⟨a, rfl⟩
  choose s hs using adi
  have hcont : Qe (fun x => (⟨x, s x⟩ : F.EtaleSpace)) := by
    simpa only [← hs] using l.continuous
  have hvalue (x : X) : ∃ a : T x, ∀ (U : Opens X) (hx : x ∈ U)
      (f : F.obj (op U)), F.germ U x hx f = s x → f.1 ⟨x, hx⟩ = a := by
    obtain ⟨V, hxV, f, hf⟩ := F.exists_germ_eq (s x)
    refine ⟨f.1 ⟨x, hxV⟩, ?_⟩
    intro U hxU g hg
    obtain ⟨W, hxW, iWU, iWV, hgf⟩ := F.germ_eq x hxU hxV g f (hg.trans hf.symm)
    exact congrArg (fun k : F.obj (op W) => k.1 ⟨x, hxW⟩) hgf
  choose a ha using hvalue
  have hlocal (x : X) : ∃ (U : Opens X) (hxU : x ∈ U)
      (f : F.obj (op U)), ∀ y (hy : y ∈ U), s y = F.germ U y hy f := by
    obtain ⟨V, hxV, f, hf⟩ :=
      TopCat.Presheaf.EtaleSpace.exists_section_of_tendsto
        (show ContinuousAt (fun y => (⟨y, s y⟩ : F.EtaleSpace)) x from hcont.continuousAt)
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp hf
    let U : Opens X := V ⊓ ⟨W, hWo⟩
    refine ⟨U, ⟨hxV, hxW⟩, F.map (Opens.infLELeft V ⟨W, hWo⟩).op f, ?_⟩
    intro y hy
    obtain ⟨hyV, hfy⟩ := hW hy.2
    rw [F.germ_res_apply]
    exact hfy
  let f (x : (⊤ : Opens X)) : T x := a x
  have hf : P.pred f := by
    apply P.locality
    intro x
    obtain ⟨U, hxU, g, hg⟩ := hlocal x
    refine ⟨U, hxU, homOfLE le_top, ?_⟩
    convert g.property using 1
    funext y
    exact (ha y U y.property g (hg y y.property).symm).symm
  refine ⟨⟨f, hf⟩, ?_⟩
  intro x
  rw [hs]
  congr 1
  obtain ⟨U, hxU, g, hg⟩ := hlocal x
  rw [hg x hxU]
  symm
  apply F.germ_ext U hxU (homOfLE le_top) (𝟙 U)
  apply Subtype.ext
  funext y
  exact (ha y U y.property g (hg y y.property).symm).symm
theorem kIs
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hP : ∀ x, ∃ (U : Opens X), x ∈ U ∧ ∀ y (hy : y ∈ U),
      Function.Bijective ((TopCat.subsheafToTypes P).presheaf.germ U y hy))
    (x₀ : X) (g₀ : (TopCat.subsheafToTypes P).presheaf.stalk x₀) :
    ∃ f : (TopCat.subsheafToTypes P).presheaf.obj (op ⊤),
      (TopCat.subsheafToTypes P).presheaf.germ ⊤ x₀ (by trivial) f = g₀ := by
  let F := (TopCat.subsheafToTypes P).presheaf
  have hcov := TopCat.Presheaf.EtaleSpace.isCoveringMap_base hP
  obtain ⟨l, ⟨hl₀, hl⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ ⟨x₀, g₀⟩ rfl
  obtain ⟨f, hf⟩ := adQ4 P l
    (fun x => congrFun hl x)
  refine ⟨f, ?_⟩
  have heq := (hf x₀).symm.trans hl₀
  cases heq
  rfl
end Poincare.Topology
end
end
section
namespace PoincareMT.Surface.Combinatorial.Incidence
open Matrix
def ghw {V E : Type*} (ends : E → V × V) : Prop :=
  ∀ v w, Relation.EqvGen (fun a b => ∃ e, ends e = (a, b)) v w
noncomputable def a4f {V E : Type*}
    (ends : E → V × V) : Matrix E V (ZMod 2) := by
  classical
  exact fun e v =>
    (if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0)
@[simp]
theorem iah {V E : Type*} [Fintype V]
    (ends : E → V × V) (x : V → ZMod 2) (e : E) :
    (a4f ends).mulVec x e = x (ends e).1 + x (ends e).2 := by
  classical
  simp only [a4f, Matrix.mulVec, dotProduct]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  simp
theorem adQW {V E : Type*} [Fintype V] [Nonempty V]
    (ends : E → V × V) (hc : ghw ends) (x : V → ZMod 2) :
    x ∈ LinearMap.ker (a4f ends).mulVecLin ↔
      ∃ c : ZMod 2, x = fun _ => c := by
  classical
  constructor
  · intro hx
    let v₀ : V := Classical.choice (inferInstance : Nonempty V)
    have hstep : ∀ {a b : V}, (∃ e, ends e = (a, b)) → x a = x b := by
      rintro a b ⟨e, he⟩
      have heq : (a4f ends).mulVec x e = 0 := by
        have hx' := LinearMap.mem_ker.mp hx
        simpa [Matrix.mulVecLin_apply] using congrFun hx' e
      have heq' : x a + x b = 0 := by
        simpa [he, iah] using heq
      simpa [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left heq'
    have hconst : ∀ {a b : V},
        Relation.EqvGen (fun a b => ∃ e, ends e = (a, b)) a b → x a = x b := by
      intro a b hab
      induction hab with
      | rel a b hab => exact hstep hab
      | refl a => rfl
      | symm a b hab ih => exact ih.symm
      | trans a b c hab hbc ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨x v₀, funext (fun v => ?_)⟩
    exact (hconst (hc v₀ v)).symm
  · rintro ⟨c, rfl⟩
    apply LinearMap.mem_ker.mpr
    funext e
    simp only [Matrix.mulVecLin_apply, iah]
    exact CharTwo.add_self_eq_zero c
private lemma r5d {V E : Type*} [Fintype V] [Fintype E]
    (A : Matrix E V (ZMod 2)) :
    A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = Fintype.card V := by
  classical
  have hrank : A.rank = Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) := by
    have h := Matrix.rank_eq_finrank_range_toLin A (Pi.basisFun (ZMod 2) E)
      (Pi.basisFun (ZMod 2) V)
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    exact h
  calc
    A.rank + Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) =
        Module.finrank (ZMod 2) (LinearMap.range A.mulVecLin) +
          Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) := by rw [hrank]
    _ = Module.finrank (ZMod 2) (V → ZMod 2) := by
      exact LinearMap.finrank_range_add_finrank_ker
        (K := ZMod 2) (V := V → ZMod 2) (V₂ := E → ZMod 2) A.mulVecLin
    _ = Fintype.card V := by simp
private lemma r5e {V E : Type*} [Fintype V] [Fintype E]
    [Nonempty V] (ends : E → V × V) (hc : ghw ends) :
    Fintype.card V - 1 ≤ (a4f ends).rank := by
  classical
  let dQs : V → ZMod 2 := fun _ => 1
  have adQX : LinearMap.ker (a4f ends).mulVecLin ≤
      (ZMod 2) ∙ dQs := by
    intro x hx
    obtain ⟨c, hxc⟩ := (adQW ends hc x).mp hx
    rw [hxc]
    apply Submodule.mem_span_singleton.mpr
    exact ⟨c, by ext; simp [dQs]⟩
  have afE6 : Module.finrank (ZMod 2)
      (LinearMap.ker (a4f ends).mulVecLin) ≤ 1 := by
    have hone : dQs ≠ 0 := by
      intro h
      have hh := congrFun h (Classical.choice (inferInstance : Nonempty V))
      simpa [dQs] using hh
    calc
      _ ≤ Module.finrank (ZMod 2) ((ZMod 2) ∙ dQs) :=
        Submodule.finrank_mono adQX
      _ = 1 := finrank_span_singleton hone
  have hrank := r5d (a4f ends)
  omega
theorem adKq {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F] [Nonempty V] [Nonempty F]
    (ends : E → V × V) (ffp : E → F × F)
    (hV : ghw ends)
    (hF : ghw ffp)
    (fq : (a4f ends).transpose *
      a4f ffp = 0) :
    (Fintype.card V : ℤ) - Fintype.card E + Fintype.card F ≤ 2 := by
  classical
  let A := a4f ends
  let B := a4f ffp
  have adQY : Fintype.card V - 1 ≤ A.rank := by
    simpa [A] using r5e ends hV
  have adQZ : Fintype.card F - 1 ≤ B.rank := by
    simpa [B] using r5e ffp hF
  have hcomp : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.transpose.mulVecLin := by
    rw [LinearMap.range_le_ker_iff]
    rw [← Matrix.mulVecLin_mul]
    simpa [A, B] using congrArg Matrix.mulVecLin fq
  have erQ : Module.finrank (ZMod 2) (LinearMap.range B.mulVecLin) = B.rank := by
    have h := Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun (ZMod 2) E)
      (Pi.basisFun (ZMod 2) F)
    rw [Matrix.toLin_eq_toLin', Matrix.toLin'_apply'] at h
    exact h.symm
  have adQ0 : Module.finrank (ZMod 2) (LinearMap.ker A.transpose.mulVecLin) =
      Fintype.card E - A.rank := by
    have adQ1 := r5d A.transpose
    have afE7 : A.rank + Module.finrank (ZMod 2)
        (LinearMap.ker A.transpose.mulVecLin) = Fintype.card E := by
      calc
        A.rank + Module.finrank (ZMod 2)
            (LinearMap.ker A.transpose.mulVecLin) = A.transpose.rank +
              Module.finrank (ZMod 2) (LinearMap.ker A.transpose.mulVecLin) := by
                simpa using congrArg (fun r : ℕ => r +
                  Module.finrank (ZMod 2) (LinearMap.ker A.transpose.mulVecLin))
                  (Matrix.rank_transpose A).symm
        _ = Fintype.card E := adQ1
    omega
  have afE8 : B.rank ≤ Fintype.card E - A.rank := by
    rw [← erQ, ← adQ0]
    exact Submodule.finrank_mono hcomp
  have afE9 : A.rank ≤ Fintype.card E := by
    exact A.rank_le_card_height
  have adQ2 : A.rank + B.rank ≤ Fintype.card E := by
    omega
  have afFa : (Fintype.card V : ℤ) - 1 ≤ (A.rank : ℤ) := by
    have hcast : ((Fintype.card V - 1 : ℕ) : ℤ) =
        (Fintype.card V : ℤ) - 1 := by
      rw [Nat.cast_sub (m := 1) (n := Fintype.card V)
        (Nat.succ_le_of_lt (Fintype.card_pos (α := V)))]
      norm_num
    rw [← hcast]
    exact_mod_cast adQY
  have afFb : (Fintype.card F : ℤ) - 1 ≤ (B.rank : ℤ) := by
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) =
        (Fintype.card F : ℤ) - 1 := by
      rw [Nat.cast_sub (m := 1) (n := Fintype.card F)
        (Nat.succ_le_of_lt (Fintype.card_pos (α := F)))]
      norm_num
    rw [← hcast]
    exact_mod_cast adQZ
  have afFc : (A.rank : ℤ) + (B.rank : ℤ) ≤ Fintype.card E := by
    exact_mod_cast adQ2
  omega
end PoincareMT.Surface.Combinatorial.Incidence
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qb M]
  [ChartedSpace (Qa ℝ (Fin 2)) M]
theorem r2d (x : M) :
    ∃ r : ℝ, 0 < r ∧
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target := by
  exact Metric.nhds_basis_closedBall.mem_iff.mp
    ((chartAt (Qa ℝ (Fin 2)) x).open_target.mem_nhds
      ((chartAt (Qa ℝ (Fin 2)) x).map_source (mem_chart_source _ x)))
theorem e6u (x : M) {r : ℝ}
    (hr : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    Qd ((chartAt (Qa ℝ (Fin 2)) x).symm ''
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) r) :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt (Qa ℝ (Fin 2)) x).symm.continuousOn.mono hr)
theorem adKx (x : M) {r : ℝ}
    (hr : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    (chartAt (Qa ℝ (Fin 2)) x).symm ''
        closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).source := by
  rintro _ ⟨y, hy, rfl⟩
  exact (chartAt (Qa ℝ (Fin 2)) x).map_target (hr hy)
theorem nw3 (x : M) {r : ℝ}
    (hr : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    IsOpen ((chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) r) :=
  (chartAt (Qa ℝ (Fin 2)) x).isOpen_image_symm_of_subset_target
    isOpen_ball (ball_subset_closedBall.trans hr)
theorem r2e (x : M) {r : ℝ} (hr : 0 < r) :
    x ∈ (chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) r :=
  ⟨_, mem_ball_self hr, (chartAt (Qa ℝ (Fin 2)) x).left_inv
    (mem_chart_source _ x)⟩
private theorem r2i (x : M) {K : Set (Qa ℝ (Fin 2))}
    (hK : K ⊆ (chartAt (Qa ℝ (Fin 2)) x).target) :
    (chartAt (Qa ℝ (Fin 2)) x).symm.IsImage K
      ((chartAt (Qa ℝ (Fin 2)) x).symm '' K) := by
  intro y hy
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact ((chartAt (Qa ℝ (Fin 2)) x).symm.injOn (hK hz) hy hzy) ▸ hz
  · exact mem_image_of_mem _
theorem nw5 (x : M) {K : Set (Qa ℝ (Fin 2))}
    (hK : K ⊆ (chartAt (Qa ℝ (Fin 2)) x).target) :
    interior ((chartAt (Qa ℝ (Fin 2)) x).symm '' K) =
      (chartAt (Qa ℝ (Fin 2)) x).symm '' interior K := by
  have himage : (chartAt (Qa ℝ (Fin 2)) x).symm '' K ⊆
      (chartAt (Qa ℝ (Fin 2)) x).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt (Qa ℝ (Fin 2)) x).map_target (hK hz)
  simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
    inter_eq_right.mpr (interior_subset.trans hK),
    inter_eq_right.mpr (interior_subset.trans himage)] using
    (r2i x hK).interior.image_eq.symm
theorem i8A [T2Space M] (x : M)
    {K : Set (Qa ℝ (Fin 2))} (hcompact : Qd K)
    (hK : K ⊆ (chartAt (Qa ℝ (Fin 2)) x).target) :
    frontier ((chartAt (Qa ℝ (Fin 2)) x).symm '' K) =
      (chartAt (Qa ℝ (Fin 2)) x).symm '' frontier K := by
  have himage : (chartAt (Qa ℝ (Fin 2)) x).symm '' K ⊆
      (chartAt (Qa ℝ (Fin 2)) x).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (chartAt (Qa ℝ (Fin 2)) x).map_target (hK hz)
  have cHM : Qd ((chartAt (Qa ℝ (Fin 2)) x).symm '' K) :=
    hcompact.image_of_continuousOn
      ((chartAt (Qa ℝ (Fin 2)) x).symm.continuousOn.mono hK)
  simpa only [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
    inter_eq_right.mpr (hcompact.isClosed.frontier_subset.trans hK),
    inter_eq_right.mpr (cHM.isClosed.frontier_subset.trans himage)] using
    (r2i x hK).frontier.image_eq.symm
theorem r2g [T2Space M] (x : M) {r : ℝ} (hpos : 0 < r)
    (hr : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    closure ((chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) r) =
      (chartAt (Qa ℝ (Fin 2)) x).symm ''
        closedBall (chartAt (Qa ℝ (Fin 2)) x x) r := by
  have hc : Qd (closure (ball (chartAt (Qa ℝ (Fin 2)) x x) r)) := by
    rw [closure_ball _ hpos.ne']
    exact isCompact_closedBall _ _
  have hcont : Qg (chartAt (Qa ℝ (Fin 2)) x).symm
      (closure (ball (chartAt (Qa ℝ (Fin 2)) x x) r)) := by
    rw [closure_ball _ hpos.ne']
    exact (chartAt (Qa ℝ (Fin 2)) x).symm.continuousOn.mono hr
  simpa only [closure_ball _ hpos.ne'] using (image_closure_of_isCompact hc hcont).symm
end PoincareMT.Topology.Surface
end
section
open Set
open scoped Convex Pointwise Topology
namespace PoincareMT.Topology.Surface
noncomputable section
private def kzM
    (b : Qr (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    Affine.Simplex ℝ (Qa ℝ (Fin 2)) 2 :=
  ⟨b, b.ind⟩
private lemma adKv
    (b : Qr (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    (kzM b).interior =
      interior (convexHull ℝ (Set.range b)) := by
  ext x
  constructor
  · rintro ⟨w, hw, hwI, hwx⟩
    rw [AffineBasis.interior_convexHull]
    intro i
    rw [← hwx]
    change 0 < b.coord i (Finset.univ.affineCombination ℝ b w)
    rw [b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
    exact (hwI i).1
  · intro hx
    rw [AffineBasis.interior_convexHull] at hx
    refine ⟨fun i => b.coord i x, b.sum_coord_apply_eq_one x, ?_,
      b.affineCombination_coord_eq_self x⟩
    intro i
    exact ⟨hx i, by
      rw [← b.sum_coord_apply_eq_one x]
      obtain ⟨j, hji⟩ := exists_ne i
      exact Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (hx j) (fun k _ _ => (hx k).le)⟩
private theorem adKw
    (b : Qr (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    frontier (convexHull ℝ (Set.range b)) =
      ⋃ i : Fin 3,
        convexHull ℝ (Set.range ((kzM b).faceOpposite i).points) := by
  let s := kzM b
  have hsclosed : IsClosed (convexHull ℝ (Set.range b)) := by
    exact (Set.finite_range b).isClosed_convexHull ℝ
  calc
    _ = convexHull ℝ (Set.range b) \ interior (convexHull ℝ (Set.range b)) :=
      hsclosed.frontier_eq
    _ = s.closedInterior \ s.interior := by
      rw [show s.interior = interior (convexHull ℝ (Set.range b)) from
        adKv b,
        ← Affine.Simplex.convexHull_eq_closedInterior s]
      rfl
    _ = ⋃ i : Fin 3, (s.faceOpposite i).closedInterior :=
      s.closedInterior_sdiff_interior
    _ = _ := by simp only [Affine.Simplex.convexHull_eq_closedInterior]; rfl
theorem dyu
    (b : Qr (Fin 3) ℝ (Qa ℝ (Fin 2))) :
    frontier (convexHull ℝ (Set.range b)) =
      ⋃ i : Fin 3,
        affineSegment ℝ (b (Fin.succAbove i 0)) (b (Fin.succAbove i 1)) := by
  rw [adKw b]
  congr 1
  funext i
  rw [Affine.Simplex.convexHull_eq_closedInterior,
    Affine.Simplex.closedInterior_eq_affineSegment]
  simp [kzM, Affine.Simplex.faceOpposite_point_eq_point_succAbove]
end
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology
namespace Poincare.Topology
theorem pbD
    {ι X Y Z : Type*} [Qn Z]
    {l : Filter ι} {K : Set X} {S : Set Y}
    {f : ι → X × Y → Z} {g : Y → Z}
    (h : ∀ q : ι → X, (∀ i, q i ∈ K) →
      Qj (fun i y => f i (q i, y)) g l S) :
    Qj f (fun z => g z.2) l (K ×ˢ S) := by
  classical
  rcases K.eq_empty_or_nonempty with hK | ⟨x₀, hx₀⟩
  · simpa only [hK, empty_prod] using
      (tendstoUniformlyOn_empty :
        Qj f (fun z => g z.2) l ∅)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let bad (i : ι) (x : K) := ∃ y ∈ S, ¬ dist (g y) (f i (x, y)) < ε
  let q : ι → K := fun i =>
    if hb : ∃ x : K, bad i x then hb.choose else ⟨x₀, hx₀⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (h (fun i => q i) (fun i => (q i).property)) ε hε] with i hi
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  by_contra hbad
  have hex : ∃ x : K, bad i x := ⟨⟨x, hx⟩, y, hy, hbad⟩
  have hbq : bad i (q i) := by
    dsimp only [q]
    rw [dif_pos hex]
    exact hex.choose_spec
  obtain ⟨z, hz, aKA⟩ := hbq
  exact aKA (hi z hz)
theorem adHm
    {ι X Y Z : Type*} [Qb X] [Qn Z]
    {l : Filter ι} {K : Set X} {S : Set Y}
    {f : ι → X × Y → Z} {g : Y → Z}
    (hK : Qd K)
    (hlocal : ∀ p ∈ K, ∃ U, IsOpen U ∧ p ∈ U ∧
      Qj f (fun z => g z.2) l ((K ∩ U) ×ˢ S)) :
    Qj f (fun z => g z.2) l (K ×ˢ S) := by
  apply hK.induction_on
    (p := fun T => Qj f (fun z => g z.2) l (T ×ˢ S))
  · simpa only [empty_prod] using
      (tendstoUniformlyOn_empty :
        Qj f (fun z => g z.2) l ∅)
  · intro A B hAB hB
    exact hB.mono (fun _ hz => ⟨hAB hz.1, hz.2⟩)
  · intro A B hA hB
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA ε hε,
      Metric.tendstoUniformlyOn_iff.mp hB ε hε] with i hiA hiB
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact hx.elim (fun h => hiA (x, y) ⟨h, hy⟩) (fun h => hiB (x, y) ⟨h, hy⟩)
  · intro p hp
    obtain ⟨U, hU, hpU, hconv⟩ := hlocal p hp
    exact ⟨K ∩ U, inter_mem_nhdsWithin K (hU.mem_nhds hpU), hconv⟩
theorem pbC
    {ι X Y Z : Type*} [Qb X] [Qn Z]
    {l : Filter ι} {K : Set X} {S : Set Y}
    {f : ι → X × Y → Z} {g : Y → Z}
    (hK : Qd K)
    (hlocal : ∀ p ∈ K, ∃ U, IsOpen U ∧ p ∈ U ∧
      ∀ q : ι → X, (∀ i, q i ∈ K ∩ U) →
        Qj (fun i y => f i (q i, y)) g l S) :
    Qj f (fun z => g z.2) l (K ×ˢ S) := by
  apply adHm hK
  intro p hp
  obtain ⟨U, hU, hpU, hconv⟩ := hlocal p hp
  exact ⟨U, hU, hpU, pbD hconv⟩
end Poincare.Topology
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Topology
namespace Poincare.VectorBundle
variable {B : Type*} [Qb B]
  {F : Type*} [Qf F] [Qk ℝ F]
  {E : B → Type*} [Qb (TotalSpace F E)]
  [∀ x, Qf (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]
lemma jgC : Qe (fun q : TotalSpace F E => ‖q.2‖) := by
  have h : Qe (fun q : TotalSpace F E => inner ℝ q.2 q.2) :=
    Continuous.inner_bundle (F := F) continuous_id continuous_id
  simpa only [Function.comp_def, real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using
    Real.continuous_sqrt.comp h
theorem kJU [T2Space B] [LocallyCompactSpace B]
    [FiniteDimensional ℝ F] {K : Set B} (hK : Qd K) (R : ℝ) :
    Qd {q : TotalSpace F E | q.1 ∈ K ∧ ‖q.2‖ ≤ R} := by
  classical
  choose C hCpos hC using eventually_norm_trivializationAt_lt F E
  let e := fun x : B => trivializationAt F E x
  have hnb (x : B) : {y | y ∈ (e x).baseSet ∧
      ‖(e x).continuousLinearMapAt ℝ y‖ < C x} ∈ 𝓝 x :=
    inter_mem ((e x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)) (hC x)
  choose L hLmem dQJ eyK using fun x => local_compact_nhds (hnb x)
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover L (fun x _ => hLmem x)
  let A := fun x => (e x).toOpenPartialHomeomorph.symm ''
    (L x ×ˢ Metric.closedBall (0 : F) (C x * max R 0))
  have hA (x : B) : Qd (A x) := by
    apply ((eyK x).prod (isCompact_closedBall _ _)).image_of_continuousOn
    apply (e x).toOpenPartialHomeomorph.continuousOn_symm.mono
    intro z hz
    exact (e x).mem_target.mpr (dQJ x hz.1).1
  have hclosed : IsClosed {q : TotalSpace F E | q.1 ∈ K ∧ ‖q.2‖ ≤ R} :=
    (hK.isClosed.preimage (FiberBundle.continuous_proj F E)).inter
      (isClosed_le jgC continuous_const)
  apply (s.isCompact_biUnion fun x _ => hA x).of_isClosed_subset hclosed
  intro q hq
  obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp (hs hq.1)
  apply mem_iUnion₂.mpr
  refine ⟨x, hx, e x q, ?_, (e x).symm_apply_apply ((e x).mem_source.mpr (dQJ x hqx).1)⟩
  have hbase : q.1 ∈ (e x).baseSet := (dQJ x hqx).1
  refine ⟨?_, ?_⟩
  · simpa only [(e x).coe_fst ((e x).mem_source.mpr hbase)] using hqx
  · rw [Metric.mem_closedBall, dist_zero_right]
    have heval : (e x q).2 = (e x).continuousLinearMapAt ℝ q.1 q.2 := by
      simp only [Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_apply, hbase, if_true]
    rw [heval]
    calc
      _ ≤ ‖(e x).continuousLinearMapAt ℝ q.1‖ * ‖q.2‖ :=
        (e x).continuousLinearMapAt ℝ q.1 |>.le_opNorm q.2
      _ ≤ C x * max R 0 :=
        mul_le_mul (dQJ x hqx).2.le (hq.2.trans (le_max_left _ _))
          (norm_nonneg _) (hCpos x).le
theorem kME [T2Space B] [LocallyCompactSpace B]
    [FiniteDimensional ℝ F] {K : Set B} (hK : Qd K) (R : ℝ) :
    Qd {q : TotalSpace F E | q.1 ∈ K ∧ ‖q.2‖ = R} := by
  apply (kJU hK R).of_isClosed_subset
    ((hK.isClosed.preimage (FiberBundle.continuous_proj F E)).inter
      (isClosed_eq jgC continuous_const))
  exact fun _ h => ⟨h.1, h.2.le⟩
end Poincare.VectorBundle
end
