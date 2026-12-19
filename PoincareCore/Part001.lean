/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors.
Copyright (c) 2025 A Tucker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Copyright 2026 The DifferentialGeometry contributors
Copyright 2026 Scott Armstrong and Julia Kempe -/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Subpath
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.Covering.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Module.ULift
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Category.TopCat.EpiMono
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Data.Set.UnionLift
import Mathlib
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.Sequences
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => ContinuousOn
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => HasDerivAt
local notation:max "Qg" => MeasurableSpace
local notation:max "Qh" => ContDiff
local notation:max "Qi" => HasCompactSupport
local notation:max "Qj" => DifferentiableAt
local notation:max "Qk" => CompleteSpace
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => ContDiffOn
local notation:max "Qn" => HasFDerivAt
local notation:max "Qo" => HasDerivWithinAt
local notation:max "Qp" => Continuous
local notation:max "Qq" => OpenPartialHomeomorph
local notation:max "Qr" => InnerProductSpace
local notation:max "Qs" => ContDiffAt
local notation:max "Qt" => LipschitzWith
local notation:max "Qu" => IsCompactOperator
local notation:max "Qv" => IsCompact
local notation:max "Qw" => LipschitzOnWith
local notation:max "Qx" => ChainComplex
local notation:max "Qy" => IntervalIntegrable
local notation:max "Qz" => HasFDerivWithinAt
local notation:max "Ja" => DifferentiableOn
local notation:max "Jb" => ContinuousWithinAt
local notation:max "Jc" => ContDiffBump
local notation:max "Jd" => ConcaveOn
local notation:max "Je" => IsLocalHomeomorph
local notation:max "Jf" => ContinuousAt
local notation:max "Jg" => HilbertBasis
local notation:max "Jh" => IsPathConnected
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
namespace Path.Homotopic
variable {X : Type*} [Qd X]
theorem iZ3 {a b x y : X}
    (c : Path a x) (d : Path b y) (q : Path a b) (p : Path x y)
    (hc : ∀ t, c t = x) (hd : ∀ t, d t = y) (hqp : ∀ t, q t = p t) :
    (c.symm.trans (q.trans d)).Homotopic p := by
  have ha : a = x := c.source.symm.trans (hc 0)
  have hb : b = y := d.source.symm.trans (hd 0)
  subst a
  subst b
  have hc' : c = Path.refl x := Path.ext (funext hc)
  have hd' : d = Path.refl y := Path.ext (funext hd)
  have hq' : q = p := Path.ext (funext hqp)
  rw [hc', hd', hq', Path.refl_symm]
  exact (refl_trans _).trans (trans_refl p)
end Path.Homotopic
theorem IsSimplyConnected.rpb
    {X : Type*} [Qd X] {s : Set X} (hs : IsSimplyConnected s)
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) :
    p.Homotopic q := by
  let : SimplyConnectedSpace s := hs
  let xS : s := ⟨x, by simpa using hp 0⟩
  let yS : s := ⟨y, by simpa using hp 1⟩
  let pS : Path xS yS :=
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩,
      Subtype.ext p.source, Subtype.ext p.target⟩
  let qS : Path xS yS :=
    ⟨⟨fun t => ⟨q t, hq t⟩, q.continuous.subtype_mk hq⟩,
      Subtype.ext q.source, Subtype.ext q.target⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic pS qS
  exact ⟨(H.map ⟨Subtype.val, continuous_subtype_val⟩).cast (by ext t; rfl) (by ext t; rfl)⟩
namespace Path.Homotopic.Quotient
variable {X Y : Type*} [Qd X] [Qd Y]
@[simp] theorem map_trans {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (f : C(X, Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q f.continuous)
@[simp] theorem map_symm {x y : X} (p : Path.Homotopic.Quotient x y) (f : C(X, Y)) :
    p.symm.map f = (p.map f).symm := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl
@[simp] theorem map_refl (x : X) (f : C(X, Y)) : (refl x).map f = refl (f x) := rfl
@[simp] theorem map_id {x y : X} (p : Path.Homotopic.Quotient x y) :
    p.map (.id X) = p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => rfl
@[simp] theorem iZ2 {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient x z) : p.trans (p.symm.trans q) = q := by
  rw [← trans_assoc, trans_symm, refl_trans]
@[simp] theorem nb5 {x y z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) : p.symm.trans (p.trans q) = q := by
  rw [← trans_assoc, symm_trans, refl_trans]
end Path.Homotopic.Quotient
namespace FundamentalGroup
variable {X Y Z : Type*} [Qd X] [Qd Y] [Qd Z]
theorem map_comp (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    map (g.comp f) x = (map g (f x)).comp (map f x) := by
  ext p
  exact Path.Homotopic.Quotient.map_comp
@[simp] theorem map_id (x : X) : map (.id X) x = MonoidHom.id (FundamentalGroup X x) := by
  ext p
  exact Path.Homotopic.Quotient.map_id p
end FundamentalGroup
end
section
open Set Metric
open scoped unitInterval
namespace unitInterval
noncomputable def a1e (n k : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((k : ℝ) * (1 / 2 : ℝ) ^ n)
private theorem sna (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n = 1 := by
  push_cast
  rw [← mul_pow]
  norm_num
theorem kFa (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (a1e n k : ℝ) = (k : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hlo : 0 ≤ (k : ℝ) * (1 / 2 : ℝ) ^ n := by positivity
  have hhi : (k : ℝ) * (1 / 2 : ℝ) ^ n ≤ 1 := by
    calc
      _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
      _ = 1 := sna n
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hlo, hhi⟩)
@[simp] theorem afLi (n : ℕ) : a1e n 0 = 0 := by
  apply Subtype.ext
  rw [kFa n 0 (Nat.zero_le _)]
  simp
@[simp] theorem aeVE (n : ℕ) : a1e n (2 ^ n) = 1 := by
  apply Subtype.ext
  rw [kFa n (2 ^ n) le_rfl]
  exact sna n
theorem d2l (n : ℕ) : Monotone (a1e n) := by
  intro i j hij
  apply monotone_projIcc _
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)
@[simp] theorem jdC (n k : ℕ) :
    a1e (n + 1) (2 * k) = a1e n k := by
  unfold a1e
  congr 1
  push_cast
  rw [pow_succ]
  ring
theorem nK4 {n k : ℕ} (hk : k < 2 ^ n)
    {x : unitInterval} (hx : x ∈ Icc (a1e n k) (a1e n (k + 1))) :
    dist x (a1e n k) ≤ (1 / 2 : ℝ) ^ n := by
  have hlo : (a1e n k : ℝ) ≤ (x : ℝ) := hx.1
  rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hhi : (x : ℝ) ≤ (a1e n (k + 1) : ℝ) := hx.2
  rw [kFa n k hk.le,
    kFa n (k + 1) (by omega)] at *
  push_cast at hhi
  nlinarith
theorem aeVF {ι : Type*} (U : ι → Set unitInterval)
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∃ i,
      Icc (a1e n k) (a1e n (k + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk => ?_⟩
  obtain ⟨i, hi⟩ := hball (a1e n k) (mem_univ _)
  exact ⟨i, fun x hx => hi (mem_ball.mpr ((nK4 hk hx).trans_lt hn))⟩
theorem aeVG {ι : Type*}
    (U : ι → Set (unitInterval × unitInterval))
    (hU : ∀ i, IsOpen (U i)) (hcover : univ ⊆ ⋃ i, U i) :
    ∃ n : ℕ, ∀ k < 2 ^ n, ∀ l < 2 ^ n, ∃ i,
      Icc (a1e n k) (a1e n (k + 1)) ×ˢ
        Icc (a1e n l) (a1e n (l + 1)) ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU hcover
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨n, fun k hk l hl => ?_⟩
  obtain ⟨i, hi⟩ := hball (a1e n k, a1e n l) (mem_univ _)
  refine ⟨i, fun x hx => hi (mem_ball.mpr ?_)⟩
  rw [Prod.dist_eq]
  exact (max_le (nK4 hk hx.1)
    (nK4 hl hx.2)).trans_lt hn
theorem aeVH (n k : ℕ) :
    Icc (a1e (n + 1) k) (a1e (n + 1) (k + 1)) ⊆
      Icc (a1e n (k / 2)) (a1e n (k / 2 + 1)) := by
  rw [← jdC n (k / 2), ← jdC n (k / 2 + 1)]
  exact Icc_subset_Icc ((d2l _ ) (by omega))
    ((d2l _) (by omega))
end unitInterval
end
section
namespace List
variable {M : Type*} [Monoid M]
theorem aeVB (f : ℕ → M) (n : ℕ) :
    ((range (2 * n)).map f).prod =
      ((range n).map (fun i => f (2 * i) * f (2 * i + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      prod_range_succ, prod_range_succ, ih, prod_range_succ, mul_assoc]
theorem aeVC (h v : ℕ → ℕ → M) (n j : ℕ)
    (hc : ∀ i < n, h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i j)).prod * v n j =
      v 0 j * ((range n).map (fun i => h i (j + 1))).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_assoc, hc n (by omega), ← mul_assoc,
      ih (fun i hi => hc i (by omega)), mul_assoc, ← prod_range_succ]
theorem aeVD (h v : ℕ → ℕ → M) (n m : ℕ)
    (hc : ∀ i < n, ∀ j < m,
      h i j * v (i + 1) j = v i j * h i (j + 1)) :
    ((range n).map (fun i => h i 0)).prod *
        ((range m).map (fun j => v n j)).prod =
      ((range m).map (fun j => v 0 j)).prod *
        ((range n).map (fun i => h i m)).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← mul_assoc,
      ih (fun i hi j hj => hc i hi j (by omega)), mul_assoc,
      aeVC h v n m (fun i hi => hc i hi m (by omega)),
      ← mul_assoc, ← prod_range_succ]
end List
end
section
open Set
open scoped unitInterval
namespace Path
variable {X : Type*} [Qd X] {x y : X}
def aeVI (a b : unitInterval) : Path a b where
  toFun := Icc.convexComb a b
  continuous_toFun := Icc.continuous_convexComb a b
  source' := Icc.convexComb_zero a b
  target' := Icc.convexComb_one a b
@[simp] theorem afLj (p : Path x y) (a b t : unitInterval) :
    p.subpath a b t = p (Icc.convexComb a b t) := rfl
theorem aeVJ (p : Path x y) {a b : unitInterval} (hab : a ≤ b)
    {s : Set X} (h : MapsTo p (Icc a b) s) (t : unitInterval) :
    p.subpath a b t ∈ s :=
  h ⟨Icc.le_convexComb hab t, Icc.convexComb_le hab t⟩
theorem kyK (p : Path x y) (a b c : unitInterval) :
    ((p.subpath a b).trans (p.subpath b c)).Homotopic (p.subpath a c) :=
  ⟨Path.Homotopy.subpathTransSubpath p a b c⟩
theorem kpu
    {ι : Type*} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = univ)
    (P : ∀ {a b : X}, Homotopic.Quotient a b → Prop)
    (hrefl : ∀ a, P (Homotopic.Quotient.refl a))
    (adx : ∀ {a b c} (p : Homotopic.Quotient a b)
      (q : Homotopic.Quotient b c), P p → P q → P (p.trans q))
    (hlocal : ∀ {a b} (p : Path a b) (i : ι),
      (∀ t, p t ∈ U i) → P (Homotopic.Quotient.mk p))
    {a b : X} (q : Homotopic.Quotient a b) : P q := by
  induction q using Homotopic.Quotient.ind with
  | mk p =>
    obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hsub⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (fun i => (hU i).preimage p.continuous) (by
          intro t _
          have : p t ∈ ⋃ i, U i := hcover.symm ▸ mem_univ _
          simpa only [mem_iUnion, mem_preimage] using this)
    have hpref (k : ℕ) : P (Homotopic.Quotient.mk (p.subpath (t 0) (t k))) := by
      induction k with
      | zero => simpa using hrefl (p (t 0))
      | succ k ih =>
        obtain ⟨i, hi⟩ := hsub k
        have acW := hlocal (p.subpath (t k) (t (k + 1))) i
          (p.aeVJ (hmono (Nat.le_succ k)) hi)
        have hcomp := adx _ _ ih acW
        rw [← Homotopic.Quotient.mk_trans,
          Homotopic.Quotient.eq.mpr (p.kyK (t 0) (t k) (t (k + 1)))] at hcomp
        exact hcomp
    have h := hpref n
    rw [ht0, hn n le_rfl] at h
    have hcast : ∀ {x y x' y' : X} (p : Path x y)
        (hx : x' = x) (hy : y' = y), P (Homotopic.Quotient.mk p) →
          P (Homotopic.Quotient.mk (p.cast hx hy)) := by
      intro x y x' y' p hx hy
      subst x'
      subst y'
      exact id
    simpa using hcast _ p.source.symm p.target.symm h
end Path
end
section
open CategoryTheory
universe u
namespace Poincare.Topology
noncomputable section
attribute [local instance 2000] Submodule.Quotient.module
attribute [local instance 2000] Submodule.module
abbrev a8x (S : ShortComplex (ModuleCat.{u} Int))
    (z : LinearMap.ker S.g.hom) : S.homology :=
  S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π z)
theorem aeVu (S : ShortComplex (ModuleCat.{u} Int)) :
    Function.Surjective (a8x S) := by
  intro a
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective S.moduleCatLeftHomologyData.π).mp
    inferInstance (S.moduleCatHomologyIso.hom a)
  refine ⟨z, ?_⟩
  dsimp only [a8x]
  rw [hz]
  exact S.moduleCatHomologyIso.hom_inv_id_apply a
set_option backward.isDefEq.respectTransparency false in
private def sm4
    (S T U : ShortComplex (ModuleCat.{u} Int))
    (F : S.X₂ →ₗ[Int] (T.X₂ →ₗ[Int] U.X₂))
    (bap : ∀ z : LinearMap.ker S.g.hom, ∀ w : LinearMap.ker T.g.hom,
      U.g (F z.val w.val) = 0)
    (hleft : ∀ a : S.X₁, ∀ w : LinearMap.ker T.g.hom,
      F (S.f a) w.val ∈ LinearMap.range U.f.hom)
    (hright : ∀ z : LinearMap.ker S.g.hom, ∀ b : T.X₁,
      F z.val (T.f b) ∈ LinearMap.range U.f.hom) :
    { G : S.homology →ₗ[Int] (T.homology →ₗ[Int] U.homology) //
      ∀ z : LinearMap.ker S.g.hom, ∀ w : LinearMap.ker T.g.hom,
        G (a8x S z) (a8x T w) =
          a8x U ⟨F z.val w.val, bap z w⟩ } := by
  let Z := LinearMap.ker S.g.hom
  let W := LinearMap.ker T.g.hom
  let P := LinearMap.ker U.g.hom
  letI : Module Int Z := Z.module
  letI : Module Int W := W.module
  letI : Module Int P := P.module
  let B : Submodule Int Z := LinearMap.range S.moduleCatToCycles
  let D : Submodule Int W := LinearMap.range T.moduleCatToCycles
  let Q : Submodule Int P := LinearMap.range U.moduleCatToCycles
  letI : Module Int (Z ⧸ B) := Submodule.Quotient.module B
  letI : Module Int (W ⧸ D) := Submodule.Quotient.module D
  letI : Module Int (P ⧸ Q) := Submodule.Quotient.module Q
  letI : Module Int (W →ₗ[Int] P) := LinearMap.module
  letI : Module Int (W →ₗ[Int] (P ⧸ Q)) := LinearMap.module
  letI : Module Int (W ⧸ D →ₗ[Int] (P ⧸ Q)) := LinearMap.module
  let E0 : Z →ₗ[Int] (W →ₗ[Int] P) :=
    { toFun := fun z => ((F z.val).comp W.subtype).codRestrict P (bap z)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro phi
        apply Subtype.ext
        exact congrArg (fun f : T.X₂ →ₗ[Int] U.X₂ => f phi.val) (F.map_add z.val w.val)
      map_smul' := by
        intro a z
        apply LinearMap.ext
        intro phi
        apply Subtype.ext
        change F (S.X₂.isModule.smul a z.val) phi.val =
          U.X₂.isModule.smul a (F z.val phi.val)
        rw [int_smul_eq_zsmul, int_smul_eq_zsmul]
        exact congrArg (fun f : T.X₂ →ₗ[Int] U.X₂ => f phi.val)
          (map_zsmul F.toAddMonoidHom a z.val) }
  let E : Z →ₗ[Int] (W →ₗ[Int] (P ⧸ Q)) :=
    (LinearMap.compRight Int Q.mkQ).comp E0
  have hD (z : Z) : D ≤ LinearMap.ker (E z) := by
    rintro _ ⟨b, rfl⟩
    change Q.mkQ (E0 z (T.moduleCatToCycles b)) = 0
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    obtain ⟨a, ha⟩ := hright z b
    exact ⟨a, Subtype.ext ha⟩
  let ED : Z →ₗ[Int] (W ⧸ D →ₗ[Int] (P ⧸ Q)) :=
    { toFun := fun z => D.liftQ (E z) (hD z)
      map_add' := by
        intro z w
        apply D.linearMap_qext
        apply LinearMap.ext
        intro phi
        exact congrArg (fun f : W →ₗ[Int] (P ⧸ Q) => f phi) (E.map_add z w)
      map_smul' := by
        intro a z
        apply D.linearMap_qext
        apply LinearMap.ext
        intro phi
        exact congrArg (fun f : W →ₗ[Int] (P ⧸ Q) => f phi) (E.map_smul a z) }
  have hB : B ≤ LinearMap.ker ED := by
    rintro _ ⟨a, rfl⟩
    apply D.linearMap_qext
    apply LinearMap.ext
    intro phi
    change Q.mkQ (E0 (S.moduleCatToCycles a) phi) = 0
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    obtain ⟨b, hb⟩ := hleft a phi
    exact ⟨b, Subtype.ext hb⟩
  let EQ : Z ⧸ B →ₗ[Int] (W ⧸ D →ₗ[Int] (P ⧸ Q)) := B.liftQ ED hB
  letI : Module Int (T.homology →ₗ[Int] (P ⧸ Q)) := LinearMap.module
  let H := (EQ.compl₂ T.moduleCatHomologyIso.toLinearEquiv.toLinearMap).comp
    S.moduleCatHomologyIso.toLinearEquiv.toLinearMap
  let e : (P ⧸ Q) →ₗ[Int] U.homology := U.moduleCatHomologyIso.symm.toLinearEquiv.toLinearMap
  let G : S.homology →ₗ[Int] (T.homology →ₗ[Int] U.homology) :=
    { toFun := fun z => e.comp (H z)
      map_add' := by
        intro z w
        apply LinearMap.ext
        intro phi
        change e (H (z + w) phi) = e (H z phi) + e (H w phi)
        rw [H.map_add, LinearMap.add_apply, e.map_add]
      map_smul' := by
        intro a z
        apply LinearMap.ext
        intro phi
        change e (H (S.homology.isModule.smul a z) phi) = a • e (H z phi)
        rw [int_smul_eq_zsmul]
        let ev : (T.homology →ₗ[Int] (P ⧸ Q)) →+ (P ⧸ Q) :=
          { toFun := fun f => f phi
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        exact (congrArg (fun f : T.homology →ₗ[Int] (P ⧸ Q) => e (ev f))
          (map_zsmul H.toAddMonoidHom a z)).trans
            ((congrArg e (map_zsmul ev a (H z))).trans
              (map_zsmul e.toAddMonoidHom a (ev (H z)))) }
  refine ⟨G, ?_⟩
  intro z w
  change e (EQ (S.moduleCatHomologyIso.hom (a8x S z))
    (T.moduleCatHomologyIso.hom (a8x T w))) = _
  have hs : S.moduleCatHomologyIso.hom (a8x S z) = B.mkQ z :=
    S.moduleCatHomologyIso.inv_hom_id_apply _
  have ht : T.moduleCatHomologyIso.hom (a8x T w) = D.mkQ w :=
    T.moduleCatHomologyIso.inv_hom_id_apply _
  rw [hs, ht]
  rfl
def kE6
    (S T U : ShortComplex (ModuleCat.{u} Int))
    (F : S.X₂ →ₗ[Int] (T.X₂ →ₗ[Int] U.X₂))
    (bap : ∀ z : LinearMap.ker S.g.hom, ∀ w : LinearMap.ker T.g.hom,
      U.g (F z.val w.val) = 0)
    (hleft : ∀ a : S.X₁, ∀ w : LinearMap.ker T.g.hom,
      F (S.f a) w.val ∈ LinearMap.range U.f.hom)
    (hright : ∀ z : LinearMap.ker S.g.hom, ∀ b : T.X₁,
      F z.val (T.f b) ∈ LinearMap.range U.f.hom) :
    S.homology →ₗ[Int] (T.homology →ₗ[Int] U.homology) :=
  (sm4 S T U F bap hleft hright).val
theorem nKO
    (S T U : ShortComplex (ModuleCat.{u} Int))
    (F : S.X₂ →ₗ[Int] (T.X₂ →ₗ[Int] U.X₂))
    (bap : ∀ z : LinearMap.ker S.g.hom, ∀ w : LinearMap.ker T.g.hom,
      U.g (F z.val w.val) = 0)
    (hleft : ∀ a : S.X₁, ∀ w : LinearMap.ker T.g.hom,
      F (S.f a) w.val ∈ LinearMap.range U.f.hom)
    (hright : ∀ z : LinearMap.ker S.g.hom, ∀ b : T.X₁,
      F z.val (T.f b) ∈ LinearMap.range U.f.hom)
    (z : LinearMap.ker S.g.hom) (w : LinearMap.ker T.g.hom) :
    kE6 S T U F bap hleft hright
      (a8x S z) (a8x T w) =
    a8x U ⟨F z.val w.val, bap z w⟩ :=
  (sm4 S T U F bap hleft hright).property z w
end
end Poincare.Topology
end
section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v
namespace Poincare.Topology
attribute [local instance 2000] Submodule.Quotient.module
attribute [local instance 2000] Submodule.module
def g5K (C : Qx (ModuleCat.{u} Int) Nat) (n : Nat) :
    (C.sc n).moduleCatLeftHomologyData.K →ₗ[Int] C.homology n :=
  (C.sc n).moduleCatHomologyIso.toLinearEquiv.symm.toLinearMap.comp
    (LinearMap.range (C.sc n).moduleCatToCycles).mkQ
theorem aeVz
    (C : Qx (ModuleCat.{u} Int) Nat) (n : Nat) :
    Function.Surjective (g5K C n) := by
  apply (C.sc n).moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp
  exact Submodule.mkQ_surjective _
theorem sm5 (C : Qx (ModuleCat.{u} Int) Nat) (n : Nat)
    (z : (C.sc n).moduleCatLeftHomologyData.K) :
    g5K C n z =
      C.homologyπ n ((C.sc n).moduleCatCyclesIso.inv z) := by
  exact (congrArg (fun f => f z) (C.sc n).moduleCatCyclesIso_inv_π).symm
def sm6
    {C D : Qx (ModuleCat.{u} Int) Nat} (f : C ⟶ D) (n : Nat) :
    (C.sc n).moduleCatLeftHomologyData.K →ₗ[Int]
      (D.sc n).moduleCatLeftHomologyData.K :=
  (f.f n).hom.comp (LinearMap.ker (C.sc n).g.hom).subtype |>.codRestrict _ (by
    intro z
    change D.d n ((ComplexShape.down Nat).next n) (f.f n z.val) = 0
    have hf := congrArg (fun k => k z.val) (f.comm n ((ComplexShape.down Nat).next n))
    change D.d n ((ComplexShape.down Nat).next n) (f.f n z.val) =
      f.f _ (C.d n ((ComplexShape.down Nat).next n) z.val) at hf
    rw [hf, show C.d n ((ComplexShape.down Nat).next n) z.val = 0 from z.property,
      map_zero])
theorem sm7
    {C D : Qx (ModuleCat.{u} Int) Nat} (f : C ⟶ D) (n : Nat)
    (z : (C.sc n).moduleCatLeftHomologyData.K) :
    homologyMap f n (g5K C n z) =
      g5K D n (sm6 f n z) := by
  have hz : (D.sc n).moduleCatCyclesIso.hom
      (cyclesMap f n ((C.sc n).moduleCatCyclesIso.inv z)) = sm6 f n z := by
    apply Subtype.ext
    have hi := congrArg (fun k => k ((C.sc n).moduleCatCyclesIso.inv z)) (cyclesMap_i f n)
    change D.iCycles n (cyclesMap f n ((C.sc n).moduleCatCyclesIso.inv z)) =
      f.f n (C.iCycles n ((C.sc n).moduleCatCyclesIso.inv z)) at hi
    have hC := congrArg (fun k => k z) (C.sc n).moduleCatCyclesIso_inv_iCycles
    have hD := congrArg (fun k => k (cyclesMap f n ((C.sc n).moduleCatCyclesIso.inv z)))
      (D.sc n).moduleCatCyclesIso_hom_i
    exact hD.trans (hi.trans (congrArg (f.f n) hC))
  rw [sm5, sm5]
  have h := congrArg (fun k => k ((C.sc n).moduleCatCyclesIso.inv z))
    (homologyπ_naturality (φ := f) (i := n))
  change homologyMap f n (C.homologyπ n ((C.sc n).moduleCatCyclesIso.inv z)) =
    D.homologyπ n (cyclesMap f n ((C.sc n).moduleCatCyclesIso.inv z)) at h
  rw [← hz]
  simpa only [Iso.hom_inv_id_apply] using h
section Equivalence
variable (C : Qx (ModuleCat.{u} Int) Nat)
  (D : Qx (ModuleCat.{v} Int) Nat)
  (e : ∀ n, C.X n ≃ₗ[Int] D.X n)
  (he : ∀ i j (x : C.X i), e j (C.d i j x) = D.d i j (e i x))
def jdB (n : Nat) :
    (C.sc n).moduleCatLeftHomologyData.K ≃ₗ[Int]
      (D.sc n).moduleCatLeftHomologyData.K where
  toFun z := ⟨e n z.val, by
    change D.d n ((ComplexShape.down Nat).next n) (e n z.val) = 0
    rw [← he, show C.d n ((ComplexShape.down Nat).next n) z.val = 0 from z.property,
      map_zero]⟩
  invFun z := ⟨(e n).symm z.val, by
    change C.d n ((ComplexShape.down Nat).next n) ((e n).symm z.val) = 0
    apply (e ((ComplexShape.down Nat).next n)).injective
    rw [map_zero, he, LinearEquiv.apply_symm_apply]
    exact z.property⟩
  left_inv z := by apply Subtype.ext; exact (e n).symm_apply_apply z.val
  right_inv z := by apply Subtype.ext; exact (e n).apply_symm_apply z.val
  map_add' z w := by apply Subtype.ext; exact (e n).map_add z.val w.val
  map_smul' a z := by apply Subtype.ext; exact (e n).map_smul a z.val
theorem sm8 (n : Nat) :
    (LinearMap.range (C.sc n).moduleCatToCycles).map
        (jdB C D e he n).toLinearMap =
      LinearMap.range (D.sc n).moduleCatToCycles := by
  ext z
  constructor
  · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
    refine ⟨e ((ComplexShape.down Nat).prev n) x, ?_⟩
    apply Subtype.ext
    exact (he _ n x).symm
  · rintro ⟨x, rfl⟩
    refine ⟨(C.sc n).moduleCatToCycles ((e ((ComplexShape.down Nat).prev n)).symm x),
      ⟨_, rfl⟩, ?_⟩
    apply Subtype.ext
    change e n (C.d ((ComplexShape.down Nat).prev n) n
      ((e ((ComplexShape.down Nat).prev n)).symm x)) = D.d _ n x
    rw [he, LinearEquiv.apply_symm_apply]
def jc7 (n : Nat) : C.homology n ≃ₗ[Int] D.homology n :=
  (C.sc n).moduleCatHomologyIso.toLinearEquiv.trans
    ((Submodule.Quotient.equiv _ _ (jdB C D e he n)
      (sm8 C D e he n)).trans
        (D.sc n).moduleCatHomologyIso.toLinearEquiv.symm)
theorem sm9 (n : Nat)
    (z : (C.sc n).moduleCatLeftHomologyData.K) :
    jc7 C D e he n (g5K C n z) =
      g5K D n (jdB C D e he n z) := by
  change (D.sc n).moduleCatHomologyIso.toLinearEquiv.symm
      ((Submodule.Quotient.equiv _ _ (jdB C D e he n)
        (sm8 C D e he n))
          ((C.sc n).moduleCatHomologyIso.toLinearEquiv
            ((C.sc n).moduleCatHomologyIso.toLinearEquiv.symm
              ((LinearMap.range (C.sc n).moduleCatToCycles).mkQ z)))) =
    (D.sc n).moduleCatHomologyIso.toLinearEquiv.symm
      ((LinearMap.range (D.sc n).moduleCatToCycles).mkQ
        (jdB C D e he n z))
  rw [LinearEquiv.apply_symm_apply]
  rfl
end Equivalence
theorem aeSY
    {C C' : Qx (ModuleCat.{u} Int) Nat}
    {D D' : Qx (ModuleCat.{v} Int) Nat}
    (e : ∀ n, C.X n ≃ₗ[Int] D.X n)
    (he : ∀ i j (x : C.X i), e j (C.d i j x) = D.d i j (e i x))
    (e' : ∀ n, C'.X n ≃ₗ[Int] D'.X n)
    (he' : ∀ i j (x : C'.X i), e' j (C'.d i j x) = D'.d i j (e' i x))
    (f : C ⟶ C') (g : D ⟶ D')
    (hfg : ∀ n (x : C.X n), e' n (f.f n x) = g.f n (e n x))
    (n : Nat) (a : C.homology n) :
    jc7 C' D' e' he' n (homologyMap f n a) =
      homologyMap g n (jc7 C D e he n a) := by
  obtain ⟨z, rfl⟩ := aeVz C n a
  rw [sm7, sm9,
    sm9, sm7]
  congr 1
  apply Subtype.ext
  exact hfg n z.val
end Poincare.Topology
end
end
section
open CategoryTheory
universe u
namespace Poincare.Topology
theorem aeUe
    {A B C D A' B' C' D' : ModuleCat.{u} Int}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (f' : A' ⟶ B') (g' : B' ⟶ C') (h' : C' ⟶ D')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D')
    (hf : f ≫ b = a ≫ f') (hg : g ≫ c = b ≫ g') (hh : h ≫ d = c ≫ h')
    (hgh : g' ≫ h' = 0)
    (hex : ∀ z : C, h z = 0 → ∃ y : B, g y = z)
    (hex' : ∀ y : B', g' y = 0 → ∃ x : A', f' x = y)
    (ha : Function.Surjective a) (hc : Function.Surjective c)
    (hd : Function.Injective d) : Function.Surjective b := by
  intro y
  obtain ⟨z, hz⟩ := hc (g' y)
  have hzero : h z = 0 := by
    apply hd
    rw [map_zero]
    change (h ≫ d) z = 0
    rw [hh]
    change h' (c z) = 0
    rw [hz]
    exact congrArg (fun k => k y) hgh
  obtain ⟨w, hw⟩ := hex z hzero
  have hy : g' (y - b w) = 0 := by
    have he := congrArg (fun k => k w) hg
    change c (g w) = g' (b w) at he
    rw [map_sub, ← he, hw, hz, sub_self]
  obtain ⟨x, hx⟩ := hex' (y - b w) hy
  obtain ⟨v, hv⟩ := ha x
  refine ⟨w + f v, ?_⟩
  have he := congrArg (fun k => k v) hf
  change b (f v) = f' (a v) at he
  rw [map_add, he, hv, hx]
  exact add_sub_cancel _ _
end Poincare.Topology
end
section
open Set Metric
open scoped Topology
namespace PoincareMT.Proofs.M59
theorem aeOX
    {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    (f : A → B) {S U : Set A} (hS : Qv S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : ∀ a ∈ S, Jf f a) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ delta > 0, ∀ a ∈ S, ∀ z, dist z a < delta →
      z ∈ U ∧ dist (f z) (f a) < epsilon := by
  obtain ⟨d1, hd1, hsubset⟩ := hS.exists_thickening_subset_open hU hSU
  obtain ⟨d2, hd2, adh⟩ := Metric.mem_uniformity_dist.mp
    (hS.uniformContinuousAt_of_continuousAt f hf (Metric.dist_mem_uniformity he))
  refine ⟨min d1 d2, lt_min hd1 hd2, ?_⟩
  intro a ha z hz
  refine ⟨hsubset (Metric.mem_thickening_iff.mpr ⟨a, ha, hz.trans_le (min_le_left _ _)⟩), ?_⟩
  have h := adh (a := a) (b := z)
    (by simpa only [dist_comm] using hz.trans_le (min_le_right _ _)) ha
  change dist (f a) (f z) < epsilon at h
  simpa only [dist_comm] using h
end PoincareMT.Proofs.M59
end
section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.Proofs.M59
variable {E H X F : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qd H] (I : ModelWithCorners ℝ E H)
  [Qd X] [ChartedSpace H X] [IsManifold I ∞ X]
  [T2Space X] [NormalSpace X] [SigmaCompactSpace X]
  [Qa F] [Qc ℝ F]
theorem aeOZ
    {K U : Set X} (hK : Qv K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : X → F) (hf : ContinuousOn f U) (p : F) {delta : ℝ} (hd : 0 < delta) :
    ∃ v : X → F, ContMDiff I 𝓘(ℝ, F) ∞ v ∧
      (∀ x ∈ K, dist (v x) (f x) < delta) ∧
      ∀ x ∈ K, f x = p → v x = p := by
  obtain ⟨a, ha0, ha1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    hU.isClosed_compl hK.isClosed
    (by exact disjoint_left.mpr fun x hx hKx => hx (hKU hKx)) (n := (⊤ : ℕ∞))
  let w : X → F := fun x => a x • (f x - p)
  have hw : Qp w := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact a.contMDiff.continuous.continuousAt.smul
        (((hf x hx).continuousAt (hU.mem_nhds hx)).sub continuousAt_const)
    · have ha : (a : X → ℝ) =ᶠ[𝓝 x] 0 := ha0.filter_mono (nhds_le_nhdsSet hx)
      have he : w =ᶠ[𝓝 x] 0 := by
        filter_upwards [ha] with y hy
        simp only [w, hy, Pi.zero_apply, zero_smul]
      exact he.continuousAt
  obtain ⟨g, hg, hsupp⟩ := hw.exists_contMDiff_approx I (⊤ : ℕ∞)
    (ε := fun _ => delta) continuous_const (fun _ => hd)
  refine ⟨fun x => g x + p, g.contMDiff.add contMDiff_const, ?_, ?_⟩
  · intro x hx
    have hax : a x = 1 := ha1.self_of_nhdsSet x hx
    have hdist : dist (g x + p) (f x) = dist (g x) (w x) := by
      simp only [dist_eq_norm, w, hax, one_smul]
      congr 1
      abel
    rw [hdist]
    exact hg x
  · intro x _ hxp
    have hw0 : w x = 0 := by simp only [w, hxp, sub_self, smul_zero]
    have hg0 : g x = 0 := by
      by_contra h
      exact hsupp h hw0
    simp only [hg0, zero_add]
end PoincareMT.Proofs.M59
end
section
open Set Topology OpenPartialHomeomorph
open scoped Manifold ContDiff
universe u v w
namespace IsCoveringMap
theorem t2Space {E : Type u} {X : Type v} [Qd E]
    [Qd X] [T2Space X] {p : E → X} (hp : IsCoveringMap p) : T2Space E where
  t2 a b hab := by
    by_cases h : p a = p b
    · exact hp.isSeparatedMap a b h hab
    · obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := t2_separation h
      exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hp.continuous, hV.preimage hp.continuous,
        ha, hb, hUV.preimage p⟩
end IsCoveringMap
namespace IsLocalHomeomorph
variable {E : Type u} {M : Type v} {H : Type w}
  [Qd E] [Qd M] [Qd H]
  [ChartedSpace H M] {p : E → M}
noncomputable def gj0 (hp : Je p) (a : E) :
    Qq E H :=
  (hp.localInverseAt a).symm.trans (chartAt H (p a))
theorem aePv (hp : Je p) (a : E) :
    a ∈ (hp.gj0 (H := H) a).source := by
  change a ∈ (hp.localInverseAt a).target ∧
    (hp.localInverseAt a).symm a ∈ (chartAt H (p a)).source
  simp
@[instance_reducible] noncomputable def dHE (hp : IsLocalHomeomorph p) :
    ChartedSpace H E where
  atlas := Set.range (hp.gj0 (H := H))
  chartAt := hp.gj0
  mem_chart_source := hp.aePv
  chart_mem_atlas a := Set.mem_range_self a
private theorem aePw
    (hp : Je p) (a b : E) :
    let T := (hp.gj0 (H := H) a).symm.trans (hp.gj0 b)
    let B := (chartAt H (p a)).symm.trans (chartAt H (p b))
    T.source ⊆ B.source ∧ Set.EqOn B T T.source := by
  intro T B
  have h (z : H) (hz : z ∈ T.source) :
      p ((hp.localInverseAt a) ((chartAt H (p a)).symm z)) =
        (chartAt H (p a)).symm z := by
    apply hp.apply_localInverseAt_of_mem
    exact hz.1.2
  constructor
  · intro z hz
    refine ⟨hz.1.1, ?_⟩
    change (chartAt H (p a)).symm z ∈ (chartAt H (p b)).source
    have hb := hz.2.2
    change (hp.localInverseAt b).symm
      ((hp.localInverseAt a) ((chartAt H (p a)).symm z)) ∈ (chartAt H (p b)).source at hb
    simpa only [hp.localInverseAt_symm, h z hz] using hb
  · intro z hz
    change (chartAt H (p b)) ((chartAt H (p a)).symm z) =
      (chartAt H (p b)) ((hp.localInverseAt b).symm
        ((hp.localInverseAt a) ((chartAt H (p a)).symm z)))
    rw [hp.localInverseAt_symm, h z hz]
theorem aePx (hp : Je p)
    (G : StructureGroupoid H) [HasGroupoid M G] [ClosedUnderRestriction G] :
    @HasGroupoid H _ E _ (hp.dHE (H := H)) G := by
  let := hp.dHE (H := H)
  constructor
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  let T := (hp.gj0 (H := H) a).symm.trans (hp.gj0 (H := H) b)
  have h := hp.aePw (H := H) a b
  have hG := G.compatible (chart_mem_atlas H (p a)) (chart_mem_atlas H (p b))
  have ht := G.restr_mem_of_eqOn hG T.open_source h.2
    (inter_subset_left.trans h.1)
  change T.restr T.source ∈ G at ht
  rw [OpenPartialHomeomorph.restr_eq_of_source_subset (subset_refl T.source)] at ht
  exact ht
theorem aeMS
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {V : Type*} [Qa V] [Qc 𝕜 V]
    (I : ModelWithCorners 𝕜 V H) (n : ℕ∞ω) [IsManifold I n M]
    (hp : Je p) :
    @IsManifold 𝕜 _ V _ _ H _ I n E _ (hp.dHE (H := H)) := by
  let := hp.dHE (H := H)
  let := hp.aePx (contDiffGroupoid n I)
  exact IsManifold.mk' I n E
end IsLocalHomeomorph
end
section
open Set
open scoped unitInterval Topology
namespace Cube
variable {N : Type*}
private instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, le_rfl, zero_le_one⟩
theorem contractibleSpace (N : Type*) : ContractibleSpace (I^N) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨fun _ => 0, ⟨{
    toFun := fun v i => unitInterval.symm v.1 * v.2 i
    continuous_toFun := by
      apply continuous_pi
      intro i
      apply Continuous.subtype_mk
      change Qp (fun v : I × (I^N) => (1 - (v.1 : ℝ)) * (v.2 i : ℝ))
      fun_prop
    map_zero_left := by intro v; ext i; simp
    map_one_left := by intro v; ext i; simp }⟩⟩
theorem sj9 (i : N) (c : I) :
    Jh {v : I^N | v i = c} := by
  classical
  have h (j : N) : Jh (if j = i then ({c} : Set I) else univ) := by
    split_ifs
    · exact isPathConnected_singleton c
    · exact isPathConnected_univ
  convert IsPathConnected.pi h using 1
  ext v
  simp only [mem_ofPred_eq, mem_univ_pi]
  constructor
  · intro hv j
    by_cases hj : j = i
    · simpa [hj] using hv
    · simp [hj]
  · intro hv
    simpa using hv i
theorem sj8 [Nontrivial N] : Jh (boundary N) := by
  classical
  let z : I^N := fun _ => 0
  have hz : z ∈ boundary N := ⟨Classical.choice (inferInstance : Nonempty N), Or.inl rfl⟩
  refine ⟨z, hz, ?_⟩
  intro v hv
  obtain ⟨i, hi⟩ := hv
  obtain ⟨j, hji⟩ := exists_ne i
  let w : I^N := Function.update z i (v i)
  have hwi : w i = v i := by simp [w]
  have hwj : w j = 0 := by simp [w, z, hji]
  have fO : JoinedIn (boundary N) v w :=
    ((sj9 i (v i)).joinedIn v rfl w hwi).mono
      (fun u hu => ⟨i, hu ▸ hi⟩)
  have kJ : JoinedIn (boundary N) w z :=
    ((sj9 j 0).joinedIn w hwj z rfl).mono
      (fun u hu => ⟨j, Or.inl hu⟩)
  exact (fO.trans kJ).symm
end Cube
end
section
open scoped Topology unitInterval
namespace GenLoop
variable {N X : Type*} [Qd X] {x : X}
def aePg {f g : GenLoop N X x}
    (H : f.val.HomotopyRel g.val (Cube.boundary N)) : Path f g where
  toFun t := ⟨H.toContinuousMap.curry t, fun v hv =>
    (H.eq_fst t hv).trans (GenLoop.boundary f v hv)⟩
  continuous_toFun := H.toContinuousMap.curry.continuous.subtype_mk _
  source' := by ext v; exact H.apply_zero v
  target' := by ext v; exact H.apply_one v
def aePh {f g : GenLoop N X x} (p : Path f g) :
    f.val.HomotopyRel g.val (Cube.boundary N) where
  toFun q := p q.1 q.2
  continuous_toFun := by fun_prop
  map_zero_left := by intro v; rw [p.source]; rfl
  map_one_left := by intro v; rw [p.target]; rfl
  prop' := fun t v hv =>
    (GenLoop.boundary (p t) v hv).trans (GenLoop.boundary f v hv).symm
theorem jcM {f g : GenLoop N X x} :
    Homotopic f g ↔ Nonempty (Path f g) :=
  ⟨Nonempty.map aePg, Nonempty.map aePh⟩
theorem aeOP
    (h : Subsingleton (HomotopyGroup N X x)) : PathConnectedSpace (GenLoop N X x) where
  nonempty := inferInstance
  joined f g := jcM.mp (Quotient.exact (h.elim ⟦f⟧ ⟦g⟧))
end GenLoop
namespace HomotopyGroup
def kEq {N P X Y : Type*}
    [Qd X] [Qd Y] {x : X} {y : Y}
    (e : GenLoop N X x ≃ₜ GenLoop P Y y) :
    HomotopyGroup N X x ≃ HomotopyGroup P Y y :=
  Quotient.congr e.toEquiv fun f g => by
    change GenLoop.Homotopic f g ↔ GenLoop.Homotopic (e f) (e g)
    rw [GenLoop.jcM, GenLoop.jcM]
    constructor
    · exact Nonempty.map (fun p => p.map e.continuous)
    · exact Nonempty.map (fun p =>
        (p.map e.symm.continuous).cast (e.symm_apply_apply f).symm
          (e.symm_apply_apply g).symm)
end HomotopyGroup
end
section
noncomputable section
open scoped unitInterval
universe u v
namespace PoincareMT.Proofs.M59
variable {E : Type u} {X : Type v} [Qd E] [Qd X]
  (p : C(E, X)) (hp : IsCoveringMap p) (H : C(I × X, X))
  (hzero : ∀ x, H (0, x) = x)
def dwK : C(I × E, E) :=
  hp.liftHomotopy
    ⟨fun q => H (q.1, p q.2), H.continuous.comp
      (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩
    (ContinuousMap.id E) (fun e => hzero (p e))
theorem jcO (t : I) (e : E) :
    p (dwK p hp H hzero (t, e)) = H (t, p e) :=
  congrFun (hp.liftHomotopy_lifts _ _ _) (t, e)
theorem kEt (e : E) :
    dwK p hp H hzero (0, e) = e :=
  hp.liftHomotopy_zero _ _ _ e
theorem aeP8 (e : E) (he : ∀ t, H (t, p e) = p e) (t : I) :
    dwK p hp H hzero (t, e) = e := by
  have h := hp.eq_of_comp_eq
    ((dwK p hp H hzero).continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun q => (jcO p hp H hzero q e).trans (he q))
    0 (kEt p hp H hzero e)
  exact congrFun h t
variable (S : Set X) (hone : ∀ x, H (1, x) ∈ S)
  (nT : ∀ x ∈ S, ∀ t, H (t, x) = x)
def nJh : C(E, p ⁻¹' S) := by
  refine ⟨fun e => ⟨dwK p hp H hzero (1, e), ?_⟩, ?_⟩
  · change p (dwK p hp H hzero (1, e)) ∈ S
    rw [jcO]
    exact hone (p e)
  · exact ((dwK p hp H hzero).continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
def aePT : ContinuousMap.HomotopyEquiv (p ⁻¹' S) E where
  toFun := ⟨Subtype.val, continuous_subtype_val⟩
  invFun := nJh p hp H hzero S hone
  left_inv := by
    have h : (nJh p hp H hzero S hone).comp
        ⟨Subtype.val, continuous_subtype_val⟩ = ContinuousMap.id (p ⁻¹' S) := by
      ext e : 1
      apply Subtype.ext
      exact aeP8 p hp H hzero e.val
        (nT (p e.val) e.property) 1
    rw [h]
  right_inv := by
    apply Nonempty.intro
    apply ContinuousMap.Homotopy.symm
    exact {
      toContinuousMap := dwK p hp H hzero
      map_zero_left := kEt p hp H hzero
      map_one_left := fun _ => rfl }
end PoincareMT.Proofs.M59
end
end
section
noncomputable section
open CategoryTheory
open scoped Simplicial
universe u
namespace PoincareMT.Proofs.M59
variable (F : Type u) [Qd F] [DiscreteTopology F]
theorem kEu {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), F))
    (x y : stdSimplex ℝ (Fin (n + 1))) : f x = f y :=
  PreconnectedSpace.constant inferInstance f.continuous
def aeQT : TopCat.toSSet.obj (TopCat.of F) ⟶
    (SimplicialObject.const (Type u)).obj F where
  app n := ↾fun s => (TopCat.of F).toSSetObjEquiv n s (stdSimplex.vertex 0)
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro s
    change ((TopCat.of F).toSSetObjEquiv n s)
        (stdSimplex.map f.unop (stdSimplex.vertex 0)) =
      ((TopCat.of F).toSSetObjEquiv n s) (stdSimplex.vertex 0)
    exact kEu F _ _ _
def aeQU : (SimplicialObject.const (Type u)).obj F ⟶
    TopCat.toSSet.obj (TopCat.of F) where
  app n := ↾fun a => ((TopCat.of F).toSSetObjEquiv n).symm (ContinuousMap.const _ a)
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply ((TopCat.of F).toSSetObjEquiv m).injective
    rfl
def aeQe : TopCat.toSSet.obj (TopCat.of F) ≅
    (SimplicialObject.const (Type u)).obj F where
  hom := aeQT F
  inv := aeQU F
  hom_inv_id := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro s
    apply ((TopCat.of F).toSSetObjEquiv n).injective
    ext t
    change ((TopCat.of F).toSSetObjEquiv n s) (stdSimplex.vertex 0) =
      ((TopCat.of F).toSSetObjEquiv n s) t
    exact kEu F _ _ _
  inv_hom_id := by
    rfl
end PoincareMT.Proofs.M59
end
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
universe u v w
namespace SSet
variable {C : Type v} [Category.{w} C] [Preadditive C]
  [HasCoproducts.{u} C] [CategoryWithHomology C]
set_option backward.isDefEq.respectTransparency false in
theorem aeQf
    (A : SimplicialObject.Augmented (Type u))
    (ed : SimplicialObject.Augmented.ExtraDegeneracy A) (R : C) :
    QuasiIso (chainComplexMap A.hom R) := by
  let e : HomotopyEquiv (SSet.chainComplex A.left R)
      (SSet.chainComplex ((SimplicialObject.const (Type u)).obj A.right) R) := {
    hom := chainComplexMap A.hom R
    inv := chainComplexMap ed.section_ R
    homotopyHomInvId := by
      have h := (ed.homotopy.whiskerRight (sigmaConst.obj R)).toChainHomotopy
      change _root_.Homotopy (((chainComplexFunctor C).obj R).map (A.hom ≫ ed.section_))
        (((chainComplexFunctor C).obj R).map (𝟙 A.left)) at h
      have hi := ((chainComplexFunctor C).obj R).map_id (show SSet.{u} from A.left)
      rw [hi] at h
      simpa only [CategoryTheory.Functor.map_comp] using h
    homotopyInvHomId := by
      apply Homotopy.ofEq
      have h : ed.section_ ≫ A.hom = 𝟙 _ := by
        ext n : 1
        exact ed.section_app_comp_hom_app n
      change ((chainComplexFunctor C).obj R).map ed.section_ ≫
        ((chainComplexFunctor C).obj R).map A.hom = _
      rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id] }
  exact e.quasiIso_hom
end SSet
end
end
section
open Set
universe u v
namespace IsCoveringMap
variable {E : Type u} {X : Type v} [Qd E] [Qd X]
  {p : E → X}
theorem aeQp [PreconnectedSpace E] (hp : IsCoveringMap p)
    (d : C(E, E)) (hd : p ∘ d = p) (x : E) (hx : d x = x) :
    d = ContinuousMap.id E := by
  apply ContinuousMap.ext
  exact congrFun (hp.eq_of_comp_eq d.continuous continuous_id hd x hx)
theorem aeN2 [PreconnectedSpace E] (hp : IsCoveringMap p)
    (d : C(E, E)) (hd : p ∘ d = p) (hne : d ≠ ContinuousMap.id E) :
    ∀ x, d x ≠ x :=
  fun x hx => hne (hp.aeQp d hd x hx)
end IsCoveringMap
namespace ContinuousMap
end ContinuousMap
end
section
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Simplicial
universe u v w
namespace SSet
variable {C : Type v} [Category.{w} C] [Abelian C] [HasCoproducts.{u} C]
  (R : C)
theorem aeP2 :
    PreservesColimitsOfShape WalkingSpan ((chainComplexFunctor C).obj R :
      SSet.{u} ⥤ Qx C ℕ) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape WalkingSpan
    ((evaluation _ (Type u)).obj (Opposite.op ⦋n⦌) ⋙ sigmaConst.obj R)
  infer_instance
variable {X : SSet.{u}} {A B : X.Subcomplex} (h : A ≤ B)
set_option backward.isDefEq.respectTransparency false in
theorem aeP3 (n : ℕ) :
    Mono ((chainComplexMap (Subcomplex.homOfLE h) R).f n) := by
  classical
  let c : Cofan (fun _ : B.obj (Opposite.op ⦋n⦌) => R) :=
    Cofan.mk ((A.toSSet.chainComplex R).X n)
      (fun b => if hb : b.val ∈ A.obj _ then A.toSSet.ιChainComplex ⟨b.val, hb⟩ else 0)
  let r := (B.toSSet.isColimitChainComplexXCofan R n).desc c
  have hr : (chainComplexMap (Subcomplex.homOfLE h) R).f n ≫ r = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro a
    rw [← Category.assoc, SSet.ι_chainComplexMap_f]
    have hf := (B.toSSet.isColimitChainComplexXCofan R n).fac c
      (Discrete.mk ((Subcomplex.homOfLE h).app _ a))
    change B.toSSet.ιChainComplex ((Subcomplex.homOfLE h).app _ a) ≫ r = _ at hf
    simp only [c, Cofan.mk_ι_app, Subcomplex.homOfLE_app_val,
      dif_pos a.property] at hf
    rw [Category.comp_id]
    refine hf.trans ?_
    apply congrArg (fun b : A.toSSet _⦋n⦌ => A.toSSet.ιChainComplex (R := R) b)
    exact Subtype.ext rfl
  exact mono_of_mono_fac hr
theorem aeP4 :
    Mono (chainComplexMap (Subcomplex.homOfLE h) R) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact aeP3 R h n
variable {A₁ A₂ A₃ A₄ : X.Subcomplex}
theorem nJc
    (sq : Subcomplex.BicartSq A₁ A₂ A₃ A₄) :
    IsPushout (chainComplexMap (Subcomplex.homOfLE sq.le₁₂) R)
      (chainComplexMap (Subcomplex.homOfLE sq.le₁₃) R)
      (chainComplexMap (Subcomplex.homOfLE sq.le₂₄) R)
      (chainComplexMap (Subcomplex.homOfLE sq.le₃₄) R) := by
  let := aeP2 R
  exact sq.isPushout.map ((chainComplexFunctor C).obj R)
theorem aeP5
    (sq : Subcomplex.BicartSq A₁ A₂ A₃ A₄) :
    (nJc R sq).shortComplex.ShortExact := by
  let hp := nJc R sq
  let := aeP4 R sq.le₁₂
  exact { exact := hp.exact_shortComplex, mono_f := by
            dsimp only [CommSq.shortComplex]
            infer_instance
          epi_g := hp.epi_shortComplex_g }
end SSet
end
end
section
noncomputable section
open CategoryTheory
universe u v
namespace CategoryTheory.ShortComplex
variable {K : Type u} [CommRing K] {S : ShortComplex (ModuleCat.{v} K)}
theorem aeQL
    [Module.Free K S.X₁] [Module.Finite K S.X₁]
    [Module.Free K S.X₂] [Module.Finite K S.X₂]
    [Module.Free K S.X₃] [Module.Finite K S.X₃] (s : S.Splitting) (f : S ⟶ S) :
    LinearMap.trace K S.X₂ f.τ₂.hom =
      LinearMap.trace K S.X₁ f.τ₁.hom + LinearMap.trace K S.X₃ f.τ₃.hom := by
  have hsplit : f.τ₂ = (f.τ₂ ≫ s.r) ≫ S.f + (f.τ₂ ≫ S.g) ≫ s.s := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, s.id, Category.comp_id]
  have hleft : S.f ≫ f.τ₂ ≫ s.r = f.τ₁ := by
    rw [← Category.assoc, ← f.comm₁₂, Category.assoc, s.f_r, Category.comp_id]
  have hright : s.s ≫ f.τ₂ ≫ S.g = f.τ₃ := by
    rw [f.comm₂₃, ← Category.assoc, s.s_g, Category.id_comp]
  have aeQM := LinearMap.trace_comp_comm' (f.τ₂ ≫ s.r).hom S.f.hom
  rw [hsplit, ModuleCat.hom_add, map_add]
  congr 1
  · change LinearMap.trace K S.X₂ (S.f.hom ∘ₗ (f.τ₂ ≫ s.r).hom) = _
    rw [aeQM]
    change LinearMap.trace K S.X₁ (S.f ≫ f.τ₂ ≫ s.r).hom = _
    rw [hleft]
  · change LinearMap.trace K S.X₂ (s.s.hom ∘ₗ (f.τ₂ ≫ S.g).hom) = _
    rw [LinearMap.trace_comp_comm']
    change LinearMap.trace K S.X₃ (s.s ≫ f.τ₂ ≫ S.g).hom = _
    rw [hright]
theorem sku
    [Module.Free K S.X₁] [Module.Finite K S.X₁]
    [Module.Free K S.X₂] [Module.Finite K S.X₂]
    [Module.Free K S.X₃] [Module.Finite K S.X₃] (hS : S.ShortExact) (f : S ⟶ S) :
    LinearMap.trace K S.X₂ f.τ₂.hom =
      LinearMap.trace K S.X₁ f.τ₁.hom + LinearMap.trace K S.X₃ f.τ₃.hom :=
  aeQL hS.splittingOfProjective f
end CategoryTheory.ShortComplex
namespace LinearMap
variable {K : Type u} [CommRing K] [IsDomain K] [IsPrincipalIdealRing K]
  {A B C D : Type v} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]
  [Module K A] [Module K B] [Module K C] [Module K D]
theorem aeQJ
    [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    [Module.Free K C] [Module.Finite K C]
    [Module.Free K D] [Module.Finite K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : C →ₗ[K] D)
    (hf : Function.Injective f) (hh : Function.Surjective h)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (a : A →ₗ[K] A) (b : B →ₗ[K] B) (c : C →ₗ[K] C) (d : D →ₗ[K] D)
    (hab : b ∘ₗ f = f ∘ₗ a) (hbc : c ∘ₗ g = g ∘ₗ b)
    (hcd : d ∘ₗ h = h ∘ₗ c) :
    trace K B b - trace K C c = trace K A a - trace K D d := by
  have hgf : g.comp f = 0 := by
    ext x
    exact (hfg (f x)).mpr ⟨x, rfl⟩
  let g' : B →ₗ[K] ker h := g.codRestrict (ker h) fun x =>
    (hgh (g x)).mpr ⟨x, rfl⟩
  let c' : ker h →ₗ[K] ker h := (c.domRestrict (ker h)).codRestrict (ker h) fun x => by
    change h (c x) = 0
    have he := LinearMap.congr_fun hcd (x : C)
    change d (h x) = h (c x) at he
    exact he.symm.trans (by rw [x.property, map_zero])
  let S : ShortComplex (ModuleCat.{v} K) :=
    ShortComplex.moduleCatMk f g' (by ext x; exact DFunLike.congr_fun hgf x)
  have hS : S.ShortExact := {
    exact := (S.moduleCat_exact_iff).mpr fun x hx =>
      (hfg x).mp (congrArg Subtype.val hx)
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr (show Function.Surjective g' from fun x => by
      obtain ⟨z, hz⟩ := (hgh (x : C)).mp x.property
      exact ⟨z, Subtype.ext hz⟩) }
  let T := h.shortComplexKer
  let α : S ⟶ S := {
    τ₁ := ModuleCat.ofHom a
    τ₂ := ModuleCat.ofHom b
    τ₃ := ModuleCat.ofHom c'
    comm₁₂ := ModuleCat.hom_ext hab.symm
    comm₂₃ := by
      apply ModuleCat.hom_ext
      ext x
      change g' (b x) = c' (g' x)
      apply Subtype.ext
      exact (LinearMap.congr_fun hbc x).symm }
  let β : T ⟶ T := {
    τ₁ := ModuleCat.ofHom c'
    τ₂ := ModuleCat.ofHom c
    τ₃ := ModuleCat.ofHom d
    comm₁₂ := by ext x; rfl
    comm₂₃ := ModuleCat.hom_ext hcd.symm }
  let : Module.Free K S.X₁ := inferInstanceAs (Module.Free K A)
  let : Module.Finite K S.X₁ := inferInstanceAs (Module.Finite K A)
  let : Module.Free K S.X₂ := inferInstanceAs (Module.Free K B)
  let : Module.Finite K S.X₂ := inferInstanceAs (Module.Finite K B)
  let : Module.Free K S.X₃ := inferInstanceAs (Module.Free K (ker h))
  let : Module.Finite K S.X₃ := inferInstanceAs (Module.Finite K (ker h))
  let : Module.Free K T.X₁ := inferInstanceAs (Module.Free K (ker h))
  let : Module.Finite K T.X₁ := inferInstanceAs (Module.Finite K (ker h))
  let : Module.Free K T.X₂ := inferInstanceAs (Module.Free K C)
  let : Module.Finite K T.X₂ := inferInstanceAs (Module.Finite K C)
  let : Module.Free K T.X₃ := inferInstanceAs (Module.Free K D)
  let : Module.Finite K T.X₃ := inferInstanceAs (Module.Finite K D)
  have hleft := ShortComplex.sku hS α
  have hright := ShortComplex.sku (h.shortExact_shortComplexKer hh) β
  change trace K B b = trace K A a + trace K (ker h) c' at hleft
  change trace K C c = trace K (ker h) c' + trace K D d at hright
  linear_combination hleft - hright
end LinearMap
namespace ModuleCat
variable {K : Type u} [CommRing K] {A B : ModuleCat.{v} K}
theorem kEn [Module.Free K A] [Module.Finite K A]
    [Module.Free K B] [Module.Finite K B]
    (e : A ≅ B) (f : A ⟶ A) (g : B ⟶ B) (h : f ≫ e.hom = e.hom ≫ g) :
    LinearMap.trace K A f.hom = LinearMap.trace K B g.hom := by
  have hg : (e.inv ≫ f) ≫ e.hom = g := by
    rw [Category.assoc, h, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  rw [← hg]
  change LinearMap.trace K A f.hom =
    LinearMap.trace K B (e.hom.hom ∘ₗ (e.inv ≫ f).hom)
  rw [LinearMap.trace_comp_comm']
  change LinearMap.trace K A f.hom = LinearMap.trace K A (e.hom ≫ e.inv ≫ f).hom
  rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
end ModuleCat
end
end
section
open scoped Manifold ContDiff Topology
noncomputable section
namespace PoincareMT.Proofs.M59
variable {E H X F K M : Type*}
  [Qa E] [Qc ℝ E] [Qd H]
  {I : ModelWithCorners ℝ E H}
  [Qd X] [ChartedSpace H X]
  [Qa F] [Qc ℝ F] [Qd K]
  {J : ModelWithCorners ℝ F K}
  [Qd M] [ChartedSpace K M]
def jcH (U : TopologicalSpace.Opens X) (g : U → M) (p : M) (x : X) : M := by
  classical
  exact if hx : x ∈ U then g ⟨x, hx⟩ else p
omit [Qd M] in
theorem sjU (U : TopologicalSpace.Opens X) (g : U → M) (p : M) (x : U) :
    jcH U g p x.val = g x := by
  simp only [jcH, dif_pos x.property]
theorem aeNL (U : TopologicalSpace.Opens X) (g : U → M) (p : M)
    (x : U) {n : ℕ∞ω} (hg : ContMDiffAt I J n g x) :
    ContMDiffAt I J n (jcH U g p) x.val := by
  apply (contMDiffAt_subtype_iff (U := U) (x := x)).mp
  have heq : (fun y : U => jcH U g p y.val) = g :=
    funext (sjU U g p)
  rw [heq]
  exact hg
end PoincareMT.Proofs.M59
end
end
section
open Set
open scoped unitInterval
universe u
structure aBw {X : Type u} [Qd X] (x₀ : X) where
  endpoint : X
  cjV : Path.Homotopic.Quotient x₀ endpoint
namespace aBw
variable {X : Type u} [Qd X] {x₀ : X}
def basepoint (x₀ : X) : aBw x₀ :=
  ⟨x₀, Path.Homotopic.Quotient.refl x₀⟩
def sheet (U : Set X) (a : aBw x₀) : Set (aBw x₀) :=
  {b | ∃ p : Path a.endpoint b.endpoint,
    (∀ t, p t ∈ U) ∧ b.cjV = a.cjV.trans (.mk p)}
theorem g49 {U : Set X} {a b : aBw x₀}
    (hb : b ∈ sheet U a) : b.endpoint ∈ U := by
  obtain ⟨p, hp, _⟩ := hb
  simpa using hp 1
theorem gjY {U : Set X} (a : aBw x₀)
    (ha : a.endpoint ∈ U) : a ∈ sheet U a := by
  exact ⟨Path.refl a.endpoint, by simpa using fun _ : I => ha, by simp⟩
theorem sj3 {U : Set X} {a b : aBw x₀}
    (hb : b ∈ sheet U a) : a ∈ sheet U b := by
  obtain ⟨p, hp, he⟩ := hb
  refine ⟨p.symm, fun t => hp (unitInterval.symm t), ?_⟩
  simp [he]
theorem sj4 {U : Set X} {a b c : aBw x₀}
    (hb : b ∈ sheet U a) (hc : c ∈ sheet U b) : c ∈ sheet U a := by
  obtain ⟨p, hp, he⟩ := hb
  obtain ⟨q, hq, hf⟩ := hc
  refine ⟨p.trans q, ?_, ?_⟩
  · intro t
    have ht : (p.trans q) t ∈ Set.range p ∪ Set.range q := by
      rw [← Path.trans_range]
      exact Set.mem_range_self t
    rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact hs ▸ hp s
    · exact hs ▸ hq s
  · simp [hf, he]
theorem g5a {U : Set X} {a b : aBw x₀}
    (hb : b ∈ sheet U a) : sheet U b = sheet U a := by
  ext c
  exact ⟨sj4 hb, sj4 (sj3 hb)⟩
theorem sj1 {U V : Set X} (hUV : U ⊆ V) (a : aBw x₀) :
    sheet U a ⊆ sheet V a := by
  rintro b ⟨p, hp, he⟩
  exact ⟨p, fun t => hUV (hp t), he⟩
theorem aeOB {U : Set X} (hU : IsSimplyConnected U)
    {x y : X} (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    p.Homotopic q := by
  let : SimplyConnectedSpace U := hU
  have hx : x ∈ U := by simpa using hp 0
  have hy : y ∈ U := by simpa using hp 1
  let p' : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let q' : Path (⟨x, hx⟩ : U) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  exact (SimplyConnectedSpace.paths_homotopic p' q').map
    ⟨Subtype.val, continuous_subtype_val⟩
theorem sj2 {U : Set X} (hU : IsSimplyConnected U)
    (a : aBw x₀) : (sheet U a).InjOn endpoint := by
  rintro ⟨x, b⟩ hb ⟨y, c⟩ hc hxy
  change x = y at hxy
  subst y
  obtain ⟨p, hp, he⟩ := hb
  obtain ⟨q, hq, hf⟩ := hc
  have hpq : Path.Homotopic.Quotient.mk p = .mk q :=
    Path.Homotopic.Quotient.eq.mpr (aeOB hU p q hp hq)
  have hbc : b = c := he.trans ((congrArg a.cjV.trans hpq).trans hf.symm)
  exact congrArg (fun k => aBw.mk x k) hbc
theorem nI0 {U : Set X} (hU : Jh U)
    (a : aBw x₀) (ha : a.endpoint ∈ U) :
    (sheet U a).SurjOn endpoint U := by
  intro y hy
  obtain ⟨p, hp⟩ := hU.joinedIn a.endpoint ha y hy
  exact ⟨⟨y, a.cjV.trans (.mk p)⟩, ⟨p, hp, rfl⟩, rfl⟩
theorem aeOy {U : Set X} (hU : Jh U)
    (a : aBw x₀) (ha : a.endpoint ∈ U) : endpoint '' sheet U a = U :=
  Set.Subset.antisymm (by rintro _ ⟨b, hb, rfl⟩; exact g49 hb)
    (nI0 hU a ha)
end aBw
end
section
open Bundle Set Topology
variable {R B F X : Type*} {E : B → Type*}
  [NontriviallyNormedField R] [Qa F] [Qc R F]
  [Qd B] [Qd X]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module R (E x)] [∀ x, Qd (E x)]
  [Qd (TotalSpace F E)] [FiberBundle F E] [VectorBundle R F E]
theorem Continuous.aeNs {f : X → TotalSpace F E} {c : X → R}
    (hf : Qp f) (hc : Qp c) :
    Qp (fun x => (⟨(f x).proj, c x • (f x).2⟩ : TotalSpace F E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have h := (FiberBundle.continuousAt_totalSpace F f).mp (hf.continuousAt (x := x))
  apply (FiberBundle.continuousAt_totalSpace F _).mpr
  refine ⟨h.1, ?_⟩
  let e := trivializationAt F E (f x).proj
  apply (hc.continuousAt.smul h.2).congr_of_eventuallyEq
  filter_upwards [h.1 (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E (f x).proj))]
    with y hy
  exact (e.linear R hy).map_smul (c y) (f y).2
end
section
noncomputable section
open scoped BigOperators
universe u v w
namespace Poincare.Topology
abbrev bKG (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int
def aRF (V : Type u) (k : Nat) :
    bKG V (k + 1) →ₗ[Int] bKG V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)
def bZq {V : Type u} (k : Nat) (b : V) :
    bKG V k →ₗ[Int] bKG V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)
def bHt {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    bKG V k →ₗ[Int] bKG W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)
theorem emj {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    aRF V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [aRF, Finsupp.lmapDomain_apply]
theorem fB0 {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    bZq k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [bZq, Finsupp.lmapDomain_apply]
theorem emk {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    bHt k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [bHt, Finsupp.lmapDomain_apply]
theorem sll {V : Type u} (b : V)
    (c : bKG V 0) :
    aRF V 0 (bZq 0 b c) = c := by
  have h : (aRF V 0).comp (bZq 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change aRF V 0 (bZq 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [fB0, emj, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c
theorem g5m {V : Type u} (k : Nat) (b : V)
    (c : bKG V (k + 1)) :
    aRF V (k + 1) (bZq (k + 1) b c) =
      c - bZq k b (aRF V k c) := by
  have h : (aRF V (k + 1)).comp (bZq (k + 1) b) =
      LinearMap.id - (bZq k b).comp (aRF V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change aRF V (k + 1)
        (bZq (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - bZq k b
        (aRF V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [fB0, emj,
      emj, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, fB0,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c
theorem slm {V : Type u} (k : Nat)
    (c : bKG V (k + 2)) :
    aRF V k (aRF V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (aRF V 0).comp (aRF V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change aRF V 0
          (aRF V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            bZq 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [fB0, Fin.cons_self_tail]
        rw [hv, g5m, map_sub,
          sll, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (aRF V (k + 1)).comp
          (aRF V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change aRF V (k + 1)
          (aRF V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            bZq (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [fB0, Fin.cons_self_tail]
        rw [hv, g5m, map_sub,
          g5m, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c
theorem sln {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : bKG V (k + 1)) :
    bHt k f (aRF V k c) =
      aRF W k (bHt (k + 1) f c) := by
  have h : (bHt k f).comp (aRF V k) =
      (aRF W k).comp (bHt (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change bHt k f (aRF V k (Finsupp.single v a)) =
      aRF W k (bHt (k + 1) f (Finsupp.single v a))
    rw [emj, map_sum, emk,
      emj]
    simp only [map_smul, emk, Function.comp_assoc]
  exact LinearMap.congr_fun h c
theorem slo {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : bKG V k) :
    bHt (k + 1) f (bZq k b c) =
      bZq k (f b) (bHt k f c) := by
  have h : (bHt (k + 1) f).comp (bZq k b) =
      (bZq k (f b)).comp (bHt k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change bHt (k + 1) f (bZq k b (Finsupp.single v a)) =
      bZq k (f b) (bHt k f (Finsupp.single v a))
    rw [fB0, emk,
      emk, fB0]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c
end Poincare.Topology
end
end
section
noncomputable section
open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval
universe u
namespace Poincare.Topology
abbrev akY : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)
abbrev aju :
    TopCat.{u} ⥤ Qx (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    akY
abbrev zY (X : Type u) [Qd X] :
    Qx (ModuleCat.{u} Int) Nat :=
  aju.obj (TopCat.of X)
abbrev ayQ (X : Type u) [Qd X] (n : Nat) :
    ModuleCat.{u} Int :=
  (zY X).homology n
variable {X Y : Type u} [Qd X] [Qd Y]
def ahU (A : Set X) : zY A ⟶ zY X :=
  aju.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
theorem cNN (A : Set X) : Mono (ahU A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (aju.map i)
  infer_instance
abbrev ahz (A : Set X) : Qx (ModuleCat.{u} Int) Nat :=
  cokernel (ahU A)
abbrev a2o (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (ahz A).homology n
abbrev agk (A : Set X) :
    zY X ⟶ ahz A :=
  cokernel.π (ahU A)
abbrev a9o (A : Set X) (n : Nat) :
    ayQ X n ⟶ a2o A n :=
  HomologicalComplex.homologyMap (agk A) n
def aqg (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : ahz A ⟶ ahz B :=
  cokernel.map (ahU A) (ahU B)
    (aju.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (aju.map (TopCat.ofHom f)) (by
      simp only [ahU, ← Functor.map_comp]
      rfl)
theorem bjA (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    agk A ≫ aqg f hf =
      aju.map (TopCat.ofHom f) ≫ agk B :=
  cokernel.π_desc _ _ _
abbrev cqf (A : Set X) :
    ShortComplex (Qx (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (ahU A)
theorem bRw (A : Set X) :
    (cqf A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (ahU A)
  mono_f := cNN A
def cxw (A : Set X) (n : Nat) :
    a2o A (n + 1) ⟶ ayQ A n :=
  (bRw A).δ (n + 1) n rfl
theorem fzA {f g : C(X, Y)}
    (H : ContinuousMap.Homotopy f g) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B)
    (hH : ∀ t : unitInterval, Set.MapsTo (fun x => H (t, x)) A B) :
    Nonempty (Homotopy (aqg f hf) (aqg g hg)) := by
  let ia : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let ib : TopCat.of B ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let fa : C(A, B) := ⟨fun a => ⟨f a, hf a.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ga : C(A, B) := ⟨fun a => ⟨g a, hg a.property⟩,
    (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let HA : ContinuousMap.Homotopy fa ga :=
    { toFun := fun q => ⟨H (q.1, q.2), hH q.1 q.2.property⟩
      continuous_toFun :=
        (H.continuous.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left a := Subtype.ext (H.map_zero_left a)
      map_one_left a := Subtype.ext (H.map_one_left a) }
  let HT : TopCat.Homotopy (TopCat.ofHom f) (TopCat.ofHom g) := H
  let HAT : TopCat.Homotopy (TopCat.ofHom fa) (TopCat.ofHom ga) := HA
  have htop : ia ▷ TopCat.I ≫ HT.h = HAT.h ≫ ib := by
    ext q
    rfl
  have hs : TopCat.toSSet.map ia ▷ Δ[1] ≫ HT.toSSet.h =
      HAT.toSSet.h ≫ TopCat.toSSet.map ib := by
    dsimp [TopCat.Homotopy.toSSet]
    rw [← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← TopCat.toSSet.map_comp, htop, TopCat.toSSet.map_comp]
    simp only [Category.assoc]
  let S := HT.toSSet.toSimplicialObjectHomotopy
  let SA := HAT.toSSet.toSimplicialObjectHomotopy
  have frN (n : Nat) (k : Fin (n + 1)) :
      (TopCat.toSSet.map ia).app (Opposite.op ⦋n⦌) ≫ S.h k =
        SA.h k ≫ (TopCat.toSSet.map ib).app (Opposite.op ⦋n + 1⦌) := by
    ext x
    change ((SSet.yonedaEquiv.symm ((TopCat.toSSet.map ia).app _ x) ▷ Δ[1]) ≫
        HT.toSSet.h).app _ _ =
      ((SSet.yonedaEquiv.symm x ▷ Δ[1]) ≫ HAT.toSSet.h ≫
        TopCat.toSSet.map ib).app _ _
    rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc, hs]
  let F : Type u ⥤ ModuleCat.{u} Int := sigmaConst.obj akY
  let P : Homotopy (aju.map (TopCat.ofHom f))
      (aju.map (TopCat.ofHom g)) :=
    HT.singularChainComplexFunctorObjMap akY
  let PA : Homotopy (aju.map (TopCat.ofHom fa))
      (aju.map (TopCat.ofHom ga)) :=
    HAT.singularChainComplexFunctorObjMap akY
  have b26 (i j : Nat) :
      (ahU A).f i ≫ P.hom i j =
        PA.hom i j ≫ (ahU B).f j := by
    by_cases hij : i + 1 = j
    · subst j
      change F.map ((TopCat.toSSet.map ia).app (Opposite.op ⦋i⦌)) ≫
          CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom
            (S.whiskerRight F) i (i + 1) =
        CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom
            (SA.whiskerRight F) i (i + 1) ≫
          F.map ((TopCat.toSSet.map ib).app (Opposite.op ⦋i + 1⦌))
      rw [CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
        CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
      change F.map ((TopCat.toSSet.map ia).app (Opposite.op ⦋i⦌)) ≫
          (-∑ k : Fin (i + 1), ((-1 : Int) ^ k.val) • F.map (S.h k)) =
        (-∑ k : Fin (i + 1), ((-1 : Int) ^ k.val) • F.map (SA.h k)) ≫
          F.map ((TopCat.toSSet.map ib).app (Opposite.op ⦋i + 1⦌))
      simp only [Preadditive.comp_neg, Preadditive.neg_comp,
        Preadditive.comp_sum, Preadditive.sum_comp,
        Preadditive.comp_zsmul, Preadditive.zsmul_comp]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      rw [← F.map_comp, ← F.map_comp, frN]
    · rw [P.zero i j hij, PA.zero i j hij, comp_zero, zero_comp]
  let pA := agk A
  let pB := agk B
  have hzero (i j : Nat) :
      (ahU A).f i ≫ (P.hom i j ≫ pB.f j) = 0 := by
    rw [← Category.assoc, b26, Category.assoc]
    have hb : (ahU B).f j ≫ pB.f j = 0 :=
      congrArg (fun q => q.f j) (cokernel.condition (ahU B))
    rw [hb, comp_zero]
  let D (i j : Nat) :=
    CokernelCofork.IsColimit.desc'
      (isColimitOfHasCokernelOfPreservesColimit
        (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) i)
        (ahU A))
      (P.hom i j ≫ pB.f j) (hzero i j)
  let T (i j : Nat) : (ahz A).X i ⟶
      (ahz B).X j := (D i j).val
  have hT (i j : Nat) : pA.f i ≫ T i j = P.hom i j ≫ pB.f j := (D i j).property
  have hf' (i : Nat) : pA.f i ≫ (aqg f hf).f i =
      (aju.map (TopCat.ofHom f)).f i ≫ pB.f i :=
    congrArg (fun q => q.f i) (bjA f hf)
  have hg' (i : Nat) : pA.f i ≫ (aqg g hg).f i =
      (aju.map (TopCat.ofHom g)).f i ≫ pB.f i :=
    congrArg (fun q => q.f i) (bjA g hg)
  refine ⟨{ hom := T, zero := ?_, comm := ?_ }⟩
  · intro i j hij
    apply (cancel_epi (pA.f i)).mp
    rw [hT, P.zero i j hij, zero_comp, comp_zero]
  · intro i
    apply (cancel_epi (pA.f i)).mp
    rw [Preadditive.comp_add, Preadditive.comp_add, hf', hg',
      ← dNext_comp_left pA T i, ← prevD_comp_left pA T i]
    simp_rw [hT]
    rw [dNext_comp_right P.hom pB i, prevD_comp_right P.hom pB i, P.comm i]
    simp only [Preadditive.add_comp]
def bRE (e : X ≃ₜ Y) (n : Nat) :
    ayQ X n ≅ ayQ Y n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} Int) (ComplexShape.down Nat) n).mapIso
    (aju.mapIso (TopCat.isoOfHomeo e))
theorem cJA
    (X : Type u) [Qd X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (ayQ X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (ayQ (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n akY (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) (a ≫ b) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor akY n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (aju.map (a ≫ b)) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (aju.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (aju.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid
end Poincare.Topology
end
end
section
open CategoryTheory Limits
open scoped Simplicial
universe w v u
namespace Poincare.Topology
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
theorem i84 (R : C) (X : SSet.{w})
    {n : ℕ} (s t : X _⦋n + 1⦌)
    (n8 : ∀ i : Fin (n + 2), X.δ i s = X.δ i t) :
    (X.ιChainComplex s - X.ιChainComplex t) ≫
      (X.chainComplex R).d (n + 1) n = 0 := by
  have hd : X.ιChainComplex s ≫ (X.chainComplex R).d (n + 1) n =
      X.ιChainComplex t ≫ (X.chainComplex R).d (n + 1) n := by
    simp only [SSet.ιChainComplex_d, n8]
  rw [Preadditive.sub_comp, hd, sub_self]
noncomputable def aPm (X : TopCat.{w}) (n : ℕ) (x : X) :
    (TopCat.toSSet.obj X) _⦋n⦌ :=
  (X.toSSetObjEquiv _).symm (ContinuousMap.const _ x)
theorem g2T (X : TopCat.{w}) {n : ℕ}
    (x : X) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (aPm X (n + 1) x) =
      aPm X n x := by
  refine (X.toSSetObjEquiv _).injective ?_
  exact ContinuousMap.ext (fun _ => rfl)
theorem slB {X Y : TopCat.{w}} (f : X ⟶ Y)
    (n : ℕ) (x : X) :
    (TopCat.toSSet.map f).app _ (aPm X n x) =
      aPm Y n (f x) := by
  refine (Y.toSSetObjEquiv _).injective ?_
  exact ContinuousMap.ext (fun _ => rfl)
theorem r5J (R : C) (X : TopCat.{w})
    {n : ℕ} (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) (x : X)
    (n8 : ∀ i : Fin (n + 2),
      (TopCat.toSSet.obj X).δ i s = aPm X n x) :
    ((TopCat.toSSet.obj X).ιChainComplex s -
      (TopCat.toSSet.obj X).ιChainComplex (aPm X (n + 1) x)) ≫
        ((TopCat.toSSet.obj X).chainComplex R).d (n + 1) n = 0 := by
  exact i84 R (TopCat.toSSet.obj X) s
    (aPm X (n + 1) x)
    (fun i => (n8 i).trans (g2T X x i).symm)
end Poincare.Topology
end
section
open CategoryTheory Simplicial
open scoped BigOperators
universe u v
namespace Poincare.Topology
theorem qQ8
    (X : TopCat.{u}) [SimplyConnectedSpace X]
    {A : Type v} [AddCommGroup A]
    (f : (TopCat.toSSet.obj X).obj
      (Opposite.op (SimplexCategory.mk 1)) -> A)
    (hf : forall s : (TopCat.toSSet.obj X).obj
        (Opposite.op (SimplexCategory.mk 2)),
      (∑ j : Fin 3, ((-1 : Int) ^ j.val) •
        f ((TopCat.toSSet.obj X).δ j s)) = 0) :
    Exists fun g : (TopCat.toSSet.obj X).obj
        (Opposite.op (SimplexCategory.mk 0)) -> A =>
      forall s : (TopCat.toSSet.obj X).obj
          (Opposite.op (SimplexCategory.mk 1)),
        f s = g ((TopCat.toSSet.obj X).δ (0 : Fin 2) s) -
          g ((TopCat.toSSet.obj X).δ (1 : Fin 2) s) := by
  classical
  let Y := TopCat.toSSet.obj X
  let edge (F : C(stdSimplex Real (Fin 2), X)) : Y.obj (Opposite.op ⦋1⦌) :=
    (X.toSSetObjEquiv _).symm F
  let triangle (F : C(stdSimplex Real (Fin 3), X)) : Y.obj (Opposite.op ⦋2⦌) :=
    (X.toSSetObjEquiv _).symm F
  let e := stdSimplexHomeomorphUnitInterval
  have cocycle (s : Y.obj (Opposite.op ⦋2⦌)) :
      f (Y.δ 0 s) - f (Y.δ 1 s) + f (Y.δ 2 s) = 0 := by
    simpa [Fin.sum_univ_succ, sub_eq_add_neg, add_assoc] using hf s
  have eGJ (F : C(stdSimplex Real (Fin 3), X)) (j : Fin 3)
      (G : C(stdSimplex Real (Fin 2), X))
      (h : forall z, F (stdSimplex.map j.succAbove z) = G z) :
      Y.δ j (triangle F) = edge G := by
    apply (X.toSSetObjEquiv _).injective
    ext z
    rw [TopCat.toSSetObjEquiv_δ_apply]
    simpa only [triangle, edge, Equiv.apply_symm_apply] using h z
  have slC (a : X) : f (edge (ContinuousMap.const _ a)) = 0 := by
    have h (j : Fin 3) :
        Y.δ j (triangle (ContinuousMap.const _ a)) = edge (ContinuousMap.const _ a) :=
      eGJ _ j _ (fun _ => rfl)
    simpa only [h, sub_self, zero_add] using
      cocycle (triangle (ContinuousMap.const _ a))
  have kEP (j : Fin 3) : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have e8c (j k : Fin 3) (z : stdSimplex Real (Fin 2)) :
      stdSimplex.map j.succAbove z k =
        if j = 0 then (![0, z 0, z 1] : Fin 3 -> Real) k else
        if j = 1 then (![z 0, 0, z 1] : Fin 3 -> Real) k else
          (![z 0, z 1, 0] : Fin 3 -> Real) k := by
    change FunOnFinite.linearMap Real Real j.succAbove z k = _
    rw [FunOnFinite.linearMap_apply_apply]
    change (Finset.univ.filter (fun x : Fin 2 => j.succAbove x = k)).sum
      (fun x : Fin 2 => z.val x) = _
    rw [Finset.sum_filter, Fin.sum_univ_two]
    rcases kEP j with rfl | rfl | rfl <;>
      rcases kEP k with rfl | rfl | rfl <;>
      norm_num [Matrix.cons_val_two, Fin.succAbove,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        show ¬(2 : Fin 3) ≤ 1 by decide, show (0 : Fin 3) < 2 by decide,
        show (1 : Fin 3) < 2 by decide] <;> rfl
  let E {a b : X} (p : Path a b) : Y.obj (Opposite.op ⦋1⦌) :=
    edge (p.toContinuousMap.comp ⟨e, e.continuous⟩)
  let I {a b : X} (p : Path a b) : A := f (E p)
  have composition {a b c : X} (p : Path a b) (q : Path b c) :
      I (p.trans q) = I p + I q := by
    let T : C(stdSimplex Real (Fin 3), X) :=
      ⟨fun z => (p.trans q).extend (z 1 / 2 + z 2),
        (p.trans q).continuous_extend.comp
          ((((continuous_apply 1).comp continuous_subtype_val).div_const 2).add
            ((continuous_apply 2).comp continuous_subtype_val))⟩
    have h0 : Y.δ 0 (triangle T) = E q := by
      apply eGJ T 0 _
      intro z
      change (p.trans q).extend
        (stdSimplex.map (0 : Fin 3).succAbove z 1 / 2 +
          stdSimplex.map (0 : Fin 3).succAbove z 2) = q (e z)
      rw [e8c, e8c]
      norm_num [Matrix.cons_val_two, Fin.ext_iff]
      have hz := stdSimplex.add_eq_one z
      have hz1 : 0 ≤ z 1 := z.property.1 1
      rw [Path.extend_trans_of_half_le p q (by linarith)]
      have harg : 2 * (z 0 / 2 + z 1) - 1 = z 1 := by linarith
      rw [harg]
      exact Path.extend_extends' q (e z)
    have h1 : Y.δ 1 (triangle T) = E (p.trans q) := by
      apply eGJ T 1 _
      intro z
      change (p.trans q).extend
        (stdSimplex.map (1 : Fin 3).succAbove z 1 / 2 +
          stdSimplex.map (1 : Fin 3).succAbove z 2) = (p.trans q) (e z)
      rw [e8c, e8c]
      norm_num [Matrix.cons_val_two, Fin.ext_iff]
      rfl
    have h2 : Y.δ 2 (triangle T) = E p := by
      apply eGJ T 2 _
      intro z
      change (p.trans q).extend
        (stdSimplex.map (2 : Fin 3).succAbove z 1 / 2 +
          stdSimplex.map (2 : Fin 3).succAbove z 2) = p (e z)
      rw [e8c, e8c]
      norm_num [Matrix.cons_val_two, Fin.ext_iff]
      rw [Path.extend_trans_of_le_half p q (by have := stdSimplex.le_one z 1; linarith)]
      have harg : 2 * (z 1 / 2) = z 1 := by linarith
      rw [harg]
      exact Path.extend_extends' p (e z)
    have h := cocycle (triangle T)
    rw [h0, h1, h2] at h
    change I q - I (p.trans q) + I p = 0 at h
    apply sub_eq_zero.mp
    calc
      I (p.trans q) - (I p + I q) = -(I q - I (p.trans q) + I p) := by abel
      _ = 0 := by rw [h, neg_zero]
  have aeSM {a b : X} {p q : Path a b} (H : p.Homotopy q) : I p = I q := by
    let t (z : stdSimplex Real (Fin 3)) : unitInterval :=
      ⟨z 2, z.property.1 2, stdSimplex.le_one z 2⟩
    let s (z : stdSimplex Real (Fin 3)) : unitInterval :=
      ⟨z 1 + z 2, add_nonneg (z.property.1 1) (z.property.1 2), by
        change z.val 1 + z.val 2 ≤ 1
        have hz : z.val 0 + z.val 1 + z.val 2 = 1 := by
          simpa [Fin.sum_univ_succ, add_assoc] using z.property.2
        have hz0 : 0 ≤ z.val 0 := z.property.1 0
        linarith⟩
    have afLc : Qp t :=
      ((continuous_apply 2).comp continuous_subtype_val).subtype_mk _
    have afLd : Qp s :=
      (((continuous_apply 1).comp continuous_subtype_val).add
        ((continuous_apply 2).comp continuous_subtype_val)).subtype_mk _
    let T0 : C(stdSimplex Real (Fin 3), X) :=
      ⟨fun z => H (s z, t z), by fun_prop⟩
    let T1 : C(stdSimplex Real (Fin 3), X) :=
      ⟨fun z => H (t z, s z), by fun_prop⟩
    let L : C(stdSimplex Real (Fin 2), X) := ⟨fun z => H (e z, e z), by fun_prop⟩
    have g5o (j : Fin 3) (z : stdSimplex Real (Fin 2)) :
        t (stdSimplex.map j.succAbove z) = if j = 2 then 0 else e z := by
      apply Subtype.ext
      change stdSimplex.map j.succAbove z 2 = _
      rw [e8c]
      rcases kEP j with rfl | rfl | rfl <;>
        norm_num [e, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
          Matrix.cons_val_two, Fin.ext_iff] <;> rfl
    have g5p (j : Fin 3) (z : stdSimplex Real (Fin 2)) :
        s (stdSimplex.map j.succAbove z) = if j = 0 then 1 else e z := by
      apply Subtype.ext
      change stdSimplex.map j.succAbove z 1 + stdSimplex.map j.succAbove z 2 = _
      rw [e8c, e8c]
      rcases kEP j with rfl | rfl | rfl <;>
        norm_num [e, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc,
          Matrix.cons_val_two, Fin.ext_iff]
      all_goals
        first
        | exact stdSimplex.add_eq_one z
        | rfl
    have h00 : Y.δ 0 (triangle T0) = E q := by
      apply eGJ T0 0 _
      intro z
      change H (s (stdSimplex.map (0 : Fin 3).succAbove z),
        t (stdSimplex.map (0 : Fin 3).succAbove z)) = q (e z)
      rw [g5p, g5o]
      simp [show (0 : Fin 3) ≠ 2 by decide]
    have h01 : Y.δ 1 (triangle T0) = edge L := by
      apply eGJ T0 1 _
      intro z
      change H (s (stdSimplex.map (1 : Fin 3).succAbove z),
        t (stdSimplex.map (1 : Fin 3).succAbove z)) = H (e z, e z)
      rw [g5p, g5o]
      simp [show (1 : Fin 3) ≠ 2 by decide]
    have h02 : Y.δ 2 (triangle T0) = edge (ContinuousMap.const _ a) := by
      apply eGJ T0 2 _
      intro z
      change H (s (stdSimplex.map (2 : Fin 3).succAbove z),
        t (stdSimplex.map (2 : Fin 3).succAbove z)) = a
      rw [g5p, g5o]
      simp [show (2 : Fin 3) ≠ 0 by decide]
    have h10 : Y.δ 0 (triangle T1) = edge (ContinuousMap.const _ b) := by
      apply eGJ T1 0 _
      intro z
      change H (t (stdSimplex.map (0 : Fin 3).succAbove z),
        s (stdSimplex.map (0 : Fin 3).succAbove z)) = b
      rw [g5o, g5p]
      simp [show (0 : Fin 3) ≠ 2 by decide]
    have h11 : Y.δ 1 (triangle T1) = edge L := by
      apply eGJ T1 1 _
      intro z
      change H (t (stdSimplex.map (1 : Fin 3).succAbove z),
        s (stdSimplex.map (1 : Fin 3).succAbove z)) = H (e z, e z)
      rw [g5o, g5p]
      simp [show (1 : Fin 3) ≠ 2 by decide]
    have h12 : Y.δ 2 (triangle T1) = E p := by
      apply eGJ T1 2 _
      intro z
      change H (t (stdSimplex.map (2 : Fin 3).succAbove z),
        s (stdSimplex.map (2 : Fin 3).succAbove z)) = p (e z)
      rw [g5o, g5p]
      simp [show (2 : Fin 3) ≠ 0 by decide]
    have h0 := cocycle (triangle T0)
    have h1 := cocycle (triangle T1)
    rw [h00, h01, h02, slC, add_zero] at h0
    rw [h10, h11, h12, slC, zero_sub] at h1
    have hq : I q = f (edge L) := sub_eq_zero.mp h0
    have hp : I p = f (edge L) := by
      simpa only [neg_neg] using eq_neg_of_add_eq_zero_right h1
    exact hp.trans hq.symm
  have slD (r : Y.obj (Opposite.op ⦋1⦌)) (j : Fin 2) :
      TopCat.toSSetObj₀Equiv (Y.δ j r) =
        X.toSSetObjEquiv _ r (e.symm (if j = 0 then 1 else 0)) := by
    change (X.toSSetObjEquiv _ (Y.δ j r)) default = _
    rw [TopCat.toSSetObjEquiv_δ_apply]
    congr 1
    rw [show (default : stdSimplex Real (Fin 1)) = stdSimplex.vertex 0 from
      Subsingleton.elim _ _, stdSimplex.map_vertex]
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> apply e.injective <;>
      norm_num [e, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc, Fin.succAbove]
  let b : X := Classical.choice (inferInstance : Nonempty X)
  let paths (x : X) : Path b x := PathConnectedSpace.somePath b x
  let g (x : Y.obj (Opposite.op ⦋0⦌)) : A := I (paths (TopCat.toSSetObj₀Equiv x))
  refine ⟨g, ?_⟩
  intro r
  let F := X.toSSetObjEquiv _ r
  let p : Path (TopCat.toSSetObj₀Equiv (Y.δ 1 r))
      (TopCat.toSSetObj₀Equiv (Y.δ 0 r)) :=
    { toFun := fun t => F (e.symm t)
      continuous_toFun := by fun_prop
      source' := by simpa using (slD r 1).symm
      target' := by simpa using (slD r 0).symm }
  have hp : E p = r := by
    apply (X.toSSetObjEquiv _).injective
    ext z
    simp only [E, edge, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    change F (e.symm (e z)) = F z
    rw [e.symm_apply_apply]
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    ((paths (TopCat.toSSetObj₀Equiv (Y.δ 1 r))).trans p)
    (paths (TopCat.toSSetObj₀Equiv (Y.δ 0 r)))
  have h := aeSM H
  rw [composition] at h
  change g (Y.δ 1 r) + f (E p) = g (Y.δ 0 r) at h
  rw [hp] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
end Poincare.Topology
end
section
open ContinuousLinearMap MeasureTheory
open scoped Convolution NNReal ContDiff
namespace Poincare
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Ql E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem f1Q {f : E → ℝ} {K : ℝ≥0}
    (hf : Qt K f) (φ : Jc (0 : E)) :
    Qt K (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
  have hi : ConvolutionExists (φ.normed μ) f (lsmul ℝ ℝ) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (lsmul ℝ ℝ) (φ.contDiff_normed (n := 0)).continuous.locallyIntegrable hf.continuous
  simp only [ConvolutionExists, ConvolutionExistsAt, lsmul_apply, smul_eq_mul] at hi
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_sub (hi x) (hi y)]
  calc
    |∫ t, φ.normed μ t * f (x - t) - φ.normed μ t * f (y - t) ∂μ|
        ≤ ∫ t, |φ.normed μ t * f (x - t) - φ.normed μ t * f (y - t)| ∂μ :=
      abs_integral_le_integral_abs
    _ ≤ ∫ t, φ.normed μ t * (K * dist x y) ∂μ := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
      · exact φ.integrable_normed.mul_const _
      · apply Filter.Eventually.of_forall
        intro t
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        simpa only [Real.dist_eq, dist_sub_right] using hf.dist_le_mul (x - t) (y - t)
    _ = K * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
theorem kBG {f : E → ℝ} {K : ℝ≥0}
    (hf : Qt K f) (φ : Jc (0 : E)) (x : E) :
    dist ((φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x) (f x) ≤ K * φ.rOut := by
  apply φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  exact (hf.dist_le_mul y x).trans
    (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le K.coe_nonneg)
theorem ad5H {f : E → ℝ} {K : ℝ≥0}
    (hf : Qt K f) (φ : Jc (0 : E)) (x : E) :
    ‖fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x‖ ≤ K :=
  norm_fderiv_le_of_lipschitz ℝ (f1Q μ hf φ)
end Poincare
namespace Poincare
theorem toJ
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {K : ℝ≥0}
    (hf : Qt K f) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E → ℝ, Qh ℝ ∞ u ∧ Qt K u ∧
      (∀ x, dist (u x) (f x) ≤ ε) ∧ (∀ x, ‖fderiv ℝ u x‖ ≤ K) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let r : ℝ := ε / (K + 1)
  have hr : 0 < r := div_pos hε (by positivity)
  let φ : Jc (0 : E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨φ.normed μ ⋆[lsmul ℝ ℝ, μ] f, ?_,
    f1Q μ hf φ, ?_,
    ad5H μ hf φ⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _
      φ.contDiff_normed hf.continuous.locallyIntegrable
  · intro x
    apply (kBG μ hf φ x).trans
    change (K : ℝ) * r ≤ ε
    have heq : r * (K + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
end Poincare
end
section
open Set Filter MeasureTheory
open scoped intervalIntegral
open scoped Topology
namespace Poincare.Asymptotics
theorem aexm (t R : ℝ) :
    Tendsto (fun T : ℝ ↦ R / (t - T)) atBot (𝓝 0) := by
  apply Filter.Tendsto.const_div_atTop
  refine tendsto_atTop.2 (fun C ↦ ?_)
  exact eventually_atBot.2 ⟨t - C, fun T hT ↦ by linarith⟩
theorem pho {Q R t : ℝ}
    (hfinite : ∀ᶠ T : ℝ in atBot, 0 ≤ Q + R / (t - T)) :
    0 ≤ Q := by
  have hlim : Tendsto (fun T : ℝ ↦ Q + R / (t - T)) atBot (𝓝 Q) := by
    simpa using (aexm t R).const_add Q
  exact ge_of_tendsto hlim hfinite
theorem lGY {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Jb f (Icc a b) b)
    (hg : Jb g (Icc a b) b)
    (hfg : ∀ t ∈ Ioo a b, f t ≤ g t) :
    f b ≤ g b := by
  have : NeBot (𝓝[Ioo a b] b) := right_nhdsWithin_Ioo_neBot hab
  exact le_of_tendsto_of_tendsto (hf.mono Ioo_subset_Icc_self)
    (hg.mono Ioo_subset_Icc_self)
    ((show ∀ᶠ t : ℝ in 𝓝[Ioo a b] b, t ∈ Ioo a b from
      self_mem_nhdsWithin).mono fun t ht ↦ hfg t ht)
theorem phq {f : ℝ → ℝ}
    (hf : Jb f (Iic 0) 0)
    (hnonneg : ∀ t < 0, 0 ≤ f t) :
    0 ≤ f 0 := by
  exact ge_of_tendsto (hf.mono Iio_subset_Iic_self)
    ((show ∀ᶠ t : ℝ in 𝓝[Iio (0 : ℝ)] 0, t ∈ Iio (0 : ℝ) from
      self_mem_nhdsWithin).mono fun t ht ↦ hnonneg t ht)
end Poincare.Asymptotics
end
section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Poincare.Analysis
theorem p39
    {X : Type*} [Qg X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g : X → ℝ}
    (hf : ∀ᶠ k in atTop, Integrable (f k) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun k => ∫ x, |f k x - g x| ∂μ) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun k => f (σ k) x) atTop (𝓝 (g x)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  have hi (k : ℕ) : Integrable (f (k + N)) μ := hN _ (Nat.le_add_left N k)
  have hnorm : Tendsto (fun k => eLpNorm (f (k + N) - g) 1 μ) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hfg.comp (tendsto_add_atTop_nat N))
    simp only [ENNReal.ofReal_zero] at h
    convert h using 1
    ext k
    rw [eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hi k).sub hg)]
    simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_def]
  obtain ⟨σ, hσ, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
      (fun k => (hi k).aestronglyMeasurable) hg.aestronglyMeasurable hnorm).exists_seq_tendsto_ae
  exact ⟨fun k => σ k + N, fun _ _ h => Nat.add_lt_add_right (hσ h) N, hpoint⟩
theorem yBB
    {X : Type*} [Qg X] {μ : Measure X}
    {f b : ℕ → X → ℝ} {g c : X → ℝ}
    (hf : ∀ᶠ k in atTop, Integrable (f k) μ) (hg : Integrable g μ)
    (hfg : Tendsto (fun k => ∫ x, |f k x - g x| ∂μ) atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, f k x ≤ b k x)
    (hbc : ∀ᵐ x ∂μ, Tendsto (fun k => b k x) atTop (𝓝 (c x))) :
    ∀ᵐ x ∂μ, g x ≤ c x := by
  obtain ⟨σ, hσ, hpoint⟩ := p39 hf hg hfg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ, N ≤ k → f k x ≤ b k x := by
    apply ae_all_iff.mpr
    intro k
    by_cases hk : N ≤ k
    · exact (hN k hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [hpoint, hall, hbc] with x hx hxb hxc
  exact le_of_tendsto_of_tendsto hx (hxc.comp hσ.tendsto_atTop)
    ((hσ.tendsto_atTop.eventually (eventually_ge_atTop N)).mono fun k hk => hxb (σ k) hk)
end Poincare.Analysis
end
section
open Set Filter
open scoped Topology
namespace Poincare.Analysis
theorem yCC
    {X : Type*} [Qd X] [PreconnectedSpace X]
    (f : ℕ → X → ℝ)
    (aE5 : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ U, ∀ z ∈ U, |f k y - f k z| ≤ C)
    {p : X} (hp : ∃ C : ℝ, ∀ᶠ k in atTop, |f k p| ≤ C)
    {K : Set X} (hK : Qv K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ x ∈ K, |f k x| ≤ C := by
  classical
  let B : Set X := {x | ∃ C : ℝ, ∀ᶠ k in atTop, |f k x| ≤ C}
  have transfer {U : Set X} {D : ℝ}
      (hD : ∀ᶠ k in atTop, ∀ y ∈ U, ∀ z ∈ U, |f k y - f k z| ≤ D)
      {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hbx : x ∈ B) : y ∈ B := by
    obtain ⟨C, hC⟩ := hbx
    refine ⟨D + C, ?_⟩
    filter_upwards [hD, hC] with k hk hck
    calc
      |f k y| = |(f k y - f k x) + f k x| := by congr 1; ring
      _ ≤ |f k y - f k x| + |f k x| := abs_add_le _ _
      _ ≤ D + C := add_le_add (hk y hy x hx) hck
  have hBo : IsOpen B := by
    rw [isOpen_iff_forall_mem_open]
    intro x hbx
    obtain ⟨U, hU, hx, D, hD⟩ := aE5 x
    exact ⟨U, fun y hy => transfer hD hx hy hbx, hU, hx⟩
  have hBc : IsClosed B := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hbx
    obtain ⟨U, hU, hx, D, hD⟩ := aE5 x
    exact ⟨U, fun y hy hby => hbx (transfer hD hy hx hby), hU, hx⟩
  have hB : B = univ := (show IsClopen B from ⟨hBc, hBo⟩).eq_univ ⟨p, hp⟩
  have hlocal (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y ∈ U, |f k y| ≤ C := by
    obtain ⟨U, hU, hx, D, hD⟩ := aE5 x
    obtain ⟨C, hC⟩ : x ∈ B := by rw [hB]; trivial
    refine ⟨U, hU, hx, D + C, ?_⟩
    filter_upwards [hD, hC] with k hk hck y hy
    calc
      |f k y| = |(f k y - f k x) + f k x| := by congr 1; ring
      _ ≤ |f k y - f k x| + |f k x| := abs_add_le _ _
      _ ≤ D + C := add_le_add (hk y hy x hx) hck
  choose U hU hx C hC using hlocal
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨∑ x ∈ t, max (C x) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  have he := (Filter.eventually_all_finite t.finite_toSet).mpr (fun x _ => hC x)
  filter_upwards [he] with k hk x hxK
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hxK)
  exact (hk y hy x hxy).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun z _ => le_max_right (C z) 0) hy))
end Poincare.Analysis
end
section
open Set Filter
open scoped ENNReal Topology
namespace Poincare.Analysis
theorem p4G (n : ℕ) {x y z : ℝ≥0∞}
    (h : ∀ C : ℝ, 1 < C → x ≤ ENNReal.ofReal C ^ n * y + z) : x ≤ y + z := by
  have hp : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n) (𝓝 1) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one, one_pow] using
      ((ENNReal.continuous_pow n).comp ENNReal.continuous_ofReal).tendsto 1
  have hm : Tendsto (fun C : ℝ => ENNReal.ofReal C ^ n * y + z)
      (𝓝 1) (𝓝 (y + z)) := by
    simpa only [one_mul] using
      (ENNReal.Tendsto.mul hp (Or.inl one_ne_zero) tendsto_const_nhds
        (Or.inr ENNReal.one_ne_top)).add tendsto_const_nhds
  apply ge_of_tendsto (hm.mono_left (show 𝓝[>] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds))
  exact (show ∀ᶠ C : ℝ in 𝓝[>] 1, 1 < C from self_mem_nhdsWithin).mono fun C hC => h C hC
theorem yBW (n : ℕ) {x y : ℝ≥0∞}
    (h : ∀ C : ℝ, 1 < C → x ≤ ENNReal.ofReal C ^ n * y) : x ≤ y := by
  simpa only [add_zero] using p4G n
    (z := 0) (fun C hC => by simpa only [add_zero] using h C hC)
end Poincare.Analysis
end
section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Poincare.Analysis
theorem yCR
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (D : ℝ≥0)
    (hf : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝[Icc a b] t, Qw D f U) :
    |f b - f a| ≤ D * (b - a) := by
  have hloc : LocallyLipschitzOn (Icc a b) f := fun t ht => ⟨D, hf t ht⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hAC : AbsolutelyContinuousOnInterval f a b :=
    (show LipschitzOnWith C f (uIcc a b) by rwa [uIcc_of_le hab]).absolutelyContinuousOnInterval
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), |deriv f t| ≤ D := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨U, hU, hlip⟩ := hf t ⟨ht.1.le, ht.2.le⟩
    rw [(nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2))] at hU
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitzOn hU hlip
  calc
    _ = |∫ t in a..b, deriv f t| := by rw [hAC.integral_deriv_eq_sub]
    _ ≤ ∫ t in a..b, |deriv f t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _t in a..b, (D : ℝ) := intervalIntegral.integral_mono_ae_restrict hab
      hAC.intervalIntegrable_deriv.abs intervalIntegrable_const hd
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring
end Poincare.Analysis
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace Poincare.Analysis.Calculus
variable {E : Type*} [Qa E] [Qc ℝ E] [Qk E]
theorem guL
    {f : E → E} (hf : Qh ℝ ∞ f) {c : ℝ≥0} (hc : c < 1)
    (lZ : ∀ x, ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    ∃ e : E ≃ₜ E, (e : E → E) = f ∧ Qh ℝ ∞ e ∧ Qh ℝ ∞ e.symm := by
  classical
  have happ : ApproximatesLinearOn f
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ c := by
    intro x _ y _
    exact Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun z _ => hf.differentiable (by simp) z) (fun z _ => lZ z)
      convex_univ (mem_univ y) (mem_univ x)
  have cQ : Subsingleton E ∨
      c < ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      simpa using hc
  let e := happ.toHomeomorph f cQ
  have he : (e : E → E) = f := rfl
  have hinv (x : E) : ∃ A : E ≃L[ℝ] E, (A : E →L[ℝ] E) = fderiv ℝ f x := by
    have hnorm : ‖(1 : E →L[ℝ] E) - fderiv ℝ f x‖ < 1 := by
      rw [norm_sub_rev]
      exact (lZ x).trans_lt hc
    have hu : IsUnit (fderiv ℝ f x) := by
      simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hnorm
    exact ⟨ContinuousLinearEquiv.ofUnit hu.unit, hu.unit_spec⟩
  choose A hA using hinv
  refine ⟨e, he, he ▸ hf, e.contDiff_symm (f₀' := A) ?_ (he ▸ hf)⟩
  intro x
  rw [hA x, he]
  exact (hf.differentiable (by simp) x).hasFDerivAt
omit [Qk E] in
private theorem nIE {χ : E → ℝ} {f : E → E} {x : E}
    (hx : x ∉ tsupport χ) : (fun y => χ y • f y) =ᶠ[𝓝 x] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp only [Pi.zero_apply] at hy ⊢
  rw [hy, zero_smul]
omit [Qk E] in
theorem nIC
    {χ : E → ℝ} (hχ : Qh ℝ ∞ χ) {f : E → E}
    (hf : ∀ x ∈ tsupport χ, Qs ℝ ∞ f x) :
    Qh ℝ ∞ (fun x => x + χ x • (f x - x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact contDiffAt_id.add (hχ.contDiffAt.smul ((hf x hx).sub contDiffAt_id))
  · apply contDiffAt_id.add
    exact contDiffAt_const.congr_of_eventuallyEq (nIE hx)
omit [Qk E] in
theorem adnQ
    {U : Set E} (hU : IsOpen U) {χ : E → ℝ} (hχ : Qh ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) {f : E → E} (hf : Qm ℝ ∞ f U) :
    Qh ℝ ∞ (fun x => x + χ x • (f x - x)) := by
  exact nIC hχ
    (fun _ hx => hf.contDiffAt (hU.mem_nhds (hχU hx)))
omit [Qk E] in
theorem nrX
    {χ : E → ℝ} {f : E → E} {x : E}
    (hχ : Qj ℝ χ x) (hf : Qj ℝ f x) :
    ‖fderiv ℝ (fun y => y + χ y • (f y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
      ‖χ x‖ * ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ +
        ‖fderiv ℝ χ x‖ * ‖f x - x‖ := by
  have hd := (hasFDerivAt_id x).add
    (hχ.hasFDerivAt.smul (hf.hasFDerivAt.sub (hasFDerivAt_id x)))
  change Qn (fun y => y + χ y • (f y - y))
    (ContinuousLinearMap.id ℝ E +
      (χ x • (fderiv ℝ f x - ContinuousLinearMap.id ℝ E) +
        (fderiv ℝ χ x).smulRight (f x - x))) x at hd
  rw [hd.fderiv, add_sub_cancel_left]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])
theorem aeLB
    {χ : E → ℝ} (hχ : Qh ℝ ∞ χ) (b8R : Qi χ)
    {f : ℕ → E → E} (hf : ∀ᶠ k in atTop, ∀ x ∈ tsupport χ, Qs ℝ ∞ (f k) x)
    (hzero : TendstoUniformlyOn f id atTop (tsupport χ))
    (hone : TendstoUniformlyOn (fun k => fderiv ℝ (f k))
      (fun _ => ContinuousLinearMap.id ℝ E) atTop (tsupport χ)) :
    ∀ᶠ k in atTop, ∃ e : E ≃ₜ E,
      (∀ x, e x = x + χ x • (f k x - x)) ∧
      Qh ℝ ∞ e ∧ Qh ℝ ∞ e.symm ∧
      (∀ x, χ x = 1 → e x = f k x) ∧ (∀ x, x ∉ tsupport χ → e x = x) := by
  obtain ⟨B₀, hB₀⟩ := b8R.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := b8R.isCompact.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  let B := max B₀ 0 + max B₁ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := 1 / (4 * B)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεB : B * ε = 1 / 4 := by dsimp [ε]; field_simp
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp hzero ε hε,
    Metric.tendstoUniformlyOn_iff.mp hone ε hε] with k hk hk₀ hk₁
  have lZ (x : E) :
      ‖fderiv ℝ (fun y => y + χ y • (f k y - y)) x - ContinuousLinearMap.id ℝ E‖ ≤
        (1 / 2 : ℝ≥0) := by
    by_cases hx : x ∈ tsupport χ
    · have hfx := (hk x hx).differentiableAt (by simp)
      have h₀ : ‖f k x - x‖ < ε := by simpa only [id_eq, dist_eq_norm, norm_sub_rev] using hk₀ x hx
      have h₁ : ‖fderiv ℝ (f k) x - ContinuousLinearMap.id ℝ E‖ < ε := by
        simpa only [dist_eq_norm, norm_sub_rev] using hk₁ x hx
      have hbound := nrX
        (hχ.differentiable (by simp) x) hfx
      have ha : ‖χ x‖ ≤ max B₀ 0 := (hB₀ x hx).trans (le_max_left _ _)
      have hb : ‖fderiv ℝ χ x‖ ≤ max B₁ 0 := (hB₁ x hx).trans (le_max_left _ _)
      have ha' := mul_le_mul ha h₁.le (norm_nonneg _) (le_max_right B₀ 0)
      have hb' := mul_le_mul hb h₀.le (norm_nonneg _) (le_max_right B₁ 0)
      have hsum : max B₀ 0 * ε + max B₁ 0 * ε ≤ B * ε := by
        dsimp [B]
        nlinarith
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at ⊢
      linarith
    · have heq : (fun y => y + χ y • (f k y - y)) =ᶠ[𝓝 x] id := by
        filter_upwards [nIE (f := fun y => f k y - y) hx] with y hy
        simp only [Pi.zero_apply] at hy
        simp only [hy, add_zero, id_eq]
      rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
      positivity
  obtain ⟨e, he, hes, hei⟩ := guL
    (nIC hχ hk) (by norm_num : (1 / 2 : ℝ≥0) < 1) lZ
  refine ⟨e, fun x => congrFun he x, hes, hei, ?_, ?_⟩
  · intro x hx
    simp only [he, hx, one_smul, add_sub_cancel]
  · intro x hx
    have hz := (nIE (f := fun y => f k y - y) hx).self_of_nhds
    simp only [he, hz, Pi.zero_apply, add_zero]
omit [Qk E] in
theorem gjA
    {Ω K : Set E} {f : ℕ → E → E} (hK : Qv K) (hKΩ : K ⊆ Ω)
    (hlocal : ∀ x ∈ Ω, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
      ∀ᶠ k in atTop, Qm ℝ ∞ (f k) V) :
    ∀ᶠ k in atTop, ∀ x ∈ K, Qs ℝ ∞ (f k) x := by
  refine hK.induction_on (p := fun S => ∀ᶠ k in atTop,
    ∀ x ∈ S, Qs ℝ ∞ (f k) x) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro S T hST hT
    exact hT.mono fun _ hk x hx => hk x (hST hx)
  · intro S T hS hT
    filter_upwards [hS, hT] with k hkS hkT x hx
    exact hx.elim (hkS x) (hkT x)
  · intro x hx
    obtain ⟨V, hV, hxV, bhe⟩ := hlocal x (hKΩ hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      bhe.mono fun _ hk _ hy => hk.contDiffAt (hV.mem_nhds hy)⟩
end Poincare.Analysis.Calculus
end
section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology Interval
namespace Poincare.Analysis
universe u v
variable {E : Type u} [Qa E] [Qc ℝ E]
theorem nIA
    {F : ℝ × ℝ → E} (hF : Qh ℝ ∞ F) (a b x : ℝ) :
    Qf (fun y => ∫ t in a..b, F (y, t))
      (∫ t in a..b, fderiv ℝ F (x, t) (1, 0)) x := by
  let D : ℝ × ℝ → E := fun q => fderiv ℝ F q (1, 0)
  have hD : ContDiff ℝ ∞ D := (hF.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hD.continuous.continuousOn
  have hd (y t : ℝ) : Qf (fun z => F (z, t)) (D (y, t)) y := by
    exact ((hF.differentiable (by simp)) (y, t)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_id y).prodMk (hasDerivAt_const y t))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => F (y, t)) (F' := fun y t => D (y, t))
    (bound := fun _ => C) (ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun y =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hD.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy => hC (y, t)
      ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall fun t _ y _ => hd y t
theorem aeK3
    {F : ℝ × ℝ → E} (hF : Qh ℝ ∞ F) (a b : ℝ) :
    Qh ℝ ∞ (fun x => ∫ t in a..b, F (x, t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
      apply contDiff_zero.mpr
      exact (show Differentiable ℝ (fun x => ∫ t in a..b, F (x, t)) from
        fun x => (nIA hF a b x).differentiableAt).continuous
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (nIA hF a b x).differentiableAt,
        by simp, ?_⟩
      have hderiv : deriv (fun x => ∫ t in a..b, F (x, t)) =
          fun x => ∫ t in a..b, fderiv ℝ F (x, t) (1, 0) := by
        funext x
        exact (nIA hF a b x).deriv
      rw [hderiv]
      exact ih ((hF.fderiv_right (by simp)).clm_apply contDiff_const)
theorem g9j
    {P : Type*} [Qa P] [Qc ℝ P] [FiniteDimensional ℝ P]
    {F : P × ℝ → E} (hF : Qh ℝ ∞ F) (a b : ℝ) (x : P) :
    Qn (fun y => ∫ t in a..b, F (y, t))
      (∫ t in a..b, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ P ℝ)) x := by
  let D : P × ℝ → P →L[ℝ] E :=
    fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hD : ContDiff ℝ ∞ D := (hF.fderiv_right (by simp)).clm_comp contDiff_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hD.continuous.continuousOn
  have hd (y : P) (t : ℝ) : Qn (fun z => F (z, t)) (D (y, t)) y := by
    exact ((hF.differentiable (by simp)) (y, t)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_left y t)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y, t)) (F' := fun y t => D (y, t))
    (bound := fun _ => C) (ball_mem_nhds x zero_lt_one)
  · exact Eventually.of_forall fun y =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  · exact (hD.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy => hC (y, t)
      ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ y _ => hd y t
theorem gna
    {P : Type v} [Qa P] [Qc ℝ P] [FiniteDimensional ℝ P]
    {V : Type (max u v)} [Qa V] [Qc ℝ V]
    {F : P × ℝ → V} (hF : Qh ℝ ∞ F) (a b : ℝ) :
    Qh ℝ ∞ (fun x => ∫ t in a..b, F (x, t)) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing V with
  | zero =>
      apply contDiff_zero.mpr
      exact (show Differentiable ℝ (fun x => ∫ t in a..b, F (x, t)) from
        fun x =>
          (g9j hF a b x).differentiableAt).continuous
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
      refine ⟨fun x =>
        (g9j hF a b x).differentiableAt,
        by simp, ?_⟩
      have hderiv : fderiv ℝ (fun x => ∫ t in a..b, F (x, t)) =
          fun x => ∫ t in a..b,
            (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ P ℝ) := by
        funext x
        exact (g9j hF a b x).fderiv
      rw [hderiv]
      exact ih ((hF.fderiv_right (by simp)).clm_comp contDiff_const)
variable [Qk E]
theorem si0
    {f : ℝ → E} (hf : Qh ℝ ∞ f) (a b : ℝ) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f (a + t * (b - a)) := by
  by_cases hba : b = a
  · subst b
    simp [dslope_same]
  apply smul_right_injective E (sub_ne_zero.mpr hba)
  dsimp only
  rw [sub_smul_dslope, ← intervalIntegral.integral_smul]
  symm
  have hd (t : ℝ) : Qf (fun s => f (a + s * (b - a)))
      ((b - a) • deriv f (a + t * (b - a))) t := by
    simpa only [one_mul, Function.comp_apply] using!
      ((hf.differentiable (by simp)) _).hasDerivAt.scomp t
        (((hasDerivAt_id t).mul_const (b - a)).const_add a)
  have hc : Qp (fun t => (b - a) • deriv f (a + t * (b - a))) :=
    continuous_const.smul ((contDiff_infty_iff_deriv.mp hf).2.continuous.comp
      (continuous_const.add (continuous_id.mul continuous_const)))
  simpa only [one_mul, zero_mul, add_sub_cancel, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable 0 1)
theorem rZF {f : ℝ → E} (hf : Qh ℝ ∞ f) (a : ℝ) :
    Qh ℝ ∞ (dslope f a) := by
  have hF : Qh ℝ ∞ (fun q : ℝ × ℝ => deriv f (a + q.2 * (q.1 - a))) :=
    (contDiff_infty_iff_deriv.mp hf).2.comp
      (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  have h := aeK3 hF 0 1
  have heq : dslope f a = fun b => ∫ t in (0 : ℝ)..1, deriv f (a + t * (b - a)) :=
    funext (si0 hf a)
  rw [heq]
  exact h
theorem kze {f : ℝ → E} (hf : Qh ℝ ∞ f) :
    Qh ℝ ∞ (fun p : ℝ × ℝ => dslope f p.1 p.2) := by
  have u7 : Qh ℝ ∞
      (fun q : (ℝ × ℝ) × ℝ => q.1.1 + q.2 * (q.1.2 - q.1.1)) := by fun_prop
  have hF : Qh ℝ ∞
      (fun q : (ℝ × ℝ) × ℝ => deriv f (q.1.1 + q.2 * (q.1.2 - q.1.1))) :=
    (contDiff_infty_iff_deriv.mp hf).2.comp u7
  have h := gna hF 0 1
  have heq : (fun p : ℝ × ℝ => dslope f p.1 p.2) =
      fun p => ∫ t in (0 : ℝ)..1, deriv f (p.1 + t * (p.2 - p.1)) := by
    funext p
    exact si0 hf p.1 p.2
  rw [heq]
  exact h
end Poincare.Analysis
end
section
noncomputable section
open Filter Set Function
open scoped ContDiff Topology
namespace Poincare.Analysis
theorem do3
    {X E : Type*} [Qa X] [Qc ℝ X]
    [FiniteDimensional ℝ X] [Qa E] [Qc ℝ E]
    {K U : Set X} (hK : Qv K) (hU : IsOpen U) (hKU : K ⊆ U)
    (f : X → E) (hf : Qm ℝ ∞ f U) :
    ∃ (F : X → E) (V : Set X),
      Qh ℝ ∞ F ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ EqOn F f V := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨V, hV, hLV, hVU⟩ := hL.exists_isOpen_closure_subset
    (hU.mem_nhdsSet.mpr hLU)
  obtain ⟨a, ha, had, har⟩ := hV.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨b, hb, hbd, hbr⟩ := hL.isClosed.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hab (x : X) : 0 < a x + b x := by
    have hax := (har (mem_range_self x)).1
    have hbx := (hbr (mem_range_self x)).1
    by_cases hx : x ∈ L
    · have hane : a x ≠ 0 := by
        rw [← mem_support, ha]
        exact hLV hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hax hane.symm) hbx
    · have hbne : b x ≠ 0 := by
        rwa [← mem_support, hb]
      exact add_pos_of_nonneg_of_pos hax (lt_of_le_of_ne hbx hbne.symm)
  let c : X → ℝ := fun x => a x / (a x + b x)
  have hc : Qh ℝ ∞ c := had.div (had.add hbd) (fun x => (hab x).ne')
  have hcs : tsupport c ⊆ U := by
    apply (closure_mono (show support c ⊆ V from ?_)).trans hVU
    intro x hx
    rw [← ha]
    exact fun h => hx (by simp [c, h])
  have hcL : EqOn c (fun _ => 1) L := by
    intro x hx
    have hbx : b x = 0 := by
      rw [← notMem_support, hb]
      exact not_not_intro hx
    simp only [c, hbx, add_zero]
    exact div_self (by simpa [hbx] using (hab x).ne')
  refine ⟨fun x => c x • f x, interior L, ?_, isOpen_interior, hKL,
    interior_subset.trans hLU, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport c
    · exact hc.contDiffAt.smul ((hf x (hcs hx)).contDiffAt (hU.mem_nhds (hcs hx)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [hy, zero_smul]
  · intro x hx
    simp only [hcL (interior_subset hx), one_smul]
end Poincare.Analysis
end
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace Poincare.Analysis
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem wl0 {f : E → F} {U : Set E} {a : E}
    (hU : IsOpen U) (hf : Qm ℝ ∞ f U) (ha : a ∈ U) :
    ∃ g : E → F, Qh ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let χ : Jc a := {
    rIn := r / 4
    rOut := r / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  have hsupport : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrU
  refine ⟨fun x => χ x • f x, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact χ.contDiffAt.smul ((hf x hx).contDiffAt (hU.mem_nhds hx))
    · have hn : x ∉ tsupport χ := fun h => hx (hsupport h)
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      simp [hy]
  · filter_upwards [ball_mem_nhds a χ.rIn_pos] with x hx
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_smul]
end Poincare.Analysis
end
section
open Set Metric Filter
open scoped ContDiff Topology
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rZO {f : ℝ → E} {U : Set ℝ} {a : ℝ}
    (hU : IsOpen U) (hf : Qm ℝ ∞ f U) (ha : a ∈ U) :
    ∃ g : ℝ → E, Qh ℝ ∞ g ∧ g =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let χ : Jc a := {
    rIn := r / 4
    rOut := r / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  have hsupport : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change r / 2 < r; linarith)).trans hrU
  refine ⟨fun t => χ t • f t, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ U
    · exact χ.contDiffAt.smul ((hf t ht).contDiffAt (hU.mem_nhds ht))
    · have hn : t ∉ tsupport χ := fun ht' => ht (hsupport ht')
      have heq := notMem_tsupport_iff_eventuallyEq.mp hn
      apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [heq] with s hs
      simp [hs]
  · filter_upwards [ball_mem_nhds a χ.rIn_pos] with t ht
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall ht), one_smul]
end Poincare.Analysis
end
section
open Set Metric
open scoped ContDiff Topology
namespace Poincare.Analysis
universe u v
variable {E : Type u} [Qa E] [Qc ℝ E] [Qk E]
  {F : Type v} [Qa F] [Qc ℝ F]
theorem adDJ {H : ℝ × E → F}
    (hH : Qh ℝ ∞ H) (L : E ≃L[ℝ] F)
    (hdH : HasStrictFDerivAt H
      ((L : E →L[ℝ] F).comp (ContinuousLinearMap.snd ℝ ℝ E)) (0, 0)) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
      ∃ C : Qq E F,
        (∀ q, C q = H (ε, q)) ∧ ball (0 : E) δ ⊆ C.source ∧
        Qm ℝ ∞ C C.source ∧ Qm ℝ ∞ C.symm C.target := by
  let A (p : ℝ × E) : ℝ × F := (p.1, H p)
  let LA := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr L
  have hA : Qh ℝ ∞ A := contDiff_fst.prodMk hH
  have hdA : HasStrictFDerivAt A (LA : (ℝ × E) →L[ℝ] (ℝ × F)) (0, 0) := by
    exact (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (0, (0 : E)))).prodMk hdH
  let G₀ := hdA.toOpenPartialHomeomorph A
  let V := (fderiv ℝ A) ⁻¹'
    range (fun B : (ℝ × E) ≃L[ℝ] (ℝ × F) =>
      (B : (ℝ × E) →L[ℝ] (ℝ × F)))
  have hVopen : IsOpen V :=
    ContinuousLinearEquiv.isOpen.preimage (hA.continuous_fderiv (by simp))
  have aNU : (0, (0 : E)) ∈ V := ⟨LA, hdA.hasFDerivAt.fderiv.symm⟩
  let G := G₀.restrOpen V hVopen
  have cCB : (0, (0 : E)) ∈ G.source :=
    ⟨hdA.mem_toOpenPartialHomeomorph_source, aNU⟩
  have a6r (p : ℝ × E) : G p = (p.1, H p) := rfl
  have apS : Qm ℝ ∞ G.symm G.target := by
    intro p hp
    have hsource := G.map_target hp
    obtain ⟨B, hB⟩ := hsource.2
    change (B : (ℝ × E) →L[ℝ] (ℝ × F)) = fderiv ℝ A (G.symm p) at hB
    apply (G.contDiffAt_symm (f₀' := B) hp ?_ hA.contDiffAt).contDiffWithinAt
    change Qn A (B : (ℝ × E) →L[ℝ] (ℝ × F)) (G.symm p)
    rw [hB]
    exact (hA.differentiable (by simp) (G.symm p)).hasFDerivAt
  have fO {p : ℝ × F} (hp : p ∈ G.target) : (G.symm p).1 = p.1 := by
    have h := congrArg Prod.fst (G.right_inv hp)
    rwa [a6r] at h
  have sO (ε : ℝ) {z : F} (hz : (ε, z) ∈ G.target) :
      (ε, (G.symm (ε, z)).2) = G.symm (ε, z) :=
    Prod.ext (fO hz).symm rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (G.open_source.mem_nhds cCB)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  let C : Qq E F := {
    toFun := fun q => H (ε, q)
    invFun := fun z => (G.symm (ε, z)).2
    source := {q | (ε, q) ∈ G.source}
    target := {z | (ε, z) ∈ G.target}
    map_source' := by
      intro q hq
      exact G.map_source hq
    map_target' := by
      intro z hz
      have h := G.map_target hz
      change (ε, (G.symm (ε, z)).2) ∈ G.source
      rw [sO ε hz]
      exact h
    left_inv' := by
      intro q hq
      exact congrArg Prod.snd (G.left_inv hq)
    right_inv' := by
      intro z hz
      have h := congrArg Prod.snd (G.right_inv hz)
      rw [a6r] at h
      change H (ε, (G.symm (ε, z)).2) = z
      rw [sO ε hz]
      exact h
    open_source := G.open_source.preimage (continuous_const.prodMk continuous_id)
    open_target := G.open_target.preimage (continuous_const.prodMk continuous_id)
    continuousOn_toFun := (hH.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
    continuousOn_invFun := continuous_snd.comp_continuousOn
      (G.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hz => hz)) }
  refine ⟨C, fun _ => rfl, ?_,
    (hH.comp (contDiff_const.prodMk contDiff_id)).contDiffOn, ?_⟩
  · intro q hq
    apply hball
    rw [← ball_prod_same]
    exact ⟨by simpa only [mem_ball, Real.dist_eq, sub_zero] using hε, hq⟩
  · exact contDiff_snd.comp_contDiffOn
      (apS.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz => hz))
end Poincare.Analysis
end
section
open Set Filter Metric
open scoped Topology ContDiff
namespace Poincare.Analysis
private theorem nIF {δ x : ℝ} {f : ℝ → ℝ}
    (hδ : 0 < δ) (hf : StrictMonoOn f (Ioo (-δ) δ)) (hf0 : f 0 = 0)
    (hx : x ∈ Ioo (-δ) δ) :
    (0 < f x ↔ 0 < x) ∧ (f x = 0 ↔ x = 0) ∧ (0 ≤ f x ↔ 0 ≤ x) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  exact ⟨by simpa [hf0] using hf.lt_iff_lt h0 hx,
    by simpa [hf0] using hf.eq_iff_eq hx h0,
    by simpa [hf0] using hf.le_iff_le h0 hx⟩
theorem jyd {f : ℝ × ℝ → ℝ}
    (hf : Qs ℝ 1 f 0)
    (mo : 0 < fderiv ℝ f 0 (1, 0))
    (hzero : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), q.1 = 0 → f q = 0) :
    ∃ δ > 0, ∀ r t : ℝ, |r| < δ → |t| < δ →
      (0 < f (r, t) ↔ 0 < r) ∧ (f (r, t) = 0 ↔ r = 0) ∧
        (0 ≤ f (r, t) ↔ 0 ≤ r) := by
  let d (q : ℝ × ℝ) := fderiv ℝ f q (1, 0)
  have hd : Jf d 0 :=
    (hf.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hpos : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), 0 < d q :=
    hd.eventually (eventually_gt_nhds mo)
  have adX : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ),
      Qj ℝ f q ∧ 0 < d q ∧ (q.1 = 0 → f q = 0) := by
    filter_upwards [hf.eventually (by simp), hpos, hzero] with q hq hp hz
    exact ⟨hq.differentiableAt_one, hp, hz⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp adX
  have hlocal {r t : ℝ} (hr : |r| < δ) (ht : |t| < δ) :=
    hball (show (r, t) ∈ ball (0 : ℝ × ℝ) δ by
      simpa only [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_lt_iff] using And.intro hr ht)
  refine ⟨δ, hδ, ?_⟩
  intro r t hr ht
  have hderiv : ∀ u ∈ Ioo (-δ) δ,
      Qf (fun u => f (u, t)) (d (u, t)) u := by
    intro u hu
    exact (hlocal (abs_lt.mpr hu) ht).1.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
  have hmono : StrictMonoOn (fun u => f (u, t)) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-δ) δ := interior_subset hu
      rw [(hderiv u hu').deriv]
      exact (hlocal (abs_lt.mpr hu') ht).2.1
  exact nIF hδ hmono
    ((hlocal (r := 0) (by simpa using hδ) ht).2.2 rfl) (abs_lt.mp hr)
theorem kQ3 {K : ℝ × (ℝ × ℝ) → ℝ × ℝ}
    (hK : Qs ℝ 1 K (0, (0, 0)))
    (hdK : Qn K (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) (0, (0, 0)))
    (aQm : ∀ᶠ p in 𝓝 (0, (0, 0)),
      (p.2.1 = 0 → (K p).1 = 0) ∧ (p.2.2 = 0 → (K p).2 = 0)) :
    ∃ δ > 0, ∀ ε s t : ℝ, |ε| < δ → |s| < δ → |t| < δ →
      ((0 < (K (ε, (s, t))).1 ↔ 0 < s) ∧
        ((K (ε, (s, t))).1 = 0 ↔ s = 0) ∧
        (0 ≤ (K (ε, (s, t))).1 ↔ 0 ≤ s)) ∧
      ((0 < (K (ε, (s, t))).2 ↔ 0 < t) ∧
        ((K (ε, (s, t))).2 = 0 ↔ t = 0) ∧
        (0 ≤ (K (ε, (s, t))).2 ↔ 0 ≤ t)) := by
  let d₁ (p : ℝ × (ℝ × ℝ)) : ℝ := (fderiv ℝ K p (0, (1, 0))).1
  let d₂ (p : ℝ × (ℝ × ℝ)) : ℝ := (fderiv ℝ K p (0, (0, 1))).2
  have hc₁ : Jf d₁ (0, (0, 0)) :=
    ((hK.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).fst
  have hc₂ : Jf d₂ (0, (0, 0)) :=
    ((hK.continuousAt_fderiv (by simp)).clm_apply continuousAt_const).snd
  have hp₁ : ∀ᶠ p in 𝓝 (0, (0, 0)), 0 < d₁ p :=
    hc₁.eventually (eventually_gt_nhds (by simp [d₁, hdK.fderiv]))
  have hp₂ : ∀ᶠ p in 𝓝 (0, (0, 0)), 0 < d₂ p :=
    hc₂.eventually (eventually_gt_nhds (by simp [d₂, hdK.fderiv]))
  have adX : ∀ᶠ p in 𝓝 (0, (0, 0)),
      Qj ℝ K p ∧ 0 < d₁ p ∧ 0 < d₂ p ∧
        (p.2.1 = 0 → (K p).1 = 0) ∧ (p.2.2 = 0 → (K p).2 = 0) := by
    filter_upwards [hK.eventually (by simp), hp₁, hp₂, aQm] with p hp h₁ h₂ ha
    exact ⟨hp.differentiableAt_one, h₁, h₂, ha⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp adX
  have hlocal {ε s t : ℝ} (hε : |ε| < δ) (hs : |s| < δ) (ht : |t| < δ) :=
    hball (show (ε, (s, t)) ∈ ball (0, (0, 0)) δ by
      change dist (ε, (s, t)) 0 < δ
      simpa only [dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        max_lt_iff] using And.intro hε (And.intro hs ht))
  refine ⟨δ, hδ, ?_⟩
  intro ε s t hε hs ht
  have hzero : |(0 : ℝ)| < δ := by simpa using hδ
  have hd₁ : ∀ u ∈ Ioo (-δ) δ,
      Qf (fun u => (K (ε, (u, t))).1) (d₁ (ε, (u, t))) u := by
    intro u hu
    have abf : Qf (fun u : ℝ => (ε, (u, t))) (0, (1, 0)) u :=
      (hasDerivAt_const u ε).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', d₁] using
      (hlocal hε (abs_lt.mpr hu) ht).1.hasFDerivAt.fst.comp_hasDerivAt u abf
  have hm₁ : StrictMonoOn (fun u => (K (ε, (u, t))).1) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    · exact fun u hu => (hd₁ u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-δ) δ := interior_subset hu
      rw [(hd₁ u hu').deriv]
      exact (hlocal hε (abs_lt.mpr hu') ht).2.1
  have hz₁ : (K (ε, (0, t))).1 = 0 := (hlocal hε hzero ht).2.2.2.1 rfl
  have hd₂ : ∀ u ∈ Ioo (-δ) δ,
      Qf (fun u => (K (ε, (s, u))).2) (d₂ (ε, (s, u))) u := by
    intro u hu
    have abf : Qf (fun u : ℝ => (ε, (s, u))) (0, (0, 1)) u :=
      (hasDerivAt_const u ε).prodMk ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', d₂] using
      (hlocal hε hs (abs_lt.mpr hu)).1.hasFDerivAt.snd.comp_hasDerivAt u abf
  have hm₂ : StrictMonoOn (fun u => (K (ε, (s, u))).2) (Ioo (-δ) δ) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    · exact fun u hu => (hd₂ u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : u ∈ Ioo (-δ) δ := interior_subset hu
      rw [(hd₂ u hu').deriv]
      exact (hlocal hε hs (abs_lt.mpr hu')).2.2.1
  have hz₂ : (K (ε, (s, 0))).2 = 0 := (hlocal hε hs hzero).2.2.2.2 rfl
  exact ⟨nIF hδ hm₁ hz₁ (abs_lt.mp hs),
    nIF hδ hm₂ hz₂ (abs_lt.mp ht)⟩
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem kFi {f : E → ℝ} {V : Set E} (hV : IsOpen V)
    (hf : Qm ℝ ∞ f V) {a : E} (ha : a ∈ V)
    (hreg : Surjective (fderiv ℝ f a)) :
    ∃ e : Qq E (ℝ × (fderiv ℝ f a).ker),
      a ∈ e.source ∧ e.source ⊆ V ∧ e a = (f a, 0) ∧
      Qm ℝ ∞ e e.source ∧ Qm ℝ ∞ e.symm e.target ∧
      (∀ x ∈ e.source, (e x).1 = f x) ∧
      ∀ c : ℝ, e '' (e.source ∩ {x | c ≤ f x}) = e.target ∩ {y | c ≤ y.1} := by
  letI : Qk E := FiniteDimensional.complete ℝ E
  let L := fderiv ℝ f a
  have hfa : Qs ℝ ∞ f a := (hf a ha).contDiffAt (hV.mem_nhds ha)
  have hstrict : HasStrictFDerivAt f L a := hfa.hasStrictFDerivAt (by simp)
  have hL : L.range = ⊤ := LinearMap.range_eq_top.mpr hreg
  let P := L.ker_closedComplemented_of_finiteDimensional_range
  let d := hstrict.implicitFunctionDataOfComplemented f L hL P
  let g := d.prodFun
  let e0 := d.toOpenPartialHomeomorph
  have hg : Qm ℝ ∞ g V := by
    exact hf.prodMk (((Classical.choose P).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn)
  have gDB := d.hasStrictFDerivAt.hasFDerivAt
  have aeLC : (fderiv ℝ g a).IsInvertible := d.isInvertible_fderiv_prodFun
  let W := V ∩ (fderiv ℝ g) ⁻¹' range
    ((↑) : (E ≃L[ℝ] (ℝ × L.ker)) → E →L[ℝ] (ℝ × L.ker))
  have hW : IsOpen W :=
    (hg.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage
      hV ContinuousLinearEquiv.isOpen
  have haW : a ∈ W := ⟨ha, aeLC⟩
  let e := e0.restrOpen W hW
  have hes : e.source ⊆ V := fun x hx => hx.2.1
  have fBq : (e : E → ℝ × L.ker) = g := rfl
  have aeLD : Qm ℝ ∞ e e.source := by
    rw [fBq]
    exact hg.mono hes
  refine ⟨e, ⟨d.pt_mem_toOpenPartialHomeomorph_source, haW⟩, hes, ?_, aeLD,
    ?_, ?_, ?_⟩
  · change (f a, (Classical.choose P) (a - a)) = (f a, 0)
    simp
  · intro y hy
    have hys : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨A, hA⟩ := hys.2.2
    have g5P := (hg (e.symm y) (hes hys)).contDiffAt (hV.mem_nhds (hes hys))
    apply (e.contDiffAt_symm hy (f₀' := A) ?_ ?_).contDiffWithinAt
    · rw [fBq, hA]
      exact (g5P.differentiableAt (by simp)).hasFDerivAt
    · rw [fBq]
      exact g5P
  · intro x hx
    rfl
  · intro c
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hcx⟩, rfl⟩
      exact ⟨e.map_source hx, hcx⟩
    · rintro ⟨hy, hcy⟩
      refine ⟨e.symm y, ⟨e.map_target hy, ?_⟩, e.right_inv hy⟩
      have heq : f (e.symm y) = y.1 := congrArg Prod.fst (e.right_inv hy)
      simpa [heq] using hcy
end Poincare.Analysis
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Analysis
theorem qBJ
    {P : Type*} [Qa P] [Qc ℝ P] [Qk P]
    {f : P × ℝ → ℝ} (hf : Qh ℝ ∞ f)
    {J : Set ℝ} (hJ : IsOpen J) {τ d : P → ℝ} {c : ℝ}
    (hmem : ∀ p, τ p ∈ J) (hvalue : ∀ p, f (p, τ p) = c)
    (hderiv : ∀ p, Qf (fun t => f (p, t)) (d p) (τ p))
    (hd : ∀ p, d p ≠ 0)
    (hunique : ∀ p t, t ∈ J → f (p, t) = c → t = τ p) :
    Qh ℝ ∞ τ := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hc := hf.contDiffAt (x := (p, τ p))
  have hinv : (fderiv ℝ f (p, τ p) ∘L ContinuousLinearMap.inr ℝ P ℝ).IsInvertible := by
    have heq := ((hf.differentiable (by simp) (p, τ p)).hasFDerivAt.comp
      (τ p) (hasFDerivAt_prodMk_right p (τ p))).unique (hderiv p).hasFDerivAt
    rw [heq]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (d p)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      simp [smul_eq_mul, hd p]
    · ext
      simp [smul_eq_mul, hd p]
  let ψ : P → ℝ := hc.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ p := hc.contDiffAt_implicitFunction (by simp) hinv
  have hψp : ψ p = τ p := hc.implicitFunction_apply_self (by simp) hinv
  have hψJ : ∀ᶠ q in 𝓝 p, ψ q ∈ J :=
    hψ.continuousAt.preimage_mem_nhds (hψp ▸ hJ.mem_nhds (hmem p))
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hψJ, hc.eventually_apply_implicitFunction (by simp) hinv] with q hq heq
  exact (hunique q (ψ q) hq (heq.trans (hvalue p))).symm
end Poincare.Analysis
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory intervalIntegral
namespace Poincare.Analysis
theorem ioG {L scale : ℝ} (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, Real.exp (-scale * t)) ≤ 1 / scale := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr jg.ne')]
  simp only [mul_zero, integral_exp, Real.exp_zero, smul_eq_mul]
  have hpos := (Real.exp_pos (-(scale * L))).le
  apply (mul_le_mul_iff_of_pos_left jg).mp
  field_simp
  nlinarith
theorem aeLv {L scale : ℝ} (hL : 0 ≤ L) (jg : 0 < scale) :
    (∫ t : ℝ in 0..L, t ^ 2 * Real.exp (-scale * t)) ≤ 2 / scale ^ 3 := by
  let F : ℝ → ℝ := fun t =>
    -Real.exp (-scale * t) * (t ^ 2 / scale + 2 * t / scale ^ 2 + 2 / scale ^ 3)
  have hd (t : ℝ) : Qf F (t ^ 2 * Real.exp (-scale * t)) t := by
    have he := (((hasDerivAt_id t).const_mul (-scale)).exp).neg
    have hp := ((((hasDerivAt_id t).fun_pow 2).div_const scale).add
      (((hasDerivAt_id t).const_mul 2).div_const (scale ^ 2))).add_const (2 / scale ^ 3)
    convert! he.mul hp using 1
    dsimp only [id_eq, Pi.add_apply, Pi.neg_apply]
    field_simp
    ring
  have hc : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-scale * t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 L)]
  have hp : 0 ≤ L ^ 2 / scale + 2 * L / scale ^ 2 + 2 / scale ^ 3 := by positivity
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_div, zero_add]
  nlinarith [mul_nonneg (Real.exp_nonneg (-scale * L)) hp]
theorem woF {L scale A B : ℝ}
    (hL : 0 ≤ L) (jg : 0 < scale) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ t : ℝ in 0..L, Real.exp (-scale * t) * (A + B * t ^ 2)) ≤
      A / scale + 2 * B / scale ^ 3 := by
  have he : Continuous (fun t : ℝ => Real.exp (-scale * t)) := by fun_prop
  have hm : Continuous (fun t : ℝ => t ^ 2 * Real.exp (-scale * t)) := by fun_prop
  have heq : (fun t : ℝ => Real.exp (-scale * t) * (A + B * t ^ 2)) =
      (fun t => A * Real.exp (-scale * t) + B * (t ^ 2 * Real.exp (-scale * t))) := by
    funext t
    ring
  rw [heq, intervalIntegral.integral_add ((he.const_mul A).intervalIntegrable 0 L)
    ((hm.const_mul B).intervalIntegrable 0 L), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have h := add_le_add
    (mul_le_mul_of_nonneg_left (ioG (L := L) jg) hA)
    (mul_le_mul_of_nonneg_left (aeLv hL jg) hB)
  convert! h using 1
  ring
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Poincare.Analysis.oah
theorem aeLw {f : ℝ → ℝ} {t b : ℝ} {k : ℕ}
    (ht : t ∈ Ioo (0 : ℝ) b) (hk : 0 < k) (hf : Qj ℝ f t)
    (hanti : AntitoneOn (fun s => f s / s ^ k) (Ioo (0 : ℝ) b)) :
    deriv f t ≤ (k : ℝ) / t * f t := by
  have hd := hf.hasDerivAt.div ((hasDerivAt_id t).pow k) (pow_ne_zero _ ht.1.ne')
  change Qf (fun s => f s / s ^ k)
    ((deriv f t * t ^ k - f t * ((k : ℝ) * t ^ (k - 1) * 1)) / (t ^ k) ^ 2) t at hd
  have atw := hanti.derivWithin_nonpos (x := t)
  rw [derivWithin_of_isOpen isOpen_Ioo ht, hd.deriv] at atw
  have hn : deriv f t * t ^ k - f t * ((k : ℝ) * t ^ (k - 1)) ≤ 0 := by
    simpa only [mul_one, zero_mul] using (div_le_iff₀ (sq_pos_of_pos
      (pow_pos ht.1 k))).1 atw
  have hp : t ^ k = t ^ (k - 1) * t := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]
  rw [hp] at hn
  have hmul : deriv f t * t ≤ (k : ℝ) * f t :=
    (mul_le_mul_iff_left₀ (pow_pos ht.1 (k - 1))).1 (by nlinarith [hn])
  calc deriv f t ≤ ((k : ℝ) * f t) / t := (le_div_iff₀ ht.1).2 hmul
    _ = (k : ℝ) / t * f t := by ring
theorem sjd {f rho : ℝ → ℝ} {c B : ℝ}
    (hf : Qb f (Icc (0 : ℝ) c))
    (jD : Qb rho (Ioo (0 : ℝ) c))
    (hbound : ∀ t ∈ Ioo (0 : ℝ) c, ‖rho t‖ ≤ B) :
    IntegrableOn (fun t => f t * rho t) (Ioo (0 : ℝ) c) := by
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply IntegrableOn.of_bound (by simp : volume (Ioo (0 : ℝ) c) < ⊤)
    ((hf.mono Ioo_subset_Icc_self).mul jD |>.aestronglyMeasurable measurableSet_Ioo)
    (max P 0 * max B 0)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change ‖f t * rho t‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul ((hP t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
    ((hbound t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
theorem aeLx
    {f rho : ℝ → ℝ} {c C d : ℝ} {k : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hk : 0 < k)
    (hf : Qh ℝ 1 f) (hfpos : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ f t)
    (jD : ∀ t ∈ Ioo (0 : ℝ) c, Qj ℝ rho t)
    (hbound : ∀ t ∈ Ioo (0 : ℝ) c, 0 ≤ rho t ∧ rho t ≤ C * t ^ k)
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) c,
      deriv rho t ≤ (k : ℝ) / t * rho t)
    (hzero : Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 0))
    (yP : Tendsto rho (𝓝[<] c) (𝓝 d)) :
    IntegrableOn (fun t => rho t * deriv f t) (Ioo (0 : ℝ) c) ∧
    IntegrableOn (fun t => (k : ℝ) / t * f t * rho t) (Ioo (0 : ℝ) c) ∧
    -(∫ t in Ioo (0 : ℝ) c, rho t * deriv f t) ≤
      (∫ t in Ioo (0 : ℝ) c, (k : ℝ) / t * f t * rho t) - f c * d := by
  have euJ : Qb rho (Ioo (0 : ℝ) c) :=
    fun t ht => (jD t ht).continuousAt.continuousWithinAt
  have hrB : ∀ t ∈ Ioo (0 : ℝ) c, ‖rho t‖ ≤ C * c ^ k := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound t ht).1]
    exact (hbound t ht).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le k) hC)
  have kGY : ∀ t ∈ Ioo (0 : ℝ) c, ‖rho t / t‖ ≤ C * c ^ (k - 1) := by
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hbound t ht).1 ht.1.le)]
    calc rho t / t ≤ C * t ^ k / t :=
          div_le_div_of_nonneg_right (hbound t ht).2 ht.1.le
      _ = C * t ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        field_simp [ht.1.ne']
      _ ≤ C * c ^ (k - 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2.le _) hC
  have hi1 := sjd
    (hf.continuous_deriv le_rfl).continuousOn euJ hrB
  have hi2 := sjd
    ((continuousOn_const : Qb (fun _ : ℝ => (k : ℝ)) (Icc 0 c)).mul
      hf.continuous.continuousOn)
    (euJ.div continuousOn_id (fun t ht => ht.1.ne')) kGY
  have hi1' : IntegrableOn (fun t => rho t * deriv f t) (Ioo (0 : ℝ) c) := by
    simpa only [mul_comm] using hi1
  have hi2' : IntegrableOn (fun t => (k : ℝ) / t * f t * rho t)
      (Ioo (0 : ℝ) c) := by
    convert hi2 using 1
    ext t
    change (k : ℝ) / t * f t * rho t = ((k : ℝ) * f t) * (rho t / t)
    ring
  refine ⟨hi1', hi2', ?_⟩
  let F := Function.update (Function.update (fun t => f t * rho t) 0 0) c (f c * d)
  have bxg : ∀ t ∈ Ioo (0 : ℝ) c,
      Qf F (deriv f t * rho t + f t * deriv rho t) t := by
    intro t ht
    apply ((hf.differentiable (by norm_num) t).hasDerivAt.mul
      (jD t ht).hasDerivAt).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    simp only [F, Function.update_of_ne hs.2.ne, Function.update_of_ne hs.1.ne', Pi.mul_apply]
  have bzN : Qb F (Icc (0 : ℝ) c) := by
    rw [continuousOn_update_iff, continuousOn_update_iff, Icc_sdiff_right, Ico_sdiff_left]
    refine ⟨⟨fun t ht => ((hf.differentiable (by norm_num) t).hasDerivAt.mul
      (jD t ht).hasDerivAt).continuousAt.continuousWithinAt, ?_⟩, ?_⟩
    · intro _
      have hz := ((hf.continuous.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul hzero
      simp only [mul_zero] at hz
      exact hz.mono_left (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    · intro _
      have hz := ((hf.continuous.tendsto c).mono_left nhdsWithin_le_nhds).mul yP
      refine (hz.congr' ?_).mono_left (nhdsWithin_mono _ Ico_subset_Iio_self)
      filter_upwards [Ioo_mem_nhdsLT hc] with t ht
      simp [ht.1.ne']
  have hsum : IntegrableOn (fun t => deriv f t * rho t + (k : ℝ) / t * f t * rho t)
      (Icc (0 : ℝ) c) := (integrableOn_Icc_iff_integrableOn_Ioo (by finiteness)
        (by finiteness)).2 (hi1.add hi2')
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hc.le bzN
    (fun t ht => (bxg t ht).hasDerivWithinAt) hsum (fun t ht => by
      have hh := mul_le_mul_of_nonneg_left (hderiv t ht) (hfpos t ht)
      nlinarith)
  have hii1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).2 hi1
  have hii2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).2 hi2'
  rw [intervalIntegral.integral_add hii1 hii2,
    intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo] at h
  simp [F, hc.ne] at h
  have heq : (∫ t in Ioo (0 : ℝ) c, deriv f t * rho t) =
      ∫ t in Ioo (0 : ℝ) c, rho t * deriv f t := by congr 1; ext t; ring
  rw [heq] at h
  linarith
theorem tre
    {f H : ℝ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 < c) (hk : 0 < k)
    (hf : Qh ℝ 1 f) (hfpos : ∀ t ∈ Icc (0 : ℝ) c, 0 ≤ f t)
    (hH : Qb H (Icc (0 : ℝ) c))
    (hdiff : ∀ t ∈ Ioo (0 : ℝ) c, Qj ℝ H t)
    (hpos : ∀ t ∈ Icc (0 : ℝ) c, 0 ≤ H t)
    (hanti : AntitoneOn H (Ioo (0 : ℝ) c)) :
    IntegrableOn (fun t => (t ^ k * H t) * deriv f t) (Ioo (0 : ℝ) c) ∧
    IntegrableOn (fun t => (k : ℝ) / t * f t * (t ^ k * H t)) (Ioo (0 : ℝ) c) ∧
    -(∫ t in Ioo (0 : ℝ) c, (t ^ k * H t) * deriv f t) ≤
      ∫ t in Ioo (0 : ℝ) c, (k : ℝ) / t * f t * (t ^ k * H t) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  let rho := fun t : ℝ => t ^ k * H t
  have jD : Qb rho (Icc (0 : ℝ) c) :=
    (continuousOn_id.pow k).mul hH
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) c) : Qj ℝ rho t :=
    (differentiableAt_id.pow k).mul (hdiff t ht)
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) c) :
      0 ≤ rho t ∧ rho t ≤ max C 0 * t ^ k := by
    have ht' := Ioo_subset_Icc_self ht
    have bEw : H t ≤ max C 0 :=
      (le_abs_self _).trans ((hC t ht').trans (le_max_left _ _))
    exact ⟨mul_nonneg (pow_nonneg ht.1.le k) (hpos t ht'), by
      simpa only [rho, mul_comm] using
        mul_le_mul_of_nonneg_right bEw (pow_nonneg ht.1.le k)⟩
  have hratio : AntitoneOn (fun t => rho t / t ^ k) (Ioo (0 : ℝ) c) := by
    intro x hx y hy hxy
    simpa only [rho, mul_div_cancel_left₀ _ (pow_ne_zero _ hx.1.ne'),
      mul_div_cancel_left₀ _ (pow_ne_zero _ hy.1.ne')] using hanti hx hy hxy
  have hz : Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (jD 0 ⟨le_rfl, hc.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hc)
    change Tendsto rho (𝓝[>] (0 : ℝ)) (𝓝 (rho 0)) at h
    simpa only [rho, zero_pow hk.ne', zero_mul] using h
  have j6 : Tendsto rho (𝓝[<] c) (𝓝 (rho c)) :=
    (jD c ⟨hc.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLT hc)
  obtain ⟨hi1, hi2, hineq⟩ := aeLx hc (le_max_right _ _) hk
    hf (fun t ht => hfpos t (Ioo_subset_Icc_self ht)) hd hbound
    (fun t ht => aeLw ht hk (hd t ht) hratio) hz j6
  refine ⟨hi1, hi2, hineq.trans ?_⟩
  exact sub_le_self _ (mul_nonneg (hfpos c ⟨hc.le, le_rfl⟩)
    (mul_nonneg (pow_nonneg hc.le k) (hpos c ⟨hc.le, le_rfl⟩)))
end Poincare.Analysis.oah
end
end
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT
theorem aeK4
    {E F : Type*} [Qa E] [Qc ℝ E] [Qk E]
    [Qa F] [Qc ℝ F]
    {f : E → F} {g : F → E} {s : Set E} {t : Set F}
    (f' : E → E →L[ℝ] F)
    (hf : ∀ x ∈ s, Qz f (f' x) s x)
    (hinv : ∀ x ∈ s, (f' x).IsInvertible)
    (hf' : Qm ℝ ∞ f' s)
    (hg : Qb g t) (hgs : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y) : Qm ℝ ∞ g t := by
  have hderiv (y : F) (hy : y ∈ t) :
      Qz g (f' (g y)).inverse t y := by
    obtain ⟨e, he⟩ := hinv (g y) (hgs hy)
    rw [← he, ContinuousLinearMap.inverse_equiv]
    apply HasFDerivWithinAt.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hgs)
      (he ▸ hf (g y) (hgs hy)) hy (eventually_nhdsWithin_of_forall hfg)
  apply contDiffOn_infty.mpr
  intro k
  induction k with
  | zero => exact contDiffOn_zero.mpr hg
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).mpr
    intro y hy
    refine ⟨t, by simpa [insert_eq_of_mem hy] using self_mem_nhdsWithin,
      by simp, fun z => (f' (g z)).inverse, hderiv, ?_⟩
    have hi : Qm ℝ k
        (fun x => ContinuousLinearMap.inverse (f' x)) s := by
      intro x hx
      obtain ⟨e, he⟩ := hinv x hx
      exact (he ▸ contDiffAt_map_inverse e).comp_contDiffWithinAt x
        (contDiffOn_infty.mp hf' k x hx)
    exact hi.comp ih hgs
theorem zrd
    {E F : Type*} [Qa E] [Qc ℝ E] [Qk E]
    [Qa F] [Qc ℝ F]
    {f : E → F} {g : F → E} {s : Set E} {t : Set F}
    (hf : Qm ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (hinv : ∀ x ∈ s, (fderivWithin ℝ f s x).IsInvertible)
    (hg : Qb g t) (hgs : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y) : Qm ℝ ∞ g t := by
  exact aeK4 (fderivWithin ℝ f s)
    (fun x hx => (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt)
    hinv (hf.fderivWithin hs (by simp)) hg hgs hfg
end PoincareMT
end
section
noncomputable section
open Set
open scoped ContDiff NNReal
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem p4P
    {C : Set E} (hC : Qv C) (hconv : Convex ℝ C)
    {a u : E → ℝ} (ha : Qm ℝ ∞ a C)
    {L : ℝ≥0} (hu : Qw L u C) :
    ∃ D : ℝ≥0, Qw D (fun z => a z * Real.exp (-u z)) C := by
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hu.continuousOn
  let T : Set (E × ℝ) := C ×ˢ Icc (-B) B
  let H : E × ℝ → ℝ := fun z => a z.1 * Real.exp (-z.2)
  have hH : Qm ℝ ∞ H T :=
    (ha.comp contDiffOn_fst (fun _ hz => hz.1)).mul
      (Real.contDiff_exp.comp contDiff_snd.neg).contDiffOn
  obtain ⟨D, hD⟩ := hH.exists_lipschitzOnWith (by simp)
    (hconv.prod (convex_Icc _ _)) (hC.prod isCompact_Icc)
  have r7 : MapsTo (fun z => (z, u z)) C T := by
    intro z hz
    exact ⟨hz, abs_le.mp (hB z hz)⟩
  exact ⟨D * max 1 L, hD.comp (LipschitzWith.id.lipschitzOnWith.prodMk hu) r7⟩
end Poincare.Analysis
end
end
section
open Set
namespace Poincare.Analysis
lemma aeLA {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a < b) (hc : Qb f (Icc a b))
    (hd : Ja ℝ f (Ioo a b))
    (ha : f a ≤ C) (hb : 0 ≤ f b) :
    ∃ t ∈ Ioo a b, -(deriv f t) ≤ C / (b - a) := by
  obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope f hab hc hd
  refine ⟨t, ht, ?_⟩
  rw [heq, ← neg_div]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hab).le
  linarith
lemma sqY {A : ℝ → ℝ} {b α : ℝ} {m : ℕ}
    (hb : 0 < b) (hm : 1 ≤ m)
    (hc : Qb A (Icc b (3 * b / 2)))
    (hd : Ja ℝ A (Ioo b (3 * b / 2)))
    (hleft : A b ≤ α * b ^ m) (hright : 0 ≤ A (3 * b / 2)) :
    ∃ t ∈ Ioo b (3 * b / 2), -(deriv A t) ≤ 2 * α * b ^ (m - 1) := by
  obtain ⟨t, ht, hbound⟩ := aeLA (by linarith : b < 3 * b / 2)
    hc hd hleft hright
  refine ⟨t, ht, hbound.trans_eq ?_⟩
  have hm' : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
  conv_lhs => rw [hm', pow_succ]
  field_simp
  ring
end Poincare.Analysis
end
section
open Set Filter
open scoped Topology
namespace Poincare.Analysis
theorem nQO
    {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hf : Qb f (Icc a b))
    (hsupport : ∀ x ∈ Ico a b, ∃ (g : ℝ → ℝ) (d : ℝ),
      Qf g d x ∧ g x = f x ∧ (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ C) :
    f b - f a ≤ C * (b - a) := by
  have hb : f b ≤ f a + C * (b - a) := by
    apply image_le_of_liminf_slope_right_le_deriv_boundary hf
      (B := fun x => f a + C * (x - a)) (B' := fun _ => C)
      (by simp) (by fun_prop) ?_ ?_ ⟨hab, le_rfl⟩
    · intro x _
      simpa only [mul_one, id_eq] using ((((hasDerivAt_id x).sub_const a).const_mul C).const_add (f a)).hasDerivWithinAt
    · intro x hx r hr
      obtain ⟨g, d, hg, heq, arJ, hd⟩ := hsupport x hx
      have eI5 : ∀ᶠ y in 𝓝[>] x, slope f x y ≤ slope g x y := by
        filter_upwards [arJ.filter_mono nhdsWithin_le_nhds,
          self_mem_nhdsWithin] with y hy hxy
        simp only [slope_def_field, heq]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hy _) (sub_nonneg.mpr (le_of_lt hxy))
      exact ((hg.hasDerivWithinAt.liminf_right_slope_le (hd.trans_lt hr)).and_eventually
        eI5).mono (fun y hy => hy.2.trans_lt hy.1)
  linarith
theorem sje
    {E : Type*} [Qa E] [Qc ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} (hf : Qb f s)
    {v : E} {C : ℝ}
    (hsupport : ∀ x ∈ s, ∃ g : E → ℝ, Qj ℝ g x ∧
      g x = f x ∧ (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ fderiv ℝ g x v ≤ C)
    {y : E} (hy : y ∈ s) {t : ℝ} (ht : 0 ≤ t) (hz : y + t • v ∈ s) :
    f (y + t • v) - f y ≤ t * C := by
  rcases ht.eq_or_lt with ht | ht
  · subst t
    simp
  have hmem : ∀ q ∈ Icc (0 : ℝ) t, y + q • v ∈ s := by
    intro q hq
    have hm := hs.add_smul_sub_mem hy hz
      (show q / t ∈ Icc (0 : ℝ) 1 from
        ⟨div_nonneg hq.1 ht.le, (div_le_one ht).mpr hq.2⟩)
    simpa only [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne'] using hm
  have hb := nQO ht.le
    (hf.comp (by fun_prop : ContinuousOn (fun q : ℝ => y + q • v) (Icc 0 t)) hmem)
    (C := C) (fun q hq => ?_)
  · simpa only [Function.comp_apply, zero_smul, add_zero, sub_zero, mul_comm] using hb
  obtain ⟨g, hg, heq, arJ, hbound⟩ := hsupport (y + q • v) (hmem q ⟨hq.1, hq.2.le⟩)
  refine ⟨fun q : ℝ => g (y + q • v), fderiv ℝ g (y + q • v) v, ?_, heq, ?_, hbound⟩
  · have w8 : Qf (fun q : ℝ => y + q • v) v q := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id q).smul_const v).const_add y
    exact hg.hasFDerivAt.comp_hasDerivAt q w8
  · exact (show ContinuousAt (fun q : ℝ => y + q • v) q by fun_prop).tendsto.eventually arJ
theorem ad5L
    {E : Type*} [Qa E] [Qc ℝ E]
    {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} (hf : Qb f s)
    {v : E} {lo hi : ℝ}
    (hsupport : ∀ x ∈ s, ∃ g : E → ℝ, Qj ℝ g x ∧
      g x = f x ∧ (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧
        lo ≤ fderiv ℝ g x v ∧ fderiv ℝ g x v ≤ hi)
    {y : E} (hy : y ∈ s) {t : ℝ} (ht : 0 ≤ t) (hz : y + t • v ∈ s) :
    t * lo ≤ f (y + t • v) - f y ∧ f (y + t • v) - f y ≤ t * hi := by
  refine ⟨?_, sje hs hf
    (fun x hx => by
      obtain ⟨g, hg, heq, arJ, _, hb⟩ := hsupport x hx
      exact ⟨g, hg, heq, arJ, hb⟩) hy ht hz⟩
  have wL : (y + t • v) + t • (-v) = y := by simp
  have hrev := sje hs hf (v := -v) (C := -lo)
    (fun x hx => by
      obtain ⟨g, hg, heq, arJ, hb, _⟩ := hsupport x hx
      refine ⟨g, hg, heq, arJ, ?_⟩
      simpa only [map_neg, neg_le_neg_iff] using hb) hz ht (by simpa only [wL] using hy)
  rw [wL] at hrev
  linarith
end Poincare.Analysis
end
section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
open Filter
namespace Poincare.Analysis
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
lemma jju
    {f : ℝ × E → F} {df : E → F} {t : ℝ} {x : E}
    (hf : Qs ℝ ∞ f (t, x))
    (hdf : ∀ᶠ y in 𝓝 x, Qf (fun s => f (s, y)) (df y) t) (v : E) :
    Qf (fun s => fderiv ℝ (fun y => f (s, y)) x v)
      (fderiv ℝ df x v) t := by
  have hd := (hf.fderiv_right (m := 1)
    (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero
  have hn : ∀ᶠ p in 𝓝 (t, x), Qj ℝ f p :=
    ((hf.of_le (show (1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).eventually
      (by decide)).mono
      fun p hp => hp.differentiableAt one_ne_zero
  have hs := hd.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hl := hs.clm_apply (hasDerivAt_const t (0, v))
  simp only [ContinuousLinearMap.map_zero, add_zero] at hl
  have he : (fun s => fderiv ℝ (fun y => f (s, y)) x v) =ᶠ[𝓝 t]
      (fun s => fderiv ℝ f (s, x) (0, v)) := by
    have ht : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [ht.eventually hn] with s hs
    have h := hs.hasFDerivAt.comp x
      ((hasFDerivAt_const (c := s) x).prodMk (hasFDerivAt_id x))
    simpa [Function.comp_def] using congrArg (fun A : E →L[ℝ] F => A v) h.fderiv
  have oD := hd.hasFDerivAt.comp x
    ((hasFDerivAt_const (c := t) x).prodMk (hasFDerivAt_id x))
  have hr := oD.clm_apply (hasFDerivAt_const (c := (1, (0 : E))) x)
  have he' : df =ᶠ[𝓝 x] (fun y => fderiv ℝ f (t, y) (1, 0)) := by
    have hx : Tendsto (fun y : E => (t, y)) (𝓝 x) (𝓝 (t, x)) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hx.eventually hn, hdf] with y hy hdy
    have h := hy.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))
    exact hdy.unique h
  have hr' := congrArg (fun A : E →L[ℝ] F => A v)
    (hr.congr_of_eventuallyEq he').fderiv
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.map_zero, zero_add,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] at hr'
  have hsym := hf.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    (1, 0) (0, v)
  apply (hl.congr_of_eventuallyEq he).congr_deriv
  simpa only [Function.comp_def] using hsym.trans hr'.symm
lemma sp6
    {f : ℝ × E → ℝ} {df : E → ℝ} {t : ℝ} {x : E}
    (hf : Qs ℝ ∞ f (t, x))
    (hdf : ∀ y, Qf (fun s => f (s, y)) (df y) t) (v : E) :
    Qf (fun s => fderiv ℝ (fun y => f (s, y)) x v)
      (fderiv ℝ df x v) t :=
  jju hf (Filter.Eventually.of_forall hdf) v
end Poincare.Analysis
end
section
open Set Filter
open scoped Topology
namespace Poincare
theorem sC9
    {X : Type*} [Qd X] {f b : X → ℝ} {m C : ℝ}
    (hf : LowerSemicontinuous f) (hb : Qp b) (cGP : ∀ x, 0 ≤ b x)
    (hcompact : ∀ t : ℝ, Qv {x | b x ≤ t})
    (hzero : ∀ x, b x = 0 → m ≤ f x)
    (eHO : ∀ x, f x < min m C → 0 < b x →
      ∃ y : X, b y ≤ b x ∧
        ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧
          ∃ F : ℝ → ℝ, ∃ c : ℝ → X,
            F 0 = f x ∧ Qf F 0 0 ∧
              ∀ s ∈ Ioo 0 δ, f (c s) ≤ F s ∧ b (c s) ≤ b y - H * s) :
    ∀ x, min m C ≤ f x := by
  intro q
  by_contra hnot
  have o8 : 0 < min m C - f q := sub_pos.mpr (lt_of_not_ge hnot)
  let ε := (min m C - f q) / (2 * (b q + 1))
  have hε : 0 < ε := div_pos o8 (by linarith [cGP q])
  have cyd : ε * (b q + 1) = (min m C - f q) / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt (show 0 < b q + 1 by linarith [cGP q])]
  let G : X → ℝ := fun x => f x + ε * b x
  have hG : LowerSemicontinuous G :=
    hf.add ((continuous_const.mul hb).lowerSemicontinuous)
  have hGq : G q < min m C := by dsimp [G]; nlinarith
  obtain ⟨x, hx, hmin⟩ := (hG.lowerSemicontinuousOn _).exists_isMinOn
    (show ({x | b x ≤ b q} : Set X).Nonempty from ⟨q, show b q ≤ b q from le_rfl⟩)
    (hcompact (b q))
  have hGx : G x < min m C := (hmin (show b q ≤ b q from le_rfl)).trans_lt hGq
  have hfx : f x < min m C := by
    exact (le_add_of_nonneg_right (mul_nonneg hε.le (cGP x))).trans_lt hGx
  have hbx : 0 < b x := by
    apply lt_of_le_of_ne (cGP x)
    intro hzero'
    have h := hzero x hzero'.symm
    exact (not_lt_of_ge h) (hfx.trans_le (min_le_left _ _))
  obtain ⟨y, hby, H, δ, hH, hδ, F, c, hF0, hFd, hbound⟩ :=
    eHO x hfx hbx
  have hslope : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope F 0 s < ε * H :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hFd).2
      (Iio_mem_nhds (mul_pos hε hH))
  have iJ : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨s, hslope, hs⟩ := (hslope.and iJ).exists
  obtain ⟨hfs, hbs⟩ := hbound s hs
  have hcs : b (c s) ≤ b q := hbs.trans
    ((sub_le_self _ (mul_pos hH hs.1).le).trans (hby.trans hx))
  have aFM := hmin hcs
  have apo : F s - f x < ε * H * s := by
    rw [slope_def_field, sub_zero, hF0, div_lt_iff₀ hs.1] at hslope
    exact hslope
  have oHb := mul_le_mul_of_nonneg_left hbs hε.le
  have jWa := mul_le_mul_of_nonneg_left hby hε.le
  dsimp [G] at aFM
  nlinarith
end Poincare
end
section
noncomputable section
open Set
namespace Poincare.Analysis.Calculus.Morse
theorem zIu {C : Set Real} (hC : C.Finite) :
    ∃ A : Set Real, A.Finite ∧ Disjoint A C ∧
      ∀ a ∈ C, ∀ b ∈ C, a < b -> ∃ t ∈ A, a < t ∧ t < b := by
  classical
  let : Finite C := hC.to_subtype
  let J := {p : C × C // (p.1 : Real) < p.2}
  have atG (p : J) : ∃ t : Real,
      t ∈ Ioo (p.val.1 : Real) p.val.2 ∧ t ∉ C :=
    (Ioo_infinite p.property).exists_notMem_finite hC
  choose t ht using atG
  refine ⟨range t, finite_range t, ?_, ?_⟩
  · rw [disjoint_left]
    rintro x ⟨p, rfl⟩ hx
    exact (ht p).2 hx
  · intro a ha b hb hab
    let p : J := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
    exact ⟨t p, ⟨p, rfl⟩, (ht p).1⟩
theorem zIv
    {C A : Set Real}
    (ahw : ∀ a ∈ C, ∀ b ∈ C, a < b -> ∃ t ∈ A, a < t ∧ t < b)
    {a b : Real} (ha : a ∈ C) (hb : b ∈ C)
    (aap : b ∈ connectedComponentIn Aᶜ a) : a = b := by
  have hconn := isConnected_connectedComponentIn_iff.mpr
    (connectedComponentIn_nonempty_iff.mp ⟨b, aap⟩)
  have ha' : a ∈ connectedComponentIn Aᶜ a :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨b, aap⟩)
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨t, ht, hat, htb⟩ := ahw a ha b hb hab
    have ghA := hconn.isPreconnected.ordConnected.out ha' aap ⟨hat.le, htb.le⟩
    exact False.elim ((connectedComponentIn_subset _ _ ghA) ht)
  · rfl
  · obtain ⟨t, ht, hbt, hta⟩ := ahw b hb a ha hba
    have ghA := hconn.isPreconnected.ordConnected.out aap ha' ⟨hbt.le, hta.le⟩
    exact False.elim ((connectedComponentIn_subset _ _ ghA) ht)
end Poincare.Analysis.Calculus.Morse
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace Poincare.Analysis.Calculus.Morse
theorem qvB {n : Nat} (c : Real) (σ : Fin n -> Real) :
    Qh Real ∞ (fun x : Qe Real (Fin n) => c + ∑ i, σ i * x i ^ 2) :=
  contDiff_const.add (ContDiff.sum (fun i _ =>
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := Real) i).contDiff.pow 2)))
theorem gNY {n : Nat} (c : Real)
    (σ : Fin n -> Real) (hσ : ∀ i, σ i ≠ 0) (x : Qe Real (Fin n)) :
    fderiv Real (fun y : Qe Real (Fin n) => c + ∑ i, σ i * y i ^ 2) x = 0 ↔
      x = 0 := by
  have hd : Qn (fun y : Qe Real (Fin n) => c + ∑ i, σ i * y i ^ 2)
      (∑ i : Fin n, (σ i * (2 * x i)) • EuclideanSpace.proj (𝕜 := Real) i) x := by
    apply HasFDerivAt.const_add c
    convert HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
      ((EuclideanSpace.proj (𝕜 := Real) i).hasFDerivAt.pow 2).const_mul (σ i)) using 1
    · ext y
      simp
    · simp [smul_smul]
  rw [hd.fderiv]
  constructor
  · intro hz
    ext i
    have hi := congrArg (fun L : Qe Real (Fin n) →L[Real] Real =>
      L (EuclideanSpace.single i 1)) hz
    simp [EuclideanSpace.proj] at hi
    exact hi.resolve_left (hσ i)
  · rintro rfl
    simp
end Poincare.Analysis.Calculus.Morse
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology
namespace Poincare
theorem jZK
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : Qb f (Icc a b)) (ha : 0 ≤ f a)
    (hd : ∀ t ∈ Ioo a b, f t < 0 → ∃ d, Qf f d t ∧ 0 < d) :
    ∀ t ∈ Icc a b, 0 ≤ f t := by
  have kF : ∀ t ∈ Ico a b, 0 ≤ f t := by
    intro t ht
    by_contra hneg
    have hft : f t < 0 := lt_of_not_ge hneg
    obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr ht.1) (hf.mono (Icc_subset_Icc le_rfl ht.2.le))
    have a9Y : f c < 0 := (hmin ⟨ht.1, le_rfl⟩).trans_lt hft
    have hac : a < c := lt_of_le_of_ne hc.1 (by
      intro heq
      subst c
      exact (not_lt_of_ge ha) a9Y)
    obtain ⟨d, hcd, akF⟩ := hd c ⟨hac, hc.2.trans_lt ht.2⟩ a9Y
    have hslope : ∀ᶠ y in 𝓝[<] c, 0 < slope f c y :=
      (hasDerivAt_iff_tendsto_slope_left_right.mp hcd).1 (Ioi_mem_nhds akF)
    obtain ⟨y, hypos, hy⟩ := (hslope.and (Ioo_mem_nhdsLT hac)).exists
    have hmy : f c ≤ f y := hmin ⟨hy.1.le, hy.2.le.trans hc.2⟩
    have aeK2 : slope f c y ≤ 0 := by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmy)
        (sub_nonpos.mpr hy.2.le)
    exact (not_lt_of_ge aeK2) hypos
  rcases hab.lt_or_eq with hab | rfl
  · intro t ht
    exact ContinuousWithinAt.closure_le
      (by simpa [closure_Ico hab.ne] using ht)
      continuousWithinAt_const ((hf t ht).mono Ico_subset_Icc_self) kF
  · simpa only [Icc_self, mem_singleton_iff, forall_eq] using ha
end Poincare
end
section
set_option maxSynthPendingDepth 3
open Filter Topology
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false in
theorem ContDiffAt.yTS
    {K E : Type*} [NontriviallyNormedField K] [IsRCLikeNormedField K]
    [Qa E] [Qc K E]
    {f : K × K → E} {p : K × K} (hf : Qs K 2 f p) :
    ∃ k : E,
      Qf (fun u ↦ deriv (fun s ↦ f (s, u)) p.1) k p.2 ∧
      Qf (fun s ↦ deriv (fun u ↦ f (s, u)) p.2) k p.1 := by
  have hfd : Qj K (fderiv K f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have iJ := hf.eventually (by norm_num)
  let k := fderiv K (fderiv K f) p (0, 1) (1, 0)
  refine ⟨k, ?_, ?_⟩
  · have h := (hfd.hasFDerivAt.comp_hasDerivAt (f := fun u : K ↦ (p.1, u)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).clm_apply
        (hasDerivAt_const p.2 ((1 : K), (0 : K)))
    have hd : Qf (fun u ↦ fderiv K f (p.1, u) (1, 0)) k p.2 := by
      simpa only [Function.comp_def, id_eq, k, map_zero, add_zero] using h
    apply hd.congr_of_eventuallyEq
    have acP : ∀ᶠ u in 𝓝 p.2, Qs K 2 f (p.1, u) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually iJ
    filter_upwards [acP] with u hu
    exact ((hu.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun s : K ↦ (s, u)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 u))).deriv
  · have h := (hfd.hasFDerivAt.comp_hasDerivAt (f := fun s : K ↦ (s, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).clm_apply
        (hasDerivAt_const p.1 ((0 : K), (1 : K)))
    have hsym := (hf.isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField])) (1, 0) (0, 1)
    have hd : Qf (fun s ↦ fderiv K f (s, p.2) (0, 1)) k p.1 := by
      simpa only [Function.comp_def, id_eq, k, map_zero, add_zero, hsym] using h
    apply hd.congr_of_eventuallyEq
    have acP : ∀ᶠ s in 𝓝 p.1, Qs K 2 f (s, p.2) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually iJ
    filter_upwards [acP] with s hs
    exact ((hs.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun u : K ↦ (s, u)) p.2
      ((hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2))).deriv
end
section
set_option autoImplicit true
open MeasureTheory Set
open scoped ContDiff
namespace Poincare.Analysis
theorem aeL3
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Qk F]
    {f : E → F} {x y : E} {n : ℕ} {C : ℝ}
    (hf : ∀ (t : ℝ) (_ht : t ∈ Icc 0 1),
      Qs ℝ (n + 1) f (x + t • y))
    (hflat : ∀ k, 1 ≤ k → k ≤ n →
      iteratedFDeriv ℝ k f x (fun _ : Fin k => y) = 0)
    (hbound : ∀ (t : ℝ) (_ht : t ∈ Icc 0 1),
      ‖iteratedFDeriv ℝ (n + 1) f (x + t • y)
        (fun _ : Fin (n + 1) => y)‖ ≤ C) :
    ‖f (x + y) - f x‖ ≤ C / (Nat.factorial n : ℝ) := by
  have aeL4 : ∀ N : ℕ, (∀ k, 1 ≤ k → k ≤ N →
      iteratedFDeriv ℝ k f x (fun _ : Fin k => y) = 0) →
      (∑ k ∈ Finset.range (N + 1),
        (Nat.factorial k : ℝ)⁻¹ •
          (iteratedFDeriv ℝ k f x (fun _ : Fin k => y))) = f x := by
    intro N hN
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [ih (fun k hk hkn => hN k hk (by omega))]
      have hz := hN (n + 1) (by omega) (by omega)
      simp [hz]
  have hsum := aeL4 n hflat
  have aeL5 := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := y) (n := n) hf
  rw [aeL5, hsum]
  rw [add_sub_cancel_left]
  rw [norm_smul]
  have hInt : ‖∫ t in (0 : ℝ)..1,
      (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (x + t • y))
        (fun _ : Fin (n + 1) => y)‖ ≤ C := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun t : ℝ => (1 - t) ^ n •
        (iteratedFDeriv ℝ (n + 1) f (x + t • y))
          (fun _ : Fin (n + 1) => y))
      (by
        intro t ht
        rw [uIoc_of_le (by norm_num)] at ht
        rw [norm_smul]
        rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
        have hp : (1 - t) ^ n ≤ (1 : ℝ) := by
          exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        calc
          (1 - t) ^ n * ‖(iteratedFDeriv ℝ (n + 1) f (x + t • y))
              (fun _ : Fin (n + 1) => y)‖ ≤
              1 * ‖(iteratedFDeriv ℝ (n + 1) f (x + t • y))
                (fun _ : Fin (n + 1) => y)‖ :=
            mul_le_mul_of_nonneg_right hp (norm_nonneg _)
          _ ≤ C := by simpa using hbound t ⟨ht.1.le, ht.2⟩)
    simpa using hI
  have hn : 0 ≤ (Nat.factorial n : ℝ)⁻¹ := by positivity
  calc
    ‖(Nat.factorial n : ℝ)⁻¹‖ * ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (x + t • y))
          (fun _ : Fin (n + 1) => y)‖ =
        (Nat.factorial n : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • (iteratedFDeriv ℝ (n + 1) f (x + t • y))
          (fun _ : Fin (n + 1) => y)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
    _ ≤ (Nat.factorial n : ℝ)⁻¹ * C :=
      mul_le_mul_of_nonneg_left hInt hn
    _ = C / (Nat.factorial n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
theorem aeL6
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] {n : ℕ}
    {D : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) F}
    {v : E} {C : ℝ} (hD : ‖D‖ ≤ C) :
    ‖D (fun _ : Fin (n + 1) => v)‖ ≤ C * ‖v‖ ^ (n + 1) := by
  calc
    ‖D (fun _ : Fin (n + 1) => v)‖ ≤ ‖D‖ * ∏ _ : Fin (n + 1), ‖v‖ := D.le_opNorm _
    _ ≤ C * ‖v‖ ^ (n + 1) := by
      rw [Finset.prod_const, Finset.card_fin]
      gcongr
theorem aeL7
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Qk F]
    {f : E → F} {x y : E} {n : ℕ} {C : ℝ}
    (hf : ∀ (t : ℝ) (_ht : t ∈ Icc 0 1),
      Qs ℝ (n + 1) f (x + t • y))
    (hflat : ∀ k, 1 ≤ k → k ≤ n →
      iteratedFDeriv ℝ k f x (fun _ : Fin k => y) = 0)
    (hbound : ∀ (t : ℝ) (_ht : t ∈ Icc 0 1),
      ‖iteratedFDeriv ℝ (n + 1) f (x + t • y)‖ ≤ C) :
    ‖f (x + y) - f x‖ ≤ C * ‖y‖ ^ (n + 1) / (Nat.factorial n : ℝ) := by
  apply aeL3 hf hflat
  intro t ht
  exact aeL6 (hbound t ht)
theorem aeL8
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [Qk F]
    {s t : Set E} {f : E → F} {n : ℕ} {C : ℝ}
    (hs : Convex ℝ s) (hC : 0 ≤ C)
    (hts : t ⊆ s)
    (hf : ∀ z ∈ s, Qs ℝ (n + 1) f z)
    (hflat : ∀ z ∈ t, ∀ k, 1 ≤ k → k ≤ n →
      iteratedFDeriv ℝ k f z = 0)
    (hbound : ∀ z ∈ s, ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤ C) :
    HolderOnWith (⟨C / (Nat.factorial n : ℝ), by positivity⟩ : NNReal)
      (⟨(n + 1 : ℕ), by positivity⟩ : NNReal) f t := by
  let K : NNReal := ⟨C / (Nat.factorial n : ℝ), by positivity⟩
  let q : NNReal := ⟨(n + 1 : ℕ), by positivity⟩
  change HolderOnWith K q f t
  intro x hx y hy
  rw [edist_dist, edist_dist]
  rw [dist_eq_norm]
  rw [ENNReal.coe_nnreal_eq]
  change ENNReal.ofReal ‖f x - f y‖ ≤
    ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (dist x y) ^ (q : ℝ)
  have hK : (K : ℝ) = C / (Nat.factorial n : ℝ) := by rfl
  have hq : (q : ℝ) = (n + 1 : ℕ) := by rfl
  rw [hK, hq]
  rw [ENNReal.ofReal_rpow_of_nonneg (dist_nonneg) (by positivity)]
  rw [← ENNReal.ofReal_mul (div_nonneg hC (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_sub_rev]
  rw [dist_eq_norm]
  have hr := aeL7
    (f := f) (x := x) (y := y - x) (n := n) (C := C)
    (by
      intro t ht
      exact hf _ (hs.add_smul_sub_mem (hts hx) (hts hy) ht))
    (by
      intro k hk hkn
      simpa using congr_arg (fun D => D (fun _ : Fin k => y - x))
        (hflat x hx k hk hkn))
    (by
      intro t ht
      exact hbound _ (hs.add_smul_sub_mem (hts hx) (hts hy) ht))
  have hxy : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
  rw [hxy] at hr
  rw [Real.rpow_natCast]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using hr
variable {m n : ℕ}
variable [Qg (Qe ℝ (Fin m))]
  [Ql (Qe ℝ (Fin m))]
  [Qg (Qe ℝ (Fin n))]
  [Ql (Qe ℝ (Fin n))]
theorem sqv
    {α : Type*} [AddGroup α] [Qd α] [Qg α]
    {A : Set α} (μ : Measure α) [μ.IsAddHaarMeasure]
    (hA : μ A = 0) : Dense Aᶜ := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra h
  have hsub : U ⊆ A := by
    intro x hx
    by_contra hxA
    exact h ⟨x, hx, hxA⟩
  have b5p : μ U = 0 := measure_mono_null hsub hA
  exact (hU.measure_pos μ hne).ne' (by simpa [b5p])
end Poincare.Analysis
end
section
open Set MeasureTheory Filter
open scoped Topology
namespace Poincare.Analysis
theorem oHg {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hf : Ja ℝ f U) :
    volume (f '' {x ∈ U | deriv f x = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) volume
  · intro x hx
    have hd := ((hf x hx.1).differentiableAt (hU.mem_nhds hx.1)).hasDerivAt
    rw [hx.2] at hd
    simpa using hd.hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    simp
theorem aeL1
    {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hf : ∀ i, Ja ℝ (f i) (U i))
    (s : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧
      ∀ i x, x ∈ U i → f i x = c → deriv (f i) x ≠ 0 := by
  classical
  let C (i : ι) : Set ℝ := (f i) '' {x ∈ U i | deriv (f i) x = 0}
  have hC : ∀ i, volume (C i) = 0 := fun i =>
    oHg (hU i) (hf i)
  have aag : volume ((⋃ i, C i) ∪ (↑s : Set ℝ)) = 0 :=
    measure_union_null (measure_iUnion_null hC) (s.finite_toSet.measure_zero volume)
  have hnot : ¬ Ioo a b ⊆ (⋃ i, C i) ∪ (↑s : Set ℝ) := by
    intro hsub
    exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
      (measure_mono_null hsub aag)
  obtain ⟨c, hc, hbad⟩ := Set.not_subset.mp hnot
  refine ⟨c, hc, fun hcs => hbad (Or.inr hcs), ?_⟩
  intro i x hx hfx hzero
  exact hbad (Or.inl (mem_iUnion.mpr ⟨i, x, ⟨hx, hzero⟩, hfx⟩))
theorem aeL2 {f : ℝ → ℝ} {a b y : ℝ}
    (hf : Qb f (Icc a b))
    (hd : Ja ℝ f (Ioo a b))
    (hleft : f a ≠ y) (hright : f b ≠ y)
    (l7 : ∀ t ∈ Ioo a b, f t = y → deriv f t ≠ 0) :
    {t | t ∈ Icc a b ∧ f t = y}.Finite := by
  let S : Set ℝ := {t | t ∈ Icc a b ∧ f t = y}
  have hclosed : IsClosed S := isClosed_Icc.isClosed_eq hf continuousOn_const
  have hcompact : Qv S := isCompact_Icc.of_isClosed_subset hclosed (fun _ ht => ht.1)
  apply hcompact.finite
  apply isDiscrete_iff_nhdsNE.mpr
  intro t ht
  have ht' : t ∈ Ioo a b := by
    constructor
    · exact lt_of_le_of_ne ht.1.1 (fun h => hleft (h ▸ ht.2))
    · exact lt_of_le_of_ne ht.1.2 (fun h => hright (h ▸ ht.2))
  have hdt := (hd t ht').differentiableAt (isOpen_Ioo.mem_nhds ht')
  apply inf_principal_eq_bot.mpr
  filter_upwards [hdt.hasDerivAt.eventually_ne (c := y) (l7 t ht' ht.2)] with s hs
  exact fun hsS => hs hsS.2
theorem adKO
    {ι : Type*} [Finite ι] (f : ι → ℝ → ℝ) (l r : ι → ℝ)
    (hf : ∀ i, Qb (f i) (Icc (l i) (r i)))
    (hd : ∀ i, Ja ℝ (f i) (Ioo (l i) (r i)))
    (s : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, c ∉ s ∧ ∀ i,
      f i (l i) ≠ c ∧ f i (r i) ≠ c ∧
      {t | t ∈ Icc (l i) (r i) ∧ f i t = c}.Finite ∧
      ∀ t ∈ Ioo (l i) (r i), f i t = c → deriv (f i) t ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  let forbidden := s ∪ (Finset.univ.image (fun i => f i (l i)) ∪
    Finset.univ.image (fun i => f i (r i)))
  obtain ⟨c, hc, kO, l7⟩ := aeL1
    f (fun i => Ioo (l i) (r i)) (fun _ => isOpen_Ioo) hd forbidden hab
  have hleft (i : ι) : f i (l i) ≠ c := by
    intro h
    apply kO
    have hmem : f i (l i) ∈ forbidden := by simp [forbidden]
    exact h ▸ hmem
  have hright (i : ι) : f i (r i) ≠ c := by
    intro h
    apply kO
    have hmem : f i (r i) ∈ forbidden := by simp [forbidden]
    exact h ▸ hmem
  refine ⟨c, hc, fun hcs => kO (Finset.mem_union_left _ hcs), fun i =>
    ⟨hleft i, hright i, ?_, l7 i⟩⟩
  exact aeL2 (hf i) (hd i) (hleft i) (hright i) (l7 i)
end Poincare.Analysis
end
section
open scoped ContDiff Topology Pointwise
open Set
namespace Poincare.Analysis
theorem bPq
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    (f : ℝ × E → F) {t : ℝ} {x : E}
    (hf : Qs ℝ ∞ f (t, x)) (r : ℕ)
    (v : Fin r → E) :
    iteratedFDeriv ℝ r (fun y => f (t, y)) x v =
      iteratedFDeriv ℝ r f (t, x) (fun i => (0, v i)) := by
  let a : ℝ × E := (t, 0)
  let ι : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  have hr_le : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    change (↑(r : ℕ∞) : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω)
    exact WithTop.coe_le_coe.mpr le_top
  have hr_ne : (r : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by
    change (↑(r : ℕ∞) : ℕ∞ω) ≠ (↑(⊤ : ℕ∞) : ℕ∞ω)
    intro h
    have h' : (r : ℕ∞) = (⊤ : ℕ∞) := WithTop.coe_inj.mp h
    exact WithTop.coe_ne_top h'
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := (r : ℕ∞ω)) hr_le (by
    intro hr
    exact (hr_ne hr).elim)
  obtain ⟨s, hsu, hsopen, hxs⟩ := mem_nhds_iff.mp hu
  let s' : Set (ℝ × E) := (fun z : ℝ × E => a + z) ⁻¹' s
  have si1 : IsOpen s' := hsopen.preimage (continuous_const.add continuous_id)
  have hshift : Qm ℝ (r : ℕ∞ω) (fun z : ℝ × E => f (a + z)) s' := by
    apply hfu.comp
    · exact (contDiff_const.add contDiff_id).contDiffOn
    · intro z hz
      change a + z ∈ s at hz
      exact hsu hz
  have si2 : IsOpen (ι ⁻¹' s') := si1.preimage ι.continuous
  have hιx : ι x ∈ s' := by
    change a + (0, x) ∈ s
    simpa [a] using hxs
  have hcomp := ι.iteratedFDerivWithin_comp_right hshift si1.uniqueDiffOn
    si2.uniqueDiffOn hιx (i := r) (by simp)
  have hset : a +ᵥ s' = s := by
    ext y
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    simp [s']
  have hleft := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
    (f := (fun z : E => f (a + ι z))) (s := ι ⁻¹' s') r si2 hιx
  have hright := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) (f := f)
    (s := s') r a (ι x)
  calc
    iteratedFDeriv ℝ r (fun y => f (t, y)) x v =
        iteratedFDerivWithin ℝ r ((fun z : ℝ × E => f (a + z)) ∘ ι)
          (ι ⁻¹' s') x v := by
      change iteratedFDeriv ℝ r (fun y => f (t, y)) x v =
        (iteratedFDerivWithin ℝ r (fun z : E => f (a + ι z))
          (ι ⁻¹' s') x) v
      rw [hleft]
      simp [a, ι]
    _ = ((iteratedFDerivWithin ℝ r (fun z : ℝ × E => f (a + z))
          s' (ι x)).compContinuousLinearMap (fun _ => ι)) v := by
      rw [hcomp]
    _ = iteratedFDeriv ℝ r f (t, x) (fun i => (0, v i)) := by
      rw [hright, hset]
      have hax : a + ι x = (t, x) := by simp [a, ι]
      rw [hax]
      rw [iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) r hsopen hxs]
      simp [ι]
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace Poincare.Analysis.crZ
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Ql E]
omit [FiniteDimensional ℝ E] [Qg E] [Ql E] in
private theorem aeLJ {f : E → ℝ} {K : ℝ≥0}
    (hf : Qt K f) (z v : E) {C : ℝ}
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      Qj ℝ f (z + t • v) ∧ ‖fderiv ℝ f (z + t • v)‖ ≤ C) :
    |f (z + v) - f z| ≤ C * ‖v‖ := by
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  let F : ℝ → ℝ := fun t => f (z + t • v)
  have hF : Qt (K * (0 + ‖L‖₊)) F :=
    hf.comp ((LipschitzWith.const z).add L.lipschitz)
  have hAC := hF.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0) (b := 1)
  have hbound : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      |deriv F t| ≤ C * ‖v‖ := by
    filter_upwards [hderiv] with t ht
    have abf : Qf (fun t : ℝ => z + t • v) v t := by
      simpa [L] using L.hasDerivAt.const_add z
    have hd := ht.1.hasFDerivAt.comp_hasDerivAt t abf
    rw [show deriv F t = fderiv ℝ f (z + t • v) v from hd.deriv]
    exact (fderiv ℝ f (z + t • v)).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v))
  calc
    |f (z + v) - f z| = |∫ t in (0 : ℝ)..1, deriv F t| := by
      rw [hAC.integral_deriv_eq_sub]
      simp [F]
    _ ≤ ∫ t in (0 : ℝ)..1, |deriv F t| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _t in (0 : ℝ)..1, C * ‖v‖ :=
      intervalIntegral.integral_mono_ae_restrict (by norm_num)
        hAC.intervalIntegrable_deriv.abs intervalIntegrable_const hbound
    _ = C * ‖v‖ := by simp
theorem aeLK
    (μ : Measure E) [μ.IsAddHaarMeasure] {U G : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hG : MeasurableSet G)
    (kL : ∀ᵐ x ∂μ, x ∈ U → x ∈ G)
    {f : E → ℝ} {K C : ℝ≥0} (hf : Qt K f)
    (hderiv : ∀ x ∈ U ∩ G, Qj ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    Qw C f U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let v := y - x
  let L : ℝ →L[ℝ] E := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have b4q : ∀ᵐ z ∂μ, z ∈ Uᶜ ∪ G := by
    filter_upwards [kL] with z hz
    by_cases hzU : z ∈ U
    · exact Or.inr (hz hzU)
    · exact Or.inl hzU
  have w8 : ∀ᵐ z ∂μ, ∀ᵐ t ∂volume, z + t • v ∈ Uᶜ ∪ G :=
    (ae_ae_add_linearMap_mem_iff L.toLinearMap volume μ
      (hU.measurableSet.compl.union hG)).mpr b4q
  have acW : (fun t : ℝ => x + t • v) '' Icc 0 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hconv.add_smul_sub_mem hx hy ht
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc.image (by fun_prop : Continuous (fun t : ℝ => x + t • v))).exists_thickening_subset_open hU acW
  have iJ : ∀ z, dist z x < δ → (∀ᵐ (t : ℝ) ∂volume, z + t • v ∈ Uᶜ ∪ G) →
      |f (z + v) - f z| ≤ (C : ℝ) * ‖v‖ := by
    intro z hz adX
    apply aeLJ hf z v
    filter_upwards [ae_restrict_of_ae adX, ae_restrict_mem measurableSet_Icc] with t ht htI
    have htU : z + t • v ∈ U := by
      apply hδU
      apply Metric.mem_thickening_iff.mpr
      refine ⟨x + t • v, ⟨t, htI, rfl⟩, ?_⟩
      simpa only [dist_add_right] using hz
    exact hderiv _ ⟨htU, ht.resolve_left (not_not.mpr htU)⟩
  have hclosed : IsClosed {z : E | |f (z + v) - f z| ≤ (C : ℝ) * ‖v‖} :=
    isClosed_le ((hf.continuous.comp (continuous_id.add continuous_const)).sub
      hf.continuous).abs continuous_const
  have bty : x ∈ {z : E | |f (z + v) - f z| ≤ (C : ℝ) * ‖v‖} := by
    apply hclosed.closure_subset
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hz, hzx⟩ := (μ.dense_of_ae w8).exists_dist_lt x (lt_min hδ hε)
    refine ⟨z, iJ z ?_ hz, hzx.trans_le (min_le_right _ _)⟩
    exact (dist_comm z x).trans_lt (hzx.trans_le (min_le_left _ _))
  simpa [v, Real.dist_eq, dist_eq_norm, abs_sub_comm, norm_sub_rev] using bty
theorem yAi
    (μ : Measure E) [μ.IsAddHaarMeasure] {U G : Set E}
    (hU : IsOpen U) (hconv : Convex ℝ U) (hG : MeasurableSet G)
    (kL : ∀ᵐ x ∂μ, x ∈ U → x ∈ G)
    {f : E → ℝ} {K C : ℝ≥0} (hf : Qw K f U)
    (hderiv : ∀ x ∈ U ∩ G, Qj ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    Qw C f U := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hbound : Qw C F U :=
    aeLK μ hU hconv hG kL hF (by
      intro x hx
      have hlocal : f =ᶠ[𝓝 x] F :=
        heq.eventuallyEq_of_mem (hU.mem_nhds hx.1)
      obtain ⟨hd, hb⟩ := hderiv x hx
      exact ⟨hd.congr_of_eventuallyEq hlocal.symm, hlocal.fderiv_eq (𝕜 := ℝ) ▸ hb⟩)
  intro x hx y hy
  rw [heq hx, heq hy]
  exact hbound hx hy
end Poincare.Analysis.crZ
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace Poincare.Analysis.crZ
private theorem aeLF {K : Set ℝ} {l r : ℝ}
    (hK : Qv K) (hKr : K ⊆ Ioo l r) (hlr : l < r) :
    ∃ c d : ℝ, l < c ∧ c ≤ d ∧ d < r ∧ K ⊆ Ioo c d := by
  let K' := insert ((l + r) / 2) K
  have hc : Qv K' := hK.insert _
  have hn : K'.Nonempty := ⟨(l + r) / 2, by simp [K']⟩
  have hs : K' ⊆ Ioo l r := by
    intro x hx
    rcases hx with rfl | hx
    · constructor <;> linarith
    · exact hKr hx
  obtain ⟨a, ha⟩ := hc.exists_isLeast hn
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hn
  obtain ⟨c, hlc, hca⟩ := exists_between (hs ha.1).1
  obtain ⟨d, hbd, hdr⟩ := exists_between (hs hb.1).2
  refine ⟨c, d, hlc, le_of_lt (hca.trans_le (ha.2 hb.1) |>.trans hbd), hdr, ?_⟩
  intro x hx
  exact ⟨hca.trans_le (ha.2 (mem_insert_of_mem _ hx)),
    (hb.2 (mem_insert_of_mem _ hx)).trans_lt hbd⟩
theorem aeLG {φ : ℝ → ℝ} {l r : ℝ}
    (hφ : Qh ℝ ∞ φ) (hc : Qi φ)
    (hs : tsupport φ ⊆ Ioo l r) (hz : ∫ x, φ x = 0) (hlr : l < r) :
    ∃ η : ℝ → ℝ, Qh ℝ ∞ η ∧ Qi η ∧
      tsupport η ⊆ Ioo l r ∧ ∀ x, deriv η x = φ x := by
  obtain ⟨c, d, hlc, hcd, hdr, hsd⟩ := aeLF hc.isCompact hs hlr
  let η : ℝ → ℝ := fun x => ∫ t in c..x, φ t
  have hder (x : ℝ) : Qf η (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.continuous.intervalIntegrable c x)
      hφ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuous.continuousAt
  have hη : Qh ℝ ∞ η := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hder x).differentiableAt, ?_⟩
    rw [show deriv η = φ by funext x; exact (hder x).deriv]
    exact hφ
  have hsupport : Function.support η ⊆ Icc c d := by
    intro x hx
    by_contra hx'
    have hne : η x ≠ 0 := hx
    have hout : x < c ∨ d < x := by simpa only [mem_Icc, not_and_or, not_le] using hx'
    rcases hout with hxc | hdx
    · apply hne
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with t ht
      apply image_eq_zero_of_notMem_tsupport
      intro ht'
      have ht0 : t ≤ c := by
        rw [uIoc_of_ge hxc.le] at ht
        exact ht.2
      exact (not_lt_of_ge ht0) (hsd ht').1
    · apply hne
      change (∫ t in c..x, φ t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hz]
      exact fun t ht => ⟨(hsd (subset_tsupport φ ht)).1,
        (hsd (subset_tsupport φ ht)).2.le.trans hdx.le⟩
  have hts : tsupport η ⊆ Icc c d := closure_minimal hsupport isClosed_Icc
  refine ⟨η, hη, HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport,
    hts.trans ?_, fun x => (hder x).deriv⟩
  exact fun x hx => ⟨hlc.trans_le hx.1, hx.2.trans_lt hdr⟩
private theorem aeLH {l r : ℝ} (hlr : l < r) :
    ∃ ψ : ℝ → ℝ, Qh ℝ ∞ ψ ∧ Qi ψ ∧
      tsupport ψ ⊆ Ioo l r ∧ (∫ x, ψ x) = 1 := by
  let b : Jc ((l + r) / 2) :=
    { rIn := (r - l) / 8
      rOut := (r - l) / 4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro x hx
  have hx' := Metric.mem_closedBall.mp hx
  rw [Real.dist_eq] at hx'
  have hh := abs_le.mp hx'
  dsimp [b] at hh
  constructor <;> linarith
private theorem buY {C φ : ℝ → ℝ} {l r : ℝ}
    (hC : Qb C (Ioo l r)) (hφ : Qp φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ Ioo l r) :
    Integrable (fun x => φ x * C x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
  exact (hφ.continuousOn.mul hC).continuous_of_tsupport_subset isOpen_Ioo
    (tsupport_mul_subset_left.trans hs)
theorem sjf {C : ℝ → ℝ} {l r : ℝ}
    (hlr : l < r) (hC : Qb C (Ioo l r))
    (aaj : ∀ η : ℝ → ℝ, Qh ℝ ∞ η → Qi η →
      tsupport η ⊆ Ioo l r → (∫ x, deriv η x * C x) = 0) :
    ∃ c : ℝ, EqOn C (fun _ => c) (Ioo l r) := by
  obtain ⟨ψ, hψ, hψc, hψs, hψi⟩ := aeLH hlr
  let c : ℝ := ∫ x, ψ x * C x
  have af3 (φ : ℝ → ℝ) (hφ : Qh ℝ ∞ φ) (hφc : Qi φ)
      (hφs : tsupport φ ⊆ Ioo l r) : (∫ x, φ x * (C x - c)) = 0 := by
    let q : ℝ → ℝ := fun x => φ x - (∫ t, φ t) * ψ x
    have hq : Qh ℝ ∞ q := hφ.sub (contDiff_const.mul hψ)
    have hqc : Qi q := hφc.sub hψc.mul_left
    have hqs : tsupport q ⊆ Ioo l r :=
      (tsupport_sub _ _).trans (union_subset hφs (tsupport_mul_subset_right.trans hψs))
    have hφi := hφ.continuous.integrable_of_hasCompactSupport hφc (μ := volume)
    have aeLI := hψ.continuous.integrable_of_hasCompactSupport hψc (μ := volume)
    have hqi : (∫ x, q x) = 0 := by
      rw [show q = fun x => φ x - (∫ t, φ t) * ψ x from rfl,
        integral_sub hφi (aeLI.const_mul _), integral_const_mul, hψi, mul_one, sub_self]
    obtain ⟨η, hη, hηc, hηs, hdη⟩ := aeLG hq hqc hqs hqi hlr
    have hid := aaj η hη hηc hηs
    simp_rw [hdη, q, sub_mul, mul_assoc] at hid
    rw [integral_sub (buY hC hφ.continuous hφc hφs)
      ((buY hC hψ.continuous hψc hψs).const_mul _),
      integral_const_mul] at hid
    simp_rw [mul_sub]
    rw [integral_sub (buY hC hφ.continuous hφc hφs) (hφi.mul_const _),
      integral_mul_const]
    exact hid
  have hcont : Qb (fun x => C x - c) (Ioo l r) := hC.sub continuousOn_const
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := volume) (hcont.locallyIntegrableOn measurableSet_Ioo)
    (fun φ hφ hφc hφs => by simpa only [smul_eq_mul] using af3 φ hφ hφc hφs)
  have hzero : EqOn (fun x => C x - c) (fun _ => 0) (Ioo l r) :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae)
      isOpen_Ioo hcont continuousOn_const
  exact ⟨c, fun x hx => sub_eq_zero.mp (hzero hx)⟩
theorem tzk {A B : ℝ → ℝ} {l r a b : ℝ}
    (hA : Qb A (Ioo l r)) (hB : Qb B (Ioo l r))
    (aaj : ∀ η : ℝ → ℝ, Qh ℝ ∞ η → Qi η →
      tsupport η ⊆ Ioo l r →
      (∫ x, η x * A x) = -(∫ x, deriv η x * B x))
    (ha : a ∈ Ioo l r) (hb : b ∈ Ioo l r) :
    (∫ x in a..b, A x) = B b - B a := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, A t
  have ceH (x : ℝ) (hx : x ∈ Ioo l r) : Qf F (A x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hA.mono (ordConnected_Ioo.uIcc_subset ha hx)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hA x hx)
      (hA.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hF : Qb F (Ioo l r) :=
    fun x hx => (ceH x hx).continuousAt.continuousWithinAt
  have h6c (η : ℝ → ℝ) (hη : Qh ℝ ∞ η) (hηc : Qi η)
      (hηs : tsupport η ⊆ Ioo l r) :
      (∫ x, η x * A x) = -(∫ x, deriv η x * F x) := by
    apply integral_mul_deriv_eq_deriv_mul_of_integrable
    · intro x _
      exact (hη.differentiable (by simp) x).hasDerivAt
    · intro x hx
      exact ceH x (hηs hx)
    · exact buY hA hη.continuous hηc hηs
    · exact buY hF (hη.continuous_deriv (by simp)) hηc.deriv
        (tsupport_deriv_subset.trans hηs)
    · exact buY hF hη.continuous hηc hηs
  have hzero (η : ℝ → ℝ) (hη : Qh ℝ ∞ η) (hηc : Qi η)
      (hηs : tsupport η ⊆ Ioo l r) :
      (∫ x, deriv η x * (B x - F x)) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub
      (buY hB (hη.continuous_deriv (by simp)) hηc.deriv
        (tsupport_deriv_subset.trans hηs))
      (buY hF (hη.continuous_deriv (by simp)) hηc.deriv
        (tsupport_deriv_subset.trans hηs))]
    linarith [aaj η hη hηc hηs, h6c η hη hηc hηs]
  obtain ⟨c, hc⟩ := sjf
    (ha.1.trans ha.2) (hB.sub hF) hzero
  have hca := hc ha
  have hcb := hc hb
  have hFa : F a = 0 := by simp [F]
  change B a - F a = c at hca
  change B b - (∫ x in a..b, A x) = c at hcb
  rw [hFa] at hca
  linarith
theorem ty9 {A B : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hA : Qb A (Icc a b)) (hB : Qb B (Icc a b))
    (aaj : ∀ η : ℝ → ℝ, Qh ℝ ∞ η → Qi η →
      tsupport η ⊆ Ioo a b →
      (∫ x, η x * A x) = -(∫ x, deriv η x * B x)) :
    (∫ x in a..b, A x) = B b - B a := by
  let F : ℝ → ℝ := fun x => ∫ t in a..x, A t
  have hA' : ContinuousOn A (Set.uIcc a b) := by simpa only [uIcc_of_le hab.le] using hA
  have hF : Qb F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hA'.intervalIntegrable
        (left_mem_uIcc : a ∈ Set.uIcc a b)
  have ceH (x : ℝ) (hx : x ∈ Ioo a b) : Qf F (A x) x := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      exact hA.mono (ordConnected_Icc.uIcc_subset (left_mem_Icc.2 hab.le)
        (Ioo_subset_Icc_self hx))
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (hA.mono Ioo_subset_Icc_self) x hx
    · exact (hA.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds hx)
  have hC : Qb (fun x => B x - F x) (Ioo a b) :=
    (hB.mono Ioo_subset_Icc_self).sub (hF.mono Ioo_subset_Icc_self)
  have hzero (η : ℝ → ℝ) (hη : Qh ℝ ∞ η) (hηc : Qi η)
      (hηs : tsupport η ⊆ Ioo a b) :
      (∫ x, deriv η x * (B x - F x)) = 0 := by
    have h6c : (∫ x, η x * A x) = -(∫ x, deriv η x * F x) := by
      apply integral_mul_deriv_eq_deriv_mul_of_integrable
      · intro x _
        exact (hη.differentiable (by simp) x).hasDerivAt
      · intro x hx
        exact ceH x (hηs hx)
      · exact buY (hA.mono Ioo_subset_Icc_self) hη.continuous hηc hηs
      · exact buY (hF.mono Ioo_subset_Icc_self)
          (hη.continuous_deriv (by simp)) hηc.deriv
          (tsupport_deriv_subset.trans hηs)
      · exact buY (hF.mono Ioo_subset_Icc_self) hη.continuous hηc hηs
    simp_rw [mul_sub]
    rw [integral_sub
      (buY (hB.mono Ioo_subset_Icc_self) (hη.continuous_deriv (by simp)) hηc.deriv
        (tsupport_deriv_subset.trans hηs))
      (buY (hF.mono Ioo_subset_Icc_self) (hη.continuous_deriv (by simp)) hηc.deriv
        (tsupport_deriv_subset.trans hηs))]
    linarith [aaj η hη hηc hηs, h6c]
  obtain ⟨c, hc⟩ := sjf hab hC hzero
  have hcc : EqOn (fun x => B x - F x) (fun _ => c) (Icc a b) :=
    hc.of_subset_closure (hB.sub hF) continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  have hca := hcc (left_mem_Icc.2 hab.le)
  have hcb := hcc (right_mem_Icc.2 hab.le)
  have hFa : F a = 0 := by simp [F]
  change B a - F a = c at hca
  change B b - (∫ x in a..b, A x) = c at hcb
  rw [hFa] at hca
  linarith
end Poincare.Analysis.crZ
end
section
set_option autoImplicit true
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology NNReal
namespace Poincare.Analysis.crZ
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Ql E]
theorem fHg
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} {C : ℝ≥0} (hf : Qw C f U) :
    ∀ᵐ x ∂μ, x ∈ U → Qj ℝ f x := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  filter_upwards [hF.ae_differentiableAt (μ := μ)] with x hx hxU
  exact hx.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hU.mem_nhds hxU))
theorem nz1
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    {f w : E → ℝ} {C : ℝ≥0} (hf : Qw C f U)
    (hw : Qh ℝ ∞ w) (hwc : Qi w)
    (hwU : tsupport w ⊆ U) (v : E) :
    Integrable (fun x => fderiv ℝ f x v * w x) μ ∧
    Integrable (fun x => f x * fderiv ℝ w x v) μ ∧
    (∫ x, f x * fderiv ℝ w x v ∂μ) =
      -∫ x, fderiv ℝ f x v * w x ∂μ := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hderiv : ∀ x ∈ U, fderiv ℝ f x = fderiv ℝ F x := by
    intro x hx
    exact (heq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq
  have hpair : (fun x => fderiv ℝ f x v * w x) =ᵐ[μ]
      (fun x => lineDeriv ℝ F x v * w x) := by
    filter_upwards [hF.ae_differentiableAt (μ := μ)] with x hx
    by_cases hxw : x ∈ tsupport w
    · rw [hderiv x (hwU hxw), hx.lineDeriv_eq_fderiv]
    · simp [image_eq_zero_of_notMem_tsupport hxw]
  have hwp : (fun x => f x * fderiv ℝ w x v) =
      (fun x => F x * fderiv ℝ w x v) := by
    funext x
    by_cases hxw : x ∈ tsupport w
    · rw [heq (hwU hxw)]
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hx => hxw (tsupport_fderiv_apply_subset ℝ v hx)), mul_zero, mul_zero]
  have hdw : Qh ℝ ∞ (fun x => fderiv ℝ w x v) :=
    (hw.fderiv_right (by simp)).clm_apply contDiff_const
  have hwi := hw.continuous.integrable_of_hasCompactSupport (μ := μ) hwc
  have aeLL : Integrable (fun x => lineDeriv ℝ F x v * w x) μ :=
    hwi.mul_of_top_right (hF.memLp_lineDeriv _)
  have aeLM : Integrable (fun x => F x * fderiv ℝ w x v) μ :=
    (hF.continuous.mul hdw.continuous).integrable_of_hasCompactSupport
      (hwc.fderiv_apply ℝ v).mul_left
  refine ⟨aeLL.congr hpair.symm, hwp ▸ aeLM, ?_⟩
  obtain ⟨D, hD⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hwc hw (by simp)
  have b96 := hF.integral_lineDeriv_mul_eq (μ := μ) hD hwc v
  simp_rw [(hw.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
    map_neg, neg_mul, integral_neg] at b96
  rw [hwp, integral_congr_ae hpair]
  simpa only [mul_comm, neg_neg] using congrArg Neg.neg b96.symm
theorem kVt
    (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} {C : ℝ≥0} (hf : Qw C f U)
    {ι : Type*} [Fintype ι] (v : ι → E) (w : ι → E → ℝ)
    (hw : ∀ i, Qh ℝ ∞ (w i)) (hwc : ∀ i, Qi (w i))
    (hwU : ∀ i, tsupport (w i) ⊆ U) :
    Integrable (fun x => ∑ i, fderiv ℝ f x (v i) * w i x) μ ∧
    Integrable (fun x => f x * ∑ i, fderiv ℝ (w i) x (v i)) μ ∧
    (∫ x, f x * ∑ i, fderiv ℝ (w i) x (v i) ∂μ) =
      -∫ x, ∑ i, fderiv ℝ f x (v i) * w i x ∂μ := by
  classical
  have hscalar i := nz1 μ hU hf (hw i) (hwc i) (hwU i) (v i)
  simp_rw [Finset.mul_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => (hscalar i).1),
    integrable_finsetSum _ (fun i _ => (hscalar i).2.1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hscalar i).2.1),
    integral_finsetSum _ (fun i _ => (hscalar i).1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hscalar i).2.2
end Poincare.Analysis.crZ
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Asymptotics
open scoped Topology ContDiff InnerProductSpace
namespace Poincare.Analysis
variable {E H : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa H]
  [Qr ℝ H] [Qk H]
omit [FiniteDimensional ℝ E] in
private theorem aeKY {f : E → H} {x : E}
    (hf : ∀ v : H, Qj ℝ (fun y => inner ℝ (f y) v) x)
    (w : E) :
    ∃ z : H, ∀ v : H,
      inner ℝ z v = fderiv ℝ (fun y => inner ℝ (f y) v) x w := by
  let q : ℝ → H →L[ℝ] ℝ := fun t =>
    t⁻¹ • (InnerProductSpace.toDual ℝ H) (f (x + t • w) - f x)
  have hq : Tendsto (fun t v => q t v) (𝓝[≠] (0 : ℝ))
      (𝓝 (fun v => fderiv ℝ (fun y => inner ℝ (f y) v) x w)) := by
    apply tendsto_pi_nhds.mpr
    intro v
    have w8 : Qf (fun t : ℝ => x + t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add x
    have hscalar : Qn (fun y => inner ℝ (f y) v)
        (fderiv ℝ (fun y => inner ℝ (f y) v) x) (x + (0 : ℝ) • w) := by
      simpa using (hf v).hasFDerivAt
    have hd := hscalar.comp_hasDerivAt 0 w8
    simpa [q, Function.comp_def, inner_sub_left] using hd.tendsto_slope_zero
  let L : H →L[ℝ] ℝ := continuousLinearMapOfTendsto q hq
  refine ⟨(InnerProductSpace.toDual ℝ H).symm L, ?_⟩
  intro v
  exact InnerProductSpace.toDual_symm_apply
private theorem aeKZ {f : E → H} {x : E}
    (hf : ∀ v : H, Qj ℝ (fun y => inner ℝ (f y) v) x) :
    ∃ A : E →L[ℝ] H, ∀ w : E, ∀ v : H,
      inner ℝ (A w) v = fderiv ℝ (fun y => inner ℝ (f y) v) x w := by
  choose D hD using aeKY hf
  let L : E →ₗ[ℝ] H :=
    { toFun := D
      map_add' := by
        intro w z
        apply ext_inner_right ℝ
        intro v
        simp [hD, inner_add_left]
      map_smul' := by
        intro c w
        apply ext_inner_right ℝ
        intro v
        simp [hD, inner_smul_left] }
  exact ⟨L.toContinuousLinearMap, hD⟩
private theorem aeK0 {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} (hg : Qm ℝ ∞ g U) {x : E} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall x r ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall x r,
      ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hd : Qm ℝ ∞ (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by simp)
  obtain ⟨C, hC⟩ := (hd.mono hball).exists_lipschitzOnWith
    (by simp) (convex_closedBall x r) (isCompact_closedBall x r)
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro y hy
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  have hxy : ‖y - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  let s := Metric.closedBall x ‖y - x‖
  have hs : s ⊆ Metric.closedBall x r := Metric.closedBall_subset_closedBall hxy
  have hsub : ∀ z ∈ s, Qz
      (fun z => g z - g x - fderiv ℝ g x (z - x))
      (fderiv ℝ g z - fderiv ℝ g x) s z := by
    intro z hz
    have hzU := hball (hs hz)
    have hzD := ((hg z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt
      (by simp) |>.hasFDerivAt
    convert! (hzD.sub_const (g x)).sub
      ((fderiv ℝ g x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)) |>.hasFDerivWithinAt
      using 1
  have hbound : ∀ z ∈ s, ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have eeh : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
    exact (hC.norm_sub_le (hs hz) hx).trans (mul_le_mul_of_nonneg_left eeh C.coe_nonneg)
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (x := x) (y := y) hsub hbound (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [s, Metric.mem_closedBall, dist_eq_norm])
  simpa [pow_two, mul_assoc] using h
private theorem aeK1 {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ∀ v : H, Qm ℝ ∞ (fun y => inner ℝ (f y) v) U)
    {x : E} {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall x r ⊆ U)
    (A : E →L[ℝ] H)
    (hA : ∀ w : E, ∀ v : H,
      inner ℝ (A w) v = fderiv ℝ (fun y => inner ℝ (f y) v) x w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Metric.closedBall x r,
      ‖f y - f x - A (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  let q : Metric.closedBall x r → H →L[ℝ] ℝ := fun y =>
    (‖(y : E) - x‖ ^ 2)⁻¹ •
      (InnerProductSpace.toDual ℝ H) (f y - f x - A ((y : E) - x))
  have hpoint : ∀ v : H, ∃ C : ℝ, ∀ y, ‖q y v‖ ≤ C := by
    intro v
    obtain ⟨C, hC0, hC⟩ := aeK0 hU (hf v) hr hball
    refine ⟨C, ?_⟩
    intro y
    by_cases hy : (y : E) = x
    · simpa [q, hy] using hC0
    have hs : 0 < ‖(y : E) - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
    have hratio := (div_le_iff₀ hs).mpr (hC y y.property)
    simpa [q, inner_sub_left, hA, norm_smul, div_eq_mul_inv, mul_comm] using hratio
  obtain ⟨C, hC⟩ := banach_steinhaus hpoint
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro y hy
  by_cases hxy : y = x
  · simp [hxy]
  have hs : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hratio : ‖f y - f x - A (y - x)‖ / ‖y - x‖ ^ 2 ≤ C := by
    simpa only [q, norm_smul, norm_inv, norm_pow, norm_norm,
      (InnerProductSpace.toDual ℝ H).norm_map, div_eq_mul_inv, mul_comm] using hC ⟨y, hy⟩
  exact ((div_le_iff₀ hs).mp hratio).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
private theorem nIz {U : Set E} (hU : IsOpen U)
    {f : E → H} (hf : ∀ v : H, Qm ℝ ∞ (fun y => inner ℝ (f y) v) U)
    {x : E} (hx : x ∈ U) : Qj ℝ f x := by
  obtain ⟨A, hA⟩ := aeKZ (fun v =>
    ((hf v x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨C, hC0, hC⟩ := aeK1 hU hf hr hball A hA
  refine ⟨A, hasFDerivAt_iff_isLittleO.mpr (isLittleO_iff.mpr ?_)⟩
  intro ε hε
  have hδ : 0 < min r (ε / (C + 1)) := lt_min hr (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hy' : ‖y - x‖ < min r (ε / (C + 1)) := by
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have azk : y ∈ Metric.closedBall x r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using (lt_of_lt_of_le hy' (min_le_left _ _)).le
  have cQ : ‖y - x‖ * (C + 1) < ε :=
    (lt_div_iff₀ (by linarith : 0 < C + 1)).mp (lt_of_lt_of_le hy' (min_le_right _ _))
  have cz5 : C * ‖y - x‖ ≤ ε := by nlinarith [norm_nonneg (y - x)]
  exact (hC y azk).trans (by nlinarith [norm_nonneg (y - x)])
theorem tmH
    {U : Set E} {f : E → H} (hU : IsOpen U)
    (hf : ∀ v : H, Qm ℝ ∞ (fun x => inner ℝ (f x) v) U) :
    Qm ℝ ∞ f U := by
  have hall : ∀ n : ℕ, ∀ F : E → H,
      (∀ v : H, Qm ℝ ∞ (fun x => inner ℝ (F x) v) U) →
      Qm ℝ n F U := by
    intro n
    induction n with
    | zero =>
      intro F hF
      apply contDiffOn_zero.mpr
      exact fun x hx => (nIz hU hF hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro F hF
      have hFd : Ja ℝ F U := fun x hx =>
        (nIz hU hF hx).differentiableWithinAt
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨hFd, by simp, contDiffOn_clm_apply.mpr ?_⟩
      intro w
      apply ih
      intro v
      have hscalar := (hF v).fderiv_of_isOpen hU (by simp : ∞ + 1 ≤ ∞)
      apply (hscalar.clm_apply (contDiffOn_const (c := w))).congr
      intro x hx
      have hd := (nIz hU hF hx).hasFDerivAt.inner ℝ
        (hasFDerivAt_const v x)
      rw [hd.fderiv]
      simp
  exact contDiffOn_infty.mpr (fun n => hall n f hf)
end Poincare.Analysis
end
end
section
set_option autoImplicit true
open Set Filter Asymptotics
open scoped Topology Convex
namespace Poincare
private theorem isLittleO_sub_sub_fderiv
    {α E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    {u : E} {v w : α → E} {l : Filter α}
    (hv : Tendsto v l (𝓝 u)) (hw : Tendsto w l (𝓝 u))
    (s : Set E) (seg : ∀ᶠ q in l, [w q -[ℝ] v q] ⊆ s)
    {f : α → E → F} {f' : α → E → E →L[ℝ] F}
    (hf : ∀ᶠ p in l ×ˢ 𝓝[s] u,
      Qz (f p.1) (f' p.1 p.2) s p.2)
    {φ : E →L[ℝ] F} (hc : Tendsto (Function.uncurry f') (l ×ˢ 𝓝[s] u) (𝓝 φ)) :
    (fun q => f q (v q) - f q (w q) - φ (v q - w q)) =o[l]
      (fun q => v q - w q) := by
  rw [isLittleO_iff]
  intro ε hε
  have hd : ∀ᶠ q in l, ∀ z ∈ [w q -[ℝ] v q],
      Qz (f q) (f' q z) s z :=
    hf.segment_of_prod_nhdsWithin hw hv seg
  have hb : ∀ᶠ q in l, ∀ z ∈ [w q -[ℝ] v q], ‖f' q z - φ‖ < ε := by
    simp_rw [Metric.tendsto_nhds, dist_eq_norm_sub] at hc
    exact (hc ε hε).segment_of_prod_nhdsWithin hw hv seg
  filter_upwards [seg, hd, hb] with q acW hd hb
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hd z hz).mono acW) (fun z hz => (hb z hz).le)
    (convex_segment ..) (left_mem_segment ..) (right_mem_segment ..)
variable {P Q V : Type*} [Qa P] [Qc ℝ P]
  [Qa Q] [Qc ℝ Q]
  [Qa V] [Qc ℝ V]
theorem wle
    {f : P × Q → V} {U : Set P} {T : Set Q} (hT : Convex ℝ T)
    {p : P × Q} (hp : p ∈ U ×ˢ T) {Dx : P →L[ℝ] V}
    {Dt : P × Q → Q →L[ℝ] V}
    (hx : Qn (fun x => f (x, p.2)) Dx p.1)
    (ht : ∀ q ∈ U ×ˢ T,
      Qz (fun t => f (q.1, t)) (Dt q) T q.2)
    (hDt : Jb Dt (U ×ˢ T) p) :
    Qz f (Dx.coprod (Dt p)) (U ×ˢ T) p := by
  rw [hasFDerivWithinAt_iff_isLittleO]
  have hfst : Tendsto (fun q : P × Q => q.1) (𝓝[U ×ˢ T] p) (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun q : P × Q => q.2) (𝓝[U ×ˢ T] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmap : Tendsto (fun q : (P × Q) × Q => (q.1.1, q.2))
      ((𝓝[U ×ˢ T] p) ×ˢ 𝓝[T] p.2) (𝓝[U ×ˢ T] p) := by
    rw [nhdsWithin_prod_eq] at *
    exact (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have htime :
      (fun q => f (q.1, q.2) - f (q.1, p.2) - Dt p (q.2 - p.2))
        =o[𝓝[U ×ˢ T] p] (fun q => q.2 - p.2) := by
    apply isLittleO_sub_sub_fderiv hsnd tendsto_const_nhds T
      (f := fun q t => f (q.1, t)) (f' := fun q t => Dt (q.1, t))
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact hT.segment_subset hp.2 hq.2
    · exact hmap.eventually (eventually_mem_nhdsWithin.mono ht)
    · exact (show Tendsto Dt (𝓝[U ×ˢ T] p) (𝓝 (Dt p)) from hDt).comp hmap
  have oD :
      (fun q : P × Q => f (q.1, p.2) - f p - Dx (q.1 - p.1))
        =o[𝓝[U ×ˢ T] p] (fun q => q.1 - p.1) := by
    simpa [Function.comp_def] using (hasFDerivAt_iff_isLittleO.mp hx).comp_tendsto hfst
  have fea :
      (fun q : P × Q => f (q.1, p.2) - f p - Dx (q.1 - p.1))
        =o[𝓝[U ×ˢ T] p] (fun q => q - p) :=
    oD.trans_isBigO (isBigO_of_le _ (fun q => norm_fst_le (q - p)))
  have aI4 :
      (fun q : P × Q => f (q.1, q.2) - f (q.1, p.2) - Dt p (q.2 - p.2))
        =o[𝓝[U ×ˢ T] p] (fun q => q - p) :=
    htime.trans_isBigO (isBigO_of_le _ (fun q => norm_snd_le (q - p)))
  simpa [ContinuousLinearMap.coprod_apply, Prod.fst_sub, Prod.snd_sub,
    sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using fea.add aI4
end Poincare
end
section
set_option autoImplicit true
open Set Filter
open scoped ContDiff Topology
namespace Poincare.Complex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aeMn {n : WithTop ℕ∞} {f L : E → ℂ}
    (hf : Qh ℝ n f) (hL : Qp L)
    (hlift : ∀ x, Complex.exp (L x) = f x) : Qh ℝ n L := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hlog : Qs ℝ n
      (fun y => Complex.log (f y / f x) + L x) x := by
    have hfx : f x ≠ 0 := hlift x ▸ Complex.exp_ne_zero (L x)
    have k55 : f x / f x ∈ Complex.slitPlane := by
      simp [div_self hfx]
    have hc : Qs ℝ n Complex.log (f x / f x) :=
      (Complex.contDiffAt_log k55).restrict_scalars ℝ
    exact (hc.comp x (hf.contDiffAt.div_const (f x))).add contDiffAt_const
  apply hlog.congr_of_eventuallyEq
  have cQ : ∀ᶠ y in 𝓝 x,
      -Real.pi < (L y - L x).im ∧ (L y - L x).im < Real.pi := by
    have hc : Continuous (fun y => (L y - L x).im) := by fun_prop
    exact hc.continuousAt (Ioo_mem_nhds (by simpa using Real.pi_pos)
      (by simpa using Real.pi_pos))
  filter_upwards [cQ] with y hy
  rw [← hlift y, ← hlift x, ← Complex.exp_sub,
    Complex.log_exp hy.1 hy.2.le, sub_add_cancel]
theorem nF2 {n : WithTop ℕ∞} {f : E → ℂ}
    (hf : Qh ℝ n f) (hne : ∀ x, f x ≠ 0)
    (x₀ : E) (z₀ : ℂ) (h₀ : Complex.exp z₀ = f x₀) :
    ∃ L : E → ℂ, Qh ℝ n L ∧ L x₀ = z₀ ∧
      ∀ x, Complex.exp (L x) = f x := by
  obtain ⟨L, ⟨hL₀, hL⟩, _⟩ :=
    Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨f, hf.continuous⟩ h₀ (by simpa using hne)
  have hlift (x : E) : Complex.exp (L x) = f x := congrFun hL x
  exact ⟨L, aeMn hf L.continuous hlift, hL₀, hlift⟩
theorem z1G {n : WithTop ℕ∞} {f : E → ℂ}
    (hf : Qh ℝ n f) (hne : ∀ x, f x ≠ 0)
    {U : Set E} (hU : IsPreconnected U) (hUne : U.Nonempty)
    (hfix : ∀ x ∈ U, f x = 1) :
    ∃ L : E → ℂ, Qh ℝ n L ∧ (∀ x, Complex.exp (L x) = f x) ∧
      ∀ x ∈ U, L x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨L, hL, hL₀, hlift⟩ := nF2 hf hne x₀ 0
    (by simpa using (hfix x₀ hx₀).symm)
  refine ⟨L, hL, hlift, ?_⟩
  intro x hx
  exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hU
    hL.continuous.continuousOn continuousOn_const
    (fun y hy => Subtype.ext (by simpa [hlift] using hfix y hy)) hx₀ hL₀ hx
end Poincare.Complex
end
section
open Set Filter
open scoped Topology ContDiff
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qr ℝ E]
theorem r99
    {f : E → ℝ} {U : Set E} {C : ℝ} (hU : IsOpen U)
    (hf : Qm ℝ ∞ f U)
    (aUd : Jd ℝ U (fun y => f y - C * ‖y‖ ^ 2 / 2))
    {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ C * ‖v‖ ^ 2 := by
  let A : ℝ → E := fun t => x + t • v
  let q : ℝ → ℝ := fun t => f (A t) - C * ‖A t‖ ^ 2 / 2
  let q' : ℝ → ℝ := fun t => fderiv ℝ f (A t) v - C * inner ℝ (A t) v
  have hA (t : ℝ) : Qf A v t := by
    simpa [A] using ((hasDerivAt_id t).smul_const v).const_add x
  have hAo : IsOpen (A ⁻¹' U) := hU.preimage (by fun_prop)
  have hA0 : (0 : ℝ) ∈ A ⁻¹' U := by simpa [A] using hx
  have hq : Jd ℝ (A ⁻¹' U) q := by
    simpa [A, q, Function.comp_def, AffineMap.coe_lineMap, add_comm] using
      aUd.comp_affineMap (AffineMap.lineMap x (x + v))
  have hd (t : ℝ) (ht : t ∈ A ⁻¹' U) : Qf q (q' t) t := by
    have hft := (hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)
    change Qf (fun t => f (A t) - C * ‖A t‖ ^ 2 / 2)
      (fderiv ℝ f (A t) v - C * inner ℝ (A t) v) t
    convert (hft.hasFDerivAt.comp_hasDerivAt t (hA t)).sub
      (((hA t).norm_sq.const_mul C).div_const 2) using 1 <;> first | rfl | ring
  have hant : AntitoneOn (deriv q) (A ⁻¹' U) :=
    hq.antitoneOn_deriv (fun t ht => (hd t ht).differentiableAt)
  have hn : deriv (deriv q) 0 ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (hAo.mem_nhds hA0)]
    exact hant.derivWithin_nonpos
  have hfd : Qj ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have aj7 : Qf (fun t => fderiv ℝ f (A t) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have eoj : Qn (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (A 0) := by
      simpa [A] using hfd.hasFDerivAt
    have h := (eoj.comp_hasDerivAt 0 (hA 0)).clm_apply (hasDerivAt_const 0 v)
    simpa [A] using h
  have hinner : Qf (fun t => inner ℝ (A t) v) (‖v‖ ^ 2) 0 := by
    simpa using (hA 0).inner ℝ (hasDerivAt_const 0 v)
  have kJ : Qf (deriv q)
      (fderiv ℝ (fderiv ℝ f) x v v - C * ‖v‖ ^ 2) 0 := by
    apply (aj7.sub (hinner.const_mul C)).congr_of_eventuallyEq
    filter_upwards [hAo.mem_nhds hA0] with t ht
    exact (hd t ht).deriv
  rw [kJ.deriv] at hn
  linarith
end Poincare.Analysis
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare.Analysis
theorem fDs
    {f f' f'' : ℝ → ℝ} {T H : ℝ} (hT : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, Qf f (f' t) t)
    (hf' : ∀ t ∈ Ioo 0 T, Qf f' (f'' t) t)
    (hH : ∀ t ∈ Ioo 0 T, f'' t ≤ H) :
    f T ≤ f 0 + T * f' 0 + H * T ^ 2 / 2 := by
  rcases hT.eq_or_lt with hT | hT
  · simp [← hT]
  let F : ℝ → ℝ := fun t => f t - H * t ^ 2 / 2
  let F' : ℝ → ℝ := fun t => f' t - H * t
  have hF : ∀ t ∈ Icc 0 T, Qf F (F' t) t := by
    intro t ht
    convert! (hf t ht).sub ((((hasDerivAt_id t).pow 2).const_mul H).div_const 2)
      using 1
    dsimp [F, F']
    ring
  have hF' : ∀ t ∈ Ioo 0 T, Qf F' (f'' t - H) t := by
    intro t ht
    convert! (hf' t ht).sub ((hasDerivAt_id t).const_mul H) using 1
    simp
  have aUd : Jd ℝ (Icc 0 T) F := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 T)
      (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
      (f' := F') (f'' := fun t => f'' t - H)
    · intro t ht
      exact (hF t (Ioo_subset_Icc_self (by simpa only [interior_Icc] using ht))).hasDerivWithinAt
    · intro t ht
      exact (hF' t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      exact sub_nonpos.mpr (hH t (by simpa only [interior_Icc] using ht))
  have hslope := aUd.slope_le_of_hasDerivAt (left_mem_Icc.mpr hT.le)
    (right_mem_Icc.mpr hT.le) hT (hF 0 (left_mem_Icc.mpr hT.le))
  rw [slope_def_field, sub_zero] at hslope
  have hbound := (div_le_iff₀ hT).mp hslope
  dsimp [F, F'] at hbound
  nlinarith
theorem tqb
    {f f' f'' d : ℝ → ℝ} {T H ε E : ℝ} (hT : 0 < T)
    (hf : ∀ t ∈ Icc 0 T, Qf f (f' t) t)
    (hf' : ∀ t ∈ Ioo 0 T, Qf f' (f'' t) t)
    (hH : ∀ t ∈ Ioo 0 T, f'' t ≤ H)
    (h0 : |f 0 - d 0| ≤ ε) (aetc : |f T - d T| ≤ ε)
    (dMo : T - E ≤ d T - d 0) :
    1 - (E + 2 * ε) / T - H * T / 2 ≤ f' 0 := by
  have afR := fDs hT.le hf hf' hH
  have hleft := (abs_le.mp h0).2
  have hright := (abs_le.mp aetc).1
  have hbound : T - (E + 2 * ε) - H * T ^ 2 / 2 ≤ f' 0 * T := by
    nlinarith
  have hdiv := (div_le_iff₀ hT).mpr hbound
  have heq : 1 - (E + 2 * ε) / T - H * T / 2 =
      (T - (E + 2 * ε) - H * T ^ 2 / 2) / T := by
    field_simp
  rw [heq]
  exact hdiv
end Poincare.Analysis
end
section
open Set
namespace Poincare.Analysis
theorem aetd {f : ℝ → ℝ} {L H t : ℝ}
    (hL : 0 < L) (aUd : Jd ℝ (Icc 0 L) (fun s => f s - H * s ^ 2 / 2))
    (ht : t ∈ Icc 0 L) :
    t / L * (f L - f 0) - H * t * (L - t) / 2 ≤ f t - f 0 := by
  have hfrac : 0 ≤ t / L := div_nonneg ht.1 hL.le
  have afIy : t / L ≤ 1 := (div_le_one hL).mpr ht.2
  have h := aUd.2 (left_mem_Icc.mpr hL.le) (right_mem_Icc.mpr hL.le)
    (show 0 ≤ 1 - t / L by linarith) hfrac (by ring : 1 - t / L + t / L = 1)
  have hpoint : (1 - t / L) • (0 : ℝ) + (t / L) • L = t := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hL.ne']
  rw [hpoint] at h
  simp only [smul_eq_mul, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
    zero_div, sub_zero] at h
  have heq : (1 - t / L) * f 0 + t / L * (f L - H * L ^ 2 / 2) -
      (f t - H * t ^ 2 / 2) =
      (t / L * (f L - f 0) - H * t * (L - t) / 2) - (f t - f 0) := by
    field_simp
    ring
  linarith
theorem tpZ {f : ℝ → ℝ} {L H c t : ℝ}
    (hL : 0 < L) (hH : 0 ≤ H)
    (aUd : Jd ℝ (Icc 0 L) (fun s => f s - H * s ^ 2 / 2))
    (hc : c < (f L - f 0) / L - H * L / 2) (ht : 0 < t) (htL : t ≤ L) :
    c * t < f t - f 0 := by
  have ahd := aetd hL aUd ⟨ht.le, htL⟩
  have hstrict := mul_lt_mul_of_pos_right hc ht
  have hnonneg : 0 ≤ H * t ^ 2 / 2 := by positivity
  have heq : t / L * (f L - f 0) - H * t * (L - t) / 2 =
      ((f L - f 0) / L - H * L / 2) * t + H * t ^ 2 / 2 := by ring
  rw [heq] at ahd
  linarith
end Poincare.Analysis
end
section
open Set Filter
open scoped Topology
namespace Poincare.Analysis
theorem nPg {u : ℝ → ℝ} {x : ℝ}
    (hu : Qs ℝ 2 u x) (hmin : IsLocalMin u x) :
    0 ≤ deriv (deriv u) x := by
  by_contra hnonneg
  have hneg : deriv (deriv u) x < 0 := lt_of_not_ge hnonneg
  have hc : Jf (deriv (deriv u)) x :=
    ((hu.derivWithin (m := 1) (by norm_num)).derivWithin
      (m := 0) (by norm_num)).continuousAt
  have hev : ∀ᶠ y in 𝓝 x,
      u x ≤ u y ∧ Qs ℝ 2 u y ∧ deriv (deriv u) y < 0 := by
    filter_upwards [hmin, hu.eventually (by norm_num),
      hc.eventually_lt continuousAt_const hneg] with y h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have aUd : StrictConcaveOn ℝ (Metric.ball x r) u := by
    apply strictConcaveOn_of_deriv2_neg (convex_ball x r)
    · exact fun y hy => (hball hy).2.1.continuousAt.continuousWithinAt
    · intro y hy
      have kJQ : interior (Metric.ball x r) = Metric.ball x r :=
        Metric.isOpen_ball.interior_eq
      exact (hball (Metric.mem_ball.mp (kJQ ▸ hy))).2.2
  have hxy : x < x + r / 2 := by linarith
  have hy : x + r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x + r / 2 - x = r / 2 by ring, abs_of_pos (by positivity)]
    linarith
  have hslope := aUd.slope_lt_deriv (Metric.mem_ball_self hr) hy hxy
    (hu.differentiableAt (by norm_num))
  rw [hmin.deriv_eq_zero, slope_def_field] at hslope
  have hpos : 0 ≤ (u (x + r / 2) - u x) / (x + r / 2 - x) :=
    div_nonneg (sub_nonneg.mpr (hball hy).1) (sub_nonneg.mpr hxy.le)
  exact (not_lt_of_ge hpos) hslope
theorem seT {f : ℝ → ℝ} {a b : ℝ}
    (hf : Qb f (Icc a b))
    (hsupport : ∀ x ∈ Ioo a b, ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ → ℝ, Qs ℝ 2 u x ∧ u x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ u y) ∧ deriv (deriv u) x ≤ ε) :
    Jd ℝ (Icc a b) f := by
  apply concaveOn_of_slope_anti_adjacent (convex_Icc a b)
  intro x y z hx hz hxy hyz
  have hxz : x < z := hxy.trans hyz
  let L : ℝ → ℝ := fun t => f x + (t - x) * ((f z - f x) / (z - x))
  have hLx : L x = f x := by simp [L]
  have hLz : L z = f z := by
    dsimp [L]
    field_simp [sub_ne_zero.mpr hxz.ne']
    ring
  have ahd : L y ≤ f y := by
    by_contra hnot
    have o8 : 0 < L y - f y := sub_pos.mpr (lt_of_not_ge hnot)
    obtain ⟨ε, hε, cQ⟩ := exists_pos_mul_lt o8 ((y - x) * (z - y))
    let P : ℝ → ℝ := fun t => -L t + ε * (t - x) * (z - t)
    let F : ℝ → ℝ := fun t => f t + P t
    have hPc : ContDiff ℝ 2 P := by dsimp [P, L]; fun_prop
    have hFc : Qb F (Icc x z) :=
      (hf.mono (Icc_subset_Icc hx.1 hz.2)).add hPc.continuous.continuousOn
    obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr hxz.le) hFc
    have hFy : F y < 0 := by dsimp [F, P]; nlinarith [cQ]
    have hFt : F t < 0 := (hmin ⟨hxy.le, hyz.le⟩).trans_lt hFy
    have hFx : F x = 0 := by simp [F, P, hLx]
    have hFz : F z = 0 := by simp [F, P, hLz]
    have hxt : x < t := lt_of_le_of_ne ht.1 (by
      intro h; rw [← h, hFx] at hFt; exact lt_irrefl _ hFt)
    have htz : t < z := lt_of_le_of_ne ht.2 (by
      intro h; rw [h, hFz] at hFt; exact lt_irrefl _ hFt)
    obtain ⟨u, hu, ayF, j4, kJ⟩ :=
      hsupport t ⟨hx.1.trans_lt hxt, htz.trans_le hz.2⟩ ε hε
    have g7j : IsLocalMin (fun s => u s + P s) t := by
      filter_upwards [hmin.isLocalMin (Icc_mem_nhds hxt htz), j4] with s hs hsu
      change f t + P t ≤ f s + P s at hs
      rw [ayF]
      linarith
    have hnonneg := nPg (hu.add hPc.contDiffAt) g7j
    let P' : ℝ → ℝ := fun s => -((f z - f x) / (z - x)) + ε * (z + x - 2 * s)
    have hPd (s : ℝ) : Qf P (P' s) s := by
      dsimp [P, P', L]
      convert (((hasDerivAt_const s (f x)).add
        (((hasDerivAt_id s).sub_const x).mul_const ((f z - f x) / (z - x)))).neg).add
        ((((hasDerivAt_id s).sub_const x).const_mul ε).mul
          ((hasDerivAt_const s z).sub (hasDerivAt_id s))) using 1 <;>
        first | rfl | (simp only [Pi.sub_apply, id_eq]; ring)
    have seU : Qf P' (-2 * ε) t := by
      dsimp [P']
      convert (hasDerivAt_const t (-((f z - f x) / (z - x)))).add
        (((hasDerivAt_const t (z + x)).sub
          ((hasDerivAt_id t).const_mul 2)).const_mul ε) using 1 <;>
        first | rfl | ring
    have fO : deriv (fun s => u s + P s) =ᶠ[𝓝 t]
        (fun s => deriv u s + P' s) := by
      filter_upwards [hu.eventually (by norm_num)] with s hs
      rw [deriv_fun_add (hs.differentiableAt (by norm_num)) (hPd s).differentiableAt,
        (hPd s).deriv]
    have hud : Qj ℝ (deriv u) t :=
      (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [fO.deriv_eq, deriv_fun_add hud seU.differentiableAt, seU.deriv] at hnonneg
    linarith
  rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hxy)]
  have fe9 : (f z - f x) * (y - x) ≤ (f y - f x) * (z - x) := by
    have h : (y - x) * ((f z - f x) / (z - x)) ≤ f y - f x := by
      dsimp [L] at ahd
      linarith
    have hh := (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hxz.le))
    field_simp at hh
    nlinarith
  nlinarith
theorem j2A {u : ℝ → ℝ} {x : ℝ}
    (hu : Qs ℝ 2 u x) (C : ℝ) :
    deriv (deriv (fun t => u t - C * t ^ 2)) x = deriv (deriv u) x - 2 * C := by
  have hq (t : ℝ) : Qf (fun s : ℝ => C * s ^ 2) (2 * C * t) t := by
    convert ((hasDerivAt_id t).pow 2).const_mul C using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have fO : deriv (fun t => u t - C * t ^ 2) =ᶠ[𝓝 x]
      (fun t => deriv u t - 2 * C * t) := by
    filter_upwards [hu.eventually (by norm_num)] with t ht
    rw [deriv_fun_sub (ht.differentiableAt (by norm_num)) (hq t).differentiableAt,
      (hq t).deriv]
  have hud : Qj ℝ (deriv u) x :=
    (hu.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fO.deriv_eq, deriv_fun_sub hud (by fun_prop)]
  simp
theorem g7S
    {f : ℝ → ℝ} {a b C : ℝ} (hf : Qb f (Icc a b))
    (hsupport : ∀ x ∈ Ioo a b, ∀ ε : ℝ, 0 < ε →
      ∃ u : ℝ → ℝ, Qs ℝ 2 u x ∧ u x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ u y) ∧ deriv (deriv u) x ≤ 2 * C + ε) :
    Jd ℝ (Icc a b) (fun t => f t - C * t ^ 2) := by
  apply seT (hf.sub (by fun_prop))
  intro x hx ε hε
  obtain ⟨u, hu, ht, hb, hd⟩ := hsupport x hx ε hε
  refine ⟨fun t => u t - C * t ^ 2, hu.sub (by fun_prop), by simp only [Pi.sub_apply, ht],
    ?_, ?_⟩
  · exact hb.mono fun y hy => sub_le_sub_right hy _
  · rw [j2A hu]
    linarith
theorem nQP
    {f u : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hf : Jd ℝ (Icc a b) f) (ayF : u a = f a)
    (j4 : ∀ᶠ y in 𝓝 a, f y ≤ u y) (hu : Qf u q a) :
    f b ≤ f a + q * (b - a) := by
  have abE := hu.tendsto_slope.mono_left (nhdsGT_le_nhdsNE a)
  have hle : slope f a b ≤ q := by
    apply ge_of_tendsto abE
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hab).filter_mono nhdsWithin_le_nhds,
      j4.filter_mono nhdsWithin_le_nhds] with y hy hyb hyu
    have hya : a < y := hy
    have hsl := hf.slope_anti ⟨le_rfl, hab.le⟩
      (show y ∈ Icc a b \ {a} from ⟨⟨hya.le, hyb.le⟩, ne_of_gt hya⟩)
      (show b ∈ Icc a b \ {a} from ⟨⟨hab.le, le_rfl⟩, ne_of_gt hab⟩) hyb.le
    apply hsl.trans
    simp only [slope_def_field, ← ayF]
    exact div_le_div_of_nonneg_right (sub_le_sub_right hyu _) (sub_nonneg.mpr hya.le)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hab)] at hle
  linarith
theorem txP
    {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (b45 : ∀ t ∈ Icc 0 b,
      Jd ℝ (Icc 0 a) (fun s => F s t - s ^ 2))
    (gqB : ∀ s ∈ Icc 0 a,
      Jd ℝ (Icc 0 b) (fun t => F s t - t ^ 2))
    (bIb : ∀ s ∈ Icc 0 a, F s 0 = s ^ 2)
    (dOk : ∀ t ∈ Icc 0 b, F 0 t = t ^ 2) :
    ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b,
      F s t ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((a ^ 2 + b ^ 2 - F a b) / (2 * a * b)) := by
  intro s hs t ht
  have hst : 0 ≤ s / a := div_nonneg hs.1 ha.le
  have aes9 : s / a * a = s := by field_simp
  have aeta : t / b * b = t := by field_simp
  have htb : t / b ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg ht.1 hb.le
    · simpa using (div_le_iff₀ hb).2 (by simpa using ht.2)
  have hsa : s / a ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hs.1 ha.le
    · simpa using (div_le_iff₀ ha).2 (by simpa using hs.2)
  have seV := (b45 t ht).2
    (show (0 : ℝ) ∈ Icc 0 a by exact ⟨le_rfl, ha.le⟩)
    (show a ∈ Icc 0 a by exact ⟨ha.le, le_rfl⟩)
    (show 0 ≤ 1 - s / a by linarith [hsa.2])
    (show 0 ≤ s / a by exact div_nonneg hs.1 ha.le) (by ring)
  have hFa : F a t ≥ t ^ 2 + a ^ 2 + (t / b) * (F a b - a ^ 2 - b ^ 2) := by
    have seW := (gqB a (show a ∈ Icc 0 a by exact ⟨ha.le, le_rfl⟩)).2
      (show (0 : ℝ) ∈ Icc 0 b by exact ⟨le_rfl, hb.le⟩)
      (show b ∈ Icc 0 b by exact ⟨hb.le, le_rfl⟩)
      (show 0 ≤ 1 - t / b by linarith [htb.2])
      (show 0 ≤ t / b by exact div_nonneg ht.1 hb.le) (by ring)
    simp [smul_eq_mul, aeta, bIb a ⟨ha.le, le_rfl⟩] at seW
    nlinarith [seW]
  simp [smul_eq_mul, aes9, dOk t ht] at seV
  have aetb : s ^ 2 + t ^ 2 + (s / a) * (F a t - a ^ 2 - t ^ 2) ≤ F s t := by
    nlinarith [seV]
  have hfa' : t ^ 2 + a ^ 2 + (t / b) * (F a b - a ^ 2 - b ^ 2) - a ^ 2 - t ^ 2
      ≤ F a t - a ^ 2 - t ^ 2 := by
    nlinarith [hFa]
  have hmul := mul_le_mul_of_nonneg_left hfa' hst
  have hfinal : s ^ 2 + t ^ 2 + (s / a) * (t / b) *
      (F a b - a ^ 2 - b ^ 2) ≤ F s t := by
    nlinarith [aetb, hmul]
  have hid : s ^ 2 + t ^ 2 + (s / a) * (t / b) *
      (F a b - a ^ 2 - b ^ 2) =
      s ^ 2 + t ^ 2 - 2 * s * t * ((a ^ 2 + b ^ 2 - F a b) / (2 * a * b)) := by
    field_simp [ha.ne', hb.ne']
    ring
  rw [← hid]
  exact hfinal
end Poincare.Analysis
end
section
set_option autoImplicit true
open Set MeasureTheory ContinuousLinearMap
open scoped Topology Convolution NNReal
noncomputable section
namespace Poincare.Analysis.Convolution
variable {E : Type*} [Qa E] [Qg E] [Ql E]
theorem aes2
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {q f κ : E → ℝ} (hq : Qp q) (hf : Qp f)
    (hκ : Qp κ) (hκc : Qi κ) (x : E) :
    q x * (κ ⋆[lsmul ℝ ℝ, mu] f) x -
      (κ ⋆[lsmul ℝ ℝ, mu] (fun y => q y * f y)) x =
      ∫ y, κ y * (q x - q (x - y)) * f (x - y) ∂mu := by
  have adx : Qp (fun y : E => x - y) := continuous_const.sub continuous_id
  have fO : Integrable (fun y => q x * (κ y * f (x - y))) mu :=
    ((hκ.mul (hf.comp adx)).const_mul (q x)).integrable_of_hasCompactSupport
      (hκc.mul_right.mul_left)
  have kJ : Integrable (fun y => κ y * (q (x - y) * f (x - y))) mu :=
    (hκ.mul ((hq.mul hf).comp adx)).integrable_of_hasCompactSupport hκc.mul_right
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_sub fO kJ]
  apply integral_congr_ae
  filter_upwards [] with y
  ring
theorem aes0
    (mu : Measure E) [mu.IsAddHaarMeasure]
    {q f κ : E → ℝ} {L : ℝ≥0} (hq : Qt L q)
    (hf : Qp f) {B : ℝ} (hB : ∀ y, |f y| ≤ B)
    (hκ : Qp κ) (hκc : Qi κ) (x : E) :
    |q x * (κ ⋆[lsmul ℝ ℝ, mu] f) x -
      (κ ⋆[lsmul ℝ ℝ, mu] (fun y => q y * f y)) x| ≤
      (L : ℝ) * B * ∫ y, ‖y‖ * |κ y| ∂mu := by
  have adx : Qp (fun y : E => x - y) := continuous_const.sub continuous_id
  have zL : Integrable (fun y => κ y * (q x - q (x - y)) * f (x - y)) mu :=
    ((hκ.mul (continuous_const.sub (hq.continuous.comp adx))).mul
      (hf.comp adx)).integrable_of_hasCompactSupport (hκc.mul_right.mul_right)
  have arJ : Integrable (fun y => (L : ℝ) * B * (‖y‖ * |κ y|)) mu :=
    ((continuous_norm.mul hκ.abs).const_mul ((L : ℝ) * B)).integrable_of_hasCompactSupport
      (hκc.abs.mul_left.mul_left)
  rw [aes2 mu hq.continuous hf hκ hκc]
  calc
    |∫ y, κ y * (q x - q (x - y)) * f (x - y) ∂mu| ≤
        ∫ y, |κ y * (q x - q (x - y)) * f (x - y)| ∂mu := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (f := fun y => κ y * (q x - q (x - y)) * f (x - y)) (μ := mu))
    _ ≤ ∫ y, (L : ℝ) * B * (‖y‖ * |κ y|) ∂mu := by
      apply integral_mono_ae zL.norm arJ
      filter_upwards [] with y
      have hdist : dist x (x - y) = ‖y‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
      have fCz : |q x - q (x - y)| ≤ (L : ℝ) * ‖y‖ := by
        simpa [Real.dist_eq, hdist] using hq.dist_le_mul x (x - y)
      calc
        |κ y * (q x - q (x - y)) * f (x - y)| =
            |κ y| * |q x - q (x - y)| * |f (x - y)| := by simp [abs_mul]
        _ ≤ |κ y| * ((L : ℝ) * ‖y‖) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left fCz (abs_nonneg _)) (hB _)
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg L.coe_nonneg (norm_nonneg _)))
        _ = (L : ℝ) * B * (‖y‖ * |κ y|) := by ring
    _ = (L : ℝ) * B * ∫ y, ‖y‖ * |κ y| ∂mu := integral_const_mul _ _
end Poincare.Analysis.Convolution
end
end
section
set_option autoImplicit true
open Set MeasureTheory ContinuousLinearMap
open scoped Topology Convolution ContDiff
noncomputable section
namespace Poincare.Analysis.Convolution
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Ql E]
theorem nAa
    (mu : Measure E) [mu.IsAddHaarMeasure] [mu.IsNegInvariant]
    {f ρ : E → ℝ} (hf : Qp f) (hρ : Qh ℝ 1 ρ)
    (hρc : Qi ρ) (x v : E) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, mu] f) x v =
      ((fun y => fderiv ℝ ρ y v) ⋆[lsmul ℝ ℝ, mu] f) x := by
  have hd := hρc.hasFDerivAt_convolution_right (μ := mu) (lsmul ℝ ℝ)
    hf.locallyIntegrable hρ x
  have aCw : ρ ⋆[lsmul ℝ ℝ, mu] f = f ⋆[lsmul ℝ ℝ, mu] ρ := by
    rw [← convolution_flip]
    funext z
    simp only [convolution_def, flip_apply, lsmul_apply, smul_eq_mul, mul_comm]
  rw [aCw, hd.fderiv]
  rw [convolution_precompR_apply _ hf.locallyIntegrable
    (hρc.fderiv ℝ) (hρ.continuous_fderiv one_ne_zero)]
  rw [convolution_eq_swap]
  simp only [convolution_def, lsmul_apply, smul_eq_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _
end Poincare.Analysis.Convolution
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace Poincare.Analysis
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qg E] [Ql E]
theorem yCf
    (μ : Measure E) {D : Set E} (A : (E → ℝ) → E → ℝ)
    (hadd : ∀ f g : E → ℝ, Qh ℝ ∞ f → Qh ℝ ∞ g →
      A (fun x => f x + g x) = fun x => A f x + A g x)
    (hzero : ∀ f : E → ℝ, Qh ℝ ∞ f → ∀ x ∉ tsupport f, A f x = 0)
    (hlocal : ∀ x ∈ D, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
      ∀ ψ : E → ℝ, Qh ℝ ∞ ψ → Qi ψ →
        tsupport ψ ⊆ U → (∀ y, 0 ≤ ψ y) →
        IntegrableOn (A ψ) U μ ∧ (∫ y in U, A ψ y ∂μ) ≤ 0)
    {φ : E → ℝ} (hφ : Qh ℝ ∞ φ) (hφc : Qi φ)
    (hφD : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x) :
    IntegrableOn (A φ) D μ ∧ (∫ x in D, A φ x ∂μ) ≤ 0 := by
  classical
  choose U hUopen hUmem hUD aeMm using fun x : D => hlocal x x.property
  have hcover : tsupport φ ⊆ ⋃ x : D, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hφD hx⟩, hUmem _⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, E) (isClosed_tsupport φ) U hUopen hcover
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact hφc.isCompact
  let s : Finset D := hfinite.toFinset
  let ψ : D → E → ℝ := fun i x => ρ i x * φ x
  have hψ (i : D) : Qh ℝ ∞ (ψ i) := (ρ i).contMDiff.contDiff.mul hφ
  have hψc (i : D) : Qi (ψ i) := hφc.mul_left
  have hψU (i : D) : tsupport (ψ i) ⊆ U i := tsupport_mul_subset_left.trans (hρ i)
  have hψ0 (i : D) (x : E) : 0 ≤ ψ i x := mul_nonneg (ρ.nonneg i x) (hφ0 x)
  have hsum : (fun x => ∑ i ∈ s, ψ i x) = φ := by
    funext x
    have hs : Function.support (fun i => ψ i x) ⊆ s := by
      intro i hi
      apply hfinite.mem_toFinset.mpr
      exact ⟨x, (mul_ne_zero_iff.mp hi).1, subset_tsupport φ (mul_ne_zero_iff.mp hi).2⟩
    rw [← finsum_eq_sum_of_support_subset _ hs]
    change (∑ᶠ i, ρ i x * φ x) = φ x
    rw [← finsum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [ρ.sum_eq_one hx, one_mul]
    · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have sjq (t : Finset D) :
      A (fun x => ∑ i ∈ t, ψ i x) = fun x => ∑ i ∈ t, A (ψ i) x := by
    induction t using Finset.induction_on with
    | empty =>
      funext x
      simp only [Finset.sum_empty]
      exact hzero _ contDiff_const x (by simp)
    | @insert i t hit ih =>
      simp only [Finset.sum_insert hit]
      rw [hadd _ _ (hψ i) (ContDiff.sum (fun j _ => hψ j)), ih]
  have hi (i : D) : Integrable (A (ψ i)) μ ∧ (∫ x, A (ψ i) x ∂μ) ≤ 0 := by
    obtain ⟨hii, hineq⟩ := aeMm i (ψ i) (hψ i) (hψc i) (hψU i) (hψ0 i)
    have hsupport : Function.support (A (ψ i)) ⊆ U i := by
      intro x hx
      by_contra hxU
      exact hx (hzero _ (hψ i) x (fun h => hxU (hψU i h)))
    have hz : ∀ x ∉ U i, A (ψ i) x = 0 :=
      fun x hx => hzero _ (hψ i) x (fun h => hx (hψU i h))
    exact ⟨(integrableOn_iff_integrable_of_support_subset hsupport).mp hii,
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz) ▸ hineq⟩
  have ahv : Integrable (A φ) μ := by
    rw [← hsum, sjq]
    exact integrable_finsetSum s (fun i _ => (hi i).1)
  refine ⟨ahv.integrableOn, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hzero φ hφ x (fun h => hx (hφD h))), ← hsum, sjq,
    integral_finsetSum s (fun i _ => (hi i).1)]
  exact Finset.sum_nonpos (fun i _ => (hi i).2)
end Poincare.Analysis
end
end
section
set_option autoImplicit true
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Poincare.Analysis.Elliptic
variable {α ι : Type*} [Qg α] {μ : Measure α}
theorem ad6b {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  simp [hx, hy, mul_comm]
theorem kBK {l : Filter ι}
    {f g : α → ℝ} {v : ι → α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hv : ∀ i, MemLp (v i) 2 μ)
    (hlim : Tendsto (fun i => eLpNorm (v i - g) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, f x * v i x ∂μ) l (𝓝 (∫ x, f x * g x ∂μ)) := by
  have hv' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv g hg).mpr hlim
  have hi := (tendsto_const_nhds (x := hf.toLp f)).inner (𝕜 := ℝ) hv'
  simpa only [ad6b] using hi
end Poincare.Analysis.Elliptic
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Poincare.Analysis.Elliptic
variable {n : ℕ} {O : Set (Qe ℝ (Fin n))}
  {u c : Qe ℝ (Fin n) → ℝ}
theorem sag (hc : Qb c O)
    (hu : ∀ K, Qv K → K ⊆ O → MemLp u 2 (volume.restrict K))
    {K : Set (Qe ℝ (Fin n))} (hK : Qv K) (hKO : K ⊆ O) :
    MemLp (fun x => c x * u x) 2 (volume.restrict K) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hc.mono hKO).norm
  have hcK : MemLp c ∞ (volume.restrict K) := by
    apply memLp_top_of_bound ((hc.mono hKO).aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC (mem_image_of_mem _ hx)
  exact (hu K hK hKO).mul hcK
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open Set MeasureTheory Topology
open scoped ContDiff
namespace Poincare.Analysis.Elliptic
variable {E : Type*} [Qa E] [Qc ℝ E]
  [Qg E] [Ql E] [SecondCountableTopology E]
  {μ : Measure E} [μ.IsOpenPosMeasure]
theorem saj {s t : Set E} (hs : IsOpen s) (ht : IsOpen t)
    {f g u : E → ℝ} (hf : Qb f s) (hg : Qb g t)
    (hfu : f =ᵐ[μ.restrict s] u) (hgu : g =ᵐ[μ.restrict t] u) :
    EqOn f g (s ∩ t) := by
  apply MeasureTheory.Measure.eqOn_open_of_ae_eq (μ := μ) _ (hs.inter ht)
    (hf.mono inter_subset_left) (hg.mono inter_subset_right)
  have hf' : f =ᵐ[μ.restrict (s ∩ t)] u :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hfu
  have hg' : g =ᵐ[μ.restrict (s ∩ t)] u :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hgu
  exact hf'.trans hg'.symm
theorem fDO {O : Set E} {u : E → ℝ}
    (hlocal : ∀ x ∈ O, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ f : E → ℝ, Qm ℝ ∞ f V ∧ f =ᵐ[μ.restrict V] u) :
    ∃ U : E → ℝ, Qm ℝ ∞ U O ∧ U =ᵐ[μ.restrict O] u := by
  classical
  choose V hV hxV hVO f hf hfu using fun x : O => hlocal x x.property
  have hcover : O ⊆ ⋃ x : O, V x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  have hagree : ∀ (x y : O) (z : E), z ∈ V x → z ∈ V y → f x z = f y z := by
    intro x y z hzx hzy
    exact saj (hV x) (hV y) (hf x).continuousOn
      (hf y).continuousOn (hfu x) (hfu y) ⟨hzx, hzy⟩
  let g : O → ℝ := Set.iUnionLift V (fun x z => f x z)
    (fun x y z hzx hzy => hagree x y z hzx hzy) O hcover
  let U : E → ℝ := fun x => if hx : x ∈ O then g ⟨x, hx⟩ else 0
  have hU : ∀ x : O, EqOn U (f x) (V x) := by
    intro x z hz
    have hzO : z ∈ O := hVO x hz
    have a7D : g ⟨z, hzO⟩ = f x z := Set.iUnionLift_of_mem
      (S := V) (T := O) ⟨z, hzO⟩ hz
    simpa only [U, dif_pos hzO] using a7D
  refine ⟨U, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    refine ⟨V ⟨x, hx⟩, hV ⟨x, hx⟩, hxV ⟨x, hx⟩, ?_⟩
    exact ((hf ⟨x, hx⟩).mono inter_subset_right).congr
      (fun y hy => hU ⟨x, hx⟩ hy.2)
  · obtain ⟨T, hT, bdn⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
    have nMU : O ⊆ ⋃ x ∈ T, V x := by rwa [bdn]
    have ad57 : ∀ x ∈ T, U =ᵐ[μ.restrict (V x)] u := by
      intro x _
      apply Filter.EventuallyEq.trans _ (hfu x)
      exact (ae_restrict_iff' (hV x).measurableSet).mpr
        (Filter.Eventually.of_forall fun z hz => hU x hz)
    exact ae_restrict_of_ae_restrict_of_subset nMU
      ((ae_eq_restrict_biUnion_iff V hT U u).mpr ad57)
end Poincare.Analysis.Elliptic
end
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace Poincare.Analysis.Sobolev.Weak
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def cxK (d : ℕ) [ael4 : NeZero d] (p : ℝ) : ℝ :=
  let _ := ael4
  ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ)
    (μ := (volume : Measure (Qe ℝ (Fin d)))) p)
theorem nCU (d : ℕ) [NeZero d] (p : ℝ) : 0 ≤ cxK d p :=
  NNReal.coe_nonneg _
private lemma ael5 {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    0 < (d : ℝ) * p / ((d : ℝ) - p) := by
  apply div_pos
  · exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by linarith)
  · linarith
private lemma ael6
    {p : ℝ} (hp : 0 < p) (hpd : p < (d : ℝ)) :
    ((d : ℝ) * p / ((d : ℝ) - p))⁻¹ = p⁻¹ - (d : ℝ)⁻¹ := by
  let _ := (inferInstance : NeZero d)
  have hd : (0 : ℝ) < d := lt_trans hp hpd
  rw [inv_div, inv_sub_inv (ne_of_gt hp) (ne_of_gt hd)]
  field_simp
private lemma ael7
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    let giX : ℝ≥0 := Real.toNNReal p
    let jbd : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p))
    (jbd : ℝ)⁻¹ = (giX : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ := by
  simp only [finrank_euclideanSpace_fin]
  rw [Real.coe_toNNReal _ (by linarith : 0 ≤ p),
    Real.coe_toNNReal _ (ael5 hp hpd).le]
  exact ael6 (by linarith) hpd
theorem aeh4 {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : Qh ℝ 1 u) (nCd : Qi u) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (cxK d p) *
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  set giX : ℝ≥0 := Real.toNNReal p with afHQ
  set jbd : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p)) with afHR
  have ael8 : (1 : ℝ≥0) ≤ giX := by
    rwa [← Real.toNNReal_one, Real.toNNReal_le_toNNReal_iff (by linarith)]
  have hd_pos : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  have hrel : (jbd : ℝ)⁻¹ = (giX : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ :=
    ael7 hp hpd
  have hmain := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
    (F := ℝ) (μ := (volume : Measure E)) hu nCd ael8 hd_pos hrel
  have ael9 : (giX : ℝ) = p := Real.coe_toNNReal p (by linarith)
  have aema : (giX : ℝ≥0∞) = ENNReal.ofReal p := by
    simp [giX, ENNReal.ofReal, Real.toNNReal]
  have aemb : (jbd : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) := by
    simp [jbd, ENNReal.ofReal, Real.toNNReal]
  rw [aema, aemb, ael9] at hmain
  calc
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume
      ≤ ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ) (μ := (volume : Measure E)) p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := hmain
    _ = ENNReal.ofReal (cxK d p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
        congr 1
        simp only [cxK]
        exact (ENNReal.ofReal_coe_nnreal).symm
end Poincare.Analysis.Sobolev.Weak
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology
namespace Poincare.Analysis.Elliptic
variable {n : ℕ}
theorem fDN {Ω : Set (Qe ℝ (Fin n))}
    (hΩ : IsOpen Ω) {f : Qe ℝ (Fin n) → ℝ}
    (hf : Qm ℝ ∞ f Ω) (v : Qe ℝ (Fin n))
    {φ : Qe ℝ (Fin n) → ℝ} (hφ : Qh ℝ ∞ φ)
    (hc : Qi φ) (hs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, f x * fderiv ℝ φ x v) = -(∫ x in Ω, fderiv ℝ f x v * φ x) := by
  have hdφ : Qp (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : Qb (fun x => fderiv ℝ f x v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have fO : Integrable (fun x => fderiv ℝ φ x v * f x) := by
    apply Continuous.integrable_of_hasCompactSupport _ (hc.fderiv_apply ℝ v).mul_right
    exact (hdφ.continuousOn.mul hf.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_left.trans ((tsupport_fderiv_apply_subset ℝ v).trans hs))
  have kJ : Integrable (fun x => φ x * fderiv ℝ f x v) := by
    apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
    exact (hφ.continuous.continuousOn.mul hdf).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_left.trans hs)
  have hprod : Integrable (fun x => φ x * f x) := by
    apply Continuous.integrable_of_hasCompactSupport _ hc.mul_right
    exact (hφ.continuous.continuousOn.mul hf.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_left.trans hs)
  have aqU := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    fO kJ hprod (fun x _ => hφ.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by simp))
  have hleft : (∫ x in Ω, f x * fderiv ℝ φ x v) = ∫ x, fderiv ℝ φ x v * f x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport
        (fun ht => hx (hs (tsupport_fderiv_apply_subset ℝ v ht))), mul_zero])]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  have hright : (∫ x in Ω, fderiv ℝ f x v * φ x) = ∫ x, φ x * fderiv ℝ f x v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hs ht)), mul_zero])]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [hleft, hright, aqU, neg_neg]
theorem gmr {X : Type*} [Qg X] {μ : Measure X}
    {v : ℕ → Lp ℝ 2 μ} {u : Lp ℝ 2 μ} (hv : Tendsto v atTop (𝓝 u))
    {ψ : X → ℝ} (hψ : MemLp ψ 2 μ) :
    Tendsto (fun k => ∫ x, v k x * ψ x ∂μ) atTop (𝓝 (∫ x, u x * ψ x ∂μ)) := by
  have heq (w : Lp ℝ 2 μ) :
      (∫ x, w x * ψ x ∂μ) = ⟪w, hψ.toLp ψ⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hψ.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  simp_rw [heq]
  exact hv.inner tendsto_const_nhds
theorem kKO
    {Ω : Set (Qe ℝ (Fin n))} (i : Fin n)
    {sam sao : ℕ → Lp ℝ 2 (volume.restrict Ω)}
    {u v : Lp ℝ 2 (volume.restrict Ω)}
    (hu : Tendsto sam atTop (𝓝 u)) (hv : Tendsto sao atTop (𝓝 v))
    (aaj : ∀ k (φ : Qe ℝ (Fin n) → ℝ),
      Qh ℝ ∞ φ → Qi φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, sam k x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, sao k x * φ x)) :
    ∀ φ : Qe ℝ (Fin n) → ℝ,
      Qh ℝ ∞ φ → Qi φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
        -(∫ x in Ω, v x * φ x) := by
  intro φ hφ hc hs
  have bgL : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have eIr : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1))
      2 (volume.restrict Ω) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))).restrict Ω
  have hl := gmr hu eIr
  have hr := (gmr hv bgL).neg
  exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun k =>
    (aaj k φ hφ hc hs).symm))
end Poincare.Analysis.Elliptic
end
section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal
namespace Poincare.Analysis.bkf
theorem gjB :
    Integrable (fun z : ℝ ↦ |z|) (gaussianReal 0 1) := by
  simpa only [id_eq, Real.norm_eq_abs] using
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by norm_num) |>.norm
theorem aeMd :
    (∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using h
theorem sjl :
    (∫ z : ℝ, |z| ∂gaussianReal 0 1) ≤ 1 := by
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num)
  have h := integral_mono gjB
    ((hsq.add (integrable_const (1 : ℝ))).div_const 2)
    (fun z ↦ show |z| ≤ (z ^ 2 + 1) / 2 by nlinarith [sq_nonneg (|z| - 1), sq_abs z])
  simpa only [Pi.add_apply, integral_div, integral_add hsq (integrable_const (1 : ℝ)),
    aeMd, integral_const, probReal_univ, smul_eq_mul,
    one_mul, show (1 + 1) / (2 : ℝ) = 1 by norm_num] using h
noncomputable def aYH (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ z, f (x + Real.sqrt (2 * t) * z) ∂ProbabilityTheory.gaussianReal 0 1
theorem fBB {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) (t x : ℝ) :
    Integrable (fun z ↦ f (x + Real.sqrt (2 * t) * z)) (gaussianReal 0 1) := by
  apply ((integrable_const |f x|).add
    (gjB.const_mul ((L : ℝ) * Real.sqrt (2 * t)))).mono'
    (hf.continuous.comp (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with z
  have h := hf.dist_le_mul (x + Real.sqrt (2 * t) * z) x
  simp only [Real.dist_eq, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at h
  rw [Real.norm_eq_abs]
  simp only [Function.comp_apply, Pi.add_apply]
  have htri := abs_add_le (f x) (f (x + Real.sqrt (2 * t) * z) - f x)
  simp only [add_sub_cancel] at htri
  nlinarith
theorem g4u {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) (t : ℝ) : Qt L (aYH f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hbound : ∀ᵐ z ∂gaussianReal 0 1,
      ‖f (x + Real.sqrt (2 * t) * z) - f (y + Real.sqrt (2 * t) * z)‖ ≤
        (L : ℝ) * dist x y := by
    filter_upwards [] with z
    simpa only [Real.dist_eq, Real.norm_eq_abs, add_sub_add_right_eq_sub] using
      hf.dist_le_mul (x + Real.sqrt (2 * t) * z) (y + Real.sqrt (2 * t) * z)
  have h := norm_integral_le_of_norm_le_const hbound
  rw [integral_sub (fBB hf t x)
    (fBB hf t y)] at h
  simpa only [aYH, dist_eq_norm, probReal_univ, mul_one] using h
theorem n7K {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) (t x : ℝ) :
    |aYH f t x - f x| ≤ (L : ℝ) * Real.sqrt (2 * t) := by
  have hbound : ∀ᵐ z ∂gaussianReal 0 1,
      ‖f (x + Real.sqrt (2 * t) * z) - f x‖ ≤
        ((L : ℝ) * Real.sqrt (2 * t)) * |z| := by
    filter_upwards [] with z
    simpa only [Real.dist_eq, Real.norm_eq_abs, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc] using
      hf.dist_le_mul (x + Real.sqrt (2 * t) * z) x
  have h := norm_integral_le_of_norm_le
    (gjB.const_mul ((L : ℝ) * Real.sqrt (2 * t))) hbound
  rw [integral_sub (fBB hf t x) (integrable_const _),
    integral_const_mul] at h
  have havg : |aYH f t x - f x| ≤
      ((L : ℝ) * Real.sqrt (2 * t)) * ∫ z : ℝ, |z| ∂gaussianReal 0 1 := by
    simpa [aYH, Real.norm_eq_abs] using h
  exact havg.trans (by
    simpa using mul_le_mul_of_nonneg_left sjl
      (show 0 ≤ (L : ℝ) * Real.sqrt (2 * t) by positivity))
theorem tib {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) :
    TendstoUniformly (aYH f) f (𝓝[>] (0 : ℝ)) := by
  have hlim : Tendsto (fun t : ℝ ↦ (L : ℝ) * Real.sqrt (2 * t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (L : ℝ) * Real.sqrt (2 * t)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht
  intro x
  rw [Real.dist_eq, abs_sub_comm]
  exact (n7K hf t x).trans_lt ht
theorem g4v {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) (hdf : Differentiable ℝ f) (t x : ℝ) :
    Qf (aYH f t) (aYH (deriv f) t x) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := gaussianReal 0 1) (s := Set.univ) (bound := fun _ : ℝ ↦ (L : ℝ))
    (F := fun a z : ℝ ↦ f (a + Real.sqrt (2 * t) * z))
    (F' := fun a z : ℝ ↦ deriv f (a + Real.sqrt (2 * t) * z))
    (x₀ := x) (Filter.univ_mem) ?_ (fBB hf t x) ?_ ?_
    (integrable_const _) ?_
  · exact h.2
  · exact Filter.Eventually.of_forall fun a ↦
      (fBB hf t a).aestronglyMeasurable
  · exact ((measurable_deriv f).comp (by fun_prop)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z a _ ↦ norm_deriv_le_of_lipschitz hf
  · filter_upwards [] with z
    intro a _
    simpa only [mul_one, Function.comp_def, id_eq] using!
      (hdf (a + Real.sqrt (2 * t) * z)).hasDerivAt.comp a
        ((hasDerivAt_id a).add_const (Real.sqrt (2 * t) * z))
theorem tic {L : ℝ≥0} {f : ℝ → ℝ}
    (hf : Qt L f) (t x : ℝ) :
    |deriv (aYH f t) x| ≤ (L : ℝ) := by
  simpa only [Real.norm_eq_abs] using
    norm_deriv_le_of_lipschitz (x₀ := x) (g4u hf t)
end Poincare.Analysis.bkf
end
section
open scoped ContDiff
namespace Poincare.EuclideanSpace
def aJs {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    Qe ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))
@[simp]
lemma kFp {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    aJs t y 0 = t := rfl
@[simp]
lemma afIt {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) (i : Fin n) :
    aJs t y i.succ = y i := rfl
def aYw {n : ℕ} (x : Qe ℝ (Fin (n + 1))) :
    Qe ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x i.succ)
@[simp]
lemma ieD {n : ℕ} (x : Qe ℝ (Fin (n + 1))) (i : Fin n) :
    aYw x i = x i.succ := rfl
@[simp]
lemma kFr {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    aYw (aJs t y) = y := by
  ext i
  rfl
@[simp]
lemma kFq {n : ℕ} (x : Qe ℝ (Fin (n + 1))) :
    aJs (x 0) (aYw x) = x := by
  ext i
  cases i using Fin.cases <;> rfl
noncomputable def eGU (n : ℕ) :
    (ℝ × Qe ℝ (Fin n)) ≃L[ℝ] Qe ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => aJs p.1 p.2
      invFun := fun x => (x 0, aYw x)
      left_inv := by intro p; simp
      right_inv := kFq
      map_add' := by
        intro p q
        ext i
        cases i using Fin.cases <;> simp
      map_smul' := by
        intro c p
        ext i
        cases i using Fin.cases <;> simp }
@[simp]
lemma afIu {n : ℕ} (p : ℝ × Qe ℝ (Fin n)) :
    eGU n p = aJs p.1 p.2 := rfl
@[simp]
lemma afIv {n : ℕ} (x : Qe ℝ (Fin (n + 1))) :
    (eGU n).symm x = (x 0, aYw x) := rfl
noncomputable def ha6 (n : ℕ) :
    Qe ℝ (Fin (n + 1)) →L[ℝ] Qe ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := aYw
      map_add' := by intro v w; ext i; rfl
      map_smul' := by intro c v; ext i; rfl }
@[simp]
lemma afIw {n : ℕ} (x : Qe ℝ (Fin (n + 1))) :
    ha6 n x = aYw x := rfl
lemma kFs (n : ℕ) : Qh ℝ ∞ (aYw (n := n)) :=
  (ha6 n).contDiff
lemma nLv (n : ℕ) : Qp (aYw (n := n)) :=
  (ha6 n).continuous
noncomputable def epm (n : ℕ) :
    Qe ℝ (Fin n) →L[ℝ] Qe ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := aJs 0
      map_add' := by
        intro v w
        ext i
        cases i using Fin.cases <;> simp [aJs]
      map_smul' := by
        intro c v
        ext i
        cases i using Fin.cases <;> simp [aJs] }
@[simp]
lemma afIx {n : ℕ} (y : Qe ℝ (Fin n)) :
    epm n y = aJs 0 y := rfl
lemma seS {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    aJs t y = aJs t 0 + epm n y := by
  ext i
  cases i using Fin.cases <;> simp
@[simp]
lemma tyW {n : ℕ} (i : Fin n) :
    epm n (EuclideanSpace.basisFun (Fin n) ℝ i) =
      EuclideanSpace.basisFun (Fin (n + 1)) ℝ i.succ := by
  ext j
  cases j using Fin.cases <;> simp [EuclideanSpace.basisFun_apply]
lemma jdN {n : ℕ} (t : ℝ) :
    Qh ℝ ∞ (aJs (n := n) t) := by
  have hfun : aJs t =
      (fun y : Qe ℝ (Fin n) => aJs t 0 + epm n y) := by
    funext y
    exact seS t y
  rw [hfun]
  simpa only [Pi.add_apply] using contDiff_const.add (epm n).contDiff
set_option backward.isDefEq.respectTransparency false in
lemma ocK {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    Qn (aJs t) (epm n) y := by
  have h := (hasFDerivAt_const (aJs t 0) y).add
    (epm n).hasFDerivAt
  have hfun : aJs t =
      (fun y : Qe ℝ (Fin n) => aJs t 0 + epm n y) := by
    funext z
    exact seS t z
  rw [hfun]
  convert h using 1 <;> first | rfl | simp
lemma tyV {n : ℕ} (t : ℝ) (y : Qe ℝ (Fin n)) :
    fderiv ℝ (aJs t) y = epm n :=
  (ocK t y).fderiv
end Poincare.EuclideanSpace
end
section
open scoped InnerProductSpace
namespace Poincare.InnerProductSpace
variable {E F : Type*} [Qa E] [Qr ℝ E]
  [Qa F] [Qr ℝ F]
theorem kKs (x v : E) :
    ⟪x, v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x⟫_ℝ = 0 := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring
theorem kKt (x v : E) :
    ‖v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x‖ ≤ ‖v‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have heq : ‖v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x‖ ^ 2 =
      ‖v‖ ^ 2 - ⟪x, v⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v x, norm_smul]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  have hnonneg : 0 ≤ ⟪x, v⟫_ℝ ^ 2 / ‖x‖ ^ 2 := div_nonneg (sq_nonneg _) hn.le
  nlinarith [norm_nonneg (v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x), norm_nonneg v]
theorem aes3 (ell : F →L[ℝ] ℝ) (u v : F) :
    ‖v - (ell v / ell u) • u‖ ≤
      (1 + ‖ell‖ * ‖u‖ / |ell u|) * ‖v‖ := by
  have hv : |ell v| ≤ ‖ell‖ * ‖v‖ := by simpa only [Real.norm_eq_abs] using ell.le_opNorm v
  calc
    ‖v - (ell v / ell u) • u‖ ≤ ‖v‖ + ‖(ell v / ell u) • u‖ := norm_sub_le _ _
    _ = ‖v‖ + |ell v| / |ell u| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs, abs_div]
    _ ≤ ‖v‖ + (‖ell‖ * ‖v‖) / |ell u| * ‖u‖ := by
      gcongr
    _ = (1 + ‖ell‖ * ‖u‖ / |ell u|) * ‖v‖ := by ring
theorem aes4 (L : E →L[ℝ] F)
    (ell : F →L[ℝ] ℝ) (x : E) (u : F) {a A : ℝ}
    (hLu : L x = a • u) (hell : ell u ≠ 0) (hA : 0 ≤ A)
    (hL : ∀ w, ⟪x, w⟫_ℝ = 0 → ‖L w‖ ≤ A * ‖w‖) (v : E) :
    ‖L v - (ell (L v) / ell u) • u‖ ≤
      (1 + ‖ell‖ * ‖u‖ / |ell u|) * A * ‖v‖ := by
  let w := v - (⟪x, v⟫_ℝ / ‖x‖ ^ 2) • x
  have hw : ⟪x, w⟫_ℝ = 0 := kKs x v
  have hn : ‖w‖ ≤ ‖v‖ := kKt x v
  have heq : L v - (ell (L v) / ell u) • u = L w - (ell (L w) / ell u) • u := by
    dsimp only [w]
    simp only [map_sub, map_smul, hLu, smul_smul, smul_eq_mul]
    have halg : (ell (L v) - (⟪x, v⟫_ℝ / ‖x‖ ^ 2 * a) * ell u) / ell u =
        ell (L v) / ell u - (⟪x, v⟫_ℝ / ‖x‖ ^ 2 * a) := by field_simp
    rw [halg]
    module
  rw [heq]
  have xg : 0 ≤ 1 + ‖ell‖ * ‖u‖ / |ell u| := by positivity
  calc
    ‖L w - (ell (L w) / ell u) • u‖ ≤
        (1 + ‖ell‖ * ‖u‖ / |ell u|) * ‖L w‖ :=
      aes3 ell u (L w)
    _ ≤ (1 + ‖ell‖ * ‖u‖ / |ell u|) * (A * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((hL w hw).trans (mul_le_mul_of_nonneg_left hn hA)) xg
    _ = _ := by ring
theorem sIl (L : E →L[ℝ] F)
    (x : E) (u e7H : F) {a A c : ℝ}
    (hLu : L x = a • u) (hc : 0 < c) (hpair : ⟪e7H, u⟫_ℝ ≤ -c)
    (hu : ‖u‖ ≤ 1) (hv : ‖e7H‖ ≤ 1) (hA : 0 ≤ A)
    (hL : ∀ w, ⟪x, w⟫_ℝ = 0 → ‖L w‖ ≤ A * ‖w‖) (w : E) :
    ‖L w - (⟪e7H, L w⟫_ℝ / ⟪e7H, u⟫_ℝ) • u‖ ≤
      (1 + 1 / c) * A * ‖w‖ := by
  let ell : F →L[ℝ] ℝ := innerSL ℝ e7H
  have hell : ell u ≠ 0 := by change ⟪e7H, u⟫_ℝ ≠ 0; linarith
  have aes5 : ‖ell‖ ≤ 1 := by
    apply ell.opNorm_le_bound zero_le_one
    intro z
    exact (norm_inner_le_norm e7H z).trans
      (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have cxY : c ≤ |ell u| := by
    change c ≤ |⟪e7H, u⟫_ℝ|
    exact (by linarith : c ≤ -⟪e7H, u⟫_ℝ).trans (neg_le_abs _)
  have hprod : ‖ell‖ * ‖u‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul aes5 hu (norm_nonneg u) zero_le_one
  have hcoef : ‖ell‖ * ‖u‖ / |ell u| ≤ 1 / c :=
    (div_le_div_of_nonneg_right hprod (abs_nonneg _)).trans
      (div_le_div_of_nonneg_left zero_le_one hc cxY)
  exact (aes4 L ell x u hLu hell hA hL w).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hcoef) hA) (norm_nonneg _))
theorem svB (u v : F) {δ : ℝ}
    (hu : 1 / 2 ≤ ‖u‖) (hv : 1 / 2 ≤ ‖v‖)
    (hsum : ‖u + v‖ ^ 2 ≤ 4 * δ) (hδ : δ ≤ 1 / 16) :
    ⟪u, v⟫_ℝ ≤ -(1 / 8) := by
  rw [norm_add_sq_real] at hsum
  nlinarith [norm_nonneg u, norm_nonneg v]
end Poincare.InnerProductSpace
end
section
open Filter MeasureTheory Set
open scoped Topology intervalIntegral
namespace intervalIntegral
theorem yTp
    {T L : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {A B a b : ℝ} (hA : 0 ≤ A)
    (hT : Qb T (Icc a b)) (hL : Qb L (Icc a b))
    (hR : ∀ ε : ℝ, 0 < ε → Qb (R ε) (Icc a b))
    (yJ : ∀ ε : ℝ, 0 < ε → ∀ r ∈ Icc a b,
      0 ≤ R ε r - T r ∧ R ε r - T r ≤ ε * L r)
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ s t : ℝ,
      s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      R ε t - R ε s ≤ ∫ r in s..t, A * R ε r + B * L r)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    T t - T s ≤ ∫ r in s..t, A * T r + B * L r := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hTi : Qy T volume s t :=
    (hT.mono (by simpa only [uIcc_of_le hst] using hsub)).intervalIntegrable
  have hLi : Qy L volume s t :=
    (hL.mono (by simpa only [uIcc_of_le hst] using hsub)).intervalIntegrable
  let I : ℝ := ∫ r in s..t, A * T r + B * L r
  let C : ℝ := L s + A * ∫ r in s..t, L r
  have akM (ε : ℝ) (hε : 0 < ε) : T t - T s ≤ I + ε * C := by
    have hRi : Qy (R ε) volume s t :=
      ((hR ε hε).mono (by simpa only [uIcc_of_le hst] using hsub)).intervalIntegrable
    have hi : (∫ r in s..t, A * R ε r + B * L r) ≤
        I + (A * ε) * ∫ r in s..t, L r := by
      calc
        _ ≤ ∫ r in s..t, (A * T r + B * L r) + (A * ε) * L r := by
          apply integral_mono_on hst ((hRi.const_mul A).add (hLi.const_mul B))
            (((hTi.const_mul A).add (hLi.const_mul B)).add (hLi.const_mul (A * ε)))
          intro r hr
          have he := mul_le_mul_of_nonneg_left (yJ ε hε r (hsub hr)).2 hA
          nlinarith
        _ = I + (A * ε) * ∫ r in s..t, L r := by
          rw [integral_add ((hTi.const_mul A).add (hLi.const_mul B))
            (hLi.const_mul (A * ε)), integral_const_mul]
    have hb := hbound ε hε s t hs ht hst
    have he_s := (yJ ε hε s hs).2
    have oNI := (yJ ε hε t ht).1
    dsimp only [C]
    nlinarith
  have hlim : Tendsto (fun ε : ℝ ↦ I + ε * C) (𝓝[>] 0) (𝓝 I) := by
    have dOw : Tendsto (fun ε : ℝ ↦ I + ε * C) (𝓝 0) (𝓝 (I + 0 * C)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    have hlim' : Tendsto (fun ε : ℝ ↦ I + ε * C) (𝓝[>] 0) (𝓝 (I + 0 * C)) :=
      dOw.mono_left inf_le_left
    simpa only [zero_mul, add_zero] using hlim'
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact akM ε hε
end intervalIntegral
end
section
open MeasureTheory Set
open scoped intervalIntegral
namespace intervalIntegral
theorem yTr {u f : ℝ → ℝ} {a b : ℝ}
    (hf : Qb f (Icc a b))
    (hbound : ∀ s t : ℝ, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      u t - u s ≤ ∫ r in s..t, f r)
    {t : ℝ} (ht : t ∈ Ico a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → t + h ∈ Icc a b →
      (u (t + h) - u t) / h ≤ f t + ε := by
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨δ, hδ, lZ⟩ := Metric.continuousWithinAt_iff.mp (hf t ht') ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh hhδ hth
  have horder : t ≤ t + h := le_add_of_nonneg_right hh.le
  have hsub : Icc t (t + h) ⊆ Icc a b := Icc_subset_Icc ht.1 hth.2
  have hfi : Qy f volume t (t + h) :=
    (hf.mono (by simpa only [uIcc_of_le horder] using hsub)).intervalIntegrable
  have hi : (∫ r in t..t + h, f r) ≤ h * (f t + ε) := by
    calc
      _ ≤ ∫ _r in t..t + h, f t + ε := by
        apply integral_mono_on horder hfi intervalIntegrable_const
        intro r hr
        have hd : dist r t < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
          linarith [hr.2]
        have he := lZ (hsub hr) hd
        rw [Real.dist_eq] at he
        have he' := (abs_lt.mp he).2
        linarith
      _ = h * (f t + ε) := by simp [mul_add]
  apply (div_le_iff₀ hh).mpr
  have hb := hbound t (t + h) ht' hth horder
  nlinarith
end intervalIntegral
end
section
open MeasureTheory Set
open scoped intervalIntegral
theorem ContinuousOn.epT
    {X E : Type*} [Qd X] [Qa E] [Qc ℝ E]
    {μ : Measure ℝ} [NullSingletonClass μ] [IsLocallyFiniteMeasure μ]
    {s : Set X} {f : ℝ × X → E} (hf : Qb f (univ ×ˢ s)) (l r : ℝ) :
    Qb (fun t ↦ ∫ x in l..r, f (x, t) ∂μ) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (t : s) x ↦ f (x, t))
    (hf.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      (fun z ↦ ⟨mem_univ _, z.1.property⟩)) l r
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.Matrix
open scoped BigOperators Matrix.Norms.Elementwise
variable {n : Type*} [Fintype n] [DecidableEq n]
private def fBD : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ where
  toMultilinearMap := Matrix.detRowAlternating.toMultilinearMap
  cont := continuous_id.matrix_det
private theorem sjr (A B : Matrix n n ℝ) :
    (fBD.linearDeriv A) B = Matrix.trace (Matrix.adjugate A * B) := by
  change (fBD.linearDeriv (fun i j => A i j)) (fun i j => B i j) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i (B i)).det) = _
  trans ∑ i, ∑ j, A.adjugate j i * B i j
  · apply Finset.sum_congr rfl
    intro i _
    rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
      ← Matrix.adjugate_transpose]
    rfl
  · rw [Finset.sum_comm]
    rfl
theorem sjs (A B : Matrix n n ℝ) :
    fderiv ℝ Matrix.det A B = Matrix.trace (Matrix.adjugate A * B) := by
  change fderiv ℝ (fun a : n → n → ℝ => (Matrix.of a).det)
    (fun i j => A i j) (fun i j => B i j) = _
  have h := fBD.hasFDerivAt (fun i j => A i j)
  change Qn (fun a : n → n → ℝ => (Matrix.of a).det)
    (fBD.linearDeriv (fun i j => A i j)) (fun i j => A i j) at h
  rw [h.fderiv]
  exact sjr A B
theorem aeMo (A B : Matrix n n ℝ)
    (hA : IsUnit A.det) :
    fderiv ℝ Matrix.det A B = A.det * Matrix.trace (A⁻¹ * B) := by
  rw [sjs]
  have hadj : Matrix.adjugate A = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hA, one_smul]
  rw [hadj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem jnO {G : E → Matrix n n ℝ} {x : E}
    (hG : ∀ i j, Qj ℝ (fun y => G y i j) x) :
    Qj ℝ (fun y => (G y).det) x := by
  exact (fBD.hasFDerivAt (fun i j => G x i j)).differentiableAt.comp x
    (differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr (hG i))
theorem sjt {G : E → Matrix n n ℝ} {x : E}
    (hG : ∀ i j, Qj ℝ (fun y => G y i j) x)
    (hunit : IsUnit (G x).det) (v : E) :
    fderiv ℝ (fun y => (G y).det) x v =
      (G x).det * Matrix.trace ((G x)⁻¹ *
        Matrix.of (fun i j => fderiv ℝ (fun y => G y i j) x v)) := by
  have h := (fBD.hasFDerivAt (fun i j => G x i j)).comp x
    (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => (hG i j).hasFDerivAt)
  change Qn (fun y => (G y).det)
    ((fBD.linearDeriv (fun i j => G x i j)).comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        fderiv ℝ (fun y => G y i j) x)) x at h
  rw [h.fderiv]
  change (fBD.linearDeriv (fun i j => G x i j))
    (fun i j => fderiv ℝ (fun y => G y i j) x v) = _
  exact (sjr (G x)
    (Matrix.of (fun i j => fderiv ℝ (fun y => G y i j) x v))).trans
    ((sjs _ _).symm.trans
      (aeMo _ _ hunit))
private theorem sju {d : ℝ} (hd : 0 < d) (a : ℝ) :
    (1 / (2 * Real.sqrt d)) * (d * a) =
      (1 / 2) * a * Real.sqrt d := by
  have hs : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  have hdiv : d / Real.sqrt d = Real.sqrt d := by
    rw [eq_comm, eq_div_iff hs]
    exact Real.mul_self_sqrt hd.le
  calc
    (1 / (2 * Real.sqrt d)) * (d * a) = (d / Real.sqrt d) * ((1 / 2) * a) := by ring
    _ = (1 / 2) * a * Real.sqrt d := by rw [hdiv]; ring
theorem sHK {G : E → Matrix n n ℝ} {x : E}
    (hG : ∀ i j, Qj ℝ (fun y => G y i j) x)
    (hpos : 0 < (G x).det) (v : E) :
    fderiv ℝ (fun y => Real.sqrt (G y).det) x v =
      (1 / 2) * Matrix.trace ((G x)⁻¹ *
        Matrix.of (fun i j => fderiv ℝ (fun y => G y i j) x v)) *
        Real.sqrt (G x).det := by
  rw [_root_.fderiv_sqrt (jnO hG) (ne_of_gt hpos),
    smul_apply, smul_eq_mul, sjt hG (ne_of_gt hpos).isUnit]
  exact sju hpos _
theorem obD
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, Qf (fun s => G s i j) (G' i j) t)
    (hunit : IsUnit (G t).det) :
    Qf (fun s => (G s).det)
      ((G t).det * Matrix.trace ((G t)⁻¹ * G')) t := by
  have hdiff : ∀ i j, Qj ℝ (fun s => G s i j) t :=
    fun i j => (hG i j).differentiableAt
  have h := (jnO hdiff).hasDerivAt
  rw [deriv, sjt hdiff hunit] at h
  have dbG : Matrix.of (fun i j => fderiv ℝ (fun s => G s i j) t 1) = G' := by
    ext i j
    exact (hG i j).deriv
  rwa [dbG] at h
theorem phQ
    (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (hG : ∀ i j, Qf (fun s => G s i j) (G' i j) t)
    (hpos : 0 < (G t).det) :
    Qf (fun s => Real.sqrt (G s).det)
      ((1 / 2) * Matrix.trace ((G t)⁻¹ * G') * Real.sqrt (G t).det) t := by
  have hdet := obD G G' t hG (ne_of_gt hpos).isUnit
  have h := (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hdet
  rw [sju hpos] at h
  simpa only [Function.comp_def] using! h
end Poincare.Matrix
end
end
section
open Filter
open scoped Topology
namespace Poincare.Analysis
theorem aeMq (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℕ => Real.exp (-a * (m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ n) := by
  have hs := ((summable_nat_add_iff 1).mpr
    (Real.summable_pow_mul_exp_neg_nat_mul n ha)).mul_right (Real.exp a)
  apply hs.of_nonneg_of_le (fun _ => by positivity)
  intro m
  simp only [Nat.cast_add, Nat.cast_one]
  have hm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (show m ≤ m ^ 2 by simpa only [pow_two] using Nat.le_mul_self m)
  calc
    Real.exp (-a * (m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ n ≤
        Real.exp (-a * (m : ℝ)) * ((m : ℝ) + 1) ^ n := by
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
      exact mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr ha.le)
    _ = (((m : ℝ) + 1) ^ n * Real.exp (-a * ((m : ℝ) + 1))) * Real.exp a := by
      rw [mul_assoc, ← Real.exp_add]
      rw [mul_comm (Real.exp (-a * (m : ℝ)))]
      congr 2
      ring
noncomputable def edM (n : ℕ) (a : ℝ) : ℝ :=
  ∑' m : ℕ, Real.exp (-a * (m : ℝ) ^ 2) * ((m : ℝ) + 1) ^ n
theorem yBR (n : ℕ) (a : ℝ) : 0 ≤ edM n a :=
  tsum_nonneg (fun _ => by positivity)
end Poincare.Analysis
end
section
open scoped BigOperators
theorem MultilinearMap.yTY
    {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, Qa (E i)] [∀ i, Qc ℝ (E i)]
    {G : Type*} [SeminormedAddCommGroup G] [Qc ℝ G]
    (A : MultilinearMap ℝ E G) {K : ℝ}
    (hbound : ∀ w, (∀ i, ‖w i‖ ≤ 1) → ‖A w‖ ≤ K) (v : ∀ i, E i) :
    ‖A v‖ ≤ K * ∏ i, ‖v i‖ := by
  let w : ∀ i, E i := fun i => NormedSpace.normalize (v i)
  have hw (i : ι) : ‖w i‖ ≤ 1 := by
    simpa only [w, NormedSpace.normalize, Metric.mem_closedBall, dist_zero_right] using
      inv_norm_smul_mem_unitClosedBall (v i)
  have hv : (fun i => ‖v i‖ • w i) = v := by
    funext i
    exact NormedSpace.norm_smul_normalize (v i)
  have jg := A.map_smul_univ (fun i => ‖v i‖) w
  rw [hv] at jg
  have hnonneg : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  rw [jg, norm_smul_of_nonneg hnonneg, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hbound w hw) hnonneg
end
section
open Filter
open scoped Topology
namespace Poincare.Analysis
theorem ceV
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    {α : Type*} {l : Filter α} {f : α → E →L[ℝ] F} {g : E →L[ℝ] F}
    (h : ∀ i, Tendsto (fun a => f a (b i)) l (𝓝 (g (b i)))) :
    Tendsto f l (𝓝 g) := by
  let : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  let ev : (E →L[ℝ] F) →ₗ[ℝ] (ι → F) :=
    { toFun := fun A i => A (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro A B hAB
    apply ContinuousLinearMap.coe_injective
    exact b.ext (fun i => congrFun hAB i)
  have he := ev.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  apply he.isInducing.tendsto_nhds_iff.mpr
  exact tendsto_pi_nhds.mpr h
end Poincare.Analysis
end
section
set_option autoImplicit true
namespace Poincare
open Set Filter
open scoped _root_.Topology
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem qa2
    {a b : ℝ} {f g : ℝ → E}
    (hf : Qb f (Icc a b)) (hg : Qb g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qf f (g t) t) :
    ∀ t ∈ Ico a b, Qo f (g t) (Ici t) t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · have hab : a < b := ht.2
    have hgc : Jb g (Ici a) a := by
      simpa only [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab] using
        hg a ⟨le_rfl, hab.le⟩
    apply hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      ((hf a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT hab)
    apply (show Tendsto g (𝓝[>] a) (𝓝 (g a)) from
      hgc.mono Ioi_subset_Ici_self).congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs using (hd s hs).deriv.symm
  · exact (hd t ⟨hat, ht.2⟩).hasDerivWithinAt
end Poincare
end
section
namespace PoincareMT
open Filter Set
open scoped _root_.Topology
noncomputable def fBj (t z : ℝ) : ℝ :=
  -2 * Real.pi + 3 * z / (1 + 4 * t)
structure lkq (a b : ℝ) where
  ordered : a ≤ b
  f : ℝ → ℝ
  ffC : Qb f (Icc a b)
  G : ℝ → ℝ
  fNd : ∀ t, t ∈ Icc a b → 0 < 1 + 4 * t
  oNv : f a ≤ G a
  oNw : Qb G (Icc a b)
  icH : ∀ (s : ℝ), s ∈ Icc a b → s < b →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t, t ∈ Icc a b → s < t → t < s + δ →
        (f t - f s) / (t - s) ≤ fBj s (f s) + ε
  jzX : ∀ t, t ∈ Icc a b →
    Qo G (fBj t (G t)) (Icc a b) t
structure aexS {a b : ℝ}
    (I : lkq a b) where
  comparison : ∀ t, t ∈ Icc a b → I.f t ≤ I.G t
private lemma gja
    {f : ℝ → ℝ} {d : ℝ} {a b t : ℝ}
    (h : Qo f d (Icc a b) t) (ht : t ∈ Ico a b) :
    Qo f d (Ici t) t := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [ht.1]) ht.2, ?_⟩
  intro s hs
  exact ⟨ht.1.trans hs.2, le_of_lt hs.1.2⟩
private lemma aexT
    {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    (hpos : ∀ s, s ∈ Icc a b → 0 < 1 + 4 * s) :
    3 / (1 + 4 * t) ≤ 3 / (1 + 4 * a) := by
  have hta : a ≤ t := ht.1
  have ha : 0 < 1 + 4 * a := hpos a ⟨le_rfl, hab⟩
  have ht' : 0 < 1 + 4 * t := hpos t ht
  apply (div_le_div_iff₀ ht' ha).2
  nlinarith
theorem u3T : ∀ (a b : ℝ) (I : lkq a b),
    Nonempty (aexS I) := by
  intro a b I
  refine ⟨⟨?_⟩⟩
  rcases le_or_gt a b with hab | hba
  · have yI : ∀ s ∈ Ico a b, ∀ r, fBj s (I.f s) < r →
        ∃ᶠ z in 𝓝[>] s, slope I.f s z < r := by
      intro s hs r hr
      obtain ⟨δ, hδ, hquot⟩ := I.icH s (Ico_subset_Icc_self hs) hs.2
        ((r - fBj s (I.f s)) / 2) (by linarith)
      have hev : ∀ᶠ z in 𝓝[>] s, z ∈ Ioo s (min b (s + δ)) :=
        Ioo_mem_nhdsGT (lt_min hs.2 (by linarith))
      have hlt : ∀ᶠ z in 𝓝[>] s, (I.f z - I.f s) / (z - s) < r := by
        filter_upwards [hev] with z hz
        have hle := hquot z
          ⟨le_of_lt (lt_of_le_of_lt hs.1 hz.1),
            le_of_lt (lt_of_lt_of_le hz.2 (min_le_left _ _))⟩
          hz.1 (lt_of_lt_of_le hz.2 (min_le_right _ _))
        linarith
      simpa only [slope_def_field] using hlt.frequently
    have aexU : ∀ s ∈ Ico a b,
        Qo I.G (fBj s (I.G s)) (Ici s) s := by
      intro s hs
      exact gja
        (I.jzX s (Ico_subset_Icc_self hs)) hs
    have hle : ∀ t ∈ Icc a b, I.f t ≤ I.G t := by
      let k : ℝ := 3 / (1 + 4 * a) + 1
      have hk : 0 < k := by
        dsimp [k]
        have := I.fNd a ⟨le_rfl, hab⟩
        positivity
      have avZ : ∀ ε : ℝ, 0 < ε → ε * Real.exp (2 * k * (b - a)) ≤ 1 →
          ∀ t ∈ Icc a b, I.f t ≤ I.G t + ε * Real.exp (2 * k * (t - a)) := by
        intro ε hε au7 t ht
        refine image_le_of_liminf_slope_right_lt_deriv_boundary'
          (f := I.f) (f' := fun s => fBj s (I.f s))
          (B := fun s => I.G s + ε * Real.exp (2 * k * (s - a)))
          (B' := fun s => fBj s (I.G s) +
            ε * (Real.exp (2 * k * (s - a)) * (2 * k)))
          I.ffC ?_ ?_ ?_ ?_ ?_ ht
        · exact yI
        · simpa only [sub_self, mul_zero, Real.exp_zero, mul_one] using
            I.oNv.trans (le_add_of_nonneg_right hε.le)
        · exact I.oNw.add (by fun_prop)
        · intro s hs
          have hder : Qf (fun x : ℝ => ε * Real.exp (2 * k * (x - a)))
              (ε * (Real.exp (2 * k * (s - a)) * (2 * k))) s := by
            have hlin : Qf (fun x : ℝ => 2 * k * (x - a)) (2 * k) s := by
              simpa using ((hasDerivAt_id s).sub_const a).const_mul (2 * k)
            simpa [mul_assoc, mul_left_comm, mul_comm] using hlin.exp.const_mul ε
          exact (aexU s hs).add hder.hasDerivWithinAt
        · intro s hs kS
          have hsI : s ∈ Icc a b := Ico_subset_Icc_self hs
          have hE : 0 < Real.exp (2 * k * (s - a)) := Real.exp_pos _
          have hEa : 0 < ε * Real.exp (2 * k * (s - a)) := by positivity
          have hcoef : 3 / (1 + 4 * s) < 2 * k := by
            have afIU := aexT hab hsI I.fNd
            dsimp [k]
            linarith
          have hEq : I.f s - I.G s = ε * Real.exp (2 * k * (s - a)) := by
            linarith [kS]
          dsimp [fBj]
          have hden : 1 + 4 * s ≠ 0 := ne_of_gt (I.fNd s hsI)
          have cyh : 0 < 1 + 4 * s := I.fNd s hsI
          have aexV : 3 < 2 * k * (1 + 4 * s) :=
            (div_lt_iff₀ cyh).mp hcoef
          field_simp [hden]
          nlinarith [hEq, aexV, hEa, cyh]
      intro t ht
      refine le_of_forall_pos_le_add (fun δ hδ => ?_)
      have fqb : 0 < Real.exp (2 * k * (b - a)) := Real.exp_pos _
      let ε : ℝ := min (Real.exp (2 * k * (b - a)))⁻¹
        (δ / Real.exp (2 * k * (b - a)))
      have hε : 0 < ε := by
        dsimp [ε]
        exact lt_min (by positivity) (by positivity)
      have cQ : ε * Real.exp (2 * k * (b - a)) ≤ 1 := by
        dsimp [ε]
        calc
          min (Real.exp (2 * k * (b - a)))⁻¹
              (δ / Real.exp (2 * k * (b - a))) * Real.exp (2 * k * (b - a)) ≤
              (Real.exp (2 * k * (b - a)))⁻¹ * Real.exp (2 * k * (b - a)) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) fqb.le
          _ = 1 := inv_mul_cancel₀ fqb.ne'
      have hbar := avZ ε hε cQ t ht
      have b4C : ε * Real.exp (2 * k * (t - a)) ≤ δ := by
        have harg : 2 * k * (t - a) ≤ 2 * k * (b - a) := by nlinarith [ht.2]
        have hexp : Real.exp (2 * k * (t - a)) ≤ Real.exp (2 * k * (b - a)) :=
          Real.exp_le_exp.mpr harg
        dsimp [ε]
        calc
          min (Real.exp (2 * k * (b - a)))⁻¹
              (δ / Real.exp (2 * k * (b - a))) * Real.exp (2 * k * (t - a)) ≤
              (δ / Real.exp (2 * k * (b - a))) * Real.exp (2 * k * (b - a)) :=
            mul_le_mul (min_le_right _ _) hexp (by positivity) (by positivity)
          _ = δ := div_mul_cancel₀ δ fqb.ne'
      linarith
    exact hle
  · intro t ht
    exact absurd ht (by simp [Icc_eq_empty_of_lt hba])
end PoincareMT
end
section
set_option autoImplicit true
open scoped Topology NNReal
open Set Metric
noncomputable section
namespace Poincare.ODE.Linear
variable {E : Type*} [Qa E] [Qc ℝ E] [Qk E]
theorem sfV {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (x₀ : E) {K : ℝ≥0} (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (cQ : (b - a) * (K : ℝ) ≤ 1 / 2) :
    ∃ V : ℝ → E, V a = x₀ ∧
      ∀ t ∈ Icc a b, Qo V (A t (V t)) (Icc a b) t := by
  set gi9 : ℝ≥0 := 2 * (‖x₀‖₊ + 1) with aexI
  set L : ℝ≥0 := K * (‖x₀‖₊ + gi9) with hL
  have hPL : IsPicardLindelof (fun t x => A t x) (⟨a, by simp [hab]⟩ : Icc a b) x₀ gi9 0 L K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      exact ((A t).lipschitz.lipschitzOnWith).weaken (hK t ht)
    · intro x hx
      exact (hcont.clm_apply continuousOn_const)
    · intro t ht x hx
      rw [hL]
      push_cast
      calc ‖A t x‖ ≤ ‖A t‖ * ‖x‖ := (A t).le_opNorm x
        _ ≤ (K : ℝ) * ‖x‖ := by
              gcongr
              exact_mod_cast hK t ht
        _ ≤ (K : ℝ) * (‖x₀‖ + gi9) := by
              gcongr
              have : ‖x - x₀‖ ≤ (gi9 : ℝ) := by rw [← dist_eq_norm]; exact hx
              calc ‖x‖ = ‖x - x₀ + x₀‖ := by rw [sub_add_cancel]
                _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
                _ ≤ (gi9 : ℝ) + ‖x₀‖ := by gcongr
                _ = ‖x₀‖ + gi9 := by ring
        _ = (K : ℝ) * (‖x₀‖ + gi9) := by ring
    · have ht0 : (↑(⟨a, by simp [hab]⟩ : Icc a b) : ℝ) = a := rfl
      rw [ht0, sub_self, max_eq_left (by linarith : (0 : ℝ) ≤ b - a), hL, aexI]
      push_cast
      nlinarith [cQ, norm_nonneg x₀, K.coe_nonneg, sub_nonneg.mpr hab,
        mul_nonneg (sub_nonneg.mpr hab) K.coe_nonneg]
  obtain ⟨V, hV0, hVd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨V, hV0, hVd⟩
omit [Qk E] in
theorem aexJ {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (A : ℝ → E →L[ℝ] E) {V₁ V₂ : ℝ → E}
    (h₁ : ∀ t ∈ Icc a c, Qo V₁ (A t (V₁ t)) (Icc a c) t)
    (h₂ : ∀ t ∈ Icc c b, Qo V₂ (A t (V₂ t)) (Icc c b) t)
    (hjoin : V₂ c = V₁ c) :
    ∃ V : ℝ → E, V a = V₁ a ∧
      ∀ t ∈ Icc a b, Qo V (A t (V t)) (Icc a b) t := by
  set V : ℝ → E := fun t => if t ≤ c then V₁ t else V₂ t with hV
  have bWd : ∀ x, V x = if x ≤ c then V₁ x else V₂ x := fun x => by rw [hV]
  have hVc : V c = V₁ c := by rw [bWd, if_pos le_rfl]
  refine ⟨V, by rw [bWd, if_pos hac], fun t ht => ?_⟩
  rcases lt_trichotomy t c with htc | htc | htc
  ·
    have hVt : V t = V₁ t := by rw [bWd, if_pos (le_of_lt htc)]
    have hset : (Icc a c : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [isOpen_Iio.mem_nhds htc] with x hx
      simp only [Set.mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.trans hcb⟩, fun h => ⟨h.1, le_of_lt hx⟩⟩
    have hd := ((h₁ t ⟨ht.1, le_of_lt htc⟩).congr_set hset)
    have hVeq : V =ᶠ[𝓝[Icc a b] t] V₁ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htc)] with x hx
      rw [bWd, if_pos (le_of_lt hx)]
    rw [hVt]
    exact hd.congr_of_eventuallyEq hVeq hVt
  ·
    subst htc
    have hleft : Qo V (A t (V t)) (Icc a t) t := by
      have hd := h₁ t ⟨hac, le_rfl⟩
      rw [hVc]
      exact hd.congr (fun y hy => by rw [bWd, if_pos hy.2]) (by rw [bWd, if_pos le_rfl])
    have hright : Qo V (A t (V t)) (Icc t b) t := by
      have hd := h₂ t ⟨le_rfl, hcb⟩
      rw [hVc, ← hjoin]
      refine hd.congr (fun y hy => ?_) (by rw [bWd, if_pos le_rfl, hjoin])
      rcases le_or_gt y t with hyt | hyt
      · rw [bWd, if_pos hyt, le_antisymm hyt hy.1, hjoin]
      · rw [bWd, if_neg (not_le.mpr hyt)]
    have hu := hleft.union hright
    rwa [Set.Icc_union_Icc_eq_Icc hac hcb] at hu
  ·
    have hVt : V t = V₂ t := by rw [bWd, if_neg (not_le.mpr htc)]
    have hset : (Icc c b : Set ℝ) =ᶠ[𝓝 t] Icc a b := by
      rw [Filter.eventuallyEq_set]
      filter_upwards [isOpen_Ioi.mem_nhds htc] with x hx
      simp only [Set.mem_Icc]
      exact ⟨fun h => ⟨hac.trans h.1, h.2⟩, fun h => ⟨le_of_lt hx, h.2⟩⟩
    have hd := ((h₂ t ⟨le_of_lt htc, ht.2⟩).congr_set hset)
    have hVeq : V =ᶠ[𝓝[Icc a b] t] V₂ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds htc)] with x hx
      rw [bWd, if_neg (not_le.mpr hx)]
    rw [hVt]
    exact hd.congr_of_eventuallyEq hVeq hVt
theorem jkL {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (x₀ : E) {K : ℝ≥0} (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) :
    ∃ V : ℝ → E, V a = x₀ ∧
      ∀ t ∈ Icc a b, Qo V (A t (V t)) (Icc a b) t := by
  have hba : (0 : ℝ) ≤ b - a := sub_nonneg.mpr hab
  set N : ℕ := ⌈2 * (b - a) * (K : ℝ)⌉₊ + 1 with aexK
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have aF8 : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set s : ℕ → ℝ := fun i => a + (i : ℝ) * (b - a) / N with hs
  have hstep : (b - a) / N * (K : ℝ) ≤ 1 / 2 := by
    have hle : 2 * (b - a) * (K : ℝ) ≤ N := by
      rw [aexK]; push_cast; linarith [Nat.le_ceil (2 * (b - a) * (K : ℝ))]
    rw [div_mul_eq_mul_div, div_le_iff₀ aF8]
    nlinarith [hle]
  have hsN : s N = b := by
    simp only [hs]; field_simp; ring
  have sfW : ∀ i, a ≤ s i := fun i => by
    simp only [hs]
    have : (0 : ℝ) ≤ (i : ℝ) * (b - a) / N :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg i) hba) aF8.le
    linarith
  have hs_mono : ∀ i, s i ≤ s (i + 1) := fun i => by
    have hd : s (i + 1) - s i = (b - a) / N := by simp only [hs]; push_cast; ring
    have : (0 : ℝ) ≤ (b - a) / N := div_nonneg hba aF8.le
    linarith [hd, this]
  have aexL : ∀ i, i ≤ N → s i ≤ b := fun i hi => by
    simp only [hs]
    have key : (i : ℝ) * (b - a) / N ≤ b - a := by
      rw [div_le_iff₀ aF8]
      calc (i : ℝ) * (b - a) ≤ (N : ℝ) * (b - a) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hba
        _ = (b - a) * N := by ring
    linarith
  have aexM : ∀ i, (s (i + 1) - s i) * (K : ℝ) ≤ 1 / 2 := fun i => by
    have hd : s (i + 1) - s i = (b - a) / N := by simp only [hs]; push_cast; ring
    rw [hd]; exact hstep
  have aux : ∀ i, i ≤ N → ∃ V : ℝ → E, V a = x₀ ∧
      ∀ t ∈ Icc a (s i), Qo V (A t (V t)) (Icc a (s i)) t := by
    intro i
    induction i with
    | zero =>
      intro _
      have hs0 : s 0 = a := by simp [hs]
      obtain ⟨V, hV0, hVd⟩ := sfV (le_of_eq hs0.symm) A x₀
        (hcont.mono (by rw [hs0]; exact Icc_subset_Icc le_rfl hab))
        (fun t ht => hK t (by rw [hs0] at ht; exact ⟨ht.1, ht.2.trans hab⟩))
        (by rw [hs0, sub_self, zero_mul]; norm_num)
      exact ⟨V, hV0, hVd⟩
    | succ n ih =>
      intro hn
      obtain ⟨V₁, hV₁0, hV₁d⟩ := ih (Nat.le_of_succ_le hn)
      have hsub : Icc (s n) (s (n + 1)) ⊆ Icc a b :=
        Icc_subset_Icc (sfW n) (aexL (n + 1) hn)
      obtain ⟨V₂, hV₂0, hV₂d⟩ := sfV (hs_mono n) A (V₁ (s n))
        (hcont.mono hsub) (fun t ht => hK t (hsub ht)) (aexM n)
      obtain ⟨V, hVa, hVd⟩ := aexJ (sfW n) (hs_mono n) A
        hV₁d hV₂d hV₂0
      exact ⟨V, hVa.trans hV₁0, hVd⟩
  obtain ⟨V, hV0, hVd⟩ := aux N le_rfl
  rw [hsN] at hVd
  exact ⟨V, hV0, hVd⟩
def bET (A : ℝ → E →L[ℝ] E) (a b : ℝ) (V : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, Qo V (A t (V t)) (Icc a b) t
omit [Qk E] in
theorem bET.continuousOn {A : ℝ → E →L[ℝ] E} {a b : ℝ} {V : ℝ → E}
    (h : bET A a b V) : Qb V (Icc a b) :=
  fun t ht => (h t ht).continuousWithinAt
theorem kDg {a b t : ℝ} (ht : t ∈ Ico a b) : Icc a b ∈ 𝓝[≥] t := by
  refine mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, ht.2, ?_⟩
  rintro x ⟨hxb, hxt⟩
  exact ⟨le_trans ht.1 hxt, le_of_lt hxb⟩
theorem sfX {a b t : ℝ} (ht : t ∈ Ioc a b) : Icc a b ∈ 𝓝[≤] t := by
  refine mem_nhdsWithin.mpr ⟨Ioi a, isOpen_Ioi, ht.1, ?_⟩
  rintro x ⟨hxa, hxt⟩
  exact ⟨le_of_lt hxa, le_trans hxt ht.2⟩
omit [Qk E] in
theorem bET.fDe {A : ℝ → E →L[ℝ] E} {a b : ℝ} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) {V W : ℝ → E}
    (hV : bET A a b V) (hW : bET A a b W) (ha : V a = W a) :
    EqOn V W (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_right
    (v := fun t x => A t x) (s := fun _ => univ)
    (fun t ht => ((A t).lipschitz.lipschitzOnWith).weaken (hK t ⟨ht.1, ht.2.le⟩))
    hV.continuousOn
    (fun t ht => (hV t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (kDg ht))
    (fun _ _ => mem_univ _)
    hW.continuousOn
    (fun t ht => (hW t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (kDg ht))
    (fun _ _ => mem_univ _) ha
omit [Qk E] in
theorem bET.jkM {A : ℝ → E →L[ℝ] E} {a b : ℝ} {K : ℝ≥0}
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) {V W : ℝ → E}
    (hV : bET A a b V) (hW : bET A a b W) (hb : V b = W b) :
    EqOn V W (Icc a b) :=
  ODE_solution_unique_of_mem_Icc_left
    (v := fun t x => A t x) (s := fun _ => univ)
    (fun t ht => ((A t).lipschitz.lipschitzOnWith).weaken (hK t ⟨ht.1.le, ht.2⟩))
    hV.continuousOn
    (fun t ht => (hV t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin (sfX ht))
    (fun _ _ => mem_univ _)
    hW.continuousOn
    (fun t ht => (hW t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin (sfX ht))
    (fun _ _ => mem_univ _) hb
omit [Qk E] in
theorem bET.add {A : ℝ → E →L[ℝ] E} {a b : ℝ} {V W : ℝ → E}
    (hV : bET A a b V) (hW : bET A a b W) : bET A a b (V + W) := by
  intro t ht
  have h := (hV t ht).add (hW t ht)
  simpa only [Pi.add_apply, map_add] using h
omit [Qk E] in
theorem bET.const_smul {A : ℝ → E →L[ℝ] E} {a b : ℝ} (c : ℝ) {V : ℝ → E}
    (hV : bET A a b V) : bET A a b (c • V) := by
  intro t ht
  have h := (hV t ht).const_smul c
  simpa only [Pi.smul_apply, ContinuousLinearMap.map_smul] using h
variable {A : ℝ → E →L[ℝ] E} {a b : ℝ} {K : ℝ≥0}
noncomputable def bTH (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (x₀ : E) : ℝ → E :=
  Classical.choose (jkL hab A x₀ hcont hK)
theorem fTr (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (x₀ : E) : bTH hab hcont hK x₀ a = x₀ :=
  (Classical.choose_spec (jkL hab A x₀ hcont hK)).1
theorem dDy (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (x₀ : E) : bET A a b (bTH hab hcont hK x₀) :=
  (Classical.choose_spec (jkL hab A x₀ hcont hK)).2
theorem wkV (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (x y : E) {t : ℝ} (ht : t ∈ Icc a b) :
    bTH hab hcont hK (x + y) t = bTH hab hcont hK x t + bTH hab hcont hK y t := by
  have oC : bTH hab hcont hK (x + y) a =
      (bTH hab hcont hK x + bTH hab hcont hK y) a := by
    simp [fTr]
  have heq := bET.fDe hK (dDy hab hcont hK (x + y))
    ((dDy hab hcont hK x).add (dDy hab hcont hK y)) oC ht
  simpa only [Pi.add_apply] using heq
theorem wkW (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (c : ℝ) (x : E) {t : ℝ} (ht : t ∈ Icc a b) :
    bTH hab hcont hK (c • x) t = c • bTH hab hcont hK x t := by
  have oC : bTH hab hcont hK (c • x) a =
      (c • bTH hab hcont hK x) a := by
    simp [fTr]
  have heq := bET.fDe hK (dDy hab hcont hK (c • x))
    ((dDy hab hcont hK x).const_smul c) oC ht
  simpa only [Pi.smul_apply] using heq
noncomputable def aexR (hab : a ≤ b) (hcont : Qb A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) : E →ₗ[ℝ] E where
  toFun x₀ := bTH hab hcont hK x₀ b
  map_add' x y := by
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hleft : bTH hab hcont hK (x + y) a
        = (bTH hab hcont hK x + bTH hab hcont hK y) a := by
      simp only [Pi.add_apply, fTr]
    have heq := bET.fDe hK (dDy hab hcont hK (x + y))
      ((dDy hab hcont hK x).add (dDy hab hcont hK y)) hleft hb
    simpa only [Pi.add_apply] using heq
  map_smul' c x := by
    have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hleft : bTH hab hcont hK (c • x) a = (c • bTH hab hcont hK x) a := by
      simp only [Pi.smul_apply, fTr]
    have heq := bET.fDe hK (dDy hab hcont hK (c • x))
      ((dDy hab hcont hK x).const_smul c) hleft hb
    simpa only [RingHom.id_apply, Pi.smul_apply] using heq
@[simp] theorem afIT (hab : a ≤ b) (hcont : ContinuousOn A (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖A t‖₊ ≤ K) (x₀ : E) :
    aexR hab hcont hK x₀ = bTH hab hcont hK x₀ b := rfl
end Poincare.ODE.Linear
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology
namespace Poincare.ODE.aOT
theorem aeyv
    {r R h a b : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (ha : |a| ≤ r) (hb : |b| ≤ r) :
    ∃ (W : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ),
      Qh ℝ ∞ W ∧ Qh ℝ ∞ γ ∧
      (∀ z, (W z).2 = 1) ∧
      (∀ z, R ≤ |z.1| ∨ h ≤ |z.2| → W z = (0, 1)) ∧
      (∀ t, Qf γ (W (γ t)) t) ∧
      (∀ t, (γ t).2 = t ∧ |(γ t).1| ≤ r) ∧
      (∀ t, t ≤ -h → γ t = (b, t)) ∧
      (∀ t, h ≤ t → γ t = (a, t)) := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition (t / h + 1 / 2)
  have hθ : Qh ℝ ∞ θ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.div_const h).add contDiff_const)
  have pgp (t : ℝ) (ht : t < -h / 2) : θ t = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    have : t / h < -(1 / 2 : ℝ) := (div_lt_iff₀ hh).mpr (by linarith)
    linarith
  have pgq (t : ℝ) (ht : h / 2 < t) : θ t = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have : (1 / 2 : ℝ) < t / h := (lt_div_iff₀ hh).mpr (by linarith)
    linarith
  let u : ℝ → ℝ := fun t => b + (a - b) * θ t
  have hu : Qh ℝ ∞ u := contDiff_const.add (contDiff_const.mul hθ)
  have cOh (t : ℝ) : |u t| ≤ r := by
    have ht0 : 0 ≤ θ t := Real.smoothTransition.nonneg _
    have ht1 : θ t ≤ 1 := Real.smoothTransition.le_one _
    obtain ⟨ha0, ha1⟩ := abs_le.mp ha
    obtain ⟨hb0, hb1⟩ := abs_le.mp hb
    dsimp only [u]
    rw [abs_le]
    constructor <;> nlinarith
  have siP (t : ℝ) (ht : t < -h / 2) : u t = b := by simp [u, pgp t ht]
  have siQ (t : ℝ) (ht : h / 2 < t) : u t = a := by simp [u, pgq t ht]
  have aeKB (t : ℝ) (ht : h ≤ |t|) : deriv u t = 0 := by
    rcases le_abs.mp ht with ht | ht
    · have hlt : h / 2 < t := by linarith
      have heq : u =ᶠ[𝓝 t] fun _ => a := by
        filter_upwards [eventually_gt_nhds hlt] with s hs
        exact siQ s hs
      exact heq.deriv_eq.trans (deriv_const t a)
    · have hlt : t < -h / 2 := by linarith
      have heq : u =ᶠ[𝓝 t] fun _ => b := by
        filter_upwards [eventually_lt_nhds hlt] with s hs
        exact siP s hs
      exact heq.deriv_eq.trans (deriv_const t b)
  let χ : Jc (0 : ℝ) := ⟨r, R, hr, hrR⟩
  have hχu (t : ℝ) : χ (u t) = 1 := χ.one_of_mem_closedBall
    (by simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using cOh t)
  let W : ℝ × ℝ → ℝ × ℝ := fun z => (χ z.1 * deriv u z.2, 1)
  let γ : ℝ → ℝ × ℝ := fun t => (u t, t)
  refine ⟨W, γ, ?_, hu.prodMk contDiff_id, fun _ => rfl, ?_, ?_,
    fun t => ⟨rfl, cOh t⟩, ?_, ?_⟩
  · exact ((χ.contDiff.comp contDiff_fst).mul
      ((contDiff_infty_iff_deriv.mp hu).2.comp contDiff_snd)).prodMk contDiff_const
  · intro z hz
    rcases hz with hz | hz
    · have hc : χ z.1 = 0 := χ.zero_of_le_dist (by simpa [Real.dist_eq] using hz)
      simp [W, hc]
    · simp [W, aeKB z.2 hz]
  · intro t
    simpa only [W, γ, hχu, one_mul, id_eq] using
      ((hu.differentiable (by simp) t).hasDerivAt.prodMk (hasDerivAt_id t))
  · intro t ht
    exact Prod.ext (siP t (by linarith)) rfl
  · intro t ht
    exact Prod.ext (siQ t (by linarith)) rfl
end Poincare.ODE.aOT
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Poincare.ODE.aOT
theorem aeyw
    {E F : Type*} [Qa E] [Qc ℝ E]
    [Qa F] [Qc ℝ F]
    (e : Qq E F)
    (he : Qm ℝ ∞ e e.source)
    (hi : Qm ℝ ∞ e.symm e.target)
    {V : F → F} (hV : Qh ℝ ∞ V) (hVne : ∀ x, V x ≠ 0)
    {v : E} (hv : ∀ y ∈ e.source, fderiv ℝ e y v = V (e y))
    {K : Set E} (hK : Qv K) (hKs : K ⊆ e.source)
    {W : E → E} (hW : Qh ℝ ∞ W) (bxy : ∀ y, W y ≠ 0)
    (ggN : ∀ y, y ∉ K → W y = v) :
    ∃ Z : F → F,
      Qh ℝ ∞ Z ∧
      (∀ x, Z x ≠ 0) ∧
      (∀ x, x ∉ e '' K → Z x = V x) ∧
      ∀ y ∈ e.source, Z (e y) = fderiv ℝ e y (W y) := by
  classical
  let Z : F → F := fun x =>
    if x ∈ e.target then fderiv ℝ e (e.symm x) (W (e.symm x)) else V x
  have aeKE (y : E) (hy : y ∈ e.source) :
      Z (e y) = fderiv ℝ e y (W y) := by
    simp only [Z, if_pos (e.map_source hy), e.left_inv hy]
  have kDk (x : F) (hx : x ∉ e '' K) : Z x = V x := by
    by_cases hxt : x ∈ e.target
    · have hyK : e.symm x ∉ K := by
        intro hy
        exact hx ⟨e.symm x, hy, e.right_inv hxt⟩
      simp only [Z, if_pos hxt, ggN _ hyK]
      rw [hv _ (e.map_target hxt), e.right_inv hxt]
    · simp only [Z, if_neg hxt]
  have aB9 : IsClosed (e '' K) :=
    (hK.image_of_continuousOn (he.continuousOn.mono hKs)).isClosed
  refine ⟨Z, ?_, ?_, kDk, aeKE⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ e.target
    · have hye : Qs ℝ ∞ e (e.symm x) :=
        he.contDiffAt (e.open_source.mem_nhds (e.map_target hx))
      have hxi : Qs ℝ ∞ e.symm x :=
        hi.contDiffAt (e.open_target.mem_nhds hx)
      have hs : Qs ℝ ∞
          (fun z => fderiv ℝ e (e.symm z) (W (e.symm z))) x :=
        ((hye.fderiv_right (by simp)).clm_apply hW.contDiffAt).comp x hxi
      apply hs.congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hx] with z hz
      exact if_pos hz
    · have hxK : x ∉ e '' K := by
        rintro ⟨y, hy, rfl⟩
        exact hx (e.map_source (hKs hy))
      apply hV.contDiffAt.congr_of_eventuallyEq
      filter_upwards [aB9.isOpen_compl.mem_nhds hxK] with z hz
      exact kDk z hz
  · intro x
    by_cases hx : x ∈ e.target
    · let y := e.symm x
      have hy : y ∈ e.source := e.map_target hx
      have hde := (he.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt
        (by simp)
      have hdi := (hi.contDiffAt (e.open_target.mem_nhds (e.map_source hy))).differentiableAt
        (by simp)
      have hid : Qn (fun z => e.symm (e z))
          (ContinuousLinearMap.id ℝ E) y :=
        (hasFDerivAt_id y).congr_of_eventuallyEq (e.eventually_left_inverse hy)
      have hleft := (hdi.hasFDerivAt.comp y hde.hasFDerivAt).unique hid
      intro hzero
      have fdZ : fderiv ℝ e y (W y) = 0 := by
        simpa only [Z, if_pos hx] using hzero
      have hwy := congrArg (fun L : E →L[ℝ] E => L (W y)) hleft
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        fdZ, map_zero] at hwy
      exact bxy y hwy.symm
    · simpa only [Z, if_neg hx] using hVne x
end Poincare.ODE.aOT
end
end
section
set_option autoImplicit true
noncomputable section
open Set Function Filter Metric
open scoped Topology NNReal
namespace Poincare.ODE
variable {E : Type*} [Qa E] [Qc ℝ E]
def bZn
    (f : ℝ → E → E) (α : ℝ → E) (δ : E) (t₀ : ℝ) (y : ℝ → E) (s : Set ℝ) : Prop :=
  y t₀ = δ ∧
    ∀ t ∈ s, Qo y ((fderiv ℝ (f t) (α t)) (y t)) s t
namespace bZn
variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ} {y : ℝ → E} {s : Set ℝ}
lemma continuousOn (hy : bZn f α δ t₀ y s) : Qb y s :=
  fun t ht => (hy.2 t ht).continuousWithinAt
end bZn
namespace aeFx
end aeFx
section Linearization
variable {f : ℝ → E → E} {α : ℝ → E} {s : Set ℝ} {u : Set E}
lemma shR {f : ℝ → E → E} {p : ℝ × E}
    (jch : Qj ℝ (uncurry f) p) :
    fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have aeFy : Qn (uncurry f) (fderiv ℝ (uncurry f) p) p :=
    jch.hasFDerivAt
  have hg : Qn (fun y : E => ((p.1 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
    have h1 : Qn (fun _ : E => (p.1 : ℝ)) (0 : E →L[ℝ] ℝ) p.2 :=
      hasFDerivAt_const _ _
    have h2 : Qn (fun y : E => y) (ContinuousLinearMap.id ℝ E) p.2 :=
      hasFDerivAt_id _
    have h3 := h1.prodMk h2
    have : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
        = ContinuousLinearMap.inr ℝ ℝ E := by
      ext y <;> simp
    rw [this] at h3
    exact h3
  have hp_eq : ((p.1 : ℝ), p.2) = p := by ext <;> rfl
  have aeFz :
      Qn (uncurry f) (fderiv ℝ (uncurry f) p)
        ((fun y : E => ((p.1 : ℝ), y)) p.2) := by
    change Qn (uncurry f) (fderiv ℝ (uncurry f) p) ((p.1, p.2))
    rw [hp_eq]
    exact aeFy
  have shS :
      Qn ((uncurry f) ∘ (fun y : E => ((p.1 : ℝ), y)))
        ((fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
    HasFDerivAt.comp p.2 aeFz hg
  have aeFA : (uncurry f) ∘ (fun y : E => ((p.1 : ℝ), y)) = f p.1 := by
    funext y; rfl
  rw [aeFA] at shS
  exact shS.fderiv
lemma kDt
    (hf : Qm ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u) :
    Qb (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (s ×ˢ u) := by
  have shT : IsOpen (s ×ˢ u) := hs.prod hu
  have aeFB :
      Qb (fun p : ℝ × E => fderiv ℝ (uncurry f) p) (s ×ˢ u) :=
    hf.continuousOn_fderiv_of_isOpen shT le_rfl
  have aeFC :
      EqOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2)
        (fun p : ℝ × E =>
          (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E))
        (s ×ˢ u) := by
      intro p hp
      have nHC : (s ×ˢ u) ∈ 𝓝 p := shT.mem_nhds hp
      have jch : Qj ℝ (uncurry f) p :=
        ((hf.contDiffAt nHC).differentiableAt one_ne_zero)
      exact shR jch
  have nHD :
      Qb (fun p : ℝ × E =>
        (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (s ×ˢ u) := by
    have lnQ : Qp
        (fun M : (ℝ × E) →L[ℝ] E => M.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
      exact Continuous.clm_comp_const continuous_id (ContinuousLinearMap.inr ℝ ℝ E)
    exact lnQ.comp_continuousOn aeFB
  exact nHD.congr aeFC
end Linearization
section Uniqueness
end Uniqueness
section Existence
end Existence
section Linearity
variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}
theorem bZn.linear_combination
    {δ₁ δ₂ : E} {c₁ c₂ : ℝ} {y₁ y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : bZn f α δ₁ t₀ y₁ s)
    (h₂ : bZn f α δ₂ t₀ y₂ s) :
    bZn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun t => c₁ • y₁ t + c₂ • y₂ t) s := by
  refine ⟨?_, ?_⟩
  · simp [h₁.1, h₂.1]
  · intro t ht
    have hd₁ := h₁.2 t ht
    have hd₂ := h₂.2 t ht
    have aeFD : Qo (fun t => c₁ • y₁ t + c₂ • y₂ t)
        (c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t)) + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t))) s t :=
      (hd₁.const_smul c₁).add (hd₂.const_smul c₂)
    have hlin :
        (fderiv ℝ (f t) (α t)) (c₁ • y₁ t + c₂ • y₂ t)
          = c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t))
              + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t)) := by
      simp [map_add]
    rw [hlin]
    exact aeFD
end Linearity
end Poincare.ODE
end
end
section
set_option autoImplicit true
namespace Poincare
open Set
theorem aexn
    {f f' : ℝ → ℝ} {s : Set ℝ} {C x y : ℝ}
    (hs : Convex ℝ s) (hpos : ∀ t ∈ s, 0 < f t)
    (hderiv : ∀ t ∈ s, Qo f (f' t) s t)
    (hbound : ∀ t ∈ s, |f' t| ≤ C * f t)
    (hx : x ∈ s) (hy : y ∈ s) :
    |Real.log (f y) - Real.log (f x)| ≤ C * |y - x| := by
  have hlog : ∀ t ∈ s,
      Qo (fun u ↦ Real.log (f u)) (f' t / f t) s t := by
    intro t ht
    exact (hderiv t ht).log (ne_of_gt (hpos t ht))
  have hquot : ∀ t ∈ s, ‖f' t / f t‖ ≤ C := by
    intro t ht
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hpos t ht)]
    exact (div_le_iff₀ (hpos t ht)).2 (hbound t ht)
  simpa only [Real.norm_eq_abs] using
    hs.norm_image_sub_le_of_norm_hasDerivWithin_le hlog hquot hx hy
theorem osX
    {f f' : ℝ → ℝ} {s : Set ℝ} {C x y : ℝ}
    (hs : Convex ℝ s) (hpos : ∀ t ∈ s, 0 < f t)
    (hderiv : ∀ t ∈ s, Qo f (f' t) s t)
    (hbound : ∀ t ∈ s, |f' t| ≤ C * f t)
    (hx : x ∈ s) (hy : y ∈ s) :
    Real.exp (-C * |y - x|) * f x ≤ f y ∧
      f y ≤ Real.exp (C * |y - x|) * f x := by
  have hlog := abs_le.mp
    (aexn hs hpos hderiv hbound hx hy)
  constructor
  · have h : -C * |y - x| + Real.log (f x) ≤ Real.log (f y) := by
      linarith [hlog.1]
    simpa only [Real.exp_add, Real.exp_log (hpos x hx), Real.exp_log (hpos y hy)]
      using Real.exp_le_exp.mpr h
  · have h : Real.log (f y) ≤ C * |y - x| + Real.log (f x) := by
      linarith [hlog.2]
    simpa only [Real.exp_add, Real.exp_log (hpos x hx), Real.exp_log (hpos y hy)]
      using Real.exp_le_exp.mpr h
end Poincare
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Poincare.ODE.Parameter
variable {P F : Type*} [Qa P] [Qc ℝ P]
  [Qa F] [Qc ℝ F]
def bRB (f : ℝ × P → F) (z : ℝ × P) : P →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ P)
def ckF (f : ℝ × P → F) (z : ℝ × P) : F := fderiv ℝ f z (1, 0)
theorem sfU {f : ℝ × P → F} {t : ℝ} {p : P}
    (hf : Qj ℝ f (t, p)) :
    bRB f (t, p) = fderiv ℝ (fun q => f (t, q)) p := by
  exact (hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)).fderiv.symm
theorem os3 {f : ℝ × P → F} {t : ℝ} {p : P}
    (hf : Qj ℝ f (t, p)) :
    ckF f (t, p) = deriv (fun s => f (s, p)) t := by
  convert (hf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t p)).hasDerivAt.deriv.symm
    using 1 <;> rfl
theorem aexB {f : ℝ × P → F} {t : ℝ} {p : P}
    (hf : Qs ℝ 2 f (t, p)) :
    Qf (fun s => bRB f (s, p))
      (bRB (ckF f) (t, p)) t := by
  have hD : Qn (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (t, p)) (t, p) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hP := hD.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ ℝ P) (t, p))
  have hT := hD.clm_apply (hasFDerivAt_const (1, (0 : P)) (t, p))
  have htime : fderiv ℝ (ckF f) (t, p) =
      (fderiv ℝ (fderiv ℝ f) (t, p)).flip (1, 0) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (1, 0)) (t, p) = _
    simpa using hT.fderiv
  have h := (hP.comp t (hasFDerivAt_prodMk_left t p)).hasDerivAt
  convert h using 1 <;> try rfl
  rw [bRB, htime]
  ext v
  simpa using (hf.isSymmSndFDerivAt (by norm_num)).eq (0, v) (1, 0)
theorem jbI {f : ℝ × P → F} {W : Set (ℝ × P)}
    (hW : IsOpen W) (hf : Qm ℝ ∞ f W) :
    Qm ℝ ∞ (bRB f) W := by
  exact ((contDiffOn_infty_iff_fderiv_of_isOpen hW).mp hf).2.clm_comp contDiffOn_const
theorem aexC
    {f b : ℝ × P → F} {A : ℝ × P → F →L[ℝ] F} {W : Set (ℝ × P)}
    (hW : IsOpen W) (hf : Qm ℝ 2 f W) {t : ℝ} {p : P}
    (hz : (t, p) ∈ W) (hA : Qj ℝ A (t, p))
    (hb : Qj ℝ b (t, p))
    (azn : ∀ z ∈ W, ckF f z = A z (f z) + b z) :
    Qf (fun s => bRB f (s, p))
      ((A (t, p)).comp (bRB f (t, p)) +
        (bRB A (t, p)).flip (f (t, p)) + bRB b (t, p)) t := by
  have hfz := (hf (t, p) hz).contDiffAt (hW.mem_nhds hz)
  have heq : ckF f =ᶠ[𝓝 (t, p)] fun z => A z (f z) + b z := by
    filter_upwards [hW.mem_nhds hz] with z hz
    exact azn z hz
  have hprod : Qn (fun z => A z (f z) + b z)
      ((A (t, p)).comp (fderiv ℝ f (t, p)) +
        (fderiv ℝ A (t, p)).flip (f (t, p)) + fderiv ℝ b (t, p)) (t, p) :=
    (hA.hasFDerivAt.clm_apply
      (hfz.differentiableAt (by norm_num)).hasFDerivAt).add hb.hasFDerivAt
  have hderiv := (aexB hfz)
  apply hderiv.congr_deriv
  unfold bRB
  rw [heq.fderiv_eq, hprod.fderiv]
  ext v
  simp
end Poincare.ODE.Parameter
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff NNReal
namespace Poincare.ODE.Parameter
variable {F : Type*} [Qa F] [Qc ℝ F]
variable [Qk F]
theorem p3z
    {f : F → F} {z₀ : F} (hf : Qs ℝ 1 f z₀)
    {U : Set F} (hU : U ∈ 𝓝 z₀) :
    ∃ (r ε : ℝ) (Z : F → ℝ → F) (L : ℝ≥0), 0 < r ∧ 0 < ε ∧
      (∀ z ∈ closedBall z₀ r,
        Z z 0 = z ∧
        (∀ t ∈ Icc (-ε) ε, Qo (Z z) (f (Z z t)) (Icc (-ε) ε) t) ∧
        (∀ t ∈ Icc (-ε) ε, Z z t ∈ U)) ∧
      (∀ t ∈ Icc (-ε) ε, Qw L (Z · t) (closedBall z₀ r)) := by
  classical
  obtain ⟨ε₁, hε₁, a, r₁, L₀, K, hr₁, hpl⟩ := IsPicardLindelof.of_contDiffAt_one hf
  have k9x := hpl 0
  obtain ⟨Z, hZ, L, zO⟩ :=
    k9x.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hU
  have hZ₀ := hZ z₀ (mem_closedBall_self hr₁.le)
  have aex3 : (0 : ℝ) ∈ Icc (0 - ε₁) (0 + ε₁) := by
    constructor <;> [linarith; linarith]
  have nym : Jb (Z z₀) (Icc (0 - ε₁) (0 + ε₁)) 0 := by
    have := (hZ₀.2 0 aex3).continuousWithinAt
    exact this
  have c1c : Z z₀ 0 = z₀ := hZ₀.1
  have kF : (0 : ℝ) < δ / 2 := by positivity
  have hev : ∀ᶠ t in 𝓝[Icc (0 - ε₁) (0 + ε₁)] (0 : ℝ),
      Z z₀ t ∈ ball z₀ (δ / 2) := by
    have : ball z₀ (δ / 2) ∈ 𝓝 (Z z₀ 0) := by
      rw [c1c]
      exact ball_mem_nhds z₀ kF
    exact nym.eventually_mem this
  obtain ⟨η, hη, kUG⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set r : ℝ := min r₁ (δ / (2 * (L + 1))) with afIV
  set ε : ℝ := min (min ε₁ (η / 2)) 1 with afIW
  have hrpos : 0 < r := lt_min hr₁ (by positivity)
  have hεpos : 0 < ε := lt_min (lt_min hε₁ (by positivity)) one_pos
  have hεε₁ : ε ≤ ε₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have g2a : Icc (-ε) ε ⊆ Icc (0 - ε₁) (0 + ε₁) := by
    apply Icc_subset_Icc <;> [linarith; linarith]
  have hrr₁ : r ≤ r₁ := min_le_left _ _
  have sfZ : closedBall z₀ r ⊆ closedBall z₀ r₁ :=
    closedBall_subset_closedBall hrr₁
  refine ⟨r, ε, Z, L, hrpos, hεpos, ?_, ?_⟩
  · intro z hz
    have hz₁ : z ∈ closedBall z₀ r₁ := sfZ hz
    obtain ⟨hz0, hzd⟩ := hZ z hz₁
    refine ⟨hz0, fun t ht => (hzd t (g2a ht)).mono g2a, ?_⟩
    intro t ht
    have htmem : t ∈ Icc (0 - ε₁) (0 + ε₁) := g2a ht
    have aex4 := zO t htmem
    have hd1 : dist (Z z t) (Z z₀ t) ≤ L * dist z z₀ := by
      have := aex4.dist_le_mul z hz₁ z₀ (mem_closedBall_self hr₁.le)
      simpa using this
    have hd1' : dist (Z z t) (Z z₀ t) ≤ L * r := by
      refine hd1.trans ?_
      have : dist z z₀ ≤ r := mem_closedBall.mp hz
      exact mul_le_mul_of_nonneg_left this L.coe_nonneg
    have htη : t ∈ ball (0 : ℝ) η := by
      rw [mem_ball, Real.dist_eq, sub_zero]
      have h1 : |t| ≤ ε := abs_le.mpr ⟨ht.1, ht.2⟩
      have h2 : ε ≤ η / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    have hd2 : Z z₀ t ∈ ball z₀ (δ / 2) := kUG ⟨htη, htmem⟩
    have hLr : (L : ℝ) * r ≤ δ / 2 := by
      have bxh : r ≤ δ / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      have hpos : (0 : ℝ) < 2 * ((L : ℝ) + 1) := by positivity
      have h1 : (L : ℝ) * r ≤ (L : ℝ) * (δ / (2 * ((L : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left bxh L.coe_nonneg
      have h2 : (L : ℝ) * (δ / (2 * ((L : ℝ) + 1))) ≤ δ / 2 := by
        have hc0 : (0 : ℝ) ≤ δ / (2 * ((L : ℝ) + 1)) := by positivity
        have hcδ : δ / (2 * ((L : ℝ) + 1)) * (2 * ((L : ℝ) + 1)) = δ :=
          div_mul_cancel₀ δ (ne_of_gt hpos)
        nlinarith [L.coe_nonneg, hc0, hcδ]
      linarith
    apply hδU
    have : dist (Z z t) z₀ ≤ dist (Z z t) (Z z₀ t) + dist (Z z₀ t) z₀ :=
      dist_triangle _ _ _
    have hlt : dist (Z z t) z₀ < δ := by
      have h2 := mem_ball.mp hd2
      calc dist (Z z t) z₀ ≤ dist (Z z t) (Z z₀ t) + dist (Z z₀ t) z₀ := this
        _ ≤ L * r + dist (Z z₀ t) z₀ := by linarith
        _ < δ / 2 + δ / 2 := by linarith
        _ = δ := by ring
    exact mem_ball.mpr hlt
  · intro t ht
    exact (zO t (g2a ht)).mono sfZ
end Poincare.ODE.Parameter
end
end
section
open Set MeasureTheory
open scoped intervalIntegral
namespace Poincare.ODE
theorem jim
    {a b : ℝ} (hab : a ≤ b) {f f' q : ℝ → ℝ}
    (hf : Qb f (Icc a b)) (hq : Qb q (Ioo a b))
    (kDh : Qy q volume a b)
    (hf' : ∀ t ∈ Ioo a b, Qf f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + q t * f t) :
    f a * Real.exp (-(∫ t in a..b, q t)) ≤ f b := by
  let Q : ℝ → ℝ := fun t ↦ ∫ s in a..t, q s
  have hQ : Qb Q (Icc a b) := by
    simpa only [Q, uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval' kDh left_mem_uIcc)
  have hQ' (t : ℝ) (ht : t ∈ Ioo a b) : Qf Q (q t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact kDh.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self ht))
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hq t ht
    · exact hq.continuousAt (isOpen_Ioo.mem_nhds ht)
  have hprod (t : ℝ) (ht : t ∈ Ioo a b) :
      Qf (fun s ↦ f s * Real.exp (Q s))
        ((f' t + q t * f t) * Real.exp (Q t)) t := by
    convert! (hf' t ht).mul (hQ' t ht).exp using 1
    ring
  have hmono : MonotoneOn (fun t ↦ f t * Real.exp (Q t)) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hf.mul (Real.continuous_exp.comp_continuousOn hQ))
    · intro t ht
      exact (hprod t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt
    · intro t ht
      exact mul_nonneg (hineq t (by simpa only [interior_Icc] using ht))
        (Real.exp_pos _).le
  have j6 := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  change f a * Real.exp (Q a) ≤ f b * Real.exp (Q b) at j6
  have hstart : Q a = 0 := by simp [Q]
  rw [hstart, Real.exp_zero, mul_one] at j6
  calc
    f a * Real.exp (-Q b) ≤ (f b * Real.exp (Q b)) * Real.exp (-Q b) :=
      mul_le_mul_of_nonneg_right j6 (Real.exp_pos _).le
    _ = f b := by rw [mul_assoc, ← Real.exp_add]; simp
theorem aexW
    {T a b : ℝ} (hTa : T < a) (hab : a ≤ b) {f f' q : ℝ → ℝ}
    (hf : Qb f (Icc a b)) (hq : Qb q (Ioo a b))
    (kDh : Qy q volume a b)
    (hf' : ∀ t ∈ Ioo a b, Qf f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + f t / (t - T) + q t * f t) :
    f a * (a - T) * Real.exp (-(∫ t in a..b, q t)) ≤ f b * (b - T) := by
  apply jim hab
    (hf.mul (continuousOn_id.sub continuousOn_const)) hq kDh
    (f' := fun t ↦ f' t * (t - T) + f t)
  · intro t ht
    convert! (hf' t ht).mul ((hasDerivAt_id t).sub_const T) using 1
    simp only [id_eq, mul_one]
  · intro t ht
    have htT : 0 < t - T := sub_pos.mpr (hTa.trans ht.1)
    have h := mul_nonneg (hineq t ht) htT.le
    have heq :
        (f' t + f t / (t - T) + q t * f t) * (t - T) =
          f' t * (t - T) + f t + q t * (f t * (t - T)) := by
      field_simp [htT.ne']
    rwa [heq] at h
theorem uRn
    {a b : ℝ} (hab : a ≤ b) {f f' clN : ℝ → ℝ}
    (hf : Qb f (Icc a b)) (d46 : Qb clN (Ioo a b))
    (nFY : Qy clN volume a b)
    (hf' : ∀ t ∈ Ioo a b, Qf f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b, 0 ≤ f' t + clN t / 2 * f t) :
    f a * Real.exp (-(∫ t in a..b, clN t) / 2) ≤ f b := by
  simpa only [intervalIntegral.integral_div, neg_div] using
    jim hab hf (d46.div_const 2)
      (nFY.div_const 2) hf' hineq
theorem uRm
    {T a b : ℝ} (hTa : T < a) (hab : a ≤ b) {f f' clN : ℝ → ℝ}
    (hf : Qb f (Icc a b)) (d46 : Qb clN (Ioo a b))
    (nFY : Qy clN volume a b)
    (hf' : ∀ t ∈ Ioo a b, Qf f (f' t) t)
    (hineq : ∀ t ∈ Ioo a b,
      0 ≤ f' t + f t / (t - T) + clN t / 2 * f t) :
    f a * (a - T) * Real.exp (-(∫ t in a..b, clN t) / 2) ≤ f b * (b - T) := by
  simpa only [intervalIntegral.integral_div, neg_div] using
    aexW hTa hab hf (d46.div_const 2)
      (nFY.div_const 2) hf' hineq
end Poincare.ODE
end
section
open Set
open scoped Topology
namespace Poincare.acI
private lemma nyx {f : ℝ → ℝ} {f' a b t : ℝ}
    (ht : t ∈ Ioc a b) (hmax : IsMaxOn f (Icc a b) t)
    (hd : Qo f f' (Icc a b) t) : 0 ≤ f' := by
  have hcone : a - t ∈ posTangentConeAt (Icc a b) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a b).segment_subset ⟨ht.1.le, ht.2⟩ ⟨le_rfl, ht.1.le.trans ht.2⟩)
  have h := hmax.localize.hasFDerivWithinAt_nonpos hd.hasFDerivWithinAt hcone
  change (a - t) * f' ≤ 0 at h
  nlinarith [ht.1]
theorem dyL
    {A : Type*} [Qd A] [CompactSpace A]
    {F F' : A → ℝ → ℝ} {K a b : ℝ}
    (hF : Qb (Function.uncurry F) (univ ×ˢ Icc a b))
    (hderiv : ∀ q t, t ∈ Ioc a b →
      Qo (F q) (F' q t) (Icc a b) t)
    (hmax : ∀ q t, t ∈ Ioc a b → 0 < F q t →
      (∀ p, F p t ≤ F q t) → F' q t ≤ K * F q t)
    (oC : ∀ q, F q a ≤ 0) :
    ∀ q t, t ∈ Icc a b → F q t ≤ 0 := by
  intro q t ht
  by_contra atw
  have hpos : 0 < F q t := lt_of_not_ge atw
  let G : A × ℝ → ℝ := fun p => Real.exp (-(K + 1) * (p.2 - a)) * F p.1 p.2
  have hG : Qb G (univ ×ˢ Icc a b) :=
    (show Continuous (fun p : A × ℝ => Real.exp (-(K + 1) * (p.2 - a))) by
      fun_prop).continuousOn.mul hF
  obtain ⟨⟨p, s⟩, hs, hps⟩ :=
    (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ⟨(q, t), trivial, ht⟩ hG
  have adTW : G (q, t) ≤ G (p, s) := hps ⟨trivial, ht⟩
  have hGs : 0 < G (p, s) :=
    (mul_pos (Real.exp_pos _) hpos).trans_le adTW
  have hFs : 0 < F p s := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hGs
  have has : a < s := lt_of_le_of_ne hs.2.1 (by
    intro heq
    subst s
    exact (not_lt_of_ge (oC p)) hFs)
  have hs' : s ∈ Ioc a b := ⟨has, hs.2.2⟩
  have oD : ∀ r, F r s ≤ F p s := by
    intro r
    have h := hps (a := (r, s)) ⟨trivial, hs.2⟩
    change G (r, s) ≤ G (p, s) at h
    exact (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp h
  have htime : IsMaxOn (fun r => G (p, r)) (Icc a b) s :=
    fun r hr => hps (a := (p, r)) ⟨trivial, hr⟩
  have hexp : Qf (fun r : ℝ => Real.exp (-(K + 1) * (r - a)))
      (Real.exp (-(K + 1) * (s - a)) * (-(K + 1))) s :=
    by simpa [id_eq] using (((hasDerivAt_id s).sub_const a).const_mul (-(K + 1))).exp
  have hd := hexp.hasDerivWithinAt.mul (hderiv p s hs')
  have hge := nyx hs' htime hd
  have hle := hmax p s hs' hFs oD
  have adTX := Real.exp_pos (-(K + 1) * (s - a))
  nlinarith
end Poincare.acI
end
section
open Set Filter
open scoped InnerProductSpace Topology NNReal
namespace Poincare.acI
variable {E : Type*} [Qa E] [Qr ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def dv7 (K : Set E) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (v : E) : E := by
  letI : Qk E := FiniteDimensional.complete ℝ E
  exact Classical.choose (exists_norm_eq_iInf_of_complete_convex
    hne hclosed.isComplete hconv v)
lemma kAC (K : Set E) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (v : E) :
    dv7 K hne hclosed hconv v ∈ K := by
  let : Qk E := FiniteDimensional.complete ℝ E
  exact (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
    hne hclosed.isComplete hconv v)).1
lemma ghV (K : Set E) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (v : E) :
    ‖v - dv7 K hne hclosed hconv v‖ = Metric.infDist v K := by
  let : Qk E := FiniteDimensional.complete ℝ E
  rw [Metric.infDist_eq_iInf]
  simpa only [dv7, dist_eq_norm] using
    (Classical.choose_spec (exists_norm_eq_iInf_of_complete_convex
      hne hclosed.isComplete hconv v)).2
lemma adTP (K : Set E) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) (v z : E) (hz : z ∈ K) :
    ⟪v - dv7 K hne hclosed hconv v,
      z - dv7 K hne hclosed hconv v⟫_ℝ ≤ 0 := by
  apply (norm_eq_iInf_iff_real_inner_le_zero hconv
    (kAC K hne hclosed hconv v)).mp ?_ z hz
  simpa only [Metric.infDist_eq_iInf, dist_eq_norm] using
    ghV K hne hclosed hconv v
def bV7 (K : Set E) : Set (E × E) :=
  {q | q.1 ∈ K ∧ ‖q.2‖ = 1 ∧ ∀ z ∈ K, ⟪q.2, z - q.1⟫_ℝ ≤ 0}
def elm (K : Set E) (R : ℝ) : Set (E × E) :=
  bV7 K ∩ {q | ‖q.1‖ ≤ R}
omit [FiniteDimensional ℝ E] in
lemma adTQ (K : Set E) (hK : IsClosed K) :
    IsClosed (bV7 K) := by
  have hsupport : IsClosed {q : E × E | ∀ z ∈ K, ⟪q.2, z - q.1⟫_ℝ ≤ 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (continuous_snd.inner (continuous_const.sub continuous_fst)) continuous_const
  exact (hK.preimage continuous_fst).inter
    ((isClosed_eq (continuous_norm.comp continuous_snd) continuous_const).inter hsupport)
lemma adTI (K : Set E) (R : ℝ) (hK : IsClosed K) :
    Qv (elm K R) := by
  have hc : IsClosed (elm K R) :=
    (adTQ K hK).inter
      (isClosed_le (continuous_norm.comp continuous_fst) continuous_const)
  apply ((isCompact_closedBall (0 : E) R).prod
    (isCompact_closedBall (0 : E) 1)).of_isClosed_subset hc
  intro q hq
  exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right, mem_ofPred_eq] using hq.2,
    by simp only [Metric.mem_closedBall, dist_zero_right, hq.1.2.1, le_refl]⟩
lemma r59 {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {q : E × E}
    (hq : q ∈ bV7 K) (v : E) :
    ⟪q.2, v - q.1⟫_ℝ ≤ Metric.infDist v K := by
  let p := dv7 K hne hclosed hconv v
  have hs := hq.2.2 p (kAC K hne hclosed hconv v)
  have hn : ⟪q.2, v - p⟫_ℝ ≤ ‖v - p‖ := by
    simpa only [hq.2.1, one_mul] using real_inner_le_norm q.2 (v - p)
  calc
    ⟪q.2, v - q.1⟫_ℝ = ⟪q.2, v - p⟫_ℝ + ⟪q.2, p - q.1⟫_ℝ := by
      rw [← inner_add_right]
      congr 1
      abel
    _ ≤ ‖v - p‖ := by linarith
    _ = Metric.infDist v K := ghV K hne hclosed hconv v
lemma r6b {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {z₀ v : E}
    (hz₀ : z₀ ∈ K) {B : ℝ} (hv : ‖v‖ ≤ B) :
    ‖dv7 K hne hclosed hconv v‖ ≤ 2 * B + ‖z₀‖ := by
  let p := dv7 K hne hclosed hconv v
  have iJ : ‖v - p‖ ≤ ‖v - z₀‖ := by
    rw [ghV]
    simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := v) hz₀
  have hp : ‖p‖ ≤ ‖v‖ + ‖v - p‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le v (v - p)
  have hz := norm_sub_le v z₀
  linarith
theorem r6a {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {z₀ v : E}
    (hz₀ : z₀ ∈ K) {B : ℝ} (hvB : ‖v‖ ≤ B) (hv : v ∉ K) :
    ∃ q ∈ elm K (2 * B + ‖z₀‖),
      ⟪q.2, v - q.1⟫_ℝ = Metric.infDist v K := by
  let p := dv7 K hne hclosed hconv v
  let r := ‖v - p‖
  have hr : 0 < r := by
    rw [show r = Metric.infDist v K from ghV K hne hclosed hconv v]
    exact (hclosed.notMem_iff_infDist_pos hne).mp hv
  refine ⟨(p, r⁻¹ • (v - p)), ⟨⟨kAC K hne hclosed hconv v, ?_, ?_⟩,
    r6b hne hclosed hconv hz₀ hvB⟩, ?_⟩
  · change ‖r⁻¹ • (v - p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  · intro z hz
    change ⟪r⁻¹ • (v - p), z - p⟫_ℝ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
      (adTP K hne hclosed hconv v z hz)
  · change ⟪r⁻¹ • (v - p), v - p⟫_ℝ = Metric.infDist v K
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    change r⁻¹ * r ^ 2 = Metric.infDist v K
    calc
      r⁻¹ * r ^ 2 = r := by field_simp
      _ = Metric.infDist v K := ghV K hne hclosed hconv v
lemma adTR {K : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {q : E × E}
    (hq : q ∈ bV7 K) {v : E}
    (aaD : ⟪q.2, v - q.1⟫_ℝ = Metric.infDist v K) :
    (dv7 K hne hclosed hconv v, q.2) ∈ bV7 K := by
  let p := dv7 K hne hclosed hconv v
  have hp := kAC K hne hclosed hconv v
  have hs := hq.2.2 p hp
  have hn : ⟪q.2, v - p⟫_ℝ ≤ Metric.infDist v K := by
    rw [← ghV K hne hclosed hconv v]
    simpa only [hq.2.1, one_mul] using real_inner_le_norm q.2 (v - p)
  have heq : ⟪q.2, v - q.1⟫_ℝ = ⟪q.2, v - p⟫_ℝ + ⟪q.2, p - q.1⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hzero : ⟪q.2, p - q.1⟫_ℝ = 0 := by linarith
  refine ⟨hp, hq.2.1, ?_⟩
  intro z hz
  have h := hq.2.2 z hz
  have heq' : ⟪q.2, z - p⟫_ℝ = ⟪q.2, z - q.1⟫_ℝ - ⟪q.2, p - q.1⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith
theorem adTL {K S : Set E} (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) {q : E × E}
    (hq : q ∈ bV7 K) {v : E}
    (aaD : ⟪q.2, v - q.1⟫_ℝ = Metric.infDist v K)
    {ψ : E → E} {C : ℝ≥0} (hψ : Qw C ψ S)
    (hv : v ∈ S) (hp : dv7 K hne hclosed hconv v ∈ S)
    (as2 : ∀ r ∈ bV7 K, ⟪r.2, ψ r.1⟫_ℝ ≤ 0) :
    ⟪q.2, ψ v⟫_ℝ ≤ C * Metric.infDist v K := by
  let p := dv7 K hne hclosed hconv v
  have hi := as2 (p, q.2)
    (adTR hne hclosed hconv hq aaD)
  have hnorm : ⟪q.2, ψ v - ψ p⟫_ℝ ≤ ‖ψ v - ψ p‖ := by
    simpa only [hq.2.1, one_mul] using real_inner_le_norm q.2 (ψ v - ψ p)
  have hlip : ‖ψ v - ψ p‖ ≤ C * Metric.infDist v K := by
    simpa only [dist_eq_norm, p, ghV K hne hclosed hconv v] using
      hψ.dist_le_mul v hv p hp
  rw [inner_sub_right] at hnorm
  change ⟪q.2, ψ p⟫_ℝ ≤ 0 at hi
  linarith
end Poincare.acI
end
section
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace BoundedContinuousFunction
namespace Poincare.Analysis.Dirichlet.Kernel
variable {E X : Type*} [Qa E] [Qr ℝ E]
  [Qk E] [Qd X]
noncomputable def aOk (T : E →L[ℝ] (X →ᵇ ℝ)) (x : X) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((BoundedContinuousFunction.evalCLM ℝ x).comp T)
theorem cGS (T : E →L[ℝ] (X →ᵇ ℝ)) (x : X) (f : E) :
    inner ℝ (aOk T x) f = T f x :=
  InnerProductSpace.toDual_symm_apply
theorem tmn (T : E →L[ℝ] (X →ᵇ ℝ)) (x : X) :
    ‖aOk T x‖ ≤ ‖T‖ := by
  rw [aOk, (InnerProductSpace.toDual ℝ E).symm.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro f
  exact ((T f).norm_coe_le_norm x).trans (T.le_opNorm f)
omit [Qk E] in
private theorem ad5x (T : E →L[ℝ] (X →ᵇ ℝ))
    (hT : Qu T) :
    Qp (fun x => (BoundedContinuousFunction.evalCLM ℝ x).comp T) := by
  have hTc : Qu T.toLinearMap := hT
  obtain ⟨K, hK, hTK⟩ := hTc.image_closedBall_subset_compact 1
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hcont : Qp (fun p : X × (X →ᵇ ℝ) => dist (p.2 p.1) (p.2 x)) :=
    (continuous_snd.eval continuous_fst).dist (continuous_snd.eval_const x)
  have huniform : ∀ᶠ y in 𝓝 x, ∀ q ∈ K, dist (q y) (q x) < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro q _
    have aVd : Jf (fun p : X × (X →ᵇ ℝ) => dist (p.2 p.1) (p.2 x))
        (x, q) := hcont.continuousAt
    exact aVd.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [huniform] with y hy
  rw [dist_eq_norm]
  have hnorm : ‖(BoundedContinuousFunction.evalCLM ℝ y).comp T -
      (BoundedContinuousFunction.evalCLM ℝ x).comp T‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_of_lt (half_pos hε))
    intro f hf
    have dWU : f ∈ Metric.closedBall (0 : E) 1 := by simpa using hf.le
    have hq := hy (T f) (hTK ⟨f, dWU, rfl⟩)
    simpa only [sub_apply, ContinuousLinearMap.comp_apply,
      BoundedContinuousFunction.evalCLM_apply, dist_eq_norm] using hq.le
  exact hnorm.trans_lt (half_lt_self hε)
theorem kTb (T : E →L[ℝ] (X →ᵇ ℝ))
    (hT : Qu T) : Qp (aOk T) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (ad5x T hT)
end Poincare.Analysis.Dirichlet.Kernel
end
end
section
open Set UniformSpace
namespace Poincare.Analysis.Dirichlet
variable {V H : Type*} [SeminormedAddCommGroup V] [Qc ℝ V]
  [Qa H] [Qc ℝ H] [Qk H]
theorem tnq (j : V →L[ℝ] H)
    (hj : ∀ u : ℕ → V, (∀ k, ‖u k‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (j ∘ u ∘ φ)) :
    Qu j := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    j.toLinearMap zero_lt_one).mpr
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  intro U hU
  by_contra h
  push Not at h
  obtain ⟨v, hv, hsep⟩ : ∃ v : ℕ → H,
      (∀ k, v k ∈ j '' Metric.closedBall 0 1) ∧
        ∀ k l, l < k → v l ∉ UniformSpace.ball (v k) U := by
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at h
    simpa only [forall_and, forall_mem_image, not_and] using!
      seq_of_forall_finite_exists h
  choose u hu hju using hv
  obtain ⟨φ, hφ, hc⟩ := hj u (fun k => by simpa using hu k)
  obtain ⟨N, hN⟩ := hc.mem_entourage hU
  apply hsep (φ (N + 1)) (φ N) (hφ (Nat.lt_add_one N))
  simpa only [Function.comp_apply, hju, UniformSpace.ball, mem_preimage] using
    hN (N + 1) N N.le_succ le_rfl
end Poincare.Analysis.Dirichlet
end
section
noncomputable section
namespace Poincare.Analysis.Dirichlet.fGK
open Module.End
open scoped _root_.InnerProductSpace
variable {H : Type*} [Qa H] [Qr ℝ H] [Qk H]
def fAR (T : H →L[ℝ] H) :=
  { μ : ℝ // μ ≠ 0 ∧ HasEigenvalue T.toLinearMap μ }
def dlg (T : H →L[ℝ] H) :=
  Σ μ : fAR T, Fin (Module.finrank ℝ (eigenspace T.toLinearMap μ.1))
def eFZ (T : H →L[ℝ] H) (hT : Qu T)
    (μ : fAR T) :
    OrthonormalBasis (Fin (Module.finrank ℝ (eigenspace T.toLinearMap μ.1)))
      ℝ (eigenspace T.toLinearMap μ.1) := by
  letI := ContinuousLinearMap.finite_dimensional_eigenspace hT μ.1 μ.2.1
  exact stdOrthonormalBasis ℝ (eigenspace T.toLinearMap μ.1)
def gin (T : H →L[ℝ] H) (hT : Qu T) (i : dlg T) : H :=
  eFZ T hT i.1 i.2
theorem nAF (T : H →L[ℝ] H) (hT : Qu T) (i : dlg T) :
    gin T hT i ∈ eigenspace T.toLinearMap i.1.1 :=
  (eFZ T hT i.1 i.2).property
theorem r93 (T : H →L[ℝ] H) (hT : Qu T)
    (hself : IsSelfAdjoint T) : Orthonormal ℝ (gin T hT) := by
  have hsym := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hself
  have acg := hsym.orthogonalFamily_eigenspaces.comp
    (fun μ ν h => (Subtype.ext h : (μ : fAR T) = ν))
  exact acg.orthonormal_sigma_orthonormal (fun μ => (eFZ T hT μ).orthonormal)
theorem ad5e (T : H →L[ℝ] H) (hT : Qu T)
    (μ : fAR T) :
    eigenspace T.toLinearMap μ.1 ≤ Submodule.span ℝ (Set.range (gin T hT)) := by
  intro x hx
  have hsum := congrArg (eigenspace T.toLinearMap μ.1).subtype
    ((eFZ T hT μ).sum_repr ⟨x, hx⟩)
  simp only [map_sum, map_smul] at hsum
  change _ = x at hsum
  rw [← hsum]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨μ, k⟩, rfl⟩
theorem ad5f (T : H →L[ℝ] H) (hT : Qu T) :
    Submodule.span ℝ (Set.range (gin T hT)) =
      ⨆ μ : fAR T, eigenspace T.toLinearMap μ.1 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i.1 (nAF T hT i)
  · exact iSup_le (ad5e T hT)
omit [Qk H] in
theorem ad5g (T : H →L[ℝ] H) (hinj : Function.Injective T) :
    (⨆ μ : fAR T, eigenspace T.toLinearMap μ.1) =
      ⨆ μ : ℝ, eigenspace T.toLinearMap μ := by
  apply le_antisymm
  · exact iSup_le fun μ => le_iSup (fun ν : ℝ => eigenspace T.toLinearMap ν) μ.1
  · refine iSup_le fun μ => ?_
    by_cases hzero : μ = 0
    · rw [hzero, eigenspace_zero, LinearMap.ker_eq_bot.mpr hinj]
      exact bot_le
    · by_cases bxu : HasEigenvalue T.toLinearMap μ
      · exact le_iSup (fun ν : fAR T => eigenspace T.toLinearMap ν.1)
          ⟨μ, hzero, bxu⟩
      · rw [hasEigenvalue_iff, not_not] at bxu
        rw [bxu]
        exact bot_le
theorem ad5h (T : H →L[ℝ] H) (hT : Qu T)
    (hself : IsSelfAdjoint T) (hinj : Function.Injective T) :
    (Submodule.span ℝ (Set.range (gin T hT)))ᗮ = ⊥ := by
  rw [ad5f, ad5g T hinj]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hT
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp hself)
def jm6 (T : H →L[ℝ] H) (hT : Qu T)
    (hself : IsSelfAdjoint T) (hinj : Function.Injective T) :
    Jg (dlg T) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (r93 T hT hself)
    (ad5h T hT hself hinj)
@[simp] theorem ad5i (T : H →L[ℝ] H) (hT : IsCompactOperator T)
    (hself : IsSelfAdjoint T) (hinj : Function.Injective T) (i : dlg T) :
    jm6 T hT hself hinj i = gin T hT i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i
theorem tm3 (T : H →L[ℝ] H) (hT : Qu T)
    (hself : IsSelfAdjoint T) (hinj : Function.Injective T) (i : dlg T) :
    T (jm6 T hT hself hinj i) = i.1.1 • jm6 T hT hself hinj i := by
  rw [ad5i]
  exact (mem_eigenspace_iff).mp (nAF T hT i)
end Poincare.Analysis.Dirichlet.fGK
end
end
section
noncomputable section
namespace Poincare.Analysis.Dirichlet.Spectral
open Filter
open scoped _root_.Topology _root_.InnerProductSpace NNReal
variable {ι H : Type*} [Qa H] [Qr ℝ H]
def coefficient (lam : ι → ℝ≥0) (t : ℝ≥0) (i : ι) : ℝ :=
  Real.exp (-(lam i : ℝ) * (t : ℝ))
theorem gIH (lam : ι → ℝ≥0) (t : ℝ≥0) (i : ι) :
    0 < coefficient lam t i := Real.exp_pos _
theorem nAH (lam : ι → ℝ≥0) (t : ℝ≥0) (i : ι) :
    coefficient lam t i ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (lam i).coe_nonneg) t.coe_nonneg
theorem r94 (lam : ι → ℝ≥0) (t : ℝ≥0) (i : ι) (r : ℝ) :
    ‖coefficient lam t i * r‖ ≤ ‖r‖ := by
  rw [norm_mul, Real.norm_of_nonneg (gIH lam t i).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (nAH lam t i)
def multiplier (lam : ι → ℝ≥0) (t : ℝ≥0) :
    lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun i => coefficient lam t i * x i,
        x.property.mono' (fun i => r94 lam t i (x i))⟩
      map_add' := by
        intro x y
        ext i
        change coefficient lam t i * (x i + y i) =
          coefficient lam t i * x i + coefficient lam t i * y i
        ring
      map_smul' := by
        intro r x
        ext i
        change coefficient lam t i * (r * x i) = r * (coefficient lam t i * x i)
        ring }
    1 (fun x => by
      simpa using lp.norm_mono (p := 2) (by norm_num)
        (fun i => r94 lam t i (x i)))
@[simp] theorem eIy (lam : ι → ℝ≥0) (t : ℝ≥0)
    (x : lp (fun _ : ι => ℝ) 2) (i : ι) :
    multiplier lam t x i = coefficient lam t i * x i := rfl
def aKK (b : Jg ι ℝ H) (lam : ι → ℝ≥0) (t : ℝ≥0) : H →L[ℝ] H :=
  b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((multiplier lam t).comp b.repr.toContinuousLinearEquiv.toContinuousLinearMap)
theorem eKb (b : Jg ι ℝ H) (lam : ι → ℝ≥0) (t : ℝ≥0)
    (u : H) (i : ι) :
    b.repr (aKK b lam t u) i = Real.exp (-(lam i : ℝ) * (t : ℝ)) * b.repr u i := by
  change b.repr (b.repr.symm (multiplier lam t (b.repr u))) i = _
  rw [b.repr.apply_symm_apply]
  rfl
@[simp] theorem hD7 (b : HilbertBasis ι ℝ H) (lam : ι → ℝ≥0) :
    aKK b lam 0 = ContinuousLinearMap.id ℝ H := by
  ext u
  apply b.repr.injective
  ext i
  simp [eKb]
theorem tmR [Qk H]
    (b : Jg ι ℝ H) (lam : ι → ℝ≥0) (t : ℝ≥0) :
    IsSelfAdjoint (aKK b lam t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪aKK b lam t u, v⟫_ℝ = ⟪u, aKK b lam t v⟫_ℝ
  rw [← b.repr.inner_map_map (aKK b lam t u) v,
    ← b.repr.inner_map_map u (aKK b lam t v), lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp only [eKb, RCLike.inner_apply, conj_trivial]
  ring
theorem g3i (b : Jg ι ℝ H) (u : H) :
    ‖u‖ ^ 2 = ∑' i, (b.repr u i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map u u, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  simp [pow_two]
theorem ad5r (b : Jg ι ℝ H) (u : H) :
    Summable (fun i => (b.repr u i) ^ 2) := by
  simpa [pow_two] using (lp.hasSum_inner (𝕜 := ℝ) (b.repr u) (b.repr u)).summable
private theorem ad5s (lam : ι → ℝ≥0) (s t : ℝ≥0) (i : ι) :
    (coefficient lam s i - coefficient lam t i) ^ 2 ≤ 1 := by
  have hs := gIH lam s i
  have ht := gIH lam t i
  have hs' := nAH lam s i
  have ht' := nAH lam t i
  nlinarith [sq_nonneg (coefficient lam s i), sq_nonneg (coefficient lam t i)]
theorem tmS (b : Jg ι ℝ H) (lam : ι → ℝ≥0) (u : H) :
    Qp (fun t : ℝ≥0 => aKK b lam t u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hsum : Tendsto
      (fun s : ℝ≥0 => ∑' i,
        ((coefficient lam s i - coefficient lam t i) * b.repr u i) ^ 2)
      (𝓝 t) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence
      (ad5r b u) (𝓕 := 𝓝 t)
      (f := fun s i => ((coefficient lam s i - coefficient lam t i) * b.repr u i) ^ 2)
      (g := fun _ : ι => (0 : ℝ)) ?_ ?_
    · simpa using h
    · intro i
      have hc : Qp (fun s : ℝ≥0 => coefficient lam s i) := by
        unfold coefficient
        fun_prop
      convert (((hc.continuousAt.tendsto.sub_const (coefficient lam t i)).mul_const
        (b.repr u i)).pow 2) using 1
      simp
    · exact Filter.Eventually.of_forall fun s i => by
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
        simpa using mul_le_mul_of_nonneg_right
          (ad5s lam s t i) (sq_nonneg (b.repr u i))
  have hnorm : Tendsto (fun s : ℝ≥0 => ‖aKK b lam s u - aKK b lam t u‖ ^ 2)
      (𝓝 t) (𝓝 0) := by
    convert hsum using 1
    funext s
    rw [g3i b]
    apply tsum_congr
    intro i
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, eKb, coefficient]
    ring
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero,
    dist_eq_norm] using hroot
end Poincare.Analysis.Dirichlet.Spectral
end
end
section
noncomputable section
open UniformSpace
open scoped InnerProductSpace
namespace Poincare.Analysis.Dirichlet
variable {V H : Type*} [SeminormedAddCommGroup V] [Qr ℝ V]
  [Qa H] [Qr ℝ H] [Qk H]
def completionMap (j : V →L[ℝ] H) : Completion V →L[ℝ] H :=
  j.extend Completion.toComplL
@[simp] theorem completionMap_coe (j : V →L[ℝ] H) (v : V) :
    completionMap j v = j v :=
  j.extend_eq Completion.denseRange_coe (Completion.isUniformInducing_coe V) v
theorem tl8 (j : V →L[ℝ] H) {C : ℝ}
    (hj : ∀ v, ‖j v‖ ≤ C * ‖v‖) (v : Completion V) :
    ‖completionMap j v‖ ≤ C * ‖v‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_le (completionMap j).continuous.norm (continuous_const.mul continuous_norm)
  | ih v => simpa using hj v
def resolvent (j : V →L[ℝ] H) : H →L[ℝ] Completion V :=
  (completionMap j).adjoint
theorem ad5p (j : V →L[ℝ] H) (f : H) (v : Completion V) :
    ⟪resolvent j f, v⟫_ℝ = ⟪f, completionMap j v⟫_ℝ :=
  (completionMap j).adjoint_inner_left v f
theorem ad5q (j : V →L[ℝ] H) (f : H) (u : Completion V)
    (hu : ∀ v, ⟪u, v⟫_ℝ = ⟪f, completionMap j v⟫_ℝ) :
    u = resolvent j f := by
  apply ext_inner_right ℝ
  intro v
  rw [hu, ad5p]
theorem tma (j : V →L[ℝ] H) (f : H) (u : Completion V)
    (hu : ∀ v : V, ⟪u, (v : Completion V)⟫_ℝ = ⟪f, j v⟫_ℝ) :
    u = resolvent j f := by
  apply ad5q
  intro v
  induction v using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (completionMap j).continuous)
  | ih v => simpa using hu v
end Poincare.Analysis.Dirichlet
end
end
section
open Set Filter
open scoped Topology
namespace Poincare.acI
variable {M E : Type*} [Qd M] [UniformSpace E]
theorem adTO
    {F : ℝ × M → E} {f : M → E} {x : M}
    (hlim : TendstoUniformly (fun t y ↦ F (t, y)) f (𝓝[>] (0 : ℝ)))
    (hf : Jf f x) :
    Tendsto F ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have hprod : TendstoUniformly (fun p : ℝ × M ↦ fun y ↦ F (p.1, y)) f
      ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x) := by
    intro u hu
    exact tendsto_fst.eventually (hlim u hu)
  exact hprod.tendsto_comp hf tendsto_snd
theorem tgZ
    {F : ℝ × M → E} {f : M → E}
    (hF : Qb F (Ioi 0 ×ˢ univ))
    (hf : Qp f)
    (hlim : TendstoUniformly (fun t y ↦ F (t, y)) f (𝓝[>] (0 : ℝ)))
    (hzero : ∀ x, F (0, x) = f x) :
    Qb F (Ici 0 ×ˢ univ) := by
  rintro ⟨t, x⟩ ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht.1) with ht | ht
  · change 0 = t at ht
    subst t
    change Tendsto F (𝓝[Ici 0 ×ˢ univ] (0, x)) (𝓝 (F (0, x)))
    rw [hzero, nhdsWithin_prod_eq, nhdsWithin_univ, ← Ioi_insert,
      nhdsWithin_insert, sup_prod, tendsto_sup]
    constructor
    · rw [pure_prod, tendsto_map'_iff]
      simpa only [Function.comp_def, hzero] using hf.tendsto x
    · exact adTO hlim hf.continuousAt
  · exact (hF.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      ⟨ht, mem_univ x⟩)).continuousWithinAt
end Poincare.acI
end
section
open Filter
open scoped Topology
namespace Poincare.acI.Interior
theorem adUT
    {u : ℕ → ℝ} {θ M : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hbounded : ∀ k, u k ≤ M) (hstep : ∀ k, u k ≤ θ * u (k + 1)) :
    ∀ k, u k ≤ 0 := by
  intro k
  have hiter : ∀ j, u k ≤ θ ^ j * u (k + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc
          u k ≤ θ ^ j * u (k + j) := ih
          _ ≤ θ ^ j * (θ * u (k + j + 1)) :=
            mul_le_mul_of_nonneg_left (hstep (k + j)) (pow_nonneg hθ0 j)
          _ = θ ^ (j + 1) * u (k + (j + 1)) := by
            rw [pow_succ]
            simp only [Nat.add_assoc, mul_assoc]
  have hle : ∀ j, u k ≤ θ ^ j * M := fun j =>
    (hiter j).trans (mul_le_mul_of_nonneg_left (hbounded (k + j))
      (pow_nonneg hθ0 j))
  have hlim : Tendsto (fun j : ℕ => θ ^ j * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const M
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hle)
theorem adUI
    {u : ℕ → ℝ} {A b θ M : ℝ} (hA : 0 ≤ A) (hb : 1 ≤ b)
    (hθ : 0 ≤ θ) (cQ : θ * b < 1)
    (hbounded : ∀ k, u k ≤ M)
    (hstep : ∀ k, u k ≤ A * b ^ k + θ * u (k + 1)) :
    ∀ k, u k ≤ A * b ^ k / (1 - θ * b) := by
  have hb0 : 0 ≤ b := le_trans zero_le_one hb
  have hden : 0 < 1 - θ * b := sub_pos.mpr cQ
  have hθ1 : θ < 1 :=
    (le_mul_of_one_le_right hθ hb).trans_lt cQ
  let D : ℝ := A / (1 - θ * b)
  have hD : 0 ≤ D := div_nonneg hA hden.le
  have hDA : D * (1 - θ * b) = A := div_mul_cancel₀ A hden.ne'
  have aVp := adUT
    (u := fun k => u k - D * b ^ k) hθ hθ1
    (fun k => (sub_le_self _ (mul_nonneg hD (pow_nonneg hb0 k))).trans
      (hbounded k)) (fun k => by
        have hcancel : A * b ^ k + θ * (D * b ^ (k + 1)) = D * b ^ k := by
          rw [pow_succ]
          nlinarith [congrArg (fun x : ℝ => x * b ^ k) hDA]
        linarith [hstep k])
  intro k
  have heq : D * b ^ k = A * b ^ k / (1 - θ * b) := by
    dsimp [D]
    ring
  rw [← heq]
  exact sub_nonpos.mp (aVp k)
end Poincare.acI.Interior
end
section
open scoped RealInnerProductSpace BigOperators
namespace Poincare.acI.Interior
variable {ι F : Type*} [Fintype ι]
  [Qa F] [Qc ℝ F]
theorem n7X
    (a : Qe ℝ ι →L[ℝ] Qe ℝ ι)
    (D : Qe ℝ ι →L[ℝ] Qe ℝ ι →L[ℝ] F) :
    ‖∑ i : ι, ∑ j : ι,
      inner ℝ (EuclideanSpace.basisFun ι ℝ i) (a (EuclideanSpace.basisFun ι ℝ j)) •
        D (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * ‖a‖ * ‖D‖ := by
  classical
  let e := EuclideanSpace.basisFun ι ℝ
  have hentry (i j : ι) : ‖inner ℝ (e i) (a (e j))‖ ≤ ‖a‖ := by
    calc
      ‖inner ℝ (e i) (a (e j))‖ ≤ ‖e i‖ * ‖a (e j)‖ := norm_inner_le_norm _ _
      _ ≤ ‖e i‖ * (‖a‖ * ‖e j‖) :=
        mul_le_mul_of_nonneg_left (a.le_opNorm _) (norm_nonneg _)
      _ = ‖a‖ := by simp [e]
  have hD (i j : ι) : ‖D (e i) (e j)‖ ≤ ‖D‖ := by
    calc
      ‖D (e i) (e j)‖ ≤ ‖D (e i)‖ * ‖e j‖ := (D _).le_opNorm _
      _ ≤ (‖D‖ * ‖e i‖) * ‖e j‖ :=
        mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)
      _ = ‖D‖ := by simp [e]
  calc
    _ ≤ ∑ i : ι, ∑ j : ι, ‖inner ℝ (e i) (a (e j)) • D (e i) (e j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : ι, ∑ _j : ι, ‖a‖ * ‖D‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact mul_le_mul (hentry i j) (hD i j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
theorem adUs
    {a : Qe ℝ ι → Qe ℝ ι →L[ℝ] Qe ℝ ι}
    {D : Qe ℝ ι →L[ℝ] Qe ℝ ι →L[ℝ] F}
    {H M α : ℝ} (hH : 0 ≤ H)
    {x y : Qe ℝ ι}
    (ha : ‖a y - a x‖ ≤ H * ‖y - x‖ ^ α) (hD : ‖D‖ ≤ M) :
    ‖∑ i : ι, ∑ j : ι,
      inner ℝ (EuclideanSpace.basisFun ι ℝ i)
        ((a y - a x) (EuclideanSpace.basisFun ι ℝ j)) •
        D (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 * H * M) * ‖y - x‖ ^ α := by
  refine (n7X (a y - a x) D).trans ?_
  calc
    (Fintype.card ι : ℝ) ^ 2 * ‖a y - a x‖ * ‖D‖ ≤
        (Fintype.card ι : ℝ) ^ 2 * (H * ‖y - x‖ ^ α) * M := by gcongr
    _ = _ := by ring
end Poincare.acI.Interior
end
section
open Asymptotics Filter Set
open scoped Topology ContDiff
namespace Poincare.acI.Interior
variable {V F : Type*} [Qd V]
  [Qa F] [Qc ℝ F]
theorem adU0
    (u du : ℝ → BoundedContinuousFunction V F) (ddu : ℝ → V → F)
    {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ t x, Qf (fun s => u s x) (du t x) t)
    (hdu : ∀ t x, Qf (fun s => du s x) (ddu t x) t)
    (hb : ∀ t x, ‖ddu t x‖ ≤ K) (t : ℝ) :
    Qf u (du t) t := by
  have zO (s r : ℝ) (x : V) : ‖du s x - du r x‖ ≤ K * ‖s - r‖ := by
    exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q _ => (hdu q x).hasDerivWithinAt) (fun q _ => hb q x) (mem_univ r) (mem_univ s)
  have awd (s : ℝ) : ‖u s - u t - (s - t) • du t‖ ≤ K * ‖s - t‖ ^ 2 := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    change ‖u s x - u t x - (s - t) • du t x‖ ≤ _
    have hd (r : ℝ) : Qf
        (fun q => u q x - u t x - (q - t) • du t x) (du r x - du t x) r := by
      have h := ((hu r x).sub_const (u t x)).sub
        (((hasDerivAt_id r).sub_const t).smul_const (du t x))
      convert h using 1 <;> simp
      funext q
      rfl
    have h := (convex_segment t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hd r).hasDerivWithinAt)
      (fun r hr => (zO r t x).trans (mul_le_mul_of_nonneg_left
        (norm_sub_le_of_mem_segment hr) hK))
      (left_mem_segment ℝ t s) (right_mem_segment ℝ t s)
    simpa [pow_two, mul_assoc] using h
  apply HasDerivAt.of_isLittleO
  have aPA : (fun s => u s - u t - (s - t) • du t) =O[𝓝 t]
      (fun s => ‖s - t‖ ^ 2) := by
    apply IsBigO.of_bound K
    filter_upwards with s
    simpa only [norm_pow, norm_norm] using awd s
  exact aPA.trans_isLittleO (isLittleO_pow_sub_sub t (by norm_num : 1 < (2 : ℕ)))
section CompactSupport
variable {E : Type*} [Qa E] [Qc ℝ E]
noncomputable def a1r (f : E × ℝ → F) (hf : Qp f)
    (hc : Qi f) (t : ℝ) : BoundedContinuousFunction E F :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (x, t))
    (hf.comp (continuous_id.prodMk continuous_const))
    (hc.exists_bound_of_continuous hf).choose
    (fun x => (hc.exists_bound_of_continuous hf).choose_spec (x, t))
omit [Qc ℝ F] [Qc ℝ E] in
@[simp]
theorem n08 (f : E × ℝ → F) (hf : Qp f)
    (hc : Qi f) (t : ℝ) (x : E) :
    a1r f hf hc t x = f (x, t) := rfl
noncomputable def azY (f : E × ℝ → F) (p : E × ℝ) : F :=
  fderiv ℝ f p (0, 1)
theorem eKd {f : E × ℝ → F} (hf : Qh ℝ ∞ f) :
    Qh ℝ ∞ (azY f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
theorem i86 {f : E × ℝ → F}
    (hf : Qi f) : Qi (azY f) :=
  hf.fderiv_apply ℝ (0, 1)
theorem c8d {f : E × ℝ → F} (hf : Differentiable ℝ f)
    (x : E) (t : ℝ) :
    Qf (fun s => f (x, s)) (azY f (x, t)) t := by
  exact (hf (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
theorem r6u {f : E × ℝ → F} (hf : Qh ℝ ∞ f)
    (hc : Qi f) (t : ℝ) :
    Qf (a1r f hf.continuous hc)
      (a1r (azY f) (eKd hf).continuous
        (i86 hc) t) t := by
  have hdt := eKd hf
  have hdtt := eKd hdt
  have hct := i86 hc
  obtain ⟨K, hK⟩ := (i86 hct).exists_bound_of_continuous
    hdtt.continuous
  apply adU0
    (ddu := fun s x => azY (azY f) (x, s))
    (hK := le_max_left 0 K)
  · intro s x
    exact c8d (hf.differentiable (by simp)) x s
  · intro s x
    exact c8d (hdt.differentiable (by simp)) x s
  · intro s x
    exact (hK (x, s)).trans (le_max_right 0 K)
theorem goF {f : E × ℝ → F} (hf : Qh ℝ ∞ f)
    (hc : Qi f) : Qp (a1r f hf.continuous hc) :=
  continuous_iff_continuousAt.mpr fun t => (r6u hf hc t).continuousAt
noncomputable def ajI (f : E × ℝ → F) (p : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)
theorem a5i {f : E × ℝ → F} (hf : Qh ℝ ∞ f) :
    Qh ℝ ∞ (ajI f) := by
  exact (hf.fderiv_right (by simp)).clm_comp contDiff_const
theorem bEQ {f : E × ℝ → F}
    (hf : Qi f) : Qi (ajI f) := by
  exact (hf.fderiv ℝ).comp_left (g := fun L => L.comp (ContinuousLinearMap.inl ℝ E ℝ))
    (by ext; simp)
theorem dkG {f : E × ℝ → F} (hf : Differentiable ℝ f)
    (x : E) (t : ℝ) :
    Qn (fun y => f (y, t)) (ajI f (x, t)) x := by
  exact (hf (x, t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
theorem b4S {f : E × ℝ → F} (hf : Qh ℝ ∞ f)
    (x : E) (t : ℝ) :
    fderiv ℝ (fun y => f (y, t)) x = ajI f (x, t) :=
  (dkG (hf.differentiable (by simp)) x t).fderiv
theorem cY3 {f : E × ℝ → F} (hf : Qh ℝ ∞ f)
    (x : E) (t : ℝ) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => f (z, t)) y) x =
      ajI (ajI f) (x, t) := by
  simp only [b4S hf]
  exact b4S (a5i hf) x t
end CompactSupport
end Poincare.acI.Interior
end
section
set_option autoImplicit true
noncomputable section
open Set
open scoped ENNReal NNReal BigOperators Topology
namespace Poincare.acI.Interior
variable {X F : Type*} [MetricSpace X] [Qa F]
theorem n1C
    {Y G : Type*} [PseudoMetricSpace Y] [Qa G]
    {B : NNReal} {f : Y → G} (h : ∀ x, ‖f x‖ ≤ B) :
    HolderWith (2 * B) 0 f := by
  intro x y
  rw [edist_dist, edist_dist]
  have hdist : dist (f x) (f y) ≤ 2 * (B : Real) := by
    rw [dist_eq_norm]
    exact (norm_sub_le (f x) (f y)).trans
      ((add_le_add (h x) (h y)).trans_eq (by ring))
  calc
    ENNReal.ofReal (dist (f x) (f y)) ≤ ENNReal.ofReal (2 * (B : Real)) :=
      ENNReal.ofReal_le_ofReal hdist
    _ = ((2 * B : NNReal) : ENNReal) *
        ENNReal.ofReal (dist x y) ^ (0 : Real) := by
      rw [ENNReal.rpow_zero, mul_one, ENNReal.coe_mul, ENNReal.coe_ofNat,
        ENNReal.ofReal_mul (by positivity : (0 : Real) ≤ 2),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
section adUt
end adUt
abbrev g23 (V : Type*) :=
  Metric.Snowflaking Real (1 / 2) (by norm_num) (by norm_num) × V
def nyC {V : Type*} (t : Real) (x : V) : g23 V :=
  (Metric.Snowflaking.toSnowflaking t, x)
def g23.time {V : Type*} (p : g23 V) : Real :=
  p.1.ofSnowflaking
def g23.space {V : Type*} (p : g23 V) : V :=
  p.2
@[simp]
theorem afFj {V : Type*} (t : Real) (x : V) :
    (nyC t x).time = t := rfl
@[simp]
theorem afFk {V : Type*} (t : Real) (x : V) :
    (nyC t x).space = x := rfl
@[simp]
theorem afFl {V : Type*} (p : g23 V) :
    nyC p.time p.space = p := by
  rcases p with ⟨⟨t⟩, x⟩
  rfl
section acI
end acI
end Poincare.acI.Interior
end
end
section
open Set
namespace Poincare.acI.Interior
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem adUc
    {f : E → F} {s : Set E} {B K ε : ℝ}
    (hs : Convex ℝ s) (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 < ε)
    (hf : ∀ y ∈ s, Qj ℝ f y)
    (hdf : ∀ y ∈ s, Qj ℝ (fderiv ℝ f) y)
    (hvalue : ∀ y ∈ s, ‖f y‖ ≤ B)
    (dxe : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K)
    {x : E} (hx : x ∈ s)
    (hstep : ∀ v : E, ‖v‖ = 1 → x + ε • v ∈ s) :
    ‖fderiv ℝ f x‖ ≤ 2 * B / ε + K * ε := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm
  · positivity
  intro v hv
  let y := x + ε • v
  have hy : y ∈ s := hstep v hv
  have r6y : y - x = ε • v := by simp [y]
  have r6z : ‖y - x‖ = ε := by
    rw [r6y, norm_smul, Real.norm_of_nonneg hε.le, hv, mul_one]
  have adUZ : ∀ z ∈ segment ℝ x y,
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ε := by
    intro z hz
    calc
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖z - x‖ :=
        hs.norm_image_sub_le_of_norm_fderiv_le hdf dxe hx
          (hs.segment_subset hx hy hz)
      _ ≤ K * ε := mul_le_mul_of_nonneg_left
        (by simpa [r6z] using norm_sub_le_of_mem_segment hz) hK
  have cYf := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (f := f) (φ := fderiv ℝ f x)
    (fun z hz => hf z (hs.segment_subset hx hy hz)) adUZ
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have ae5 : ‖f y - f x‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hvalue y hy, hvalue x hx])
  have hnorm := norm_le_norm_add_norm_sub (f y - f x) (fderiv ℝ f x (y - x))
  have hleft : ‖fderiv ℝ f x (y - x)‖ = ε * ‖fderiv ℝ f x v‖ := by
    rw [r6y, map_smul, norm_smul, Real.norm_of_nonneg hε.le]
  rw [r6z] at cYf
  have hmul : ε * ‖fderiv ℝ f x v‖ ≤ 2 * B + K * ε * ε := by
    rw [← hleft]
    exact hnorm.trans (add_le_add ae5 cYf)
  apply le_of_mul_le_mul_left (a := ε) _ hε
  calc
    ε * ‖fderiv ℝ f x v‖ ≤ 2 * B + K * ε * ε := hmul
    _ = ε * (2 * B / ε + K * ε) := by
      rw [mul_add, mul_div_cancel₀ _ hε.ne']
      ring
end Poincare.acI.Interior
end
section
set_option autoImplicit true
noncomputable section
open MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
section adVy
variable {V F : Type*}
  [Qa V] [Qr ℝ V] [FiniteDimensional ℝ V]
  [Qg V] [Ql V]
  [Qa F] [Qc ℝ F] [Qk F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
def nyL (y : V) (u : Lp F p (volume : Measure V)) :
    Lp F p (volume : Measure V) :=
  DomAddAct.mk (-y) +ᵥ u
omit [Qc ℝ F] [Qk F] [Fact (1 ≤ p)] [Fact (p ≠ ∞)] in
@[simp] theorem afFu (y : V) (u : Lp F p (volume : Measure V)) :
    ‖nyL y u‖ = ‖u‖ := by
  simp [nyL]
def afFv (η : V → ℝ) (u : Lp F p (volume : Measure V)) :
    Lp F p (volume : Measure V) :=
  ∫ y, η y • nyL y u
end adVy
section adVz
variable {V F G : Type*}
  [Qa V] [Qr ℝ V] [FiniteDimensional ℝ V]
  [Qg V] [Ql V]
  [Qa F] [Qc ℝ F] [Qk F]
  [Qa G] [Qc ℝ G] [Qk G]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
def adVA : (F →L[ℝ] G) →L[ℝ]
    (Lp F p (volume : Measure V) →L[ℝ] Lp G p (volume : Measure V)) :=
  LinearMap.mkContinuous
    { toFun := fun A => A.compLpL p (volume : Measure V)
      map_add' := fun A B => ContinuousLinearMap.add_compLpL A B
      map_smul' := fun c A => ContinuousLinearMap.smul_compLpL c A }
    1
    (fun A => by
      simpa only [one_mul] using!
        (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := (volume : Measure V)) A))
omit [Qk F] [Qk G] [Fact (p ≠ ∞)] in
@[simp] theorem afFw (A : F →L[ℝ] G) :
    adVA (V := V) (p := p) A = A.compLpL p (volume : Measure V) := rfl
end adVz
section Gaussian
variable {V : Type*}
  [Qa V] [Qr ℝ V] [FiniteDimensional ℝ V]
  [Qg V] [Ql V]
  [Nontrivial V]
theorem adVB {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => Real.exp (-a * ‖x‖ ^ 2)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r : ℝ => Real.exp (-a * r ^ 2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((Module.finrank ℝ V - 1 : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa only [smul_eq_mul, Real.rpow_natCast] using h
theorem cYM (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : V => ‖x‖ ^ k * Real.exp (-a * ‖x‖ ^ 2)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r : ℝ => r ^ k * Real.exp (-a * r ^ 2))).2
  have h := integrableOn_rpow_mul_exp_neg_mul_sq ha
    (s := ((Module.finrank ℝ V - 1 + k : ℕ) : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _))
  simpa only [smul_eq_mul, Real.rpow_natCast, pow_add, mul_assoc] using h
def aQ3 (V : Type*) [Qa V] [Qr ℝ V]
    : ℝ :=
  (Real.pi / (4 : ℝ)⁻¹) ^ (Module.finrank ℝ V / 2 : ℝ)
def auo (x : V) : ℝ :=
  (aQ3 V)⁻¹ * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem kAJ : 0 < aQ3 V := by
  unfold aQ3
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (by positivity)) _
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem cxF (x : V) : 0 ≤ auo x := by
  exact mul_nonneg (inv_nonneg.mpr (kAJ (V := V)).le)
    (Real.exp_pos _).le
theorem eFJ : Integrable (auo : V → ℝ) := by
  unfold auo
  exact (adVB (V := V) (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul _
omit [Nontrivial V] in
theorem r6N : ∫ x : V, auo x = 1 := by
  unfold auo
  rw [integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := V) (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)]
  exact inv_mul_cancel₀ (kAJ (V := V)).ne'
def afG (t : ℝ) : ℝ := Real.sqrt t
def eFK (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ *
    auo ((afG t)⁻¹ • x)
theorem a1q {t : ℝ} (ht : 0 < t) : 0 < afG t := by
  simpa [afG] using Real.sqrt_pos.2 ht
theorem adVC {t : ℝ} (ht : 0 < t) :
    Integrable (eFK t : V → ℝ) := by
  unfold eFK
  exact (eFJ (V := V)).comp_smul (inv_ne_zero (a1q ht).ne') |>.const_mul _
end Gaussian
section adVD
variable {V : Type*}
  [Qa V] [Qr ℝ V] [FiniteDimensional ℝ V]
  [Qg V] [Ql V]
  [Nontrivial V]
def b8w (v x : V) : ℝ :=
  -(2 : ℝ)⁻¹ * ⟪x, v⟫ * auo x
def cO4 (v w x : V) : ℝ :=
  ((4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ -
      (2 : ℝ)⁻¹ * ⟪v, w⟫) * auo x
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVE (v w x : V) :
    cO4 v w x = cO4 w v x := by
  unfold cO4
  rw [real_inner_comm v w]
  ring
def cXA (x : V) : V →L[ℝ] ℝ :=
  (-(2 : ℝ)⁻¹ * auo x) • innerSL ℝ x
def e7f (v x : V) : V →L[ℝ] ℝ :=
  ((4 : ℝ)⁻¹ * ⟪x, v⟫ * auo x) • innerSL ℝ x -
    ((2 : ℝ)⁻¹ * auo x) • innerSL ℝ v
def fAE (x : V) : V →L[ℝ] (V →L[ℝ] ℝ) :=
  (innerSL ℝ x).smulRight
      (((4 : ℝ)⁻¹ * auo x) • innerSL ℝ x) -
    ((2 : ℝ)⁻¹ * auo x) •
      (innerSL ℝ (E := V)).toContinuousLinearMap
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem nyM (x v : V) :
    cXA x v = b8w v x := by
  simp [cXA, b8w]
  ring
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem afFx (v x w : V) :
    e7f v x w = cO4 v w x := by
  simp [e7f, cO4]
  ring
omit [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem adVF (x w v : V) :
    fAE x w v = cO4 v w x := by
  simp only [fAE, cO4, sub_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul]
  have hinner :
      ((innerSL ℝ (E := V)).toContinuousLinearMap w) v = ⟪w, v⟫ := rfl
  rw [hinner, real_inner_comm w v]
  ring
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem ghX (x : V) :
    Qn (auo : V → ℝ) (cXA x) x := by
  have hq := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(4 : ℝ)⁻¹)
  have he := hq.exp
  have hc := he.const_mul (aQ3 V)⁻¹
  have hc' := hc.congr_fderiv (g' := cXA x) (by
    ext v
    simp [cXA, auo]
    ring)
  simpa only [auo] using! hc'
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVG (v x : V) :
    Qn (b8w v) (e7f v x) x := by
  have hi : Qn (fun y : V => ⟪y, v⟫) (innerSL ℝ v) x := by
    simpa [real_inner_comm] using (innerSL ℝ v).hasFDerivAt
  have h := (hi.mul (ghX x)).const_mul (-(2 : ℝ)⁻¹)
  have h' := h.congr_fderiv (g' := e7f v x) (by
    ext w
    simp only [cXA, e7f, sub_apply, add_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
    )
  have hfun : b8w v =
      fun y => -(2 : ℝ)⁻¹ * (⟪y, v⟫ * auo y) := by
    funext y
    simp only [b8w]
    ring
  rw [hfun]
  exact h'
omit [Qg V] [Ql V] [Nontrivial V] in
theorem adVH (x : V) :
    Qn (cXA (V := V)) (fAE x) x := by
  have hc := (ghX (V := V) x).const_mul (-(2 : ℝ)⁻¹)
  have hi : Qn
      (fun y : V => (innerSL ℝ (E := V)).toContinuousLinearMap y)
      (innerSL ℝ (E := V)).toContinuousLinearMap x :=
    (innerSL ℝ (E := V)).toContinuousLinearMap.hasFDerivAt
  have h := hc.smul hi
  have h' := h.congr_fderiv (g' := fAE x) (by
    ext w v
    simp only [fAE, sub_apply, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
    have hinner :
        ((innerSL ℝ (E := V)).toContinuousLinearMap w) v = ⟪w, v⟫ := rfl
    have adVI :
        ((innerSL ℝ (E := V)).toContinuousLinearMap x) v = ⟪x, v⟫ := rfl
    rw [hinner, adVI, nyM]
    unfold b8w
    ring)
  simpa only [cXA] using! h'
def diY (x : V) : ℝ :=
  (2 : ℝ)⁻¹ * ‖x‖ * auo x
def bsd (x : V) : ℝ :=
  ((4 : ℝ)⁻¹ * ‖x‖ ^ 2 + (2 : ℝ)⁻¹) * auo x
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem r6O (x : V) : 0 ≤ diY x := by
  unfold diY
  exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg x)) (cxF x)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem g24 (x : V) : 0 ≤ bsd x := by
  unfold bsd
  exact mul_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg ‖x‖)) (by positivity))
    (cxF x)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVJ (v x : V) :
    ‖b8w v x‖ ≤ ‖v‖ * diY x := by
  rw [b8w, diY, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
    abs_of_nonneg (cxF x)]
  calc
    (2 : ℝ)⁻¹ * |⟪x, v⟫| * auo x
        ≤ (2 : ℝ)⁻¹ * (‖x‖ * ‖v‖) * auo x := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by positivity))
        (cxF x)
    _ = ‖v‖ * ((2 : ℝ)⁻¹ * ‖x‖ * auo x) := by ring
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVK (v w x : V) :
    ‖cO4 v w x‖ ≤ ‖v‖ * ‖w‖ * bsd x := by
  rw [cO4, bsd, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (cxF x)]
  have htri :
      |(4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ - (2 : ℝ)⁻¹ * ⟪v, w⟫| ≤
        (4 : ℝ)⁻¹ * |⟪x, v⟫| * |⟪x, w⟫| +
          (2 : ℝ)⁻¹ * |⟪v, w⟫| := by
    calc
      |(4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ - (2 : ℝ)⁻¹ * ⟪v, w⟫|
          = |(4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ +
              -((2 : ℝ)⁻¹ * ⟪v, w⟫)| := by ring_nf
      _ ≤ |(4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫| +
            |-((2 : ℝ)⁻¹ * ⟪v, w⟫)| := abs_add_le _ _
      _ = (4 : ℝ)⁻¹ * |⟪x, v⟫| * |⟪x, w⟫| +
            (2 : ℝ)⁻¹ * |⟪v, w⟫| := by
        rw [abs_mul, abs_mul, abs_neg, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  calc
    |(4 : ℝ)⁻¹ * ⟪x, v⟫ * ⟪x, w⟫ - (2 : ℝ)⁻¹ * ⟪v, w⟫| * auo x
        ≤ ((4 : ℝ)⁻¹ * |⟪x, v⟫| * |⟪x, w⟫| +
            (2 : ℝ)⁻¹ * |⟪v, w⟫|) * auo x := by
          exact mul_le_mul_of_nonneg_right htri (cxF x)
    _ ≤ ((4 : ℝ)⁻¹ * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) +
            (2 : ℝ)⁻¹ * (‖v‖ * ‖w‖)) * auo x := by
          apply mul_le_mul_of_nonneg_right _ (cxF x)
          apply add_le_add
          · have hp : |⟪x, v⟫| * |⟪x, w⟫| ≤
                (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) :=
              mul_le_mul (abs_real_inner_le_norm x v) (abs_real_inner_le_norm x w)
                (abs_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg v))
            calc
              (4 : ℝ)⁻¹ * |⟪x, v⟫| * |⟪x, w⟫|
                  = (4 : ℝ)⁻¹ * (|⟪x, v⟫| * |⟪x, w⟫|) := by ring
              _ ≤ (4 : ℝ)⁻¹ * ((‖x‖ * ‖v‖) * (‖x‖ * ‖w‖)) :=
                mul_le_mul_of_nonneg_left hp (by positivity)
              _ = (4 : ℝ)⁻¹ * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by ring
          · exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (by positivity)
    _ = ‖v‖ * ‖w‖ *
          (((4 : ℝ)⁻¹ * ‖x‖ ^ 2 + (2 : ℝ)⁻¹) * auo x) := by ring
theorem adVL : Integrable (diY : V → ℝ) := by
  have h := (cYM (V := V) 1
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have heq : diY = fun x : V =>
      ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
        (‖x‖ ^ 1 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold diY auo
    ring
  rw [heq]
  exact h
theorem nyN : Integrable (bsd : V → ℝ) := by
  have h2 := (cYM (V := V) 2
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((4 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have h0 := (cYM (V := V) 0
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have heq : bsd = fun x : V =>
      ((4 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 2 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) +
        ((2 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 0 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold bsd auo
    ring
  rw [heq]
  exact h2.add h0
def b0a (V : Type*) [Qa V] [Qr ℝ V]
    [FiniteDimensional ℝ V] [Qg V] [Ql V] : ℝ :=
  ∫ x : V, diY x
def bEP (V : Type*) [Qa V] [Qr ℝ V]
    [FiniteDimensional ℝ V] [Qg V] [Ql V] : ℝ :=
  ∫ x : V, bsd x
omit [Nontrivial V] in
theorem hj9 : 0 ≤ b0a V :=
  integral_nonneg r6O
omit [Nontrivial V] in
theorem fbe : 0 ≤ bEP V :=
  integral_nonneg g24
def cXB (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
    diY ((afG t)⁻¹ • x)
def bRz (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ * (afG t)⁻¹ *
    bsd ((afG t)⁻¹ • x)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem kAK {t : ℝ} (ht : 0 < t) (x : V) :
    0 ≤ cXB t x := by
  unfold cXB
  exact mul_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
      (inv_nonneg.mpr (a1q ht).le))
    (r6O _)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem g25 {t : ℝ} (ht : 0 < t) (x : V) :
    0 ≤ bRz t x := by
  unfold bRz
  exact mul_nonneg
    (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
        (inv_nonneg.mpr (a1q ht).le))
      (inv_nonneg.mpr (a1q ht).le))
    (g24 _)
theorem kAL {t : ℝ} (ht : 0 < t) :
    Integrable (cXB t : V → ℝ) := by
  unfold cXB
  exact (adVL (V := V)).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
theorem nyO {t : ℝ} (ht : 0 < t) :
    Integrable (bRz t : V → ℝ) := by
  unfold bRz
  exact (nyN (V := V)).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
omit [Nontrivial V] in
theorem adVM {t : ℝ} (ht : 0 < t) :
    ∫ x : V, cXB t x = (afG t)⁻¹ * b0a V := by
  have hr : 0 < afG t := a1q ht
  unfold cXB b0a
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) diY hr.le]
  simp only [smul_eq_mul]
  field_simp [hr.ne']
omit [Nontrivial V] in
theorem adVN {t : ℝ} (ht : 0 < t) :
    ∫ x : V, bRz t x = t⁻¹ * bEP V := by
  have hr : 0 < afG t := a1q ht
  have yT : afG t ^ 2 = t := by
    simpa [afG] using Real.sq_sqrt ht.le
  unfold bRz bEP
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) bsd hr.le]
  simp only [smul_eq_mul]
  have jg : (afG t)⁻¹ * (afG t)⁻¹ = t⁻¹ := by
    field_simp [hr.ne', ht.ne']
    nlinarith [yT]
  calc
    (afG t ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (afG t)⁻¹ *
          (afG t ^ Module.finrank ℝ V * ∫ x : V, bsd x)
        = ((afG t)⁻¹ * (afG t)⁻¹) *
            ∫ x : V, bsd x := by
          field_simp [hr.ne']
    _ = t⁻¹ * ∫ x : V, bsd x := by rw [jg]
def cqp (t : ℝ) (v x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
    b8w v ((afG t)⁻¹ • x)
def aYF (t : ℝ) (v w x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ * (afG t)⁻¹ *
    cO4 v w ((afG t)⁻¹ • x)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVO (t : ℝ) (v w x : V) :
    aYF t v w x = aYF t w v x := by
  unfold aYF
  rw [adVE]
def cjQ (t : ℝ) (x : V) : V →L[ℝ] ℝ :=
  (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹) •
    cXA ((afG t)⁻¹ • x)
def dv9 (t : ℝ) (v x : V) : V →L[ℝ] ℝ :=
  (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹) •
    e7f v ((afG t)⁻¹ • x)
def ghY (t : ℝ) (x : V) : V →L[ℝ] (V →L[ℝ] ℝ) :=
  (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
      (afG t)⁻¹) •
    fAE ((afG t)⁻¹ • x)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem r6P (t : ℝ) (x v : V) :
    cjQ t x v = cqp t v x := by
  simp [cjQ, cqp]
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem nyP (t : ℝ) (v x w : V) :
    dv9 t v x w = aYF t v w x := by
  simp [dv9, aYF]
omit [Qg V] [Ql V] [Nontrivial V] in
@[simp] theorem afFy (t : ℝ) (x w v : V) :
    ghY t x w v = aYF t v w x := by
  simp only [ghY, smul_apply, smul_eq_mul,
    adVF]
  rfl
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem adVP {t : ℝ} (x : V) :
    Qn (eFK t) (cjQ t x) x := by
  let S : V →L[ℝ] V := (afG t)⁻¹ • ContinuousLinearMap.id ℝ V
  have hS : Qn (fun y : V => (afG t)⁻¹ • y) S x := by
    simpa [S] using! S.hasFDerivAt
  have h := ((ghX ((afG t)⁻¹ • x)).comp x hS).const_mul
    (((afG t) ^ Module.finrank ℝ V)⁻¹)
  have h' := h.congr_fderiv (g' := cjQ t x) (by
    ext v
    simp [cjQ, S, cXA]
    ring)
  simpa only [eFK] using! h'
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem nyQ {t : ℝ} (v x : V) :
    Qn (cqp t v) (dv9 t v x) x := by
  let S : V →L[ℝ] V := (afG t)⁻¹ • ContinuousLinearMap.id ℝ V
  have hS : Qn (fun y : V => (afG t)⁻¹ • y) S x := by
    simpa [S] using! S.hasFDerivAt
  have h := ((adVG v ((afG t)⁻¹ • x)).comp x hS).const_mul
    (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹)
  have h' := h.congr_fderiv (g' := dv9 t v x) (by
    ext w
    simp [dv9, S, e7f]
    ring)
  simpa only [cqp] using! h'
omit [Qg V] [Ql V] [Nontrivial V] in
theorem adVQ (t : ℝ) (x : V) :
    Qn (cjQ (V := V) t) (ghY t x) x := by
  let S : V →L[ℝ] V := (afG t)⁻¹ • ContinuousLinearMap.id ℝ V
  have hS : Qn (fun y : V => (afG t)⁻¹ • y) S x := by
    simpa [S] using! S.hasFDerivAt
  have hb : Qn (cXA (V := V))
      (fAE ((afG t)⁻¹ • x)) ((afG t)⁻¹ • x) :=
    adVH _
  have h := (hb.comp x hS).const_smul
    (((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹)
  have h' := h.congr_fderiv (g' := ghY t x) (by
    ext w v
    simp only [ghY, S, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_eq_mul]
    ring)
  simpa only [cjQ] using! h'
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem nyR {t : ℝ} (ht : 0 < t) (v x : V) :
    ‖cqp t v x‖ ≤ ‖v‖ * cXB t x := by
  unfold cqp cXB
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (a1q ht).le _)),
    abs_of_nonneg (inv_nonneg.mpr (a1q ht).le)]
  calc
    ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
        ‖b8w v ((afG t)⁻¹ • x)‖
      ≤ ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ *
          (‖v‖ * diY ((afG t)⁻¹ • x)) := by
        exact mul_le_mul_of_nonneg_left (adVJ v _)
          (mul_nonneg (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
            (inv_nonneg.mpr (a1q ht).le))
    _ = ‖v‖ * (((afG t) ^ Module.finrank ℝ V)⁻¹ *
          (afG t)⁻¹ * diY ((afG t)⁻¹ • x)) := by ring
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem g26 {t : ℝ} (ht : 0 < t) (v w x : V) :
    ‖aYF t v w x‖ ≤ ‖v‖ * ‖w‖ * bRz t x := by
  unfold aYF bRz
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  simp only [abs_inv, abs_pow, abs_of_nonneg (a1q ht).le]
  calc
    ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ * (afG t)⁻¹ *
        ‖cO4 v w ((afG t)⁻¹ • x)‖
      ≤ ((afG t) ^ Module.finrank ℝ V)⁻¹ * (afG t)⁻¹ * (afG t)⁻¹ *
          (‖v‖ * ‖w‖ * bsd ((afG t)⁻¹ • x)) := by
        exact mul_le_mul_of_nonneg_left (adVK v w _)
          (mul_nonneg
            (mul_nonneg (inv_nonneg.mpr (pow_nonneg (a1q ht).le _))
              (inv_nonneg.mpr (a1q ht).le))
            (inv_nonneg.mpr (a1q ht).le))
    _ = ‖v‖ * ‖w‖ * (((afG t) ^ Module.finrank ℝ V)⁻¹ *
          (afG t)⁻¹ * (afG t)⁻¹ *
          bsd ((afG t)⁻¹ • x)) := by ring
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem nyS {t : Real} (ht : 0 < t) (x : V) :
    ‖cjQ t x‖ ≤ cXB t x := by
  apply ContinuousLinearMap.opNorm_le_bound (cjQ t x)
    (kAK ht x)
  intro v
  rw [r6P]
  exact (nyR ht v x).trans_eq (by ring)
omit [FiniteDimensional ℝ V] [Qg V] [Ql V] [Nontrivial V] in
theorem r6Q {t : Real} (ht : 0 < t) (v x : V) :
    ‖dv9 t v x‖ ≤ ‖v‖ * bRz t x := by
  apply ContinuousLinearMap.opNorm_le_bound (dv9 t v x)
    (mul_nonneg (norm_nonneg v) (g25 ht x))
  intro w
  rw [nyP]
  exact (g26 ht v w x).trans_eq (by ring)
theorem i9a {t : ℝ} (ht : 0 < t) (v : V) :
    Integrable (cqp t v : V → ℝ) := by
  refine ((kAL (V := V) ht).const_mul ‖v‖).mono'
    (by
      apply Continuous.aestronglyMeasurable
      unfold cqp b8w auo aQ3 afG
      fun_prop) ?_
  filter_upwards with x
  exact nyR ht v x
theorem i9b {t : ℝ} (ht : 0 < t) (v w : V) :
    Integrable (aYF t v w : V → ℝ) := by
  refine (((nyO (V := V) ht).const_mul ‖w‖).const_mul ‖v‖).mono'
    (by
      apply Continuous.aestronglyMeasurable
      unfold aYF cO4 auo aQ3 afG
      fun_prop) ?_
  filter_upwards with x
  simpa [mul_assoc] using g26 ht v w x
theorem adVR {t : ℝ} (ht : 0 < t) (v : V) :
    (∫ x : V, ‖cqp t v x‖) ≤
      ‖v‖ * (afG t)⁻¹ * b0a V := by
  calc
    (∫ x : V, ‖cqp t v x‖)
        ≤ ∫ x : V, ‖v‖ * cXB t x := by
      exact integral_mono (i9a ht v).norm
        ((kAL (V := V) ht).const_mul ‖v‖)
        (fun x => nyR ht v x)
    _ = ‖v‖ * ((afG t)⁻¹ * b0a V) := by
      rw [integral_const_mul, adVM ht]
    _ = ‖v‖ * (afG t)⁻¹ * b0a V := by ring
theorem r6R {t : ℝ} (ht : 0 < t) (v w : V) :
    (∫ x : V, ‖aYF t v w x‖) ≤
      ‖v‖ * ‖w‖ * t⁻¹ * bEP V := by
  calc
    (∫ x : V, ‖aYF t v w x‖)
        ≤ ∫ x : V, (‖v‖ * ‖w‖) * bRz t x := by
      exact integral_mono (i9b ht v w).norm
        ((nyO (V := V) ht).const_mul (‖v‖ * ‖w‖))
        (fun x => by simpa [mul_assoc] using g26 ht v w x)
    _ = (‖v‖ * ‖w‖) * (t⁻¹ * bEP V) := by
      rw [integral_const_mul, adVN ht]
    _ = ‖v‖ * ‖w‖ * t⁻¹ * bEP V := by ring
end adVD
section adVS
end adVS
end Poincare.acI.Interior.Kernel
end
end
section
namespace Poincare.acI.Interior
theorem adT8
    (C d H L C1 C2 Ct : ℝ) (hC : 0 < C)
    (hd : 0 ≤ d) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hCt : 0 ≤ Ct) :
    ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∃ A : ℝ, 0 < A ∧
      ∀ r B M : ℝ, 0 < r → r ≤ 1 → 0 ≤ B → 0 ≤ M →
        C * ((d * H * M +
          d * L * (2 * (C1 / r) * (2 * B / r + M * r) + (C2 / r ^ 2) * B) /
            (r / 2) ^ (1 / 2 : ℝ)) * (q * r ^ 2) ^ (1 / 4 : ℝ) +
          2 * Ct * B / (q * r ^ 2)) ≤ A * B / r ^ 2 + (1 / 8 : ℝ) * M := by
  let D := C * (d * H + 2 * d * L * C1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let k := 1 / (8 * (D + 1))
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : k ≤ 1 := by
    dsimp [k]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hkD : k * D ≤ (1 / 8 : ℝ) := by
    dsimp [k]
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_iff₀ (by positivity : 0 < 8 * (D + 1))).mpr
    linarith
  let q := k ^ 4 / 4
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    have hp : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
    dsimp [q]
    linarith
  let A := C * k * d * L * (4 * C1 + C2) + 2 * C * Ct / q + 1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨q, hq, hq1, A, hA, ?_⟩
  intro r B M hr hr1 hB hM
  let z := Real.sqrt (r / 2)
  have hz : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have bZG : z ^ 2 = r / 2 := Real.sq_sqrt (by positivity)
  have hz1 : z ≤ 1 := by nlinarith
  have hz4 : z ^ 4 = r ^ 2 / 4 := by
    calc
      z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (r / 2) ^ 2 := by rw [bZG]
      _ = r ^ 2 / 4 := by ring
  have aiw : (q * r ^ 2) ^ (1 / 4 : ℝ) = k * z := by
    have heq : q * r ^ 2 = (k * z) ^ 4 := by
      dsimp [q]
      rw [mul_pow, hz4]
      ring
    rw [heq, ← Real.rpow_natCast_mul (mul_nonneg hk.le hz.le)]
    norm_num
  have kF : (r / 2) ^ (1 / 2 : ℝ) = z := (Real.sqrt_eq_rpow _).symm
  rw [aiw, kF]
  have hcoef : C * k * (d * H * z + 2 * d * L * C1) ≤ (1 / 8 : ℝ) := by
    calc
      C * k * (d * H * z + 2 * d * L * C1) ≤
          C * k * (d * H + 2 * d * L * C1) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le hk.le)
        exact add_le_add (mul_le_of_le_one_right (mul_nonneg hd hH) hz1) le_rfl
      _ = k * D := by dsimp [D]; ring
      _ ≤ (1 / 8 : ℝ) := hkD
  have heq : C * ((d * H * M +
      d * L * (2 * (C1 / r) * (2 * B / r + M * r) + (C2 / r ^ 2) * B) / z) *
      (k * z) + 2 * Ct * B / (q * r ^ 2)) =
      C * k * (d * H * z + 2 * d * L * C1) * M + (A - 1) * B / r ^ 2 := by
    dsimp [A]
    field_simp
    ring
  rw [heq]
  have hterm := mul_le_mul_of_nonneg_right hcoef hM
  have boc : (A - 1) * B / r ^ 2 ≤ A * B / r ^ 2 := by gcongr; linarith
  linarith
end Poincare.acI.Interior
end
section
open Set Filter
open scoped Topology
namespace Poincare.acI
private lemma adTU {f : ℝ → ℝ} {d a t : ℝ}
    (hat : a < t) (hmax : IsLocalMaxOn f (Icc a t) t)
    (hd : Qf f d t) : 0 ≤ d := by
  have hcone : a - t ∈ posTangentConeAt (Icc a t) t :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc a t).segment_subset ⟨hat.le, le_rfl⟩ ⟨le_rfl, hat.le⟩)
  have h := hmax.hasFDerivWithinAt_nonpos hd.hasDerivWithinAt.hasFDerivWithinAt hcone
  change (a - t) * d ≤ 0 at h
  nlinarith
theorem wnP
    {A : Type*} [Qd A] [CompactSpace A]
    {u : A → ℝ → ℝ} {K B U0 a b : ℝ}
    (hK : 0 < K) (hB : 0 ≤ B) (hU0 : 0 ≤ U0)
    (hu : Qb (Function.uncurry u) (univ ×ˢ Icc a b))
    (oC : ∀ q, u q a ≤ U0)
    (hsupport : ∀ (rate : ℝ) (q : A) (t : ℝ),
      K < rate → t ∈ Ioc a b → 0 < u q t →
      IsMaxOn
        (fun p : A × ℝ => Real.exp (-rate * (p.2 - a)) * (u p.1 p.2 + B / K))
        (univ ×ˢ Icc a b) (q, t) →
      ∃ (v : ℝ → ℝ) (d : ℝ),
        v t = u q t ∧
        (∀ᶠ s in 𝓝[Icc a t] t, v s ≤ u q s) ∧
        Qf v d t ∧ d ≤ K * u q t + B) :
    ∀ q t, t ∈ Icc a b →
      u q t ≤ Real.exp (K * (t - a)) * (U0 + B / K) - B / K := by
  have hC : 0 ≤ U0 + B / K := add_nonneg hU0 (div_nonneg hB hK.le)
  have aqO (rate : ℝ) (apU : K < rate) (q : A) (t : ℝ)
      (ht : t ∈ Icc a b) :
      Real.exp (-rate * (t - a)) * (u q t + B / K) ≤ U0 + B / K := by
    by_contra hle
    have hlt := lt_of_not_ge hle
    let G : A × ℝ → ℝ := fun p =>
      Real.exp (-rate * (p.2 - a)) * (u p.1 p.2 + B / K)
    have hG : Qb G (univ ×ˢ Icc a b) :=
      (show Continuous (fun p : A × ℝ => Real.exp (-rate * (p.2 - a))) by
        fun_prop).continuousOn.mul (hu.add continuousOn_const)
    obtain ⟨⟨p, s⟩, hs, hmax⟩ :=
      (isCompact_univ.prod isCompact_Icc).exists_isMaxOn ⟨(q, t), trivial, ht⟩ hG
    have hGs : U0 + B / K < G (p, s) :=
      hlt.trans_le (hmax (a := (q, t)) ⟨trivial, ht⟩)
    have hshift : 0 < u p s + B / K :=
      (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (hC.trans_lt hGs)
    have adTV : Real.exp (-rate * (s - a)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (hK.trans apU).le) (sub_nonneg.mpr hs.2.1))
    have hpos : 0 < u p s := by
      have hmul := mul_le_of_le_one_left hshift.le adTV
      dsimp only [G] at hGs
      linarith
    have has : a < s := lt_of_le_of_ne hs.2.1 (by
      intro heq
      subst s
      have hGa : U0 + B / K < u p a + B / K := by simpa [G] using hGs
      linarith [oC p])
    obtain ⟨v, d, ayF, hbelow, hd, aQ9⟩ :=
      hsupport rate p s apU ⟨has, hs.2.2⟩ hpos hmax
    let w : ℝ → ℝ := fun r => Real.exp (-rate * (r - a)) * (v r + B / K)
    have hlocal : IsLocalMaxOn w (Icc a s) s := by
      filter_upwards [hbelow, self_mem_nhdsWithin] with r hr hmem
      calc
        w r ≤ G (p, r) :=
          mul_le_mul_of_nonneg_left (by linarith : v r + B / K ≤ u p r + B / K)
            (Real.exp_pos _).le
        _ ≤ G (p, s) := hmax ⟨trivial, hmem.1, hmem.2.trans hs.2.2⟩
        _ = w s := by simp only [G, w, ayF]
    have hexp : Qf (fun r : ℝ => Real.exp (-rate * (r - a)))
        (Real.exp (-rate * (s - a)) * (-rate)) s := by
      simpa [id_eq] using (((hasDerivAt_id s).sub_const a).const_mul (-rate)).exp
    have hnonneg := adTU has hlocal
      (hexp.mul (hd.add_const (B / K)))
    rw [ayF] at hnonneg
    have hBK : K * (B / K) = B := mul_div_cancel₀ B hK.ne'
    have hstrict : d - rate * (u p s + B / K) < 0 := by
      nlinarith [mul_pos (sub_pos.mpr apU) hshift]
    nlinarith [mul_neg_of_pos_of_neg (Real.exp_pos (-rate * (s - a))) hstrict]
  intro q t ht
  have hlim : Tendsto
      (fun rate : ℝ => Real.exp (-rate * (t - a)) * (u q t + B / K))
      (𝓝[>] K) (𝓝 (Real.exp (-K * (t - a)) * (u q t + B / K))) :=
    (by fun_prop : Continuous (fun rate : ℝ =>
      Real.exp (-rate * (t - a)) * (u q t + B / K))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
  have hbound := le_of_tendsto hlim
    ((show ∀ᶠ rate in 𝓝[>] K, K < rate from self_mem_nhdsWithin).mono
      fun rate apU => aqO rate apU q t ht)
  have hdiv := (le_div_iff₀ (Real.exp_pos (-K * (t - a)))).mpr
    (by simpa only [mul_comm] using hbound)
  rw [neg_mul, Real.exp_neg, div_inv_eq_mul] at hdiv
  nlinarith
end Poincare.acI
end
section
open Set
universe u
namespace PoincareMT
theorem uTt
    {M : Type u} [Qd M] [CompactSpace M]
    {a b r0 : ℝ} {n : ℕ}
    (_hab : a < b) (hn : 0 < n) (hr0 : r0 < 0)
    (f v : ℝ → M → ℝ)
    (hf : Qb (Function.uncurry f) (Ico a b ×ˢ (univ : Set M)))
    (hderiv : ∀ t ∈ Ico a b, ∀ x : M,
      Qo (fun s : ℝ ↦ f s x) (v t x) (Ico a b) t)
    (hmin : ∀ t ∈ Ico a b, ∀ x : M,
      (∀ y : M, f t x ≤ f t y) → (2 / (n : ℝ)) * (f t x) ^ 2 ≤ v t x)
    (oC : ∀ x : M, r0 ≤ f a x) :
    ∀ t ∈ Ico a b, ∀ x : M,
      r0 / (1 - 2 * r0 * (t - a) / (n : ℝ)) ≤ f t x := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let r : ℝ → ℝ := fun s ↦ r0 / (1 - 2 * r0 * (s - a) / (n : ℝ))
  have hden (s : ℝ) (hs : a ≤ s) : 0 < 1 - 2 * r0 * (s - a) / (n : ℝ) := by
    have hprod : 2 * r0 * (s - a) / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs)) hnR.le
    linarith
  have hr (s : ℝ) (hs : a ≤ s) : r s < 0 := div_neg_of_neg_of_pos hr0 (hden s hs)
  have hra : r a = r0 := by simp [r]
  have epP (s : ℝ) (hs : a ≤ s) :
      Qf r ((2 / (n : ℝ)) * (r s) ^ 2) s := by
    have hd := (hasDerivAt_const s (1 : ℝ)).sub
      ((((hasDerivAt_id s).sub_const a).const_mul (2 * r0)).div_const (n : ℝ))
    convert! (hasDerivAt_const s r0).div hd (ne_of_gt (hden s hs)) using 1
    dsimp [r]
    field_simp
    ring
  intro t ht x
  by_contra hbad
  have ctZ : f t x < r t := lt_of_not_ge hbad
  let K : Set (ℝ × M) := Icc a t ×ˢ univ
  have hsub : K ⊆ Ico a b ×ˢ (univ : Set M) :=
    fun p hp ↦ ⟨⟨hp.1.1, hp.1.2.trans_lt ht.2⟩, hp.2⟩
  have hrc : Qb (fun p : ℝ × M ↦ r p.1) K :=
    (show ContinuousOn r (Icc a t) from
      fun s hs ↦ (epP s hs.1).continuousAt.continuousWithinAt).comp
        continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hwc : Qb (fun p : ℝ × M ↦ f p.1 p.2 - r p.1) K :=
    (hf.mono hsub).sub hrc
  obtain ⟨⟨s, y⟩, hsy, gif⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMinOn
    (show K.Nonempty from ⟨(a, x), ⟨⟨le_rfl, ht.1⟩, mem_univ x⟩⟩) hwc
  change (s ∈ Icc a t) ∧ y ∈ (univ : Set M) at hsy
  have hwy : f s y - r s < 0 :=
    (gif (show (t, x) ∈ K from ⟨⟨ht.1, le_rfl⟩, mem_univ x⟩)).trans_lt
      (sub_neg.mpr ctZ)
  have hsa : a < s := by
    rcases lt_or_eq_of_le hsy.1.1 with hsa | hsa
    · exact hsa
    · rw [← hsa, hra] at hwy
      exact False.elim ((not_lt_of_ge (sub_nonneg.mpr (oC y))) hwy)
  have hsJ : s ∈ Ico a b := ⟨hsa.le, hsy.1.2.trans_lt ht.2⟩
  have oD : ∀ z : M, f s y ≤ f s z := by
    intro z
    have h := gif (show (s, z) ∈ K from ⟨hsy.1, mem_univ z⟩)
    change f s y - r s ≤ f s z - r s at h
    linarith
  have hpos : 0 < v s y - (2 / (n : ℝ)) * (r s) ^ 2 := by
    have hsq : (r s) ^ 2 < (f s y) ^ 2 := by
      have := hr s hsa.le
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq (div_pos (by norm_num : (0 : ℝ) < 2) hnR)
    have := hmin s hsJ y oD
    linarith
  have htime : IsMinOn (fun q : ℝ ↦ f q y - r q) (Icc a s) s := by
    intro q hq
    exact gif (show (q, y) ∈ K from ⟨⟨hq.1, hq.2.trans hsy.1.2⟩, mem_univ y⟩)
  have hdw : Qo (fun q : ℝ ↦ f q y - r q)
      (v s y - (2 / (n : ℝ)) * (r s) ^ 2) (Icc a s) s :=
    ((hderiv s hsJ y).mono fun q hq ↦ ⟨hq.1, hq.2.trans_lt hsJ.2⟩).sub
      (epP s hsa.le).hasDerivWithinAt
  have hcone : a - s ∈ posTangentConeAt (Icc a s) s :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hsa.le])
  have hsign : 0 ≤ (a - s) * (v s y - (2 / (n : ℝ)) * (r s) ^ 2) := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using htime.localize.hasFDerivWithinAt_nonneg hdw hcone
  exact (not_le_of_gt (mul_neg_of_neg_of_pos (sub_neg.mpr hsa) hpos)) hsign
end PoincareMT
end
section
open Set
namespace Poincare.acI
theorem ioC
    {X : Type*} (S : Set X) (size radius time : X → ℝ)
    (hbounded : BddAbove (size '' S)) {L : ℝ} (hL : 0 ≤ L)
    {x : X} (hx : x ∈ S) (hxpos : 0 < size x) :
    ∃ y ∈ S, time y ≤ time x ∧ size x ≤ size y ∧
      radius y + 2 * L / size y ≤ radius x + 2 * L / size x ∧
      ∀ z ∈ S, time z ≤ time y → radius z ≤ radius y + L / size y →
        size z ≤ 2 * size y := by
  classical
  by_contra h
  push Not at h
  have hseq (k : ℕ) : ∃ y ∈ S, time y ≤ time x ∧ size x ≤ size y ∧
      radius y + 2 * L / size y ≤ radius x + 2 * L / size x ∧
      2 ^ k * size x ≤ size y := by
    induction k with
    | zero => exact ⟨x, hx, le_rfl, le_rfl, le_rfl, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hty, hxy, hry, hqy⟩ := ih
      obtain ⟨z, hz, htz, hrz, hqz⟩ := h y hy hty hxy hry
      have hypos : 0 < size y := hxpos.trans_le hxy
      have hstep : 2 * L / size z ≤ L / size y := by
        calc
          2 * L / size z ≤ 2 * L / (2 * size y) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hqz.le
          _ = L / size y := by field_simp
      refine ⟨z, hz, htz.trans hty, hxy.trans (by linarith), ?_, ?_⟩
      · calc
          radius z + 2 * L / size z ≤ radius y + 2 * L / size y := by
            simp only [mul_div_assoc] at hstep ⊢
            linarith
          _ ≤ _ := hry
      · rw [pow_succ]
        nlinarith
  obtain ⟨K, hK⟩ := hbounded
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K / size x) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨y, hy, _, _, _, hqy⟩ := hseq k
  have j4 : size y ≤ K := hK (mem_image_of_mem size hy)
  have jG : K < 2 ^ k * size x := (div_lt_iff₀ hxpos).mp hk
  linarith
end Poincare.acI
end
section
namespace PoincareMT
theorem ikR
    {alpha : Type _} (s : Finset alpha) (tau : alpha → ℝ)
    (hτ : ∀ a ∈ s, 0 < tau a) :
    ∃ T : ℝ, 0 < T ∧ ∀ a ∈ s, T ≤ tau a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro a ha
      simp at ha
  | @insert a s ha ih =>
      have hτs : ∀ b ∈ s, 0 < tau b := by
        intro b hb
        exact hτ b (by simp [hb])
      obtain ⟨T, hT, hTs⟩ := ih hτs
      refine ⟨min T (tau a), lt_min hT (hτ a (by simp)), ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hTs b hb)
end PoincareMT
end
section
open MeasureTheory Set
open scoped ENNReal Manifold ContDiff
noncomputable section
universe u v
namespace PoincareMT.aUD
variable {n : ℕ} {M : Type u} [Qd M] [Qg M] [Ql M]
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
def eFW (e : Qq M ModelE) (φ : C(M, ℝ)) :
    Measure ModelE :=
  (volume.restrict e.target).withDensity (fun y => ENNReal.ofReal (φ (e.symm y)))
def bEp (e : Qq M ModelE) (φ : C(M, ℝ)) : Measure M :=
  (eFW e φ).map e.symm
theorem kBd (e : Qq M ModelE) (φ : C(M, ℝ)) :
    AEMeasurable e.symm (eFW e φ) :=
  (e.symm.continuousOn.aemeasurable e.open_target.measurableSet).mono'
    (withDensity_absolutelyContinuous _ _)
theorem r8K (e : Qq M ModelE) (φ : C(M, ℝ))
    (hcompact : Qv (tsupport φ)) (hsupport : tsupport φ ⊆ e.source)
    (hbound : ∀ x, φ x ≤ 1) :
    eFW e φ ≤ volume.restrict (e '' tsupport φ) := by
  classical
  let K := e '' tsupport φ
  have hK : Qv K := hcompact.image_of_continuousOn (e.continuousOn.mono hsupport)
  have hle : eFW e φ ≤
      (volume.restrict e.target).withDensity (K.indicator (fun _ => 1)) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
    by_cases hyK : y ∈ K
    · simpa only [Set.indicator_of_mem hyK] using ENNReal.ofReal_le_one.mpr (hbound (e.symm y))
    · have hzero : φ (e.symm y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        exact hyK ⟨e.symm y, hmem, e.right_inv hy⟩
      simp only [hzero, ENNReal.ofReal_zero, Set.indicator_of_notMem hyK, le_refl]
  calc
    eFW e φ ≤
        (volume.restrict e.target).withDensity (K.indicator (fun _ => 1)) := hle
    _ = (volume.restrict e.target).restrict K :=
      withDensity_indicator_one hK.measurableSet
    _ ≤ volume.restrict K := Measure.restrict_mono_measure Measure.restrict_le_self K
theorem ad1a (e : Qq M ModelE) (φ : C(M, ℝ))
    (hcompact : Qv (tsupport φ)) (hsupport : tsupport φ ⊆ e.source)
    (hbound : ∀ x, φ x ≤ 1) : IsFiniteMeasure (eFW e φ) := by
  have hK : Qv (e '' tsupport φ) :=
    hcompact.image_of_continuousOn (e.continuousOn.mono hsupport)
  letI : IsFiniteMeasure (volume.restrict (e '' tsupport φ)) :=
    isFiniteMeasure_restrict.mpr hK.measure_ne_top
  exact isFiniteMeasure_of_le _ (r8K e φ hcompact hsupport hbound)
theorem ad1b (e : Qq M ModelE) (φ : C(M, ℝ))
    (hcompact : Qv (tsupport φ)) (hsupport : tsupport φ ⊆ e.source)
    (hbound : ∀ x, φ x ≤ 1) : IsFiniteMeasure (bEp e φ) := by
  letI := ad1a e φ hcompact hsupport hbound
  exact Measure.isFiniteMeasure_map _ _
theorem ad1c (e : Qq M ModelE) (φ : C(M, ℝ))
    (hsupport : tsupport φ ⊆ e.source) {U : Set M} (hU : IsOpen U)
    {x : M} (hxU : x ∈ U) (hpos : 0 < φ x) : bEp e φ U ≠ 0 := by
  have ax7 : x ∈ e.source := hsupport (subset_tsupport _ (ne_of_gt hpos))
  let V : Set ModelE := e.target ∩ e.symm ⁻¹' (U ∩ {z | 0 < φ z})
  have hVopen : IsOpen V :=
    e.isOpen_inter_preimage_symm (hU.inter (isOpen_lt continuous_const φ.continuous))
  have jCt : V.Nonempty := by
    refine ⟨e x, e.map_source ax7, ?_⟩
    change e.symm (e x) ∈ U ∧ 0 < φ (e.symm (e x))
    rw [e.left_inv ax7]
    exact ⟨hxU, hpos⟩
  have hdensity : AEMeasurable (fun y => ENNReal.ofReal (φ (e.symm y)))
      (volume.restrict e.target) :=
    ((φ.continuous.comp_continuousOn e.symm.continuousOn).aemeasurable
      e.open_target.measurableSet).ennreal_ofReal
  intro hzero
  rw [bEp, Measure.map_apply_of_aemeasurable
    (kBd e φ) hU.measurableSet] at hzero
  have aag := (withDensity_apply_eq_zero' hdensity).mp hzero
  rw [Measure.restrict_apply' e.open_target.measurableSet] at aag
  have iXE : volume V = 0 := by
    apply measure_mono_null _ aag
    intro y hy
    exact ⟨⟨ne_of_gt (ENNReal.ofReal_pos.mpr hy.2.2), hy.2.1⟩, hy.1⟩
  exact hVopen.measure_ne_zero volume jCt iXE
variable {iota : Type v} [Finite iota]
theorem ad06
    (e : iota → Qq M ModelE) (φ : iota → C(M, ℝ))
    (hcompact : ∀ i, Qv (tsupport (φ i)))
    (hsupport : ∀ i, tsupport (φ i) ⊆ (e i).source)
    (hbound : ∀ i x, φ i x ≤ 1) :
    IsFiniteMeasure (Measure.sum (fun i => bEp (e i) (φ i))) := by
  letI (i : iota) : IsFiniteMeasure (bEp (e i) (φ i)) :=
    ad1b (e i) (φ i) (hcompact i) (hsupport i) (hbound i)
  infer_instance
theorem ad05
    (e : iota → Qq M ModelE) (φ : iota → C(M, ℝ))
    (hsupport : ∀ i, tsupport (φ i) ⊆ (e i).source)
    (hcover : ∀ x : M, ∃ i, 0 < φ i x) :
    (Measure.sum (fun i => bEp (e i) (φ i))).IsOpenPosMeasure := by
  constructor
  intro U hU hUne hzero
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨i, hi⟩ := hcover x
  apply ad1c (e i) (φ i) (hsupport i) hU hx hi
  apply le_antisymm _ bot_le
  exact (Measure.le_sum (fun i => bEp (e i) (φ i)) i U).trans hzero.le
end PoincareMT.aUD
end
end
section
open MeasureTheory Filter
open scoped Topology ENNReal SchwartzMap LineDeriv
noncomputable section
namespace PoincareMT.bIl
variable {n : ℕ}
local notation "ModelE" => EuclideanSpace ℝ (Fin n)
theorem i9j (f g : 𝓢(ModelE, ℝ)) :
    inner ℝ (f.toLp 2 volume) (g.toLp 2 volume) = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  rw [hf, hg]
  simp [RCLike.inner_apply, mul_comm]
theorem jIj (φ f : 𝓢(ModelE, ℝ)) (v : ModelE) :
    inner ℝ (φ.toLp 2 volume) ((∂_{v} f).toLp 2 volume) =
      -inner ℝ ((∂_{v} φ).toLp 2 volume) (f.toLp 2 volume) := by
  rw [i9j, i9j]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left φ f v
end PoincareMT.bIl
end
end
