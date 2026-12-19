/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Join
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.NhdsSet
import Mathlib.Topology.Order.LeftRight
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.Proper.Basic
import PoincareCore.Part028
import PoincareCore.Part026
import PoincareCore.Part027
import PoincareCore.Part029
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => Continuous
local notation:max "Qi" => IsCompact
local notation:max "Qj" => MDifferentiableAt
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ContDiff
local notation:max "Qm" => ChartedSpace
local notation:max "Qn" => IsManifold
local notation:max "Qo" => Diffeomorph
local notation:max "Qp" => ContinuousOn
local notation:max "Qq" => InnerProductSpace
local notation:max "Qr" => LinearIndependent
local notation:max "Qs" => ContDiffOn
local notation:max "Qt" => ContMDiffAt
local notation:max "Qu" => HasDerivAt
local notation:max "Qv" => ZerothHomotopy
local notation:max "Qw" => OnePoint
local notation:max "Qx" => TangentBundle
local notation:max "Qy" => SeminormedAddCommGroup
local notation:max "Qz" => DecidableEq
local notation:max "Ja" => ContinuousAt
local notation:max "Jb" => LocallyPathConnectedSpace
local notation:max "Jc" => HasFDerivAt
local notation:max "Jd" => DifferentiableAt
local notation:max "Je" => ProperSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Bundle Manifold Metric Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace PoincareMT
variable {E : Type*} [Qb E] [Qe ℝ E]
  {H : Type*} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [Qc M] [Qm H M]
  [RiemannianBundle (fun x : M ↦ Qf I x)]
  {F : Type*} [Qb F] [Qe ℝ F]
theorem nRb [Qn I 1 M]
    {f : M → F} {U : Set M} (hU : IsOpen U)
    (hf : Qg I 𝓘(ℝ, F) 1 f U) (C : ℝ≥0)
    (hC : ∀ y ∈ U,
      letI := normedAddCommGroupTangentSpaceVectorSpace (f y)
      letI := normedSpaceTangentSpaceVectorSpace (f y)
      letI : Qy
          (Qf I y →L[ℝ] Qf 𝓘(ℝ, F) (f y)) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      ‖mfderiv I 𝓘(ℝ, F) f y‖ₑ ≤ C)
    {γ : ℝ → M} (hγ : Qg 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1))
    (hrange : Icc 0 1 ⊆ γ ⁻¹' U) :
    edist (f (γ 0)) (f (γ 1)) ≤ C * pathELength I γ 0 1 := by
  let (z : ℝ) : Qb (Qf 𝓘(ℝ, ℝ) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : ℝ) : Qe ℝ (Qf 𝓘(ℝ, ℝ) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let (z : F) : Qb (Qf 𝓘(ℝ, F) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : F) : Qe ℝ (Qf 𝓘(ℝ, F) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let (y : M) (z : F) : Qy
      (Qf I y →L[ℝ] Qf 𝓘(ℝ, F) z) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let η := f ∘ γ
  have hη : Qs ℝ 1 η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp hγ hrange)
  change edist (η 0) (η 1) ≤ _
  rw [edist_comm (η 0) (η 1), edist_eq_enorm_sub]
  calc
    ‖η 1 - η 0‖ₑ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin η (Icc 0 1) t‖ₑ :=
      enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hη zero_le_one
    _ = ∫⁻ t in Icc 0 1, ‖mfderiv[Icc 0 1] η t 1‖ₑ := by
      simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
      rfl
    _ ≤ ∫⁻ t in Icc 0 1, C * ‖mfderiv[Icc 0 1] γ t 1‖ₑ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hderiv : mfderiv[Icc 0 1] η t =
          (mfderiv I 𝓘(ℝ, F) f (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
        apply mfderiv_comp_mfderivWithin
        · exact (hf.mdifferentiableOn one_ne_zero (γ t) (hrange ht)).mdifferentiableAt
            (hU.mem_nhds (hrange ht))
        · exact hγ.mdifferentiableOn one_ne_zero t ht
        · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
          exact uniqueDiffOn_Icc zero_lt_one t ht
      have bdo : mfderiv[Icc 0 1] η t 1 =
          (mfderiv I 𝓘(ℝ, F) f (γ t)) (mfderiv[Icc 0 1] γ t 1) := congr($hderiv 1)
      rw [bdo]
      apply (ContinuousLinearMap.le_opENorm _ _).trans
      gcongr
      exact hC _ (hrange ht)
    _ = C * pathELength I γ 0 1 := by
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        pathELength_eq_lintegral_mfderivWithin_Icc]
theorem nRc [Qn I 1 M]
    {f : F → M} {U s : Set F}
    (hU : IsOpen U) (hf : Qg 𝓘(ℝ, F) I 1 f U)
    (hs : Convex ℝ s) (hsub : s ⊆ U) (C : ℝ≥0)
    (hC : ∀ z ∈ s,
      letI := normedAddCommGroupTangentSpaceVectorSpace z
      letI := normedSpaceTangentSpaceVectorSpace z
      letI : Qy
          (Qf 𝓘(ℝ, F) z →L[ℝ] Qf I (f z)) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      ‖mfderiv 𝓘(ℝ, F) I f z‖ₑ ≤ C)
    {a b : F} (ha : a ∈ s) (hb : b ∈ s) :
    riemannianEDist I (f a) (f b) ≤ C * edist a b := by
  let (z : ℝ) : Qb (Qf 𝓘(ℝ, ℝ) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : ℝ) : Qe ℝ (Qf 𝓘(ℝ, ℝ) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let (z : F) : Qb (Qf 𝓘(ℝ, F) z) :=
    normedAddCommGroupTangentSpaceVectorSpace z
  let (z : F) : Qe ℝ (Qf 𝓘(ℝ, F) z) :=
    normedSpaceTangentSpaceVectorSpace z
  let (z : F) (y : M) : Qy
      (Qf 𝓘(ℝ, F) z →L[ℝ] Qf I y) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let η := ContinuousAffineMap.lineMap (R := ℝ) a b
  let γ := f ∘ η
  have hη : Icc 0 1 ⊆ ⇑η ⁻¹' s := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact hs.segment_subset ha hb
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have uj : riemannianEDist I (f a) (f b) ≤ pathELength I γ 0 1 := by
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact hf.comp η_smooth (hη.trans (preimage_mono hsub))
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq]
  apply uj.trans
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc (fun t ht ↦ ?_)
  have hderiv : mfderiv[Icc 0 1] γ t =
      (mfderiv 𝓘(ℝ, F) I f (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
    apply mfderiv_comp_mfderivWithin
    · exact (hf.mdifferentiableOn one_ne_zero _ (hsub (hη ht))).mdifferentiableAt
        (hU.mem_nhds (hsub (hη ht)))
    · exact η_smooth.mdifferentiableOn one_ne_zero t ht
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have bdo : mfderiv[Icc 0 1] γ t 1 =
      (mfderiv 𝓘(ℝ, F) I f (η t)) (mfderiv[Icc 0 1] η t 1) := congr($hderiv 1)
  rw [bdo]
  apply (ContinuousLinearMap.le_opENorm _ _).trans
  gcongr
  · exact hC _ (hη ht)
  · simp only [mfderivWithin_eq_fderivWithin]
    exact le_rfl
section
variable {N : Type*} [EMetricSpace N] [Qm H N]
  [RiemannianBundle (fun x : N ↦ Qf I x)] [Qn I 1 N]
  [IsRiemannianManifold I N]
theorem kJO {f : N → F} {U : Set N}
    (hU : IsOpen U) (hf : Qg I 𝓘(ℝ, F) 1 f U)
    (C : ℝ≥0) (hCpos : 0 < C)
    (hC : ∀ y ∈ U,
      letI := normedAddCommGroupTangentSpaceVectorSpace (f y)
      letI := normedSpaceTangentSpaceVectorSpace (f y)
      letI : Qy
          (Qf I y →L[ℝ] Qf 𝓘(ℝ, F) (f y)) :=
        ContinuousLinearMap.toSeminormedAddCommGroup
      ‖mfderiv I 𝓘(ℝ, F) f y‖ₑ ≤ C)
    (x : N) (δ : ℝ≥0) (_hδ : 0 < δ) (hball : Metric.eball x (3 * δ) ⊆ U) :
    LipschitzOnWith C f (Metric.eball x δ) := by
  have aYC : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hCpos.ne'
  intro a ha b hb
  have hxa : edist x a < (δ : ℝ≥0∞) := by simpa only [Metric.mem_eball', edist_comm] using ha
  have hxb : edist x b < (δ : ℝ≥0∞) := by simpa only [Metric.mem_eball', edist_comm] using hb
  have hab : edist a b < 2 * (δ : ℝ≥0∞) := by
    apply (edist_triangle a x b).trans_lt
    simpa only [edist_comm a x, two_mul] using ENNReal.add_lt_add hxa hxb
  rw [mul_comm (C : ℝ≥0∞)]
  apply (ENNReal.div_le_iff_le_mul (Or.inl aYC) (Or.inl ENNReal.coe_ne_top)).mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  have hmin : riemannianEDist I a b < min r (2 * (δ : ℝ≥0∞)) := by
    rw [← IsRiemannianManifold.out a b]
    exact lt_min hr hab
  obtain ⟨γ, hγa, hγb, hγ, uj⟩ := exists_lt_of_riemannianEDist_lt hmin
  have hlen : pathELength I γ 0 1 < 2 * (δ : ℝ≥0∞) := uj.trans_le (min_le_right _ _)
  have hrange : Icc 0 1 ⊆ γ ⁻¹' U := by
    intro t ht
    apply hball
    have hpart : edist a (γ t) ≤ pathELength I γ 0 1 := by
      rw [IsRiemannianManifold.out (I := I) a (γ t)]
      apply (riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc le_rfl ht.2)) hγa rfl ht.1).trans
      exact pathELength_mono le_rfl ht.2
    have hdist : edist x (γ t) < 3 * (δ : ℝ≥0∞) := by
      apply (edist_triangle x a (γ t)).trans_lt
      have := ENNReal.add_lt_add hxa (hpart.trans_lt hlen)
      simpa only [show (3 : ℝ≥0∞) = 1 + 2 by norm_num, add_mul, one_mul] using this
    simpa only [Metric.mem_eball', edist_comm] using hdist
  have himage := nRb hU hf C hC hγ hrange
  rw [hγa, hγb] at himage
  have hdiv : edist (f a) (f b) / C ≤ pathELength I γ 0 1 :=
    (ENNReal.div_le_iff_le_mul (Or.inl aYC) (Or.inl ENNReal.coe_ne_top)).mpr
      (by simpa only [mul_comm] using himage)
  exact hdiv.trans (uj.le.trans (min_le_left _ _))
end
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
theorem gme {f : M → ℝ} (a : M) {x : M}
    (hx : x ∈ (extChartAt (𝓡 n) a).source)
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) f x) (v : Qf (𝓡 n) x) :
    mvfderiv (𝓡 n) f x v =
      fderiv ℝ (f ∘ (extChartAt (𝓡 n) a).symm) ((extChartAt (𝓡 n) a) x)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a) x v) := by
  let c := extChartAt (𝓡 n) a
  let w := mfderiv (𝓡 n) (𝓡 n) c x v
  have hi : mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w = v := by
    have he := congrArg (fun L => L v)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx)
    simpa +instances only [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using! he
  have hf' : Qj (𝓡 n) 𝓘(ℝ, ℝ) f (c.symm (c x)) := by
    simpa only [c.left_inv hx] using hf
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) a).contMDiffAt
    (extChartAt_target_mem_nhds' (c.map_source hx))).mdifferentiableAt (by simp)
  have he := mvfderiv_comp_apply (c x) hf' hc w
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv] at he
  change fderiv ℝ (f ∘ c.symm) (c x) w =
    mvfderiv (𝓡 n) f (c.symm (c x)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c x) w) at he
  rw [hi, c.left_inv hx] at he
  exact he.symm
theorem sHE
    (g : RiemannianMetric n M) {f : ℕ → M → ℝ} {b : M → ℝ}
    (hb : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ b)
    (hs : ∀ K : Set M, Qi K → ∀ᶠ k in atTop, ∀ x ∈ K,
      Qj (𝓡 n) 𝓘(ℝ, ℝ) (f k) x)
    (nQ : ∀ (a : M) (m : ℕ) (K : Set (Qa ℝ (Fin n))),
      Qi K → K ⊆ (extChartAt (𝓡 n) a).target →
      TendstoUniformlyOn
        (fun k => iteratedFDeriv ℝ m (f k ∘ (extChartAt (𝓡 n) a).symm))
        (iteratedFDeriv ℝ m (b ∘ (extChartAt (𝓡 n) a).symm)) atTop K)
    (K : Set M) (hK : Qi K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, |f k x - b x| ≤ ε ∧
      ∀ v : Qf (𝓡 n) x,
        |mvfderiv (𝓡 n) (f k) x v - mvfderiv (𝓡 n) b x v| ≤ ε * g.cV x v := by
  classical
  let P : Set M → Prop := fun A => ∀ᶠ k in atTop, ∀ x ∈ A,
    |f k x - b x| ≤ ε ∧ ∀ v : Qf (𝓡 n) x,
      |mvfderiv (𝓡 n) (f k) x v - mvfderiv (𝓡 n) b x v| ≤ ε * g.cV x v
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall (by simp)
  · intro A B hAB hB
    exact hB.mono fun k hk x hx => hk x (hAB hx)
  · intro A B hA hB
    filter_upwards [hA, hB] with k hkA hkB x hx
    exact hx.elim (hkA x) (hkB x)
  · intro a _
    obtain ⟨r, C, hr, hC, htarget, hcompact, hbound⟩ := g.kKk a
    let c := extChartAt (𝓡 n) a
    let A := Metric.closedBall (c a) r
    let U := c.source ∩ c ⁻¹' Metric.ball (c a) r
    have hc : Qp c c.source := by
      simpa only [c, extChartAt_source] using
        (contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := a)).continuousOn
    have hU : IsOpen U := hc.isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓡 n) a) Metric.isOpen_ball
    have haU : a ∈ U := ⟨mem_extChartAt_source a, Metric.mem_ball_self hr⟩
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU), ?_⟩
    have hv : TendstoUniformlyOn (fun k => f k ∘ c.symm) (b ∘ c.symm) atTop A := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
            (nQ a 0 A (isCompact_closedBall _ _) htarget)
    have hd : TendstoUniformlyOn (fun k => fderiv ℝ (f k ∘ c.symm))
        (fderiv ℝ (b ∘ c.symm)) atTop A := by
      simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn
            (Poincare.Analysis.Calculus.dj5 0
              (nQ a 1 A (isCompact_closedBall _ _) htarget))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv ε hε,
      Metric.tendstoUniformlyOn_iff.mp hd (ε / C) (div_pos hε hC),
      hs (c.symm '' A) hcompact] with k hkv hkd hks x hx
    have hxA : c x ∈ A := Metric.ball_subset_closedBall hx.2
    have aIa : x ∈ c.symm '' A := ⟨c x, hxA, c.left_inv hx.1⟩
    constructor
    · simpa only [Function.comp_apply, c.left_inv hx.1, Real.dist_eq, abs_sub_comm] using
        (hkv (c x) hxA).le
    · intro v
      rw [gme a hx.1 (hks x aIa) v,
        gme a hx.1 (hb.mdifferentiable (by simp) x) v]
      let w : Qa ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) c x v
      have hw : ‖w‖ ≤ C * g.cV x v := by
        have he := (hbound (c x) hxA).2
        rw [c.left_inv hx.1] at he
        exact he v
      have hdn : ‖fderiv ℝ (f k ∘ c.symm) (c x) -
          fderiv ℝ (b ∘ c.symm) (c x)‖ ≤ ε / C := by
        simpa only [dist_eq_norm, norm_sub_rev] using (hkd (c x) hxA).le
      calc
        _ = ‖(fderiv ℝ (f k ∘ c.symm) (c x) -
            fderiv ℝ (b ∘ c.symm) (c x)) w‖ := by
          simp only [sub_apply, Real.norm_eq_abs]
          rfl
        _ ≤ ‖fderiv ℝ (f k ∘ c.symm) (c x) -
            fderiv ℝ (b ∘ c.symm) (c x)‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (ε / C) * (C * g.cV x v) :=
          mul_le_mul hdn hw (norm_nonneg _) (div_nonneg hε.le hC.le)
        _ = ε * g.cV x v := by field_simp
section Product
variable {m : ℕ} {N : Type*} [Qc N]
  [Qm (Qa ℝ (Fin m)) N]
omit [Qn (𝓡 n) ∞ M] in
theorem nR6 {e : N × ℝ → M} {f : M → ℝ}
    {y : N} {s : ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) f (e (y, s)))
    (he : Qj ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 n) e (y, s)) :
    deriv (fun t => f (e (y, t))) s =
      mvfderiv (𝓡 n) f (e (y, s))
        (mfderiv ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 n) e (y, s) (0, 1)) := by
  have hh := mvfderiv_comp_apply (y, s) hf he (0, 1)
  have hd := mfderiv_prod_eq_add_apply (v := (0, 1)) (hf.comp (y, s) he)
  simp only [map_zero, zero_add, mfderiv_eq_fderiv] at hd
  exact hd.symm.trans hh
omit [Qn (𝓡 n) ∞ M] in
theorem nR7 {e : N × ℝ → M} {f : M → ℝ}
    {y : N} {s : ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) f (e (y, s)))
    (he : Qj ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 n) e (y, s))
    (v : Qf (𝓡 m) y) :
    mvfderiv (𝓡 m) (fun z => f (e (z, s))) y v =
      mvfderiv (𝓡 n) f (e (y, s))
        (mfderiv ((𝓡 m).prod 𝓘(ℝ, ℝ)) (𝓡 n) e (y, s) (v, 0)) := by
  have hh := mvfderiv_comp_apply (y, s) hf he (v, 0)
  have hd := mfderiv_prod_eq_add_apply (I := 𝓡 m) (I' := 𝓘(ℝ, ℝ))
    (I'' := 𝓘(ℝ, ℝ)) (v := (v, 0)) (hf.comp (y, s) he)
  simp only [map_zero, add_zero] at hd
  exact hd.symm.trans hh
end Product
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter Set
noncomputable section
namespace PoincareMT.aO
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jgN {φ : ℝ → ℝ} {t₀ : ℝ}
    (hmax : IsLocalMax φ t₀) (hc : Ja φ t₀) :
    deriv (deriv φ) t₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd : deriv φ t₀ = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin φ t₀ := isLocalMin_of_deriv_deriv_pos hpos hd hc
  have hconst : ∀ᶠ t in 𝓝 t₀, φ t = φ t₀ := by
    filter_upwards [hmax, hmin] with t h₁ h₂
    exact le_antisymm h₁ h₂
  have e9J : deriv φ =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventually_nhds] with t ht
    have h := Filter.EventuallyEq.deriv_eq ht
    simpa using h
  have h0 : deriv (deriv φ) t₀ = 0 := by
    rw [Filter.EventuallyEq.deriv_eq e9J]
    simp
  rw [h0] at hpos
  exact (lt_irrefl 0) hpos
set_option backward.isDefEq.respectTransparency false in
private theorem nSb
    {X : (x : M) → Qf (𝓡 n) x} {γ : ℝ → M} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ X t₀) {F : M → ℝ}
    (hF : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ F) :
    ∀ᶠ t in 𝓝 t₀, Qu (F ∘ γ)
      (mvfderiv (𝓡 n) F (γ t) (X (γ t))) t := by
  filter_upwards [hγ] with t ht
  have hFd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) F (γ t)
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F (γ t)) :=
    ((hF (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hFd.comp t ht
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply hcomp.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) F (γ t))
    (one_smul ℝ (X (γ t)))).trans (one_smul ℝ _).symm
private theorem nSc (q : M)
    (v : Qf (𝓡 n) q) :
    ∃ γ : ℝ → M, γ 0 = q ∧
      IsMIntegralCurveAt γ (FiberBundle.extend (Qa ℝ (Fin n)) v) 0 := by
  apply exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0
  exact FiberBundle.contMDiffAt_extend (k := 1) (𝓡 n)
    (Qa ℝ (Fin n)) v
private lemma cq7
    {V W : (x : M) → Qf (𝓡 n) x} {x : M}
    (hV : Qt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) x)
    (hW : Qt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) x) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => g.inner y (V y) (W y)) x := by
  have h := ((g.contMDiff x).clm_bundle_apply hV).clm_bundle_apply hW
  simpa using (Bundle.contMDiffAt_totalSpace.mp h).2
theorem e9w
    {f : M → ℝ} (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (hmax : IsLocalMax f q) : mvfderiv (𝓡 n) f q = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨γ, hγ0, hγ⟩ := nSc q v
  have hev := nSb hγ hf
  have h0 := hev.self_of_nhds
  have hcont : Ja γ 0 := hγ.hasMFDerivAt.continuousAt
  have cq8 : IsLocalMax (f ∘ γ) 0 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 q) := hγ0 ▸ hcont.tendsto
    have d3q : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) ≤ f q := htend.eventually hmax
    filter_upwards [d3q] with t ht
    simpa [Function.comp, hγ0] using ht
  have hz : deriv (f ∘ γ) 0 = 0 := cq8.deriv_eq_zero
  rw [h0.deriv] at hz
  rw [hγ0, FiberBundle.extend_apply_self] at hz
  exact hz
theorem nSd
    (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (hmax : IsLocalMax f q) (v : Qf (𝓡 n) q) :
    D.k8 f q v v ≤ 0 := by
  have aqb : mvfderiv (𝓡 n) f q = 0 :=
    e9w hf hmax
  let X := FiberBundle.extend (Qa ℝ (Fin n)) v
  obtain ⟨γ, hγ0, hγ⟩ := nSc q v
  have kKo : ∀ᶠ t in 𝓝 (0 : ℝ), Qu (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ t) (X (γ t))) t :=
    nSb hγ hf
  have hφ' : deriv (f ∘ γ) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => mvfderiv (𝓡 n) f (γ t) (X (γ t))) := by
    filter_upwards [kKo] with t ht
    exact ht.deriv
  have hXf : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => mvfderiv (𝓡 n) f y (X y)) q := by
    have oR := (D.bp1 hf) q
    have hinner := cq7 (g := g) oR
      (FiberBundle.contMDiffAt_extend (k := ∞)
        (𝓡 n) (Qa ℝ (Fin n)) v)
    apply hinner.congr_of_eventuallyEq
    filter_upwards [] with z
    exact D.aha f z (X z) |>.symm
  have h2 : Qu
      (fun t => mvfderiv (𝓡 n) f (γ t) (X (γ t)))
      (mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y))
        (γ 0) (X (γ 0))) 0 := by
    have hFd := hXf.mdifferentiableAt (by simp)
    have g8t := hFd.hasMFDerivAt
    rw [← hγ0] at g8t
    have hcomp := g8t.comp 0 hγ.hasMFDerivAt
    rw [hasDerivAt_iff_hasFDerivAt]
    apply hcomp.hasFDerivAt.congr_fderiv
    ext
    exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => mvfderiv (𝓡 n) f y (X y)) (γ 0))
      (one_smul ℝ (X (γ 0)))).trans (one_smul ℝ _).symm
  have hdd : deriv (deriv (f ∘ γ)) 0 =
      mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y)) q (X q) := by
    rw [Filter.EventuallyEq.deriv_eq hφ', h2.deriv, hγ0]
  have hcont : Ja γ 0 := hγ.hasMFDerivAt.continuousAt
  have cq8 : IsLocalMax (f ∘ γ) 0 := by
    have htend : Tendsto γ (𝓝 0) (𝓝 q) := hγ0 ▸ hcont.tendsto
    have d3q : ∀ᶠ t in 𝓝 (0 : ℝ), f (γ t) ≤ f q := htend.eventually hmax
    filter_upwards [d3q] with t ht
    simpa [Function.comp, hγ0] using ht
  have g8u : Ja (f ∘ γ) 0 := ((hf (γ 0)).continuousAt.comp hcont)
  have atw : deriv (deriv (f ∘ γ)) 0 ≤ 0 :=
    jgN cq8 g8u
  have hconn : mvfderiv (𝓡 n) f q
      (D.connection X q (X q)) = 0 := by simp [aqb]
  unfold k8 axg
  change mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y (X y)) q (X q) -
      mvfderiv (𝓡 n) f q (D.connection X q (X q)) ≤ 0
  rw [← hdd, hconn, sub_zero]
  exact atw
theorem hessian_nonneg_of_isLocalMin
    (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (hmin : IsLocalMin f q) (v : Qf (𝓡 n) q) :
    0 ≤ D.k8 f q v v := by
  have h := nSd D (f := fun x => -f x)
    (hf.neg) (q := q) hmin.neg v
  have hneg : D.k8 (fun x => -f x) q v v = -D.k8 f q v v := by
    unfold aO.k8 aO.axg
    change
      (mvfderiv (𝓡 n) (fun x => mvfderiv (𝓡 n) (fun z => -f z) x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)) q)
          (FiberBundle.extend (Qa ℝ (Fin n)) v q) -
        (mvfderiv (𝓡 n) (fun z => -f z) q)
          (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) q
            (FiberBundle.extend (Qa ℝ (Fin n)) v q)) = _
    have hfun : (fun z => -f z) = -f := by
      funext z
      simp
    rw [hfun]
    have hinner :
        (fun x => mvfderiv (𝓡 n) (-f) x
          (FiberBundle.extend (Qa ℝ (Fin n)) v x)) =
          (fun x => -mvfderiv (𝓡 n) f x
            (FiberBundle.extend (Qa ℝ (Fin n)) v x)) := by
      funext x
      rw [mvfderiv_neg]
      simp
    have o9 :
        (fun x => -mvfderiv (𝓡 n) f x
          (FiberBundle.extend (Qa ℝ (Fin n)) v x)) =
          -(fun x => mvfderiv (𝓡 n) f x
            (FiberBundle.extend (Qa ℝ (Fin n)) v x)) := by
      funext x
      rfl
    rw [hinner, mvfderiv_neg]
    rw [o9, mvfderiv_neg]
    change
      -(mvfderiv (𝓡 n) (fun y => mvfderiv (𝓡 n) f y
          (FiberBundle.extend (Qa ℝ (Fin n)) v y)) q
          (FiberBundle.extend (Qa ℝ (Fin n)) v q)) -
        (-(mvfderiv (𝓡 n) f q
          (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v) q
            (FiberBundle.extend (Qa ℝ (Fin n)) v q)))) = _
    ring
  rw [hneg] at h
  linarith
theorem laplacian_nonpos_of_isLocalMax
    (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (hmax : IsLocalMax f q) : D.laplacian f q ≤ 0 := by
  unfold laplacian
  exact Finset.sum_nonpos fun i _ => D.nSd hf hmax _
theorem laplacian_nonneg_of_isLocalMin
    (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {q : M}
    (hmin : IsLocalMin f q) : 0 ≤ D.laplacian f q := by
  unfold laplacian
  exact Finset.sum_nonneg fun i _ => D.hessian_nonneg_of_isLocalMin hf hmin _
end PoincareMT.aO
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem biq (D : aO g) {f h : M → ℝ} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) h x) :
    D.gradient (fun y => f y * h y) x =
      f x • D.gradient h x + h x • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, mvfderiv_fun_mul hf hh]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, D.aha]
theorem sHF (D : aO g) {f h : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (u v : Qf (𝓡 n) x) :
    D.k8 (fun y => f y * h y) x u v =
      f x * D.k8 h x u v + h x * D.k8 f x u v +
      mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) h x v +
      mvfderiv (𝓡 n) h x u * mvfderiv (𝓡 n) f x v := by
  have hfx := (hf x).mdifferentiableAt (by simp)
  have hhx := (hh x).mdifferentiableAt (by simp)
  have hgf := (D.aH7 (hf x)).mdifferentiableAt (by simp)
  have hgh := (D.aH7 (hh x)).mdifferentiableAt (by simp)
  have hfh : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y * h y) x :=
    (hf x).smul (hh x)
  have heq : D.gradient (fun y => f y * h y) =
      f • D.gradient h + h • D.gradient f := by
    funext y
    exact D.biq ((hf y).mdifferentiableAt (by simp))
      ((hh y).mdifferentiableAt (by simp))
  rw [D.aHf hfh,
    D.aHf (hf x),
    D.aHf (hh x), heq,
    D.connection.isCovariantDerivativeOn.add (hfx.smul_section hgh)
      (hhx.smul_section hgf),
    D.connection.isCovariantDerivativeOn.leibniz hgh hfx,
    D.connection.isCovariantDerivativeOn.leibniz hgf hhx]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul,
    D.aha]
  ring
theorem eH4 (D : aO g) {f h : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    D.laplacian (fun y => f y * h y) x =
      f x * D.laplacian h x + h x * D.laplacian f x +
      2 * g.inner x (D.gradient f x) (D.gradient h x) := by
  let : Bundle.RiemannianBundle (Qf (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hsum : (∑ i, mvfderiv (𝓡 n) f x (b i) * mvfderiv (𝓡 n) h x (b i)) =
      g.inner x (D.gradient f x) (D.gradient h x) := by
    simp_rw [← D.aha]
    change (∑ i, inner ℝ (D.gradient f x) (b i) *
      inner ℝ (D.gradient h x) (b i)) = inner ℝ (D.gradient f x) (D.gradient h x)
    calc
      _ = ∑ i, inner ℝ (D.gradient f x) (b i) *
          inner ℝ (b i) (D.gradient h x) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (b i) (D.gradient h x)]
      _ = _ := b.sum_inner_mul_inner _ _
  have hsum' : (∑ i, mvfderiv (𝓡 n) h x (b i) * mvfderiv (𝓡 n) f x (b i)) =
      g.inner x (D.gradient f x) (D.gradient h x) := by
    simpa only [mul_comm] using hsum
  unfold laplacian
  simp_rw [D.sHF hf hh]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  change f x * (∑ i, D.k8 h x (b i) (b i)) +
      h x * (∑ i, D.k8 f x (b i) (b i)) +
      (∑ i, mvfderiv (𝓡 n) f x (b i) * mvfderiv (𝓡 n) h x (b i)) +
      (∑ i, mvfderiv (𝓡 n) h x (b i) * mvfderiv (𝓡 n) f x (b i)) = _
  rw [hsum, hsum']
  ring
theorem g8s (D : aO g) {f : M → ℝ}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    D.laplacian (fun y => (f y) ^ 2) x =
      2 * f x * D.laplacian f x +
      2 * g.inner x (D.gradient f x) (D.gradient f x) := by
  simpa only [pow_two, two_mul, add_mul] using D.eH4 hf hf x
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma vX.contMDiffAt_extend {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qf (𝓡 n) x) :
    Qt (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ T y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x := by
  classical
  choose s hs hsm using fun i ↦
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n)
      (Qa ℝ (Fin n)) (v i)
  let U : Set M := ⋂ i, interior (s i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_interior
  have hx : x ∈ U := Set.mem_iInter.mpr fun i ↦
    mem_interior_iff_mem_nhds.mpr (hs i)
  apply (hT.2 U hU
    (fun i y ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y) ?_).contMDiffAt
    (hU.mem_nhds hx)
  intro i
  exact (hsm i).mono fun y hy ↦ interior_subset (Set.mem_iInter.mp hy i)
lemma cYN {k : ℕ}
    (D : aO g) {S T : r6 n M k}
    (hS : vX S) (hT : vX T) :
    D.j7 (fun x v ↦ S x v - T x v) =
      fun x v ↦ D.j7 S x v -
        D.j7 T x v := by
  funext x v
  unfold j7
  have hSx := (vX.contMDiffAt_extend hS x (fun i ↦ v i.succ))
  have hTx := (vX.contMDiffAt_extend hT x (fun i ↦ v i.succ))
  have hderiv :
      mvfderiv (𝓡 n) (fun y ↦ (S y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y) -
        T y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y))) x
        (v 0) =
      mvfderiv (𝓡 n) (fun y ↦ S y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) x (v 0) -
        mvfderiv (𝓡 n) (fun y ↦ T y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) x (v 0) := by
    have hfun : (fun y ↦ S y (fun i ↦
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y) -
        T y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) =
        (fun y ↦ S y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) -
        (fun y ↦ T y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) := by
      funext y
      rfl
    rw [hfun]
    have hm := mvfderiv_sub (hSx.mdifferentiableAt (by simp))
      (hTx.mdifferentiableAt (by simp))
    simpa [mvfderiv, Pi.sub_apply] using congrArg (fun L ↦ L (v 0)) hm
  rw [hderiv]
  rw [Finset.sum_sub_distrib]
  ring
lemma crw {k : ℕ}
    (D : aO g) {S T : r6 n M k}
    (hS : vX S) (hT : vX T) :
    D.j7 (fun y z => S y z + T y z) =
      fun y z => D.j7 S y z + D.j7 T y z := by
  funext x v
  have h := mvfderiv_fun_add
    ((vX.contMDiffAt_extend hS x (fun i => v i.succ)).mdifferentiableAt (by simp))
    ((vX.contMDiffAt_extend hT x (fun i => v i.succ)).mdifferentiableAt (by simp))
  simp only [j7, h, add_apply, Finset.sum_add_distrib]
  ring
lemma d41 {k : ℕ}
    (D : aO g) {T : r6 n M k}
    (hT : vX T) (c : ℝ) :
    D.j7 (fun y z => c * T y z) =
      fun y z => c * D.j7 T y z := by
  funext x v
  have h := mvfderiv_fun_mul (mdifferentiableAt_const (c := c))
    ((vX.contMDiffAt_extend hT x (fun i => v i.succ)).mdifferentiableAt (by simp))
  simp only [j7, h, mvfderiv_const, smul_zero, add_zero,
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring
lemma bpY {k : ℕ}
    (D : aO g) (T : r6 n M k)
    (σ : Equiv.Perm (Fin k)) (x : M)
    (v : Fin (k + 1) → Qf (𝓡 n) x) :
    D.j7
        (fun y w ↦ T y (w ∘ σ)) x v =
      D.j7 T x
        (Fin.cons (v 0) (fun i ↦ v (σ i).succ)) := by
  simp only [j7, Fin.cons_succ, Fin.cons_zero]
  congr 1
  rw [← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  congr 2
  funext j
  simp only [Function.update_apply, Function.comp_apply]
  by_cases hji : σ j = i
  · subst i
    simp [σ.injective.eq_iff]
  · simp
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Filter Set
universe u
namespace PoincareMT.vX
variable {n : ℕ} {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
lemma ceh {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    {X : Fin k → (x : M) → Qf (𝓡 n) x} {x : M}
    (hX : ∀ i, Qt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (X i)) x) :
    Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => T y (fun i => X i y)) x := by
  classical
  let E := Qa ℝ (Fin n)
  let V := Qf (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let S := e.localFrame b
  let C := e.localFrameCoeff (𝓡 n) b
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  have hc (i : Fin k) (j : Fin n) : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => C j y (X i y)) x := contMDiffAt_localFrameCoeff b hx (hX i) j
  have hs (a : Fin k → Fin n) : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => T y (fun i => S (a i) y)) x :=
    (hT.2 e.baseSet e.open_baseSet (fun i => S (a i))
      (fun i => e.contMDiffOn_localFrame_baseSet ∞ b (a i))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)
  have hsum : Qt (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => ∑ a : Fin k → Fin n,
        (∏ i, C (a i) y (X i y)) * T y (fun i => S (a i) y)) x :=
    ContMDiffAt.sum fun a _ => (ContMDiffAt.prod fun i _ => hc i (a i)).mul (hs a)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  obtain ⟨A, hA⟩ := hT.1 y
  simp_rw [hA]
  have hdecomp : (fun i => X i y) =
      (fun i => ∑ j : Fin n, C j y (X i y) • S j y) := by
    funext i
    exact e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
  rw [hdecomp, A.map_sum]
  simp only [A.map_smul_univ, smul_eq_mul]
set_option backward.isDefEq.respectTransparency false in
lemma hN6 {k : ℕ} {T : r6 n M k}
    (hT : vX T)
    {X : Fin k → (x : M) → Qf (𝓡 n) x} {x : M}
    (hX : ∀ i, Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (X i)) x) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) (fun y => T y (fun i => X i y)) x := by
  classical
  let E := Qa ℝ (Fin n)
  let V := Qf (𝓡 n) (M := M)
  let e := trivializationAt E V x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let S := e.localFrame b
  let C := e.localFrameCoeff (𝓡 n) b
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E V x
  have hc (i : Fin k) (j : Fin n) : Qj (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => C j y (X i y)) x := mdifferentiableAt_localFrameCoeff b hx (hX i) j
  have hs (a : Fin k → Fin n) : Qj (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => T y (fun i => S (a i) y)) x :=
    ((hT.2 e.baseSet e.open_baseSet (fun i => S (a i))
      (fun i => e.contMDiffOn_localFrame_baseSet ∞ b (a i))).contMDiffAt
        (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsum : Qj (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => ∑ a : Fin k → Fin n,
        (∏ i, C (a i) y (X i y)) * T y (fun i => S (a i) y)) x := by
    have hp (a : Fin k → Fin n) : Qj (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y => ∏ i, C (a i) y (X i y)) x := by
      convert (MDifferentiableAt.prod (t := Finset.univ) fun i _ => hc i (a i)) using 1 <;>
        first | rfl | (ext y; simp only [Finset.prod_apply])
    convert (MDifferentiableAt.sum (t := Finset.univ) fun a _ => (hp a).mul (hs a)) using 1 <;>
      first | rfl | (ext y; simp only [Finset.sum_apply, Pi.mul_apply])
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  obtain ⟨A, hA⟩ := hT.1 y
  simp_rw [hA]
  have hdecomp : (fun i => X i y) =
      (fun i => ∑ j : Fin n, C j y (X i y) • S j y) := by
    funext i
    exact e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
  rw [hdecomp, A.map_sum]
  simp only [A.map_smul_univ, smul_eq_mul]
end PoincareMT.vX
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
structure dGw {n : ℕ} {X : Type u} [Qc X]
    {time : X → ℝ} {I : mO}
    (F : ald n X time I) (D : a83) : Prop where
  jZd : ∀ (K L : mO)
    (γ : bwn F (D.interval K))
    (η : bwn F (D.interval L))
    (t₀ : ℝ) (hK : t₀ ∈ K.domain) (hL : t₀ ∈ L.domain),
    γ.curve ⟨t₀, hK⟩ = η.curve ⟨t₀, hL⟩ →
    ∀ (t : ℝ) (htK : t ∈ K.domain) (htL : t ∈ L.domain),
      γ.curve ⟨t, htK⟩ = η.curve ⟨t, htL⟩
  mnK : ∀ (C : Type v) [Qc C]
    (K L : mO)
    (e : a7V F (D.interval K) C)
    (f : a7V F (D.interval L) C)
    (t₀ : ℝ) (hK : t₀ ∈ K.domain) (hL : t₀ ∈ L.domain)
    (source : C → F.Point),
    e.cvJ ⟨t₀, hK⟩ source → f.cvJ ⟨t₀, hL⟩ source →
    ∀ (t : ℝ) (htK : t ∈ K.domain) (htL : t ∈ L.domain) (x : C),
      e.tol9 (⟨t, htK⟩, x) = f.tol9 (⟨t, htL⟩, x)
  iGh : ∀ (C : Type v) [Qc C]
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : a7V F (D.interval K) C),
    ∃ r : a7V F (D.interval L) C,
      ∀ (t : (D.interval L).Point) (x : C),
        r.tol9 (t, x) =
          e.tol9 (aGP (D.interval L) (D.interval K) h t, x)
  fgq : ∀ (C : Type v) [Qc C]
    [Qm (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (K L : mO) (h : L.domain ⊆ K.domain)
    (e : auf F (D.interval K) C),
    ∃ r : auf F (D.interval L) C,
      ∀ (t : (D.interval L).Point) (x : C),
        r.tol9 (t, x) =
          e.tol9 (aGP (D.interval L) (D.interval K) h t, x)
  iGi : ∀ (C C' : Type v)
    [Qc C] [Qc C'] (K : mO)
    (e : a7V F (D.interval K) C)
    (j : C' → C), Topology.IsEmbedding j →
    ∃ r : a7V F (D.interval K) C',
      ∀ (t : (D.interval K).Point) (x : C'),
        r.tol9 (t, x) = e.tol9 (t, j x)
  fgr : ∀ (C : Type v) [Qc C]
    [Qm (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (K : mO) (e : auf F (D.interval K) C)
    (U : TopologicalSpace.Opens C),
    ∃ r : auf F (D.interval K) U,
      ∀ (t : (D.interval K).Point) (x : U),
        r.tol9 (t, x) = e.tol9 (t, x.val)
  iGj : ∀ (C : Type v) [Qc C]
    [Qm (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (K : mO) (B : Type u) (J : B → mO)
    (hsubset : ∀ b, (J b).domain ⊆ K.domain),
    (∀ b, IsOpen {t : K.domain | t.val ∈ (J b).domain}) →
    (∀ t : K.domain, ∃ b, t.val ∈ (J b).domain) →
    ∀ (dGx : ∀ b, auf F (D.interval (J b)) C),
    (∀ (b c : B) (t : ℝ) (hb : t ∈ (J b).domain) (hc : t ∈ (J c).domain) (x : C),
      (dGx b).tol9 (⟨t, hb⟩, x) =
        (dGx c).tol9 (⟨t, hc⟩, x)) →
    ∃ e : auf F (D.interval K) C,
      (∀ (b : B) (t : (D.interval (J b)).Point) (x : C),
        e.tol9
            (aGP (D.interval (J b)) (D.interval K) (hsubset b) t, x) =
          (dGx b).tol9 (t, x)) ∧
      (∀ (b : B) (t₀ : (D.interval (J b)).Point) (source : C → F.Point),
        (dGx b).toa7V.cvJ t₀ source →
        e.toa7V.cvJ
          (aGP (D.interval (J b)) (D.interval K) (hsubset b) t₀)
          source)
  d7P : ∀ (C : Type v) [Qc C]
    [Qm (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (K : mO) (e : auf F (D.interval K) C),
    Nonempty (aPa e)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Set Filter
namespace PoincareMT
private theorem ql5
    {E : Type*} [Qb E] [Qe ℝ E] [CompleteSpace E]
    {H : Type*} [Qc H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [Qc M] [Qm H M] [Qn J ∞ M]
    {f : M → ℝ} (hf : Qk J 𝓘(ℝ) ∞ f)
    (A B : (p : M) → Qf J p) (a b : ℝ)
    (hA : ∀ p, mfderiv J 𝓘(ℝ) f p (A p) = a)
    (hB : ∀ p, mfderiv J 𝓘(ℝ) f p (B p) = b)
    (p : M)
    (hAd : Qj J (J.prod 𝓘(ℝ, E)) (T% A) p)
    (hBd : Qj J (J.prod 𝓘(ℝ, E)) (T% B) p) :
    mfderiv J 𝓘(ℝ) f p (VectorField.mlieBracket J A B p) = 0 := by
  have : Qn J (minSmoothness ℝ 2) M := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let e := extChartAt J p
  let g : E → ℝ := f ∘ e.symm
  let V := VectorField.mpullbackWithin 𝓘(ℝ, E) J e.symm A (range J)
  let W := VectorField.mpullbackWithin 𝓘(ℝ, E) J e.symm B (range J)
  have hmem : e p ∈ e.target := mem_extChartAt_target p
  have hrange : e p ∈ range J := extChartAt_target_subset_range p hmem
  have hpe : e.symm (e p) = p := e.left_inv (mem_extChartAt_source p)
  have hg : ContDiffWithinAt ℝ ∞ g (range J) (e p) :=
    ((hf p).comp_contMDiffWithinAt_of_eq
      (contMDiffWithinAt_extChartAt_symm_range p hmem) hpe).contDiffWithinAt
  have hdiff (Z : (q : M) → Qf J q)
      (hZ : Qj J (J.prod 𝓘(ℝ, E)) (T% Z) p) :
      DifferentiableWithinAt ℝ
        (VectorField.mpullbackWithin 𝓘(ℝ, E) J e.symm Z (range J)) (range J) (e p) := by
    simpa only [preimage_univ, univ_inter] using
      (hZ.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_vectorField
  have hchain (z : E) (hz : z ∈ e.target) :
      fderivWithin ℝ g (range J) z =
        (mfderiv J 𝓘(ℝ) f (e.symm z)).comp
          (mfderivWithin 𝓘(ℝ, E) J e.symm (range J) z) := by
    have hd := mfderiv_comp_mfderivWithin z
      ((hf (e.symm z)).mdifferentiableAt (by simp))
      (mdifferentiableWithinAt_extChartAt_symm hz)
      ((J.uniqueDiffOn z (extChartAt_target_subset_range p hz)).uniqueMDiffWithinAt)
    simpa only [mfderivWithin_eq_fderivWithin] using hd
  have hact (Z : (q : M) → Qf J q) (c : ℝ)
      (hZ : ∀ q, mfderiv J 𝓘(ℝ) f q (Z q) = c) :
      (fun z ↦ fderivWithin ℝ g (range J) z
        (VectorField.mpullbackWithin 𝓘(ℝ, E) J e.symm Z (range J) z))
        =ᶠ[𝓝[range J] (e p)] (fun _ ↦ c) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) p] with z hz
    rw [hchain z hz]
    change mfderiv J 𝓘(ℝ) f (e.symm z)
      (mfderivWithin 𝓘(ℝ, E) J e.symm (range J) z
        ((mfderivWithin 𝓘(ℝ, E) J e.symm (range J) z).inverse (Z (e.symm z)))) = c
    rw [(isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse, hZ]
  have hcomm := VectorField.fderivWithin_apply_lieBracket hg
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
    J.uniqueDiffOn
    (J.range_subset_closure_interior hrange) hrange (hdiff B hBd) (hdiff A hAd)
  have hzero : fderivWithin ℝ g (range J) (e p)
      (VectorField.lieBracketWithin ℝ V W (range J) (e p)) = 0 := by
    rw [hcomm, (hact B b hB).fderivWithin_eq_of_mem hrange,
      (hact A a hA).fderivWithin_eq_of_mem hrange]
    simp
  have hbase : fderivWithin ℝ g (range J) (e p) = mfderiv J 𝓘(ℝ) f p := by
    rw [hchain (e p) hmem]
    simp only [e, mfderivWithin_range_extChartAt_symm, ContinuousLinearMap.comp_id]
    change (mfderiv J 𝓘(ℝ) f (e.symm (e p)) : E →L[ℝ] ℝ) = _
    rw [hpe]
  rw [hbase] at hzero
  change (mfderiv J 𝓘(ℝ) f p : E →L[ℝ] ℝ) _ = 0
  simpa only [VectorField.mlieBracket, VectorField.mlieBracketWithin_apply,
    preimage_univ, univ_inter, mfderiv_extChartAt_self,
    ContinuousLinearMap.inverse_id, ContinuousLinearMap.id_apply] using! hzero
universe u
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
theorem aBV.eOQ
    {V : as6 F} {U : Set F.Point} (hV : aBV F V U) :
    Qg (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (T% (a84 F V)) U := by
  have hinc : Qk
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) F.Horizontal ↦
        Bundle.TotalSpace.mk' (ahC n)
          (E := (Qf (gI n) : F.Point → Type _)) v.proj v.2.val) :=
    F.dR9
  exact hinc.comp_contMDiffOn hV
theorem ql6
    {U : Set F.Point} (hU : IsOpen U) {V : as6 F}
    (hV : aBV F V U) {p : F.Point} (hp : p ∈ U) :
    mfderiv (gI n) 𝓘(ℝ) F.rW p
      (VectorField.mlieBracket (gI n)
        (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
        (a84 F V) p) = 0 := by
  have hT : Qk (gI n)
      ((gI n).prod 𝓘(ℝ, ahC n)) ∞
      (T% (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)) :=
    F.b1a
  apply ql5 (M := F.Point) F.bdJ
    (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
    (a84 F V) 1 0 F.ajt_normalized
    (fun q ↦ (V q).property) p
    ((hT p).mdifferentiableAt (by simp))
  exact (hV.eOQ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
theorem oNW
    {U : Set F.Point} (hU : IsOpen U) {V : as6 F}
    (hV : aBV F V U) {p : F.Point} (hp : p ∈ U) :
    (bqL F V p).val =
      VectorField.mlieBracket (gI n)
        (show (q : F.Point) → TangentSpace (gI n) q from F.ajt)
        (a84 F V) p := by
  exact congrArg Subtype.val (F.bIL p
    ⟨_, ql6 hU hV hp⟩)
theorem zrJ
    {U : Set F.Point} (hU : IsOpen U) {V W : as6 F}
    (hV : aBV F V U)
    (hW : aBV F W U) {p : F.Point} (hp : p ∈ U) :
    mfderiv (gI n) 𝓘(ℝ) F.rW p
      (VectorField.mlieBracket (gI n)
        (a84 F V) (a84 F W) p) = 0 := by
  exact ql5 (M := F.Point) F.bdJ
    (a84 F V) (a84 F W) 0 0
    (fun q => (V q).property) (fun q => (W q).property) p
    ((hV.eOQ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hW.eOQ.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Topology
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {D : ayA K}
noncomputable def qk7 {C C' : Type*}
    [Qc C] [Qc C'] (e : a7V F D C)
    (j : C' → C) (hj : IsEmbedding j) : a7V F D C' where
  adn := e.adn
  tol9 := fun p ↦ e.tol9 (p.1, j p.2)
  embedding := e.embedding.comp (IsEmbedding.id.prodMap hj)
  asE := fun p ↦ e.asE (p.1, j p.2)
  bAu := fun x ↦ e.bAu (j x)
  bqJ := fun t x ↦ e.bqJ t (j x)
noncomputable def zpE {C : Type*} [Qc C]
    [Qm (Qa ℝ (Fin n)) C] [Qn (𝓡 n) ∞ C]
    (e : auf F D C) (U : TopologicalSpace.Opens C) :
    auf F D U where
  toa7V := qk7 e.toa7V
    Subtype.val IsEmbedding.subtypeVal
  smooth := e.smooth.comp (contMDiff_id.prodMap contMDiff_subtype_val)
  b09 := by
    intro p
    have hd : Qj (𝓡 n) (𝓡 n) (Subtype.val : U → C) p.2 :=
      contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
    have hj : Function.Injective
        (mfderiv (gI n) (gI n)
          (Prod.map (id : D.Point → D.Point) (Subtype.val : U → C)) p) := by
      rw [mfderiv_prodMap mdifferentiableAt_id hd, mfderiv_id]
      intro v w hvw
      have h₁ := congrArg Prod.fst hvw
      have h₂ := congrArg Prod.snd hvw
      apply Prod.ext
      · exact h₁
      · exact gxt U p.2 h₂
    change Function.Injective (mfderiv (gI n) (gI n)
      (e.tol9 ∘ Prod.map id (Subtype.val : U → C)) p)
    rw [mfderiv_comp p ((e.smooth _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap hd)]
    exact (e.b09 _).comp hj
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {D : ayA K}
  {C : Type*} [Qc C] [Qm (Qa ℝ (Fin n)) C]
  [Qn (𝓡 n) ∞ C]
noncomputable def qk8 (e : auf F D C)
    (p : D.Point × C) : ahC n ≃L[ℝ] ahC n :=
  (LinearEquiv.ofInjectiveEndo
    (show ahC n →ₗ[ℝ] ahC n from
      (mfderiv (gI n) (gI n) e.tol9 p).toLinearMap)
    (e.b09 p)).toContinuousLinearEquiv
theorem zpF (e : auf F D C)
    (p : D.Point × C) (v : ahC n) :
    mfderiv (gI n) 𝓘(ℝ) F.rW (e.tol9 p)
        (qk8 e p v) = D.aWs p.1 v.1 := by
  let := F.chartedSpace
  let := D.chartedSpace
  have h := mfderiv_comp_apply p
    ((F.bdJ (e.tol9 p)).mdifferentiableAt (by simp))
    ((e.smooth p).mdifferentiableAt (by simp)) v
  have heq : time ∘ e.tol9 =
      (Subtype.val ∘ (Prod.fst : D.Point × C → D.Point)) := funext e.asE
  rw [heq, mfderiv_comp_apply p
    ((D.aBh p.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    mfderiv_fst, ← D.dQ3] at h
  exact h.symm
noncomputable def cce (e : auf F D C)
    (t : D.Point) (x : C) : Qa ℝ (Fin n) ≃L[ℝ] F.Horizontal (e.tol9 (t, x)) :=
  qk9 (qk8 e (t, x))
    (mfderiv (gI n) 𝓘(ℝ) F.rW (e.tol9 (t, x)))
    (D.aWs t) (zpF e (t, x))
theorem zpG (e : auf F D C)
    (t : D.Point) (x : C) (v : Qa ℝ (Fin n)) :
    (cce e t x v).val =
      mfderiv (gI n) (gI n) e.tol9 (t, x) (0, v) := rfl
theorem f0r (e : auf F D C)
    (t : D.Point) (x : C) (v : Qa ℝ (Fin n)) :
    (cce e t x v).val =
      mfderiv (𝓡 n) (gI n) (fun y : C ↦ e.tol9 (t, y)) x v := by
  have h := mfderiv_comp_apply x ((e.smooth (t, x)).mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id : Qk (𝓡 n) (gI n) ∞
      (fun y : C ↦ (t, y))) x |>.mdifferentiableAt (by simp)) v
  rw [mfderiv_prod_right] at h
  exact h.symm
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qe ℝ E]
  {H : Type*} [Qc H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qm H M]
theorem mnS (I : mO)
    {f : M → (apO I).Point} {x : M} :
    Qt J (𝓡∂ 1) ∞ f x ↔
      Qt J 𝓘(ℝ) ∞ (Subtype.val ∘ f) x := by
  let := aAo I
  constructor
  · intro hf
    exact ((apO I).aBh (f x)).comp x hf
  · intro hf
    let D := deQ I (f x)
    let : Fact (D.left < D.right) := ⟨D.lt⟩
    let S : Set M := {y | (f y).val ∈ D.window}
    have hS : S ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds
        (D.gNi.mem_nhds (gNj I (f x)))
    have r8 : ContMDiffWithinAt J (𝓡∂ 1) ∞ (D.toSegment ∘ f) S x := by
      apply (contMDiffOn_projIcc _
        (D.bwm ⟨gNj I (f x), (f x).property⟩)).comp
        x hf.contMDiffWithinAt
      intro y hy
      exact D.bwm ⟨hy, (f y).property⟩
    apply contMDiffAt_iff_target.mpr
    refine ⟨tendsto_subtype_rng.mpr hf.continuousAt, ?_⟩
    change Qt J 𝓘(ℝ, Qa ℝ (Fin 1)) ∞
      (extChartAt (𝓡∂ 1) (D.toSegment (f x)) ∘ (D.toSegment ∘ f)) x
    exact (contMDiffAt_extChartAt (I := 𝓡∂ 1) (x := D.toSegment (f x))).comp x
      (r8.contMDiffAt hS)
theorem zqc (I : mO)
    {f : M → (apO I).Point} :
    Qk J (𝓡∂ 1) ∞ f ↔ Qk J 𝓘(ℝ) ∞ (Subtype.val ∘ f) :=
  forall_congr' fun _ ↦ mnS I
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
theorem mnO (S : a83)
    (K L : mO) (h : L.domain ⊆ K.domain) :
    IsEmbedding (aGP (S.interval L) (S.interval K) h) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
theorem p1J (S : a83)
    (K L : mO) (h : L.domain ⊆ K.domain) (t : (S.interval L).Point) :
    Function.Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1)
      (aGP (S.interval L) (S.interval K) h) t) := by
  let := (S.interval L).chartedSpace
  let := (S.interval K).chartedSpace
  let j := aGP (S.interval L) (S.interval K) h
  have ht (v : Qa ℝ (Fin 1)) :
      (S.interval L).aWs t v =
        (S.interval K).aWs (j t) (mfderiv (𝓡∂ 1) (𝓡∂ 1) j t v) := by
    change ((S.interval L).aWs t).toContinuousLinearMap v =
      ((S.interval K).aWs (j t)).toContinuousLinearMap
        (mfderiv (𝓡∂ 1) (𝓡∂ 1) j t v)
    rw [(S.interval L).dQ3, (S.interval K).dQ3]
    exact mfderiv_comp_apply t
      (((S.interval K).aBh (j t)).mdifferentiableAt (by simp))
      ((S.aBh L K h t).mdifferentiableAt (by simp)) v
  intro v w hvw
  apply ((S.interval L).aWs t).injective
  rw [ht, ht, hvw]
noncomputable def qlc (S : a83)
    {C : Type*} [Qc C] (K L : mO)
    (h : L.domain ⊆ K.domain) (e : a7V F (S.interval K) C) :
    a7V F (S.interval L) C where
  adn := fun _ ht ↦ e.adn (h ht)
  tol9 := fun p ↦ e.tol9
    (aGP (S.interval L) (S.interval K) h p.1, p.2)
  embedding := e.embedding.comp ((mnO S K L h).prodMap IsEmbedding.id)
  asE := fun p ↦ e.asE
    (aGP (S.interval L) (S.interval K) h p.1, p.2)
  bAu := fun x ↦ (e.bAu x).comp (S.aBh L K h)
  bqJ := by
    intro t x
    have hc := mfderiv_comp_apply t
      ((e.bAu x _).mdifferentiableAt (by simp))
      ((S.aBh L K h t).mdifferentiableAt (by simp))
      ((S.interval L).apD t)
    rw [S.jZe, e.bqJ] at hc
    exact hc
noncomputable def zpP (S : a83)
    {C : Type*} [Qc C] [Qm (Qa ℝ (Fin n)) C]
    [Qn (𝓡 n) ∞ C] (K L : mO)
    (h : L.domain ⊆ K.domain) (e : auf F (S.interval K) C) :
    auf F (S.interval L) C where
  toa7V := qlc S K L h e.toa7V
  smooth := e.smooth.comp ((S.aBh L K h).prodMap contMDiff_id)
  b09 := by
    intro p
    let j := aGP (S.interval L) (S.interval K) h
    have hd : Qj (𝓡∂ 1) (𝓡∂ 1) j p.1 :=
      (S.aBh L K h p.1).mdifferentiableAt (by simp)
    have hj : Function.Injective
        (mfderiv (gI n) (gI n) (Prod.map j (id : C → C)) p) := by
      rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id]
      intro v w hvw
      have h₁ := congrArg Prod.fst hvw
      have h₂ := congrArg Prod.snd hvw
      apply Prod.ext
      · exact p1J S K L h p.1 h₁
      · exact h₂
    change Function.Injective
      (mfderiv (gI n) (gI n) (e.tol9 ∘ Prod.map j id) p)
    rw [mfderiv_comp p ((e.smooth _).mdifferentiableAt (by simp))
      (hd.prodMap mdifferentiableAt_id)]
    exact (e.b09 _).comp hj
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qc M]
  [Qm (Qa ℝ (Fin n)) M] [Qn (𝓡 n) ∞ M]
noncomputable def cij (p q : M) :
    Qd (Qa ℝ (Fin n)) (Qa ℝ (Fin n)) :=
  (chartAt (Qa ℝ (Fin n)) p).symm.trans
    (chartAt (Qa ℝ (Fin n)) q)
theorem mnX (p q : M) :
    Qs ℝ ∞ (cij (n := n) p q)
      (cij p q).source := by
  have h : Qg (𝓡 n) (𝓡 n) ∞ (cij p q)
      (cij p q).source :=
    contMDiffOn_chart.comp' contMDiffOn_chart_symm
  exact h.contDiffOn
theorem zqP (p q : M) :
    Qs ℝ ∞ (cij (n := n) p q).symm
      (cij p q).target :=
  mnX q p
omit [Qn (𝓡 n) ∞ M] in
theorem mnY (p q : M) (x : Qa ℝ (Fin n))
    (hx : x ∈ (cij p q).source) :
    (chartAt (Qa ℝ (Fin n)) q).symm (cij p q x) =
      (chartAt (Qa ℝ (Fin n)) p).symm x :=
  (chartAt (Qa ℝ (Fin n)) q).left_inv hx.2
theorem qlH (p q : M)
    (x : Qa ℝ (Fin n)) (hx : x ∈ (cij p q).source)
    (v : Qa ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm
        (cij p q x) (fderiv ℝ (cij p q) x v) =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm x v := by
  let T := cij (n := n) p q
  have hq' := iBQ q (T x) (T.map_source hx).1
  have hq := hq'.mdifferentiableAt (by simp)
  have hT := ((mnX p q).contDiffAt
    (T.open_source.mem_nhds hx)).contMDiffAt.mdifferentiableAt (by simp)
  have heq : (chartAt (Qa ℝ (Fin n)) q).symm ∘ T =ᶠ[𝓝 x]
      (chartAt (Qa ℝ (Fin n)) p).symm := by
    filter_upwards [T.open_source.mem_nhds hx] with y hy
    exact mnY p q y hy
  have h := mfderiv_comp_apply x hq hT v
  rw [heq.mfderiv_eq] at h
  rw [mfderiv_eq_fderiv] at h
  convert! h.symm using 1
theorem zqQ (g : ℝ → RiemannianMetric n M) (p q : M)
    (t : ℝ) (x : Qa ℝ (Fin n))
    (hx : x ∈ (cij p q).source) (v w : Qa ℝ (Fin n)) :
    bTp g p (t, x) v w =
      bTp g q (t, cij p q x)
        (fderiv ℝ (cij p q) x v)
        (fderiv ℝ (cij p q) x w) := by
  change (g t).inner ((chartAt (Qa ℝ (Fin n)) p).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm x v)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) p).symm x w) =
    (g t).inner ((chartAt (Qa ℝ (Fin n)) q).symm (cij p q x))
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm
      (cij p q x) (fderiv ℝ (cij p q) x v))
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm
      (cij p q x) (fderiv ℝ (cij p q) x w))
  rw [qlH p q x hx,
    qlH p q x hx,
    mnY p q x hx]
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {time : X → ℝ} {I : mO}
noncomputable def fqw (S : ald n X time I)
    {t : ℝ} (D : aFQ S t) (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    bQs (aLp S Q hQ a) {p | S.rW p = t} := by
  let g := ado D.abN Q hQ
  refine {
    chartedSpace := D.chartedSpace
    isManifold := D.isManifold
    t3Space := D.t3Space
    abd := D.abd
    measurableSpace := D.measurableSpace
    borelSpace := D.borelSpace
    aBh := D.aBh
    flD := D.flD
    fNn := D.fNn
    aoE := fun x ↦ (D.aoE x).trans
      (aB1 S Q hQ a x.val)
    dQ2 := ?_
    metric := g
    ahN := ?_ }
  · intro x v
    exact D.dQ2 x v
  · intro x v w
    change Q * D.abN.inner x v w =
      (aLp S Q hQ a).q8.inner x.val
        (aB1 S Q hQ a x.val (D.aoE x v))
        (aB1 S Q hQ a x.val (D.aoE x w))
    rw [dCC]
    exact congrArg (Q * ·) (D.ahN x v w)
theorem f2s (S : ald n X time I)
    (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) :
    {p : X | S.rW p = am6 Q a s} =
      {p : X | (aLp S Q hQ a).rW p = s} := by
  ext p
  change S.rW p = am6 Q a s ↔
    afw Q a (S.rW p) = s
  constructor
  · intro hp
    rw [hp]
    exact cgv Q hQ a s
  · intro hp
    have h := congrArg (am6 Q a) hp
    simpa only [caW Q hQ a] using h
noncomputable def bMf (S : ald n X time I)
    (D : ∀ t, aFQ S t) (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) :
    aFQ (aLp S Q hQ a) s :=
  ((fqw S (D (am6 Q a s)) Q hQ a).transport
    (f2s S Q hQ a s)).toaXs
noncomputable def dGC
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) :
    Qo (𝓡 n) (𝓡 n) (D (am6 Q a s)).Point
      (bMf S D Q hQ a s).Point ∞ :=
  (fqw S (D (am6 Q a s)) Q hQ a).identification
    (f2s S Q hQ a s)
theorem qmv
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) (x : (D (am6 Q a s)).Point) :
    (dGC S D Q hQ a s x).val = x.val :=
  bQs.qmw (fqw S (D (am6 Q a s)) Q hQ a)
    (f2s S Q hQ a s) x
theorem zsN
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) (x : (D (am6 Q a s)).Point)
    (v : Qf (𝓡 n) x) :
    (show ahC n from
      ((bMf S D Q hQ a s).aoE
        (dGC S D Q hQ a s x)
        (mfderiv (𝓡 n) (𝓡 n) (dGC S D Q hQ a s) x v)).val) =
      ((D (am6 Q a s)).aoE x v).val :=
  bQs.zsO (fqw S (D (am6 Q a s)) Q hQ a)
    (f2s S Q hQ a s) x v
theorem qmx
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) (x : (D (am6 Q a s)).Point)
    (v w : Qf (𝓡 n) x) :
    (bMf S D Q hQ a s).abN.inner
      (dGC S D Q hQ a s x)
      (mfderiv (𝓡 n) (𝓡 n) (dGC S D Q hQ a s) x v)
      (mfderiv (𝓡 n) (𝓡 n) (dGC S D Q hQ a s) x w) =
        Q * (D (am6 Q a s)).abN.inner x v w :=
  bQs.zsP (fqw S (D (am6 Q a s)) Q hQ a)
    (f2s S Q hQ a s) x v w
noncomputable def dCB
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) :
    Qo (𝓡 n) (𝓡 n) (D t).Point
      (bMf S D Q hQ a (afw Q a t)).Point ∞ :=
  (eX2 D (caW Q hQ a t).symm).trans
    (dGC S D Q hQ a (afw Q a t))
theorem gAw
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) (x : (D t).Point) :
    (dCB S D Q hQ a t x).val = x.val := by
  exact (qmv S D Q hQ a (afw Q a t) _).trans
    (zsQ D _ x)
theorem ijy
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) (x : (D t).Point)
    (v : Qf (𝓡 n) x) :
    (show ahC n from
      ((bMf S D Q hQ a (afw Q a t)).aoE
        (dCB S D Q hQ a t x)
        (mfderiv (𝓡 n) (𝓡 n) (dCB S D Q hQ a t) x v)).val) =
      (aB1 S Q hQ a x.val ((D t).aoE x v)).val := by
  let f := eX2 D (caW Q hQ a t).symm
  let g := dGC S D Q hQ a (afw Q a t)
  change ((bMf S D Q hQ a (afw Q a t)).aoE
    (g (f x)) (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x v)).val = _
  rw [mfderiv_comp x (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
  exact (zsN S D Q hQ a (afw Q a t)
    (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)).trans
      (zsR D _ x v)
theorem gAv
    (S : ald n X time I) (D : ∀ t, aFQ S t)
    (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) :
    ame (D t).abN
      (bMf S D Q hQ a (afw Q a t)).abN
      (dCB S D Q hQ a t) Q := by
  intro x v w
  let f := eX2 D (caW Q hQ a t).symm
  let g := dGC S D Q hQ a (afw Q a t)
  change (bMf S D Q hQ a (afw Q a t)).abN.inner
    (g (f x)) (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x v)
    (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x w) = _
  rw [mfderiv_comp x (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
  exact (qmx S D Q hQ a (afw Q a t) (f x)
    (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)).trans
      (congrArg (Q * ·) (zsS D _ x v w))
end PoincareMT.aNR
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ s : ℝ, aFQ F s}
theorem u4r
    (D : arj F S) (p : F.Point) {t : ℝ}
    (ht : F.rW p = t) (u v w z : F.Horizontal p) :
    byg D p u v w z =
      (D.at1 t).jW ⟨p, ht⟩
        (((S t).aoE ⟨p, ht⟩).symm u)
        (((S t).aoE ⟨p, ht⟩).symm v)
        (((S t).aoE ⟨p, ht⟩).symm w)
        (((S t).aoE ⟨p, ht⟩).symm z) := by
  subst t
  rfl
theorem u4s
    (D : arj F S) (p : F.Point) {t : ℝ}
    (ht : F.rW p = t) (u v : F.Horizontal p) :
    arB D p u v =
      (D.at1 t).e4 ⟨p, ht⟩
        (((S t).aoE ⟨p, ht⟩).symm u)
        (((S t).aoE ⟨p, ht⟩).symm v) := by
  subst t
  rfl
theorem ic4
    (D : arj F S) (p : F.Point) {t : ℝ}
    (ht : F.rW p = t) :
    afA D p =
      (D.at1 t).aF ⟨p, ht⟩ := by
  subst t
  rfl
theorem u4t
    (D : arj F S) (p : F.Point) {t : ℝ}
    (ht : F.rW p = t) :
    bfH D p =
      (D.at1 t).iQ ⟨p, ht⟩ := by
  subst t
  rfl
end PoincareMT
end
section
open Set Metric
open scoped Topology unitInterval ContinuousMap
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adGH
    {X : Type u} [Qc X] [T2Space X]
    {C : Set X} [_root_.Topology.CWComplex C] [PathConnectedSpace C]
    {S : Type v} [Qc S] [T2Space S]
    (hdim : (skeletonLT C ((3 : ℕ∞) + 1) : Set X) = C)
    (eAO : ∀ x : C, Subsingleton (HomotopyGroup.Pi 1 C x))
    (efp : ∀ x : C, Subsingleton (HomotopyGroup.Pi 2 C x))
    (x0 : C) (j0 : cell C 0) (hj0 : map 0 j0 0 = x0.val)
    (q : C((Fin 3 → unitInterval), S))
    (hq : _root_.Topology.IsQuotientMap q)
    (aiS : ∀ a b, q a = q b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin 3) ∧ b ∈ Cube.boundary (Fin 3)))
    (f : C(S, C)) (hbase : f (q (fun _ => 0)) = x0)
    (hbij : Function.Bijective (daY 2 f (q (fun _ => 0)))) :
    Nonempty (C ≃ₕ S) := by
  let A := skeletonLT C (3 : ℕ∞)
  let B := skeletonLT C ((3 : ℕ∞) + 1)
  let s0 : S := q (fun _ => 0)
  let a0 : ↥A := ⟨map 0 j0 0, skeletonLT_mono (by norm_num)
    (closedCell_subset_skeletonLT 0 j0 ⟨0, by simp, rfl⟩)⟩
  let i : C(↥A, ↥B) :=
    ⟨fun x => ⟨x.val, skeletonLT_mono (by norm_num) x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  let inc : C(↥B, C) :=
    ⟨fun x => ⟨x.val, B.subset_complex x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hCB (x : C) : x.val ∈ B := by
    change x.val ∈ (B : Set X)
    rw [hdim]
    exact x.property
  let back : C(C, ↥B) :=
    ⟨fun x => ⟨x.val, hCB x⟩, continuous_subtype_val.subtype_mk hCB⟩
  have hpoint : inc (i a0) = x0 := Subtype.ext hj0
  have r0S : back x0 = i a0 := Subtype.ext hj0.symm
  obtain ⟨H, hH0, hH1, bYJ⟩ :=
    adGI eAO efp (ContinuousMap.id C) j0
  have adGJ (x : ↥A) : H (1, x) = x0 := (hH1 x).trans hpoint
  have bWF (t : unitInterval) : H (t, a0) = x0 := (bYJ t).trans hpoint
  obtain ⟨F, hF0, bNT⟩ :=
    adGK C ∅ 3 inc H hH0
  let p : C(↥B, C) :=
    F.comp ⟨fun z => (1, z), continuous_const.prodMk continuous_id⟩
  let V : inc.Homotopy p :=
    { toContinuousMap := F, map_zero_left := hF0, map_one_left := fun _ => rfl }
  have dBK (x : ↥A) : p (i x) = x0 := (bNT 1 x).trans (adGJ x)
  have adGL (t : unitInterval) : V (t, i a0) = x0 :=
    (bNT t a0).trans (bWF t)
  let c (j : cell C 3) : C(closedBall (0 : Fin 3 → Real) 1, ↥B) :=
    ⟨fun z => ⟨map 3 j z, closedCell_subset_skeletonLT 3 j ⟨z, z.property, rfl⟩⟩,
      ((continuousOn 3 j).domRestrict).subtype_mk _⟩
  have fq (j : cell C 3) (z : sphere (0 : Fin 3 → Real) 1) :
      (p.comp (c j)) ⟨z.val, sphere_subset_closedBall z.property⟩ = f s0 := by
    exact (dBK ⟨map 3 j z,
      cellFrontier_subset_skeletonLT 3 j ⟨z, z.property, rfl⟩⟩).trans hbase.symm
  have hlifts (j : cell C 3) :=
    adGM 2 f s0 hbij.2 (p.comp (c j)) (fq j)
  choose gj Gj hgj hGj0 hGj1 adGP using hlifts
  obtain ⟨gB, r0T, adGQ⟩ := i8v C ∅ 3
    (ContinuousMap.const ↥A s0) gj hgj
  let oldH : C(unitInterval × ↥A, C) := ContinuousMap.const _ x0
  have puJ (x : ↥A) : oldH (0, x) = (f.comp gB) (i x) :=
    hbase.symm.trans (congrArg f (r0T x).symm)
  have adGR (x : ↥A) : oldH (1, x) = p (i x) := (dBK x).symm
  have adGS (j : cell C 3) z : Gj j (0, z) = (f.comp gB) (c j z) :=
    (hGj0 j z).trans (congrArg f (adGQ j z).symm)
  have adGT (j : cell C 3) z : Gj j (1, z) = p (c j z) := hGj1 j z
  have adGU (j : cell C 3) (t : unitInterval) (z : sphere (0 : Fin 3 → Real) 1) :
      Gj j (t, ⟨z.val, sphere_subset_closedBall z.property⟩) =
        oldH (t, ⟨map 3 j z,
          cellFrontier_subset_skeletonLT 3 j ⟨z, z.property, rfl⟩⟩) :=
    (adGP j t z).trans hbase
  obtain ⟨W, kpj⟩ := adGV C ∅ 3
    (f.comp gB) p oldH puJ adGR Gj adGS adGT adGU
  let T : (f.comp gB).Homotopy inc := W.trans V.symm
  have adGW (t : unitInterval) : T (t, i a0) = x0 := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact kpj _ a0
    · exact adGL _
  let g : C(C, S) := gB.comp back
  let L : (f.comp g).Homotopy (ContinuousMap.id C) :=
    (T.compContinuousMap back).cast (by rfl) (by ext x; rfl)
  have mbA (t : unitInterval) : L (t, x0) = x0 := by
    change T (t, back x0) = x0
    rw [r0S]
    exact adGW t
  have cHc : g x0 = s0 := by
    change gB (back x0) = s0
    rw [r0S]
    exact r0T a0
  have mbz : (g.comp f) s0 = s0 := by
    change g (f s0) = s0
    rw [hbase]
    exact cHc
  let Lf : (f.comp (g.comp f)).Homotopy f :=
    (L.compContinuousMap f).cast (by rfl) (by ext x; rfl)
  have adGX (t : unitInterval) : Lf (t, s0) = f s0 := by
    change L (t, f s0) = f s0
    rw [hbase]
    exact mbA t
  have hright := p2s
    2 q hq aiS f hbij.1 (g.comp f) mbz Lf adGX
  exact ⟨{ toFun := g, invFun := f, left_inv := ⟨L⟩, right_inv := hright }⟩
end
end Poincare.Topology
end
section
set_option autoImplicit true
section
noncomputable section
open scoped unitInterval
open Topology
variable {X : Type*} [Qc X]
namespace Poincare.Topology
@[ext]
structure a5M (x₀ : X) where
  proj : X
  path : Path.Homotopic.Quotient x₀ proj
namespace a5M
variable {x₀ x : X}
def aZm (x₀ : X) (α : aqH x₀) : a5M x₀ :=
  mk (aqH.endpoint α) (Path.Homotopic.Quotient.mk α.toPath)
theorem nuf (α : aqH x₀) :
    aZm x₀ α =
      mk (aqH.endpoint α) (Path.Homotopic.Quotient.mk α.toPath) :=
  (rfl)
instance afDG (x₀ : X) : Qc (a5M x₀) :=
  TopologicalSpace.coinduced (aZm x₀) inferInstance
@[fun_prop] theorem rX5 (x₀ : X) : Continuous (aZm x₀) :=
  continuous_coinduced_rng
@[simp] theorem kyM {y : X} (p : Path x₀ y) :
    aZm x₀ (aqH.bBE p) = mk y (Path.Homotopic.Quotient.mk p) := by
  refine a5M.ext p.target ?_
  apply Path.Homotopic.hpath_hext
  intro t
  rfl
theorem g1X (x₀ : X) : Function.Surjective (aZm x₀) := by
  intro z
  rcases z with ⟨x, q⟩
  induction q using Quotient.inductionOn with
  | h γ => exact ⟨aqH.bBE γ, kyM γ⟩
theorem nug (x₀ : X) : IsQuotientMap (aZm x₀) :=
  ⟨⟨rfl⟩, g1X x₀⟩
@[simp]
theorem d1h (x₀ : X) (γ : aqH x₀) :
    proj (aZm x₀ γ) = aqH.endpoint γ :=
  (rfl)
theorem nuh {α β : aqH x₀}
    (h : aZm x₀ α = aZm x₀ β) :
    aqH.endpoint α = aqH.endpoint β := by
  simpa using congrArg (proj (x₀ := x₀)) h
theorem toPath_homotopic_of_ofBasedPath_eq {α β : aqH x₀}
    (h : aZm x₀ α = aZm x₀ β) :
    Path.Homotopic
      (α.toPath.cast rfl (nuh h).symm)
      β.toPath := by
  rw [aZm] at h
  obtain ⟨j6, hq⟩ := a5M.mk.injEq .. |>.mp h
  have hcast : HEq (Path.Homotopic.Quotient.mk α.toPath)
      (Path.Homotopic.Quotient.mk (α.toPath.cast rfl j6.symm)) :=
    Path.Homotopic.hpath_hext (fun _ ↦ rfl)
  exact Path.Homotopic.Quotient.exact (eq_of_heq (hcast.symm.trans hq))
theorem nui {α β : aqH x₀}
    (heq : aqH.endpoint α = aqH.endpoint β)
    (h : Path.Homotopic (α.toPath.cast rfl heq.symm) β.toPath) :
    aZm x₀ α = aZm x₀ β := by
  rw [aZm]
  refine a5M.ext heq ?_
  have h1 : HEq (Path.Homotopic.Quotient.mk α.toPath)
      (Path.Homotopic.Quotient.mk (α.toPath.cast rfl heq.symm)) :=
    Path.Homotopic.hpath_hext (fun _ ↦ rfl)
  exact h1.trans (heq_of_eq (Quotient.sound h))
@[fun_prop] theorem continuous_proj (x₀ : X) : Continuous (proj (x₀ := x₀)) := by
  rw [(nug x₀).continuous_iff]
  exact aqH.i7I
theorem isOpenMap_proj [Jb X] (x₀ : X) :
    IsOpenMap (proj (x₀ := x₀)) := by
  intro s hs
  have adyJ : IsOpen (aZm x₀ ⁻¹' s) :=
    (nug x₀).isOpen_preimage.2 hs
  have himage :
      proj (x₀ := x₀) '' s = aqH.endpoint '' (aZm x₀ ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases g1X x₀ z with ⟨γ, rfl⟩
      exact ⟨γ, hz, by simp [d1h]⟩
    · rintro ⟨γ, hsγ, hγ⟩
      exact ⟨aZm x₀ γ, hsγ, by simpa [d1h] using hγ⟩
  rw [himage]
  exact aqH.kyE x₀ _ adyJ
def gg3 (U : Set X) {y : X} (p : Path x₀ y) : Set (aqH x₀) :=
  pathComponentIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) (aqH.bBE p)
noncomputable def kyN (U : Set X) (hxU : x ∈ U)
    (q : Path.Homotopic.Quotient x₀ x) : Set (aqH x₀) :=
  Quotient.liftOn q (fun p : Path x₀ x ↦ gg3 U p)
    fun _ _ h ↦ aqH.rXV hxU h
@[simp] theorem adyK (U : Set X) (hxU : x ∈ U) (p : Path x₀ x) :
    kyN U hxU (Path.Homotopic.Quotient.mk p) = gg3 U p := (rfl)
noncomputable def sheet (U : Set X) (hxU : x ∈ U)
    (q : Path.Homotopic.Quotient x₀ x) : Set (a5M x₀) :=
  aZm x₀ '' kyN U hxU q
private theorem adyL {U : Set X} {α β : aqH x₀}
    (g1W : aqH.endpoint α ∈ U) (hαβ : aZm x₀ α = aZm x₀ β) :
    pathComponentIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) α =
      pathComponentIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) β := by
  have adyM : aqH.endpoint β ∈ U :=
    nuh hαβ ▸ g1W
  exact aqH.rXV (x₀ := x₀) adyM
    (toPath_homotopic_of_ofBasedPath_eq hαβ)
private theorem rX6 {U : Set X} {y : X} {p : Path x₀ y}
    {α β : aqH x₀} (hβ : β ∈ gg3 U p)
    (hαβ : aZm x₀ α = aZm x₀ β) :
    α ∈ gg3 U p := by
  have g1W : aqH.endpoint α ∈ U :=
    (nuh hαβ).symm ▸ hβ.target_mem
  unfold gg3
  have hself : α ∈ pathComponentIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) α :=
    mem_pathComponentIn_self g1W
  rw [adyL g1W hαβ,
    pathComponentIn_congr hβ] at hself
  exact hself
theorem rX7 (U : Set X) (hxU : x ∈ U) (q : Path.Homotopic.Quotient x₀ x) :
    aZm x₀ ⁻¹' sheet U hxU q = kyN U hxU q := by
  apply Set.Subset.antisymm
  · intro α hα
    obtain ⟨β, hβ, hαβ⟩ := hα
    induction q using Quotient.inductionOn with
    | h p =>
      exact rX6 hβ hαβ.symm
  · intro α hα
    exact ⟨α, hα, rfl⟩
@[simp] theorem afDH {U : Set X} {hxU : x ∈ U}
    {q : Path.Homotopic.Quotient x₀ x} {α : aqH x₀} :
    aZm x₀ α ∈ sheet U hxU q ↔ α ∈ kyN U hxU q := by
  rw [← rX7 U hxU q]; rfl
theorem nuj [Jb X] [byC X]
    (U : Set X) (blW : IsOpen U) (hxU : x ∈ U) (q : Path.Homotopic.Quotient x₀ x) :
    IsOpen (sheet U hxU q) := by
  rw [(nug x₀).isOpen_preimage.symm]
  rw [rX7]
  induction q using Quotient.inductionOn with
  | h p => exact aqH.adxH blW _
theorem rX8 {U : Set X} (gg4 : IsPathConnected U)
    (hxU : x ∈ U) (q : Path.Homotopic.Quotient x₀ x) :
    (sheet U hxU q).SurjOn (proj (x₀ := x₀)) U := by
  intro v hvU
  induction q using Quotient.inductionOn with
  | h p =>
    obtain ⟨δ, hδU⟩ := gg4.joinedIn x hxU v hvU
    let δ' : Path (aqH.endpoint (aqH.bBE p)) v :=
      δ.cast (aqH.g1N p) rfl
    have adyN : Set.range δ' ⊆ U := by
      rintro _ ⟨t, rfl⟩
      exact hδU t
    let γ := aqH.append (aqH.bBE p) δ'
    have nuk : JoinedIn (aqH.endpoint (x₀ := x₀) ⁻¹' U)
        (aqH.bBE p) γ :=
      aqH.ntS (aqH.bBE p) δ' adyN
    have adyO : γ ∈ gg3 U p := nuk
    refine ⟨aZm x₀ γ, ⟨γ, adyO, rfl⟩, ?_⟩
    rw [d1h]
    exact aqH.kyD _ _
theorem adyP {U : Set X} (fz0 : dvU U) (hxU : x ∈ U) :
    Pairwise fun (q₁ q₂ : Path.Homotopic.Quotient x₀ x) ↦
      Disjoint (sheet U hxU q₁) (sheet U hxU q₂) := by
  intro q₁ q₂ hne
  refine Set.disjoint_iff.mpr ?_
  rintro e ⟨he₁, he₂⟩
  apply hne
  induction q₁ using Quotient.inductionOn with
  | h p₁ =>
    induction q₂ using Quotient.inductionOn with
    | h p₂ =>
      obtain ⟨α₁, hα₁, rfl⟩ := he₁
      obtain ⟨α₂, hα₂, h6B⟩ := he₂
      have rX9 : aqH.endpoint (aqH.bBE p₁) =
          aqH.endpoint (aqH.bBE p₂) := by
        rw [aqH.g1N, aqH.g1N]
      have nul : JoinedIn (aqH.endpoint (x₀ := x₀) ⁻¹' U)
          (aqH.bBE p₁) (aqH.bBE p₂) :=
        hα₁.trans (rX6 hα₂ h6B.symm).symm
      have rYa : aZm x₀ (aqH.bBE p₁) =
          aZm x₀ (aqH.bBE p₂) :=
        nui rX9
          (aqH.toPath_homotopic_of_joinedIn_pathHomotopyTrivial
            fz0 rX9 nul)
      rw [kyM, kyM] at rYa
      exact eq_of_heq ((a5M.mk.injEq _ _ _ _).mp rYa).2
theorem adyQ {U : Set X} (gg4 : IsPathConnected U) (hxU : x ∈ U) :
    (proj (x₀ := x₀) ⁻¹' U) ⊆ ⋃ q : Path.Homotopic.Quotient x₀ x, sheet U hxU q := by
  intro e he
  obtain ⟨α, rfl⟩ := g1X x₀ e
  rw [Set.mem_preimage, d1h] at he
  obtain ⟨η, blX⟩ := gg4.joinedIn _ he x hxU
  let p : Path x₀ x := α.toPath.trans η
  rw [Set.mem_iUnion]
  refine ⟨Path.Homotopic.Quotient.mk p, ?_⟩
  simp only [sheet, adyK, gg3]
  have nul : JoinedIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) α
      (aqH.append α η) :=
    aqH.ntS α η fun _ ⟨t, ht⟩ ↦ ht ▸ blX t
  exact ⟨α, nul.symm, rfl⟩
theorem adyR {U : Set X} (fz0 : dvU U)
    (hxU : x ∈ U) (q : Path.Homotopic.Quotient x₀ x) : (sheet U hxU q).InjOn (proj (x₀ := x₀)) := by
  rintro _ ⟨α₁, hα₁, rfl⟩ _ ⟨α₂, hα₂, rfl⟩ g1Y
  rw [d1h, d1h] at g1Y
  induction q using Quotient.inductionOn with
  | h p =>
    have nuk : JoinedIn (aqH.endpoint (x₀ := x₀) ⁻¹' U) α₁ α₂ :=
      hα₁.symm.trans hα₂
    have adyS : Path.Homotopic (α₁.toPath.cast rfl g1Y.symm) α₂.toPath :=
      aqH.toPath_homotopic_of_joinedIn_pathHomotopyTrivial fz0 g1Y nuk
    exact nui g1Y adyS
end a5M
end Poincare.Topology
end
end
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qm lQ M]
theorem adRD
    (hconnected : IsConnected (Set.univ : Set M)) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) (f : C(abk, M)) :
    f.Homotopic (ContinuousMap.const _ x) := by
  let : ConnectedSpace M := connectedSpace_iff_univ.mpr hconnected
  let : Jb M := ChartedSpace.locallyPathConnectedSpace lQ M
  let : PathConnectedSpace M := .of_locallyPathConnectedSpace
  let e : Metric.sphere (0 : lQ) 1 ≃ₜ abk :=
    Homeomorph.setCongr (by ext z; exact mem_sphere_zero_iff_norm)
  have h := adRE 1 x hpi (f.comp (e : C(_, _)))
  have h' := h.comp (ContinuousMap.Homotopic.refl
    (e.symm : C(abk, Metric.sphere (0 : lQ) 1)))
  simpa only [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm,
    ContinuousMap.comp_id, ContinuousMap.const_comp] using h'
variable [Qn (𝓡 3) ∞ M]
theorem adRF
    (hconnected : IsConnected (Set.univ : Set M)) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) (f : C(abk, M)) :
    (eIK.comp f).Homotopic (dxp x) := by
  exact (ContinuousMap.Homotopic.refl eIK).comp
    (adRD hconnected x hpi f)
theorem sFN
    (hconnected : IsConnected (Set.univ : Set M)) (x : M)
    (hpi : Subsingleton (HomotopyGroup.Pi 2 M x)) (z : q9)
    (source : C(abk, yW (M := M)))
    (H : source.Homotopic (eIK.comp ((e9D z).comp source))) :
    source.Homotopic (dxp x) :=
  H.trans (adRF hconnected x hpi ((e9D z).comp source))
end PoincareMT.LoopSpace
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qm lQ M] [Qn (𝓡 3) ∞ M]
theorem nRt :
    Qh (fun v : ℝ × (M × Qx (𝓡 3) M) =>
      (⟨(v.1, v.2.1, v.2.2.proj), (0, 0, v.2.2.2)⟩ :
        Qx (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) := by
  have ht : Qh (fun v : ℝ × (M × Qx (𝓡 3) M) =>
      (⟨v.1, 0⟩ : Qx 𝓘(ℝ, ℝ) ℝ)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_fst
  have hp : Qh (fun v : ℝ × (M × Qx (𝓡 3) M) =>
      (⟨v.2.1, 0⟩ : Qx (𝓡 3) M)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd.fst
  have hpair : Qh (fun v : ℝ × (M × Qx (𝓡 3) M) =>
      (⟨(v.2.1, v.2.2.proj), (0, v.2.2.2)⟩ :
        Qx ((𝓡 3).prod (𝓡 3)) (M × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓡 3)
      (M := M) (M' := M) (n := 0)).continuous.comp (hp.prodMk continuous_snd.snd)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hpair)
theorem adRH {X : Type v} [Qc X]
    (C : ℝ × (M × M) → M) (t : X → ℝ) (p : X → M)
    (γ : X → yW (M := M))
    (hC : ∀ x (z : q9),
      Qt (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (t x, p x, γ x z))
    (ht : Qh t) (hp : Qh p) (hγ : Qh γ) :
    Qh (fun x => dLa C (t x) (p x) (γ x) (hC x)) := by
  have ae5 : Qh (fun v : X × q9 => γ v.1 v.2) :=
    d3m.comp ((hγ.comp continuous_fst).prodMk continuous_snd)
  have anc : Qh (fun v : X × q9 => (t v.1, p v.1, γ v.1 v.2)) :=
    (ht.comp continuous_fst).prodMk ((hp.comp continuous_fst).prodMk ae5)
  have adRI : Qh (fun v : X × q9 => C (t v.1, p v.1, γ v.1 v.2)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (hC v.1 v.2).continuousAt.comp
        (f := fun w : X × q9 => (t w.1, p w.1, γ w.1 w.2)) anc.continuousAt
  have d5d : Qh (fun v : X × q9 => aSw (γ v.1) v.2) :=
    e9G.comp ((hγ.comp continuous_fst).prodMk continuous_snd)
  have fHt : Qh (fun v : X × q9 =>
      (⟨(t v.1, p v.1, γ v.1 v.2), (0, 0, (aSw (γ v.1) v.2).2)⟩ :
        Qx (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (ℝ × (M × M)))) :=
    nRt.comp
      ((ht.comp continuous_fst).prodMk ((hp.comp continuous_fst).prodMk d5d))
  have adRJ : Qh (fun v : X × q9 =>
      tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        ⟨(t v.1, p v.1, γ v.1 v.2), (0, 0, (aSw (γ v.1) v.2).2)⟩) :=
    continuous_iff_continuousAt.mpr fun v =>
      (c7z (hC v.1 v.2)).comp fHt.continuousAt
  apply (c7O _).mpr
  constructor
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Qh (fun v : X × q9 =>
      dLa C (t v.1) (p v.1) (γ v.1) (hC v.1) v.2)
    simpa only [g2J] using adRI
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Qh (fun v : X × q9 =>
      aSw (dLa C (t v.1) (p v.1) (γ v.1) (hC v.1)) v.2)
    simpa only [adRK] using adRJ
end PoincareMT.LoopSpace
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem r5N (n : ℕ) :
    ∃ q : C((Σ _i : Fin (n + 2), stdSimplex ℝ (Fin (n + 1))),
      {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}),
      IsQuotientMap q ∧ ∀ i z, (q ⟨i, z⟩).val = stdSimplex.map i.succAbove z := by
  let B := {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}
  have n8 (i : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))) :
      stdSimplex.map i.succAbove z i = 0 := by
    have hz : stdSimplex.map i.succAbove z ∈ range (stdSimplex.map (S := ℝ) i.succAbove) :=
      mem_range_self z
    rw [fAx] at hz
    exact hz
  let q : C((Σ _i : Fin (n + 2), stdSimplex ℝ (Fin (n + 1))), B) := {
    toFun := fun z => ⟨stdSimplex.map z.1.succAbove z.2, z.1, n8 z.1 z.2⟩
    continuous_toFun := continuous_sigma fun i =>
      (stdSimplex.continuous_map i.succAbove).subtype_mk _
  }
  have geF : Function.Surjective q := by
    intro y
    obtain ⟨i, hi⟩ := y.property
    have hy : y.val ∈ range (stdSimplex.map (S := ℝ) i.succAbove) := by
      rw [fAx]
      exact hi
    obtain ⟨z, hz⟩ := hy
    exact ⟨⟨i, z⟩, Subtype.ext hz⟩
  exact ⟨q, IsQuotientMap.of_surjective_continuous geF q.continuous,
    fun _ _ => rfl⟩
theorem r5O
    (n : ℕ) {X : Type*} [Qc X]
    (q : C((Σ _i : Fin (n + 2), stdSimplex ℝ (Fin (n + 1))),
      {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}))
    (hq : IsQuotientMap q)
    (aRd : ∀ i z, (q ⟨i, z⟩).val = stdSimplex.map i.succAbove z)
    (h : Fin (n + 2) → C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X))
    (lV : ∀ i j z w t,
      stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove w →
        h i (t, z) = h j (t, w)) :
    ∃! H : C(unitInterval × {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}, X),
      ∀ t i z, H (t, q ⟨i, z⟩) = h i (t, z) := by
  let r5R (i : Fin (n + 2)) : C(stdSimplex ℝ (Fin (n + 1)), C(unitInterval, X)) :=
    ((h i).comp ⟨Prod.swap, continuous_swap⟩).curry
  let paths : C((Σ _i : Fin (n + 2), stdSimplex ℝ (Fin (n + 1))), C(unitInterval, X)) :=
    ⟨fun z => r5R z.1 z.2, continuous_sigma fun i => (r5R i).continuous⟩
  have r5S : Function.FactorsThrough paths q := by
    rintro ⟨i, z⟩ ⟨j, w⟩ heq
    ext t
    apply lV i j z w t
    exact (aRd i z).symm.trans ((congrArg Subtype.val heq).trans (aRd j w))
  let descended := hq.lift paths r5S
  let H : C(unitInterval × {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}, X) :=
    descended.uncurry.comp ⟨Prod.swap, continuous_swap⟩
  have hH (t : unitInterval) (i : Fin (n + 2)) (z : stdSimplex ℝ (Fin (n + 1))) :
      H (t, q ⟨i, z⟩) = h i (t, z) :=
    congrArg (fun a : C(unitInterval, X) => a t)
      (DFunLike.congr_fun (hq.lift_comp paths r5S) ⟨i, z⟩)
  refine ⟨H, hH, ?_⟩
  intro K hK
  ext ⟨t, y⟩
  obtain ⟨⟨i, z⟩, rfl⟩ := hq.surjective y
  exact (hK t i z).trans (hH t i z).symm
theorem r5Q
    (n : ℕ) {X : Type*} [Qc X] (x : X)
    (hpi : Subsingleton (HomotopyGroup.Pi (n + 1) X x))
    (f : C(stdSimplex ℝ (Fin (n + 2)), X))
    (h : C(unitInterval × {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}, X))
    (h0 : ∀ z : {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}, h (0, z) = f z)
    (h1 : ∀ z : {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}, h (1, z) = x) :
    ∃ H : f.Homotopy (ContinuousMap.const _ x),
      ∀ (t : unitInterval) (z : {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}),
        H (t, z) = h (t, z) := by
  obtain ⟨e, he⟩ := cFz (n + 1)
  let aCm : C(Cube.boundary (Fin (n + 1)),
      {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0}) := {
    toFun := fun z => ⟨e.symm z, (he _).mpr (by
      simpa only [e.apply_symm_apply] using z.property)⟩
    continuous_toFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  }
  let adTd : C(I^(Fin (n + 1)), X) := f.comp ⟨e.symm, e.symm.continuous⟩
  let adTe : C(unitInterval × Cube.boundary (Fin (n + 1)), X) :=
    h.comp ⟨fun z => (z.1, aCm z.2),
      continuous_fst.prodMk (aCm.continuous.comp continuous_snd)⟩
  obtain ⟨F, hF⟩ := r5q n x hpi adTd adTe
    (fun z => h0 (aCm z)) (fun z => h1 (aCm z))
  refine ⟨{
    toFun := fun z => F (z.1, e z.2)
    continuous_toFun := F.continuous.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    map_zero_left := fun z => (F.apply_zero (e z)).trans
      (congrArg f (e.symm_apply_apply z))
    map_one_left := fun z => F.apply_one (e z)
  }, fun t z => ?_⟩
  have hz : e z.val ∈ Cube.boundary (Fin (n + 1)) := (he _).mp z.property
  have hb : aCm ⟨e z.val, hz⟩ = z := Subtype.ext (e.symm_apply_apply z.val)
  exact (hF t ⟨e z.val, hz⟩).trans (congrArg (fun w => h (t, w)) hb)
end Poincare.Topology
end
section
open CategoryTheory Simplicial
universe u
namespace Poincare.Topology
theorem adSF (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x)
    (z : stdSimplex Real (Fin (n + 2)))
    (hz : Exists fun j : Fin (n + 2) => z j = 0) :
    X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map) z = TopCat.toSSetObj₀Equiv x := by
  obtain ⟨j, hj⟩ := hz
  obtain ⟨y, rfl⟩ := (g2N n j z).mpr hj
  have h := congrArg (fun G : (Δ[n] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
    X.toSSetObjEquiv _ (SSet.yonedaEquiv G) y) (a.δ_map j)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply,
    i82] at h
  exact h
theorem r5D (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a : (TopCat.toSSet.obj X).PtSimplex (n + 1) x)
    (q : C((Fin (n + 1) -> unitInterval), stdSimplex Real (Fin (n + 2))))
    (hq : forall t, t ∈ Cube.boundary (Fin (n + 1)) ->
      Exists fun j : Fin (n + 2) => q t j = 0) :
    Exists fun f : GenLoop (Fin (n + 1)) X (TopCat.toSSetObj₀Equiv x) =>
      f.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp q := by
  exact ⟨⟨(X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp q,
    fun t ht => adSF X n x a (q t) (hq t ht)⟩, rfl⟩
theorem adSv (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a b : (TopCat.toSSet.obj X).PtSimplex n x) (i : Fin (n + 1))
    (r : SSet.PtSimplex.RelStruct a b i)
    (q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))))
    (hq : forall t, t ∈ Cube.boundary (Fin n) ->
      Exists fun j : Fin (n + 1) => q t j = 0)
    (f g : GenLoop (Fin n) X (TopCat.toSSetObj₀Equiv x))
    (hf : f.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp q)
    (hg : g.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv b.map)).comp q) :
    GenLoop.Homotopic f g := by
  obtain ⟨H⟩ := adSG X n x a b i r
  change ContinuousMap.HomotopicRel f.val g.val (Cube.boundary (Fin n))
  rw [hf, hg]
  exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap q
           prop' := fun s t ht => H.eq_fst s (hq t ht) }⟩
theorem adSx (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (a b c : (TopCat.toSSet.obj X).PtSimplex (n + 2) x)
    (r : SSet.PtSimplex.MulStruct a b c (0 : Fin (n + 2)))
    (q : C((Fin (n + 2) -> unitInterval), stdSimplex Real (Fin (n + 3))))
    (hq0 : forall t, q t 0 = ∏ k : Fin (n + 2), (1 - (t k : Real)))
    (hqs : forall t (j : Fin (n + 2)), q t j.succ =
      (t j : Real) * ∏ k : Fin (n + 2), if j < k then 1 - (t k : Real) else 1)
    (f g h : GenLoop (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x))
    (hf : f.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv a.map)).comp q)
    (hg : g.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv b.map)).comp q)
    (hh : h.val = (X.toSSetObjEquiv _ (SSet.yonedaEquiv c.map)).comp q) :
    (_root_.Quotient.mk _ h : HomotopyGroup (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x)) =
      ((· * ·) : _ -> _ -> HomotopyGroup (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x))
        (_root_.Quotient.mk _ f) (_root_.Quotient.mk _ g) := by
  let F := X.toSSetObjEquiv _ (SSet.yonedaEquiv r.map)
  have n8 (j : Fin (n + 4)) (d : (TopCat.toSSet.obj X).PtSimplex (n + 2) x)
      (hd : SSet.stdSimplex.δ j ≫ r.map = d.map) :
      F.comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩ =
        X.toSSetObjEquiv _ (SSet.yonedaEquiv d.map) := by
    ext z
    have hz := congrArg (fun G : (Δ[n + 2] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
      X.toSSetObjEquiv _ (SSet.yonedaEquiv G) z) hd
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply] at hz
    exact hz
  have hF (j : Fin (n + 4)) (hj0 : j ≠ 0) (hj1 : j ≠ 1) (hj2 : j ≠ 2)
      (z : stdSimplex Real (Fin (n + 3))) :
      F (stdSimplex.map j.succAbove z) = TopCat.toSSetObj₀Equiv x := by
    have nr7 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    have hj1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
    have hj2' : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
    have hgt : (0 : Fin (n + 2)).succ.succ < j := by
      change (0 : Fin (n + 2)).val + 1 + 1 < j.val
      rw [Fin.val_zero]
      have hpos : 0 < j.val := Nat.pos_of_ne_zero nr7
      have hgt1 : 1 < j.val := lt_of_le_of_ne (Nat.succ_le_of_lt hpos) hj1'.symm
      exact lt_of_le_of_ne (Nat.succ_le_of_lt hgt1) hj2'.symm
    have hz := congrArg (fun G : (Δ[n + 2] : SSet.{u}) ⟶ TopCat.toSSet.obj X =>
      X.toSSetObjEquiv _ (SSet.yonedaEquiv G) z) (r.δ_map_of_gt j hgt)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply,
      i82] at hz
    exact hz
  have ha := n8 2 a r.δ_succ_succ_map
  have hb := n8 0 b r.δ_castSucc_castSucc_map
  have hc := n8 1 c r.δ_succ_castSucc_map
  have hf' : f.val = (F.comp ⟨stdSimplex.map (2 : Fin (n + 4)).succAbove,
      stdSimplex.continuous_map _⟩).comp q := by rw [ha]; exact hf
  have hg' : g.val = (F.comp ⟨stdSimplex.map (0 : Fin (n + 4)).succAbove,
      stdSimplex.continuous_map _⟩).comp q := by rw [hb]; exact hg
  have H := adSK (n + 1) q hq0 hqs F
    (TopCat.toSSetObj₀Equiv x) hF f g hf' hg'
  rw [hc, ← hh] at H
  have heq : (_root_.Quotient.mk _ h : HomotopyGroup (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x)) =
      _root_.Quotient.mk _ (GenLoop.transAt (0 : Fin (n + 2)) f g) := _root_.Quotient.sound H
  have hmul := HomotopyGroup.mul_spec (i := (0 : Fin (n + 2))) (p := g) (q := f)
  exact heq.trans (hmul.symm.trans
    (@mul_comm (HomotopyGroup (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x)) _ _ _))
end Poincare.Topology
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare
open PoincareMT
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => vG
local notation "S2" => Metric.sphere (0 : E3) 1
theorem qCh
    (b : Qd E3 S3)
    (hbs : closedBall 0 1 ⊆ b.source)
    (hb : Qg (𝓡 3) (𝓡 3) ∞ b b.source)
    (hbi : Qg (𝓡 3) (𝓡 3) ∞ b.symm b.target)
    (hBB : Disjoint (b '' closedBall 0 1) (Neg.neg '' (b '' closedBall 0 1))) :
    ∃ (δ : ℝ) (U V : Opens S3), 0 < δ ∧
      (U : Set S3) = {b 0, -(b 0)}ᶜ ∧
      (V : Set S3) = (b '' closedBall 0 1 ∪ Neg.neg '' (b '' closedBall 0 1))ᶜ ∧
      ∃ (D : Qo (𝓡 3) (𝓡 3) U V ∞)
        (F : Qo 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ dsH ∞),
        StrictMono (fun t => (F t : ℝ)) ∧
        (∀ t, δ ≤ t → (F t : ℝ) = t) ∧
        (∀ x y : U, (y : S3) = -(x : S3) → (D y : S3) = -(D x : S3)) ∧
        (∀ (q : S2) (t : ℝ) (x : U), t < 2 * δ →
          (x : S3) = b (Real.exp t • (q : E3)) →
          (D x : S3) = b (Real.exp (F t : ℝ) • (q : E3))) ∧
        (∀ (q : S2) (t : ℝ) (x : U), t < 2 * δ →
          (x : S3) = -b (Real.exp t • (q : E3)) →
          (D x : S3) = -b (Real.exp (F t : ℝ) • (q : E3))) ∧
        ∀ x : U, (x : S3) ∉ b '' closedBall 0 (Real.exp δ) ∪
          Neg.neg '' (b '' closedBall 0 (Real.exp δ)) → (D x : S3) = x := by
  obtain ⟨δ, hδ, hsR, gPq⟩ :=
    bUE.qB9 b hbs hBB
  have hδR : Real.exp δ < Real.exp (2 * δ) := Real.exp_lt_exp.mpr (by linarith)
  have h1R : 1 < Real.exp (2 * δ) := (Real.one_lt_exp_iff.mpr hδ).trans hδR
  let O : Opens S3 := ⟨b '' ball 0 (Real.exp (2 * δ)),
    b.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hsR)⟩
  have ha : b 0 ∈ O := mem_image_of_mem b (mem_ball_self (Real.exp_pos _))
  have hB : Qi (b '' closedBall 0 1) :=
    (isCompact_closedBall (0 : E3) 1).image_of_continuousOn (b.continuousOn.mono hbs)
  have hBO : b '' closedBall 0 1 ⊆ O := image_mono (closedBall_subset_ball h1R)
  have hK : Qi (b '' closedBall 0 (Real.exp δ)) :=
    (isCompact_closedBall (0 : E3) (Real.exp δ)).image_of_continuousOn
      (b.continuousOn.mono ((closedBall_subset_closedBall hδR.le).trans hsR))
  have hKO : b '' closedBall 0 (Real.exp δ) ⊆ O :=
    image_mono (closedBall_subset_ball hδR)
  have hdis : Disjoint (O : Set S3) (Neg.neg '' (O : Set S3)) :=
    gPq.mono (image_mono ball_subset_closedBall)
      (image_mono (image_mono ball_subset_closedBall))
  obtain ⟨e, hes, het, he, hei, hfix, dsE, F, hmono, arE, ads⟩ :=
    z23 b hb hbi hδ hδR hsR
  obtain ⟨U, V, hU, hV, D, hD, hDi, hneg, nT⟩ :=
    z2S O (b 0) ha hB hBO hK hKO hdis
      e hes het he hei hfix dsE
  have hrad (q : S2) (t : ℝ) (x : U) (ht : t < 2 * δ)
      (hx : (x : S3) = b (Real.exp t • (q : E3))) :
      (D x : S3) = b (Real.exp (F t : ℝ) • (q : E3)) := by
    have htR : Real.exp t < Real.exp (2 * δ) := Real.exp_lt_exp.mpr ht
    have xQ : (x : S3) ∈ O := by
      rw [hx]
      apply mem_image_of_mem
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t), norm_eq_of_mem_sphere q, mul_one] using htR
    rw [hD, if_pos xQ, hx]
    exact ads q t htR
  refine ⟨δ, U, V, hδ, hU, hV, D, F, hmono, arE, hneg, hrad, ?_, nT⟩
  intro q t x ht hx
  have hnx : -(x : S3) ∈ U := by
    have hxp : (x : S3) ∉ {b 0, -(b 0)} := hU.subset x.property
    apply hU.superset
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, neg_eq_iff_eq_neg,
      neg_neg, or_comm] using hxp
  let y : U := ⟨-(x : S3), hnx⟩
  have hy : (y : S3) = b (Real.exp t • (q : E3)) := by
    dsimp [y]
    rw [hx, neg_neg]
  have cev := hneg x y rfl
  rw [hrad q t y ht hy] at cev
  simpa only [neg_neg] using (congrArg Neg.neg cev).symm
end Poincare
end
end
section
open Set Metric
open scoped Manifold ContDiff
namespace PoincareMT.bUE
local notation "E3" => EuclideanSpace ℝ (Fin 3)
theorem z2Y
    {M : Type*} [Qc M] [Qm E3 M]
    (b₀ b₁ : Qd E3 M)
    {r : ℝ} (hr : 0 < r)
    (hs₀ : ball 0 (Real.exp r) ⊆ b₀.source)
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (hb₀ : Qg (𝓡 3) (𝓡 3) ∞ b₀ b₀.source)
    (hb₁ : Qg (𝓡 3) (𝓡 3) ∞ b₁ b₁.source)
    (myi : Qg (𝓡 3) (𝓡 3) ∞ b₀.symm b₀.target)
    (myj : Qg (𝓡 3) (𝓡 3) ∞ b₁.symm b₁.target)
    (hcover : b₀ '' closedBall 0 1 ∪ b₁ '' closedBall 0 1 = univ)
    (a8f : b₀ '' closedBall 0 1 ∩ b₁ '' closedBall 0 1 = b₀ '' sphere 0 1)
    (hmatch : ∀ (q : aZ) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3))) :
    Nonempty (Qo (𝓡 3) (𝓡 3) M vG ∞) := by
  let e₀ := (b₀.restrOpen (ball 0 (Real.exp r)) isOpen_ball).symm
  let e₁ := (b₁.restrOpen (ball 0 (Real.exp r)) isOpen_ball).symm
  have htarget (b : Qd E3 M) (hs : ball 0 (Real.exp r) ⊆ b.source) :
      (b.restrOpen (ball 0 (Real.exp r)) isOpen_ball).source = ball 0 (Real.exp r) :=
    inter_eq_right.mpr hs
  have hsource (b : Qd E3 M) (hs : ball 0 (Real.exp r) ⊆ b.source) :
      (b.restrOpen (ball 0 (Real.exp r)) isOpen_ball).target = b '' ball 0 (Real.exp r) := by
    rw [← OpenPartialHomeomorph.image_source_eq_target, htarget b hs]
    rfl
  have cQ : closedBall (0 : E3) 1 ⊆ ball 0 (Real.exp r) :=
    closedBall_subset_ball (by simpa using Real.exp_lt_exp.mpr hr)
  have asK : e₀.source ∪ e₁.source = univ := by
    change (b₀.restrOpen _ isOpen_ball).target ∪ (b₁.restrOpen _ isOpen_ball).target = univ
    rw [hsource b₀ hs₀, hsource b₁ hs₁]
    apply eq_univ_of_univ_subset
    rw [← hcover]
    exact union_subset_union (image_mono cQ) (image_mono cQ)
  let v : vG := Classical.choice
    (NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).coe_sort
  let c₀ := c38 v r
  let c₁ := c39 v r
  have he₀ : Qg (𝓡 3) (𝓡 3) ∞ e₀ e₀.source := myi.mono inter_subset_left
  have he₁ : Qg (𝓡 3) (𝓡 3) ∞ e₁ e₁.source := myj.mono inter_subset_left
  have drr : Qg (𝓡 3) (𝓡 3) ∞ e₀.symm e₀.target := hb₀.mono inter_subset_left
  have ckT : Qg (𝓡 3) (𝓡 3) ∞ e₁.symm e₁.target := hb₁.mono inter_subset_left
  have adx : OpenPartialHomeomorph.EqOnSource (e₀.symm.trans e₁) (c₀.symm.trans c₁) := by
    have j9f := Poincare.z2e b₀ b₁ hr hs₀ hs₁
      a8f hmatch
    refine ⟨j9f.trans (z2Z v r).symm, ?_⟩
    intro x hx
    have hx' : Real.exp (-r) < ‖x‖ ∧ ‖x‖ < Real.exp r := j9f.subset hx
    change b₁.symm (b₀ x) = c39 v r ((c38 v r).symm x)
    rw [Poincare.z2d b₀ b₁ hs₁ hmatch
      (mem_ball_zero_iff.mpr hx'.2) hx'.1,
      z20 v r x
        (norm_pos_iff.mp ((Real.exp_pos (-r)).trans hx'.1))]
  obtain ⟨d, _⟩ := OpenPartialHomeomorph.z04
    e₀ e₁ c₀ c₁ asK (z21 v r hr)
    ((htarget b₀ hs₀).trans (qCs v r).symm)
    ((htarget b₁ hs₁).trans (z22 v r).symm)
    he₀ he₁ drr ckT
    (qCt v r).1 (qCu v r).1
    (qCt v r).2 (qCu v r).2 adx
  exact ⟨d⟩
theorem z1Q
    {M : Type*} [Qc M] [Qm E3 M]
    (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (b₀ b₁ : Qd E3 M)
    {r : ℝ} (hr : 0 < r)
    (hs₀ : ball 0 (Real.exp r) ⊆ b₀.source)
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (ht₀ : b₀.target ⊆ U) (ht₁ : b₁.target ⊆ U)
    (hb₀ : Qg (𝓡 3) (𝓡 3) ∞ b₀ b₀.source)
    (hb₁ : Qg (𝓡 3) (𝓡 3) ∞ b₁ b₁.source)
    (myi : Qg (𝓡 3) (𝓡 3) ∞ b₀.symm b₀.target)
    (myj : Qg (𝓡 3) (𝓡 3) ∞ b₁.symm b₁.target)
    (hcover : b₀ '' closedBall 0 1 ∪ b₁ '' closedBall 0 1 = (U : Set M))
    (a8f : b₀ '' closedBall 0 1 ∩ b₁ '' closedBall 0 1 = b₀ '' sphere 0 1)
    (hmatch : ∀ (q : aZ) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3))) :
    Nonempty (Qo (𝓡 3) (𝓡 3) U vG ∞) := by
  let a (b : Qd E3 M) := (b.symm.subtypeRestr hU).symm
  have has (b : Qd E3 M) (ht : b.target ⊆ U) :
      (a b).source = b.source := by
    change b.source ∩ b ⁻¹' (U.openPartialHomeomorphSubtypeCoe hU).target = b.source
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact inter_eq_left.mpr (fun x hx => ht (b.map_source hx))
  have hav (b : Qd E3 M) (ht : b.target ⊆ U)
      (x : E3) (hx : x ∈ b.source) : (a b x : M) = b x :=
    b.symm.subtypeRestr_symm_apply hU ((has b ht).symm.subset hx)
  have ha (b : Qd E3 M) (ht : b.target ⊆ U)
      (hb : Qg (𝓡 3) (𝓡 3) ∞ b b.source) :
      Qg (𝓡 3) (𝓡 3) ∞ (a b) (a b).source := by
    intro x hx
    apply (ContMDiffWithinAt.subtypeVal_comp_iff U (a b) (a b).source x).mp
    apply ((hb x (has b ht ▸ hx)).mono (has b ht ▸ subset_rfl)).congr
    · intro y hy
      exact hav b ht y (has b ht ▸ hy)
    · exact hav b ht x (has b ht ▸ hx)
  have hai (b : Qd E3 M)
      (hbi : Qg (𝓡 3) (𝓡 3) ∞ b.symm b.target) :
      Qg (𝓡 3) (𝓡 3) ∞ (a b).symm (a b).target := by
    have h := hbi.comp (contMDiff_subtype_val (U := U)).contMDiffOn (fun _ hx => hx)
    change Qg (𝓡 3) (𝓡 3) ∞ (b.symm.subtypeRestr hU)
      (b.symm.subtypeRestr hU).source
    rw [OpenPartialHomeomorph.subtypeRestr_source, OpenPartialHomeomorph.subtypeRestr_coe]
    exact h
  have himage (b : Qd E3 M) (ht : b.target ⊆ U)
      (S : Set E3) (hS : S ⊆ b.source) :
      (Subtype.val : U → M) '' (a b '' S) = b '' S := by
    rw [image_image]
    exact image_congr (fun x hx => hav b ht x (hS hx))
  have cQ : closedBall (0 : E3) 1 ⊆ ball 0 (Real.exp r) :=
    closedBall_subset_ball (by simpa using Real.exp_lt_exp.mpr hr)
  have cKW := cQ.trans hs₀
  have ezS := cQ.trans hs₁
  apply z2Y (a b₀) (a b₁) hr
    (has b₀ ht₀ ▸ hs₀) (has b₁ ht₁ ▸ hs₁)
    (ha b₀ ht₀ hb₀) (ha b₁ ht₁ hb₁) (hai b₀ myi) (hai b₁ myj)
  · apply image_injective.mpr Subtype.val_injective
    rw [image_union, himage b₀ ht₀ _ cKW, himage b₁ ht₁ _ ezS, hcover]
    simp
  · apply image_injective.mpr Subtype.val_injective
    rw [image_inter Subtype.val_injective, himage b₀ ht₀ _ cKW,
      himage b₁ ht₁ _ ezS, himage b₀ ht₀ _ (sphere_subset_closedBall.trans cKW),
      a8f]
  · intro q t ht
    have hx : Real.exp t • (q : E3) ∈ ball (0 : E3) (Real.exp r) := by
      simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp] using
        Real.exp_lt_exp.mpr (abs_lt.mp ht).2
    have hy : Real.exp (-t) • (q : E3) ∈ ball (0 : E3) (Real.exp r) := by
      simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp] using
        Real.exp_lt_exp.mpr (show -t < r by linarith [(abs_lt.mp ht).1])
    apply Subtype.ext
    rw [hav b₀ ht₀ _ (hs₀ hx), hav b₁ ht₁ _ (hs₁ hy), hmatch q t ht]
end PoincareMT.bUE
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin 3)) M]
  [Qn (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [T3Space M]
def d9.btt {g : RiemannianMetric 3 M}
    (N N' : d9 g) : Prop :=
  N.epsilon = N'.epsilon ∧ N.scale = N'.scale ∧ N.center = N'.center ∧
    N.carrier = N'.carrier ∧ N.lK = N'.lK ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ z : e8,
          z.2 ∈ Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
            N.cO z = N'.cO (z.1, σ * z.2)
inductive ae6
  | finite (a b : ℤ)
  | forward (a : ℤ)
  | backward (b : ℤ)
  | aD7
def ae6.active : ae6 → Set ℤ
  | .finite a b => Set.Icc a b
  | .forward a => Set.Ici a
  | .backward b => Set.Iic b
  | .aD7 => Set.univ
structure aaz (g : RiemannianMetric 3 M) (ε : ℝ) where
  shape : ae6
  b9 : ℤ → d9 g
  axq : Set (d9 g)
  selected : ∀ i ∈ shape.active, ∃ N ∈ axq,
    (b9 i).btt N
  aBj : (shape.active).Nonempty
  aaX : ∀ i ∈ shape.active, (b9 i).epsilon = ε
  boJ : Set.Pairwise (shape.active)
    (fun i j => (b9 i).center ≠ (b9 j).center)
  aX5 : ∀ i ∈ shape.active, i + 1 ∈ shape.active →
    ((b9 i).carrier ∩ (b9 (i + 1)).carrier).Nonempty
  aBY : ∀ i ∈ shape.active, i + 1 ∈ shape.active →
    (b9 i).region (ε⁻¹ / 2) ε⁻¹ ⊆ (b9 (i + 1)).carrier ∧
      (b9 (i + 1)).region (-ε⁻¹) (-ε⁻¹ / 2) ⊆ (b9 i).carrier
  aGi : ∀ i ∈ shape.active, i + 1 ∈ shape.active →
    (b9 i).carrier ∩ (b9 (i + 1)).carrier ⊆
      (b9 i).region (-ε⁻¹ / 2) ε⁻¹ ∩
        (b9 (i + 1)).region (-ε⁻¹) (ε⁻¹ / 2)
  bcp : ∀ i ∈ shape.active, ∀ j ∈ shape.active,
    i < j → ∃ s ∈ Set.Ioo (-ε⁻¹) 0,
      Disjoint (b9 j).carrier ((b9 i).region (-ε⁻¹) s)
  bkI : ∀ i ∈ shape.active, i + 1 ∈ shape.active →
    ENNReal.ofReal ((0.99 : ℝ) * (b9 i).scale * ε⁻¹) ≤
      g.edist (b9 i).center (b9 (i + 1)).center ∧
    g.edist (b9 i).center (b9 (i + 1)).center ≤
      ENNReal.ofReal ((1.01 : ℝ) * (b9 i).scale * ε⁻¹)
structure auu (g : RiemannianMetric 3 M) (X : Set M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  aBZ : epsilon ≤ 1 / 200
  carrier : Set M
  rO : IsOpen carrier
  aCA : X ⊆ carrier
  chain : aaz g epsilon
  aCZ_chain_union : carrier = ⋃ i : {i // i ∈ chain.shape.active},
    (chain.b9 i.1).carrier
  cylinder : ae2 carrier
  bTb : ∀ i ∈ chain.shape.active,
    at2 carrier (chain.b9 i).lK cylinder.asu
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.b1A
theorem bT9 :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ space :=
  contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
theorem pV0 (z : e8) (v : aiK z) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) space z v =
      (v.1, -v.2) := by
  unfold space
  erw [mfderiv_prodMk mdifferentiableAt_fst mdifferentiableAt_snd.neg]
  simp only [mfderiv_fst, mfderiv_neg, mfderiv_snd]
  rfl
theorem et5 {epsilon t : ℝ}
    (ht : t ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) : -t ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ := by
  constructor <;> linarith [ht.1, ht.2]
def domain (epsilon : ℝ) : axX epsilon ≃ₜ axX epsilon where
  toFun z := (z.1, ⟨-(z.2 : ℝ), et5 z.2.property⟩)
  invFun z := (z.1, ⟨-(z.2 : ℝ), et5 z.2.property⟩)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
variable {M : Type*} [Qc M]
  [Qm (Qa ℝ (Fin 3)) M] [Qn (𝓡 3) ∞ M]
theorem adt1 (g : RiemannianMetric 3 M)
    (f : e8 → M) :
    oP g (f ∘ space) = pullback (oP g f) := by
  funext z v w
  have hs (z : e8) :=
    bT9.mdifferentiable (by simp) z
  by_cases hf : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space z)
  · simp only [oP, pullback, mfderiv_comp z hf (hs z),
      ContinuousLinearMap.comp_apply, pV0, Function.comp_apply]
  · have hcomp : ¬ Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (f ∘ space) z := by
      intro h
      have h'' : Qj ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          (f ∘ space) (space (space z)) := by simpa only [ihO] using h
      have h' := h''.comp (space z) (hs (space z))
      apply hf
      simpa only [Function.comp_def, ihO] using h'
    simp only [oP, pullback, mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hcomp, zero_apply,
      map_zero]
end PoincareMT.b1A
end
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.ae2
variable {M : Type*} [Qc M] [T2Space M]
  [Qm (Qa ℝ (Fin 3)) M]
theorem ac6P (U V : Opens M) (T : ae2 (V : Set M))
    {K : Set M} (hK : Qi K) (hKU : K ⊆ U)
    (F : e8 ≃ₜ (U ⊓ V : Opens M))
    (hclosed : ∀ p : e8, (F p : M) ∈ K ↔ p.2 ≤ 0)
    (hinterior : ∀ p : e8, (F p : M) ∈ interior K ↔ p.2 < 0) :
    ∀ L : Set M, Qi L → L ⊆ V →
      ¬ (V : Set M) ∩ interior K ⊆ L ∧ ¬ (V : Set M) \ K ⊆ L := by
  classical
  let j : e8 → M := fun p => F p
  have hj : Qh j := continuous_subtype_val.comp F.continuous
  have hbound (Q : Set M) (hQ : Qi Q) (hQW : Q ⊆ (U ⊓ V : Opens M)) :
      ∃ r : ℝ, r < 0 ∧ ∀ p : e8, j p ∈ Q → r < p.2 := by
    have hsub : Qi ((Subtype.val : (U ⊓ V : Opens M) → M) ⁻¹' Q) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hQ
        (fun x hx => ⟨⟨x, hQW hx⟩, rfl⟩)
    have hh := ((hsub.image F.symm.continuous).image continuous_snd).bddBelow
    obtain ⟨l, hl⟩ := hh
    refine ⟨min l 0 - 1, by linarith [min_le_right l 0], ?_⟩
    intro p hp
    have hpl : l ≤ p.2 := hl ⟨p, ⟨F p, hp, F.symm_apply_apply p⟩, rfl⟩
    linarith [min_le_left l 0]
  let q : aZ := Classical.choice
    ((NormedSpace.sphere_nonempty.mpr (zero_le_one : (0 : ℝ) ≤ 1)).to_subtype)
  let S := T.coordinate '' (univ ×ˢ Icc (1 / 2 : ℝ) (1 / 2))
  have hS : IsCompact S := T.aOz (by norm_num) (by norm_num)
  have hSV : S ⊆ V := T.eSt (by norm_num) (by norm_num)
  obtain ⟨r, hr, cGh⟩ := hbound (K ∩ S) (hK.inter_right hS.isClosed)
    (fun _ hx => ⟨hKU hx.1, hSV hx.2⟩)
  let P := j '' (univ ×ˢ Iio r)
  have hPV : P ⊆ V := by
    rintro _ ⟨p, _, rfl⟩
    exact (F p).property.2
  have hPS : Disjoint P S := by
    apply disjoint_left.mpr
    intro x hx hxS
    obtain ⟨p, hp, rfl⟩ := hx
    have hpK := (hclosed p).mpr (hp.2.trans hr).le
    exact lt_asymm (cGh p ⟨hpK, hxS⟩) hp.2
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  have hPc : IsConnected P :=
    (isConnected_univ.prod isConnected_Iio).image j hj.continuousOn
  have kF : (∀ x ∈ P, (T.inverse x).2 < 1 / 2) ∨
      (∀ x ∈ P, 1 / 2 < (T.inverse x).2) := by
    have hh : IsPreconnected ((fun x => (T.inverse x).2) '' P) :=
      hPc.isPreconnected.image _ (T.yF.continuousOn.snd.mono hPV)
    have hsub : (fun x => (T.inverse x).2) '' P ⊆ Iio (1 / 2) ∪ Ioi (1 / 2) := by
      rintro t ⟨x, hx, rfl⟩
      have hne : (T.inverse x).2 ≠ 1 / 2 := by
        intro heq
        exact disjoint_left.mp hPS hx
          ⟨T.inverse x, ⟨mem_univ _, heq.ge, heq.le⟩, T.z7 (hPV hx)⟩
      exact lt_or_gt_of_ne hne
    rcases hh.subset_or_subset isOpen_Iio isOpen_Ioi
        (disjoint_left.mpr fun _ hl hu => lt_asymm hl hu) hsub with hh | hh
    · exact Or.inl fun x hx => hh (mem_image_of_mem _ hx)
    · exact Or.inr fun x hx => hh (mem_image_of_mem _ hx)
  intro L hL hLV
  constructor
  · intro hAL
    obtain ⟨a, ha, kO⟩ := hbound (K ∩ L) (hK.inter_right hL.isClosed)
      (fun _ hx => ⟨hKU hx.1, hLV hx.2⟩)
    let p : e8 := (q, a - 1)
    have hp : p.2 < 0 := by dsimp [p]; linarith
    have hpK := (hinterior p).mpr hp
    have h := kO p ⟨interior_subset hpK, hAL ⟨(F p).property.2, hpK⟩⟩
    dsimp [p] at h
    linarith
  · intro hBL
    let Z := j '' (univ ×ˢ Icc r 0)
    have hZ : Qi Z := (isCompact_univ.prod isCompact_Icc).image hj
    have hZV : Z ⊆ V := by
      rintro _ ⟨p, _, rfl⟩
      exact (F p).property.2
    obtain ⟨a, ha, hn, hp, _, _⟩ := T.cSx
      (hL.union hZ) (union_subset hLV hZV)
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
    have hca : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
    have rOK (side : Bool) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
        (hdis : Disjoint (T.tail side b) (L ∪ Z)) : T.tail side b ⊆ P := by
      intro x hx
      have hxV := T.tail_subset side hb hx
      have hxL : x ∉ L := fun h => disjoint_left.mp hdis hx (Or.inl h)
      have hxZ : x ∉ Z := fun h => disjoint_left.mp hdis hx (Or.inr h)
      have hxK : x ∈ K := by
        by_contra hh
        exact hxL (hBL ⟨hxV, hh⟩)
      let y : (U ⊓ V : Opens M) := ⟨x, hKU hxK, hxV⟩
      let p := F.symm y
      have heq : j p = x := congrArg Subtype.val (F.apply_symm_apply y)
      have hle : p.2 ≤ 0 := (hclosed p).mp (show j p ∈ K from heq.symm ▸ hxK)
      have hlt : p.2 < r := by
        by_contra hh
        exact hxZ ⟨p, ⟨mem_univ _, le_of_not_gt hh, hle⟩, heq⟩
      exact ⟨p, ⟨mem_univ _, hlt⟩, heq⟩
    rcases kF with hh | hh
    · let z : e8 := (q, 1 - a / 2)
      have hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
        refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [z] <;> linarith [ha.1, ha.2]
      have hzt : T.coordinate z ∈ T.tail true (1 - a) :=
        ⟨z, ⟨mem_univ _, by dsimp [z]; linarith [ha.1], hz.2.2⟩, rfl⟩
      have h := hh _ (rOK true hca hp hzt)
      rw [T.tA hz] at h
      dsimp [z] at h
      linarith [ha.2]
    · let z : e8 := (q, a / 2)
      have hz : z ∈ univ ×ˢ Ioo (0 : ℝ) 1 := by
        refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [z] <;> linarith [ha.1, ha.2]
      have hzt : T.coordinate z ∈ T.tail false a :=
        ⟨z, ⟨mem_univ _, hz.2.1, by dsimp [z]; linarith [ha.1]⟩, rfl⟩
      have h := hh _ (rOK false ha1 hn hzt)
      rw [T.tA hz] at h
      dsimp [z] at h
      linarith [ha.2]
end PoincareMT.ae2
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
theorem rWb (f : e8 → ℝ)
    (hf : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) :
    Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : e8 => deriv (fun t : ℝ => f (p.1, t)) p.2) := by
  intro p
  let a : e8 → ℝ → ℝ := fun z t => f (z.1, t)
  have ha : Qk (((𝓡 2).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry a) :=
    hf.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hd := ha.contMDiffAt.mfderiv a Prod.snd
    (contMDiff_snd.contMDiffAt (x := p)) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  rw [inTangentCoordinates_model_space] at hd
  have hv := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
  simpa only [mfderiv_eq_fderiv, fderiv_eq_deriv_mul, mul_one, a] using hv
theorem rWc :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (h : e8 → ℝ),
      Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h →
      (∀ q : aZ, h (q, 0) = 0) →
      (∀ q : aZ, |deriv (fun t : ℝ => h (q, t)) 0 - 1| < δ) →
      ∀ R : ℝ, 0 < R →
      ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
          ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
        0 < r ∧ r < R ∧ (∀ p : e8, (F p).1 = p.1) ∧
        (∀ p : e8, R ≤ |p.2| → F p = p) ∧
        ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, h (q, t)) := by
  let a : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have ha : Ql ℝ ∞ (a : ℝ → ℝ) := a.contDiff
  obtain ⟨C, hC⟩ := a.hasCompactSupport.deriv.exists_bound_of_continuous
    (ha.continuous_deriv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let δ := (2 * (C + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro h hh hh0 hh1 R hR
  let e : e8 → ℝ := fun p => h p - p.2
  have he : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ e := hh.sub contMDiff_snd
  have he0 (q : aZ) : e (q, 0) = 0 := by simp [e, hh0]
  have he1 (q : aZ) : |deriv (fun t : ℝ => e (q, t)) 0| < δ := by
    have hdh : Qu (fun t : ℝ => h (q, t)) (deriv (fun t => h (q, t)) 0) 0 :=
      (((hh.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
        (by simp)) 0).hasDerivAt
    have hd := (hdh.sub (hasDerivAt_id (0 : ℝ))).deriv
    change deriv (fun t => e (q, t)) 0 = deriv (fun t => h (q, t)) 0 - 1 at hd
    rw [hd]
    exact hh1 q
  let U : Set e8 :=
    {p | |deriv (fun t : ℝ => e (p.1, t)) p.2| < δ}
  have hU : IsOpen U := isOpen_lt ((rWb e he).continuous.abs) continuous_const
  have hzero : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    exact he1 q
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qi (univ : Set aZ))
    (isCompact_singleton : Qi ({0} : Set ℝ)) hU hzero
  obtain ⟨d, hd, hdv⟩ := Metric.isOpen_iff.mp hv 0 (hz (by simp))
  have hed (q : aZ) (t : ℝ) (ht : |t| < d) :
      |deriv (fun s : ℝ => e (q, s)) t| ≤ δ := by
    have hqt : (q, t) ∈ U := huv ⟨hu (mem_univ q),
      hdv (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
    exact hqt.le
  let r := min d R / 2
  have hr : 0 < r := half_pos (lt_min hd hR)
  have hrd : r < d := (half_lt_self (lt_min hd hR)).trans_le (min_le_left _ _)
  have hrR : r < R := (half_lt_self (lt_min hd hR)).trans_le (min_le_right _ _)
  let b : ℝ → ℝ := fun t => a (t / r)
  have hb : Ql ℝ ∞ b := ha.comp (contDiff_id.div_const r)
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
        Jd ℝ (fun s => e (q, s)) t := fun t _ =>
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
  have hk : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ k :=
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
  refine ⟨r / 2, K, half_pos hr, (half_lt_self hr).trans hrR, ?_, ?_, ?_⟩
  · intro p
    rw [hK]
  · rintro ⟨q, t⟩ ht
    rw [hK, hkeq q t (hrR.le.trans ht)]
  · intro q t ht
    rw [hK]
    simp only [k, hb1 t ht, one_mul, e]
    congr 1
    ring
theorem ns4 (h : e8 → ℝ)
    (hh : Qh h) (hzero : ∀ q : aZ, h (q, 0) = 0)
    {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : aZ, ∀ t : ℝ, |t| < r → |h (q, t)| < s := by
  let U : Set e8 := {p | |h p| < s}
  have hU : IsOpen U := isOpen_lt hh.abs continuous_const
  have aO7 : (univ : Set aZ) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := ht
    subst t
    change |h (q, 0)| < s
    simpa [hzero] using hs
  obtain ⟨u, v, _, hv, hu, hz, huv⟩ := generalized_tube_lemma
    (isCompact_univ : Qi (univ : Set aZ))
    (isCompact_singleton : Qi ({0} : Set ℝ)) hU aO7
  obtain ⟨r, hr, hrv⟩ := Metric.isOpen_iff.mp hv 0 (hz (by simp))
  refine ⟨r, hr, ?_⟩
  intro q t ht
  exact huv ⟨hu (mem_univ q), hrv (by simpa [Metric.mem_ball, Real.dist_eq] using ht)⟩
theorem adrI (α : aZ → ℝ)
    (hα : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ α) (hpos : ∀ q, 0 < α q)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (β : aZ → ℝ),
      0 < n ∧ Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ β ∧
      (∀ q, 0 < β q) ∧ (∀ q, |β q - 1| < δ) ∧ (∀ q, β q ^ n = α q) := by
  have hlog : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun q => Real.log (α q)) := by
    intro q
    exact (Real.contDiffAt_log.mpr (hpos q).ne').comp_contMDiffAt (hα q)
  let e : e8 → ℝ := fun p => Real.exp (p.2 * Real.log (α p.1)) - 1
  have he : Qh e :=
    (Real.continuous_exp.comp (continuous_snd.mul (hlog.continuous.comp continuous_fst))).sub
      continuous_const
  obtain ⟨d, hd, hde⟩ := ns4 e he (by intro q; simp [e]) hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  let β : aZ → ℝ := fun q => Real.exp (Real.log (α q) / (n + 1 : ℝ))
  have hβ : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ β :=
    Real.contDiff_exp.contMDiff.comp (hlog.div_const (n + 1 : ℝ))
  refine ⟨n + 1, β, Nat.succ_pos n, hβ, fun q => Real.exp_pos _, ?_, ?_⟩
  · intro q
    have h := hde q (1 / (n + 1 : ℝ)) (by rw [abs_of_pos (by positivity)]; exact hn)
    simpa only [e, β, one_div, div_eq_mul_inv, one_mul, mul_comm] using h
  · intro q
    dsimp [β]
    rw [← Real.exp_nat_mul]
    have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hn0, Real.exp_log (hpos q)]
theorem adrJ (α : aZ → ℝ)
    (hα : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ α) (hpos : ∀ q, 0 < α q)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ r < R ∧ (∀ p : e8, (F p).1 = p.1) ∧
      (∀ p : e8, R ≤ |p.2| → F p = p) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, α q * t) := by
  obtain ⟨δ, hδ, hext⟩ := rWc
  obtain ⟨N, β, _, hβ, _, cQ, hpow⟩ := adrI α hα hpos hδ
  obtain ⟨s, K, hs, hsR, dRS, dCg, ei0⟩ :=
    hext (fun p => β p.1 * p.2) ((hβ.comp contMDiff_fst).mul contMDiff_snd)
      (by intro q; simp) (by intro q; simpa using cQ q) R hR
  have hiter : ∀ n : ℕ, ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ r < R ∧ (∀ p : e8, (F p).1 = p.1) ∧
      (∀ p : e8, R ≤ |p.2| → F p = p) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, β q ^ n * t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨R / 2, Diffeomorph.refl _ _ _, half_pos hR, half_lt_self hR,
        fun _ => rfl, fun _ _ => rfl, ?_⟩
      intro q t _
      simp
    | succ n ih =>
      obtain ⟨r, F, hr, hrR, ns5, ayo, b0K⟩ := ih
      have adrK : Qh (fun p : e8 => β p.1 ^ n * p.2) :=
        ((hβ.continuous.comp continuous_fst).pow n).mul continuous_snd
      obtain ⟨d, hd, czL⟩ := ns4
        (fun p : e8 => β p.1 ^ n * p.2) adrK (by intro q; simp) hs
      refine ⟨min r d, F.trans K, lt_min hr hd, (min_le_left _ _).trans_lt hrR,
        ?_, ?_, ?_⟩
      · intro p
        change (K (F p)).1 = p.1
        rw [dRS, ns5]
      · intro p hp
        change K (F p) = p
        rw [ayo p hp, dCg p hp]
      · intro q t ht
        change K (F (q, t)) = _
        rw [b0K q t (ht.trans_le (min_le_left _ _)),
          ei0 q (β q ^ n * t) (czL q t (ht.trans_le (min_le_right _ _)))]
        congr 1
        ring
  obtain ⟨r, F, hr, hrR, ns5, ayo, b0K⟩ := hiter N
  exact ⟨r, F, hr, hrR, ns5, ayo, by simpa only [hpow] using b0K⟩
theorem adrG (h : e8 → ℝ)
    (hh : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (hzero : ∀ q : aZ, h (q, 0) = 0)
    (hpos : ∀ q : aZ, 0 < deriv (fun t : ℝ => h (q, t)) 0)
    (R : ℝ) (hR : 0 < R) :
    ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ r < R ∧ (∀ p : e8, (F p).1 = p.1) ∧
      (∀ p : e8, R ≤ |p.2| → F p = p) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, h (q, t)) := by
  let α : aZ → ℝ := fun q => deriv (fun t : ℝ => h (q, t)) 0
  have deW (q : aZ) : 0 < α q := hpos q
  have hα : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ α :=
    (rWb h hh).comp (contMDiff_id.prodMk contMDiff_const)
  let e : e8 → ℝ := fun p => h p / α p.1
  have he : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ e :=
    hh.div₀ (hα.comp contMDiff_fst) (fun p => (deW p.1).ne')
  have he0 (q : aZ) : e (q, 0) = 0 := by simp [e, hzero]
  have he1 (q : aZ) : deriv (fun t : ℝ => e (q, t)) 0 = 1 := by
    have hd : Qu (fun t : ℝ => h (q, t)) (α q) 0 :=
      (((hh.comp (contMDiff_const.prodMk contMDiff_id)).contDiff.differentiable
        (by simp)) 0).hasDerivAt
    simpa only [div_self (deW q).ne'] using (hd.div_const (α q)).deriv
  obtain ⟨δ, hδ, hext⟩ := rWc
  obtain ⟨r, K, hr, hrR, dRS, dCg, ei0⟩ :=
    hext e he he0 (by intro q; simpa only [he1, sub_self, abs_zero] using hδ) R hR
  obtain ⟨s, L, hs, _, adrL, adrM, gCV⟩ :=
    adrJ α hα deW R hR
  obtain ⟨d, hd, hde⟩ := ns4 e he.continuous he0 hs
  refine ⟨min r d, K.trans L, lt_min hr hd, (min_le_left _ _).trans_lt hrR,
    ?_, ?_, ?_⟩
  · intro p
    change (L (K p)).1 = p.1
    rw [adrL, dRS]
  · intro p hp
    change L (K p) = p
    rw [dCg p hp, adrM p hp]
  · intro q t ht
    change L (K (q, t)) = _
    rw [ei0 q t (ht.trans_le (min_le_left _ _)),
      gCV q (e (q, t)) (hde q t (ht.trans_le (min_le_right _ _)))]
    congr 1
    exact mul_div_cancel₀ _ (deW q).ne'
end PoincareMT.aOB
end
section
open Poincare.Manifold.kG.Plane
open Set Metric Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem i66 {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) :
    ∃ θ : ℝ → ℝ, Ql ℝ ∞ θ ∧
      (∀ z, θ z ∈ Icc (a - d) (b + d)) ∧ ∀ z ∈ Icc a b, θ z = z := by
  let L := a - d
  let U := b + d
  have hLU : L < U := by dsimp [L, U]; linarith
  obtain ⟨ρ, hρ, _, hlip, htail, _, _⟩ := moZ (half_pos hd)
  let θ : ℝ → ℝ := fun z => (L + U + ρ (z - L) - ρ (z - U)) / 2
  have hθ : Ql ℝ ∞ θ :=
    ((contDiff_const.add (hρ.comp (contDiff_id.sub contDiff_const))).sub
      (hρ.comp (contDiff_id.sub contDiff_const))).div_const 2
  refine ⟨θ, hθ, ?_, ?_⟩
  · intro z
    have hh := hlip.dist_le_mul (z - L) (z - U)
    rw [Real.dist_eq, Real.dist_eq,
      show (z - L) - (z - U) = U - L by ring,
      abs_of_pos (sub_pos.mpr hLU)] at hh
    simp only [NNReal.coe_one, one_mul] at hh
    have hb := abs_le.mp hh
    change L ≤ θ z ∧ θ z ≤ U
    dsimp only [θ]
    constructor <;> linarith [hb.1, hb.2]
  · intro z hz
    have hzL : 0 ≤ z - L := by dsimp [L]; linarith [hz.1]
    have hzU : z - U ≤ 0 := by dsimp [U]; linarith [hz.2]
    have hleft : ρ (z - L) = z - L := by
      rw [htail (z - L) (by rw [abs_of_nonneg hzL]; dsimp [L]; linarith [hz.1]),
        abs_of_nonneg hzL]
    have hright : ρ (z - U) = -(z - U) := by
      rw [htail (z - U) (by rw [abs_of_nonpos hzU]; dsimp [U]; linarith [hz.2]),
        abs_of_nonpos hzU]
    dsimp only [θ]
    rw [hleft, hright]
    ring
end PoincareMT.M25.abJ
end
section
open Set Metric Function
open scoped ContDiff Manifold Topology NNReal
namespace PoincareMT.M25.abJ
theorem adlv (F : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hF : Ql ℝ ∞ F) {K : Set (ℝ × ℝ)} (hK : Qi K)
    (hfix : ∀ z x, x ∉ K → F (z, x) = x)
    (nQ : ∀ z u, fderiv ℝ (fun x => F (z, x)) (u, 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x : ℝ × ℝ, |x.2| < ε → F (z, x) = x)
    {tol : ℝ} (bgT : 0 < tol) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < ε ∧ ∀ z u y, |y| ≤ 2 * δ →
      ‖fderiv ℝ (fun x => F (z, x)) (u, y) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ tol := by
  have hunc : Ql ℝ ∞
      (fun q : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F (q.1.1, q.2)) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hD : Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
      fderiv ℝ (fun x => F (p.1, x)) p.2) :=
    hunc.fderiv contDiff_snd (by simp)
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let Z : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc (-R) R ×ˢ {0})
  let W : Set (ℝ × (ℝ × ℝ)) := {p |
    ‖fderiv ℝ (fun x => F (p.1, x)) p.2 - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ < tol}
  have hZ : Qi Z := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hW : IsOpen W := isOpen_lt (hD.continuous.sub continuous_const).norm continuous_const
  have hZW : Z ⊆ W := by
    rintro ⟨z, u, y⟩ ⟨_, _, hy⟩
    have hy0 : y = 0 := hy
    subst y
    change ‖fderiv ℝ (fun x => F (z, x)) (u, 0) - _‖ < tol
    simpa only [nQ, sub_self, norm_zero] using bgT
  obtain ⟨ρ, hρ, hρW⟩ := hZ.exists_thickening_subset_open hW hZW
  let δ := min (ε / 4) (ρ / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδε : 2 * δ < ε := by
    have hh : δ ≤ ε / 4 := min_le_left _ _
    linarith
  have hδρ : 2 * δ < ρ := by
    have hh : δ ≤ ρ / 4 := min_le_right _ _
    linarith
  refine ⟨δ, hδ, hδε, ?_⟩
  intro z u y hy
  by_cases hz : z ≤ 0 ∨ 1 ≤ z
  · have heq : (fun x => F (z, x)) =ᶠ[𝓝 (u, y)] id := by
      have hn : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, y), |x.2| < ε :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds (hy.trans_lt hδε)
      filter_upwards [hn] with x hx
      exact aa9 z hz x hx
    rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
    exact bgT.le
  · by_cases hu : |u| ≤ R
    · have hp : (z, (u, y)) ∈ thickening ρ Z := by
        apply mem_thickening_iff.mpr
        refine ⟨(z, (u, 0)), ⟨?_, abs_le.mp hu, rfl⟩, ?_⟩
        · exact ⟨(lt_of_not_ge (not_or.mp hz).1).le,
            (lt_of_not_ge (not_or.mp hz).2).le⟩
        · simpa [Prod.dist_eq, Real.dist_eq] using hy.trans_lt hδρ
      exact (hρW hp).le
    · have hnot : (u, y) ∉ K := by
        intro hk
        have hh := (norm_fst_le (u, y)).trans_lt (hbound _ hk)
        rw [Real.norm_eq_abs] at hh
        exact hu hh.le
      have heq : (fun x => F (z, x)) =ᶠ[𝓝 (u, y)] id := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot] with x hx
        exact hfix z x hx
      rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
      exact bgT.le
theorem adlw (F : ℝ × (ℝ × ℝ) → ℝ × ℝ)
    (hF : Ql ℝ ∞ F) {K : Set (ℝ × ℝ)} (hK : Qi K)
    (hfix : ∀ z x, x ∉ K → F (z, x) = x)
    (mJ : ∀ z u, F (z, (u, 0)) = (u, 0))
    (nQ : ∀ z u, fderiv ℝ (fun x => F (z, x)) (u, 0) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ)) {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x : ℝ × ℝ, |x.2| < ε → F (z, x) = x) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => D p.1 p.2) ∧
      Ql ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (D p.1).symm p.2) ∧
      (∀ z x, |x.2| ≤ δ → D z x = F (z, x)) ∧
      (∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x, D z x = x) ∧
      (∀ z x, x ∉ K → D z x = x ∧ (D z).symm x = x) := by
  let β : ℝ → ℝ := fun y => Real.smoothTransition (2 - y ^ 2)
  have hβ : Ql ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have fHf (y : ℝ) (hy : |y| ≤ 1) : β y = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have hh := abs_le.mp hy
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (by linarith : 0 ≤ y + 1)]
  have dos (y : ℝ) (hy : 2 ≤ |y|) : β y = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [sq_abs y, mul_nonneg (sub_nonneg.mpr hy) (by positivity : 0 ≤ |y| + 2)]
  have hβK : HasCompactSupport β := by
    apply HasCompactSupport.intro (isCompact_Icc : Qi (Icc (-2 : ℝ) 2))
    intro y hy
    apply dos
    by_contra hn
    exact hy (abs_le.mp (lt_of_not_ge hn).le)
  obtain ⟨C, hC⟩ := (hβK.fderiv ℝ).exists_bound_of_continuous
    (hβ.continuous_fderiv (by simp))
  let B := max C 0 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right C 0]
  have hDb (y : ℝ) : ‖fderiv ℝ β y‖ ≤ B :=
    (hC y).trans (by dsimp [B]; linarith [le_max_left C 0])
  let tol := 1 / (4 * (1 + 2 * B))
  have bgT : 0 < tol := by dsimp [tol]; positivity
  have adlx : (1 + 2 * B) * tol = 1 / 4 := by dsimp [tol]; field_simp
  obtain ⟨δ, hδ, hδε, cQ⟩ :=
    adlv F hF hK hfix nQ hε aa9 bgT
  let χ : ℝ × ℝ → ℝ := fun x => β (δ⁻¹ • x.2)
  have hχ : Ql ℝ ∞ χ := hβ.comp (contDiff_snd.const_smul δ⁻¹)
  have awy (x : ℝ × ℝ) (hx : |x.2| ≤ δ) : χ x = 1 := by
    apply fHf
    change |δ⁻¹ * x.2| ≤ 1
    rw [abs_mul, abs_inv, abs_of_pos hδ, ← div_eq_inv_mul]
    exact (div_le_one hδ).mpr hx
  have bsI (x : ℝ × ℝ) (hx : 2 * δ ≤ |x.2|) : χ x = 0 := by
    apply dos
    change 2 ≤ |δ⁻¹ * x.2|
    rw [abs_mul, abs_inv, abs_of_pos hδ, ← div_eq_inv_mul]
    exact (le_div_iff₀ hδ).mpr hx
  have c7Y (x : ℝ × ℝ) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hDχ (x : ℝ × ℝ) : ‖fderiv ℝ χ x‖ ≤ B / δ := by
    have hd := (hβ.differentiable (by simp) (δ⁻¹ • x.2)).hasFDerivAt.comp x
      ((hasFDerivAt_snd : Jc (Prod.snd : ℝ × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) x).const_smul δ⁻¹)
    change Jc χ ((fderiv ℝ β (δ⁻¹ • x.2)).comp
      (δ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x at hd
    rw [hd.fderiv]
    calc
      _ ≤ ‖fderiv ℝ β (δ⁻¹ • x.2)‖ * ‖δ⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (δ⁻¹ * 1) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
        exact mul_le_mul (hDb _) (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (inv_nonneg.mpr hδ.le))
          (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)) hB.le
      _ = B / δ := by rw [mul_one, div_eq_mul_inv]
  let G : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun p => p.2 + χ p.2 • (F p - p.2)
  have hG : Ql ℝ ∞ G :=
    contDiff_snd.add ((hχ.comp contDiff_snd).smul (hF.sub contDiff_snd))
  have hdiff (z : ℝ) : Differentiable ℝ (fun x => F (z, x)) :=
    (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hdist (z : ℝ) (x : ℝ × ℝ) (hx : |x.2| ≤ 2 * δ) :
      ‖F (z, x) - x‖ ≤ tol * (2 * δ) := by
    let S : Set (ℝ × ℝ) := univ ×ˢ Icc (-2 * δ) (2 * δ)
    have hS : Convex ℝ S := convex_univ.prod (convex_Icc _ _)
    have hzero : (x.1, (0 : ℝ)) ∈ S := ⟨mem_univ _, by constructor <;> linarith⟩
    have hxS : x ∈ S := ⟨mem_univ _, by simpa using abs_le.mp hx⟩
    have hm := hS.norm_image_sub_le_of_norm_fderiv_le'
      (fun y _ => hdiff z y)
      (fun y hy => cQ z y.1 y.2 (abs_le.mpr (by simpa using hy.2))) hzero hxS
    have heq : F (z, x) - F (z, (x.1, 0)) -
        ContinuousLinearMap.id ℝ (ℝ × ℝ) (x - (x.1, 0)) = F (z, x) - x := by
      rw [mJ, ContinuousLinearMap.id_apply]
      abel
    rw [heq] at hm
    have hn : ‖x - (x.1, 0)‖ = |x.2| := by
      rcases x with ⟨u, y⟩
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hn] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hx bgT.le)
  have lZ (z : ℝ) (x : ℝ × ℝ) :
      ‖fderiv ℝ (fun y => G (z, y)) x - ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤
        (1 / 2 : ℝ≥0) := by
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    by_cases hx : |x.2| ≤ 2 * δ
    · have ha := mul_le_mul (c7Y x) (cQ z x.1 x.2 hx) (norm_nonneg _) zero_le_one
      have hb := mul_le_mul (hDχ x) (hdist z x hx) (norm_nonneg _) (div_nonneg hB.le hδ.le)
      have hcancel : B / δ * (tol * (2 * δ)) = 2 * B * tol := by field_simp
      calc
        _ ≤ ‖χ x‖ * ‖fderiv ℝ (fun y => F (z, y)) x -
              ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ + ‖fderiv ℝ χ x‖ * ‖F (z, x) - x‖ :=
          Poincare.Analysis.Calculus.nrX
            (hχ.differentiable (by simp) x) (hdiff z x)
        _ ≤ 1 * tol + B / δ * (tol * (2 * δ)) := add_le_add ha hb
        _ = (1 + 2 * B) * tol := by rw [hcancel]; ring
        _ = 1 / 4 := adlx
        _ ≤ 1 / 2 := by norm_num
    · have heq : (fun y => G (z, y)) =ᶠ[𝓝 x] id := by
        have hn : ∀ᶠ y : ℝ × ℝ in 𝓝 x, 2 * δ < |y.2| :=
          (isOpen_lt continuous_const continuous_snd.abs).mem_nhds (lt_of_not_ge hx)
        filter_upwards [hn] with y hy
        simp only [G, bsI y hy.le, zero_smul, add_zero, id_eq]
      rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num
  obtain ⟨D, hD, hDs, hDi⟩ := rUr
    G hG (by norm_num : (1 / 2 : ℝ≥0) < 1) lZ
  refine ⟨δ, hδ, D, hDs, hDi, ?_, ?_, ?_⟩
  · intro z x hx
    rw [hD]
    simp only [G, awy x hx, one_smul, add_sub_cancel]
  · intro z hz x
    rw [hD]
    by_cases hx : |x.2| ≤ 2 * δ
    · simp only [G, aa9 z hz x (hx.trans_lt hδε), sub_self, smul_zero, add_zero]
    · simp only [G, bsI x (lt_of_not_ge hx).le, zero_smul, add_zero]
  · intro z x hx
    have hf : D z x = x := by
      rw [hD]
      simp only [G, hfix z x hx, sub_self, smul_zero, add_zero]
    refine ⟨hf, ?_⟩
    have hi := congrArg (D z).symm hf
    simpa only [(D z).symm_apply_apply] using hi.symm
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set Function Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
theorem nrG
    (C : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ))
    {a b c d R : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hR : 0 < R)
    (hC : Ql ℝ ∞ C)
    (hinj : ∀ z ∈ Icc a b ×ˢ Icc c d,
      Injective (fun u : ℝ => C (z, u)))
    (hreg : ∀ z ∈ Icc a b ×ˢ Icc c d, ∀ u : ℝ,
      fderiv ℝ (fun v : ℝ => C (z, v)) u 1 ≠ 0)
    (htail : ∀ z u, R ≤ |u| → C (z, u) = (u, 0)) :
    ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧
      ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
        ∃ T : Qd
          (((ℝ × ℝ) × (ℝ × ℝ))) (((ℝ × ℝ) × (ℝ × ℝ))),
          T.source =
              (Ioo (a - m) (b + m) ×ˢ Ioo (c - m) (d + m)) ×ˢ
                {q : ℝ × ℝ | |q.2| < w} ∧
          (∀ p, T p =
            (p.1, C (p.1, p.2.1) + p.2.2 •
              (-((fderiv ℝ (fun v : ℝ => C (p.1, v)) p.2.1) 1).2,
                 ((fderiv ℝ (fun v : ℝ => C (p.1, v)) p.2.1) 1).1))) ∧
          Qs ℝ ∞ T T.source ∧
          Qs ℝ ∞ T.symm T.target ∧
          (∀ z ∈ Ioo (a - m) (b + m) ×ˢ Ioo (c - m) (d + m),
            ∀ u y, |y| < w → R + 1 ≤ |u| →
              T (z, (u, y)) = (z, (u, y))) := by
  let V : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) :=
    fun p => fderiv ℝ (fun v : ℝ => C (p.1, v)) p.2 1
  let N : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) :=
    fun p => (- (V p).2, (V p).1)
  let Xi : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p => (p.1, C (p.1, p.2.1) + p.2.2 • N (p.1, p.2.1))
  have hV : Ql ℝ ∞ V := by
    have hunc : Ql ℝ ∞
        (Function.uncurry (fun p : (ℝ × ℝ) × ℝ => fun u => C (p.1, u))) :=
      hC.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact hunc.fderiv_apply (n := ∞) contDiff_snd contDiff_const (by simp)
  have hN : Ql ℝ ∞ N := by
    simpa only [N] using hV.snd.neg.prodMk hV.fst
  have hXi : Ql ℝ ∞ Xi := by
    have harg : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) => (p.1, p.2.1)) :=
      contDiff_fst.prodMk contDiff_snd.fst
    have adkf : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) => C (p.1, p.2.1)) := hC.comp harg
    have adkg : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) => N (p.1, p.2.1)) := hN.comp harg
    have ju : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) => p.2.2) := contDiff_snd.snd
    have hsp : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) => p.2.2 • N (p.1, p.2.1)) :=
      ju.smul adkg
    have kJ : Ql ℝ ∞
        (fun p : ((ℝ × ℝ) × (ℝ × ℝ)) =>
          C (p.1, p.2.1) + p.2.2 • N (p.1, p.2.1)) := adkf.add hsp
    simpa only [Xi] using contDiff_fst.prodMk kJ
  have adkh (z : ℝ × ℝ) (u : ℝ) (hu : R < |u|) : V (z, u) = (1, 0) := by
    have heq : (fun v : ℝ => C (z, v)) =ᶠ[𝓝 u] (fun v : ℝ => (v, 0)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hu] with v hv
      exact htail z v hv.le
    have hder := (hasFDerivAt_prodMk_left (𝕜 := ℝ) u (0 : ℝ)).congr_of_eventuallyEq heq
    change (fderiv ℝ (fun v : ℝ => C (z, v)) u) 1 = (1, 0)
    rw [hder.fderiv]
    rfl
  have ggJ (z : ℝ × ℝ) (u y : ℝ) (hu : R < |u|) :
      Xi (z, (u, y)) = (z, (u, y)) := by
    dsimp only [Xi]
    rw [htail z u hu.le]
    simp [N, adkh z u hu]
  have agO (z : ℝ × ℝ) (hz : z ∈ Icc a b ×ˢ Icc c d) (u : ℝ) :
      Injective (fderiv ℝ Xi (z, (u, 0))) := by
    let D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (V (z, u)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N (z, u))
    have hCz : Ql ℝ ∞ (fun v : ℝ => C (z, v)) :=
      hC.comp (contDiff_const.prodMk contDiff_id)
    have hNz : Ql ℝ ∞ (fun q : ℝ × ℝ => N (z, q.1)) :=
      hN.comp (contDiff_const.prodMk contDiff_fst)
    have hsp : Jc
        (fun q : ℝ × ℝ => C (z, q.1) + q.2 • N (z, q.1)) D (u, 0) := by
      have hc0 := (hCz.differentiable (by simp) u).hasFDerivAt.comp
        (u, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ))
      have hdc : (fderiv ℝ (fun v : ℝ => C (z, v)) u).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) =
            (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (V (z, u)) := by
        apply ContinuousLinearMap.ext
        intro q
        simp [V]
      rw [hdc] at hc0
      have hn0 := hasFDerivAt_snd.smul
        (hNz.differentiable (by simp) (u, (0 : ℝ))).hasFDerivAt
      convert! hc0.add hn0 using 1
      simp [D]
    have hDi : Injective D := by
      apply (injective_iff_map_eq_zero D).mpr
      intro q hq
      have hx : q.1 * (V (z, u)).1 - q.2 * (V (z, u)).2 = 0 := by
        simpa [D, N, sub_eq_add_neg] using congrArg Prod.fst hq
      have hy : q.1 * (V (z, u)).2 + q.2 * (V (z, u)).1 = 0 := by
        simpa [D, N] using congrArg Prod.snd hq
      have hv : (V (z, u)).1 ^ 2 + (V (z, u)).2 ^ 2 ≠ 0 := by
        intro heq
        have h1 : (V (z, u)).1 = 0 := by nlinarith [sq_nonneg (V (z, u)).2]
        have h2 : (V (z, u)).2 = 0 := by nlinarith [sq_nonneg (V (z, u)).1]
        exact hreg z hz u (Prod.ext h1 h2)
      have hq1 : q.1 = 0 := (mul_eq_zero.mp (show
          q.1 * ((V (z, u)).1 ^ 2 + (V (z, u)).2 ^ 2) = 0 by
        linear_combination (V (z, u)).1 * hx + (V (z, u)).2 * hy)).resolve_right hv
      have hq2 : q.2 = 0 := (mul_eq_zero.mp (show
          q.2 * ((V (z, u)).1 ^ 2 + (V (z, u)).2 ^ 2) = 0 by
        linear_combination -(V (z, u)).2 * hx + (V (z, u)).1 * hy)).resolve_right hv
      exact Prod.ext hq1 hq2
    let L := fderiv ℝ Xi (z, (u, 0))
    have hL : Jc Xi L (z, (u, 0)) :=
      (hXi.differentiable (by simp) (z, (u, 0))).hasFDerivAt
    have fO : (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp L =
        ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ) :=
      hL.fst.unique hasFDerivAt_fst
    have hright : L.comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)) =
        (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).prod D :=
      (hL.comp (u, (0 : ℝ)) (hasFDerivAt_prodMk_right z (u, (0 : ℝ)))).unique
        ((hasFDerivAt_const z (u, (0 : ℝ))).prodMk hsp)
    apply (injective_iff_map_eq_zero L).mpr
    intro q hq
    have hz0 : q.1 = 0 := by
      have he := congrArg (fun F : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) => F q) fO
      simpa [hq] using he.symm
    have hq0 : q = (0, q.2) := Prod.ext hz0 rfl
    have hD0 : D q.2 = 0 := by
      have he := congrArg (fun F : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) => F q.2) hright
      have he2 := congrArg Prod.snd he
      simpa [← hq0, hq] using he2.symm
    exact Prod.ext hz0 (hDi (hD0.trans D.map_zero.symm))
  have hlocal (p : (ℝ × ℝ) × (ℝ × ℝ)) (hi : Injective (fderiv ℝ Xi p)) :
      ∃ l : Qd ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)),
        p ∈ l.source ∧ (∀ q, l q = Xi q) ∧ ContDiffAt ℝ ∞ l.symm (Xi p) := by
    let D := fderiv ℝ Xi p
    let e : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (LinearEquiv.ofBijective D.toLinearMap
        ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
    have hd : Jc Xi (e : _ →L[ℝ] _) p :=
      (hXi.differentiable (by simp) p).hasFDerivAt
    let l := hXi.contDiffAt.toOpenPartialHomeomorph Xi hd (by simp)
    exact ⟨l, hXi.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
      fun _ => rfl, hXi.contDiffAt.to_localInverse hd (by simp)⟩
  let P1 := Icc (a - 1) (b + 1) ×ˢ Icc (c - 1) (d + 1)
  let L1 := Icc (-(R + 1)) (R + 1)
  have adki : Qh (fun p : (ℝ × ℝ) × ℝ =>
      |(C p).1| + |(N p).1|) := hC.continuous.fst.abs.add hN.continuous.fst.abs
  have adkj : Qi (P1 ×ˢ L1) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨B, hB⟩ := adkj.bddAbove_image adki.continuousOn
  let M := max (R + 1) (B + 1) + 1
  have hRM : R + 1 < M := by
    dsimp [M]
    linarith [le_max_left (R + 1) (B + 1)]
  have hBM : B < M := by
    dsimp [M]
    linarith [le_max_right (R + 1) (B + 1)]
  have hM : 0 < M := by linarith
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Icc a b ×ˢ Icc c d) ×ˢ (Icc (-M) M ×ˢ {0})
  have hKcompact : Qi K :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_singleton)
  have hKinj : InjOn Xi K := by
    rintro ⟨z, u, y⟩ ⟨hz, hu, hy⟩ ⟨z', u', y'⟩ ⟨hz', hu', hy'⟩ he
    have hy0 : y = 0 := hy
    have hy0' : y' = 0 := hy'
    subst y
    subst y'
    have hzz : z = z' := congrArg Prod.fst he
    subst z'
    have hcc : C (z, u) = C (z, u') := by simpa [Xi] using congrArg Prod.snd he
    exact Prod.ext rfl (Prod.ext (hinj z hz hcc) rfl)
  have gQf (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ K) :
      Injective (fderiv ℝ Xi p) := by
    obtain ⟨z, u, y⟩ := p
    have hy : y = 0 := hp.2.2
    subst y
    exact agO z hp.1 u
  have ei0 (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ K) :
      ∃ W ∈ 𝓝 p, InjOn Xi W := by
    obtain ⟨l, hl, he, _⟩ := hlocal p (gQf p hp)
    refine ⟨l.source, l.open_source.mem_nhds hl, ?_⟩
    have heq : (l : _ → _) = Xi := funext he
    rw [← heq]
    exact l.injOn
  obtain ⟨W, hW, hKW, nrH⟩ := hKinj.exists_isOpen_superset hKcompact
    (fun p _ => hXi.continuous.continuousAt) ei0
  let Reg := {p : (ℝ × ℝ) × (ℝ × ℝ) | Injective (fderiv ℝ Xi p)}
  have hReg : IsOpen Reg := ContinuousLinearMap.isOpen_injective.preimage
    (hXi.continuous_fderiv (by simp))
  have hKO : K ⊆ W ∩ Reg := fun p hp => ⟨hKW hp, gQf p hp⟩
  obtain ⟨A0, B0, hA0, hB0, hKA, hIB, hAB⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) (isCompact_Icc.prod isCompact_singleton)
    (hW.inter hReg) hKO
  obtain ⟨A1, A2, hA1, hA2, hIA1, hIA2, hA12⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc hA0 hKA
  obtain ⟨L0, Y0, _, hY0, hIL0, h0Y0, hLY⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hB0 hIB
  obtain ⟨m1, hm1, adkp⟩ := f3A hab hA1 hIA1
  obtain ⟨m2, hm2, adkq⟩ := f3A hcd hA2 hIA2
  obtain ⟨w0, hw0, i6a⟩ := f3A (a := 0) (b := 0) le_rfl hY0
    (by simpa only [Icc_self] using h0Y0)
  let m := min 1 (min m1 m2)
  let w := min 1 w0
  have hm : 0 < m := lt_min (by norm_num) (lt_min hm1 hm2)
  have eCe : m ≤ 1 := min_le_left _ _
  have hmm1 : m ≤ m1 := (min_le_right _ _).trans (min_le_left _ _)
  have hmm2 : m ≤ m2 := (min_le_right _ _).trans (min_le_right _ _)
  have hw : 0 < w := lt_min (by norm_num) hw0
  have hwle : w ≤ 1 := min_le_left _ _
  have zF1 : w ≤ w0 := min_le_right _ _
  let P := Ioo (a - m) (b + m) ×ˢ Ioo (c - m) (d + m)
  let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := P ×ˢ {q | |q.2| < w}
  have hPO (z : ℝ × ℝ) (hz : z ∈ P) : z ∈ A0 := hA12 ⟨
    adkp ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    adkq ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hPP1 (z : ℝ × ℝ) (hz : z ∈ P) : z ∈ P1 :=
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have lP (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ U) (hpu : |p.2.1| ≤ M) :
      p ∈ W ∩ Reg := by
    have hpy := abs_lt.mp (show |p.2.2| < w from hp.2)
    exact hAB ⟨hPO p.1 hp.1, hLY ⟨hIL0 (abs_le.mp hpu),
      i6a ⟨by linarith [hpy.1], by linarith [hpy.2]⟩⟩⟩
  have f4b (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ U) (hpu : |p.2.1| ≤ M) :
      |(Xi p).2.1| ≤ M := by
    by_cases rT8 : R < |p.2.1|
    · simpa only [ggJ p.1 p.2.1 p.2.2 rT8] using hpu
    · have rT9 : |p.2.1| ≤ R := le_of_not_gt rT8
      have hpp : (p.1, p.2.1) ∈ P1 ×ˢ L1 := ⟨hPP1 p.1 hp.1,
        ⟨by linarith [(abs_le.mp rT9).1], by linarith [(abs_le.mp rT9).2]⟩⟩
      have hbb : |(C (p.1, p.2.1)).1| + |(N (p.1, p.2.1)).1| ≤ B :=
        hB ⟨(p.1, p.2.1), hpp, rfl⟩
      have hyy : |p.2.2| ≤ 1 := hp.2.le.trans hwle
      calc
        |(Xi p).2.1| = |(C (p.1, p.2.1)).1 + p.2.2 * (N (p.1, p.2.1)).1| := rfl
        _ ≤ |(C (p.1, p.2.1)).1| + |p.2.2| * |(N (p.1, p.2.1)).1| :=
          (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ |(C (p.1, p.2.1)).1| + |(N (p.1, p.2.1)).1| :=
          add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hyy)
        _ ≤ B := hbb
        _ ≤ M := hBM.le
  have hU : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).prod
    (isOpen_lt continuous_snd.abs continuous_const)
  have moS : InjOn Xi U := by
    intro p hp q hq he
    by_cases hpu : |p.2.1| ≤ M
    · by_cases hqu : |q.2.1| ≤ M
      · exact nrH (lP p hp hpu).1 (lP q hq hqu).1 he
      · have hqt : R < |q.2.1| := by linarith [lt_of_not_ge hqu]
        have hqeq := ggJ q.1 q.2.1 q.2.2 hqt
        have heq := congrArg (fun r : (ℝ × ℝ) × (ℝ × ℝ) => |r.2.1|) he
        rw [hqeq] at heq
        exact False.elim (hqu (heq ▸ f4b p hp hpu))
    · by_cases hqu : |q.2.1| ≤ M
      · have hpt : R < |p.2.1| := by linarith [lt_of_not_ge hpu]
        have a5m := ggJ p.1 p.2.1 p.2.2 hpt
        have heq := congrArg (fun r : (ℝ × ℝ) × (ℝ × ℝ) => |r.2.1|) he
        rw [a5m] at heq
        exact False.elim (hpu (heq.symm ▸ f4b q hq hqu))
      · have hpt : R < |p.2.1| := by linarith [lt_of_not_ge hpu]
        have hqt : R < |q.2.1| := by linarith [lt_of_not_ge hqu]
        rw [ggJ p.1 p.2.1 p.2.2 hpt, ggJ q.1 q.2.1 q.2.2 hqt] at he
        exact he
  have adks (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ U) :
      ∃ l : Qd ((ℝ × ℝ) × (ℝ × ℝ)) ((ℝ × ℝ) × (ℝ × ℝ)),
        p ∈ l.source ∧ (∀ q, l q = Xi q) ∧ ContDiffAt ℝ ∞ l.symm (Xi p) := by
    apply hlocal p
    by_cases hpu : |p.2.1| ≤ M
    · exact (lP p hp hpu).2
    · have hpt : R < |p.2.1| := by linarith [lt_of_not_ge hpu]
      have a5m : Xi =ᶠ[𝓝 p] id := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd.fst.abs).mem_nhds hpt]
          with q hq
        exact ggJ q.1 q.2.1 q.2.2 hq
      rw [a5m.fderiv_eq, fderiv_id]
      exact injective_id
  obtain ⟨T, hs, hT, hTi⟩ := qsX
    Xi U hU hXi.continuous.continuousOn moS adks
  refine ⟨m, hm, eCe, w, hw, hwle, T, hs, hT, ?_, hTi, ?_⟩
  · have heq : (T : _ → _) = Xi := funext hT
    rw [heq]
    exact hXi.contDiffOn
  · intro z hz u y hy hu
    rw [hT]
    exact ggJ z u y (by linarith)
end PoincareMT.M25.abJ
end
section
open Set Filter Metric
open scoped ContDiff NNReal Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qe ℝ E]
variable [FiniteDimensional ℝ E]
variable (f : E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L)
theorem adqX (hf : Ql ℝ ∞ f) (x : E) :
    ∃ (U : Set E) (d : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < d ∧
      Qs ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2)
        (U ×ˢ Ioo (-d) d) := by
  let fc : C(E, E) := ⟨f, hf.continuous⟩
  obtain ⟨α, U, d, hU, hx, hd, hα, hα0, adru⟩ :=
    PoincareMT.Proofs.M09.mlu fc hf x
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := by constructor <;> linarith
  have heq (y : E) (hy : y ∈ U) :
      EqOn (bxa f hK hL y) (fun t => α (y, t)) (Ioo (-d) d) := by
    apply ODE_solution_unique_of_mem_Ioo
      (v := fun _ : ℝ => f) (s := fun _ => univ)
      (fun _ _ => hK.lipschitzOnWith) hzero
    · exact fun t _ => ⟨ggS f hK hL y t, mem_univ _⟩
    · exact fun t ht => ⟨adru y hy t ht, mem_univ _⟩
    · rw [fzU, hα0 y hy]
  exact ⟨U, d, hU, hx, hd, hα.congr (fun p hp => heq p.1 hp.1 hp.2)⟩
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E F M : Type*} [Qb E] [Qe ℝ E]
variable [Qb F] [Qe ℝ F]
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable [Qc M] [Qm E M] [Qn 𝓘(ℝ, E) ∞ M]
theorem rV6 (f : M → F) {U : Set M}
    (hU : IsOpen U) (hf : Qg 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U)
    (x : M) (hx : x ∈ U)
    (hb : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)) :
    ∃ e : Qd M F, x ∈ e.source ∧ e.source ⊆ U ∧
      EqOn e f e.source ∧ Qg 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ e.symm e.target := by
  let c := chartAt E x
  let W : Set E := c.target ∩ c.symm ⁻¹' U
  let g : E → F := fun v => f (c.symm v)
  have hxc : x ∈ c.source := mem_chart_source E x
  have hW : IsOpen W := c.continuousOn_symm.isOpen_inter_preimage c.open_target hU
  have hcx : c x ∈ W := by
    refine ⟨c.map_source hxc, ?_⟩
    change c.symm (c x) ∈ U
    rwa [c.left_inv hxc]
  have hcs : Qg 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hg : Qs ℝ ∞ g W :=
    (hf.comp (hcs.mono inter_subset_left) (fun v hv => hv.2)).contDiffOn
  have rV7 := (mdifferentiable_chart (I := 𝓘(ℝ, E)) x).symm
  have hfd : Qj 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (c x)) := by
    rw [c.left_inv hxc]
    exact (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let d : E →L[ℝ] F :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (c x))).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c x))
  have hgd : Jc g d (c x) :=
    (hfd.hasMFDerivAt.comp (c x)
      (rV7.mdifferentiableAt hcx.1).hasMFDerivAt).hasFDerivAt
  have hderiv : fderiv ℝ g (c x) = d := HasFDerivAt.fderiv hgd
  have hgb : Function.Bijective (fderiv ℝ g (c x)) := by
    rw [hderiv]
    exact (show Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (c.symm (c x))) by
      rw [c.left_inv hxc]
      exact hb).comp (rV7.mfderiv_bijective hcx.1)
  obtain ⟨e0, hx0, h0W, he0, hi0, _⟩ :=
    PoincareMT.Proofs.M09.ijc g W hW hg (c x) hcx hgb
  let e := c.trans e0
  refine ⟨e, ⟨hxc, hx0⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hu := (h0W hy.2).2
    change c.symm (c y) ∈ U at hu
    simpa only [c.left_inv hy.1] using hu
  · intro y hy
    change e0 (c y) = f y
    rw [he0]
    exact congrArg f (c.left_inv hy.1)
  · exact hcs.comp (hi0.contMDiffOn.mono (fun y hy => hy.1)) (fun y hy => hy.2)
variable (f : M → F) {U : Set M} (hU : IsOpen U)
variable (hf : Qg 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f U)
variable (hb : ∀ x ∈ U, Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x))
include hU hf hb
theorem adrv {T : Set M} (hT : IsOpen T) (hTU : T ⊆ U) :
    IsOpen (f '' T) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨e, hxe, _, he, _⟩ :=
    rV6 f hU hf x (hTU hx) (hb x (hTU hx))
  have hopen : IsOpen (e '' (e.source ∩ T)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hT) inter_subset_left
  have aIa : f x ∈ e '' (e.source ∩ T) := ⟨x, ⟨hxe, hx⟩, he hxe⟩
  apply mem_of_superset (hopen.mem_nhds aIa)
  rintro z ⟨v, hv, rfl⟩
  exact ⟨v, hv.2, (he hv.1).symm⟩
theorem adrw : IsOpenMap (U.domRestrict f) := by
  intro T hT
  have hopen : IsOpen (Subtype.val '' T : Set M) :=
    hU.isOpenEmbedding_subtypeVal.isOpenMap T hT
  have hsub : (Subtype.val '' T : Set M) ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  rw [domRestrict_eq, image_comp]
  exact adrv f hU hf hb hopen hsub
variable [Nonempty M] (hi : InjOn f U)
noncomputable def g1C : Qd M F :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv f U)
    hf.continuousOn (adrw f hU hf hb) hU
@[simp] theorem afC2 (x : M) :
    g1C f hU hf hb hi x = f x := rfl
@[simp] theorem afC3 : (g1C f hU hf hb hi).source = U := rfl
@[simp] theorem afC4 :
    (g1C f hU hf hb hi).target = f '' U := rfl
theorem adqH :
    Qg 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (g1C f hU hf hb hi).symm (f '' U) := by
  let e := g1C f hU hf hb hi
  intro y hy
  have hx : e.symm y ∈ U := e.map_target hy
  obtain ⟨l, hxl, hlU, hlf, hls⟩ :=
    rV6 f hU hf (e.symm y) hx (hb _ hx)
  have hly : y ∈ l.target := by
    have e2Y : l (e.symm y) = y := (hlf hxl).trans (e.right_inv hy)
    exact e2Y ▸ l.map_source hxl
  have hagree : e.symm =ᶠ[𝓝 y] l.symm := by
    filter_upwards [(e.open_target.inter l.open_target).mem_nhds ⟨hy, hly⟩] with z hz
    apply hi (e.map_target hz.1) (hlU (l.map_target hz.2))
    exact (e.right_inv hz.1).trans ((hlf (l.map_target hz.2)).symm.trans (l.right_inv hz.2)).symm
  exact ((hls.contMDiffAt (l.open_target.mem_nhds hly)).congr_of_eventuallyEq
    hagree).contMDiffWithinAt
end PoincareMT.M25.abJ
end
section
open Set Metric Filter Function
open scoped ContDiff Manifold Topology NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qe ℝ E]
variable [FiniteDimensional ℝ E]
theorem adnP {U : Set E} (hU : IsOpen U)
    (h0 : (0 : E) ∈ U) {g : E → E} (hg : Qs ℝ ∞ g U)
    (hg0 : g 0 = 0) (hd0 : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : E) (2 * r) ⊆ U ∧
      ∃ P : E → E, Ql ℝ ∞ P ∧
        (∀ x ∈ closedBall (0 : E) r, P x = g x) ∧
        (∀ x, x ∉ closedBall (0 : E) (2 * r) → P x = x) ∧
        (∀ x, ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ)) := by
  let b : ContDiffBump (0 : E) := default
  have hb : Ql ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨B₀, hB₀⟩ := b.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    (hb.continuous_fderiv (by simp)).continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hDb (x : E) : ‖fderiv ℝ (b : E → ℝ) x‖ ≤ B := by
    by_cases hx : x ∈ tsupport (b : E → ℝ)
    · exact (hB₀ x hx).trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]
      exact hB
  let ε : ℝ := 1 / (4 * (1 + 2 * B))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have cyd : (1 + 2 * B) * ε = 1 / 4 := by dsimp [ε]; field_simp
  have hc : Ja (fun x => ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖)
      (0 : E) :=
    (((hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds h0)).sub continuousAt_const).norm
  have cQ : ∀ᶠ x in 𝓝 (0 : E),
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ < ε :=
    hc (Iio_mem_nhds (by simpa only [hd0, sub_self, norm_zero] using hε))
  obtain ⟨R, hR, aJ4⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hU.mem_nhds h0) cQ)
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have h2r : 2 * r = R := by dsimp [r]; ring
  have hball : closedBall (0 : E) (2 * r) ⊆ U := by
    rw [h2r]
    exact fun _ hx => (aJ4 hx).1
  have hdg (x : E) (hx : x ∈ closedBall (0 : E) (2 * r)) :
      ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    rw [h2r] at hx
    exact (aJ4 hx).2.le
  let χ : E → ℝ := fun x => b (r⁻¹ • x)
  have hχ : Ql ℝ ∞ χ := hb.comp (contDiff_id.const_smul r⁻¹)
  have e9v : tsupport χ ⊆ closedBall (0 : E) (2 * r) := by
    apply closure_minimal ?_ isClosed_closedBall
    intro x hx
    have hbx : r⁻¹ • x ∈ ball (0 : E) 2 := by
      change r⁻¹ • x ∈ ball (0 : E) b.rOut
      rw [← b.support_eq]
      exact hx
    have hn : ‖x‖ / r < 2 := by
      simpa only [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr hr.le), ← div_eq_inv_mul] using hbx
    rw [mem_closedBall_zero_iff]
    exact ((div_lt_iff₀ hr).mp hn).le
  have awy (x : E) (hx : x ∈ closedBall (0 : E) r) : χ x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff]
    change ‖r⁻¹ • x‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← div_eq_inv_mul]
    exact (div_le_one hr).mpr (mem_closedBall_zero_iff.mp hx)
  have c7Y (x : E) : ‖χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg b.nonneg]
    exact b.le_one
  have hDχ (x : E) : ‖fderiv ℝ χ x‖ ≤ B / r := by
    have hd := (hb.differentiable (by simp) (r⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul r⁻¹)
    change Jc χ ((fderiv ℝ (b : E → ℝ) (r⁻¹ • x)).comp
      (r⁻¹ • ContinuousLinearMap.id ℝ E)) x at hd
    rw [hd.fderiv]
    calc
      ‖(fderiv ℝ (b : E → ℝ) (r⁻¹ • x)).comp
          (r⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤
          ‖fderiv ℝ (b : E → ℝ) (r⁻¹ • x)‖ *
            ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (r⁻¹ * 1) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact mul_le_mul (hDb _) (mul_le_mul_of_nonneg_left
          ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le))
          (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)) hB
      _ = B / r := by rw [mul_one, div_eq_mul_inv]
  let P : E → E := fun x => x + χ x • (g x - x)
  have hP : Ql ℝ ∞ P :=
    Poincare.Analysis.Calculus.adnQ hU hχ
      (e9v.trans hball) hg
  have hbound (x : E) :
      ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ) := by
    by_cases hx : x ∈ tsupport χ
    · have apn := e9v hx
      have hdiff : ∀ y ∈ closedBall (0 : E) (2 * r), Jd ℝ g y :=
        fun y hy => (hg.contDiffAt (hU.mem_nhds (hball hy))).differentiableAt (by simp)
      have hdist : ‖g x - x‖ ≤ ε * (2 * r) := by
        have hm := (convex_closedBall (0 : E) (2 * r)).norm_image_sub_le_of_norm_fderiv_le'
          hdiff hdg (mem_closedBall_self (by positivity)) apn
        have hm' : ‖g x - x‖ ≤ ε * ‖x‖ := by
          simpa only [hg0, sub_zero, ContinuousLinearMap.id_apply] using hm
        exact hm'.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp apn) hε.le)
      have ha := mul_le_mul (c7Y x) (hdg x apn) (norm_nonneg _) zero_le_one
      have hb' := mul_le_mul (hDχ x) hdist (norm_nonneg _) (div_nonneg hB hr.le)
      have hcancel : B / r * (ε * (2 * r)) = 2 * B * ε := by field_simp
      calc
        ‖fderiv ℝ P x - ContinuousLinearMap.id ℝ E‖ ≤
            ‖χ x‖ * ‖fderiv ℝ g x - ContinuousLinearMap.id ℝ E‖ +
              ‖fderiv ℝ χ x‖ * ‖g x - x‖ :=
          Poincare.Analysis.Calculus.nrX
            (hχ.differentiable (by simp) x) (hdiff x apn)
        _ ≤ 1 * ε + B / r * (ε * (2 * r)) := add_le_add ha hb'
        _ = (1 + 2 * B) * ε := by rw [hcancel]; ring
        _ = 1 / 4 := cyd
        _ ≤ 1 / 2 := by norm_num
    · have heq : P =ᶠ[𝓝 x] id := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp only [Pi.zero_apply] at hy
        simp only [P, hy, zero_smul, add_zero, id_eq]
      rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num
  refine ⟨r, hr, hball, P, hP, ?_, ?_, hbound⟩
  · intro x hx
    simp only [P, awy x hx, one_smul, add_sub_cancel]
  · intro x hx
    have hz : χ x = 0 := notMem_support.mp (fun hs => hx (e9v (subset_tsupport χ hs)))
    simp only [P, hz, zero_smul, add_zero]
theorem adnL {U : Set E} (hU : IsOpen U) (h0 : (0 : E) ∈ U)
    {g : E → E} (hg : Qs ℝ ∞ g U) (hg0 : g 0 = 0)
    (hd0 : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ E) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : E) (2 * r) ⊆ U ∧
      ∃ D : ℝ → E ≃ₘ[ℝ] E,
        Ql ℝ ∞ (fun p : ℝ × E => D p.1 p.2) ∧
        Ql ℝ ∞ (fun p : ℝ × E => (D p.1).symm p.2) ∧
        (∀ t, t ≤ 0 → ∀ x, D t x = x) ∧
        (∀ t, 1 ≤ t → ∀ x ∈ closedBall (0 : E) r, D t x = g x) ∧
        (∀ t x, x ∉ closedBall (0 : E) (2 * r) → D t x = x ∧ (D t).symm x = x) ∧
        (∀ t, D t 0 = 0) := by
  obtain ⟨r, hr, hball, P, hP, hPg, ba3, hPb⟩ :=
    adnP hU h0 hg hg0 hd0
  let F : ℝ × E → E := fun p => p.2 + Real.smoothTransition p.1 • (P p.2 - p.2)
  have hF : Ql ℝ ∞ F := contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
      ((hP.comp contDiff_snd).sub contDiff_snd))
  have lZ (t : ℝ) (x : E) :
      ‖fderiv ℝ (fun y => F (t, y)) x - ContinuousLinearMap.id ℝ E‖ ≤ (1 / 2 : ℝ≥0) := by
    have hd := (hasFDerivAt_id x).add
      (((hP.differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_id x)).const_smul
        (Real.smoothTransition t))
    change Jc (fun y => F (t, y))
      (ContinuousLinearMap.id ℝ E + Real.smoothTransition t •
        (fderiv ℝ P x - ContinuousLinearMap.id ℝ E)) x at hd
    rw [hd.fderiv, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (Real.smoothTransition.nonneg t)]
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t)
      (norm_nonneg _)).trans (by simpa only [one_mul] using hPb x)
  obtain ⟨D, hD, hDs, hDi⟩ := rUr
    F hF (by norm_num : (1 / 2 : ℝ≥0) < 1) lZ
  refine ⟨r, hr, hball, D, hDs, hDi, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    rw [hD]
    simp only [F, Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero]
  · intro t ht x hx
    rw [hD]
    simp only [F, Real.smoothTransition.one_of_one_le ht, one_smul, add_sub_cancel, hPg x hx]
  · intro t x hx
    have heq : D t x = x := by
      rw [hD]
      simp only [F, ba3 x hx, sub_self, smul_zero, add_zero]
    refine ⟨heq, ?_⟩
    have hi := congrArg (D t).symm heq
    simpa only [(D t).symm_apply_apply] using hi.symm
  · intro t
    rw [hD]
    simp only [F, hPg 0 (mem_closedBall_self hr.le), hg0, sub_self, smul_zero, add_zero]
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.aOB
theorem jD9
    (h : e8 → ℝ)
    (hh : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (hzero : ∀ q : aZ, h (q, 0) = 0)
    (hpos : ∀ q : aZ, 0 < deriv (fun t : ℝ => h (q, t)) 0) :
    ∃ (r : ℝ) (D : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ (∀ p : e8, (D p).1 = p.1) ∧
      (∀ q : aZ, D (q, 0) = (q, 0)) ∧
      (∀ q : aZ, StrictMono (fun t : ℝ => (D (q, t)).2)) ∧
      (∀ p : e8, (D p).2 ≤ 0 ↔ p.2 ≤ 0) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → D (q, t) = (q, h (q, t)) := by
  obtain ⟨r, D, hr, hfst, hagree⟩ := ntk h hh hpos
  have hfix (q : aZ) : D (q, 0) = (q, 0) := by
    rw [hagree q 0 (by simpa using hr), hzero q]
  have hmono (q : aZ) : StrictMono (fun t : ℝ => (D (q, t)).2) := by
    have hc : Qh (fun t : ℝ => (D (q, t)).2) :=
      continuous_snd.comp (D.continuous.comp (continuous_const.prodMk continuous_id))
    have hi : Function.Injective (fun t : ℝ => (D (q, t)).2) := by
      intro s t hst
      have hd : D (q, s) = D (q, t) :=
        Prod.ext ((hfst (q, s)).trans (hfst (q, t)).symm) hst
      exact congrArg Prod.snd (D.injective hd)
    rcases hc.strictMono_of_inj hi with hm | hm
    · exact hm
    · have heq : (fun t : ℝ => (D (q, t)).2) =ᶠ[𝓝 0] fun t => h (q, t) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (by simpa using hr : |(0 : ℝ)| < r)] with t ht
        exact congrArg Prod.snd (hagree q t ht)
      have hd : deriv (fun t : ℝ => (D (q, t)).2) 0 =
          deriv (fun t : ℝ => h (q, t)) 0 := heq.deriv_eq
      exact False.elim (not_lt_of_ge (hd ▸ hm.antitone.deriv_nonpos) (hpos q))
  refine ⟨r, D, hr, hfst, hfix, hmono, ?_, hagree⟩
  intro p
  have h := (hmono p.1).le_iff_le (a := p.2) (b := 0)
  rw [hfix] at h
  exact h
end PoincareMT.aOB
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
theorem z1a (h : e8 → ℝ)
    (hh : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h)
    (hne : ∀ q : aZ, deriv (fun t : ℝ => h (q, t)) 0 ≠ 0) :
    ∃ (r : ℝ) (F : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ))
        ((𝓡 2).prod 𝓘(ℝ, ℝ)) e8 e8 ∞),
      0 < r ∧ (∀ p : e8, (F p).1 = p.1) ∧
      ∀ (q : aZ) (t : ℝ), |t| < r → F (q, t) = (q, h (q, t)) := by
  let α : aZ → ℝ := fun q => deriv (fun t : ℝ => h (q, t)) 0
  have hα : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ α := by
    intro q
    have hd := hh.contMDiffAt.mfderiv (fun q t => h (q, t)) (fun _ => (0 : ℝ))
      (contMDiffAt_const (x := q)) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    rw [inTangentCoordinates_model_space] at hd
    have hv := hd.clm_apply (contMDiffAt_const (c := (1 : ℝ)))
    simpa only [mfderiv_eq_fderiv, fderiv_eq_deriv_mul, mul_one, α] using hv
  have hrank : 1 < Module.rank ℝ (Qa ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere hrank (0 : Qa ℝ (Fin 3)) zero_le_one)
  by_cases hp : ∀ q, 0 < α q
  · exact ntk h hh hp
  push Not at hp
  obtain ⟨p, hp⟩ := hp
  have hn (q : aZ) : α q < 0 := by
    by_contra hq
    obtain ⟨w, hw⟩ := intermediate_value_univ p q hα.continuous
      (show (0 : ℝ) ∈ Icc (α p) (α q) from ⟨hp, le_of_not_gt hq⟩)
    exact hne w hw
  have ime : Qk ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p => -h p) :=
    hh.neg
  have eBZ (q : aZ) : 0 < deriv (fun t : ℝ => -h (q, t)) 0 := by
    have hd := (((hh.comp ((contMDiff_const (c := q)).prodMk contMDiff_id)).contDiff.differentiable
      (by simp)) 0).hasDerivAt.neg.deriv
    change deriv (fun t : ℝ => -h (q, t)) 0 = -α q at hd
    rw [hd]
    exact neg_pos.mpr (hn q)
  obtain ⟨r, K, hr, dRS, hK⟩ := ntk _ ime eBZ
  let R : Qo ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ :=
    { toEquiv :=
        { toFun := fun p => (p.1, -p.2)
          invFun := fun p => (p.1, -p.2)
          left_inv := by intro p; simp
          right_inv := by intro p; simp }
      contMDiff_toFun := contMDiff_fst.prodMk contMDiff_snd.neg
      contMDiff_invFun := contMDiff_fst.prodMk contMDiff_snd.neg }
  refine ⟨r, K.trans R, hr, dRS, ?_⟩
  intro q t ht
  change R (K (q, t)) = (q, h (q, t))
  rw [hK q t ht]
  change (q, -(-h (q, t))) = (q, h (q, t))
  rw [neg_neg]
end PoincareMT.aOB
end
section
open Set Metric
namespace Homeomorph
variable {E : Type*} [Qb E] [Qe Real E]
  [Je E] [Nontrivial E]
omit [Je E] [Nontrivial E] in
private theorem qtD (F : E ≃ₜ E) :
    interior (F '' closedBall (0 : E) 1) = F '' ball (0 : E) 1 := by
  rw [← F.image_interior, interior_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0)]
omit [Je E] [Nontrivial E] in
private theorem mtf (F : E ≃ₜ E) :
    frontier (F '' closedBall (0 : E) 1) = F '' sphere (0 : E) 1 := by
  rw [← F.image_frontier, frontier_closedBall (0 : E) (by norm_num : (1 : Real) ≠ 0)]
omit [Nontrivial E] in
theorem zHM (F : E ≃ₜ E) (hdim : 1 < Module.rank Real E) :
    IsConnected (F '' ball (0 : E) 1)ᶜ := by
  have hconn := F.toOpenPartialHomeomorph.moQ hdim
    (by intro x _; exact mem_univ x)
  have hcl : closure (F '' closedBall (0 : E) 1)ᶜ = (F '' ball (0 : E) 1)ᶜ := by
    rw [closure_compl, qtD]
  rw [← hcl]
  exact hconn.closure
theorem iIa
    (F G : E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    (fq : G '' sphere (0 : E) 1 ⊆ F '' ball (0 : E) 1) :
    G '' closedBall (0 : E) 1 ⊆ F '' ball (0 : E) 1 := by
  have dWa : Qi (F '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image F.continuous
  have iIB : Qi (G '' closedBall (0 : E) 1) :=
    (isCompact_closedBall 0 1).image G.continuous
  have aFo : ¬ Bornology.IsBounded (F '' ball (0 : E) 1)ᶜ := by
    intro hbound
    apply NormedSpace.unbounded_univ Real E
    have hinner := dWa.isBounded.subset (image_mono ball_subset_closedBall)
    simpa only [union_compl_self] using hinner.union hbound
  have nZ : ((F '' ball (0 : E) 1)ᶜ ∩ (G '' closedBall (0 : E) 1)ᶜ).Nonempty := by
    by_contra hn
    apply aFo
    apply iIB.isBounded.subset
    intro x hx
    by_contra hxG
    exact hn ⟨x, hx, hxG⟩
  have hsub : (F '' ball (0 : E) 1)ᶜ ⊆ (G '' closedBall (0 : E) 1)ᶜ := by
    apply Poincare.Topology.c3I
      iIB.isClosed.isOpen_compl
      (F.zHM hdim).isPreconnected
      ?_ nZ
    rw [frontier_compl, mtf]
    exact disjoint_left.mpr (fun x hx hxG => hx (fq hxG))
  intro x hxG
  by_contra hxF
  exact hsub hxF hxG
omit [Nontrivial E] in
private theorem qtE
    (F G : E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    (hdisjoint : Disjoint (F '' sphere (0 : E) 1) (G '' sphere (0 : E) 1)) :
    G '' sphere (0 : E) 1 ⊆ F '' ball (0 : E) 1 ∨
      G '' sphere (0 : E) 1 ⊆ (F '' closedBall (0 : E) 1)ᶜ := by
  have hK : IsClosed (F '' closedBall (0 : E) 1) :=
    ((isCompact_closedBall 0 1).image F.continuous).isClosed
  have hconn : IsPreconnected (G '' sphere (0 : E) 1) :=
    ((isConnected_sphere hdim 0 zero_le_one).image G G.continuous.continuousOn).isPreconnected
  apply hconn.subset_or_subset (F.isOpenMap _ isOpen_ball) hK.isOpen_compl
  · exact disjoint_left.mpr fun x hx hx' => hx' ((image_mono ball_subset_closedBall) hx)
  · intro x hx
    by_cases hxF : x ∈ F '' ball (0 : E) 1
    · exact Or.inl hxF
    · right
      intro hxK
      have cW : x ∈ frontier (F '' closedBall (0 : E) 1) := by
        rw [hK.frontier_eq, qtD]
        exact ⟨hxK, hxF⟩
      rw [mtf] at cW
      exact disjoint_left.mp hdisjoint cW hx
theorem f26
    (F G : E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    (hdisjoint : Disjoint (F '' sphere (0 : E) 1) (G '' sphere (0 : E) 1)) :
    Disjoint (F '' closedBall (0 : E) 1) (G '' closedBall (0 : E) 1) ∨
      F '' closedBall (0 : E) 1 ⊆ G '' ball (0 : E) 1 ∨
      G '' closedBall (0 : E) 1 ⊆ F '' ball (0 : E) 1 := by
  rcases qtE F G hdim hdisjoint with aWl | anQ
  · exact Or.inr (Or.inr (F.iIa G hdim aWl))
  rcases qtE G F hdim hdisjoint.symm with aL7 | ayo
  · exact Or.inr (Or.inl (G.iIa F hdim aL7))
  left
  have hK : IsClosed (F '' closedBall (0 : E) 1) :=
    ((isCompact_closedBall 0 1).image F.continuous).isClosed
  have hsub : G '' closedBall (0 : E) 1 ⊆ (F '' closedBall (0 : E) 1)ᶜ := by
    apply Poincare.Topology.c3I hK.isOpen_compl
      ((isConnected_closedBall zero_le_one).image G G.continuous.continuousOn).isPreconnected
    · rw [frontier_compl, mtf]
      exact disjoint_left.mpr (fun x hx hxF => ayo hxF hx)
    · obtain ⟨x, hx⟩ := ((isConnected_sphere hdim (0 : E) zero_le_one).image
        G G.continuous.continuousOn).nonempty
      exact ⟨x, (image_mono sphere_subset_closedBall) hx, anQ hx⟩
  exact disjoint_left.mpr fun x hxF hxG => hsub hxG hxF
end Homeomorph
namespace Poincare.Manifold.kG
variable {E : Type*} [Qb E] [Qe Real E]
  [Je E] [Nontrivial E]
theorem zHN
    {ι : Type*} (F : ι -> E ≃ₜ E) (hdim : 1 < Module.rank Real E)
    {s : Set ι} (hs : s.Finite) (hne : s.Nonempty)
    (hdisjoint : s.Pairwise fun i j =>
      Disjoint (F i '' sphere (0 : E) 1) (F j '' sphere (0 : E) 1)) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i ->
      Disjoint (F i '' closedBall (0 : E) 1) (F j '' sphere (0 : E) 1) := by
  obtain ⟨i, hi, hmin⟩ := Set.Finite.exists_minimalFor
    (fun i => F i '' closedBall (0 : E) 1) s hs hne
  refine ⟨i, hi, ?_⟩
  intro j hj hji
  rcases (F i).f26 (F j) hdim
      (hdisjoint hi hj hji.symm) with hsep | hij | hji'
  · exact hsep.mono_right (image_mono sphere_subset_closedBall)
  · apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨y, hy, rfl⟩ := hij hxi
    obtain ⟨z, hz, heq⟩ := hxj
    have hzy : z = y := (F j).injective heq
    subst z
    exact (ne_of_lt (mem_ball_zero_iff.mp hy)) (mem_sphere_zero_iff_norm.mp hz)
  · have ano := hmin hj (hji'.trans (image_mono ball_subset_closedBall))
    obtain ⟨x, hx⟩ := ((isConnected_sphere hdim (0 : E) zero_le_one).image
      (F i) (F i).continuous.continuousOn).nonempty
    have aJB := hji' (ano ((image_mono sphere_subset_closedBall) hx))
    obtain ⟨y, hy, rfl⟩ := aJB
    obtain ⟨z, hz, heq⟩ := hx
    have hzy : z = y := (F i).injective heq
    subst z
    exact ((ne_of_lt (mem_ball_zero_iff.mp hy)) (mem_sphere_zero_iff_norm.mp hz)).elim
end Poincare.Manifold.kG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
open PoincareMT
theorem qtf {f : Real → S1}
    (hf : Qk 𝓘(Real, Real) (𝓡 1) ∞ f)
    {L : Real → Real} (hL : Qh L)
    (hlift : ∀ t, asV (L t) = f t) : Ql Real ∞ L := by
  rw [contDiff_iff_contDiffAt]
  intro t
  let H := g53 (L t)
  have hs : Qt 𝓘(Real, Real) 𝓘(Real, Real) ∞
      (fun s => H.localInverse (f s)) t := by
    have h := H.localInverse_contMDiffAt
    rw [hlift t] at h
    exact h.comp t (hf t)
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hL.continuousAt
    (H.localInverse.open_target.mem_nhds H.localInverse_mem_target)] with s hs
  rw [← hlift s]
  exact (H.localInverse_left_inv hs).symm
theorem zGM
    (q : Qo (𝓡 1) (𝓡 1) S1 S1 ∞) :
    ∃ L : Real ≃ₘ[Real] Real, ∀ t,
      asV (L t) = q (asV t) := by
  obtain ⟨b, hb⟩ := eSq (q (asV 0))
  obtain ⟨L, ⟨hL0, hL⟩, _⟩ := c17.existsUnique_continuousMap_lifts
    ⟨fun t => q (asV t), q.continuous.comp cvV.continuous⟩
    0 b hb
  have hLt (t : Real) : asV (L t) = q (asV t) := congrFun hL t
  have hb' : asV 0 = q.symm (asV (L 0)) := by rw [hLt]; simp
  obtain ⟨K, ⟨hK0, hK⟩, _⟩ := c17.existsUnique_continuousMap_lifts
    ⟨fun t => q.symm (asV t),
      q.symm.continuous.comp cvV.continuous⟩ (L 0) 0 hb'
  have hKt (t : Real) : asV (K t) = q.symm (asV t) := congrFun hK t
  have hKL : (fun t => K (L t)) = id :=
    c17.eq_of_comp_eq (K.continuous.comp L.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) 0 hK0
  have hLK : (fun t => L (K t)) = id :=
    c17.eq_of_comp_eq (L.continuous.comp K.continuous)
      continuous_id (by ext t; simp [hKt, hLt]) (L 0) (by simp [hK0])
  let D : Real ≃ₘ[Real] Real := {
    toFun := L
    invFun := K
    left_inv := congrFun hKL
    right_inv := congrFun hLK
    contMDiff_toFun := (qtf
      (q.contMDiff.comp cvV) L.continuous hLt).contMDiff
    contMDiff_invFun := (qtf
      (q.symm.contMDiff.comp cvV) K.continuous hKt).contMDiff }
  exact ⟨D, hLt⟩
theorem j62 {L : Real → Real}
    (hL : Qh L) (hm : StrictMono L)
    (p8 : ∀ t, asV (L (t + 1)) = asV (L t))
    (hinj : ∀ s t, asV (L s) = asV (L t) →
      asV s = asV t) :
    ∀ t, L (t + 1) = L t + 1 := by
  intro t
  obtain ⟨n, hn⟩ := dG2.mp (p8 t)
  have hnpos : (0 : Real) < n := by linarith [hm (show t < t + 1 by linarith)]
  have hn1 : (1 : Real) ≤ n := by
    exact_mod_cast (show (1 : Int) ≤ n by exact Int.add_one_le_iff.mpr (by exact_mod_cast hnpos))
  have nW : L t + 1 ≤ L (t + 1) := by linarith
  apply le_antisymm _ nW
  by_contra h
  have tW : L t + 1 < L (t + 1) := lt_of_not_ge h
  obtain ⟨u, hu, hLu⟩ := intermediate_value_Ioo
    (show t ≤ t + 1 by linarith) hL.continuousOn
    (show L t + 1 ∈ Ioo (L t) (L (t + 1)) from ⟨by linarith, tW⟩)
  have zGR : asV u = asV t := hinj u t (by
    rw [hLu, iIw])
  obtain ⟨k, hk⟩ := dG2.mp zGR
  have hk0 : (0 : Real) < k := by linarith [hu.1]
  have hk1 : (k : Real) < 1 := by linarith [hu.2]
  have : (0 : Int) < k := by exact_mod_cast hk0
  have : (k : Int) < 1 := by exact_mod_cast hk1
  omega
theorem qo3 (L : Real ≃ₘ[Real] Real) (t : Real) :
    deriv L t ≠ 0 := by
  have hd := ((L.symm.contDiff.differentiable (by simp)) (L t)).hasDerivAt.comp t
    ((L.contDiff.differentiable (by simp)) t).hasDerivAt
  have he : (fun s => L.symm (L s)) = (fun s : Real => s) := by ext s; simp
  change Qu (fun s => L.symm (L s)) _ t at hd
  rw [he] at hd
  have hv := hd.unique (hasDerivAt_id t)
  intro hz
  simp [hz] at hv
end Poincare.Manifold.kG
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
theorem j68
    {f : S2 -> E3} (hf : Qk (𝓡 2) (𝓡 3) ∞ f)
    (v : E3) (p : S2) (u : Qf (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real v (f q)) p u =
      inner Real v (mfderiv (𝓡 2) (𝓡 3) f p u) := by
  have h := mfderiv_comp p
    (((innerSL Real v).contMDiff (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))
    ((hf p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h
  exact congrArg (fun A : Qf (𝓡 2) p →L[Real] Real => A u) h
private theorem zIo (v w : S2) {c : Real}
    (hc : (v : E3) = c • (w : E3)) : v = w ∨ v = -w := by
  have hn := congrArg norm hc
  have cxY : |c| = 1 := by simpa only [norm_eq_of_mem_sphere, norm_smul,
    Real.norm_eq_abs, mul_one] using hn.symm
  rcases le_total 0 c with hpos | hneg
  · have heq : c = 1 := by simpa only [abs_of_nonneg hpos] using cxY
    left
    apply Subtype.ext
    simpa only [heq, one_smul] using hc
  · have heq : c = -1 := by rw [abs_of_nonpos hneg] at cxY; linarith
    right
    apply Subtype.ext
    change (v : E3) = -(w : E3)
    simpa only [heq, neg_one_smul] using hc
theorem qtO
    {f : S2 -> E3} (hf : Qk (𝓡 2) (𝓡 3) ∞ f)
    (N : S2 -> S2)
    (hN : ∀ (p : S2) (w : E3),
      (∀ u, inner Real w (mfderiv (𝓡 2) (𝓡 3) f p u) = 0) ↔
        ∃ c : Real, w = c • (N p : E3))
    (v p : S2) :
    mfderiv (𝓡 2) 𝓘(Real, Real) (fun q => inner Real (v : E3) (f q)) p = 0 ↔
      N p = v ∨ N p = -v := by
  have hzero : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (v : E3) (f q)) p = 0 ↔
      ∀ u, inner Real (v : E3) (mfderiv (𝓡 2) (𝓡 3) f p u) = 0 := by
    constructor
    · intro h u
      rw [← j68 hf, h]
      rfl
    · intro h
      ext u
      exact (j68 hf v p u).trans (h u)
  rw [hzero, hN p v]
  constructor
  · rintro ⟨c, hc⟩
    rcases zIo v (N p) hc with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, neg_neg])
  · rintro (h | h)
    · exact ⟨1, by rw [h, one_smul]⟩
    · exact ⟨-1, by rw [h]; simp⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem qyc (q : S2) {t : Real} (ht : 0 < t) :
    bYp (t • (q : E3)) = q := by
  apply Subtype.ext
  rw [gOU (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere q)),
    norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_eq_of_mem_sphere q, mul_one,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
def iJd (m : Qd E2 S2)
    (hm : Qg (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qg (𝓡 2) (𝓡 2) ∞ m.symm m.target) :
    PartialDiffeomorph 𝓘(Real, E2 × Real) (𝓡 3) (E2 × Real) E3 ∞ where
  toFun z := (1 + z.2) • (m z.1 : E3)
  invFun z := (m.symm (bYp z), ‖z‖ - 1)
  source := m.source ×ˢ Ioi (-1)
  target := {z | z ≠ 0 ∧ bYp z ∈ m.target}
  map_source' := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hpos : 0 < 1 + t := by change -1 < t at ht; linarith
    refine ⟨smul_ne_zero hpos.ne' (ne_zero_of_mem_unit_sphere (m y)), ?_⟩
    rw [qyc (m y) hpos]
    exact m.map_source hy
  map_target' := by
    intro z hz
    refine ⟨m.map_target hz.2, ?_⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz.1
    change -1 < ‖z‖ - 1
    linarith
  left_inv' := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    have hpos : 0 < 1 + t := by change -1 < t at ht; linarith
    apply Prod.ext
    · change m.symm (bYp ((1 + t) • (m y : E3))) = y
      rw [qyc (m y) hpos, m.left_inv hy]
    · change ‖(1 + t) • (m y : E3)‖ - 1 = t
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, norm_eq_of_mem_sphere (m y), mul_one]
      ring
  right_inv' := by
    intro z hz
    change (1 + (‖z‖ - 1)) • (m (m.symm (bYp z)) : E3) = z
    rw [m.right_inv hz.2, gOU hz.1]
    rw [show 1 + (‖z‖ - 1) = ‖z‖ by ring, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz.1), one_smul]
  open_source := m.open_source.prod isOpen_Ioi
  open_target := by
    have hp : Qp bYp ({0}ᶜ : Set E3) :=
      fun z hz => (iJe hz).continuousAt.continuousWithinAt
    change IsOpen (({0}ᶜ : Set E3) ∩ bYp ⁻¹' m.target)
    exact hp.isOpen_inter_preimage isClosed_singleton.isOpen_compl m.open_target
  contMDiffOn_toFun := by
    have hmc : Qs Real ∞ (fun y => (m y : E3)) m.source :=
      (contMDiff_coe_sphere.comp_contMDiffOn hm).contDiffOn
    exact ((contDiffOn_const.add contDiffOn_snd).smul
      (hmc.comp contDiffOn_fst (fun z hz => hz.1))).contMDiffOn
  contMDiffOn_invFun := by
    intro z hz
    have hp := iJe hz.1
    have hms := (hmi (bYp z) hz.2).contMDiffAt (m.open_target.mem_nhds hz.2)
    exact ((hms.comp z hp).contDiffAt.prodMk
      ((contDiffAt_norm Real hz.1).sub (contDiffAt_const (c := (1 : Real))))).contMDiffAt.contMDiffWithinAt
@[simp] theorem afvG (m : OpenPartialHomeomorph E2 S2)
    (hm : Qg (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qg (𝓡 2) (𝓡 2) ∞ m.symm m.target) :
    (iJd m hm hmi).source = m.source ×ˢ Ioi (-1) := rfl
@[simp] theorem afvH (m : OpenPartialHomeomorph E2 S2)
    (hm : Qg (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qg (𝓡 2) (𝓡 2) ∞ m.symm m.target) :
    (iJd m hm hmi).target = {z | z ≠ 0 ∧ bYp z ∈ m.target} := rfl
@[simp] theorem afvI (m : OpenPartialHomeomorph E2 S2)
    (hm : Qg (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qg (𝓡 2) (𝓡 2) ∞ m.symm m.target) (z : E2 × Real) :
    iJd m hm hmi z = (1 + z.2) • (m z.1 : E3) := rfl
@[simp] theorem afvJ (m : OpenPartialHomeomorph E2 S2)
    (hm : Qg (𝓡 2) (𝓡 2) ∞ m m.source)
    (hmi : Qg (𝓡 2) (𝓡 2) ∞ m.symm m.target) (z : E3) :
    (iJd m hm hmi).symm z = (m.symm (bYp z), ‖z‖ - 1) := rfl
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
theorem zMw
    (Φ : Real → Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (h0 : ∀ z x, Φ 0 z x = x)
    (hΦ : Ql Real ∞ (fun q : Real × Real × E2 => Φ q.1 q.2.1 q.2.2))
    (hΦinv : Ql Real ∞ (fun q : Real × Real × E2 => (Φ q.1 q.2.1).symm q.2.2))
    {K : Set E2} (hsupp : ∀ t z x, x ∉ K → Φ t z x = x)
    (χ : Real → Real) (hχ : Ql Real ∞ χ) :
    ∃ H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, H y = toE3 (Φ (χ (y 2)) (y 2) (toE2 y)) (y 2)) ∧
      (∀ y, H.symm y = toE3 ((Φ (χ (y 2)) (y 2)).symm (toE2 y)) (y 2)) ∧
      (∀ y, (H y) 2 = y 2) ∧
      (∀ (S : Set E2) (c : Real), H '' slice S c = slice (Φ (χ c) c '' S) c) ∧
      (∀ y, toE2 y ∉ K → H y = y) ∧
      (∀ y, χ (y 2) = 0 → H y = y) := by
  obtain ⟨H, hH, hHi, hh, hs⟩ := j6j (fun z => Φ (χ z) z)
    (hΦ.comp ((hχ.comp contDiff_fst).prodMk contDiff_id))
    (hΦinv.comp ((hχ.comp contDiff_fst).prodMk contDiff_id))
  have jU (y : E3) : toE3 (toE2 y) (y 2) = y := by
    ext i
    fin_cases i <;> rfl
  refine ⟨H, hH, hHi, hh, hs, ?_, ?_⟩
  · intro y hy
    rw [hH, hsupp _ _ _ hy, jU]
  · intro y hy
    rw [hH, hy, h0, jU]
theorem zMQ
    (Φ : Real → Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) {I : Set Real} (L : Real → Set E2)
    (H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ (S : Set E2) (c : Real), H '' slice S c =
      slice (Φ (χ c) c '' S) c) :
    H '' (⋃ c ∈ I, slice (L c) c) =
      ⋃ c ∈ I, slice (Φ (χ c) c '' L c) c := by
  exact zMP (fun c => Φ (χ c) c) id L H hH
theorem zMR
    (Φ : Real → Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) {I : Set Real} (L : Real → Set E2)
    (H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ (S : Set E2) (c : Real), H '' slice S c =
      slice (Φ (χ c) c '' S) c)
    (hχ : ∀ c ∈ I, χ c = 1) :
    H '' (⋃ c ∈ I, slice (L c) c) =
      ⋃ c ∈ I, slice (Φ 1 c '' L c) c := by
  rw [zMQ Φ χ L H hH]
  apply iUnion_congr
  intro c
  apply iUnion_congr
  intro hc
  rw [hχ c hc]
theorem qwd
    (Φ : Real → Real → Qo (𝓡 2) (𝓡 2) E2 E2 ∞)
    (χ : Real → Real) {I : Set Real} (L M : Real → Set E2)
    (H : Qo (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hH : ∀ (S : Set E2) (c : Real), H '' slice S c =
      slice (Φ (χ c) c '' S) c)
    (hχ : ∀ c ∈ I, χ c = 1)
    (hmatch : ∀ c ∈ I, Φ 1 c '' L c = M c) :
    H '' (⋃ c ∈ I, slice (L c) c) = ⋃ c ∈ I, slice (M c) c := by
  rw [zMR Φ χ L H hH hχ]
  apply iUnion_congr
  intro c
  apply iUnion_congr
  intro hc
  rw [hmatch c hc]
end Poincare.Manifold.kG.Saddle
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
def ciw (z : Real) : Real :=
  (1 - z^2) * (2*z - 1)^2 - (9 / 100) * z^2
theorem zJ1 :
    ∃ z : Real, (3 / 5 : Real) < z ∧ z < 5 / 8 ∧
      Real.sqrt (1 - z^2) * (2*z - 1) = (3 / 10) * z := by
  have hcont : Continuous ciw := by unfold ciw; fun_prop
  have hlo : ciw (3 / 5) < 0 := by norm_num [ciw]
  have hhi : 0 < ciw (5 / 8) := by norm_num [ciw]
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc
    (by norm_num : (3 / 5 : Real) ≤ 5 / 8) hcont.continuousOn ⟨hlo.le, hhi.le⟩
  have hl : (3 / 5 : Real) < z := lt_of_le_of_ne hz.1 (by
    intro he
    rw [← he] at hzero
    linarith)
  have hu : z < (5 / 8 : Real) := lt_of_le_of_ne hz.2 (by
    intro he
    rw [he] at hzero
    linarith)
  have hrad : 0 ≤ 1 - z^2 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hsq : (Real.sqrt (1 - z^2) * (2*z - 1))^2 = ((3 / 10) * z)^2 := by
    rw [mul_pow, hs]
    dsimp [ciw] at hzero
    nlinarith
  refine ⟨z, hl, hu, (sq_eq_sq₀ ?_ ?_).mp hsq⟩
  · exact mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  · positivity
private theorem zJ2 : (5 / 8 : Real) < bt6 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 19)
  have hn := Real.sqrt_nonneg (19 : Real)
  have hbound : (17 / 4 : Real) < Real.sqrt 19 := by nlinarith
  dsimp [bt6]
  linarith
theorem quN :
    ∃ p : S2,
      (3 / 5 : Real) < (p : E3) 2 ∧ (p : E3) 2 < 5 / 8 ∧
      (p : E3) 0 < 0 ∧ (p : E3) 1 = 0 ∧
      mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 ∧ 1 < height p := by
  obtain ⟨z, hl, hu, aqb⟩ := zJ1
  have hrad : 0 < 1 - z^2 := by nlinarith
  let x := -Real.sqrt (1 - z^2)
  have hx : x < 0 := neg_neg_of_pos (Real.sqrt_pos.mpr hrad)
  have hxz : x^2 + z^2 = 1 := by
    dsimp [x]
    rw [neg_sq, Real.sq_sqrt hrad.le]
    ring
  have hrel : x * (2*z - 1) + (3 / 10) * z = 0 := by
    dsimp [x]
    nlinarith [aqb]
  let p : S2 := ⟨vector x 0 z, by
    rw [mem_sphere_zero_iff_norm]
    have hn := EuclideanSpace.norm_sq_eq (vector x 0 z)
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hn
    nlinarith [norm_nonneg (vector x 0 z)]⟩
  have hp0 : (p : E3) 0 = x := by simp [p]
  have hp1 : (p : E3) 1 = 0 := by simp [p]
  have hp2 : (p : E3) 2 = z := by simp [p]
  have zJ3 : mfderiv (𝓡 2) 𝓘(Real, Real) height p = 0 := by
    apply (iIO p).mpr
    intro w hw
    have hinner : inner Real (p : E3) w = x*w 0 + z*w 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_three, hp0, hp1, hp2, mul_comm]
    rw [hinner] at hw
    rw [hp0, hp1]
    have heq : z * (w 2 + 2*x*w 0 + 2*0*w 1 + (3 / 10)*w 0) = 0 := by
      nlinarith [mul_eq_zero.mpr (Or.inl hrel :
        x * (2*z - 1) + (3 / 10) * z = 0 ∨ w 0 = 0)]
    exact (mul_eq_zero.mp heq).resolve_left (by linarith)
  have hneg : bjH z < 0 := by
    apply lt_of_not_ge
    intro hn
    rcases (ee8 z).mp hn with hn | hn
    · linarith [hn.2]
    · linarith [hn.1, zJ2]
  have hab : bUA z < 0 := by
    unfold bUA
    exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hax : bUA z < x := by
    have hs : x^2 < (bUA z)^2 := by
      dsimp [bjH] at hneg
      nlinarith
    nlinarith
  have ju : 1 < height p := by
    rw [bga, hp0, hp1, hp2]
    dsimp [bUA] at hax
    nlinarith
  exact ⟨p, by simpa [hp2] using hl, by simpa [hp2] using hu,
    hp0 ▸ hx, hp1, zJ3, ju⟩
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private def cDq (a b : Real) (p : S1) : Real :=
  (a + b) / 2 + (b - a) / 2 * (p : E2) 0
private theorem gOC {a b : Real} (hab : a < b) (p : S1) :
    cDq a b p ∈ Icc a b := by
  have hn : ((p : E2) 0)^2 + ((p : E2) 1)^2 = 1 := by
    rw [← bBd]
    simp
  have hx : -1 ≤ (p : E2) 0 ∧ (p : E2) 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ((p : E2) 1)]
  dsimp [cDq]
  constructor <;> nlinarith [hx.1, hx.2]
private def bYo (a b : Real) (H : Real → Real) (p : S1) : E2 :=
  bUA (cDq a b p) • EuclideanSpace.single 0 1 +
    ((b - a) / 2 * (p : E2) 1 * Real.sqrt (H (cDq a b p))) •
      EuclideanSpace.single 1 1
private theorem mtV (a b : Real) (H : Real → Real) (p : S1) :
    bYo a b H p 0 = bUA (cDq a b p) := by simp [bYo]
private theorem mtW (a b : Real) (H : Real → Real) (p : S1) :
    bYo a b H p 1 = (b - a) / 2 * (p : E2) 1 *
      Real.sqrt (H (cDq a b p)) := by simp [bYo]
private theorem quT {a b : Real} (hab : a < b) {H : Real → Real}
    (hH : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z) (p : S1) :
    (bYo a b H p 1)^2 = bjH (cDq a b p) := by
  have hn : ((p : E2) 0)^2 + ((p : E2) 1)^2 = 1 := by
    rw [← bBd]
    simp
  have hroot := Real.sq_sqrt (hH _ (gOC hab p)).le
  rw [mtW, mul_pow, hroot, xg]
  have hc : ((b - a) / 2 * (p : E2) 1)^2 =
      (cDq a b p - a) * (b - cDq a b p) := by
    dsimp [cDq]
    nlinarith [sq_nonneg ((b - a) / 2)]
  rw [hc]
private theorem j7l {a b : Real} (hab : a < b) {H : Real → Real}
    (hH : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z) (p : S1) :
    a68 (bYo a b H p) = cDq a b p := by
  dsimp [a68]
  rw [mtV, quT hab hH xg]
  dsimp [bjH, bUA]
  ring
private theorem zKb {a b : Real} (hab : a < b) {H : Real → Real}
    (hH : Ql Real ∞ H) (hpos : ∀ z ∈ Icc a b, 0 < H z) :
    Qk (𝓡 1) (𝓡 2) ∞ (bYo a b H) := by
  have hz : Qk (𝓡 1) 𝓘(Real, Real) ∞ (cDq a b) :=
    contMDiff_const.add (contMDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contMDiff.comp
        (contMDiff_coe_sphere (n := 1))))
  have hy : Qk (𝓡 1) 𝓘(Real, Real) ∞ (fun p : S1 => (p : E2) 1) :=
    (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contMDiff.comp
      (contMDiff_coe_sphere (n := 1))
  have hs : Qk (𝓡 1) 𝓘(Real, Real) ∞
      (fun p => Real.sqrt (H (cDq a b p))) := by
    intro p
    exact (Real.contDiffAt_sqrt (hpos _ (gOC hab p)).ne').contMDiffAt.comp p
      ((hH.contMDiff.comp hz) p)
  exact (((by unfold bUA; fun_prop : ContDiff Real ∞ bUA).contMDiff.comp hz).smul
    contMDiff_const).add (((contMDiff_const.mul hy).mul hs).smul contMDiff_const)
private def dfg (a b : Real) (H : Real → Real) (q : E2) : E2 :=
  ((a68 q - (a + b) / 2) / ((b - a) / 2)) • EuclideanSpace.single 0 1 +
    (q 1 / (((b - a) / 2) * Real.sqrt (H (a68 q)))) • EuclideanSpace.single 1 1
private theorem zKc (a b : Real) (H : Real → Real) (q : E2) :
    dfg a b H q 0 = (a68 q - (a + b) / 2) / ((b - a) / 2) := by
  simp [dfg]
private theorem quU (a b : Real) (H : Real → Real) (q : E2) :
    dfg a b H q 1 = q 1 / (((b - a) / 2) * Real.sqrt (H (a68 q))) := by
  simp [dfg]
private theorem mtX {a b : Real} (hab : a < b) {H : Real → Real}
    (hpos : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z) (p : S1) :
    dfg a b H (bYo a b H p) = (p : E2) := by
  have hd : (b - a) / 2 ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hs : Real.sqrt (H (cDq a b p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (hpos _ (gOC hab p))).ne'
  ext i
  fin_cases i
  · simp [dfg, j7l hab hpos xg, cDq, hd]
  · change dfg a b H (bYo a b H p) 1 = (p : E2) 1
    rw [quU, j7l hab hpos xg, mtW]
    field_simp [hba]
private theorem zKd {a b : Real} (hab : a < b) {H : Real → Real}
    (hH : Ql Real ∞ H) (q : E2) (hq : 0 < H (a68 q)) :
    ContDiffAt Real ∞ (dfg a b H) q := by
  have hz : ContDiff Real ∞ a68 := by unfold a68; fun_prop
  have hs : ContDiffAt Real ∞ (fun q => Real.sqrt (H (a68 q))) q :=
    (Real.contDiffAt_sqrt hq.ne').comp q ((hH.comp hz).contDiffAt)
  have hd : (b - a) / 2 ≠ 0 := by linarith
  have hden : ((b - a) / 2) * Real.sqrt (H (a68 q)) ≠ 0 :=
    mul_ne_zero hd (Real.sqrt_pos.mpr hq).ne'
  exact ((((hz.contDiffAt.sub contDiffAt_const).div_const _).smul contDiffAt_const).add
    ((((EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff.contDiffAt).div
      (contDiffAt_const.mul hs) hden).smul contDiffAt_const))
private theorem quV {a b : Real} (hab : a < b) {H : Real → Real}
    (hH : Ql Real ∞ H) (hpos : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (bYo a b H) := by
  have hγ := zKb hab hH hpos
  have heq : dfg a b H ∘ bYo a b H = (Subtype.val : S1 → E2) :=
    funext (mtX hab hpos xg)
  have hinj : Injective (bYo a b H) := by
    intro p q hpq
    apply Subtype.val_injective
    rw [← mtX hab hpos xg p,
      ← mtX hab hpos xg q, hpq]
  apply Poincare.Geometry.Manifold.bj0 hγ hinj
  intro p
  have hi := zKd hab hH (bYo a b H p)
    (by rw [j7l hab hpos xg]; exact hpos _ (gOC hab p))
  have hd : (mfderiv (𝓡 2) (𝓡 2) (dfg a b H) (bYo a b H p)).comp
      (mfderiv (𝓡 1) (𝓡 2) (bYo a b H) p) =
      mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) p := by
    rw [← mfderiv_comp p (hi.differentiableAt (by simp)).mdifferentiableAt
      (hγ.mdifferentiable (by simp) p), heq]
  have hc : Injective ((mfderiv (𝓡 2) (𝓡 2) (dfg a b H) (bYo a b H p)).comp
      (mfderiv (𝓡 1) (𝓡 2) (bYo a b H) p)) := by
    rw [hd]
    convert! injective_mvfderiv_subtypeVal_sphere p
  intro u v huv
  apply hc
  change (mfderiv (𝓡 2) (𝓡 2) (dfg a b H) (bYo a b H p))
      ((mfderiv (𝓡 1) (𝓡 2) (bYo a b H) p) u) = _
  rw [huv]
  rfl
private theorem quW {a b : Real} (hab : a < b) {H : Real → Real}
    (hpos : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z)
    {z σ : Real} (hz : z ∈ Icc a b) (hσ : σ^2 = 1) :
    bM4 σ z ∈ range (bYo a b H) := by
  have hr : 0 ≤ bjH z := by
    rw [xg]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2)) (hpos z hz).le
  have hs := gOD hσ hr
  have hd : (b - a) / 2 ≠ 0 := by linarith
  have hba : b - a ≠ 0 := by linarith
  have hH : Real.sqrt (H z) ≠ 0 := (Real.sqrt_pos.mpr (hpos z hz)).ne'
  have f3m := Real.sq_sqrt (hpos z hz).le
  have hyr : (bM4 σ z 1)^2 = bjH z := by
    rw [quX, mul_pow, hσ, one_mul, Real.sq_sqrt hr]
  let q := dfg a b H (bM4 σ z)
  have hqn : ‖q‖^2 = 1 := by
    rw [bBd]
    simp only [q, zKc, quU]
    rw [hs]
    field_simp [hba]
    rw [f3m, hyr, xg]
    ring
  have hq : q ∈ sphere (0 : E2) 1 := by
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg q]
  let p : S1 := ⟨q, hq⟩
  have hpz : cDq a b p = z := by
    simp [cDq, p, q, dfg, hs]
    field_simp
    ring
  refine ⟨p, ?_⟩
  ext i
  fin_cases i
  · change bYo a b H p 0 = bM4 σ z 0
    rw [mtV, hpz, iIQ]
  · change bYo a b H p 1 = bM4 σ z 1
    rw [mtW, hpz]
    simp [p, q, dfg, hs]
    field_simp [hba]
private theorem quY {a b : Real} (hab : a < b) {H : Real → Real}
    (hpos : ∀ z ∈ Icc a b, 0 < H z)
    (xg : ∀ z, bjH z = (z - a) * (b - z) * H z) :
    range (bYo a b H) = bM4 1 '' Icc a b ∪ bM4 (-1) '' Icc a b := by
  apply Subset.antisymm
  · rintro q ⟨p, rfl⟩
    have hy := quT hab hpos xg p
    have hs := j7l hab hpos xg p
    have hm : bYo a b H p ∈ deZ := by
      rw [frm, hs, bBd, mtV, hy]
      dsimp [bjH]
      ring
    rcases mtY hm with he | he
    · exact Or.inl ⟨cDq a b p, gOC hab p, by rw [← hs]; exact he.symm⟩
    · exact Or.inr ⟨cDq a b p, gOC hab p, by rw [← hs]; exact he.symm⟩
  · rintro q (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact quW hab hpos xg hz (by norm_num)
    · exact quW hab hpos xg hz (by norm_num)
private def gOE (z : Real) : Real := (100 / 9) * (bt6 - z) * (1 - z)
private def gOF (z : Real) : Real := (100 / 9) * (z - bUB) * (z - 3 / 5)
private theorem quZ (z : Real) (hz : z ∈ Icc bUB (3 / 5)) :
    0 < gOE z := by
  unfold gOE
  exact mul_pos (mul_pos (by norm_num) (by linarith [hz.2, eAe.1]))
    (by linarith [hz.2])
private theorem qu0 (z : Real) (hz : z ∈ Icc bt6 1) :
    0 < gOF z := by
  unfold gOF
  exact mul_pos (mul_pos (by norm_num) (by linarith [hz.1, eAe.1,
    f3N.2])) (by linarith [hz.1, eAe.1])
private theorem qu1 (z : Real) :
    bjH z = (z - bUB) * (3 / 5 - z) * gOE z := by
  rw [frn]
  unfold gOE
  ring
private theorem qu2 (z : Real) :
    bjH z = (z - bt6) * (1 - z) * gOF z := by
  rw [frn]
  unfold gOF
  ring
def mtZ : S1 → E2 := bYo bUB (3 / 5) gOE
def mt2 : S1 → E2 := bYo bt6 1 gOF
theorem zKe :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ mtZ :=
  quV (f3N.2.trans (by norm_num))
    (by unfold gOE; fun_prop) quZ qu1
theorem zKf :
    _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ mt2 :=
  quV eAe.2
    (by unfold gOF; fun_prop) qu0 qu2
theorem zKg : range mtZ = dr4 :=
  quY (f3N.2.trans (by norm_num)) quZ qu1
theorem zKh : range mt2 = ezE :=
  quY eAe.2 qu0 qu2
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
open Set Metric Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zEk
    {E : Type*} [Qb E] [Qe ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) {X : Type*} [Qc X] {x : X} {f g : X → ℝ}
    (hf : Ja f x) (hg : Ja g x) (hfg : f x = g x)
    (himage : ∀ᶠ y in 𝓝 x, aSl e (f y) = aSl e (g y)) :
    f =ᶠ[𝓝 x] g := by
  have hfx : f x ∈ Ioo (f x - Real.pi) (f x + Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hgx : g x ∈ Ioo (f x - Real.pi) (f x + Real.pi) := by rwa [← hfg]
  have hfn : ∀ᶠ y in 𝓝 x, f y ∈ Ioo (f x - Real.pi) (f x + Real.pi) :=
    hf (isOpen_Ioo.mem_nhds hfx)
  have hgn : ∀ᶠ y in 𝓝 x, g y ∈ Ioo (f x - Real.pi) (f x + Real.pi) :=
    hg (isOpen_Ioo.mem_nhds hgx)
  filter_upwards [hfn, hgn, himage] with y hyf hyg a0u
  exact j5v e
    (a := f x - Real.pi) (b := f x + Real.pi) (by linarith)
    ⟨hyf.1.le, hyf.2⟩ ⟨hyg.1.le, hyg.2⟩ a0u
theorem zEi
    {E : Type*} [Qb E] [Qq ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E))
    (hInv : Qs ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    (γ : ℝ → E) (z s : ℝ) (hγ : Jd ℝ γ s)
    (hmem : ((z, s), γ s) ∈ cKP e q0 T) :
    Qu (fun t => bBc e q0 T ((z, t), γ t))
      (fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (γ s) (deriv γ s)) s := by
  obtain ⟨hV, hA⟩ := f2J e q0 T hInv hx
  have hAp := hA.contDiffAt (hV.mem_nhds hmem)
  let f : ℝ → ℝ := fun t => bBc e q0 T ((z, t), γ t)
  let g : ℝ → ℝ := fun t => bBc e q0 T ((z, s), γ t)
  have hf : Ja f s := hAp.continuousAt.comp
    (f := fun t => ((z, t), γ t))
    ((continuousAt_const.prodMk continuousAt_id).prodMk hγ.continuousAt)
  have hg : Ja g s := hAp.continuousAt.comp
    (f := fun t => ((z, s), γ t))
    (continuousAt_const.prodMk hγ.continuousAt)
  have heq : f =ᶠ[𝓝 s] g := zEk e hf hg rfl
    (Eventually.of_forall (fun t =>
      (j5k e q0 T ((z, t), γ t)).trans
        (j5k e q0 T ((z, s), γ t)).symm))
  have sO : Jd ℝ
      (fun y : E => bBc e q0 T ((z, s), y)) (γ s) :=
    (hAp.comp (γ s) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  exact (sO.hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).congr_of_eventuallyEq heq
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem zwr
    {E : Type*} [Qb E] [Qq ℝ E]
    [Fact (Module.finrank ℝ E = 2)]
    (o : Orientation ℝ E (Fin 2)) (q0 : sphere (0 : E) 1)
    (c : ℝ → sphere (0 : E) 1 → E)
    (T : Qd (ℝ × E) (ℝ × E))
    {L U w : ℝ} (hw : w < 1)
    (hs : T.source = Ioo L U ×ˢ {x : E | |‖x‖ - 1| < w})
    (he : ∀ p : ℝ × E, T p = (p.1, bGF o q0 c p))
    (hfwd : Qs ℝ ∞ T T.source) (hInv : Qs ℝ ∞ T.symm T.target)
    {a b A : ℝ} (ha : L < a) (hb : b < U) (hAw : A < w)
    (g : ℝ × sphere (0 : E) 1 → ℝ)
    (hg : Qk (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ g)
    (hbound : ∀ p, |g p| < A) :
    ∃ F : ℝ → (E ≃ₘ[ℝ] E),
      Ql ℝ ∞ (fun p : ℝ × E => F p.1 p.2) ∧
      Ql ℝ ∞ (fun p : ℝ × E => (F p.1).symm p.2) ∧
      (∃ K : Set E, Qi K ∧
        ∀ z x, x ∉ K → F z x = x ∧ (F z).symm x = x) ∧
      (∀ z, HasCompactSupport (fun x => F z x - x) ∧
        HasCompactSupport (fun x => (F z).symm x - x)) ∧
      ∀ z ∈ Icc a b, ∀ q : sphere (0 : E) 1,
        F z (c z q) = c z q + g (z, q) •
          bMY o (a14 q0 c) (z, (q : E)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [Fact.out (p := Module.finrank ℝ E = 2)]
    norm_num)
  have hA : 0 < A := (abs_nonneg (g (0, q0))).trans_lt (hbound (0, q0))
  let r := (w - A) / 2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have oT : A + r < w := by
    dsimp [r]
    linarith
  obtain ⟨β, B, hB, hβ, hβ0, _, mpA, mpB⟩ := qoJ hr
  obtain ⟨H, hH, eYd, bpX, _⟩ :=
    zws q0 g hg hbound
  let ε := min (a - L) (U - b) / 2
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) (by norm_num)
  let l := a - ε
  let u := b + ε
  have hl : L < l := by
    dsimp [l, ε]
    linarith [min_le_left (a - L) (U - b)]
  have hu : u < U := by
    dsimp [u, ε]
    linarith [min_le_right (a - L) (U - b)]
  obtain ⟨τ, hτ, j5w, fqM, eaJ⟩ := fqN a b hε
  obtain ⟨n, hn⟩ := exists_nat_gt (B * A)
  have hn0 : (0 : ℝ) < n := (mul_pos hB hA).trans hn
  let d : ℝ × E → ℝ := fun p => τ p.1 * H p / n
  have hd : Ql ℝ ∞ d := ((hτ.comp contDiff_fst).mul hH).div_const _
  have cID (p : ℝ × E) : |d p| < A / n := by
    have heq : |d p| = τ p.1 * |H p| / n := by
      simp only [d, abs_div, abs_mul, abs_of_nonneg (j5w p.1).1, abs_of_pos hn0]
    rw [heq]
    exact div_lt_div_of_pos_right
      ((mul_le_of_le_one_left (abs_nonneg _) (j5w p.1).2).trans_lt (bpX p)) hn0
  have cQ (p : ℝ × E) : B * |d p| < 1 := by
    calc
      B * |d p| < B * (A / n) := mul_lt_mul_of_pos_left (cID p) hB
      _ = B * A / n := by ring
      _ < 1 := (div_lt_iff₀ hn0).2 (by simpa only [one_mul] using hn)
  have htime (p : ℝ × E) (hp : p.1 ∉ Icc l u) : d p = 0 := by
    have ht : τ p.1 = 0 := by
      apply eaJ
      by_cases hlp : l ≤ p.1
      · right
        have hup : u < p.1 := lt_of_not_ge (fun h => hp ⟨hlp, h⟩)
        exact hup.le
      · exact Or.inl (lt_of_not_ge hlp).le
    simp only [d, ht, zero_mul, zero_div]
  let K : Set (ℝ × E) := Icc l u ×ˢ {x : E | |‖x‖ - 1| ≤ A + r}
  have hK : Qi K := mpu l u (A + r)
  have hKs : K ⊆ T.source := by
    intro p hp
    rw [hs]
    exact ⟨⟨hl.trans_le hp.1.1, hp.1.2.trans_lt hu⟩, hp.2.trans_lt oT⟩
  let C : Set (ℝ × E) := T '' K
  have hC : Qi C := hK.image_of_continuousOn (T.continuousOn.mono hKs)
  have hratio (k : ℕ) (hk : k ≤ n) : 0 ≤ (k : ℝ) / n ∧ (k : ℝ) / n ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg k) hn0.le
    · apply (div_le_iff₀ hn0).2
      simp only [one_mul]
      exact_mod_cast hk
  have hind : ∀ k : ℕ, k ≤ n → ∃ Φ : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      (∀ p, (Φ p).1 = p.1 ∧ (Φ.symm p).1 = p.1) ∧
      (∀ p, p ∉ C → Φ p = p ∧ Φ.symm p = p) ∧
      ∀ z ∈ Icc a b, ∀ q : sphere (0 : E) 1,
        Φ (z, c z q) = (z, c z q + ((k : ℝ) / n * g (z, q)) •
          bMY o (a14 q0 c) (z, (q : E))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Diffeomorph.refl 𝓘(ℝ, ℝ × E) (ℝ × E) ∞,
        (fun _ => ⟨rfl, rfl⟩), (fun _ _ => ⟨rfl, rfl⟩), ?_⟩
      intro z _ q
      simp only [Diffeomorph.coe_refl, id_eq, Nat.cast_zero, zero_div, zero_mul,
        zero_smul, add_zero]
    | succ k ih =>
      intro hk
      have hkn : k ≤ n := by omega
      obtain ⟨Φ, qoK, bJO, iGW⟩ := ih hkn
      let ak : ℝ × E → ℝ := fun p => (k : ℝ) / n * H p
      have hak : Ql ℝ ∞ ak := contDiff_const.mul hH
      have zwt (p : ℝ × E) : |ak p| ≤ A := by
        simp only [ak, abs_mul, abs_of_nonneg (hratio k hkn).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hratio k hkn).2).trans (bpX p).le
      obtain ⟨Ψ, iGV, _, _, drU, zwu⟩ :=
        zwi o q0 c T hw hs he hfwd hInv
          β hβ hβ0 ak d hak hd mpB cQ zwt mpA hr oT hl hu htime
      refine ⟨Φ.trans Ψ, ?_, ?_, ?_⟩
      · intro p
        constructor
        · change (Ψ (Φ p)).1 = p.1
          rw [(iGV _).1, (qoK _).1]
        · change (Φ.symm (Ψ.symm p)).1 = p.1
          rw [(qoK _).2, (iGV _).2]
      · intro p hp
        change Ψ (Φ p) = p ∧ Φ.symm (Ψ.symm p) = p
        rw [(bJO p hp).1, (drU p hp).1, (drU p hp).2, (bJO p hp).2]
        exact ⟨rfl, rfl⟩
      · intro z hz q
        have hzI : z ∈ Ioo L U := ⟨ha.trans_le hz.1, hz.2.trans_lt hb⟩
        have zwv : ak (z, (q : E)) = (k : ℝ) / n * g (z, q) := by
          simp only [ak, eYd]
        have eYe : ak (z, (q : E)) + d (z, (q : E)) =
            ((k + 1 : ℕ) : ℝ) / n * g (z, q) := by
          simp only [ak, d, fqM z hz, one_mul, eYd, Nat.cast_add, Nat.cast_one]
          ring
        have htarget : |ak (z, (q : E)) + d (z, (q : E))| < w := by
          rw [eYe, abs_mul, abs_of_nonneg (hratio (k + 1) hk).1]
          exact ((mul_le_of_le_one_left (abs_nonneg _) (hratio (k + 1) hk).2).trans_lt
            (hbound (z, q))).trans hAw
        have hstep := zwu z hzI q htarget
        rw [eYe, zwv] at hstep
        change Ψ (Φ (z, c z q)) = _
        rw [iGW z hz q]
        exact hstep
  obtain ⟨D, lzw, aUU, eYf⟩ := hind n le_rfl
  have hcompact : HasCompactSupport (fun p => D p - p) :=
    HasCompactSupport.intro hC (fun p hp => sub_eq_zero.mpr (aUU p hp).1)
  obtain ⟨F, hF, _, bbI, zww, zwx, dWa⟩ :=
    j5x D (fun p => (lzw p).1) hcompact
  refine ⟨F, bbI, zww, zwx, dWa, ?_⟩
  intro z hz q
  rw [hF]
  simpa only [div_self (ne_of_gt hn0), one_mul] using congrArg Prod.snd (eYf z hz q)
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zvd
    {E : Type*} [Qb E] [Qq ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E))
    (hInv : Qs ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    {K : Set ℝ} (hK : Qi K) {c d : ℝ → ℝ → E} {l u : ℝ}
    (hc : Qp (fun p : ℝ × ℝ => c p.1 p.2) (K ×ˢ Icc l u))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc l u, Qu (c z) (d z s) s)
    (hcont : Qp (fun p : ℝ × ℝ => d p.1 p.2) (K ×ˢ Icc l u))
    (htarget : ∀ z ∈ K, ∀ s ∈ Icc l u, (z, c z s) ∈ T.target)
    (r8 : ∀ z ∈ K, ∀ s : ℝ,
      bUw q0 T (z, c z s) = aSl e s) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      ∀ z ∈ K, ∀ a ∈ Icc l u, ∀ b ∈ Icc l u, a < b → b - a < δ →
        let L : ℝ → E := AffineMap.lineMap (c z a) (c z b)
        let f : ℝ → ℝ := fun t => bBc e q0 T ((z, a), L t)
        (∀ t ∈ Icc (0 : ℝ) 1,
          ((z, a), L t) ∈ cKP e q0 T ∧
            0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, a), y)) (L t)
              (slope (c z) a b)) ∧
          StrictMonoOn f (Icc (0 : ℝ) 1) ∧ f '' Icc (0 : ℝ) 1 = Icc a b := by
  let A := bBc e q0 T
  let V := cKP e q0 T
  let D : (ℝ × ℝ) × E → E →L[ℝ] ℝ := fun p => fderiv ℝ (fun y : E => A (p.1, y)) p.2
  obtain ⟨hV, hA⟩ := f2J e q0 T hInv hx
  have hD : Qp D V := (qnR e q0 T hInv hx).continuousOn
  let B : Set ((ℝ × ℝ) × (E × E)) := {p | (p.1, p.2.1) ∈ V}
  let J : (ℝ × ℝ) × (E × E) → ℝ := fun p => D (p.1, p.2.1) p.2.2
  have hB : IsOpen B := hV.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hJ : Qp J B :=
    (hD.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hp => hp)).clm_apply continuous_snd.snd.continuousOn
  let W := B ∩ J ⁻¹' Ioi 0
  have hW : IsOpen W := hJ.isOpen_inter_preimage hB isOpen_Ioi
  have hbase : ∀ z ∈ K, ∀ s ∈ Icc l u, ((z, s), (c z s, d z s)) ∈ W := by
    intro z hz s hs
    have hmem := mo6 e q0 T z s s (c z s)
      (htarget z hz s hs) (r8 z hz s)
      (show s - s ∈ Ioo (-Real.pi) Real.pi by simp [Real.pi_pos])
    refine ⟨hmem, ?_⟩
    have atI := qnS e q0 T hInv hx (c z) z s
      (hd z hz s hs).differentiableAt (htarget z hz s hs) (r8 z hz)
    rw [(hd z hz s hs).deriv] at atI
    change 0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (c z s) (d z s)
    rw [atI]
    norm_num
  obtain ⟨δ0, hδ0, tO⟩ := qsq hK hc
    (fun z hz s hs => (hd z hz s hs).hasDerivWithinAt) hcont hW hbase
  have qsr : min δ0 (Real.pi / 2) < Real.pi :=
    (min_le_right _ _).trans_lt (half_lt_self Real.pi_pos)
  refine ⟨min δ0 (Real.pi / 2), lt_min hδ0 (half_pos Real.pi_pos), qsr, ?_⟩
  intro z hz a ha b hb hab aIG
  let L : ℝ → E := AffineMap.lineMap (c z a) (c z b)
  let f : ℝ → ℝ := fun t => A ((z, a), L t)
  have hch := tO z hz a ha b hb hab (aIG.trans_le (min_le_left _ _))
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ((z, a), L t) ∈ V := fun t ht => (hch t ht).1
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < D ((z, a), L t) (slope (c z) a b) :=
    fun t ht => (hch t ht).2
  refine ⟨fun t ht => ⟨hmem t ht, hpos t ht⟩, ?_⟩
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, Qu f (D ((z, a), L t) (c z b - c z a)) t := by
    intro t ht
    have sO : Jd ℝ (fun y : E => A ((z, a), y)) (L t) :=
      (ContDiffAt.comp (g := A) (f := fun y : E => ((z, a), y)) (L t)
        (hA.contDiffAt (hV.mem_nhds (hmem t ht)))
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    exact sO.hasFDerivAt.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  have hf : Qp f (Icc (0 : ℝ) 1) :=
    fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn f (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hf
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hsec : (b - a) • slope (c z) a b = c z b - c z a := by
      simpa only [vsub_eq_sub] using sub_smul_slope (c z) a b
    rw [(hder t ht').deriv, ← hsec, map_smul, smul_eq_mul]
    exact mul_pos (sub_pos.mpr hab) (hpos t ht')
  have hf0 : f 0 = a := by
    change A ((z, a), AffineMap.lineMap (c z a) (c z b) 0) = a
    rw [AffineMap.lineMap_apply_zero]
    exact msj e q0 T z a a (c z a) (r8 z hz a)
      (by simp [Real.pi_pos, Real.pi_pos.le])
  have hf1 : f 1 = b := by
    change A ((z, a), AffineMap.lineMap (c z a) (c z b) 1) = b
    rw [AffineMap.lineMap_apply_one]
    exact msj e q0 T z a b (c z b) (r8 z hz b)
      ⟨by linarith [Real.pi_pos], (aIG.trans qsr).le⟩
  refine ⟨hm, ?_⟩
  simpa only [hf0, hf1] using hf.image_Icc_of_monotoneOn (by norm_num) hm.monotoneOn
end Poincare.Manifold.kG.Plane
end
section
open Set Filter
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
theorem amq.zFw {p : Polygon E n}
    (hp : amq p) (X H : E →ₗ[ℝ] ℝ) (hX : Qh X) (hH : Qh H)
    (aae : Function.Injective (fun x => (X x, H x)))
    (he : ∀ j, H (p j) ≠ H (p (finRotate n j))) {v : E}
    (hvX : X v = 1) (hvH : H v = 0) :
    ∃ x y, x ∉ p.boundary ℝ ∧ y ∉ p.boundary ℝ ∧
      dsh p X H x ≠ dsh p X H y := by
  let i : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) hp.three_le⟩
  obtain ⟨q, hq, _, _, kO⟩ := zFx H (he i)
    (finite_range (fun j => H (p j)))
  have am4 : ∀ j, H (p j) ≠ H q := fun j hj => kO ⟨j, hj⟩
  have hqi : q ∈ p.edgeSet ℝ i := by rwa [aRu]
  have abZ : ∀ j, j ≠ i → q ∉ p.edgeSet ℝ j := by
    intro j hji hj
    have rP := (hp.bt3 i j hji.symm ⟨hqi, hj⟩).1
    simp only [mem_insert_iff, mem_singleton_iff] at rP
    rcases rP with hleft | hright
    · exact am4 i (congrArg H hleft).symm
    · exact am4 (finRotate n i) (congrArg H hright).symm
  obtain ⟨t, _, _, _, hx, hy, hpar⟩ := zFn p X H hX hH
    aae he i hqi abZ am4 hvX hvH (U := univ) univ_mem
  refine ⟨q - t • v, q + t • v, hx, hy, ?_⟩
  intro heq
  rw [heq, CharTwo.add_self_eq_zero] at hpar
  exact zero_ne_one hpar
theorem amq.msA [FiniteDimensional ℝ E]
    {p : Polygon E n} (hp : amq p) (hdim : Module.finrank ℝ E = 2) :
    ¬IsPreconnected (p.boundary ℝ)ᶜ := by
  obtain ⟨e, ju⟩ := zEG
    hdim p hp.aTP
  let X : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp e.toContinuousLinearMap
  let H : E →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp e.toContinuousLinearMap
  have aae : Function.Injective (fun x => (X x, H x)) := by
    intro x y hxy
    exact e.injective hxy
  have he : ∀ j, H (p j) ≠ H (p (finRotate n j)) := by
    intro j hj
    exact hp.hasNondegenerateEdges j (congrArg p (ju hj))
  have hvX : X (e.symm (1, 0)) = 1 := by
    change (e (e.symm (1, 0))).1 = 1
    rw [e.apply_symm_apply]
  have hvH : H (e.symm (1, 0)) = 0 := by
    change (e (e.symm (1, 0))).2 = 0
    rw [e.apply_symm_apply]
  obtain ⟨x, y, hx, hy, hne⟩ := hp.zFw X.toLinearMap H.toLinearMap
    X.continuous H.continuous aae he hvX hvH
  intro hpre
  exact hne (zFv p X.toLinearMap H.toLinearMap
    X.continuous H.continuous aae he hpre Subset.rfl hx hy)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem amq.zE1 {E : Type*}
    [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {p : Polygon E n} (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) (i : Fin n) :
    ∃ e : E ≃L[ℝ] (ℝ × ℝ), ∃ k : Fin n,
      k ≠ i ∧ k ≠ finRotate n i ∧
      (∀ j, (e (p k)).1 ≤ (e (p j)).1) ∧
      (∀ j, (e (p j)).1 = (e (p k)).1 → (e (p k)).2 ≤ (e (p j)).2) ∧
      Qr ℝ ![p ((finRotate n).symm k) - p k, p (finRotate n k) - p k] := by
  classical
  obtain ⟨w, hwi, hwr⟩ := Fin.exists_ne_and_ne_of_two_lt i (finRotate n i) hp.three_le
  have eYK : p w ∉ segment ℝ (p i) (p (finRotate n i)) := by
    intro hw
    have he := (hp.aVV w i).mp ((aRu p i).symm ▸ hw)
    exact he.elim hwi hwr
  have hnot : ¬ SameRay ℝ (p w - p i) (p (finRotate n i) - p w) :=
    fun hs => eYK (mem_segment_iff_sameRay.mpr hs)
  obtain ⟨e, hleft, hright⟩ := qsk hdim hnot
  have zE2 : (e (p w)).1 < (e (p i)).1 := by
    simpa only [map_sub, Prod.fst_sub, sub_neg] using hleft
  have zE3 : (e (p w)).1 < (e (p (finRotate n i))).1 := by
    simpa only [map_sub, Prod.fst_sub, sub_pos] using hright
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k, hmin, qsx⟩ := zE4 fun j => e (p j)
  have hki : k ≠ i := by
    intro he
    exact (hmin w).not_gt (he ▸ zE2)
  have hkr : k ≠ finRotate n i := by
    intro he
    exact (hmin w).not_gt (he ▸ zE3)
  refine ⟨e, k, hki, hkr, hmin, qsx, ?_⟩
  let j := (finRotate n).symm k
  have hjk : finRotate n j = k := (finRotate n).apply_symm_apply k
  have ha : p j ≠ p k := by simpa only [hjk] using hp.hasNondegenerateEdges j
  have hb : p (finRotate n k) ≠ p k := (hp.hasNondegenerateEdges k).symm
  have cF6 : j ≠ k := fun he => ha (congrArg p he)
  have ccA : j ≠ finRotate n k := j5e hp.three_le k
  have fqH : segment ℝ (p k) (p j) = p.edgeSet ℝ j := by
    rw [aRu, hjk, segment_symm]
  have fqI : segment ℝ (p k) (p (finRotate n k)) = p.edgeSet ℝ k :=
    (aRu p k).symm
  have hinter : segment ℝ (p k) (p j) ∩ segment ℝ (p k) (p (finRotate n k)) ⊆ {p k} := by
    rw [fqH, fqI]
    intro z hz
    have rP := hp.bt3 j k cF6 hz
    rw [hjk] at rP
    rcases rP.1 with hzj | hzk
    · rcases rP.2 with hzk | hzl
      · exact hzk
      · exact False.elim (ccA (hp.aTP (hzj.symm.trans hzl)))
    · exact hzk
  have hfst (l : Fin n) : 0 ≤ (e (p l - p k)).1 := by
    simpa only [map_sub, Prod.fst_sub, sub_nonneg] using hmin l
  have hsnd (l : Fin n) (hl : (e (p l - p k)).1 = 0) : 0 ≤ (e (p l - p k)).2 := by
    have hl' : (e (p l)).1 = (e (p k)).1 := by
      simpa only [map_sub, Prod.fst_sub, sub_eq_zero] using hl
    simpa only [map_sub, Prod.snd_sub, sub_nonneg] using qsx l hl'
  exact zE5 e
    (gND ha hb hinter)
    (hfst j) (hfst (finRotate n k)) (hsnd j) (hsnd (finRotate n k))
end Poincare.Manifold.kG.Plane
end
section
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qe ℝ E]
  {n : ℕ}
theorem amq.qnH [NeZero n] [FiniteDimensional ℝ E]
    {p : Polygon E n} (hp : amq p) (k : Fin n) :
    ∃ ℓ : E →L[ℝ] ℝ, 0 < ℓ (p k - p ((finRotate n).symm k)) ∧
      0 < ℓ (p (finRotate n k) - p k) := by
  let j := (finRotate n).symm k
  have hjk : finRotate n j = k := (finRotate n).apply_symm_apply k
  have ha : p j ≠ p k := by simpa only [hjk] using hp.hasNondegenerateEdges j
  have hb : p (finRotate n k) ≠ p k := (hp.hasNondegenerateEdges k).symm
  have hne : j ≠ k := fun h => ha (congrArg p h)
  have ccA : j ≠ finRotate n k := j5e hp.three_le k
  have fqH : segment ℝ (p k) (p j) = p.edgeSet ℝ j := by
    rw [aRu, hjk, segment_symm]
  have fqI : segment ℝ (p k) (p (finRotate n k)) = p.edgeSet ℝ k :=
    (aRu p k).symm
  have hinter : segment ℝ (p k) (p j) ∩ segment ℝ (p k) (p (finRotate n k)) ⊆ {p k} := by
    rw [fqH, fqI]
    intro x hx
    have rP := hp.bt3 j k hne hx
    rw [hjk] at rP
    rcases rP.1 with hj | hk
    · rcases rP.2 with hk | hl
      · exact hk
      · exact False.elim (ccA (hp.aTP (hj.symm.trans hl)))
    · exact hk
  obtain ⟨X, hneg, hpos⟩ := j5f
    (gND ha hb hinter)
  refine ⟨X.toContinuousLinearMap, ?_, hpos⟩
  change 0 < X (p k - p j)
  have heq : X (p k - p j) = -X (p j - p k) := by simp only [map_sub]; ring
  rw [heq]
  exact neg_pos.mpr hneg
variable [NeZero n]
noncomputable def aL6 (ρ : ℝ → ℝ) (p : Polygon E n) : ℝ → E :=
  aFU ρ (fun j => p (aFV n j))
theorem iGN (ρ : ℝ → ℝ) (p : Polygon E n) :
    Periodic (aL6 ρ p) (n : ℝ) := by
  exact qnI ρ (fun j => p (aFV n j)) (n : ℤ)
    (fun j => congrArg p (j5g j))
theorem qnJ {V : Type*} [Qb V]
    [Qe ℝ V] {p : V → Polygon E n} {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Ql ℝ ∞ ρ) (hp : ∀ i, Ql ℝ ∞ (fun z => p z i)) :
    Ql ℝ ∞ (fun x : V × ℝ => aL6 ρ (p x.1) x.2) :=
  gNE hδ aqE htail hbound hρ (fun j => hp (aFV n j))
theorem mo0 (p : Polygon E n) {ρ : ℝ → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hB : ∀ i, ‖p i‖ ≤ B) (t : ℝ) :
    dist (aL6 ρ p t) (anj p t) ≤ 2 * δ * B := by
  let i : ℤ := ⌊t + 1 / 2⌋
  let P : ℤ → E := fun j => p (aFV n j)
  have hlo : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : t ∈ Ioo ((i : ℝ) - 1) ((i : ℝ) + 1) := by constructor <;> linarith
  have hnorm : ‖(P (i + 1) - P i) - (P i - P (i - 1))‖ ≤ 4 * B := by
    have hn := norm_sub_le (P (i + 1) - P i) (P i - P (i - 1))
    have h1 := norm_sub_le (P (i + 1)) (P i)
    have h2 := norm_sub_le (P i) (P (i - 1))
    have hB' (j : ℤ) : ‖P j‖ ≤ B := hB (aFV n j)
    linarith [hB' (i + 1), hB' i, hB' (i - 1)]
  change dist (aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i) (t - i))
    (anj p t) ≤ _
  rw [qnK p i ht]
  have aqP : aIp abs (P i) (P i - P (i - 1)) (P (i + 1) - P i) (t - i) =
      (if t - (i : ℝ) ≤ 0 then P i + (t - i) • (P i - P (i - 1))
      else P i + (t - i) • (P (i + 1) - P i)) := by
    by_cases hs : t - (i : ℝ) ≤ 0
    · rw [if_pos hs, aIp, abs_of_nonpos hs]
      module
    · rw [if_neg hs, aIp, abs_of_pos (lt_of_not_ge hs)]
      module
  change dist _ (aIp abs (P i) (P i - P (i - 1)) (P (i + 1) - P i) (t - i)) ≤ _
  rw [aqP]
  exact ((gNF _ _ _ hδ htail hbound).2.2 (t - i)).trans (by nlinarith)
theorem amq.zuP [FiniteDimensional ℝ E]
    {p : Polygon E n} (hp : amq p) {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (bOb : δ < 1 / 4)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Differentiable ℝ ρ) (hder : ∀ s, |deriv ρ s| ≤ 1) :
    (∀ s t : ℝ, |s - t| < 1 / 4 →
      aL6 ρ p s = aL6 ρ p t → s = t) ∧
    ∀ t : ℝ, deriv (aL6 ρ p) t ≠ 0 := by
  let P : ℤ → E := fun j => p (aFV n j)
  have kF : δ < 1 / 2 := by linarith
  have jU (i : ℤ) : ∃ ℓ : E →L[ℝ] ℝ,
      0 < ℓ (P i - P (i - 1)) ∧ 0 < ℓ (P (i + 1) - P i) := by
    obtain ⟨ℓ, hl, hr⟩ := hp.qnH (aFV n i)
    have aeH : aFV n (i - 1) =
        (finRotate n).symm (aFV n i) := by
      apply (finRotate n).injective
      rw [← eYc, sub_add_cancel, Equiv.apply_symm_apply]
    refine ⟨ℓ, ?_, ?_⟩
    · simpa only [P, aeH] using hl
    · simpa only [P, eYc] using hr
  constructor
  · intro s t hst heq
    let i : ℤ := ⌊s + 1 / 2⌋
    have hlo : (i : ℝ) ≤ s + 1 / 2 := Int.floor_le _
    have hhi : s + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
    rcases abs_lt.mp hst with ⟨zuQ, zuR⟩
    have hs : s ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
      constructor <;> linarith
    have ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
      constructor <;> linarith
    obtain ⟨ℓ, hu, hv⟩ := jU i
    have hinj := (gNG (P i) (P i - P (i - 1))
      (P (i + 1) - P i) hρ hder ℓ hu hv).2.2
    have fZv := cKN P hδ kF htail hbound i hs
    have cZp := cKN P hδ kF htail hbound i ht
    have u7 : s - (i : ℝ) = t - i := hinj (by
      rw [← fZv, ← cZp]
      exact heq)
    linarith
  · intro t
    let i : ℤ := ⌊t + 1 / 2⌋
    have hlo : (i : ℝ) ≤ t + 1 / 2 := Int.floor_le _
    have hhi : t + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
    have ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
      constructor <;> linarith
    obtain ⟨ℓ, hu, hv⟩ := jU i
    let Γ := aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i)
    have hΓ := ezr (P i) (P i - P (i - 1))
      (P (i + 1) - P i) (hρ (t - i))
    have hΓ' : Qu Γ (deriv Γ (t - i)) (t - i) := hΓ.congr_deriv hΓ.deriv.symm
    have adx : Qu (fun s : ℝ => Γ (s - i)) (deriv Γ (t - i)) t := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        hΓ'.scomp t ((hasDerivAt_id t).sub_const (i : ℝ))
    have adD : Qu (aL6 ρ p) (deriv Γ (t - i)) t := by
      apply adx.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact cKN P hδ kF htail hbound i hs
    rw [adD.deriv]
    intro hz
    have hpos := (gNG (P i) (P i - P (i - 1))
      (P (i + 1) - P i) hρ hder ℓ hu hv).1 (t - i)
    change 0 < ℓ (deriv Γ (t - i)) at hpos
    rw [hz, map_zero] at hpos
    exact (lt_irrefl 0) hpos
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zvc
    {E : Type*} [Qb E] [Qq ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qd (ℝ × E) (ℝ × E))
    (hInv : Qs ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    {K : Set ℝ} (hK : Qi K) {c d : ℝ → ℝ → E} {l u : ℝ}
    (hc : Qp (fun p : ℝ × ℝ => c p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc (l - 1) (u + 1), Qu (c z) (d z s) s)
    (hcont : Qp (fun p : ℝ × ℝ => d p.1 p.2) (K ×ˢ Icc (l - 1) (u + 1)))
    (htarget : ∀ z ∈ K, ∀ s ∈ Icc l u, (z, c z s) ∈ T.target)
    (r8 : ∀ z ∈ K, ∀ s : ℝ,
      bUw q0 T (z, c z s) = aSl e s) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      ∀ h : ℝ, 0 < h → h < η → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        ∀ ρ : ℝ → ℝ, Differentiable ℝ ρ →
          (∀ s, δ ≤ |s| → ρ s = |s|) →
          (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
          (∀ s, |deriv ρ s| ≤ 1) → ∀ z ∈ K,
            let G : ℝ → E := fun t => aFU ρ (fun i : ℤ => c z (h * i)) (t / h)
            ∀ s ∈ Icc l u, ((z, s), G s) ∈ cKP e q0 T ∧
              0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (G s) (deriv G s) := by
  let A := bBc e q0 T
  let V := cKP e q0 T
  let D : (ℝ × ℝ) × E → E →L[ℝ] ℝ := fun p => fderiv ℝ (fun y : E => A (p.1, y)) p.2
  obtain ⟨hV, _⟩ := f2J e q0 T hInv hx
  have hD : Qp D V := (qnR e q0 T hInv hx).continuousOn
  let B : Set ((ℝ × ℝ) × (E × E)) := {p | (p.1, p.2.1) ∈ V}
  let J : (ℝ × ℝ) × (E × E) → ℝ := fun p => D (p.1, p.2.1) p.2.2
  have hB : IsOpen B := hV.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hJ : Qp J B :=
    (hD.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun _ hp => hp)).clm_apply continuous_snd.snd.continuousOn
  let W := B ∩ J ⁻¹' Ioi 0
  have hW : IsOpen W := hJ.isOpen_inter_preimage hB isOpen_Ioi
  have aMf {s : ℝ} (hs : s ∈ Icc l u) : s ∈ Icc (l - 1) (u + 1) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hbase : ∀ z ∈ K, ∀ s ∈ Icc l u, ((z, s), (c z s, d z s)) ∈ W := by
    intro z hz s hs
    have hmem := mo6 e q0 T z s s (c z s)
      (htarget z hz s hs) (r8 z hz s)
      (show s - s ∈ Ioo (-Real.pi) Real.pi by simp [Real.pi_pos])
    refine ⟨hmem, ?_⟩
    have atI := qnS e q0 T hInv hx (c z) z s
      (hd z hz s (aMf hs)).differentiableAt (htarget z hz s hs) (r8 z hz)
    rw [(hd z hz s (aMf hs)).deriv] at atI
    change 0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (c z s) (d z s)
    rw [atI]
    norm_num
  have hsub : K ×ˢ Icc l u ⊆ K ×ˢ Icc (l - 1) (u + 1) := fun _ hp => ⟨hp.1, aMf hp.2⟩
  let F : ℝ × ℝ → (ℝ × ℝ) × (E × E) := fun p => (p, (c p.1 p.2, d p.1 p.2))
  have hF : Qp F (K ×ˢ Icc l u) :=
    continuousOn_id.prodMk ((hc.mono hsub).prodMk (hcont.mono hsub))
  have hcompact : Qi (F '' (K ×ˢ Icc l u)) :=
    (hK.prod isCompact_Icc).image_of_continuousOn hF
  have lU : F '' (K ×ˢ Icc l u) ⊆ W := by
    rintro y ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    exact hbase z hz s hs
  obtain ⟨ε, hε, hthick⟩ := hcompact.exists_thickening_subset_open hW lU
  obtain ⟨η, hη, cP6, aWf⟩ := qnT hK hc hd hcont hε
  refine ⟨η, hη, cP6, ?_⟩
  intro h hh hηh δ hδ aqE ρ hρ htail hbound hder z hz
  dsimp only
  intro s hs
  let G : ℝ → E := fun t => aFU ρ (fun i : ℤ => c z (h * i)) (t / h)
  have lZ := aWf h hh hηh δ hδ aqE ρ hρ htail hbound hder z hz s hs
  change ((z, s), (G s, deriv G s)) ∈ W
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨F (z, s), ⟨(z, s), ⟨hz, hs⟩, rfl⟩, ?_⟩
  change dist ((z, s), (G s, deriv G s)) ((z, s), (c z s, d z s)) < ε
  rw [dist_prod_same_left, Prod.dist_eq]
  exact max_lt lZ.1 (by simpa only [dist_eq_norm] using lZ.2)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace amA
variable {X : Type*} [Qc X] {S A C K : Set X}
theorem abvG
    (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C) (hC : IsOpen C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (kH : ∀ z, (H z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ))
    (hAS : A ⊆ S) (hA : IsOpen ((Subtype.val : S → X) ⁻¹' A)) :
    ∃ U : Set X, IsOpen U ∧ A ⊆ U ∧ U ⊆ C ∧
      ∃ G : (A × Ioo (-1 : ℝ) 1) ≃ₜ U,
        (∀ z, (G z : X) = (H (Set.inclusion hAS z.1, z.2) : X)) ∧
        (∀ a, (G (aT1 a) : X) = (a : X)) ∧
        ∀ z, (G z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ) := by
  let f : (A × Ioo (-1 : ℝ) 1) → X :=
    (Subtype.val : C → X) ∘ H ∘ Prod.map (Set.inclusion hAS) id
  have hf : Topology.IsOpenEmbedding f := hC.isOpenEmbedding_subtypeVal.comp
    (H.isOpenEmbedding.comp
      ((Topology.IsOpenEmbedding.inclusion hAS hA).prodMap .id))
  let G : (A × Ioo (-1 : ℝ) 1) ≃ₜ range f := hf.isEmbedding.toHomeomorph
  have hG (z : A × Ioo (-1 : ℝ) 1) :
      (G z : X) = (H (Set.inclusion hAS z.1, z.2) : X) := rfl
  have cth (a : A) : (G (aT1 a) : X) = (a : X) :=
    (hG (aT1 a)).trans (hbase (Set.inclusion hAS a))
  refine ⟨range f, hf.isOpen_range, ?_, ?_, G, hG, cth, ?_⟩
  · intro x hx
    exact ⟨aT1 (⟨x, hx⟩ : A), cth ⟨x, hx⟩⟩
  · rintro _ ⟨z, rfl⟩
    exact (H (Set.inclusion hAS z.1, z.2)).property
  · intro z
    rw [hG]
    exact kH (Set.inclusion hAS z.1, z.2)
end amA
end
section
open Set
namespace AffineSubspace
theorem abhQ
    {E : Type*} [Qb E] [Qe ℝ E]
    (A : AffineSubspace ℝ E) {s : Set E} {v : E}
    (hv : v ∈ s) (hsv : s ⊆ insert v (A : Set E)) (hvA : v ∉ A) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ s)) (A : Set E) := by
  apply Set.disjoint_left.mpr
  intro x hx hxA
  have hxC := intrinsicInterior_subset hx
  have hvC := subset_convexHull ℝ s hv
  have hd : x - v ∈ (affineSpan ℝ (convexHull ℝ s)).direction :=
    (affineSpan ℝ _).vsub_mem_direction (subset_affineSpan ℝ _ hxC)
      (subset_affineSpan ℝ _ hvC)
  obtain ⟨r, hr, hz⟩ := Set.f6M hx hd
  have hz' := convexHull_mono hsv hz
  rw [convexHull_insert ⟨x, hxA⟩, A.convex.convexHull_eq] at hz'
  obtain ⟨u, hu, y, hy, cSD⟩ := mem_convexJoin.mp hz'
  have hu' : u = v := hu
  subst u
  obtain ⟨a, b, ha, _, hab, he⟩ := cSD
  have heq : (a + r) • (v - x) = (-b) • (y - x) := by
    calc
      (a + r) • (v - x) =
          (a • v + b • y) - (r • (x - v) + x) - b • (y - x) +
            (1 - a - b) • x := by module
      _ = (-b) • (y - x) := by
        rw [he, sub_self, show 1 - a - b = 0 by linarith]
        simp only [zero_sub, zero_smul, add_zero, neg_smul]
  have hdir : (a + r) • (v - x) ∈ A.direction := by
    rw [heq]
    exact A.direction.smul_mem _ (A.vsub_mem_direction hy hxA)
  have hne : a + r ≠ 0 := (add_pos_of_nonneg_of_pos ha hr).ne'
  have abhR : v - x ∈ A.direction := (A.direction.smul_mem_iff hne).mp hdir
  apply hvA
  simpa only [vsub_eq_sub, vadd_eq_add, sub_add_cancel] using
    A.vadd_mem_of_mem_direction abhR hxA
theorem q8f
    {E : Type*} [Qb E] [Qe ℝ E]
    {s t : Set E} {v : E} (hv : v ∈ s)
    (hvA : v ∉ affineSpan ℝ ((s \ {v}) ∪ t)) :
    Disjoint (intrinsicInterior ℝ (convexHull ℝ s)) (convexHull ℝ t) := by
  let A := affineSpan ℝ ((s \ {v}) ∪ t)
  have hs : s ⊆ insert v (A : Set E) := by
    intro x hx
    by_cases he : x = v
    · exact Or.inl he
    · exact Or.inr (subset_affineSpan ℝ _ (Or.inl ⟨hx, he⟩))
  have hdis := A.abhQ hv hs hvA
  apply hdis.mono_right
  exact convexHull_min (fun _ hx => subset_affineSpan ℝ _ (Or.inr hx)) A.convex
end AffineSubspace
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E] [Qz E]
theorem abdG (K : SimplicialComplex ℝ E)
    (hlin : ∀ t ∈ K.faces, Qr ℝ ((↑) : t → E))
    (hrad : InjOn (NormedSpace.normalize : E → E) K.space) (s : Finset E) :
    s ∈ (K.aNl hlin hrad).faces ↔
      s ∈ K.faces ∨ s = {0} ∨ ∃ t ∈ K.faces, s = insert 0 t := by
  constructor
  · intro hs
    by_cases hz : (0 : E) ∈ s
    · rcases hs.2 with h | h
      · right; left
        simpa only [h, Finset.insert_empty] using (Finset.insert_erase hz).symm
      · exact Or.inr (Or.inr ⟨s.erase 0, h, (Finset.insert_erase hz).symm⟩)
    · left
      have h := hs.2
      rw [Finset.erase_eq_of_notMem hz] at h
      exact h.resolve_left hs.1.ne_empty
  · rintro (hs | rfl | ⟨t, ht, rfl⟩)
    · exact K.dhh hlin hrad hs
    · exact K.dJm hlin hrad
    · exact e29 hlin hrad ht
end Geometry.SimplicialComplex
end
section
open Set
open scoped unitInterval
namespace Path
private theorem abgi {X : Type*} [Qc X] {n : ℕ}
    (a b : Fin (n + 1) → X) (h : ∀ i, a i = b i)
    (p : (i : Fin n) → Path (b i.castSucc) (b i.succ)) :
    concat a (fun i => (p i).cast (h i.castSucc) (h i.succ)) =
      (concat b p).cast (h 0) (h (Fin.last n)) := by
  have hab : a = b := funext h
  subst b
  rfl
end Path
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
  (P : Polygon E (n + 3))
theorem q1C
    (gamma : Path (⟨P 0, P.aWK 0⟩ : P.boundary ℝ)
      ⟨P 0, P.aWK 0⟩)
    (oA : ∀ (i : Fin (n + 3)) (u s : unitInterval),
      (n + 3 : ℝ) * (s : ℝ) = (i : ℝ) + (u : ℝ) →
      (gamma s : E) = AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) (u : ℝ)) :
    gamma.Homotopic P.e1F := by
  have hden : (0 : ℝ) < n + 3 := by positivity
  let t : Fin (n + 4) → unitInterval := fun i =>
    ⟨(i : ℝ) / (n + 3 : ℝ), div_nonneg (by positivity) hden.le,
      (div_le_one hden).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩
  have ht0 : t 0 = 0 := Subtype.ext (by simp [t])
  have ht1 : t (Fin.last (n + 3)) = 1 := Subtype.ext (by
    simp [t, Nat.cast_add, Nat.cast_ofNat, hden.ne'])
  have agu (i : Fin (n + 4)) : gamma (t i) = P.cpL i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [ht1, gamma.target, P.kkk]
    · apply Subtype.ext
      rw [P.iUr]
      have h := oA j 0 (t j.castSucc) (by
        change (n + 3 : ℝ) * ((j : ℝ) / (n + 3 : ℝ)) = (j : ℝ) + 0
        field_simp
        simp)
      simpa only [Set.Icc.coe_zero, AffineMap.lineMap_apply_zero] using h
  have aqP (i : Fin (n + 3)) :
      gamma.subpath (t i.castSucc) (t i.succ) =
        (P.gVg i).cast (agu i.castSucc) (agu i.succ) := by
    apply Path.ext
    funext u
    apply Subtype.ext
    change (gamma (Icc.convexComb (t i.castSucc) (t i.succ) u) : E) =
      AffineMap.lineMap (P.cpL i.castSucc : E)
        (P.cpL i.succ : E) (u : ℝ)
    rw [P.iUr, P.q7W]
    apply oA
    simp only [Icc.coe_convexComb, t, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have arf :
      (fun i : Fin (n + 3) =>
        (P.gVg i).cast (agu i.castSucc) (agu i.succ)) =
      (fun i : Fin (n + 3) => gamma.subpath (t i.castSucc) (t i.succ)) :=
    funext fun i => (aqP i).symm
  have c21 :
      (Path.concat (gamma ∘ t) (fun i =>
        (P.gVg i).cast (agu i.castSucc) (agu i.succ))).Homotopic
          (gamma.subpath (t 0) (t (Fin.last (n + 3)))) := by
    rw [arf]
    exact Path.Homotopic.concat_subpath gamma t
  rw [Path.abgi] at c21
  have hstart : gamma (t 0) = (⟨P 0, P.aWK 0⟩ : P.boundary ℝ) := by
    rw [ht0]
    exact gamma.source
  have j6 : gamma (t (Fin.last (n + 3))) =
      (⟨P 0, P.aWK 0⟩ : P.boundary ℝ) := by
    rw [ht1]
    exact gamma.target
  have hfinal := c21.pathCast hstart.symm j6.symm
  change P.e1F.Homotopic
    ((gamma.subpath (t 0) (t (Fin.last (n + 3)))).cast hstart.symm j6.symm) at hfinal
  have heq : (gamma.subpath (t 0) (t (Fin.last (n + 3)))).cast
      hstart.symm j6.symm = gamma := by
    apply Path.ext
    funext u
    change gamma (Icc.convexComb (t 0) (t (Fin.last (n + 3))) u) = gamma u
    rw [ht0, ht1]
    simp
  erw [heq] at hfinal
  exact hfinal.symm
end Polygon
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M02.Topology
export Poincare.Topology (qBl)
end PoincareMT.Proofs.M02.Topology
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem eEX (A : E →ᵃ[ℝ] ℝ) {v u x : E} {c : ℝ}
    (hu : A u ≠ A v) (hx : x ∈ affineSpan ℝ ({v, u} : Set E)) (hAx : A x = c) :
    x = A.as1 v u c := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
  rw [apply_lineMap, lineMap_apply_ring'] at hAx
  have ht : t = (c - A v) / (A u - A v) := by
    apply (eq_div_iff (sub_ne_zero.mpr hu)).mpr
    linarith
  rw [d0W, ht]
theorem ac0G (A : E →ᵃ[ℝ] ℝ) {v u : E} (hu : A u ≠ A v) (c : ℝ) :
    A.as1 u v c = A.as1 v u c := by
  apply A.eEX hu
  · rw [d0W, Set.pair_comm]
    exact lineMap_mem_affineSpan_pair _ u v
  · exact A.fy9 hu.symm c
theorem fzo (A : E →ᵃ[ℝ] ℝ) {v u : E} (hu : A u ≠ A v) (c : ℝ) :
    (-A).as1 v u (-c) = A.as1 v u c := by
  apply A.eEX hu
  · rw [d0W]
    exact lineMap_mem_affineSpan_pair _ v u
  · have hneg : (-A) u ≠ (-A) v := fun h => hu (neg_injective h)
    have h := (-A).fy9 hneg (-c)
    exact neg_injective h
end AffineMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qe ℝ E]
  {K : SimplicialComplex ℝ E} {s : Set E}
theorem cLu
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) (hK : K.space ⊆ frontier s) :
    ∀ r ∈ K.faces, Qr ℝ ((↑) : r → E) := by
  intro r hr
  exact (K.indep hr).ac16 hcv hzero
    ((K.convexHull_subset_space hr).trans hK)
theorem ei6 [Qz E]
    (hlin : ∀ r ∈ K.faces, Qr ℝ ((↑) : r → E))
    (hinj : InjOn (NormedSpace.normalize : E → E) K.space)
    (hs : Qi s) (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s)
    (oD : K.space = frontier s) : (K.aNl hlin hinj).space = s := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨r, hr, hxr⟩ := mem_space_iff.mp hx
    apply convexHull_min (t := s) ?_ hcv hxr
    intro y hy
    by_cases hy0 : y = 0
    · exact hy0.symm ▸ interior_subset hzero
    have hy' : y ∈ r.erase 0 := Finset.mem_erase.mpr ⟨hy0, hy⟩
    have hrK : r.erase 0 ∈ K.faces := hr.2.resolve_left fun he => by simp [he] at hy'
    exact hs.isClosed.frontier_subset
      (oD ▸ K.subset_space hrK hy')
  · intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact vertices_subset_space (dJm hlin hinj)
    obtain ⟨y, hy, a, ha, hxy⟩ := hs.fxN hcv hzero hx hx0
    obtain ⟨r, hr, hyr⟩ := mem_space_iff.mp (oD.symm ▸ hy)
    apply convexHull_subset_space (e29 hlin hinj hr)
    rw [Finset.coe_insert, hxy]
    exact i3A hyr ⟨ha.1.le, ha.2⟩
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace Homeomorph
variable {X E : Type*} [Qc X]
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem eBv
    {s : Set X} {C : Set E} (e : s ≃ₜ frontier C)
    (hC : Qi C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : 1 < Module.finrank ℝ E) : IsConnected s := by
  obtain ⟨_, f, _⟩ := hC.gUs hcv hne
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hdim
  have hunit : IsConnected (sphere (0 : E) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  exact isConnected_iff_connectedSpace.mpr
    ((e.trans f).connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp hunit))
theorem abOV
    {s : Set X} {C : Set E} (e : s ≃ₜ frontier C)
    (hC : Qi C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : 1 < Module.finrank ℝ E) : s.Nontrivial := by
  obtain ⟨x, hx⟩ := (e.eBv hC hcv hne hdim).nonempty
  obtain ⟨y, hy⟩ := hC.riK hcv hne (e ⟨x, hx⟩)
  refine ⟨x, hx, e.symm y, (e.symm y).property, ?_⟩
  intro h
  apply hy
  have heq : e.symm y = ⟨x, hx⟩ := Subtype.ext h.symm
  simpa only [e.apply_symm_apply] using congrArg e heq
end Homeomorph
end
section
open Set NormedSpace
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem aTU (s : Set E) (x : E) :
    x ∈ convexJoin ℝ {0} s ↔ ∃ y ∈ s, ∃ r ∈ Icc (0 : ℝ) 1, x = r • y := by
  rw [mem_convexJoin]
  constructor
  · rintro ⟨z, hz, y, hy, a, b, ha, hb, hab, he⟩
    rw [mem_singleton_iff] at hz
    subst z
    refine ⟨y, hy, b, ⟨hb, by linarith⟩, ?_⟩
    simpa only [smul_zero, zero_add] using he.symm
  · rintro ⟨y, hy, r, hr, rfl⟩
    exact ⟨0, mem_singleton 0, y, hy, 1 - r, r,
      sub_nonneg.mpr hr.2, hr.1, by ring, by simp⟩
theorem LinearMap.gQ0 (L : E →ₗ[ℝ] ℝ) {s : Set E}
    {c : ℝ} (hc : c ≠ 0) (hL : ∀ x ∈ s, L x = c) :
    InjOn (normalize : E → E) s := by
  intro x hx y hy hxy
  have h := congrArg L hxy
  simp only [NormedSpace.normalize, map_smul, hL x hx, hL y hy, smul_eq_mul] at h
  have hnorm : ‖x‖ = ‖y‖ := inv_injective (mul_right_cancel₀ hc h)
  calc
    x = ‖x‖ • normalize x := (norm_smul_normalize x).symm
    _ = ‖y‖ • normalize y := by rw [hnorm, hxy]
    _ = y := norm_smul_normalize y
namespace Geometry.SimplicialComplex
theorem iMz (K : SimplicialComplex ℝ E)
    (L : E →ₗ[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0)
    (hL : ∀ x ∈ K.space, L x = c) :
    ∀ s ∈ K.faces, Qr ℝ ((↑) : s → E) := by
  intro s hs
  exact (K.indep hs).njn L hc
    (fun x => hL x (K.subset_space hs x.property))
theorem coL [Qz E] (K : SimplicialComplex ℝ E)
    (hlin : ∀ s ∈ K.faces, Qr ℝ ((↑) : s → E))
    (hrad : InjOn (normalize : E → E) K.space) (hne : K.space.Nonempty) :
    (K.aNl hlin hrad).space = convexJoin ℝ {0} K.space := by
  ext x
  rw [aTU]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp [hx0]⟩
    · obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      have hsub : (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
        intro y hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr (Finset.mem_erase.mpr ⟨hy0, hy⟩)
      obtain ⟨y, hy, r, hr, hxr⟩ :=
        kt5 (convexHull_mono hsub hxs) hx0
      have hsK : s.erase 0 ∈ K.faces := hs.2.resolve_left (fun he => by simp [he] at hy)
      exact ⟨y, K.convexHull_subset_space hsK hy, r, ⟨hr.1.le, hr.2⟩, hxr⟩
  · rintro ⟨y, hy, r, hr, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    apply convexHull_subset_space (e29 hlin hrad hs)
    rw [Finset.coe_insert]
    exact i3A hys hr
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qz E]
theorem njU (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    {a b : Option (K.cXi A)} (hab : (K.du9 A q).Adj a b) :
    ∃ t ∈ K.faces, t.card = 3 ∧
      segment ℝ (K.dJT A q a) (K.dJT A q b) =
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} := by
  have hnone (e : K.cXi A) :
      segment ℝ q (A.bum e.val e.property.2) =
        convexHull ℝ (↑(insert q e.val) : Set E) ∩ {x | A x = 0} := by
    have hcopy := e.property.2
    obtain ⟨u, v, hu, hv, heq⟩ := hcopy
    rw [A.gfd e.property.2 hu hv heq,
      Finset.coe_insert, heq]
    exact (A.f6A hAq hu hv).symm
  cases a with
  | none =>
    cases b with
    | none => exact hab.elim
    | some e => exact ⟨insert q e.val, hab.1, hab.2, hnone e⟩
  | some e =>
    cases b with
    | none =>
      exact ⟨insert q e.val, hab.1, hab.2, (segment_symm ℝ _ _).trans (hnone e)⟩
    | some f =>
      obtain ⟨hne, t, ht, hcard, het, hft⟩ := hab
      have hef : e.val ≠ f.val := fun h => hne (Subtype.ext h)
      have hunion : e.val ∪ f.val = t := Finset.gfe
        (AffineMap.aJR.card A e.property.2)
        (AffineMap.aJR.card A f.property.2) hcard het hft hef
      have hreg : ∀ v ∈ t, A v ≠ 0 := by
        intro v hv
        rw [← hunion] at hv
        rcases Finset.mem_union.mp hv with he | hf
        · exact e.property.2.ne_zero he
        · exact f.property.2.ne_zero hf
      exact ⟨t, ht, hcard, A.njV
        e.property.2 f.property.2 hcard hreg het hft hef⟩
end Geometry.SimplicialComplex
end
section
open Set ContinuousLinearMap
open scoped Topology
variable {X E F : Type*} [Qc X] [NormalSpace X]
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem ContinuousOn.acHX
    {f : X → E →L[ℝ] F} {S V : Set X} (hf : Qp f V)
    (hS : IsClosed S) (hV : V ∈ 𝓝ˢ S) (J : F →L[ℝ] E) (Q0 : E →L[ℝ] F)
    (h0 : Function.RightInverse J Q0) (hnorm : ∀ x ∈ V, Function.RightInverse J (f x)) :
    ∃ g : C(X, E →L[ℝ] F), (∀ x, Function.RightInverse J (g x)) ∧
      (g : X → E →L[ℝ] F) =ᶠ[𝓝ˢ S] f := by
  obtain ⟨O, hO, hSO, hOV⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨D, hDS, hD, hDO⟩ := exists_mem_nhdsSet_isClosed_subset
    (hO.mem_nhdsSet.mpr hSO) hS
  let fD : C(D, E →L[ℝ] F) := ⟨fun x => f x, (hf.mono (hDO.trans hOV)).domRestrict⟩
  obtain ⟨g, hgn, hgeq⟩ := fD.rFz hD J Q0 h0
    (fun x => hnorm x (hOV (hDO x.property)))
  refine ⟨g, hgn, ?_⟩
  filter_upwards [hDS] with x hx
  exact hgeq ⟨x, hx⟩
end
section
open Set
namespace SimpleGraph
variable {V E : Type*} [Finite V] [AddCommGroup E] [Module ℝ E]
theorem abPD
    (G : SimpleGraph V) (p : V → E) (q : V)
    (hdegree : ∀ v, v ≠ q → (G.neighborSet v).ncard = 2)
    (heven : Even (G.neighborSet q).ncard) (hinj : Function.Injective p)
    (hinter : ∀ ⦃v w a b⦄, G.Adj v w → G.Adj a b →
      segment ℝ (p v) (p w) ∩ segment ℝ (p a) (p b) ⊆
        convexHull ℝ (({p v, p w} : Set E) ∩ {p a, p b})) :
    ∃ (m : ℕ) (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3)),
      (∀ i, Function.Injective (P i) ∧ (P i).vH) ∧
      G.akK p = ⋃ i, (P i).boundary ℝ ∧
      Pairwise (fun i j => (P i).boundary ℝ ∩ (P j).boundary ℝ ⊆ {p q}) ∧
      (Pairwise (fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ)) →
        G.IsCycles) := by
  classical
  have hall : ∀ v, Even (G.neighborSet v).ncard := by
    intro v
    by_cases hv : v = q
    · exact hv ▸ heven
    · rw [hdegree v hv]
      exact even_two
  obtain ⟨S, hS, hdisj, hcover⟩ := G.ac30 hall
  have hex (H : S) := (hS H.val H.property).1.ac31 p hinj
    (fun {_ _ _ _} hvw hab => hinter ((hS H.val H.property).2.2 hvw)
      ((hS H.val H.property).2.2 hab))
  choose n P hP hunion hpair using hex
  let I := (H : S) × H.val.fzw
  let nI : I → ℕ := fun i => n i.1 i.2
  let PI : ∀ i : I, Polygon E (nI i + 3) := fun i => P i.1 i.2
  have hsub (H : S) (C : H.val.fzw) :
      (P H C).boundary ℝ ⊆ H.val.akK p := by
    rw [(hP H C).2.2]
    rintro x ⟨v, w, hvw, hx⟩
    exact ⟨v.val, w.val, hvw, hx⟩
  have hcov : G.akK p = ⋃ i : I, (PI i).boundary ℝ := by
    ext x
    constructor
    · rintro ⟨v, w, hvw, hx⟩
      obtain ⟨H, hH, kv2⟩ := (hcover v w).mp hvw
      have hxH : x ∈ H.akK p := ⟨v, w, kv2, hx⟩
      rw [hunion ⟨H, hH⟩] at hxH
      obtain ⟨C, hxC⟩ := mem_iUnion.mp hxH
      exact mem_iUnion.mpr ⟨⟨⟨H, hH⟩, C⟩, hxC⟩
    · intro hx
      obtain ⟨⟨H, C⟩, hxC⟩ := mem_iUnion.mp hx
      exact ac3W (hS H.val H.property).2.2 p (hsub H C hxC)
  have hPI : Pairwise (fun i j : I =>
      (PI i).boundary ℝ ∩ (PI j).boundary ℝ ⊆ {p q}) := by
    rintro ⟨H, C⟩ ⟨J, D⟩ hne
    by_cases hHJ : H = J
    · subst J
      have hCD : C ≠ D := fun h => hne (by cases h; rfl)
      change (P H C).boundary ℝ ∩ (P H D).boundary ℝ ⊆ {p q}
      rw [(hpair H hCD).inter_eq]
      exact empty_subset _
    · have hd : Disjoint H.val J.val :=
        hdisj H.property J.property (fun h => hHJ (Subtype.ext h))
      have hsupp := (hS H.val H.property).1.ac32 q hdegree
        (hS H.val H.property).2.2 (hS J.val J.property).2.2 hd
      exact (inter_subset_inter (hsub H C) (hsub J D)).trans
        (G.ac3X H.val J.val
          (hS H.val H.property).2.2 (hS J.val J.property).2.2 p q hinj hinter hsupp)
  let := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => nI (e i), fun i => PI (e i),
    fun i => ⟨(hP (e i).1 (e i).2).1, (hP (e i).1 (e i).2).2.1⟩, ?_, ?_, ?_⟩
  · rw [hcov]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨e.symm i, ?_⟩
      change x ∈ (PI (e (e.symm i))).boundary ℝ
      rw [e.apply_symm_apply]
      exact hxi
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e i, hxi⟩
  · intro i j hij
    exact hPI (fun h => hij (e.injective h))
  · intro hd
    have ac33 : Pairwise (fun i j : I =>
        Disjoint ((PI i).boundary ℝ) ((PI j).boundary ℝ)) := by
      intro i j hij
      have h := hd (i := e.symm i) (j := e.symm j)
        (fun heq => hij (e.symm.injective heq))
      change Disjoint ((PI (e (e.symm i))).boundary ℝ)
        ((PI (e (e.symm j))).boundary ℝ) at h
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      exact h
    apply G.ac3T p (S : Set (SimpleGraph V))
      (fun H hH => (hS H hH).1) hcover
    intro H hH J hJ hHJ
    rw [hunion ⟨H, hH⟩, hunion ⟨J, hJ⟩]
    refine disjoint_iUnion_left.mpr (fun C => disjoint_iUnion_right.mpr (fun D => ?_))
    exact ac33 (i := ⟨⟨H, hH⟩, C⟩) (j := ⟨⟨J, hJ⟩, D⟩)
      (fun heq => hHJ (congrArg (fun i : I => i.1.val) heq))
end SimpleGraph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qz E]
def cpa (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) : Set (Finset E) :=
  {e | e ∈ K.faces ∧ e.cwz (fun v => decide (0 < A v))}
noncomputable def dtv (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ) :
    SimpleGraph (K.cpa A) :=
  K.toPreAbstractSimplicialComplex.i45 (fun v => decide (0 < A v))
theorem iOi (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) (e : K.cpa A) :
    A.aJR e.val := by
  apply (A.dtw e.val ?_).mpr e.property.2
  intro v hv
  exact hreg v (K.down_closed e.property.1 (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v))
noncomputable def cpb (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) (e : K.cpa A) : E :=
  A.bum e.val (K.iOi A hreg e)
theorem mIx (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) (e : K.cpa A) :
    K.cpb A hreg e ∈ convexHull ℝ (e.val : Set E) ∧
      A (K.cpb A hreg e) = 0 :=
  A.dix e.val (K.iOi A hreg e)
theorem qRm (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) :
    Function.Injective (K.cpb A hreg) := by
  intro e f hef
  apply Subtype.ext
  have he := K.mIx A hreg e
  have hf := K.mIx A hreg f
  exact K.ac4g A hreg e.property.1 f.property.1
    e.property.2.card f.property.2.card he.1 (hef ▸ hf.1) he.2
theorem mIu (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hK : K.faces.Finite) : (K.cpa A).Finite :=
  hK.subset (fun _ he => he.1)
theorem acUl (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (k9 : ∀ e ∈ K.faces, e.card = 2 →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (e : K.cpa A) : ((K.dtv A).neighborSet e).ncard = 2 :=
  K.toPreAbstractSimplicialComplex.qRl _
    (fun e he hc => k9 e he hc.card) e
theorem kec (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) {e f : K.cpa A}
    (hef : (K.dtv A).Adj e f) :
    ∃ t ∈ K.faces, t.card = 3 ∧ e.val ⊆ t ∧ f.val ⊆ t ∧
      segment ℝ (K.cpb A hreg e) (K.cpb A hreg f) =
        convexHull ℝ (t : Set E) ∩ {x | A x = 0} := by
  obtain ⟨hne, t, ht, hcard, het, hft⟩ := hef
  refine ⟨t, ht, hcard, het, hft, ?_⟩
  apply A.njV
    (K.iOi A hreg e)
    (K.iOi A hreg f) hcard
  · intro v hv
    exact hreg v (K.down_closed ht (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))
  · exact het
  · exact hft
  · exact fun h => hne (Subtype.ext h)
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
open scoped unitInterval
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
  {K : SimplicialComplex ℝ E} {f g : E → F}
theorem acIp {r t : ℝ} (hr : 0 < r) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t + t * r := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · simp [← h]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos h hr)
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology ContDiff
namespace ContinuousAffineMap
variable {E F : Type*} [Qb E] [Qe ℝ E] [CompleteSpace E]
  [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
theorem acHL (a : F →ᴬ[ℝ] E)
    {Q : F → E →L[ℝ] F} (hQ : Ql ℝ ∞ Q)
    (hnorm : ∀ x, Function.RightInverse a.contLinear (Q x))
    {C S : Set F} (hC : Qi C) (hSC : S ⊆ C)
    {W : Set (E →L[ℝ] F)} (hW : IsOpen W) (hQW : MapsTo Q C W)
    {G : E → E →L[ℝ] F} {V : Set E} (hV : V ∈ 𝓝ˢ (a '' S))
    (hG : Qp G V)
    (aSm : ∀ z ∈ V, ∀ᶠ w in 𝓝 z, w - z ∈ (G z).ker → G w = G z)
    (sO : ∀ x ∈ S, (fun v => G (a v)) =ᶠ[𝓝 x] Q) :
    ∃ U : Set E, IsOpen U ∧ a '' C ⊆ U ∧
      ∃ g : E → E →L[ℝ] F, Qs ℝ ∞ g U ∧
        (∀ x ∈ C, ∀ᶠ v in 𝓝 x, g (a v) = Q v) ∧
        (∀ y ∈ U, Function.RightInverse a.contLinear (g y) ∧ g y ∈ W) ∧
        (∀ y ∈ U, ∀ᶠ w in 𝓝 y, w - y ∈ (g y).ker → g w = g y) ∧
        G =ᶠ[𝓝ˢ (a '' S)] g := by
  obtain ⟨e, he, hzero, hi⟩ := a.acHu hQ hnorm 0 hC
  let g : E → E →L[ℝ] F := fun y => Q (e.symm y).1
  have hg : Qs ℝ ∞ g e.target := hQ.comp_contDiffOn hi.fst
  have he0 (x : F) : e (x, 0) = a x := by rw [he, a.rFl]
  have hbase (x : F) (hx : x ∈ C) : ∀ᶠ v in 𝓝 x, g (a v) = Q v := by
    have hn : ∀ᶠ v in 𝓝 x, (v, (0 : (Q 0).ker)) ∈ e.source :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (e.open_source.mem_nhds (hzero x hx))
    filter_upwards [hn] with v hv
    have h := e.left_inv hv
    rw [he0] at h
    change Q (e.symm (a v)).1 = Q v
    rw [h]
  let U := e.target ∩ g ⁻¹' W
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage e.open_target hW
  refine ⟨U, hU, ?_, g, hg.mono inter_subset_left, hbase, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← he0]
      exact e.map_source (hzero x hx)
    · change g (a x) ∈ W
      rw [(hbase x hx).self_of_nhds]
      exact hQW hx
  · exact fun y hy => ⟨hnorm (e.symm y).1, hy.2⟩
  · intro y hy
    filter_upwards [a.acHM Q 0 hnorm e he hy.1] with w hw hwy
    exact congrArg Q (hw hwy)
  · apply eventually_nhdsSet_iff_forall.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact a.acHN Q 0 hnorm e he (hzero x (hSC hx))
      (mem_nhdsSet_iff_forall.mp hV (a x) ⟨x, hx, rfl⟩) hG aSm (sO x hx)
end ContinuousAffineMap
end
section
open Set ContinuousLinearMap
open scoped Topology ContDiff
variable {X E F : Type*} [Qb X] [Qe ℝ X]
  [FiniteDimensional ℝ X] [Qb E] [Qq ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qq ℝ F]
  [FiniteDimensional ℝ F]
theorem Continuous.acIa
    {f : X → E →L[ℝ] F} (hf : Qh f) (J : F →L[ℝ] E)
    (hframe : ∀ x, Function.RightInverse J (f x)) (n : ℕ∞)
    {C S U : Set X} (hC : Qi C) (hS : IsClosed S) (hU : U ∈ 𝓝ˢ S)
    (hfU : Qs ℝ n f U) (A : Set E)
    (adx : ∀ x ∈ C, (f x).ker.aHD A) :
    ∃ g : X → E →L[ℝ] F, Ql ℝ n g ∧
      (∀ x, Function.RightInverse J (g x)) ∧ g =ᶠ[𝓝ˢ S] f ∧
      ∀ x ∈ C, (g x).ker.aHD A := by
  obtain ⟨O, hO, hSO, hOU⟩ := mem_nhdsSet_iff_exists.mp hU
  obtain ⟨D, hDS, hD, hDO⟩ := exists_mem_nhdsSet_isClosed_subset
    (hO.mem_nhdsSet.mpr hSO) hS
  obtain ⟨g, hg, hgn, hgeq, hgt⟩ := hf.acH4 J hframe n
    hC hD (hO.mem_nhdsSet.mpr hDO) (hfU.mono hOU) A adx
  exact ⟨g, hg, hgn, Filter.mem_of_superset hDS (fun x hx => hgeq hx), hgt⟩
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem rHk (A : E →ᵃ[ℝ] ℝ)
    {q : E} (hq : A q = 0) {s : Set E} (hs : s.Nonempty)
    {β c : ℝ} (hβ : 0 < β) (hAs : ∀ x ∈ s, A x = β) (hc : c ∈ Icc 0 β) :
    convexHull ℝ (insert q s) ∩ {x | A x = c} =
      homothety q (c / β) '' convexHull ℝ s := by
  have hbase (y : E) (hy : y ∈ convexHull ℝ s) : A y = β :=
    convexHull_min hAs ((convex_singleton β).affine_preimage A) hy
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    rw [convexHull_insert hs] at hx
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have haq : a = q := mem_singleton_iff.mp ha
    subst a
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨t, _, rfl⟩ := hxy
    change A (lineMap q y t) = c at hAx
    have ht : t = c / β := (eq_div_iff hβ.ne').mpr (by
      simpa only [A.apply_lineMap, hq, hbase y hy, lineMap_apply_ring', sub_zero, add_zero]
        using hAx)
    exact ⟨y, hy, by rw [homothety_eq_lineMap, ← ht]⟩
  · rintro ⟨y, hy, rfl⟩
    rw [homothety_eq_lineMap]
    refine ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_insert _ _))
      (convexHull_mono (subset_insert q s) hy)
      (lineMap_mem_segment ℝ q y
        ⟨div_nonneg hc.1 hβ.le, (div_le_one hβ).mpr hc.2⟩), ?_⟩
    change A (lineMap q y (c / β)) = c
    rw [A.apply_lineMap, hq, hbase y hy, lineMap_apply_ring', sub_zero, add_zero,
      div_mul_cancel₀ c hβ.ne']
theorem rJr (A : E →ᵃ[ℝ] ℝ) {q w v : E}
    (hq : A q = 0) (hw : A w = 0) {β c : ℝ} (hβ : 0 < β) (hβv : β < A v)
    (hc : c ∈ Icc 0 β) :
    convexHull ℝ (insert q ({A.as1 w v β, A.as1 q v β} : Set E)) ∩
        {x | A x = c} =
      homothety q (c / β) '' segment ℝ (A.as1 w v β) (A.as1 q v β) := by
  rw [← convexHull_pair]
  apply A.rHk hq (by simp) hβ _ hc
  intro x hx
  rcases hx with rfl | rfl
  · exact A.fy9 (by rw [hw]; exact (hβ.trans hβv).ne') β
  · exact A.fy9 (by rw [hq]; exact (hβ.trans hβv).ne') β
theorem rJs (A : E →ᵃ[ℝ] ℝ) {q : E} (hq : A q = 0)
    {β : ℝ} (hβ : β ≠ 0) (u : E) (c : ℝ) :
    homothety q (c / β) (A.as1 q u β) = A.as1 q u c := by
  rw [homothety_eq_lineMap, lineMap_apply_module', as1, as1, hq, sub_zero,
    sub_zero, add_sub_cancel_right, smul_smul, div_mul_cancel₀ c hβ]
theorem acQD (A : E →ᵃ[ℝ] ℝ) {q u v : E}
    (hq : A q = 0) {β c : ℝ} (hβ : 0 < β) (hβu : β < A u) (hβv : β < A v)
    (hc : c ∈ Ioc 0 β) :
    convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = c} =
      homothety q (c / β) ''
        (convexHull ℝ (insert q ({u, v} : Set E)) ∩ {x | A x = β}) := by
  rw [A.g0k (by rw [hq]; exact hc.1)
      (hc.2.trans_lt hβu) (hc.2.trans_lt hβv),
    A.g0k (by rwa [hq]) hβu hβv, image_segment,
    A.rJs hq hβ.ne', A.rJs hq hβ.ne']
end AffineMap
end
section
open Set NormedSpace
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E] [Qz E]
  [Qb F] [Qe ℝ F] [Qz F]
  {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}
theorem rFw
    (aS4 : ∀ s ∈ K.faces, Qr ℝ ((↑) : s → E))
    (b73 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ s ∈ L.faces, Qr ℝ ((↑) : s → F))
    (bjP : InjOn (NormedSpace.normalize : F → F) L.space)
    (v : E → F) (hv0 : v 0 = 0)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F)) :
    ∀ s ∈ (K.aNl aS4 b73).faces,
      ∃ t ∈ (L.aNl a51 bjP).faces, v '' (s : Set E) ⊆ (t : Set F) := by
  intro s hs
  rcases hs.2 with he | n8
  · refine ⟨{0}, dJm a51 bjP, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      by_contra hx0
      have hmem := Finset.mem_erase.mpr ⟨hx0, hx⟩
      rw [he] at hmem
      exact Finset.notMem_empty x hmem
    simp [hx0, hv0]
  · obtain ⟨t, ht, hst⟩ := hv _ n8
    refine ⟨insert (0 : F) t, e29 a51 bjP ht, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simp [hx0, hv0]
    · exact Finset.mem_insert_of_mem (hst ⟨x, Finset.mem_erase.mpr ⟨hx0, hx⟩, rfl⟩)
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
theorem rFx (K : SimplicialComplex ℝ E)
    (L : SimplicialComplex ℝ F) (hK : K.faces.Finite)
    (aS4 : ∀ s ∈ K.faces, Qr ℝ ((↑) : s → E))
    (b73 : InjOn (NormedSpace.normalize : E → E) K.space)
    (a51 : ∀ s ∈ L.faces, Qr ℝ ((↑) : s → F))
    (bjP : InjOn (NormedSpace.normalize : F → F) L.space)
    (v : E → F) (w : F → E) (hv0 : v 0 = 0) (hw0 : w 0 = 0)
    (hv : ∀ s ∈ K.faces, ∃ t ∈ L.faces, v '' (s : Set E) ⊆ (t : Set F))
    (hw : ∀ t ∈ L.faces, ∃ s ∈ K.faces, w '' (t : Set F) ⊆ (s : Set E))
    (hleft : LeftInvOn w v K.vertices) (hright : RightInvOn w v L.vertices) :
    ∃ (f : E → F) (g : F → E)
      (e : (K.aNl aS4 b73).space ≃ₜ (L.aNl a51 bjP).space),
      (K.aNl aS4 b73).n9 f ∧
      (L.aNl a51 bjP).n9 g ∧
      EqOn f v (K.aNl aS4 b73).vertices ∧
      EqOn g w (L.aNl a51 bjP).vertices ∧
      (∀ x : (K.aNl aS4 b73).space, (e x : F) = f x) ∧
      (∀ y : (L.aNl a51 bjP).space, (e.symm y : E) = g y) := by
  apply (K.aNl aS4 b73).gWJ
    (L.aNl a51 bjP) (cU2 hK aS4 b73) v w
    (rFw aS4 b73 a51 bjP v hv0 hv)
    (rFw a51 bjP aS4 b73 w hw0 hw)
  · intro x hx
    rw [kt1] at hx
    rcases hx with hx | hx
    · rw [hx, hv0, hw0]
    · exact hleft hx
  · intro y hy
    rw [kt1] at hy
    rcases hy with hy | hy
    · rw [hy, hw0, hv0]
    · exact hright hy
end Geometry.SimplicialComplex
end
section
open Set Filter ContinuousLinearMap ContinuousMap
open scoped Topology ContDiff
variable {X Y E F : Type*} [Qb X] [Qe ℝ X]
  [FiniteDimensional ℝ X] [Qb Y]
  [Qb E] [Qq ℝ E]
  [FiniteDimensional ℝ E] [Qb F] [Qq ℝ F]
  [FiniteDimensional ℝ F]
theorem Continuous.acIs
    {f : X × Y → E →L[ℝ] F} (hf : Qh f) (J : F →L[ℝ] E)
    (hframe : ∀ z, Function.RightInverse J (f z))
    {C : Set X} (hC : Qi C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    {P : Set Y} (hP : Qi P) (A : Set E)
    [ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse J Q ∧
      Q.ker.aHD A}]
    (cW : ∀ x ∈ frontier C, ∀ p ∈ P, (f (x, p)).ker.aHD A) :
    ∃ g : C(X × Y, E →L[ℝ] F), (∀ z, Function.RightInverse J (g z)) ∧
      (g : X × Y → E →L[ℝ] F) =ᶠ[𝓝ˢ ((interior C)ᶜ ×ˢ interior P)] f ∧
      ∀ z ∈ C ×ˢ P, (g z).ker.aHD A := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  let T : Set (E →L[ℝ] F) :=
    {Q | Function.RightInverse J Q ∧ Q.ker.aHD A}
  let : ContractibleSpace T :=
    inferInstanceAs (ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse J Q ∧
      Q.ker.aHD A})
  let fP : C(X × P, E →L[ℝ] F) :=
    ⟨fun z => f (z.1, z.2), hf.comp (continuous_id.prodMap continuous_subtype_val)⟩
  let W : Set (E →L[ℝ] F) :=
    {Q | (cXg J (f (0, 0)) Q).ker.aHD A}
  have hW : IsOpen W := niA J (f (0, 0)) (hframe (0, 0)) A
  have aTi (z : X × Y) : f z ∈ W ↔ (f z).ker.aHD A := by
    change (cXg J (f (0, 0)) (f z)).ker.aHD A ↔ _
    rw [gZU J (f (0, 0)) (f z) (hframe z)]
  let U : Set X := fP.curry ⁻¹' {q : C(P, E →L[ℝ] F) | MapsTo q univ W}
  have hU : IsOpen U := (isOpen_setOfPred_mapsTo isCompact_univ hW).preimage fP.curry.continuous
  have hCU : frontier C ⊆ U := by
    intro x hx p _
    exact (aTi (x, p)).mpr (cW x hx p p.property)
  obtain ⟨g, heq, hgt⟩ := fP.acIt
    hC hc hi hU hCU T (fun x hx p =>
      ⟨hframe (x, p), (aTi (x, p)).mp (hx.2 (mem_univ p))⟩)
  have hgn (z : X × P) : Function.RightInverse J (g z) := by
    by_cases hx : z.1 ∈ C
    · exact (hgt z.1 hx z.2).1
    · rw [show g z = fP z from
        heq.self_of_nhdsSet z.1 (fun hxi => hx (interior_subset hxi)) z.2]
      exact hframe (z.1, z.2)
  let D : Set (X × Y) := univ ×ˢ P
  have hD : IsClosed D := isClosed_univ.prod hP.isClosed
  let k : D → X × P := fun z => (z.1.1, ⟨z.1.2, z.2.2⟩)
  have hk : Qh k :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  let gD : C(D, E →L[ℝ] F) := g.comp ⟨k, hk⟩
  obtain ⟨G, hGn, aQ4⟩ := gD.rFz hD J (f (0, 0)) (hframe (0, 0))
    (fun z => hgn (k z))
  have bsS (x : X) (p : P) : G (x, (p : Y)) = g (x, p) :=
    aQ4 ⟨(x, (p : Y)), mem_univ x, p.property⟩
  obtain ⟨O, hO, hCO, bnl⟩ := eventually_nhdsSet_iff_exists.mp heq
  have hOS : O ×ˢ interior P ∈ 𝓝ˢ ((interior C)ᶜ ×ˢ interior P) :=
    (hO.prod isOpen_interior).mem_nhdsSet.mpr (prod_mono hCO Subset.rfl)
  refine ⟨G, hGn, ?_, ?_⟩
  · filter_upwards [hOS] with z hz
    rw [bsS z.1 ⟨z.2, interior_subset hz.2⟩]
    exact bnl z.1 hz.1 ⟨z.2, interior_subset hz.2⟩
  · intro z hz
    rw [bsS z.1 ⟨z.2, hz.2⟩]
    exact (hgt z.1 hz.1 ⟨z.2, hz.2⟩).2
end
section
open Set NormedSpace Geometry
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qb E] [Qe ℝ E]
def bVf (A : AbstractSimplicialComplex ι) (v : ι → E) : Prop :=
  Function.Injective v ∧ ∃ L : SimplicialComplex ℝ E,
    L.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)} ∧
    (∀ t ∈ L.faces, Qr ℝ ((↑) : t → E)) ∧
    InjOn (NormedSpace.normalize : E → E) L.space
abbrev aKx (A : AbstractSimplicialComplex ι) (E : Type*)
    [Qb E] [Qe ℝ E] := {v : ι → E // A.bVf v}
variable {A : AbstractSimplicialComplex ι} {v : ι → E}
private theorem rFA {L : SimplicialComplex ℝ E}
    (q7 : L.faces = {t : Finset E | ∃ s ∈ A.faces, (t : Set E) = v '' (s : Set ι)}) :
    L.vertices = range v := by
  ext y
  constructor
  · intro hy
    change {y} ∈ L.faces at hy
    rw [q7] at hy
    obtain ⟨s, _, he⟩ := hy
    have hmem : y ∈ v '' (s : Set ι) := he ▸ (by simp : y ∈ ({y} : Finset E))
    obtain ⟨i, _, hi⟩ := hmem
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩
    change {v i} ∈ L.faces
    rw [q7]
    exact ⟨{i}, A.singleton_mem i, by simp⟩
theorem bVf.ne_zero (hv : A.bVf v) (i : ι) : v i ≠ 0 := by
  obtain ⟨L, q7, hlin, _⟩ := hv.2
  have agu : v i ∈ L.vertices := by
    rw [rFA q7]
    exact mem_range_self i
  intro hi
  apply (hlin {v i} agu).b8f
  simp [hi]
theorem bVf.rFy (hv : A.bVf v)
    (r : E → ℝ) (hr : ∀ i, 0 < r (v i)) :
    A.bVf (fun i => r (v i) • v i) := by
  classical
  obtain ⟨L, q7, hlin, hinj⟩ := hv.2
  have aeu := rFA q7
  have hpos : ∀ x ∈ L.vertices, 0 < r x := by
    intro x hx
    rw [aeu] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hr i
  have cLA := SimplicialComplex.rFB hinj r hpos
  refine ⟨fun i j hij => hv.1 (cLA ?_ ?_ hij), L.cxv hlin hinj r hpos, ?_,
    fun _ hs => SimplicialComplex.rFC hlin hinj r hpos hs,
    SimplicialComplex.rFD hlin hinj r hpos⟩
  · rw [aeu]
    exact mem_range_self i
  · rw [aeu]
    exact mem_range_self j
  · ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [q7] at hu
      obtain ⟨s, hs, hus⟩ := hu
      exact ⟨s, hs, by simp only [Finset.coe_image, hus, Set.image_image]⟩
    · rintro ⟨s, hs, hts⟩
      refine ⟨s.image v, ?_, ?_⟩
      · rw [q7]
        exact ⟨s, hs, Finset.coe_image⟩
      · apply Finset.coe_injective
        simpa only [Finset.coe_image, Set.image_image] using hts.symm
theorem bVf.normalize (hv : A.bVf v) :
    A.bVf (fun i => NormedSpace.normalize (v i)) :=
  hv.rFy (fun x => ‖x‖⁻¹) (fun i => inv_pos.mpr (norm_pos_iff.mpr (hv.ne_zero i)))
end AbstractSimplicialComplex
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem aJR.rLw {A B : E →ᵃ[ℝ] ℝ} {e : Finset E}
    (he : A.aJR e)
    (hzero : ∀ x ∈ convexHull ℝ (e : Set E), A x = 0 ↔ B x = 0) :
    B.aJR e := by
  have hp := A.dix e he
  apply B.mIv he.card ?_ hp.1 ((hzero _ hp.1).mp hp.2)
  intro v hv hBv
  exact he.ne_zero hv ((hzero v (subset_convexHull ℝ (e : Set E) hv)).mpr hBv)
theorem acWp {A B : E →ᵃ[ℝ] ℝ} {e : Finset E}
    (hA : A.aJR e) (hB : B.aJR e)
    (hzero : ∀ x ∈ convexHull ℝ (e : Set E), A x = 0 ↔ B x = 0) :
    A.bum e hA = B.bum e hB := by
  have hp := B.dix e hB
  exact (aJR.existsUnique A hA).unique (A.dix e hA)
    ⟨hp.1, (hzero _ hp.1).mpr hp.2⟩
end AffineMap
end
section
open Set
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
theorem rLf (P : Polygon E n) (hP : P.vH)
    (hinj : Function.Injective P) (a b : Fin n)
    (ahd : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b}) (j : Fin n) :
    segment ℝ (P a) (P b) ∩ P.edgeSet ℝ j ⊆
      convexHull ℝ ({P a, P b} ∩ (P.aq4 j : Set E)) := by
  classical
  intro x hx
  have arW := ahd ⟨hx.1, mem_iUnion.mpr ⟨j, hx.2⟩⟩
  rcases arW with rfl | arW
  · apply subset_convexHull ℝ _
    refine ⟨by simp, ?_⟩
    have hi := (P.aVV hP hinj a j).mp hx.2
    rcases hi with rfl | hi
    · simp [aq4]
    · simp [aq4, hi]
  · have hxb : x = P b := arW
    subst x
    apply subset_convexHull ℝ _
    refine ⟨by simp, ?_⟩
    have hi := (P.aVV hP hinj b j).mp hx.2
    rcases hi with rfl | hi
    · simp [aq4]
    · simp [aq4, hi]
theorem rLc (P : Polygon E n)
    (hP : P.vH) (hinj : Function.Injective P) (a b : Fin n)
    (ahd : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b})
    {s t : Set E}
    (hs : (∃ i, s = (P.aq4 i : Set E)) ∨ s = {P a, P b})
    (ht : (∃ i, t = (P.aq4 i : Set E)) ∨ t = {P a, P b}) :
    convexHull ℝ s ∩ convexHull ℝ t ⊆ convexHull ℝ (s ∩ t) := by
  rcases hs with ⟨i, rfl⟩ | rfl <;> rcases ht with ⟨j, rfl⟩ | rfl
  · simpa only [← brM] using hP i j
  · simpa only [convexHull_pair, ← brM, inter_comm] using
      P.rLf hP hinj a b ahd i
  · simpa only [convexHull_pair, ← brM] using
      P.rLf hP hinj a b ahd j
  · simp only [inter_self, Subset.rfl]
theorem rKZ (P : Polygon E n)
    (hP : P.vH) (hinj : Function.Injective P) (a b : Fin n)
    (ahd : segment ℝ (P a) (P b) ∩ P.boundary ℝ ⊆ {P a, P b})
    {m : ℕ} (Q : Polygon E m)
    (hQ : ∀ i, (∃ j, (Q.aq4 i : Set E) = (P.aq4 j : Set E)) ∨
      (Q.aq4 i : Set E) = {P a, P b}) : Q.vH := by
  intro i j
  rw [Q.brM, Q.brM]
  exact P.rLc hP hinj a b ahd (hQ i) (hQ j)
end Polygon
end
section
open Set
namespace Polygon
private theorem rLd {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {i j : Fin (n + 3)} (hne : j ≠ i) {q : ℝ × ℝ}
    (hqj : q ∈ P.edgeSet ℝ j) (hqi : q ∈ P.edgeSet ℝ i) :
    q = P i ∨ q = P (finRotate (n + 3) i) := by
  by_cases hv : q ∈ range P
  · obtain ⟨k, rfl⟩ := hv
    exact Or.imp (congrArg P) (congrArg P) ((P.aVV hP hinj k i).mp hqi)
  · exact (hne (P.dKD hP hinj hv hqj hqi)).elim
theorem rKE {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (i : Fin (n + 3))
    (aeH : P ((finRotate (n + 3)).symm i) = (1, 0)) (hcenter : P i = (0, 0))
    (hnext : P (finRotate (n + 3) i) = (0, 1)) {h : ℝ} (hh : h ≤ 1)
    (aeu : ∀ j, ¬ (0 < (P j).1 ∧ 0 < (P j).2 ∧ (P j).1 + (P j).2 < h)) :
    Disjoint {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < h} (P.boundary ℝ) := by
  apply Set.disjoint_left.mpr
  intro q hq hqb
  obtain ⟨j, hqj⟩ := mem_iUnion.mp hqb
  have acW : segment ℝ (P j) (P (finRotate (n + 3) j)) = P.edgeSet ℝ j := by
    rw [edgeSet, affineSegment_eq_segment]
  have hji : j ≠ i := by
    rintro rfl
    have hmem : q ∈ segment ℝ (0, 0) (0, 1) := by
      simpa only [edgeSet, affineSegment_eq_segment, hcenter, hnext] using hqj
    have hx : q.1 = 0 := by
      simpa only [segment_same, mem_singleton_iff] using
        (Prod.segment_subset (𝕜 := ℝ) (0, 0) (0, 1) hmem).1
    exact hq.1.ne' hx
  have kvr : j ≠ (finRotate (n + 3)).symm i := by
    rintro rfl
    have hmem : q ∈ segment ℝ (1, 0) (0, 0) := by
      simpa only [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply,
        aeH, hcenter] using hqj
    have hy : q.2 = 0 := by
      simpa only [segment_same, mem_singleton_iff] using
        (Prod.segment_subset (𝕜 := ℝ) (1, 0) (0, 0) hmem).2
    exact hq.2.1.ne' hy
  have horigin : (0, 0) ∉ P.edgeSet ℝ j := by
    rw [← hcenter, P.aVV hP hinj]
    rintro (hij | hij)
    · exact hji hij.symm
    · apply kvr
      simpa only [Equiv.symm_apply_apply] using
        (congrArg (finRotate (n + 3)).symm hij).symm
  have kO : ∀ r ∈ segment ℝ (P j) (P (finRotate (n + 3) j)),
      ¬ ((r.1 = 0 ∧ 0 ≤ r.2 ∧ r.2 < h) ∨ (r.2 = 0 ∧ 0 ≤ r.1 ∧ r.1 < h)) := by
    intro r hr mJ
    have hrj : r ∈ P.edgeSet ℝ j := acW ▸ hr
    rcases mJ with ⟨hx, hry, hrh⟩ | ⟨hy, hrx, hrh⟩
    · have hri : r ∈ P.edgeSet ℝ i := by
        rw [edgeSet, affineSegment_eq_segment, hcenter, hnext]
        refine ⟨1 - r.2, r.2, by linarith, hry, by ring, ?_⟩
        ext <;> simp [hx]
      rcases rLd P hP hinj hji hrj hri with heq | heq
      · exact horigin (by simpa only [heq, hcenter] using hrj)
      · have hy1 : r.2 = 1 := by rw [heq, hnext]
        linarith
    · have hri : r ∈ P.edgeSet ℝ ((finRotate (n + 3)).symm i) := by
        rw [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply, aeH, hcenter]
        refine ⟨r.1, 1 - r.1, hrx, by linarith, by ring, ?_⟩
        ext <;> simp [hy]
      rcases rLd P hP hinj kvr hrj hri with heq | heq
      · have hx1 : r.1 = 1 := by rw [heq, aeH]
        linarith
      · exact horigin (by simpa only [heq, Equiv.apply_symm_apply, hcenter] using hrj)
  rcases bbn.acNS (acW.symm ▸ hqj) hq.1 hq.2.1 hq.2.2 kO with
    hj | hj
  · exact aeu j hj
  · exact aeu (finRotate (n + 3) j) hj
end Polygon
end
section
open Set
namespace Polygon
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F] {n : ℕ}
theorem acVB (P : Polygon E n) (Q : Polygon F n)
    (hn : 3 ≤ n) (hP : P.vH) (hinj : Function.Injective P)
    (f : E → F) (hf : InjOn f (P.boundary ℝ)) (hQ : ∀ i, Q i = f (P i))
    (u6 : ∀ i, Q.edgeSet ℝ i = f '' P.edgeSet ℝ i) : Q.vH := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have j6 (v i : Fin (k + 3)) (hvi : P v ∈ P.edgeSet ℝ i) :
      f (P v) ∈ (Q.aq4 i : Set F) := by
    rcases (P.aVV hP hinj v i).mp hvi with h | h
    · rw [h]
      simp [aq4, hQ]
    · rw [h]
      simp [aq4, hQ]
  intro i j x hx
  by_cases hij : i = j
  · subst j
    rw [inter_self, ← Q.brM]
    exact hx.1
  · obtain ⟨y, hy, hyx⟩ := (u6 i) ▸ hx.1
    obtain ⟨z, hz, hzx⟩ := (u6 j) ▸ hx.2
    have hzy : z = y := hf (mem_iUnion.mpr ⟨j, hz⟩) (mem_iUnion.mpr ⟨i, hy⟩)
      (hzx.trans hyx.symm)
    subst z
    have hyv : y ∈ range P := by
      by_contra h
      exact hij (P.dKD hP hinj h hy hz)
    obtain ⟨v, rfl⟩ := hyv
    exact hyx ▸ subset_convexHull ℝ _ ⟨j6 v i hy, j6 v j hz⟩
end Polygon
end
section
open Set
namespace Polygon
variable {E : Type*} [Qb E] [Qe ℝ E] {n : ℕ}
omit [Qb E] [Qe ℝ E] in
theorem c6i (P : Polygon E (n + 3))
    (hinj : Function.Injective P) (i : Fin (n + 3)) :
    P i ≠ P (finRotate (n + 3) i) := by
  intro h
  have hi := (hinj h).symm
  rw [finRotate_apply] at hi
  have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
    (show i + 1 = i + 0 by simpa only [add_zero] using hi)
  have hv := congrArg Fin.val h1
  norm_num at hv
theorem nld (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {i j : Fin (n + 3)} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb : b ∈ Ico (0 : ℝ) 1)
    (he : AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) a =
      AffineMap.lineMap (P j) (P (finRotate (n + 3) j)) b) : i = j ∧ a = b := by
  let x := AffineMap.lineMap (P i) (P (finRotate (n + 3) i)) a
  have hxi : x ∈ P.edgeSet ℝ i := ⟨a, ⟨ha.1, ha.2.le⟩, rfl⟩
  have hxj : x ∈ P.edgeSet ℝ j := ⟨b, ⟨hb.1, hb.2.le⟩, he.symm⟩
  have fO (k l : Fin (n + 3)) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
      (hkt : P k = AffineMap.lineMap (P l) (P (finRotate (n + 3) l)) t) : k = l := by
    have hkl := (P.aVV hP hinj k l).mp
      (show P k ∈ P.edgeSet ℝ l from ⟨t, ⟨ht.1, ht.2.le⟩, hkt.symm⟩)
    apply hkl.resolve_right
    intro hk
    have ht1 : t = 1 := AffineMap.lineMap_injective ℝ (P.c6i hinj l)
      (by rw [AffineMap.lineMap_apply_one]; exact hkt.symm.trans (congrArg P hk))
    exact ht.2.ne ht1
  have hij : i = j := by
    by_cases hxv : x ∈ range P
    · obtain ⟨k, hk⟩ := hxv
      exact (fO k i a ha hk).symm.trans (fO k j b hb (hk.trans he))
    · exact P.dKD hP hinj hxv hxi hxj
  subst j
  exact ⟨rfl, AffineMap.lineMap_injective ℝ (P.c6i hinj i) he⟩
end Polygon
end
section
open Set Filter
open scoped Topology
namespace Polygon
variable {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
  (hP : P.vH) (hinj : Function.Injective P)
include hP hinj
theorem rJ7 {q : ℝ × ℝ} (hq : q ∈ P.boundary ℝ) :
    ∃ e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (e q).2 = 0 ∧
      ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔ (e x).2 = 0 := by
  by_cases hqv : q ∈ range P
  · obtain ⟨i, rfl⟩ := hqv
    have hn (j : Fin (n + 3)) : finRotate (n + 3) j ≠ j := by
      rw [finRotate_apply]
      intro h
      have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [add_zero] using h)
      have hval := congrArg Fin.val h1
      change 1 % (n + 3) = 0 at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact Nat.one_ne_zero hval
    have hp : (finRotate (n + 3)).symm i ≠ i := by
      intro h
      exact hn i (by simpa only [Equiv.apply_symm_apply] using
        (congrArg     (finRotate (n + 3)) h).symm)
    have hinter : segment ℝ (P ((finRotate (n + 3)).symm i)) (P i) ∩
        segment ℝ (P i) (P (finRotate (n + 3) i)) ⊆ {P i} := by
      simpa only [edgeSet, Equiv.apply_symm_apply, affineSegment_eq_segment] using
        (P.i4F hP hinj ((finRotate (n + 3)).symm i)).subset
    obtain ⟨e, he, hlocal⟩ := acJ4
      (hinj.ne hp) (hinj.ne (hn i)) hinter
    refine ⟨e, he, ?_⟩
    filter_upwards [P.nk9 hP hinj i, hlocal] with x hx hy
    exact hx.trans (by simpa only [edgeSet, Equiv.apply_symm_apply,
      affineSegment_eq_segment] using hy)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    obtain ⟨e, he, hlocal⟩ := bbn.rGc
      (show q ∈ segment ℝ (P i) (P (finRotate (n + 3) i)) by
        simpa only [edgeSet, affineSegment_eq_segment] using hi)
      (fun h => hqv ⟨i, h.symm⟩) (fun h => hqv ⟨_, h.symm⟩)
    refine ⟨e, he, ?_⟩
    filter_upwards [P.kvg hP hinj hqv hi, hlocal] with x hx hy
    exact hx.trans (by simpa only [edgeSet, affineSegment_eq_segment] using hy)
theorem rKk :
    (P.boundary ℝ).fy8 :=
  Set.acLb
    (fun _ hq => P.rJ7 hP hinj hq)
end Polygon
end
section
open Set Filter
open scoped Topology
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem Wbtw.mK2 {a q b : E} (h : Wbtw ℝ a q b) :
    segment ℝ a q ∩ segment ℝ q b = {q} := by
  by_cases hab : a = b
  · have hq : q = a := by simpa only [hab, wbtw_self_iff] using h
    simp [hab, hq]
  obtain ⟨t, ht, rfl⟩ := h
  have hl : segment ℝ a (AffineMap.lineMap a b t) =
      AffineMap.lineMap a b '' Icc (0 : ℝ) t := by
    rw [← segment_eq_Icc ht.1, image_segment]
    simp only [AffineMap.lineMap_apply_zero]
  have hr : segment ℝ (AffineMap.lineMap a b t) b =
      AffineMap.lineMap a b '' Icc t (1 : ℝ) := by
    rw [← segment_eq_Icc ht.2, image_segment]
    simp only [AffineMap.lineMap_apply_one]
  rw [hl, hr, ← image_inter (AffineMap.lineMap_injective ℝ hab)]
  have hi : Icc (0 : ℝ) t ∩ Icc t 1 = {t} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · exact fun hx => le_antisymm hx.1.2 hx.2.1
    · rintro rfl
      exact ⟨⟨ht.1, le_rfl⟩, ⟨le_rfl, ht.2⟩⟩
  rw [hi, image_singleton]
namespace Polygon
variable {n : ℕ}
theorem fwl (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {q : E} (hq : q ∈ P.boundary ℝ) :
    ∃ u v : E, u ≠ q ∧ v ≠ q ∧
      segment ℝ q u ∩ segment ℝ q v = {q} ∧
      segment ℝ q u ∪ segment ℝ q v ⊆ P.boundary ℝ ∧
      ∀ᶠ x in 𝓝 q, x ∈ P.boundary ℝ ↔
        x ∈ segment ℝ q u ∪ segment ℝ q v := by
  by_cases hqv : q ∈ range P
  · obtain ⟨i, rfl⟩ := hqv
    have hn (j : Fin (n + 3)) : finRotate (n + 3) j ≠ j := by
      rw [finRotate_apply]
      intro h
      have h1 : (1 : Fin (n + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [add_zero] using h)
      have hval := congrArg Fin.val h1
      change 1 % (n + 3) = 0 at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact Nat.one_ne_zero hval
    have hp : (finRotate (n + 3)).symm i ≠ i := by
      intro h
      exact hn i (by simpa only [Equiv.apply_symm_apply] using
        (congrArg     (finRotate (n + 3)) h).symm)
    have he : P.edgeSet ℝ ((finRotate (n + 3)).symm i) =
        segment ℝ (P i) (P ((finRotate (n + 3)).symm i)) := by
      simp only [edgeSet, affineSegment_eq_segment, Equiv.apply_symm_apply]
      exact segment_symm _ _ _
    have hf : P.edgeSet ℝ i = segment ℝ (P i) (P (finRotate (n + 3) i)) :=
      affineSegment_eq_segment _ _ _
    refine ⟨_, _, hinj.ne hp, hinj.ne (hn i), ?_, ?_, ?_⟩
    · rw [← he, ← hf]
      simpa only [Equiv.apply_symm_apply] using
        P.i4F hP hinj ((finRotate (n + 3)).symm i)
    · rw [← he, ← hf]
      exact union_subset (subset_iUnion (fun j => P.edgeSet ℝ j) _)
        (subset_iUnion (fun j => P.edgeSet ℝ j) _)
    · simpa only [he, hf] using P.nk9 hP hinj i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hq
    have hqi : Wbtw ℝ (P i) q (P (finRotate (n + 3) i)) := by
      apply mem_segment_iff_wbtw.mp
      simpa only [edgeSet, affineSegment_eq_segment] using hi
    have hsplit : segment ℝ q (P i) ∪ segment ℝ q (P (finRotate (n + 3) i)) =
        P.edgeSet ℝ i := by
      rw [segment_symm ℝ q (P i), hqi.iMu]
      exact (affineSegment_eq_segment _ _ _).symm
    refine ⟨P i, P (finRotate (n + 3) i), fun h => hqv ⟨i, h⟩,
      fun h => hqv ⟨_, h⟩, ?_, ?_, ?_⟩
    · rw [segment_symm ℝ q (P i)]
      exact hqi.mK2
    · rw [hsplit]
      exact subset_iUnion (fun j => P.edgeSet ℝ j) i
    · rw [hsplit]
      exact P.kvg hP hinj hqv hi
end Polygon
end
section
open Set Filter bbn
open scoped Topology
namespace Polygon
theorem acUi {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) (hnv : P.cjG) :
    ∃ a ∈ (P.boundary ℝ)ᶜ, ∃ b ∈ (P.boundary ℝ)ᶜ,
      P.aV3 a - P.aV3 b = 1 ∨
      P.aV3 a - P.aV3 b = -1 := by
  obtain ⟨q, hqi, hreg, abZ⟩ := P.rKr hP hinj hnv 0
  have hqv : q ∉ range P := by
    rintro ⟨j, rfl⟩
    exact hreg j rfl
  have ahG := (ccR (hnv 0)).mp (show
      q ∈ segment ℝ (P 0) (P (finRotate (n + 3) 0)) by
    simpa only [edgeSet, affineSegment_eq_segment] using hqi)
  let d := b8k (P 0).1 q - b8k (P (finRotate (n + 3) 0)).1 q
  have hd : d = 1 ∨ d = -1 := by
    rcases mem_uIcc.mp ahG.1 with h | h
    · have hb := lt_of_le_of_ne h.2 (hreg _)
      left
      norm_num only [d, b8k, if_pos h.1, if_neg (not_le_of_gt hb)]
    · have ha := lt_of_le_of_ne h.2 (hreg _)
      right
      norm_num only [d, b8k, if_pos h.1, if_neg (not_le_of_gt ha)]
  have hlocal : ∀ᶠ y in 𝓝 q.2, (q.1, y) ∈ P.boundary ℝ ↔ y = q.2 := by
    have hc : Qh (fun y : ℝ => (q.1, y)) := continuous_const.prodMk continuous_id
    filter_upwards [(hc.tendsto q.2).eventually
      (P.kvg hP hinj hqv hqi)] with y hy
    rw [hy, edgeSet, affineSegment_eq_segment, ccR (hnv 0)]
    simpa only [ahG.1, true_and] using
      (show y = height (P 0) (P (finRotate (n + 3) 0)) q.1 ↔ y = q.2 by rw [ahG.2])
  have iJ := (P.rKs hnv hqi abZ).and hlocal
  obtain ⟨l, hl, hli, hlb⟩ := ((frequently_lt_nhds q.2).and_eventually iJ).exists
  obtain ⟨u, hu, hui, hub⟩ := ((frequently_gt_nhds q.2).and_eventually iJ).exists
  refine ⟨(q.1, l), fun h => hl.ne (hlb.mp h),
    (q.1, u), fun h => hu.ne' (hub.mp h), ?_⟩
  simp only [if_pos hl, mul_one] at hli
  simp only [if_neg (not_lt_of_ge hu.le), mul_zero, add_zero] at hui
  rw [hli, hui]
  change P.aV3 q + d - P.aV3 q = 1 ∨
    P.aV3 q + d - P.aV3 q = -1
  omega
end Polygon
end
section
open Set
namespace AffineMap
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qz E]
theorem acTm (A : E →ᵃ[ℝ] ℝ) {s : Finset E} (hs : s.card = 3)
    {α β : ℝ} (hreg : ∀ z ∈ s, A z < α ∨ β < A z)
    (nZ : (convexHull ℝ (s : Set E) ∩ {x | A x ∈ Icc α β}).Nonempty) :
    ∃ v u w, s = {v, u, w} ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧
      ((A v < α ∧ β < A u ∧ β < A w) ∨ (β < A v ∧ A u < α ∧ A w < α)) := by
  classical
  obtain ⟨x, hx, hAx⟩ := nZ
  have kui : ¬ ∀ z ∈ s, A z < α := by
    intro h
    exact (not_lt_of_ge hAx.1)
      (convexHull_min h ((convex_Iio α).affine_preimage A) hx)
  have acVL : ¬ ∀ z ∈ s, β < A z := by
    intro h
    exact (not_lt_of_ge hAx.2)
      (convexHull_min h ((convex_Ioi β).affine_preimage A) hx)
  obtain ⟨v, u, w, hvu, hvw, huw, rfl⟩ := Finset.card_eq_three.mp hs
  have cHf : ({v, u, w} : Finset E) = {w, v, u} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hswap : ({v, u, w} : Finset E) = {u, v, w} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rcases hreg v (by simp) with hv | hv <;>
    rcases hreg u (by simp) with hu | hu <;>
    rcases hreg w (by simp) with hw | hw
  · exfalso
    apply kui
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · exact ⟨w, v, u, cHf, hvw.symm, huw.symm, hvu, Or.inr ⟨hw, hv, hu⟩⟩
  · exact ⟨u, v, w, hswap, hvu.symm, huw, hvw, Or.inr ⟨hu, hv, hw⟩⟩
  · exact ⟨v, u, w, rfl, hvu, hvw, huw, Or.inl ⟨hv, hu, hw⟩⟩
  · exact ⟨v, u, w, rfl, hvu, hvw, huw, Or.inr ⟨hv, hu, hw⟩⟩
  · exact ⟨u, v, w, hswap, hvu.symm, huw, hvw, Or.inl ⟨hu, hv, hw⟩⟩
  · exact ⟨w, v, u, cHf, hvw.symm, huw.symm, hvu, Or.inl ⟨hw, hv, hu⟩⟩
  · exfalso
    apply acVL
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
end AffineMap
namespace Finset
theorem nkY {V : Type*} [Qz V] {e : Finset V}
    (he : e.card = 2) {v u w : V} (hes : e ⊆ {v, u, w}) :
    e = {v, u} ∨ e = {v, w} ∨ e = {u, w} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he
  have ha : a = v ∨ a = u ∨ a = w := by
    simpa only [mem_insert, mem_singleton] using hes (mem_insert_self a {b})
  have hb : b = v ∨ b = u ∨ b = w := by
    simpa only [mem_insert, mem_singleton] using hes (mem_insert_of_mem (mem_singleton_self b))
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all only [ne_eq, not_true_eq_false, pair_comm, true_or, or_true]
end Finset
end
section
open Set Metric
open scoped Pointwise
theorem ac2X
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F] (hdim : 2 < Module.finrank ℝ (E × F))
    {r a b : ℝ} (hr : 0 ≤ r) (hra : r < a) (hb : 0 < b) :
    IsSimplyConnected ((ball (0 : E) a ×ˢ ball (0 : F) b) \
      (closedBall (0 : E) r ×ˢ {(0 : F)})) := by
  have ha : 0 < a := hr.trans_lt hra
  let L : (E × F) ≃ₗ[ℝ] E × F :=
    (LinearEquiv.smulOfNeZero ℝ E a ha.ne').prodCongr
      (LinearEquiv.smulOfNeZero ℝ F b hb.ne')
  let H : (E × F) ≃ₜ E × F := L.toContinuousLinearEquiv.toHomeomorph
  let W : Set (E × F) := ball (0 : E) a ×ˢ ball (0 : F) b
  let C : Set (E × F) := closedBall (0 : E) r ×ˢ {(0 : F)}
  let D : Set (E × F) := H ⁻¹' C
  have agg : H '' ball (0 : E × F) 1 = W := by
    change H '' ball ((0 : E), (0 : F)) 1 = W
    rw [← ball_prod_same (0 : E) (0 : F) (1 : ℝ)]
    change Prod.map (fun x : E => a • x) (fun y : F => b • y) ''
      (ball (0 : E) 1 ×ˢ ball (0 : F) 1) = W
    rw [prodMap_image_prod]
    change (a • ball (0 : E) 1) ×ˢ (b • ball (0 : F) 1) = W
    rw [_root_.smul_ball ha.ne', _root_.smul_ball hb.ne']
    simp only [smul_zero, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb, mul_one, W]
  have rNy : H ⁻¹' W = ball (0 : E × F) 1 := by
    rw [← agg, H.injective.preimage_image]
  have hC : Qi C := (isCompact_closedBall (0 : E) r).prod isCompact_singleton
  have hcv : Convex ℝ C := (convex_closedBall (0 : E) r).prod (convex_singleton (0 : F))
  have hC0 : (0 : E × F) ∈ C := ⟨mem_closedBall_self hr, mem_singleton _⟩
  have hCW : C ⊆ W := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := hy
    exact ⟨closedBall_subset_ball hra hx, hy0.symm ▸ mem_ball_self hb⟩
  have hD : Qi D := H.isClosedEmbedding.isCompact_preimage hC
  have brQ : Convex ℝ D := by
    change Convex ℝ (L.toLinearMap ⁻¹' C)
    exact hcv.linear_preimage L.toLinearMap
  have hD0 : (0 : E × F) ∈ D := by
    change L (0 : E × F) ∈ C
    rw [map_zero]
    exact hC0
  have hDb : D ⊆ ball (0 : E × F) 1 := by
    rw [← rNy]
    exact fun _ hx => hCW hx
  have hsc := ac2b
    hdim hD brQ hD0 hDb
  apply (H.isSimplyConnected_preimage (s := W \ C)).mp
  rw [preimage_sdiff, rNy]
  exact hsc
theorem ac2y
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F] (hdim : 2 < Module.finrank ℝ (E × F))
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    IsSimplyConnected ((ball (0 : E) (r + ε) ×ˢ ball (0 : F) ε) \
      (closedBall (0 : E) r ×ˢ {(0 : F)})) :=
  ac2X hdim hr (lt_add_of_pos_right r hε) hε
end
section
open Set
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
theorem Convex.e0X {s : Set E} (hs : Convex ℝ s) :
    s ⊆ closure (_root_.intrinsicInterior ℝ s) := by
  intro x hx
  let A := affineSpan ℝ s
  let p : A := ⟨x, subset_affineSpan ℝ s hx⟩
  let : Nonempty A := ⟨p⟩
  let e := (AffineIsometryEquiv.constVSub ℝ p).symm.toHomeomorph
  let C := e ⁻¹' ((Subtype.val : A → E) ⁻¹' s)
  let f : A.direction → E := fun v => (e v : E)
  have hcv : Convex ℝ C := hs.affine_preimage
    (A.subtype.comp (AffineIsometryEquiv.constVSub ℝ p).symm.toAffineEquiv.toAffineMap)
  have hI : f '' interior C = _root_.intrinsicInterior ℝ s := by
    change (Subtype.val ∘ e) '' interior C = _
    rw [image_comp, e.image_interior, Homeomorph.image_preimage]
    rfl
  have hne : (interior C).Nonempty := by
    rw [← image_nonempty (f := f), hI]
    exact Set.Nonempty.intrinsicInterior hs ⟨x, hx⟩
  have hpC : e.symm p ∈ C := by
    change (e (e.symm p) : E) ∈ s
    simpa only [e.apply_symm_apply] using hx
  have hcl : e.symm p ∈ closure (interior C) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure hpC
  rw [← hI]
  apply image_closure_subset_closure_image
    (continuous_subtype_val.comp e.continuous)
  exact ⟨e.symm p, hcl, congrArg Subtype.val (e.apply_symm_apply p)⟩
theorem Convex.cwx {s U : Set E}
    (hs : Convex ℝ s) (hU : IsOpen U) (hne : (s ∩ U).Nonempty) :
    (_root_.intrinsicInterior ℝ s ∩ U).Nonempty := by
  obtain ⟨x, hxs, hxU⟩ := hne
  obtain ⟨y, hyU, hys⟩ := mem_closure_iff.mp
    (hs.e0X hxs) U hU hxU
  exact ⟨y, hys, hyU⟩
end
section
open Set bc6
namespace Homeomorph
theorem abPz
    {E F ι : Type*} [Qc E] [Qc F]
    {S g : Set E} {T h : Set F} (H : S ≃ₜ T) (G : g ≃ₜ h)
    (hgs : g ⊆ S) (hht : h ⊆ T)
    (aas : ∀ x : g, H ⟨x, hgs x.property⟩ = ⟨G x, hht (G x).property⟩)
    (A : ι → Set E) (B : ι → Set F)
    (hAg : ∀ i, A i ⊆ g) (hBh : ∀ i, B i ⊆ h)
    (hmem : ∀ i (x : g), (x : E) ∈ A i ↔ (G x : F) ∈ B i) :
    ∀ i (x : S), (x : E) ∈ A i ↔ (H x : F) ∈ B i := by
  have r7 := H.aH0 G hgs hht aas
  have hval (x : g) : (H ⟨x, hgs x.property⟩ : F) = G x :=
    congrArg Subtype.val (aas x)
  intro i x
  constructor
  · intro hx
    have hxg := hAg i hx
    have hy := (hmem i ⟨x, hxg⟩).mp hx
    rwa [← hval] at hy
  · intro hy
    have hxg := (r7 x).mpr (hBh i hy)
    apply (hmem i ⟨x, hxg⟩).mpr
    rwa [← hval]
theorem abPB
    {E : Type*} [Qc E] {F P : Set E}
    {T : Set ((ℝ × ℝ) × ℝ)} (H : F ≃ₜ T)
    (disk a08 : Bool × Bool → Set E) (A : E → ℝ)
    (ju : ∀ i : Bool,
      disk (i, false) ∪ disk (i, true) = F ∩ {x | bHh i (A x)})
    (ace : a08 (true, false) ∪ a08 (true, true) = P)
    (aMn : ∀ i (x : F), (x : E) ∈ disk i ↔ (H x : (ℝ × ℝ) × ℝ) ∈ region T i)
    (awT : ∀ i (x : F), (x : E) ∈ a08 i ↔ (H x : (ℝ × ℝ) × ℝ) ∈ arc T i) :
    (∀ x : F, 0 ≤ A x ↔ 0 ≤ (H x : (ℝ × ℝ) × ℝ).1.1) ∧
      (∀ x : F, A x ≤ 0 ↔ (H x : (ℝ × ℝ) × ℝ).1.1 ≤ 0) ∧
      ∀ x : F, (x : E) ∈ P ↔ (H x : (ℝ × ℝ) × ℝ).2 = 0 := by
  have hsign (i : Bool) (x : F) :
      bHh i (A x) ↔ bHh i (H x : (ℝ × ℝ) × ℝ).1.1 := by
    have hm : (x : E) ∈ disk (i, false) ∪ disk (i, true) ↔
        (H x : (ℝ × ℝ) × ℝ) ∈ region T (i, false) ∪ region T (i, true) :=
      or_congr (aMn (i, false) x) (aMn (i, true) x)
    rw [ju i, rbP] at hm
    exact ⟨fun hx => (hm.mp ⟨x.property, hx⟩).2,
      fun hx => (hm.mpr ⟨(H x).property, hx⟩).2⟩
  refine ⟨hsign false, hsign true, ?_⟩
  intro x
  have hm : (x : E) ∈ a08 (true, false) ∪ a08 (true, true) ↔
      (H x : (ℝ × ℝ) × ℝ) ∈ arc T (true, false) ∪ arc T (true, true) :=
    or_congr (awT (true, false) x) (awT (true, true) x)
  rw [ace, mY6] at hm
  exact ⟨fun hx => (hm.mp hx).2, fun hx => hm.mpr ⟨(H x).property, hx⟩⟩
end Homeomorph
end
section
open Set
namespace Submodule
variable {E : Type*} [Qb E] [Qq ℝ E]
  [FiniteDimensional ℝ E]
theorem aHD.acXJ {P : Submodule ℝ E} {S C : Set E}
    (hP : P.aHD S) (hC : Convex ℝ C) (hne : C.Nonempty) (hCS : C ⊆ S) :
    Disjoint (affineSpan ℝ C).direction P := by
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior hC hne
  obtain ⟨c, hc, hb⟩ := hP
  apply Submodule.disjoint_def.mpr
  intro x hx hxp
  obtain ⟨r, hr, hrp⟩ := f6M hp hx
  have h := hb _ (hCS hrp) p (hCS (intrinsicInterior_subset hp))
  rw [add_sub_cancel_right,
    P.starProjection_eq_self_iff.mpr (P.smul_mem r hxp), sub_self, norm_zero] at h
  have hn : ‖r • x‖ = 0 := by nlinarith only [h, hc, norm_nonneg (r • x)]
  exact (smul_eq_zero.mp (norm_eq_zero.mp hn)).resolve_left hr.ne'
end Submodule
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qq ℝ E]
  [FiniteDimensional ℝ E]
theorem nix (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {P : Submodule ℝ E}
    (hP : P.aHD K.space) :
    Disjoint (affineSpan ℝ (s : Set E)).direction P := by
  have hne := (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull (𝕜 := ℝ)
  simpa only [affineSpan_convexHull] using hP.acXJ
    (convex_convexHull ℝ _) hne (convexHull_subset_space hs)
end Geometry.SimplicialComplex
end
section
open Set
open scoped Pointwise
namespace LinearMap
variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
theorem acXy (Q : E →ₗ[ℝ] F) {S T : Set E}
    (hQ : InjOn Q S)
    (jg : ∀ x ∈ T, ∀ y ∈ T,
      ∃ r : ℝ, 0 < r ∧ ∃ u ∈ S, ∃ v ∈ S, u - v = r • (x - y)) :
    InjOn Q T := by
  intro x hx y hy he
  obtain ⟨r, hr, u, hu, v, hv, huv⟩ := jg x hx y hy
  have hzero : Q (u - v) = 0 := by
    rw [huv, map_smul, map_sub, he, sub_self, smul_zero]
  have huv' : u = v := hQ hu hv (sub_eq_zero.mp (by simpa only [map_sub] using hzero))
  have abK : r • (x - y) = 0 := by rw [← huv, huv', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp abK).resolve_left hr.ne')
end LinearMap
namespace Set
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [AddCommGroup F] [Module ℝ F]
theorem rLU {C S : Set E} {p : E}
    (hp : p ∈ intrinsicInterior ℝ C) (ab8 : ∀ q ∈ C, StarConvex ℝ q S)
    (Q : E →ₗ[ℝ] F) :
    InjOn Q (S + ((affineSpan ℝ C).direction : Set E)) ↔ InjOn Q S := by
  constructor
  · intro h
    apply h.mono
    intro x hx
    exact ⟨x, hx, 0, (affineSpan ℝ C).direction.zero_mem, add_zero x⟩
  · intro h
    exact Q.acXy h (fun _ hx _ hy =>
      acXz hp ab8 hx hy)
end Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qz E] [AddCommGroup F] [Module ℝ F]
theorem acXA (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (Q : E →ₗ[ℝ] F) :
    InjOn Q ((K.ags s).space +
      ((affineSpan ℝ (s : Set E)).direction : Set E)) ↔
      InjOn Q (K.ags s).space := by
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (Finset.coe_nonempty.mpr (K.nonempty_of_mem_faces hs)).convexHull
  obtain ⟨p, hp⟩ := Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _) hne
  simpa only [affineSpan_convexHull] using Set.rLU hp
    (fun _ hq => K.gWB s hq) Q
end Geometry.SimplicialComplex
end
section
open Set
namespace AffineBasis
variable {ι E : Type*} [Finite ι] [Qb E] [Qe ℝ E]
theorem m6U (b : AffineBasis ι ℝ E)
    {s : Set ι} {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (b '' s)))
    {j : ι} (hj : j ∈ s) : 0 < b.coord j x := by
  have hxC := intrinsicInterior_subset hx
  have hjC := subset_convexHull ℝ (b '' s) (mem_image_of_mem b hj)
  have hnonneg := ((b.nlV s x).mp hxC).1 j
  by_contra hpos
  have hzero : b.coord j x = 0 := le_antisymm (not_lt.mp hpos) hnonneg
  have hl : x - b j ∈ (affineSpan ℝ (convexHull ℝ (b '' s))).direction :=
    (affineSpan ℝ _).vsub_mem_direction (subset_affineSpan ℝ _ hxC)
      (subset_affineSpan ℝ _ hjC)
  obtain ⟨r, hr, aJy⟩ := Set.f6M hx hl
  have acYv := ((b.nlV s _).mp aJy).1 j
  have he : b.coord j (r • (x - b j) + x) = -r := by
    change b.coord j (r • (x -ᵥ b j) +ᵥ x) = -r
    rw [AffineMap.map_vadd, map_smul, AffineMap.linearMap_vsub, hzero, b.coord_apply_eq]
    simp
  rw [he] at acYv
  linarith
theorem eBW (b : AffineBasis ι ℝ E)
    {x : E} (hx : x ∈ intrinsicInterior ℝ (convexHull ℝ (range b))) :
    x ∈ interior (convexHull ℝ (range b)) := by
  rw [b.interior_convexHull]
  intro j
  exact b.m6U
    (s := univ) (by simpa using hx) (mem_univ j)
end AffineBasis
end
section
open Set
variable {ι : Type*} [Fintype ι]
theorem nlS {η : ℝ} {q : ι → ℝ}
    (hq : q ∈ affineSpan ℝ (diz ι η)) : ∑ i, q i = 1 := by
  refine affineSpan_induction hq (fun r hr => hr.2) (fun c u v w hu hv hw => ?_)
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    hu, hv, hw, sub_self, mul_zero, zero_add]
variable [Nonempty ι]
theorem rLP {η : ℝ}
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ} :
    q ∈ intrinsicInterior ℝ (diz ι η) ↔
      (∑ i, q i = 1) ∧ ∀ i, η < q i := by
  constructor
  · intro hq
    have hqc := intrinsicInterior_subset hq
    refine ⟨hqc.2, fun i => ?_⟩
    have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let p : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹
    have ku2 : ∀ j, η < p j := by
      intro j
      change η < (Fintype.card ι : ℝ)⁻¹
      rw [inv_eq_one_div, lt_div_iff₀ hn]
      nlinarith [hbound]
    have hp : p ∈ diz ι η := ⟨fun j => (ku2 j).le, by simp [p]⟩
    by_contra hnot
    have he : q i = η := le_antisymm (not_lt.mp hnot) (hqc.1 i)
    have hdir : q - p ∈ (affineSpan ℝ (diz ι η)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan _ _ hqc) (subset_affineSpan _ _ hp)
    obtain ⟨r, hr, hmem⟩ := Set.f6M hq hdir
    have nW := hmem.1 i
    change η ≤ r * (q i - p i) + q i at nW
    rw [he] at nW
    nlinarith [ku2 i]
  · rintro ⟨hsum, hstrict⟩
    have hqc : q ∈ diz ι η := ⟨fun i => (hstrict i).le, hsum⟩
    let A := affineSpan ℝ (diz ι η)
    let qA : A := ⟨q, subset_affineSpan _ _ hqc⟩
    have hcont (i : ι) : Qh (fun r : A => (r : ι → ℝ) i) :=
      (continuous_apply i).comp continuous_subtype_val
    have ho : IsOpen {r : A | ∀ i, η < (r : ι → ℝ) i} := by
      convert isOpen_iInter_of_finite (fun i : ι =>
        isOpen_lt (show Continuous (fun _ : A => η) from continuous_const) (hcont i)) using 1
      ext r
      simp
    refine mem_intrinsicInterior.mpr ⟨qA, mem_interior_iff_mem_nhds.mpr ?_, rfl⟩
    have hmem : qA ∈ {r : A | ∀ i, η < (r : ι → ℝ) i} := hstrict
    apply Filter.mem_of_superset (ho.mem_nhds hmem)
    intro r hr
    exact ⟨fun i => (hr i).le, nlS r.property⟩
theorem rLQ {η : ℝ}
    (hbound : (Fintype.card ι : ℝ) * η < 1) {q : ι → ℝ} :
    q ∈ intrinsicFrontier ℝ (diz ι η) ↔
      q ∈ diz ι η ∧ ∃ i, q i = η := by
  rw [← closure_sdiff_intrinsicInterior (𝕜 := ℝ) (diz ι η),
    (acXp ι η).closure_eq]
  change (q ∈ diz ι η ∧ q ∉ intrinsicInterior ℝ (diz ι η)) ↔ _
  constructor
  · rintro ⟨hq, hn⟩
    have hnot : ¬∀ i, η < q i := fun hi =>
      hn ((rLP hbound).mpr ⟨hq.2, hi⟩)
    obtain ⟨i, hi⟩ := not_forall.mp hnot
    exact ⟨hq, i, le_antisymm (not_lt.mp hi) (hq.1 i)⟩
  · rintro ⟨hq, i, hi⟩
    refine ⟨hq, fun hn => ?_⟩
    have h := ((rLP hbound).mp hn).2 i
    simp only [hi, lt_self_iff_false] at h
end
section
open Set
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem Convex.aazq
    {C : Set E} (hC : Convex ℝ C) (L : E →ᵃ[ℝ] ℝ)
    {p : E} (hp : p ∈ _root_.intrinsicInterior ℝ C) (hpzero : L p = 0)
    (hne : ∃ v ∈ C, L v ≠ 0) :
    p ∈ closure (C ∩ {x | L x < 0}) ∧
      p ∈ closure (C ∩ {x | 0 < L x}) := by
  obtain ⟨v, hv, aom⟩ := hne
  have hpC : p ∈ C := intrinsicInterior_subset hp
  have hdir : p - v ∈ (affineSpan ℝ C).direction :=
    (affineSpan ℝ C).vsub_mem_direction (subset_affineSpan ℝ C hpC)
      (subset_affineSpan ℝ C hv)
  obtain ⟨r, hr, hrC⟩ := Set.f6M hp hdir
  have hrL : L (r • (p - v) + p) = -(r * L v) := by
    change L (r • (p -ᵥ v) +ᵥ p) = -(r * L v)
    rw [L.map_vadd, map_smul, L.linearMap_vsub]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul, hpzero, zero_sub, mul_neg, add_zero]
  have ajv : (∃ x ∈ C, L x < 0) ∧ ∃ y ∈ C, 0 < L y := by
    rcases lt_or_gt_of_ne aom with hneg | hpos
    · refine ⟨⟨v, hv, hneg⟩, ⟨r • (p - v) + p, hrC, ?_⟩⟩
      rw [hrL]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg hr hneg)
    · refine ⟨⟨r • (p - v) + p, hrC, ?_⟩, ⟨v, hv, hpos⟩⟩
      rw [hrL]
      exact neg_neg_of_pos (mul_pos hr hpos)
  obtain ⟨⟨x, hx, hxL⟩, ⟨y, hy, hyL⟩⟩ := ajv
  have hneg := hC.egv L hpC hx (by simpa only [hpzero] using hxL)
  have hpos := hC.eB0 L hpC hy (by simpa only [hpzero] using hyL)
  simpa only [hpzero] using And.intro hneg hpos
theorem Set.qMI
    (s : Finset E) (L : E →ᵃ[ℝ] ℝ) {p : E}
    (hp : p ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    (hpzero : L p = 0) (hne : ∃ v ∈ s, L v ≠ 0) :
    p ∈ closure (convexHull ℝ (s : Set E) ∩ {x | L x < 0}) ∧
      p ∈ closure (convexHull ℝ (s : Set E) ∩ {x | 0 < L x}) := by
  obtain ⟨v, hv, hvL⟩ := hne
  exact (convex_convexHull ℝ (s : Set E)).aazq
    L hp hpzero ⟨v, subset_convexHull ℝ _ hv, hvL⟩
end
section
open Set
namespace PoincareMT.aY
theorem aamh
    {X : Type*} [Qc X] [T2Space X] {S O : Set X}
    (hS : Qi S) (W : (S × unitInterval) ≃ₜ closure O)
    (hO : IsOpen O) (hSC : S ⊆ closure O)
    (hopen : ∀ z, (W z : X) ∈ O ↔ (0 : ℝ) < z.2 ∧ (z.2 : ℝ) < 1)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2) :
    ∃ (HB : S ≃ₜ S) (c : X × ℝ → X),
      Qp c (S ×ˢ Icc (-1 : ℝ) 1) ∧
      Topology.IsEmbedding (fun z : (S ×ˢ Icc (-1 : ℝ) 1 : Set (X × ℝ)) => c z) ∧
      (∀ z : S, c ((z : X),0) = (HB z : X)) ∧
      c '' (S ×ˢ Ioo (-1 : ℝ) 1) = O ∧
      c '' (S ×ˢ Icc (-1 : ℝ) 1) = closure O ∧
      (∀ b : Bool, c '' (S ×ˢ ({if b then (1 : ℝ) else -1} : Set ℝ)) ⊆ frontier O) ∧
      S ⊆ O := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let mid : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  let m : S → S := fun x => ⟨W (x,mid),(hcenter (x,mid)).mpr rfl⟩
  have hm : Function.Bijective m := by
    constructor
    · intro x y hxy
      have hh := congrArg (fun z : S => (z : X)) hxy
      have hW : W (x,mid) = W (y,mid) := Subtype.ext hh
      exact congrArg Prod.fst (W.injective hW)
    · intro x
      let z := W.symm ⟨x,hSC x.property⟩
      have hzx : (W z : X) = x := congrArg Subtype.val (W.apply_symm_apply _)
      have hzt : z.2 = mid := Subtype.ext ((hcenter z).mp (hzx.symm ▸ x.property))
      refine ⟨z.1,Subtype.ext ?_⟩
      change (W (z.1,mid) : X) = x
      rw [←hzt]
      exact hzx
  have hmc : Qh m :=
    ((continuous_subtype_val.comp W.continuous).comp
      (continuous_id.prodMk continuous_const)).subtype_mk _
  let HB : S ≃ₜ S := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m hm) hmc
  let D := S ×ˢ Icc (-1 : ℝ) 1
  have ht (z : D) : ((z : X × ℝ).2+1)/2 ∈ unitInterval := by
    constructor <;> linarith [z.property.2.1,z.property.2.2]
  let p : D → S × unitInterval := fun z => ⟨⟨z.1.1,z.property.1⟩,⟨(z.1.2+1)/2,ht z⟩⟩
  have hp : Qh p := by
    exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((((continuous_snd.comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk _)
  let c : X × ℝ → X := fun z => if hz : z ∈ D then W (p ⟨z,hz⟩) else z.1
  have azf (z : D) : c z = (W (p z) : X) := by simp only [c,dif_pos z.property]
  have hc : Qp c D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert (continuous_subtype_val.comp W.continuous).comp hp using 1
    exact funext azf
  have hi : Function.Injective (fun z : D => c z) := by
    intro z w hzw
    have qLU : p z = p w := W.injective (Subtype.ext
      ((azf z).symm.trans (hzw.trans (azf w))))
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun u : S × unitInterval => (u.1 : X)) qLU
    · have hh := congrArg (fun u : S × unitInterval => (u.2 : ℝ)) qLU
      dsimp [p] at hh
      linarith
  have hemb : Topology.IsEmbedding (fun z : D => c z) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp (hS.prod isCompact_Icc)
    exact hc.domRestrict.isClosedEmbedding hi |>.isEmbedding
  have wL (z : S × unitInterval) :
      c ((z.1 : X),2*(z.2 : ℝ)-1) = (W z : X) := by
    have hzD : ((z.1 : X),2*(z.2 : ℝ)-1) ∈ D :=
      ⟨z.1.property,by linarith [z.2.property.1],by linarith [z.2.property.2]⟩
    rw [azf ⟨_,hzD⟩]
    congr 2
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      dsimp [p]
      ring
  have hSO : S ⊆ O := by
    intro x hx
    let z := W.symm ⟨x,hSC hx⟩
    have hzx : (W z : X) = x := congrArg Subtype.val (W.apply_symm_apply _)
    have aami := (hcenter z).mp (hzx.symm ▸ hx)
    exact hzx ▸ (hopen z).mpr (by rw [aami]; constructor <;> norm_num)
  refine ⟨HB,c,hc,hemb,?_,?_,?_,?_,hSO⟩
  · intro z
    rw [azf ⟨((z : X),0),z.property,by norm_num,by norm_num⟩]
    change (W (p ⟨((z : X),0),_⟩) : X) = (W (z,mid) : X)
    congr 2
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      norm_num [p,mid]
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      have hzD : z ∈ D := ⟨hz.1,hz.2.1.le,hz.2.2.le⟩
      rw [azf ⟨z,hzD⟩]
      apply (hopen _).mpr
      dsimp [p]
      constructor <;> linarith [hz.2.1,hz.2.2]
    · intro x hx
      let z := W.symm ⟨x,subset_closure hx⟩
      have hzx : (W z : X) = x := congrArg Subtype.val (W.apply_symm_apply _)
      have hz := (hopen z).mp (hzx.symm ▸ hx)
      exact ⟨((z.1 : X),2*(z.2 : ℝ)-1),⟨z.1.property,by linarith [hz.1],by linarith [hz.2]⟩,
        (wL z).trans hzx⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact (azf ⟨z,hz⟩).symm ▸ (W (p ⟨z,hz⟩)).property
    · intro x hx
      let z := W.symm ⟨x,hx⟩
      exact ⟨((z.1 : X),2*(z.2 : ℝ)-1),⟨z.1.property,
        by linarith [z.2.property.1],by linarith [z.2.property.2]⟩,
        (wL z).trans (congrArg Subtype.val (W.apply_symm_apply _))⟩
  · intro b
    rintro _ ⟨z,hz,rfl⟩
    have hzt : z.2 = if b then (1 : ℝ) else -1 := hz.2
    have hzD : z ∈ D := ⟨hz.1,by rw [hzt]; cases b <;> norm_num⟩
    rw [azf ⟨z,hzD⟩,frontier,hO.interior_eq]
    refine ⟨(W (p ⟨z,hzD⟩)).property,?_⟩
    intro hx
    have hh := (hopen _).mp hx
    dsimp [p] at hh
    rw [hzt] at hh
    cases b <;> norm_num at hh
end PoincareMT.aY
end
section
open Set Bornology
namespace PoincareMT.aY
theorem qUc
    {X : Type*} [PseudoMetricSpace X] {U V : Set X}
    (hV : IsOpen V) (hVb : IsBounded V)
    (hreg : interior (closure U) = U)
    (hout : IsPreconnected (closure U)ᶜ) (aaJx : ¬ IsBounded (closure U)ᶜ)
    (cW : frontier V ⊆ closure U) : V ⊆ U := by
  have hcover : (closure U)ᶜ ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    · refine Or.inr (fun hcl => hx (cW ?_))
      rw [hV.frontier_eq]
      exact ⟨hcl,hv⟩
  have hdis : Disjoint V (closure V)ᶜ :=
    disjoint_left.mpr (fun _ hx hn => hn (subset_closure hx))
  have aaJy : (closure U)ᶜ ⊆ (closure V)ᶜ := by
    rcases hout.subset_or_subset hV isClosed_closure.isOpen_compl hdis hcover with hh | hh
    · exact False.elim (aaJx (hVb.subset hh))
    · exact hh
  have hsub : V ⊆ closure U := by
    intro x hx
    by_contra hn
    exact aaJy hn (subset_closure hx)
  exact hreg ▸ interior_maximal hsub hV
theorem aaHR
    {X : Type*} [PseudoMetricSpace X] {U V T W C0 C1 : Set X}
    (hU : IsOpen U) (hV : IsOpen V)
    (hUb : IsBounded U) (hVb : IsBounded V)
    (eVS : interior (closure U) = U) (eVN : interior (closure V) = V)
    (dHR : IsPreconnected (closure U)ᶜ) (cGu : IsPreconnected (closure V)ᶜ)
    (mKt : ¬ IsBounded (closure U)ᶜ)
    (mKu : ¬ IsBounded (closure V)ᶜ)
    (hTc : IsPreconnected T)
    (hTU : Disjoint T (frontier U)) (hTV : Disjoint T (frontier V))
    (hUf : frontier U = W ∪ C0) (hVf : frontier V = W ∪ C1)
    (hC0 : C0 ⊆ closure T) (hC1 : C1 ⊆ closure T)
    (hdiff : frontier U ≠ frontier V) :
    Disjoint (closure U) T ∨ Disjoint (closure V) T := by
  have kH {O : Set X} (hO : IsOpen O) (hTO : Disjoint T (frontier O)) :
      T ⊆ O ∨ Disjoint (closure O) T := by
    have hcover : T ⊆ O ∪ (closure O)ᶜ := by
      intro x hx
      by_cases ho : x ∈ O
      · exact Or.inl ho
      · refine Or.inr (fun hcl => disjoint_left.mp hTO hx ?_)
        rw [hO.frontier_eq]
        exact ⟨hcl,ho⟩
    have hdis : Disjoint O (closure O)ᶜ :=
      disjoint_left.mpr (fun _ hx hn => hn (subset_closure hx))
    rcases hTc.subset_or_subset hO isClosed_closure.isOpen_compl hdis hcover with hh | hh
    · exact Or.inl hh
    · exact Or.inr (disjoint_left.mpr (fun x hx ht => hh ht hx))
  rcases kH hU hTU with aaJz | hh
  · rcases kH hV hTV with aaJA | hh
    · have hUV : U ⊆ V := qUc hU hUb
        eVN cGu mKu (by
          rw [hUf]
          exact union_subset (fun x hx => frontier_subset_closure (hVf.symm ▸ Or.inl hx))
            (hC0.trans (closure_mono aaJA)))
      have hVU : V ⊆ U := qUc hV hVb
        eVS dHR mKt (by
          rw [hVf]
          exact union_subset (fun x hx => frontier_subset_closure (hUf.symm ▸ Or.inl hx))
            (hC1.trans (closure_mono aaJz)))
      exact False.elim (hdiff (congrArg frontier (Subset.antisymm hUV hVU)))
    · exact Or.inr hh
  · exact Or.inl hh
end PoincareMT.aY
end
section
open Set Topology
namespace PoincareMT.aY.dKg
variable {ι F : Type*} [Finite ι] [Qc F]
  (S : ι → Set F) (hclosed : ∀ i, IsClosed (S i))
  (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
  (hcover : (⋃ i, S i) = univ)
include hclosed hdisjoint hcover
theorem acG3 (i : ι) : IsClopen (S i) := by
  classical
  have heq : (S i)ᶜ = ⋃ j : {j : ι // j ≠ i}, S j.1 := by
    ext x
    constructor
    · intro hx
      have hu : x ∈ ⋃ j, S j := by rw [hcover]; exact mem_univ x
      obtain ⟨j, hj⟩ := mem_iUnion.mp hu
      have hji : j ≠ i := by intro h; subst j; exact hx hj
      exact mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩
    · rintro hx hi
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (hdisjoint j.property) hj hi
  refine ⟨hclosed i, ?_⟩
  have hc : IsClosed (S i)ᶜ := by
    rw [heq]
    exact isClosed_iUnion_of_finite (fun j => hclosed j.1)
  exact isClosed_compl_iff.mp hc
theorem acGM {Y : Type*} [Qc Y]
    (f : C(F, Y)) (hf : ∀ x, Function.Injective (FundamentalGroup.map f x))
    (i : ι) (x : S i) :
    Function.Injective (FundamentalGroup.map (f.restrict (S i)) x) := by
  change Function.Injective
    (FundamentalGroup.map (f.comp ⟨Subtype.val, continuous_subtype_val⟩) x)
  rw [FundamentalGroup.map_comp]
  exact (hf x).comp
    ((acG3 S hclosed hdisjoint hcover i).bjn x).injective
end PoincareMT.aY.dKg
end
section
open Set
namespace Poincare.Topology
theorem ab8e
    {E X Y : Type*} [Qc E] [Zero E]
    [Qc X] [T2Space X] [Qc Y] [T2Space Y]
    {K : Set E} (hK : Qi K) {r : ℝ} (hr : 0 < r)
    (c : E × ℝ → X)
    (hc : Qp c (K ×ˢ Icc (-r) r))
    (hi : Topology.IsEmbedding (fun z : (K ×ˢ Icc (-r) r : Set (E × ℝ)) => c z))
    (ho : IsOpen (c '' (K ×ˢ Ioo (-r) r)))
    {R : Set X} (hzero : c '' (K ×ˢ ({0} : Set ℝ)) = frontier R)
    (kH : ∀ z ∈ K ×ˢ Icc (-r) r, c z ∈ R ↔ 0 ≤ z.2)
    (q : C(X, Y)) (zW : ∀ z ∈ K ×ˢ Icc (-r) r, q (c z) = q (c (z.1, 0)))
    (theta : Y) {N : Set X} (hSN : R ∩ q ⁻¹' {theta} ⊆ N)
    (aNB : ∀ (x : ↥((R ∩ q ⁻¹' {theta}) \ frontier R))
      (gamma : FundamentalGroup ↥((R ∩ q ⁻¹' {theta}) \ frontier R) x),
      FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hSN)) x gamma = 1 →
      FundamentalGroup.map (ContinuousMap.inclusion sdiff_subset) x gamma = 1) :
    ∀ x : ↥(R ∩ q ⁻¹' {theta}),
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hSN) x) := by
  let S := R ∩ q ⁻¹' {theta}
  let M := S \ frontier R
  let B := (Subtype.val : S → X) ⁻¹' frontier R
  let f : C(S, N) := ContinuousMap.inclusion hSN
  let incl : C(↥Bᶜ, S) := ⟨Subtype.val, continuous_subtype_val⟩
  let m : C(↥Bᶜ, M) := ⟨fun z => ⟨z.val.val, z.val.property, z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hker (x : ↥Bᶜ) (gamma : FundamentalGroup ↥Bᶜ x)
      (hg : FundamentalGroup.map (f.comp incl) x gamma = 1) :
      FundamentalGroup.map incl x gamma = 1 := by
    have h := aNB (m x) (FundamentalGroup.map m x gamma)
    have hN : FundamentalGroup.map (ContinuousMap.inclusion (sdiff_subset.trans hSN))
        (m x) (FundamentalGroup.map m x gamma) = 1 := by
      rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp]
      exact hg
    have hS := h hN
    rw [← MonoidHom.comp_apply, ← FundamentalGroup.map_comp] at hS
    exact hS
  intro x
  obtain ⟨hKt, cS, _, hcS, hiS, hoS, hzS⟩ :=
    ab8f hK hr c hc hi ho hzero kH q zW theta x
  have h := rr3 hKt hr cS hcS hiS hoS f
  rw [hzS] at h
  exact h hker x
end Poincare.Topology
end
section
open Set
namespace PoincareMT.aY.eEP
local notation "P2" => (ℝ × ℝ)
theorem acua
    {I J : Type*} [Finite I] [Finite J]
    (a b : I → P2) (c d : J → P2)
    (hpair : ∀ i j, (segment ℝ (a i) (b i) ∩ segment ℝ (c j) (d j)).Subsingleton) :
    ((⋃ i, segment ℝ (a i) (b i)) ∩ ⋃ j, segment ℝ (c j) (d j)).Finite := by
  apply (Set.finite_iUnion (fun i => Set.finite_iUnion (fun j => (hpair i j).finite))).subset
  rintro p ⟨hpA, hpB⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hpA
  obtain ⟨j, hj⟩ := mem_iUnion.mp hpB
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hi, hj⟩⟩
theorem acue
    {I J : Type*} [Finite I] [Finite J]
    (a b : I → P2) (c d : J → P2) (i : I) (j : J) {p : P2}
    (h : Qr ℝ ![b i - a i, d j - c j])
    (hp : p ∈ openSegment ℝ (a i) (b i) ∩ openSegment ℝ (c j) (d j))
    (hleft : ∀ k, p ∈ segment ℝ (a k) (b k) → k = i)
    (hright : ∀ k, p ∈ segment ℝ (c k) (d k) → k = j)
    {O : Set P2} (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ (F : P2 ≃ᴬ[ℝ] P2) (U : Set P2),
      IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ F 0 = p ∧
      (∀ z, F z ∈ U → (F z ∈ ⋃ k, segment ℝ (a k) (b k) ↔ z.2 = 0)) ∧
      ∀ z, F z ∈ U → (F z ∈ ⋃ k, segment ℝ (c k) (d k) ↔ z.1 = 0) := by
  let Left := ⋃ k : {k : I // k ≠ i}, segment ℝ (a k) (b k)
  let Right := ⋃ k : {k : J // k ≠ j}, segment ℝ (c k) (d k)
  have hclosed (x y : P2) : IsClosed (segment ℝ x y) := by
    simpa only [convexHull_pair] using
      ((Set.finite_singleton y).insert x |>.isCompact_convexHull ℝ).isClosed
  have nfw : IsClosed Left := isClosed_iUnion_of_finite (fun _ => hclosed _ _)
  have nfx : IsClosed Right := isClosed_iUnion_of_finite (fun _ => hclosed _ _)
  let W := O ∩ Leftᶜ ∩ Rightᶜ
  have hW : IsOpen W := (hO.inter nfw.isOpen_compl).inter nfx.isOpen_compl
  have hpW : p ∈ W := by
    refine ⟨⟨hpO, ?_⟩, ?_⟩
    · intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      exact k.property (hleft k hk)
    · intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      exact k.property (hright k hk)
  obtain ⟨F, U, hU, hpU, hUW, hF, fO, kJ⟩ :=
    acuf h hp hW hpW
  refine ⟨F, U, hU, hpU, hUW.trans (inter_subset_left.trans inter_subset_left), hF, ?_, ?_⟩
  · intro z hz
    rw [← fO z hz]
    constructor
    · intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      by_cases hki : k = i
      · exact hki ▸ hk
      · exact False.elim ((hUW hz).1.2 (mem_iUnion.mpr ⟨⟨k, hki⟩, hk⟩))
    · exact fun hh => mem_iUnion.mpr ⟨i, hh⟩
  · intro z hz
    rw [← kJ z hz]
    constructor
    · intro hh
      obtain ⟨k, hk⟩ := mem_iUnion.mp hh
      by_cases hkj : k = j
      · exact hkj ▸ hk
      · exact False.elim ((hUW hz).2 (mem_iUnion.mpr ⟨⟨k, hkj⟩, hk⟩))
    · exact fun hh => mem_iUnion.mpr ⟨j, hh⟩
end PoincareMT.aY.eEP
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY.dh7
open Path.Homotopic.Quotient
variable {X Y : Type*} [Qc X] [Qc Y]
noncomputable def cdx (f : C(X, Y)) (c : Qv X) : Qv Y :=
  ZerothHomotopy.mk (f c.out)
theorem kqG (f : C(X, Y)) (c : Qv X) (x : X)
    (hx : Joined c.out x) : cdx f c = ZerothHomotopy.mk (f x) :=
  Quotient.sound ⟨hx.somePath.map f.continuous⟩
noncomputable def kqH (f : C(X, Y)) (c : Qv X) :
    Path.Homotopic.Quotient (cdx f c).out (f c.out) :=
  cM2 (cdx f c) (f c.out)
    ((e5e _ _).mpr rfl)
noncomputable def ejR (f : C(X, Y)) (c : Qv X) :
    cp7 X c →* cp7 Y (cdx f c) :=
  nca f c.out (kqH f c)
theorem ruy (f : C(X, Y)) (c : Qv X)
    (hf : Function.Injective (FundamentalGroup.map f c.out)) :
    Function.Injective (ejR f c) :=
  accv f c.out (kqH f c) hf
noncomputable def gYD (f : C(X, Y)) (c : Qv X)
    (x : X) (hx : Joined c.out x) : cp7 Y (cdx f c) :=
  ncb f (kqH f c) (cM2 c x hx)
    (cM2 (cdx f c) (f x)
      ((e5e _ _).mpr (kqG f c x hx)))
theorem accw (f : C(X, Y)) (p : C(unitInterval, X))
    (c : Qv X) (h₀ : Joined c.out (p 0)) (h₁ : Joined c.out (p 1)) :
    b3N (f.comp p) (cdx f c) *
        gYD f c (p 1) h₁ =
      gYD f c (p 0) h₀ *
        ejR f c (b3N p c) := by
  have hY₀ := (e5e (cdx f c) (f (p 0))).mpr
    (kqG f c (p 0) h₀)
  have hY₁ := (e5e (cdx f c) (f (p 1))).mpr
    (kqG f c (p 1) h₁)
  unfold b3N cp8
  rw [dKn _ _ _ hY₀ hY₁,
    dKn _ _ _ h₀ h₁]
  exact accx f (kqH f c)
    (cM2 c (p 0) h₀) (cM2 c (p 1) h₁)
    (cM2 (cdx f c) (f (p 0)) hY₀)
    (cM2 (cdx f c) (f (p 1)) hY₁) (mk p.toPath)
open Classical in
theorem ruz (f : C(X, Y)) (p : C(unitInterval, X))
    (c : Qv X) (h₀ : Joined c.out (p 0)) (h₁ : Joined c.out (p 1)) :
    b3N (f.comp p) =
      Pi.mulSingle (cdx f c)
        (gYD f c (p 0) h₀ * ejR f c (b3N p c) *
          (gYD f c (p 1) h₁)⁻¹) := by
  funext d
  by_cases hd : d = cdx f c
  · subst d
    rw [Pi.mulSingle_eq_same]
    exact (eq_mul_inv_iff_mul_eq).mpr (accw f p c h₀ h₁)
  · rw [Pi.mulSingle_eq_of_ne hd]
    apply accj
    exact fun h => hd (h.trans (kqG f c (p 0) h₀).symm)
end PoincareMT.aY.dh7
end
section
open Set
namespace amA
variable {X : Type*} [Qc X] {S C : Set X}
theorem abq1 [SimplyConnectedSpace X]
    [Jb X] [ConnectedSpace S]
    (hS : IsClosed S) (hC : IsOpen C) (H : (S × Ioo (-1 : ℝ) 1) ≃ₜ C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X)) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧
      Disjoint U V ∧ U ∪ V = Sᶜ ∧ frontier U = S ∧ frontier V = S ∧
      ∀ x ∈ Sᶜ, connectedComponentIn Sᶜ x = U ∨ connectedComponentIn Sᶜ x = V := by
  classical
  let s0 : S := Classical.choice inferInstance
  let zp : S × Ioo (-1 : ℝ) 1 := (s0, ⟨1 / 2, by constructor <;> norm_num⟩)
  let zm : S × Ioo (-1 : ℝ) 1 := (s0, ⟨-(1 / 2), by constructor <;> norm_num⟩)
  have hp : 0 < (zp.2 : ℝ) := by norm_num [zp]
  have hm : (zm.2 : ℝ) < 0 := by norm_num [zm]
  have aKQ : (H zp : X) ∈ Sᶜ := (e3J H hbase zp (ne_of_gt hp)).1
  have dfj : (H zm : X) ∈ Sᶜ := (e3J H hbase zm (ne_of_lt hm)).1
  let U := connectedComponentIn Sᶜ (H zp : X)
  let V := connectedComponentIn Sᶜ (H zm : X)
  have hP : range (fwB H) ⊆ U :=
    (rcR H).isPreconnected.subset_connectedComponentIn
      (gWa H zp hp) (rcS H hbase)
  have hM : range (eDR H) ⊆ V :=
    (mZ2 H).isPreconnected.subset_connectedComponentIn
      (ga4 H zm hm) (rcT H hbase)
  have hdisjoint : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro y hyU hyV
    have heq : U = V := (connectedComponentIn_eq hyU).trans (connectedComponentIn_eq hyV).symm
    exact rcU hS hC H hbase zp zm hp hm
      (heq.symm.subset (mem_connectedComponentIn dfj))
  have hSC : S ⊆ C := by
    intro x hx
    have hmem := (H (aT1 ⟨x, hx⟩)).property
    simpa only [hbase] using hmem
  have hunion : U ∪ V = Sᶜ := by
    apply subset_antisymm
    · exact union_subset (connectedComponentIn_subset Sᶜ (H zp : X))
        (connectedComponentIn_subset Sᶜ (H zm : X))
    · intro x hx
      obtain ⟨y, hyD, hyC⟩ :=
        abrf hS ⟨s0.val, s0.property⟩ hC hSC hx
      let z := H.symm ⟨y, hyC⟩
      have hzy : (H z : X) = y := congrArg Subtype.val (H.apply_symm_apply ⟨y, hyC⟩)
      have hzne : (z.2 : ℝ) ≠ 0 := by
        intro hz
        have hyS : y ∈ S := (klE H hbase ⟨y, hyC⟩).mp hz
        exact (connectedComponentIn_subset Sᶜ x hyD) hyS
      rcases lt_or_gt_of_ne hzne with bLR | hzpos
      · have hyV : y ∈ V := hzy ▸ hM (ga4 H z bLR)
        have heq : connectedComponentIn Sᶜ x = V :=
          (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyV).symm
        exact Or.inr (heq.subset (mem_connectedComponentIn hx))
      · have hyU : y ∈ U := hzy ▸ hP (gWa H z hzpos)
        have heq : connectedComponentIn Sᶜ x = U :=
          (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hyU).symm
        exact Or.inl (heq.subset (mem_connectedComponentIn hx))
  have a6F : frontier U = S := by
    refine subset_antisymm (rcV hS aKQ) ?_
    intro x hx
    refine ⟨closure_mono hP (abrg H hbase hx), ?_⟩
    intro hxI
    exact (connectedComponentIn_subset Sᶜ (H zp : X) (interior_subset hxI)) hx
  have a80 : frontier V = S := by
    refine subset_antisymm (rcV hS dfj) ?_
    intro x hx
    refine ⟨closure_mono hM (mZ3 H hbase hx), ?_⟩
    intro hxI
    exact (connectedComponentIn_subset Sᶜ (H zm : X) (interior_subset hxI)) hx
  refine ⟨U, V, hS.isOpen_compl.connectedComponentIn, hS.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr aKQ,
    isConnected_connectedComponentIn_iff.mpr dfj, hdisjoint, hunion, a6F, a80, ?_⟩
  intro x hx
  rcases hunion.symm.subset hx with hxU | hxV
  · exact Or.inl (connectedComponentIn_eq hxU).symm
  · exact Or.inr (connectedComponentIn_eq hxV).symm
end amA
end
section
open Set SignType
namespace amA
def dHV (s : SignTypeˣ) : ℝ := SignType.cast (s : SignType)
private theorem rdi (s : SignType) : sign (SignType.cast s : ℝ) = s := by
  cases s <;> norm_num [SignType.cast, sign_apply]
theorem kcH (s : SignTypeˣ) : dHV s ≠ 0 := by
  intro h
  have hsign := congrArg (fun r : ℝ => sign r) h
  rw [dHV, rdi, sign_zero] at hsign
  exact s.ne_zero hsign
theorem gQ9 (s : SignTypeˣ) (t : ℝ) :
    sign (dHV s * t) = (s : SignType) * sign t := by
  rw [sign_mul, dHV, rdi]
variable {X P : Type*} [Qc X] [Qc P]
noncomputable def qN6 (e : Qd X (P × ℝ)) (s : SignTypeˣ) :
    Qd X (P × ℝ) :=
  e.transHomeomorph ((Homeomorph.refl P).prodCongr
    (Homeomorph.mulLeft₀ (dHV s) (kcH s)))
private theorem absA {S : Set X}
    (e : Qd X (P × ℝ)) (a : S → SignTypeˣ)
    (ha : Qp a ((Subtype.val : S → X) ⁻¹' e.source))
    (x : S) (hx : (x : X) ∈ e.source) :
    ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧ O ⊆ e.source ∧
      ∀ b : S, (b : X) ∈ O → a b = a x := by
  let W := (Subtype.val : S → X) ⁻¹' e.source
  let V := W ∩ a ⁻¹' {a x}
  have hV : IsOpen V := ha.isOpen_inter_preimage
    (e.open_source.preimage continuous_subtype_val) (isOpen_discrete _)
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have hxV : x ∈ V := ⟨hx, rfl⟩
  have xQ : (x : X) ∈ O := by
    change x ∈ (Subtype.val : S → X) ⁻¹' O
    rw [hOV]
    exact hxV
  refine ⟨O ∩ e.source, hO.inter e.open_source, ⟨xQ, hx⟩,
    inter_subset_right, ?_⟩
  intro b hb
  have hbV : b ∈ V := by
    rw [← hOV]
    exact hb.1
  exact hbV.2
end amA
namespace amA.bBp
variable {X P ι : Type*} [Qc X] [Qb P]
  [Qe ℝ P] {S : Set X} (A : bBp P S ι)
theorem rcQ (a : ι → S → SignTypeˣ)
    (ha : ∀ i, Qp (a i) (A.baseSet i))
    (lV : ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
      a j x = A.dtc i j x * a i x) :
    ∃ E : S → Qd X (P × ℝ),
      (∀ x : S, (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0)) ∧
      ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V := by
  classical
  let I := A.indexAt
  let u : S → SignTypeˣ := fun x => a (I x) x
  have hchoose (x : S) : ∃ O : Set X,
      IsOpen O ∧ (x : X) ∈ O ∧ O ⊆ (A.chart (I x)).source ∧
      ∀ b : S, (b : X) ∈ O → a (I x) b = u x :=
    absA (A.chart (I x)) (a (I x)) (ha (I x)) x
      (A.mem_source_at x)
  choose O hO xQ hOA hconst using hchoose
  let E : S → Qd X (P × ℝ) := fun x =>
    qN6 ((A.chart (I x)).restr (O x)) (u x)
  have hsource (i : S) : (E i).source = O i := by
    change ((A.chart (I i)).restr (O i)).source = O i
    rw [OpenPartialHomeomorph.restr_source' _ _ (hO i)]
    exact inter_eq_right.mpr (hOA i)
  have hnormal (i : S) (y : X) :
      (E i y).2 = dHV (u i) * (A.chart (I i) y).2 := rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x
    rw [hsource]
    exact xQ x
  · intro i y hy
    rw [hsource] at hy
    rw [hnormal, mul_eq_zero, or_iff_right (kcH (u i))]
    exact A.pair (I i) y (hOA i hy)
  · intro i j x hx
    have hxi : (x : X) ∈ O i := by simpa only [hsource] using hx.1
    have hxj : (x : X) ∈ O j := by simpa only [hsource] using hx.2
    have hxA : x ∈ A.baseSet (I i) ∩ A.baseSet (I j) :=
      ⟨hOA i hxi, hOA j hxj⟩
    have hu := lV (I i) (I j) x hxA
    rw [hconst i x hxi, hconst j x hxj] at hu
    have huc : (u j : SignType) = A.b3c (I i) (I j) x * (u i : SignType) :=
      congrArg Units.val hu
    obtain ⟨_, T, hT, hxT, _, hsign⟩ := A.f57 (I i) (I j) x hxA
    let V := (A.chart (I i)).source ∩ (A.chart (I i)) ⁻¹' T
    have mEy : A.chart (I i) (x : X) ∈ T := by
      rw [← A.fsO (I i) x hxA.1]
      exact hxT
    refine ⟨V, (A.chart (I i)).isOpen_inter_preimage hT, ⟨hxA.1, mEy⟩, ?_⟩
    intro y hy
    have hyA : y ∈ (A.chart (I i)).source := hy.1
    have f58 := hsign (A.chart (I i) y) hy.2
    change sign (A.chart (I j) ((A.chart (I i)).symm (A.chart (I i) y))).2 =
      A.b3c (I i) (I j) x * sign (A.chart (I i) y).2 at f58
    rw [(A.chart (I i)).left_inv hyA] at f58
    change sign (E i y).2 = sign (E j y).2
    rw [hnormal, hnormal, gQ9, gQ9, f58, huc]
    have hsq : A.b3c (I i) (I j) x * A.b3c (I i) (I j) x = 1 :=
      mul_inv_cancel₀ (A.mEz (I i) (I j) x)
    calc
      _ = (A.b3c (I i) (I j) x * A.b3c (I i) (I j) x) *
          ((u i : SignType) * sign (A.chart (I i) y).2) := by rw [hsq, one_mul]
      _ = _ := by ac_rfl
end amA.bBp
end
section
open Set Metric
namespace Set
variable {X E Y : Type*} [Qc X]
  [Qb E] [Qe ℝ E] [Je E]
  [PseudoMetricSpace Y]
theorem aPk.abqU
    {Q T : Set X} (hpair : aPk E Q (frontier Q))
    (hQ : IsClosed Q) (hT : Qi T) (hTQ : T ⊆ interior Q)
    (F : X → Y) (hF : Qp F Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X ≃ₜ X, EqOn h id (interior Q)ᶜ ∧
      ∀ x ∈ T, ∀ y ∈ T, dist (F (h x)) (F (h y)) < ε := by
  obtain ⟨_, e, he⟩ := hpair
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let j : T → Q := fun x => ⟨x, interior_subset (hTQ x.property)⟩
  have hj : Qh j := continuous_subtype_val.subtype_mk _
  let f : T → E := fun x => (e (j x) : E)
  have hf : Qh f := continuous_subtype_val.comp (e.continuous.comp hj)
  have hfb : range f ⊆ ball (0 : E) 1 := by
    rintro _ ⟨x, rfl⟩
    apply mem_ball_zero_iff.mpr
    have hn : ‖f x‖ ≤ 1 := mem_closedBall_zero_iff.mp (e (j x)).property
    apply lt_of_le_of_ne hn
    intro hnorm
    have cW : (x : X) ∈ frontier Q := (he (j x)).mpr
      (mem_sphere_zero_iff_norm.mpr hnorm)
    exact (mem_frontier_iff_notMem_interior (interior_subset (hTQ x.property))).mp
      cW (hTQ x.property)
  obtain ⟨r, hr, hfr⟩ := exists_pos_lt_subset_ball (by norm_num : (0 : ℝ) < 1)
    (isCompact_range hf).isClosed hfb
  let G : closedBall (0 : E) 1 → Y := fun x => F (e.symm x)
  have hG : Qh G := hF.domRestrict.comp e.symm.continuous
  let z : closedBall (0 : E) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨η, hη, hGη⟩ := Metric.continuousAt_iff.mp (hG.continuousAt (x := z))
    (ε / 2) (half_pos hε)
  obtain ⟨c, iVQ, bAO⟩ := Homeomorph.abqZ (E := E) hr.2 hη
  let g : Q ≃ₜ Q := (e.trans c).trans e.symm
  have a5W (x : Q) (hx : (x : X) ∈ frontier Q) : g x = x := by
    apply e.injective
    change e (e.symm (c (e x))) = e x
    rw [e.apply_symm_apply, iVQ (e x) ((he x).mp hx)]
  let h := g.aY7 hQ a5W
  have jU {x : X} (hx : x ∈ T) :
      F (h x) = G (c (e ⟨x, interior_subset (hTQ hx)⟩)) := by
    rw [show h x = (g ⟨x, interior_subset (hTQ hx)⟩ : X) from
      g.bBo hQ a5W (interior_subset (hTQ hx))]
    rfl
  have cQ {x : X} (hx : x ∈ T) : dist (F (h x)) (G z) < ε / 2 := by
    rw [jU hx]
    apply hGη
    have hxr : ‖(e ⟨x, interior_subset (hTQ hx)⟩ : E)‖ ≤ r :=
      (mem_ball_zero_iff.mp (hfr (mem_range_self (⟨x, hx⟩ : T)))).le
    have hc := bAO (e ⟨x, interior_subset (hTQ hx)⟩) hxr
    simpa only [Subtype.dist_eq, z, dist_zero_right] using hc
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    by_cases hxQ : x ∈ Q
    · exact g.ga1 hQ a5W
        ((mem_frontier_iff_notMem_interior hxQ).mpr hx)
    · exact g.b7E hQ a5W hxQ
  · intro x hx y hy
    have hy' : dist (G z) (F (h y)) < ε / 2 := by
      rw [dist_comm]
      exact cQ hy
    calc
      dist (F (h x)) (F (h y)) ≤ dist (F (h x)) (G z) + dist (G z) (F (h y)) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (cQ hx) hy'
      _ = ε := by ring
end Set
end
section
open Set Metric
namespace Set
variable {E X : Type*} [Qb E] [MetricSpace X]
theorem rdd {A : Set X} (hA : IsClosed A)
    (bz7 : A.Nonempty)
    (aV7 : ∀ U : Set X, IsOpen U → A ⊆ U →
      ∃ K : Set X, Qi K ∧ A ⊆ interior K ∧ K ⊆ U ∧
        aPk E K (frontier K))
    {U : Set X} (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ K : ℕ → Set X, (∀ n, Qi (K n)) ∧
      (∀ n, A ⊆ interior (K n)) ∧ (∀ n, K (n + 1) ⊆ interior (K n)) ∧
      (∀ n, aPk E (K n) (frontier (K n))) ∧ K 0 ⊆ U ∧
      (⋂ n, K n) = A := by
  classical
  let Cells := {K : Set X // Qi K ∧ A ⊆ interior K ∧
    aPk E K (frontier K)}
  have hpos (n : ℕ) : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  have hstep (n : ℕ) (K : Cells) : ∃ L : Cells,
      (L : Set X) ⊆ interior (K : Set X) ∧
      (L : Set X) ⊆ {x | infDist x A < (1 : ℝ) / ((n : ℝ) + 1)} := by
    let W := interior (K : Set X) ∩
      {x | infDist x A < (1 : ℝ) / ((n : ℝ) + 1)}
    have hW : IsOpen W := isOpen_interior.inter
      (isOpen_lt (continuous_infDist_pt A) continuous_const)
    have hAW : A ⊆ W := by
      intro x hx
      refine ⟨K.property.2.1 hx, ?_⟩
      change infDist x A < (1 : ℝ) / ((n : ℝ) + 1)
      rw [infDist_zero_of_mem hx]
      exact hpos n
    obtain ⟨L, hL, hAL, hLW, abtb⟩ := aV7 W hW hAW
    exact ⟨⟨L, hL, hAL, abtb⟩, fun x hx => (hLW hx).1, fun x hx => (hLW hx).2⟩
  choose next hnext hdist using hstep
  obtain ⟨K0, hK0, hAK0, cHg, abtd⟩ := aV7 U hU hAU
  let K : ℕ → Cells := Nat.rec ⟨K0, hK0, hAK0, abtd⟩ (fun n Kn => next n Kn)
  refine ⟨fun n : ℕ => (K n).val, ?_⟩
  refine ⟨fun n => (K n).property.1,
    fun n => (K n).property.2.1, fun n => hnext n (K n),
    fun n => (K n).property.2.2, ?_, ?_⟩
  · change K0 ⊆ U
    exact cHg
  ext x
  constructor
  · intro hx
    by_contra hxA
    have hp : 0 < infDist x A := (hA.notMem_iff_infDist_pos bz7).mp hxA
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hp
    have hxN : x ∈ (K (n + 1) : Set X) := mem_iInter.mp hx (n + 1)
    have hs := hdist n (K n) hxN
    exact lt_asymm hn hs
  · intro hx
    exact mem_iInter.mpr fun n => interior_subset ((K n).property.2.1 hx)
end Set
end
section
open Set
namespace OpenPartialHomeomorph
variable {E X Y : Type*} [Qb E]
  [Qc X] [Qc Y] [T2Space Y]
theorem m0r (e : Qd X Y)
    {Q : Set X} (hQ : Qi Q) (hQs : Q ⊆ e.source)
    (hpair : aPk E Q (frontier Q)) :
    Qi (e '' Q) ∧ aPk E (e '' Q) (frontier (e '' Q)) := by
  have hcompact : Qi (e '' Q) :=
    hQ.image_of_continuousOn (e.continuousOn.mono hQs)
  have himage : e.IsImage Q (e '' Q) := by
    intro x hx
    constructor
    · rintro ⟨z, hz, he⟩
      exact (e.injOn (hQs hz) hx he) ▸ hz
    · intro hxQ
      exact ⟨x, hxQ, rfl⟩
  let H : Q ≃ₜ (e '' Q) := e.homeomorphOfImageSubsetSource hQs rfl
  refine ⟨hcompact, hpair.bnm hcompact.isClosed.frontier_subset H.symm ?_⟩
  intro y
  have hf := himage.frontier (hQs (H.symm y).property)
  have hv : e (H.symm y) = (y : Y) :=
    congrArg Subtype.val (H.apply_symm_apply y)
  rwa [hv] at hf
end OpenPartialHomeomorph
end
section
open Set Metric
namespace Set
variable {E : Type*} [Qb E]
theorem absd {S D : Set E} (hSD : S ⊆ D)
    (H : Qw E ≃ₜ Qw E)
    (hmark : ∀ x, H x ∈ ((↑) : E → Qw E) '' sphere (0 : E) 1 ↔
      x ∈ ((↑) : E → Qw E) '' S)
    (wD : ∀ x, H x ∈ ((↑) : E → Qw E) '' closedBall (0 : E) 1 ↔
      x ∈ ((↑) : E → Qw E) '' D) : aPk E D S := by
  let iD : D ≃ₜ (((↑) : E → Qw E) '' D) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage D
  let iB : closedBall (0 : E) 1 ≃ₜ (((↑) : E → Qw E) '' closedBall (0 : E) 1) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (closedBall (0 : E) 1)
  let G : (((↑) : E → Qw E) '' D) ≃ₜ
      (((↑) : E → Qw E) '' closedBall (0 : E) 1) :=
    H.subtype (fun x => (wD x).symm)
  let F : D ≃ₜ closedBall (0 : E) 1 := (iD.trans G).trans iB.symm
  have hF (x : D) : ((F x : E) : Qw E) = H ((x : E) : Qw E) := by
    have heq := congrArg Subtype.val (iB.apply_symm_apply (G (iD x)))
    change ((F x : E) : Qw E) = H ((x : E) : Qw E) at heq
    exact heq
  refine ⟨hSD, F, ?_⟩
  intro x
  have h := hmark ((x : E) : Qw E)
  rw [← hF x, OnePoint.coe_injective.mem_set_image,
    OnePoint.coe_injective.mem_set_image] at h
  exact h.symm
end Set
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
variable {M : Type*} [Qc M]
def a03 (π : M → auS) :=
  {p : M × ℝ // π p.1 = asV p.2}
namespace a03
variable (π : M → auS)
instance : Qc (a03 π) :=
  inferInstanceAs (Qc {p : M × ℝ // π p.1 = asV p.2})
def projection (a : a03 π) : M := a.val.1
def height (a : a03 π) : ℝ := a.val.2
theorem continuous_projection : Qh (projection π) := continuous_fst.comp continuous_subtype_val
theorem eA6 : Qh (height π) := continuous_snd.comp continuous_subtype_val
omit [Qc M] in
theorem eA7 (a : a03 π) :
    π (projection π a) = asV (height π a) := a.property
omit [Qc M] in
theorem dGF : Function.Surjective (projection π) := by
  intro x
  obtain ⟨t, ht⟩ := eSq (π x)
  exact ⟨⟨(x, t), ht.symm⟩, rfl⟩
theorem mz3 (hπ : Qh π) :
    IsLocalHomeomorph (projection π) := by
  classical
  intro a
  let h := g53 (height π a)
  let e := h.localInverse.toOpenPartialHomeomorph
  let L : M → a03 π := fun x =>
    if hx : π x ∈ e.source then ⟨(x, e (π x)), (h.localInverse_right_inv hx).symm⟩ else a
  have hL (x : M) (hx : π x ∈ e.source) : (L x).val = (x, e (π x)) := by
    simp only [L, dif_pos hx]
  have hsource (b : a03 π) (hb : height π b ∈ e.target) :
      π (projection π b) ∈ e.source := by
    rw [eA7 π b]
    change asV (height π b) ∈ h.choose.target
    rw [h.choose_spec.2 hb]
    exact h.choose.map_source hb
  have hleft (b : a03 π) (hb : height π b ∈ e.target) :
      L (projection π b) = b := by
    apply Subtype.ext
    rw [hL _ (hsource b hb)]
    apply Prod.ext
    · rfl
    change h.localInverse (π (projection π b)) = height π b
    rw [eA7 π b]
    exact h.localInverse_left_inv hb
  let C : Qd (a03 π) M := {
    toFun := projection π
    invFun := L
    source := height π ⁻¹' e.target
    target := π ⁻¹' e.source
    map_source' := hsource
    map_target' := by
      intro x hx
      change (L x).val.2 ∈ e.target
      rw [hL x hx]
      exact e.map_source hx
    left_inv' := hleft
    right_inv' := by
      intro x hx
      change (L x).val.1 = x
      rw [hL x hx]
    open_source := e.open_target.preimage (eA6 π)
    open_target := e.open_source.preimage hπ
    continuousOn_toFun := (continuous_projection π).continuousOn
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (continuous_id.continuousOn.prodMk
        (e.continuousOn.comp hπ.continuousOn (fun _ hx => hx))).congr
      intro x hx
      exact hL x hx }
  exact ⟨C, h.localInverse_mem_target, rfl⟩
instance : AddAction ℤ (a03 π) where
  vadd n a := ⟨(projection π a, height π a + n),
    (eA7 π a).trans (dW7 (height π a) n).symm⟩
  zero_vadd a := by
    apply Subtype.ext
    change (a.val.1, a.val.2 + ((0 : ℤ) : ℝ)) = a.val
    simp only [Int.cast_zero, add_zero]
  add_vadd n m a := by
    apply Subtype.ext
    change (a.val.1, a.val.2 + ((n + m : ℤ) : ℝ)) =
      (a.val.1, (a.val.2 + m) + n)
    simp only [Int.cast_add]
    congr 1
    ring
omit [Qc M] in
theorem qFv (n : ℤ) (a : a03 π) :
    projection π (n +ᵥ a) = projection π a := rfl
omit [Qc M] in
theorem z8P (n : ℤ) (a : a03 π) :
    height π (n +ᵥ a) = height π a + n := rfl
instance : ContinuousConstVAdd ℤ (a03 π) where
  continuous_const_vadd _n :=
    (continuous_projection π |>.prodMk ((eA6 π).add continuous_const)).subtype_mk _
theorem qFw (hπ : Qh π) :
    IsAddQuotientCoveringMap (projection π) ℤ where
  toIsQuotientMap := (mz3 π hπ).isOpenMap.isQuotientMap
    (continuous_projection π) (dGF π)
  apply_eq_iff_mem_orbit := by
    intro a b
    constructor
    · intro hab
      have he : asV (height π a) = asV (height π b) :=
        (eA7 π a).symm.trans ((congrArg π hab).trans (eA7 π b))
      obtain ⟨n, hn⟩ := dG2.mp he
      refine ⟨n, Subtype.ext ?_⟩
      exact Prod.ext hab.symm hn.symm
    · rintro ⟨n, rfl⟩
      rfl
  disjoint a := by
    refine ⟨height π ⁻¹' Ioo (height π a - 1 / 4) (height π a + 1 / 4),
      ((eA6 π).isOpen_preimage _ isOpen_Ioo).mem_nhds
        (by constructor <;> linarith), ?_⟩
    intro n hn
    obtain ⟨b, ⟨d, hd, rfl⟩, hb⟩ := hn
    change height π a - 1 / 4 < height π d + n ∧
      height π d + n < height π a + 1 / 4 at hb
    have hlo : (-1 : ℝ) < n := by linarith [hd.1, hd.2, hb.1, hb.2]
    have hhi : (n : ℝ) < 1 := by linarith [hd.1, hd.2, hb.1, hb.2]
    have hlo' : (-1 : ℤ) < n := by exact_mod_cast hlo
    have bZX : n < (1 : ℤ) := by exact_mod_cast hhi
    omega
theorem qFB [CompactSpace M] (hπ : Qh π) :
    IsProperMap (height π) := by
  have hclosed : IsClosed {p : M × ℝ | π p.1 = asV p.2} :=
    isClosed_eq (hπ.comp continuous_fst)
      (cvV.continuous.comp continuous_snd)
  exact isProperMap_snd_of_compactSpace.comp hclosed.isProperMap_subtypeVal
end a03
end PoincareMT.M38
end
section
noncomputable section
open Set
open scoped BigOperators
universe u v w
namespace Poincare.Topology
private theorem zZV
    {V : Type u} [Fintype V]
    {E : Type v} [AddCommGroup E] [Module Real E]
    (p : V → E) (z : V → Real) (hz : z ∈ stdSimplex Real V) :
    (Fintype.linearCombination Real p) z ∈
      convexHull Real (p '' (bQA z : Set V)) := by
  classical
  let t := bQA z
  have hsum : ∑ v ∈ t, z v = 1 := by
    calc
      ∑ v ∈ t, z v = ∑ v, z v := Finset.sum_subset (Finset.subset_univ t)
        (fun v _ hv => by_contra fun h => hv ((dWQ z v).mpr h))
      _ = 1 := hz.2
  have heval : ∑ v ∈ t, z v • p v = (Fintype.linearCombination Real p) z := by
    change (∑ v ∈ t, z v • p v) = ∑ v, z v • p v
    apply Finset.sum_subset (Finset.subset_univ t)
    intro v _ hv
    have hzero : z v = 0 := by_contra fun h => hv ((dWQ z v).mpr h)
    rw [hzero, zero_smul]
  rw [← heval, ← Finset.centerMass_eq_of_sum_1 _ _ hsum]
  exact t.centerMass_mem_convexHull (fun v _ => hz.1 v) (by rw [hsum]; exact zero_lt_one)
    (fun v hv => Set.mem_image_of_mem p hv)
theorem j8Z
    {E : Type u} [Qb E] [Qe Real E]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : E →ᵃ[Real] F) (U : Set (Finset E))
    (hclosed : ∀ s ∈ U, ∀ t : Finset E, t ⊆ s →
      (∃ x ∈ convexHull Real (t : Set E), A x = 0) → t ∈ U)
    (c : U → E)
    (hc : ∀ i : U, A (c i) = 0 ∧
      ∃ w : E → Real, (∀ v ∈ i.val, 0 < w v) ∧
        (∑ v ∈ i.val, w v) = 1 ∧ (∑ v ∈ i.val, w v • v) = c i)
    (s : U) (x : E) (hx : x ∈ convexHull Real (s.val : Set E)) (hAx : A x = 0) :
    ∃ t : Finset U, t.Nonempty ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
      (∀ i ∈ t, i.val ⊆ s.val) ∧ x ∈ convexHull Real (c '' (t : Set U)) := by
  classical
  let L : (s.val → Real) →ₗ[Real] E := Fintype.linearCombination Real Subtype.val
  let B := A.comp L.toAffineMap
  let J := dWR B (Finset.univ : Finset s.val)
  let gPh (i : J) : Finset E := i.val.image Subtype.val
  have qBe (i : J) : gPh i ⊆ s.val := by
    intro v hv
    obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
    exact v'.property
  have zZW (i : J) : gPh i ∈ U := by
    have hz := qBf B (Finset.univ : Finset s.val) i
    apply hclosed s s.property (gPh i) (qBe i)
    refine ⟨L (gPi B Finset.univ i), ?_, hz.1.2.2⟩
    have h := zZV Subtype.val
      (gPi B (Finset.univ : Finset s.val) i) hz.1.1
    change L (gPi B (Finset.univ : Finset s.val) i) ∈
      convexHull Real (gPh i : Set E)
    simpa only [gPh, L, hz.2, Finset.coe_image] using h
  let idx (i : J) : U := ⟨gPh i, zZW i⟩
  have qBg : Monotone idx := by
    intro i j hij
    exact Finset.image_subset_image hij
  choose cw hcw zZX zZY using fun i : J => (hc (idx i)).2
  let zc (i : J) (v : s.val) : Real := if v ∈ i.val then cw i v.val else 0
  have qBh (i : J) (v : s.val) : 0 < zc i v ↔ v ∈ i.val := by
    by_cases hv : v ∈ i.val
    · simp only [zc, if_pos hv, hv, iff_true]
      exact hcw i v (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    · simp only [zc, if_neg hv, hv, lt_self_iff_false]
  have qBi (i : J) (v : s.val) : 0 ≤ zc i v := by
    dsimp [zc]
    split_ifs with hv
    · exact (hcw i v (Finset.mem_image.mpr ⟨v, hv, rfl⟩)).le
    · exact le_rfl
  have zZZ (i : J) : ∑ v : s.val, zc i v = 1 := by
    have hsum : ∑ v ∈ i.val, cw i v.val = 1 := by
      have h := zZX i
      change (∑ v ∈ i.val.image Subtype.val, cw i v) = 1 at h
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at h
      exact h
    calc
      ∑ v : s.val, zc i v = ∑ v ∈ i.val, zc i v :=
        (Finset.sum_subset (Finset.subset_univ i.val)
          (fun v _ hv => by simp only [zc, if_neg hv])).symm
      _ = ∑ v ∈ i.val, cw i v.val :=
        Finset.sum_congr rfl (fun v hv => if_pos hv)
      _ = 1 := hsum
  have qBj (i : J) : L (zc i) = c (idx i) := by
    have hval : ∑ v ∈ i.val, cw i v.val • (v : E) = c (idx i) := by
      have h := zZY i
      change (∑ v ∈ i.val.image Subtype.val, cw i v • v) = c (idx i) at h
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.val_injective h)] at h
      exact h
    change (∑ v : s.val, zc i v • (v : E)) = c (idx i)
    calc
      ∑ v : s.val, zc i v • (v : E) = ∑ v ∈ i.val, zc i v • (v : E) :=
        (Finset.sum_subset (Finset.subset_univ i.val)
          (fun v _ hv => by simp only [zc, if_neg hv, zero_smul])).symm
      _ = ∑ v ∈ i.val, cw i v.val • (v : E) :=
        Finset.sum_congr rfl (fun v hv => by rw [show zc i v = cw i v.val from if_pos hv])
      _ = c (idx i) := hval
  have hzc (i : J) : zc i ∈ eft B Finset.univ ∧
      bQA (zc i) = i.val := by
    refine ⟨⟨⟨qBi i, zZZ i⟩, Finset.subset_univ _, ?_⟩, ?_⟩
    · change A (L (zc i)) = 0
      rw [qBj]
      exact (hc (idx i)).1
    · ext v
      rw [dWQ]
      exact ⟨fun h => (qBh i v).mp (lt_of_le_of_ne (qBi i v) (Ne.symm h)),
        fun h => ne_of_gt ((qBh i v).mpr h)⟩
  obtain ⟨w, hw, bDH, a94⟩ := Finset.mem_convexHull'.mp hx
  let z : s.val → Real := fun v => w v.val
  have zZ0 : ∑ v : s.val, z v = 1 := by
    rw [Finset.sum_coe_sort]
    exact bDH
  have qBk : L z = x := by
    change (∑ v : s.val, w v.val • (v : E)) = x
    exact (Finset.sum_coe_sort s.val (fun v : E => w v • v)).trans a94
  have hz : z ∈ eft B Finset.univ :=
    ⟨⟨fun v => hw v v.property, zZ0⟩, Finset.subset_univ _, by
      change A (L z) = 0
      rw [qBk, hAx]⟩
  obtain ⟨t, ht, hchain, _, zZ1⟩ :=
    qBl B Finset.univ zc hzc z hz
  refine ⟨t.image idx, ht.image idx, ?_, ?_, ?_⟩
  · intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact (hchain i' hi' j' hj').imp (fun h => qBg h) (fun h => qBg h)
  · intro i hi
    obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hi
    exact qBe i'
  · have h := Set.mem_image_of_mem L zZ1
    rw [L.image_convexHull, Set.image_image] at h
    rw [← qBk]
    apply convexHull_mono _ h
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨idx i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, (qBj i).symm⟩
theorem eZm
    {I : Type u} [PartialOrder I] [Fintype I]
    {E : Type v} [Qb E] [Qe Real E]
    (c : I → E) (x : E) :
    x ∈ Set.range (a3o I c) ↔
      ∃ t : Finset I, t.Nonempty ∧
        (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) ∧
        x ∈ convexHull Real (c '' (t : Set I)) := by
  classical
  let L : (I → Real) →ₗ[Real] E := Fintype.linearCombination Real c
  let iJO : I → I → Real := fun i => Pi.single i 1
  have himage (t : Finset I) : L '' convexHull Real (iJO '' (t : Set I)) =
      convexHull Real (c '' (t : Set I)) := by
    rw [L.image_convexHull, Set.image_image]
    congr 1
    have heval : (fun i => L (iJO i)) = c := by
      funext i
      simp only [L, iJO, Fintype.linearCombination_apply_single, one_smul]
    exact congrArg (fun f : I → E => f '' (t : Set I)) heval
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨f, hf, hzf⟩ := Geometry.SimplicialComplex.mem_space_iff.mp z.property
    obtain ⟨t, ht, hchain, hft⟩ := (c33 I f).mp hf
    refine ⟨t, ht, hchain, ?_⟩
    rw [← himage]
    refine ⟨z.val, ?_, rfl⟩
    simpa only [hft, Finset.coe_image] using hzf
  · rintro ⟨t, ht, hchain, hx⟩
    rw [← himage] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    have n8 : t.image iJO ∈ (aJm I).faces := by
      apply (c33 I _).mpr
      refine ⟨t, ht, hchain, ?_⟩
      apply Finset.image_congr
      intro i hi
      funext j
      simp only [iJO, Pi.single_apply]
    have eZn : z ∈ (aJm I).space := by
      apply Geometry.SimplicialComplex.convexHull_subset_space n8
      simpa only [Finset.coe_image] using hz
    exact ⟨⟨z, eZn⟩, hzx⟩
theorem mxG
    {E : Type u} [Qb E] [Qe Real E]
    {F : Type v} [AddCommGroup F] [Module Real F]
    (A : E →ᵃ[Real] F) (U : Set (Finset E)) [Fintype U]
    (hclosed : ∀ s ∈ U, ∀ t : Finset E, t ⊆ s →
      (∃ x ∈ convexHull Real (t : Set E), A x = 0) → t ∈ U)
    (c : U → E)
    (hc : ∀ i : U, A (c i) = 0 ∧
      ∃ w : E → Real, (∀ v ∈ i.val, 0 < w v) ∧
        (∑ v ∈ i.val, w v) = 1 ∧ (∑ v ∈ i.val, w v • v) = c i) :
    Set.range (a3o U c) =
      {x | ∃ s : U, x ∈ convexHull Real (s.val : Set E) ∧ A x = 0} := by
  classical
  ext x
  rw [eZm]
  constructor
  · rintro ⟨t, ht, hchain, hx⟩
    obtain ⟨s, hs, aJh⟩ := Finset.exists_maximal ht
    have hsub (i : U) (hi : i ∈ t) : i.val ⊆ s.val := by
      rcases hchain i hi s hs with hle | hle
      · exact hle
      · exact aJh hi hle
    refine ⟨s, ?_, ?_⟩
    · apply convexHull_min _ (convex_convexHull Real _) hx
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨w, hw, hsum, hval⟩ := (hc i).2
      exact convexHull_mono (hsub i hi)
        (Finset.mem_convexHull'.mpr ⟨w, fun v hv => (hw v hv).le, hsum, hval⟩)
    · have aiS : Convex Real {z : E | A z = 0} :=
        (convex_singleton (0 : F)).affine_preimage A
      apply convexHull_min _ aiS hx
      rintro _ ⟨i, hi, rfl⟩
      exact (hc i).1
  · rintro ⟨s, hx, hAx⟩
    obtain ⟨t, ht, hchain, _, hx⟩ :=
      j8Z A U hclosed c hc s x hx hAx
    exact ⟨t, ht, hchain, hx⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set Metric
open scoped NNReal Topology
universe u v
namespace Poincare.Topology
theorem mxI
    {E : Type u} [Qb E] [Qq Real E]
    [FiniteDimensional Real E] {M : Type v} [Qc M]
    {T : Submodule Real E} [T.HasOrthogonalProjection]
    (e : C(M, E)) (p : M) (g : Qd T M)
    (bQy : ∀ v ∈ g.source,
      T.orthogonalProjectionOnto (e (g v) - e p) = v)
    (q : M) (hq : q ∈ g.target) :
    bt8 T (e p) (e q) =
      Tᗮ.orthogonalProjectionOnto
        (e (g (T.orthogonalProjectionOnto (e q - e p))) - e p -
          (T.orthogonalProjectionOnto (e q - e p) : E)) := by
  have jU : T.orthogonalProjectionOnto (e q - e p) = g.symm q := by
    simpa only [g.right_inv hq] using bQy (g.symm q) (g.map_target hq)
  change Tᗮ.orthogonalProjectionOnto (e q - e p) = _
  have hzero : Tᗮ.orthogonalProjectionOnto (g.symm q : E) = 0 :=
    Tᗮ.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (T.le_orthogonal_orthogonal (g.symm q).property)
  simp only [jU, g.right_inv hq, map_sub, hzero, sub_zero]
theorem qA8
    {E : Type u} [Qb E] [Qq Real E]
    [FiniteDimensional Real E] {M : Type v} [Qc M]
    {T : Submodule Real E} [T.HasOrthogonalProjection]
    (e : C(M, E)) (p : M) (g : Qd T M)
    (rho R : Real) (epsilon : NNReal)
    (hR : 0 ≤ R) (bz9 : R < rho)
    (hgs : g.source = ball (0 : T) (2 * rho)) (hg0 : g 0 = p)
    (bQy : ∀ v ∈ g.source,
      T.orthogonalProjectionOnto (e (g v) - e p) = v)
    (ccH : LipschitzOnWith epsilon
      (fun v : T => e (g v) - e p - (v : E)) g.source)
    (bSN : ∀ q : M, dist (e q) (e p) < rho → q ∈ g.target) :
    (∀ x : E, ‖x - e p‖ ≤ R →
      infDist x (Set.range e) ≤ ‖bt8 T (e p) x‖ +
        (epsilon : Real) * R) ∧
    (∀ q : M, ‖e q - e p‖ ≤ R →
      ‖bt8 T (e p) (e q)‖ ≤ (epsilon : Real) * R) := by
  have jD : 0 < rho := hR.trans_lt bz9
  have hzero : (0 : T) ∈ g.source := by
    rw [hgs]
    exact mem_ball_self (by linarith)
  have zZO (x : E) (hx : ‖x - e p‖ ≤ R) :
      T.orthogonalProjectionOnto (x - e p) ∈ g.source := by
    rw [hgs, mem_ball_zero_iff]
    have h := (T.norm_orthogonalProjectionOnto_apply_le (x - e p)).trans hx
    exact h.trans_lt (by linarith)
  have yJ (x : E) (hx : ‖x - e p‖ ≤ R) :
      ‖e (g (T.orthogonalProjectionOnto (x - e p))) - e p -
        (T.orthogonalProjectionOnto (x - e p) : E)‖ ≤ (epsilon : Real) * R := by
    have h := ccH.dist_le_mul (T.orthogonalProjectionOnto (x - e p))
      (zZO x hx) 0 hzero
    simp only [hg0, Submodule.coe_zero, sub_self,
      dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((T.norm_orthogonalProjectionOnto_apply_le (x - e p)).trans hx) epsilon.coe_nonneg)
  constructor
  · intro x hx
    let w : T := T.orthogonalProjectionOnto (x - e p)
    have hnormal : ‖x - e p - (w : E)‖ = ‖bt8 T (e p) x‖ := by
      change ‖x - e p - (w : E)‖ = ‖Tᗮ.starProjection (x - e p)‖
      rw [Submodule.starProjection_orthogonal_val]
      rfl
    have hdiff : x - e (g w) = (x - e p - (w : E)) -
        (e (g w) - e p - (w : E)) := by abel
    calc
      infDist x (Set.range e) ≤ dist x (e (g w)) :=
        infDist_le_dist_of_mem (Set.mem_range_self (g w))
      _ = ‖x - e (g w)‖ := dist_eq_norm _ _
      _ ≤ ‖x - e p - (w : E)‖ + ‖e (g w) - e p - (w : E)‖ := by
        rw [hdiff]
        exact norm_sub_le _ _
      _ ≤ ‖bt8 T (e p) x‖ + (epsilon : Real) * R :=
        add_le_add hnormal.le (yJ x hx)
  · intro q hq
    have hqt : q ∈ g.target := bSN q (by
      simpa only [dist_eq_norm] using hq.trans_lt bz9)
    rw [mxI e p g bQy q hqt]
    exact (Tᗮ.norm_orthogonalProjectionOnto_apply_le _).trans (yJ (e q) hq)
theorem mxz
    {E : Type u} [Qb E] [Qq Real E]
    [FiniteDimensional Real E] {M : Type v} [Qc M]
    {T : Submodule Real E} [T.HasOrthogonalProjection]
    (e : C(M, E)) (he : Function.Injective e) (p : M)
    (g : Qd T M) (rho R a : Real) (epsilon : NNReal)
    (hgs : g.source = ball (0 : T) (2 * rho)) (hg0 : g 0 = p)
    (bQy : ∀ v ∈ g.source,
      T.orthogonalProjectionOnto (e (g v) - e p) = v)
    (ccH : LipschitzOnWith epsilon
      (fun v : T => e (g v) - e p - (v : E)) g.source)
    (bSN : ∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)
    (s : Finset E) (hsne : s.Nonempty) (ha : 0 < a) (bz9 : R < rho)
    (hsize : ∀ x ∈ convexHull Real (s : Set E), ‖x - e p‖ ≤ R)
    (o8 : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E),
        a + (epsilon : Real) * R ≤ infDist x (Set.range e))
    (cQ : (epsilon : Real) * R < a)
    (ate : (epsilon : Real) * (diam (s : Set E) / a) < 1) :
    ((∃ q : M, e q ∈ convexHull Real (s : Set E)) ↔
      ∃ x ∈ convexHull Real (s : Set E), bt8 T (e p) x = 0) ∧
    (∀ v ∈ s, (∃ q : M, e q ∈ convexHull Real (s : Set E)) →
      ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧
        t.card = Module.finrank Real Tᗮ + 1 ∧
        ∃ x0 ∈ convexHull Real (t : Set E),
          bt8 T (e p) x0 = 0 ∧
          ∃ q : M, e q ∈ convexHull Real (t : Set E) ∧
            ‖e q - x0‖ ≤ (diam (t : Set E) / a) * ((epsilon : Real) * R) ∧
            ∀ q' : M, e q' ∈ convexHull Real (t : Set E) → q' = q) := by
  classical
  let A := bt8 T (e p)
  obtain ⟨v0, hv0⟩ := hsne
  have hR : 0 ≤ R := (norm_nonneg (v0 - e p)).trans
    (hsize v0 (subset_convexHull Real _ hv0))
  obtain ⟨hdist, hnorm⟩ := qA8 e p g rho R epsilon hR bz9
    hgs hg0 bQy ccH bSN
  have gPf : ∀ t : Finset E, t ⊆ s → t.card ≤ Module.finrank Real Tᗮ →
      ∀ x ∈ convexHull Real (t : Set E), a ≤ ‖A x‖ := by
    intro t ht htc x hx
    have h1 := o8 t ht htc x hx
    have h2 := hdist x (hsize x (convexHull_mono ht hx))
    change a ≤ ‖bt8 T (e p) x‖
    linarith
  have yI : (∃ q : M, e q ∈ convexHull Real (s : Set E)) →
      ∃ x ∈ convexHull Real (s : Set E), A x = 0 := by
    rintro ⟨q, hq⟩
    apply zZP A s a gPf
    exact ⟨e q, hq, (hnorm q (hsize (e q) hq)).trans_lt cQ⟩
  have aFM (v : E) (hv : v ∈ s)
      (hzero : ∃ x ∈ convexHull Real (s : Set E), A x = 0) :
      ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧
        t.card = Module.finrank Real Tᗮ + 1 ∧
        ∃ x0 ∈ convexHull Real (t : Set E), A x0 = 0 ∧
          ∃ q : M, e q ∈ convexHull Real (t : Set E) ∧
            ‖e q - x0‖ ≤ (diam (t : Set E) / a) * ((epsilon : Real) * R) ∧
            ∀ q' : M, e q' ∈ convexHull Real (t : Set E) → q' = q := by
    obtain ⟨t, hts, hvt, htcard, x0, hx0, ciy⟩ :=
      zZK A s a ha gPf hzero v hv
    have zZQ : ∀ r : Finset E, r ⊆ t → r.card ≤ Module.finrank Real Tᗮ →
        ∀ x ∈ convexHull Real (r : Set E), a ≤ ‖A x‖ :=
      fun r hr => gPf r (hr.trans hts)
    have gPg : ∀ x ∈ convexHull Real (t : Set E), ‖x - e p‖ ≤ R :=
      fun x hx => hsize x (convexHull_mono hts hx)
    have j8X : (epsilon : Real) * (diam (t : Set E) / a) < 1 :=
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (diam_mono hts s.finite_toSet.isBounded) ha.le)
        epsilon.coe_nonneg).trans_lt ate
    obtain ⟨q, hq, zL, huniq⟩ := qBa e he p g rho R a epsilon
      hgs hg0 bQy ccH bSN ha bz9 A t rfl htcard zZQ x0 hx0 ciy
      gPg cQ.le j8X
    refine ⟨t, hts, hvt, htcard, x0, hx0, ciy, q, hq, zL, ?_⟩
    intro q' hq'
    apply huniq q' hq'
    exact mxI e p g bQy q' (bSN q' (by
      simpa only [dist_eq_norm] using (gPg (e q') hq').trans_lt bz9))
  refine ⟨⟨yI, ?_⟩, ?_⟩
  · intro hzero
    obtain ⟨t, hts, _, _, x0, _, _, q, hq, _, _⟩ := aFM v0 hv0 hzero
    exact ⟨q, convexHull_mono hts hq⟩
  · intro v hv nZ
    exact aFM v hv (yI nZ)
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Filter Topology Metric
open scoped Topology
noncomputable section
namespace Poincare.GromovHausdorff
universe u
private theorem r1j
    {X Y : aIy.{u}}
    (R : bpS X Y) {epsilon : Real}
    (hepsilon : 0 < epsilon) (hR : bnZ R < epsilon) :
    exists f : X.carrier -> Y.carrier,
      f X.base = Y.base /\
        forall x, dist (R.left x) (R.right (f x)) < epsilon := by
  classical
  have iJ : forall x : X.carrier, exists y : Y.carrier,
      dist (R.left x) (R.right y) < epsilon :=
    fun x => ght R hR x
  choose f hf using iJ
  let f' : X.carrier -> Y.carrier :=
    fun x => if x = X.base then Y.base else f x
  refine ⟨f', by simp [f'], ?_⟩
  intro x
  by_cases hx : x = X.base
  · subst x
    rw [show f' X.base = Y.base by simp [f']]
    rw [R.b4l, R.b4m, dist_self]
    exact hepsilon
  · simpa [f', hx] using hf x
private theorem r1k
    {X Y : aIy.{u}}
    (R : bpS X Y) {epsilon : Real}
    (hepsilon : 0 < epsilon) (hR : bnZ R < epsilon) :
    exists f : Y.carrier -> X.carrier,
      f Y.base = X.base /\
        forall y, dist (R.left (f y)) (R.right y) < epsilon := by
  classical
  have iJ : forall y : Y.carrier, exists x : X.carrier,
      dist (R.left x) (R.right y) < epsilon :=
    fun y => e87 R hR y
  choose f hf using iJ
  let f' : Y.carrier -> X.carrier :=
    fun y => if y = Y.base then X.base else f y
  refine ⟨f', by simp [f'], ?_⟩
  intro y
  by_cases hy : y = Y.base
  · subst y
    rw [show f' Y.base = X.base by simp [f']]
    rw [R.b4l, R.b4m, dist_self]
    exact hepsilon
  · simpa [f', hy] using hf y
theorem adIe
    (source target : Nat -> aIy.{u})
    (buF bii : aIy.{u})
    [CompactSpace buF.carrier] [CompactSpace bii.carrier]
    (hsource : cOf source buF)
    (htarget : cOf target bii)
    (embedding : forall n, (source n).carrier -> (target n).carrier)
    (r1l : forall n, Isometry (embedding n))
    (adIf : forall n,
      embedding n (source n).base = (target n).base)
    (radius : Real)
    (r1m : forall n (y : (target n).carrier),
      dist ((target n).base) y < radius ->
        exists x : (source n).carrier, embedding n x = y) :
    exists d1m : buF.carrier -> bii.carrier,
      Isometry d1m /\
        d1m buF.base = bii.base /\
        Metric.ball bii.base radius ⊆ Set.range d1m := by
  classical
  let epsilon : Nat -> Real := fun n => 1 / ((n : Real) + 1)
  have hepsilon (n : Nat) : 0 < epsilon n := by
    dsimp [epsilon]
    positivity
  have r1n : Tendsto epsilon atTop (nhds 0) := by
    simpa [epsilon] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))
  let bNX : Nat -> Real := fun n =>
    cOg (source n) buF + epsilon n
  let bKx : Nat -> Real := fun n =>
    cOg (target n) bii + epsilon n
  have r1o (n : Nat) : 0 < bNX n := by
    dsimp [bNX]
    exact add_pos_of_nonneg_of_pos
      (g2i (source n) buF) (hepsilon n)
  have r1p (n : Nat) : 0 < bKx n := by
    dsimp [bKx]
    exact add_pos_of_nonneg_of_pos
      (g2i (target n) bii) (hepsilon n)
  have r1q (n : Nat) :
      exists R : bpS (source n) buF,
        bnZ R < bNX n := by
    simpa [bNX] using
      gln (source n) buF (hepsilon n)
  have r1r (n : Nat) :
      exists R : bpS (target n) bii,
        bnZ R < bKx n := by
    simpa [bKx] using
      gln (target n) bii (hepsilon n)
  let b8t : forall n,
      bpS (source n) buF :=
    fun n => Classical.choose (r1q n)
  let a2p : forall n,
      bpS (target n) bii :=
    fun n => Classical.choose (r1r n)
  have r1s (n : Nat) :
      bnZ (b8t n) < bNX n :=
    Classical.choose_spec (r1q n)
  have r1t (n : Nat) :
      bnZ (a2p n) < bKx n :=
    Classical.choose_spec (r1r n)
  have adIg (n : Nat) :
      exists f : buF.carrier -> (source n).carrier,
        f buF.base = (source n).base /\
          forall x,
            dist ((b8t n).left (f x))
                ((b8t n).right x) < bNX n :=
    r1k (b8t n)
      (r1o n) (r1s n)
  have adIh (n : Nat) :
      exists f : (source n).carrier -> buF.carrier,
        f (source n).base = buF.base /\
          forall x,
            dist ((b8t n).left x)
                ((b8t n).right (f x)) < bNX n :=
    r1j (b8t n)
      (r1o n) (r1s n)
  have adIi (n : Nat) :
      exists f : (target n).carrier -> bii.carrier,
        f (target n).base = bii.base /\
          forall y,
            dist ((a2p n).left y)
                ((a2p n).right (f y)) < bKx n :=
    r1j (a2p n)
      (r1p n) (r1t n)
  have adIj (n : Nat) :
      exists f : bii.carrier -> (target n).carrier,
        f bii.base = (target n).base /\
          forall y,
            dist ((a2p n).left (f y))
                ((a2p n).right y) < bKx n :=
    r1k (a2p n)
      (r1p n) (r1t n)
  choose bBF adIk nwJ using adIg
  choose adIl afEN adIm using adIh
  choose ghv adIn nwK using adIi
  choose cFy afEO r1u using adIj
  let b8u : Nat -> buF.carrier -> bii.carrier :=
    fun n x => ghv n (embedding n (bBF n x))
  let e6Y : forall n, bii.carrier -> (source n).carrier :=
    fun n y =>
      if h : dist ((target n).base) (cFy n y) < radius then
        Classical.choose (r1m n (cFy n y) h)
      else (source n).base
  let cjN : Nat -> bii.carrier -> buF.carrier :=
    fun n y => adIl n (e6Y n y)
  let nwL : Nat ->
      (buF.carrier -> bii.carrier) ×
        (bii.carrier -> buF.carrier) :=
    fun n => (b8u n, cjN n)
  obtain ⟨kzE, -, adIo⟩ :=
    (isCompact_univ : Qi
      (Set.univ : Set
        ((buF.carrier -> bii.carrier) ×
          (bii.carrier -> buF.carrier)))).exists_mapClusterPt
      (f := atTop) (u := nwL) (by simp)
  obtain ⟨U, iZp, hU⟩ := mapClusterPt_iff_ultrafilter.mp adIo
  let d1m : buF.carrier -> bii.carrier := kzE.1
  let d1n : bii.carrier -> buF.carrier := kzE.2
  have kzF (x : buF.carrier) :
      Tendsto (fun n => b8u n x) (U : Filter Nat)
        (nhds (d1m x)) := by
    have afe : Qh
        (fun p : (buF.carrier -> bii.carrier) ×
            (bii.carrier -> buF.carrier) => p.1 x) :=
      (continuous_apply x).comp continuous_fst
    simpa [nwL, d1m, Function.comp_def] using
      (afe.tendsto kzE).comp hU
  have adIp (y : bii.carrier) :
      Tendsto (fun n => cjN n y) (U : Filter Nat)
        (nhds (d1n y)) := by
    have afe : Qh
        (fun p : (buF.carrier -> bii.carrier) ×
            (bii.carrier -> buF.carrier) => p.2 y) :=
      (continuous_apply y).comp continuous_snd
    simpa [nwL, d1n, Function.comp_def] using
      (afe.tendsto kzE).comp hU
  have adIq : Tendsto bNX atTop (nhds 0) := by
    simpa [bNX] using hsource.2.add r1n
  have r1v : Tendsto bKx atTop (nhds 0) := by
    simpa [bKx] using htarget.2.add r1n
  have adIr : Tendsto bNX (U : Filter Nat) (nhds 0) :=
    adIq.mono_left iZp
  have adIs : Tendsto bKx (U : Filter Nat) (nhds 0) :=
    r1v.mono_left iZp
  have nwM : Tendsto
      (fun n => 2 * bKx n + 2 * bNX n)
      (U : Filter Nat) (nhds 0) := by
    simpa using
      ((tendsto_const_nhds.mul adIs).add
        (tendsto_const_nhds.mul adIr) :
          Tendsto (fun n => 2 * bKx n + 2 * bNX n)
            (U : Filter Nat) (nhds (2 * 0 + 2 * 0)))
  have adIt (n : Nat) (x x' : buF.carrier) :
      dist
          (dist (bBF n x) (bBF n x'))
          (dist x x') < 2 * bNX n := by
    calc
      _ = dist
          (dist
            ((b8t n).left (bBF n x))
            ((b8t n).left (bBF n x')))
          (dist
            ((b8t n).right x)
            ((b8t n).right x')) := by
              rw [(b8t n).bgE.dist_eq,
                (b8t n).beU.dist_eq]
      _ <=
          dist ((b8t n).left (bBF n x))
              ((b8t n).right x) +
            dist ((b8t n).left (bBF n x'))
              ((b8t n).right x') :=
        dist_dist_dist_le _ _ _ _
      _ < bNX n + bNX n :=
        add_lt_add (nwJ n x)
          (nwJ n x')
      _ = 2 * bNX n := by ring
  have adIu (n : Nat) (x x' : buF.carrier) :
      dist
          (dist (b8u n x) (b8u n x'))
          (dist
            (embedding n (bBF n x))
            (embedding n (bBF n x'))) <
        2 * bKx n := by
    calc
      _ = dist
          (dist
            ((a2p n).right
              (ghv n
                (embedding n (bBF n x))))
            ((a2p n).right
              (ghv n
                (embedding n (bBF n x')))))
          (dist
            ((a2p n).left
              (embedding n (bBF n x)))
            ((a2p n).left
              (embedding n (bBF n x')))) := by
              rw [(a2p n).beU.dist_eq,
                (a2p n).bgE.dist_eq]
      _ <=
          dist
              ((a2p n).right
                (ghv n
                  (embedding n (bBF n x))))
              ((a2p n).left
                (embedding n (bBF n x))) +
            dist
              ((a2p n).right
                (ghv n
                  (embedding n (bBF n x'))))
              ((a2p n).left
                (embedding n (bBF n x'))) :=
        dist_dist_dist_le _ _ _ _
      _ < bKx n + bKx n := by
        have hx := nwK n
          (embedding n (bBF n x))
        have hx' := nwK n
          (embedding n (bBF n x'))
        have adIv :
            dist
                ((a2p n).right
                  (ghv n
                    (embedding n (bBF n x))))
                ((a2p n).left
                  (embedding n (bBF n x))) < bKx n := by
          simpa only [dist_comm] using hx
        have adIw :
            dist
                ((a2p n).right
                  (ghv n
                    (embedding n (bBF n x'))))
                ((a2p n).left
                  (embedding n (bBF n x'))) < bKx n := by
          simpa only [dist_comm] using hx'
        exact add_lt_add adIv adIw
      _ = 2 * bKx n := by ring
  have r1w (n : Nat) (x x' : buF.carrier) :
      dist (dist (b8u n x) (b8u n x'))
          (dist x x') < 2 * bKx n + 2 * bNX n := by
    have aUu :
        dist
            (dist
              (embedding n (bBF n x))
              (embedding n (bBF n x')))
            (dist x x') < 2 * bNX n := by
      simpa only [(r1l n).dist_eq] using
        adIt n x x'
    exact lt_of_le_of_lt
      (dist_triangle
        (dist (b8u n x) (b8u n x'))
        (dist
          (embedding n (bBF n x))
          (embedding n (bBF n x')))
        (dist x x'))
      (add_lt_add (adIu n x x') aUu)
  have adIx (n : Nat) (x x' : buF.carrier) :
      dist (b8u n x) (b8u n x') <=
        dist x x' + (2 * bKx n + 2 * bNX n) := by
    have h := r1w n x x'
    rw [Real.dist_eq] at h
    have j4 := (abs_lt.mp h).2
    linarith
  have adIy (x x' : buF.carrier) :
      Tendsto
        (fun n => dist (b8u n x)
          (b8u n x'))
        (U : Filter Nat) (nhds (dist x x')) := by
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero
    · intro n
      exact dist_nonneg
    · intro n
      exact le_of_lt (r1w n x x')
    · exact nwM
  have adIz (x x' : buF.carrier) :
      dist (d1m x) (d1m x') = dist x x' := by
    exact tendsto_nhds_unique
      ((kzF x).dist (kzF x'))
      (adIy x x')
  have adIA (n : Nat) :
      b8u n buF.base = bii.base := by
    dsimp [b8u]
    rw [adIk n, adIf n, adIn n]
  have adIB : d1m buF.base = bii.base := by
    have hconstant : Tendsto (fun _ : Nat => bii.base)
        (U : Filter Nat) (nhds bii.base) := tendsto_const_nhds
    have adIC : Tendsto
        (fun n => b8u n buF.base)
        (U : Filter Nat) (nhds bii.base) := by
      simpa only [adIA] using hconstant
    exact tendsto_nhds_unique
      (kzF buF.base) adIC
  have adID : Isometry d1m :=
    Isometry.of_dist_eq adIz
  refine ⟨d1m, adID, adIB, ?_⟩
  intro y hy
  have adIE : dist bii.base y < radius := by
    simpa [dist_comm] using (Metric.mem_ball.mp hy)
  have adIF :
      Tendsto (fun n => dist ((target n).base) (cFy n y)) atTop
        (nhds (dist bii.base y)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero
      (f := fun n => dist (dist ((target n).base) (cFy n y))
        (dist bii.base y))
      (g := fun n => dist ((a2p n).left (cFy n y))
        ((a2p n).right y))
      (t₀ := atTop) (fun _ => dist_nonneg) ?_ ?_
    · intro n
      have hleft :
          dist ((target n).base) (cFy n y) =
            dist ((a2p n).right bii.base)
              ((a2p n).left (cFy n y)) := by
        calc
          dist ((target n).base) (cFy n y) =
              dist ((a2p n).left ((target n).base))
                ((a2p n).left (cFy n y)) :=
            ((a2p n).bgE.dist_eq _ _).symm
          _ = _ := by
            rw [(a2p n).b4l,
              (a2p n).b4m]
      have hright :
          dist bii.base y =
            dist ((a2p n).right bii.base)
              ((a2p n).right y) :=
        ((a2p n).beU.dist_eq _ _).symm
      calc
        dist (dist ((target n).base) (cFy n y))
            (dist bii.base y) =
            dist (dist ((a2p n).right bii.base)
              ((a2p n).left (cFy n y)))
              (dist ((a2p n).right bii.base)
                ((a2p n).right y)) := by
          rw [hleft, hright]
        _ ≤ dist ((a2p n).left (cFy n y))
              ((a2p n).right y) :=
          dist_dist_dist_le_right _ _ _
    · have hdist : Tendsto
          (fun n => dist ((a2p n).left (cFy n y))
            ((a2p n).right y)) atTop (nhds 0) := by
        refine squeeze_zero
          (f := fun n => dist ((a2p n).left (cFy n y))
            ((a2p n).right y))
          (g := bKx) (t₀ := atTop) (fun _ => dist_nonneg) ?_
          r1v
        intro n
        exact le_of_lt (r1u n y)
      exact hdist
  have adIG : ∀ᶠ n in atTop,
      dist ((target n).base) (cFy n y) < radius :=
    adIF.eventually_lt_const adIE
  have adIH : ∀ᶠ n in atTop,
      embedding n (e6Y n y) = cFy n y := by
    filter_upwards [adIG] with n hn
    dsimp [e6Y]
    rw [dif_pos hn]
    exact Classical.choose_spec (r1m n (cFy n y) hn)
  have adII : ∀ᶠ n in (U : Filter Nat),
      embedding n (e6Y n y) = cFy n y :=
    iZp adIH
  have adIJ :
      Tendsto (fun n => b8u n (cjN n y))
        (U : Filter Nat) (nhds (d1m (d1n y))) := by
    have hdist : Tendsto
        (fun n => dist (b8u n (cjN n y))
          (b8u n (d1n y)))
        (U : Filter Nat) (nhds 0) := by
      have hpre : Tendsto (fun n => cjN n y)
          (U : Filter Nat) (nhds (d1n y)) := adIp y
      have adIK : Tendsto (fun n => dist (cjN n y)
          (d1n y)) (U : Filter Nat) (nhds 0) := by
        simpa using
          (hpre.dist (tendsto_const_nhds :
            Tendsto (fun _ : Nat => d1n y)
              (U : Filter Nat) (nhds (d1n y))))
      apply squeeze_zero
      · intro n
        exact dist_nonneg
      · intro n
        have h := adIx n (cjN n y) (d1n y)
        exact h.trans (add_le_add_right (le_refl _) _)
      · have aWT : Tendsto
            (fun n => dist (cjN n y) (d1n y) +
              (2 * bKx n + 2 * bNX n))
            (U : Filter Nat) (nhds 0) := by
          simpa using (adIK.add nwM)
        exact aWT
    exact tendsto_of_tendsto_of_dist
      (kzF (d1n y))
      (by simpa [dist_comm] using hdist)
  have adIL :
      Tendsto (fun n => b8u n (cjN n y))
        (U : Filter Nat) (nhds y) := by
    have lZ : ∀ᶠ n in (U : Filter Nat),
        dist (b8u n (cjN n y)) y <
          2 * bKx n + 2 * bNX n := by
      filter_upwards [adII] with n hn
      have adIM :
          dist (embedding n (bBF n (cjN n y)))
              (embedding n (e6Y n y)) < 2 * bNX n := by
        rw [(r1l n).dist_eq]
        calc
          dist (bBF n (cjN n y)) (e6Y n y) =
              dist ((b8t n).left
                  (bBF n (cjN n y)))
                ((b8t n).left (e6Y n y)) :=
            ((b8t n).bgE.dist_eq _ _).symm
          _ ≤ dist ((b8t n).left
                (bBF n (cjN n y)))
                ((b8t n).right (cjN n y)) +
              dist ((b8t n).right (cjN n y))
                ((b8t n).left (e6Y n y)) :=
            dist_triangle _ _ _
          _ < bNX n + bNX n := by
            exact add_lt_add (nwJ n (cjN n y))
              (by simpa [dist_comm] using
                adIm n (e6Y n y))
          _ = 2 * bNX n := by ring
      let a : (a2p n).ambient.carrier :=
        (a2p n).right
          (b8u n (cjN n y))
      let b : (a2p n).ambient.carrier :=
        (a2p n).left
          (embedding n (bBF n (cjN n y)))
      let c : (a2p n).ambient.carrier :=
        (a2p n).left (cFy n y)
      let d : (a2p n).ambient.carrier :=
        (a2p n).right y
      have adIN : dist a b < bKx n := by
        dsimp [a, b]
        simpa [b8u, dist_comm] using
          nwK n
            (embedding n (bBF n (cjN n y)))
      have agG : dist b c < 2 * bNX n := by
        dsimp [b, c]
        rw [← hn, (a2p n).bgE.dist_eq]
        exact adIM
      have adIO : dist c d < bKx n := by
        dsimp [c, d]
        exact r1u n y
      have adp : dist a d ≤ (dist a b + dist b c) + dist c d := by
        calc
          dist a d ≤ dist a b + dist b d := dist_triangle _ _ _
          _ ≤ dist a b + (dist b c + dist c d) :=
            add_le_add_right (dist_triangle b c d) (dist a b)
          _ = (dist a b + dist b c) + dist c d := by ring
      calc
        dist (b8u n (cjN n y)) y =
            dist a d := by
          dsimp [a, d]
          exact ((a2p n).beU.dist_eq _ _).symm
        _ ≤ (dist a b + dist b c) + dist c d := adp
        _ < (bKx n + 2 * bNX n) + bKx n := by
          exact add_lt_add (add_lt_add adIN agG) adIO
        _ = bKx n + (2 * bNX n) + bKx n := by ring
        _ = 2 * bKx n + 2 * bNX n := by ring
    have adIP : Tendsto
        (fun n => dist (b8u n (cjN n y)) y)
        (U : Filter Nat) (nhds 0) := by
      apply squeeze_zero'
      · exact Filter.Eventually.of_forall (fun _ => dist_nonneg)
      · filter_upwards [lZ] with n hn
        simpa [dist_comm] using (le_of_lt hn)
      · exact nwM
    exact tendsto_of_tendsto_of_dist tendsto_const_nhds
      (by simpa [dist_comm] using adIP)
  exact ⟨d1n y, (tendsto_nhds_unique adIL adIJ).symm⟩
theorem adH1
    (X : Nat -> axe.{0})
    [forall k, CompleteSpace (X k).carrier]
    (azd : forall delta radius, 0 < delta -> exists N : Nat, forall k n,
      n ∈ b0p (X k).base delta radius -> n <= N)
    (phi : Nat -> Nat) (Y : Nat -> cdS.{0})
    (hconv : forall i, cOf
      (fun n => (bok X azd (phi n) i)
        |>.toaIy)
      (Y i).toaIy)
    (i : Nat) :
    exists e : (Y i).carrier -> (Y (i + 1)).carrier,
      Isometry e /\ e (Y i).base = (Y (i + 1)).base /\
        Metric.ball (Y (i + 1)).base (i : Real) ⊆ Set.range e := by
  letI : CompactSpace
      (Y i).toaIy.carrier := (Y i).compact
  letI : CompactSpace
      (Y (i + 1)).toaIy.carrier := (Y (i + 1)).compact
  have hi : 0 <= (i : Real) := Nat.cast_nonneg i
  have nwN : 0 <= ((i + 1 : Nat) : Real) := Nat.cast_nonneg (i + 1)
  have nwO : (i : Real) <= ((i + 1 : Nat) : Real) := by
    exact_mod_cast Nat.le_succ i
  let inclusion : forall n,
      (bok X azd (phi n) i).carrier ->
        (bok X azd (phi n) (i + 1)).carrier :=
    fun n => nwP (X (phi n))
      (i : Real) ((i + 1 : Nat) : Real) hi nwN nwO
  have adIQ : forall n, Isometry (inclusion n) := by
    intro n
    exact adIR (X (phi n))
      (i : Real) ((i + 1 : Nat) : Real) hi nwN nwO
  have adIS : forall n,
      inclusion n (bok X azd (phi n) i).base =
        (bok X azd (phi n) (i + 1)).base := by
    intro n
    exact adIT (X (phi n))
      (i : Real) ((i + 1 : Nat) : Real) hi nwN nwO
  have adIU : forall n
      (y : (bok X azd (phi n) (i + 1)).carrier),
      dist ((bok X azd (phi n) (i + 1)).base) y <
          (i : Real) ->
        exists x : (bok X azd (phi n) i).carrier,
          inclusion n x = y := by
    intro n y hy
    have hy' : dist (X (phi n)).base y.1 < (i : Real) := by
      change dist (X (phi n)).base y.1 < (i : Real) at hy
      exact hy
    let x : (bok X azd (phi n) i).carrier :=
      ⟨y.1, by
        simpa [mem_closedBall, dist_comm] using hy'.le⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    rfl
  exact adIe
    (fun n => (bok X azd (phi n) i)
      |>.toaIy)
    (fun n => (bok X azd (phi n) (i + 1))
      |>.toaIy)
    (Y i).toaIy
    (Y (i + 1)).toaIy
    (hconv i) (hconv (i + 1)) inclusion adIQ adIS
    (i : Real) adIU
end Poincare.GromovHausdorff
end
end
section
set_option autoImplicit true
open Set Metric
noncomputable section
namespace Poincare.GromovHausdorff
universe u
namespace aQW
theorem adJa
    (S : aQW.{u}) (n : ℕ)
    (x : (S.stage n).carrier) :
    dist (S.bjX n x) S.aoy.base =
      dist x (S.stage n).base := by
  rw [← S.i8x n]
  exact (S.elc n).dist_eq _ _
end aQW
end Poincare.GromovHausdorff
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
namespace Poincare.GromovHausdorff
theorem jeH
    {X : ℕ → axe.{0}} {Y : axe.{0}}
    [∀ j, Je (X j).carrier] [Je Y.carrier]
    (emK : ∀ j, ∀ x y : (X j).carrier,
      ∃ γ : ℝ → (X j).carrier, γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    (cj7 : ∀ x y : Y.carrier, ∃ γ : ℝ → Y.carrier,
      γ 0 = x ∧ γ 1 = y ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (γ s) (γ t) = |s - t| * dist x y)
    {s t : ℕ → ℝ} (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (bZz : Tendsto s atTop atTop) (ced : Tendsto t atTop atTop)
    (Q : ∀ j, bpS (asB (X j) (s j) (hs j))
      (asB Y (t j) (ht j)))
    (hQ : Tendsto (fun j => bnZ (Q j)) atTop (𝓝 0))
    (a : ∀ j, (asB (X j) (s j) (hs j)).carrier)
    (b : ∀ j, (asB Y (t j) (ht j)).carrier)
    (y : Y.carrier) (hby : ∀ᶠ j in atTop, (b j).val = y)
    (hab : Tendsto (fun j => dist ((Q j).left (a j)) ((Q j).right (b j)))
      atTop (𝓝 0)) :
    aVe (fun j => (X j).bsk (a j).val) (Y.bsk y) := by
  let ε (j : ℕ) := bnZ (Q j) +
    dist ((Q j).left (a j)) ((Q j).right (b j)) + 1 / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity [gkU (Q j)]
  have hQε (j : ℕ) : bnZ (Q j) < ε j := by
    dsimp [ε]
    linarith [dist_nonneg (x := (Q j).left (a j)) (y := (Q j).right (b j)),
      show 0 < 1 / ((j : ℝ) + 1) by positivity]
  have fsG (j : ℕ) : dist ((Q j).left (a j)) ((Q j).right (b j)) < ε j := by
    dsimp [ε]
    linarith [gkU (Q j),
      show 0 < 1 / ((j : ℝ) + 1) by positivity]
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, add_zero] using
      (hQ.add hab).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrad : Tendsto (fun j => dist (X j).base (a j).val) atTop
      (𝓝 (dist Y.base y)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hby, hε0.eventually_lt_const hη] with j hj hεj
    have h := d2F
      (Q j) (a j) (b j) (fsG j)
    change |dist (X j).base (a j).val - dist Y.base (b j).val| < ε j at h
    rw [hj] at h
    simpa only [Real.dist_eq] using h.trans hεj
  intro r hr
  refine ⟨fun _ => 0, tendsto_const_nhds, fun _ => by simpa using hr, ?_⟩
  simp only [add_zero]
  constructor
  · refine ⟨2*r, ?_⟩
    intro j x z
    change dist x.val z.val ≤ 2*r
    have hx : dist x.val (a j).val < r := Metric.mem_ball.mp x.property
    have hz : dist (a j).val z.val < r := Metric.mem_ball'.mp z.property
    have htr := dist_triangle x.val (a j).val z.val
    linarith
  · apply tendsto_order.mpr
    constructor
    · intro η hη
      exact Eventually.of_forall fun j => hη.trans_le (g2i _ _)
    · intro η hη
      filter_upwards [hby,
        bZz.eventually (eventually_gt_atTop (dist Y.base y + r + 1)),
        ced.eventually (eventually_gt_atTop (dist Y.base y + r)),
        hrad.eventually_lt_const (show dist Y.base y < dist Y.base y + 1 by linarith),
        hε0.eventually_lt_const (show 0 < η/8 by positivity)] with j hj hsj htj haj hεj
      have nwQ : dist (X j).base (a j).val + r < s j := by linarith
      have nwR : dist Y.base (b j).val + r < t j := by rwa [hj]
      have hbound := r1F
        (emK j) cj7 (hs j) (ht j) (Q j) (a j) (b j)
        hr (hε j) (hQε j) (fsG j) nwQ nwR
      rw [hj] at hbound
      exact hbound.trans_lt (by linarith)
end Poincare.GromovHausdorff
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M]
  [Qm (Qa ℝ (Fin 2)) M]
theorem adKu [CompactSpace M] :
    ∃ (s : Finset M) (R : M → ℝ),
      (∀ x, 0 < R x) ∧
      (∀ x, closedBall (chartAt (Qa ℝ (Fin 2)) x x) (R x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target) ∧
      (⋃ x ∈ s, (chartAt (Qa ℝ (Fin 2)) x).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) x x) (R x / 4)) = (univ : Set M) := by
  classical
  choose R hpos hsub using r2d (M := M)
  have cQ (x : M) : closedBall (chartAt (Qa ℝ (Fin 2)) x x) (R x / 4) ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target :=
    (closedBall_subset_closedBall (by linarith [hpos x])).trans (hsub x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (chartAt (Qa ℝ (Fin 2)) x).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) x x) (R x / 4))
    (fun x => nw3 x (cQ x))
    (by intro x _; exact mem_iUnion.mpr ⟨x, r2e x (div_pos (hpos x) (by norm_num))⟩)
  exact ⟨s, R, hpos, hsub, Subset.antisymm (subset_univ _) hs⟩
end PoincareMT.Topology.Surface
end
