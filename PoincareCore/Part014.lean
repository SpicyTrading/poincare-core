/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Algebra.Order.GroupWithZero.OrderIso
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Group.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Connected.PathConnected
import PoincareCore.Part006
import PoincareCore.Part001
import PoincareCore.Part005
import PoincareCore.Part003
import PoincareCore.Part009
import PoincareCore.Part007
import PoincareCore.Part008
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedSpace
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => ContDiff
local notation:max "Qg" => Diffeomorph
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => Continuous
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ModelWithCorners
local notation:max "Qm" => IsCompact
local notation:max "Qn" => HasFDerivAt
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => IsLocalDiffeomorphAt
local notation:max "Qq" => InnerProductSpace
local notation:max "Qr" => LocallyConnectedSpace
local notation:max "Qs" => AffineIndependent
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => IsManifold
local notation:max "Qv" => HasDerivAt
local notation:max "Qw" => SimplyConnectedSpace
local notation:max "Qx" => TangentBundle
local notation:max "Qy" => DifferentiableAt
local notation:max "Qz" => ContDiffAt
local notation:max "Ja" => ContMDiffAt
local notation:max "Jb" => TangentSpace
local notation:max "Jc" => ProperSpace
local notation:max "Jd" => Orientation
local notation:max "Je" => HasCompactSupport
local notation:max "Jf" => CompleteSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
open Filter Set Metric
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [MetricSpace M] [Jc M]
theorem kI1 (aDQ : glI M)
    {ray : ℝ → M} (acX : a3Q ray) (x : M) :
    ∃ cGf : ℝ → M, a3Q cGf ∧ cGf 0 = x ∧
      ∀ t : ℝ, 0 ≤ t → aiH ray (cGf t) = aiH ray x - t := by
  classical
  choose curve cq2 jga aak using fun k : ℕ => aDQ x (ray k)
  have aJ2 : ∀ t ∈ Ici (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      t ∈ Icc 0 (dist x (ray k)) := by
    intro t ht
    filter_upwards [eventually_ge_atTop ⌈t + dist (ray 0) x⌉₊] with k hk
    have hd : dist (ray 0) (ray (k : ℝ)) = (k : ℝ) := by
      simpa only [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)] using
        acX le_rfl (Nat.cast_nonneg k)
    have adp := dist_triangle (ray 0) x (ray (k : ℝ))
    have cOq := (Nat.le_ceil (t + dist (ray 0) x)).trans (Nat.cast_le.mpr hk)
    rw [hd] at adp
    exact ⟨ht, by linarith⟩
  obtain ⟨cGf, e9p, eng, abE⟩ := nQv
    (I := Ici 0) self_mem_Ici aak (fun _ => ⟨le_rfl, dist_nonneg⟩)
      aJ2 isCompact_singleton (fun k => show curve k 0 ∈ ({x} : Set M) from cq2 k)
  have eng : cGf 0 = x := eng
  refine ⟨cGf, e9p, eng, ?_⟩
  intro t ht
  have j4 : aiH ray (cGf t) ≤ aiH ray x - t := by
    have hleft := (dxm acX).continuous.continuousAt.tendsto.comp (abE t ht)
    have hright := ((ckk acX x).comp
      tendsto_natCast_atTop_atTop).sub (tendsto_const_nhds (x := t))
    apply le_of_tendsto_of_tendsto hleft (hright.mono_left Nat.hyperfilter_le_atTop)
    filter_upwards [(aJ2 t ht).filter_mono Nat.hyperfilter_le_atTop] with k hk
    have hd := aak k hk (show dist x (ray k) ∈ Icc 0 (dist x (ray k)) from
      ⟨dist_nonneg, le_rfl⟩)
    rw [jga k, abs_of_nonpos (sub_nonpos.mpr hk.2), neg_sub] at hd
    have h := kJa acX (curve k t) (Nat.cast_nonneg k)
    dsimp [aQY] at h ⊢
    rw [dist_comm (ray (k : ℝ)) (curve k t), hd, dist_comm x (ray (k : ℝ))] at h
    linarith
  have jG : aiH ray x - t ≤ aiH ray (cGf t) := by
    have hd : dist x (cGf t) = t := by
      simpa only [eng, zero_sub, abs_neg, abs_of_nonneg ht] using
        e9p self_mem_Ici ht
    have h := (dxm acX).le_add_mul x (cGf t)
    rw [NNReal.coe_one, one_mul, hd] at h
    linarith
  exact le_antisymm j4 jG
end Poincare.Riemannian.ayY
end
section
noncomputable section
open Set
namespace Poincare.Topology
variable {M : Type*} [Qa M]
theorem sDQ
    (Φ : ℝ → M → M) (hΦ : Qi (fun z : ℝ × M => Φ z.1 z.2))
    (hzero : ∀ x, Φ 0 x = x)
    (hadd : ∀ t s x, Φ (t + s) x = Φ t (Φ s x))
    (p : M) (hfix : ∀ t, Φ t p = p)
    (f : M → ℝ) (hf : Qi f) (hfp : f p = 0)
    (hpos : ∀ x, x ≠ p → 0 < f x)
    (hmono : ∀ x, x ≠ p → StrictMono (fun t => f (Φ t x)))
    (hsurj : ∀ x, x ≠ p → ∀ s : ℝ, 0 < s → ∃ t : ℝ, f (Φ t x) = s)
    {r : ℝ} (hr : 0 < r) :
    ∃ F : ({x : M // f x = r} × ℝ) ≃ₜ {x : M // x ≠ p},
      ∀ z, (F z).val = Φ z.2 z.1.val := by
  have aHg (t : ℝ) (x : M) (hx : x ≠ p) : Φ t x ≠ p := by
    intro heq
    apply hx
    calc
      x = Φ (-t) (Φ t x) := by rw [← hadd, neg_add_cancel, hzero]
      _ = p := by rw [heq, hfix]
  have oW (x : {x : M // f x = r}) : x.val ≠ p := by
    intro heq
    have hx := x.property
    rw [heq, hfp] at hx
    linarith
  let N := {x : M // x ≠ p}
  let R := Ioi (0 : ℝ)
  let radius : N × ℝ → R := fun z =>
    ⟨f (Φ z.2 z.1.val), hpos _ (aHg _ _ z.1.property)⟩
  have aao : Qi radius :=
    (hf.comp (hΦ.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))).subtype_mk _
  have cOs : ∀ x : N, StrictMono (fun t => radius (x, t)) :=
    fun x => hmono x.val x.property
  have g70 : ∀ x : N, Function.Surjective (fun t => radius (x, t)) := by
    intro x s
    obtain ⟨t, ht⟩ := hsurj x.val x.property s.val s.property
    exact ⟨t, Subtype.ext ht⟩
  let inverse : N × R → ℝ := fun z =>
    ((cOs z.1).orderIsoOfSurjective (fun t => radius (z.1, t)) (g70 z.1)).symm z.2
  have yQ : Qi inverse :=
    nQI radius aao cOs g70
  let τ : N → ℝ := fun x => inverse (x, ⟨r, hr⟩)
  have hτ : Qi τ := yQ.comp (continuous_id.prodMk continuous_const)
  have bbG (x : N) : f (Φ (τ x) x.val) = r := by
    have h := ((cOs x).orderIsoOfSurjective (fun t => radius (x, t))
      (g70 x)).apply_symm_apply (⟨r, hr⟩ : R)
    exact congrArg Subtype.val h
  let forward : ({x : M // f x = r} × ℝ) → N := fun z =>
    ⟨Φ z.2 z.1.val, aHg _ _ (oW z.1)⟩
  let backward : N → ({x : M // f x = r} × ℝ) := fun x =>
    (⟨Φ (τ x) x.val, bbG x⟩, -τ x)
  have nQN (z : {x : M // f x = r} × ℝ) : τ (forward z) = -z.2 := by
    have heq : f (Φ (τ (forward z) + z.2) z.1.val) = f (Φ 0 z.1.val) := by
      rw [hadd, hzero, z.1.property]
      exact bbG (forward z)
    have htime := (hmono z.1.val (oW z.1)).injective heq
    linarith
  have hleft : Function.LeftInverse backward forward := by
    intro z
    apply Prod.ext
    · apply Subtype.ext
      change Φ (τ (forward z)) (Φ z.2 z.1.val) = z.1.val
      rw [nQN, ← hadd, neg_add_cancel, hzero]
    · change -τ (forward z) = z.2
      rw [nQN, neg_neg]
  have hright : Function.RightInverse backward forward := by
    intro x
    apply Subtype.ext
    change Φ (-τ x) (Φ (τ x) x.val) = x.val
    rw [← hadd, neg_add_cancel, hzero]
  have yI : Qi forward :=
    (hΦ.comp
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  have aEm : Qi backward :=
    ((hΦ.comp (hτ.prodMk continuous_subtype_val)).subtype_mk _).prodMk hτ.neg
  exact ⟨{
    toFun := forward
    invFun := backward
    left_inv := hleft
    right_inv := hright
    continuous_toFun := yI
    continuous_invFun := aEm
  }, fun _ => rfl⟩
end Poincare.Topology
end
end
section
open Set MeasureTheory
open scoped Interval Topology ContDiff Manifold
namespace PoincareMT.Surface
theorem kSf :
    Qm {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
  have hc : IsClosed {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  apply (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset hc
  intro p hp
  exact ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.2.2, hp.2.1], by linarith [hp.2.2, hp.1]⟩⟩
theorem tgd
    (F : ℝ × ℝ → ℝ)
    (hF : Qt F {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}) :
    (∫ p in {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}, F p) =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), F (u, v) := by
  let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hm : MeasurableSet T := kSf.measurableSet
  have hi : Integrable (T.indicator F) :=
    (integrable_indicator_iff hm).mpr (hF.integrableOn_compact kSf)
  rw [← integral_indicator hm]
  change (∫ p, T.indicator F p ∂volume.prod volume) = _
  rw [integral_prod _ hi]
  have sO (u : ℝ) : (∫ v : ℝ, T.indicator F (u, v)) =
      (Icc (0 : ℝ) 1).indicator (fun u => ∫ v in Icc (0 : ℝ) (1 - u), F (u, v)) u := by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hu]
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      funext v
      have hv : (u, v) ∈ T ↔ v ∈ Icc (0 : ℝ) (1 - u) := by
        dsimp [T]
        constructor <;> intro h
        · exact ⟨h.2.1, by linarith [h.2.2]⟩
        · exact ⟨hu.1, h.1, by linarith [h.2]⟩
      simp only [indicator, hv]
    · rw [indicator_of_notMem hu]
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro v
      apply indicator_of_notMem
      intro hv
      apply hu
      exact ⟨hv.1, by linarith [hv.2.1, hv.2.2]⟩
  simp_rw [sO]
  rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  dsimp only
  rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2), integral_Icc_eq_integral_Ioc]
private def triangleMap (p : ℝ × ℝ) : ℝ × ℝ := (p.1, (1 - p.1) * p.2)
private theorem kSg : Qf ℝ 1 triangleMap :=
  contDiff_fst.prodMk ((contDiff_const.sub contDiff_fst).mul contDiff_snd)
private theorem tge
    (P Q : ℝ × ℝ → ℝ) (hP : Qf ℝ 1 P) (hQ : Qf ℝ 1 Q)
    (p : ℝ × ℝ) :
    fderiv ℝ (fun z => (1 - z.1) * Q (triangleMap z)) p (1, 0) -
        fderiv ℝ (fun z => P (triangleMap z) - z.2 * Q (triangleMap z)) p (0, 1) =
      (1 - p.1) * (fderiv ℝ Q (triangleMap p) (1, 0) -
        fderiv ℝ P (triangleMap p) (0, 1)) := by
  have hT := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub hasFDerivAt_fst).mul
      hasFDerivAt_snd)
  have hPc := ((hP.differentiable one_ne_zero)
      (triangleMap p)).hasFDerivAt.comp p hT
  have hQc := ((hQ.differentiable one_ne_zero)
      (triangleMap p)).hasFDerivAt.comp p hT
  have hA := hPc.sub (hasFDerivAt_snd.mul hQc)
  have hB := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub
    hasFDerivAt_fst).mul hQc
  simp only [Pi.sub_def, Pi.mul_def, Function.comp_def] at hA hB
  rw [hA.fderiv, hB.fderiv]
  simp
  have hvec : (1, -p.2) = (1, 0) + (-p.2) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have tgf : (0, 1 - p.1) = (1 - p.1) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hvec, tgf]
  simp only [map_add, map_smul, smul_eq_mul]
  ring
theorem tgg
    (P Q : ℝ × ℝ → ℝ) (hP : Qf ℝ 1 P) (hQ : Qf ℝ 1 Q) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
      fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1)) =
      (∫ x in (0 : ℝ)..1, P (x, 0)) -
        (∫ x in (0 : ℝ)..1, P (x, 1 - x) - Q (x, 1 - x)) -
        ∫ y in (0 : ℝ)..1, Q (0, y) := by
  let A : ℝ × ℝ → ℝ := fun z => P (triangleMap z) - z.2 * Q (triangleMap z)
  let B : ℝ × ℝ → ℝ := fun z => (1 - z.1) * Q (triangleMap z)
  have hA : Qf ℝ 1 A :=
    (hP.comp kSg).sub
      (contDiff_snd.mul (hQ.comp kSg))
  have hB : Qf ℝ 1 B :=
    (contDiff_const.sub contDiff_fst).mul (hQ.comp kSg)
  have d4s := tgh A B hA hB (a₁ := 0) (b₁ := 1)
    (a₂ := 0) (b₂ := 1) zero_le_one zero_le_one
  have g89 : ∀ z, fderiv ℝ B z (1, 0) - fderiv ℝ A z (0, 1) =
      (1 - z.1) * (fderiv ℝ Q (triangleMap z) (1, 0) -
        fderiv ℝ P (triangleMap z) (0, 1)) := by
    intro z
    exact tge P Q hP hQ z
  simp_rw [g89] at d4s
  simp only [A, B, triangleMap, mul_zero, sub_zero, zero_mul, sub_self,
    one_mul, mul_one, intervalIntegral.integral_zero, add_zero] at d4s
  convert d4s using 1
  apply intervalIntegral.integral_congr
  intro x hx
  simpa [smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun y => fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1))
      (1 - x)).symm
private theorem n7c
    {K U : Set (ℝ × ℝ)} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : ℝ × ℝ → ℝ} (hf : Qo ℝ 1 f U) :
    ∃ f' : ℝ × ℝ → ℝ, Qf ℝ 1 f' ∧
      ∀ x ∈ K, f' =ᶠ[nhds x] f := by
  obtain ⟨χ, hzero, hone, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℝ × ℝ)
      hU.isClosed_compl hK (disjoint_left.mpr fun x hxU hxK => hxU (hKU hxK)) (n := 1)
  have hχ : Qf ℝ 1 χ := contMDiff_iff_contDiff.mp χ.contMDiff
  refine ⟨fun x => χ x * f x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hzero.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [hy]
  · intro x hx
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]
theorem tgc
    (P Q : ℝ × ℝ → ℝ) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (adp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆ U)
    (hP : Qo ℝ 1 P U) (hQ : Qo ℝ 1 Q U) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
      fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1)) =
      (∫ x in (0 : ℝ)..1, P (x, 0)) -
        (∫ x in (0 : ℝ)..1, P (x, 1 - x) - Q (x, 1 - x)) -
        ∫ y in (0 : ℝ)..1, Q (0, y) := by
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}
  have hK : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  obtain ⟨P', hP', aQg⟩ := n7c hK hU adp hP
  obtain ⟨Q', hQ', aoW⟩ := n7c hK hU adp hQ
  have acR (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : (x, 0) ∈ K := by
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨hx.1, le_rfl, by simpa using hx.2⟩
  have hdiagonal (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : (x, 1 - x) ∈ K := by
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨hx.1, sub_nonneg.mpr hx.2, by linarith⟩
  have hleft (y : ℝ) (hy : y ∈ uIcc (0 : ℝ) 1) : (0, y) ∈ K := by
    rw [uIcc_of_le zero_le_one] at hy
    exact ⟨le_rfl, hy.1, by simpa using hy.2⟩
  have hi : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
      fderiv ℝ Q (x, y) (1, 0) - fderiv ℝ P (x, y) (0, 1)) =
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x),
      fderiv ℝ Q' (x, y) (1, 0) - fderiv ℝ P' (x, y) (0, 1)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
    have hxy : (x, y) ∈ K := ⟨hx.1, hy.1, by linarith [hy.2]⟩
    dsimp only
    rw [(aQg _ hxy).fderiv_eq (𝕜 := ℝ), (aoW _ hxy).fderiv_eq (𝕜 := ℝ)]
  rw [hi, tgg P' Q' hP' hQ']
  apply congrArg₂ (fun s t : ℝ => s - t)
  · apply congrArg₂ (fun s t : ℝ => s - t)
    · apply intervalIntegral.integral_congr
      intro x hx
      exact (aQg _ (acR x hx)).self_of_nhds
    · apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [(aQg _ (hdiagonal x hx)).self_of_nhds,
        (aoW _ (hdiagonal x hx)).self_of_nhds]
  · apply intervalIntegral.integral_congr
    intro y hy
    exact (aoW _ (hleft y hy)).self_of_nhds
end PoincareMT.Surface
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter Metric
open scoped Topology ContDiff
namespace Poincare.Analysis
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem tfU
    {f : E → ℝ} (hf : Qz ℝ ∞ f 0) (hzero : fderiv ℝ f 0 = 0)
    {a ε : ℝ} (agQ : ∀ v, fderiv ℝ (fderiv ℝ f) 0 v v = a * ‖v‖ ^ 2)
    (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : E),
      (a - ε) * ‖v‖ ^ 2 / 2 ≤ f v - f 0 ∧
        f v - f 0 ≤ (a + ε) * ‖v‖ ^ 2 / 2 := by
  let : Qb (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  have kJ : ContinuousAt (fderiv ℝ (fderiv ℝ f)) 0 :=
    ((hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt
  have iJ : ∀ᶠ x in 𝓝 (0 : E),
      Qz ℝ 2 f x ∧
        ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) 0‖ < ε := by
    exact ((hf.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).eventually
      (by norm_num)).and
      (by simpa only [dist_eq_norm] using
        Metric.tendsto_nhds.mp kJ.tendsto ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with v hv
  have acW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have fO (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Qv (fun t : ℝ => f (t • v)) (fderiv ℝ f (t • v) v) t := by
    have ht' : Qv (fun t : ℝ => t • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    exact ((hball (acW t ht)).1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht'
  have bVN (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Qv (fun t : ℝ => fderiv ℝ f (t • v) v)
        (fderiv ℝ (fderiv ℝ f) (t • v) v v) t := by
    have hd := ((hball (acW t ⟨ht.1.le, ht.2.le⟩)).1.fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have ht' : Qv (fun t : ℝ => t • v) v t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v
    simpa only [Function.comp_def, map_zero, add_zero] using
      (hd.hasFDerivAt.comp_hasDerivAt t ht').clm_apply (hasDerivAt_const t v)
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (a - ε) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ f) (t • v) v v ∧
      fderiv ℝ (fderiv ℝ f) (t • v) v v ≤ (a + ε) * ‖v‖ ^ 2 := by
    have h := (fderiv ℝ (fderiv ℝ f) (t • v) - fderiv ℝ (fderiv ℝ f) 0).le_opNorm₂ v v
    simp only [sub_apply, Real.norm_eq_abs, agQ] at h
    have zL : |fderiv ℝ (fderiv ℝ f) (t • v) v v - a * ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 := by
      apply h.trans
      nlinarith [(hball (acW t ⟨ht.1.le, ht.2.le⟩)).2,
        mul_nonneg (sub_nonneg.mpr (hball (acW t ⟨ht.1.le, ht.2.le⟩)).2.le)
          (sq_nonneg ‖v‖)]
    obtain ⟨hl, hu⟩ := abs_le.mp zL
    constructor <;> nlinarith
  have hu := fDs (T := 1) (by norm_num)
    fO bVN (fun t ht => (hbound t ht).2)
  have hl := fDs (T := 1) (H := -(a - ε) * ‖v‖ ^ 2)
    (by norm_num) (fun t ht => (fO t ht).neg) (fun t ht => (bVN t ht).neg)
    (fun t ht => by have h := (hbound t ht).1; nlinarith)
  simp only [Pi.neg_apply, one_smul, zero_smul, hzero, zero_apply, mul_zero,
    add_zero, one_pow, mul_one, neg_zero] at hu hl
  constructor <;> linarith
end Poincare.Analysis
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
structure ayA (I : mO) where
  chartedSpace : Qh (EuclideanHalfSpace 1) I.domain
  isManifold : Qu (𝓡∂ 1) ∞ I.domain
  aBh : Qk (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : I.domain → ℝ)
  aBy : (𝓡∂ 1).boundary I.domain =
    {t : I.domain | (t : ℝ) ∈ frontier I.domain}
  aWs : ∀ t : I.domain, Jb (𝓡∂ 1) t ≃L[ℝ] ℝ
  dQ3 : ∀ t,
    (aWs t).toContinuousLinearMap =
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : I.domain → ℝ) t
  qkU : Qk (𝓡∂ 1)
    ((𝓡∂ 1).prod 𝓘(ℝ, Qc ℝ (Fin 1))) ∞
    (fun t : I.domain ↦ Bundle.TotalSpace.mk'
      (Qc ℝ (Fin 1))
      (E := (Jb (𝓡∂ 1) : I.domain → Type _))
      t ((aWs t).symm 1))
namespace ayA
variable {I : mO}
abbrev Point (_D : ayA I) := I.domain
instance (D : ayA I) :
    Qh (EuclideanHalfSpace 1) D.Point := D.chartedSpace
instance (D : ayA I) : Qu (𝓡∂ 1) ∞ D.Point :=
  D.isManifold
noncomputable def apD (D : ayA I) (t : D.Point) :
    Jb (𝓡∂ 1) t := (D.aWs t).symm 1
end ayA
def aGP {I J : mO}
    (D : ayA I) (E : ayA J)
    (h : I.domain ⊆ J.domain) : D.Point → E.Point :=
  fun t ↦ ⟨t.val, h t.property⟩
structure a83 where
  interval : ∀ I : mO, ayA I
  aBh : ∀ I J (h : I.domain ⊆ J.domain),
    Qk (𝓡∂ 1) (𝓡∂ 1) ∞ (aGP (interval I) (interval J) h)
  jZe : ∀ I J (h : I.domain ⊆ J.domain) (t : (interval I).Point),
    mfderiv (𝓡∂ 1) (𝓡∂ 1) (aGP (interval I) (interval J) h) t
      ((interval I).apD t) =
      (interval J).apD (aGP (interval I) (interval J) h t)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle ContinuousLinearMap
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.l9.Realization
variable {EB : Type*} [Qb EB] [Qd ℝ EB]
  {HB : Type*} [Qa HB] {IB : Ql ℝ EB HB}
  {B : Type*} [Qa B] [Qh HB B]
  {F : Type*} [Qb F] [Qd ℝ F]
  {E : B → Type*} [∀ x, Qa (E x)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)]
  [Qa (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
theorem qlv (p₀ p : B)
    (hp : p ∈ (trivializationAt F E p₀).baseSet)
    (g : E p →L[ℝ] E p →L[ℝ] ℝ) (v w : F) :
    (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun p ↦ E p →L[ℝ] E p →L[ℝ] ℝ) p₀
      (TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) p g)).2 v w =
      g ((trivializationAt F E p₀).symmL ℝ p v)
        ((trivializationAt F E p₀).symmL ℝ p w) := by
  rw [hom_trivializationAt_apply]
  simp only [inCoordinates, comp_apply]
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (show p ∈ (trivializationAt (F →L[ℝ] ℝ) (fun p ↦ E p →L[ℝ] ℝ) p₀).baseSet from
      ⟨hp, mem_univ p⟩)]
  rw [hom_trivializationAt_apply]
  simp [inCoordinates]
theorem fPV [ContMDiffVectorBundle ∞ F E IB] (p : B) (v : F) :
    Ja IB (IB.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F x ((trivializationAt F E p).symmL ℝ x v)) p := by
  let e := trivializationAt F E p
  apply (e.contMDiffAt_section_iff (mem_baseSet_trivializationAt F E p)).mpr
  have hconst : Ja IB 𝓘(ℝ, F) ∞ (fun _ : B ↦ v) p := contMDiffAt_const
  apply hconst.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F E p)] with x hx
  have h := e.continuousLinearMapAt_symmL hx v (R := ℝ)
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx] at h
  exact h
variable {EM : Type*} [Qb EM] [Qd ℝ EM]
  {HM : Type*} [Qa HM] {J : Ql ℝ EM HM}
  {M : Type*} [Qa M] [Qh HM M]
  [FiniteDimensional ℝ F]
theorem jEV {b : M → B}
    {g : ∀ x, E (b x) →L[ℝ] E (b x) →L[ℝ] ℝ} {s : Set M} {p : M}
    (hb : ContMDiffWithinAt J IB ∞ b s p)
    (hg : ∀ v w, ContMDiffWithinAt J 𝓘(ℝ) ∞
      (fun x ↦ g x ((trivializationAt F E (b p)).symmL ℝ (b x) v)
        ((trivializationAt F E (b p)).symmL ℝ (b x) w)) s p) :
    ContMDiffWithinAt J (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun p ↦ E p →L[ℝ] E p →L[ℝ] ℝ) (b x) (g x)) s p := by
  apply contMDiffWithinAt_totalSpace.mpr
  refine ⟨hb, ?_⟩
  apply dA7
  intro v
  apply dA7
  intro w
  apply (hg v w).congr_of_eventuallyEq
  · filter_upwards [hb.continuousWithinAt.preimage_mem_nhdsWithin
      ((trivializationAt F E (b p)).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt F E (b p)))] with x hx
    exact qlv (b p) (b x) hx (g x) v w
  · exact qlv (b p) (b p)
      (mem_baseSet_trivializationAt F E (b p)) (g p) v w
end Poincare.l9.Realization
end
section
open Set Filter
open scoped Topology
open PoincareMT
namespace Poincare.l9.Realization
theorem gKH (I : mO) : Convex ℝ I.domain :=
  I.ordConnected.convex
theorem zqq (I : mO) :
    (interior I.domain).Nonempty :=
  (gKH I).nontrivial_iff_nonempty_interior.mp I.nontrivial
theorem exE (I : mO) : UniqueDiffOn ℝ I.domain :=
  uniqueDiffOn_convex (gKH I) (zqq I)
theorem iiV (I : mO) {t : ℝ} (ht : t ∈ I.domain) :
    t ∈ frontier I.domain ↔ IsLeast I.domain t ∨ IsGreatest I.domain t := by
  constructor
  · intro cW
    by_contra h
    have hleft : ∃ a ∈ I.domain, a < t := by
      by_contra hn
      push Not at hn
      exact h (Or.inl ⟨ht, fun a ha ↦ hn a ha⟩)
    have hright : ∃ b ∈ I.domain, t < b := by
      by_contra hn
      push Not at hn
      exact h (Or.inr ⟨ht, fun b hb ↦ hn b hb⟩)
    obtain ⟨a, ha, hat⟩ := hleft
    obtain ⟨b, hb, htb⟩ := hright
    have hInt : t ∈ interior (Icc a b) := by
      rw [interior_Icc]
      exact ⟨hat, htb⟩
    exact cW.2 (interior_mono (I.ordConnected.out ha hb) hInt)
  · rintro (hmin | hmax)
    · refine ⟨subset_closure ht, ?_⟩
      intro hInt
      have : t ∈ interior (Ici t) := interior_mono (fun _ hy ↦ hmin.2 hy) hInt
      simp only [interior_Ici, mem_Ioi, lt_self_iff_false] at this
    · refine ⟨subset_closure ht, ?_⟩
      intro hInt
      have : t ∈ interior (Iic t) := interior_mono (fun _ hy ↦ hmax.2 hy) hInt
      simp only [interior_Iic, mem_Iio, lt_self_iff_false] at this
theorem zqh (I : mO) {t : ℝ}
    (ht : t ∈ I.domain) :
    ∃ a b : ℝ, a < b ∧ t ∈ Icc a b ∧ Icc a b ⊆ I.domain ∧
      Icc a b ∈ 𝓝[I.domain] t := by
  by_cases hleft : ∃ a ∈ I.domain, a < t
  · obtain ⟨a, ha, hat⟩ := hleft
    by_cases hright : ∃ b ∈ I.domain, t < b
    · obtain ⟨b, hb, htb⟩ := hright
      exact ⟨a, b, hat.trans htb, ⟨hat.le, htb.le⟩, I.ordConnected.out ha hb,
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hat htb)⟩
    · refine ⟨a, t, hat, ⟨hat.le, le_rfl⟩, I.ordConnected.out ha ht, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hat)] with s hs has
      exact ⟨has.le, le_of_not_gt (fun hts ↦ hright ⟨s, hs, hts⟩)⟩
  · have hright : ∃ b ∈ I.domain, t < b := by
      obtain ⟨a, ha, b, hb, hab⟩ := I.nontrivial
      by_contra hn
      have heq : ∀ s ∈ I.domain, s = t := by
        intro s hs
        exact le_antisymm (le_of_not_gt (fun hts ↦ hn ⟨s, hs, hts⟩))
          (le_of_not_gt (fun hst ↦ hleft ⟨s, hs, hst⟩))
      exact hab ((heq a ha).trans (heq b hb).symm)
    obtain ⟨b, hb, htb⟩ := hright
    refine ⟨t, b, htb, ⟨le_rfl, htb.le⟩, I.ordConnected.out ht hb, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s hs hsb
    exact ⟨le_of_not_gt (fun hst ↦ hleft ⟨s, hs, hst⟩), hsb.le⟩
theorem zp3 (I J : mO)
    (hopen : ∃ U : Set ℝ, IsOpen U ∧ J.domain = I.domain ∩ U)
    {t : ℝ} (ht : t ∈ J.domain) :
    t ∈ frontier J.domain ↔ t ∈ frontier I.domain := by
  obtain ⟨U, hU, hJ⟩ := hopen
  have htI : t ∈ I.domain := by rw [hJ] at ht; exact ht.1
  have htU : t ∈ U := by rw [hJ] at ht; exact ht.2
  have hInt : t ∈ interior J.domain ↔ t ∈ interior I.domain := by
    rw [hJ, interior_inter, hU.interior_eq]
    exact and_iff_left htU
  change (t ∈ closure J.domain ∧ t ∉ interior J.domain) ↔
    (t ∈ closure I.domain ∧ t ∉ interior I.domain)
  simp only [subset_closure ht, subset_closure htI, true_and, hInt]
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {n : ℕ} {M : Type*} [Qa M]
  [Qh (Qc ℝ (Fin n)) M] [Qu (𝓡 n) ∞ M]
def byu (p : M) : TopologicalSpace.Opens (Qc ℝ (Fin n)) :=
  ⟨(chartAt (Qc ℝ (Fin n)) p).target,
    (chartAt (Qc ℝ (Fin n)) p).open_target⟩
noncomputable def aQI (p : M) (x : byu (n := n) p) : M :=
  (chartAt (Qc ℝ (Fin n)) p).symm x.val
omit [Qu (𝓡 n) ∞ M] in
theorem mbd (p : M) :
    Topology.IsOpenEmbedding (aQI (n := n) p) :=
  (chartAt (Qc ℝ (Fin n)) p).symm.isOpenEmbedding_restrict
theorem eym (p : M) :
    Qk (𝓡 n) (𝓡 n) ∞ (aQI (n := n) p) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_chart_symm.comp contMDiff_subtype_val.contMDiffOn (fun x _ ↦ x.property)
theorem iBQ (p : M) (x : Qc ℝ (Fin n))
    (hx : x ∈ (chartAt (Qc ℝ (Fin n)) p).target) :
    Qp (𝓡 n) (𝓡 n) ∞
      (chartAt (Qc ℝ (Fin n)) p).symm x := by
  let c := chartAt (Qc ℝ (Fin n)) p
  exact ⟨{
    toPartialEquiv := c.symm.toPartialEquiv
    open_source := c.open_target
    open_target := c.open_source
    contMDiffOn_toFun := contMDiffOn_chart_symm
    contMDiffOn_invFun := contMDiffOn_chart
  }, hx, fun _ _ ↦ rfl⟩
theorem ma7 (p : M) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (aQI (n := n) p) := by
  intro x
  exact IsLocalDiffeomorphAt.comp (I := 𝓡 n) (J := 𝓡 n) (K := 𝓡 n) (P := M) (n := ∞)
    (qlh (J := 𝓡 n) (byu p) x)
    (iBQ p x.val x.property)
noncomputable def zqJ (p : M) (x : Qc ℝ (Fin n))
    (hx : x ∈ (chartAt (Qc ℝ (Fin n)) p).target) :
    Qc ℝ (Fin n) ≃L[ℝ]
      Jb (𝓡 n) ((chartAt (Qc ℝ (Fin n)) p).symm x) :=
  (iBQ p x hx).mfderivToContinuousLinearEquiv (by simp)
theorem gKE (p : M) (x : byu (n := n) p)
    (v : Qc ℝ (Fin n)) :
    mfderiv (𝓡 n) (𝓡 n) (aQI p) x v =
      mfderiv (𝓡 n) (𝓡 n) (chartAt (Qc ℝ (Fin n)) p).symm x.val v := by
  change mfderiv (𝓡 n) (𝓡 n)
    ((chartAt (Qc ℝ (Fin n)) p).symm ∘ Subtype.val) x v = _
  rw [mfderiv_comp_apply x
    ((iBQ p x.val x.property).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)), cIN]
  rfl
theorem zqK (p : M) (v : Qc ℝ (Fin n)) :
    Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x : Qc ℝ (Fin n) ↦
        (⟨(chartAt (Qc ℝ (Fin n)) p).symm x,
          mfderiv (𝓡 n) (𝓡 n) (chartAt (Qc ℝ (Fin n)) p).symm x v⟩ :
          Qx (𝓡 n) M)) (chartAt (Qc ℝ (Fin n)) p).target := by
  let c := chartAt (Qc ℝ (Fin n)) p
  have hs : Qj (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart_symm
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    c.open_target.uniqueMDiffOn
  have hv : Qk (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x : Qc ℝ (Fin n) ↦ (⟨x, v⟩ : Qx (𝓡 n) _)) := by
    intro x
    exact contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  apply (ht.comp hv.contMDiffOn (fun _ hx ↦ hx)).congr
  intro x hx
  apply TotalSpace.ext
  · rfl
  · apply heq_of_eq
    change mfderiv (𝓡 n) (𝓡 n) c.symm x v =
      mfderivWithin (𝓡 n) (𝓡 n) c.symm c.target x v
    rw [mfderivWithin_of_isOpen c.open_target hx]
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace Poincare.l9.Realization
variable {E : Type*} [Qb E] [Qd ℝ E] [Jf E]
  {H : Type*} [Qa H] {I : Ql ℝ E H}
  {M : Type*} [Qa M] [Qh H M] [Qu I ∞ M]
theorem zqD {f : M → ℝ} (hf : Qk I 𝓘(ℝ) ∞ f)
    (V W : ∀ p : M, Jb I p) (O : Set M) (hO : IsOpen O) (x : M) (hx : x ∈ O)
    (hV : Ja I (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ (V p : Qx I M)) x)
    (hW : Ja I (I.prod 𝓘(ℝ, E)) ∞ (fun p ↦ (W p : Qx I M)) x)
    (a b : ℝ) (ha : ∀ p ∈ O, mfderiv I 𝓘(ℝ) f p (V p) = a)
    (hb : ∀ p ∈ O, mfderiv I 𝓘(ℝ) f p (W p) = b) :
    mfderiv I 𝓘(ℝ) f x (VectorField.mlieBracket I V W x) = 0 := by
  let c := extChartAt I x
  let V' := VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm V (range I)
  let W' := VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm W (range I)
  have hV' : DifferentiableWithinAt ℝ V' (range I) (c x) := by
    have hd : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E))
        (fun p ↦ (V p : Qx I M)) univ x :=
      (hV.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    simpa only [preimage_univ, univ_inter] using
      hd.differentiableWithinAt_mpullbackWithin_vectorField
  have hW' : DifferentiableWithinAt ℝ W' (range I) (c x) := by
    have hd : MDifferentiableWithinAt I (I.prod 𝓘(ℝ, E))
        (fun p ↦ (W p : Qx I M)) univ x :=
      (hW.mdifferentiableAt (by simp)).mdifferentiableWithinAt
    simpa only [preimage_univ, univ_inter] using
      hd.differentiableWithinAt_mpullbackWithin_vectorField
  have hcs : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ c.symm (range I) (c x) :=
    contMDiffWithinAt_extChartAt_symm_range_self x
  have hfs : ContDiffWithinAt ℝ ∞ (f ∘ c.symm) (range I) (c x) :=
    ((hf _).comp_contMDiffWithinAt (c x) hcs).contDiffWithinAt
  have afT (Z : ∀ p : M, Jb I p) (d : ℝ)
      (hd : ∀ p ∈ O, mfderiv I 𝓘(ℝ) f p (Z p) = d) :
      (fun y ↦ fderivWithin ℝ (f ∘ c.symm) (range I) y
        (VectorField.mpullbackWithin 𝓘(ℝ, E) I c.symm Z (range I) y)) =ᶠ[𝓝[range I] (c x)]
          (fun _ ↦ d) := by
    have hm : O ∈ 𝓝 (c.symm (c x)) := by
      rw [extChartAt_to_inv]
      exact hO.mem_nhds hx
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x,
      hcs.continuousWithinAt.eventually hm] with y hy hyO
    exact (zra x hy ((hf _).mdifferentiableAt (by simp)) Z).trans
      (hd _ hyO)
  have hVa : fderivWithin ℝ (fun y ↦ fderivWithin ℝ (f ∘ c.symm) (range I) y (V' y))
      (range I) (c x) = 0 := by
    rw [(afT V a ha).fderivWithin_eq_of_mem (mem_range_self _),
      fderivWithin_const_apply]
  have hWb : fderivWithin ℝ (fun y ↦ fderivWithin ℝ (f ∘ c.symm) (range I) y (W' y))
      (range I) (c x) = 0 := by
    rw [(afT W b hb).fderivWithin_eq_of_mem (mem_range_self _),
      fderivWithin_const_apply]
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  have a3X := VectorField.fderivWithin_apply_lieBracket hfs hn
    I.uniqueDiffOn (I.range_subset_closure_interior (mem_range_self _)) (mem_range_self _) hW' hV'
  rw [hWb, hVa] at a3X
  simp only [zero_apply, sub_self] at a3X
  rw [zrb x ((hf x).mdifferentiableAt (by simp))]
  simp only [VectorField.mlieBracket, VectorField.mlieBracketWithin_apply,
    preimage_univ, univ_inter, mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id]
  change fderivWithin ℝ (f ∘ c.symm) (range I) (c x)
    (VectorField.lieBracketWithin ℝ V' W' (range I) (c x)) = (0 : ℝ)
  exact a3X
end Poincare.l9.Realization
end
section
namespace PoincareMT
noncomputable def afw (Q a t : ℝ) : ℝ := Q * (t - a)
noncomputable def am6 (Q a s : ℝ) : ℝ := a + s / Q
@[simp]
theorem caW (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) :
    am6 Q a (afw Q a t) = t := by
  simp [am6, afw, hQ.ne']
@[simp]
theorem cgv (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) :
    afw Q a (am6 Q a s) = s := by
  simpa [afw, am6] using mul_div_cancel₀ s hQ.ne'
noncomputable def bLZ (Q : ℝ) (hQ : 0 < Q) (a : ℝ) : ℝ ≃o ℝ where
  toFun := afw Q a
  invFun := am6 Q a
  left_inv := caW Q hQ a
  right_inv := cgv Q hQ a
  map_rel_iff' := by
    intro s t
    change Q * (s - a) ≤ Q * (t - a) ↔ s ≤ t
    exact (mul_le_mul_iff_right₀ hQ).trans (sub_le_sub_iff_right a)
@[simp]
theorem oOk (Q : ℝ) (hQ : 0 < Q) (a t : ℝ) :
    bLZ Q hQ a t = afw Q a t := rfl
@[simp]
theorem xtk (Q : ℝ) (hQ : 0 < Q) (a s : ℝ) :
    (bLZ Q hQ a).symm s = am6 Q a s := rfl
theorem p76 (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    StrictMono (am6 Q a) :=
  (bLZ Q hQ a).symm.strictMono
noncomputable def alD (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) : mO where
  domain := afw Q a '' I.domain
  ordConnected := by
    let : I.domain.OrdConnected := I.ordConnected
    exact Set.ordConnected_image (bLZ Q hQ a)
  nontrivial := I.nontrivial.image (bLZ Q hQ a).injective
@[simp]
theorem u5s (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) :
    (alD Q hQ a I).domain = afw Q a '' I.domain := rfl
theorem a4i (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) (s : ℝ) :
    s ∈ (alD Q hQ a I).domain ↔ am6 Q a s ∈ I.domain := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa only [caW Q hQ a t] using ht
  · intro hs
    exact ⟨am6 Q a s, hs, cgv Q hQ a s⟩
@[simp]
theorem cmD (Q : ℝ) (hQ : 0 < Q) (a : ℝ)
    (I : mO) (t : ℝ) :
    afw Q a t ∈ (alD Q hQ a I).domain ↔ t ∈ I.domain := by
  rw [a4i Q hQ a I, caW Q hQ a t]
end PoincareMT
end
section
set_option autoImplicit true
open Matrix
namespace Poincare.LinearAlgebra
theorem aeV1
    (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    A.adjugate.transpose *ᵥ (u ⨯₃ v) = (A *ᵥ u) ⨯₃ (A *ᵥ v) := by
  rw [adjugate_fin_three]
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, vec3_dotProduct, transpose_apply] <;> ring
noncomputable def emt
    (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (LinearMap.toMatrix' A).adjugate.transpose *ᵥ p
theorem snp
    (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p v : Fin 3 → ℝ)
    (hv : p ⬝ᵥ v = 0) : emt A p ⬝ᵥ A v = 0 := by
  rw [emt, dotProduct_comm, dotProduct_transpose_mulVec,
    ← LinearMap.toMatrix'_mulVec A v, mulVec_mulVec, adjugate_mul,
    smul_mulVec, one_mulVec, dotProduct_smul, hv, smul_zero]
theorem snq
    (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p : Fin 3 → ℝ)
    (hp : p ⬝ᵥ p = 1)
    (hA : Set.InjOn A {v | p ⬝ᵥ v = 0}) : emt A p ≠ 0 := by
  obtain ⟨u, v, hu, hv, huv, jdH⟩ := sno p hp
  have hpu : p ⬝ᵥ u = 0 := by rw [← jdH, dotProduct_comm, dot_self_cross]
  have hpv : p ⬝ᵥ v = 0 := by rw [← jdH, dotProduct_comm, dot_cross_self]
  have mD : emt A p = A u ⨯₃ A v := by
    rw [emt, ← jdH, aeV1]
    simp only [LinearMap.toMatrix'_mulVec]
  rw [mD, crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff]
  intro a b hab
  have hpre : a • u + b • v = 0 := by
    apply hA
    · simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, hpu, hpv,
        smul_zero, add_zero]
    · simp
    · simpa using hab
  have ha := congrArg (fun w => u ⬝ᵥ w) hpre
  have hb := congrArg (fun w => v ⬝ᵥ w) hpre
  have hvu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  simpa [dotProduct_add, dotProduct_smul, hu, hv, huv, hvu] using And.intro ha hb
theorem aeV2
    (A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (p : Fin 3 → ℝ)
    (hp : p ⬝ᵥ p = 1)
    (hA : Set.InjOn A {v | p ⬝ᵥ v = 0}) :
    Function.Injective fun v =>
      A (v - (p ⬝ᵥ v) • p) + (p ⬝ᵥ v) • emt A p := by
  have r8 (v : Fin 3 → ℝ) : p ⬝ᵥ (v - (p ⬝ᵥ v) • p) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, hp]
  have hnormal (v : Fin 3 → ℝ) :
      emt A p ⬝ᵥ A (v - (p ⬝ᵥ v) • p) = 0 :=
    snp A p _ (r8 v)
  have hnn : emt A p ⬝ᵥ emt A p ≠ 0 := by
    simpa only [ne_eq, dotProduct_self_eq_zero] using snq A p hp hA
  intro u v huv
  dsimp only at huv
  have aFr := congrArg (fun w => emt A p ⬝ᵥ w) huv
  simp only [dotProduct_add, dotProduct_smul, hnormal, zero_add, smul_eq_mul] at aFr
  have huv' : p ⬝ᵥ u = p ⬝ᵥ v := mul_right_cancel₀ hnn aFr
  have mxr : u - (p ⬝ᵥ u) • p = v - (p ⬝ᵥ v) • p := by
    apply hA (r8 u) (r8 v)
    exact add_right_cancel (huv.trans (by rw [huv']))
  rwa [huv', sub_left_inj] at mxr
noncomputable def eYb
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3)) :
    (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap.comp
    (A.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
@[simp]
theorem aeV3
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    eYb A v = (A (WithLp.toLp 2 v)).ofLp := rfl
noncomputable def eYa
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3))
    (p : Qc ℝ (Fin 3)) : Qc ℝ (Fin 3) :=
  WithLp.toLp 2 (emt (eYb A) p)
private theorem fB8 (p v : Qc ℝ (Fin 3)) :
    inner ℝ p v = p ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
theorem mtq
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3))
    (p v : Qc ℝ (Fin 3)) (hv : inner ℝ p v = 0) :
    inner ℝ (eYa A p) (A v) = 0 := by
  simp only [fB8] at hv ⊢
  exact snp (eYb A) p v hv
theorem zIc
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3))
    (p : Qc ℝ (Fin 3)) (hp : inner ℝ p p = 1)
    (hA : Set.InjOn A {v | inner ℝ p v = 0}) : eYa A p ≠ 0 := by
  have hAc : Set.InjOn (eYb A) {v | p ⬝ᵥ v = 0} := by
    intro u hu v hv huv
    have h := hA (x₁ := WithLp.toLp 2 u) (x₂ := WithLp.toLp 2 v)
      (by simpa only [Set.mem_ofPred_eq, fB8, WithLp.ofLp_toLp] using hu)
      (by simpa only [Set.mem_ofPred_eq, fB8, WithLp.ofLp_toLp] using hv)
      (WithLp.ofLp_injective 2 huv)
    exact congrArg WithLp.ofLp h
  have hpc : p ⬝ᵥ p = 1 := by
    simpa only [fB8] using hp
  intro h
  exact snq _ _ hpc hAc (congrArg WithLp.ofLp h)
theorem qnF
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3))
    (p : Qc ℝ (Fin 3)) (hp : inner ℝ p p = 1)
    (hA : Set.InjOn A {v | inner ℝ p v = 0}) :
    Function.Injective fun v =>
      A (v - (inner ℝ p v) • p) + (inner ℝ p v) • eYa A p := by
  have hAc : Set.InjOn (eYb A) {v | p ⬝ᵥ v = 0} := by
    intro u hu v hv huv
    have h := hA (x₁ := WithLp.toLp 2 u) (x₂ := WithLp.toLp 2 v)
      (by simpa only [Set.mem_ofPred_eq, fB8, WithLp.ofLp_toLp] using hu)
      (by simpa only [Set.mem_ofPred_eq, fB8, WithLp.ofLp_toLp] using hv)
      (WithLp.ofLp_injective 2 huv)
    exact congrArg WithLp.ofLp h
  have hpc : p ⬝ᵥ p = 1 := by
    simpa only [fB8] using hp
  intro u v huv
  apply WithLp.ofLp_injective
  apply aeV2 _ _ hpc hAc
  simpa only [fB8, aeV3, eYa,
    WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp, WithLp.ofLp_toLp] using
    congrArg WithLp.ofLp huv
theorem zId
    (A : Qc ℝ (Fin 3) →L[ℝ] Qc ℝ (Fin 3))
    (p w : Qc ℝ (Fin 3)) (hp : inner ℝ p p = 1)
    (hA : Set.InjOn A {v | inner ℝ p v = 0}) :
    (∀ v, inner ℝ p v = 0 → inner ℝ w (A v) = 0) ↔
      ∃ c : ℝ, w = c • eYa A p := by
  let N := eYa A p
  let B : Qc ℝ (Fin 3) →ₗ[ℝ] Qc ℝ (Fin 3) :=
    A.toLinearMap.comp (LinearMap.id - (innerSL ℝ p).toLinearMap.smulRight p) +
      (innerSL ℝ p).toLinearMap.smulRight N
  have hB (v) : B v = A (v - inner ℝ p v • p) + inner ℝ p v • N := rfl
  constructor
  · intro hw
    have hi : Function.Injective B := qnF A p hp hA
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective.mp hi) w
    have ht : inner ℝ p (v - inner ℝ p v • p) = 0 := by
      simp only [inner_sub_right, inner_smul_right, hp, mul_one, sub_self]
    have hz := hw (v - inner ℝ p v • p) ht
    rw [← hv, hB, inner_add_left, inner_smul_left,
      mtq A p _ ht, mul_zero, add_zero] at hz
    have hzero := inner_self_eq_zero.mp hz
    refine ⟨inner ℝ p v, ?_⟩
    rw [← hv, hB, hzero, zero_add]
  · rintro ⟨c, rfl⟩ v hv
    rw [inner_smul_left, mtq A p v hv, mul_zero]
end Poincare.LinearAlgebra
end
section
open Set MeasureTheory Function Filter
open scoped ENNReal Topology
namespace Poincare.MeasureTheory.eKe
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
omit [MeasurableSpace X] [BorelSpace X] in
private theorem aeMu (x : X) {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {j : ℕ} {y : X} (hy : y ∈ shell x r j) :
    Real.exp (-dist x y ^ 2 / (c * r ^ 2)) ≤ Real.exp (-(j : ℝ) ^ 2 / c) := by
  apply Real.exp_le_exp.mpr
  have hsq : ((j : ℝ) * r) ^ 2 ≤ dist x y ^ 2 :=
    pow_le_pow_left₀ (by positivity) hy.1 2
  apply (div_le_div_iff₀ (by positivity : 0 < c * r ^ 2) hc).mpr
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsq)]
theorem sjv (μ : Measure X) (x : X)
    (n k : ℕ) {A B c r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hc : 0 < c) (hr : 0 < r) (hr1 : r ≤ 1)
    (hpos : 0 < μ.real (Metric.ball x r))
    (hfinite : ∀ R > 0, μ (Metric.ball x R) < ⊤)
    (hgrowth : ∀ R, r ≤ R → μ.real (Metric.ball x R) ≤
      A * (R / r) ^ n * Real.exp (B * R) * μ.real (Metric.ball x r))
    (hsum : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (n + k) *
      Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c)))
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    (afr : ∀ y, ‖f y‖ ≤ dist x y ^ k *
      (A / μ.real (Metric.ball x r)) * Real.exp (-dist x y ^ 2 / (c * r ^ 2))) :
    Integrable f μ ∧ (∫ y, ‖f y‖ ∂μ) ≤
      (A ^ 2 * ∑' j : ℕ, ((j : ℝ) + 1) ^ (n + k) *
        Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c)) * r ^ k := by
  let V := μ.real (Metric.ball x r)
  let K : ℕ → ℝ := fun j ↦ (((j : ℝ) + 1) * r) ^ k * (A / V) *
    Real.exp (-(j : ℝ) ^ 2 / c)
  let D : ℕ → ℝ := fun j ↦ (A ^ 2 * (((j : ℝ) + 1) ^ (n + k) *
    Real.exp (B * ((j : ℝ) + 1) - (j : ℝ) ^ 2 / c))) * r ^ k
  have aja (j : ℕ) : 0 < ((j : ℝ) + 1) * r := by positivity
  have m0s (j : ℕ) : r ≤ ((j : ℝ) + 1) * r := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hV (j : ℕ) : μ.real (shell x r j) ≤
      A * ((j : ℝ) + 1) ^ n * Real.exp (B * ((j : ℝ) + 1)) * V := by
    calc
      μ.real (shell x r j) ≤ μ.real (Metric.ball x (((j : ℝ) + 1) * r)) :=
        measureReal_mono (sjw x r j) (hfinite _ (aja j)).ne
      _ ≤ A * ((((j : ℝ) + 1) * r) / r) ^ n *
          Real.exp (B * (((j : ℝ) + 1) * r)) * V := hgrowth _ (m0s j)
      _ ≤ A * ((j : ℝ) + 1) ^ n * Real.exp (B * ((j : ℝ) + 1)) * V := by
        rw [mul_div_cancel_right₀ _ hr.ne']
        gcongr
        nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) + 1 by positivity)
          (sub_nonneg.mpr hr1)]
  have hK (j : ℕ) : 0 ≤ K j := by dsimp [K]; positivity
  have hD : Summable D := (hsum.mul_left (A ^ 2)).mul_right (r ^ k)
  have akj := aeMv μ x hr hf K D
    (fun j ↦ (measure_mono (sjw x r j)).trans_lt (hfinite _ (aja j)))
    (fun j y hy ↦ (afr y).trans (by
      dsimp [K]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ dist_nonneg hy.2.le k) (div_nonneg hA hpos.le))
        (aeMu x hr hc hy) (Real.exp_nonneg _)
        (by positivity)))
    (fun j ↦ (mul_le_mul_of_nonneg_left (hV j) (hK j)).trans_eq (by
      dsimp [K, D]
      rw [Real.exp_sub, mul_pow, pow_add]
      have hVne : V ≠ 0 := hpos.ne'
      rw [show -(j : ℝ) ^ 2 / c = -((j : ℝ) ^ 2 / c) by ring, Real.exp_neg]
      field_simp)) hD
  refine ⟨akj.1, akj.2.trans_eq ?_⟩
  dsimp [D]
  rw [tsum_mul_right, tsum_mul_left]
end Poincare.MeasureTheory.eKe
end
section
open Set Metric
open scoped Topology
universe u v
namespace Poincare.Topology
noncomputable section
open _root_.Topology.RelCWComplex
theorem adHa
    {X : Type u} [Qa X] [T2Space X]
    {Y : Type v} [Qa Y]
    (C D : Set X) [_root_.Topology.RelCWComplex C D]
    (f : C → Y)
    (dOq : ∀ (n : Nat) (j : cell C n),
      Qi (fun z : closedBall (0 : Fin n → ℝ) 1 =>
        f ⟨map n j z, closedCell_subset_complex n j ⟨z, z.property, rfl⟩⟩))
    (hbase : Qi (fun z : D => f ⟨z, base_subset_complex z.property⟩)) :
    Qi f := by
  apply continuous_iff_isClosed.mpr
  intro T hT
  let W : Set X := Subtype.val '' (f ⁻¹' T)
  have hWC : W ⊆ C := by rintro x ⟨z, _, rfl⟩; exact z.property
  have hW : IsClosed W := by
    apply (_root_.Topology.RelCWComplex.closed C W hWC).mpr
    constructor
    · intro n j
      let d : C(closedBall (0 : Fin n → ℝ) 1, X) :=
        ⟨fun z => map n j z, (continuousOn n j).domRestrict⟩
      let c (z : closedBall (0 : Fin n → ℝ) 1) : C :=
        ⟨d z, closedCell_subset_complex n j ⟨z, z.property, rfl⟩⟩
      have heq : d '' ((f ∘ c) ⁻¹' T) = W ∩ closedCell n j := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨c z, hz, rfl⟩, ⟨z, z.property, rfl⟩⟩
        · rintro ⟨⟨w, hw, hwx⟩, ⟨z, hz, hzx⟩⟩
          refine ⟨⟨z, hz⟩, ?_, hzx⟩
          have hcw : c ⟨z, hz⟩ = w := Subtype.ext (hzx.trans hwx.symm)
          change f (c ⟨z, hz⟩) ∈ T
          rw [hcw]
          exact hw
      rw [← heq]
      exact ((hT.preimage (dOq n j)).isCompact.image d.continuous).isClosed
    · let b (z : D) : C := ⟨z, base_subset_complex z.property⟩
      have heq : Subtype.val '' ((f ∘ b) ⁻¹' T) = W ∩ D := by
        ext x
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨b z, hz, rfl⟩, z.property⟩
        · rintro ⟨⟨w, hw, hwx⟩, hxD⟩
          refine ⟨⟨x, hxD⟩, ?_, rfl⟩
          have hbw : b ⟨x, hxD⟩ = w := Subtype.ext hwx.symm
          change f (b ⟨x, hxD⟩) ∈ T
          rw [hbw]
          exact hw
      rw [← heq]
      exact (isClosedBase C).isClosedMap_subtype_val _ (hT.preimage hbase)
  have hpre : Subtype.val ⁻¹' W = f ⁻¹' T :=
    preimage_image_eq _ Subtype.val_injective
  rw [← hpre]
  exact hW.preimage continuous_subtype_val
end
end Poincare.Topology
end
section
open Set Metric Topology
universe u
namespace Poincare.Topology
theorem adHf {E : Type u}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hne : s.Nonempty) (hi : Qs ℝ ((↑) : s → E))
    (S : Set E) (hS : convexHull ℝ (s : Set E) ⊆ S) :
    ∃ e : PartialEquiv (Fin (s.card - 1) → ℝ) S,
      e.source = ball 0 1 ∧
      e.target = Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∧
      Qt e (closedBall 0 1) ∧ Qt e.symm e.target ∧
      e '' closedBall 0 1 = Subtype.val ⁻¹' convexHull ℝ (s : Set E) ∧
      e '' sphere 0 1 = Subtype.val ⁻¹' intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  obtain ⟨e, hsource, htarget, he, yQ, hball, aaW⟩ :=
    adHg s hne hi
  obtain ⟨p, hp⟩ := hne
  let fallback : S := ⟨p, hS (subset_convexHull ℝ (s : Set E) hp)⟩
  let f : (Fin (s.card - 1) → ℝ) → S := fun x =>
    if hx : e x ∈ S then ⟨e x, hx⟩ else fallback
  have hf (x : Fin (s.card - 1) → ℝ) (hx : x ∈ closedBall 0 1) :
      (f x : E) = e x := by
    have hxS : e x ∈ S := hS (hball ▸ mem_image_of_mem e hx)
    simp only [f, dif_pos hxS]
  let restricted : PartialEquiv (Fin (s.card - 1) → ℝ) S := {
    toFun := f
    invFun := fun y => e.symm y.val
    source := ball 0 1
    target := Subtype.val ⁻¹' e.target
    map_source' := by
      intro x hx
      change (f x : E) ∈ e.target
      rw [hf x (ball_subset_closedBall hx)]
      exact e.map_source (hsource.symm ▸ hx)
    map_target' := by
      intro y hy
      exact hsource ▸ e.map_target hy
    left_inv' := by
      intro x hx
      rw [hf x (ball_subset_closedBall hx)]
      exact e.left_inv (hsource.symm ▸ hx)
    right_inv' := by
      intro y hy
      apply Subtype.ext
      rw [hf _ (ball_subset_closedBall (hsource ▸ e.map_target hy))]
      exact e.right_inv hy }
  have himage (B : Set (Fin (s.card - 1) → ℝ)) (hB : B ⊆ closedBall 0 1) :
      restricted '' B = Subtype.val ⁻¹' (e '' B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hf x (hB hx)).symm⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, Subtype.ext ((hf x (hB hx)).trans hxy)⟩
  refine ⟨restricted, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change Subtype.val ⁻¹' e.target = _
    rw [htarget]
  · apply IsEmbedding.subtypeVal.continuousOn_iff.mpr
    exact he.continuousOn.congr hf
  · exact yQ.comp continuous_subtype_val.continuousOn (fun _ hy => hy)
  · rw [himage _ Subset.rfl, hball]
  · rw [himage _ sphere_subset_closedBall, aaW]
theorem zX9 {E : Type u} [Qb E]
    [Qd ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hfinite : K.faces.Finite) :
    ∃ C : CWComplex (univ : Set K.space),
      letI := C
      CWComplex.Finite (univ : Set K.space) ∧
        ∀ n : ℕ, Nonempty (Topology.CWComplex.cell (univ : Set K.space) n ≃
          {s : K.faces // s.val.card = n + 1}) := by
  classical
  let : _root_.Finite K.faces := hfinite.to_subtype
  let cells : ℕ → Type u := fun n => {s : K.faces // s.val.card = n + 1}
  have hmaps (n : ℕ) (s : cells n) :
      ∃ e : PartialEquiv (Fin n → ℝ) K.space,
        e.source = ball 0 1 ∧
        e.target = Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s.val.val : Set E)) ∧
        Qt e (closedBall 0 1) ∧ Qt e.symm e.target ∧
        e '' closedBall 0 1 = Subtype.val ⁻¹' convexHull ℝ (s.val.val : Set E) ∧
        e '' sphere 0 1 = Subtype.val ⁻¹' intrinsicFrontier ℝ
          (convexHull ℝ (s.val.val : Set E)) := by
    rcases s with ⟨⟨s, hs⟩, hcard⟩
    change s.card = n + 1 at hcard
    have hdim : s.card - 1 = n := by omega
    subst n
    exact adHf s
      (K.nonempty_of_mem_faces hs) (K.indep hs) K.space (K.convexHull_subset_space hs)
  choose f hsource htarget afe yQ hclosed fq using hmaps
  have r0Y (n : ℕ) : _root_.Finite (cells n) := inferInstance
  have hbounded : ∀ᶠ n in Filter.atTop, IsEmpty (cells n) := by
    obtain ⟨N, hN⟩ := (hfinite.image Finset.card).bddAbove
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ⟨fun s => ?_⟩⟩
    have hs := hN (mem_image_of_mem Finset.card s.val.property)
    have hc := s.property
    omega
  have hopen (n : ℕ) (s : cells n) : f n s '' ball 0 1 =
      Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s.val.val : Set E)) := by
    rw [← hsource n s, (f n s).image_source_eq_target, htarget]
  have aDB (s t : Finset E) (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hne : s ≠ t) :
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
        (intrinsicInterior ℝ (convexHull ℝ (t : Set E))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have a8f : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
      rw [Finset.coe_inter]
      exact K.inter_subset_convexHull hs ht
        ⟨intrinsicInterior_subset hx, intrinsicInterior_subset hy⟩
    by_cases hst : s ⊆ t
    · have kZ : s ∩ t ⊂ t := by
        rw [Finset.inter_eq_left.mpr hst]
        exact lt_of_le_of_ne hst hne
      exact Set.disjoint_left.mp (r0Z t (s ∩ t)
        (K.nonempty_of_mem_faces ht) (K.indep ht) kZ) hy a8f
    · have kZ : s ∩ t ⊂ s := by
        refine lt_of_le_of_ne Finset.inter_subset_left ?_
        intro heq
        exact hst (heq ▸ Finset.inter_subset_right)
      exact Set.disjoint_left.mp (r0Z s (s ∩ t)
        (K.nonempty_of_mem_faces hs) (K.indep hs) kZ) hx a8f
  have hdisjoint : (univ : Set (Σ n, cells n)).PairwiseDisjoint
      (fun ni => f ni.1 ni.2 '' ball 0 1) := by
    intro ⟨n, s⟩ _ ⟨m, t⟩ _ hne
    change Disjoint (f n s '' ball 0 1) (f m t '' ball 0 1)
    rw [hopen, hopen]
    apply Disjoint.preimage
    apply aDB _ _ s.val.property t.val.property
    intro heq
    have n8 : s.val = t.val := Subtype.ext heq
    have hdim : n = m := by
      have hs := s.property
      have ht := t.property
      rw [n8] at hs
      omega
    subst m
    exact hne (congrArg (Sigma.mk n) (Subtype.ext n8))
  have aph (n : ℕ) (s : cells n) : MapsTo (f n s) (sphere 0 1)
      (⋃ (m < n) (t : cells m), f m t '' closedBall 0 1) := by
    intro x hx
    have cW : (f n s x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (s.val.val : Set E)) := by
      change f n s x ∈ Subtype.val ⁻¹' intrinsicFrontier ℝ _
      rw [← fq]
      exact mem_image_of_mem (f n s) hx
    rw [nww s.val.val
      (K.nonempty_of_mem_faces s.val.property) (K.indep s.val.property)] at cW
    obtain ⟨i, hi⟩ := mem_iUnion.mp cW
    let t := s.val.val.erase (i : E)
    have ht : t.Nonempty := Finset.coe_nonempty.mp
      (convexHull_nonempty_iff.mp ⟨_, hi⟩)
    have cPq : t ∈ K.faces := K.down_closed s.val.property (Finset.erase_subset _ _) ht
    have hcard : t.card = n := by
      dsimp only [t]
      rw [Finset.card_erase_of_mem i.property, s.property, Nat.add_sub_cancel]
    have hn : 0 < n := by
      have := Finset.card_pos.mpr ht
      omega
    let lower : cells (n - 1) := ⟨⟨t, cPq⟩, by dsimp; omega⟩
    refine mem_iUnion.mpr ⟨n - 1, mem_iUnion.mpr ⟨by omega,
      mem_iUnion.mpr ⟨lower, ?_⟩⟩⟩
    rw [hclosed]
    exact hi
  have hcover : ⋃ (n : ℕ) (s : cells n), f n s '' closedBall 0 1 =
      (univ : Set K.space) := by
    apply Subset.antisymm (subset_univ _)
    intro x _
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.property
    let cell : cells (s.card - 1) := ⟨⟨s, hs⟩,
      (Nat.sub_add_cancel (Finset.one_le_card.mpr (K.nonempty_of_mem_faces hs))).symm⟩
    refine mem_iUnion.mpr ⟨s.card - 1, mem_iUnion.mpr ⟨cell, ?_⟩⟩
    rw [hclosed]
    exact hx
  let C := CWComplex.mkFinite univ cells f hbounded r0Y hsource afe yQ
    hdisjoint aph hcover
  refine ⟨C, ?_, fun n => ⟨Equiv.refl _⟩⟩
  exact CWComplex.finite_mkFinite univ cells f hbounded r0Y hsource afe yQ
    hdisjoint aph hcover
end Poincare.Topology
end
section
open Set
open scoped Topology
namespace Poincare.Topology
variable {X I : Type*} [Qa X]
theorem lfj
    (A : I → Set X) (hclosed : ∀ i, IsClosed (A i))
    (l7 : ∀ i, closure (interior (A i)) = A i)
    (hdisjoint : Pairwise (fun i j => Disjoint (interior (A i)) (interior (A j))))
    (hcover : (⋃ i, A i) = univ)
    {p : X} {K W U V : Set X} (hW : W ∈ 𝓝 p)
    (asY : W \ K = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (nyv : U.Nonempty) (nyw : V.Nonempty)
    (hpU : p ∈ closure U) (hpV : p ∈ closure V)
    (hdense : W ⊆ closure (U ∪ V))
    (cW : ∀ i, W ∩ frontier (A i) ⊆ K)
    (ah0 : ∃ i, p ∈ frontier (A i)) :
    ∃ i j : I, i ≠ j ∧ U ⊆ interior (A i) ∧ V ⊆ interior (A j) ∧
      ∀ k, p ∈ A k ↔ k = i ∨ k = j := by
  have aMk (i : I) : p ∉ interior (A i) := by
    obtain ⟨k, hpk⟩ := ah0
    by_cases hki : k = i
    · subst k
      exact hpk.2
    · have h := (hdisjoint hki).closure_left isOpen_interior
      rw [l7 k] at h
      exact disjoint_left.mp h ((hclosed k).closure_eq ▸ hpk.1)
  have hUV : U ∪ V ⊆ W \ K := asY.symm.subset
  have kH {S : Set X} (hS : IsPreconnected S) (feO : S.Nonempty)
      (hSsub : S ⊆ U ∪ V) : ∃ i, S ⊆ interior (A i) := by
    obtain ⟨s, hs⟩ := feO
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show s ∈ ⋃ i, A i from hcover.symm ▸ mem_univ s)
    have kO : Disjoint S (frontier (A i)) := by
      apply disjoint_left.mpr
      intro z hz avH
      exact (hUV (hSsub hz)).2 (cW i ⟨(hUV (hSsub hz)).1, avH⟩)
    have hsint : s ∈ interior (A i) := by
      by_contra h
      exact disjoint_left.mp kO hs ⟨subset_closure hi, h⟩
    exact ⟨i, beV hS kO ⟨s, hs, hsint⟩⟩
  obtain ⟨i, hi⟩ := kH hU nyv subset_union_left
  obtain ⟨j, hj⟩ := kH hV nyw subset_union_right
  have cQV : p ∈ A i := (closure_minimal (hi.trans interior_subset) (hclosed i)) hpU
  have hpAj : p ∈ A j := (closure_minimal (hj.trans interior_subset) (hclosed j)) hpV
  have hij : i ≠ j := by
    intro heq
    have hsub : U ∪ V ⊆ A i := union_subset (hi.trans interior_subset)
      (heq ▸ hj.trans interior_subset)
    have hWA : W ⊆ A i := hdense.trans (closure_minimal hsub (hclosed i))
    exact aMk i (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hW hWA))
  refine ⟨i, j, hij, hi, hj, ?_⟩
  intro k
  constructor
  · intro hpk
    have egq : p ∈ closure (interior (A k)) := (l7 k).symm ▸ hpk
    obtain ⟨z, hzW, hzA⟩ := mem_closure_iff.mp egq
      (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hW)
    obtain ⟨q, hqA, g2y⟩ := mem_closure_iff.mp (hdense (interior_subset hzW))
      (interior (A k)) isOpen_interior hzA
    rcases g2y with hqU | hqV
    · exact Or.inl (by
        by_contra hki
        exact disjoint_left.mp (hdisjoint hki) hqA (hi hqU))
    · exact Or.inr (by
        by_contra hkj
        exact disjoint_left.mp (hdisjoint hkj) hqA (hj hqV))
  · rintro (rfl | rfl)
    · exact cQV
    · exact hpAj
end Poincare.Topology
end
section
open Set
namespace Poincare.Topology
theorem adNI
    {X : Type*} [Qa X] [Qr X]
    {S : Set X} (hS : IsOpen S) (R : Finset X)
    (hcover : (⋃ y ∈ R, closure (connectedComponentIn S y)) = univ)
    {x : X} (hx : x ∈ S) :
    ∃ y ∈ R, connectedComponentIn S x = connectedComponentIn S y := by
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ x)
  obtain ⟨z, hzx, hzy⟩ := mem_closure_iff.mp hxy _ hS.connectedComponentIn
    (mem_connectedComponentIn hx)
  exact ⟨y, hy, (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm⟩
theorem adNh
    {X : Type*} [Qa X] {S : Set X}
    [Finite (ConnectedComponents S)] (hS : Dense S) :
    ∃ R : Finset X, (∀ x ∈ R, x ∈ S) ∧
      (∀ x ∈ R, ∀ y ∈ R, connectedComponentIn S x = connectedComponentIn S y → x = y) ∧
      (⋃ x ∈ R, closure (connectedComponentIn S x)) = univ := by
  classical
  choose a ha using (ConnectedComponents.surjective_coe :
    Function.Surjective (ConnectedComponents.mk : S → ConnectedComponents S))
  let R := (finite_range (fun q => (a q : X))).toFinset
  have hR (x : X) : x ∈ R ↔ ∃ q, (a q : X) = x := by
    simp only [R, Finite.mem_toFinset, mem_range]
  have hcover : (⋃ x ∈ R, connectedComponentIn S x) = S := by
    apply Subset.antisymm
    · exact iUnion₂_subset fun x _ => connectedComponentIn_subset S x
    · intro x hx
      let q := ConnectedComponents.mk (⟨x, hx⟩ : S)
      have hrep : ConnectedComponents.mk (a q) =
          ConnectedComponents.mk (⟨x, hx⟩ : S) := ha q
      refine mem_iUnion₂.mpr ⟨a q, (hR _).mpr ⟨q, rfl⟩, ?_⟩
      rw [connectedComponentIn_eq_image (a q).property]
      exact ⟨⟨x, hx⟩, ConnectedComponents.coe_eq_coe'.mp hrep.symm, rfl⟩
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := (hR x).mp hx
    exact (a q).property
  · intro x hx y hy hxy
    obtain ⟨q, rfl⟩ := (hR x).mp hx
    obtain ⟨q', rfl⟩ := (hR y).mp hy
    have hcc : ConnectedComponents.mk (a q) = ConnectedComponents.mk (a q') := by
      rw [connectedComponentIn_eq_image (a q).property,
        connectedComponentIn_eq_image (a q').property,
        (image_injective.mpr Subtype.coe_injective).eq_iff] at hxy
      exact ConnectedComponents.coe_eq_coe.mpr hxy
    have hqq' : q = q' := (ha q).symm.trans (hcc.trans (ha q'))
    exact congrArg (fun q => (a q : X)) hqq'
  · rw [← R.closure_biUnion, hcover, hS.closure_eq]
theorem lff
    {X I : Type*} [Qa X] (s : Finset I) (A : I → Set X)
    (hclosed : ∀ i ∈ s, IsClosed (A i)) :
    Dense (⋃ i ∈ s, frontier (A i))ᶜ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have heq : (⋃ j ∈ insert i s, frontier (A j)) =
          frontier (A i) ∪ ⋃ j ∈ s, frontier (A j) := by simp
      rw [heq, compl_union]
      exact (interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (hclosed i (Finset.mem_insert_self _ _)))).inter_of_isOpen_left
          (ih (fun j hj => hclosed j (Finset.mem_insert_of_mem hj)))
          isClosed_frontier.isOpen_compl
end Poincare.Topology
end
section
noncomputable section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qa X]
private theorem r57
    {C : Set X} {γ : ℝ → X} (hγ : Qi γ) {a b : ℝ}
    (hC : γ '' Icc a b = C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ α : ℝ → X, Qi α ∧ MapsTo α (Icc (0 : ℝ) 1) C ∧
      α 0 = x ∧ α 1 = y := by
  obtain ⟨s, hs, hxs⟩ := hC.symm ▸ hx
  obtain ⟨t, ht, hyt⟩ := hC.symm ▸ hy
  let u : ℝ → ℝ := fun v => (1 - v) * s + v * t
  have hu : Qi u :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  refine ⟨γ ∘ u, hγ.comp hu, ?_, ?_, ?_⟩
  · intro v hv
    rw [← hC]
    refine ⟨u v, ?_, rfl⟩
    dsimp only [u]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hs.1),
        mul_nonneg hv.1 (sub_nonneg.mpr ht.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hs.2),
        mul_nonneg hv.1 (sub_nonneg.mpr ht.2)]
  · simpa [u] using hxs
  · simpa [u] using hyt
theorem zLr
    {K : Set X} (b : Fin 2 × Fin 2 → K) (hb : Function.Injective b)
    (ahM : ∀ q ∈ K, ∃ (γ : ℝ → X) (a d : ℝ),
      Qi γ ∧ Function.Injective γ ∧ a < d ∧
      γ '' Icc a d = connectedComponentIn K q ∧
      range (fun i => (b i : X)) ∩ connectedComponentIn K q = {γ a, γ d})
    (muw : ∀ (α β : ℝ → X),
      Qt α (Icc (0 : ℝ) 1) → Qt β (Icc (0 : ℝ) 1) →
      MapsTo α (Icc (0 : ℝ) 1) K → MapsTo β (Icc (0 : ℝ) 1) K →
      α 0 = b (1, 1) → α 1 = b (0, 0) →
      β 0 = b (0, 1) → β 1 = b (1, 0) →
      ¬ Disjoint (α '' Icc (0 : ℝ) 1) (β '' Icc (0 : ℝ) 1)) :
    (∀ i j, (b i : X) ∈ connectedComponentIn K (b j) ↔ i.1 = j.1) ∨
      (∀ i j, (b i : X) ∈ connectedComponentIn K (b j) ↔ i.2 = j.2) := by
  classical
  have hbi : Function.Injective (fun i => (b i : X)) :=
    fun i j hij => hb (Subtype.ext hij)
  have aiS (q : K) : Nat.card {i // (b i : X) ∈ connectedComponentIn K q} = 2 := by
    obtain ⟨γ, a, d, _, hγi, had, _, axW⟩ := ahM q q.property
    exact qvI hbi
      (fun h => had.ne (hγi h)) axW
  obtain ⟨E⟩ := adTx b
    (by simp [Nat.card_eq_fintype_card]) aiS
  let c : Fin 2 × Fin 2 → Fin 2 := fun i => E (ConnectedComponents.mk (b i))
  have hc (i) (q : K) : c i = E (ConnectedComponents.mk q) ↔
      (b i : X) ∈ connectedComponentIn K q := by
    change E (ConnectedComponents.mk (b i)) = E (ConnectedComponents.mk q) ↔ _
    rw [E.injective.eq_iff]
    exact gNZ (b i) q
  have hcard (j : Fin 2) : (Finset.univ.filter (fun i => c i = j)).card = 2 := by
    obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe (E.symm j)
    have hj : E (ConnectedComponents.mk q) = j := by rw [hq]; exact E.apply_symm_apply j
    have heq : {i | c i = j} = {i | (b i : X) ∈ connectedComponentIn K q} := by
      ext i
      rw [← hj]
      exact hc i q
    have hh := aiS q
    change Nat.card {i : Fin 2 × Fin 2 | (b i : X) ∈ connectedComponentIn K q} = 2 at hh
    rw [← heq, Nat.card_eq_fintype_card, Fintype.card_subtype] at hh
    exact hh
  have atY : c (0, 0) ≠ c (1, 1) := by
    intro hdiag
    obtain ⟨abZ, hsep⟩ := adTB c hcard hdiag
    obtain ⟨γ, a, d, hγ, _, _, hγC, _⟩ := ahM (b (0, 0)) (b (0, 0)).property
    obtain ⟨δ, l, u, hδ, _, _, hδC, _⟩ := ahM (b (0, 1)) (b (0, 1)).property
    obtain ⟨α, hα, hαC, hα0, hα1⟩ := r57 hγ hγC
      ((hc (1, 1) (b (0, 0))).mp hdiag.symm)
      (mem_connectedComponentIn (b (0, 0)).property)
    obtain ⟨β, hβ, hβC, hβ0, hβ1⟩ := r57 hδ hδC
      (mem_connectedComponentIn (b (0, 1)).property)
      ((hc (1, 0) (b (0, 1))).mp abZ.symm)
    apply muw α β hα.continuousOn hβ.continuousOn
      (fun t ht => connectedComponentIn_subset K (b (0, 0)) (hαC ht))
      (fun t ht => connectedComponentIn_subset K (b (0, 1)) (hβC ht))
      hα0 hα1 hβ0 hβ1
    apply disjoint_left.mpr
    rintro x ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    have hx₀ := hαC hs
    have hx₁ : α s ∈ connectedComponentIn K (b (0, 1)) := hts ▸ hβC ht
    have heq := (connectedComponentIn_eq hx₀).trans (connectedComponentIn_eq hx₁).symm
    have hmem : (b (0, 0) : X) ∈ connectedComponentIn K (b (0, 1)) :=
      heq ▸ mem_connectedComponentIn (b (0, 0)).property
    exact hsep ((hc (0, 0) (b (0, 1))).mpr hmem)
  rcases adTA c hcard atY with fO | kJ
  · exact Or.inl (fun i j => (hc i (b j)).symm.trans (fO i j))
  · exact Or.inr (fun i j => (hc i (b j)).symm.trans (kJ i j))
end Poincare.Topology
end
end
section
noncomputable section
open Set Function
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem eeQ
    {I : Type*} [Finite I] (C : I → Set X)
    (hclosed : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsPreconnected (C i))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    {L : Set X} (hcover : (⋃ i, C i) = L) {i : I} {p : X} (hp : p ∈ C i) :
    connectedComponentIn L p = C i := by
  classical
  let R : Set X := ⋃ j : {j : I // j ≠ i}, C j
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun j => hclosed j)
  have hsep : Disjoint (C i) R := by
    apply disjoint_left.mpr
    intro x hxi hxR
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
    exact disjoint_left.mp (hdisjoint j.property.symm) hxi hj
  have hsub : C i ⊆ L := fun x hx => hcover.subset (mem_iUnion_of_mem i hx)
  have hLR : L ⊆ C i ∪ R := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover.superset hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion_of_mem ⟨j, hji⟩ hj)
  apply Subset.antisymm
  · have aqU := isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponentIn (x := p) (F := L))
      (C i) R (hclosed i) hR ((connectedComponentIn_subset L p).trans hLR)
      (by rw [hsep.inter_eq, inter_empty])
    rcases aqU with hleft | hright
    · exact hleft
    · exact False.elim (disjoint_left.mp hsep hp
        (hright (mem_connectedComponentIn (hsub hp))))
  · exact (hconn i).subset_connectedComponentIn hp hsub
theorem eAG
    {I : Type*} [Finite I] (C : I → Set X)
    (hclosed : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsConnected (C i))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    {L : Set X} (hcover : (⋃ i, C i) = L) :
    Nat.card (ConnectedComponents L) = Nat.card I := by
  classical
  choose p hp using fun i => (hconn i).nonempty
  have hsub (i : I) : C i ⊆ L := fun x hx => hcover.subset (mem_iUnion_of_mem i hx)
  let q (i : I) : L := ⟨p i, hsub i (hp i)⟩
  let f (i : I) : ConnectedComponents L := ConnectedComponents.mk (q i)
  have xO (i : I) : connectedComponentIn L (p i) = C i :=
    eeQ C hclosed
      (fun j => (hconn j).isPreconnected) hdisjoint hcover (hp i)
  have hinj : Injective f := by
    intro i j hij
    have hm := (gNZ (q i) (q j)).mp hij
    change p i ∈ connectedComponentIn L (p j) at hm
    rw [xO j] at hm
    by_contra hne
    exact disjoint_left.mp (hdisjoint hne) (hp i) hm
  have hsurj : Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.superset x.property)
    refine ⟨i, ?_⟩
    apply Eq.symm
    apply (gNZ x (q i)).mpr
    change (x : X) ∈ connectedComponentIn L (p i)
    rw [xO i]
    exact hi
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
theorem qv4
    (A B : Fin 2 → Set X) (b : Fin 2 × Fin 2 → X)
    (hA : ∀ i, IsConnected (A i)) (hB : ∀ i, IsConnected (B i))
    (hbA : ∀ i, b i ∈ A i.1) (hbB : ∀ i, b i ∈ B i.2) :
    IsConnected ((⋃ i, A i) ∪ ⋃ i, B i) := by
  have h00 : IsConnected (A 0 ∪ B 0) :=
    (hA 0).union ⟨b (0, 0), hbA (0, 0), hbB (0, 0)⟩ (hB 0)
  have h10 : IsConnected ((A 0 ∪ B 0) ∪ A 1) :=
    h00.union ⟨b (1, 0), Or.inr (hbB (1, 0)), hbA (1, 0)⟩ (hA 1)
  have h01 : IsConnected (((A 0 ∪ B 0) ∪ A 1) ∪ B 1) :=
    h10.union ⟨b (0, 1), Or.inl (Or.inl (hbA (0, 1))), hbB (0, 1)⟩ (hB 1)
  have heq : (((A 0 ∪ B 0) ∪ A 1) ∪ B 1) = (⋃ i, A i) ∪ ⋃ i, B i := by
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
    tauto
  exact heq ▸ h01
theorem qv6
    (A B : Fin 2 → Set X) (b : Fin 2 × Fin 2 → X)
    (hAc : ∀ i, IsClosed (A i)) (hBc : ∀ i, IsClosed (B i))
    (hA : ∀ i, IsConnected (A i)) (hB : ∀ i, IsConnected (B i))
    (hAd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hBd : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hbA : ∀ i, b i ∈ A i.1) (hbB : ∀ i, b i ∈ B i.1)
    (nZ : ∀ i j, A i ∩ B j ⊆ range b) :
    let L := (⋃ i, A i) ∪ ⋃ i, B i
    (∀ i p, p ∈ A i ∪ B i → connectedComponentIn L p = A i ∪ B i) ∧
      Pairwise (fun i j => Disjoint (A i ∪ B i) (A j ∪ B j)) ∧
      Nat.card (ConnectedComponents L) = 2 := by
  let C (i : Fin 2) := A i ∪ B i
  have hclosed (i : Fin 2) : IsClosed (C i) := (hAc i).union (hBc i)
  have hconn (i : Fin 2) : IsConnected (C i) :=
    (hA i).union ⟨b (i, 0), hbA (i, 0), hbB (i, 0)⟩ (hB i)
  have mD (i j : Fin 2) (hij : i ≠ j) : Disjoint (A i) (B j) := by
    apply disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, rfl⟩ := nZ i j ⟨hxi, hxj⟩
    have hki : k.1 = i := by
      by_contra hne
      exact disjoint_left.mp (hAd hne) (hbA k) hxi
    have hkj : k.1 = j := by
      by_contra hne
      exact disjoint_left.mp (hBd hne) (hbB k) hxj
    exact hij (hki.symm.trans hkj)
  have hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro i j hij
    exact disjoint_union_left.mpr ⟨
      disjoint_union_right.mpr ⟨hAd hij, mD i j hij⟩,
      disjoint_union_right.mpr ⟨(mD j i hij.symm).symm, hBd hij⟩⟩
  have hcover : (⋃ i, C i) = (⋃ i, A i) ∪ ⋃ i, B i := iUnion_union_distrib A B
  dsimp only
  refine ⟨fun i p hp => eeQ C hclosed
    (fun i => (hconn i).isPreconnected) hdisjoint hcover hp, hdisjoint, ?_⟩
  simpa using eAG C hclosed hconn hdisjoint hcover
theorem zL7
    {I J : Type*} [Finite I] (C : I → Set X)
    (hclosed : ∀ i, IsClosed (C i)) (hconn : ∀ i, IsPreconnected (C i))
    (hdisjoint : Pairwise (fun i j => Disjoint (C i) (C j)))
    {L : Set X} (hcover : (⋃ i, C i) = L)
    (b : J → X) (k : J → I) (hb : ∀ j, b j ∈ C (k j)) (i j : J) :
    k i = k j ↔ b i ∈ connectedComponentIn L (b j) := by
  rw [eeQ C hclosed hconn hdisjoint hcover (hb j)]
  constructor
  · intro he
    exact he ▸ hb i
  · intro hi
    by_contra hne
    exact disjoint_left.mp (hdisjoint hne) (hb i) hi
theorem qv3
    (k : Fin 2 × Fin 2 → Fin 2)
    (hk : ∀ i j, k i = k j ↔ i.1 = j.1) :
    ∃ E : Fin 2 ≃ Fin 2, ∀ i, k i = E i.1 := by
  let f (i : Fin 2) := k (i, 0)
  have hinj : Injective f := fun i j hij => (hk (i, 0) (j, 0)).mp hij
  let E : Fin 2 ≃ Fin 2 := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨E, fun i => (hk i (i.1, 0)).mpr rfl⟩
theorem qv5
    (k : Fin 2 × Fin 2 → Fin 2)
    (hk : ∀ i j, k i = k j ↔ i.2 = j.2) :
    ∃ E : Fin 2 ≃ Fin 2, ∀ i, k i = E i.2 := by
  let f (i : Fin 2) := k (0, i)
  have hinj : Injective f := fun i j hij => (hk (0, i) (0, j)).mp hij
  let E : Fin 2 ≃ Fin 2 := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact ⟨E, fun i => (hk i (0, i.2)).mpr rfl⟩
end Poincare.Topology
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X] [Qr X]
theorem zIz
    {f : X → ℝ} (hf : Qi f) (p : X) (a : ℝ)
    (hlocal : ∀ x, f x = a → jd9 f univ a x) :
    ∃ U : Set X, IsOpen U ∧
      closure (connectedComponentIn (f ⁻¹' Iio a) p) ⊆ U ∧
      U ∩ f ⁻¹' Iic a ⊆ closure (connectedComponentIn (f ⁻¹' Iio a) p) := by
  let C := connectedComponentIn (f ⁻¹' Iio a) p
  let K := closure C
  have hKsub : K ⊆ f ⁻¹' Iic a :=
    closure_minimal ((connectedComponentIn_subset _ _).trans
      (preimage_mono Iio_subset_Iic_self)) (isClosed_Iic.preimage hf)
  have kH (x : X) (hx : x ∈ K) (V : Set X) (hV : IsOpen V) (hxV : x ∈ V)
      (hconn : IsPreconnected (V ∩ f ⁻¹' Iio a)) : V ∩ f ⁻¹' Iio a ⊆ C := by
    obtain ⟨z, hzV, hzC⟩ := mem_closure_iff.mp hx V hV hxV
    have hz : z ∈ V ∩ f ⁻¹' Iio a := ⟨hzV, connectedComponentIn_subset _ _ hzC⟩
    have hs := hconn.subset_connectedComponentIn hz inter_subset_right
    rwa [← connectedComponentIn_eq hzC] at hs
  have biR (x : X) (hx : x ∈ K) :
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ f ⁻¹' Iic a ⊆ K := by
    by_cases hxa : f x < a
    · let V := connectedComponentIn (f ⁻¹' Iio a) x
      have hV : IsOpen V := (isOpen_Iio.preimage hf).connectedComponentIn
      have hxV : x ∈ V := mem_connectedComponentIn hxa
      have heq : V ∩ f ⁻¹' Iio a = V := inter_eq_left.mpr (connectedComponentIn_subset _ _)
      have hs := kH x hx V hV hxV
        (by rw [heq]; exact isPreconnected_connectedComponentIn)
      refine ⟨V, hV, hxV, fun y hy => subset_closure ?_⟩
      exact hs ⟨hy.1, connectedComponentIn_subset _ _ hy.1⟩
    · have hxa : f x = a := le_antisymm (hKsub hx) (le_of_not_gt hxa)
      obtain ⟨V, hV, hxV, _, hconn, hdense⟩ := hlocal x hxa
      exact ⟨V, hV, hxV, fun y hy =>
        closure_mono (kH x hx V hV hxV hconn) (hdense hy)⟩
  choose V hV hxV hVK using biR
  refine ⟨⋃ x ∈ K, V x ‹x ∈ K›, isOpen_iUnion fun x => isOpen_iUnion (hV x), ?_, ?_⟩
  · intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, hxV x hx⟩
  · rintro y ⟨hy, hya⟩
    obtain ⟨x, hx, hyV⟩ := mem_iUnion₂.mp hy
    exact hVK x hx ⟨hyV, hya⟩
end Poincare.Topology
end
end
section
open Set
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem lgX
    {A B K W U V : Set X} {p : X}
    (cy4 : IsClosed A) (bGO : IsClosed B)
    (iA9 : closure (interior A) = A) (exZ : closure (interior B) = B)
    (hdisjoint : Disjoint (interior A) (interior B))
    (hpA : p ∈ A) (hpB : p ∈ B) (hW : W ∈ 𝓝 p)
    (asY : W \ K = U ∪ V)
    (hU : IsPreconnected U) (hV : IsPreconnected V)
    (nyv : U.Nonempty) (nyw : V.Nonempty)
    (hdense : W ⊆ closure (U ∪ V))
    (bkB : W ∩ frontier A ⊆ K) (a6D : W ∩ frontier B ⊆ K) :
    W ⊆ A ∪ B := by
  have hUV : U ∪ V ⊆ W \ K := asY.symm.subset
  have kH (C : Set X) (l7 : closure (interior C) = C) (hpC : p ∈ C)
      (cW : W ∩ frontier C ⊆ K) : U ⊆ interior C ∨ V ⊆ interior C := by
    have egq : p ∈ closure (interior C) := l7.symm ▸ hpC
    obtain ⟨z, hzW, hzC⟩ := mem_closure_iff.mp egq
      (interior W) isOpen_interior (mem_interior_iff_mem_nhds.mpr hW)
    obtain ⟨q, hqC, g2y⟩ := mem_closure_iff.mp (hdense (interior_subset hzW))
      (interior C) isOpen_interior hzC
    have kO : Disjoint (U ∪ V) (frontier C) := by
      apply disjoint_left.mpr
      intro y hy auv
      exact (hUV hy).2 (cW ⟨(hUV hy).1, auv⟩)
    rcases g2y with hqU | hqV
    · exact Or.inl (beV hU
        (kO.mono_left subset_union_left) ⟨q, hqU, hqC⟩)
    · exact Or.inr (beV hV
        (kO.mono_left subset_union_right) ⟨q, hqV, hqC⟩)
  have hsub : U ∪ V ⊆ A ∪ B := by
    rcases kH A iA9 hpA bkB with hUA | hVA <;>
      rcases kH B exZ hpB a6D with hUB | hVB
    · obtain ⟨q, hq⟩ := nyv
      exact False.elim (disjoint_left.mp hdisjoint (hUA hq) (hUB hq))
    · exact union_subset_union (hUA.trans interior_subset) (hVB.trans interior_subset)
    · exact union_subset (hUB.trans (interior_subset.trans subset_union_right))
        (hVA.trans (interior_subset.trans subset_union_left))
    · obtain ⟨q, hq⟩ := nyw
      exact False.elim (disjoint_left.mp hdisjoint (hVA hq) (hVB hq))
  exact hdense.trans (closure_minimal hsub (cy4.union bGO))
end Poincare.Topology
end
section
set_option autoImplicit true
section
open Topology
namespace Poincare.Topology
variable {X Y : Type*} [Qa X] [Qa Y]
class byC (X : Type*) [Qa X] : Prop where
  fz3 (x : X) :
    ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)
namespace byC
variable [byC X]
theorem ady8 (x : X) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, U ⊆ V ∧ ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  obtain ⟨U, hU, aM0⟩ := fz3 (X := X) x
  refine ⟨U ∩ V, Filter.inter_mem hU hV, Set.inter_subset_right, fun γ hγ => ?_⟩
  exact aM0 γ fun t => (hγ t).1
theorem ady9 (x : X) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  obtain ⟨U, hU, hUV, aM0⟩ := ady8 x hV
  obtain ⟨W, hWU, amu, hxW⟩ := mem_nhds_iff.mp hU
  exact ⟨W, amu, hxW, hWU.trans hUV, fun γ hγ => aM0 γ fun t => hWU (hγ t)⟩
theorem adza (x : X) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  obtain ⟨U, hUopen, hxU, -, aM0⟩ :=
    ady9 x (V := Set.univ) Filter.univ_mem
  exact ⟨U, hUopen, hxU, aM0⟩
end byC
theorem byC.adrx
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, IsSimplyConnected U) : byC X where
  fz3 x := by
    obtain ⟨U, hU, hsc⟩ := h x
    refine ⟨U, hU, fun γ hγ => ?_⟩
    obtain ⟨F, -⟩ :=
      (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsc).2 x γ hγ
    exact ⟨F⟩
theorem byC.adzb
    (h : LocallyContractibleSpace X) : byC X where
  fz3 x := by
    obtain ⟨V, hVU, hV, aag⟩ := h x Set.univ Filter.univ_mem
    let j : C(V, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have hnj : j.Nullhomotopic :=
      aag.comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C((Set.univ : Set X), X))
    refine ⟨V, hV, fun γ hγ => ?_⟩
    exact Path.Homotopic.adx9 hnj γ hγ
instance (priority := 100) [Qw X] : byC X where
  fz3 x :=
    ⟨Set.univ, Filter.univ_mem,
      fun γ _ => (simply_connected_iff_loops_nullhomotopic.mp ‹_›).2 x γ⟩
instance (priority := 100) [StronglyLocallyContractibleSpace X] :
    byC X :=
  .adzb StronglyLocallyContractibleSpace.locallyContractible
instance (priority := 100) [DiscreteTopology X] : byC X where
  fz3 x := by
    refine ⟨{x}, (isOpen_discrete _).mem_nhds rfl, fun γ hγ => ?_⟩
    have hγx : γ = Path.refl x := by
      ext t
      simpa using hγ t
    rw [hγx]
instance [byC X] [byC Y] :
    byC (X × Y) where
  fz3 := by
    rintro ⟨x, y⟩
    obtain ⟨U, hU, adzc⟩ :=
      byC.fz3 (X := X) x
    obtain ⟨V, hV, adzd⟩ :=
      byC.fz3 (X := Y) y
    refine ⟨U ×ˢ V, prod_mem_nhds hU hV, fun γ hγ => ?_⟩
    obtain ⟨F₁⟩ := adzc (γ.map continuous_fst) fun t => (Set.mem_prod.mp (hγ t)).1
    obtain ⟨F₂⟩ := adzd (γ.map continuous_snd) fun t => (Set.mem_prod.mp (hγ t)).2
    have key : ((γ.map continuous_fst).prod (γ.map continuous_snd)).Homotopic
        ((Path.refl x).prod (Path.refl y)) := ⟨Path.Homotopic.prodHomotopy F₁ F₂⟩
    have hleft : (γ.map continuous_fst).prod (γ.map continuous_snd) = γ := by
      ext t <;> simp
    have hright : (Path.refl x).prod (Path.refl y) = Path.refl (x, y) := by
      ext t <;> simp
    rwa [hleft, hright] at key
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set
universe u
namespace Poincare.Gluing
variable {S : Type u} [Qa S]
universe v
variable {I : Type u} {P : I → Type v}
    [∀ i, Qa (P i)]
theorem avO.r00
    (D : avO P) :
    IsOpenMap (Quotient.mk D.setoid : Sigma P → Quotient D.setoid) := by
  intro s hs
  have hdecomp : Set.image (Quotient.mk D.setoid) s =
      ⋃ i, D.include i '' (Sigma.mk i ⁻¹' s) := by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases a with ⟨i, x⟩
      exact Set.mem_iUnion.mpr ⟨i, ⟨x, ha, rfl⟩⟩
    · intro hq
      rcases Set.mem_iUnion.mp hq with ⟨i, ⟨x, hx, hq⟩⟩
      exact ⟨⟨i, x⟩, hx, hq⟩
  rw [hdecomp]
  apply isOpen_iUnion
  intro i
  apply D.gM9
  exact (isOpen_sigma_iff.mp hs i)
theorem avO.gxI
    [Countable I] [∀ i, SecondCountableTopology (P i)]
    (D : avO P) :
    SecondCountableTopology (Quotient D.setoid) :=
  TopologicalSpace.Quotient.secondCountableTopology D.r00
private noncomputable def r01 :
    (Sigma P × Sigma P) ≃ₜ Sigma (fun i => Sigma (fun j => P i × P j)) := by
  let fibre : ∀ i, P i × Sigma P ≃ₜ Sigma (fun j => P i × P j) := fun i =>
    let h₀ := (Homeomorph.prodComm (P i) (Sigma P)).trans
      (Homeomorph.sigmaProdDistrib (X := P) (Y := P i))
    let h₁ : Sigma (fun j => P j × P i) ≃ₜ Sigma (fun j => P i × P j) :=
      (IsHomeomorph.sigmaMap (f := id) Function.bijective_id
        (fun j => (Homeomorph.prodComm (P j) (P i)).isHomeomorph)).homeomorph _
    h₀.trans h₁
  let h₀ := Homeomorph.sigmaProdDistrib (X := P) (Y := Sigma P)
  let h₁ : Sigma (fun i => P i × Sigma P) ≃ₜ
      Sigma (fun i => Sigma (fun j => P i × P j)) :=
    (IsHomeomorph.sigmaMap (f := id) Function.bijective_id
      (fun i => (fibre i).isHomeomorph)).homeomorph _
  exact h₀.trans h₁
theorem adHh
    (r : Setoid (Sigma P))
    (hcomp : ∀ i j, IsClosed {q : P i × P j | r ⟨i, q.1⟩ ⟨j, q.2⟩}) :
    IsClosed {p : (Sigma P) × (Sigma P) | r p.1 p.2} := by
  let R : Set (Sigma (fun i => Sigma (fun j => P i × P j))) :=
    {q | r ⟨q.1, q.2.2.1⟩ ⟨q.2.1, q.2.2.2⟩}
  have hR : IsClosed R := by
    rw [isClosed_sigma_iff]
    intro i
    rw [isClosed_sigma_iff]
    intro j
    simpa [R] using hcomp i j
  have heq : {p : (Sigma P) × (Sigma P) | r p.1 p.2} =
      r01 ⁻¹' R := by
    ext p
    rcases p with ⟨⟨i, x⟩, ⟨j, y⟩⟩
    rfl
  rw [heq]
  exact r01.isClosed_preimage.mpr hR
theorem adHi
    (r : Setoid S)
    (hopen : IsOpenMap (Quotient.mk r : S → Quotient r))
    (hclosed : IsClosed {p : S × S | r p.1 p.2}) :
    T2Space (Quotient r) := by
  apply (t2Space_iff_of_isOpenQuotientMap
    (IsOpenQuotientMap.of_isOpenMap_isQuotientMap hopen
      isQuotientMap_quotient_mk')).2
  have hrel : {q : S × S | Quotient.mk r q.1 = Quotient.mk r q.2} =
      {p : S × S | r p.1 p.2} := by
    ext p
    exact Quotient.eq
  rw [hrel]
  exact hclosed
theorem adHj
    (r : Setoid (Sigma P))
    (hopen : IsOpenMap (Quotient.mk r : Sigma P → Quotient r))
    (hcomp : ∀ i j, IsClosed {q : P i × P j | r ⟨i, q.1⟩ ⟨j, q.2⟩}) :
    T2Space (Quotient r) :=
  adHi r hopen
    (adHh r hcomp)
theorem avO.ePa
    (D : avO P)
    (hclosed : ∀ i j, IsClosed {q : P i × P j |
      D.Rel ⟨i, q.1⟩ ⟨j, q.2⟩}) :
    T2Space (Quotient D.setoid) :=
  adHj D.setoid
    D.r00 hclosed
end Poincare.Gluing
end
section
open Set Metric Topology
open scoped unitInterval
namespace Poincare.Topology
theorem d7O
    {N X : Type*} [Finite N] [Qa X]
    (f : C(I^N, X)) (h : C(unitInterval × Cube.boundary N, X))
    (hh : ∀ x : Cube.boundary N, h (0, x) = f x) :
    ∃ F : C(unitInterval × (I^N), X),
      (∀ x, F (0, x) = f x) ∧
      ∀ t (x : Cube.boundary N), F (t, x) = h (t, x) := by
  let := Fintype.ofFinite N
  obtain ⟨e, _, he⟩ := fAw (N := N)
  let inclusion : C(sphere (0 : N → ℝ) 1, closedBall (0 : N → ℝ) 1) :=
    ⟨fun x => ⟨x, sphere_subset_closedBall x.property⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hb (x : sphere (0 : N → ℝ) 1) : e.symm (inclusion x) ∈ Cube.boundary N := by
    apply (he _).mpr
    rw [e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mp x.property
  let aCm : C(sphere (0 : N → ℝ) 1, Cube.boundary N) :=
    ⟨fun x => ⟨e.symm (inclusion x), hb x⟩,
      (e.symm.continuous.comp inclusion.continuous).subtype_mk hb⟩
  let g := f.comp ⟨e.symm, e.symm.continuous⟩
  let side : C(unitInterval × sphere (0 : N → ℝ) 1, X) :=
    h.comp ⟨fun z => (z.1, aCm z.2),
      continuous_fst.prodMk (aCm.continuous.comp continuous_snd)⟩
  have hstart (x : sphere (0 : N → ℝ) 1) : side (0, x) = g (inclusion x) :=
    hh (aCm x)
  obtain ⟨F, hF0, hFS⟩ := r5v g side hstart
  let adS5 : C(unitInterval × (I^N), unitInterval × closedBall (0 : N → ℝ) 1) :=
    ⟨fun z => (z.1, e z.2), continuous_fst.prodMk (e.continuous.comp continuous_snd)⟩
  refine ⟨F.comp adS5, ?_, ?_⟩
  · intro z
    change F (0, e z) = f z
    exact (hF0 (e z)).trans (congrArg f (e.symm_apply_apply z))
  · intro t z
    let c29 : sphere (0 : N → ℝ) 1 :=
      ⟨e z, mem_sphere_zero_iff_norm.mpr ((he z).mp z.property)⟩
    have hi : inclusion c29 = e z := rfl
    have fq : aCm c29 = z := by
      apply Subtype.ext
      change e.symm (inclusion c29) = z.val
      rw [hi, e.symm_apply_apply]
    change F (t, e z) = h (t, z)
    have kH := hFS t c29
    change F (t, inclusion c29) = h (t, aCm c29) at kH
    simpa only [hi, fq] using kH
theorem g2V (N : Type*) :
    ∃ e : (unitInterval × (I^N)) ≃ₜ (I^(Option N)),
      (∀ z, e z none = z.1) ∧
      (∀ z i, e z (some i) = z.2 i) ∧
      ∀ z, e z ∈ Cube.boundary (Option N) ↔
        z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ Cube.boundary N := by
  let e : (unitInterval × (I^N)) ≃ₜ (I^(Option N)) := {
    toFun := fun z i => i.elim z.1 z.2
    invFun := fun v => (v none, fun i => v (some i))
    left_inv := fun _ => rfl
    right_inv := by
      intro v
      funext i
      cases i <;> rfl
    continuous_toFun := continuous_pi fun i => by
      cases i with
      | none => exact continuous_fst
      | some i => exact (continuous_apply i).comp continuous_snd
    continuous_invFun := (continuous_apply none).prodMk
      (continuous_pi fun i => continuous_apply (some i))
  }
  refine ⟨e, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro z
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | none => exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
    | some i => exact Or.inr (Or.inr ⟨i, hi⟩)
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨none, Or.inl h⟩
    · exact ⟨none, Or.inr h⟩
    · exact ⟨some i, hi⟩
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
theorem adGM
    {S : Type u} [Qa S]
    {Y : Type v} [Qa Y]
    (n : Nat) (f : C(S, Y)) (s0 : S)
    (hsurj : Function.Surjective (daY n f s0))
    (p : C(closedBall (0 : Fin (n + 1) → Real) 1, Y))
    (hp : ∀ z : sphere (0 : Fin (n + 1) → Real) 1,
      p ⟨z.val, sphere_subset_closedBall z.property⟩ = f s0) :
    ∃ (g : C(closedBall (0 : Fin (n + 1) → Real) 1, S))
      (H : C(unitInterval × closedBall (0 : Fin (n + 1) → Real) 1, Y)),
      (∀ z : sphere (0 : Fin (n + 1) → Real) 1,
        g ⟨z.val, sphere_subset_closedBall z.property⟩ = s0) ∧
      (∀ z, H (0, z) = f (g z)) ∧
      (∀ z, H (1, z) = p z) ∧
      (∀ (t : unitInterval) (z : sphere (0 : Fin (n + 1) → Real) 1),
        H (t, ⟨z.val, sphere_subset_closedBall z.property⟩) = f s0) := by
  obtain ⟨e, he⟩ := edG (n + 1)
  let a : GenLoop (Fin (n + 1)) Y (f s0) :=
    ⟨p.comp (e : C(_, _)), fun t ht => by
      have hz : (e t).val ∈ sphere (0 : Fin (n + 1) → Real) 1 :=
        mem_sphere_zero_iff_norm.mpr ((he t).mp ht)
      exact hp ⟨(e t).val, hz⟩⟩
  obtain ⟨b, hb⟩ := hsurj (Quotient.mk _ a)
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  obtain ⟨J⟩ : GenLoop.Homotopic (bMP n f s0 b) a :=
    Quotient.exact hb
  let r : C(closedBall (0 : Fin (n + 1) → Real) 1, Fin (n + 1) → unitInterval) :=
    ⟨e.symm, e.symm.continuous⟩
  let g : C(closedBall (0 : Fin (n + 1) → Real) 1, S) := b.val.comp r
  let H : C(unitInterval × closedBall (0 : Fin (n + 1) → Real) 1, Y) :=
    J.toHomotopy.toContinuousMap.comp
      ⟨fun z => (z.1, r z.2), continuous_fst.prodMk (r.continuous.comp continuous_snd)⟩
  have hr (z : sphere (0 : Fin (n + 1) → Real) 1) :
      r ⟨z.val, sphere_subset_closedBall z.property⟩ ∈ Cube.boundary (Fin (n + 1)) := by
    apply (he _).mpr
    change ‖(e (e.symm _)).val‖ = 1
    rw [e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mp z.property
  refine ⟨g, H, fun z => GenLoop.boundary b _ (hr z), ?_, ?_, ?_⟩
  · intro z
    exact J.apply_zero (r z)
  · intro z
    exact (J.apply_one (r z)).trans (congrArg p (e.apply_symm_apply z))
  · intro t z
    exact (J.eq_fst t (hr z)).trans
      (GenLoop.boundary (bMP n f s0 b) _ (hr z))
theorem p2s
    {S : Type u} [Qa S] [T2Space S]
    {Y : Type v} [Qa Y]
    (n : Nat) (q : C((Fin (n + 1) → unitInterval), S))
    (hq : _root_.Topology.IsQuotientMap q)
    (aiS : ∀ a b, q a = q b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1))))
    (f : C(S, Y))
    (hinj : Function.Injective (daY n f (q (fun _ => 0))))
    (g : C(S, S)) (hg : g (q (fun _ => 0)) = q (fun _ => 0))
    (H : (f.comp g).Homotopy f)
    (hfix : ∀ t : unitInterval, H (t, q (fun _ => 0)) = f (q (fun _ => 0))) :
    g.Homotopic (ContinuousMap.id S) := by
  let zero : Fin (n + 1) → unitInterval := fun _ => 0
  have hz : zero ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  have cy0 (a : Fin (n + 1) → unitInterval)
      (ha : a ∈ Cube.boundary (Fin (n + 1))) : q a = q zero :=
    (aiS a zero).mpr (Or.inr ⟨ha, hz⟩)
  let a : GenLoop (Fin (n + 1)) S (q zero) := ⟨q, cy0⟩
  let b : GenLoop (Fin (n + 1)) S (q zero) :=
    ⟨g.comp q, fun t ht => (congrArg g (cy0 t ht)).trans hg⟩
  have hpost : GenLoop.Homotopic (bMP n f (q zero) b)
      (bMP n f (q zero) a) := by
    refine ⟨{ toHomotopy := H.compContinuousMap q, prop' := ?_ }⟩
    intro t z hz'
    change H (t, q z) = f (g (q z))
    rw [cy0 z hz', hg]
    exact hfix t
  have heq : (Quotient.mk _ b : HomotopyGroup.Pi (n + 1) S (q zero)) =
      Quotient.mk _ a := hinj (Quotient.sound hpost)
  obtain ⟨J⟩ : GenLoop.Homotopic b a := Quotient.exact heq
  let Q : C(unitInterval × (Fin (n + 1) → unitInterval), unitInterval × S) :=
    ⟨fun z => (z.1, q z.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have hQ : _root_.Topology.IsQuotientMap Q := by
    apply _root_.Topology.IsQuotientMap.of_surjective_continuous _ Q.continuous
    rintro ⟨t, s⟩
    obtain ⟨z, rfl⟩ := hq.surjective s
    exact ⟨(t, z), rfl⟩
  have xg : Function.FactorsThrough J.toHomotopy.toContinuousMap Q := by
    rintro ⟨t, a'⟩ ⟨t', b'⟩ h
    have ht : t = t' := congrArg Prod.fst h
    subst t'
    rcases (aiS a' b').mp (congrArg Prod.snd h) with rfl | ⟨ha, hb⟩
    · rfl
    · exact (J.eq_fst t ha).trans ((GenLoop.boundary b a' ha).trans
        ((GenLoop.boundary b b' hb).symm.trans (J.eq_fst t hb).symm))
  let L := hQ.lift J.toHomotopy.toContinuousMap xg
  have hL (t : unitInterval) (z : Fin (n + 1) → unitInterval) : L (t, q z) = J (t, z) :=
    DFunLike.congr_fun (hQ.lift_comp J.toHomotopy.toContinuousMap xg) (t, z)
  refine ⟨{ toContinuousMap := L, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro s
    obtain ⟨z, rfl⟩ := hq.surjective s
    exact (hL 0 z).trans (J.apply_zero z)
  · intro s
    obtain ⟨z, rfl⟩ := hq.surjective s
    exact (hL 1 z).trans (J.apply_one z)
end
end Poincare.Topology
end
section
universe u
namespace Poincare.Topology
theorem adSS {X : Type u} [Qa X]
    (n : Nat)
    (q : C((Fin n -> unitInterval), stdSimplex Real (Fin (n + 1))))
    (hq0 : forall t, q t 0 = ∏ k : Fin n, (1 - (t k : Real)))
    (hqs : forall t (j : Fin n), q t j.succ =
      (t j : Real) * ∏ k : Fin n, if j < k then 1 - (t k : Real) else 1)
    (f g : C(stdSimplex Real (Fin (n + 1)), X)) :
    ContinuousMap.HomotopicRel (f.comp q) (g.comp q) (Cube.boundary (Fin n)) <->
      ContinuousMap.HomotopicRel f g
        (Set.ofPred (fun z => Exists fun j : Fin (n + 1) => z j = 0)) := by
  have hsurj := adS3 n q hq0 hqs
  have hb := i81 n q hq0 hqs
  have hi := adS4 n q hqs
  let Q : C(unitInterval × (Fin n -> unitInterval),
      unitInterval × stdSimplex Real (Fin (n + 1))) :=
    ⟨fun p => (p.1, q p.2), continuous_fst.prodMk (q.continuous.comp continuous_snd)⟩
  have lkp : Function.Surjective Q := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := hsurj z
    exact ⟨(s, t), rfl⟩
  have hQ := _root_.Topology.IsQuotientMap.of_surjective_continuous lkp Q.continuous
  constructor
  · rintro ⟨H⟩
    have hfac : Function.FactorsThrough H.toHomotopy.toContinuousMap Q := by
      rintro ⟨s, t⟩ ⟨r, u⟩ htu
      have hs : s = r := congrArg Prod.fst htu
      have cL4 : q t = q u := congrArg Prod.snd htu
      subst r
      by_cases ht : t ∈ Cube.boundary (Fin n)
      · have hu : u ∈ Cube.boundary (Fin n) := by
          apply (hb u).mp
          rw [← cL4]
          exact (hb t).mpr ht
        exact (H.eq_fst s ht).trans ((congrArg f cL4).trans (H.eq_fst s hu).symm)
      · have hu : u ∉ Cube.boundary (Fin n) := by
          intro hu
          apply ht
          apply (hb t).mp
          rw [cL4]
          exact (hb u).mpr hu
        exact congrArg (fun v => H (s, v)) (hi ht hu cL4)
    let K := hQ.lift H.toHomotopy.toContinuousMap hfac
    have heq : K.comp Q = H.toHomotopy.toContinuousMap :=
      hQ.lift_comp H.toHomotopy.toContinuousMap hfac
    have heval (s : unitInterval) (t : Fin n -> unitInterval) :
        K (s, q t) = H (s, t) := DFunLike.congr_fun heq (s, t)
    refine ⟨{ toFun := K
              continuous_toFun := K.continuous
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z
      obtain ⟨t, rfl⟩ := hsurj z
      exact (heval 0 t).trans (H.apply_zero t)
    · intro z
      obtain ⟨t, rfl⟩ := hsurj z
      exact (heval 1 t).trans (H.apply_one t)
    · intro s z hz
      obtain ⟨t, rfl⟩ := hsurj z
      exact (heval s t).trans (H.eq_fst s ((hb t).mp hz))
  · rintro ⟨K⟩
    refine ⟨{ toHomotopy := K.toHomotopy.compContinuousMap q
              prop' := ?_ }⟩
    intro s t ht
    exact K.eq_fst s ((hb t).mpr ht)
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u v
namespace Poincare.Topology
noncomputable section
theorem adR8
    (E : Type u) [Qb E] [Qd ℝ E] :
    ∃ R : C(unitInterval × closedBall (0 : E) 1,
        {p : unitInterval × closedBall (0 : E) 1 // p.1 = 0 ∨ ‖p.2.val‖ = 1}),
      ∀ p : {p : unitInterval × closedBall (0 : E) 1 // p.1 = 0 ∨ ‖p.2.val‖ = 1},
        (R p.val).val = p.val := by
  let D := closedBall (0 : E) 1
  let A : Set (unitInterval × D) := {p | p.1 = 0 ∨ ‖p.2.val‖ = 1}
  let d (p : unitInterval × D) : ℝ := max (1 - (p.1 : ℝ) / 2) ‖p.2.val‖
  have a6j : Continuous d := by fun_prop
  have bOo (p : unitInterval × D) : d p ≤ 1 := by
    apply max_le
    · linarith [p.1.property.1]
    · exact mem_closedBall_zero_iff.mp p.2.property
  have akF (p : unitInterval × D) : 0 < d p := by
    have h := le_max_left (1 - (p.1 : ℝ) / 2) ‖p.2.val‖
    change 1 - (p.1 : ℝ) / 2 ≤ d p at h
    linarith [p.1.property.2]
  have hdt (p : unitInterval × D) : 1 - (p.1 : ℝ) / 2 ≤ d p := le_max_left _ _
  have hdx (p : unitInterval × D) : ‖p.2.val‖ ≤ d p := le_max_right _ _
  let t (p : unitInterval × D) : ℝ := 2 + ((p.1 : ℝ) - 2) / d p
  have ht0 (p : unitInterval × D) : 0 ≤ t p := by
    have h : (2 - (p.1 : ℝ)) / d p ≤ 2 :=
      (div_le_iff₀ (akF p)).mpr (by linarith [hdt p])
    dsimp only [t]
    have he : ((p.1 : ℝ) - 2) / d p = -((2 - (p.1 : ℝ)) / d p) := by ring
    rw [he]
    linarith
  have dOh (p : unitInterval × D) : t p ≤ p.1 := by
    have h : 2 - (p.1 : ℝ) ≤ (2 - (p.1 : ℝ)) / d p :=
      (le_div_iff₀ (akF p)).mpr (by nlinarith [bOo p, p.1.property.2])
    dsimp only [t]
    have he : ((p.1 : ℝ) - 2) / d p = -((2 - (p.1 : ℝ)) / d p) := by ring
    rw [he]
    linarith
  let x (p : unitInterval × D) : E := (d p)⁻¹ • p.2.val
  have hx (p : unitInterval × D) : x p ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff]
    dsimp only [x]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (akF p), ← div_eq_inv_mul]
    exact (div_le_one (akF p)).mpr (hdx p)
  have kH (p : unitInterval × D) : t p = 0 ∨ ‖x p‖ = 1 := by
    by_cases h : ‖p.2.val‖ ≤ 1 - (p.1 : ℝ) / 2
    · left
      have he : d p = 1 - (p.1 : ℝ) / 2 := max_eq_left h
      have hne : 1 - (p.1 : ℝ) / 2 ≠ 0 := he ▸ (akF p).ne'
      dsimp only [t]
      have hdiv : ((p.1 : ℝ) - 2) / (1 - (p.1 : ℝ) / 2) = -2 :=
        (div_eq_iff hne).mpr (by ring)
      rw [he, hdiv]
      norm_num
    · right
      have he : d p = ‖p.2.val‖ := max_eq_right (le_of_not_ge h)
      have hne : ‖p.2.val‖ ≠ 0 := he ▸ (akF p).ne'
      simp [x, he, norm_smul, hne]
  let R : C(unitInterval × D, A) :=
    ⟨fun p => ⟨(⟨t p, ht0 p, (dOh p).trans p.1.property.2⟩, ⟨x p, hx p⟩),
      (kH p).imp (fun h => Subtype.ext h) id⟩, by
        apply Continuous.subtype_mk
        apply Continuous.prodMk
        · apply Continuous.subtype_mk
          exact continuous_const.add
            (((continuous_subtype_val.comp continuous_fst).sub continuous_const).div a6j
              (fun p => (akF p).ne'))
        · apply Continuous.subtype_mk
          exact (a6j.inv₀ (fun p => (akF p).ne')).smul
            (continuous_subtype_val.comp continuous_snd)⟩
  refine ⟨R, fun p => ?_⟩
  have hd : d p.val = 1 := by
    apply le_antisymm (bOo p.val)
    rcases p.property with hp | hp
    · have ht : (p.val.1 : ℝ) = 0 := congrArg Subtype.val hp
      simpa only [ht, zero_div, sub_zero] using hdt p.val
    · simpa only [hp] using hdx p.val
  apply Prod.ext
  · apply Subtype.ext
    change t p.val = p.val.1
    dsimp only [t]
    rw [hd, div_one]
    ring
  · apply Subtype.ext
    change x p.val = p.val.2.val
    simp [x, hd]
theorem p2v
    {E : Type u} [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    {Y : Type v} [Qa Y]
    (f : C(closedBall (0 : E) 1, Y))
    (H : C(unitInterval × sphere (0 : E) 1, Y))
    (h0 : ∀ z : sphere (0 : E) 1,
      H (0, z) = f ⟨z.val, sphere_subset_closedBall z.property⟩) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, Y),
      (∀ z, F (0, z) = f z) ∧
      (∀ (t : unitInterval) (z : sphere (0 : E) 1),
        F (t, ⟨z.val, sphere_subset_closedBall z.property⟩) = H (t, z)) := by
  let D := closedBall (0 : E) 1
  let S := sphere (0 : E) 1
  let A : Set (unitInterval × D) := {p | p.1 = 0 ∨ ‖p.2.val‖ = 1}
  let Q : C(D ⊕ (unitInterval × S), A) :=
    ⟨Sum.elim (fun z => ⟨(0, z), Or.inl rfl⟩)
      (fun p => ⟨(p.1, ⟨p.2.val, sphere_subset_closedBall p.2.property⟩),
        Or.inr (mem_sphere_zero_iff_norm.mp p.2.property)⟩), by
          apply continuous_sum_dom.mpr
          constructor <;> fun_prop⟩
  have hsurj : Function.Surjective Q := by
    rintro ⟨p, hp⟩
    rcases hp with hp | hp
    · exact ⟨Sum.inl p.2, Subtype.ext (Prod.ext hp.symm rfl)⟩
    · exact ⟨Sum.inr (p.1, ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hp⟩), rfl⟩
  let g : C(D ⊕ (unitInterval × S), Y) :=
    ⟨Sum.elim f H, continuous_sum_dom.mpr ⟨f.continuous, H.continuous⟩⟩
  have xg : Function.FactorsThrough g Q := by
    intro a b hab
    cases a with
    | inl z =>
      cases b with
      | inl w => exact congrArg f (congrArg (fun p : A => p.val.2) hab)
      | inr p =>
        have ht : (0 : unitInterval) = p.1 := congrArg (fun p : A => p.val.1) hab
        have hz : z = ⟨p.2.val, sphere_subset_closedBall p.2.property⟩ :=
          congrArg (fun p : A => p.val.2) hab
        change f z = H p
        exact (congrArg f hz).trans ((h0 p.2).symm.trans (congrArg H (Prod.ext ht rfl)))
    | inr p =>
      cases b with
      | inl z =>
        have ht : p.1 = (0 : unitInterval) := congrArg (fun p : A => p.val.1) hab
        have hz : (⟨p.2.val, sphere_subset_closedBall p.2.property⟩ : D) = z :=
          congrArg (fun p : A => p.val.2) hab
        change H p = f z
        exact (congrArg H (show p = (0, p.2) from Prod.ext ht rfl)).trans
          ((h0 p.2).trans (congrArg f hz))
      | inr q =>
        have ht : p.1 = q.1 := congrArg (fun p : A => p.val.1) hab
        have hx : p.2.val = q.2.val := congrArg (fun p : A => p.val.2.val) hab
        exact congrArg H (Prod.ext ht (Subtype.ext hx))
  have hQ : _root_.Topology.IsQuotientMap Q :=
    .of_surjective_continuous hsurj Q.continuous
  let G := hQ.lift g xg
  have hG (z : D ⊕ (unitInterval × S)) : G (Q z) = g z :=
    DFunLike.congr_fun (hQ.lift_comp g xg) z
  obtain ⟨R, hR⟩ := adR8 E
  refine ⟨G.comp R, ?_, ?_⟩
  · intro z
    have he : R (0, z) = Q (Sum.inl z) := Subtype.ext (hR ⟨(0, z), Or.inl rfl⟩)
    change G (R (0, z)) = f z
    rw [he]
    exact hG (Sum.inl z)
  · intro t z
    have he : R (t, ⟨z.val, sphere_subset_closedBall z.property⟩) =
        Q (Sum.inr (t, z)) :=
      Subtype.ext (hR ⟨(t, ⟨z.val, sphere_subset_closedBall z.property⟩),
        Or.inr (mem_sphere_zero_iff_norm.mp z.property)⟩)
    change G (R (t, ⟨z.val, sphere_subset_closedBall z.property⟩)) = H (t, z)
    rw [he]
    exact hG (Sum.inr (t, z))
end
end Poincare.Topology
end
section
open Set Metric
open scoped Topology unitInterval
universe u
namespace Poincare.Topology
noncomputable section
theorem adR9 (m : Nat) :
    ∃ e : (unitInterval × closedBall (0 : Fin m → ℝ) 1) ≃ₜ
        closedBall (0 : Fin (m + 1) → ℝ) 1,
      ∀ p, ‖(e p).val‖ = 1 ↔ p.1 = 0 ∨ p.1 = 1 ∨ ‖p.2.val‖ = 1 := by
  obtain ⟨b, hb⟩ := edG m
  obtain ⟨c, hc⟩ := edG (m + 1)
  let split : (Fin (m + 1) → unitInterval) ≃ₜ unitInterval × (Fin m → unitInterval) :=
    { toFun := fun z => (z 0, fun i => z i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := by intro z; funext i; exact Fin.cases rfl (fun _ => rfl) i
      right_inv := by intro p; exact Prod.ext rfl rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i =>
        continuous_apply i.succ)
      continuous_invFun := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd }
  let e : (unitInterval × closedBall (0 : Fin m → ℝ) 1) ≃ₜ
      closedBall (0 : Fin (m + 1) → ℝ) 1 :=
    ((Homeomorph.refl unitInterval).prodCongr b.symm).trans (split.symm.trans c)
  refine ⟨e, fun p => ?_⟩
  change ‖(c (Fin.cons p.1 (b.symm p.2))).val‖ = 1 ↔ _
  rw [← hc]
  have htail : b.symm p.2 ∈ Cube.boundary (Fin m) ↔ ‖p.2.val‖ = 1 := by
    simpa only [b.apply_symm_apply] using hb (b.symm p.2)
  rw [← htail]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.cases with
    | zero => exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
    | succ i => exact Or.inr (Or.inr ⟨i, hi⟩)
  · rintro (h | h | ⟨i, hi⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨0, Or.inr h⟩
    · exact ⟨i.succ, hi⟩
theorem adHb
    {Y : Type u} [Qa Y] (n : Nat)
    (hpi : ∀ y : Y, Subsingleton (HomotopyGroup.Pi (n + 1) Y y))
    (f g : C(closedBall (0 : Fin (n + 1) → ℝ) 1, Y))
    (H : C(unitInterval × sphere (0 : Fin (n + 1) → ℝ) 1, Y))
    (h0 : ∀ z : sphere (0 : Fin (n + 1) → ℝ) 1,
      H (0, z) = f ⟨z.val, sphere_subset_closedBall z.property⟩)
    (h1 : ∀ z : sphere (0 : Fin (n + 1) → ℝ) 1,
      H (1, z) = g ⟨z.val, sphere_subset_closedBall z.property⟩) :
    ∃ F : C(unitInterval × closedBall (0 : Fin (n + 1) → ℝ) 1, Y),
      (∀ z, F (0, z) = f z) ∧ (∀ z, F (1, z) = g z) ∧
      (∀ (t : unitInterval) (z : sphere (0 : Fin (n + 1) → ℝ) 1),
        F (t, ⟨z.val, sphere_subset_closedBall z.property⟩) = H (t, z)) := by
  let D := closedBall (0 : Fin (n + 1) → ℝ) 1
  let S := sphere (0 : Fin (n + 1) → ℝ) 1
  let A : Set (unitInterval × D) := {p | p.1 = 0 ∨ p.1 = 1 ∨ ‖p.2.val‖ = 1}
  let Q : C((D ⊕ D) ⊕ (unitInterval × S), A) :=
    ⟨Sum.elim
      (Sum.elim (fun z => ⟨(0, z), Or.inl rfl⟩) (fun z => ⟨(1, z), Or.inr (Or.inl rfl)⟩))
      (fun p => ⟨(p.1, ⟨p.2.val, sphere_subset_closedBall p.2.property⟩),
        Or.inr (Or.inr (mem_sphere_zero_iff_norm.mp p.2.property))⟩), by
          apply continuous_sum_dom.mpr
          constructor
          · apply continuous_sum_dom.mpr
            constructor <;> fun_prop
          · fun_prop⟩
  have hsurj : Function.Surjective Q := by
    rintro ⟨p, hp | hp | hp⟩
    · exact ⟨Sum.inl (Sum.inl p.2), Subtype.ext (Prod.ext hp.symm rfl)⟩
    · exact ⟨Sum.inl (Sum.inr p.2), Subtype.ext (Prod.ext hp.symm rfl)⟩
    · exact ⟨Sum.inr (p.1, ⟨p.2.val, mem_sphere_zero_iff_norm.mpr hp⟩), rfl⟩
  let l : C((D ⊕ D) ⊕ (unitInterval × S), Y) :=
    ⟨Sum.elim (Sum.elim f g) H,
      continuous_sum_dom.mpr ⟨continuous_sum_dom.mpr ⟨f.continuous, g.continuous⟩, H.continuous⟩⟩
  have xg : Function.FactorsThrough l Q := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        cases a with
        | inl x =>
          cases b with
          | inl y => exact congrArg f (congrArg (fun p : A => p.val.2) hab)
          | inr y => exact (zero_ne_one (congrArg (fun p : A => p.val.1) hab)).elim
        | inr x =>
          cases b with
          | inl y => exact (one_ne_zero (congrArg (fun p : A => p.val.1) hab)).elim
          | inr y => exact congrArg g (congrArg (fun p : A => p.val.2) hab)
      | inr p =>
        cases a with
        | inl x =>
          have ht : (0 : unitInterval) = p.1 := congrArg (fun p : A => p.val.1) hab
          have hx : x = ⟨p.2.val, sphere_subset_closedBall p.2.property⟩ :=
            congrArg (fun p : A => p.val.2) hab
          change f x = H p
          exact (congrArg f hx).trans
            ((h0 p.2).symm.trans (congrArg H (show (0, p.2) = p from Prod.ext ht rfl)))
        | inr x =>
          have ht : (1 : unitInterval) = p.1 := congrArg (fun p : A => p.val.1) hab
          have hx : x = ⟨p.2.val, sphere_subset_closedBall p.2.property⟩ :=
            congrArg (fun p : A => p.val.2) hab
          change g x = H p
          exact (congrArg g hx).trans
            ((h1 p.2).symm.trans (congrArg H (show (1, p.2) = p from Prod.ext ht rfl)))
    | inr p =>
      cases b with
      | inl b =>
        cases b with
        | inl x =>
          have ht : p.1 = (0 : unitInterval) := congrArg (fun p : A => p.val.1) hab
          have hx : (⟨p.2.val, sphere_subset_closedBall p.2.property⟩ : D) = x :=
            congrArg (fun p : A => p.val.2) hab
          change H p = f x
          exact (congrArg H (show p = (0, p.2) from Prod.ext ht rfl)).trans
            ((h0 p.2).trans (congrArg f hx))
        | inr x =>
          have ht : p.1 = (1 : unitInterval) := congrArg (fun p : A => p.val.1) hab
          have hx : (⟨p.2.val, sphere_subset_closedBall p.2.property⟩ : D) = x :=
            congrArg (fun p : A => p.val.2) hab
          change H p = g x
          exact (congrArg H (show p = (1, p.2) from Prod.ext ht rfl)).trans
            ((h1 p.2).trans (congrArg g hx))
      | inr q =>
        have ht : p.1 = q.1 := congrArg (fun p : A => p.val.1) hab
        have hx : p.2.val = q.2.val := congrArg (fun p : A => p.val.2.val) hab
        exact congrArg H (Prod.ext ht (Subtype.ext hx))
  have hQ : _root_.Topology.IsQuotientMap Q :=
    .of_surjective_continuous hsurj Q.continuous
  let L := hQ.lift l xg
  have hL (z : (D ⊕ D) ⊕ (unitInterval × S)) : L (Q z) = l z :=
    DFunLike.congr_fun (hQ.lift_comp l xg) z
  obtain ⟨e, he⟩ := adR9 (n + 1)
  let incl : C(sphere (0 : Fin (n + 2) → ℝ) 1, closedBall (0 : Fin (n + 2) → ℝ) 1) :=
    ⟨fun z => ⟨z.val, sphere_subset_closedBall z.property⟩, continuous_subtype_val.subtype_mk _⟩
  have bdi (z : sphere (0 : Fin (n + 2) → ℝ) 1) : e.symm (incl z) ∈ A := by
    apply (he (e.symm (incl z))).mp
    rw [e.apply_symm_apply]
    exact mem_sphere_zero_iff_norm.mp z.property
  let a : C(sphere (0 : Fin (n + 2) → ℝ) 1, A) :=
    ⟨fun z => ⟨e.symm (incl z), bdi z⟩, (e.symm.continuous.comp incl.continuous).subtype_mk _⟩
  obtain ⟨T, hT⟩ := gbc n hpi (L.comp a)
  let F : C(unitInterval × D, Y) := T.comp (e : C(_, _))
  have fq (p : A) : F p.val = L p := by
    let z : sphere (0 : Fin (n + 2) → ℝ) 1 :=
      ⟨(e p.val).val, mem_sphere_zero_iff_norm.mpr ((he p.val).mpr p.property)⟩
    have hz : a z = p := Subtype.ext (e.symm_apply_apply p.val)
    have h := hT z
    change T (e p.val) = L (a z) at h
    rw [hz] at h
    exact h
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z
    exact (fq (Q (Sum.inl (Sum.inl z)))).trans (hL (Sum.inl (Sum.inl z)))
  · intro z
    exact (fq (Q (Sum.inl (Sum.inr z)))).trans (hL (Sum.inl (Sum.inr z)))
  · intro t z
    exact (fq (Q (Sum.inr (t, z)))).trans (hL (Sum.inr (t, z)))
end
end Poincare.Topology
end
section
universe u v
namespace Poincare.Topology
noncomputable section
theorem fgc
    {X : Type u} [Qa X] {Y : Type v} [Qa Y]
    (n : Nat) (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (daY n (e : C(X, Y)) x) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q hpq
    have hrel : GenLoop.Homotopic (bMP n (e : C(X, Y)) x p)
        (bMP n (e : C(X, Y)) x q) := Quotient.exact hpq
    change ((e : C(X, Y)).comp p.val).HomotopicRel
      ((e : C(X, Y)).comp q.val) (Cube.boundary (Fin (n + 1))) at hrel
    obtain ⟨H⟩ := hrel.comp_continuousMap (e.symm : C(Y, X))
    apply Quotient.sound
    refine ⟨H.cast ?_ ?_⟩
    · ext z
      exact e.symm_apply_apply (p z)
    · ext z
      exact e.symm_apply_apply (q z)
  · intro a
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    let q : GenLoop (Fin (n + 1)) X x :=
      ⟨(e.symm : C(Y, X)).comp p.val, fun z hz =>
        (congrArg e.symm (GenLoop.boundary p z hz)).trans (e.symm_apply_apply x)⟩
    refine ⟨Quotient.mk _ q, ?_⟩
    change (Quotient.mk _ (bMP n (e : C(X, Y)) x q) :
      HomotopyGroup.Pi (n + 1) Y (e x)) = Quotient.mk _ p
    apply congrArg (fun r : GenLoop (Fin (n + 1)) Y (e x) =>
      (Quotient.mk _ r : HomotopyGroup.Pi (n + 1) Y (e x)))
    apply GenLoop.ext
    intro z
    exact e.apply_symm_apply (p z)
def eyv
    {X : Type u} [Qa X] {Y : Type v} [Qa Y]
    (n : Nat) (e : X ≃ₜ Y) (x : X) :
    HomotopyGroup.Pi (n + 1) X x ≃* HomotopyGroup.Pi (n + 1) Y (e x) :=
  MulEquiv.ofBijective (daY n (e : C(X, Y)) x)
    (fgc n e x)
end
end Poincare.Topology
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
abbrev aW := Qc ℝ (Fin 2)
abbrev lQ := Qc ℝ (Fin 3)
def n7 : Set aW := Metric.closedBall 0 1
abbrev q9 := {z : aW // ‖z‖ = 1}
abbrev c7y := {z : aW // z ∈ n7}
abbrev abk := {z : lQ // ‖z‖ = 1}
def b84 : Set aW := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}
noncomputable def bdp (z : q9) : aW :=
  !₂[-z.1 1, z.1 0]
instance : Coe q9 aW := ⟨Subtype.val⟩
instance : Coe c7y aW := ⟨Subtype.val⟩
instance : Coe abk lQ := ⟨Subtype.val⟩
structure b4v where
  map : q9 → q9
  inverse : q9 → q9
  tA : Function.LeftInverse inverse map
  z7 : Function.RightInverse inverse map
  continuous_map : Qi map
  bp3 : Qi inverse
variable {M : Type u} [Qa M]
  [Qh lQ M] [Qu (𝓡 3) ∞ M]
structure yW where
  toFun : q9 → M
  extension : aW → M
  boundary : ∀ z : q9, extension z = toFun z
  regularity : Qj (𝓡 2) (𝓡 3) 1 extension b84
  continuous : Qi toFun
  nyf : Qi (fun z : q9 =>
    (⟨toFun z, mfderiv (𝓡 2) (𝓡 3) extension z.1 (bdp z)⟩ :
      Qx (𝓡 3) M))
instance : CoeFun (yW (M := M)) (fun _ => q9 → M) :=
  ⟨fun γ => γ.toFun⟩
def oMR (γ : yW (M := M)) : aW → M :=
  γ.extension
noncomputable def esF (γ : yW (M := M))
    (z : q9) (i : Fin 2) : Qx (𝓡 3) M :=
  ⟨γ z, (mfderiv (𝓡 2) (𝓡 3) (oMR γ) z)
    (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩
noncomputable def aSw (γ : yW (M := M)) :
    ContinuousMap q9 (Qx (𝓡 3) M) :=
  ⟨fun z => ⟨γ z, mfderiv (𝓡 2) (𝓡 3) γ.extension z.1 (bdp z)⟩,
    γ.nyf⟩
noncomputable instance : Qa (yW (M := M)) :=
  TopologicalSpace.induced
    (fun γ => ((⟨γ.toFun, γ.continuous⟩ : ContinuousMap q9 M),
      aSw γ)) inferInstance
noncomputable def aky (x : M) : yW (M := M) :=
  { toFun := fun _ => x
    extension := fun _ => x
    boundary := fun _ => rfl
    regularity := by
      simpa using (contMDiff_const.contMDiffOn :
        Qj (𝓡 2) (𝓡 3) 1 (fun _ : aW => x) b84)
    continuous := continuous_const
    nyf := by
      convert (continuous_const : Qi (fun _ : q9 =>
        (⟨x, 0⟩ : TangentBundle (𝓡 3) M))) using 1
      funext z
      simp only [mfderiv_const]
      rfl }
def jz0 (x₀ : M) (γ : yW (M := M)) : Prop :=
  ∃ H : Set.Icc (0 : ℝ) 1 → yW,
    Continuous H ∧ H ⟨0, by simp⟩ = γ ∧
      H ⟨1, by simp⟩ = aky x₀
def a9Q (γ : yW (M := M)) : Prop :=
  ∃ extension : aW → M,
    Qi extension ∧
      ∀ z : q9, extension z = γ z
end PoincareMT
end
section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace PoincareMT.LoopSpace
variable {E H M : Type*} [Qb E] [Qd ℝ E]
  [Qa H] (I : Ql ℝ E H)
  [Qa M] [Qh H M]
noncomputable def eli (c : M) (b : M → ℝ)
    (v : ℝ × (M × M)) : M := by
  classical
  exact if v.2.1 ∈ (extChartAt I c).source ∧ v.2.2 ∈ (extChartAt I c).source then
    e68 I c (v.1 * b v.2.1, v.2.1, v.2.2) else v.2.2
theorem adRP (c : M) (b : M → ℝ)
    (t : ℝ) (p q : M) (hb : b p = 0) :
    eli I c b (t, p, q) = q := by
  classical
  unfold eli
  split_ifs with h
  · simpa only [hb, mul_zero] using r5s I c p q h.2
  · rfl
theorem adRQ (c : M) (b : M → ℝ) (p q : M) :
    eli I c b (0, p, q) = q := by
  classical
  unfold eli
  split_ifs with h
  · simpa only [zero_mul] using r5s I c p q h.2
  · rfl
theorem r5t (c : M) (b : M → ℝ) (t : ℝ) (p : M) :
    eli I c b (t, p, p) = p := by
  classical
  unfold eli
  split_ifs with h
  · exact adRM I c p h.1 _
  · rfl
theorem adRR (c : M) (b : M → ℝ) (p q : M)
    (hp : p ∈ (extChartAt I c).source) (hq : q ∈ (extChartAt I c).source)
    (hb : b p = 1) : eli I c b (1, p, q) = p := by
  classical
  simp only [eli, hp, hq, and_self, ↓reduceIte, hb, one_mul]
  exact adRL I c p q hp
variable [I.Boundaryless] [Qu I ∞ M]
theorem adRS (c : M) (b : M → ℝ)
    (hb : Qk I 𝓘(ℝ, ℝ) ∞ b)
    (hsupp : tsupport b ⊆ (extChartAt I c).source) (t : ℝ) (p : M) :
    Ja (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
      (eli I c b) (t, p, p) := by
  classical
  by_cases hp : p ∈ tsupport b
  · have hsource := hsupp hp
    have anc : Ja (𝓘(ℝ, ℝ).prod (I.prod I))
        (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
        (fun w : ℝ × (M × M) => (w.1 * b w.2.1, w.2)) (t, p, p) :=
      (contMDiffAt_fst.smul (hb.contMDiffAt.comp _
        (contMDiffAt_fst.comp _ contMDiffAt_snd))).prodMk contMDiffAt_snd
    have hmain := (adRO I c p hsource (t * b p)).comp
      (t, p, p) anc
    apply hmain.congr_of_eventuallyEq
    have hleft : ∀ᶠ w : ℝ × (M × M) in 𝓝 (t, p, p),
        w.2.1 ∈ (extChartAt I c).source :=
      (continuous_snd.fst.tendsto (t, p, p))
        ((isOpen_extChartAt_source c).mem_nhds hsource)
    have hright : ∀ᶠ w : ℝ × (M × M) in 𝓝 (t, p, p),
        w.2.2 ∈ (extChartAt I c).source :=
      (continuous_snd.snd.tendsto (t, p, p))
        ((isOpen_extChartAt_source c).mem_nhds hsource)
    filter_upwards [hleft, hright] with w hwp hwq
    simp only [eli, hwp, hwq, and_self, ↓reduceIte, Function.comp_apply]
  · have r8 : Ja (𝓘(ℝ, ℝ).prod (I.prod I)) I ∞
        (fun w : ℝ × (M × M) => w.2.2) (t, p, p) :=
      contMDiffAt_snd.comp _ contMDiffAt_snd
    apply r8.congr_of_eventuallyEq
    have hzero : ∀ᶠ w : ℝ × (M × M) in 𝓝 (t, p, p), w.2.1 ∉ tsupport b :=
      (continuous_snd.fst.tendsto (t, p, p)) ((isClosed_tsupport b).isOpen_compl.mem_nhds hp)
    filter_upwards [hzero] with w hw
    apply adRP
    by_contra hne
    exact hw (subset_closure hne)
end PoincareMT.LoopSpace
end
section
set_option autoImplicit true
noncomputable section
namespace Poincare.Topology
universe u v
theorem adQ7
    {X : Type u} [Qa X] {A : Set X} {x : X}
    (hx : x ∈ A) (hA : IsSimplyConnected A)
    (γ : Loop x) (hγ : b32 A γ) :
    γ.Homotopic (Path.refl x) := by
  let xA : A := ⟨x, hx⟩
  let γA : Path xA xA := {
    toFun := fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩
    continuous_toFun := γ.continuous.subtype_mk _
    source' := Subtype.ext γ.source
    target' := Subtype.ext γ.target }
  letI : SimplyConnectedSpace A := hA.simplyConnectedSpace
  have hsub : γA.Homotopic (Path.refl xA) :=
    SimplyConnectedSpace.paths_homotopic γA (Path.refl xA)
  have bpR := hsub.map ⟨Subtype.val, continuous_subtype_val⟩
  have hγA : γA.map continuous_subtype_val = γ := by
    apply Path.ext
    rfl
  have hrefl : (Path.refl xA).map continuous_subtype_val = Path.refl x := by
    apply Path.ext
    rfl
  rw [← hγA, ← hrefl]
  exact bpR
theorem adQ8
    {X : Type u} [Qa X] {x : X} {ι : Type v}
    (carrier : ι → Set X) (hx : ∀ i, x ∈ carrier i)
    (hsc : ∀ i, IsSimplyConnected (carrier i))
    (loops : List (cXz x))
    (hloops : ∀ p ∈ loops, ∃ i, b32 (carrier i) p.path) :
    (bnQ x loops).Homotopic (Path.refl x) := by
  induction loops with
  | nil => exact Path.Homotopic.refl (Path.refl x)
  | cons p ps ih =>
      obtain ⟨i, hi⟩ := hloops p (by simp)
      have hp : p.path.Homotopic (Path.refl x) :=
        adQ7 (hx i) (hsc i) p.path hi
      have hps : ∀ q ∈ ps, ∃ i, b32 (carrier i) q.path := by
        intro q hq
        exact hloops q (by simp [hq])
      exact (Path.Homotopic.hcomp hp (ih hps)).trans
        (Path.Homotopic.refl_trans (Path.refl x))
theorem adQ9
    {X : Type u} [Qa X] [PathConnectedSpace X]
    {x₀ : X} {ι : Type v} (cover : nye x₀ ι)
    (hsc : ∀ i, IsSimplyConnected (cover.carrier i)) :
    Qw X := by
  have hbase (γ : Loop x₀) : γ.Homotopic (Path.refl x₀) := by
    obtain ⟨loops, hγ, hloops⟩ :=
      adRa cover γ
    exact hγ.trans
      (adQ8 cover.carrier cover.aKG hsc loops hloops)
  have hsub : Subsingleton (FundamentalGroup X x₀) := by
    constructor
    intro a b
    change FundamentalGroup.toPath a = FundamentalGroup.toPath b
    obtain ⟨γ, hγ⟩ :=
      Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a)
    obtain ⟨δ, hδ⟩ :=
      Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath b)
    rw [← hγ, ← hδ]
    exact Path.Homotopic.Quotient.eq.mpr ((hbase γ).trans (hbase δ).symm)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, ?_⟩
  intro x γ
  let p : Path x x₀ := PathConnectedSpace.somePath x x₀
  let e : FundamentalGroup X x ≃* FundamentalGroup X x₀ :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath p
  have heq : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = e 1 :=
    hsub.elim _ _
  have drz : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 :=
    e.injective heq
  apply Path.Homotopic.Quotient.eq.mp
  change FundamentalGroup.toPath
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
    FundamentalGroup.toPath 1
  exact congrArg FundamentalGroup.toPath drz
end Poincare.Topology
end
end
section
open Metric Set Topology
open scoped unitInterval
namespace Poincare.Topology
theorem g2Y
    {E : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] (s : Finset E) (hne : s.Nonempty)
    (hi : Qs ℝ ((↑) : s → E)) :
    ∃ e : closedBall (0 : Fin (s.card - 1) → ℝ) 1 ≃ₜ convexHull ℝ (s : Set E),
      ∀ x : closedBall (0 : Fin (s.card - 1) → ℝ) 1,
        ‖(x : Fin (s.card - 1) → ℝ)‖ = 1 ↔
        (e x : E) ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
  classical
  let A := affineSpan ℝ (s : Set E)
  obtain ⟨p, hp⟩ := hne
  let origin : A := ⟨p, subset_affineSpan ℝ (s : Set E) hp⟩
  let : Nonempty A := ⟨origin⟩
  have hdim : Module.finrank ℝ A.direction = s.card - 1 := by
    have hc : Fintype.card s = (s.card - 1) + 1 := by
      rw [Fintype.card_coe, Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨p, hp⟩)]
    have hr : range (Subtype.val : s → E) = (s : Set E) := by ext x; simp
    have h := hi.finrank_vectorSpan hc
    rw [hr] at h
    change Module.finrank ℝ (affineSpan ℝ (s : Set E)).direction = _
    rw [direction_affineSpan]
    exact h
  let coordinates : (Fin (s.card - 1) → ℝ) ≃ₗ[ℝ] A.direction :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hdim])
  let chart := coordinates.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ origin)
  let elj := chart.toContinuousAffineEquiv.toHomeomorph
  let embedding : (Fin (s.card - 1) → ℝ) →ᵃ[ℝ] E := A.subtype.comp chart.toAffineMap
  let body := embedding ⁻¹' convexHull ℝ (s : Set E)
  have he : IsEmbedding embedding := IsEmbedding.subtypeVal.comp elj.isEmbedding
  have hcover : convexHull ℝ (s : Set E) ⊆ range embedding := by
    intro x hx
    let y : A := ⟨x, convexHull_subset_affineSpan (s : Set E) hx⟩
    refine ⟨chart.symm y, ?_⟩
    change (chart (chart.symm y) : E) = x
    rw [chart.apply_symm_apply]
  have hc : Qm body :=
    he.isInducing.isCompact_preimage' (s.finite_toSet.isCompact_convexHull ℝ) hcover
  have kAz : embedding '' interior body =
      intrinsicInterior ℝ (convexHull ℝ (s : Set E)) := by
    rw [intrinsicInterior, affineSpan_convexHull]
    exact image_interior_preimage_comp elj elj.isHomeomorph
      (Subtype.val : A → E) (convexHull ℝ (s : Set E))
  have nyo : embedding '' frontier body =
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [intrinsicFrontier, affineSpan_convexHull]
    exact image_frontier_preimage_comp elj elj.isHomeomorph
      (Subtype.val : A → E) (convexHull ℝ (s : Set E))
  have nyp : embedding '' closure body = convexHull ℝ (s : Set E) := by
    rw [hc.isClosed.closure_eq]
    exact image_preimage_eq_of_subset hcover
  have nyq : (interior body).Nonempty := by
    rw [← image_nonempty (f := embedding), kAz]
    exact Set.Nonempty.intrinsicInterior (convex_convexHull ℝ _)
      ⟨p, subset_convexHull ℝ (s : Set E) hp⟩
  obtain ⟨rescale, _, hclosed, aaW⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      ((convex_convexHull ℝ (s : Set E)).affine_preimage embedding) nyq hc.isBounded
  have cTi : rescale.symm '' closedBall 0 1 = closure body := by
    rw [← hclosed]
    exact rescale.toEquiv.symm_image_image _
  have iyW : rescale.symm '' sphere 0 1 = frontier body := by
    rw [← aaW]
    exact rescale.toEquiv.symm_image_image _
  let f := embedding ∘ rescale.symm
  have hf : IsEmbedding f := he.comp rescale.symm.isEmbedding
  have adTf : f '' closedBall 0 1 = convexHull ℝ (s : Set E) := by
    rw [image_comp, cTi, nyp]
  have adTg : f '' sphere 0 1 =
      intrinsicFrontier ℝ (convexHull ℝ (s : Set E)) := by
    rw [image_comp, iyW, nyo]
  let e := (hf.homeomorphImage (closedBall 0 1)).trans (Homeomorph.setCongr adTf)
  refine ⟨e, fun x => ?_⟩
  change ‖(x : Fin (s.card - 1) → ℝ)‖ = 1 ↔
    f x ∈ intrinsicFrontier ℝ (convexHull ℝ (s : Set E))
  rw [← adTg]
  constructor
  · intro hx
    exact ⟨x, mem_sphere_zero_iff_norm.mpr hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    exact mem_sphere_zero_iff_norm.mp (hf.injective heq ▸ hy)
theorem ghP (n : ℕ) (i : Fin (n + 1)) :
    convexHull ℝ (range (fun j : {j : Fin (n + 1) // j ≠ i} =>
      Pi.single (j : Fin (n + 1)) (1 : ℝ))) =
        {z | z ∈ stdSimplex ℝ (Fin (n + 1)) ∧ z i = 0} := by
  classical
  apply Subset.antisymm
  · apply convexHull_min
    · rintro _ ⟨j, rfl⟩
      exact ⟨single_mem_stdSimplex ℝ (j : Fin (n + 1)), by simp [j.property]⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨(convex_stdSimplex ℝ _) hx.1 hy.1 ha hb hab, ?_⟩
      change a * x i + b * y i = 0
      simp only [hx.2, hy.2, mul_zero, add_zero]
  · rintro z ⟨hz, hzi⟩
    let J := Finset.univ.erase i
    have hzJ (j : Fin (n + 1)) (hj : j ∉ J) : z j = 0 := by
      have hji : j = i := by simpa [J] using hj
      simpa [hji] using hzi
    have hsum : ∑ j ∈ J, z j = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ J) (fun j _ hj => hzJ j hj)]
      exact hz.2
    have bvj : ∑ j ∈ J, z j • Pi.single j (1 : ℝ) = z := by
      calc
        _ = ∑ j, z j • Pi.single j (1 : ℝ) := by
          apply Finset.sum_subset (Finset.subset_univ J)
          intro j _ hj
          rw [hzJ j hj, zero_smul]
        _ = z := by
          ext k
          simp [Finset.sum_apply, Pi.single_apply]
    have hmem := J.centerMass_mem_convexHull (z := fun j => Pi.single j (1 : ℝ))
      (s := range (fun k : {k : Fin (n + 1) // k ≠ i} => Pi.single (k : Fin (n + 1)) 1))
      (fun j _ => hz.1 j)
      (show 0 < ∑ j ∈ J, z j by rw [hsum]; exact zero_lt_one)
      (fun j hj => ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, rfl⟩)
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hsum, bvj] at hmem
theorem g2Z (n : ℕ) :
    intrinsicFrontier ℝ (stdSimplex ℝ (Fin (n + 1))) =
      {z | z ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∃ i, z i = 0} := by
  classical
  let : DecidableEq (Fin (n + 1) → ℝ) := Classical.decEq _
  let v : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let s := Finset.univ.image v
  have hi : Qs ℝ v :=
    (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
  have hset : (s : Set (Fin (n + 1) → ℝ)) = range v := by simp [s]
  have hne : s.Nonempty := by simp [s]
  have his : Qs ℝ ((↑) : s → (Fin (n + 1) → ℝ)) := by
    change Qs ℝ (Subtype.val : ↥(s : Set (Fin (n + 1) → ℝ)) → _)
    rw [hset]
    exact hi.range
  have aJQ : convexHull ℝ (s : Set (Fin (n + 1) → ℝ)) =
      stdSimplex ℝ (Fin (n + 1)) := by
    rw [hset]
    exact convexHull_rangle_single_eq_stdSimplex ℝ _
  have bM5 (i : Fin (n + 1)) :
      (s.erase (v i) : Set (Fin (n + 1) → ℝ)) =
        range (fun j : {j : Fin (n + 1) // j ≠ i} => v j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxi, hxs⟩ := Finset.mem_erase.mp hx
      have hxr : x ∈ range v := by rw [← hset]; exact hxs
      obtain ⟨j, rfl⟩ := hxr
      exact ⟨⟨j, fun h => hxi (congrArg v h)⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      refine Finset.mem_erase.mpr ⟨fun h => j.property (hi.injective h), ?_⟩
      change v j ∈ (s : Set (Fin (n + 1) → ℝ))
      rw [hset]
      exact mem_range_self (j : Fin (n + 1))
  rw [← aJQ, nww s hne his]
  ext z
  constructor
  · intro hz
    obtain ⟨i, hzi⟩ := mem_iUnion.mp hz
    have hir : (i : Fin (n + 1) → ℝ) ∈ range v := by rw [← hset]; exact i.property
    obtain ⟨j, hj⟩ := hir
    rw [← hj, bM5, ghP] at hzi
    exact ⟨aJQ.symm ▸ hzi.1, j, hzi.2⟩
  · rintro ⟨hz, i, hzi⟩
    have hvi : v i ∈ s := by
      change v i ∈ (s : Set (Fin (n + 1) → ℝ))
      rw [hset]
      exact mem_range_self i
    refine mem_iUnion.mpr ⟨⟨v i, hvi⟩, ?_⟩
    change z ∈ convexHull ℝ (s.erase (v i) : Set (Fin (n + 1) → ℝ))
    rw [bM5, ghP]
    exact ⟨aJQ ▸ hz, hzi⟩
theorem g20 (n : ℕ) :
    ∃ e : stdSimplex ℝ (Fin (n + 1)) ≃ₜ closedBall (0 : Fin n → ℝ) 1,
      ∀ z : stdSimplex ℝ (Fin (n + 1)),
        (∃ i, z i = 0) ↔ ‖(e z : Fin n → ℝ)‖ = 1 := by
  classical
  let v : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun i => Pi.single i 1
  let s := Finset.univ.image v
  have hi : Qs ℝ v :=
    (Pi.linearIndependent_single_one (Fin (n + 1)) ℝ).affineIndependent
  have hset : (s : Set (Fin (n + 1) → ℝ)) = range v := by simp [s]
  have hne : s.Nonempty := by simp [s]
  have his : Qs ℝ ((↑) : s → (Fin (n + 1) → ℝ)) := by
    change Qs ℝ (Subtype.val : ↥(s : Set (Fin (n + 1) → ℝ)) → _)
    rw [hset]
    exact hi.range
  have hcard : s.card = n + 1 := by
    rw [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin]
  have aJQ : convexHull ℝ (s : Set (Fin (n + 1) → ℝ)) =
      stdSimplex ℝ (Fin (n + 1)) := by
    rw [hset]
    exact convexHull_rangle_single_eq_stdSimplex ℝ _
  have h := g2Y s hne his
  rw [hcard, Nat.add_sub_cancel, aJQ] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun z => ?_⟩
  have hz := he (e.symm z)
  rw [e.apply_symm_apply, g2Z] at hz
  exact ⟨fun ⟨i, hi⟩ => hz.mpr ⟨z.property, i, hi⟩, fun h => (hz.mp h).2⟩
theorem cFz (n : ℕ) :
    ∃ e : stdSimplex ℝ (Fin (n + 1)) ≃ₜ (I^(Fin n)),
      ∀ z : stdSimplex ℝ (Fin (n + 1)),
        (∃ i, z i = 0) ↔ e z ∈ Cube.boundary (Fin n) := by
  obtain ⟨e, he⟩ := g20 n
  obtain ⟨g, _, hg⟩ := fAw (N := Fin n)
  refine ⟨e.trans g.symm, fun z => ?_⟩
  change (∃ i, z i = 0) ↔ g.symm (e z) ∈ Cube.boundary (Fin n)
  rw [he]
  simpa only [g.apply_symm_apply] using (hg (g.symm (e z))).symm
end Poincare.Topology
end
section
open scoped Topology
universe u
namespace Poincare.Topology
theorem ghL (n : Nat) (i : Fin (n + 2))
    (z : stdSimplex Real (Fin (n + 1))) :
    stdSimplex.map i.succAbove z i = 0 := by
  classical
  change FunOnFinite.linearMap Real Real i.succAbove z i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have hf : Finset.univ.filter (fun k : Fin (n + 1) => i.succAbove k = i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact Fin.succAbove_ne i k (Finset.mem_filter.mp hk).2
  rw [hf, Finset.sum_empty]
theorem diW (n : Nat) (i : Fin (n + 2))
    (z : stdSimplex Real (Fin (n + 1))) (k : Fin (n + 1)) :
    stdSimplex.map i.succAbove z (i.succAbove k) = z k := by
  classical
  change FunOnFinite.linearMap Real Real i.succAbove z (i.succAbove k) = z k
  rw [FunOnFinite.linearMap_apply_apply]
  have hf : Finset.univ.filter (fun l : Fin (n + 1) =>
      i.succAbove l = i.succAbove k) = {k} := by
    ext l
    constructor
    · intro hl
      exact Finset.mem_singleton.mpr
        (Fin.succAbove_right_injective (Finset.mem_filter.mp hl).2)
    · intro hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
        congrArg i.succAbove (Finset.mem_singleton.mp hl)⟩
  rw [hf, Finset.sum_singleton]
theorem g2N (n : Nat) (i : Fin (n + 2))
    (y : stdSimplex Real (Fin (n + 2))) :
    (∃ z : stdSimplex Real (Fin (n + 1)), stdSimplex.map i.succAbove z = y) ↔
      y i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ghL n i z
  · intro hy
    have frM : Finset.univ.sum (fun k : Fin (n + 1) => y (i.succAbove k)) = 1 := by
      have h : Finset.univ.sum (fun j : Fin (n + 2) => y j) = 1 := y.property.2
      rw [Fin.sum_univ_succAbove (fun j => y j) i, hy, zero_add] at h
      exact h
    let z : stdSimplex Real (Fin (n + 1)) :=
      ⟨fun k => y (i.succAbove k), ⟨fun k => y.property.1 _, frM⟩⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    funext j
    by_cases hji : j = i
    · subst j
      exact (ghL n i z).trans hy.symm
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact diW n i z k
theorem adSN
    {X : Type u} [Qa X] (n : Nat) (i : Fin (n + 2))
    (g : ∀ j : Fin (n + 2), j ≠ i → C(stdSimplex Real (Fin (n + 1)), X))
    (hg : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i)
      (z w : stdSimplex Real (Fin (n + 1))),
      stdSimplex.map j.succAbove z = stdSimplex.map k.succAbove w →
      g j hj z = g k hk w) :
    ∃ f : C(stdSimplex Real (Fin (n + 2)), X),
      ∀ (j : Fin (n + 2)) (hj : j ≠ i) (z : stdSimplex Real (Fin (n + 1))),
        f (stdSimplex.map j.succAbove z) = g j hj z := by
  classical
  let J := {j : Fin (n + 2) // j ≠ i}
  let D := Σ _ : J, stdSimplex Real (Fin (n + 1))
  let H := {p : stdSimplex Real (Fin (n + 2)) //
    ∃ j : Fin (n + 2), j ≠ i ∧ p j = 0}
  let q : C(D, H) :=
    ⟨fun a => ⟨stdSimplex.map a.1.val.succAbove a.2,
      ⟨a.1.val, a.1.property, ghL n a.1.val a.2⟩⟩,
      continuous_sigma (fun j => (stdSimplex.continuous_map j.val.succAbove).subtype_mk _)⟩
  have bTD : Function.Surjective q := by
    intro y
    obtain ⟨j, hji, hj⟩ := y.property
    obtain ⟨z, hz⟩ := (g2N n j y.val).mpr hj
    refine ⟨⟨⟨j, hji⟩, z⟩, ?_⟩
    exact Subtype.ext hz
  have hq : _root_.Topology.IsQuotientMap q :=
    _root_.Topology.IsQuotientMap.of_surjective_continuous bTD q.continuous
  let G : C(D, X) :=
    ⟨fun a => g a.1.val a.1.property a.2,
      continuous_sigma (fun j => (g j.val j.property).continuous)⟩
  have hG : Function.FactorsThrough G q := by
    intro a b hab
    exact hg a.1.val b.1.val a.1.property b.1.property a.2 b.2
      (congrArg Subtype.val hab)
  let r5Z : C(H, X) := hq.lift G hG
  obtain ⟨f, hf⟩ := adTu n i r5Z
  refine ⟨f, ?_⟩
  intro j hj z
  let a : D := ⟨⟨j, hj⟩, z⟩
  calc
    f (stdSimplex.map j.succAbove z) = r5Z (q a) := hf (q a)
    _ = g j hj z := DFunLike.congr_fun (hq.lift_comp G hG) a
end Poincare.Topology
end
section
open CategoryTheory Simplicial
universe u v
namespace Poincare.Topology
set_option maxHeartbeats 1000000 in
theorem adSb
    (X : SSet.{u}) [SSet.KanComplex X] (n : Nat)
    (x : X.obj (Opposite.op (SimplexCategory.mk 0)))
    {A : Type v} [AddCommGroup A]
    (v : X.PtSimplex (n + 2) x -> A)
    (hzero : v SSet.RelativeMorphism.const = 0)
    (hmul : forall (f g c : X.PtSimplex (n + 2) x),
      SSet.PtSimplex.MulStruct f g c (0 : Fin (n + 2)) ->
        v c = v f + v g)
    (f g c : X.PtSimplex (n + 2) x) (i : Fin (n + 2))
    (r : SSet.PtSimplex.MulStruct f g c i) :
    v c = v f + v g := by
  classical
  have i8Z (f g c : X.PtSimplex (n + 2) x) (i : Fin (n + 2))
      (r : SSet.PtSimplex.MulStruct f g c i) (j : Fin (n + 4)) :
      SSet.stdSimplex.δ j ≫ r.map =
        if j.val = i.val then g.map else
        if j.val = i.val + 1 then c.map else
        if j.val = i.val + 2 then f.map else SSet.const x := by
    by_cases h0 : j.val = i.val
    · have hj : j = i.castSucc.castSucc := Fin.ext h0
      subst j
      simp
    by_cases h1 : j.val = i.val + 1
    · have hj : j = i.castSucc.succ := Fin.ext h1
      subst j
      simp
    by_cases h2 : j.val = i.val + 2
    · have hj : j = i.succ.succ := Fin.ext h2
      subst j
      simp [Nat.add_assoc]
    rw [if_neg h0, if_neg h1, if_neg h2]
    by_cases hj : j < i.castSucc.castSucc
    · exact r.δ_map_of_lt j hj
    · apply r.δ_map_of_gt j
      change i.val + 1 + 1 < j.val
      change ¬j.val < i.val at hj
      omega
  have i80 (f : X.PtSimplex (n + 2) x) (i : Fin (n + 3))
      (j : Fin (n + 4)) :
      SSet.stdSimplex.δ j ≫ (SSet.PtSimplex.RelStruct.refl f i).map =
        if j.val = i.val then f.map else
        if j.val = i.val + 1 then f.map else SSet.const x := by
    by_cases h0 : j.val = i.val
    · have hj : j = i.castSucc := Fin.ext h0
      subst j
      simpa only [Fin.val_castSucc, if_pos rfl, ite_true] using
        (SSet.PtSimplex.RelStruct.refl f i).δ_castSucc_map
    by_cases h1 : j.val = i.val + 1
    · have hj : j = i.succ := Fin.ext h1
      subst j
      simpa only [Fin.val_succ, Nat.add_one_ne_self, if_false, if_pos rfl, ite_true] using
        (SSet.PtSimplex.RelStruct.refl f i).δ_succ_map
    rw [if_neg h0, if_neg h1]
    by_cases hj : j < i.castSucc
    · exact (SSet.PtSimplex.RelStruct.refl f i).δ_map_of_lt j hj
    · apply (SSet.PtSimplex.RelStruct.refl f i).δ_map_of_gt j
      change i.val + 1 < j.val
      change ¬j.val < i.val at hj
      omega
  have adSE (i : Fin (n + 2)) :
      forall (f g c : X.PtSimplex (n + 2) x),
        SSet.PtSimplex.MulStruct f g c i -> v c = v f + v g := by
    induction i using Fin.induction with
    | zero => exact hmul
    | succ i ih =>
      intro f g c r
      let p : Fin (n + 2) := i.castSucc
      let U : Fin (n + 4) := p.succ.succ
      let faces (j : Fin (n + 4)) (_ : j ≠ U) : X.PtSimplex (n + 2) x :=
        if j.val = i.val then g else SSet.RelativeMorphism.const
      obtain ⟨B, b, hb, hB⟩ :=
        kAt X (n + 1) x U faces
      have g2M (j : Fin (n + 4)) :
          SSet.stdSimplex.δ j ≫ B =
            if j.val = i.val then g.map else
            if j.val = i.val + 2 then b.map else SSet.const x := by
        by_cases hj : j = U
        · subst j
          simpa [U, p, Nat.add_assoc] using hb
        · rw [hB j hj]
          have h2 : j.val ≠ i.val + 2 := by
            intro h
            apply hj
            exact Fin.ext h
          dsimp only [faces]
          rw [if_neg h2]
          split_ifs <;> rfl
      have rb : SSet.PtSimplex.MulStruct b g SSet.RelativeMorphism.const p :=
        { map := B
          δ_castSucc_castSucc_map := by simp [g2M, p]
          δ_succ_castSucc_map := by simp [g2M, p]
          δ_succ_succ_map := by simp [g2M, p, Nat.add_assoc]
          δ_map_of_lt := by
            intro j hj
            change j.val < i.val at hj
            rw [g2M]
            split_ifs <;> first | rfl | omega
          δ_map_of_gt := by
            intro j hj
            change i.val + 1 + 1 < j.val at hj
            rw [g2M]
            split_ifs <;> first | rfl | omega }
      have hb0 : v b + v g = 0 := (ih b g _ rb).symm.trans hzero
      let q : Fin (n + 5) := ⟨i.val + 3, by omega⟩
      let l : Fin (n + 3) := ⟨i.val, by omega⟩
      let u : Fin (n + 3) := ⟨i.val + 2, by omega⟩
      let D (j : Fin (n + 5)) (_ : j ≠ q) :
          (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶ X :=
        if j.val = i.val then r.map else
        if j.val = i.val + 1 then (SSet.PtSimplex.RelStruct.refl f u).map else
        if j.val = i.val + 2 then B else
        if j.val = i.val + 4 then (SSet.PtSimplex.RelStruct.refl f l).map else SSet.const x
      have dLc (j : Fin (n + 5)) (hj : j ≠ q) (k : Fin (n + 4)) :
          SSet.stdSimplex.δ k ≫ D j hj =
            if j.val = i.val then
              (if k.val = i.val + 1 then g.map else
               if k.val = i.val + 2 then c.map else
               if k.val = i.val + 3 then f.map else SSet.const x) else
            if j.val = i.val + 1 then
              (if k.val = i.val + 2 then f.map else
               if k.val = i.val + 3 then f.map else SSet.const x) else
            if j.val = i.val + 2 then
              (if k.val = i.val then g.map else
               if k.val = i.val + 2 then b.map else SSet.const x) else
            if j.val = i.val + 4 then
              (if k.val = i.val then f.map else
               if k.val = i.val + 1 then f.map else SSet.const x) else SSet.const x := by
        dsimp only [D]
        by_cases h0 : j.val = i.val
        · simp only [if_pos h0]
          simpa only [Fin.val_succ, Nat.add_assoc] using i8Z f g c i.succ r k
        simp only [if_neg h0]
        by_cases h1 : j.val = i.val + 1
        · simp only [if_pos h1]
          simpa only [u, Nat.add_assoc] using i80 f u k
        simp only [if_neg h1]
        by_cases h2 : j.val = i.val + 2
        · simp only [if_pos h2]
          exact g2M k
        simp only [if_neg h2]
        by_cases h4 : j.val = i.val + 4
        · simp only [if_pos h4]
          exact i80 f l k
        simp only [if_neg h4, SSet.comp_const]
      have compat : SSet.horn.IsCompatible D := by
        intro j k hj hk hjk
        rw [dLc j hj, dLc k hk]
        simp only [Fin.val_pred, Fin.castPred, Fin.val_castLT]
        change j.val < k.val at hjk
        have hjq : j.val ≠ i.val + 3 := fun h => hj (Fin.ext h)
        have hkq : k.val ≠ i.val + 3 := fun h => hk (Fin.ext h)
        split_ifs <;> first | rfl | omega | (simp [*])
      obtain ⟨H, hH⟩ := compat.exists_lift_of_kanComplex
      have i83 (j : Fin (n + 4)) :
          SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ q ≫ H =
            if j.val = i.val then c.map else
            if j.val = i.val + 1 then f.map else
            if j.val = i.val + 2 then b.map else SSet.const x := by
        by_cases hj : j.castSucc < q
        · have hjv : j.val < i.val + 3 := hj
          rw [CosimplicialObject.δ_comp_δ'_assoc SSet.stdSimplex hj,
            hH j.castSucc (ne_of_lt hj), dLc j.castSucc (ne_of_lt hj)]
          simp only [Fin.val_castSucc, Fin.val_pred]
          dsimp only [q]
          split_ifs <;> first | rfl | omega
        · have hqj : q ≤ j.castSucc := le_of_not_gt hj
          have hqjv : i.val + 3 ≤ j.val := hqj
          have hqs : q < j.succ := by
            change i.val + 3 < j.val + 1
            omega
          rw [← CosimplicialObject.δ_comp_δ''_assoc SSet.stdSimplex hqj,
            hH j.succ (ne_of_gt hqs), dLc j.succ (ne_of_gt hqs)]
          simp only [Fin.val_succ, Fin.val_castLT]
          dsimp only [q]
          split_ifs <;> first | rfl | omega
      have rc : SSet.PtSimplex.MulStruct b c f p :=
        { map := SSet.stdSimplex.δ q ≫ H
          δ_castSucc_castSucc_map := by simp [i83, p]
          δ_succ_castSucc_map := by simp [i83, p]
          δ_succ_succ_map := by simp [i83, p, Nat.add_assoc]
          δ_map_of_lt := by
            intro j hj
            change j.val < i.val at hj
            rw [i83]
            split_ifs <;> first | rfl | omega
          δ_map_of_gt := by
            intro j hj
            change i.val + 1 + 1 < j.val at hj
            rw [i83]
            split_ifs <;> first | rfl | omega }
      have hc : v f = v b + v c := ih b c f rc
      calc
        v c = (v b + v g) + v c := by rw [hb0, zero_add]
        _ = (v b + v c) + v g := add_right_comm _ _ _
        _ = v f + v g := by rw [← hc]
  exact adSE i f g c r
end Poincare.Topology
end
section
open Set Metric
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
private theorem qCd {x : E3} (hx : 1 < ‖x‖)
    {r : ℝ} (hr : ‖x‖ < Real.exp r) :
    ∃ q : S2, ∃ t : ℝ, 0 < t ∧ t < r ∧ x = Real.exp t • (q : E3) := by
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  let J := bBi
  let p := J.symm ⟨x, hx0⟩
  have hp : Real.exp p.2 • (p.1 : E3) = x :=
    congrArg Subtype.val (J.apply_symm_apply ⟨x, hx0⟩)
  have hnorm : Real.exp p.2 = ‖x‖ := by
    rw [← hp, norm_smul]
    simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine ⟨p.1, p.2, ?_, Real.exp_lt_exp.mp (hnorm.symm ▸ hr), hp.symm⟩
  apply Real.exp_lt_exp.mp
  simpa only [Real.exp_zero, hnorm] using hx
theorem z2c
    {M : Type*} [Qa M]
    (b₀ b₁ : Qe E3 M)
    {r : ℝ} (hr : 0 < r)
    (hs₀ : ball 0 (Real.exp r) ⊆ b₀.source)
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (a8f : b₀ '' closedBall 0 1 ∩ b₁ '' closedBall 0 1 = b₀ '' sphere 0 1)
    (hmatch : ∀ (q : S2) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3)))
    {x y : E3} (hx : x ∈ ball 0 (Real.exp r)) (hy : y ∈ ball 0 (Real.exp r)) :
    b₀ x = b₁ y ↔ ∃ q : S2, ∃ t : ℝ,
      |t| < r ∧ x = Real.exp t • (q : E3) ∧ y = Real.exp (-t) • (q : E3) := by
  have hrad (q : S2) {t : ℝ} (ht : t < r) :
      Real.exp t • (q : E3) ∈ ball (0 : E3) (Real.exp r) := by
    simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp] using
      Real.exp_lt_exp.mpr ht
  have cQ : closedBall (0 : E3) 1 ⊆ ball 0 (Real.exp r) :=
    closedBall_subset_ball (by simpa using Real.exp_lt_exp.mpr hr)
  constructor
  · intro heq
    by_cases ePs : 1 < ‖x‖
    · obtain ⟨q, t, ht, htr, hxt⟩ :=
        qCd ePs (mem_ball_zero_iff.mp hx)
      have habs : |t| < r := by simpa only [abs_of_pos ht] using htr
      refine ⟨q, t, habs, hxt, ?_⟩
      apply b₁.injOn (hs₁ hy) (hs₁ (hrad q (by linarith)))
      exact heq.symm.trans (hxt ▸ hmatch q t habs)
    · by_cases qCe : 1 < ‖y‖
      · obtain ⟨q, t, ht, htr, hyt⟩ :=
          qCd qCe (mem_ball_zero_iff.mp hy)
        have habs : |-t| < r := by simpa only [abs_neg, abs_of_pos ht] using htr
        refine ⟨q, -t, habs, ?_, by simpa only [neg_neg] using hyt⟩
        apply b₀.injOn (hs₀ hx) (hs₀ (hrad q (by linarith)))
        have hh := hmatch q (-t) habs
        rw [neg_neg, ← hyt] at hh
        exact heq.trans hh.symm
      · have bty : x ∈ closedBall (0 : E3) 1 := by simpa using le_of_not_gt ePs
        have fXr : y ∈ closedBall (0 : E3) 1 := by simpa using le_of_not_gt qCe
        have hi : b₀ x ∈ b₀ '' sphere 0 1 := a8f.subset
          ⟨mem_image_of_mem b₀ bty, heq ▸ mem_image_of_mem b₁ fXr⟩
        obtain ⟨z, hz, hzx⟩ := hi
        have bcz : z = x := b₀.injOn
          (hs₀ (cQ (sphere_subset_closedBall hz))) (hs₀ hx) hzx
        have eSe : x ∈ sphere (0 : E3) 1 := bcz ▸ hz
        let q : S2 := ⟨x, eSe⟩
        have hxy : y = x := by
          apply b₁.injOn (hs₁ hy) (hs₁ hx)
          have hh := hmatch q 0 (by simpa using hr)
          simp only [Real.exp_zero, neg_zero, one_smul] at hh
          exact heq.symm.trans hh
        exact ⟨q, 0, by simpa using hr, by simp [q], by simpa [q] using hxy⟩
  · rintro ⟨q, t, ht, rfl, rfl⟩
    exact hmatch q t ht
theorem qCf
    {M : Type*} [Qa M]
    (b₀ b₁ : Qe E3 M)
    {r : ℝ} (hr : 0 < r)
    (hs₀ : ball 0 (Real.exp r) ⊆ b₀.source)
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (a8f : b₀ '' closedBall 0 1 ∩ b₁ '' closedBall 0 1 = b₀ '' sphere 0 1)
    (hmatch : ∀ (q : S2) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3)))
    {x : E3} (hx : x ∈ ball 0 (Real.exp r)) :
    b₀ x ∈ b₁ '' ball 0 (Real.exp r) ↔ Real.exp (-r) < ‖x‖ := by
  constructor
  · rintro ⟨y, hy, heq⟩
    obtain ⟨q, t, ht, rfl, _⟩ :=
      (z2c b₀ b₁ hr hs₀ hs₁ a8f hmatch hx hy).mp heq.symm
    simpa [norm_smul, Real.norm_eq_abs, Real.abs_exp] using
      Real.exp_lt_exp.mpr (abs_lt.mp ht).1
  · intro hnorm
    have hx0 : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-r)).trans hnorm)
    let J := bBi
    let p := J.symm ⟨x, hx0⟩
    have hp : Real.exp p.2 • (p.1 : E3) = x :=
      congrArg Subtype.val (J.apply_symm_apply ⟨x, hx0⟩)
    have hn : Real.exp p.2 = ‖x‖ := by
      rw [← hp, norm_smul]
      simp [Real.norm_eq_abs, Real.abs_exp]
    have ht : |p.2| < r := abs_lt.mpr
      ⟨Real.exp_lt_exp.mp (hn.symm ▸ hnorm),
        Real.exp_lt_exp.mp (hn.symm ▸ mem_ball_zero_iff.mp hx)⟩
    refine ⟨Real.exp (-p.2) • (p.1 : E3), ?_, ?_⟩
    · simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp] using
        Real.exp_lt_exp.mpr (show -p.2 < r by linarith [(abs_lt.mp ht).1])
    · exact (hmatch p.1 p.2 ht).symm.trans (congrArg b₀ hp)
theorem z2d
    {M : Type*} [Qa M]
    (b₀ b₁ : Qe E3 M)
    {r : ℝ}
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (hmatch : ∀ (q : S2) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3)))
    {x : E3} (hx : x ∈ ball 0 (Real.exp r)) (caF : Real.exp (-r) < ‖x‖) :
    b₁.symm (b₀ x) = (‖x‖ ^ 2)⁻¹ • x := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos (-r)).trans caF)
  let J := bBi
  let p := J.symm ⟨x, hx0⟩
  have hp : Real.exp p.2 • (p.1 : E3) = x :=
    congrArg Subtype.val (J.apply_symm_apply ⟨x, hx0⟩)
  have hn : Real.exp p.2 = ‖x‖ := by
    rw [← hp, norm_smul]
    simp [Real.norm_eq_abs, Real.abs_exp]
  have ht : |p.2| < r := abs_lt.mpr
    ⟨Real.exp_lt_exp.mp (hn.symm ▸ caF),
      Real.exp_lt_exp.mp (hn.symm ▸ mem_ball_zero_iff.mp hx)⟩
  have hi : Real.exp (-p.2) • (p.1 : E3) ∈ b₁.source := by
    apply hs₁
    simpa [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Real.abs_exp] using
      Real.exp_lt_exp.mpr (show -p.2 < r by linarith [(abs_lt.mp ht).1])
  calc
    b₁.symm (b₀ x) = Real.exp (-p.2) • (p.1 : E3) := by
      rw [← hp, hmatch p.1 p.2 ht, b₁.left_inv hi]
    _ = (‖x‖ ^ 2)⁻¹ • x := by
      rw [← hn, ← hp, smul_smul, Real.exp_neg]
      congr 1
      field_simp
theorem z2e
    {M : Type*} [Qa M]
    (b₀ b₁ : Qe E3 M)
    {r : ℝ} (hr : 0 < r)
    (hs₀ : ball 0 (Real.exp r) ⊆ b₀.source)
    (hs₁ : ball 0 (Real.exp r) ⊆ b₁.source)
    (a8f : b₀ '' closedBall 0 1 ∩ b₁ '' closedBall 0 1 = b₀ '' sphere 0 1)
    (hmatch : ∀ (q : S2) (t : ℝ), |t| < r →
      b₀ (Real.exp t • (q : E3)) = b₁ (Real.exp (-t) • (q : E3))) :
    ((b₀.restrOpen (ball 0 (Real.exp r)) isOpen_ball).trans
      (b₁.restrOpen (ball 0 (Real.exp r)) isOpen_ball).symm).source =
        {x : E3 | Real.exp (-r) < ‖x‖ ∧ ‖x‖ < Real.exp r} := by
  have hs (b : Qe E3 M) (hb : ball 0 (Real.exp r) ⊆ b.source) :
      (b.restrOpen (ball 0 (Real.exp r)) isOpen_ball).source = ball 0 (Real.exp r) :=
    inter_eq_right.mpr hb
  have ht₁ : (b₁.restrOpen (ball 0 (Real.exp r)) isOpen_ball).target =
      b₁ '' ball 0 (Real.exp r) := by
    rw [← OpenPartialHomeomorph.image_source_eq_target, hs b₁ hs₁]
    rfl
  ext x
  rw [OpenPartialHomeomorph.trans_source, hs b₀ hs₀,
    OpenPartialHomeomorph.symm_source, ht₁]
  change (x ∈ ball 0 (Real.exp r) ∧ b₀ x ∈ b₁ '' ball 0 (Real.exp r)) ↔ _
  constructor
  · rintro ⟨hx, hi⟩
    exact ⟨(qCf b₀ b₁ hr hs₀ hs₁ a8f hmatch hx).mp hi,
      mem_ball_zero_iff.mp hx⟩
  · rintro ⟨hlo, hhi⟩
    have hx := mem_ball_zero_iff.mpr hhi
    exact ⟨hx, (qCf b₀ b₁ hr hs₀ hs₁ a8f hmatch hx).mpr hlo⟩
end Poincare
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold
theorem eYp
    {n : ℕ} {M : Type*} [Qa M]
    [Qh (Qc ℝ (Fin n)) M] [Qu (𝓡 n) ∞ M]
    (f : ℝ → Qg (𝓡 n) (𝓡 n) M M ∞)
    (hf : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M => f z.1 z.2)) :
    Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun z : ℝ × M => (f z.1).symm z.2) := by
  rintro ⟨s, p⟩
  let Φ : ℝ × M → M := fun z => f z.1 ((f s).symm z.2)
  have hΦ : Qk (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ :=
    hf.comp (contMDiff_fst.prodMk ((f s).symm.contMDiff.comp contMDiff_snd))
  obtain ⟨W, ψ, hW, hp, hψ, hright⟩ :=
    nLD
      (J := univ) (V := univ) isOpen_univ isOpen_univ
      hΦ.contMDiffOn (s := s) (mem_univ s)
      (fun y _ => (f s).apply_symm_apply y) (p := p) (mem_univ p)
  have h := (f s).symm.contMDiff.contMDiffAt.comp (s, p)
    (hψ.contMDiffAt (hW.mem_nhds hp))
  apply h.congr_of_eventuallyEq
  filter_upwards [hW.mem_nhds hp] with z hz
  apply (f z.1).injective
  exact ((f z.1).apply_symm_apply z.2).trans (hright z hz).2.2.symm
end Poincare.Manifold
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace Filter
open scoped ContDiff Manifold Topology
namespace Diffeomorph
variable {E H M : Type*} [Qb E] [Qd ℝ E]
  [Qa H] [Qa M] [Qh H M] [T2Space M]
  {I : Ql ℝ E H}
theorem fZg (U : Opens M)
    (F : Qg I I U U ∞) {K : Set M} (hK : Qm K) (hKU : K ⊆ U)
    (hfix : ∀ x : U, (x : M) ∉ K → F x = x) :
    ∃ D : Qg I I M M ∞,
      (∀ x : U, D x = (F x : M)) ∧ (∀ x : M, x ∉ K → D x = x) := by
  let e := F.toHomeomorph.j83 U.isOpen hK hKU hfix
  have he (x : U) : e x = (F x : M) :=
    Homeomorph.qBG _ _ _ _ _ x
  have a4o (x : M) (hx : x ∉ K) : e x = x :=
    Homeomorph.qBH _ _ _ _ _ hx
  have hsmooth (f : M → M) (J : Qg I I U U ∞)
      (hin : ∀ x : U, f x = (J x : M)) (hout : ∀ x : M, x ∉ K → f x = x) :
      Qk I I ∞ f := by
    intro x
    by_cases hx : x ∈ U
    · apply (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : U))).mp
      have hf : (fun y : U => f y) = (fun y => (J y : M)) := funext hin
      rw [hf]
      exact (contMDiff_subtype_val.comp J.contMDiff).contMDiffAt
    · have hxK : x ∉ K := fun h => hx (hKU h)
      have heq : f =ᶠ[𝓝 x] id := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact hout y hy
      exact contMDiffAt_id.congr_of_eventuallyEq heq
  have hesymm (x : U) : e.symm x = (F.symm x : M) := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    exact (congrArg Subtype.val (F.apply_symm_apply x)).symm
  have z0W (x : M) (hx : x ∉ K) : e.symm x = x := by
    apply e.injective
    rw [e.apply_symm_apply, a4o x hx]
  let D : Qg I I M M ∞ :=
    { e.toEquiv with
      contMDiff_toFun := hsmooth e F he a4o
      contMDiff_invFun := hsmooth e.symm F.symm hesymm z0W }
  exact ⟨D, he, a4o⟩
end Diffeomorph
end
section
set_option autoImplicit true
open Set TopologicalSpace Filter Topology
open scoped ContDiff Manifold
namespace Poincare
variable {E F H K S M : Type*}
  [Qb E] [Qd ℝ E]
  [Qb F] [Qd ℝ F]
  [Qa H] [Qa K]
  {I : Ql ℝ E H} {J : Ql ℝ F K}
  [Qa S] [Qh H S]
  [Qa M] [Qh K M]
theorem fPu
    (A B : Opens M)
    (f : Qg (I.prod 𝓘(ℝ, ℝ)) J (S × ℝ) A ∞)
    (g : Qg (I.prod 𝓘(ℝ, ℝ)) J (S × ℝ) B ∞)
    (r : ℝ) (hr : 0 < r)
    (hagree : ∀ p : S × ℝ, |p.2| < r → (f p : M) = g p)
    (hsep : ∀ p q : S × ℝ, p.2 ≤ 0 → 0 < q.2 → (f p : M) ≠ g q) :
    ∃ (W : Opens M)
      (D : Qg (I.prod 𝓘(ℝ, ℝ)) J (S × ℝ) W ∞),
      (∀ p : S × ℝ,
        (D p : M) = if p.2 ≤ 0 then (f p : M) else (g p : M)) ∧
      (W : Set M) = (fun p => (f p : M)) '' {p | p.2 ≤ 0} ∪
        (fun p => (g p : M)) '' {p | 0 < p.2} := by
  classical
  let P : S × ℝ → M := fun p => if p.2 ≤ 0 then (f p : M) else (g p : M)
  have hloc (p : S × ℝ) :
      (P =ᶠ[𝓝 p] fun q => (f q : M)) ∨
      (P =ᶠ[𝓝 p] fun q => (g q : M)) := by
    by_cases hp : p.2 < r
    · left
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hp] with q hq
      dsimp [P]
      split_ifs with hn
      · rfl
      · exact (hagree q (by rw [abs_of_pos (lt_of_not_ge hn)]; exact hq)).symm
    · right
      have hp0 : 0 < p.2 := hr.trans_le (le_of_not_gt hp)
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hp0] with q hq
      exact if_neg (not_le_of_gt hq)
  have hinj : Function.Injective P := by
    intro p q hpq
    by_cases hp : p.2 ≤ 0 <;> by_cases hq : q.2 ≤ 0
    · apply f.injective
      apply Subtype.ext
      change (f p : M) = f q
      simpa only [P, if_pos hp, if_pos hq] using hpq
    · exact False.elim (hsep p q hp (lt_of_not_ge hq)
        (by simpa only [P, if_pos hp, if_neg hq] using hpq))
    · exact False.elim (hsep q p hq (lt_of_not_ge hp)
        (by simpa only [P, if_neg hp, if_pos hq] using hpq.symm))
    · apply g.injective
      apply Subtype.ext
      change (g p : M) = g q
      simpa only [P, if_neg hp, if_neg hq] using hpq
  have hlocal : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ P := by
    intro p
    rcases hloc p with h | h
    · exact ((f.isLocalDiffeomorph p).comp J M
        (auM J A (f p))).congr_of_eventuallyEq h
    · exact ((g.isLocalDiffeomorph p).comp J M
        (auM J B (g p))).congr_of_eventuallyEq h
  let W : Opens M := ⟨range P, hlocal.isOpen_range⟩
  let G : S × ℝ → W := fun p => ⟨P p, ⟨p, rfl⟩⟩
  have hG : Qk (I.prod 𝓘(ℝ, ℝ)) J ∞ G := by
    rw [← ContMDiff.subtypeVal_comp_iff W]
    exact hlocal.contMDiff
  have hbij : Function.Bijective G :=
    ⟨fun p q hpq => hinj (congrArg Subtype.val hpq), by
      rintro ⟨x, p, rfl⟩
      exact ⟨p, rfl⟩⟩
  let e := Equiv.ofBijective G hbij
  have yQ : Qk J (I.prod 𝓘(ℝ, ℝ)) ∞ e.symm := by
    intro y
    let x := e.symm y
    have hx : P x = (y : M) := congrArg Subtype.val (e.apply_symm_apply y)
    let L := hlocal x
    have hL : Ja J (I.prod 𝓘(ℝ, ℝ)) ∞ L.localInverse (y : M) := by
      rw [← hx]
      exact L.localInverse_contMDiffAt
    have heq : (fun z : W => e.symm z) =ᶠ[𝓝 y]
        (fun z => L.localInverse (z : M)) := by
      have hn := continuous_subtype_val.continuousAt.eventually
        (L.localInverse.open_source.mem_nhds
          (by rw [← hx]; exact L.localInverse_mem_source))
      filter_upwards [hn] with z hz
      apply hinj
      rw [L.localInverse_right_inv hz]
      exact congrArg Subtype.val (e.apply_symm_apply z)
    exact (hL.comp y contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq heq
  let D : Qg (I.prod 𝓘(ℝ, ℝ)) J (S × ℝ) W ∞ :=
    { e with contMDiff_toFun := hG, contMDiff_invFun := yQ }
  refine ⟨W, D, fun _ => rfl, ?_⟩
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : p.2 ≤ 0
    · exact Or.inl ⟨p, hp, (if_pos hp).symm⟩
    · exact Or.inr ⟨p, lt_of_not_ge hp, (if_neg hp).symm⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact ⟨p, if_pos hp⟩
    · exact ⟨p, if_neg (not_le_of_gt hp)⟩
end Poincare
end
section
open Set Topology
namespace Poincare.Topology
variable {X : Type*} [Qa X] [Qr X]
theorem qBQ
    {U A V : Set X} (hU : IsOpen U) (hcU : IsConnected U)
    (hA : IsOpen A) (hV : IsOpen V) (hVU : V ⊆ U)
    (hc : IsConnected (A ∩ V)) (cW : frontier A ∩ U ⊆ V)
    (hne : (U \ A).Nonempty) : IsConnected (U ∩ A) := by
  let : ConnectedSpace U := isConnected_iff_connectedSpace.mp hcU
  let : Qr U := hU.locallyConnectedSpace
  have hc' : IsConnected ((Subtype.val : U → X) ⁻¹' A ∩
      (Subtype.val : U → X) ⁻¹' V) :=
    hc.preimage_of_isOpenMap Subtype.val_injective hU.isOpenMap_subtype_val
      (by rintro x ⟨_, hx⟩; exact ⟨⟨x, hVU hx⟩, rfl⟩)
  have arA : frontier ((Subtype.val : U → X) ⁻¹' A) ⊆
      (Subtype.val : U → X) ⁻¹' V := by
    intro x hx
    exact cW ⟨continuous_subtype_val.frontier_preimage_subset A hx, x.property⟩
  have hne' : (Subtype.val : U → X) ⁻¹' A ≠ univ := by
    intro h
    obtain ⟨x, hxU, hxA⟩ := hne
    exact hxA (show (⟨x, hxU⟩ : U) ∈ (Subtype.val : U → X) ⁻¹' A from
      h.symm ▸ mem_univ _)
  have h := eSw
    (hA.preimage continuous_subtype_val) (hV.preimage continuous_subtype_val)
    hc' arA hne'
  have heq : (Subtype.val : U → X) '' ((Subtype.val : U → X) ⁻¹' A) = U ∩ A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxU, hxA⟩
      exact ⟨⟨x, hxU⟩, hxA, rfl⟩
  rw [← heq]
  exact h.image _ continuous_subtype_val.continuousOn
theorem z1j
    {U K V : Set X} (hU : IsOpen U) (hcU : IsConnected U)
    (hK : IsClosed K) (hV : IsOpen V) (hVU : V ⊆ U)
    (cW : frontier K ⊆ V)
    (hleft : IsConnected (interior K ∩ V))
    (hright : IsConnected (Kᶜ ∩ V)) :
    IsConnected (U ∩ interior K) ∧ IsConnected (U \ K) ∧
      (U ∩ interior K) ∪ (U \ K) = U \ frontier K ∧
      (∀ x ∈ U ∩ interior K,
        connectedComponentIn (U \ frontier K) x = U ∩ interior K) ∧
      ∀ x ∈ U \ K, connectedComponentIn (U \ frontier K) x = U \ K := by
  have hL : IsConnected (U ∩ interior K) := by
    apply qBQ hU hcU isOpen_interior hV hVU hleft
    · exact fun x hx => cW (frontier_interior_subset hx.1)
    · obtain ⟨x, hxK, hxV⟩ := hright.nonempty
      exact ⟨x, hVU hxV, fun hx => hxK (interior_subset hx)⟩
  have hR : IsConnected (U \ K) := by
    apply qBQ hU hcU hK.isOpen_compl hV hVU hright
    · simpa only [frontier_compl] using
        (inter_subset_left.trans cW : frontier K ∩ U ⊆ V)
    · obtain ⟨x, hxK, hxV⟩ := hleft.nonempty
      exact ⟨x, hVU hxV, fun hx => hx (interior_subset hxK)⟩
  have hcover : (U ∩ interior K) ∪ (U \ K) = U \ frontier K := by
    rw [hK.frontier_eq]
    ext x
    simp only [mem_union, mem_inter_iff, mem_sdiff]
    tauto
  have hdis : Disjoint (U ∩ interior K) (U \ K) :=
    disjoint_left.mpr fun _ hx hy => hy.2 (interior_subset hx.2)
  refine ⟨hL, hR, hcover, ?_, ?_⟩
  · intro x hx
    rw [← hcover]
    exact qnp (hU.inter isOpen_interior)
      (hU.inter hK.isOpen_compl) hdis hL.isPreconnected hx
  · intro x hx
    rw [← hcover, union_comm]
    exact qnp (hU.inter hK.isOpen_compl)
      (hU.inter isOpen_interior) hdis.symm hR.isPreconnected hx
end Poincare.Topology
end
section
open Set
open scoped Manifold ContDiff
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem qnr
    {Y : Type*} [Qa Y]
    [Qh E3 Y] [Qu (𝓡 3) ∞ Y]
    (c : Qe (S2 × ℝ) Y)
    (hc : Qj CylModel (𝓡 3) ∞ c c.source)
    (hci : Qj (𝓡 3) CylModel ∞ c.symm c.target)
    (hsource : ∀ q : S2, (q, (0 : ℝ)) ∈ c.source) :
    _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (fun q : S2 => c (q, 0)) :=
  c.jea hc hci
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) 0 hsource
end Poincare
end
section
open Set
open scoped ContDiff Manifold NNReal
namespace Poincare
theorem qBK
    {n : ℕ} {a : Qc ℝ (Fin n)} (ha : ‖a‖ < 1) :
    ∃ (r : ℝ) (F : Qg (𝓡 n) (𝓡 n)
        (Qc ℝ (Fin n)) (Qc ℝ (Fin n)) ∞),
      0 < r ∧ r < 1 ∧ F 0 = a ∧ ∀ x, r ≤ ‖x‖ → F x = x := by
  let r₁ := (‖a‖ + 1) / 2
  let r₂ := (r₁ + 1) / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  have z06 : ‖a‖ < r₁ := by dsimp [r₁]; linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂ : r₂ < 1 := by dsimp [r₁, r₂]; linarith
  let b : ContDiffBump (0 : Qc ℝ (Fin n)) := ⟨r₁, r₂, hr₁, hr₁₂⟩
  have hb : Qf ℝ ∞ (b : Qc ℝ (Fin n) → ℝ) := b.contDiff
  obtain ⟨B, hB⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * B * ‖a‖ + 1)
  have aF8 : 0 < (N : ℝ) := by nlinarith [norm_nonneg a]
  have bg0 : (N : ℝ) ≠ 0 := ne_of_gt aF8
  let v := (N : ℝ)⁻¹ • a
  let f : Qc ℝ (Fin n) → Qc ℝ (Fin n) := fun x => x + b x • v
  have hf : Qf ℝ ∞ f := contDiff_id.add (b.contDiff.smul contDiff_const)
  have hv : B * ‖v‖ ≤ 1 / 2 := by
    rw [show ‖v‖ = ‖a‖ / N by simp [v, norm_smul, div_eq_mul_inv, mul_comm]]
    rw [← mul_div_assoc, div_le_iff₀ aF8]
    linarith
  have lZ (x : Qc ℝ (Fin n)) :
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ (Qc ℝ (Fin n))‖ ≤
        (1 / 2 : ℝ≥0) := by
    have hd := (hasFDerivAt_id x).add
      ((hb.differentiable (by simp) x).hasFDerivAt.smul_const v)
    change Qn f
      (ContinuousLinearMap.id ℝ (Qc ℝ (Fin n)) +
        (fderiv ℝ (b : Qc ℝ (Fin n) → ℝ) x).smulRight v) x at hd
    rw [hd.fderiv, add_sub_cancel_left, ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg v)).trans hv
  obtain ⟨e, he, hs, hi⟩ :=
    Analysis.Calculus.guL hf
      (by norm_num : (1 / 2 : ℝ≥0) < 1) lZ
  let d : Qg (𝓡 n) (𝓡 n)
      (Qc ℝ (Fin n)) (Qc ℝ (Fin n)) ∞ :=
    ⟨e.toEquiv, hs.contMDiff, hi.contMDiff⟩
  have hd (x : Qc ℝ (Fin n)) : d x = x + b x • v := congrFun he x
  let D : ℕ → Qg (𝓡 n) (𝓡 n)
      (Qc ℝ (Fin n)) (Qc ℝ (Fin n)) ∞ :=
    Nat.rec (Diffeomorph.refl _ _ _) (fun _ F => F.trans d)
  have hstep (k : ℕ) (hk : k ≤ N) : D k 0 = ((k : ℝ) / N) • a := by
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have hkN : k ≤ N := (Nat.le_succ k).trans hk
      have hnorm : ‖((k : ℝ) / N) • a‖ ≤ ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg a)
          ((div_le_one aF8).mpr (by exact_mod_cast hkN))
      have hb : b (((k : ℝ) / N) • a) = 1 :=
        b.one_of_mem_closedBall (by
          simpa [Metric.mem_closedBall, dist_zero_right] using (hnorm.trans z06.le))
      change d (D k 0) = _
      rw [ih hkN, hd, hb, one_smul]
      change ((k : ℝ) / N) • a + (N : ℝ)⁻¹ • a = _
      rw [← add_smul]
      congr 1
      push_cast
      field_simp
  have hfix (k : ℕ) (x : Qc ℝ (Fin n)) (hx : r₂ ≤ ‖x‖) : D k x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change d (D k x) = x
      rw [ih, hd, b.zero_of_le_dist (by simpa [dist_zero_right] using hx), zero_smul, add_zero]
  refine ⟨r₂, D N, hr₁.trans hr₁₂, hr₂, ?_, hfix N⟩
  simpa [bg0] using hstep N le_rfl
end Poincare
end
section
open Set TopologicalSpace
namespace Poincare.Topology
theorem lE1
    {S M : Type*} [Qa S] [ConnectedSpace S] [Qa M]
    (U : Opens M) (F : (S × ℝ) ≃ₜ U) {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hcA : IsPreconnected A)
    (hdis : Disjoint A B)
    (hcover : A ∪ B = (U : Set M) \ range (fun q : S => (F (q, 0) : M)))
    {p₀ : S × ℝ} (hp₀ : p₀.2 < 0) (aqD : (F p₀ : M) ∈ A) :
    (∀ p : S × ℝ, (F p : M) ∈ A ↔ p.2 < 0) ∧
      ∀ p : S × ℝ, (F p : M) ∈ B ↔ 0 < p.2 := by
  let f : S × ℝ → M := fun p => F p
  have hf : Qi f := continuous_subtype_val.comp F.continuous
  have hfinj : Function.Injective f := Subtype.val_injective.comp F.injective
  have hfopen : IsOpenMap f := U.isOpen.isOpenMap_subtype_val.comp F.isOpenMap
  have hAU : A ⊆ range f := by
    intro x hx
    have hxU : x ∈ U := (hcover.le (Or.inl hx)).1
    obtain ⟨p, hp⟩ := F.surjective ⟨x, hxU⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  have hzero (p : S × ℝ) : f p ∈ range (fun q : S => (F (q, 0) : M)) ↔ p.2 = 0 := by
    constructor
    · rintro ⟨q, hq⟩
      exact (congrArg Prod.snd (hfinj hq)).symm
    · intro hp
      exact ⟨p.1, congrArg f (Prod.ext rfl hp.symm)⟩
  have hmem (p : S × ℝ) : (f p ∈ A ∨ f p ∈ B) ↔ p.2 ≠ 0 := by
    change f p ∈ A ∪ B ↔ _
    rw [hcover, mem_sdiff, hzero]
    exact and_iff_right (F p).property
  let L : Set (S × ℝ) := {p | p.2 < 0}
  let R : Set (S × ℝ) := {p | 0 < p.2}
  have hL : IsOpen L := isOpen_lt continuous_snd continuous_const
  have hR : IsOpen R := isOpen_lt continuous_const continuous_snd
  have hLR : Disjoint L R := disjoint_left.mpr fun p hl hr =>
    lt_asymm (show p.2 < 0 from hl) (show 0 < p.2 from hr)
  have hcL : IsPreconnected L := by
    have heq : L = (univ : Set S) ×ˢ Iio (0 : ℝ) := by ext p; simp [L]
    rw [heq]
    exact isPreconnected_univ.prod isPreconnected_Iio
  have fe2 : f ⁻¹' A ⊆ L ∪ R := by
    intro p hp
    exact lt_or_gt_of_ne ((hmem p).mp (Or.inl hp))
  have cqG : L ⊆ f ⁻¹' A ∪ f ⁻¹' B := by
    intro p hp
    exact (hmem p).mpr (ne_of_lt hp)
  have hAL : f ⁻¹' A ⊆ L := by
    rcases (hcA.preimage_of_isOpenMap hfinj hfopen hAU).subset_or_subset
        hL hR hLR fe2 with h | h
    · exact h
    · exact (lt_asymm hp₀ (h aqD)).elim
  have hLA : L ⊆ f ⁻¹' A := by
    rcases hcL.subset_or_subset (hA.preimage hf) (hB.preimage hf)
        (hdis.preimage f) cqG with h | h
    · exact h
    · exact (disjoint_left.mp hdis aqD (h hp₀)).elim
  have hleft (p : S × ℝ) : f p ∈ A ↔ p.2 < 0 := ⟨fun hp => hAL hp, fun hp => hLA hp⟩
  refine ⟨hleft, fun p => ?_⟩
  constructor
  · intro hp
    have hn := (hmem p).mp (Or.inr hp)
    rcases lt_or_gt_of_ne hn with h | h
    · exact (disjoint_left.mp hdis ((hleft p).mpr h) hp).elim
    · exact h
  · intro hp
    exact ((hmem p).mpr hp.ne').resolve_left fun ha => lt_asymm ((hleft p).mp ha) hp
end Poincare.Topology
end
section
noncomputable section
open Set
open scoped ContDiff Manifold
namespace Poincare.Manifold
theorem j5E
    {f : ℝ → ℝ} (hf : Qi f) (hderiv : ∀ t, 0 < deriv f t)
    (hbound : ∃ C : ℝ, ∀ t, |f t - t| ≤ C) : Function.Bijective f := by
  refine ⟨(strictMono_of_deriv_pos hderiv).injective, ?_⟩
  obtain ⟨C, hC⟩ := hbound
  have bdI : 0 ≤ C := (abs_nonneg (f 0 - 0)).trans (hC 0)
  intro y
  have hlo := (abs_le.mp (hC (y - C))).2
  have hhi := (abs_le.mp (hC (y + C))).1
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc
    (show y - C ≤ y + C by linarith) hf.continuousOn
    (show y ∈ Icc (f (y - C)) (f (y + C)) from ⟨by linarith, by linarith⟩)
  exact ⟨t, ht⟩
variable {P : Type*} [Qb P] [Qd ℝ P] [Jf P]
theorem iGZ
    {f : P × ℝ → ℝ} (hf : Qf ℝ ∞ f)
    (hbij : ∀ p, Function.Bijective (fun t => f (p, t)))
    (hderiv : ∀ p t, deriv (fun s => f (p, s)) t ≠ 0) :
    ∃ g : P × ℝ → ℝ, Qf ℝ ∞ g ∧
      (∀ p t, f (p, g (p, t)) = t) ∧
      ∀ p t, g (p, f (p, t)) = t := by
  classical
  let e (p : P) : ℝ ≃ ℝ := Equiv.ofBijective (fun t => f (p, t)) (hbij p)
  let g : P × ℝ → ℝ := fun q => (e q.1).symm q.2
  have hfg (p : P) (t : ℝ) : f (p, g (p, t)) = t := (e p).apply_symm_apply t
  have hgf (p : P) (t : ℝ) : g (p, f (p, t)) = t := (e p).symm_apply_apply t
  refine ⟨g, ?_, hfg, hgf⟩
  let F : (P × ℝ) × ℝ → ℝ := fun z => f (z.1.1, z.2) - z.1.2
  have hF : Qf ℝ ∞ F :=
    (hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)
  have hfp (p : P) : Qf ℝ ∞ (fun t => f (p, t)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  apply Poincare.Analysis.qBJ hF isOpen_univ
    (τ := g) (d := fun q => deriv (fun t => f (q.1, t)) (g q)) (c := 0)
    (fun _ => mem_univ _) (fun q => by simp only [F, hfg, sub_self])
  · intro q
    exact ((hfp q.1).differentiable (by simp) (g q)).hasDerivAt.sub_const q.2
  · intro q
    exact hderiv q.1 (g q)
  · intro q t _ ht
    apply (hbij q.1).injective
    exact (sub_eq_zero.mp ht).trans (hfg q.1 q.2).symm
def mxX
    (f : P × ℝ → ℝ) (hf : Qf ℝ ∞ f)
    (hbij : ∀ p, Function.Bijective (fun t => f (p, t)))
    (hderiv : ∀ p t, deriv (fun s => f (p, s)) t ≠ 0) :
    Qg 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) (P × ℝ) (P × ℝ) ∞ := by
  classical
  let g := Classical.choose (iGZ hf hbij hderiv)
  have hg := Classical.choose_spec (iGZ hf hbij hderiv)
  exact {
    toEquiv := {
      toFun := fun z => (z.1, f z)
      invFun := fun z => (z.1, g z)
      left_inv := fun z => Prod.ext rfl (hg.2.2 z.1 z.2)
      right_inv := fun z => Prod.ext rfl (hg.2.1 z.1 z.2) }
    contMDiff_toFun := (contDiff_fst.prodMk hf).contMDiff
    contMDiff_invFun := (contDiff_fst.prodMk hg.1).contMDiff }
@[simp]
theorem afwe
    (f : P × ℝ → ℝ) (hf : Qf ℝ ∞ f)
    (hbij : ∀ p, Function.Bijective (fun t => f (p, t)))
    (hderiv : ∀ p t, deriv (fun s => f (p, s)) t ≠ 0) (z : P × ℝ) :
    mxX f hf hbij hderiv z = (z.1, f z) := rfl
@[simp]
theorem afwf
    (f : P × ℝ → ℝ) (hf : Qf ℝ ∞ f)
    (hbij : ∀ p, Function.Bijective (fun t => f (p, t)))
    (hderiv : ∀ p t, deriv (fun s => f (p, s)) t ≠ 0) (z : P × ℝ) :
    ((mxX f hf hbij hderiv).symm z).1 = z.1 := rfl
def z05
    (f : P × ℝ → ℝ) (hf : Qf ℝ ∞ f)
    (hderiv : ∀ p t, 0 < deriv (fun s => f (p, s)) t)
    (hbound : ∀ p, ∃ C : ℝ, ∀ t, |f (p, t) - t| ≤ C) :
    Qg 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) (P × ℝ) (P × ℝ) ∞ :=
  mxX f hf
    (fun p => j5E
      (hf.comp (contDiff_const.prodMk contDiff_id)).continuous (hderiv p) (hbound p))
    (fun p t => (hderiv p t).ne')
@[simp]
theorem afwg
    (f : P × ℝ → ℝ) (hf : Qf ℝ ∞ f)
    (hderiv : ∀ p t, 0 < deriv (fun s => f (p, s)) t)
    (hbound : ∀ p, ∃ C : ℝ, ∀ t, |f (p, t) - t| ≤ C) (z : P × ℝ) :
    z05 f hf hderiv hbound z = (z.1, f z) := rfl
end Poincare.Manifold
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "S2" => Metric.sphere (0 : E3) 1
theorem z3s
    (H : Qg (𝓡 3) (𝓡 3) a4O a4O ∞)
    {r : ℝ} (hr : 0 < r)
    (hfix : ∀ x : a4O, ‖(x : E3)‖ < r → H x = x) :
    ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ x : a4O, F x = (H x : E3)) ∧
      ∀ x : E3, ‖x‖ < r → F x = x := by
  classical
  let extend (G : a4O → a4O) (x : E3) : E3 :=
    if hx : x = 0 then 0 else G ⟨x, hx⟩
  have extend_coe (G : a4O → a4O)
      (x : a4O) : extend G x = (G x : E3) := by
    dsimp [extend]
    rw [dif_neg (show (x : E3) ≠ 0 from x.property)]
  have extend_zero (G : a4O → a4O) : extend G 0 = 0 := by
    simp [extend]
  have qCE (G : a4O → a4O)
      (hG : ∀ x : a4O, ‖(x : E3)‖ < r → G x = x)
      (x : E3) (hx : ‖x‖ < r) : extend G x = x := by
    by_cases hzero : x = 0
    · rw [hzero, extend_zero]
    · exact (extend_coe G ⟨x, hzero⟩).trans (congrArg Subtype.val (hG ⟨x, hzero⟩ hx))
  have qCF (G : Qg (𝓡 3) (𝓡 3)
      a4O a4O ∞)
      (hG : ∀ x : a4O, ‖(x : E3)‖ < r → G x = x) :
      Qk (𝓡 3) (𝓡 3) ∞ (extend G) := by
    intro x
    by_cases hx : x = 0
    · subst x
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [Metric.ball_mem_nhds (0 : E3) hr] with y hy
      exact qCE G hG y (by simpa using hy)
    · apply (contMDiffAt_subtype_iff (U := a4O) (x := ⟨x, hx⟩)).mp
      have heq : (fun y : a4O => extend G y) =
          (fun y : a4O => (G y : E3)) := funext (extend_coe G)
      rw [heq]
      exact (contMDiff_subtype_val.comp G.contMDiff).contMDiffAt
  have j9i (x : a4O) (hx : ‖(x : E3)‖ < r) : H.symm x = x := by
    apply H.injective
    change H (H.symm x) = H x
    rw [H.apply_symm_apply, hfix x hx]
  have hinv (G : Qg (𝓡 3) (𝓡 3)
      a4O a4O ∞) (x : E3) :
      extend G.symm (extend G x) = x := by
    by_cases hx : x = 0
    · rw [hx, extend_zero, extend_zero]
    · rw [extend_coe G ⟨x, hx⟩, extend_coe G.symm (G ⟨x, hx⟩), G.symm_apply_apply]
  let F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞ := {
    toFun := extend H
    invFun := extend H.symm
    left_inv := hinv H
    right_inv := hinv H.symm
    contMDiff_toFun := qCF H hfix
    contMDiff_invFun := qCF H.symm j9i }
  exact ⟨F, extend_coe H, qCE H hfix⟩
theorem z3t
    (K : Qg CylModel CylModel (S2 × ℝ) (S2 × ℝ) ∞)
    (R : ℝ) (hfix : ∀ p : S2 × ℝ, p.2 < -R → K p = p) :
    ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ p : S2 × ℝ, F (Real.exp p.2 • (p.1 : E3)) =
        Real.exp (K p).2 • ((K p).1 : E3)) ∧
      ∀ x : E3, ‖x‖ < Real.exp (-R) → F x = x := by
  let J := bBi
  let H := (J.symm.trans K).trans J
  have hH (x : a4O) (hx : ‖(x : E3)‖ < Real.exp (-R)) : H x = x := by
    have hp : (J.symm x).2 < -R := by
      have hnorm : ‖(x : E3)‖ = Real.exp (J.symm x).2 := by
        calc
          ‖(x : E3)‖ = ‖(J (J.symm x) : E3)‖ := by rw [J.apply_symm_apply]
          _ = Real.exp (J.symm x).2 := by
            rw [j85, norm_smul]
            simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [hnorm] at hx
      exact Real.exp_lt_exp.mp hx
    change J (K (J.symm x)) = x
    rw [hfix _ hp, J.apply_symm_apply]
  obtain ⟨F, hF, hzero⟩ := z3s
    H (Real.exp_pos (-R)) hH
  refine ⟨F, ?_, hzero⟩
  intro p
  have hp := hF (J p)
  change F (Real.exp p.2 • (p.1 : E3)) = (J (K (J.symm (J p))) : E3) at hp
  rw [J.symm_apply_apply] at hp
  exact hp
theorem z3u
    (F : E3 ≃ₜ E3) (hzero : F 0 = 0)
    (aaW : ∀ q : S2, F q = (q : E3)) :
    F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
  have hball (G : E3 ≃ₜ E3) (hz : G 0 = 0)
      (hS : ∀ q : S2, G q = (q : E3)) :
      G '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
    have hc : IsPreconnected (G '' Metric.ball 0 1) :=
      Metric.isPreconnected_ball.image G G.continuous.continuousOn
    apply hc.subset_left_of_subset_union Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl
      (disjoint_left.mpr fun _ hx hy => hy (Metric.ball_subset_closedBall hx))
    · rintro _ ⟨x, hx, rfl⟩
      have hne : ‖G x‖ ≠ 1 := by
        intro heq
        have hmem : G x ∈ Metric.sphere (0 : E3) 1 := by simpa using heq
        have hfix := hS ⟨G x, hmem⟩
        have hxx : G x = x := G.injective hfix
        have hx' : ‖x‖ < 1 := by simpa using hx
        rw [hxx] at heq
        exact hx'.ne heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (by simpa using hlt)
      · exact Or.inr (by simpa using hgt)
    · exact ⟨0, ⟨0, Metric.mem_ball_self (by norm_num), hz⟩,
        Metric.mem_ball_self (by norm_num)⟩
  have hclosed (G : E3 ≃ₜ E3) (hz : G 0 = 0)
      (hS : ∀ q : S2, G q = (q : E3)) :
      G '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1 := by
    rw [← closure_ball (0 : E3) one_ne_zero, G.image_closure]
    exact closure_mono (hball G hz hS)
  apply Subset.antisymm (hclosed F hzero aaW)
  intro x hx
  have hzi : F.symm 0 = 0 := F.injective (by rw [F.apply_symm_apply, hzero])
  have hsi (q : S2) : F.symm q = (q : E3) :=
    F.injective (by rw [F.apply_symm_apply, aaW q])
  exact ⟨F.symm x, hclosed F.symm hzi hsi (mem_image_of_mem F.symm hx),
    F.apply_symm_apply x⟩
theorem z1h
    (K : Qg CylModel CylModel (S2 × ℝ) (S2 × ℝ) ∞)
    (R : ℝ) (hfix : ∀ p : S2 × ℝ, p.2 < -R → K p = p)
    (hzero : ∀ q : S2, K (q, 0) = (q, 0)) :
    ∃ F : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' Metric.closedBall 0 1 = Metric.closedBall 0 1 ∧
      (∀ p : S2 × ℝ, F (Real.exp p.2 • (p.1 : E3)) =
        Real.exp (K p).2 • ((K p).1 : E3)) ∧
      ∀ x : E3, ‖x‖ < Real.exp (-R) → F x = x := by
  obtain ⟨F, hF, cQ⟩ := z3t K R hfix
  have hF0 : F 0 = 0 := cQ 0 (by simpa using Real.exp_pos (-R))
  have hFS (q : S2) : F q = (q : E3) := by
    simpa [hzero q] using hF (q, 0)
  exact ⟨F, z3u F.toHomeomorph hF0 hFS, hF, cQ⟩
end Poincare
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff
namespace Manifold
variable {E E' : Type*} [Qb E] [Qd ℝ E]
  [Qb E'] [Qd ℝ E']
  {M N : Type*} [Qa M] [Qh E M]
  [Qa N] [Qh E' N]
  {n : ℕ∞ω} {f : M → N}
theorem IsImmersionAtOfComplement.nmV
    {x : M} (h : IsImmersionAtOfComplement ℝ 𝓘(ℝ, E) 𝓘(ℝ, E') n f x)
    (hf : IsEmbedding f) :
    ∃ e : Qe N (E × ℝ), f x ∈ e.source ∧ e (f x) = 0 ∧
      ∀ y ∈ e.source, y ∈ range f ↔ (e y).2 = 0 := by
  obtain ⟨V, hV, hxV, _, sO⟩ := h.rOD hf
  let e0 := h.codChart.transHomeomorph
    (h.equiv.symm.toHomeomorph.trans (Homeomorph.subRight (h.domChart x, (0 : ℝ))))
  let e := e0.restrOpen V hV
  refine ⟨e, ⟨h.mem_codChart_source, hxV⟩, ?_, ?_⟩
  · change h.equiv.symm (h.codChart (f x)) - (h.domChart x, (0 : ℝ)) = 0
    rw [h.kwf h.mem_domChart_source, h.equiv.symm_apply_apply, sub_self]
  · intro y hy
    change y ∈ range f ↔ (h.equiv.symm (h.codChart y)).2 - (0 : ℝ) = 0
    simpa only [sub_zero] using sO y hy.2
theorem IsSmoothEmbedding.nmV
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hf : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E') n f)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E + 1) (x : M) :
    ∃ e : Qe N (E × ℝ), f x ∈ e.source ∧ e (f x) = 0 ∧
      ∀ y ∈ e.source, y ∈ range f ↔ (e y).2 = 0 := by
  obtain ⟨F, instF, ac6o, h⟩ := hf.isImmersion.isImmersionAt x
  let := instF
  let := ac6o
  let : FiniteDimensional ℝ (E × F) := h.equiv.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ E F) (by
      intro a b hab
      exact congrArg Prod.snd hab)
  have hsum := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, hdim] at hsum
  let eF : F ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_self]
    omega)
  exact (h.trans_F eF).nmV hf.isEmbedding
end Manifold
end
end
section
open Set Topology
open scoped Manifold ContDiff
noncomputable section
namespace Manifold
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F : Type*} [Qb E] [Qd 𝕜 E]
  [Qb E'] [Qd 𝕜 E']
  [Qb F] [Qd 𝕜 F]
  {M N : Type*} [Qa M] [Qh E M]
  [Qa N] [Qh E' N]
  {n : ℕ∞ω} {f : M → N} {x : M}
theorem IsImmersionAtOfComplement.ac6p [Nontrivial F]
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n f x)
    (hf : IsEmbedding f) : f x ∉ interior (range f) := by
  let : PerfectSpace F := perfectSpace_of_module 𝕜 F
  intro hx
  obtain ⟨V, hV, hxV, hVs, sO⟩ := h.rOD hf
  let U := V ∩ interior (range f)
  have hU : IsOpen U := hV.inter isOpen_interior
  have hUs : U ⊆ h.codChart.source := fun _ hy => hVs hy.1
  have hopen : IsOpen (Prod.snd '' (h.equiv.symm '' (h.codChart '' U))) :=
    isOpenMap_snd _ (h.equiv.symm.toHomeomorph.isOpenMap _
      (h.codChart.isOpen_image_of_subset_source hU hUs))
  have af9 : Prod.snd '' (h.equiv.symm '' (h.codChart '' U)) = ({0} : Set F) := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    constructor
    · exact ⟨h.equiv.symm (h.codChart (f x)),
        ⟨h.codChart (f x), ⟨f x, ⟨hxV, hx⟩, rfl⟩, rfl⟩,
        (sO (f x) hxV).mp (mem_range_self x)⟩
    · rintro z ⟨p, ⟨q, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact (sO y hy.1).mp (interior_subset hy.2)
  rw [af9] at hopen
  exact not_isOpen_singleton (0 : F) hopen
theorem IsSmoothEmbedding.ac6q
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n f)
    (hdim : Module.finrank 𝕜 E < Module.finrank 𝕜 E') :
    interior (range f) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨x, rfl⟩ := interior_subset hy
  obtain ⟨F, instF, ac6r, h⟩ := hf.isImmersion.isImmersionAt x
  let := instF
  let := ac6r
  let : FiniteDimensional 𝕜 (E × F) :=
    h.equiv.symm.toLinearEquiv.finiteDimensional
  let : FiniteDimensional 𝕜 F :=
    FiniteDimensional.of_injective (LinearMap.inr 𝕜 E F) (by
      intro a b hab
      exact congrArg Prod.snd hab)
  have hsum := h.equiv.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at hsum
  have : Nontrivial F := (Module.finrank_pos_iff (R := 𝕜)).mp (by omega)
  exact h.ac6p hf.isEmbedding hy
theorem IsSmoothEmbedding.ac5N
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
    (hf : IsSmoothEmbedding 𝓘(𝕜, E) 𝓘(𝕜, E') n f)
    (hdim : Module.finrank 𝕜 E < Module.finrank 𝕜 E') :
    Dense (range f)ᶜ :=
  interior_eq_empty_iff_dense_compl.mp (hf.ac6q hdim)
end Manifold
end
end
section
namespace AddMonoidHom
theorem ac6s
    {D A T : Type*} [AddCommGroup D] [AddCommGroup A] [AddCommGroup T]
    (f : D →+ A) (p q : A →+ ℤ) (δ : A →+ T)
    (hpair : Function.Bijective (fun a => (p a, q a)))
    (hp : Function.Bijective (p.comp f)) (hq : Function.Bijective (q.comp f))
    (hδ : δ.comp f = 0) (a : A) (ha : Even (p a) ↔ Even (q a)) :
    Even (δ a) := by
  obtain ⟨d, hd⟩ := hp.2 (p a)
  change p (f d) = p a at hd
  have hfd : Even (p (f d)) ↔ Even (q (f d)) :=
    ((AddEquiv.ofBijective (p.comp f) hp).ekB d).trans
      ((AddEquiv.ofBijective (q.comp f) hq).ekB d).symm
  rw [hd] at hfd
  obtain ⟨m, hm⟩ := Int.even_sub.mpr (ha.symm.trans hfd)
  obtain ⟨b, hb⟩ := hpair.2 (0, m)
  have hpb : p b = 0 := congrArg Prod.fst hb
  have hqb : q b = m := congrArg Prod.snd hb
  have hab : a - f d = b + b := by
    apply hpair.1
    apply Prod.ext
    · simp only [map_sub, map_add, hd, hpb, sub_self, add_zero]
    · simpa only [map_sub, map_add, hqb] using hm
  have hδfd : δ (f d) = 0 := by
    change (δ.comp f) d = 0
    rw [hδ]
    rfl
  refine ⟨δ b, ?_⟩
  have h := congrArg δ hab
  simpa only [map_sub, map_add, hδfd, sub_zero] using h
end AddMonoidHom
end
section
open Function Set Topology
namespace Poincare.Topology
variable {E X : Type*} [Qa E] [Qa X] {p : E → X}
theorem pcK [Qw E]
    [LocallyPathConnectedSpace E] (hp : IsCoveringMap p)
    (e₀ e₁ : E) (he : p e₀ = p e₁) :
    ∃ d : E ≃ₜ E, p ∘ d = p ∧ d e₀ = e₁ := by
  obtain ⟨F, ⟨hF₀, hF⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₀ e₁ he.symm
  obtain ⟨G, ⟨hG₁, hG⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₁ e₀ he
  have hGF : G ∘ F = id := hp.eq_of_comp_eq
    (G.continuous.comp F.continuous) continuous_id
    (by ext e; exact (congr_fun hG (F e)).trans (congr_fun hF e))
    e₀ (by change G (F e₀) = e₀; rw [hF₀, hG₁])
  have hFG : F ∘ G = id := hp.eq_of_comp_eq
    (F.continuous.comp G.continuous) continuous_id
    (by ext e; exact (congr_fun hF (G e)).trans (congr_fun hG e))
    e₁ (by change F (G e₁) = e₁; rw [hG₁, hF₀])
  let d : E ≃ₜ E :=
    { toFun := F
      invFun := G
      left_inv := congr_fun hGF
      right_inv := congr_fun hFG
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  exact ⟨d, hF, hF₀⟩
def rV8 (p : E → X) : Subgroup (E ≃ₜ E) where
  carrier := {d | p ∘ d = p}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    ext e
    exact (congr_fun ha (b e)).trans (congr_fun hb e)
  inv_mem' := by
    intro a ha
    ext e
    simpa only [comp_apply, Homeomorph.inv_apply, Homeomorph.apply_symm_apply] using
      (congr_fun ha (a.symm e)).symm
instance afC5 : MulAction (rV8 p) E where
  smul d e := d.1 e
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
instance afC6 :
    ContinuousConstSMul (rV8 p) E where
  continuous_const_smul d := d.1.continuous
end Poincare.Topology
end
section
open Set Metric Topology
theorem Homeomorph.rQK
    {W E : Type*} [Qa W] [PseudoMetricSpace E]
    (dQ : W ≃ₜ E) (aFo : ¬ Bornology.IsBounded (univ : Set E))
    {s : Set W} (hs : Qm sᶜ) : ¬ Bornology.IsBounded (dQ '' s) := by
  intro hbounded
  apply aFo
  apply (hbounded.union (hs.image dQ.continuous).isBounded).subset
  intro z _
  by_cases hz : dQ.symm z ∈ s
  · exact Or.inl ⟨dQ.symm z, hz, dQ.apply_symm_apply z⟩
  · exact Or.inr ⟨dQ.symm z, hz, dQ.apply_symm_apply z⟩
theorem IsPreconnected.adck
    {X : Type*} [PseudoMetricSpace X] {T : Set X} (hT : IsPreconnected T)
    (aFo : ¬ Bornology.IsBounded T) {z : X} {R : ℝ}
    (kO : Disjoint T (sphere z R)) : T ⊆ (closedBall z R)ᶜ := by
  have hdisjoint : Disjoint (ball z R) (closedBall z R)ᶜ :=
    disjoint_left.mpr fun _ hx hy => hy (ball_subset_closedBall hx)
  have hcover : T ⊆ ball z R ∪ (closedBall z R)ᶜ := by
    intro x hx
    rcases lt_trichotomy (dist x z) R with h | h | h
    · exact Or.inl h
    · exact (disjoint_left.mp kO hx h).elim
    · exact Or.inr (not_le.mpr h)
  rcases hT.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
    hdisjoint hcover with lU | abY
  · exact (aFo (isBounded_ball.subset lU)).elim
  · exact abY
namespace OpenPartialHomeomorph
variable {K W : Type*} [Qa K] [Qa W]
section Escape
variable [ConnectedSpace K] {E : Type*}
  [Qb E] [Qd ℝ E] [Nontrivial E] [Jc E]
  (dQ : W ≃ₜ E) (e : Qe (K × ℝ) W) {a b d : ℝ}
  (hsource : e.source = univ ×ˢ Ioo a b)
  (hcompact : ∀ d ∈ Ioo a b, Qm (e.aJZ b d)ᶜ)
include dQ hsource hcompact
theorem adcl (hd : d ∈ Ioo a b) (R : ℝ) :
    ∃ u ∈ Ioo d b, ∀ x ∈ e.aJZ b u, R < ‖dQ x‖ := by
  obtain ⟨L, hRL, hL⟩ := ((hcompact d hd).image dQ.continuous).isBounded
    |>.subset_ball_lt (max R 0) (0 : E)
  let Q : Set W := dQ.symm '' sphere (0 : E) L
  have hQ : Qm Q := (isCompact_sphere (0 : E) L).image dQ.symm.continuous
  have ecO : Q ⊆ e.aJZ b d := by
    rintro x ⟨z, hz, rfl⟩
    by_contra hx
    have aYy : z ∈ ball (0 : E) L :=
      hL ⟨dQ.symm z, hx, dQ.apply_symm_apply z⟩
    exact (show ‖z‖ < L by simpa only [mem_ball, dist_zero_right] using aYy).ne
      (show ‖z‖ = L by simpa only [mem_sphere, dist_zero_right] using hz)
  obtain ⟨u, hu, ju⟩ := e.adb8 hsource hQ
    (ecO.trans (e.g06 hsource hd.1)) hd
  have gpF : u ∈ Ioo a b := ⟨hd.1.trans hu.1, hu.2⟩
  have kO : Disjoint (dQ '' e.aJZ b u) (sphere (0 : E) L) := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ hz
    have hxQ : x ∈ Q := ⟨dQ x, hz, dQ.symm_apply_apply x⟩
    exact (ju x hxQ).not_gt ((e.ggm hsource gpF.1 x).mp hx).2.1
  have hconnected : IsConnected (dQ '' e.aJZ b u) :=
    (e.npp hsource gpF).image dQ dQ.continuous.continuousOn
  have aFo : ¬ Bornology.IsBounded (dQ '' e.aJZ b u) :=
    dQ.rQK (NormedSpace.unbounded_univ ℝ E)
      (hcompact u gpF)
  have abY := hconnected.isPreconnected.adck
    aFo kO
  refine ⟨u, hu, fun x hx => ?_⟩
  have hLx : L < ‖dQ x‖ := by
    simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using
      abY ⟨x, hx, rfl⟩
  exact ((le_max_left _ _).trans_lt hRL).trans hLx
theorem adcm
    {Q : Set W} (hQ : Qm Q) (hd : d ∈ Ioo a b) :
    ∃ u ∈ Ioo d b, Disjoint Q (e.aJZ b u) := by
  obtain ⟨R, hR⟩ := (hQ.image dQ.continuous).isBounded.exists_norm_le
  obtain ⟨u, hu, alQ⟩ := e.adcl
    dQ hsource hcompact hd R
  refine ⟨u, hu, disjoint_left.mpr ?_⟩
  intro x hxQ eWa
  exact (alQ x eWa).not_ge (hR (dQ x) ⟨x, hxQ, rfl⟩)
end Escape
section Frontier
variable [CompactSpace K] [T2Space W] [WeaklyLocallyCompactSpace W]
  (e : Qe (K × ℝ) W) {a b d : ℝ}
  (hsource : e.source = univ ×ˢ Ioo a b)
  (alQ : ∀ Q : Set W, Qm Q → ∀ d ∈ Ioo a b,
    ∃ u ∈ Ioo d b, Disjoint Q (e.aJZ b u))
include hsource alQ
theorem adcn (hd : d ∈ Ioo a b) :
    closure (e.aJZ b d) ⊆ e.target := by
  intro x hx
  obtain ⟨Q, hQ, hxQ⟩ := exists_compact_mem_nhds x
  have aga : x ∈ interior Q := mem_interior_iff_mem_nhds.mpr hxQ
  obtain ⟨u, hu, hdisjoint⟩ := alQ Q hQ d hd
  have aIB : Disjoint (closure (e.aJZ b u)) (interior Q) :=
    (hdisjoint.symm.mono_right interior_subset).closure_left isOpen_interior
  have hcover : closure (e.aJZ b d) ⊆
      e.kwV d u ∪ closure (e.aJZ b u) := by
    have h := closure_mono (e.adb7 b d u)
    rw [closure_union, (e.adcc hsource hd.1 hu.2).isClosed.closure_eq] at h
    exact h
  rcases hcover hx with abC | htail
  · exact e.adca hsource hd.1 hu.2 abC
  · exact (disjoint_left.mp aIB htail aga).elim
theorem adco (hd : d ∈ Ioo a b) :
    frontier (e.aJZ b d) = e.bMG d := by
  have hsubset : frontier (e.aJZ b d) ⊆ e.target :=
    frontier_subset_closure.trans
      (e.adcn hsource alQ hd)
  rw [← inter_eq_right.mpr hsubset]
  exact e.adb9 hsource hd
theorem adcp (hd : d ∈ Ioo a b) :
    closure (e.aJZ b d) = e.aJZ b d ∪ e.bMG d := by
  rw [closure_eq_interior_union_frontier,
    (e.rQD hsource hd.1).interior_eq,
    e.adco hsource alQ hd]
end Frontier
end OpenPartialHomeomorph
end
section
open Set Metric
theorem rQ2
    {E : Type*} [Qb E] [Qd ℝ E]
    (hrank : 1 < Module.rank ℝ E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    IsPathConnected {x : E | r < ‖x‖ ∧ ‖x‖ < R} := by
  have hprod := (isPathConnected_sphere hrank (0 : E) zero_le_one).prod
    ((convex_Ioo r R).isPathConnected (nonempty_Ioo.mpr hrR))
  have himage : (fun p : E × ℝ => p.2 • p.1) ''
      (sphere (0 : E) 1 ×ˢ Ioo r R) = {x : E | r < ‖x‖ ∧ ‖x‖ < R} := by
    ext x
    constructor
    · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, rfl⟩
      change r < ‖s • q‖ ∧ ‖s • q‖ < R
      rw [norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp hq,
        mul_one, abs_of_pos (hr.trans_lt hs.1)]
      exact hs
    · intro hx
      have hn : 0 < ‖x‖ := hr.trans_lt hx.1
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
      · exact smul_inv_smul₀ hn.ne' x
  rw [← himage]
  exact hprod.image (continuous_snd.smul continuous_fst)
namespace OpenPartialHomeomorph
variable {E W : Type*} [Qb E]
  [Qa W] (D : Qe E W) {R r : ℝ}
theorem e6r (hsource : D.source = ball 0 R) (hrR : r < R) :
    D '' closedBall 0 r ⊆ D.target := by
  rintro x ⟨z, hz, rfl⟩
  apply D.map_source
  rw [hsource]
  exact closedBall_subset_ball hrR hz
theorem g07 [Jc E]
    (hsource : D.source = ball 0 R) (hrR : r < R) :
    Qm (D '' closedBall 0 r) := by
  apply (isCompact_closedBall (0 : E) r).image_of_continuousOn
  apply D.continuousOn.mono
  rw [hsource]
  exact closedBall_subset_ball hrR
theorem iGJ (hsource : D.source = ball 0 R) (hrR : r < R) :
    D.IsImage (closedBall 0 r) (D '' closedBall 0 r) := by
  apply IsImage.of_image_eq
  rw [inter_eq_right.mpr (D.e6r hsource hrR), hsource,
    inter_eq_right.mpr (closedBall_subset_ball hrR)]
theorem rQ3 [Qd ℝ E] (hsource : D.source = ball 0 R)
    (hr : 0 < r) (hrR : r < R) :
    interior (D '' closedBall 0 r) = D '' ball 0 r := by
  have h := (D.iGJ hsource hrR).interior.image_eq
  rw [interior_closedBall (0 : E) hr.ne', hsource,
    inter_eq_right.mpr (ball_subset_ball hrR.le),
    inter_eq_right.mpr (interior_subset.trans
      (D.e6r hsource hrR))] at h
  exact h.symm
theorem rQ4 [Qd ℝ E] [Jc E] [T2Space W]
    (hsource : D.source = ball 0 R) (hr : 0 < r) (hrR : r < R) :
    frontier (D '' closedBall 0 r) = D '' sphere 0 r := by
  have hclosed := (D.g07 hsource hrR).isClosed
  have cW : frontier (D '' closedBall 0 r) ⊆ D.target :=
    hclosed.frontier_subset.trans (D.e6r hsource hrR)
  have h := (D.iGJ hsource hrR).frontier.image_eq
  rw [frontier_closedBall (0 : E) hr.ne', hsource,
    inter_eq_right.mpr (sphere_subset_closedBall.trans (closedBall_subset_ball hrR)),
    inter_eq_right.mpr cW] at h
  exact h.symm
theorem rQ5 (hsource : D.source = ball 0 R)
    (hrR : r < R) :
    (D '' closedBall 0 r)ᶜ ∩ D.target = D '' {z : E | r < ‖z‖ ∧ ‖z‖ < R} := by
  ext x
  constructor
  · rintro ⟨hx, hxt⟩
    have hzs := D.map_target hxt
    have hzR : ‖D.symm x‖ < R := by
      simpa only [hsource, mem_ball_zero_iff] using hzs
    refine ⟨D.symm x, ⟨?_, hzR⟩, D.right_inv hxt⟩
    by_contra hn
    exact hx ⟨D.symm x, mem_closedBall_zero_iff.mpr (le_of_not_gt hn), D.right_inv hxt⟩
  · rintro ⟨z, hz, rfl⟩
    have hzs : z ∈ D.source := by simpa only [hsource, mem_ball_zero_iff] using hz.2
    refine ⟨?_, D.map_source hzs⟩
    rintro ⟨v, hv, heq⟩
    have hvs : v ∈ D.source := by
      rw [hsource]
      exact closedBall_subset_ball hrR hv
    have hvz : v = z := D.injOn hvs hzs heq
    exact (not_le_of_gt hz.1) (hvz ▸ mem_closedBall_zero_iff.mp hv)
theorem adcT [Qd ℝ E] [Jc E] [T2Space W]
    [ConnectedSpace W] [Qr W]
    (hsource : D.source = ball 0 R) (hr : 0 < r) (hrR : r < R)
    (hrank : 1 < Module.rank ℝ E) : IsConnected (D '' closedBall 0 r)ᶜ := by
  have hclosed := (D.g07 hsource hrR).isClosed
  have hAU : IsConnected ((D '' closedBall 0 r)ᶜ ∩ D.target) := by
    rw [D.rQ5 hsource hrR]
    apply (rQ2 hrank hr.le hrR).isConnected.image D
    apply D.continuousOn.mono
    intro x hx
    simpa only [hsource, mem_ball_zero_iff] using hx.2
  apply Poincare.Topology.eSw
    hclosed.isOpen_compl D.open_target hAU
  · rw [frontier_compl]
    exact hclosed.frontier_subset.trans (D.e6r hsource hrR)
  · intro heq
    have hx : D 0 ∈ (D '' closedBall 0 r)ᶜ := heq.symm ▸ mem_univ _
    exact hx ⟨0, by simpa using hr.le, rfl⟩
end OpenPartialHomeomorph
end
section
open Set Filter Topology
open scoped Manifold ContDiff
section
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [Qb E] [Qd 𝕜 E]
  {F : Type*} [Qb F] [Qd 𝕜 F]
  {G : Type*} [Qb G] [Qd 𝕜 G]
  {H : Type*} [Qa H]
  {H' : Type*} [Qa H']
  {H'' : Type*} [Qa H'']
  {I : Ql 𝕜 E H} {J : Ql 𝕜 F H'}
  {K : Ql 𝕜 G H''}
  {M : Type*} [Qa M] [Qh H M]
  {N : Type*} [Qa N] [Qh H' N]
  {P : Type*} [Qa P] [Qh H'' P]
  {r : ℕ∞ω}
theorem IsLocalDiffeomorphAt.of_comp_left
    {f : M → N} {g : N → P} {x : M}
    (hgf : Qp I K r (g ∘ f) x)
    (hg : Qp J K r g (f x))
    (hf : ContinuousAt f x) :
    Qp I J r f x := by
  apply (hgf.comp J N hg.localInverse_isLocalDiffeomorphAt).congr_of_eventuallyEq
  exact (hg.localInverse_eventuallyEq_left.comp_tendsto hf).symm
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u v w u' v' w'
namespace OpenPartialHomeomorph
variable {E : Type u} [Qb E] [Qd ℝ E]
  {H : Type v} [Qa H] {I : Ql ℝ E H}
  [I.Boundaryless] {K : Type w} [Qa K]
  [Qh H K] [Qu I ∞ K] [CompactSpace K]
  {E' : Type u'} [Qb E'] [Qd ℝ E']
  {H' : Type v'} [Qa H'] {J : Ql ℝ E' H'}
  {M : Type w'} [Qa M] [Qh H' M]
  [Qu J ∞ M]
set_option linter.unusedSectionVars false in
theorem adcU
    (e f : Qe (K × ℝ) M)
    (he : univ ×ˢ Icc (0 : ℝ) 1 ⊆ e.source)
    (hf : univ ×ˢ Icc (0 : ℝ) 1 ⊆ f.source)
    (hes : Qj (I.prod 𝓘(ℝ, ℝ)) J ∞ e e.source)
    (hei : Qj J (I.prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target)
    (hfs : Qj (I.prod 𝓘(ℝ, ℝ)) J ∞ f f.source)
    (hfi : Qj J (I.prod 𝓘(ℝ, ℝ)) ∞ f.symm f.target)
    (fq : range (fun q : K => e (q, 1)) =
      range (fun q : K => f (q, 0)))
    (hinter : (e '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
        (f '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      range (fun q : K => f (q, 0))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧
      univ ×ˢ Ioo (1 - r) (1 + r) ⊆ (e.trans f.symm).source ∧
      (∀ q : K, (f.symm (e (q, 1))).2 = 0) ∧
      (∀ q : K, ∀ s ∈ Ioo (1 - r) (1 + r),
        0 < deriv (fun t : ℝ => (f.symm (e (q, t))).2) s) := by
  let T : Qe (K × ℝ) (K × ℝ) := e.trans f.symm
  let k : K × ℝ → ℝ := fun z => (T z).2
  let d : K × ℝ → ℝ := fun z => deriv (fun t : ℝ => k (z.1, t)) z.2
  have he1 (q : K) : (q, (1 : ℝ)) ∈ e.source :=
    he ⟨mem_univ _, ⟨by norm_num, le_rfl⟩⟩
  have hf0 (q : K) : (q, (0 : ℝ)) ∈ f.source :=
    hf ⟨mem_univ _, ⟨le_rfl, by norm_num⟩⟩
  have hb (q : K) : ∃ p : K, f (p, 0) = e (q, 1) := by
    have h : e (q, 1) ∈ range (fun p : K => f (p, 0)) := by
      rw [← fq]
      exact ⟨q, rfl⟩
    exact h
  have hsource (q : K) : (q, (1 : ℝ)) ∈ T.source := by
    obtain ⟨p, hp⟩ := hb q
    refine ⟨he1 q, ?_⟩
    change e (q, 1) ∈ f.target
    rw [← hp]
    exact f.map_source (hf0 p)
  have hzero (q : K) : k (q, 1) = 0 := by
    obtain ⟨p, hp⟩ := hb q
    change (f.symm (e (q, 1))).2 = 0
    rw [← hp, f.left_inv (hf0 p)]
  have hTs : Qj (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      T T.source :=
    hfi.comp (hes.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hTi : Qj (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      T.symm T.target :=
    hei.comp (hfs.mono (fun _ hz => hz.1)) (fun _ hz => hz.2)
  have hTm : T.MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) :=
    ⟨hTs.mdifferentiableOn (by simp), hTi.mdifferentiableOn (by simp)⟩
  have hks : Qj (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ k T.source :=
    contMDiff_snd.comp_contMDiffOn hTs
  have hds : Qj (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ d T.source := by
    intro z hz
    exact ((hks.contMDiffAt (T.open_source.mem_nhds hz)).rQU).contMDiffWithinAt
  have b5n (q : K) : d (q, 1) ≠ 0 := by
    intro hd0
    obtain ⟨v, hv⟩ := hTm.mfderiv_surjective (hsource q) ((0 : E), (1 : ℝ))
    have dAn : (fun p : K => k (p, 1)) = fun _ => (0 : ℝ) := funext hzero
    have cdN : deriv (fun t : ℝ => k (q, t)) 1 = 0 := hd0
    have hsplit := mfderiv_prod_eq_add_apply
      (I := I) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (p := (q, (1 : ℝ))) (v := v)
      ((hks.contMDiffAt (T.open_source.mem_nhds (hsource q))).mdifferentiableAt (by simp))
    change mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) k (q, 1) v =
      mfderiv I 𝓘(ℝ, ℝ) (fun p : K => k (p, 1)) q v.1 +
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => k (q, t)) 1 v.2 at hsplit
    have adcV : mfderiv I 𝓘(ℝ, ℝ) (fun p : K => k (p, 1)) q v.1 = 0 := by
      rw [dAn, mfderiv_const]
      rfl
    have adcW : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => k (q, t)) 1 v.2 = 0 := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ (fun t : ℝ => k (q, t)) 1 : ℝ →L[ℝ] ℝ) (v.2 : ℝ) = 0
      rw [fderiv_eq_smul_deriv, cdN, smul_zero]
    rw [adcV, adcW, zero_add] at hsplit
    have hchain := mfderiv_comp_apply
      (I := I.prod 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (q, (1 : ℝ)) (g := Prod.snd) mdifferentiableAt_snd
      (hTm.mdifferentiableAt (hsource q)) v
    rw [mfderiv_snd] at hchain
    change mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) k (q, 1) v =
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) T (q, 1) v).2 at hchain
    rw [hv] at hchain
    have hbad : (0 : ℝ) = 1 := hsplit.symm.trans hchain
    exact zero_ne_one hbad
  have akF (q : K) : 0 < d (q, 1) := by
    by_contra hpos
    have hneg : d (q, 1) < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (b5n q)
    let O : Set (K × ℝ) :=
      (T.source ∩ d ⁻¹' Iio 0) ∩ (T.source ∩ k ⁻¹' Iio 1)
    have hO : IsOpen O :=
      (hds.continuousOn.isOpen_inter_preimage T.open_source isOpen_Iio).inter
        (hks.continuousOn.isOpen_inter_preimage T.open_source isOpen_Iio)
    have hqO : (q, (1 : ℝ)) ∈ O :=
      ⟨⟨hsource q, hneg⟩, hsource q, by change k (q, 1) < 1; rw [hzero]; norm_num⟩
    obtain ⟨a, b, h1, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      ((hO.preimage (continuous_const.prodMk continuous_id)).mem_nhds hqO)
    have hlocal (t : ℝ) (ht : t ∈ Ioo a b) :
        (q, t) ∈ T.source ∧ d (q, t) < 0 ∧ k (q, t) < 1 := by
      have h := hI ht
      exact ⟨h.1.1, h.1.2, h.2.2⟩
    have hcont : Qt (fun t : ℝ => k (q, t)) (Ioo a b) :=
      hks.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => (hlocal t ht).1)
    have hanti : StrictAntiOn (fun t : ℝ => k (q, t)) (Ioo a b) := by
      apply strictAntiOn_of_deriv_neg (convex_Ioo a b) hcont
      intro t ht
      exact (hlocal t (by simpa only [interior_Ioo] using ht)).2.1
    obtain ⟨s, dL9, hs1⟩ := exists_between (show max a (0 : ℝ) < 1 by
      exact max_lt h1.1 (by norm_num))
    have hsa : a < s := lt_of_le_of_lt (le_max_left _ _) dL9
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_right _ _) dL9
    have hsI : s ∈ Ioo a b := ⟨hsa, hs1.trans h1.2⟩
    have hkpos : 0 < k (q, s) := by
      simpa only [hzero] using hanti hsI h1 hs1
    have hsp := (hlocal s hsI).1
    have hboth : e (q, s) ∈ (e '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
        (f '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
      refine ⟨⟨(q, s), ⟨mem_univ _, hs0.le, hs1.le⟩, rfl⟩, ?_⟩
      refine ⟨f.symm (e (q, s)), ⟨mem_univ _, hkpos.le, (hlocal s hsI).2.2.le⟩,
        f.right_inv hsp.2⟩
    rw [hinter] at hboth
    obtain ⟨p, hp⟩ := hboth
    have hbad : k (q, s) = 0 := by
      change (f.symm (e (q, s))).2 = 0
      rw [← hp, f.left_inv (hf0 p)]
    linarith
  have hO : IsOpen (T.source ∩ d ⁻¹' Ioi 0) :=
    hds.continuousOn.isOpen_inter_preimage T.open_source isOpen_Ioi
  have adcX : (univ : Set K) ×ˢ {(1 : ℝ)} ⊆ T.source ∩ d ⁻¹' Ioi 0 := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    have ht1 : t = 1 := ht
    subst t
    exact ⟨hsource q, akF q⟩
  obtain ⟨U, V, _, hV, hU, hV1, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO adcX
  obtain ⟨a, b, h1, hI⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp
      (hV.mem_nhds (hV1 (show (1 : ℝ) ∈ {(1 : ℝ)} from rfl)))
  have hc : 0 < min (1 / 4 : ℝ) (min (1 - a) (b - 1)) :=
    lt_min (by norm_num) (lt_min (by linarith [h1.1]) (by linarith [h1.2]))
  obtain ⟨r, hr0, hr⟩ := exists_between hc
  obtain ⟨hr4, cld⟩ := lt_min_iff.mp hr
  obtain ⟨hra, hrb⟩ := lt_min_iff.mp cld
  have aa9 (s : ℝ) (hs : s ∈ Ioo (1 - r) (1 + r)) : s ∈ V :=
    hI ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨r, hr0, hr4, ?_, hzero, ?_⟩
  · intro z hz
    exact (hUV ⟨hU (mem_univ z.1), aa9 z.2 hz.2⟩).1
  · intro q s hs
    have hp : (q, s) ∈ T.source ∩ d ⁻¹' Ioi 0 :=
      hUV ⟨hU (mem_univ q), aa9 s hs⟩
    exact hp.2
end OpenPartialHomeomorph
end
section
open Set Function
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adjU (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    {K : Set (ℝ × ℝ)} (hK : Qm K) (hfix : ∀ x, x ∉ K → h x = x) :
    ∃ g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), ∃ b d : ℝ,
      0 < b ∧ 0 < d ∧
      (∀ x : ℝ × ℝ, x.2 < d → g x = x) ∧
      (∀ x : ℝ × ℝ, b / 2 ≤ x.2 → g x = x) ∧
      ∃ N : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
        Qf ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => N p.1 p.2) ∧
        Qf ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (N p.1).symm p.2) ∧
        (∀ t, t ≤ 1 / 3 → ∀ x, N t x = h x) ∧
        (∀ t, 2 / 3 ≤ t → ∀ x, N t x = g x) ∧
        (∃ Q : Set (ℝ × ℝ), Qm Q ∧
          (∀ t x, x ∉ Q → N t x = x ∧ (N t).symm x = x) ∧
          ∀ x, x ∉ Q → g x = x ∧ g.symm x = x) ∧
        ∀ t, Je (fun x => N t x - x) ∧
          Je (fun x => (N t).symm x - x) := by
  obtain ⟨R, hR, hbound⟩ := hK.isBounded.exists_pos_norm_lt
  let α : ℝ → ℝ := fun t => Real.smoothTransition (3 * t - 1)
  let v : ℝ × ℝ := (0, -(R + 1))
  have hα : Qf ℝ ∞ α := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have iG9 (t : ℝ) : α t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hα0 (t : ℝ) (ht : t ≤ 1 / 3) : α t = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hα1 (t : ℝ) (ht : 2 / 3 ≤ t) : α t = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨N, hN, hNi, oA, _, ⟨Q, hQ, a16⟩, hsupport⟩ :=
    rUu h v α hα iG9 hK hfix
  let g := N 1
  have hg (x : ℝ × ℝ) : g x = h (x + v) - v := by
    change N 1 x = _
    rw [oA, hα1 1 (by norm_num), one_smul]
  have ju (x : ℝ × ℝ) (hx : x + v ∈ K) : |x.2 - (R + 1)| < R := by
    have hh := (norm_snd_le (x + v)).trans_lt (hbound (x + v) hx)
    simpa only [v, Prod.snd_add, Real.norm_eq_abs, sub_eq_add_neg] using hh
  refine ⟨g, 4 * R + 4, 1, by positivity, by norm_num, ?_, ?_,
    N, hN, hNi, ?_, ?_, ⟨Q, hQ, a16, a16 1⟩, hsupport⟩
  · intro x hx
    have hout : x + v ∉ K := by
      intro hm
      have hh := (abs_lt.mp (ju x hm)).1
      linarith
    rw [hg, hfix (x + v) hout, add_sub_cancel_right]
  · intro x hx
    have hout : x + v ∉ K := by
      intro hm
      have hh := (abs_lt.mp (ju x hm)).2
      linarith
    rw [hg, hfix (x + v) hout, add_sub_cancel_right]
  · intro t ht x
    rw [oA, hα0 t ht, zero_smul, add_zero, sub_zero]
  · intro t ht x
    rw [oA, hα1 t ht, one_smul, hg]
end PoincareMT.M25.abJ
end
section
open Set Metric
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable (E F : Type*) [Qb E] [Qd ℝ E]
variable [Qb F] [Qd ℝ F]
structure cxA where
  chart : Qe E F
  b2K : closedBall 0 1 ⊆ chart.source
  smooth : Qo ℝ ∞ chart chart.source
  ce9 : Qo ℝ ∞ chart.symm chart.target
namespace cxA
variable {E F} (B : cxA E F)
def inside : Set F := B.chart '' ball 0 1
def cdP : Set F := B.chart '' closedBall 0 1
def boundary : Set F := B.chart '' sphere 0 1
theorem cl3 : IsOpen B.inside :=
  B.chart.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans B.b2K)
theorem fg4 : IsConnected B.inside := by
  exact (convex_ball (0 : E) (1 : ℝ)).isConnected (nonempty_ball.mpr zero_lt_one) |>.image
    B.chart (B.chart.continuousOn.mono
      (ball_subset_closedBall.trans B.b2K))
theorem nsZ : Disjoint B.inside B.boundary := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ ⟨z, hz, heq⟩
  have hzx := B.chart.injOn
    (B.b2K (sphere_subset_closedBall hz))
    (B.b2K (ball_subset_closedBall hx)) heq
  subst z
  exact (ne_of_lt (mem_ball_zero_iff.mp hx)) (mem_sphere_zero_iff_norm.mp hz)
variable [Jc E]
theorem rVT : ∃ R : ℝ, 1 < R ∧ ball 0 R ⊆ B.chart.source := by
  obtain ⟨d, hd, hsub⟩ := (isCompact_closedBall (0 : E) 1).exists_thickening_subset_open
    B.chart.open_source B.b2K
  rw [thickening_closedBall hd zero_le_one] at hsub
  exact ⟨d + 1, by linarith, hsub⟩
theorem nsY : Qm B.cdP :=
  (isCompact_closedBall (0 : E) 1).image_of_continuousOn
    (B.chart.continuousOn.mono B.b2K)
theorem jCi : Bornology.IsBounded B.inside :=
  B.nsY.isBounded.subset (image_mono ball_subset_closedBall)
theorem dgE : closure B.inside = B.cdP :=
  adqS B.chart 0 zero_lt_one B.b2K
omit [Jc E] in
theorem rV0 : B.inside ∪ B.boundary = B.cdP := by
  change B.chart '' ball 0 1 ∪ B.chart '' sphere 0 1 = B.chart '' closedBall 0 1
  rw [← image_union, ball_union_sphere]
theorem gya (hdim : 1 < Module.rank ℝ E) :
    IsConnected (univ \ (B.inside ∪ B.boundary)) := by
  obtain ⟨R, hR, hsub⟩ := B.rVT
  rw [B.rV0, ← compl_eq_univ_sdiff]
  exact adqT B.chart hdim hR hsub
end cxA
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E F : Type*} [Qb E] [Qd ℝ E]
variable [Qb F] [Qd ℝ F]
noncomputable def ggR (e : Qe (ℝ × E) (ℝ × E))
    (p : ℝ × E) : E := (fderiv ℝ e (e.symm p) (1, 0)).2
theorem adqw (e : Qe (ℝ × E) (ℝ × E))
    (he : Qo ℝ ∞ e e.source) (hi : Qo ℝ ∞ e.symm e.target) :
    Qo ℝ ∞ (ggR e) e.target := by
  exact (((he.fderiv_of_isOpen e.open_source (by simp)).comp hi
    (fun _ hp => e.map_target hp)).clm_apply contDiffOn_const).snd
theorem adqx (e : Qe (ℝ × E) (ℝ × E))
    (he : Qo ℝ ∞ e e.source)
    (htime : ∀ p ∈ e.source, (e p).1 = p.1)
    (t : ℝ) (x : E) (hp : (t, x) ∈ e.source) :
    Qv (fun s => (e (s, x)).2) (ggR e (t, (e (t, x)).2)) t := by
  have hd := (he.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hc : Qv (fun s => e (s, x)) (fderiv ℝ e (t, x) (1, 0)) t := by
    simpa only [Function.comp_def, id_eq] using hd.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hpair : (t, (e (t, x)).2) = e (t, x) := Prod.ext (htime _ hp).symm rfl
  rw [hpair, ggR, e.left_inv hp]
  exact hc.snd
theorem adqy (e : Qe (ℝ × E) (ℝ × E))
    (he : Qo ℝ ∞ e e.source) (A : E →L[ℝ] F)
    (hA : ∀ p ∈ e.source, A (e p).2 = A p.2)
    (p : ℝ × E) (hp : p ∈ e.target) : A (ggR e p) = 0 := by
  have hz := e.map_target hp
  have hd := (he.contDiffAt (e.open_source.mem_nhds hz)).differentiableAt (by simp)
  let L := A.comp (ContinuousLinearMap.snd ℝ ℝ E)
  have heq : (fun z : ℝ × E => A (e z).2) =ᶠ[𝓝 (e.symm p)] fun z => A z.2 := by
    filter_upwards [e.open_source.mem_nhds hz] with z hzs
    exact hA z hzs
  have hleft : Qn (fun z : ℝ × E => A (e z).2)
      (L.comp (fderiv ℝ e (e.symm p))) (e.symm p) :=
    L.hasFDerivAt.comp _ hd.hasFDerivAt
  have hright : Qn (fun z : ℝ × E => A (e z).2) L (e.symm p) :=
    L.hasFDerivAt.congr_of_eventuallyEq heq
  have heval := congrArg (fun M : (ℝ × E) →L[ℝ] F => M (1, 0)) (hleft.unique hright)
  change A (ggR e p) = A (0 : E) at heval
  simpa only [map_zero] using heval
end PoincareMT.M25.abJ
end
section
open scoped ContDiff NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem adp7 (f : E → E) (hf : Qf ℝ ∞ f)
    (hs : Je f) :
    ∃ K L : ℝ≥0, LipschitzWith K f ∧ ∀ x, ‖f x‖ ≤ L := by
  obtain ⟨R, hR⟩ := hs.exists_bound_of_continuous hf.continuous
  obtain ⟨S, hS⟩ := (hs.fderiv ℝ).exists_bound_of_continuous
    (hf.continuous_fderiv (by simp))
  have hR0 : 0 ≤ R := (norm_nonneg (f 0)).trans (hR 0)
  have hS0 : 0 ≤ S := (norm_nonneg (fderiv ℝ f 0)).trans (hS 0)
  refine ⟨⟨S, hS0⟩, ⟨R, hR0⟩, ?_, hR⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp))
  intro x
  exact_mod_cast hS x
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qd ℝ E] [Jf E]
theorem adrd (f : E → E) {K U : Set E}
    (hK : Qm K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : Qo ℝ ∞ f U) (hinj : InjOn f K)
    (hd : ∀ x ∈ K, ∃ A : E ≃L[ℝ] E, Qn f (A : E →L[ℝ] E) x) :
    ∃ e : Qe E E,
      (e : E → E) = f ∧ K ⊆ e.source ∧ e.source ⊆ U ∧
      Qo ℝ ∞ e e.source ∧ Qo ℝ ∞ e.symm e.target := by
  let V := U ∩ (fderiv ℝ f) ⁻¹' {A : E →L[ℝ] E | IsUnit A}
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hV : IsOpen V :=
    hdf.continuousOn.isOpen_inter_preimage hU Units.isOpen
  have hKV : K ⊆ V := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    obtain ⟨A, hA⟩ := hd x hx
    change IsUnit (fderiv ℝ f x)
    rw [hA.fderiv]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr A.bijective
  have hdV (x : E) (hx : x ∈ V) :
      ∃ A : E ≃L[ℝ] E, Qn f (A : E →L[ℝ] E) x := by
    obtain ⟨A, hA⟩ := hx.2
    refine ⟨ContinuousLinearEquiv.ofUnit A, ?_⟩
    change Qn f (A : E →L[ℝ] E) x
    rw [hA]
    exact ((hf.contDiffAt (hU.mem_nhds hx.1)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨W, hW, hKW, hWf⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hf.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt) (by
      intro x hx
      obtain ⟨A, hA⟩ := hd x hx
      have hfx := hf.contDiffAt (hU.mem_nhds (hKU hx))
      let e := hfx.toOpenPartialHomeomorph f hA (by simp)
      have hxe : x ∈ e.source := hfx.mem_toOpenPartialHomeomorph_source hA (by simp)
      exact ⟨e.source, e.open_source.mem_nhds hxe, e.injOn⟩)
  have hWV : IsOpen (W ∩ V) := hW.inter hV
  have hsub : W ∩ V ⊆ U := fun _ hx => hx.2.1
  have ns3 := hf.mono hsub
  have rV1 := fun x (hx : x ∈ W ∩ V) => hdV x hx.2
  have rV2 := hWf.mono (show W ∩ V ⊆ W from inter_subset_left)
  let e := g1D f hWV ns3 rV1 rV2
  exact ⟨e, rfl, fun x hx => ⟨hKW hx, hKV hx⟩, hsub, ns3,
    adrj f hWV ns3 rV1 rV2⟩
end PoincareMT.M25.abJ
end
section
open Set
open scoped NNReal
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qd ℝ E] [Jf E]
variable (f : E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L)
noncomputable def bxa (x : E) (t : ℝ) : E :=
  Classical.choose (nsX f hK hL x) t
@[simp] theorem fzU (x : E) : bxa f hK hL x 0 = x :=
  (Classical.choose_spec (nsX f hK hL x)).1
theorem ggS (x : E) (t : ℝ) :
    Qv (bxa f hK hL x) (f (bxa f hK hL x t)) t :=
  (Classical.choose_spec (nsX f hK hL x)).2 t
theorem ns2 (x : E) (s t : ℝ) :
    bxa f hK hL x (s + t) =
      bxa f hK hL (bxa f hK hL x s) t := by
  have hshift (u : ℝ) :
      Qv (fun v => bxa f hK hL x (s + v))
        (f (bxa f hK hL x (s + u))) u := by
    simpa only [Function.comp_def, one_smul] using
      (ggS f hK hL x (s + u)).scomp u
        ((hasDerivAt_id u).const_add s)
  have heq := adqB f hK hshift
    (ggS f hK hL (bxa f hK hL x s))
    (by simp only [add_zero, fzU])
  exact congrFun heq t
@[simp] theorem afCY (x : E) (t : ℝ) :
    bxa f hK hL (bxa f hK hL x t) (-t) = x := by
  rw [← ns2, add_neg_cancel, fzU]
end PoincareMT.M25.abJ
end
section
open Set Filter
open scoped Topology InnerProductSpace
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qb E] [Qq ℝ E]
theorem rVY (f : E → E) (x v : E) (hx : ‖x‖ = 1)
    (hf : Qy ℝ f x)
    (nT : ∀ᶠ y in 𝓝 x, ‖y‖ = 1 → f y = y)
    (hv : ⟪x, v⟫_ℝ = 0) : fderiv ℝ f x v = v := by
  obtain ⟨γ, hγ0, hγ, adqC⟩ := adqD x v hx hv
  have hF : Qn f (fderiv ℝ f x) (γ 0) := by
    rw [hγ0]
    exact hf.hasFDerivAt
  have hcont : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [hγ0] using hγ.continuousAt.tendsto
  have heq : (fun t => f (γ t)) =ᶠ[𝓝 0] γ := by
    filter_upwards [hcont.eventually nT, adqC] with t ht hs
    exact ht hs
  exact (hF.comp_hasDerivAt 0 hγ).unique (hγ.congr_of_eventuallyEq heq)
theorem adqE (A : E →L[ℝ] E) (x : E)
    (hx : ‖x‖ = 1) (hA : ∀ v, ⟪x, v⟫_ℝ = 0 → A v = v)
    (hn : 0 < ⟪x, A x⟫_ℝ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    Function.Injective ((1 - a) • ContinuousLinearMap.id ℝ E + a • A) := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hnormal (v : E) : ⟪x, A v⟫_ℝ = ⟪x, A x⟫_ℝ * ⟪x, v⟫_ℝ := by
    have hv : ⟪x, v - ⟪x, v⟫_ℝ • x⟫_ℝ = 0 := by
      simp only [inner_sub_right, inner_smul_right, hxx, mul_one, sub_self]
    have h := congrArg (fun w => ⟪x, w⟫_ℝ) (hA _ hv)
    simp only [map_sub, map_smul, inner_sub_right, inner_smul_right, hxx] at h
    nlinarith
  have hpos : 0 < 1 - a + a * ⟪x, A x⟫_ℝ := by
    by_cases ha0 : a = 0
    · simp only [ha0, sub_zero, zero_mul, add_zero, zero_lt_one]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ha.2)
        (mul_pos (lt_of_le_of_ne ha.1 (Ne.symm ha0)) hn)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  change (1 - a) • v + a • A v = 0 at hv
  have hnv := congrArg (fun w => ⟪x, w⟫_ℝ) hv
  simp only [inner_add_right, inner_smul_right, inner_zero_right] at hnv
  rw [hnormal v] at hnv
  have hz : ⟪x, v⟫_ℝ = 0 := by
    have hp : (1 - a + a * ⟪x, A x⟫_ℝ) * ⟪x, v⟫_ℝ = 0 := by nlinarith [hnv]
    exact (mul_eq_zero.mp hp).resolve_left hpos.ne'
  simpa only [hA v hz, ← add_smul, sub_add_cancel, one_smul] using hv
theorem adqF [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (x : E) (hx : ‖x‖ = 1)
    (hA : ∀ v, ⟪x, v⟫_ℝ = 0 → A v = v) (hn : 0 < ⟪x, A x⟫_ℝ)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    IsUnit ((1 - a) • ContinuousLinearMap.id ℝ E + a • A) := by
  have hi := adqE A x hx hA hn ha
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    rfl).mp hi⟩
end PoincareMT.M25.abJ
end
section
open scoped Manifold ContDiff Topology
universe u
namespace Poincare.Topology
structure cMY (M : Type u) [Qa M] where
  charts : Qh (Qc Real (Fin 3)) M
  m8Z :
    ∀ (e e' : Qe M (Qc Real (Fin 3))),
      e ∈ charts.atlas → e' ∈ charts.atlas →
      ∀ (p : M), p ∈ e.source ∩ e'.source →
        0 < (fderiv Real (fun z => e' (e.symm z)) (e p)).toLinearMap.det
noncomputable def pO7
    (M : Type u) [Qa M]
    [Qh (Qc Real (Fin 3)) M]
    [Qu (𝓡 3) ∞ M]
    (A : PoincareMT.eKF M) : cMY M := by
  classical
  let E := Qc Real (Fin 3)
  let I := {e : Qe M E // e ∈ atlas E M}
  let ab0 (e : I) (b : Bool) : Set M :=
    Subtype.val '' {p : e.1.source | A.frK e p = b}
  have ab0_open (e : I) (b : Bool) : IsOpen (ab0 e b) :=
    e.1.open_source.isOpenMap_subtype_val _ ((A.mxt e).isOpen_fiber b)
  let R (b : Bool) : E ≃L[Real] E :=
    if b then ContinuousLinearEquiv.refl Real E else ContinuousLinearEquiv.neg Real
  have rXw (b : Bool) : (R b).symm = R b := by cases b <;> rfl
  have adwV (b : Bool) (x : E) : R b (R b x) = x := by
    simpa only [rXw] using (R b).symm_apply_apply x
  have rXx (b : Bool) : (R b).toContinuousLinearMap.toLinearMap.det =
      (if b then (1 : Real) else -1) := by
    cases b
    · change (ContinuousLinearEquiv.neg Real : E ≃L[Real] E).toLinearEquiv.toLinearMap.det = -1
      have hn : (ContinuousLinearEquiv.neg Real : E ≃L[Real] E).toLinearEquiv.toLinearMap =
          (-1 : Real) • (LinearMap.id : E →ₗ[Real] E) := by
        ext x
        simp
      rw [hn, LinearMap.det_smul, LinearMap.det_id]
      norm_num [E, finrank_euclideanSpace]
    · change (LinearMap.id : E →ₗ[Real] E).det = 1
      exact LinearMap.det_id
  let corrected (e : I) (b : Bool) : Qe M E :=
    (e.1.restrOpen (ab0 e b) (ab0_open e b)).trans
      (R b).toHomeomorph.toOpenPartialHomeomorph
  have ntK (e : I) (b : Bool) :
      (corrected e b).source = e.1.source ∩ ab0 e b := by
    simp [corrected]
  have adwW (e : I) (b : Bool) (p : M) : corrected e b p = R b (e.1 p) := rfl
  have adwX (e : I) (b : Bool) (x : E) :
      (corrected e b).symm x = e.1.symm (R b x) := by
    change e.1.symm ((R b).symm x) = e.1.symm (R b x)
    rw [rXw]
  have sign_eq (j : I) (a : Bool) (p : M) (h : p ∈ j.1.source) (hs : p ∈ ab0 j a) :
      A.frK j ⟨p, h⟩ = a := by
    rcases hs with ⟨⟨q, hq⟩, hsign, hqp⟩
    dsimp at hqp
    subst q
    exact hsign
  have positive (e e' : I) (b b' : Bool) (p : M)
      (hp : p ∈ (corrected e b).source ∩ (corrected e' b').source) :
      0 < (fderiv Real (fun z => corrected e' b' ((corrected e b).symm z))
        (corrected e b p)).toLinearMap.det := by
    rw [Set.mem_inter_iff, ntK, ntK] at hp
    obtain ⟨⟨hx, hs⟩, ⟨hx', hs'⟩⟩ := hp
    let F : E → E := fun z => e'.1 (e.1.symm z)
    have hpos := A.mxu e e' p hx hx'
    rw [sign_eq e b p hx hs, sign_eq e' b' p hx' hs', mfderiv_eq_fderiv] at hpos
    change 0 < (if b = b' then (1 : Real) else -1) *
      (fderiv Real F (e.1 p)).toLinearMap.det at hpos
    have hdiff : Qy Real F (e.1 p) := by
      by_contra h
      rw [fderiv_zero_of_not_differentiableAt h] at hpos
      simp at hpos
    have hf : Qn F (fderiv Real F (e.1 p)) (R b (R b (e.1 p))) := by
      simpa only [adwV] using hdiff.hasFDerivAt
    have hd := (R b').toContinuousLinearMap.hasFDerivAt.comp (R b (e.1 p))
      (hf.comp (R b (e.1 p)) (R b).toContinuousLinearMap.hasFDerivAt)
    have hderiv : fderiv Real (fun z => corrected e' b' ((corrected e b).symm z))
        (corrected e b p) =
        (R b').toContinuousLinearMap.comp
          ((fderiv Real F (e.1 p)).comp (R b).toContinuousLinearMap) := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
        adwW, adwX, F] using hd.fderiv
    rw [hderiv]
    change 0 < ((R b').toContinuousLinearMap.toLinearMap.comp
      ((fderiv Real F (e.1 p)).toLinearMap.comp
        (R b).toContinuousLinearMap.toLinearMap)).det
    rw [LinearMap.det_comp, LinearMap.det_comp, rXx, rXx]
    cases b <;> cases b' <;> simpa using hpos
  let chosen (p : M) : I := ⟨chartAt E p, chart_mem_atlas E p⟩
  let preferred (p : M) : I × Bool :=
    ⟨chosen p, A.frK (chosen p) ⟨p, mem_chart_source E p⟩⟩
  refine ⟨{
    atlas := Set.range (fun i : I × Bool => corrected i.1 i.2)
    chartAt := fun p => corrected (preferred p).1 (preferred p).2
    mem_chart_source := ?_
    chart_mem_atlas := fun p => ⟨preferred p, rfl⟩ }, ?_⟩
  · intro p
    rw [ntK]
    refine ⟨mem_chart_source E p, ?_⟩
    exact ⟨⟨p, mem_chart_source E p⟩, rfl, rfl⟩
  · intro c c' hc hc' p hp
    rcases hc with ⟨⟨e, b⟩, rfl⟩
    rcases hc' with ⟨⟨e', b'⟩, rfl⟩
    exact positive e e' b b' p hp
end Poincare.Topology
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
def ggV : Prop :=
  ∀ (M : Type u) [Qa M] [T2Space M] [SecondCountableTopology M]
    [Qh (Qc ℝ (Fin 3)) M] [Qu (𝓡 3) ∞ M]
    [CompactSpace M] [Qw M],
    Nonempty (Qg (𝓡 3) (𝓡 3) M aBi ∞)
def gNu : Prop :=
  ∀ (M : Type u) [Qa M] [T2Space M] [SecondCountableTopology M]
    [Qh (Qc ℝ (Fin 3)) M]
    [CompactSpace M] [Qw M], Nonempty (M ≃ₜ aBi)
end PoincareMT
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Rounding
variable {E : Type*} [Qb E] [Qd Real E]
  {H M : Type*} [Qa H] [Qa M] [Qh H M]
  {I : Ql Real E H}
def foj (H : Qg I I M M ∞) (C : Opens M) : Opens M :=
  ⟨H ⁻¹' C, C.isOpen.preimage H.continuous⟩
def a5z (H : Qg I I M M ∞) (C : Opens M) :
    Qg I I (foj H C) C ∞ :=
  H.f24 (foj H C) C (fun _ => Iff.rfl)
@[simp] theorem afu2
    (H : Qg I I M M ∞) (C : Opens M) (x : foj H C) :
    (a5z H C x : M) = H x := rfl
@[simp] theorem afu3
    (H : Qg I I M M ∞) (C : Opens M) (x : C) :
    ((a5z H C).symm x : M) = H.symm x := rfl
theorem gNT
    (H : Qg I I M M ∞) (C : Opens M)
    {X : Type*} (q : X → C) {A B : Set M} {S : Set X}
    (hAB : H '' A = B) (hB : B ∩ C = (fun x => (q x : M)) '' S) :
    A ∩ foj H C =
      (fun x => H.symm (q x : M)) '' S := by
  ext y
  constructor
  · rintro ⟨hyA, hyC⟩
    have hyB : H y ∈ B := hAB ▸ mem_image_of_mem H hyA
    obtain ⟨x, hx, hxy⟩ := hB ▸ (show H y ∈ B ∩ C from ⟨hyB, hyC⟩)
    refine ⟨x, hx, ?_⟩
    change H.symm (q x : M) = y
    change (q x : M) = H y at hxy
    rw [hxy, H.symm_apply_apply]
  · rintro ⟨x, hx, rfl⟩
    have hqB : (q x : M) ∈ B := (show (q x : M) ∈ B ∩ C from
      hB.symm ▸ mem_image_of_mem (fun x => (q x : M)) hx).1
    rw [← hAB] at hqB
    obtain ⟨z, hz, hzx⟩ := hqB
    refine ⟨?_, ?_⟩
    · change H.symm (q x : M) ∈ A
      rwa [← hzx, H.symm_apply_apply]
    · change H (H.symm (q x : M)) ∈ C
      rw [H.apply_symm_apply]
      exact (q x).property
end Poincare.Manifold.kG.Rounding
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := Metric.sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 2) := ⟨by simp⟩
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private def mxq : Jd Real E2 (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) Real).toBasis.orientation
def cit : E2 ≃ₗᵢ[Real] E2 := mxq.rightAngleRotation
theorem ms7 (p : E2) :
    inner Real (cit p) p = 0 :=
  mxq.inner_rightAngleRotation_self p
theorem ms6 (p : E2) :
    inner Real p (cit p) = 0 := by
  rw [real_inner_comm, ms7]
private theorem zXW
    (p v : E2) (hp : inner Real p p = 1) (hv : inner Real p v = 0) :
    ∃ a : Real, v = a • cit p := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  let b := mxq.basisRightAngleRotation p hp0
  have azW : v = b.repr v 0 • p + b.repr v 1 • cit p := by
    simpa [b, Fin.sum_univ_two, cit] using (b.sum_repr v).symm
  have hz : b.repr v 0 = 0 := by
    have h := congrArg (inner Real p) azW
    simpa only [hv, inner_add_right, inner_smul_right, hp,
      ms6, mul_one, mul_zero, add_zero] using h.symm
  exact ⟨b.repr v 1, by simpa [hz] using azW⟩
def eAN (A : E2 →L[Real] E2) (p : E2) : E2 :=
  cit (A (cit p))
theorem zXX
    (A : E2 →L[Real] E2) (p v : E2) (hp : inner Real p p = 1)
    (hv : inner Real p v = 0) : inner Real (eAN A p) (A v) = 0 := by
  obtain ⟨a, rfl⟩ := zXW p v hp hv
  simp only [map_smul, inner_smul_right, eAN,
    ms7, mul_zero]
theorem zXY
    (A : E2 →L[Real] E2) (p : E2) (hp : inner Real p p = 1)
    (hA : InjOn A {v | inner Real p v = 0}) : eAN A p ≠ 0 := by
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
  have ht : cit p ≠ 0 := by
    intro h
    apply hp0
    apply cit.injective
    simpa using h
  have hAt : A (cit p) ≠ 0 := by
    intro h
    apply ht
    apply hA (ms6 p) (by simp)
    simpa using h
  intro h
  apply hAt
  apply cit.injective
  simpa only [eAN, map_zero] using h
theorem zXZ
    (A : E2 →L[Real] E2) (p : E2) (hp : inner Real p p = 1)
    (hA : InjOn A {v | inner Real p v = 0}) :
    Function.Injective fun v =>
      A (v - inner Real p v • p) + inner Real p v • eAN A p := by
  have r8 (v : E2) : inner Real p (v - inner Real p v • p) = 0 := by
    simp only [inner_sub_right, inner_smul_right, hp, mul_one, sub_self]
  have hnormal (v : E2) :
      inner Real (eAN A p) (A (v - inner Real p v • p)) = 0 :=
    zXX A p _ hp (r8 v)
  have hnn : inner Real (eAN A p) (eAN A p) ≠ 0 := by
    simpa only [ne_eq, inner_self_eq_zero] using zXY A p hp hA
  intro u v huv
  dsimp only at huv
  have aFr := congrArg (inner Real (eAN A p)) huv
  simp only [inner_add_right, inner_smul_right, hnormal, zero_add] at aFr
  have huv' : inner Real p u = inner Real p v := mul_right_cancel₀ hnn aFr
  have mxr : u - inner Real p u • p = v - inner Real p v • p := by
    apply hA (r8 u) (r8 v)
    exact add_right_cancel (huv.trans (by rw [huv']))
  rwa [huv', sub_left_inj] at mxr
theorem zX0 {f : S1 → E2}
    (hf : _root_.Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f)
    {G : E2 → E2} (hG : Qf Real ∞ G)
    (arT : ∀ p : S1, G p = f p) (p : S1) :
    InjOn (fderiv Real G p) {v : E2 | inner Real (p : E2) v = 0} := by
  let L : Jb (𝓡 1) p →L[Real] E2 :=
    mfderiv (𝓡 1) (𝓡 2) (Subtype.val : S1 → E2) p
  have hrange : L.range = (Real ∙ (p : E2))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have hchain : mfderiv (𝓡 1) (𝓡 2) f p = (fderiv Real G p).comp L := by
    have heq : f = G ∘ (Subtype.val : S1 → E2) := funext fun y => (arT y).symm
    rw [heq, mfderiv_comp _ (hG.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_coe_sphere (n := 1) p).mdifferentiableAt
        (show (∞ : ℕ∞ω) ≠ 0 by simp)), mfderiv_eq_fderiv]
  intro u hu v hv huv
  have hu' : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  have hv' : v ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hv
  obtain ⟨u', rfl⟩ := hu'
  obtain ⟨v', rfl⟩ := hv'
  apply congrArg L
  apply (hf.isImmersion.isImmersionAt p).drR (by simp)
  rw [hchain]
  exact huv
end Poincare.Manifold.kG
end
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
variable {E F : Type*} [Qb E] [Qq Real E]
  [FiniteDimensional Real E] [Qb F] [Qd Real F]
  {n : Nat} [Fact (Module.finrank Real E = n + 1)]
theorem qnE
    (f : sphere (0 : E) 1 -> F)
    (hf : Qk (𝓡 n) 𝓘(Real, F) ∞ f) :
    ∃ G : E -> F, Qf Real ∞ G ∧ ∀ p : sphere (0 : E) 1, G p = f p := by
  classical
  let U : TopologicalSpace.Opens E := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let radial : U -> sphere (0 : E) 1 := fun x =>
    ⟨‖x.val‖⁻¹ • x.val, by simp [norm_smul, norm_ne_zero_iff.mpr x.property]⟩
  have hn : Qk 𝓘(Real, E) 𝓘(Real, Real) ∞ (fun x : U => ‖x.val‖) := by
    intro x
    exact (contDiffAt_norm Real x.property).contMDiffAt.comp x (contMDiff_subtype_val x)
  have hr : Qk 𝓘(Real, E) (𝓡 n) ∞ radial :=
    ((hn.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul
      contMDiff_subtype_val).codRestrict_sphere _
  let g : E -> F := fun x => if hx : x = 0 then 0 else f (radial ⟨x, hx⟩)
  have hg : Qo Real ∞ g U := by
    intro x hx
    have hs : Qk 𝓘(Real, E) 𝓘(Real, F) ∞ (fun y : U => g y.val) := by
      convert hf.comp hr using 1
      funext y
      exact dif_neg y.property
    exact (contMDiffAt_subtype_iff.mp (hs ⟨x, hx⟩)).contDiffAt.contDiffWithinAt
  have hSU : sphere (0 : E) 1 ⊆ U := fun x hx => ne_zero_of_mem_unit_sphere ⟨x, hx⟩
  obtain ⟨G, V, hG, _, hSV, _, heq⟩ :=
    Poincare.Analysis.do3
      (isCompact_sphere 0 1) U.isOpen hSU g hg
  refine ⟨G, hG, ?_⟩
  intro p
  rw [heq (hSV p.property)]
  have hp : p.val ≠ 0 := ne_zero_of_mem_unit_sphere p
  simp [g, hp, radial]
end Poincare.Manifold.kG
end
section
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare
variable {E F H G M N : Type*}
  [Qb E] [Qd Real E]
  [Qb F] [Qd Real F]
  [Qa H] [Qa G]
  {I : Ql Real E H} {J : Ql Real F G}
  [Qa M] [Qh H M]
  [Qa N] [Qh G N] [T2Space N] [Nonempty M]
omit [T2Space N] [Nonempty M] in
theorem moR {f : M -> N} :
    IsOpen {x | Qp I J ∞ f x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨e, hx, heq⟩
  apply mem_of_superset (e.open_source.mem_nhds hx)
  intro y hy
  exact ⟨e, hy, heq⟩
theorem c0q
    {K : Set M} (hK : Qm K) {f : M -> N} (hinj : InjOn f K)
    (hloc : ∀ x ∈ K, Qp I J ∞ f x) :
    ∃ e : Qe M N,
      K ⊆ e.source ∧ f '' K ⊆ e.target ∧
      EqOn e f e.source ∧
      Qj I J ∞ e e.source ∧
      Qj J I ∞ e.symm e.target := by
  classical
  obtain ⟨V, hVo, hKV, h6w⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hloc x hx).contMDiffAt.continuousAt) (by
      intro x hx
      obtain ⟨e, he, heq⟩ := hloc x hx
      refine ⟨e.source, e.open_source.mem_nhds he, ?_⟩
      intro a ha b hb hab
      exact e.toPartialEquiv.injOn ha hb ((heq ha).symm.trans (hab.trans (heq hb))))
  let U : Opens M := ⟨V ∩ {x | Qp I J ∞ f x},
    hVo.inter moR⟩
  have hKU : K ⊆ U := fun x hx => ⟨hKV hx, hloc x hx⟩
  have moS : InjOn f U := h6w.mono inter_subset_left
  have zuA : IsLocalDiffeomorph I J ∞ (fun x : U => f x) := by
    intro x
    exact (auM I U x).comp J N x.property.2
  let p : PartialEquiv M N := moS.toPartialEquiv f U
  let e : Qe M N :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict p
      (fun x hx => hx.2.contMDiffAt.continuousAt.continuousWithinAt)
      zuA.isOpenMap U.isOpen
  have heq : (e : M -> N) = f := rfl
  have hsource : e.source = U := rfl
  have htarget : e.target = f '' U := rfl
  refine ⟨e, hKU, ?_, fun _ _ => rfl, ?_, ?_⟩
  · rw [htarget]
    exact image_mono hKU
  · intro x hx
    exact hx.2.contMDiffAt.contMDiffWithinAt
  · intro y hy
    let x := e.symm y
    have hx : x ∈ U := e.map_target hy
    have hf : Qp I J ∞ f x := hx.2
    have hfx : f x = y := e.right_inv hy
    have acP : e.symm =ᶠ[𝓝 y] hf.localInverse := by
      have hc : ContinuousAt e.symm y := e.continuousAt_symm hy
      filter_upwards [e.open_target.mem_nhds hy,
        hc.preimage_mem_nhds (hf.localInverse.open_target.mem_nhds
          hf.localInverse_mem_target)] with z hz cd4
      exact (hf.localInverse_left_inv cd4).symm.trans
        (congrArg hf.localInverse (e.right_inv hz))
    have hi : Ja J I ∞ hf.localInverse y := by
      rw [← hfx]
      exact hf.localInverse_contMDiffAt
    exact (hi.congr_of_eventuallyEq acP).contMDiffWithinAt
end Poincare
end
section
open Set
namespace Poincare.Topology
variable {X : Type*} [Qa X]
theorem c3I
    {U V : Set X} (hU : IsOpen U) (hV : IsPreconnected V)
    (cW : Disjoint V (frontier U)) (nZ : (V ∩ U).Nonempty) :
    V ⊆ U := by
  apply hV.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
  · exact disjoint_left.mpr fun x hx hx' => hx' (subset_closure hx)
  · intro x hx
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr fun an3 => Set.disjoint_left.mp cW hx
        (by rw [hU.frontier_eq]; exact ⟨an3, hxU⟩)
  · exact nZ
theorem zuH
    {Omega S A B : Set X} (aoV : IsOpen Omega)
    (hconn : IsConnected Omega) (cW : frontier Omega = S)
    (hA : IsOpen A) (hB : IsOpen B)
    (hcA : IsPreconnected A) (hcB : IsPreconnected B)
    (hdis : Disjoint A B) (hcover : A ∪ B = Sᶜ) :
    Omega = A ∨ Omega = B := by
  have hsub : Omega ⊆ A ∪ B := by
    rw [hcover, ← cW]
    intro x hx hxf
    rw [aoV.frontier_eq] at hxf
    exact hxf.2 hx
  have hav : Disjoint A (frontier Omega) := by
    apply disjoint_left.mpr
    intro x hx hxf
    have hxS : x ∈ Sᶜ := hcover ▸ (Or.inl hx : x ∈ A ∪ B)
    exact hxS (cW ▸ hxf)
  have hbv : Disjoint B (frontier Omega) := by
    apply disjoint_left.mpr
    intro x hx hxf
    have hxS : x ∈ Sᶜ := hcover ▸ (Or.inr hx : x ∈ A ∪ B)
    exact hxS (cW ▸ hxf)
  rcases hconn.isPreconnected.subset_or_subset hA hB hdis hsub with ha | hb
  · left
    apply Subset.antisymm ha
    apply c3I aoV hcA hav
    obtain ⟨x, hx⟩ := hconn.nonempty
    exact ⟨x, ha hx, hx⟩
  · right
    apply Subset.antisymm hb
    apply c3I aoV hcB hbv
    obtain ⟨x, hx⟩ := hconn.nonempty
    exact ⟨x, hb hx, hx⟩
theorem zuG
    {E : Type*} [Qb E] {Omega S A B : Set E}
    (aoV : IsOpen Omega) (hconn : IsConnected Omega)
    (hbounded : Bornology.IsBounded Omega) (cW : frontier Omega = S)
    (hA : IsOpen A) (hB : IsOpen B)
    (hcA : IsPreconnected A) (hcB : IsPreconnected B)
    (hdis : Disjoint A B) (hcover : A ∪ B = Sᶜ)
    (zuI : ¬Bornology.IsBounded B) : Omega = A := by
  rcases zuH aoV hconn cW hA hB hcA hcB
      hdis hcover with h | h
  · exact h
  · exact (zuI (h ▸ hbounded)).elim
end Poincare.Topology
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Manifold.kG.Hemisphere
variable {E : Type*} [Qb E] [Qq Real E] {v : E}
def bcR (r : Real) : Real := (Real.sqrt (r ^ 2 + 1))⁻¹
theorem j61 (r : Real) : 0 < bcR r := by
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
theorem qs0 {r : Real} (hr : 0 < r) : bcR r < 1 := by
  have hs : 1 < Real.sqrt (r ^ 2 + 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  exact (inv_lt_one₀ (by positivity)).mpr hs
theorem j5Y (hv : ‖v‖ = 1) (x : Plane v) :
    ‖(x : E) + v‖ ^ 2 = ‖x‖ ^ 2 + 1 := by
  have hx := Submodule.mem_orthogonal_singleton_iff_inner_left.mp x.property
  simp [norm_add_sq_real, hx, hv]
theorem gNS (hv : ‖v‖ = 1)
    {r : Real} (hr : 0 ≤ r) (x : Plane v) :
    bcR r < ⟪v, (toSphere hv x : E)⟫ ↔ ‖x‖ < r := by
  rw [gNC, bcR, inv_lt_inv₀
    (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr (fqE hv x))]
  have hs := Real.sq_sqrt (show 0 ≤ r ^ 2 + 1 by positivity)
  have hn := j5Y hv x
  constructor <;> intro h <;>
    nlinarith [norm_nonneg x, norm_nonneg ((x : E) + v), Real.sqrt_nonneg (r ^ 2 + 1)]
theorem j5X (hv : ‖v‖ = 1)
    {r : Real} (hr : 0 ≤ r) (x : Plane v) :
    bcR r ≤ ⟪v, (toSphere hv x : E)⟫ ↔ ‖x‖ ≤ r := by
  rw [gNC, bcR, inv_le_inv₀
    (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr (fqE hv x))]
  have hs := Real.sq_sqrt (show 0 ≤ r ^ 2 + 1 by positivity)
  have hn := j5Y hv x
  constructor <;> intro h <;>
    nlinarith [norm_nonneg x, norm_nonneg ((x : E) + v), Real.sqrt_nonneg (r ^ 2 + 1)]
theorem mqs (hv : ‖v‖ = 1) {r : Real} (hr : 0 ≤ r) :
    toSphere hv '' ball (0 : Plane v) r =
      {p : sphere (0 : E) 1 | bcR r < ⟪v, (p : E)⟫} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (gNS hv hr x).mpr (by simpa using hx)
  · intro hp
    have hpos : 0 < ⟪v, (p : E)⟫ := (j61 r).trans hp
    have heq := toSphere_fromSphere hv p hpos
    refine ⟨fromSphere v p, ?_, heq⟩
    rw [mem_ball_zero_iff, ← gNS hv hr, heq]
    exact hp
theorem qpT (hv : ‖v‖ = 1) {r : Real} (hr : 0 ≤ r) :
    toSphere hv '' closedBall (0 : Plane v) r =
      {p : sphere (0 : E) 1 | bcR r ≤ ⟪v, (p : E)⟫} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (j5X hv hr x).mpr (by simpa using hx)
  · intro hp
    have hpos : 0 < ⟪v, (p : E)⟫ := (j61 r).trans_le hp
    have heq := toSphere_fromSphere hv p hpos
    refine ⟨fromSphere v p, ?_, heq⟩
    rw [mem_closedBall, dist_zero_right, ← j5X hv hr, heq]
    exact hp
def gOo (c : Real) : Real := Real.sqrt (4 * (1 + c) / (1 - c))
theorem zGb {c : Real} (hc : -1 < c) (hc1 : c < 1) :
    0 < gOo c := by
  apply Real.sqrt_pos.mpr
  exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
theorem qs1 (hv : ‖v‖ = 1) (x : Plane v) :
    ⟪v, (stereoInvFun hv x : E)⟫ = (‖x‖ ^ 2 - 4) / (‖x‖ ^ 2 + 4) := by
  have hx := Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property
  simp [stereoInvFun_apply, inner_add_right, inner_smul_right, hx, hv, div_eq_mul_inv,
    mul_comm]
theorem qs2 (hv : ‖v‖ = 1)
    {c : Real} (hc : -1 < c) (hc1 : c < 1) (x : Plane v) :
    ⟪v, (stereoInvFun hv x : E)⟫ ≤ c ↔ ‖x‖ ≤ gOo c := by
  rw [qs1, div_le_iff₀ (by positivity : 0 < ‖x‖ ^ 2 + 4)]
  have hden : 0 < 1 - c := by linarith
  have hnonneg : 0 ≤ 4 * (1 + c) / (1 - c) :=
    (div_pos (mul_pos (by norm_num) (by linarith)) hden).le
  have hsq := Real.sq_sqrt hnonneg
  have heq : ‖x‖ ^ 2 - 4 ≤ c * (‖x‖ ^ 2 + 4) ↔
      ‖x‖ ^ 2 ≤ 4 * (1 + c) / (1 - c) := by
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> nlinarith
  rw [heq]
  change _ ↔ ‖x‖ ≤ Real.sqrt (4 * (1 + c) / (1 - c))
  constructor <;> intro h <;>
    nlinarith [norm_nonneg x, Real.sqrt_nonneg (4 * (1 + c) / (1 - c))]
theorem qs3 (hv : ‖v‖ = 1)
    {c : Real} (hc : -1 < c) (hc1 : c < 1) :
    stereoInvFun hv '' closedBall (0 : Plane v) (gOo c) =
      {p : sphere (0 : E) 1 | ⟪v, (p : E)⟫ ≤ c} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (qs2 hv hc hc1 x).mpr (by simpa using hx)
  · intro hp
    change ⟪v, (p : E)⟫ ≤ c at hp
    have hps : p ∈ (stereographic hv).source := by
      intro heq
      have hpv : (p : E) = v := congrArg Subtype.val heq
      have : ⟪v, (p : E)⟫ = 1 := by rw [hpv]; simp [hv]
      linarith
    have heq : stereoInvFun hv (stereographic hv p) = p :=
      (stereographic hv).left_inv hps
    refine ⟨stereographic hv p, ?_, heq⟩
    rw [mem_closedBall, dist_zero_right, ← qs2 hv hc hc1, heq]
    exact hp
theorem zGc (hv : ‖v‖ = 1) {r : Real} (hr : 0 < r) :
    (toSphere hv '' ball (0 : Plane v) r)ᶜ =
      stereoInvFun hv '' closedBall (0 : Plane v) (gOo (bcR r)) := by
  rw [mqs hv hr.le, qs3 hv
    (by linarith [j61 r]) (qs0 hr)]
  ext p
  simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
variable {n : Nat} [Fact (Module.finrank Real E = n + 1)]
theorem zGd (hv : ‖v‖ = 1) :
    Qk 𝓘(Real, Plane v) (𝓡 n) ∞ (stereoInvFun hv) := by
  exact ((contDiff_stereoInvFunAux (v := v)).comp
    (Plane v).subtypeL.contDiff).contMDiff.codRestrict_sphere _
theorem zGe (hv : ‖v‖ = 1) :
    Qj (𝓡 n) 𝓘(Real, Plane v) ∞ (stereographic hv)
      (stereographic hv).source := by
  apply contDiffOn_stereoToFun.contMDiffOn.comp contMDiff_coe_sphere.contMDiffOn
  intro p hp heq
  apply hp
  apply Subtype.ext
  exact ((inner_eq_one_iff_of_norm_eq_one hv (norm_eq_of_mem_sphere p)).mp heq).symm
end Poincare.Manifold.kG.Hemisphere
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG
private abbrev E3 := Qc Real (Fin 3)
private abbrev Plane (v : E3) := Hemisphere.Plane v
private def dG8 (u : Real) : Real :=
  Real.smoothTransition (4 * u - 1) * (1 - Real.smoothTransition (2 * u - 2))
private theorem zJc (u : Real) : 0 ≤ dG8 u :=
  mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))
private theorem zJd (u : Real) : dG8 u ≤ 1 := by
  calc
    _ ≤ 1 * (1 - Real.smoothTransition (2 * u - 2)) :=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    _ ≤ 1 := by linarith [Real.smoothTransition.nonneg (2 * u - 2)]
private theorem quf {u : Real} (hu : u ≤ 1 / 4) :
    dG8 u = 0 := by
  simp [dG8, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * u - 1 ≤ 0)]
private theorem zJe {u : Real} (hu : 3 / 2 ≤ u) :
    dG8 u = 0 := by
  simp [dG8, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * u - 2)]
private theorem zJf {u : Real} (hu : u ∈ Icc (1 / 2) 1) :
    dG8 u = 1 := by
  simp [dG8,
    Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 4 * u - 1),
    Real.smoothTransition.zero_of_nonpos (by linarith [hu.2] : 2 * u - 2 ≤ 0)]
private def dWx (u : Real) : Real :=
  (1 - dG8 u) + dG8 u * u
private theorem mtG (u : Real) : 0 < dWx u := by
  by_cases hu : u ≤ 1 / 4
  · simp [dWx, quf hu]
  have hw0 := zJc u
  have hw1 := zJd u
  have hmul := mul_nonneg hw0 (show 0 ≤ u - 1 / 4 by linarith)
  dsimp only [dWx]
  nlinarith
private theorem zJg : Qf Real ∞ dWx := by
  have hw : Qf Real ∞ dG8 :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  exact (contDiff_const.sub hw).add (hw.mul contDiff_id)
private def qug {v : E3} (hv : ‖v‖ = 1)
    (k : Real → Real) (hk : Qf Real ∞ k) (hkpos : ∀ t, 0 < k t) :
    Qg (𝓡 3) (𝓡 3) E3 E3 ∞ := by
  let P : Qg 𝓘(Real, Real × Plane v) 𝓘(Real, Real × Plane v)
      (Real × Plane v) (Real × Plane v) ∞ := {
    toEquiv := {
      toFun := fun z => (z.1, k z.1 • z.2)
      invFun := fun z => (z.1, (k z.1)⁻¹ • z.2)
      left_inv := by intro z; simp [smul_smul, (hkpos z.1).ne']
      right_inv := by intro z; simp [smul_smul, (hkpos z.1).ne'] }
    contMDiff_toFun :=
      (contDiff_fst.prodMk ((hk.comp contDiff_fst).smul contDiff_snd)).contMDiff
    contMDiff_invFun :=
      (contDiff_fst.prodMk (((hk.inv (fun t => (hkpos t).ne')).comp contDiff_fst).smul
        contDiff_snd)).contMDiff }
  let H := (Poincare.Geometry.Euclidean.aDg hv).toDiffeomorph
  exact (H.symm.trans P).trans H
private theorem zJh {v : E3} (hv : ‖v‖ = 1)
    (k : Real → Real) (hk : Qf Real ∞ k) (hkpos : ∀ t, 0 < k t)
    (t : Real) (x : Plane v) :
    qug hv k hk hkpos (t • v + (x : E3)) =
      t • v + (k t • x : Plane v) := by
  let H := (Poincare.Geometry.Euclidean.aDg hv).toDiffeomorph
  change H ((H.symm (H (t, x))).1, k (H.symm (H (t, x))).1 • (H.symm (H (t, x))).2) = _
  rw [H.symm_apply_apply]
  rfl
theorem zJi {v : E3} (hv : ‖v‖ = 1)
    (c : Real) {r : Real} (hr : 0 < r) :
    ∃ D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ y, inner Real v (D y) = inner Real v y) ∧
      (∀ y, inner Real v y ≤ c + r ^ 2 / 4 → D y = y) ∧
      (∀ y, c + 3 * r ^ 2 / 2 ≤ inner Real v y → D y = y) ∧
      (∀ x : Plane v, ‖x‖ ≤ r →
        D ((x : E3) + (c + ‖x‖ ^ 2) • v) =
          ((Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ • x : Plane v) +
            (c + ‖x‖ ^ 2) • v) ∧
      ∀ (q : Plane v) (ρ : Real), ‖q‖ = 1 → 0 < ρ →
        r ^ 2 / 2 ≤ ρ ^ 2 → ρ ^ 2 ≤ r ^ 2 →
        D ((ρ • q : Plane v) + (c + ρ ^ 2) • v) =
          (r • q : Plane v) + (c + ρ ^ 2) • v := by
  let u : Real → Real := fun t => (t - c) / r ^ 2
  let k : Real → Real := fun t => (Real.sqrt (dWx (u t)))⁻¹
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hu : Qf Real ∞ u := (contDiff_id.sub contDiff_const).div_const _
  have hbase : Qf Real ∞ (fun t => dWx (u t)) :=
    zJg.comp hu
  have hk : Qf Real ∞ k := by
    apply ContDiff.inv _ (fun t => (Real.sqrt_pos.mpr (mtG _)).ne')
    exact hbase.sqrt (fun t => (mtG _).ne')
  have hkpos (t : Real) : 0 < k t :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mtG _))
  let D := qug hv k hk hkpos
  have jU (t : Real) (x : Plane v) :
      D (t • v + (x : E3)) = t • v + (k t • x : Plane v) :=
    zJh hv k hk hkpos t x
  have hdecomp (y : E3) :
      inner Real v y • v + ((Plane v).orthogonalProjectionOnto y : E3) = y :=
    (Poincare.Geometry.Euclidean.aDg hv).apply_symm_apply y
  have hfix (y : E3) (djw : k (inner Real v y) = 1) : D y = y := by
    nth_rw 1 [← hdecomp y]
    rw [jU, djw, one_smul, hdecomp]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    nth_rw 1 [← hdecomp y]
    rw [jU]
    exact Poincare.Geometry.Euclidean.cF8 hv
      (inner Real v y, k (inner Real v y) • (Plane v).orthogonalProjectionOnto y)
  · intro y hy
    apply hfix
    have hlu : u (inner Real v y) ≤ 1 / 4 := (div_le_iff₀ hr2).mpr (by linarith)
    simp [k, dWx, quf hlu]
  · intro y hy
    apply hfix
    have hlu : 3 / 2 ≤ u (inner Real v y) := (le_div_iff₀ hr2).mpr (by linarith)
    simp [k, dWx, zJe hlu]
  · intro x hx
    have hxu : ‖x‖ ^ 2 / r ^ 2 ≤ 1 := by
      apply (div_le_iff₀ hr2).mpr
      simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg x) hr.le).mpr hx
    have aiL : dG8 (‖x‖ ^ 2 / r ^ 2) =
        cDp (‖x‖ ^ 2 / r ^ 2) := by
      rw [dG8,
        Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (‖x‖ ^ 2 / r ^ 2) - 2 ≤ 0)]
      simp [cDp]
    have hkx : k (c + ‖x‖ ^ 2) =
        (Real.sqrt (b2N (‖x‖ ^ 2 / r ^ 2)))⁻¹ := by
      simp only [k, u, add_sub_cancel_left, dWx, aiL, b2N]
    rw [add_comm, jU, hkx, add_comm]
  · intro q ρ _ hρ hρlo hρhi
    have huρ : u (c + ρ ^ 2) ∈ Icc (1 / 2) 1 := by
      dsimp [u]
      constructor
      · apply (le_div_iff₀ hr2).mpr
        linarith
      · apply (div_le_iff₀ hr2).mpr
        linarith
    have zJk : dWx (u (c + ρ ^ 2)) = ρ ^ 2 / r ^ 2 := by
      rw [dWx, zJf huρ]
      simp [u]
    have yT : Real.sqrt (dWx (u (c + ρ ^ 2))) = ρ / r := by
      rw [zJk, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le, Real.sqrt_sq hr.le]
    have hkr : k (c + ρ ^ 2) * ρ = r := by
      dsimp only [k]
      rw [yT]
      field_simp
    rw [add_comm, jU, smul_smul, hkr, add_comm]
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.kG
def gOx (z : Real) : Real :=
  if hz : 0 ≤ z ∧ z < 1 then Classical.choose (mtF hz.1 hz.2)
  else z
theorem j7g {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    gOx z ∈ Ico (0 : Real) (1 / 2) ∧
      bnh (gOx z) = z := by
  rw [gOx, dif_pos ⟨hz, hz1⟩]
  exact (Classical.choose_spec (mtF hz hz1)).1
theorem quh {z u : Real} (hz : 0 ≤ z) (hz1 : z < 1)
    (hu : u ∈ Ico (0 : Real) (1 / 2)) (heq : bnh u = z) :
    gOx z = u :=
  (mtF hz hz1).unique (j7g hz hz1) ⟨hu, heq⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
namespace Poincare.Manifold.kG
def bYq (z : Real) : Real :=
  if h : 0 ≤ z ∧ z < 1 then
    Classical.choose (mwi h.1 h.2)
  else 1
theorem iJo {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    0 ≤ bYq z ∧ bpl z (bYq z) = 1 := by
  rw [bYq, dif_pos ⟨hz, hz1⟩]
  exact (Classical.choose_spec (mwi hz hz1)).1
theorem mwf {z t : Real} (hz : 0 ≤ z) (hz1 : z < 1)
    (ht : 0 ≤ t) (heq : bpl z t = 1) : bYq z = t := by
  exact (mwi hz hz1).unique
    (iJo hz hz1) ⟨ht, heq⟩
theorem j8a {z : Real} (hz : 0 ≤ z) (hz1 : z < 1) :
    1 ≤ bYq z :=
  qyI hz1
    (iJo hz hz1).1 (iJo hz hz1).2
theorem mwb {z : Real} (hz : z ≤ 1 / 3) : bYq z = 1 := by
  by_cases hz0 : 0 ≤ z
  · apply mwf hz0 (by linarith) zero_le_one
    have hw : Real.smoothTransition (4 * 1 ^ 2 / (1 ^ 2 + z) - 2) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hd : 0 < (1 : Real) ^ 2 + z := by positivity
      have : 3 ≤ (4 : Real) * 1 ^ 2 / (1 ^ 2 + z) :=
        (le_div_iff₀ hd).mpr (by nlinarith)
      linarith
    unfold bpl
    rw [hw]
    ring
  · simp [bYq, hz0]
theorem zRX {z : Real} (hz1 : z < 1) :
    Qz Real ∞ bYq z := by
  by_cases cy5 : z < 1 / 3
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds cy5] with y hy
    exact mwb hy.le
  have hz : 0 < z := by linarith
  let t := bYq z
  have ht : 1 ≤ t := j8a hz.le hz1
  have hden : t ^ 2 + z ≠ 0 := by positivity
  let f : Real × Real → Real := fun u => bpl u.1 u.2
  have hf : Qz Real ∞ f (z, t) := zRV hden
  have hpartial : fderiv Real f (z, t) ∘L ContinuousLinearMap.inr Real Real Real =
      fderiv Real (bpl z) t := by
    have he : Qy Real (fun u : Real => (z, u)) t :=
      (differentiableAt_const z).prodMk differentiableAt_id
    have hde : fderiv Real (fun u : Real => (z, u)) t =
        ContinuousLinearMap.inr Real Real Real := by
      have hd : Qn (fun u : Real => (z, u))
          (ContinuousLinearMap.inr Real Real Real) t := by
        have hc : Qn (fun _ : Real => z) (0 : Real →L[Real] Real) t :=
          hasFDerivAt_const z t
        have hi : Qn (fun u : Real => u)
            (ContinuousLinearMap.id Real Real) t := hasFDerivAt_id t
        simpa only [id_eq, ContinuousLinearMap.inr] using
          hc.prodMk hi
      exact hd.fderiv
    rw [← hde, ← fderiv_comp t (hf.differentiableAt (by simp)) he]
    rfl
  have hinv : (fderiv Real f (z, t) ∘L ContinuousLinearMap.inr Real Real Real).IsInvertible := by
    rw [hpartial]
    have hd : deriv (bpl z) t ≠ 0 :=
      (qyH hz.le hz1 ht).ne'
    have hbij : Bijective (fderiv Real (bpl z) t) := by
      constructor
      · intro x y hxy
        simp only [fderiv_eq_deriv_mul] at hxy
        exact mul_left_cancel₀ hd hxy
      · intro y
        refine ⟨y / deriv (bpl z) t, ?_⟩
        rw [fderiv_eq_deriv_mul]
        exact mul_div_cancel₀ y hd
    exact ⟨ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
  let ψ := hf.implicitFunction (by simp) hinv
  have hψ : ContDiffAt Real ∞ ψ z := hf.contDiffAt_implicitFunction (by simp) hinv
  have hψz : ψ z = t := hf.implicitFunction_apply_self (by simp) hinv
  have hψeq : ∀ᶠ y in 𝓝 z, bpl y (ψ y) = 1 := by
    simpa only [f, t, (iJo hz.le hz1).2] using
      hf.eventually_apply_implicitFunction (by simp) hinv
  have dOz : ∀ᶠ y in 𝓝 z, 0 < ψ y :=
    hψ.continuousAt.eventually (lt_mem_nhds (show 0 < ψ z by rw [hψz]; linarith))
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hψeq, dOz, gt_mem_nhds hz1, lt_mem_nhds hz] with y he hy hy1 hy0
  exact mwf hy0.le hy1 hy.le he
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.ahp
open Poincare.Geometry.Manifold
open Poincare.Geometry.Manifold.ahV
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
local notation "IR" => 𝓘(Real, Real)
local notation "IR2" => 𝓘(Real, Real × Real)
theorem muL
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    (v : E3) (F : Qe (Real × Real) S2)
    (hF : Qj IR2 (𝓡 2) ∞ F F.source) :
    Qj IR2 𝓘(Real, (Real ∙ v)ᗮ) ∞
      (fun z => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F z))) F.source :=
  ((Real ∙ v)ᗮ.orthogonalProjectionOnto.contMDiff.comp hg.contMDiff).comp_contMDiffOn hF
theorem zMq
    {g : S2 → E3} (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {v : E3} (hv : ‖v‖ = 1) (F : Qe (Real × Real) S2)
    {a b δ c : Real} (hsource : F.source = Ioo a b ×ˢ Ioo (-δ) δ)
    (hF : Qj IR2 (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) IR2 ∞ F.symm F.target)
    (ju : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo (-δ) δ,
      inner Real v (g (F (s, t))) = c + t)
    (t : Real) (ht : t ∈ Ioo (-δ) δ) :
    let q : Real → (Real ∙ v)ᗮ :=
      fun s => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (s, t)))
    Qj IR 𝓘(Real, (Real ∙ v)ᗮ) ∞ q (Ioo a b) ∧
      InjOn q (Ioo a b) ∧
      ∀ s ∈ Ioo a b, Injective (mfderiv IR 𝓘(Real, (Real ∙ v)ᗮ) q s) := by
  dsimp only
  let U : Opens Real := ⟨Ioo a b, isOpen_Ioo⟩
  have hst (s : U) : ((s : Real), t) ∈ F.source := by
    rw [hsource]
    exact ⟨s.property, ht⟩
  have hpair : Qk IR IR2 ∞ (fun s : U => ((s : Real), t)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_subtype_val.prodMk contMDiff_const
  have mpI (s : U) :
      Injective (mfderiv IR IR2 (fun s : U => ((s : Real), t)) s) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    rw [mfderiv_prodMk ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) s)
      mdifferentiableAt_const, a6g, mfderiv_const]
    intro x y hxy
    exact congrArg Prod.fst hxy
  let k : U → S2 := fun s => F ((s : Real), t)
  have hk : Qk IR (𝓡 2) ∞ k := by
    intro s
    exact (hF.contMDiffAt (F.open_source.mem_nhds (hst s))).comp s (hpair s)
  have hki : Injective k := by
    intro s u hsu
    exact Subtype.ext (congrArg Prod.fst (F.injOn (hst s) (hst u) hsu))
  have hFD : F.MDifferentiable IR2 (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have hkd (s : U) : Injective (mfderiv IR (𝓡 2) k s) := by
    change Injective (mfderiv IR (𝓡 2) (F ∘ fun s : U => ((s : Real), t)) s)
    rw [mfderiv_comp s (hFD.mdifferentiableAt (hst s))
      (hpair.mdifferentiable (by simp) s)]
    exact (hFD.mfderiv_bijective (hst s)).1.comp (mpI s)
  have hgk : Qk IR (𝓡 3) ∞ (g ∘ k) := hg.contMDiff.comp hk
  have cyg (s : U) : inner Real v ((g ∘ k) s) = c + t := ju s s.property t ht
  have zMt (s : U) : Injective (mfderiv IR (𝓡 3) (g ∘ k) s) := by
    rw [mfderiv_comp s (hg.contMDiff.mdifferentiable (by simp) (k s))
      (hk.mdifferentiable (by simp) s)]
    exact (ccE hg (k s)).comp (hkd s)
  have hpi := g6c hv cyg (hg.isEmbedding.injective.comp hki)
  have hpd := jeb hv hgk cyg zMt
  let q : Real → (Real ∙ v)ᗮ :=
    fun s => (Real ∙ v)ᗮ.orthogonalProjectionOnto (g (F (s, t)))
  have hq : Qj IR 𝓘(Real, (Real ∙ v)ᗮ) ∞ q (Ioo a b) := by
    intro s hs
    have hsF : (s, t) ∈ F.source := by rw [hsource]; exact ⟨hs, ht⟩
    exact ((muL hg v F hF).contMDiffAt
      (F.open_source.mem_nhds hsF)).comp s
      (((contDiff_id.prodMk (contDiff_const (c := t))).contMDiff) s) |>.contMDiffWithinAt
  refine ⟨hq, ?_, ?_⟩
  · intro s hs u hu hsu
    have heq : (⟨s, hs⟩ : U) = ⟨u, hu⟩ := hpi hsu
    exact congrArg Subtype.val heq
  · intro s hs
    have hd := hpd (⟨s, hs⟩ : U)
    change Injective (mfderiv IR 𝓘(Real, (Real ∙ v)ᗮ) (fun s : U => q s) ⟨s, hs⟩) at hd
    rw [djr U q
      ((hq.contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt (by simp))] at hd
    exact hd
end Poincare.Manifold.kG.ahp
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle
private abbrev E2 := Qc Real (Fin 2)
private abbrev E3 := Qc Real (Fin 3)
def vector (x y z : Real) : E3 := WithLp.toLp 2 ![x, y, z]
@[simp] theorem c3L (x y z : Real) : vector x y z 0 = x := rfl
@[simp] theorem drX (x y z : Real) : vector x y z 1 = y := rfl
@[simp] theorem cKR (x y z : Real) : vector x y z 2 = z := rfl
theorem bBd (q : E2) : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
def cKV : Set E2 := {q | (q 0) ^ 2 + (q 1 - 1 / 2) ^ 2 < 1}
def b2M (σ : Real) (q : E2) : E3 :=
  vector (σ * Real.sqrt (1 - (q 0) ^ 2 - (q 1 - 1 / 2) ^ 2))
    (q 0) ((q 0) ^ 2 + (q 1) ^ 2 - 5 / 4)
theorem zCb : IsOpen cKV :=
  isOpen_lt (by fun_prop) continuous_const
theorem zCa (σ : Real) : Qo Real ∞ (b2M σ) cKV := by
  have hs : Qo Real ∞
      (fun q : E2 => Real.sqrt (1 - (q 0) ^ 2 - (q 1 - 1 / 2) ^ 2)) cKV :=
    (by fun_prop : ContDiff Real ∞
      (fun q : E2 => 1 - (q 0) ^ 2 - (q 1 - 1 / 2) ^ 2)).contDiffOn.sqrt
      (fun q hq => ne_of_gt (by change (q 0)^2 + (q 1 - 1/2)^2 < 1 at hq; linarith))
  have hvec (x y z : Real) : vector x y z =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 +
        z • EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [vector]
  unfold b2M
  simp only [hvec]
  exact (((contDiffOn_const.mul hs).smul contDiffOn_const).add
    (((EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.contDiffOn).smul
      contDiffOn_const)).add
    ((by fun_prop : ContDiff Real ∞
      (fun q : E2 => (q 0) ^ 2 + (q 1) ^ 2 - 5 / 4)).contDiffOn.smul contDiffOn_const)
theorem j6n (σ : Real) (q : E2) : b2M σ q 2 = ‖q‖ ^ 2 - 5 / 4 := by
  simp [b2M, bBd]
theorem quH {σ : Real} (hσ : σ ^ 2 = 1) {q : E2}
    (hq : q ∈ cKV) :
    (b2M σ q 0) ^ 2 = 1 - (q 0) ^ 2 - (q 1 - 1 / 2) ^ 2 := by
  have hpos : 0 ≤ 1 - (q 0) ^ 2 - (q 1 - 1 / 2) ^ 2 := by
    change (q 0)^2 + (q 1 - 1/2)^2 < 1 at hq
    linarith
  change (σ * Real.sqrt _) ^ 2 = _
  rw [mul_pow, hσ, one_mul, Real.sq_sqrt hpos]
theorem quI {σ : Real} (hσ : σ ^ 2 = 1) {q : E2}
    (hq : q ∈ cKV) :
    b2M σ q 2 + (b2M σ q 0) ^ 2 + 1 / 2 = q 1 := by
  rw [quH hσ hq]
  simp only [b2M, cKR]
  ring
theorem qre {σ : Real} (hσ : σ ^ 2 = 1) {q : E2}
    (hq : q ∈ cKV) : polynomial (b2M σ q) = 1 := by
  have fO := quH hσ hq
  have hinv := quI hσ hq
  unfold polynomial
  have hz : b2M σ q 2 + (b2M σ q 0)^2 = q 1 - 1/2 := by linarith
  rw [hz, fO]
  simp [b2M]
  ring
theorem zJS :
    closedBall (0 : E2) (Real.sqrt (1 / 8)) ⊆ cKV := by
  intro q hq
  have hn := mem_closedBall_zero_iff.mp hq
  have hs : (q 0)^2 + (q 1)^2 ≤ 1/8 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1/8)
    rw [← bBd]
    nlinarith [norm_nonneg q, Real.sqrt_nonneg (1/8)]
  change (q 0)^2 + (q 1 - 1/2)^2 < 1
  have hy : -(1/2 : Real) < q 1 := by nlinarith [sq_nonneg (q 0)]
  nlinarith
def f3h (p : E3) : E2 := WithLp.toLp 2 ![p 1, p 2 + (p 0)^2 + 1/2]
theorem zCd : Qf Real ∞ f3h := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i
  · change Qf Real ∞ (fun p : E3 => p 1)
    fun_prop
  · change Qf Real ∞ (fun p : E3 => p 2 + (p 0)^2 + 1/2)
    fun_prop
theorem zCe {σ : Real} (hσ : σ^2 = 1) {q : E2}
    (hq : q ∈ cKV) : f3h (b2M σ q) = q := by
  ext i
  fin_cases i
  · rfl
  · exact quI hσ hq
theorem mrl {p : E3} (hp : polynomial p = 1) :
    ‖f3h p‖ ^ 2 = p 2 + 5/4 := by
  rw [bBd]
  change (p 1)^2 + (p 2 + (p 0)^2 + 1/2)^2 = _
  unfold polynomial at hp
  nlinarith
theorem quJ {σ : Real} (hσ : σ ^ 2 = 1) :
    b2M σ '' closedBall (0 : E2) (Real.sqrt (1/8)) =
      {p | polynomial p = 1 ∧ p 2 ≤ -9/8 ∧ 0 ≤ σ * p 0} := by
  apply Subset.antisymm
  · rintro p ⟨q, hq, rfl⟩
    refine ⟨qre hσ (zJS hq), ?_, ?_⟩
    · rw [j6n]
      have hn := mem_closedBall_zero_iff.mp hq
      nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1/8),
        norm_nonneg q, Real.sqrt_nonneg (1/8)]
    · change 0 ≤ σ * (σ * Real.sqrt _)
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact Real.sqrt_nonneg _
  · intro p hp
    let q := f3h p
    have hq : q ∈ closedBall (0 : E2) (Real.sqrt (1/8)) := by
      rw [mem_closedBall_zero_iff]
      have hn : ‖q‖^2 = p 2 + 5/4 := mrl hp.1
      nlinarith [hp.2.1, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 1/8),
        norm_nonneg q, Real.sqrt_nonneg (1/8)]
    refine ⟨q, hq, ?_⟩
    have hp' := hp.1
    unfold polynomial at hp'
    have hr : 1 - (q 0)^2 - (q 1 - 1/2)^2 = (p 0)^2 := by
      change 1 - (p 1)^2 - (p 2 + (p 0)^2 + 1/2 - 1/2)^2 = _
      nlinarith
    have hx : b2M σ q 0 = p 0 := by
      change σ * Real.sqrt _ = _
      rw [hr, Real.sqrt_sq_eq_abs]
      rcases sq_eq_one_iff.mp hσ with hσ | hσ
      · rw [hσ] at hp ⊢
        have hn : 0 ≤ p 0 := by simpa only [one_mul] using hp.2.2
        rw [one_mul, abs_of_nonneg hn]
      · rw [hσ] at hp ⊢
        have hn : p 0 ≤ 0 := by linarith [hp.2.2]
        rw [abs_of_nonpos hn]
        ring
    ext i
    fin_cases i
    · exact hx
    · rfl
    · change b2M σ q 2 = p 2
      rw [j6n, mrl hp.1]
      ring
end Poincare.Manifold.kG.Saddle
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qc Real (Fin 3)
def shear (b : Real) : Qg (𝓡 3) (𝓡 3) E3 E3 ∞ where
  toFun p := p + ((p 0)^2 + (p 1)^2 + b * p 0) • EuclideanSpace.single 2 1
  invFun p := p - ((p 0)^2 + (p 1)^2 + b * p 0) • EuclideanSpace.single 2 1
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp
  contMDiff_toFun := (contDiff_id.add
    ((by fun_prop : ContDiff Real ∞ (fun p : E3 => (p 0)^2 + (p 1)^2 + b * p 0)).smul
      contDiff_const)).contMDiff
  contMDiff_invFun := by
    change Qk (𝓡 3) (𝓡 3) ∞
      (fun p : E3 => p - ((p 0)^2 + (p 1)^2 + b * p 0) • EuclideanSpace.single 2 1)
    exact (contDiff_id.sub
      ((by fun_prop : ContDiff Real ∞ (fun p : E3 => (p 0)^2 + (p 1)^2 + b * p 0)).smul
        contDiff_const)).contMDiff
theorem f3L (b : Real) (p : E3) :
    shear b p = p + ((p 0)^2 + (p 1)^2 + b * p 0) • EuclideanSpace.single 2 1 := rfl
theorem f3M (b : Real) (p : E3) :
    (shear b).symm p = p - ((p 0)^2 + (p 1)^2 + b * p 0) •
      EuclideanSpace.single 2 1 := rfl
@[simp] theorem zJV (b : Real) (p : E3) : shear b p 0 = p 0 := by
  rw [f3L]
  simp
@[simp] theorem zJW (b : Real) (p : E3) : shear b p 1 = p 1 := by
  rw [f3L]
  simp
@[simp] theorem mtO (b : Real) (p : E3) :
    shear b p 2 = p 2 + (p 0)^2 + (p 1)^2 + b * p 0 := by
  rw [f3L]
  simp
  ring
@[simp] theorem zJX (b : Real) (p : E3) : (shear b).symm p 0 = p 0 := by
  rw [f3M]
  simp
@[simp] theorem zJY (b : Real) (p : E3) : (shear b).symm p 1 = p 1 := by
  rw [f3M]
  simp
@[simp] theorem zJZ (b : Real) (p : E3) :
    (shear b).symm p 2 = p 2 - ((p 0)^2 + (p 1)^2 + b * p 0) := by
  rw [f3M]
  simp
def polynomial (b : Real) (p : E3) : Real :=
  (p 0)^2 + (p 1)^2 + (p 2 - ((p 0)^2 + (p 1)^2 + b * p 0))^2
theorem gOz (b : Real) (p : E3) :
    ‖(shear b).symm p‖^2 = polynomial b p := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, polynomial,
    Real.norm_eq_abs, sq_abs]
private theorem gOA (b : Real) (p : E3) (K : Set E3) :
    p ∈ shear b '' K ↔ (shear b).symm p ∈ K := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [Diffeomorph.symm_apply_apply] using hq
  · intro hp
    exact ⟨(shear b).symm p, hp, (shear b).apply_symm_apply p⟩
theorem mrG (b : Real) :
    shear b '' closedBall (0 : E3) 1 = {p | polynomial b p ≤ 1} := by
  ext p
  rw [gOA, mem_closedBall_zero_iff]
  change ‖(shear b).symm p‖ ≤ 1 ↔ polynomial b p ≤ 1
  rw [← gOz]
  constructor <;> intro h <;> nlinarith [norm_nonneg ((shear b).symm p)]
theorem mrH (b : Real) :
    shear b '' ball (0 : E3) 1 = {p | polynomial b p < 1} := by
  ext p
  rw [gOA, mem_ball_zero_iff]
  change ‖(shear b).symm p‖ < 1 ↔ polynomial b p < 1
  rw [← gOz]
  constructor <;> intro h <;> nlinarith [norm_nonneg ((shear b).symm p)]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped ContDiff Topology
namespace Poincare.Manifold.kG
variable {E : Type*} [Qb E] [Qd Real E]
theorem zXT
    {h b : E -> Real} {x : E} (hh : Qy Real h x)
    (hb : Qy Real b x) {t : Real}
    (cQ : |t| * ‖fderiv Real b x‖ < ‖fderiv Real h x‖) :
    fderiv Real (fun y => h y + t * b y) x ≠ 0 := by
  have hd : Qn (fun y => h y + t * b y)
      (fderiv Real h x + t • fderiv Real b x) x :=
    hh.hasFDerivAt.add (hb.hasFDerivAt.const_mul t)
  rw [hd.fderiv]
  intro heq
  have heq' : fderiv Real h x = -(t • fderiv Real b x) := eq_neg_of_add_eq_zero_left heq
  have hnorm := congrArg norm heq'
  rw [norm_neg, norm_smul, Real.norm_eq_abs] at hnorm
  linarith
theorem zXU
    {h b : E -> Real} (hh : Qf Real ∞ h) (hb : Qf Real ∞ b)
    {K : Set E} (hK : Qm K) (l7 : ∀ x ∈ K, fderiv Real h x ≠ 0) :
    ∃ δ > 0, ∀ t : Real, |t| < δ ->
      ∀ x ∈ K, fderiv Real (fun y => h y + t * b y) x ≠ 0 := by
  by_cases hne : K.Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := hK.exists_isMinOn hne
      (hh.continuous_fderiv (by simp)).norm.continuousOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (hb.continuous_fderiv (by simp)).continuousOn
    let C := max B 0 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hm : 0 < ‖fderiv Real h x0‖ := norm_pos_iff.mpr (l7 x0 hx0)
    refine ⟨‖fderiv Real h x0‖ / C, div_pos hm hC, fun t ht x hx => ?_⟩
    apply zXT
      (hh.differentiable (by simp) x) (hb.differentiable (by simp) x)
    have hBx : ‖fderiv Real b x‖ ≤ C := by
      exact (hB x hx).trans ((le_max_left B 0).trans (by dsimp [C]; linarith))
    calc
      |t| * ‖fderiv Real b x‖ ≤ |t| * C := mul_le_mul_of_nonneg_left hBx (abs_nonneg t)
      _ < ‖fderiv Real h x0‖ := (lt_div_iff₀ hC).mp ht
      _ ≤ ‖fderiv Real h x‖ := hmin hx
  · exact ⟨1, zero_lt_one, fun _ _ x hx => (hne ⟨x, hx⟩).elim⟩
theorem zXG [Jf E]
    {χ : E -> Real} (hχ : Qf Real ∞ χ) (hχc : Je χ) :
    ∃ δ > 0, ∀ a : E, ‖a‖ < δ ->
      ∃ e : E ≃ₜ E,
        (∀ x, e x = x + χ x • a) ∧
        Qf Real ∞ e ∧ Qf Real ∞ e.symm ∧
        (∀ x, χ x = 1 -> e x = x + a) ∧
        (∀ x, x ∉ tsupport χ -> e x = x) := by
  obtain ⟨B, hB⟩ := hχc.isCompact.exists_bound_of_continuousOn
    (hχ.continuous_fderiv (by simp)).continuousOn
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / (2 * C), by positivity, fun a ha => ?_⟩
  have hs : Qf Real ∞ (fun x => x + χ x • a) :=
    contDiff_id.add (hχ.smul contDiff_const)
  have lZ (x : E) :
      ‖fderiv Real (fun y => y + χ y • a) x - ContinuousLinearMap.id Real E‖ ≤
        (1 / 2 : Real) := by
    by_cases hx : x ∈ tsupport χ
    · have hd := (hasFDerivAt_id x).add
        ((hχ.differentiable (by simp) x).hasFDerivAt.smul_const a)
      change Qn (fun y => y + χ y • a)
        (ContinuousLinearMap.id Real E + (fderiv Real χ x).smulRight a) x at hd
      rw [hd.fderiv, add_sub_cancel_left, ContinuousLinearMap.norm_smulRight_apply]
      have hBx : ‖fderiv Real χ x‖ ≤ C :=
        (hB x hx).trans ((le_max_left B 0).trans (by dsimp [C]; linarith))
      have ha' : C * ‖a‖ < 1 / 2 := by
        have h := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp ha
        nlinarith
      exact (mul_le_mul_of_nonneg_right hBx (norm_nonneg a)).trans ha'.le
    · have heq : (fun y => y + χ y • a) =ᶠ[𝓝 x] id := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
        simp only [Pi.zero_apply] at hy
        simp [hy]
      rw [heq.fderiv_eq, fderiv_id, sub_self, norm_zero]
      norm_num
  obtain ⟨e, he, hes, hei⟩ :=
    Poincare.Analysis.Calculus.guL hs
      (by norm_num : (1 / 2 : NNReal) < 1) (by simpa using lZ)
  refine ⟨e, fun x => congrFun he x, hes, hei, ?_, ?_⟩
  · intro x hx
    simp [he, hx]
  · intro x hx
    simp [he, image_eq_zero_of_notMem_tsupport hx]
theorem qAJ [FiniteDimensional Real E]
    {h : E -> Real} (hh : Qf Real ∞ h) (p : E)
    {r R : Real} (hr : 0 < r) (hrR : r < R)
    (l7 : ∀ x ∈ closedBall p R \ ball p r, fderiv Real h x ≠ 0) :
    ∃ χ : E -> Real, Qf Real ∞ χ ∧ Je χ ∧
      EqOn χ 1 (closedBall p r) ∧ tsupport χ ⊆ closedBall p R ∧
      ∃ δ > 0, ∀ t : Real, |t| < δ ->
        (∀ x, fderiv Real (fun y => h y + t * χ y) x = 0 ↔
          fderiv Real h x = 0) ∧
        EqOn (fun x => h x + t * χ x) (fun x => h x + t) (closedBall p r) ∧
        EqOn (fun x => h x + t * χ x) h (closedBall p R)ᶜ := by
  let χ : ContDiffBump p := ⟨r, R, hr, hrR⟩
  obtain ⟨δ, hδ, zXV⟩ := zXU
    hh χ.contDiff ((isCompact_closedBall p R).diff isOpen_ball) l7
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, ?_, ?_, δ, hδ, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    exact χ.one_of_mem_closedBall hx
  · rw [χ.tsupport_eq]
  · intro x
    by_cases hx : x ∈ ball p r
    · have heq : (fun y => h y + t * χ y) =ᶠ[𝓝 x] (fun y => h y + t) := by
        filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
        simp only [Pi.one_apply] at hy
        simp [hy]
      rw [heq.fderiv_eq, fderiv_add_const]
    · by_cases hxR : x ∈ closedBall p R
      · exact iff_of_false (zXV t ht x ⟨hxR, hx⟩) (l7 x ⟨hxR, hx⟩)
      · have hxχ : x ∉ tsupport χ := by rwa [χ.tsupport_eq]
        have heq : (fun y => h y + t * χ y) =ᶠ[𝓝 x] h := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxχ] with y hy
          simp only [Pi.zero_apply] at hy
          simp [hy]
        rw [heq.fderiv_eq]
  · intro x hx
    simp [χ.one_of_mem_closedBall hx]
  · intro x hx
    have hxχ : x ∉ tsupport χ := by rwa [χ.tsupport_eq]
    simp [image_eq_zero_of_notMem_tsupport hxχ]
theorem zLe [FiniteDimensional Real E]
    {h : E -> Real} (hh : Qf Real ∞ h) (p : E)
    {r R ε : Real} (hr : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (l7 : ∀ x ∈ closedBall p R \ ball p r, fderiv Real h x ≠ 0)
    {A : Set Real} (hA : A.Finite) :
    ∃ (g : E -> Real) (t : Real), Qf Real ∞ g ∧ |t| < ε ∧
      (∀ x, fderiv Real g x = 0 ↔ fderiv Real h x = 0) ∧
      EqOn g (fun x => h x + t) (closedBall p r) ∧
      EqOn g h (closedBall p R)ᶜ ∧ g p ∉ A := by
  obtain ⟨χ, hχ, _, _, _, δ, hδ, hshift⟩ :=
    qAJ hh p hr hrR l7
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨t, ht, htA⟩ := (Ioo_infinite (show -η < η by linarith)).exists_notMem_finite
    (hA.image (fun a => a - h p))
  have htη : |t| < η := abs_lt.mpr ht
  obtain ⟨aqb, hinner, o9⟩ := hshift t (htη.trans_le (min_le_right _ _))
  refine ⟨fun x => h x + t * χ x, t, hh.add (contDiff_const.mul hχ),
    htη.trans_le (min_le_left _ _), aqb, hinner, o9, ?_⟩
  rw [hinner (mem_closedBall_self hr.le)]
  intro ha
  apply htA
  exact ⟨h p + t, ha, by ring⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Reverse
theorem j6L
    {E : Type*} [Qb E] [Qq Real E]
    [FiniteDimensional Real E] (A : E →L[Real] E) (p : E)
    (hpp : inner Real p p = 1)
    (aks : ∀ u, inner Real p u = 0 -> A u = u)
    (hnormal : 0 < inner Real p (A p))
    {t : Real} (ht : t ∈ Icc 0 1) :
    Function.Bijective ((1 - t) • ContinuousLinearMap.id Real E + t • A) := by
  let B := (1 - t) • ContinuousLinearMap.id Real E + t • A
  have hcoef : 0 < 1 - t + t * inner Real p (A p) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have := mul_pos htp hnormal
      linarith [ht.2]
  have hB (u : E) : B u = (1 - t) • u + t • A u := rfl
  have hinj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    change B u = 0 at hu
    have r8 : inner Real p (u - inner Real p u • p) = 0 := by
      simp only [inner_sub_right, inner_smul_right, hpp, mul_one, sub_self]
    have hAu : A u = u - inner Real p u • p + inner Real p u • A p := by
      have hh := aks _ r8
      rw [map_sub, map_smul] at hh
      exact eq_add_of_sub_eq hh
    have aFr := congrArg (inner Real p) hu
    rw [hB, hAu] at aFr
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hpp,
      mul_one, inner_zero_right, sub_self, zero_add] at aFr
    have hpu : inner Real p u = 0 := by
      have hz : (1 - t + t * inner Real p (A p)) * inner Real p u = 0 := by
        nlinarith [aFr]
      exact (mul_eq_zero.mp hz).resolve_left hcoef.ne'
    rw [hB, aks u hpu, ← add_smul, sub_add_cancel, one_smul] at hu
    exact hu
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
private abbrev E3 := Qc Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem qzH
    {D : E3 -> E3} (hD : Qf Real ∞ D)
    {U : Set E3} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E3) 1, D x = x)
    (p : S2) (hpU : (p : E3) ∈ U)
    (u : E3) (hu : inner Real (p : E3) u = 0) : fderiv Real D p u = u := by
  let L : Jb (𝓡 2) p →L[Real] E3 :=
    mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 -> E3) p
  have hrange : L.range = (Real ∙ (p : E3))ᗮ := by
    convert! range_mvfderiv_subtypeVal p
  have heq : D ∘ (Subtype.val : S2 -> E3) =ᶠ[𝓝 p] (Subtype.val : S2 -> E3) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hU.mem_nhds hpU)] with q hq
    exact hfix q ⟨hq, q.property⟩
  have hchain := mfderiv_comp p (hD.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_coe_sphere (n := 2) p).mdifferentiableAt
      (show (∞ : ℕ∞ω) ≠ 0 by simp))
  rw [heq.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 3), mfderiv_eq_fderiv] at hchain
  have huL : u ∈ L.range := by
    rw [hrange, Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact hu
  obtain ⟨w, rfl⟩ := huL
  exact (congrArg (fun A => A w) hchain).symm
theorem zUR
    {D : E3 -> E3} (hD : Qf Real ∞ D)
    (hball : MapsTo D (closedBall (0 : E3) 1) (closedBall (0 : E3) 1))
    {U : Set E3} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E3) 1, D x = x)
    (p : S2) (hpU : (p : E3) ∈ U) (hinj : Injective (fderiv Real D p)) :
    0 < inner Real (p : E3) (fderiv Real D p p) := by
  have hDp : D p = p := hfix p ⟨hpU, p.property⟩
  have aak : Qv (fun t : Real => D ((1 + t) • (p : E3)))
      (fderiv Real D p p) 0 := by
    have hd := ((hasDerivAt_const (0 : Real) (1 : Real)).add (hasDerivAt_id 0)).smul_const (p : E3)
    have hD0 : Qn D (fderiv Real D p) ((1 + (0 : Real)) • (p : E3)) := by
      simpa using (hD.differentiable (by simp) p).hasFDerivAt
    have hc := hD0.comp_hasDerivAt 0
      (show HasDerivAt (fun t : Real => (1 + t) • (p : E3)) (p : E3) 0 by simpa using hd)
    convert! hc using 1
  have lU : ∀ᶠ t in 𝓝[<] (0 : Real), ‖D ((1 + t) • (p : E3))‖ ≤ 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : Real) < 0 by norm_num)] with t ht
    apply mem_closedBall_zero_iff.mp (hball ?_)
    rw [mem_closedBall_zero_iff, norm_smul]
    simp only [norm_eq_of_mem_sphere p, Real.norm_eq_abs, mul_one,
      abs_of_pos (by linarith [ht.1] : 0 < 1 + t)]
    linarith [ht.2]
  have hlim := aak.norm_sq.tendsto_slope_zero_left
  have hnonneg : 0 ≤ 2 * inner Real (p : E3) (fderiv Real D p p) := by
    simp only [zero_add, add_zero, one_smul, hDp, norm_eq_of_mem_sphere p, one_pow] at hlim
    apply ge_of_tendsto hlim
    filter_upwards [lU, self_mem_nhdsWithin] with t ht aOw
    change 0 ≤ t⁻¹ * (‖D ((1 + t) • (p : E3))‖ ^ 2 - 1)
    apply mul_nonneg_of_nonpos_of_nonpos
    · exact inv_nonpos.mpr (le_of_lt aOw)
    · nlinarith [norm_nonneg (D ((1 + t) • (p : E3)))]
  have hne : inner Real (p : E3) (fderiv Real D p p) ≠ 0 := by
    intro hz
    have aks := qzH hD hU hfix p hpU
      (fderiv Real D p p) hz
    have heq : fderiv Real D p p = (p : E3) := hinj aks
    rw [heq] at hz
    simp at hz
  exact lt_of_le_of_ne (by linarith) hne.symm
theorem zUS
    (D : Qg (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hball : MapsTo D (closedBall (0 : E3) 1) (closedBall (0 : E3) 1))
    {U : Set E3} (hU : IsOpen U)
    (hfix : ∀ x ∈ U ∩ sphere (0 : E3) 1, D x = x)
    {t : Real} (ht : t ∈ Icc 0 1) (p : S2) (hpU : (p : E3) ∈ U) :
    Function.Bijective (fderiv Real (fun y => (1 - t) • y + t • D y) p) := by
  have hD : Qf Real ∞ D := D.contMDiff.contDiff
  have hinj : Function.Injective (fderiv Real D p) := by
    have h := (D.mfderivToContinuousLinearEquiv (by simp) p).injective
    change Function.Injective (mfderiv (𝓡 3) (𝓡 3) D p) at h
    simpa only [mfderiv_eq_fderiv, TangentSpace] using h
  have hd := ((hasFDerivAt_id (p : E3)).const_smul (1 - t)).add
    ((hD.differentiable (by simp) p).hasFDerivAt.const_smul t)
  change Function.Bijective
    (fderiv Real ((1 - t) • (id : E3 -> E3) + t • (D : E3 -> E3)) (p : E3))
  rw [hd.fderiv]
  exact j6L _ (p : E3) (by simp)
    (qzH hD hU hfix p hpU)
    (zUR hD hball hU hfix p hpU hinj) ht
end Poincare.Manifold.kG.Reverse
end
end
section
open Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def msc (L : E × ℝ →L[ℝ] ℝ)
    (hL : L (0, 1) ≠ 0) : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).skewProd
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L (0, 1)) hL))
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ))
theorem zEu (L : E × ℝ →L[ℝ] ℝ)
    (hL : L (0, 1) ≠ 0) (p : E × ℝ) :
    msc L hL p = (p.1, L p) := by
  apply Prod.ext
  · rfl
  · change p.2 * L (0, 1) + L (p.1, 0) = L p
    have jg : L (0, p.2) = p.2 * L (0, 1) := by
      simpa using L.map_smul p.2 (0, 1)
    rw [← jg, ← map_add]
    simp
theorem zEv (L : E × ℝ →L[ℝ] ℝ)
    (hL : L (0, 1) ≠ 0) :
    (msc L hL : E × ℝ →L[ℝ] E × ℝ) =
      (ContinuousLinearMap.fst ℝ E ℝ).prod L := by
  apply ContinuousLinearMap.ext
  exact fun p => zEu L hL p
theorem j6P {F : E × ℝ → ℝ} {L : E × ℝ →L[ℝ] ℝ}
    {z : E} {x : ℝ} (hF : Qn F L (z, x)) :
    Qv (fun y => F (z, y)) (L (0, 1)) x := by
  exact (hF.comp x (hasFDerivAt_prodMk_right z x)).hasDerivAt
noncomputable def ez5 [Jf E] {F : E × ℝ → ℝ}
    (hF : Qf ℝ ∞ F)
    (hpos : ∀ z x, 0 < deriv (fun y => F (z, y)) x)
    (hsurj : ∀ z, Surjective (fun x => F (z, x))) :
    (E × ℝ) ≃ₘ[ℝ] (E × ℝ) := by
  let T : E × ℝ → E × ℝ := fun p => (p.1, F p)
  have hT : Qf ℝ ∞ T := contDiff_fst.prodMk hF
  have hdiag : ∀ p : E × ℝ, (fderiv ℝ F p) (0, 1) ≠ 0 := by
    intro p
    have hd := j6P ((hF.differentiable (by simp)) p).hasFDerivAt
    rw [← hd.deriv]
    exact (hpos p.1 p.2).ne'
  let D : E × ℝ → (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    fun p => msc (fderiv ℝ F p) (hdiag p)
  have hderiv : ∀ p, Qn T (D p : E × ℝ →L[ℝ] E × ℝ) p := by
    intro p
    rw [show (D p : E × ℝ →L[ℝ] E × ℝ) =
      (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ F p) from
        zEv _ _]
    exact hasFDerivAt_fst.prodMk ((hF.differentiable (by simp)) p).hasFDerivAt
  have hbij : Bijective T := by
    constructor
    · rintro ⟨z, x⟩ ⟨w, y⟩ h
      have hzw : z = w := congrArg Prod.fst h
      subst w
      have hxy : x = y :=
        (strictMono_of_deriv_pos (hpos z)).injective (congrArg Prod.snd h)
      exact Prod.ext rfl hxy
    · rintro ⟨z, y⟩
      obtain ⟨x, hx⟩ := hsurj z y
      exact ⟨(z, x), Prod.ext rfl hx⟩
  have hopen : IsOpenMap T := isOpenMap_of_hasStrictFDerivAt_equiv
    (fun p => hT.contDiffAt.hasStrictFDerivAt' (hderiv p) (by simp))
  let e : (E × ℝ) ≃ₜ (E × ℝ) :=
    (Equiv.ofBijective T hbij).toHomeomorphOfContinuousOpen hT.continuous hopen
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := hT.contMDiff
      contMDiff_invFun := (e.contDiff_symm hderiv hT).contMDiff }
@[simp] theorem mr7 [CompleteSpace E] {F : E × ℝ → ℝ}
    (hF : Qf ℝ ∞ F)
    (hpos : ∀ z x, 0 < deriv (fun y => F (z, y)) x)
    (hsurj : ∀ z, Surjective (fun x => F (z, x))) (p : E × ℝ) :
    ez5 hF hpos hsurj p = (p.1, F p) := rfl
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem gOi (q0 : sphere (0 : E) 1)
    {r : ℝ} (hr : 0 < r) (x : E) :
    aNj q0 (r • x) = aNj q0 x := by
  by_cases hx : x = 0
  · simp [hx]
  apply Subtype.ext
  rw [eeY q0 (smul_ne_zero hr.ne' hx),
    eeY q0 hx, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, mul_inv, smul_smul]
  congr 1
  calc
    (r⁻¹ * ‖x‖⁻¹) * r = (r⁻¹ * r) * ‖x‖⁻¹ := by ring
    _ = ‖x‖⁻¹ := by rw [inv_mul_cancel₀ hr.ne', one_mul]
theorem qse {G : Type*} (q0 : sphere (0 : E) 1)
    (c : ℝ → sphere (0 : E) 1 → G) (z : ℝ) {r : ℝ} (hr : 0 < r) (x : E) :
    a14 q0 c (z, r • x) = a14 q0 c (z, x) := by
  simp only [a14, gOi q0 hr]
theorem zEw {F : Type*}
    [Qb F] [Qd ℝ F] {G : E → F} {x : E}
    (hG : Qy ℝ G x) (hconst : ∀ r : ℝ, 0 < r → G (r • x) = G x) :
    fderiv ℝ G x x = 0 := by
  have heq : (fun t : ℝ => G (t • x)) =ᶠ[𝓝 1] (fun _ => G x) := by
    filter_upwards [isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Ioi 0 by norm_num)] with t ht
    exact hconst t ht
  have hc := (hasDerivAt_const (1 : ℝ) (G x)).congr_of_eventuallyEq heq
  have hd := hG.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ)
    ((hasDerivAt_id (1 : ℝ)).smul_const x) (by simp)
  simpa only [one_smul] using hd.unique hc
theorem zEx {F : Type*}
    [Qb F] [Qd ℝ F]
    (q0 : sphere (0 : E) 1) (c : ℝ → sphere (0 : E) 1 → F) (z : ℝ) (x : E)
    (hG : Qy ℝ (fun y => a14 q0 c (z, y)) x) :
    fderiv ℝ (fun y => a14 q0 c (z, y)) x x = 0 :=
  zEw hG
    (fun _ hr => qse q0 c z hr x)
end Normed
section InnerProduct
variable {E : Type*} [Qb E] [Qq ℝ E]
theorem zEy (q : sphere (0 : E) 1) :
    Qn (fun x : E => ‖x‖) (innerSL ℝ (q : E)) (q : E) := by
  have h := (hasStrictFDerivAt_norm_sq (q : E)).hasFDerivAt.sqrt
    (by simp [norm_eq_of_mem_sphere q])
  simp only [Real.sqrt_sq (norm_nonneg _), norm_eq_of_mem_sphere q, one_div] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ 2 (innerSL ℝ (q : E)), smul_smul] at h
  norm_num at h
  exact h
theorem iIe {m : ℕ∞ω} (q0 : sphere (0 : E) 1)
    {x : E} (hx : x ≠ 0) :
    Qz ℝ m (fun y : E => (aNj q0 y : E)) x := by
  apply (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul
    contDiffAt_id).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds
    (show x ∈ ({0} : Set E)ᶜ from hx)] with y hy
  exact eeY q0 hy
end InnerProduct
end Poincare.Manifold.kG.Plane
end
section
open Set Function
open scoped ContDiff Manifold
namespace Poincare.Manifold.kG.Plane
theorem zEt
    {E : Type*} [Qb E] [Qq ℝ E]
    (D : ((ℝ × E) × ℝ) ≃ₘ[ℝ] ((ℝ × E) × ℝ))
    (u7 : ∀ p, (D p).1 = p.1) {w : ℝ} (hw : w < 1)
    (hmono : ∀ u : ℝ × E, StrictMono (fun r : ℝ => (D (u, r)).2))
    (hfix : ∀ p : (ℝ × E) × ℝ, w ≤ |p.2| → D p = p) :
    ∃ A : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      (∀ p, A p = cDm (fun v => (D v).2) p) ∧
      (∀ p, A.symm p = cDm (fun v => (D.symm v).2) p) ∧
      (∀ p, w ≤ |‖p.2‖ - 1| → A p = p) ∧
      (∀ p, (A p).1 = p.1 ∧ (A.symm p).1 = p.1) := by
  let F : (ℝ × E) × ℝ → ℝ := fun p => (D p).2
  let G : (ℝ × E) × ℝ → ℝ := fun p => (D.symm p).2
  have zEz (p : (ℝ × E) × ℝ) : (D.symm p).1 = p.1 := by
    simpa only [D.apply_symm_apply] using (u7 (D.symm p)).symm
  have hD (u : ℝ × E) (r : ℝ) : D (u, r) = (u, F (u, r)) :=
    Prod.ext (u7 (u, r)) rfl
  have hG (u : ℝ × E) (r : ℝ) : D.symm (u, r) = (u, G (u, r)) :=
    Prod.ext (zEz (u, r)) rfl
  have hleft (u : ℝ × E) (r : ℝ) : G (u, F (u, r)) = r := by
    have h := congrArg Prod.snd (D.symm_apply_apply (u, r))
    rw [hD] at h
    exact h
  have hright (u : ℝ × E) (r : ℝ) : F (u, G (u, r)) = r := by
    have h := congrArg Prod.snd (D.apply_symm_apply (u, r))
    rw [hG] at h
    exact h
  have arE (p : (ℝ × E) × ℝ) (hp : w ≤ |p.2|) : F p = p.2 :=
    congrArg Prod.snd (hfix p hp)
  have atp (p : (ℝ × E) × ℝ) (hp : w ≤ |p.2|) : G p = p.2 := by
    have h := congrArg D.symm (hfix p hp)
    simpa only [D.symm_apply_apply] using (congrArg Prod.snd h).symm
  have aec (u : ℝ × E) : F (u, -1) = -1 :=
    arE (u, -1) (by simpa using hw.le)
  have bxp (u : ℝ × E) (r : ℝ) (hr : -1 < r) : -1 < F (u, r) := by
    have h := hmono u hr
    change F (u, -1) < F (u, r) at h
    rwa [aec] at h
  have bbN (u : ℝ × E) (r : ℝ) (hr : -1 < r) : -1 < G (u, r) := by
    by_contra hn
    have h := (hmono u).monotone (le_of_not_gt hn)
    change F (u, G (u, r)) ≤ F (u, -1) at h
    rw [hright, aec] at h
    exact (not_le_of_gt hr) h
  have zEA : LeftInverse (cDm G) (cDm F) :=
    qsb F G (fun z q _ r _ => hleft (z, q) r)
      (fun z q _ r hr => bxp (z, q) r hr)
  have zEB : LeftInverse (cDm F) (cDm G) :=
    qsb G F (fun z q _ r _ => hright (z, q) r)
      (fun z q _ r hr => bbN (z, q) r hr)
  let A : (ℝ × E) ≃ₘ[ℝ] (ℝ × E) :=
    { toEquiv :=
        { toFun := cDm F
          invFun := cDm G
          left_inv := zEA
          right_inv := zEB }
      contMDiff_toFun := (qsc F D.contDiff.snd hw arE).contMDiff
      contMDiff_invFun := (qsc G D.symm.contDiff.snd hw atp).contMDiff }
  refine ⟨A, (fun _ => rfl), (fun _ => rfl), ?_, ?_⟩
  · intro p hp
    exact mr9 F p (arE _ hp)
  · intro p
    exact ⟨rfl, rfl⟩
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.cob
private abbrev E2 := Qc Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private theorem qoB (A : E2 ≃L[Real] E2) (p : S1) :
    by3.neighborhood A p ∈ sphere (0 : E2) 1 := by
  have hA : A (p : E2) ≠ 0 := fun h =>
    ne_zero_of_mem_unit_sphere p (A.injective (h.trans A.map_zero.symm))
  rw [by3.iGM A p.property, mem_sphere_zero_iff_norm, norm_smul]
  simp [norm_ne_zero_iff.mpr hA]
def iGU (A : E2 ≃L[Real] E2) : Qg (𝓡 1) (𝓡 1) S1 S1 ∞ where
  toFun p := ⟨by3.neighborhood A p, qoB A p⟩
  invFun p := ⟨by3.neighborhood A.symm p, qoB A.symm p⟩
  left_inv p := Subtype.ext
    ((by3.neighborhood A).left_inv
      (by3.b2K A (sphere_subset_closedBall p.property)))
  right_inv p := Subtype.ext
    ((by3.neighborhood A).right_inv
      (by3.closedBall_subset_target A (sphere_subset_closedBall p.property)))
  contMDiff_toFun := by
    apply ContMDiff.codRestrict_sphere
    intro p
    exact ((by3.iGL A).contMDiffAt
      ((by3.neighborhood A).open_source.mem_nhds
        (by3.b2K A (sphere_subset_closedBall p.property)))).comp p
      (contMDiff_coe_sphere p)
  contMDiff_invFun := by
    apply ContMDiff.codRestrict_sphere
    intro p
    exact ((by3.iGL A.symm).contMDiffAt
      ((by3.neighborhood A.symm).open_source.mem_nhds
        (by3.b2K A.symm
          (sphere_subset_closedBall p.property)))).comp p (contMDiff_coe_sphere p)
theorem qoC (A : E2 ≃L[Real] E2) (p : S1) :
    (iGU A p : E2) = ‖A (p : E2)‖⁻¹ • A (p : E2) :=
  by3.iGM A p.property
theorem zv3 (A : E2 ≃ₗᵢ[Real] E2) (p : S1) :
    (iGU A.toContinuousLinearEquiv p : E2) = A (p : E2) := by
  rw [qoC]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    A.norm_map, norm_eq_of_mem_sphere, inv_one, one_smul]
theorem zv4 (p : S1)
    (L : Hemisphere.Plane (p : E2) ≃L[Real] Hemisphere.Plane (p : E2))
    (x : Hemisphere.Plane (p : E2)) :
    iGU (Hemisphere.ezq p L)
        (Hemisphere.chart (norm_eq_of_mem_sphere p) x) =
      Hemisphere.chart (norm_eq_of_mem_sphere p) (L x) := by
  apply Subtype.ext
  rw [qoC]
  exact Hemisphere.j49 (norm_eq_of_mem_sphere p) _ L
    (Hemisphere.j5a L) (Hemisphere.j5b L) x
end Poincare.Manifold.kG.cob
end
end
section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E]
noncomputable def aSl (e : ℂ ≃ₗᵢ[ℝ] E) (s : ℝ) : sphere (0 : E) 1 :=
  ⟨e (Circle.exp s : ℂ), by
    rw [mem_sphere_zero_iff_norm, e.norm_map]
    exact Circle.norm_coe _⟩
theorem iGO (e : ℂ ≃ₗᵢ[ℝ] E) :
    Periodic (aSl e) (2 * Real.pi) := by
  intro s
  apply Subtype.ext
  exact congrArg (fun q : Circle => e (q : ℂ)) (Circle.periodic_exp s)
theorem fqJ (e : ℂ ≃ₗᵢ[ℝ] E) :
    Surjective (aSl e) := by
  intro q
  let p : Circle := ⟨e.symm (q : E), by
    exact mem_sphere_zero_iff_norm.mpr
      ((e.symm.norm_map (q : E)).trans (norm_eq_of_mem_sphere q))⟩
  obtain ⟨s, hs⟩ := Circle.exp_surjective p
  refine ⟨s, Subtype.ext ?_⟩
  change e (Circle.exp s : ℂ) = (q : E)
  rw [hs]
  exact e.apply_symm_apply _
theorem j5v (e : ℂ ≃ₗᵢ[ℝ] E) {a b : ℝ}
    (hab : b - a ≤ 2 * Real.pi) : InjOn (aSl e) (Ico a b) := by
  intro s hs t ht h
  apply Circle.exp_injOn_Ico hab hs ht
  apply Subtype.ext
  apply e.injective
  exact congrArg Subtype.val h
theorem qoH (e : ℂ ≃ₗᵢ[ℝ] E) (s : ℝ) :
    Qv (fun t : ℝ => (aSl e t : E))
      (e (Complex.I * (Circle.exp s : ℂ))) s := by
  have h : Qv (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.I * (Circle.exp s : ℂ)) s := by
    simpa only [id_eq, Complex.ofReal_one, one_mul, mul_one, Circle.coe_exp, mul_comm] using
      (((hasDerivAt_id s).ofReal_comp).mul_const Complex.I).cexp
  exact e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt s h
end Normed
section InnerProduct
variable {E : Type*} [Qb E] [Qq ℝ E]
variable [Fact (Module.finrank ℝ E = 2)]
theorem j5u (e : ℂ ≃ₗᵢ[ℝ] E) {k : ℕ∞ω} :
    Qk 𝓘(ℝ, ℝ) (𝓡 1) k (aSl e) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  have h : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, E) k (fun s : ℝ => e (Circle.exp s : ℂ)) :=
    e.contDiff.contMDiff.comp
      ((contMDiff_coe_sphere (E := ℂ) (n := 1) (m := k)).comp contMDiff_circleExp)
  exact h.codRestrict_sphere (n := 1) (fun s => (aSl e s).property)
variable {F : Type*} [Qb F] [Qd ℝ F]
theorem zu1 (e : ℂ ≃ₗᵢ[ℝ] E)
    (c : ℝ → sphere (0 : E) 1 → F) {k : ℕ∞ω}
    (hc : Qk (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, F) k
      (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2)) :
    Qf ℝ k (fun p : ℝ × ℝ => c p.1 (aSl e p.2)) := by
  exact (hc.comp (contDiff_fst.contMDiff.prodMk
    ((j5u e).comp contDiff_snd.contMDiff))).contDiff
end InnerProduct
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
noncomputable def coc (u v : ℝ × ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then (u.2 / u.1) * t else (v.2 / v.1) * t
theorem qoM (u v : ℝ × ℝ) : Qi (coc u v) := by
  exact (continuous_const.mul continuous_id).if_le (continuous_const.mul continuous_id)
    continuous_id continuous_const (fun t ht => by simp [ht])
theorem qoN {v : ℝ × ℝ} (hv : v.1 ≠ 0) (t : ℝ) :
    bYg (LinearMap.fst ℝ ℝ ℝ) 0 v t = (t, (v.2 / v.1) * t) := by
  change AffineMap.lineMap (0 : ℝ × ℝ) v ((t - 0) / (v.1 - 0)) = _
  simp only [sub_zero, AffineMap.lineMap_apply_module', add_zero]
  apply Prod.ext
  · exact div_mul_cancel₀ t hv
  · change t / v.1 * v.2 = v.2 / v.1 * t
    ring
theorem qoO {v z : ℝ × ℝ} (hv : v.1 ≠ 0) :
    z ∈ segment ℝ 0 v ↔ z.1 ∈ uIcc 0 v.1 ∧ z.2 = (v.2 / v.1) * z.1 := by
  have hfst : (LinearMap.fst ℝ ℝ ℝ) (0 : ℝ × ℝ) ≠ (LinearMap.fst ℝ ℝ ℝ) v :=
    hv.symm
  have oW := j5z (LinearMap.fst ℝ ℝ ℝ) hfst z.1
  constructor
  · intro hz
    have hrec := f2O (LinearMap.fst ℝ ℝ ℝ) hfst hz
    refine ⟨oW.mp (hrec.symm ▸ hz), ?_⟩
    have hy := congrArg Prod.snd hrec
    simpa only [qoN hv, LinearMap.fst_apply] using hy.symm
  · rintro ⟨hz, hy⟩
    have he : bYg (LinearMap.fst ℝ ℝ ℝ) 0 v z.1 = z := by
      rw [qoN hv]
      exact Prod.ext rfl hy.symm
    rw [← he]
    exact oW.mpr hz
theorem qoP {u v z : ℝ × ℝ} (hu : u.1 < 0) (hv : 0 < v.1) :
    z ∈ segment ℝ 0 u ∪ segment ℝ 0 v ↔
      u.1 ≤ z.1 ∧ z.1 ≤ v.1 ∧ z.2 = coc u v z.1 := by
  rw [mem_union, qoO hu.ne, qoO hv.ne',
    uIcc_of_ge hu.le, uIcc_of_le hv.le]
  by_cases hz : z.1 ≤ 0
  · rw [coc, if_pos hz]
    constructor
    · rintro (⟨hzu, hy⟩ | ⟨hzv, hy⟩)
      · exact ⟨hzu.1, hz.trans hv.le, hy⟩
      · have hz0 : z.1 = 0 := le_antisymm hz hzv.1
        exact ⟨hu.le.trans hzv.1, hzv.2, by simpa only [hz0, mul_zero] using hy⟩
    · rintro ⟨hzu, _, hy⟩
      exact Or.inl ⟨⟨hzu, hz⟩, hy⟩
  · rw [coc, if_neg hz]
    constructor
    · rintro (⟨hzu, _⟩ | ⟨hzv, hy⟩)
      · exact False.elim (hz hzu.2)
      · exact ⟨hu.le.trans hzv.1, hzv.2, hy⟩
    · rintro ⟨_, hzv, hy⟩
      exact Or.inr ⟨⟨(lt_of_not_ge hz).le, hzv⟩, hy⟩
theorem zwG {u v : ℝ × ℝ} (hu : u.1 < 0) (hv : 0 < v.1) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (0 : ℝ × ℝ) ∈ U ∧
      ∀ z ∈ U, z ∈ segment ℝ 0 u ∪ segment ℝ 0 v ↔ z.2 = coc u v z.1 := by
  refine ⟨Prod.fst ⁻¹' Ioo u.1 v.1, isOpen_Ioo.preimage continuous_fst, ⟨hu, hv⟩, ?_⟩
  intro z hz
  rw [qoP hu hv]
  exact ⟨fun h => h.2.2, fun h => ⟨hz.1.le, hz.2.le, h⟩⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zws
    {E : Type*} [Qb E] [Qq ℝ E]
    [Fact (Module.finrank ℝ E = 2)] (q0 : sphere (0 : E) 1)
    (g : ℝ × sphere (0 : E) 1 → ℝ)
    (hg : Qk (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ g)
    {w : ℝ} (hbound : ∀ p, |g p| < w) :
    ∃ H : ℝ × E → ℝ, Qf ℝ ∞ H ∧
      (∀ z : ℝ, ∀ q : sphere (0 : E) 1, H (z, (q : E)) = g (z, q)) ∧
      (∀ p, |H p| < w) ∧
      ∀ p, ‖p.2‖ ≤ 1 / 2 ∨ 2 ≤ ‖p.2‖ → H p = 0 := by
  let b : E → ℝ := fun x => Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) *
    Real.smoothTransition (4 - ‖x‖ ^ 2)
  have hb : Qf ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ)))
  have hb0 : ∀ x, 0 ≤ b x := fun x =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hb1 : ∀ x, b x ≤ 1 := by
    intro x
    dsimp only [b]
    nlinarith [Real.smoothTransition.nonneg (4 * ‖x‖ ^ 2 - 1),
      Real.smoothTransition.le_one (4 * ‖x‖ ^ 2 - 1),
      Real.smoothTransition.le_one (4 - ‖x‖ ^ 2)]
  have aDA : ∀ x, ‖x‖ ≤ 1 / 2 ∨ 2 ≤ ‖x‖ → b x = 0 := by
    intro x hx
    rcases hx with hx | hx
    · have harg : 4 * ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
      simp only [b, Real.smoothTransition.zero_of_nonpos harg, zero_mul]
    · have harg : 4 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
      simp only [b, Real.smoothTransition.zero_of_nonpos harg, mul_zero]
  have zwz : ∀ q : sphere (0 : E) 1, b (q : E) = 1 := by
    intro q
    simp only [b, norm_eq_of_mem_sphere q]
    norm_num [Real.smoothTransition.one_of_one_le]
  let C : ℝ × E → ℝ := a14 q0 (fun z q => g (z, q))
  let H : ℝ × E → ℝ := fun p => b p.2 * C p
  have hzero : ∀ p : ℝ × E, ‖p.2‖ ≤ 1 / 2 ∨ 2 ≤ ‖p.2‖ → H p = 0 := by
    intro p hp
    simp only [H, aDA p.2 hp, zero_mul]
  have hC : Qo ℝ ∞ C (univ ×ˢ ({0} : Set E)ᶜ) :=
    fqO q0 (fun z q => g (z, q)) hg
  have hH : Qf ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 = 0
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have iJ : ∀ᶠ y : ℝ × E in nhds p, ‖y.2‖ < (1 / 2 : ℝ) :=
        (continuous_snd.norm.continuousAt).eventually_lt continuousAt_const
          (by simp [hp])
      filter_upwards [iJ] with y hy
      exact hzero y (Or.inl hy.le)
    · exact (hb.comp contDiff_snd).contDiffAt.mul
        (hC.contDiffAt ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds
          ⟨mem_univ _, hp⟩))
  refine ⟨H, hH, ?_, ?_, hzero⟩
  · intro z q
    simp only [H, zwz q, one_mul, C, qoL]
  · intro p
    have hCb : |C p| < w := hbound (p.1, aNj q0 p.2)
    calc
      |H p| = b p.2 * |C p| := by simp only [H, abs_mul, abs_of_nonneg (hb0 p.2)]
      _ ≤ |C p| := mul_le_of_le_one_left (abs_nonneg _) (hb1 p.2)
      _ < w := hCb
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Topology
namespace Poincare.Manifold.kG.Plane
def mpq {T G : Type*} [Qa T]
    [AddGroup G] [Qa G] [IsTopologicalAddGroup G]
    (g : T → G) (hg : Qi g) : (T × G) ≃ₜ (T × G) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.fun_sub (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.fun_add (hg.comp continuous_fst))
variable {X : Type*} [Qa X] {C : Set X}
theorem zwg
    (lC : ∀ q ∈ C, ∃ e : X ≃ₜ (ℝ × ℝ), ∃ U : Set X,
      IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U, z ∈ C ↔ (e z).2 = 0) : ezu C := by
  intro q hq
  obtain ⟨e, U, hU, hqU, heC⟩ := lC q hq
  have ajO : (e q).2 = 0 := (heC q hqU).mp hq
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (e.isOpenMap U hU) (e q)
    (mem_image_of_mem e hqU)
  let a := (e q).1
  let R : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo (-r) r
  let A0 : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo (-r) 0
  let B0 : Set (ℝ × ℝ) := Ioo (a - r) (a + r) ×ˢ Ioo 0 r
  have dWb : R = ball (e q) r := by
    have heq : e q = (a, 0) := Prod.ext rfl ajO
    rw [heq, ← ball_prod_same, Real.ball_eq_Ioo, Real.ball_zero_eq_Ioo]
  have hWU : e ⁻¹' R ⊆ U := by
    intro z hz
    have him : e z ∈ e '' U := hrU (dWb ▸ hz)
    obtain ⟨w, hw, hew⟩ := him
    exact e.injective hew ▸ hw
  have har : a - r < a + r := by linarith
  have hAr : A0 ⊆ R := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hr⟩
  have hBr : B0 ⊆ R := fun z hz => ⟨hz.1, (neg_neg_of_pos hr).trans hz.2.1, hz.2.2⟩
  refine ⟨e ⁻¹' R, e ⁻¹' A0, e ⁻¹' B0,
    (isOpen_Ioo.prod isOpen_Ioo).preimage e.continuous, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change e q ∈ R
    rw [dWb]
    exact mem_ball_self hr
  · exact e.isConnected_preimage.mpr
      ((isConnected_Ioo har).prod (isConnected_Ioo (neg_neg_of_pos hr)))
  · exact e.isConnected_preimage.mpr ((isConnected_Ioo har).prod (isConnected_Ioo hr))
  · apply subset_antisymm
    · rintro z (hz | hz)
      · refine ⟨hAr hz, ?_⟩
        intro hzC
        exact hz.2.2.ne ((heC z (hWU (hAr hz))).mp hzC)
      · refine ⟨hBr hz, ?_⟩
        intro hzC
        exact hz.2.1.ne' ((heC z (hWU (hBr hz))).mp hzC)
    · rintro z ⟨hz, hzC⟩
      have hz0 : (e z).2 ≠ 0 := fun hez => hzC ((heC z (hWU hz)).mpr hez)
      rcases hz0.lt_or_gt with hneg | hpos
      · exact Or.inl ⟨hz.1, hz.2.1, hneg⟩
      · exact Or.inr ⟨hz.1, hpos, hz.2.2⟩
  · rintro z ⟨hzC, hzR⟩
    rw [← e.preimage_closure]
    change e z ∈ closure A0
    rw [closure_prod_eq, closure_Ioo har.ne, closure_Ioo (neg_neg_of_pos hr).ne]
    exact ⟨⟨hzR.1.1.le, hzR.1.2.le⟩, by
      rw [(heC z (hWU hzR)).mp hzC]
      exact ⟨(neg_neg_of_pos hr).le, le_rfl⟩⟩
  · rintro z ⟨hzC, hzR⟩
    rw [← e.preimage_closure]
    change e z ∈ closure B0
    rw [closure_prod_eq, closure_Ioo har.ne, closure_Ioo hr.ne]
    exact ⟨⟨hzR.1.1.le, hzR.1.2.le⟩, by
      rw [(heC z (hWU hzR)).mp hzC]
      exact ⟨le_rfl, hr.le⟩⟩
theorem zwh
    (lC : ∀ q ∈ C, ∃ e : X ≃ₜ (ℝ × ℝ), ∃ g : ℝ → ℝ, Qi g ∧
      ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ ∀ z ∈ U, z ∈ C ↔ (e z).2 = g (e z).1) :
    ezu C := by
  apply zwg
  intro q hq
  obtain ⟨e, g, hg, U, hU, hqU, heC⟩ := lC q hq
  refine ⟨e.trans (mpq g hg), U, hU, hqU, ?_⟩
  intro z hz
  change z ∈ C ↔ (e z).2 - g (e z).1 = 0
  rw [sub_eq_zero]
  exact heC z hz
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
theorem qsq
    {X E : Type*} [PseudoMetricSpace X] [Qb E] [Qd ℝ E]
    {K : Set X} (hK : Qm K) {c d : X → ℝ → E} {l u : ℝ}
    (hc : Qt (fun p : X × ℝ => c p.1 p.2) (K ×ˢ Icc l u))
    (hd : ∀ z ∈ K, ∀ s ∈ Icc l u, HasDerivWithinAt (c z) (d z s) (Icc l u) s)
    (hcont : Qt (fun p : X × ℝ => d p.1 p.2) (K ×ˢ Icc l u))
    {W : Set ((X × ℝ) × (E × E))} (hW : IsOpen W)
    (hbase : ∀ z ∈ K, ∀ s ∈ Icc l u, ((z, s), (c z s, d z s)) ∈ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ a ∈ Icc l u, ∀ b ∈ Icc l u,
      a < b → b - a < δ → ∀ t ∈ Icc (0 : ℝ) 1,
        ((z, a), (AffineMap.lineMap (c z a) (c z b) t, slope (c z) a b)) ∈ W := by
  let F : X × ℝ → (X × ℝ) × (E × E) := fun p => (p, (c p.1 p.2, d p.1 p.2))
  have hF : Qt F (K ×ˢ Icc l u) := continuousOn_id.prodMk (hc.prodMk hcont)
  have hcompact : Qm (F '' (K ×ˢ Icc l u)) :=
    (hK.prod isCompact_Icc).image_of_continuousOn hF
  have hsub : F '' (K ×ˢ Icc l u) ⊆ W := by
    rintro y ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    exact hbase z hz s hs
  obtain ⟨ρ, hρ, hthick⟩ := hcompact.exists_thickening_subset_open hW hsub
  obtain ⟨δc, hδc, lZ⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hc) ρ hρ
  obtain ⟨δd, hδd, hsec⟩ := zEL hK hd hcont (half_pos hρ)
  refine ⟨min δc δd, lt_min hδc hδd, ?_⟩
  intro z hz a ha b hb hab aIG t ht
  have j6 : dist (c z a) (c z b) < ρ := lZ (z, a) ⟨hz, ha⟩ (z, b) ⟨hz, hb⟩ (by
    rw [dist_prod_same_left, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hab)]
    exact aIG.trans_le (min_le_left _ _))
  have hdir : dist (slope (c z) a b) (d z a) < ρ := by
    rw [dist_eq_norm]
    exact (hsec z hz a ha b hb hab (aIG.trans_le (min_le_right _ _))).1.trans_lt
      (half_lt_self hρ)
  apply hthick
  apply Metric.mem_thickening_iff.mpr
  refine ⟨F (z, a), ⟨(z, a), ⟨hz, ha⟩, rfl⟩, ?_⟩
  change dist ((z, a), (AffineMap.lineMap (c z a) (c z b) t, slope (c z) a b))
    ((z, a), (c z a, d z a)) < ρ
  rw [dist_prod_same_left, Prod.dist_eq]
  refine max_lt ?_ hdir
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt j6
end Poincare.Manifold.kG.Plane
end
section
open Function
namespace Poincare.Manifold.kG.Plane
theorem zEE {K : Type*} [Field K]
    (H : (K × K) →ₗ[K] K) (hH : H ≠ 0) :
    ∃ X : (K × K) →ₗ[K] K, Bijective (X.prod H) := by
  have oA (z : K × K) : H z = z.1 * H (1, 0) + z.2 * H (0, 1) := by
    calc
      H z = H (z.1 • (1, 0) + z.2 • (0, 1)) := by congr 1; ext <;> simp
      _ = _ := by simp only [map_add, map_smul, smul_eq_mul]
  by_cases hB : H (0, 1) = 0
  · have hA : H (1, 0) ≠ 0 := by
      intro hA
      apply hH
      apply LinearMap.ext
      intro z
      simp only [oA z, hA, hB, mul_zero, add_zero, LinearMap.zero_apply]
    have hinj : Injective ((LinearMap.snd K K K).prod H) := by
      intro a b hab
      have hy : a.2 = b.2 := congrArg Prod.fst hab
      have hh : H a = H b := congrArg Prod.snd hab
      rw [oA a, oA b, hB, mul_zero, mul_zero, add_zero, add_zero] at hh
      exact Prod.ext (mul_right_cancel₀ hA hh) hy
    exact ⟨LinearMap.snd K K K, hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · have hinj : Injective ((LinearMap.fst K K K).prod H) := by
      intro a b hab
      have hx := congrArg Prod.fst hab
      change a.1 = b.1 at hx
      have hh : H a = H b := congrArg Prod.snd hab
      rw [oA a, oA b, hx] at hh
      exact Prod.ext hx (mul_right_cancel₀ hB (add_left_cancel hh))
    exact ⟨LinearMap.fst K K K, hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem zEF {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] (hdim : Module.finrank K E = 2)
    (H : E →ₗ[K] K) (hH : H ≠ 0) :
    ∃ e : E ≃ₗ[K] (K × K), ∀ x, (e x).2 = H x := by
  let e0 : E ≃ₗ[K] (K × K) := LinearEquiv.ofFinrankEq E (K × K) (by simp [hdim])
  let H0 : (K × K) →ₗ[K] K := H.comp e0.symm.toLinearMap
  have hH0 : H0 ≠ 0 := by
    intro hz
    apply hH
    ext x
    have hx := LinearMap.congr_fun hz (e0 x)
    simpa only [H0, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.zero_apply] using hx
  obtain ⟨X, hX⟩ := zEE H0 hH0
  refine ⟨e0.trans (LinearEquiv.ofBijective (X.prod H0) hX), ?_⟩
  intro x
  change H (e0.symm (e0 x)) = H x
  rw [e0.symm_apply_apply]
theorem qsi {E : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (H : E →ₗ[ℝ] ℝ) (hH : H ≠ 0) :
    ∃ e : E ≃L[ℝ] (ℝ × ℝ), ∀ x, (e x).2 = H x := by
  obtain ⟨e, he⟩ := zEF hdim H hH
  exact ⟨e.toContinuousLinearEquiv, he⟩
theorem zEG {E I : Type*}
    [Qb E] [Qd ℝ E] [FiniteDimensional ℝ E] [Finite I]
    (hdim : Module.finrank ℝ E = 2) (v : I → E) (hv : Injective v) :
    ∃ e : E ≃L[ℝ] (ℝ × ℝ), Injective (fun i => (e (v i)).2) := by
  rcases subsingleton_or_nontrivial I with hI | hI
  · refine ⟨(LinearEquiv.ofFinrankEq E (ℝ × ℝ) (by simp [hdim])).toContinuousLinearEquiv,
      fun i j _ => Subsingleton.elim i j⟩
  · obtain ⟨H, hH⟩ := zEH (K := ℝ) v hv
    have hne : H ≠ 0 := by
      intro hz
      obtain ⟨i, j, hij⟩ := exists_pair_ne I
      exact hij (hH (by simp [hz]))
    obtain ⟨e, he⟩ := qsi hdim H hne
    refine ⟨e, fun i j hij => hH ?_⟩
    simpa only [Function.comp_apply, he] using hij
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
noncomputable def bJU (a y : ℝ) : ZMod 2 := by
  classical
  exact if a ≤ y then 1 else 0
def ee2 (a b y : ℝ) : Prop :=
  min a b ≤ y ∧ y < max a b
theorem zFy {a b y : ℝ} (h : ee2 a b y) : a ≠ b := by
  rintro rfl
  simp only [ee2, min_self, max_self] at h
  exact not_lt_of_ge h.1 h.2
theorem j6X (a b y : ℝ) :
    ee2 a b y ↔ (a ≤ y ∧ y < b) ∨ (b ≤ y ∧ y < a) := by
  rcases le_total a b with hab | hba
  · rw [ee2, min_eq_left hab, max_eq_right hab]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact (not_lt_of_ge (hab.trans h.1) h.2).elim
  · rw [ee2, min_eq_right hba, max_eq_left hba]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact (not_lt_of_ge (hba.trans h.1) h.2).elim
      · exact h
open Classical in
theorem msz (a b y : ℝ) :
    (if ee2 a b y then 1 else 0 : ZMod 2) = bJU a y + bJU b y := by
  rcases le_or_gt a y with ha | ha <;> rcases le_or_gt b y with hb | hb
  · simp [bJU, j6X, ha, hb, not_lt_of_ge ha, not_lt_of_ge hb,
      CharTwo.add_self_eq_zero]
  · simp [bJU, j6X, ha, hb, not_lt_of_ge ha, not_le_of_gt hb]
  · simp [bJU, j6X, ha, hb, not_le_of_gt ha, not_lt_of_ge hb]
  · simp [bJU, j6X, ha, hb, not_le_of_gt ha, not_le_of_gt hb]
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def iIn (X H : E →ₗ[ℝ] ℝ) (a b q : E) : Prop :=
  ee2 (H a) (H b) (H q) ∧ X q < X (bYg H a b (H q))
noncomputable def cvU (X H : E →ₗ[ℝ] ℝ) (a b q : E) : ZMod 2 := by
  classical
  exact if iIn X H a b q then 1 else 0
theorem qsC (X H : E →ₗ[ℝ] ℝ) {a b q : E}
    (hX : X q < X (bYg H a b (H q))) :
    cvU X H a b q = bJU (H a) (H q) + bJU (H b) (H q) := by
  classical
  simpa only [cvU, iIn, hX, and_true] using
    msz (H a) (H b) (H q)
theorem msx (X H : E →ₗ[ℝ] ℝ) {a b q : E}
    (hX : X (bYg H a b (H q)) ≤ X q) : cvU X H a b q = 0 := by
  simp [cvU, iIn, not_lt_of_ge hX]
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
theorem zFL {E : Type*}
    [Qb E] [Qd ℝ E] (hdim : 1 < Module.rank ℝ E)
    {C : Set E} (hC : Bornology.IsBounded C) :
    ∃ x ∉ C, ¬ Bornology.IsBounded (connectedComponentIn Cᶜ x) ∧
      ∀ y ∉ C, connectedComponentIn Cᶜ y ≠ connectedComponentIn Cᶜ x →
        Bornology.IsBounded (connectedComponentIn Cᶜ y) := by
  classical
  let : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans hdim)
  obtain ⟨r, hCr⟩ := hC.subset_closedBall (0 : E)
  have hA := qsR hdim (0 : E) r
  have zFM : ¬ Bornology.IsBounded (closedBall (0 : E) r)ᶜ := by
    intro hbounded
    apply NormedSpace.unbounded_univ ℝ E
    simpa only [union_compl_self] using
      (Metric.isBounded_closedBall (x := (0 : E)) (r := r)).union hbounded
  have hAC : (closedBall (0 : E) r)ᶜ ⊆ Cᶜ := compl_subset_compl.mpr hCr
  obtain ⟨x, hx⟩ := hA.nonempty
  have hAK : (closedBall (0 : E) r)ᶜ ⊆ connectedComponentIn Cᶜ x :=
    hA.isConnected.isPreconnected.subset_connectedComponentIn hx hAC
  refine ⟨x, hAC hx, fun hb => zFM (hb.subset hAK), ?_⟩
  intro y _ hne
  apply (Metric.isBounded_closedBall (x := (0 : E)) (r := r)).subset
  intro z hz
  by_contra hzB
  exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq (hAK hzB)).symm)
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
structure amq (p : Polygon E n) : Prop where
  three_le : 3 ≤ n
  aTP : Function.Injective p
  bt3 : ∀ i j, i ≠ j → p.edgeSet ℝ i ∩ p.edgeSet ℝ j ⊆
    {p i, p (finRotate n i)} ∩ {p j, p (finRotate n j)}
theorem amq.hasNondegenerateEdges {p : Polygon E n} (hp : amq p) :
    p.HasNondegenerateEdges := by
  intro i hi
  have heq := hp.aTP hi
  have hn : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  by_cases hlast : i = Fin.last m
  · rw [hlast, finRotate_last] at heq
    have hval : m = 0 := congrArg Fin.val heq
    have aGy := hp.three_le
    omega
  · have hval : (i : ℕ) = (finRotate (m + 1) i : ℕ) := congrArg Fin.val heq
    rw [coe_finRotate_of_ne_last hlast] at hval
    omega
end Module
section Normed
variable {E : Type*} [Qb E] [Qd ℝ E] {n : ℕ}
theorem amq.eYI {p : Polygon E n} (hp : amq p)
    (i : Fin n) : Function.Injective (p.edgePath ℝ i) :=
  AffineMap.lineMap_injective ℝ (hp.hasNondegenerateEdges i)
theorem amq.aVV {p : Polygon E n} (hp : amq p)
    (k i : Fin n) : p k ∈ p.edgeSet ℝ i ↔ k = i ∨ k = finRotate n i := by
  constructor
  · intro hk
    by_cases hki : k = i
    · exact Or.inl hki
    · have hx := (hp.bt3 i k (Ne.symm hki) ⟨hk, iIg p k⟩).1
      rcases hx with hx | hx
      · exact Or.inl (hp.aTP hx)
      · exact Or.inr (hp.aTP hx)
  · rintro (rfl | rfl)
    · exact iIg p _
    · exact msf p i
end Normed
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
section Module
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def f3z (b : AffineBasis (Fin 3) ℝ E) : Polygon E 3 :=
  ⟨b⟩
end Module
variable {E : Type*} [Qb E] [Qd ℝ E]
theorem zFF (b : AffineBasis (Fin 3) ℝ E) :
    (f3z b).boundary ℝ = frontier (convexHull ℝ (range b)) := by
  have hclosed := ((finite_range b).isCompact_convexHull ℝ).isClosed
  rw [hclosed.frontier_eq]
  apply subset_antisymm
  · intro x hx
    refine ⟨qsp (f3z b) hx, ?_⟩
    intro hint
    rw [b.interior_convexHull] at hint
    obtain ⟨i, hi⟩ := (cK0 (f3z b) x).mp hx
    obtain ⟨t, _, rfl⟩ := hi
    have hzero : b.coord (finRotate 3 (finRotate 3 i))
        ((f3z b).edgePath ℝ i t) = 0 := by
      change b.coord _ (AffineMap.lineMap (b i) (b (finRotate 3 i)) t) = 0
      rw [AffineMap.apply_lineMap]
      fin_cases i <;> simp
    exact (hint _).ne' hzero
  · intro x hx
    have hnonneg : ∀ i, 0 ≤ b.coord i x := by
      simpa only [b.convexHull_eq_nonneg_coord, mem_ofPred_eq] using hx.1
    have hnot : ¬∀ i, 0 < b.coord i x := by
      simpa only [b.interior_convexHull, mem_ofPred_eq] using hx.2
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    have bIa : b.coord k x = 0 := le_antisymm hk (hnonneg k)
    have hsum := b.sum_coord_apply_eq_one x
    have azW := b.linear_combination_coord_eq_self x
    simp only [Fin.sum_univ_three] at hsum azW
    fin_cases k
    · change b.coord 0 x = 0 at bIa
      apply bGN (f3z b) 1
      rw [aRu]
      change x ∈ segment ℝ (b 1) (b 2)
      refine ⟨b.coord 1 x, b.coord 2 x, hnonneg 1, hnonneg 2, ?_, ?_⟩
      · simpa only [bIa, zero_add] using hsum
      · simpa only [bIa, zero_smul, zero_add] using azW
    · change b.coord 1 x = 0 at bIa
      apply bGN (f3z b) 2
      rw [aRu]
      change x ∈ segment ℝ (b 2) (b 0)
      refine ⟨b.coord 2 x, b.coord 0 x, hnonneg 2, hnonneg 0, ?_, ?_⟩
      · simpa [bIa, add_comm] using hsum
      · simpa [bIa, add_comm] using azW
    · change b.coord 2 x = 0 at bIa
      apply bGN (f3z b) 0
      rw [aRu]
      change x ∈ segment ℝ (b 0) (b 1)
      refine ⟨b.coord 0 x, b.coord 1 x, hnonneg 0, hnonneg 1, ?_, ?_⟩
      · simpa only [bIa, add_zero] using hsum
      · simpa only [bIa, zero_smul, add_zero] using azW
end Poincare.Manifold.kG.Plane
end
section
open Set Metric
namespace Poincare.Manifold.kG.Plane
theorem qsF {z a : ℝ × ℝ}
    (hzpos : 0 < z.1 ∧ 0 < z.2) (hzH : z.1 + z.2 ≤ 1) (haH : a.1 + a.2 < 1) :
    ∃ w ∈ openSegment ℝ z a, w ∈ interior aFX := by
  let g : ℝ → ℝ × ℝ := AffineMap.lineMap z a
  have hg : Qi g := AffineMap.lineMap_continuous
  have hU : IsOpen {t : ℝ | 0 < (g t).1 ∧ 0 < (g t).2} :=
    (isOpen_lt continuous_const hg.fst).inter (isOpen_lt continuous_const hg.snd)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU 0
    (by simpa only [mem_ofPred_eq, g, AffineMap.lineMap_apply_zero] using hzpos)
  let t := min ε 1 / 2
  have htpos : 0 < t := div_pos (lt_min hε zero_lt_one) (by norm_num)
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right ε 1]
  have htε : t < ε := by dsimp [t]; linarith [min_le_left ε 1]
  have ar3 : 0 < (g t).1 ∧ 0 < (g t).2 :=
    hεU (by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos] using htε)
  have ju : (g t).1 + (g t).2 = (1 - t) * (z.1 + z.2) + t * (a.1 + a.2) := by
    simp only [g, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨g t, lineMap_mem_openSegment ℝ z a ⟨htpos, ht1⟩, ?_⟩
  rw [coj]
  refine ⟨ar3.1, ar3.2, ?_⟩
  rw [ju]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr hzH),
    mul_pos htpos (sub_pos.mpr haH)]
theorem qsG {a b z : ℝ × ℝ}
    (hz : z ∈ openSegment ℝ a b) (hzpos : 0 < z.1 ∧ 0 < z.2)
    (hzH : z.1 + z.2 = 1) (hdis : Disjoint (segment ℝ a b) (interior aFX)) :
    a.1 + a.2 = 1 ∧ b.1 + b.2 = 1 := by
  have cSD : z ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hz
  have hge (c : ℝ × ℝ) (hc : c ∈ segment ℝ a b) : 1 ≤ c.1 + c.2 := by
    by_contra! h
    obtain ⟨w, hw, hwT⟩ := qsF hzpos hzH.le h
    exact Set.disjoint_left.mp hdis
      ((convex_segment (𝕜 := ℝ) a b).openSegment_subset cSD hc hw) hwT
  have ha := hge a (left_mem_segment ℝ a b)
  have hb := hge b (right_mem_segment ℝ a b)
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  have ju : (1 - t) * (a.1 + a.2) + t * (b.1 + b.2) = 1 := by
    simpa only [AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, add_add_add_comm] using hzH
  have ha0 : 0 ≤ (1 - t) * (a.1 + a.2 - 1) :=
    mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr ha)
  have hb0 : 0 ≤ t * (b.1 + b.2 - 1) := mul_nonneg ht.1.le (sub_nonneg.mpr hb)
  have hsum : (1 - t) * (a.1 + a.2 - 1) + t * (b.1 + b.2 - 1) = 0 := by
    nlinarith [ju]
  obtain ⟨bgS, hbeq⟩ := (add_eq_zero_iff_of_nonneg ha0 hb0).mp hsum
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp bgS).resolve_left (ne_of_gt (sub_pos.mpr ht.2))),
    sub_eq_zero.mp ((mul_eq_zero.mp hbeq).resolve_left ht.1.ne')⟩
theorem qsH {a b z : ℝ × ℝ}
    (hz : z ∈ segment ℝ a b) (hzpos : 0 < z.1 ∧ 0 < z.2) (hzH : z.1 + z.2 = 1)
    (hdis : Disjoint (segment ℝ a b) (interior aFX))
    (j6 : ∀ c ∈ ({a, b} : Set (ℝ × ℝ)), c ∈ aFX →
      c ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)))
    (hinc : segment ℝ a b ∩ {(1, 0), (0, 1)} ⊆ {a, b}) :
    (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 1) ∧ b = (1, 0)) := by
  have hzT : z ∈ aFX := ⟨hzpos.1.le, hzpos.2.le, hzH.le⟩
  have bi6 : z ∉ ({a, b} : Set (ℝ × ℝ)) := by
    intro h
    rcases j6 z h hzT with h | h
    · rw [h] at hzpos
      exact (lt_irrefl 0) hzpos.2
    · rw [h] at hzpos
      exact (lt_irrefl 0) hzpos.1
  have hza : a ≠ z := fun h => bi6 (Or.inl h.symm)
  have hzb : b ≠ z := fun h => bi6 (Or.inr h.symm)
  obtain ⟨haH, hbH⟩ := qsG
    (mem_openSegment_of_ne_left_right hza hzb hz) hzpos hzH hdis
  have msB (w : ℝ × ℝ) (hw : w ∈ segment ℝ a b) : w.1 + w.2 = 1 := by
    have hconv : Convex ℝ {v : ℝ × ℝ | v.1 + v.2 = 1} :=
      (convex_singleton (𝕜 := ℝ) (1 : ℝ)).linear_preimage
        (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
    exact hconv.segment_subset haH hbH hw
  have eYO (c : ℝ × ℝ) (hc : c ∈ ({a, b} : Set (ℝ × ℝ))) :
      ¬ (0 < c.1 ∧ c.1 < 1) := by
    intro h
    have hcH : c.1 + c.2 = 1 := by
      rcases hc with hc | hc
      · exact hc ▸ haH
      · exact hc ▸ hbH
    have hcT : c ∈ aFX := ⟨h.1.le, by linarith, hcH.le⟩
    rcases j6 c hc hcT with heq | heq
    · rw [heq] at h
      exact (lt_irrefl 1) h.2
    · rw [heq] at h
      exact (lt_irrefl 0) h.1
  have r8 : Prod.fst '' segment ℝ a b = Icc (min a.1 b.1) (max a.1 b.1) := by
    calc
      _ = segment ℝ a.1 b.1 := image_segment ℝ (LinearMap.fst ℝ ℝ ℝ).toAffineMap a b
      _ = _ := segment_eq_Icc' _ _
  have bwr : z.1 ∈ Icc (min a.1 b.1) (max a.1 b.1) :=
    r8 ▸ mem_image_of_mem Prod.fst hz
  have hz1 : z.1 < 1 := by linarith [hzpos.2]
  have hmin : min a.1 b.1 ≤ 0 := by
    by_contra! h
    rcases le_total a.1 b.1 with hab | hba
    · rw [min_eq_left hab] at h bwr
      exact eYO a (Or.inl rfl) ⟨h, bwr.1.trans_lt hz1⟩
    · rw [min_eq_right hba] at h bwr
      exact eYO b (Or.inr rfl) ⟨h, bwr.1.trans_lt hz1⟩
  have hmax : 1 ≤ max a.1 b.1 := by
    by_contra! h
    rcases le_total a.1 b.1 with hab | hba
    · rw [max_eq_right hab] at h bwr
      exact eYO b (Or.inr rfl) ⟨hzpos.1.trans_le bwr.2, h⟩
    · rw [max_eq_left hba] at h bwr
      exact eYO a (Or.inl rfl) ⟨hzpos.1.trans_le bwr.2, h⟩
  have hbase (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : (u, 1 - u) ∈ segment ℝ a b := by
    have msC : u ∈ Prod.fst '' segment ℝ a b :=
      r8.symm ▸ ⟨hmin.trans hu.1, hu.2.trans hmax⟩
    obtain ⟨w, hw, hwu⟩ := msC
    have hwH := msB w hw
    have heq : w = (u, 1 - u) := Prod.ext hwu (by linarith)
    exact heq ▸ hw
  have hA : (1, 0) ∈ ({a, b} : Set (ℝ × ℝ)) :=
    hinc ⟨by simpa using hbase 1 ⟨zero_le_one, le_rfl⟩, Or.inl rfl⟩
  have hB : (0, 1) ∈ ({a, b} : Set (ℝ × ℝ)) :=
    hinc ⟨by simpa using hbase 0 ⟨le_rfl, zero_le_one⟩, Or.inr rfl⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hA hB
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · have h := hA.trans hB.symm
    norm_num at h
  · exact Or.inl ⟨hA.symm, hB.symm⟩
  · exact Or.inr ⟨hB.symm, hA.symm⟩
  · have h := hA.trans hB.symm
    norm_num at h
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
theorem zFJ {a b : ℝ × ℝ}
    (ha : min a.1 a.2 < 0) (hb : 0 < b.1 ∧ 0 < b.2)
    (haH : a.1 + a.2 < 1) (hbH : b.1 + b.2 < 1) :
    ∃ w ∈ openSegment ℝ a b, w ∈ by5 ∧ w.1 + w.2 < 1 := by
  let g : ℝ → ℝ := fun t =>
    min (AffineMap.lineMap a b t).1 (AffineMap.lineMap a b t).2
  have w8 : Qi (AffineMap.lineMap a b : ℝ → ℝ × ℝ) :=
    AffineMap.lineMap_continuous
  have hg : Qi g := w8.fst.min w8.snd
  have hg0 : g 0 < 0 := by simpa only [g, AffineMap.lineMap_apply_zero] using ha
  have hg1 : 0 < g 1 := by
    simpa only [g, AffineMap.lineMap_apply_one, lt_min_iff] using hb
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 by norm_num)
    hg.continuousOn ⟨hg0, hg1⟩
  let w := AffineMap.lineMap a b t
  have hw : w ∈ openSegment ℝ a b := lineMap_mem_openSegment ℝ a b ht
  have hw0 : min w.1 w.2 = 0 := ht0
  have hnonneg : 0 ≤ w.1 ∧ 0 ≤ w.2 := le_min_iff.mp (by rw [hw0])
  have kF : Convex ℝ {x : ℝ × ℝ | x.1 + x.2 < 1} :=
    (convex_Iio (𝕜 := ℝ) 1).linear_preimage
      (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)
  have hwH : w.1 + w.2 < 1 := kF.openSegment_subset haH hbH hw
  refine ⟨w, hw, ?_, hwH⟩
  apply (b7q w).mpr
  rcases min_eq_iff.mp hw0 with ⟨hx, _⟩ | ⟨hy, _⟩
  · exact Or.inr ⟨hx, hnonneg.2, by linarith⟩
  · exact Or.inl ⟨hnonneg.1, by linarith, hy⟩
theorem iIk {a b z : ℝ × ℝ}
    (hz : z ∈ segment ℝ a b) (hzT : z ∈ interior aFX)
    (kO : segment ℝ a b ∩ by5 ⊆ {(1, 0), (0, 1)}) :
    ∃ c ∈ ({a, b} : Set (ℝ × ℝ)), c ∈ interior aFX ∧
      c.1 + c.2 ≤ z.1 + z.2 := by
  rw [coj] at hzT
  let L : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
  have hmin : min (L a) (L b) ≤ L z :=
    ((convex_Ici (𝕜 := ℝ) (min (L a) (L b))).linear_preimage L).segment_subset
      (show min (L a) (L b) ≤ L a from min_le_left _ _)
      (show min (L a) (L b) ≤ L b from min_le_right _ _) hz
  obtain ⟨c, hc, hcH⟩ : ∃ c ∈ ({a, b} : Set (ℝ × ℝ)), L c ≤ L z := by
    rcases le_total (L a) (L b) with hab | hba
    · exact ⟨a, Or.inl rfl, by simpa only [min_eq_left hab] using hmin⟩
    · exact ⟨b, Or.inr rfl, by simpa only [min_eq_right hba] using hmin⟩
  change c.1 + c.2 ≤ z.1 + z.2 at hcH
  have qsL : c ∈ segment ℝ a b := by
    rcases hc with rfl | rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have j6Y : c.1 + c.2 < 1 := hcH.trans_lt hzT.2.2
  have qsM (w : ℝ × ℝ) (hw : w ∈ segment ℝ a b) (hwC : w ∈ by5) :
      w.1 + w.2 = 1 := by
    rcases kO ⟨hw, hwC⟩ with rfl | rfl <;> norm_num
  have hcT : c ∈ aFX := by
    by_contra hcT
    have hneg : min c.1 c.2 < 0 := by
      apply lt_of_not_ge
      intro hge
      have hnn := le_min_iff.mp hge
      exact hcT ⟨hnn.1, hnn.2, j6Y.le⟩
    obtain ⟨w, hw, hwC, hwH⟩ := zFJ hneg
      ⟨hzT.1, hzT.2.1⟩ j6Y hzT.2.2
    have eYK : w ∈ segment ℝ a b :=
      (convex_segment (𝕜 := ℝ) a b).openSegment_subset qsL hz hw
    exact hwH.ne (qsM w eYK hwC)
  have hcC : c ∉ by5 := fun h => j6Y.ne (qsM c qsL h)
  have hcx : 0 < c.1 := by
    by_contra! h
    have heq : c.1 = 0 := le_antisymm h hcT.1
    exact hcC ((b7q c).mpr (Or.inr ⟨heq, hcT.2.1, by linarith⟩))
  have hcy : 0 < c.2 := by
    by_contra! h
    have heq : c.2 = 0 := le_antisymm h hcT.2.1
    exact hcC ((b7q c).mpr (Or.inl ⟨hcT.1, by linarith, heq⟩))
  refine ⟨c, hc, ?_, hcH⟩
  rw [coj]
  exact ⟨hcx, hcy, j6Y⟩
end Poincare.Manifold.kG.Plane
end
section
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E V : Type*} [Qb E] [Qd ℝ E]
  [Qb V] [Qd ℝ V]
noncomputable def aFU (ρ : ℝ → ℝ) (P : ℤ → E) (t : ℝ) : E :=
  let j := ⌊t + 1 / 2⌋
  aIp ρ (P j) (P j - P (j - 1)) (P (j + 1) - P j) (t - j)
theorem cKN {ρ : ℝ → ℝ} (P : ℤ → E) {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (i : ℤ) {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ)) :
    aFU ρ P t =
      aIp ρ (P i) (P i - P (i - 1)) (P (i + 1) - P i) (t - i) := by
  let j : ℤ := ⌊t + 1 / 2⌋
  have cku : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have cGq : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hji : i - 2 < j := by
    have h : (i : ℝ) - 2 < j := by linarith [ht.1]
    exact_mod_cast h
  have hij : j < i + 2 := by
    have h : (j : ℝ) < (i : ℝ) + 2 := by linarith [ht.2]
    exact_mod_cast h
  have hcases : j = i - 1 ∨ j = i ∨ j = i + 1 := by omega
  change aIp ρ (P j) (P j - P (j - 1)) (P (j + 1) - P j) (t - j) = _
  rcases hcases with hj | hj | hj
  · rw [hj] at cGq ⊢
    rw [Int.cast_sub, Int.cast_one] at cGq ⊢
    have hleft : t - (i : ℝ) ≤ -δ := by linarith
    have hright : δ ≤ t - ((i : ℝ) - 1) := by linarith [ht.1]
    rw [(gNF _ _ _ hδ htail hbound).2.1 _ hright,
      (gNF _ _ _ hδ htail hbound).1 _ hleft]
    simp only [sub_add_cancel]
    module
  · rw [hj]
  · rw [hj] at cku ⊢
    rw [Int.cast_add, Int.cast_one] at cku ⊢
    have hleft : t - ((i : ℝ) + 1) ≤ -δ := by linarith [ht.2]
    have hright : δ ≤ t - (i : ℝ) := by linarith
    rw [(gNF _ _ _ hδ htail hbound).1 _ hleft,
      (gNF _ _ _ hδ htail hbound).2.1 _ hright]
    simp only [add_sub_cancel_right]
    module
theorem gNE {ρ : ℝ → ℝ} {P : V → ℤ → E} {δ : ℝ}
    (hδ : 0 < δ) (aqE : δ < 1 / 2)
    (htail : ∀ s, δ ≤ |s| → ρ s = |s|)
    (hbound : ∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ)
    (hρ : Qf ℝ ∞ ρ) (hP : ∀ i, Qf ℝ ∞ (fun z => P z i)) :
    Qf ℝ ∞ (fun x : V × ℝ => aFU ρ (P x.1) x.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let i : ℤ := ⌊x.2 + 1 / 2⌋
  have c3J : (i : ℝ) ≤ x.2 + 1 / 2 := Int.floor_le _
  have f2I : x.2 + 1 / 2 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hx : x.2 ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) := by
    constructor <;> linarith
  have hF : Qf ℝ ∞ (fun y : V × ℝ =>
      aIp ρ (P y.1 i) (P y.1 i - P y.1 (i - 1))
        (P y.1 (i + 1) - P y.1 i) (y.2 - i)) :=
    (zu6 hρ (hP i) ((hP i).sub (hP (i - 1)))
      ((hP (i + 1)).sub (hP i))).comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
  apply hF.contDiffAt.congr_of_eventuallyEq
  have hU : ∀ᶠ y : V × ℝ in 𝓝 x,
      y.2 ∈ Ioo ((i : ℝ) - 1 + δ) ((i : ℝ) + 1 - δ) :=
    continuous_snd.continuousAt (isOpen_Ioo.mem_nhds hx)
  filter_upwards [hU] with y hy
  exact cKN (P y.1) hδ aqE htail hbound i hy
theorem qnI (ρ : ℝ → ℝ) (P : ℤ → E) (n : ℤ)
    (hP : ∀ i, P (i + n) = P i) : Periodic (aFU ρ P) (n : ℝ) := by
  intro t
  have hfloor : ⌊t + (n : ℝ) + 1 / 2⌋ = ⌊t + 1 / 2⌋ + n := by
    rw [show t + (n : ℝ) + 1 / 2 = (t + 1 / 2) + n by ring,
      Int.floor_add_intCast]
  simp only [aFU, hfloor, Int.cast_add]
  rw [show ⌊t + 1 / 2⌋ + n - 1 = (⌊t + 1 / 2⌋ - 1) + n by omega,
    show ⌊t + 1 / 2⌋ + n + 1 = (⌊t + 1 / 2⌋ + 1) + n by omega]
  simp only [hP]
  congr 1
  ring
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped Manifold ContDiff RealInnerProductSpace
namespace Poincare.Manifold.kG.Plane
variable {E F : Type*} [Qb E] [Qq ℝ E]
variable [Fact (Module.finrank ℝ E = 2)]
variable [Qb F] [Qd ℝ F]
noncomputable def cDo (o : Jd ℝ E (Fin 2))
    (C : ℝ × E → F) (p : ℝ × E) : F :=
  fderiv ℝ (fun x => C (p.1, x)) p.2 (o.rightAngleRotation p.2)
theorem qsV (o : Jd ℝ E (Fin 2))
    {C : ℝ × E → F} {p : ℝ × E} (hC : Qz ℝ ∞ C p) :
    Qz ℝ ∞ (cDo o C) p := by
  have hU : Qz ℝ ∞ (fun u : (ℝ × E) × E => C (u.1.1, u.2))
      (p, p.2) :=
    hC.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hD : Qz ℝ ∞
      (fun u : ℝ × E => fderiv ℝ (fun x => C (u.1, x)) u.2) p :=
    hU.fderiv contDiffAt_snd (by simp)
  exact hD.clm_apply (o.rightAngleRotation.contDiff.contDiffAt.comp p contDiffAt_snd)
noncomputable def bMY (o : Jd ℝ E (Fin 2))
    (C : ℝ × E → E) (p : ℝ × E) : E :=
  ‖cDo o C p‖⁻¹ • o.rightAngleRotation (cDo o C p)
theorem zF2 (o : Jd ℝ E (Fin 2))
    (C : ℝ × E → E) (p : ℝ × E) (hv : cDo o C p ≠ 0) :
    ‖bMY o C p‖ = 1 := by
  rw [bMY, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), o.rightAngleRotation.norm_map,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
theorem zF3 (o : Jd ℝ E (Fin 2))
    (C : ℝ × E → E) (p : ℝ × E) :
    inner ℝ (bMY o C p) (cDo o C p) = 0 := by
  rw [bMY, real_inner_smul_left, o.inner_rightAngleRotation_self, mul_zero]
theorem msK (o : Jd ℝ E (Fin 2))
    {C : ℝ × E → E} {p : ℝ × E} (hC : Qz ℝ ∞ C p)
    (hv : cDo o C p ≠ 0) :
    Qz ℝ ∞ (bMY o C) p := by
  have hV := qsV o hC
  exact (((contDiffAt_norm ℝ hv).comp p hV).inv (norm_ne_zero_iff.mpr hv)).smul
    (o.rightAngleRotation.contDiff.contDiffAt.comp p hV)
theorem zFY (o : Jd ℝ E (Fin 2))
    (q0 : sphere (0 : E) 1) (c : ℝ → sphere (0 : E) 1 → F)
    (hc : Qk (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, F) ∞
      (fun p : ℝ × sphere (0 : E) 1 => c p.1 p.2))
    (z : ℝ) (q : sphere (0 : E) 1)
    (hi : Injective (mfderiv (𝓡 1) 𝓘(ℝ, F) (c z) q)) :
    cDo o (a14 q0 c) (z, (q : E)) ≠ 0 := by
  apply zF4 o q
    (hGc := fun p => qoL q0 c z p) (hi := hi)
  have hC := fqO q0 c hc
  have hp : (z, (q : E)) ∈ univ ×ˢ ({0} : Set E)ᶜ :=
    ⟨mem_univ _, ne_zero_of_mem_unit_sphere q⟩
  exact ((hC.contDiffAt ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds hp)).comp
    (q : E) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
end Poincare.Manifold.kG.Plane
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.bYl
private abbrev S2 := sphere (0 : Qc Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real Plane = 1 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank Real (EuclideanSpace Real (Fin 3)) = 2 + 1) := ⟨by simp⟩
theorem zHr
    (e : Qe Plane S2)
    (he : Qj (𝓡 2) (𝓡 2) ∞ e e.source)
    (hei : Qj (𝓡 2) (𝓡 2) ∞ e.symm e.target)
    (hsource : closedBall 0 1 ⊆ e.source)
    {ε : Real} (hε : 0 < ε) (T : Qe (Circle × Real) S2)
    (hT : Qj Iprod (𝓡 2) ∞ T T.source)
    (hTi : Qj (𝓡 2) Iprod ∞ T.symm T.target)
    (bdQ : T.source = univ ×ˢ Ioo (-ε) ε)
    (hcenter : range (fun p : Circle => T (p, 0)) = e '' sphere (0 : Plane) 1) :
    ∃ q : Qg (𝓡 1) (𝓡 1) Circle Circle ∞,
      ∀ p : Circle, T (q p, 0) = e p := by
  have hpS (p : Circle) : (p : Plane) ∈ e.source := hsource (sphere_subset_closedBall p.property)
  have hT0 (p : Circle) : (p, (0 : Real)) ∈ T.source := by
    rw [bdQ]
    exact ⟨mem_univ _, by constructor <;> linarith⟩
  have qtt (p : Circle) : e p ∈ T.target := by
    obtain ⟨q, hq⟩ := hcenter.symm ▸ (mem_image_of_mem e p.property)
    rw [← hq]
    exact T.map_source (hT0 q)
  have zHx (p : Circle) : (T.symm (e p)).2 = 0 := by
    obtain ⟨q, hq⟩ := hcenter.symm ▸ (mem_image_of_mem e p.property)
    rw [← hq, T.left_inv (hT0 q)]
  have qtu (p : Circle) : T (p, 0) ∈ e.target := by
    obtain ⟨x, hx, hxe⟩ := hcenter ▸ mem_range_self p
    rw [← hxe]
    exact e.map_source (hsource (sphere_subset_closedBall hx))
  have qtv (p : Circle) : e.symm (T (p, 0)) ∈ sphere (0 : Plane) 1 := by
    obtain ⟨x, hx, hxe⟩ := hcenter ▸ mem_range_self p
    rw [← hxe, e.left_inv (hsource (sphere_subset_closedBall hx))]
    exact hx
  let Q : Circle -> Circle := fun p => (T.symm (e p)).1
  let P : Circle -> Circle := fun p => ⟨e.symm (T (p, 0)), qtv p⟩
  have hQ (p : Circle) : T (Q p, 0) = e p := by
    have hpair : (Q p, (0 : Real)) = T.symm (e p) := Prod.ext rfl (zHx p).symm
    rw [hpair, T.right_inv (qtt p)]
  have hP (p : Circle) : e (P p) = T (p, 0) := e.right_inv (qtu p)
  have hPQ (p : Circle) : P (Q p) = p := by
    apply Subtype.ext
    change e.symm (T (Q p, 0)) = (p : Plane)
    rw [hQ, e.left_inv (hpS p)]
  have hQP (p : Circle) : Q (P p) = p := by
    change (T.symm (e (P p))).1 = p
    rw [hP, T.left_inv (hT0 p)]
  have hQs : Qk (𝓡 1) (𝓡 1) ∞ Q := by
    intro p
    exact contMDiff_fst.contMDiffAt.comp p
      ((hTi.contMDiffAt (T.open_target.mem_nhds (qtt p))).comp p
        ((he.contMDiffAt (e.open_source.mem_nhds (hpS p))).comp p (contMDiff_coe_sphere p)))
  have hPs : Qk (𝓡 1) (𝓡 1) ∞ P := by
    have hs : Qk (𝓡 1) (𝓡 2) ∞ (fun p : Circle => e.symm (T (p, 0))) := by
      intro p
      exact (hei.contMDiffAt (e.open_target.mem_nhds (qtu p))).comp p
        ((hT.contMDiffAt (T.open_source.mem_nhds (hT0 p))).comp p
          ((contMDiff_id.prodMk contMDiff_const) p))
    exact hs.codRestrict_sphere qtv
  exact ⟨{ toFun := Q
           invFun := P
           left_inv := hPQ
           right_inv := hQP
           contMDiff_toFun := hQs
           contMDiff_invFun := hPs }, hQ⟩
end Poincare.Manifold.kG.bYl
end
end
section
noncomputable section
open Set Metric
namespace Poincare.Topology
theorem waC
    {C : Type*} [Qa C] [CompactSpace C] [Nonempty C] :
    ¬ Nonempty ((C × ℝ) ≃ₜ Qc ℝ (Fin 3)) := by
  rintro ⟨e⟩
  let f : Qc ℝ (Fin 3) → ℝ := fun x => (e.symm x).2
  have hf : Qi f := continuous_snd.comp e.symm.continuous
  have hc : Qm (range (fun c : C => e (c, (0 : ℝ)))) :=
    isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨r, hr, hcr⟩ := hc.isBounded.exists_pos_norm_lt
  have hfc := (isCompact_closedBall (0 : Qc ℝ (Fin 3)) r).image hf
  obtain ⟨a, ha, hfa⟩ := hfc.isBounded.exists_pos_norm_lt
  let c : C := Classical.choice inferInstance
  have hout (s : ℝ) (hs : ‖s‖ = a) : r ≤ ‖e (c, s)‖ := by
    by_contra h
    have hin : e (c, s) ∈ closedBall (0 : Qc ℝ (Fin 3)) r := by
      simpa only [mem_closedBall, dist_zero_right] using (not_le.mp h).le
    have hlt := hfa (f (e (c, s))) ⟨e (c, s), hin, rfl⟩
    have heq : f (e (c, s)) = s := by simp [f]
    rw [heq, hs] at hlt
    exact (lt_irrefl a) hlt
  have hneg := hout (-a) (by simp [abs_of_pos ha])
  have hpos := hout a (by simp [abs_of_pos ha])
  have hconn := jVo
    (E := Qc ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank]; norm_num) hr
  obtain ⟨x, hx, hfx⟩ := hconn.intermediate_value hneg hpos hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f (e (c, -a))) (f (e (c, a))) by
      simp [f, ha.le])
  have heq : e ((e.symm x).1, (0 : ℝ)) = x := by
    have : (e.symm x).2 = 0 := hfx
    simpa only [← this] using e.apply_symm_apply x
  have hlt := hcr x ⟨(e.symm x).1, heq⟩
  exact (not_lt_of_ge hx) hlt
end Poincare.Topology
end
end
section
set_option autoImplicit true
open Set Topology
namespace Poincare.Topology
theorem fkq
    {Y X : Type*} [Qa Y] [CompactSpace Y] [ConnectedSpace Y]
    [Qa X] [T2Space X] [Qw X]
    [LocallyPathConnectedSpace X] {r : ℝ} (hr : 0 < r) {U : Set X}
    (hU : IsOpen U) (e : (Y × Ioo (-r) r) ≃ₜ U) :
    let S := range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X))
    ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = Sᶜ ∧ frontier A = S ∧ frontier B = S ∧
      (fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0} ⊆ A ∧
      (fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)} ⊆ B := by
  dsimp only
  let S := range (fun y : Y => (e (y, ⟨0, neg_lt_zero.mpr hr, hr⟩) : X))
  obtain ⟨f, hf, hzero⟩ := zut r hr hU e
  let A : Set X := f ⁻¹' Iio 0
  let B : Set X := f ⁻¹' Ioi 0
  have hA : IsOpen A := isOpen_Iio.preimage f.continuous
  have hB : IsOpen B := isOpen_Ioi.preimage f.continuous
  have hneg (z : Y × Ioo (-r) r) : (e z : X) ∈ A ↔ (z.2 : ℝ) < 0 := by
    change f (e z : X) < 0 ↔ _
    rw [hf z.1 z.2, zuq hr]
  have hpos (z : Y × Ioo (-r) r) : (e z : X) ∈ B ↔ 0 < (z.2 : ℝ) := by
    change 0 < f (e z : X) ↔ _
    rw [hf z.1 z.2, zup hr]
  have hL : (fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0} ⊆ A := by
    rintro x ⟨z, hz, rfl⟩
    exact (hneg z).mpr hz
  have hR : (fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)} ⊆ B := by
    rintro x ⟨z, hz, rfl⟩
    exact (hpos z).mpr hz
  have hAU : A ∩ U = (fun z => (e z : X)) '' {z | (z.2 : ℝ) < 0} := by
    ext x
    constructor
    · rintro ⟨hxA, hxU⟩
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hxU⟩
      have hzx := congrArg Subtype.val hz
      exact ⟨z, (hneg z).mp (hzx.symm ▸ hxA), hzx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hneg z).mpr hz, (e z).property⟩
  have hBU : B ∩ U = (fun z => (e z : X)) '' {z | 0 < (z.2 : ℝ)} := by
    ext x
    constructor
    · rintro ⟨hxB, hxU⟩
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hxU⟩
      have hzx := congrArg Subtype.val hz
      exact ⟨z, (hpos z).mp (hzx.symm ▸ hxB), hzx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hpos z).mpr hz, (e z).property⟩
  have hdis : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact lt_asymm (show f x < 0 from hx) (show 0 < f x from hy)
  have hSA : frontier A ⊆ S := by
    intro x hx
    apply (hzero x).mp
    have h := f.continuous.frontier_preimage_subset (Iio 0) hx
    simpa only [frontier_Iio, mem_preimage, mem_singleton_iff] using h
  have hSB : frontier B ⊆ S := by
    intro x hx
    apply (hzero x).mp
    have h := f.continuous.frontier_preimage_subset (Ioi 0) hx
    simpa only [frontier_Ioi, mem_preimage, mem_singleton_iff] using h
  have hSU : S ⊆ U := by
    rintro x ⟨y, rfl⟩
    exact (e _).property
  have hAc : IsConnected (A ∩ U) := hAU ▸ gxY hr e
  have hBc : IsConnected (B ∩ U) := hBU ▸ gxZ hr e
  have bz7 : A ≠ univ := by
    intro h
    obtain ⟨x, hxB, _⟩ := hBc.nonempty
    exact Set.disjoint_left.mp hdis (h ▸ mem_univ x) hxB
  have bu2 : B ≠ univ := by
    intro h
    obtain ⟨x, hxA, _⟩ := hAc.nonempty
    exact Set.disjoint_left.mp hdis hxA (h ▸ mem_univ x)
  refine ⟨A, B, hA, hB,
    eSw hA hU hAc (hSA.trans hSU) bz7,
    eSw hB hU hBc (hSB.trans hSU) bu2,
    hdis, ?_, Subset.antisymm hSA ?_, Subset.antisymm hSB ?_, hL, hR⟩
  · ext x
    change (f x < 0 ∨ 0 < f x) ↔ x ∉ S
    rw [← hzero x]
    exact lt_or_lt_iff_ne
  · rintro x ⟨y, rfl⟩
    refine ⟨closure_mono hL (gx0 hr e y), ?_⟩
    intro hi
    have h := interior_subset hi
    change f (e (y, ⟨0, _⟩) : X) < 0 at h
    rw [hf, moP] at h
    exact lt_irrefl _ h
  · rintro x ⟨y, rfl⟩
    refine ⟨closure_mono hR (gx1 hr e y), ?_⟩
    intro hi
    have h := interior_subset hi
    change 0 < f (e (y, ⟨0, _⟩) : X) at h
    rw [hf, moP] at h
    exact lt_irrefl _ h
end Poincare.Topology
end
section
open Set
namespace ContinuousAffineMap
theorem m03
    {E F : Type*} [Qb E] [Qd ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qd ℝ F]
    [FiniteDimensional ℝ F]
    (ell : E →ᴬ[ℝ] ℝ) (v : E) (hv : ell.contLinear v = 1)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    ∃ H : E ≃ₜ (F × ℝ), ∀ z, (H z).2 = ell z := by
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  obtain ⟨a, r, hra, har, ha⟩ := ell.toAffineMap.ccX hell hdim
  have hadd (z : E) (t : ℝ) : ell (z + t • v) = ell z + t := by
    simpa only [vadd_eq_add, map_smul, hv, smul_eq_mul, mul_one, add_comm]
      using ell.map_vadd z (t • v)
  have hzero (z : E) : ell (z - ell z • v) = 0 := by
    simpa only [neg_smul, ← sub_eq_add_neg, sub_self] using hadd z (-ell z)
  have ju (w : F) (t : ℝ) : ell (a w + t • v) = t := by
    have haw : ell (a w) = 0 := ha w
    rw [hadd, haw, zero_add]
  let H : E ≃ₜ (F × ℝ) :=
    { toFun := fun z => (r (z - ell z • v), ell z)
      invFun := fun z => a z.1 + z.2 • v
      left_inv := by
        intro z
        change a (r (z - ell z • v)) + ell z • v = z
        rw [har (hzero z), sub_add_cancel]
      right_inv := by
        intro z
        change (r (a z.1 + z.2 • v - ell (a z.1 + z.2 • v) • v),
          ell (a z.1 + z.2 • v)) = z
        rw [ju]
        simp only [add_sub_cancel_right]
        exact Prod.ext (hra z.1) rfl
      continuous_toFun :=
        (r.continuous.comp (continuous_id.sub
          (ell.continuous.smul continuous_const))).prodMk ell.continuous
      continuous_invFun :=
        (a.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const) }
  exact ⟨H, fun _ => rfl⟩
end ContinuousAffineMap
end
section
open Set
namespace PoincareMT.aY
private theorem rek
    {X : Type*} [Qa X] {s S T : Set X}
    (hs : IsPreconnected s) (hS : IsClosed S) (hT : IsClosed T)
    (hcover : s ⊆ S ∪ T) (kO : ∀ x ∈ s, x ∉ S ∩ T)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : x ∈ S ↔ y ∈ S := by
  have transfer {a b : X} (ha : a ∈ s) (hb : b ∈ s) (haS : a ∈ S) : b ∈ S := by
    by_contra hbS
    obtain ⟨z, hzs, hzS, hzT⟩ := isPreconnected_closed_iff.mp hs S T hS hT hcover
      ⟨a, ha, haS⟩ ⟨b, hb, (hcover hb).resolve_left hbS⟩
    exact kO z hzs ⟨hzS, hzT⟩
  exact ⟨transfer hx hy, transfer hy hx⟩
theorem abv3
    {A X : Type*} [Qa A] [CompactSpace A] [Qa X]
    {f : A × Icc (-1 : ℝ) 1 → X} (hf : Qi f)
    {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (hcover : ∀ p, f p ∈ S ∪ T)
    {U : Set A} (hU : IsOpen U)
    (agO : ∀ a, f (a, ⟨0, by norm_num⟩) ∈ S ∩ T → a ∈ U)
    {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ a ∈ U, ∀ t : Icc (-1 : ℝ) 1, |(t : ℝ)| ≤ r →
      (f (a, t) ∈ S ∩ T ↔ f (a, ⟨0, by norm_num⟩) ∈ S ∩ T)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ ≤ r ∧
      ∀ (a : A) (t : Icc (-1 : ℝ) 1), |(t : ℝ)| ≤ δ →
        (f (a, t) ∈ S ↔ f (a, ⟨0, by norm_num⟩) ∈ S) ∧
        (f (a, t) ∈ T ↔ f (a, ⟨0, by norm_num⟩) ∈ T) := by
  classical
  let I := Icc (-1 : ℝ) 1
  let zero : I := ⟨0, by dsimp [I]; norm_num⟩
  let W : Set (A × I) := Prod.fst ⁻¹' U ∪ f ⁻¹' (S ∩ T)ᶜ
  have hW : IsOpen W :=
    (hU.preimage continuous_fst).union (((hS.inter hT).isOpen_compl).preimage hf)
  have hzero (a : A) : (a, zero) ∈ W := by
    by_cases h : f (a, zero) ∈ S ∩ T
    · exact Or.inl (agO a h)
    · exact Or.inr h
  obtain ⟨ε, hε, au7, aG1⟩ :=
    continuous_id.ciJ hW hzero
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr
  have hδε : δ ≤ ε := min_le_left _ _
  have hδr : δ ≤ r := min_le_right _ _
  have aqC : δ ≤ 1 / 2 := hδε.trans au7
  have ajN (a : A) (t : I) (ht : |(t : ℝ)| ≤ δ) :
      f (a, t) ∈ S ∩ T ↔ f (a, zero) ∈ S ∩ T := by
    by_cases ha : a ∈ U
    · exact hlocal a ha t (ht.trans hδr)
    · have hnot : f (a, t) ∉ S ∩ T := (aG1 a t (ht.trans hδε)).resolve_left ha
      exact iff_of_false hnot (fun h => ha (agO a h))
  refine ⟨δ, hδ, aqC, hδr, ?_⟩
  intro a t ht
  by_cases hcenter : f (a, zero) ∈ S ∩ T
  · have hmarked := (ajN a t ht).mpr hcenter
    exact ⟨iff_of_true hmarked.1 hcenter.1, iff_of_true hmarked.2 hcenter.2⟩
  let lo : I := ⟨-δ, by constructor <;> linarith⟩
  let hi : I := ⟨δ, by constructor <;> linarith⟩
  let g : I → X := fun v => f (a, v)
  have hg : Qi g := hf.comp (continuous_const.prodMk continuous_id)
  have ahM : IsPreconnected (Icc lo hi) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have himage : Subtype.val '' Icc lo hi = Icc (-δ) δ := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hv
        exact ⟨⟨v, by constructor <;> linarith [hv.1, hv.2]⟩, hv, rfl⟩
    rw [himage]
    exact isPreconnected_Icc
  have hconn : IsPreconnected (g '' Icc lo hi) := ahM.image g hg.continuousOn
  have asK : g '' Icc lo hi ⊆ S ∪ T := by
    rintro _ ⟨v, _, rfl⟩
    exact hcover (a, v)
  have kO : ∀ x ∈ g '' Icc lo hi, x ∉ S ∩ T := by
    rintro _ ⟨v, hv, rfl⟩ h
    exact hcenter ((ajN a v (abs_le.mpr hv)).mp h)
  have ht' : g t ∈ g '' Icc lo hi := mem_image_of_mem g (abs_le.mp ht)
  have hz' : g zero ∈ g '' Icc lo hi := mem_image_of_mem g ⟨by change -δ ≤ 0; linarith,
    by change (0 : ℝ) ≤ δ; linarith⟩
  exact ⟨rek hconn hS hT asK kO ht' hz',
    rek hconn hT hS
      (by simpa only [union_comm] using asK)
      (by simpa only [inter_comm] using kO) ht' hz'⟩
end PoincareMT.aY
end
section
open Set Metric unitInterval NormedSpace
namespace PoincareMT.aY
noncomputable def cpP (t : I) : ℝ := 1 - (t : ℝ) / 2
lemma iWo (t : I) : 0 < cpP t := by
  have := t.property.2
  dsimp [cpP]
  linarith
noncomputable def eiO (t r : I) : I :=
  ⟨min 1 ((r : ℝ) / cpP t),
    le_min zero_le_one (div_nonneg r.property.1 (iWo t).le),
    min_le_left _ _⟩
noncomputable def cWu (t r : I) : I :=
  ⟨max 0 (min ((r : ℝ) - cpP t) (1 - (r : ℝ))),
    le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (by linarith [r.property.1]))⟩
lemma abvR :
    Qi (fun z : I × I => eiO z.1 z.2) := by
  apply Continuous.subtype_mk
  exact continuous_const.min
    ((continuous_subtype_val.comp continuous_snd).div
      (by unfold cpP; fun_prop)
      (fun z => ne_of_gt (iWo z.1)))
lemma abvS :
    Qi (fun z : I × I => cWu z.1 z.2) := by
  apply Continuous.subtype_mk
  unfold cpP
  fun_prop
theorem abvK
    {E Y : Type*} [Qb E] [Qd ℝ E]
    [Jc E] [Nontrivial E] [Qa Y]
    (f : C(closedBall (0 : E) 1, Y))
    (c : C(sphere (0 : E) 1 × I, Y))
    (hc : ∀ u : sphere (0 : E) 1,
      c (u, 0) = f ⟨u, sphere_subset_closedBall u.property⟩) :
    ∃ H : C(I × closedBall (0 : E) 1, Y),
      (∀ x, H (0, x) = f x) ∧
      (∀ (t : I) (u : sphere (0 : E) 1),
        H (t, ⟨u, sphere_subset_closedBall u.property⟩) =
          f ⟨u, sphere_subset_closedBall u.property⟩) ∧
      ∀ (r : I) (u : sphere (0 : E) 1), (1 / 2 : ℝ) ≤ r →
        H (1, a07 E (r, u)) = c (u, cWu 1 r) := by
  classical
  let inner : C(I × (I × sphere (0 : E) 1), Y) :=
    ⟨fun z => f (a07 E (eiO z.1 z.2.1, z.2.2)),
      f.continuous.comp ((a07 E).continuous.comp
        ((abvR.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd)))⟩
  let outer : C(I × (I × sphere (0 : E) 1), Y) :=
    ⟨fun z => c (z.2.2, cWu z.1 z.2.1),
      c.continuous.comp ((continuous_snd.comp continuous_snd).prodMk
        (abvS.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))⟩
  have ajN (z : I × (I × sphere (0 : E) 1))
      (hz : (z.2.1 : ℝ) = cpP z.1) : inner z = outer z := by
    have hi : eiO z.1 z.2.1 = 1 := by
      apply Subtype.ext
      simp [eiO, hz, ne_of_gt (iWo z.1)]
    have ho : cWu z.1 z.2.1 = 0 := by
      apply Subtype.ext
      simp [cWu, hz]
    change f (a07 E (eiO z.1 z.2.1, z.2.2)) =
      c (z.2.2, cWu z.1 z.2.1)
    rw [hi, ho, hc]
    congr 1
    exact Subtype.ext (one_smul ℝ _)
  let T : C(I × (I × sphere (0 : E) 1), Y) :=
    ⟨fun z => if (z.2.1 : ℝ) ≤ cpP z.1 then inner z else outer z,
      continuous_if_le (by fun_prop) (by unfold cpP; fun_prop)
        inner.continuous.continuousOn outer.continuous.continuousOn ajN⟩
  let p : C(I × (I × sphere (0 : E) 1), I × closedBall (0 : E) 1) :=
    ⟨fun z => (z.1, a07 E z.2),
      continuous_fst.prodMk ((a07 E).continuous.comp continuous_snd)⟩
  have hp : Function.Surjective p := by
    rintro ⟨t, x⟩
    obtain ⟨z, hz⟩ := gbk E x
    exact ⟨(t, z), Prod.ext rfl hz⟩
  have hpq : Topology.IsQuotientMap p :=
    Topology.IsQuotientMap.of_surjective_continuous hp p.continuous
  have xg : Function.FactorsThrough T p := by
    intro z w hzw
    have ht : z.1 = w.1 := congrArg (fun v : I × closedBall (0 : E) 1 => v.1) hzw
    have hr := (gWs E z.2 w.2).mp (congrArg Prod.snd hzw)
    rcases hr with ⟨hr, hz | hu⟩
    · have hw : w.2.1 = 0 := hr.symm.trans hz
      have hzi : (z.2.1 : ℝ) ≤ cpP z.1 := by
        rw [hz]; exact (iWo z.1).le
      have hwi : (w.2.1 : ℝ) ≤ cpP w.1 := by
        rw [hw]; exact (iWo w.1).le
      change (if _ then inner z else outer z) = (if _ then inner w else outer w)
      rw [if_pos hzi, if_pos hwi]
      change f (a07 E (eiO z.1 z.2.1, z.2.2)) =
        f (a07 E (eiO w.1 w.2.1, w.2.2))
      congr 1
      apply Subtype.ext
      simp [a07, eiO, hz, hw]
    · exact congrArg T (Prod.ext ht (Prod.ext hr hu))
  let H := hpq.lift T xg
  have hH (t : I) (r : I) (u : sphere (0 : E) 1) :
      H (t, a07 E (r, u)) = T (t, r, u) :=
    congrArg (fun k : C(I × (I × sphere (0 : E) 1), Y) => k (t, r, u))
      (hpq.lift_comp T xg)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨⟨r, u⟩, rfl⟩ := gbk E x
    rw [hH]
    have hi : eiO 0 r = r := by
      apply Subtype.ext
      simp [eiO, cpP, min_eq_right r.property.2]
    change (if _ then inner (0, r, u) else outer (0, r, u)) = _
    rw [if_pos (show (r : ℝ) ≤ cpP 0 by
      simpa [cpP] using r.property.2)]
    change f (a07 E (eiO 0 r, u)) = _
    rw [hi]
  · intro t u
    have hu : a07 E (1, u) =
        ⟨u, sphere_subset_closedBall u.property⟩ := Subtype.ext (one_smul ℝ _)
    rw [← hu, hH]
    have ho : cWu t 1 = 0 := by
      apply Subtype.ext
      simp [cWu, min_eq_right (by
        dsimp [cpP]; linarith [t.property.1] :
          (0 : ℝ) ≤ 1 - cpP t)]
    change (if _ then inner (t, 1, u) else outer (t, 1, u)) = _
    split_ifs with ht
    · have ht' : (1 : ℝ) = cpP t := by
        dsimp [cpP] at *
        linarith [t.property.1]
      rw [ajN (t, 1, u) ht']
      exact (congrArg (fun s => c (u, s)) ho).trans ((hc u).trans (congrArg f hu).symm)
    · exact (congrArg (fun s => c (u, s)) ho).trans ((hc u).trans (congrArg f hu).symm)
  · intro r u hr
    rw [hH]
    change (if _ then inner (1, r, u) else outer (1, r, u)) = _
    split_ifs with hri
    · exact ajN (1, r, u) (by
        dsimp [cpP] at *
        norm_num at hri ⊢
        linarith)
    · rfl
end PoincareMT.aY
end
section
open Set Metric
open scoped unitInterval
namespace PoincareMT.aY.Wall
open dO
local notation "V2" => (Fin 2 → ℝ)
private theorem abyO (t : unitInterval) :
    (bQ1 0 t : V2) = ![-1 + 2 * (t : ℝ), -1] := by
  change Path.segment (![-1, -1] : V2) ![1, -1] t = _
  ext i
  fin_cases i <;>
    simp [Path.segment_apply, AffineMap.lineMap_apply_module] <;> ring
private theorem abyP (t : unitInterval) :
    (bQ1 1 t : V2) = ![1, -1 + 2 * (t : ℝ)] := by
  change Path.segment (![1, -1] : V2) ![1, 1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
private theorem abyQ (t : unitInterval) :
    (bQ1 2 t : V2) = ![1 - 2 * (t : ℝ), 1] := by
  change Path.segment (![1, 1] : V2) ![-1, 1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
private theorem abyR (t : unitInterval) :
    (bQ1 3 t : V2) = ![-1, 1 - 2 * (t : ℝ)] := by
  change Path.segment (![-1, 1] : V2) ![-1, -1] t = _
  ext i
  fin_cases i
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
  · simp [Path.segment_apply, AffineMap.lineMap_apply_module]
    ring
theorem dYM (t : unitInterval) :
    (acZ t : V2) =
      if (t : ℝ) ≤ 1 / 4 then ![-1 + 8 * (t : ℝ), -1]
      else if (t : ℝ) ≤ 1 / 2 then ![1, -3 + 8 * (t : ℝ)]
      else if (t : ℝ) ≤ 3 / 4 then ![5 - 8 * (t : ℝ), 1]
      else ![-1, 7 - 8 * (t : ℝ)] := by
  by_cases hq : (t : ℝ) ≤ 1 / 4
  · have hh : (t : ℝ) ≤ 1 / 2 := by linarith
    have hi : 2 * (t : ℝ) ≤ 1 / 2 := by linarith
    let s : unitInterval := ⟨2 * t, ⟨by linarith [t.property.1], by linarith⟩⟩
    let r : unitInterval := ⟨2 * s, ⟨by dsimp [s]; linarith [t.property.1],
      by dsimp [s]; linarith⟩⟩
    have hout : acZ t = ((bQ1 0).trans (bQ1 1)) s :=
      (Path.trans_apply _ _ t).trans (dif_pos hh)
    have hin : ((bQ1 0).trans (bQ1 1)) s = bQ1 0 r :=
      (Path.trans_apply _ _ s).trans (dif_pos hi)
    have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
    rw [if_pos hq, hval, abyO]
    ext i
    fin_cases i
    · change -1 + 2 * (2 * (2 * (t : ℝ))) = -1 + 8 * (t : ℝ)
      ring
    · rfl
  · by_cases hh : (t : ℝ) ≤ 1 / 2
    · have hi : ¬2 * (t : ℝ) ≤ 1 / 2 := by linarith
      let s : unitInterval := ⟨2 * t, ⟨by linarith [t.property.1], by linarith⟩⟩
      let r : unitInterval := ⟨2 * s - 1,
        ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
      have hout : acZ t = ((bQ1 0).trans (bQ1 1)) s :=
        (Path.trans_apply _ _ t).trans (dif_pos hh)
      have hin : ((bQ1 0).trans (bQ1 1)) s = bQ1 1 r :=
        (Path.trans_apply _ _ s).trans (dif_neg hi)
      have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
      rw [if_neg hq, if_pos hh, hval, abyP]
      ext i
      fin_cases i
      · rfl
      · change -1 + 2 * (2 * (2 * (t : ℝ)) - 1) = -3 + 8 * (t : ℝ)
        ring
    · by_cases aGy : (t : ℝ) ≤ 3 / 4
      · have hi : 2 * (t : ℝ) - 1 ≤ 1 / 2 := by linarith
        let s : unitInterval := ⟨2 * t - 1,
          ⟨by linarith, by linarith [t.property.2]⟩⟩
        let r : unitInterval := ⟨2 * s,
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩⟩
        have hout : acZ t = ((bQ1 2).trans (bQ1 3)) s :=
          (Path.trans_apply _ _ t).trans (dif_neg hh)
        have hin : ((bQ1 2).trans (bQ1 3)) s = bQ1 2 r :=
          (Path.trans_apply _ _ s).trans (dif_pos hi)
        have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
        rw [if_neg hq, if_neg hh, if_pos aGy, hval, abyQ]
        ext i
        fin_cases i
        · change 1 - 2 * (2 * (2 * (t : ℝ) - 1)) = 5 - 8 * (t : ℝ)
          ring
        · rfl
      · have hi : ¬2 * (t : ℝ) - 1 ≤ 1 / 2 := by linarith
        let s : unitInterval := ⟨2 * t - 1,
          ⟨by linarith, by linarith [t.property.2]⟩⟩
        let r : unitInterval := ⟨2 * s - 1,
          ⟨by dsimp [s]; linarith, by dsimp [s]; linarith [t.property.2]⟩⟩
        have hout : acZ t = ((bQ1 2).trans (bQ1 3)) s :=
          (Path.trans_apply _ _ t).trans (dif_neg hh)
        have hin : ((bQ1 2).trans (bQ1 3)) s = bQ1 3 r :=
          (Path.trans_apply _ _ s).trans (dif_neg hi)
        have hval := congrArg (fun x : sphere (0 : V2) 1 => x.val) (hout.trans hin)
        rw [if_neg hq, if_neg hh, if_neg aGy, hval, abyR]
        ext i
        fin_cases i
        · rfl
        · change 1 - 2 * (2 * (2 * (t : ℝ) - 1) - 1) = 7 - 8 * (t : ℝ)
          ring
end PoincareMT.aY.Wall
end
section
open Set Metric unitInterval NormedSpace
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
noncomputable def gWq : C(D, D) :=
  ⟨fun x => ⟨(1 / 2 : ℝ) • (x : V2), by
    have hx : ‖(x : V2)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using x.property
    rw [mem_closedBall, dist_zero_right, norm_smul]
    norm_num
    linarith⟩, by fun_prop⟩
noncomputable def gWr : C(Q × I, D) :=
  (a07 V2).comp
    ⟨fun z => (⟨(1 + (z.2 : ℝ)) / 2, by
      constructor <;> linarith [z.2.property.1, z.2.property.2]⟩, z.1), by fun_prop⟩
theorem abu8
    {E : Type*} [Qa E] [T2Space E] {B : Set E}
    (d : D ≃ₜ B) (c : C(Q × I, E)) (hc : Function.Injective c)
    (hbase : ∀ u : Q, c (u, 0) = (d ⟨u, sphere_subset_closedBall u.property⟩ : E))
    (hout : ∀ (u : Q) (t : I), 0 < (t : ℝ) → c (u, t) ∉ B) :
    ∃ r : C(↥(B ∪ range c), D),
      (∀ x : D, r ⟨d x, Or.inl (d x).property⟩ = gWq x) ∧
      (∀ z : Q × I, r ⟨c z, Or.inr (mem_range_self z)⟩ = gWr z) ∧
      ∀ u : Q, r ⟨c (u, 1), Or.inr (mem_range_self (u, 1))⟩ =
        ⟨u, sphere_subset_closedBall u.property⟩ := by
  let q : C(D ⊕ (Q × I), ↥(B ∪ range c)) :=
    ⟨Sum.elim (fun x => ⟨d x, Or.inl (d x).property⟩)
      (fun z => ⟨c z, Or.inr (mem_range_self z)⟩),
      ((continuous_subtype_val.comp d.continuous).subtype_mk _).sumElim
        (c.continuous.subtype_mk _)⟩
  have bTD : Function.Surjective q := by
    intro x
    rcases x.property with hx | hx
    · exact ⟨Sum.inl (d.symm ⟨x, hx⟩), Subtype.ext
        (congrArg (Subtype.val : B → E) (d.apply_symm_apply ⟨x, hx⟩))⟩
    · obtain ⟨z, hz⟩ := hx
      exact ⟨Sum.inr z, Subtype.ext hz⟩
  have hq : Topology.IsQuotientMap q := .of_surjective_continuous bTD q.continuous
  let p : C(D ⊕ (Q × I), D) :=
    ⟨Sum.elim gWq gWr,
      gWq.continuous.sumElim gWr.continuous⟩
  have ajN (x : D) (z : Q × I) (hxz : (d x : E) = c z) :
      gWq x = gWr z := by
    have ht : z.2 = 0 := by
      apply Subtype.ext
      apply le_antisymm _ z.2.property.1
      by_contra h
      exact hout z.1 z.2 (lt_of_not_ge h) (hxz ▸ (d x).property)
    have hx : x = (⟨z.1, sphere_subset_closedBall z.1.property⟩ : D) := by
      apply d.injective
      apply Subtype.ext
      exact hxz.trans (by rw [show z = (z.1, 0) from Prod.ext rfl ht, hbase])
    apply Subtype.ext
    change (1 / 2 : ℝ) • (x : V2) = ((1 + (z.2 : ℝ)) / 2) • (z.1 : V2)
    rw [hx, ht]
    norm_num
  have xg : Function.FactorsThrough p q := by
    intro x y hxy
    have hv := congrArg (Subtype.val : ↥(B ∪ range c) → E) hxy
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg gWq (d.injective (Subtype.ext hv))
      | inr z => exact ajN x z hv
    | inr z =>
      cases y with
      | inl y => exact (ajN y z hv.symm).symm
      | inr w => exact congrArg gWr (hc hv)
  let r := hq.lift p xg
  have hr (z : D ⊕ (Q × I)) : r (q z) = p z :=
    congrArg (fun f : C(D ⊕ (Q × I), D) => f z) (hq.lift_comp p xg)
  refine ⟨r, fun x => hr (Sum.inl x), fun z => hr (Sum.inr z), ?_⟩
  intro u
  apply (hr (Sum.inr (u, 1))).trans
  apply Subtype.ext
  change ((1 + (1 : ℝ)) / 2) • (u : V2) = (u : V2)
  norm_num
theorem abu1
    {E Y : Type*} [Qa E] [T2Space E] [Qa Y]
    {B : Set E} (d : D ≃ₜ B) (c : C(Q × I, E)) (hc : Function.Injective c)
    (hbase : ∀ u : Q, c (u, 0) = (d ⟨u, sphere_subset_closedBall u.property⟩ : E))
    (hout : ∀ (u : Q) (t : I), 0 < (t : ℝ) → c (u, t) ∉ B)
    (f : C(D, Y)) {F : Set Y} (hf : ∀ x : D, f x ∉ F) :
    ∃ fill : C(↥(B ∪ range c), Y),
      (∀ x : D, fill ⟨d x, Or.inl (d x).property⟩ = f (gWq x)) ∧
      (∀ z : Q × I, fill ⟨c z, Or.inr (mem_range_self z)⟩ = f (gWr z)) ∧
      (∀ u : Q, fill ⟨c (u, 1), Or.inr (mem_range_self (u, 1))⟩ =
        f ⟨u, sphere_subset_closedBall u.property⟩) ∧
      ∀ x : ↥(B ∪ range c), fill x ∉ F := by
  obtain ⟨r, hrB, hrc, hr1⟩ := abu8 d c hc hbase hout
  exact ⟨f.comp r, fun x => congrArg f (hrB x), fun z => congrArg f (hrc z),
    fun u => congrArg f (hr1 u), fun x => hf (r x)⟩
end PoincareMT.aY
end
section
open scoped BigOperators
namespace PoincareMT.aY.Wall
theorem klZ {n : ℕ} (aAI : Fin n → ℕ) :
    bwV ((List.finRange n).map aAI) =
      ∑ i, (2 * aAI i - 1) := by
  rw [bwV, List.map_map, ← Fin.sum_univ_def]
  rfl
private theorem m0I {n : ℕ} (f : Fin n → ℕ) (a : Fin n) :
    ∑ i, f i = f a + ∑ i : {i : Fin n // i ≠ a}, f i := by
  classical
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [Finset.sum_subtype (p := fun i => i ≠ a) _ (by simp) f] at h
  omega
private theorem abui {n : ℕ} (f : Fin n → ℕ)
    (a b : Fin n) (hab : a ≠ b) :
    ∑ i, f i = f a + f b + ∑ i : {i : Fin n // i ≠ a ∧ i ≠ b}, f i := by
  classical
  have h1 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add (Finset.univ.erase a) f
    (show b ∈ Finset.univ.erase a by simp [hab.symm])
  rw [Finset.sum_subtype (p := fun i => i ≠ a ∧ i ≠ b) _
    (by simp [and_comm]) f] at h2
  omega
theorem abuj
    {n m : ℕ} (beG : Fin n → ℕ) (bzn : Fin m → ℕ)
    (bD5 : Fin n) (m0J : Fin m)
    (same : {i : Fin n // i ≠ bD5} ≃ {k : Fin m // k ≠ m0J})
    (dJC : ∀ i : {i : Fin n // i ≠ bD5}, beG i = bzn (same i))
    (fwK : beG bD5 = bzn m0J + 1) :
    bwV ((List.finRange m).map bzn) <
      bwV ((List.finRange n).map beG) := by
  have hrest := Fintype.sum_equiv same
    (fun i => 2 * beG i - 1) (fun k => 2 * bzn k - 1)
    (fun i => by rw [dJC i])
  rw [klZ, klZ,
    m0I _ m0J, m0I _ bD5]
  omega
theorem abuk
    {n m : ℕ} (beG : Fin n → ℕ) (bzn : Fin m → ℕ)
    (bD5 : Fin n) (iWc iWd : Fin m) (hne : iWc ≠ iWd)
    (same : {i : Fin n // i ≠ bD5} ≃
      {k : Fin m // k ≠ iWc ∧ k ≠ iWd})
    (dJC : ∀ i : {i : Fin n // i ≠ bD5}, beG i = bzn (same i))
    (hleft : 0 < bzn iWc) (hright : 0 < bzn iWd)
    (fwK : beG bD5 = bzn iWc + bzn iWd) :
    bwV ((List.finRange m).map bzn) <
      bwV ((List.finRange n).map beG) := by
  have hrest := Fintype.sum_equiv same
    (fun i => 2 * beG i - 1) (fun k => 2 * bzn k - 1)
    (fun i => by rw [dJC i])
  rw [klZ, klZ,
    abui _ iWc iWd hne,
    m0I _ bD5]
  omega
private theorem m0K {n : ℕ} (f : Fin n → ℤ) (a : Fin n) :
    ∑ i, f i = f a + ∑ i : {i : Fin n // i ≠ a}, f i := by
  classical
  have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [Finset.sum_subtype (p := fun i => i ≠ a) _ (by simp) f] at h
  omega
private theorem abul {n : ℕ} (f : Fin n → ℤ)
    (a b : Fin n) (hab : a ≠ b) :
    ∑ i, f i = f a + f b + ∑ i : {i : Fin n // i ≠ a ∧ i ≠ b}, f i := by
  classical
  have h1 := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.sum_erase_add (Finset.univ.erase a) f
    (show b ∈ Finset.univ.erase a by simp [hab.symm])
  rw [Finset.sum_subtype (p := fun i => i ≠ a ∧ i ≠ b) _
    (by simp [and_comm]) f] at h2
  omega
theorem abum
    {n m : ℕ} (beG : Fin n → ℕ) (bzn : Fin m → ℕ)
    (bD5 : Fin n) (buy : Bool → Fin m)
    (same : {i : Fin n // i ≠ bD5} ≃
      {k : Fin m // k ≠ buy false ∧ k ≠ buy true})
    (dJC : ∀ i : {i : Fin n // i ≠ bD5}, beG i = bzn (same i))
    (mo : buy false ≠ buy true → ∀ b, 0 < bzn (buy b))
    (aCz : (∑ k, (2 - 2 * (bzn k : ℤ))) =
      (∑ i, (2 - 2 * (beG i : ℤ))) + 2) :
    bwV ((List.finRange m).map bzn) <
      bwV ((List.finRange n).map beG) := by
  classical
  by_cases adJ : buy false = buy true
  · let collapse : {k : Fin m // k ≠ buy false ∧ k ≠ buy true} ≃
        {k : Fin m // k ≠ buy false} :=
      Equiv.subtypeEquivRight (fun k => by rw [← adJ]; exact and_self_iff)
    let single := same.trans collapse
    have af9 (i : {i : Fin n // i ≠ bD5}) :
        beG i = bzn (single i) := dJC i
    have hrest := Fintype.sum_equiv single
      (fun i => 2 - 2 * (beG i : ℤ))
      (fun k => 2 - 2 * (bzn k : ℤ)) (fun i => by rw [af9 i])
    rw [m0K _ (buy false),
      m0K _ bD5] at aCz
    apply abuj beG bzn bD5
      (buy false) single af9
    omega
  · have hrest := Fintype.sum_equiv same
      (fun i => 2 - 2 * (beG i : ℤ))
      (fun k => 2 - 2 * (bzn k : ℤ)) (fun i => by rw [dJC i])
    rw [abul _ (buy false) (buy true) adJ,
      m0K _ bD5] at aCz
    apply abuk beG bzn bD5
      (buy false) (buy true) adJ same dJC
      (mo adJ false) (mo adJ true)
    omega
end PoincareMT.aY.Wall
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qb E] [Qd ℝ E]
  {K : SimplicialComplex ℝ E} {f : E → ℝ}
theorem n9.m0L (hf : K.n9 f) (r : ℝ)
    (kH : ∀ s ∈ K.faces,
      (∀ v ∈ s, f v ≤ r) ∨ (∀ v ∈ s, r ≤ f v)) :
    (K.ayT {x | r ≤ f x}).space = K.space ∩ {x | r ≤ f x} := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := hf s hs.1
    refine ⟨K.convexHull_subset_space hs.1 hxs, ?_⟩
    have am4 : (s : Set E) ⊆ a ⁻¹' Ici r := by
      intro v hv
      change r ≤ a v
      rw [← ha (subset_convexHull ℝ _ hv)]
      exact hs.2 v hv
    have hax : r ≤ a x :=
      convexHull_min am4 ((convex_Ici r).affine_preimage a.toAffineMap) hxs
    change r ≤ f x
    rwa [ha hxs]
  · rintro ⟨hx, tW⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    rcases kH s hs with hneg | hpos
    · obtain ⟨a, ha⟩ := hf s hs
      have am4 : (s : Set E) ⊆ a ⁻¹' Iic r := by
        intro v hv
        change a v ≤ r
        rw [← ha (subset_convexHull ℝ _ hv)]
        exact hneg v hv
      have nW : a x ≤ r :=
        convexHull_min am4 ((convex_Iic r).affine_preimage a.toAffineMap) hxs
      have heq : a x = r := le_antisymm nW (by rwa [← ha hxs])
      let B : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E r - a.toAffineMap
      have hB (v : E) (hv : v ∈ s) : 0 ≤ B v := by
        change 0 ≤ r - a v
        rw [← ha (subset_convexHull ℝ _ hv)]
        exact sub_nonneg.mpr (hneg v hv)
      have hBx : B x = 0 := by
        change r - a x = 0
        rw [heq, sub_self]
      have hzero := s.ciY B hB hxs hBx
      let t := s.filter (fun v => f v = r)
      have hsub : (s : Set E) ∩ {v | B v = 0} ⊆ (t : Set E) := by
        intro v hv
        apply Finset.mem_filter.mpr
        refine ⟨hv.1, ?_⟩
        have hb : r - a v = 0 := hv.2
        exact (ha (subset_convexHull ℝ _ hv.1)).trans (sub_eq_zero.mp hb).symm
      have hxt : x ∈ convexHull ℝ (t : Set E) := convexHull_mono hsub hzero
      have htne : t.Nonempty :=
        Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hxt⟩)
      refine mem_space_iff.mpr ⟨t,
        ⟨K.down_closed hs (Finset.filter_subset _ _) htne, ?_⟩, hxt⟩
      intro v hv
      exact (Finset.mem_filter.mp hv).2.ge
    · exact mem_space_iff.mpr ⟨s, ⟨hs, hpos⟩, hxs⟩
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem abBu
    {E : Type*} [Qb E] [Qd ℝ E] [DecidableEq E]
    (Q : SimplicialComplex ℝ E) {a b q u v : E} (hab : a ≠ b)
    (oD : Q.space ⊆ segment ℝ a b)
    (fxh : {q, u} ∈ Q.faces) (gbI : {q, v} ∈ Q.faces)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (r : I) (hqr : AffineMap.lineMap a b (r : ℝ) = q) :
    ∃ s t : I, AffineMap.lineMap a b (s : ℝ) = u ∧
      AffineMap.lineMap a b (t : ℝ) = v ∧
      (((s : ℝ) < r ∧ (r : ℝ) < t) ∨ ((t : ℝ) < r ∧ (r : ℝ) < s)) := by
  have hqQ : q ∈ Q.space := Q.convexHull_subset_space fxh
    (subset_convexHull ℝ _ (by simp))
  have huQ : u ∈ Q.space := Q.convexHull_subset_space fxh
    (subset_convexHull ℝ _ (by simp))
  have hvQ : v ∈ Q.space := Q.convexHull_subset_space gbI
    (subset_convexHull ℝ _ (by simp))
  have hspan (x : E) (hx : x ∈ Q.space) : x ∈ affineSpan ℝ ({a, b} : Set E) := by
    apply convexHull_subset_affineSpan
    simpa only [convexHull_pair] using oD hx
  have hcol : Collinear ℝ ({u, q, v} : Set E) :=
    collinear_triple_of_mem_affineSpan_pair (hspan u huQ) (hspan q hqQ) (hspan v hvQ)
  have hpair : ({u, q} : Finset E) ≠ {q, v} := by
    intro he
    have hu : u ∈ ({q, v} : Finset E) := he ▸ (by simp : u ∈ ({u, q} : Finset E))
    have huv' : u = v := by simpa [hqu.symm] using hu
    exact huv huv'
  have hinter : segment ℝ u q ∩ segment ℝ q v ⊆ {q} := by
    intro x hx
    have h := Q.rgG
      (by simpa only [Finset.pair_comm] using fxh) gbI hpair hx
    rcases h.1 with rfl | hxq
    · exact (huv (h.2.resolve_left hqu.symm)).elim
    · exact hxq
  have aAb := hcol.rgH hqu.symm hqv.symm hinter
  obtain ⟨s, hs, hsu⟩ := (segment_eq_image_lineMap ℝ a b).subset (oD huQ)
  obtain ⟨t, ht, htv⟩ := (segment_eq_image_lineMap ℝ a b).subset (oD hvQ)
  have u7 : Sbtw ℝ s (r : ℝ) t := by
    apply (AffineMap.lineMap_injective ℝ hab).sbtw_map_iff.mp
    rw [hsu, hqr, htv]
    exact aAb
  have hrst := u7.wbtw.mem_segment
  rw [segment_eq_uIcc, mem_uIcc] at hrst
  refine ⟨⟨s, hs⟩, ⟨t, ht⟩, hsu, htv, ?_⟩
  rcases hrst with ⟨hsr, hrt⟩ | ⟨htr, hrs⟩
  · exact Or.inl ⟨lt_of_le_of_ne hsr u7.ne_left.symm,
      lt_of_le_of_ne hrt u7.ne_right⟩
  · exact Or.inr ⟨lt_of_le_of_ne htr u7.ne_right.symm,
      lt_of_le_of_ne hrs u7.ne_left⟩
theorem abBo
    {E X V : Type*} [Qb E] [Qd ℝ E] [DecidableEq E]
    [Qa X] [Qb V] [Qd ℝ V]
    (Q : SimplicialComplex ℝ E) {a b q u v : E} (hab : a ≠ b)
    (oD : Q.space ⊆ segment ℝ a b)
    (fxh : {q, u} ∈ Q.faces) (gbI : {q, v} ∈ Q.faces)
    (hqu : q ≠ u) (hqv : q ≠ v) (huv : u ≠ v)
    (r : I) (hqr : AffineMap.lineMap a b (r : ℝ) = q)
    (B : Qe X V) (g : E → X) (ell : V →ᴬ[ℝ] ℝ)
    (w8 : ∀ t : I, B (g (AffineMap.lineMap a b (t : ℝ))) =
      AffineMap.lineMap (B (g a)) (B (g b)) (t : ℝ))
    (ha : ell (B (g a)) ≠ 0) (hb : ell (B (g b)) ≠ 0) (hq : ell (B (g q)) = 0) :
    (ell (B (g u)) < 0 ∧ 0 < ell (B (g v))) ∨
      (ell (B (g v)) < 0 ∧ 0 < ell (B (g u))) := by
  obtain ⟨s, t, hsu, htv, horder⟩ :=
    Q.abBu hab oD fxh gbI hqu hqv huv r hqr
  have ju (z : I) : ell (B (g (AffineMap.lineMap a b (z : ℝ)))) =
      AffineMap.lineMap (ell (B (g a))) (ell (B (g b))) (z : ℝ) := by
    rw [w8]
    exact ell.toAffineMap.apply_lineMap _ _ _
  have bBO : AffineMap.lineMap (ell (B (g a))) (ell (B (g b))) (r : ℝ) = 0 := by
    rw [← ju, hqr, hq]
  rcases AffineMap.rgv ha hb with hnone |
      ⟨r', _, _, _, hop, hzero, aeP, aw7⟩
  · exact (hnone r bBO).elim
  · have hrr : (r : ℝ) = (r' : ℝ) := (hzero r).mp bBO
    have m2O := ju s
    have m2P := ju t
    rw [hsu] at m2O
    rw [htv] at m2P
    rcases horder with ⟨hsr, hrt⟩ | ⟨htr, hrs⟩
    · have hU := aeP s (hrr ▸ hsr)
      have hV := aw7 t (hrr ▸ hrt)
      rw [← m2O] at hU
      rw [← m2P] at hV
      rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inl ⟨neg_of_mul_pos_right hU ha.le, pos_of_mul_pos_right hV hb.le⟩
      · exact Or.inr ⟨neg_of_mul_pos_right hV hb.le, pos_of_mul_pos_right hU ha.le⟩
    · have hV := aeP t (hrr ▸ htr)
      have hU := aw7 s (hrr ▸ hrs)
      rw [← m2P] at hV
      rw [← m2O] at hU
      rcases hop with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact Or.inr ⟨neg_of_mul_pos_right hV ha.le, pos_of_mul_pos_right hU hb.le⟩
      · exact Or.inl ⟨neg_of_mul_pos_right hU hb.le, pos_of_mul_pos_right hV ha.le⟩
end Geometry.SimplicialComplex
namespace OpenPartialHomeomorph
end OpenPartialHomeomorph
end
section
open Set
namespace Set
theorem m1P
    {X : Type*} [Qa X] {P L R S : Set X}
    (hP : IsClosed P) (hL : IsClosed L) (hLP : L ⊆ P)
    (hopen : IsOpen ((Subtype.val : P → X) ⁻¹' L))
    (hBL : frontier R ⊆ L) (cW : frontier P = frontier R ∪ S)
    (hrel : frontier ((Subtype.val : R → X) ⁻¹' P) =
      (Subtype.val : R → X) ⁻¹' S) :
    frontier L = frontier R ∪ (S ∩ L) ∧
      frontier ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' (S ∩ L) ∧
      interior ((Subtype.val : R → X) ⁻¹' L) =
        (Subtype.val : R → X) ⁻¹' L ∩
          interior ((Subtype.val : R → X) ⁻¹' P) := by
  obtain ⟨U, hU, hLU⟩ := b2Z hLP hopen
  have hpre : (Subtype.val : R → X) ⁻¹' L =
      (Subtype.val : R → X) ⁻¹' P ∩ (Subtype.val : R → X) ⁻¹' U := by
    rw [hLU]
    rfl
  refine ⟨?_, ?_, iL1
    (hU.preimage continuous_subtype_val) hpre⟩
  · rw [b20 hP hL hU hLU, cW]
    ext x
    constructor
    · rintro ⟨hxL, hxB | hxS⟩
      · exact Or.inl hxB
      · exact Or.inr ⟨hxS, hxL⟩
    · rintro (hxB | ⟨hxS, hxL⟩)
      · exact ⟨hBL hxB, Or.inl hxB⟩
      · exact ⟨hxL, Or.inr hxS⟩
  · rw [b20
      (hP.preimage continuous_subtype_val) (hL.preimage continuous_subtype_val)
      (hU.preimage continuous_subtype_val) hpre, hrel]
    ext x
    exact and_comm
end Set
end
section
open Set
namespace Set
theorem kmu
    {X : Type*} [Qa X] {R K F : Set X}
    (hR : IsClosed R) (hK : IsClosed K) (hKR : K ⊆ R)
    (hF : F ⊆ interior R)
    (aHb : (Subtype.val : R → X) ⁻¹' frontier R ⊆
      interior ((Subtype.val : R → X) ⁻¹' K))
    (cW : frontier K = frontier R ∪ F) :
    frontier ((Subtype.val : R → X) ⁻¹' K) =
      (Subtype.val : R → X) ⁻¹' F := by
  ext x
  constructor
  · intro hx
    have hxK : (x : X) ∈ K := (hK.preimage continuous_subtype_val).frontier_subset hx
    have hxR : (x : X) ∈ interior R := by
      by_contra hnot
      have hxB : (x : X) ∈ frontier R := by
        rw [hR.frontier_eq]
        exact ⟨hKR hxK, hnot⟩
      exact hx.2 (aHb hxB)
    have ag8 : (x : X) ∈ frontier K :=
      ⟨subset_closure hxK, fun hi => hx.2
        (preimage_interior_subset_interior_preimage continuous_subtype_val hi)⟩
    rcases cW.subset ag8 with hxB | hxF
    · exact False.elim (hxB.2 hxR)
    · exact hxF
  · intro hxF
    have ag8 : (x : X) ∈ frontier K := cW.symm.subset (Or.inr hxF)
    rw [(hK.preimage continuous_subtype_val).frontier_eq]
    refine ⟨hK.frontier_subset ag8, ?_⟩
    intro hi
    exact ag8.2 ((iQp x (hF hxF)).mp hi)
end Set
end
section
open Set
namespace Set
theorem IsPreconnected.abDr
    {X : Type*} [Qa X] {S L : Set X} (hS : IsPreconnected S)
    (hSL : S ⊆ L) (x : X) :
    S ⊆ connectedComponentIn L x ∨ Disjoint S (connectedComponentIn L x) := by
  by_cases h : Disjoint S (connectedComponentIn L x)
  · exact Or.inr h
  · obtain ⟨y, hyS, hyM⟩ := not_disjoint_iff.mp h
    exact Or.inl ((hS.subset_connectedComponentIn hyS hSL).trans
      (connectedComponentIn_eq hyM).symm.subset)
theorem abDs
    {X : Type*} [Qa X] {n : ℕ} (S : Fin n → Set X)
    {L F : Set X} (x : X) (hFL : F ⊆ L)
    (hconn : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : (⋃ i, S i) = F)
    (aqt : ∀ i, ∀ y ∈ S i, connectedComponentIn F y = S i)
    (hne : (F ∩ connectedComponentIn L x).Nonempty) :
    ∃ (kept : List (Fin n)) (pick : Fin kept.length ↪ Fin n),
      kept.Sublist (List.finRange n) ∧ kept.Nodup ∧ 0 < kept.length ∧
      (∀ i, pick i = kept.get i) ∧
      (∀ i, i ∈ kept ↔ S i ⊆ connectedComponentIn L x) ∧
      (⋃ i, S (pick i)) = F ∩ connectedComponentIn L x ∧
      (Pairwise fun i j => Disjoint (S (pick i)) (S (pick j))) ∧
      (∀ i, ∀ y ∈ S (pick i),
        connectedComponentIn (F ∩ connectedComponentIn L x) y = S (pick i)) ∧
      ∀ aAI : Fin n → ℕ,
        (kept.map aAI).Sublist ((List.finRange n).map aAI) ∧
        PoincareMT.aY.Wall.bwV (kept.map aAI) ≤
          PoincareMT.aY.Wall.bwV ((List.finRange n).map aAI) := by
  classical
  let M := connectedComponentIn L x
  have hSF (i : Fin n) : S i ⊆ F := by
    intro y hy
    exact hcover.subset (mem_iUnion.mpr ⟨i, hy⟩)
  have kH (i : Fin n) : S i ⊆ M ∨ Disjoint (S i) M :=
    (hconn i).isPreconnected.abDr ((hSF i).trans hFL) x
  let kept := (List.finRange n).filter (fun i => decide (S i ⊆ M))
  have hsub : kept.Sublist (List.finRange n) := List.filter_sublist
  have hnd : kept.Nodup := (List.nodup_finRange n).sublist hsub
  have hmem (i : Fin n) : i ∈ kept ↔ S i ⊆ M := by
    simp [kept]
  let pick : Fin kept.length ↪ Fin n := ⟨kept.get, hnd.injective_get⟩
  have aeG (i : Fin kept.length) : S (pick i) ⊆ M :=
    (hmem (pick i)).mp (List.get_mem kept i)
  have ao3 : ∀ y ∈ F ∩ M, ∃ i ∈ kept, y ∈ S i := by
    intro y hy
    obtain ⟨i, hiy⟩ := mem_iUnion.mp (hcover.symm.subset hy.1)
    refine ⟨i, (hmem i).mpr ?_, hiy⟩
    rcases kH i with hi | hi
    · exact hi
    · exact False.elim (disjoint_left.mp hi hiy hy.2)
  have hunion : (⋃ i, S (pick i)) = F ∩ M := by
    apply Subset.antisymm
    · rintro y ⟨_, ⟨i, rfl⟩, hy⟩
      exact ⟨hSF (pick i) hy, aeG i hy⟩
    · intro y hy
      obtain ⟨i, hi, hiy⟩ := ao3 y hy
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hi
      exact mem_iUnion.mpr ⟨k, by simpa only [pick, Function.Embedding.coeFn_mk, hk] using hiy⟩
  have uj : 0 < kept.length := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨i, hi, _⟩ := ao3 y hy
    exact List.length_pos_of_mem hi
  refine ⟨kept, pick, hsub, hnd, uj, fun _ => rfl, hmem, hunion,
    fun i j hij => hdisjoint (fun h => hij (pick.injective h)), ?_, ?_⟩
  · intro i y hy
    apply Subset.antisymm
    · exact (connectedComponentIn_mono y inter_subset_left).trans
        (aqt (pick i) y hy).subset
    · exact (hconn (pick i)).isPreconnected.subset_connectedComponentIn hy
        (fun z hz => ⟨hSF (pick i) hz, aeG i hz⟩)
  · intro aAI
    exact ⟨hsub.map aAI, PoincareMT.aY.Wall.abuc (hsub.map aAI)⟩
theorem abDt
    {n : ℕ} {kept : List (Fin n)} {pick : Fin kept.length ↪ Fin n}
    (bmn : ∀ i, pick i = kept.get i) (aAI : Fin n → ℕ) :
    (List.finRange kept.length).map (aAI ∘ pick) = kept.map aAI := by
  have hp : (pick : Fin kept.length → Fin n) = kept.get := funext bmn
  rw [hp, ← List.ofFn_eq_map, ← List.map_ofFn, List.ofFn_get]
theorem abDm
    {X : Type*} [Qa X] {n : ℕ} (S : Fin n → Set X)
    {L F : Set X} (x : X) (hFL : F ⊆ L)
    (hconn : ∀ i, IsConnected (S i))
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : (⋃ i, S i) = F)
    (aqt : ∀ i, ∀ y ∈ S i, connectedComponentIn F y = S i)
    (hne : (F ∩ connectedComponentIn L x).Nonempty) :
    ∃ (kept : List (Fin n)) (pick : Fin kept.length ↪ Fin n),
      kept.Sublist (List.finRange n) ∧ kept.Nodup ∧ 0 < kept.length ∧
      (∀ i, pick i = kept.get i) ∧
      (∀ i, i ∈ kept ↔ S i ⊆ connectedComponentIn L x) ∧
      (⋃ i, S (pick i)) = F ∩ connectedComponentIn L x ∧
      (Pairwise fun i j => Disjoint (S (pick i)) (S (pick j))) ∧
      (∀ i, ∀ y ∈ S (pick i),
        connectedComponentIn (F ∩ connectedComponentIn L x) y = S (pick i)) ∧
      ∀ aAI : Fin n → ℕ,
        (kept.map aAI).Sublist ((List.finRange n).map aAI) ∧
        PoincareMT.aY.Wall.bwV (kept.map aAI) ≤
          PoincareMT.aY.Wall.bwV ((List.finRange n).map aAI) ∧
        (List.finRange kept.length).map (aAI ∘ pick) = kept.map aAI ∧
        ((List.finRange kept.length).map (aAI ∘ pick)).Sublist
          ((List.finRange n).map aAI) ∧
        PoincareMT.aY.Wall.bwV
          ((List.finRange kept.length).map (aAI ∘ pick)) ≤
          PoincareMT.aY.Wall.bwV ((List.finRange n).map aAI) := by
  obtain ⟨kept, pick, hsub, hnd, hpos, bmn, hmem, asK, hdisj, hcomp, hg⟩ :=
    abDs S x hFL hconn hdisjoint hcover aqt hne
  refine ⟨kept, pick, hsub, hnd, hpos, bmn, hmem, asK, hdisj, hcomp, ?_⟩
  intro aAI
  have heq := abDt bmn aAI
  obtain ⟨gvq, hle⟩ := hg aAI
  exact ⟨gvq, hle, heq, heq.symm ▸ gvq, heq.symm ▸ hle⟩
end Set
end
section
namespace Path
variable {X : Type*} [Qa X] {b v : X}
theorem f8I (p : Path b v) (q : Path v v) :
    p.auX q = 1 ↔
      FundamentalGroup.fromPath (Homotopic.Quotient.mk q) = 1 := by
  constructor
  · intro h
    change ((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.mk q)).trans
      (Homotopic.Quotient.mk p).symm = Homotopic.Quotient.refl b at h
    have hh := congrArg (fun r : Homotopic.Quotient b b =>
      ((Homotopic.Quotient.mk p).symm.trans r).trans (Homotopic.Quotient.mk p)) h
    simp only [Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.trans_refl] at hh
    rw [← Homotopic.Quotient.trans_assoc, Homotopic.Quotient.symm_trans,
      Homotopic.Quotient.refl_trans] at hh
    exact hh
  · intro h
    change ((Homotopic.Quotient.mk p).trans (Homotopic.Quotient.mk q)).trans
      (Homotopic.Quotient.mk p).symm = Homotopic.Quotient.refl b
    change Homotopic.Quotient.mk q = Homotopic.Quotient.refl v at h
    rw [h, Homotopic.Quotient.trans_refl, Homotopic.Quotient.trans_symm]
end Path
namespace Homeomorph
variable {X Y : Type*} [Qa X] [Qa Y]
theorem kis (H : X ≃ₜ Y) {x : X} (q : Path x x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map H.continuous)) = 1 ↔
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = 1 := by
  have hrefl : (Path.refl x).map H.continuous = Path.refl (H x) := by
    ext t
    rfl
  constructor
  · intro h
    have hhom : (q.map H.continuous).Homotopic (Path.refl (H x)) :=
      Path.Homotopic.Quotient.exact h
    have mbC : (q.map H.continuous).Homotopic ((Path.refl x).map H.continuous) := by
      simpa only [hrefl] using hhom
    exact Path.Homotopic.Quotient.eq.mpr (mbC.re4 H)
  · intro h
    have hhom : q.Homotopic (Path.refl x) := Path.Homotopic.Quotient.exact h
    have ecN := hhom.map ⟨H, H.continuous⟩
    change Path.Homotopic.Quotient.mk (q.map H.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl (H x))
    simpa only [hrefl] using Path.Homotopic.Quotient.eq.mpr ecN
end Homeomorph
end
section
open Set
namespace Set
theorem abxW
    {X : Type*} [Qa X] {P R : Set X}
    [Qr P] (hP : Qm P) (hne : P.Nonempty)
    (hPR : P ⊆ R) (hR : IsPathConnected R) :
    ∃ T : Set X, Qm T ∧ IsConnected T ∧ P ⊆ T ∧ T ⊆ R := by
  classical
  let : CompactSpace P := isCompact_iff_compactSpace.mp hP
  obtain ⟨x, hxP⟩ := hne
  choose p hp using (fun c : ConnectedComponents P => ConnectedComponents.surjective_coe c)
  let joined (c : ConnectedComponents P) : JoinedIn R x (p c : X) :=
    hR.joinedIn x (hPR hxP) (p c) (hPR (p c).property)
  let gamma (c : ConnectedComponents P) : Path x (p c : X) := (joined c).somePath
  let G (c : ConnectedComponents P) : Set X :=
    connectedComponentIn P (p c : X) ∪ range (gamma c)
  have hGc (c : ConnectedComponents P) : Qm (G c) :=
    (bnk hP (p c).property).union
      (isCompact_range (gamma c).continuous)
  have abxZ (c : ConnectedComponents P) : IsConnected (G c) :=
    IsConnected.union
      ⟨(p c : X), mem_connectedComponentIn (p c).property,
        ⟨1, (gamma c).target⟩⟩
      (isConnected_connectedComponentIn_iff.mpr (p c).property)
      (isConnected_range (gamma c).continuous)
  have hxG (c : ConnectedComponents P) : x ∈ G c :=
    Or.inr ⟨0, (gamma c).source⟩
  have hPG : P ⊆ ⋃ c, G c := by
    intro y hy
    let q : P := ⟨y, hy⟩
    let c : ConnectedComponents P := q
    have hcomp : connectedComponent (p c) = connectedComponent q :=
      ConnectedComponents.coe_eq_coe.mp (hp c)
    have dWH : q ∈ connectedComponent (p c) := by
      rw [hcomp]
      exact mem_connectedComponent
    apply mem_iUnion.mpr
    refine ⟨c, Or.inl ?_⟩
    rw [connectedComponentIn_eq_image (p c).property]
    exact ⟨q, dWH, rfl⟩
  refine ⟨⋃ c, G c, isCompact_iUnion hGc,
    ⟨⟨x, hPG hxP⟩, isPreconnected_iUnion ⟨x, mem_iInter.mpr hxG⟩
      (fun c => (abxZ c).isPreconnected)⟩, hPG, ?_⟩
  intro y hy
  obtain ⟨c, hc⟩ := mem_iUnion.mp hy
  rcases hc with hc | ⟨t, rfl⟩
  · exact hPR (connectedComponentIn_subset P (p c : X) hc)
  · exact (joined c).somePath_mem t
end Set
end
section
open Set
namespace IsClosed
variable {X : Type*} [Qa X] [Qr X]
  {K : Set X}
theorem abt2
    (hK : IsClosed K) (x : X) :
    frontier (connectedComponentIn Kᶜ x) ⊆ frontier K := by
  have hcl : closure (connectedComponentIn Kᶜ x) ⊆ (interior K)ᶜ :=
    closure_minimal (fun _ hy hi =>
      connectedComponentIn_subset Kᶜ x hy (interior_subset hi))
      isOpen_interior.isClosed_compl
  intro y hy
  rw [hK.frontier_eq]
  exact ⟨hK.gbx x hy, hcl hy.1⟩
theorem abt1 [PreconnectedSpace X]
    (hK : IsClosed K) (hconn : IsConnected K) (x : X) :
    IsConnected (connectedComponentIn Kᶜ x)ᶜ := by
  let U := connectedComponentIn Kᶜ x
  have hopen : IsOpen U := hK.isOpen_compl.connectedComponentIn
  have hKU : K ⊆ Uᶜ := fun _ hy hU => connectedComponentIn_subset Kᶜ x hU hy
  obtain ⟨a, ha⟩ := hconn.nonempty
  refine ⟨⟨a, hKU ha⟩, isPreconnected_of_forall a ?_⟩
  intro y hy
  by_cases hyK : y ∈ K
  · exact ⟨K, hKU, ha, hyK, hconn.isPreconnected⟩
  · let E := connectedComponentIn Kᶜ y
    have hyE : y ∈ E := mem_connectedComponentIn hyK
    have hEU : E ⊆ Uᶜ := by
      intro z hzE hzU
      have hEq : E = U :=
        (connectedComponentIn_eq hzE).trans (connectedComponentIn_eq hzU).symm
      have hyU : y ∈ U := by
        rw [← hEq]
        exact hyE
      exact hy hyU
    have hcl : closure E ⊆ Uᶜ := closure_minimal hEU hopen.isClosed_compl
    have kZ : E ≠ univ := by
      intro he
      have haE : a ∈ E := he.symm ▸ mem_univ a
      exact connectedComponentIn_subset Kᶜ y haE ha
    obtain ⟨b, hb⟩ := nonempty_frontier_iff.mpr ⟨⟨y, hyE⟩, kZ⟩
    have hbK : b ∈ K := hK.gbx y hb
    refine ⟨K ∪ closure E, union_subset hKU hcl, Or.inl ha,
      Or.inr (subset_closure hyE), ?_⟩
    exact hconn.isPreconnected.union b hbK hb.1
      isPreconnected_connectedComponentIn.closure
end IsClosed
end
section
open Set
namespace PoincareMT.aY
theorem abxM
    {X : Type*} [Qa X] {R C F : Set X}
    (hF : F ⊆ R \ C)
    (hloops : ∀ (x : F) (p : Path x x),
      (p.map (ContinuousMap.inclusion hF).continuous).Homotopic
        (Path.refl ((ContinuousMap.inclusion hF) x)))
    (x : R) (p : Path x x) (hp : ∀ t, (p t : X) ∈ F) :
    ∃ H : p.Homotopy (Path.refl x), ∀ z, (H z : X) ∉ C := by
  have hx : (x : X) ∈ F := by simpa only [p.source] using hp 0
  let y : F := ⟨x, hx⟩
  let q : Path y y :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun :=
        (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : R → X) p.source)
      target' := Subtype.ext (congrArg (Subtype.val : R → X) p.target) }
  obtain ⟨G⟩ := hloops y q
  let H : p.Homotopy (Path.refl x) :=
    { toFun := fun z => ⟨(G z : X), (G z).property.1⟩
      continuous_toFun :=
        (continuous_subtype_val.comp G.continuous).subtype_mk _
      map_zero_left := by
        intro t
        apply Subtype.ext
        exact congrArg (Subtype.val : (R \ C : Set X) → X) (G.apply_zero t)
      map_one_left := by
        intro t
        apply Subtype.ext
        exact congrArg (Subtype.val : (R \ C : Set X) → X) (G.apply_one t)
      prop' := by
        intro t s hs
        apply Subtype.ext
        exact congrArg (Subtype.val : (R \ C : Set X) → X) (G.eq_fst t hs) }
  exact ⟨H, fun z => (G z).property.2⟩
theorem rfa
    {X : Type*} [Qa X] {R C F : Set X}
    (hF : F ⊆ R \ C) :
    (∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) ↔
    (∀ (x : F) (p : Path x x),
      (p.map (ContinuousMap.inclusion hF).continuous).Homotopic
        (Path.refl ((ContinuousMap.inclusion hF) x))) := by
  constructor
  · intro hloops x p
    exact m1N hloops
      ((ContinuousMap.inclusion hF) x)
      (p.map (ContinuousMap.inclusion hF).continuous) (fun t => (p t).property)
  · intro hloops x p hp
    exact abxM hF hloops x p hp
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY.dO
def aac {E X : Type*} (f : E → X) (S : Set E) : Set E :=
  {x | x ∈ S ∧ ∃ y ∈ S, f x = f y ∧ x ≠ y}
noncomputable def aQS {E X : Type*} [Qa E]
    (f : E → X) (S Q : Set E) : ℕ :=
  (ConnectedComponents.mk '' ((Subtype.val : aac f S → E) ⁻¹' Q)).ncard
noncomputable def aTY {E X : Type*} [Qa E]
    (f : E → X) (S Q : Set E) : ℕ :=
  (ConnectedComponents.mk '' ((Subtype.val : aac f S → E) ⁻¹' Q))ᶜ.ncard
end PoincareMT.aY.dO
end
