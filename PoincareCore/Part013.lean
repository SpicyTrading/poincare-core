/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Module
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Star
import PoincareCore.Part004
import PoincareCore.Part005
import PoincareCore.Part003
import PoincareCore.Part006
import PoincareCore.Part001
import PoincareCore.Part002
import PoincareCore.Part009
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => NormedAddCommGroup
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => NormedSpace
local notation:max "Qf" => ContinuousOn
local notation:max "Qg" => HasDerivAt
local notation:max "Qh" => ChartedSpace
local notation:max "Qi" => OpenPartialHomeomorph
local notation:max "Qj" => HasCompactSupport
local notation:max "Ql" => IsManifold
local notation:max "Qm" => ContDiffAt
local notation:max "Qn" => TendstoUniformlyOn
local notation:max "Qo" => IsContinuousRiemannianBundle
local notation:max "Qp" => IsCompact
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => ContMDiffOn
local notation:max "Qs" => ContMDiffAt
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => OrthonormalBasis
local notation:max "Qv" => Continuous
local notation:max "Qw" => ContDiff
local notation:max "Qx" => ContMDiff
local notation:max "Qy" => DifferentiableAt
local notation:max "Qz" => LipschitzOnWith
local notation:max "Ja" => InnerProductSpace
local notation:max "Jb" => ContinuousAt
local notation:max "Jc" => ModelWithCorners
local notation:max "Jd" => NontriviallyNormedField
local notation:max "Je" => CompleteSpace
local notation:max "Jf" => MDifferentiableAt
local notation:max "Jg" => ContDiffBump
local notation:max "Jh" => EMetricSpace
local notation:max "Ji" => BorelSpace
local notation:max "Jj" => TangentBundle
local notation:max "Jk" => HasFDerivAt
local notation:max "Jl" => Measurable
local notation:max "Jm" => MeasurableSet
local notation:max "Jn" => ContinuousWithinAt
local notation:max "Jo" => PseudoEMetricSpace
local notation:max "Jp" => HolderWith
local notation:max "Jq" => PseudoMetricSpace
local notation:max "Jr" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Topology
open scoped ENNReal
namespace PoincareMT.aaE.aun
variable {A E : Type*} [Qt A] [Qb E] [Qe ℝ E]
noncomputable def ben (μ : Measure A)
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2).comp
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)).holderL μ ∞ 2 2 B)
set_option maxHeartbeats 800000 in
theorem c3n {μ : Measure A}
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) (v w : Lp E 2 μ) :
    ben μ B v w = ∫ t, B t (v t) (w t) ∂μ := by
  simp only [ben, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.holderL_apply_apply]
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousLinearMap.coeFn_holder (𝕜 := ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ) (r := 2)
    (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)) B v]
    with t ht
  exact congrArg (fun l : E →L[ℝ] ℝ => l (w t)) ht
theorem qg8 {μ : Measure A}
    {B : A → E →L[ℝ] E →L[ℝ] ℝ} (hB : MemLp B ∞ μ) (v w : Lp E 2 μ) :
    ben μ (hB.toLp B) v w = ∫ t, B t (v t) (w t) ∂μ := by
  rw [c3n]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hB] with t ht
  rw [ht]
set_option maxHeartbeats 800000 in
theorem miX (μ : Measure A)
    (B : Lp (E →L[ℝ] E →L[ℝ] ℝ) ∞ μ) :
    ‖ben (E := E) μ B‖ ≤ ‖B‖ := by
  have hI : ‖(L1.integralCLM' ℝ : Lp ℝ 1 μ →L[ℝ] ℝ)‖ ≤ 1 :=
    L1.norm_Integral_le_one
  have hP : ‖(ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2‖ ≤ 1 := by
    unfold ContinuousLinearMap.lpPairing
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    calc
      _ ≤ 1 * 1 := mul_le_mul
        ((ContinuousLinearMap.norm_postcomp_le (E := Lp E 2 μ)
          (L1.integralCLM' ℝ : Lp ℝ 1 μ →L[ℝ] ℝ)).trans hI)
        ((ContinuousLinearMap.norm_holderL_le (μ := μ) (p := 2) (q := 2) (r := 1)
          (ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ))).trans ContinuousLinearMap.norm_id_le)
        (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let S := ContinuousLinearMap.holderL (𝕜 := ℝ)
    (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ)
    μ ∞ 2 2 (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ))
  have hS : ‖S B‖ ≤ ‖B‖ := by
    apply (S B).opNorm_le_bound (norm_nonneg B)
    intro v
    have h := ContinuousLinearMap.norm_holder_apply_apply_le (𝕜 := ℝ)
      (E := E →L[ℝ] E →L[ℝ] ℝ) (F := E) (G := E →L[ℝ] ℝ) (r := 2)
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] ℝ)) B v
    have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] E →L[ℝ] ℝ)
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hid (norm_nonneg B)) (norm_nonneg v)
    exact h.trans (by simpa only [one_mul] using hmul)
  change ‖((ContinuousLinearMap.id ℝ (E →L[ℝ] ℝ)).lpPairing μ 2 2).comp
    (S B)‖ ≤ _
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  calc
    _ ≤ 1 * ‖B‖ := mul_le_mul hP hS
      (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
    _ = ‖B‖ := one_mul _
theorem miY {F : Type*} [Qb F] {μ : Measure A}
    {f : A → F} (hf : MemLp f ∞ μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) : ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq (ENNReal.toReal_ofReal hC)
theorem iBh {μ : Measure A}
    {B : A → E →L[ℝ] E →L[ℝ] ℝ} (hB : MemLp B ∞ μ)
    (hpos : ∀ᵐ t ∂μ, ∀ z, 0 ≤ B t z z) (v : Lp E 2 μ) :
    0 ≤ ben μ (hB.toLp B) v v := by
  rw [c3n]
  apply integral_nonneg_of_ae
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hB, hpos] with t hrep ht
  rw [hrep]
  exact ht (v t)
theorem miZ {μ : Measure A}
    {B D : A → E →L[ℝ] E →L[ℝ] ℝ} (hB : MemLp B ∞ μ) (hD : MemLp D ∞ μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (yJ : ∀ᵐ t ∂μ, ‖B t - D t‖ ≤ δ) :
    ‖ben μ (hB.toLp B) - ben μ (hD.toLp D)‖ ≤ δ := by
  have heq : ben μ (hB.toLp B) - ben μ (hD.toLp D) =
      ben μ ((hB.sub hD).toLp (B - D)) := by
    rw [MemLp.toLp_sub hB hD]
    simp only [ben, map_sub, ContinuousLinearMap.comp_sub]
  rw [heq]
  exact (miX μ _).trans (miY _ hδ yJ)
theorem bJE {V : Type*} [Qb V]
    {a b : ℝ} {f : ℝ → V} (hf : Qf f (Set.Icc a b)) :
    MemLp f ∞ (volume.restrict (Set.Icc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply memLp_top_of_bound (hf.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact hC s hs
theorem eWl {a b : ℝ}
    (B : ℕ → ℝ → E →L[ℝ] E →L[ℝ] ℝ) (D : ℝ → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ k, MemLp (B k) ∞ (volume.restrict (Set.Icc a b)))
    (hD : MemLp D ∞ (volume.restrict (Set.Icc a b)))
    (hlim : Qn B D atTop (Set.Icc a b)) :
    Tendsto (fun k => ‖ben _ ((hB k).toLp (B k)) -
      ben _ (hD.toLp D)‖) atTop (𝓝 (0 : ℝ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hpair : Qn (fun k s => (D s, B k s))
      (fun s => (D s, D s)) atTop (Set.Icc a b) := by
    intro U hU
    obtain ⟨u, hu, v', hv', huv⟩ := entourageProd_subset hU
    filter_upwards [hlim v' hv'] with k hk
    intro s hs
    apply huv
    exact ⟨refl_mem_uniformity hu, hk s hs⟩
  have hdiff : Qn (fun k s => B k s - D s)
      (fun _ : ℝ => (0 : E →L[ℝ] E →L[ℝ] ℝ)) atTop (Set.Icc a b) := by
    simpa only [Function.comp_def, sub_self] using
      (uniformContinuous_snd.sub uniformContinuous_fst).comp_tendstoUniformlyOn hpair
  have mi0 : Qn (fun k s => ‖B k s - D s‖)
      (fun _ : ℝ => (0 : ℝ)) atTop (Set.Icc a b) := by
    simpa only [Function.comp_def, ContinuousLinearMap.opNorm_zero] using
      (uniformContinuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)).comp_tendstoUniformlyOn hdiff
  have hlim' : ∀ᶠ k in atTop, ∀ s ∈ Set.Icc a b,
      ‖B k s - D s‖ < ε / 2 := by
    simpa only [Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] using
      (Metric.tendstoUniformlyOn_iff.mp mi0) (ε / 2) (half_pos hε)
  filter_upwards [hlim'] with k hk
  have hnorm : ‖ben _ ((hB k).toLp (B k)) -
      ben _ (hD.toLp D)‖ ≤ ε / 2 :=
    miZ (hB k) hD (half_pos hε).le (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hk s hs).le)
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)] using
    (lt_of_le_of_lt hnorm (half_lt_self hε))
theorem zbB
    {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Qb (V i)] [∀ i, Qe ℝ (V i)]
    (a b : ι → ℝ)
    (B : ∀ i, ℕ → ℝ → V i →L[ℝ] V i →L[ℝ] ℝ)
    (D : ∀ i, ℝ → V i →L[ℝ] V i →L[ℝ] ℝ)
    (hB : ∀ i k, MemLp (B i k) ∞ (volume.restrict (Set.Icc (a i) (b i))))
    (hD : ∀ i, MemLp (D i) ∞ (volume.restrict (Set.Icc (a i) (b i))))
    (hpos : ∀ i, ∀ᵐ s ∂volume.restrict (Set.Icc (a i) (b i)), ∀ z, 0 ≤ D i s z z)
    (hcoeff : ∀ i, Qn (B i) (D i) atTop (Set.Icc (a i) (b i)))
    (v : ∀ i, ℕ → Lp (V i) 2 (volume.restrict (Set.Icc (a i) (b i))))
    (w : ∀ i, Lp (V i) 2 (volume.restrict (Set.Icc (a i) (b i))))
    (C : ι → ℝ) (hbound : ∀ i k, ‖v i k‖ ≤ C i)
    (aaj : ∀ i, ∀ l : Lp (V i) 2 (volume.restrict (Set.Icc (a i) (b i))) →L[ℝ] ℝ,
      Tendsto (fun k => l (v i k)) atTop (𝓝 (l (w i))))
    (potential action : ℕ → ℝ) (P L : ℝ)
    (aoS : Tendsto potential atTop (𝓝 P)) (afT : Tendsto action atTop (𝓝 L))
    (zQ : ∀ k,
      (∑ i, ∫ s, B i k s (v i k s) (v i k s) ∂volume.restrict (Set.Icc (a i) (b i))) +
        potential k ≤ action k) :
    (∑ i, ∫ s, D i s (w i s) (w i s) ∂volume.restrict (Set.Icc (a i) (b i))) + P ≤ L := by
  let Q i := ben _ ((hD i).toLp (D i))
  let Qk i k := ben _ ((hB i k).toLp (B i k))
  have hQ i : Tendsto (fun k => ‖Qk i k - Q i‖) atTop (𝓝 (0 : ℝ)) :=
    eWl (B i) (D i) (hB i) (hD i) (hcoeff i)
  have ajC := iBi v w C
    (fun i => (norm_nonneg (v i 0)).trans (hbound i 0)) hbound aaj Q Qk
    (fun i z => iBh (hD i) (hpos i) z) hQ
    potential action P L aoS afT (by
      intro k
      simpa only [Qk, qg8] using zQ k)
  simpa only [Q, qg8] using ajC
end PoincareMT.aaE.aun
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M] [T2Space M]
theorem y7v (g : RiemannianMetric n M) (K : Set M)
    (hK : Qp K) (R : ℝ) (hR : 0 ≤ R) :
    Qp {z : Jj (𝓡 n) M |
      z.proj ∈ K ∧ g.inner z.proj z.2 z.2 ≤ R} := by
  classical
  letI : RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Jr M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let e := fun x : M ↦ trivializationAt (Qa ℝ (Fin n))
    (Qc (𝓡 n) : M → Type _) x
  have hlocal (x : M) : ∃ B : ℝ, 0 < B ∧ ∃ L : Set M,
      Qp L ∧ x ∈ interior L ∧
      ∀ y ∈ L, y ∈ (e x).baseSet ∧ ‖(e x).continuousLinearMapAt ℝ y‖ < B := by
    obtain ⟨B, hB, hnorm⟩ := eventually_norm_trivializationAt_lt
      (Qa ℝ (Fin n)) (Qc (𝓡 n) : M → Type _) x
    have hb : (e x).baseSet ∈ 𝓝 x :=
      (e x).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (Filter.inter_mem hb hnorm)
    obtain ⟨L, hLc, hxL, hLU⟩ := exists_compact_subset hUopen hxU
    exact ⟨B, hB, L, hLc, hxL, fun y hy ↦ hUsub (hLU hy)⟩
  choose B hB L hLc hxL hL using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ interior (L x))
    (fun x _ ↦ isOpen_interior.mem_nhds (hxL x))
  let C := fun x : M ↦ (e x).toOpenPartialHomeomorph.symm ''
    (L x ×ˢ Metric.closedBall (0 : Qa ℝ (Fin n)) (B x * Real.sqrt R))
  have hCc (x : M) : Qp (C x) := by
    apply ((hLc x).prod (isCompact_closedBall _ _)).image_of_continuousOn
    apply (e x).toOpenPartialHomeomorph.continuousOn_symm.mono
    intro z hz
    exact (e x).mem_target.mpr (hL x z.1 hz.1).1
  have hclosed : IsClosed {z : Jj (𝓡 n) M |
      z.proj ∈ K ∧ g.inner z.proj z.2 z.2 ≤ R} := by
    have hi : Qv (fun z : Jj (𝓡 n) M ↦ g.inner z.proj z.2 z.2) :=
      Continuous.inner_bundle (b := fun z : Jj (𝓡 n) M ↦ z.proj)
        (v := fun z ↦ z.2) (w := fun z ↦ z.2) continuous_id continuous_id
    exact (hK.isClosed.preimage (FiberBundle.continuous_proj _ _)).inter
      (isClosed_le hi continuous_const)
  apply (S.isCompact_biUnion (fun x _ ↦ hCc x)).of_isClosed_subset hclosed
  intro z hz
  obtain ⟨x, hxS, hx⟩ := Set.mem_iUnion₂.mp (hcover hz.1)
  have hzL : z.proj ∈ L x := interior_subset hx
  have hzb : z.proj ∈ (e x).baseSet := (hL x z.proj hzL).1
  have hzs : z ∈ (e x).source := (e x).mem_source.mpr hzb
  have hnorm : ‖z.2‖ ≤ Real.sqrt R := by
    rw [norm_eq_sqrt_real_inner]
    exact Real.sqrt_le_sqrt hz.2
  have jU : ‖((e x) z).2‖ ≤ B x * Real.sqrt R := by
    rw [← (e x).continuousLinearMapAt_apply_of_mem ℝ hzb z.2]
    calc
      _ ≤ ‖(e x).continuousLinearMapAt ℝ z.proj‖ * ‖z.2‖ :=
        ((e x).continuousLinearMapAt ℝ z.proj).le_opNorm z.2
      _ ≤ B x * ‖z.2‖ :=
        mul_le_mul_of_nonneg_right (hL x z.proj hzL).2.le (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (hB x).le
  apply Set.mem_iUnion₂.mpr
  refine ⟨x, hxS, (e x) z, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simpa only [(e x).coe_fst hzs] using hzL
    · simpa only [Metric.mem_closedBall, dist_zero_right] using jU
  · exact (e x).toOpenPartialHomeomorph.left_inv hzs
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Set Filter
namespace PoincareMT.xT
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def ey9 (f : C(E, E))
    (z : (E × ℝ) × C(Set.Icc (-1 : ℝ) 1, E)) : C(Set.Icc (-1 : ℝ) 1, E) :=
  z.2 - ContinuousMap.const _ z.1.1 - z.1.2 • dVX (f.comp z.2)
theorem qfL (f : C(E, E)) (hf : Qw ℝ ∞ f) :
    Qw ℝ ∞ (ey9 f) := by
  have hc : Qw ℝ ∞ (fun z : (E × ℝ) × C(Set.Icc (-1 : ℝ) 1, E) ↦
      ContinuousMap.const (Set.Icc (-1 : ℝ) 1) z.1.1) :=
    (ContinuousLinearMap.const (R := ℝ) (M := E) (Set.Icc (-1 : ℝ) 1)).contDiff.comp
      (contDiff_fst.comp contDiff_fst)
  have hp : Qw ℝ ∞ (fun z : (E × ℝ) × C(Set.Icc (-1 : ℝ) 1, E) ↦
      dVX (f.comp z.2)) :=
    (dVX (E := E)).contDiff.comp
      ((qfQ (K := Set.Icc (-1 : ℝ) 1) f hf).comp contDiff_snd)
  exact (contDiff_snd.sub hc).sub ((contDiff_snd.comp contDiff_fst).smul hp)
@[simp] theorem qfM (f : C(E, E)) (x : E) :
    ey9 f ((x, 0), ContinuousMap.const _ x) = 0 := by
  simp only [ey9, zero_smul, sub_self]
theorem y7q (f : C(E, E)) (hf : Qw ℝ ∞ f) (x : E) :
    (fderiv ℝ (ey9 f) ((x, 0), ContinuousMap.const _ x)).comp
      (ContinuousLinearMap.inr ℝ (E × ℝ) C(Set.Icc (-1 : ℝ) 1, E)) =
        ContinuousLinearMap.id ℝ C(Set.Icc (-1 : ℝ) 1, E) := by
  have kL := ((qfL f hf).differentiable (by simp)
    ((x, 0), ContinuousMap.const _ x)).hasFDerivAt
  have hcomp := kL.comp (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) x)
    (hasFDerivAt_prodMk_right (x, (0 : ℝ)) (ContinuousMap.const _ x))
  have cFZ : Jk
      (fun v : C(Set.Icc (-1 : ℝ) 1, E) ↦ ey9 f ((x, 0), v))
      (ContinuousLinearMap.id ℝ C(Set.Icc (-1 : ℝ) 1, E)) (ContinuousMap.const _ x) := by
    convert! (hasFDerivAt_id (𝕜 := ℝ) (ContinuousMap.const (Set.Icc (-1 : ℝ) 1) x)).sub_const
      (ContinuousMap.const _ x) using 1
    simp only [ey9, zero_smul, sub_zero, id_eq]
  exact hcomp.unique cFZ
end PoincareMT.xT
end
section
open scoped Topology
namespace PoincareMT.xT
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem qe2 (S : Set (ℝ × E)) (hS : IsOpen S)
    (V : ℝ × E → E) (hV : Qq ℝ 1 V S)
    (I : Set ℝ) (hI : Set.OrdConnected I) (f g : ℝ → E)
    (t0 : ℝ) (ht0 : t0 ∈ I) (h0 : (t0, f t0) ∈ S) (heq : f t0 = g t0)
    (hfc : Jn f I t0) (hgc : Jn g I t0)
    (hf : ∀ᶠ t in 𝓝[I] t0, (t, f t) ∈ S ∧ Qg f (V (t, f t)) t)
    (hg : ∀ᶠ t in 𝓝[I] t0, (t, g t) ∈ S ∧ Qg g (V (t, g t)) t) :
    f =ᶠ[𝓝[I] t0] g := by
  obtain ⟨K, Q, hQ, hL⟩ := (hV.contDiffAt (hS.mem_nhds h0)).exists_lipschitzOnWith
  have zO : ∀ t : ℝ, Qz K (fun x ↦ V (t, x)) {x | (t, x) ∈ Q} := by
    intro t x hx y hy
    simpa only [Prod.edist_eq, edist_self,
      max_eq_right (show 0 ≤ edist x y from bot_le)] using hL hx hy
  have hfQ : ∀ᶠ t in 𝓝[I] t0, (t, f t) ∈ Q :=
    (continuousWithinAt_id.prodMk hfc).preimage_mem_nhdsWithin hQ
  have hgQ : ∀ᶠ t in 𝓝[I] t0, (t, g t) ∈ Q := by
    apply (continuousWithinAt_id.prodMk hgc).preimage_mem_nhdsWithin
    simpa only [heq, Function.id_def] using hQ
  obtain ⟨ε, hε, z4⟩ := Metric.mem_nhdsWithin_iff.mp (hf.and (hg.and (hfQ.and hgQ)))
  rw [Real.ball_eq_Ioo] at z4
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Metric.ball_mem_nhds t0 hε] with t ht htI
  rw [Real.ball_eq_Ioo] at ht
  by_cases horder : t0 ≤ t
  · have ahG : Set.Icc t0 t ⊆ Set.Ioo (t0 - ε) (t0 + ε) ∩ I := by
      intro r hr
      exact ⟨⟨by linarith [hr.1], hr.2.trans_lt ht.2⟩, hI.out ht0 htI hr⟩
    have hd := fun r (hr : r ∈ Set.Icc t0 t) ↦ z4 (ahG hr)
    exact ODE_solution_unique_of_mem_Icc_right (fun r _ ↦ zO r)
      (fun r hr ↦ (hd r hr).1.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (Set.Ico_subset_Icc_self hr)).1.2.hasDerivWithinAt)
      (fun r hr ↦ (hd r (Set.Ico_subset_Icc_self hr)).2.2.1)
      (fun r hr ↦ (hd r hr).2.1.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (Set.Ico_subset_Icc_self hr)).2.1.2.hasDerivWithinAt)
      (fun r hr ↦ (hd r (Set.Ico_subset_Icc_self hr)).2.2.2)
      heq ⟨horder, le_rfl⟩
  · have hle : t ≤ t0 := (lt_of_not_ge horder).le
    have ahG : Set.Icc t t0 ⊆ Set.Ioo (t0 - ε) (t0 + ε) ∩ I := by
      intro r hr
      exact ⟨⟨ht.1.trans_le hr.1, by linarith [hr.2]⟩, hI.out htI ht0 hr⟩
    have hd := fun r (hr : r ∈ Set.Icc t t0) ↦ z4 (ahG hr)
    exact ODE_solution_unique_of_mem_Icc_left (fun r _ ↦ zO r)
      (fun r hr ↦ (hd r hr).1.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (Set.Ioc_subset_Icc_self hr)).1.2.hasDerivWithinAt)
      (fun r hr ↦ (hd r (Set.Ioc_subset_Icc_self hr)).2.2.1)
      (fun r hr ↦ (hd r hr).2.1.2.continuousAt.continuousWithinAt)
      (fun r hr ↦ (hd r (Set.Ioc_subset_Icc_self hr)).2.1.2.hasDerivWithinAt)
      (fun r hr ↦ (hd r (Set.Ioc_subset_Icc_self hr)).2.2.2)
      heq ⟨le_rfl, hle⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped BigOperators RealInnerProductSpace
namespace PoincareMT.xT
variable {E : Type*} [Qb E] [Ja ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def bf8 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem eXM (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    ⟪bf8 B v, w⟫ = B v w :=
  InnerProductSpace.continuousLinearMapOfBilin_apply B v w
theorem iFN {K : Type*} [Fintype K]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (b : Qu K ℝ E) :
    dGp (bf8 B) = ∑ i, B (b i) (b i) := by
  rw [mme, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm]
  exact eXM B (b i) (b i)
theorem zck (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ v : E, v ≠ 0 → 0 < G v v) : IsUnit (bf8 G) := by
  obtain ⟨e, he⟩ := f14 G hG
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective (fun v ↦ (InnerProductSpace.toDual ℝ E).symm (G v))
  rw [← he]
  exact (InnerProductSpace.toDual ℝ E).symm.bijective.comp e.bijective
noncomputable def dGq (G B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  dGp (Ring.inverse (bf8 G) * bf8 B)
theorem qhp
    {V K : Type*} [Qb V] [Ja ℝ V]
    [FiniteDimensional ℝ V] [Fintype K]
    (e : E ≃L[ℝ] V) (G : E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ∀ v w : E, G v w = ⟪e v, e w⟫)
    (B : V →L[ℝ] V →L[ℝ] ℝ) (b : Qu K ℝ V) :
    dGq G (B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) =
      ∑ i, B (b i) (b i) := by
  have hunit : IsUnit (bf8 G) := zck G (by
    intro v hv
    rw [hG]
    exact real_inner_self_pos.mpr (e.map_eq_zero_iff.not.mpr hv))
  have hcancel (z : E) : bf8 G (Ring.inverse (bf8 G) z) = z := by
    obtain ⟨a, ha⟩ := hunit
    have h : bf8 G * Ring.inverse (bf8 G) = 1 := by
      rw [← ha, Ring.inverse_unit]
      exact a.mul_inv
    exact congrArg (fun L : E →L[ℝ] E ↦ L z) h
  have zcl (v : E) :
      e (Ring.inverse (bf8 G)
        (bf8 (B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap) v)) =
        bf8 B (e v) := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨z, rfl⟩ := e.surjective w
    rw [← hG, ← eXM, hcancel, eXM,
      ContinuousLinearMap.bilinearComp_apply, eXM]
    rfl
  have hconj : e.toLinearEquiv.conj
      (Ring.inverse (bf8 G) *
        bf8 (B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)).toLinearMap =
        (bf8 B).toLinearMap := by
    ext w
    change e (Ring.inverse (bf8 G)
      (bf8 (B.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (e.symm w))) = bf8 B w
    simpa using zcl (e.symm w)
  unfold dGq
  rw [mme, ← LinearMap.trace_conj' _ e.toLinearEquiv, hconj]
  exact iFN B b
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem lv2 (f : E → ℝ) (y : ℝ → E) (s : ℝ)
    (hf : Qm ℝ ∞ f (y s)) (hy : Qm ℝ ∞ y s) :
    deriv (deriv (fun t ↦ f (y t))) s =
      fderiv ℝ (fderiv ℝ f) (y s) (deriv y s) (deriv y s) +
        fderiv ℝ f (y s) (deriv (deriv y) s) := by
  have hfy : ∀ᶠ x in 𝓝 (y s), Qy ℝ f x :=
    ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun x hx ↦ hx.differentiableAt (by simp))
  have hyt : ∀ᶠ t in 𝓝 s, Qy ℝ y t :=
    ((hy.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun t ht ↦ ht.differentiableAt (by simp))
  have fO : deriv (fun t ↦ f (y t)) =ᶠ[𝓝 s]
      (fun t ↦ fderiv ℝ f (y t) (deriv y t)) := by
    filter_upwards [hy.continuousAt.tendsto.eventually hfy, hyt] with t hft hyt'
    exact (hft.hasFDerivAt.comp_hasDerivAt t hyt'.hasDerivAt).deriv
  have hd := (hy.differentiableAt (by simp)).hasDerivAt
  have hdf := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hdy := ((hy.derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt
  have kJ := (hdf.comp_hasDerivAt s hd).clm_apply hdy
  rw [fO.deriv_eq]
  exact kJ.deriv
end PoincareMT.xT
end
section
open scoped ContDiff Topology intervalIntegral
namespace PoincareMT.xT
theorem y5h (B C : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (hB : Qq ℝ ∞ B U) (hC : Qq ℝ ∞ C U)
    (w : ℝ → ℝ) (hw : Qq ℝ ∞ w U) (hw0 : w 0 = 0) :
    gMF B C c (fun s ↦ s / c) w = (1 / c + B c / 2) * w c +
      ∫ s in 0..c, (C s - deriv B s / 2) * (s / c) * w s := by
  let Q : ℝ → ℝ := fun s ↦ (1 / c + B s / 2 * (s / c)) * w s
  have hQ : Qq ℝ ∞ Q U :=
    (contDiffOn_const.add ((hB.div_const 2).mul (contDiffOn_id.div_const c))).mul hw
  have hQi : IntervalIntegrable (deriv Q) MeasureTheory.volume 0 c :=
    (((hQ.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn).mono hKU).intervalIntegrable_of_Icc hc.le
  have hRi : IntervalIntegrable (fun s ↦ (C s - deriv B s / 2) * (s / c) * w s)
      MeasureTheory.volume 0 c :=
    ((((hC.continuousOn.sub (((hB.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn).div_const 2)).mul
      (continuousOn_id.div_const c)).mul hw.continuousOn).mono hKU).intervalIntegrable_of_Icc hc.le
  have hder (s : ℝ) (hs : s ∈ Set.Icc 0 c) :
      fp3 B C (fun r ↦ r / c) w s =
        deriv Q s + (C s - deriv B s / 2) * (s / c) * w s := by
    have hBd := ((hB.contDiffAt (hU.mem_nhds (hKU hs))).differentiableAt (by simp)).hasDerivAt
    have hwd := ((hw.contDiffAt (hU.mem_nhds (hKU hs))).differentiableAt (by simp)).hasDerivAt
    have hyd : Qg (fun r : ℝ ↦ r / c) (1 / c) s :=
      (hasDerivAt_id s).div_const c
    have hQd := ((((hBd.div_const 2).mul hyd).const_add (1 / c)).mul hwd).deriv
    change deriv Q s = _ at hQd
    dsimp only [fp3]
    rw [hQd, hyd.deriv]
    simp only [Pi.mul_apply]
    ring
  have avp : (∫ s in 0..c, deriv Q s) = Q c - Q 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hQi
    intro s hs
    have hs' : s ∈ Set.Icc 0 c := by simpa only [Set.uIcc_of_le hc.le] using hs
    exact ((hQ.contDiffAt (hU.mem_nhds (hKU hs'))).differentiableAt (by simp)).hasDerivAt
  unfold gMF
  calc
    (∫ s in 0..c, fp3 B C (fun r ↦ r / c) w s) =
        ∫ s in 0..c, deriv Q s + (C s - deriv B s / 2) * (s / c) * w s := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hder s (by simpa only [Set.uIcc_of_le hc.le] using hs)
    _ = _ := by
      rw [intervalIntegral.integral_add hQi hRi, avp]
      simp only [Q, div_self hc.ne', mul_one, hw0, mul_zero, sub_zero]
theorem y5i (c : ℝ) (hc : 0 < c) (m : ℕ) :
    (∫ s in 0..c, (s / c) ^ m) = c / (m + 1 : ℝ) := by
  simp_rw [div_pow]
  rw [intervalIntegral.integral_div, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, pow_succ]
  field_simp [hc.ne']
theorem y48 (B C : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (U : Set ℝ) (hU : IsOpen U) (hKU : Set.Icc 0 c ⊆ U)
    (hB : Qq ℝ ∞ B U) (hC : Qq ℝ ∞ C U) (d : ℝ)
    (acM : ∀ f : ℝ → ℝ, Qq ℝ ∞ f U → f 0 = 0 →
      d * f c ^ 2 ≤ dGn B C c f)
    (heq : dGn B C c (fun s ↦ s / c) = d) :
    d = 1 / c + B c / 2 := by
  let R : ℝ → ℝ := fun s ↦ C s - deriv B s / 2
  have hR : Qf R (Set.Icc 0 c) :=
    (hC.continuousOn.sub (((hB.deriv_of_isOpen hU (m := ∞) (by simp)).continuousOn).div_const 2)).mono hKU
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
  have hK0 : 0 ≤ K := (norm_nonneg (R 0)).trans (hK 0 ⟨le_rfl, hc.le⟩)
  let a := d - (1 / c + B c / 2)
  have hbound (m : ℕ) : |a| ≤ K * c / ((m : ℝ) + 3) := by
    let w : ℝ → ℝ := fun s ↦ (s / c) ^ (m + 1)
    have hw : Qq ℝ ∞ w U := (contDiffOn_id.div_const c).pow (m + 1)
    have hw0 : w 0 = 0 := by simp [w]
    have hwc : w c = 1 := by simp [w, hc.ne']
    have a8G := y5c B C c hc U hU hKU hB.continuousOn hC.continuousOn
      d acM heq w hw hw0
    rw [y5h B C c hc U hU hKU hB hC w hw hw0,
      hwc, mul_one, mul_one] at a8G
    have aoK : (fun s ↦ (C s - deriv B s / 2) * (s / c) * w s) =
        fun s ↦ R s * (s / c) ^ (m + 2) := by
      funext s
      dsimp only [R, w]
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [aoK] at a8G
    have ha : a = ∫ s in 0..c, R s * (s / c) ^ (m + 2) := by
      dsimp only [a]
      linarith
    have hki : IntervalIntegrable (fun s : ℝ ↦ K * (s / c) ^ (m + 2))
        MeasureTheory.volume 0 c :=
      ((continuous_const.mul ((continuous_id.div_const c).pow (m + 2))).intervalIntegrable 0 c)
    have hi := intervalIntegral.norm_integral_le_of_norm_le hc.le
      (f := fun s ↦ R s * (s / c) ^ (m + 2))
      (Filter.Eventually.of_forall (fun s (hs : s ∈ Set.Ioc 0 c) ↦ by
        have hp : 0 ≤ (s / c) ^ (m + 2) := pow_nonneg (div_nonneg hs.1.le hc.le) _
        rw [norm_mul, Real.norm_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right (hK s ⟨hs.1.le, hs.2⟩) hp)) hki
    rw [← ha, Real.norm_eq_abs, intervalIntegral.integral_const_mul,
      y5i c hc (m + 2)] at hi
    simpa only [Nat.cast_add, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by norm_num,
      add_assoc, mul_div_assoc] using hi
  have ha0 : a = 0 := by
    by_contra hne
    have hapos : 0 < |a| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (K * c / |a|)
    have hlt := (div_lt_iff₀ hapos).mp hm
    have hle := (le_div_iff₀ (by positivity : 0 < (m : ℝ) + 3)).mp (hbound m)
    nlinarith
  dsimp only [a] at ha0
  linarith
end PoincareMT.xT
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {E : Type*} [Qb E] [Qe ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem me1
    (g : RiemannianMetric n M) {f : E → M}
    {S : Set E} (hS : Convex ℝ S) (hSopen : IsOpen S)
    (hf : Qr 𝓘(ℝ, E) (𝓡 n) 1 f S) {C : ℝ≥0}
    (hbound : ∀ x ∈ S, ∀ v : E,
      g.cV (f x) (mfderiv 𝓘(ℝ, E) (𝓡 n) f x v) ≤ C * ‖v‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hη : MapsTo η (Icc 0 1) S := by
    apply mapsTo_iff_image_subset.mpr
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      hS.segment_subset hx hy
  have bxM : Qx (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1 η := η.contDiff.contMDiff
  have abf : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 (f ∘ η) (Icc 0 1) :=
    hf.comp bxM.contMDiffOn hη
  have hdist : g.edist (f x) (f y) ≤ Manifold.pathELength (𝓡 n) (f ∘ η) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hdist.trans
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hft := (hf.contMDiffAt (hSopen.mem_nhds (hη ht))).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp_mfderivWithin t hft
    (bxM.mdifferentiable one_ne_zero t).mdifferentiableWithinAt
    ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr (uniqueDiffOn_Icc zero_lt_one t ht))
  rw [hchain]
  change ‖mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t)
    (mfderivWithin (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) η (Icc 0 1) t 1)‖ₑ ≤ _
  rw [mfderivWithin_eq_fderivWithin]
  let v := fderivWithin ℝ η (Icc 0 1) t 1
  have h := ENNReal.ofReal_le_ofReal (hbound (η t) (hη ht) v)
  have aB7 : ‖mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t) v‖ =
      g.cV (f (η t)) (mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t) v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm, ofReal_norm] at h
  exact h
end PoincareMT.abG
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem isl
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {S : Set (Qa ℝ (Fin n))} (hS : Convex ℝ S) (hSopen : IsOpen S)
    (hf : Qr (𝓡 n) (𝓡 n) 1 f S) {C : ℝ≥0}
    (hbound : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ C * ‖v‖)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hη : MapsTo η (Icc 0 1) S := by
    apply mapsTo_iff_image_subset.mpr
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      hS.segment_subset hx hy
  have bxM : Qx (𝓘(ℝ, ℝ)) (𝓡 n) 1 η :=
    η.contDiff.contMDiff
  have abf : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 (f ∘ η) (Icc 0 1) :=
    hf.comp bxM.contMDiffOn hη
  have hdist : g.edist (f x) (f y) ≤ Manifold.pathELength (𝓡 n) (f ∘ η) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hdist.trans
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hft := (hf.contMDiffAt (hSopen.mem_nhds (hη ht))).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp_mfderivWithin t hft
    (bxM.mdifferentiable one_ne_zero t).mdifferentiableWithinAt
    ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr (uniqueDiffOn_Icc zero_lt_one t ht))
  rw [hchain]
  change ‖mfderiv (𝓡 n) (𝓡 n) f (η t)
    (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) η (Icc 0 1) t 1)‖ₑ ≤ _
  rw [mfderivWithin_eq_fderivWithin]
  let v := fderivWithin ℝ η (Icc 0 1) t 1
  have h := ENNReal.ofReal_le_ofReal (hbound (η t) (hη ht) v)
  have aB7 : ‖mfderiv (𝓡 n) (𝓡 n) f (η t) v‖ =
      g.cV (f (η t)) (mfderiv (𝓡 n) (𝓡 n) f (η t) v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm, ofReal_norm] at h
  exact h
end PoincareMT.abG
end
section
open Set MeasureTheory
open scoped ContDiff BigOperators
namespace PoincareMT.abG
variable {E : Type*} [Qb E] [Ja ℝ E]
  [FiniteDimensional ℝ E] [Qt E] [Ji E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {ι : Type*} [Fintype ι]
theorem y1K
    (b : Qu ι ℝ E) {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} {V : E → E} (hu : Qq ℝ 1 u U) (hV : Qw ℝ 1 V)
    (hc : Qj V) (hs : tsupport V ⊆ U) :
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap) μ ∧
      Integrable (fun x ↦ fderiv ℝ u x (V x)) μ ∧
      (∫ x, u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap ∂μ) =
        -(∫ x, fderiv ℝ u x (V x) ∂μ) := by
  have hdu : Qf (fderiv ℝ u) U := hu.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdV : Qv (fderiv ℝ V) := hV.continuous_fderiv one_ne_zero
  have hinner (i : ι) : tsupport (fun x ↦ inner ℝ (b i) (V x)) ⊆ tsupport V :=
    tsupport_comp_subset (g := fun v : E ↦ inner ℝ (b i) v) (by simp) V
  have y1L (i : ι) :
      tsupport (fun x ↦ inner ℝ (b i) (fderiv ℝ V x (b i))) ⊆ tsupport V :=
    (tsupport_comp_subset (g := fun v : E ↦ inner ℝ (b i) v) (by simp)
      (fun x ↦ fderiv ℝ V x (b i))).trans (tsupport_fderiv_apply_subset ℝ (b i))
  apply qdB b
      (fun x hx ↦ (hu.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero)
      (fun x _ ↦ hV.differentiable one_ne_zero x)
  · intro i
    apply f1P hU hc hs
    · exact (hdu.clm_apply continuousOn_const).mul
        (continuousOn_const.inner hV.continuous.continuousOn)
    · exact tsupport_mul_subset_right.trans (hinner i)
  · intro i
    apply f1P hU hc hs
    · exact hu.continuousOn.mul
        (continuousOn_const.inner ((hdV.clm_apply continuous_const).continuousOn))
    · exact tsupport_mul_subset_right.trans (y1L i)
  · intro i
    apply f1P hU hc hs
    · exact hu.continuousOn.mul (continuousOn_const.inner hV.continuous.continuousOn)
    · exact tsupport_mul_subset_right.trans (hinner i)
theorem y1M
    (b : Qu ι ℝ E) {U : Set E} (hU : IsOpen U)
    {u : E → ℝ} {V : E → E} (hu : Qw ℝ 1 u) (hV : Qq ℝ 1 V U)
    (hc : Qj u) (hs : tsupport u ⊆ U) :
    Integrable (fun x ↦ u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap) μ ∧
      Integrable (fun x ↦ fderiv ℝ u x (V x)) μ ∧
      (∫ x, u x * LinearMap.trace ℝ E (fderiv ℝ V x).toLinearMap ∂μ) =
        -(∫ x, fderiv ℝ u x (V x) ∂μ) := by
  have hdu : Qv (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  have hdV : Qf (fderiv ℝ V) U := hV.continuousOn_fderiv_of_isOpen hU le_rfl
  apply qdB b
      (fun x _ ↦ hu.differentiable one_ne_zero x)
      (fun x hx ↦ (hV.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero)
  · intro i
    apply f1P hU hc hs
    · exact (hdu.clm_apply continuous_const).continuousOn.mul
        (continuousOn_const.inner hV.continuousOn)
    · exact tsupport_mul_subset_left.trans (tsupport_fderiv_apply_subset ℝ (b i))
  · intro i
    apply f1P hU hc hs
    · exact hu.continuous.continuousOn.mul
        (continuousOn_const.inner (hdV.clm_apply continuousOn_const))
    · exact tsupport_mul_subset_left
  · intro i
    apply f1P hU hc hs
    · exact hu.continuous.continuousOn.mul (continuousOn_const.inner hV.continuousOn)
    · exact tsupport_mul_subset_left
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.abG
theorem meS {f B B' : ℝ → ℝ} {a b : ℝ}
    (hf : Qf f (Icc a b)) (hB : Qf B (Icc a b))
    (hB' : ∀ x ∈ Ico a b, Qg B (B' x) x)
    (ha : f a ≤ B a)
    (hsupport : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, ∃ d : ℝ,
      Qg g d x ∧ g x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ B' x) :
    ∀ x ∈ Icc a b, f x ≤ B x := by
  apply image_le_of_liminf_slope_right_le_deriv_boundary hf ha hB
    (fun x hx ↦ (hB' x hx).hasDerivWithinAt)
  intro x hx r hr
  obtain ⟨g, d, hd, heq, hdom, hbound⟩ := hsupport x hx
  exact iCZ hd heq hdom (hbound.trans_lt hr)
theorem meT {f h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Qf f (Icc a b)) (hh : Qv h)
    (hsupport : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, ∃ d : ℝ,
      Qg g d x ∧ g x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ h x) :
    f b - f a ≤ ∫ x in a..b, h x := by
  let B : ℝ → ℝ := fun t ↦ f a + ∫ x in a..t, h x
  have hB : ∀ t, Qg B (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable a t)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _
  have hBa : f a ≤ B a := by simp [B]
  have hcomp := meS hf
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ hB t) hBa hsupport
      b ⟨hab, le_rfl⟩
  exact sub_le_iff_le_add.mpr (by simpa only [B, add_comm] using hcomp)
end PoincareMT.abG
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {E : Type*} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
theorem y1W {f : E → ℝ} {x : E}
    (hf : Qm ℝ 2 f x) :
    ∃ g : E → ℝ, Qw ℝ 2 g ∧ Qj g ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hf.eventually (by norm_num))
  let χ : Jg x :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let g := fun y ↦ χ y * f y
  have hs : Qw ℝ 2 g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact χ.contDiffAt.mul (hball (by simpa only [χ.tsupport_eq] using hy))
    · have hz : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
        simp only [g, hz, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  refine ⟨g, hs, χ.hasCompactSupport.mul_right, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy
  simp only [g, hy, Pi.one_apply, one_mul]
end PoincareMT.abG
end
section
open MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff Convolution Topology
namespace PoincareMT.abG
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qt E] [Ji E]
  [Qb F] [Qe ℝ F] [Je F]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
noncomputable local instance afrB :
    Qb (E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrC :
    Qe ℝ (E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afrD :
    Qb (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrE :
    Qe ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace
omit [Je F] in
theorem mjN (κ : Jg (0 : E)) {f : E → F}
    (hc : Qj f) (hf : Qw ℝ 1 f) (x : E) :
    fderiv ℝ (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x =
      (κ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f) x := by
  have hpre : (lsmul ℝ ℝ (E := F)).precompR E = lsmul ℝ ℝ (E := E →L[ℝ] F) := by
    ext c A
    rfl
  have hk : LocallyIntegrable (κ.normed μ) μ :=
    (κ.continuous_normed (μ := μ)).locallyIntegrable
  have h := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
    hk hf x).fderiv
  simpa only [hpre] using h
omit [Je F] in
theorem y2j (κ : Jg (0 : E)) {f : E → F}
    (hc : Qj f) (hf : Qw ℝ 2 f) (x : E) :
    fderiv ℝ (fderiv ℝ (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f)) x =
      (κ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ (fderiv ℝ f)) x := by
  have fO : fderiv ℝ (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f) =
      κ.normed μ ⋆[lsmul ℝ ℝ, μ] fderiv ℝ f :=
    funext (mjN κ hc (hf.of_le (by norm_num)))
  rw [fO]
  exact mjN κ (hc.fderiv ℝ) (hf.fderiv_right (by norm_num)) x
theorem y1X {κ : ℕ → Jg (0 : E)}
    (hκ : Tendsto (fun j ↦ (κ j).rOut) atTop (𝓝 0)) {f : E → F}
    (hc : Qj f) (hf : Qw ℝ 2 f) (x : E) :
    Tendsto (fun j ↦ ((κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f) x) atTop (𝓝 (f x)) ∧
    Tendsto (fun j ↦ fderiv ℝ ((κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f) x)
      atTop (𝓝 (fderiv ℝ f x)) ∧
    Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ ((κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f)) x)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x)) := by
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  refine ⟨ContDiffBump.convolution_tendsto_right_of_continuous hκ hf.continuous x, ?_, ?_⟩
  · simpa only [mjN _ hc (hf.of_le (by norm_num))] using
      (ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) hκ
        (hf.continuous_fderiv (by norm_num)) x)
  · simpa only [y2j _ hc hf] using
      (ContDiffBump.convolution_tendsto_right_of_continuous (μ := μ) hκ
        (hdf.continuous_fderiv one_ne_zero) x)
end PoincareMT.abG
end
section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace PoincareMT.abG
variable {E : Type*} [Qb E] [Qe ℝ E]
  [FiniteDimensional ℝ E] [Qt E] [Ji E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
theorem y2k (κ : Jg (0 : E))
    {f g : E → ℝ} {x : E} {r : ℝ} (hκ : κ.rOut ≤ r / 2)
    (hfg : EqOn f g (ball x r)) :
    EqOn (κ.normed μ ⋆[lsmul ℝ ℝ, μ] f)
      (κ.normed μ ⋆[lsmul ℝ ℝ, μ] g) (ball x (r / 2)) := by
  intro y hy
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : κ.normed μ z = 0
  · simp only [hz, lsmul_apply, zero_smul]
  · have hzn : ‖z‖ < κ.rOut := by
      have hmem : z ∈ Function.support (κ.normed μ) := hz
      simpa only [κ.support_normed_eq, mem_ball, dist_zero_right] using hmem
    have hmem : y - z ∈ ball x r := by
      rw [mem_ball_iff_norm] at hy ⊢
      calc
        ‖y - z - x‖ = ‖(y - x) - z‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖z‖ := norm_sub_le _ _
        _ < r / 2 + r / 2 := add_lt_add hy (hzn.trans_le hκ)
        _ = r := add_halves r
    change κ.normed μ z * f (y - z) = κ.normed μ z * g (y - z)
    rw [hfg hmem]
theorem y1Y {κ : ℕ → Jg (0 : E)}
    (hκ : Tendsto (fun j ↦ (κ j).rOut) atTop (𝓝 0))
    {f g : E → ℝ} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    ∀ᶠ j in atTop, (κ j).normed μ ⋆[lsmul ℝ ℝ, μ] f =ᶠ[𝓝 x]
      (κ j).normed μ ⋆[lsmul ℝ ℝ, μ] g := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hfg
  have he : ∀ᶠ j in atTop, (κ j).rOut < r / 2 :=
    hκ (eventually_lt_nhds (half_pos hr))
  filter_upwards [he] with j hj
  exact (y2k (κ j) hj.le hball).eventuallyEq_of_mem
    (ball_mem_nhds x (half_pos hr))
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {Y : Type*} [Qb Y] [Qe ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem meO (g : RiemannianMetric n M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    {f : Qa ℝ (Fin n) → M} {y : Y}
    (hf : Jf (𝓡 n) (𝓡 n) f (L.symm y)) {r : ℝ}
    (hbound : ∀ v, g.cV (f (L.symm y))
      (mfderiv (𝓡 n) (𝓡 n) f (L.symm y) v) ≤ r * ‖L v‖)
    (v : Y) :
    g.cV ((f ∘ L.symm) y)
      (mfderiv 𝓘(ℝ, Y) (𝓡 n) (f ∘ L.symm) y v) ≤ r * ‖v‖ := by
  rw [mfderiv_comp y hf L.symm.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, L.symm.fderiv]
  change g.cV (f (L.symm y))
    (mfderiv (𝓡 n) (𝓡 n) f (L.symm y) (L.symm v)) ≤ r * ‖v‖
  simpa only [L.apply_symm_apply] using hbound (L.symm v)
set_option backward.isDefEq.respectTransparency false in
theorem meP (g : RiemannianMetric n M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    (e : Qi (Qa ℝ (Fin n)) M)
    (he : e.MDifferentiable (𝓡 n) (𝓡 n)) {q : M} (hq : q ∈ e.target)
    {r : ℝ} (hr : 0 < r)
    (hbound : ∀ v, ‖L v‖ / r ≤ g.cV (e (e.symm q))
      (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) v))
    (v : Qc (𝓡 n) q) :
    ‖mvfderiv (𝓡 n) (L ∘ e.symm) q v‖ ≤ r * g.cV q v := by
  have hcomp := congrArg (fun D ↦ D v) (he.comp_symm_deriv hq)
  change mfderiv (𝓡 n) (𝓡 n) e (e.symm q)
    (mfderiv (𝓡 n) (𝓡 n) e.symm q v) = v at hcomp
  have h := hbound (mfderiv (𝓡 n) (𝓡 n) e.symm q v)
  rw [hcomp, e.right_inv hq] at h
  have hchain : mvfderiv (𝓡 n) (L ∘ e.symm) q v =
      L (mfderiv (𝓡 n) (𝓡 n) e.symm q v) := by
    change mfderiv (𝓡 n) 𝓘(ℝ, Y) (L ∘ e.symm) q v = _
    rw [mfderiv_comp q L.differentiableAt.mdifferentiableAt
      (he.mdifferentiableAt_symm hq), mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hchain]
  change ‖L (mfderiv (𝓡 n) (𝓡 n) e.symm q v)‖ ≤ r * g.cV q v
  exact (div_le_iff₀ hr).mp h |>.trans_eq (mul_comm _ _)
end PoincareMT.abG
end
section
open Filter Set
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qb X] [Qe ℝ X]
  [Qb Y] [Qe ℝ Y] [FiniteDimensional ℝ X]
theorem y2V
    {E : X × ℝ → Y} {A : X × ℝ → ℝ}
    {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {R : Y × ℝ → ℝ} {z₀ : X × ℝ}
    (hE : Qm ℝ ∞ E z₀) (hA : Qm ℝ ∞ A z₀)
    (hB : Qm ℝ ∞ B (E z₀, z₀.2)) (ht : 0 < z₀.2)
    (aqb : Function.Bijective (fun h : X ↦ fderiv ℝ E z₀ (h, 0)))
    (aro : ∀ᶠ z in 𝓝 z₀,
      fderiv ℝ A z (0, 1) = Real.sqrt z.2 *
        (R (E z, z.2) + B (E z, z.2)
          (fderiv ℝ E z (0, 1)) (fderiv ℝ E z (0, 1)))) :
    Qm ℝ ∞ R (E z₀, z₀.2) := by
  let H : X × ℝ → Y × ℝ := fun z ↦ (E z, z.2)
  let V : X × ℝ → Y := fun z ↦ fderiv ℝ E z (0, 1)
  let Q : X × ℝ → ℝ := fun z ↦
    fderiv ℝ A z (0, 1) / Real.sqrt z.2 - B (H z) (V z) (V z)
  have hH : Qm ℝ ∞ H z₀ := hE.prodMk contDiffAt_snd
  have hV : Qm ℝ ∞ V z₀ :=
    (hE.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hDA : Qm ℝ ∞ (fun z ↦ fderiv ℝ A z (0, 1)) z₀ :=
    (hA.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hQ : Qm ℝ ∞ Q z₀ :=
    (hDA.div (contDiffAt_snd.sqrt ht.ne') (Real.sqrt_pos.mpr ht).ne').sub
      (((hB.comp z₀ hH).clm_apply hV).clm_apply hV)
  have heq : Q =ᶠ[𝓝 z₀] R ∘ H := by
    filter_upwards [aro, continuous_snd.continuousAt (eventually_gt_nhds ht)]
      with z hz hzt
    dsimp only [Q, V, H, Function.comp_apply]
    rw [hz, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hzt).ne']
    ring
  obtain ⟨φ, hφ, hzφ, c8G, _⟩ :=
    y2q hE (by simp) aqb
  change ∀ z, φ z = H z at hφ
  have hleft : φ.symm (H z₀) = z₀ := by
    rw [← hφ z₀]
    exact φ.left_inv hzφ
  have htarget : H z₀ ∈ φ.target := by
    rw [← hφ z₀]
    exact φ.map_source hzφ
  have hinv : Qm ℝ ∞ φ.symm (H z₀) := c8G
  have hcont : Tendsto φ.symm (𝓝 (H z₀)) (𝓝 z₀) := by
    simpa only [ContinuousAt, hleft] using hinv.continuousAt
  have hQ' : Qm ℝ ∞ (Q ∘ φ.symm) (H z₀) :=
    (hleft.symm ▸ hQ).comp _ hinv
  apply hQ'.congr_of_eventuallyEq
  have heq' : ∀ᶠ w in 𝓝 (H z₀), Q (φ.symm w) = R (H (φ.symm w)) :=
    hcont heq
  filter_upwards [heq', φ.open_target.mem_nhds htarget] with w hw hwφ
  dsimp only [Function.comp_apply]
  rw [hw]
  congr 1
  exact ((hφ (φ.symm w)).symm.trans (φ.right_inv hwφ)).symm
end PoincareMT.abG
end
section
open scoped ContDiff
namespace PoincareMT.abG
variable {Y : Type*} [Qb Y] [Ja ℝ Y]
  [FiniteDimensional ℝ Y]
noncomputable def fpX (B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ) (R : Y × ℝ → ℝ)
    (a : ℝ × Y × (Y →L[ℝ] ℝ)) : ℝ × Y × (Y →L[ℝ] ℝ) :=
  (1, eXy B a,
    (fderiv ℝ (dGl B R) (a.1, a.2.1, eXy B a)).comp
      ((0 : Y →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ Y).prod (0 : Y →L[ℝ] Y))))
theorem y0L {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {R : Y × ℝ → ℝ}
    {a : ℝ × Y × (Y →L[ℝ] ℝ)}
    (hB : Qm ℝ ∞ B (a.2.1, a.1))
    (hR : Qm ℝ ∞ R (a.2.1, a.1)) (ht : 0 < a.1)
    (hi : (B (a.2.1, a.1)).IsInvertible) :
    Qm ℝ 1 (fpX B R) a := by
  have hV : Qm ℝ 1 (eXy B) a :=
    (y1d hB ht hi).of_le (by simp)
  have hL : Qm ℝ ∞ (dGl B R)
      (a.1, a.2.1, eXy B a) := qdY hB hR ht
  have hs : Qm ℝ 1
      (fun b : ℝ × Y × (Y →L[ℝ] ℝ) ↦ (b.1, b.2.1, eXy B b)) a :=
    contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk hV)
  have y3g : Qm ℝ 2 (dGl B R)
      (a.1, a.2.1, eXy B a) :=
    hL.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  exact contDiffAt_const.prodMk (hV.prodMk
    (((y3g.fderiv_right (m := 1) (by norm_num)).comp a hs).clm_comp contDiffAt_const))
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qb X] [Qe ℝ X]
  [Qb Y] [Qe ℝ Y]
theorem y2K {P : X × ℝ → Y} {x : X} {c : Y}
    (L : X →L[ℝ] Y) (hP : Qm ℝ 2 P (x, 0))
    (hzero : ∀ v : X, P (v, 0) = c)
    (htime : ∀ v : X, fderiv ℝ P (v, 0) (0, 1) = L v) (h : X) :
    Tendsto (fun s : ℝ ↦ s⁻¹ • fderiv ℝ P (x, s) (h, 0))
      (𝓝[>] (0 : ℝ)) (𝓝 (L h)) := by
  let z : X × ℝ := (x, 0)
  let et : X × ℝ := (0, 1)
  let eh : X × ℝ := (h, 0)
  have hDP : Qy ℝ (fderiv ℝ P) z :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have aZA (w : X × ℝ) : Jk (fun z ↦ fderiv ℝ P z w)
      ((fderiv ℝ (fderiv ℝ P) z).flip w) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hDP.hasFDerivAt.clm_apply (hasFDerivAt_const w z)
  have hV := (aZA et).comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : ℝ))
  have hVL : Jk (fun v : X ↦ fderiv ℝ P (v, 0) et) L x :=
    L.hasFDerivAt.congr_of_eventuallyEq (Filter.Eventually.of_forall htime)
  have kJ := congrArg (fun D : X →L[ℝ] Y ↦ D h) (hV.unique hVL)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.inl_apply] at kJ
  have hA := (aZA eh).comp_hasDerivAt (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ)))
  have hsymm := (hP.isSymmSndFDerivAt (by simp)).eq et eh
  have hA' : Qg (fun s : ℝ ↦ fderiv ℝ P (x, s) (h, 0)) (L h) 0 := by
    apply hA.congr_deriv
    exact hsymm.trans kJ
  have hA0 : fderiv ℝ P (x, 0) (h, 0) = 0 := by
    rw [gMv (hP.differentiableAt two_ne_zero) h]
    simp only [show (fun v : X ↦ P (v, 0)) = (fun _ ↦ c) from funext hzero,
      fderiv_const_apply, zero_apply]
  simpa only [zero_add, hA0, sub_zero] using hA'.tendsto_slope_zero_right
end PoincareMT.abG
end
section
open Filter
open scoped Topology
namespace PoincareMT.abG
variable {X Y : Type*} [Qb X] [Qe ℝ X]
  [Qb Y] [Qe ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem qdN
    {E : X × ℝ → Y} {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {z : X × ℝ}
    (hE : Qm ℝ 2 E z) (hB : Qy ℝ B (E z, z.2)) (h k : X) :
    Qg
      (fun t ↦ B (E (z.1, t), t)
        (fderiv ℝ E (z.1, t) (h, 0)) (fderiv ℝ E (z.1, t) (k, 0)))
      (fderiv ℝ B (E z, z.2) (fderiv ℝ E z (0, 1), 1)
          (fderiv ℝ E z (h, 0)) (fderiv ℝ E z (k, 0)) +
        B (E z, z.2) (fderiv ℝ (fderiv ℝ E) z (0, 1) (h, 0))
          (fderiv ℝ E z (k, 0)) +
        B (E z, z.2) (fderiv ℝ E z (h, 0))
          (fderiv ℝ (fderiv ℝ E) z (0, 1) (k, 0))) z.2 := by
  have hDE := (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (v : X × ℝ) : Qg
      (fun t ↦ fderiv ℝ E (z.1, t) v)
      (fderiv ℝ (fderiv ℝ E) z (0, 1) v) z.2 := by
    simpa only [map_zero, add_zero] using
      (dGk hDE).clm_apply (hasDerivAt_const z.2 v)
  have hBt : Qg (fun t ↦ B (E (z.1, t), t))
      (fderiv ℝ B (E z, z.2) (fderiv ℝ E z (0, 1), 1)) z.2 := by
    exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := Y × ℝ)
      (E := Y →L[ℝ] Y →L[ℝ] ℝ) (l := B)
      (f := fun t : ℝ ↦ (E (z.1, t), t)) z.2 hB.hasFDerivAt
      ((dGk (hE.differentiableAt two_ne_zero)).prodMk (hasDerivAt_id z.2))
  simpa only [add_apply] using (hBt.clm_apply (hD (h, 0))).clm_apply
    (hD (k, 0))
set_option backward.isDefEq.respectTransparency false in
theorem y2y
    {E : X × ℝ → Y} {B : Y × ℝ → Y →L[ℝ] Y →L[ℝ] ℝ} {l : Y → ℝ}
    {z : X × ℝ} (hE : Qm ℝ 2 E z)
    (hB : Qy ℝ B (E z, z.2)) (hl : Qm ℝ 2 l (E z))
    (h : X) (v : Y)
    (hpair : ∀ᶠ V in 𝓝 z.1,
      fderiv ℝ l (E (V, z.2)) v =
        B (E (V, z.2), z.2) (fderiv ℝ E (V, z.2) (0, 1)) v) :
    fderiv ℝ (fderiv ℝ l) (E z) (fderiv ℝ E z (h, 0)) v =
      fderiv ℝ B (E z, z.2) (fderiv ℝ E z (h, 0), 0)
          (fderiv ℝ E z (0, 1)) v +
        B (E z, z.2) (fderiv ℝ (fderiv ℝ E) z (0, 1) (h, 0)) v := by
  let i : X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X).prod 0
  have hi : Jk (fun V : X ↦ (V, z.2)) i z.1 :=
    (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hEs := (hE.differentiableAt two_ne_zero).hasFDerivAt.comp z.1 hi
  have hDE := (hE.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hDs := hDE.hasFDerivAt.comp z.1 hi
  have hlD := (hl.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hls := hlD.hasFDerivAt.comp z.1 hEs
  have hBs : Jk (fun V ↦ B (E (V, z.2), z.2))
      ((fderiv ℝ B (E z, z.2)).comp (((fderiv ℝ E z).comp i).prod 0)) z.1 := by
    exact HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := Y × ℝ)
      (G := Y →L[ℝ] Y →L[ℝ] ℝ) (g := B)
      (f := fun V : X ↦ (E (V, z.2), z.2)) z.1 hB.hasFDerivAt
      (hEs.prodMk (hasFDerivAt_const z.2 z.1))
  have hleft := hls.clm_apply (hasFDerivAt_const v z.1)
  have hright := (hBs.clm_apply (hDs.clm_apply (hasFDerivAt_const (0, 1) z.1))).clm_apply
    (hasFDerivAt_const v z.1)
  have hEq := congrArg (fun D : X →L[ℝ] ℝ ↦ D h)
    ((hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm hpair)).unique hright)
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, zero_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    map_zero, zero_add, Function.comp_def, Prod.eta, i] at hEq
  rw [← (hE.isSymmSndFDerivAt (by simp)).eq (0, 1) (h, 0)] at hEq
  simpa only [add_comm] using hEq
end PoincareMT.abG
end
section
open Filter
open scoped BigOperators Topology
namespace PoincareMT.abG
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem meR
    {J : ℝ → ℝ} {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t : ℝ}
    (hJ : J =ᶠ[𝓝 t] (fun s ↦ Real.sqrt ((A s).det)))
    (hA : Qg A B t) (hAt : A t = 1) :
    Qg J (B.trace / 2) t := by
  exact (meG hA hAt).congr_of_eventuallyEq hJ
theorem gAt
    {J : ℝ → ℝ} {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t c : ℝ}
    (hc : c ≠ 0)
    (hJ : (fun s ↦ c * J s) =ᶠ[𝓝 t] (fun s ↦ Real.sqrt ((A s).det)))
    (hA : Qg A B t) (hAt : A t = 1) :
    Qg J (J t * (B.trace / 2)) t := by
  have hnorm : c * J t = 1 := by
    simpa only [hAt, Matrix.det_one, Real.sqrt_one] using hJ.eq_of_nhds
  have h := (meR hJ hA hAt).const_mul c⁻¹
  have hfun : (fun s ↦ c⁻¹ * (c * J s)) = J := by
    funext s
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [hfun] at h
  have hvalue : c⁻¹ = J t := by
    calc
      c⁻¹ = c⁻¹ * (c * J t) := by rw [hnorm, mul_one]
      _ = J t := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simpa only [hvalue] using h
end PoincareMT.abG
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {M E : Type*} [Qd M]
  [Qb E] [Qe ℝ E]
noncomputable def ey6 (e : Qi M E) (φ : M → ℝ) : E → ℝ :=
  e.target.indicator (φ ∘ e.symm)
omit [Qe ℝ E] in
theorem qd8 (e : Qi M E) (φ : M → ℝ)
    {x : E} (hx : x ∈ e.target) :
    ey6 e φ =ᶠ[𝓝 x] φ ∘ e.symm :=
  eqOn_indicator.eventuallyEq_of_mem (e.open_target.mem_nhds hx)
omit [Qe ℝ E] in
theorem qd5 (e : Qi M E) {φ : M → ℝ}
    (hc : Qj φ) (hs : tsupport φ ⊆ e.source) :
    Qj (ey6 e φ) ∧
      tsupport (ey6 e φ) ⊆ e '' tsupport φ ∧
      tsupport (ey6 e φ) ⊆ e.target := by
  classical
  have hK : Qp (e '' tsupport φ) :=
    hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hsub : tsupport (ey6 e φ) ⊆ e '' tsupport φ := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxt : x ∈ e.target := by
      by_contra hnot
      exact hx (indicator_of_notMem hnot _)
    have hφ : φ (e.symm x) ≠ 0 := by
      simpa only [Function.mem_support, ey6, indicator_of_mem hxt,
        Function.comp_apply] using hx
    exact ⟨e.symm x, subset_tsupport φ hφ, e.right_inv hxt⟩
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub,
    hsub.trans (image_subset_iff.mpr (fun q hq ↦ e.map_source (hs hq)))⟩
theorem y3m (e : Qi M E) {φ : M → ℝ}
    (hc : Qj φ) (hs : tsupport φ ⊆ e.source) {k : ℕ∞ω}
    (hf : Qq ℝ k (φ ∘ e.symm) e.target) :
    Qw ℝ k (ey6 e φ) := by
  apply qdD e.open_target _
    (qd5 e hc hs).2.2
  intro x hx
  exact ((hf.contDiffAt (e.open_target.mem_nhds hx)).congr_of_eventuallyEq
    (qd8 e φ hx)).contDiffWithinAt
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.abG
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem j2z {f : E → ℝ} {x : E}
    (hf : Qm ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ ↦ f (x + t • v))) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  let L := fun t : ℝ ↦ x + t • v
  have hL (t : ℝ) : Qg L v t := by
    simpa only [L, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hL0 : L 0 = x := by simp [L]
  have iJ : ∀ᶠ t in 𝓝 (0 : ℝ), Qy ℝ f (L t) := by
    have he := (hf.eventually (by norm_num)).mono (fun y hy ↦ hy.differentiableAt two_ne_zero)
    have ht : Tendsto L (𝓝 0) (𝓝 x) := by
      simpa only [hL0] using (hL 0).continuousAt.tendsto
    exact ht he
  have hderiv : deriv (fun t ↦ f (L t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t ↦ fderiv ℝ f (L t) v) := by
    filter_upwards [iJ] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hL t)).deriv
  rw [hderiv.deriv_eq]
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD' : DifferentiableAt ℝ (fderiv ℝ f) (L 0) := by rwa [hL0]
  have hd := (hD'.hasFDerivAt.comp_hasDerivAt 0 (hL 0)).clm_apply (hasDerivAt_const 0 v)
  simpa only [hL0, map_zero, add_zero, Function.comp_def] using hd.deriv
theorem y1m {f : E → ℝ} {x : E}
    (hf : Qm ℝ 2 f x) (hmin : IsLocalMin f x) (v : E) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x v v := by
  let L := fun t : ℝ ↦ x + t • v
  have hL : ContinuousAt L 0 := by dsimp [L]; fun_prop
  have hzero : L 0 = x := by simp [L]
  have hmin' : IsLocalMin f (L 0) := by rwa [hzero]
  have hcont : Jb (fun t ↦ f (L t)) 0 := by
    have hf' : ContinuousAt f (L 0) := by simpa only [hzero] using hf.continuousAt
    exact hf'.comp hL
  by_contra! hneg
  rw [← j2z hf v] at hneg
  exact qdg rfl (Filter.Eventually.of_forall (fun _ ↦ le_rfl))
    hcont hneg (hmin'.comp_continuous hL)
end PoincareMT.abG
end
section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.abG
variable {X ι : Type*} [MetricSpace X]
theorem y3G {γ : ι → ℝ → X} {S : ι → ℝ} {B K : ℝ}
    (hS : ∀ i, 0 ≤ S i) (hK : 0 ≤ K)
    (hmod : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ S i →
      dist (γ i a) (γ i b) ≤ Real.sqrt (K * (b - a))) :
    Equicontinuous (fun i (t : Icc (0 : ℝ) B) ↦ γ i (min (t : ℝ) (S i))) := by
  have hlim : Tendsto (fun r : ℝ ↦ Real.sqrt (K * r)) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ K * r) (𝓝 0) (𝓝 (K * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    simpa only [mul_zero, Real.sqrt_zero] using ht.sqrt
  apply Metric.equicontinuous_of_continuity_modulus _ hlim
  intro s t i
  have aj4 (a b : Icc (0 : ℝ) B) (hab : (a : ℝ) ≤ b) :
      dist (γ i (min (a : ℝ) (S i))) (γ i (min (b : ℝ) (S i))) ≤
        Real.sqrt (K * dist a b) := by
    have hab' : min (a : ℝ) (S i) ≤ min (b : ℝ) (S i) := min_le_min_right _ hab
    apply (hmod i _ _ (le_min a.property.1 (hS i)) hab' (min_le_right _ _)).trans
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hK
    have aKo := (LipschitzWith.id.min_const (S i)).dist_le_mul (a : ℝ) (b : ℝ)
    simpa only [id_eq, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hab'), NNReal.coe_one, one_mul, neg_sub] using aKo
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact aj4 s t hst
  · simpa only [dist_comm] using aj4 t s hts
theorem y3H [Je X] [Jr X]
    {γ : ι → ℝ → X} {S : ι → ℝ} {B K : ℝ} (hB : 0 ≤ B)
    (hS : ∀ i, 0 ≤ S i) (hSB : ∀ i, S i ≤ B) (hK : 0 ≤ K)
    (hmod : ∀ i a b, 0 ≤ a → a ≤ b → b ≤ S i →
      dist (γ i a) (γ i b) ≤ Real.sqrt (K * (b - a)))
    (p : X) (axB : ∀ i, γ i 0 = p) :
    ∃ C : Set X, Qp C ∧ ∀ i, γ i (S i) ∈ C := by
  let : PreconnectedSpace (Icc (0 : ℝ) B) := Subtype.preconnectedSpace isPreconnected_Icc
  have hf := y3G (B := B) hS hK hmod
  obtain ⟨C, hC, hrange⟩ := y3I
    hf (⟨0, le_rfl, hB⟩ : Icc (0 : ℝ) B) p (by
      intro i
      simpa only [min_eq_left (hS i)] using axB i)
  refine ⟨C, hC, fun i ↦ ?_⟩
  simpa only [min_self] using hrange i ⟨S i, hS i, hSB i⟩
end PoincareMT.abG
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.abG
theorem j2A {B : ℝ → ℝ} {c : ℝ}
    (hB : Qm ℝ 2 B c) (u v ε : ℝ) :
    deriv (deriv (fun t ↦ B t - (u + v * t + ε * t ^ 2))) c =
      deriv (deriv B) c - 2 * ε := by
  let P := fun t : ℝ ↦ u + v * t + ε * t ^ 2
  have hP (t : ℝ) : Qg P (v + 2 * ε * t) t := by
    dsimp only [P]
    have hd := ((hasDerivAt_const t u).add ((hasDerivAt_id t).const_mul v)).add
      ((hasDerivAt_pow 2 t).const_mul ε)
    apply hd.congr_deriv
    simp only [mul_one, zero_add, Nat.cast_ofNat]
    ring
  have hdP : deriv P = fun t ↦ v + 2 * ε * t := funext (fun t ↦ (hP t).deriv)
  have y00 : deriv (deriv P) c = 2 * ε := by
    rw [hdP]
    simpa only [id_eq, mul_one] using
      (((hasDerivAt_id c).const_mul (2 * ε)).const_add v).deriv
  have h := iteratedDeriv_sub hB (show ContDiffAt ℝ 2 P c by dsimp [P]; fun_prop)
  have h' : deriv (deriv (B - P)) c = deriv (deriv B) c - 2 * ε := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero, y00] using h
  exact h'
theorem y0W {f : ℝ → ℝ}
    (hf : Qf f (Icc 0 1))
    (axW : ∀ c ∈ Ioo 0 1, ∃ B : ℝ → ℝ,
      B c = f c ∧ (∀ᶠ t in 𝓝 c, f t ≤ B t) ∧
        Qm ℝ 2 B c ∧ deriv (deriv B) c ≤ 0)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    (1 - x) * f 0 + x * f 1 ≤ f x := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let P := fun t : ℝ ↦ f 0 + (f 1 - f 0 - ε) * t + ε * t ^ 2
  let h := fun t ↦ f t - P t
  have hcont : Qf h (Icc 0 1) :=
    hf.sub (show Continuous P by dsimp [P]; fun_prop).continuousOn
  have hstrict (c : ℝ) (hc : c ∈ Ioo 0 1) :
      ∃ B : ℝ → ℝ, B c = h c ∧ (∀ᶠ t in 𝓝 c, h t ≤ B t) ∧
        Jb B c ∧ deriv (deriv B) c < 0 := by
    obtain ⟨B, hBc, j4, hB, kJ⟩ := axW c hc
    refine ⟨fun t ↦ B t - P t, ?_, ?_, ?_, ?_⟩
    · simp only [hBc, h]
    · exact j4.mono (fun t ht ↦ sub_le_sub_right ht (P t))
    · exact hB.continuousAt.sub (by dsimp [P]; fun_prop)
    · rw [j2A hB]
      linarith only [kJ, hε]
  have hbound := y01 (by norm_num : (0 : ℝ) < 1)
    hcont hstrict hx
  have h0 : h 0 = 0 := by dsimp [h, P]; ring
  have h1 : h 1 = 0 := by dsimp [h, P]; ring
  rw [h0, h1, min_self] at hbound
  have baf : x * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
  have hεbound := mul_le_mul_of_nonneg_left baf hε.le
  dsimp only [h, P] at hbound
  nlinarith only [hbound, hεbound]
end PoincareMT.abG
end
section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
noncomputable def axQ (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  (g.inner (f x)).bilinearComp (mfderiv (𝓡 n) (𝓡 n) f x)
    (mfderiv (𝓡 n) (𝓡 n) f x)
set_option backward.isDefEq.respectTransparency false in
theorem iCY
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x) (v : Qa ℝ (Fin n)) :
    Jb (fun y ↦ (⟨f y, mfderiv (𝓡 n) (𝓡 n) f y v⟩ :
      Jj (𝓡 n) M)) x := by
  have hD := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have adi : Qv
      (fun y : Qa ℝ (Fin n) ↦
        (⟨y, v⟩ : Jj (𝓡 n) (Qa ℝ (Fin n)))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact hD.clm_apply_of_inCoordinates adi.continuousAt hf.continuousAt
set_option backward.isDefEq.respectTransparency false in
theorem fVK (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x) :
    Jb (axQ g f) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_clm_apply.mpr
  intro w
  exact (iCY hf v).inner_bundle
    (iCY hf w)
set_option backward.isDefEq.respectTransparency false in
theorem meM (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x)
    (hD : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) / r ≤
          g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ∧
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ≤
          r * g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) (f x) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap hD)
  have hcenter : ∀ v, axQ g f x v v = ‖L v‖ ^ 2 := by
    intro v
    exact real_inner_self_eq_norm_sq (L v)
  have h := meN
    (fVK g hf) L hcenter hr
  filter_upwards [h] with y hy
  intro v
  have hnorm : ‖L v‖ =
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) :=
    norm_eq_sqrt_real_inner (L v)
  have hvalue : Real.sqrt (axQ g f y v v) =
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) := rfl
  simpa only [hnorm, hvalue] using hy v
end PoincareMT.abG
end
section
open Set
open scoped ContDiff Topology
namespace PoincareMT.abG
variable {E : Type*} [Qb E] [Qe ℝ E] [Je E]
noncomputable def bko (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (ρ f : E → ℝ) (x : E) : E :=
  ρ x • (B x).inverse (fderiv ℝ f x)
theorem mjL
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ f : E → ℝ} {x : E}
    (hB : Qm ℝ 1 B x) (hρ : Qm ℝ 1 ρ x)
    (hf : Qm ℝ 2 f x) (hi : (B x).IsInvertible) :
    Qm ℝ 1 (bko B ρ f) x :=
  hρ.smul (j2D hB hf hi)
omit [Je E] in
theorem gMw
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (ρ f : E → ℝ) :
    tsupport (bko B ρ f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  by_contra hnot
  apply hx
  simp only [bko, fderiv_of_notMem_tsupport ℝ hnot, map_zero, smul_zero]
theorem qdC
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {ρ f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hB : Qq ℝ 1 B U) (hρ : Qq ℝ 1 ρ U)
    (hf : Qq ℝ 2 f U) (hi : ∀ x ∈ U, (B x).IsInvertible)
    (hs : tsupport f ⊆ U) :
    Qw ℝ 1 (bko B ρ f) := by
  apply qdD hU _
    ((gMw B ρ f).trans hs)
  intro x hx
  exact (mjL (hB.contDiffAt (hU.mem_nhds hx))
    (hρ.contDiffAt (hU.mem_nhds hx)) (hf.contDiffAt (hU.mem_nhds hx))
    (hi x hx)).contDiffWithinAt
omit [Je E] in
theorem y1Q
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (ρ : E → ℝ) {f : E → ℝ}
    (hf : Qj f) : Qj (bko B ρ f) :=
  hf.of_isClosed_subset (isClosed_tsupport _) (gMw B ρ f)
end PoincareMT.abG
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
theorem zf2
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
    {F : ℝ × M → ℝ} {σ : M → ℝ} {I : Set ℝ} {V : Set M}
    (hI : IsOpen I) (hV : IsOpen V)
    (hF : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (I ×ˢ V))
    (hroot : ∀ y ∈ V, σ y ∈ I ∧ F (σ y, y) = 0)
    (hunique : ∀ y ∈ V, ∀ s ∈ I, F (s, y) = 0 → s = σ y)
    {y : M} (hy : y ∈ V) {v : ℝ} (hv : v ≠ 0)
    (hder : Qg (fun s ↦ F (s, y)) v (σ y)) :
    Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ y := by
  let e := extChartAt (𝓡 n) y
  have he := (contMDiffWithinAt_extChartAt_symm_target (n := ∞) y
    (mem_extChartAt_target y)).contMDiffAt
      (extChartAt_target_mem_nhds' (I := 𝓡 n) (mem_extChartAt_target y))
  let G : Qa ℝ (Fin n) × ℝ → ℝ := fun q ↦ F (q.2, e.symm q.1)
  let q₀ : Qa ℝ (Fin n) × ℝ := (e y, σ y)
  have hG : Qm ℝ ∞ G q₀ := by
    have he' : Qs 𝓘(ℝ, Qa ℝ (Fin n) × ℝ) (𝓡 n) ∞
        (fun q ↦ e.symm q.1) q₀ := he.comp q₀ contDiffAt_fst.contMDiffAt
    have hpair : Qs 𝓘(ℝ, Qa ℝ (Fin n) × ℝ)
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ (fun q ↦ (q.2, e.symm q.1)) q₀ :=
      contDiffAt_snd.contMDiffAt.prodMk he'
    have hF' := hF.contMDiffAt ((hI.prod hV).mem_nhds
      (show (σ y, y) ∈ I ×ˢ V from ⟨(hroot y hy).1, hy⟩))
    have aap : (q₀.2, e.symm q₀.1) = (σ y, y) := by
      simp only [q₀, e.left_inv (mem_extChartAt_source y)]
    rw [← aap] at hF'
    exact (hF'.comp q₀ hpair).contDiffAt
  have djs : Qg (fun s ↦ G (q₀.1, s)) v (σ y) := by
    simpa only [G, q₀, e.left_inv (mem_extChartAt_source y)] using hder
  have hpart : (fderiv ℝ G q₀).comp
      (ContinuousLinearMap.inr ℝ (Qa ℝ (Fin n)) ℝ) =
      v • (ContinuousLinearMap.id ℝ ℝ) := by
    have hd := (hG.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hd.comp (σ y)
      ((hasFDerivAt_const q₀.1 (σ y)).prodMk (hasFDerivAt_id (σ y)))
    have heq := hcomp.unique djs.hasFDerivAt
    apply ContinuousLinearMap.ext
    intro z
    have hz := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L z) heq
    change fderiv ℝ G q₀ (0, z) = z * v at hz
    change fderiv ℝ G q₀ (0, z) = v * z
    simpa only [mul_comm] using hz
  have hinv : ((fderiv ℝ G q₀).comp
      (ContinuousLinearMap.inr ℝ (Qa ℝ (Fin n)) ℝ)).IsInvertible := by
    rw [hpart]
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ v hv).toContinuousLinearEquiv, ?_⟩
    apply ContinuousLinearMap.ext
    intro z
    rfl
  let ψ := hG.implicitFunction (by simp) hinv
  have hψ : ContDiffAt ℝ ∞ ψ (e y) := hG.contDiffAt_implicitFunction (by simp) hinv
  have aV4 : ψ (e y) = σ y := hG.implicitFunction_apply_self (by simp) hinv
  have hψeq : ∀ᶠ z in 𝓝 (e y), G (z, ψ z) = G q₀ :=
    hG.eventually_apply_implicitFunction (by simp) hinv
  have hψI : ∀ᶠ z in 𝓝 (e y), ψ z ∈ I := by
    apply hψ.continuousAt.preimage_mem_nhds
    rw [aV4]
    exact hI.mem_nhds (hroot y hy).1
  have fCe : Qs (𝓡 n) (𝓡 n) ∞ e y := contMDiffAt_extChartAt
  have hcomp : Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z ↦ ψ (e z)) y :=
    hψ.contMDiffAt.comp y fCe
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [fCe.continuousAt hψeq, fCe.continuousAt hψI,
    hV.mem_nhds hy, extChartAt_source_mem_nhds' (I := 𝓡 n) (mem_extChartAt_source y)]
    with z heq hIz hz kFx
  apply (hunique z hz (ψ (e z)) hIz ?_).symm
  have wL : e.symm (e z) = z := e.left_inv kFx
  change F (ψ (e z), z) = 0
  conv_lhs => arg 1; arg 2; rw [← wL]
  change G (e z, ψ (e z)) = 0
  rw [heq]
  simpa only [G, q₀, e.left_inv (mem_extChartAt_source y)] using (hroot y hy).2
theorem zf3
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
    {F : ℝ × M → ℝ} {σ : M → ℝ} {I : Set ℝ} {V : Set M}
    (hI : IsOpen I) (hV : IsOpen V)
    (hF : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (I ×ˢ V))
    (hroot : ∀ y ∈ V, σ y ∈ I ∧ F (σ y, y) = 0)
    (hinj : ∀ y ∈ V, InjOn (fun s ↦ F (s, y)) I)
    {y : M} (hy : y ∈ V) {v : ℝ} (hv : v ≠ 0)
    (hder : Qg (fun s ↦ F (s, y)) v (σ y)) :
    Qs (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ y := by
  apply zf2 hI hV hF hroot ?_ hy hv hder
  intro z hz s hs hzero
  exact hinj z hz hs (hroot z hz).1 (hzero.trans (hroot z hz).2.symm)
end Poincare.Manifold
end
end
section
set_option autoImplicit true
noncomputable section
open Set Filter
open scoped Topology
namespace Poincare.bY.Splitting
variable {E : Type*} [Qb E] [Ja ℝ E]
  [FiniteDimensional ℝ E]
lemma vNf
    {X : Type*} [Qd X] {A : X → E →L[ℝ] E} {S : Set X} {p : X}
    (hA : Jn A S p) (hsym : (A p).toLinearMap.IsSymmetric) :
    ∀ᶠ q in 𝓝[S] p, Module.finrank ℝ (A q).ker ≤ Module.finrank ℝ (A p).ker := by
  let K := (A p).ker
  have hB : (A p + K.starProjection).IsInvertible :=
    lyc (A p) hsym
  have iJ : ∀ᶠ q in 𝓝[S] p, IsUnit (A q + K.starProjection) :=
    (hA.add_const K.starProjection).eventually
      (Units.isOpen.mem_nhds (ContinuousLinearMap.isUnit_iff_bijective.mpr hB.bijective))
  filter_upwards [iJ] with q hq
  let L : (A q).ker →ₗ[ℝ] K :=
    K.orthogonalProjectionOnto.toLinearMap.comp (A q).ker.subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro v w hvw
  apply Subtype.ext
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hq).1
  change A q v + K.starProjection v = A q w + K.starProjection w
  rw [show A q v = 0 from v.property, show A q w = 0 from w.property, zero_add, zero_add]
  exact congrArg Subtype.val hvw
theorem vNg
    {A D : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : ∀ t ∈ Icc a b, HasDerivWithinAt A (D t) (Icc a b) t)
    (hsym : ∀ t ∈ Icc a b, (A t).toLinearMap.IsSymmetric)
    (hdim : AntitoneOn (fun t => Module.finrank ℝ (A t).ker) (Icc a b))
    (aT9 : ∀ t ∈ Icc a b, ∀ v, A t v = 0 → D t v = 0) :
    AntitoneOn (fun t => (A t).ker) (Icc a b) := by
  have hlocal (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ r > 0, ∀ s ∈ Icc a t, t - r < s → (A s).ker = (A t).ker := by
    have iJ := vNf (hA t ht).continuousWithinAt (hsym t ht)
    obtain ⟨r, hr, hrad⟩ := Metric.mem_nhdsWithin_iff.mp iJ
    refine ⟨r, hr, ?_⟩
    intro s hs hst
    by_cases heq : s = t
    · simp [heq]
    have hlt : s < t := lt_of_le_of_ne hs.2 heq
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    apply vLU (k := Module.finrank ℝ (A t).ker)
      (convex_Icc s t) (uniqueDiffOn_Icc hlt)
      (fun q hq => (hA q (hsub hq)).mono hsub)
      (fun q hq => hsym q (hsub hq)) _ (fun q hq => aT9 q (hsub hq))
      (left_mem_Icc.mpr hs.2) (right_mem_Icc.mpr hs.2)
    intro q hq
    apply le_antisymm
    · apply hrad
      refine ⟨?_, hsub hq⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq.2)]
      linarith [hq.1]
    · exact hdim (hsub hq) ht hq.2
  intro s hs t ht hst v hv
  let S := {q : ℝ | A q v = 0}
  have hcont : Qf (fun q => A q v) (Icc s t) :=
    fun q hq => ((hA q (Icc_subset_Icc hs.1 ht.2 hq)).continuousWithinAt.clm_apply
      continuousWithinAt_const).mono (Icc_subset_Icc hs.1 ht.2)
  have hclosed : IsClosed (S ∩ Icc s t) := by
    obtain ⟨C, hC, heq⟩ := continuousOn_iff_isClosed.mp hcont {0} isClosed_singleton
    change IsClosed (((fun q => A q v) ⁻¹' {0}) ∩ Icc s t)
    rw [heq]
    exact hC.inter isClosed_Icc
  apply hclosed.mem_of_ge_of_forall_exists_lt hv hst
  intro q hq
  obtain ⟨r, hr, hrad⟩ := hlocal q ⟨hs.1.trans hq.2.1.le, hq.2.2.trans ht.2⟩
  obtain ⟨z, hz₁, hz₂⟩ := exists_between (max_lt hq.2.1 (sub_lt_self q hr))
  refine ⟨z, ?_, le_of_lt ((le_max_left s (q - r)).trans_lt hz₁), hz₂⟩
  change v ∈ (A z).ker
  rw [hrad z ⟨hs.1.trans (le_max_left s (q - r) |>.trans hz₁.le), hz₂.le⟩
    ((le_max_right s (q - r)).trans_lt hz₁)]
  exact hq.1
end Poincare.bY.Splitting
end
end
section
set_option autoImplicit true
noncomputable section
open scoped InnerProductSpace ContDiff
namespace PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
variable {E : Type*} [Qb E] [Ja ℝ E]
def gAM (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x velocity : E) : ℝ :=
  Real.exp (-C * (t - a)) *
    (-C * expNegInvGlue (bAH rho (gamma t) x) +
      doJ (bAH rho (gamma t) x) * (2 * ⟪x - gamma t, velocity⟫_ℝ))
def gAN (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x u : E) : ℝ :=
  Real.exp (-C * (t - a)) *
    (doJ (bAH rho (gamma t) x) * (-2 * ⟪x - gamma t, u⟫_ℝ))
def ij2 (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x u w : E) : ℝ :=
  Real.exp (-C * (t - a)) *
    (4 * euu (bAH rho (gamma t) x) *
        ⟪x - gamma t, u⟫_ℝ * ⟪x - gamma t, w⟫_ℝ -
      2 * doJ (bAH rho (gamma t) x) * ⟪w, u⟫_ℝ)
theorem vML (rho : ℝ) {gamma : ℝ → E}
    {t : ℝ} {velocity : E} (hg : Qg gamma velocity t) (x : E) :
    Qg (fun s => bAH rho (gamma s) x)
      (2 * ⟪x - gamma t, velocity⟫_ℝ) t := by
  have h := (hasDerivAt_const t (rho ^ 2)).sub
    (((hasDerivAt_const t x).sub hg).norm_sq)
  simpa [bAH] using! h
theorem vL1 (rho C a : ℝ) {gamma : ℝ → E}
    {t : ℝ} {velocity : E} (hg : Qg gamma velocity t) (x : E) :
    Qg (fun s => cgO rho C a gamma s x)
      (gAM rho C a gamma t x velocity) t := by
  have he : Qg (fun s : ℝ => Real.exp (-C * (s - a)))
      (-C * Real.exp (-C * (t - a))) t := by
    simpa [mul_comm] using! (((hasDerivAt_id t).sub_const a).const_mul (-C)).exp
  have hp := (o3a (bAH rho (gamma t) x)).comp t
    (vML rho hg x)
  convert! he.mul hp using 1
  dsimp [gAM]
  ring
theorem vMM (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ)
    {eta : ℝ → E} {r : ℝ} {u : E} (he : Qg eta u r) :
    Qg (fun s => cgO rho C a gamma t (eta s))
      (gAN rho C a gamma t (eta r) u) r := by
  have hq : Qg (fun s => bAH rho (gamma t) (eta s))
      (-2 * ⟪eta r - gamma t, u⟫_ℝ) r := by
    simpa [bAH] using! (hasDerivAt_const r (rho ^ 2)).sub
      ((he.sub_const (gamma t)).norm_sq)
  have hp := (o3a (bAH rho (gamma t) (eta r))).comp r hq
  exact hp.const_mul (Real.exp (-C * (t - a)))
theorem vMN (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ)
    (u : E) {eta : ℝ → E} {r : ℝ} {w : E} (he : Qg eta w r) :
    Qg (fun s => gAN rho C a gamma t (eta s) u)
      (ij2 rho C a gamma t (eta r) u w) r := by
  have hq : Qg (fun s => bAH rho (gamma t) (eta s))
      (-2 * ⟪eta r - gamma t, w⟫_ℝ) r := by
    simpa [bAH] using! (hasDerivAt_const r (rho ^ 2)).sub
      ((he.sub_const (gamma t)).norm_sq)
  have hp := (vMJ (bAH rho (gamma t) (eta r))).comp r hq
  have hi := ((he.sub_const (gamma t)).inner ℝ (hasDerivAt_const r u)).const_mul (-2)
  convert! (hp.mul hi).const_mul (Real.exp (-C * (t - a))) using 1
  simp only [ij2, inner_zero_right, Function.comp_apply, zero_add]
  ring
theorem lyi (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x u : E) :
    fderiv ℝ (cgO rho C a gamma t) x u = gAN rho C a gamma t x u := by
  have hl : Qg (fun s : ℝ => x + s • u) u 0 := by
    simpa only [Pi.add_apply, id_eq, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
  have adD := (jGI rho C a gamma t).differentiable
    (by simp) |>.differentiableAt (x := x) |>.hasFDerivAt
  have bzH := adD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have lyp := vMM rho C a gamma t hl
  simpa using bzH.unique lyp
theorem vMO (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (u : E) :
    Qw ℝ ∞ (fun x => gAN rho C a gamma t x u) := by
  have heq : (fun x => gAN rho C a gamma t x u) =
      fun x => fderiv ℝ (cgO rho C a gamma t) x u := by
    funext x
    exact (lyi rho C a gamma t x u).symm
  rw [heq]
  exact ((jGI rho C a gamma t).fderiv_right
    (by simp)).clm_apply contDiff_const
theorem vL3 (rho C a : ℝ) (gamma : ℝ → E) (t : ℝ) (x u w : E) :
    fderiv ℝ (fun y => fderiv ℝ (cgO rho C a gamma t) y u) x w =
      ij2 rho C a gamma t x u w := by
  simp_rw [lyi]
  have hl : Qg (fun s : ℝ => x + s • w) w 0 := by
    simpa only [Pi.add_apply, id_eq, zero_add, one_smul] using!
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
  have adD := (vMO rho C a gamma t u).differentiable
    (by simp) |>.differentiableAt (x := x) |>.hasFDerivAt
  have bzH := adD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  have lyp := vMN rho C a gamma t u hl
  simpa using bzH.unique lyp
end PoincareMT.bY.Splitting.MaximumPrinciple.Barrier
end
end
section
set_option autoImplicit true
noncomputable section
open Set Metric
open scoped ContDiff
namespace PoincareMT.bY.Splitting.MaximumPrinciple.gAO
def c1A (a b : ℝ) (n k : ℕ) : ℝ := a + (k : ℝ) / n * (b - a)
theorem vMr (a b : ℝ) (n : ℕ) : c1A a b n 0 = a := by
  simp [c1A]
theorem vMv (a b : ℝ) {n : ℕ} (hn : 0 < n) : c1A a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [c1A, hn']
theorem vMP (a b : ℝ) (n k : ℕ) :
    c1A a b n (k + 1) - c1A a b n k = (b - a) / n := by
  simp only [c1A, Nat.cast_add, Nat.cast_one]
  ring
theorem vMQ {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    c1A a b n k < c1A a b n (k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := div_pos (sub_pos.mpr hab) hn'
  rw [← vMP a b n k] at h
  exact sub_pos.mp h
theorem o28 {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n)
    {k : ℕ} (hk : k ≤ n) : c1A a b n k ∈ Icc a b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hratio : (k : ℝ) / n ≤ 1 := (div_le_one hn').mpr hk'
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
  dsimp [c1A]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hnonneg (sub_nonneg.mpr hab.le))
  · nlinarith [mul_le_mul_of_nonneg_right hratio (sub_nonneg.mpr hab.le)]
variable {E H M : Type*} [Qb E] [Qe ℝ E]
  [Qd H] {I : Jc ℝ E H}
  [Qd M] [Qh H M]
def d9q (x y : E) (a b t : ℝ) : E :=
  x + ((t - a) / (b - a)) • (y - x)
theorem vMR (x y : E) (a b : ℝ) :
    Qw ℝ ∞ (d9q x y a b) :=
  contDiff_const.add (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
theorem vMS (x y : E) (a b t : ℝ) :
    Qg (d9q x y a b) ((b - a)⁻¹ • (y - x)) t := by
  change Qg (fun s : ℝ => x + ((s - a) / (b - a)) • (y - x)) _ t
  simpa only [one_div, sub_zero, id_eq] using
    ((((hasDerivAt_id t).sub_const a).div_const (b - a)).smul_const (y - x)).const_add x
theorem vMT (x y : E) (a b t : ℝ) :
    ‖deriv (d9q x y a b) t‖ ≤ ‖(b - a)⁻¹ • (y - x)‖ := by
  rw [(vMS x y a b t).deriv]
theorem vMU (x y : E) (a b : ℝ) :
    d9q x y a b a = x := by simp [d9q]
theorem vMV (x y : E) {a b : ℝ} (hab : a < b) :
    d9q x y a b b = y := by
  simp [d9q, ne_of_gt (sub_pos.mpr hab)]
theorem vMW {x y c : E} {r a b t : ℝ}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) (hab : a < b) (ht : t ∈ Icc a b) :
    d9q x y a b t ∈ ball c r := by
  have hd := sub_pos.mpr hab
  have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hd).mpr (by linarith [ht.2])
  have h := convex_ball c r hx hy (sub_nonneg.mpr h1) h0
    (show 1 - (t - a) / (b - a) + (t - a) / (b - a) = 1 by ring)
  convert h using 1
  dsimp [d9q]
  module
namespace d9r
theorem vMX {U : Set M} (B : d9r I U) {p q : M}
    (hp : p ∈ B.core) (hq : q ∈ B.core) {a b : ℝ} (hab : a < b) :
    ∀ t ∈ Icc a b, ∃ x ∈ interior B.domain,
      extChartAt I B.center x =
        d9q (extChartAt I B.center p) (extChartAt I B.center q) a b t := by
  intro t ht
  have acW := vMW hp.2 hq.2 hab ht
  refine ⟨(extChartAt I B.center).symm _,
    B.lyl (B.vMY acW), ?_⟩
  exact (extChartAt I B.center).right_inv (B.jGK (ball_subset_closedBall acW))
end d9r
namespace Subdivision
variable {U : Set M} {p q : M} {γ : Path p q} (S : Subdivision (I := I) (U := U) γ)
theorem left_mem (i : Fin S.count) : γ (S.cut i) ∈ (S.ball i).core :=
  S.subordinate i _ ⟨le_rfl, S.o3b (Nat.le_succ _)⟩
theorem right_mem (i : Fin S.count) : γ (S.cut (i + 1)) ∈ (S.ball i).core :=
  S.subordinate i _ ⟨S.o3b (Nat.le_succ _), le_rfl⟩
theorem vMs {a b : ℝ} (hab : a < b) (i : Fin S.count) :
    let l := c1A a b S.count i
    let r := c1A a b S.count (i + 1)
    ∃ c : ℝ → E, l < r ∧ Qw ℝ ∞ c ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv c t‖ ≤ C) ∧
      c l = extChartAt I (S.ball i).center (γ (S.cut i)) ∧
      c r = extChartAt I (S.ball i).center (γ (S.cut (i + 1))) ∧
      ∀ t ∈ Icc l r, ∃ x ∈ interior (S.ball i).domain,
        extChartAt I (S.ball i).center x = c t := by
  dsimp only
  have hlt := vMQ hab S.count_pos (i : ℕ)
  refine ⟨d9q _ _ _ _, hlt, vMR _ _ _ _,
    ⟨_, norm_nonneg _, vMT _ _ _ _⟩,
    vMU _ _ _ _, vMV _ _ hlt, ?_⟩
  exact (S.ball i).vMX (S.left_mem i) (S.right_mem i) hlt
end Subdivision
end PoincareMT.bY.Splitting.MaximumPrinciple.gAO
end
end
section
set_option autoImplicit true
noncomputable section
open Set Metric Filter
open scoped ContDiff Manifold Topology
namespace PoincareMT.bY.Splitting.MaximumPrinciple.gAO
variable {E H M : Type*}
  [Qb E] [Qe ℝ E]
  [Qd H] {I : Jc ℝ E H}
  [Qd M] [Qh H M] [I.Boundaryless]
theorem vMn {D : Set M} (α : M)
    (lC : D ⊆ (chartAt H α).source) {v : M → ℝ}
    (hv : Qf v D) {p : M} (hp : p ∈ interior D) (hpos : 0 < v p) :
    ∃ ε rho : ℝ, 0 < ε ∧ 0 < rho ∧
      ∀ x ∈ D, ‖extChartAt I α x - extChartAt I α p‖ < rho → ε ≤ v x := by
  have hps : p ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source] using lC (interior_subset hp)
  have hpt := (extChartAt I α).map_source hps
  have hvc : Jb v p :=
    (hv p (interior_subset hp)).continuousAt (mem_interior_iff_mem_nhds.mp hp)
  have hsymm : Jb (extChartAt I α).symm (extChartAt I α p) :=
    ((continuousOn_extChartAt_symm α) _ hpt).continuousAt
      (extChartAt_target_mem_nhds' hpt)
  have hc : Jb (v ∘ (extChartAt I α).symm) (extChartAt I α p) := by
    have hv' : Jb v ((extChartAt I α).symm (extChartAt I α p)) := by
      simpa only [(extChartAt I α).left_inv hps] using hvc
    exact hv'.comp hsymm
  have hev : ∀ᶠ y in 𝓝 (extChartAt I α p), v p / 2 < v ((extChartAt I α).symm y) :=
    hc.eventually (lt_mem_nhds (by
      simpa only [Function.comp_apply, (extChartAt I α).left_inv hps] using
        (show v p / 2 < v p by linarith)))
  obtain ⟨rho, jD, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨v p / 2, rho, half_pos hpos, jD, ?_⟩
  intro x hx hdist
  have hxs : x ∈ (extChartAt I α).source := by
    simpa only [extChartAt_source] using lC hx
  have h := hball (show dist (extChartAt I α x) (extChartAt I α p) < rho by
    simpa only [dist_eq_norm] using hdist)
  simpa only [(extChartAt I α).left_inv hxs] using h.le
omit [I.Boundaryless] in
theorem vMo {D : Set M} (hD : Qp D) (α : M)
    (lC : D ⊆ (chartAt H α).source) {a b : ℝ}
    {gamma : ℝ → E} (hg : Qv gamma)
    (abf : ∀ t ∈ Icc a b, ∃ x ∈ interior D, extChartAt I α x = gamma t) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ x ∈ D, x ∉ interior D → ∀ t ∈ Icc a b,
      rho ≤ ‖extChartAt I α x - gamma t‖ := by
  let S := (D \ interior D) ×ˢ Icc a b
  let F := fun z : M × ℝ => ‖extChartAt I α z.1 - gamma z.2‖
  have hS : Qp S := (hD.diff isOpen_interior).prod isCompact_Icc
  have hFc : Qf F S := by
    apply ContinuousOn.norm
    apply ContinuousOn.sub
    · exact (continuousOn_extChartAt α).comp continuous_fst.continuousOn
        (fun z hz => by simpa only [extChartAt_source] using lC hz.1.1)
    · exact (hg.comp continuous_snd).continuousOn
  obtain ⟨rho, jD, hbound⟩ := hS.exists_forall_le' hFc (a := 0) (by
    intro z hz
    apply norm_pos_iff.mpr
    intro heq
    obtain ⟨x, hx, hxt⟩ := abf z.2 hz.2
    have eRd : z.1 ∈ (extChartAt I α).source := by
      simpa only [extChartAt_source] using lC hz.1.1
    have d9t : x ∈ (extChartAt I α).source := by
      simpa only [extChartAt_source] using lC (interior_subset hx)
    have cye : z.1 = x := (extChartAt I α).injOn eRd d9t
      ((sub_eq_zero.mp heq).trans hxt.symm)
    exact hz.1.2 (cye ▸ hx))
  exact ⟨rho, jD, fun x hx hn t ht => hbound (x, t) ⟨⟨hx, hn⟩, ht⟩⟩
end PoincareMT.bY.Splitting.MaximumPrinciple.gAO
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xL8
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (gamma : ℝ → M)
    (kN : Qr (𝓘(ℝ, ℝ)) (𝓡 n) ∞ gamma (Ioo (-epsilon) (1 + epsilon))) :
    ∃ beta : ℝ → M, Qx (𝓘(ℝ, ℝ)) (𝓡 n) ∞ beta ∧
      ∀ s ∈ Icc (0 : ℝ) 1, beta =ᶠ[𝓝 s] gamma := by
  let oF : Jg (1 / 2 : ℝ) :=
    ⟨1 / 2 + epsilon / 2, 1 / 2 + epsilon, by positivity, by linarith⟩
  let kappa (s : ℝ) := oF s * s + (1 - oF s) / 2
  have aaS : Qw ℝ ∞ kappa :=
    (oF.contDiff.mul contDiff_id).add ((contDiff_const.sub oF.contDiff).div_const 2)
  have az2 (s : ℝ) : kappa s ∈ Ioo (-epsilon) (1 + epsilon) := by
    by_cases alb : oF s = 0
    · simp only [kappa, alb, zero_mul, sub_zero, zero_add]
      constructor <;> linarith
    · have dzG : s ∈ Metric.ball (1 / 2 : ℝ) oF.rOut := by
        rw [← oF.support_eq]
        exact alb
      have dCh : |s - 1 / 2| < 1 / 2 + epsilon := dzG
      obtain ⟨bkN, btx⟩ := abs_lt.1 dCh
      have hpos : 0 < oF s := lt_of_le_of_ne oF.nonneg (Ne.symm alb)
      have hle : oF s ≤ 1 := oF.le_one
      have hlo := mul_pos hpos (show 0 < s + epsilon by linarith)
      have hhi := mul_pos hpos (show 0 < 1 + epsilon - s by linarith)
      have hrest := mul_nonneg (sub_nonneg.mpr hle)
        (show 0 ≤ 1 / 2 + epsilon by linarith)
      dsimp only [kappa]
      constructor <;> nlinarith
  refine ⟨gamma ∘ kappa, ?_, ?_⟩
  · intro s
    exact ((kN (kappa s) (az2 s)).contMDiffAt
      (isOpen_Ioo.mem_nhds (az2 s))).comp s aaS.contMDiff.contMDiffAt
  · intro s hs
    have dzG : s ∈ Metric.ball (1 / 2 : ℝ) oF.rIn := by
      change |s - 1 / 2| < 1 / 2 + epsilon / 2
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    filter_upwards [oF.eventuallyEq_one_of_mem_ball dzG] with t ht
    change gamma (oF t * t + (1 - oF t) / 2) = gamma t
    rw [show oF t = 1 from ht]
    simp
end PoincareMT.je
end
section
namespace PoincareMT.je
theorem xMb
    {A C c rho v : ℝ} (hA : 0 < A) (hC : 0 < C) (jD : 0 < rho) (hv : 0 < v)
    (hc : c ≤ 1 / (4 * A * C)) (cQ : v ≤ rho ^ 2 / (4 * A)) :
    0 < max (rho⁻¹ ^ 2) (C * c / v) ∧
      A * max (rho⁻¹ ^ 2) (C * c / v) * v ≤ 1 / 4 := by
  refine ⟨lt_of_lt_of_le (sq_pos_of_pos (inv_pos.mpr jD)) (le_max_left _ _), ?_⟩
  rw [mul_max_of_nonneg _ _ hA.le, max_mul_of_nonneg _ _ hv.le, max_le_iff]
  constructor
  · have hbound := (le_div_iff₀ (by positivity : 0 < 4 * A)).1 cQ
    have aro : A * rho⁻¹ ^ 2 * v = (A * v) / rho ^ 2 := by
      rw [div_eq_mul_inv, inv_pow]
      ring
    rw [aro]
    apply (div_le_iff₀ (sq_pos_of_pos jD)).2
    nlinarith
  · have hbound := (le_div_iff₀ (by positivity : 0 < 4 * A * C)).1 hc
    have aro : A * (C * c / v) * v = A * C * c := by
      field_simp
    rw [aro]
    nlinarith
theorem l1q
    {C c rho v R : ℝ} (hC : 1 ≤ C) (hv : 0 < v) (hR : 0 ≤ R)
    (aox : v * R ≤ c) :
    R ≤ max (rho⁻¹ ^ 2) (C * c / v) ∧
      C * R ≤ max (rho⁻¹ ^ 2) (C * c / v) := by
  have hCpos : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 1).trans hC
  have j4 : R ≤ c / v := (le_div_iff₀ hv).2 (by simpa only [mul_comm] using aox)
  have hbound : C * R ≤ C * c / v := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left j4 hCpos
  have pND := hbound.trans (le_max_right (rho⁻¹ ^ 2) _)
  refine ⟨?_, pND⟩
  have xMH : R ≤ C * R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC hR
  exact xMH.trans pND
end PoincareMT.je
end
section
open Set Filter
open scoped ContDiff Topology NNReal
namespace PoincareMT.je
theorem xr6
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (hconvex : Convex ℝ U)
    (f : E → F) (hf : Qq ℝ ∞ f U)
    (afe : Qf f (closure U))
    (hbound : ∀ m : ℕ, ∃ C : ℝ≥0,
      ∀ x ∈ U, ‖iteratedFDeriv ℝ (m + 1) f x‖ ≤ C) :
    Qq ℝ ∞ f (closure U) := by
  classical
  have : ∀ m : ℕ, FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
    intro m
    induction m with
    | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
    | succ m ih => exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => E) F).symm.toLinearEquiv.finiteDimensional
  have hdiff (m : ℕ) (x : E) (hx : x ∈ U) :
      Qy ℝ (iteratedFDeriv ℝ m f) x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (ENat.natCast_lt_of_coe_top_le_withTop (N := (∞ : ℕ∞ω)) le_rfl m)
  choose C hC using hbound
  have hlip (m : ℕ) : Qz (C m) (iteratedFDeriv ℝ m f) U := by
    apply hconvex.lipschitzOnWith_of_nnnorm_fderiv_le (hdiff m)
    intro x hx
    change ‖fderiv ℝ (iteratedFDeriv ℝ m f) x‖ ≤ (C m : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact hC m x hx
  choose P xr7 aQg using fun m => (hlip m).extend_finite_dimension
  have pGl (m : ℕ) : Qv (P m) := (xr7 m).continuous
  let cu6 : E → F := fun x => (P 0 x).curry0
  have lWF : Qv cu6 :=
    (continuousMultilinearCurryFin0 ℝ E F).continuous.comp (pGl 0)
  have aO7 : EqOn cu6 f U := by
    intro x hx
    change (P 0 x).curry0 = f x
    rw [← aQg 0 hx]
    rfl
  have hzero := aO7.of_subset_closure lWF.continuousOn afe
    subset_closure subset_rfl
  apply (xrW hU hconvex f (fun x m => P m x)
    hzero (fun m => (pGl m).continuousOn) ?_).2
  intro m x hx
  have hlocal : P m =ᶠ[𝓝 x] iteratedFDeriv ℝ m f := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (aQg m hy).symm
  rw [← aQg (m + 1) hx]
  have hd := (hdiff m x hx).hasFDerivAt.congr_of_eventuallyEq hlocal
  simpa only [iteratedFDeriv, ContinuousLinearMap.curry_uncurryLeft] using hd
theorem xr5
    {E F : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F]
    {U : Set E} (hU : IsOpen U) (hconvex : Convex ℝ U)
    (f : E → F) (hf : Qq ℝ ∞ f U)
    (afe : Qf f (closure U))
    (source : ℕ → E → F)
    (qO : ∀ m : ℕ, ∀ x ∈ U,
      Tendsto (fun k => iteratedFDeriv ℝ (m + 1) (source k) x) atTop
        (𝓝 (iteratedFDeriv ℝ (m + 1) f x)))
    (hbound : ∀ m : ℕ, ∃ C : ℝ≥0, ∀ᶠ k in atTop,
      ∀ x ∈ U, ‖iteratedFDeriv ℝ (m + 1) (source k) x‖ ≤ C) :
    Qq ℝ ∞ f (closure U) := by
  apply xr6 hU hconvex f hf afe
  intro m
  obtain ⟨C, hC⟩ := hbound m
  refine ⟨C, fun x hx => ?_⟩
  exact le_of_tendsto (qO m x hx).norm (hC.mono fun k hk => hk x hx)
end PoincareMT.je
end
section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace PoincareMT.au6.Transport
variable {E F M N : Type*}
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F]
  [Qd M] [Qh E M] [T2Space M] [CompactSpace M]
  [Ql 𝓘(ℝ, E) ∞ M]
  [Jo N] [Qh F N]
theorem g80 (f₀ : C(M, N)) :
    ∃ (n : ℕ) (c : Fin n → M)
      (ρ : ∀ i, SmoothBumpFunction 𝓘(ℝ, E) (c i)) (ε : ℝ),
      0 < ε ∧
      (∀ i, tsupport (ρ i) ⊆ (chartAt E (c i)).source) ∧
      (∀ i, Qx 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ρ i)) ∧
      (∀ x : M, ∃ i, (ρ i : M → ℝ) =ᶠ[𝓝 x] 1) ∧
      (∀ f : M → N, (∀ x, edist (f x) (f₀ x) < ENNReal.ofReal ε) →
        ∀ i, MapsTo f (tsupport (ρ i)) (chartAt F (f₀ (c i))).source) := by
  let U : M → Set M := fun x =>
    (chartAt E x).source ∩ f₀ ⁻¹' (chartAt F (f₀ x)).source
  have hU : ∀ x, U x ∈ 𝓝 x := by
    intro x
    exact inter_mem ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
      (f₀.continuous.continuousAt.preimage_mem_nhds
        ((chartAt F (f₀ x)).open_source.mem_nhds (mem_chart_source F (f₀ x))))
  obtain ⟨n, c, ρ, hsupp, hsmooth, hcover⟩ :=
    au6.Topology.ywB 𝓘(ℝ, E) U hU
  obtain ⟨ε, hε, aby⟩ := au6.Topology.eIF
    (fun i => tsupport (ρ i)) (fun i => (chartAt F (f₀ (c i))).source) f₀
    (fun i => (isClosed_tsupport (ρ i)).isCompact)
    (fun i => (chartAt F (f₀ (c i))).open_source)
    (fun _ => f₀.continuous.continuousOn)
    (fun i _ hx => (hsupp i hx).2)
  exact ⟨n, c, ρ, ε, hε, fun i _ hx => (hsupp i hx).1, hsmooth, hcover, aby⟩
end PoincareMT.au6.Transport
end
section
noncomputable section
open Bundle Filter Set
open scoped Topology Manifold ContDiff
universe uE uH uM uF
namespace PoincareMT.au6.Transport
variable {E : Type uE} [Qb E] [Qe ℝ E]
  {H : Type uH} [Qd H] {I : Jc ℝ E H}
  {M : Type uM} [Qd M] [Qh H M]
  {F : Type uF} [Qb F] [Qe ℝ F]
def eWx (e : Qi M F)
    (he : e.MDifferentiable I 𝓘(ℝ, F)) {x : M} (hx : x ∈ e.source) :
    Qc I x ≃L[ℝ] F :=
  (he.mfderiv hx).trans (NormedSpace.fromTangentSpace (e x))
def bzU (e : Qi M F)
    (he : e.MDifferentiable I 𝓘(ℝ, F)) {x : M} (hx : x ∈ e.source) :
    Qi M (Qc I x) :=
  e.trans (eWx e he hx).symm.toHomeomorph.toOpenPartialHomeomorph
variable (e : Qi M F) (he : e.MDifferentiable I 𝓘(ℝ, F))
  {x : M} (hx : x ∈ e.source)
theorem cOO :
    (bzU e he hx).source = e.source := by
  change e.source ∩ Set.univ = e.source
  exact Set.inter_univ _
theorem mbM :
    (bzU e he hx).target =
      (eWx e he hx) ⁻¹' e.target := by
  change Set.univ ∩ (eWx e he hx) ⁻¹' e.target = _
  exact Set.univ_inter _
section Riemannian
variable [RiemannianBundle (Qc I : M → Type uE)]
theorem dxN
    (hs : Qr I 𝓘(ℝ, F) ∞ e e.source) :
    Qr I 𝓘(ℝ, Qc I x) ∞
      (bzU e he hx) (bzU e he hx).source := by
  rw [cOO]
  exact (eWx e he hx).symm.toContinuousLinearMap.contMDiff
    |>.comp_contMDiffOn hs
theorem lkh
    (hs : Qr 𝓘(ℝ, F) I ∞ e.symm e.target) :
    Qr 𝓘(ℝ, Qc I x) I ∞
      (bzU e he hx).symm (bzU e he hx).target := by
  rw [mbM]
  exact hs.comp (eWx e he hx).toContinuousLinearMap.contMDiffOn
    (fun _ hz => hz)
theorem eID (v : Qc I x) :
    NormedSpace.fromTangentSpace (bzU e he hx x)
      (mfderiv I 𝓘(ℝ, Qc I x) (bzU e he hx) x v) = v := by
  let A := eWx e he hx
  change NormedSpace.fromTangentSpace (A.symm (e x))
    (mfderiv I 𝓘(ℝ, Qc I x) (A.symm ∘ e) x v) = v
  rw [mfderiv_comp x A.symm.differentiableAt.mdifferentiableAt (he.mdifferentiableAt hx)]
  simp only [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  change A.symm (A v) = v
  exact A.symm_apply_apply v
theorem ywG :
    ‖mfderiv I 𝓘(ℝ, Qc I x) (bzU e he hx) x‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul, norm_tangentSpace_vectorSpace]
  change ‖NormedSpace.fromTangentSpace (bzU e he hx x)
    (mfderiv I 𝓘(ℝ, Qc I x) (bzU e he hx) x v)‖ ≤ ‖v‖
  exact (congrArg norm (eID e he hx v)).le
theorem ywH :
    ‖mfderiv 𝓘(ℝ, Qc I x) I (bzU e he hx).symm
      (bzU e he hx x)‖ ≤ 1 := by
  let A := eWx e he hx
  let n := bzU e he hx
  have hnx : x ∈ n.source := by
    simpa only [n, cOO] using hx
  have hAx : A (n x) = e x := A.apply_symm_apply _
  have hinv : Jf 𝓘(ℝ, F) I e.symm (A (n x)) := by
    rw [hAx]
    exact he.mdifferentiableAt_symm (e.map_source hx)
  have hnorm (w : Qc I x) :
      ‖(show TangentSpace I (n.symm (n x)) from w)‖ = ‖w‖ := by
    rw [n.left_inv hnx]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  have hvalue : mfderiv 𝓘(ℝ, Qc I x) I n.symm (n x) v =
      NormedSpace.fromTangentSpace (n x) v := by
    change mfderiv 𝓘(ℝ, Qc I x) I (e.symm ∘ A) (n x) v = _
    rw [mfderiv_comp (n x) hinv A.differentiableAt.mdifferentiableAt]
    simp only [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rw [hAx]
    change (he.mfderiv hx).symm
      ((he.mfderiv hx) (NormedSpace.fromTangentSpace (n x) v)) = _
    exact (he.mfderiv hx).symm_apply_apply _
  change ‖mfderiv 𝓘(ℝ, Qc I x) I n.symm (n x) v‖ ≤ 1 * ‖v‖
  rw [one_mul]
  exact ((congrArg norm hvalue).trans
    ((hnorm (NormedSpace.fromTangentSpace (n x) v)).trans
      (norm_tangentSpace_vectorSpace (v := v)).symm)).le
variable [Ql I ∞ M]
  [Qo E (Qc I : M → Type uE)]
theorem ywC
    (hs : Qr I 𝓘(ℝ, F) ∞ e e.source)
    (hi : Qr 𝓘(ℝ, F) I ∞ e.symm e.target)
    {C : ℝ} (hC : 1 < C) :
    (∀ᶠ y in 𝓝 x,
      ‖mfderiv I 𝓘(ℝ, Qc I x) (bzU e he hx) y‖ < C) ∧
    (∀ᶠ z in 𝓝 (bzU e he hx x),
      ‖mfderiv 𝓘(ℝ, Qc I x) I (bzU e he hx).symm z‖ < C) := by
  letI : Qo (Qc I x)
      (Qc 𝓘(ℝ, Qc I x)) :=
    { exists_continuous :=
        ⟨(riemannianMetricVectorSpace (Qc I x)).inner,
          (riemannianMetricVectorSpace (Qc I x)).contMDiff.continuous,
          fun _ _ _ => rfl⟩ }
  let n := bzU e he hx
  have hnx : x ∈ n.source := by
    simpa only [n, cOO] using hx
  constructor
  · apply gne
    · exact ((dxN e he hx hs).contMDiffAt
        (n.open_source.mem_nhds hnx)).of_le (by norm_num)
    · exact (ywG e he hx).trans_lt hC
  · apply gne
    · exact ((lkh e he hx hi).contMDiffAt
        (n.open_target.mem_nhds (n.map_source hnx))).of_le (by norm_num)
    · exact (ywH e he hx).trans_lt hC
end Riemannian
end PoincareMT.au6.Transport
end
end
section
open Function Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F : Type*} [Jq E]
  [Qb F] [Qe ℝ F]
def aVn (ρ : E → ℝ) (f g : E → F) : E → F :=
  fun x => ρ x • g x + (1 - ρ x) • f x
theorem ov9 {ρ : E → ℝ} {f g : E → F} {x : E}
    (hρ : ρ x = 0) : aVn ρ f g x = f x := by
  simp [aVn, hρ]
theorem ov8 {ρ : E → ℝ} {f g : E → F} {x : E}
    (hρ : ρ x = 1) : aVn ρ f g x = g x := by
  simp [aVn, hρ]
theorem k7W {ρ : E → ℝ} {f g : E → F}
    {U : Set E} {L A δ : ℝ≥0}
    (hρ : Qz A ρ U) (cKt : ∀ x ∈ U, ρ x ∈ Icc 0 1)
    (hf : Qz L f U) (hg : Qz L g U)
    (lZ : ∀ x ∈ U, dist (g x) (f x) ≤ δ) :
    Qz (L + A * δ) (aVn ρ f g) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have yvw := (cKt x hx).1
  have p2x := (cKt x hx).2
  have afnw : 0 ≤ 1 - ρ x := sub_nonneg.mpr p2x
  have hdecomp : aVn ρ f g x - aVn ρ f g y =
      ρ x • (g x - g y) + (1 - ρ x) • (f x - f y) +
        (ρ x - ρ y) • (g y - f y) := by
    dsimp [aVn]
    module
  rw [dist_eq_norm, hdecomp]
  calc
    ‖ρ x • (g x - g y) + (1 - ρ x) • (f x - f y) +
        (ρ x - ρ y) • (g y - f y)‖
        ≤ ‖ρ x • (g x - g y) + (1 - ρ x) • (f x - f y)‖ +
            ‖(ρ x - ρ y) • (g y - f y)‖ := norm_add_le _ _
    _ ≤ ‖ρ x • (g x - g y)‖ + ‖(1 - ρ x) • (f x - f y)‖ +
          ‖(ρ x - ρ y) • (g y - f y)‖ := by gcongr; exact norm_add_le _ _
    _ = ρ x * dist (g x) (g y) + (1 - ρ x) * dist (f x) (f y) +
          dist (ρ x) (ρ y) * dist (g y) (f y) := by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg yvw,
        Real.norm_of_nonneg (sub_nonneg.mpr p2x)]
      simp only [dist_eq_norm]
    _ ≤ ρ x * ((L : ℝ) * dist x y) +
          (1 - ρ x) * ((L : ℝ) * dist x y) +
          ((A : ℝ) * dist x y) * δ := by
      gcongr
      · exact hg.dist_le_mul x hx y hy
      · exact hf.dist_le_mul x hx y hy
      · exact hρ.dist_le_mul x hx y hy
      · exact lZ y hy
    _ = (L + A * δ : ℝ≥0) * dist x y := by
      push_cast
      ring
theorem faA {ρ : E → ℝ} {f g : E → F} {x : E} {ε : ℝ}
    (hρ : ρ x ∈ Icc 0 1) (lZ : dist (g x) (f x) ≤ ε) :
    dist (aVn ρ f g x) (f x) ≤ ε := by
  have heq : aVn ρ f g x - f x = ρ x • (g x - f x) := by
    dsimp [aVn]
    module
  rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hρ.1]
  calc
    ρ x * ‖g x - f x‖ ≤ 1 * ‖g x - f x‖ :=
      mul_le_mul_of_nonneg_right hρ.2 (norm_nonneg _)
    _ ≤ ε := by simpa only [one_mul, ← dist_eq_norm] using lZ
section Smooth
end Smooth
end PoincareMT.au6.Transport
end
section
open Function Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Convolution Topology ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F G : Type*}
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qt E] [Ji E]
  [Qb F] [Qe ℝ F] [Je F]
  [Qb G] [Qe ℝ G] [Je G]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem p2y (φ : Jg (0 : E))
    (B : F →L[ℝ] G) {f : E → F} (hf : LocallyIntegrable f μ) (x : E) :
    B (bzT μ φ f x) =
      bzT μ φ (B ∘ f) x := by
  have hi : Integrable (fun t => φ.normed μ t • f (x - t)) μ :=
    ((φ.hasCompactSupport_normed.convolutionExists_left
      (lsmul ℝ ℝ) φ.continuous_normed hf) x).integrable
  change B (∫ t, φ.normed μ t • f (x - t) ∂μ) =
    ∫ t, φ.normed μ t • B (f (x - t)) ∂μ
  rw [← B.integral_comp_comm hi]
  simp only [map_smul]
theorem yvx
    {X : Type*} [Jq X] (φ : Jg (0 : E))
    (a : X → E) (B : F →L[ℝ] G) {f : E → F} {s : Set X} {L : ℝ≥0}
    (hf : LocallyIntegrable f μ)
    (hbound : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ ball (0 : E) φ.rOut,
      dist (B (f (a x - t))) (B (f (a y - t))) ≤ (L : ℝ) * dist x y) :
    Qz L (fun x => B (bzT μ φ f (a x))) s := by
  have hi (x : X) : Integrable (fun t => φ.normed μ t • B (f (a x - t))) μ := by
    have hi' : Integrable (fun t => φ.normed μ t • f (a x - t)) μ :=
      ((φ.hasCompactSupport_normed.convolutionExists_left
        (lsmul ℝ ℝ) φ.continuous_normed hf) (a x)).integrable
    simpa only [lsmul_apply, map_smul] using B.integrable_comp hi'
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [p2y φ B hf, p2y φ B hf]
  change dist
    (∫ t, φ.normed μ t • B (f (a x - t)) ∂μ)
    (∫ t, φ.normed μ t • B (f (a y - t)) ∂μ) ≤ _
  rw [dist_eq_norm, ← integral_sub (hi x) (hi y)]
  calc
    ‖∫ t, φ.normed μ t • B (f (a x - t)) -
        φ.normed μ t • B (f (a y - t)) ∂μ‖
        ≤ ∫ t, φ.normed μ t * ((L : ℝ) * dist x y) ∂μ := by
      apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
      apply Eventually.of_forall
      intro t
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
      by_cases ht : t ∈ support (φ.normed μ)
      · apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
        rw [φ.support_normed_eq] at ht
        simpa only [← dist_eq_norm] using hbound x hx y hy t ht
      · rw [notMem_support.mp ht, zero_mul, zero_mul]
    _ = (L : ℝ) * dist x y := by
      rw [integral_mul_const, φ.integral_normed, one_mul]
end PoincareMT.au6.Transport
end
section
open Function Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal
namespace PoincareMT.au6.Transport
variable {E F : Type*}
  [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
  [Qb F] [Qe ℝ F]
theorem yvy
    {f : E → F} {K U : Set E} (hK : Qp K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hf : Qf f U) :
    ∃ f' : E → F, Qv f' ∧ Qj f' ∧
      ∃ r : ℝ, 0 < r ∧ EqOn f' f (cthickening r K) := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨ρ, mbD, jZr, yvz, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK.cthickening hU hrU
  refine ⟨fun x => ρ x • f x, ?_, ?_, r, hr, ?_⟩
  · exact (ρ.continuous.continuousOn.smul hf).continuous_of_tsupport_subset hU
      ((tsupport_smul_subset_left _ _).trans yvz)
  · exact (show HasCompactSupport ρ from jZr).smul_right
  · intro x hx
    simp only [mbD hx, Pi.one_apply, one_smul]
variable [Qt E] [Ji E] [Je F]
  {μ : Measure E} [μ.IsAddHaarMeasure]
theorem fah
    {f : E → F} (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ φ : Jg (0 : E), φ.rOut ≤ r →
      ∀ x, dist (bzT μ φ f x) (f x) < ε := by
  obtain ⟨r, hr, hfr⟩ :=
    Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  intro φ hφ x
  apply (φ.dist_normed_convolution_le hf.continuous.aestronglyMeasurable ?_).trans_lt
    (half_lt_self hε)
  intro y hy
  exact (hfr (hy.trans_le hφ)).le
theorem yvA
    {f : E → F} (hf : UniformContinuous f)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ φ : Jg (0 : E), φ.rOut < R ∧
      Qw ℝ ∞ (bzT μ φ f) ∧
      ∀ x, dist (bzT μ φ f x) (f x) < ε := by
  obtain ⟨r, hr, akM⟩ :=
    fah (μ := μ) hf hε
  let s := min r R / 2
  have hs : 0 < s := half_pos (lt_min hr hR)
  let φ : Jg (0 : E) := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  have dax : s < min r R := half_lt_self (lt_min hr hR)
  refine ⟨φ, dax.trans_le (min_le_right _ _),
    gmW φ hf.continuous.locallyIntegrable,
    akM φ (dax.le.trans (min_le_left _ _))⟩
end PoincareMT.au6.Transport
end
section
noncomputable section
open scoped BigOperators
namespace PoincareMT.bJD
theorem ydm
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1) {δ : ℝ}
    (cQ : 2 * δ < 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ δ) (j : Fin 3) :
    (∑ i, |B i j|) ≤ a3j j / (1 - 2 * δ) := by
  let S := ∑ i, |B i j|
  have hentry (i : Fin 3) : |B i j| ≤ |byW i j| +
      a3j i * δ * S := by
    have h := abs_add_le (B i j - byW i j)
      (byW i j)
    simp only [sub_add_cancel] at h
    exact h.trans (by linarith [jXI A B hAB yJ i j])
  have hdiag : ∑ i, |byW i j| = a3j j := by
    simp [byW, Matrix.diagonal_apply, apply_ite abs, abs_zero,
      abs_of_nonneg (fZY j)]
  have hS : S ≤ a3j j + 2 * δ * S := by
    calc
      _ ≤ ∑ i, (|byW i j| + a3j i * δ * S) :=
        Finset.sum_le_sum fun i _ => hentry i
      _ = _ := by
        rw [Finset.sum_add_distrib, hdiag, ← Finset.sum_mul, ← Finset.sum_mul,
          pWO]
  exact (le_div_iff₀ (by linarith : 0 < 1 - 2 * δ)).mpr (by linarith)
theorem pWP
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100) (i j : Fin 3) :
    |B i j - byW i j| ≤
      a3j i * a3j j / 98 := by
  have h := jXI A B hAB yJ i j
  have hcol := ydm A B hAB (by norm_num) yJ j
  have hw := fZY i
  calc
    _ ≤ a3j i * (1 / 100) * (∑ k, |B k j|) := h
    _ ≤ a3j i * (1 / 100) *
        (a3j j / (1 - 2 * (1 / 100))) :=
      mul_le_mul_of_nonneg_left hcol (by positivity)
    _ = _ := by ring
theorem ydn
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100) (i j : Fin 3) :
    |B i j| ≤ |byW i j| +
      a3j i * a3j j / 98 := by
  have h := abs_add_le (B i j - byW i j)
    (byW i j)
  simp only [sub_add_cancel] at h
  exact h.trans (by linarith [pWP A B hAB yJ i j])
end PoincareMT.bJD
end
end
section
noncomputable section
set_option maxRecDepth 4000
open scoped BigOperators
namespace PoincareMT.bJD
def cca (i j k l : Fin 3) : ℝ :=
  2 * ((if i = 0 ∧ j = 1 then 1 else 0) - (if i = 1 ∧ j = 0 then 1 else 0)) *
    ((if k = 0 ∧ l = 1 then 1 else 0) - (if k = 1 ∧ l = 0 then 1 else 0))
theorem ydW (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, B i j * B k l * cca i k j l) =
      4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
  norm_num [Fin.sum_univ_succ, cca,
    show (2 : Fin 3) ≠ 1 by decide]
  ring
theorem ydX
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100) :
    |4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) - 1| ≤ 45 / 1000 := by
  have h00 := jXL A B hAB yJ 0 0 (by decide)
  have h11 := jXL A B hAB yJ 1 1 (by decide)
  have h01 := jXL A B hAB yJ 0 1 (by decide)
  have h10 := jXL A B hAB yJ 1 0 (by decide)
  norm_num [byW, Matrix.diagonal_apply, a3j,
    Fin.ext_iff] at h00 h11 h01 h10
  have hx0 : 0 ≤ B 0 0 := by linarith [(abs_le.mp h00).1]
  have hy0 : 0 ≤ B 1 1 := by linarith [(abs_le.mp h11).1]
  have hp0 : (489 / 1000 : ℝ) ^ 2 ≤ B 0 0 * B 1 1 := by
    have hx : (489 / 1000 : ℝ) ≤ B 0 0 := by linarith [(abs_le.mp h00).1]
    have hy : (489 / 1000 : ℝ) ≤ B 1 1 := by linarith [(abs_le.mp h11).1]
    simpa only [pow_two] using mul_le_mul hx hy (by norm_num) hx0
  have hp1 : B 0 0 * B 1 1 ≤ (511 / 1000 : ℝ) ^ 2 := by
    have hx : B 0 0 ≤ (511 / 1000 : ℝ) := by linarith [(abs_le.mp h00).2]
    have hy : B 1 1 ≤ (511 / 1000 : ℝ) := by linarith [(abs_le.mp h11).2]
    simpa only [pow_two] using mul_le_mul hx hy hy0 (by norm_num)
  have mD : |B 0 1 * B 1 0| ≤ (11 / 1000 : ℝ) ^ 2 := by
    rw [abs_mul]
    simpa only [pow_two] using mul_le_mul h01 h10 (abs_nonneg _) (by norm_num)
  apply abs_le.mpr
  constructor <;> nlinarith only [hp0, hp1, (abs_le.mp mD).1, (abs_le.mp mD).2]
theorem ydY
    (B : Matrix (Fin 3) (Fin 3) ℝ) (R R₀ : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    {δ : ℝ} (hR : ∀ i j k l, |R i j k l - R₀ i j k l| ≤ δ) :
    |(∑ i, ∑ j, ∑ k, ∑ l, B i j * B k l * R i k j l) -
      (∑ i, ∑ j, ∑ k, ∑ l, B i j * B k l * R₀ i k j l)| ≤
        (∑ i, ∑ j, |B i j|) ^ 2 * δ := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, |B i j * B k l * (R i k j l - R₀ i k j l)| := by
      calc
        _ ≤ ∑ i, |∑ j, ∑ k, ∑ l, B i j * B k l * (R i k j l - R₀ i k j l)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ =>
              Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ j, ∑ k, ∑ l, |B i j| * |B k l| * δ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      apply Finset.sum_le_sum
      intro l _
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hR i k j l) (by positivity)
    _ = _ := by simp only [pow_two, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
theorem ydS
    (A B : Matrix (Fin 3) (Fin 3) ℝ) (hAB : A * B = 1)
    (yJ : ∀ i j, |A i j - a6L i j| ≤ 1 / 100)
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hR : ∀ i j k l, |R i j k l - cca i j k l| ≤ 63 / 1000) :
    |(∑ i, ∑ j, ∑ k, ∑ l, B i j * B k l * R i k j l) - 1| < 1 / 3 := by
  have he := ydY B R cca hR
  rw [ydW] at he
  have hm := ydX A B hAB yJ
  have hS := jXK A B hAB yJ
  have hS0 : 0 ≤ ∑ i, ∑ j, |B i j| := by positivity
  have hS2 := mul_self_le_mul_self hS0 hS
  have htri := abs_add_le
    ((∑ i, ∑ j, ∑ k, ∑ l, B i j * B k l * R i k j l) -
      4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0))
    (4 * (B 0 0 * B 1 1 - B 0 1 * B 1 0) - 1)
  rw [sub_add_sub_cancel] at htri
  nlinarith only [he, hm, hS2, htri]
end PoincareMT.bJD
end
end
section
open Set
open scoped Topology
namespace Poincare.Topology
variable {X : Type*} [Qd X] [T2Space X]
  [LocallyConnectedSpace X] [PreconnectedSpace X]
omit [T2Space X] [PreconnectedSpace X] in
private theorem gIV {K : Set X} (hK : IsClosed K)
    {x : X} (hx : x ∈ Kᶜ) : frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro y hy
  by_contra hyK
  have hmem : (⟨y, hyK⟩ : ↥(Kᶜ)) ∈ connectedComponent (⟨x, hx⟩ : ↥(Kᶜ)) := by
    rw [← (isClosed_connectedComponent (x := (⟨x, hx⟩ : ↥(Kᶜ)))).closure_eq]
    apply closure_subtype.mpr
    rw [← connectedComponentIn_eq_image hx]
    exact hy.1
  have hyC : y ∈ connectedComponentIn Kᶜ x := by
    rw [connectedComponentIn_eq_image hx]
    exact ⟨⟨y, hyK⟩, hmem, rfl⟩
  exact hy.2 (hK.isOpen_compl.connectedComponentIn.interior_eq.symm ▸ hyC)
omit [T2Space X] in
theorem yd9 {K L : Set X}
    (hK : IsClosed K) (hKne : K.Nonempty)
    (hKL : K ⊆ interior L) {x : X} (hx : x ∉ L) :
    (connectedComponentIn Kᶜ x ∩ frontier L).Nonempty := by
  have hxK : x ∈ Kᶜ := fun h => hx (interior_subset (hKL h))
  let C := connectedComponentIn Kᶜ x
  have aYC : C.Nonempty := ⟨x, mem_connectedComponentIn hxK⟩
  have l8b : C ≠ univ := by
    intro heq
    obtain ⟨p, hp⟩ := hKne
    exact connectedComponentIn_subset Kᶜ x (show p ∈ C from heq.symm ▸ mem_univ p) hp
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr ⟨aYC, l8b⟩
  have hpL : p ∈ interior L := hKL (gIV hK hxK hp)
  obtain ⟨q, hqL, hqC⟩ := mem_closure_iff.mp hp.1 (interior L) isOpen_interior hpL
  by_contra h
  have hdis : Disjoint C (frontier L) := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp h)
  have hsub := beV
    isPreconnected_connectedComponentIn hdis ⟨q, hqC, hqL⟩
  exact hx (interior_subset (hsub (mem_connectedComponentIn hxK)))
theorem yea {K L : Set X}
    (hK : Qp K) (hL : Qp L) (hKL : K ⊆ interior L) :
    ∃ s : Finset X, (∀ p ∈ s, p ∈ Kᶜ) ∧
      ∀ x, x ∉ L → ∃ p ∈ s, x ∈ connectedComponentIn Kᶜ p := by
  classical
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe]
    by_cases hX : Nonempty X
    · let p := Classical.choice hX
      refine ⟨{p}, by simp, ?_⟩
      intro x hx
      exact ⟨p, by simp, by simp [connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]⟩
    · let : IsEmpty X := not_nonempty_iff.mp hX
      exact ⟨∅, by simp, fun x => isEmptyElim x⟩
  have cW : Qp (frontier L) :=
    hL.of_isClosed_subset isClosed_frontier hL.isClosed.frontier_subset
  have aHS : frontier L ⊆ Kᶜ := fun p hp hpK => hp.2 (hKL hpK)
  obtain ⟨s, hs⟩ := cW.elim_finite_subcover
    (fun p : frontier L => connectedComponentIn Kᶜ p.val)
    (fun _ => hK.isClosed.isOpen_compl.connectedComponentIn) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn (aHS hx)⟩)
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact aHS q.property
  · intro x hx
    obtain ⟨y, hyC, hyL⟩ := yd9 hK.isClosed hKne hKL hx
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp (hs hyL)
    refine ⟨p.val, Finset.mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
    have heq := (connectedComponentIn_eq hyC).trans (connectedComponentIn_eq hyp).symm
    rw [← heq]
    exact mem_connectedComponentIn (fun hxK => hx (interior_subset (hKL hxK)))
theorem pW5 (K : CompactExhaustion X)
    {A : Set X} (hA : ∀ L : Set X, Qp L → ¬ A ⊆ L) (n : ℕ) :
    ∃ p : X, p ∈ (K n)ᶜ ∧
      ∀ L : Set X, Qp L → ¬ A ∩ connectedComponentIn (K n)ᶜ p ⊆ L := by
  classical
  obtain ⟨s, hs, hcover⟩ := yea
    (K.isCompact n) (K.isCompact (n + 1)) (K.subset_interior_succ n)
  by_contra h
  push Not at h
  choose L hL hsub using fun p : s => h p.val (hs p.val p.property)
  let B := K (n + 1) ∪ ⋃ p : s, L p
  have hB : Qp B := (K.isCompact (n + 1)).union (isCompact_iUnion hL)
  apply hA B hB
  intro x hxA
  by_cases hxK : x ∈ K (n + 1)
  · exact Or.inl hxK
  · obtain ⟨p, hp, hxp⟩ := hcover x hxK
    exact Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, hsub ⟨p, hp⟩ ⟨hxA, hxp⟩⟩)
end Poincare.Topology
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {X : Type v} {Y : ι → Type v}
  [Qd X] [∀ i, Qd (Y i)]
abbrev Piece (X : Type v) (Y : ι → Type v) : Option ι → Type v
  | none => X
  | some i => Y i
instance aflG (i : Option ι) : Qd (Piece X Y i) := by
  cases i <;> exact inferInstance
variable (e : ∀ i, Qi X (Y i))
def cTL (i j : ι) : Qi (Y i) (Y j) := by
  classical
  exact if h : i = j then by subst j; exact OpenPartialHomeomorph.refl (Y i)
  else (e i).symm.trans (e j)
def transition : ∀ i j : Option ι, Qi (Piece X Y i) (Piece X Y j)
  | none, none => OpenPartialHomeomorph.refl X
  | none, some j => e j
  | some i, none => (e i).symm
  | some i, some j => cTL e i j
@[simp] theorem aflH (i : ι) :
    cTL e i i = OpenPartialHomeomorph.refl (Y i) := by
  simp [cTL]
theorem yfq (i j : ι) :
    cTL e j i = (cTL e i j).symm := by
  by_cases h : i = j
  · subst j; simp
  · simp [cTL, h, Ne.symm h, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
variable (hd : Pairwise (fun i j => Disjoint (e i).source (e j).source))
include hd in
theorem foF {i j : ι} (h : i ≠ j) :
    (cTL e i j).source = ∅ := by
  rw [cTL, dif_neg h]
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact Set.disjoint_left.mp (hd h) ((e i).map_target hx.1) hx.2
def overlaps : Poincare.Gluing.avO (Piece X Y) where
  transition := transition e
  self := by
    intro i
    cases i <;> simp [transition]
  inverse := by
    intro i j
    cases i <;> cases j
    all_goals first | rfl | exact yfq e _ _
  ir0 := by
    intro i j k x hx hy
    cases i with
    | none =>
      cases j with
      | none => exact hy
      | some j =>
        cases k with
        | none => exact mem_univ _
        | some k =>
          by_cases h : j = k
          · subst k; exact hx
          · exact False.elim (by
              change e j x ∈ (cTL e j k).source at hy
              rw [foF e hd h] at hy
              exact hy)
    | some i =>
      cases j with
      | none =>
        cases k with
        | none => exact hx
        | some k =>
          by_cases h : i = k
          · subst k; simp [transition]
          · exact False.elim (Set.disjoint_left.mp (hd h) ((e i).map_target hx) hy)
      | some j =>
        by_cases h : i = j
        · subst j
          simpa [transition] using hy
        · exact False.elim (by
            change x ∈ (cTL e i j).source at hx
            rw [foF e hd h] at hx
            exact hx)
  comp_apply := by
    intro i j k x hx hy
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        cases k with
        | none => exact (e j).left_inv hx
        | some k =>
          by_cases h : j = k
          · subst k; simp [transition]
          · exact False.elim (by
              change e j x ∈ (cTL e j k).source at hy
              rw [foF e hd h] at hy
              exact hy)
    | some i =>
      cases j with
      | none =>
        cases k with
        | none => rfl
        | some k =>
          by_cases h : i = k
          · subst k
            simpa [transition] using (e i).right_inv hx
          · exact False.elim (Set.disjoint_left.mp (hd h) ((e i).map_target hx) hy)
      | some j =>
        by_cases h : i = j
        · subst j; simp [transition]
        · exact False.elim (by
            change x ∈ (cTL e i j).source at hx
            rw [foF e hd h] at hx
            exact hx)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set Topology
open scoped Manifold
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {P : ι → Type v} [∀ i, Qd (P i)]
  [∀ i, Qh (Qa ℝ (Fin 3)) (P i)]
  (O : Poincare.Gluing.avO P)
def cn1 (a : Sigma P) :
    Qi (Quotient O.setoid) (Qa ℝ (Fin 3)) :=
  (chartAt (Qa ℝ (Fin 3)) a.2).lift_openEmbedding (O.buM a.1)
theorem yfo (a : Sigma P) (x : P a.1) :
    cn1 O a (O.include a.1 x) = chartAt (Qa ℝ (Fin 3)) a.2 x :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _
theorem yfp (a : Sigma P) :
    (cn1 O a).source =
      O.include a.1 '' (chartAt (Qa ℝ (Fin 3)) a.2).source := rfl
theorem pXH (a b : Sigma P) {x : Qa ℝ (Fin 3)}
    (hx : x ∈ ((cn1 O a).symm.trans (cn1 O b)).source) :
    let y := (chartAt (Qa ℝ (Fin 3)) a.2).symm x
    y ∈ (O.transition a.1 b.1).source ∧
      O.transition a.1 b.1 y ∈ (chartAt (Qa ℝ (Fin 3)) b.2).source ∧
      ((cn1 O a).symm.trans (cn1 O b)) x =
        chartAt (Qa ℝ (Fin 3)) b.2 (O.transition a.1 b.1 y) := by
  change x ∈ (cn1 O a).target ∧
    (cn1 O a).symm x ∈ (cn1 O b).source at hx
  rw [yfp] at hx
  obtain ⟨z, hz, heq⟩ := hx.2
  have hrel := (O.bZv a.1 b.1
    ((chartAt (Qa ℝ (Fin 3)) a.2).symm x) z).mp heq.symm
  refine ⟨hrel.1, hrel.2.symm ▸ hz, ?_⟩
  change cn1 O b ((cn1 O a).symm x) = _
  rw [← heq, yfo, hrel.2]
theorem pXI (q : Quotient O.setoid) :
    ∃ a : Sigma P, q ∈ (cn1 O a).source := by
  induction q using Quotient.inductionOn with
  | h a => exact ⟨a, a.2, mem_chart_source _ a.2, rfl⟩
@[implicit_reducible]
def chartedSpace : Qh (Qa ℝ (Fin 3)) (Quotient O.setoid) where
  atlas := range (cn1 O)
  chartAt q := cn1 O (Classical.choose (pXI O q))
  mem_chart_source q := Classical.choose_spec (pXI O q)
  chart_mem_atlas _ := ⟨_, rfl⟩
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.wI
theorem yof {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hf : Qf f (Icc a b)) (hstart : f a ≤ 3 / 2)
    (kS : ∀ t ∈ Ico a b, ∃ phi : ℝ → ℝ, ∃ d : ℝ,
      Qg phi d t ∧ phi t = f t ∧
      (∀ᶠ s in 𝓝[>] t, f s ≤ phi s) ∧
      d ≤ max ((3 - 2 * f t) / t) (-f t / t)) :
    ∀ t ∈ Icc a b, f t ≤ 3 / 2 := by
  have hslope : ∀ t ∈ Ico a b, ∀ r,
      max ((3 - 2 * f t) / t) (-f t / t) < r →
      ∃ᶠ s in 𝓝[>] t, slope f t s < r := by
    intro t ht
    obtain ⟨phi, d, jw, heq, iJ, hd⟩ := kS t ht
    exact yit jw heq iJ hd
  intro t ht
  apply le_of_forall_pos_le_add
  intro epsilon hepsilon
  apply image_le_of_liminf_slope_right_lt_deriv_boundary hf hslope
    (B := fun _ => 3 / 2 + epsilon) (B' := fun _ => 0)
    (hstart.trans (le_add_of_nonneg_right hepsilon.le))
    (fun s => hasDerivAt_const s (3 / 2 + epsilon)) _ ht
  intro s hs heq
  have agR : 0 < s := ha.trans_le hs.1
  rw [heq]
  exact max_lt (div_neg_of_neg_of_pos (by linarith) agR)
    (div_neg_of_neg_of_pos (by linarith) agR)
end PoincareMT.Proofs.wI
end
section
open Set
namespace PoincareMT.Proofs.wI
theorem yjs {X : Type*} [Qd X]
    {gamma : ℝ → X} {a b : ℝ} (hab : a < b)
    (kN : Qf gamma (Icc a b))
    {O : Set X} (hO : IsOpen O) (ha : gamma a ∉ O) (hb : gamma b ∈ O) :
    ∃ c ∈ Ico a b, gamma c ∉ O ∧ MapsTo gamma (Ioc c b) O ∧
      MapsTo gamma (Icc c b) (closure O) := by
  let reflection : ℝ → ℝ := fun t => a + b - t
  have bmt : MapsTo reflection (Icc a b) (Icc a b) := by
    intro t ht
    dsimp only [reflection]
    constructor <;> linarith [ht.1, ht.2]
  have ha' : (gamma ∘ reflection) a ∈ O := by
    simpa only [Function.comp_apply, reflection, add_sub_cancel_left] using hb
  have hb' : (gamma ∘ reflection) b ∉ O := by
    simpa only [Function.comp_apply, reflection, add_sub_cancel_right] using ha
  obtain ⟨c, hc, hout, lU, hclosure⟩ := k6.jwG
    (kN.comp (continuous_const.sub continuous_id).continuousOn bmt) hO ha'
    ⟨b, ⟨hab.le, le_rfl⟩, hb'⟩
  refine ⟨a + b - c, ⟨by linarith [hc.2], by linarith [hc.1]⟩, hout, ?_, ?_⟩
  · intro t ht
    have hrt : reflection t ∈ Ico a c := by
      dsimp only [reflection]
      constructor <;> linarith [ht.1, ht.2]
    have h := lU hrt
    change gamma (a + b - (a + b - t)) ∈ O at h
    simpa only [sub_sub_cancel] using h
  · intro t ht
    have hrt : reflection t ∈ Icc a c := by
      dsimp only [reflection]
      constructor <;> linarith [ht.1, ht.2]
    have h := hclosure hrt
    change gamma (a + b - (a + b - t)) ∈ closure O at h
    simpa only [sub_sub_cancel] using h
end PoincareMT.Proofs.wI
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.wI
theorem ylK
    {f f' : ℝ → ℝ} {a b C : ℝ} {events : Set ℝ}
    (hab : a ≤ b) (hfinite : (events ∩ Ioc a b).Finite)
    (hcont : Qf f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, t ∉ events → Qg f (f' t) t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ events → f' t ≤ C) :
    f b - f a ≤ C * (b - a) := by
  let Q (t : ℝ) : Prop := f t - f a ≤ C * (t - a)
  apply gJy hab hfinite Q
    (by simp only [Q, sub_self, mul_zero, le_refl])
  · intro s hs t ht hst hfree hQs
    have dAF (z : ℝ) (hz : z ∈ Ioo s t) : z ∈ Ioo a b :=
      ⟨hs.1.trans_lt hz.1, hz.2.trans_le ht.2⟩
    have hnot (z : ℝ) (hz : z ∈ Ioo s t) : z ∉ events :=
      fun he => Set.disjoint_left.mp hfree he ⟨hz.1, hz.2.le⟩
    have hdiff : DifferentiableOn ℝ f (interior (Icc s t)) := by
      rw [interior_Icc]
      intro z hz
      exact (hderiv z (dAF z hz) (hnot z hz)).differentiableAt.differentiableWithinAt
    have apU : ∀ z ∈ interior (Icc s t), deriv f z ≤ C := by
      rw [interior_Icc]
      intro z hz
      rw [(hderiv z (dAF z hz) (hnot z hz)).deriv]
      exact hbound z (dAF z hz) (hnot z hz)
    have hinc := (convex_Icc s t).image_sub_le_mul_sub_of_deriv_le
      (hcont.mono (Icc_subset_Icc hs.1 ht.2)) hdiff apU
      s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
    dsimp only [Q] at hQs ⊢
    nlinarith
  · intro t ht aeP
    have hleft : Jn f (Iio t) t := by
      apply (hcont t ⟨ht.2.1.le, ht.2.2⟩).mono_of_mem_nhdsWithin
      exact Filter.mem_of_superset (Ico_mem_nhdsLT ht.2.1)
        (fun s hs => ⟨hs.1, hs.2.le.trans ht.2.2⟩)
    have lB : Tendsto (fun s : ℝ => C * (s - a)) (𝓝[<] t) (𝓝 (C * (t - a))) := by
      have hc : Continuous (fun s : ℝ => C * (s - a)) := by fun_prop
      exact hc.continuousAt.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto (hleft.sub_const (f a)) lB
    filter_upwards [Ico_mem_nhdsLT ht.2.1] with s hs
    exact aeP s hs
theorem pOn
    {f f' : ℝ → ℝ} {duration B r : ℝ} {events : Set ℝ}
    (hB : 0 < B) (hr : 0 < r)
    (hfinite : (events ∩ Ioc 0 duration).Finite)
    (hcont : Qf f (Icc 0 duration))
    (hderiv : ∀ t ∈ Ioo 0 duration, t ∉ events → Qg f (f' t) t)
    (z5 : f 0 ≤ 2 * r⁻¹ ^ 2)
    (apU : ∀ t ∈ Ioo 0 duration, t ∉ events →
      r⁻¹ ^ 2 ≤ f t → f' t ≤ B * f t ^ 2)
    (tO : 64 * B * r⁻¹ ^ 2 * duration ≤ 1) :
    ∀ t ∈ Icc 0 duration, f t ≤ 4 * r⁻¹ ^ 2 := by
  intro t ht
  by_contra hbad
  have tW : 4 * r⁻¹ ^ 2 < f t := lt_of_not_ge hbad
  have hq : 0 < r⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hr)
  have hct : Qf f (Icc 0 t) := hcont.mono (Icc_subset_Icc_right ht.2)
  have l9E : IsClosed (Icc (0 : ℝ) t ∩ f ⁻¹' Ici (4 * r⁻¹ ^ 2)) :=
    hct.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨b, hb, fO⟩ :=
    (isCompact_Icc.of_isClosed_subset l9E inter_subset_left).exists_isLeast
      ⟨t, ⟨⟨ht.1, le_rfl⟩, tW.le⟩⟩
  have hbpos : 0 < b := by
    apply lt_of_le_of_ne hb.1.1
    intro heq
    have h : 4 * r⁻¹ ^ 2 ≤ f b := hb.2
    rw [← heq] at h
    linarith
  have ecd : f b = 4 * r⁻¹ ^ 2 := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hbpos.le
      (hct.mono (Icc_subset_Icc_right hb.1.2))
      ⟨z5.trans (by linarith), hb.2⟩
    have hbs : b ≤ s := fO ⟨⟨hs.1, hs.2.trans hb.1.2⟩, hfs.ge⟩
    simpa only [le_antisymm hbs hs.2] using hfs
  have iuV : IsClosed (Icc (0 : ℝ) b ∩ f ⁻¹' Iic (2 * r⁻¹ ^ 2)) :=
    (hct.mono (Icc_subset_Icc_right hb.1.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  obtain ⟨a, ha, hlast⟩ :=
    (isCompact_Icc.of_isClosed_subset iuV inter_subset_left).exists_isGreatest
      ⟨0, ⟨⟨le_rfl, hbpos.le⟩, z5⟩⟩
  have hab : a < b := by
    apply lt_of_le_of_ne ha.1.2
    intro heq
    have h : f a ≤ 2 * r⁻¹ ^ 2 := ha.2
    rw [heq, ecd] at h
    linarith
  have foU : f a = 2 * r⁻¹ ^ 2 := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc hab.le
      (hct.mono (Icc_subset_Icc ha.1.1 hb.1.2))
      ⟨ha.2, by rw [ecd]; linarith⟩
    have hsa : s ≤ a := hlast ⟨⟨ha.1.1.trans hs.1, hs.2⟩, hfs.le⟩
    simpa only [le_antisymm hsa hs.1] using hfs
  have sW (s : ℝ) (hs : s ∈ Ioo a b) :
      2 * r⁻¹ ^ 2 ≤ f s ∧ f s ≤ 4 * r⁻¹ ^ 2 := by
    constructor
    · by_contra hlo
      exact not_le_of_gt hs.1
        (hlast ⟨⟨ha.1.1.trans hs.1.le, hs.2.le⟩, (lt_of_not_ge hlo).le⟩)
    · by_contra hhi
      exact not_le_of_gt hs.2
        (fO ⟨⟨ha.1.1.trans hs.1.le, hs.2.le.trans hb.1.2⟩,
          (lt_of_not_ge hhi).le⟩)
  have ko (s : ℝ) (hs : s ∈ Ioo a b) : s ∈ Ioo 0 duration :=
    ⟨ha.1.1.trans_lt hs.1, hs.2.trans_le (hb.1.2.trans ht.2)⟩
  have ylL (s : ℝ) (hs : s ∈ Ioo a b) (hne : s ∉ events) :
      f' s ≤ 16 * B * r⁻¹ ^ 4 := by
    obtain ⟨hlo, hhi⟩ := sW s hs
    have aek : f s ^ 2 ≤ 16 * r⁻¹ ^ 4 := by nlinarith
    have h := (apU s (ko s hs) hne (by linarith)).trans
      (mul_le_mul_of_nonneg_left aek hB.le)
    nlinarith
  have hinc := ylK hab.le
    (hfinite.subset (fun s hs =>
      ⟨hs.1, ha.1.1.trans_lt hs.2.1, hs.2.2.trans (hb.1.2.trans ht.2)⟩))
    (hcont.mono (Icc_subset_Icc ha.1.1 (hb.1.2.trans ht.2)))
    (fun s hs hne => hderiv s (ko s hs) hne) ylL
  rw [foU, ecd] at hinc
  have uj : b - a ≤ duration := by linarith [ha.1.1, hb.1.2, ht.2]
  have atN := mul_le_mul_of_nonneg_left uj
    (by positivity : 0 ≤ 16 * B * r⁻¹ ^ 4)
  have abK := mul_le_mul_of_nonneg_right tO (by positivity : 0 ≤ r⁻¹ ^ 2)
  nlinarith
end PoincareMT.Proofs.wI
end
section
open Set
namespace Poincare.acI
theorem yq8
    {A : Type*} [Qd A] [CompactSpace A]
    {N D : A → ℝ → ℝ} {C b : ℝ}
    (hC : 0 < C) (hb : 0 ≤ b) (hbC : C * b < 2)
    (hN : Qf (Function.uncurry N) (univ ×ˢ Icc 0 b))
    (hnonneg : ∀ q t, t ∈ Icc 0 b → 0 ≤ N q t)
    (hderiv : ∀ q t, t ∈ Ioc 0 b →
      HasDerivWithinAt (fun s => N q s ^ 2) (D q t) (Icc 0 b) t)
    (hmax : ∀ q t, t ∈ Ioc 0 b →
      (∀ p, N p t ≤ N q t) → D q t ≤ C * N q t ^ 3)
    (oC : ∀ q, N q 0 ≤ 1) :
    ∀ q t, t ∈ Icc 0 b → N q t ≤ (1 - C * t / 2)⁻¹ := by
  let p : ℝ → ℝ := fun t => (1 - C * t / 2)⁻¹
  have hden (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < 1 - C * t / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hC.le]
  have hppos (t : ℝ) (ht : t ∈ Icc 0 b) : 0 < p t := inv_pos.mpr (hden t ht)
  have hpc : Qf (fun q : A × ℝ => p q.2) (univ ×ˢ Icc 0 b) :=
    ((continuous_const.sub ((continuous_const.mul continuous_snd).div_const 2)).continuousOn).inv₀
      (fun q hq => (hden q.2 hq.2).ne')
  have hpd (t : ℝ) (ht : t ∈ Icc 0 b) :
      Qg (fun s => p s ^ 2) (C * p t ^ 3) t := by
    have hd : Qg p ((C / 2) / (1 - C * t / 2) ^ 2) t := by
      simpa only [p, id_eq, mul_one, neg_div, neg_neg] using!
        ((((hasDerivAt_id t).const_mul C).div_const 2).const_sub 1).inv (hden t ht).ne'
    convert! hd.pow 2 using 1
    dsimp [p]
    field_simp [(hden t ht).ne']
  obtain ⟨K, hK⟩ :=
    ((isCompact_univ : Qp (univ : Set A)).prod isCompact_Icc).bddAbove_image hN
  have hKpos : 0 < max K 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hbound (q : A) (t : ℝ) (ht : t ∈ Icc 0 b) : N q t ≤ max K 1 :=
    (hK (mem_image_of_mem (Function.uncurry N)
      (show (q, t) ∈ univ ×ˢ Icc 0 b from ⟨mem_univ q, ht⟩))).trans (le_max_left _ _)
  have hF := dyL
    (F := fun q t => N q t ^ 2 - p t ^ 2)
    (F' := fun q t => D q t - C * p t ^ 3)
    (a := 0) (b := b) (K := 3 * C * max K 1)
    (by simpa only [Function.uncurry, Pi.sub_apply, Pi.pow_apply] using!
      (hN.pow 2).sub (hpc.pow 2))
    (fun q t ht => (hderiv q t ht).sub (hpd t ⟨ht.1.le, ht.2⟩).hasDerivWithinAt)
    (fun q t ht hpos oD => by
      have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2⟩
      have hNq := hnonneg q t ht'
      have hp := (hppos t ht').le
      have hpN : p t ≤ N q t := by nlinarith
      have lkQ (z : A) : N z t ≤ N q t := by
        have hz := oD z
        nlinarith [hnonneg z t ht']
      have hD := hmax q t ht lkQ
      have hNK := hbound q t ht'
      have hpK := hpN.trans hNK
      have afR : N q t ^ 2 + N q t * p t + p t ^ 2 ≤
          3 * max K 1 * (N q t + p t) := by
        nlinarith [mul_le_mul_of_nonneg_right hNK hNq,
          mul_le_mul_of_nonneg_right hNK hp, mul_le_mul_of_nonneg_right hpK hp,
          mul_nonneg hKpos.le hNq, mul_nonneg hKpos.le hp]
      have am5 : N q t ^ 3 - p t ^ 3 ≤
          3 * max K 1 * (N q t ^ 2 - p t ^ 2) := by
        calc
          _ = (N q t - p t) * (N q t ^ 2 + N q t * p t + p t ^ 2) := by ring
          _ ≤ (N q t - p t) * (3 * max K 1 * (N q t + p t)) :=
            mul_le_mul_of_nonneg_left afR (sub_nonneg.mpr hpN)
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left am5 hC.le])
    (fun q => by
      have hq := pow_le_pow_left₀ (hnonneg q 0 ⟨le_rfl, hb⟩) (oC q) 2
      simpa only [p, mul_zero, zero_div, sub_zero, inv_one, one_pow, sub_nonpos] using hq)
  intro q t ht
  have h := hF q t ht
  change N q t ≤ p t
  nlinarith [hnonneg q t ht, hppos t ht]
theorem yq9
    {A : Type*} [Qd A] [CompactSpace A]
    {N D : A → ℝ → ℝ} {C b : ℝ}
    (hC : 0 < C) (hb : 0 ≤ b) (hbC : C * b ≤ 1)
    (hN : Qf (Function.uncurry N) (univ ×ˢ Icc 0 b))
    (hnonneg : ∀ q t, t ∈ Icc 0 b → 0 ≤ N q t)
    (hderiv : ∀ q t, t ∈ Ioc 0 b →
      HasDerivWithinAt (fun s => N q s ^ 2) (D q t) (Icc 0 b) t)
    (hmax : ∀ q t, t ∈ Ioc 0 b →
      (∀ p, N p t ≤ N q t) → D q t ≤ C * N q t ^ 3)
    (oC : ∀ q, N q 0 ≤ 1) :
    ∀ q t, t ∈ Icc 0 b → N q t ≤ 2 := by
  intro q t ht
  have h := yq8 hC hb
    (lt_of_le_of_lt hbC (by norm_num)) hN hnonneg hderiv hmax oC q t ht
  have hden : 1 / 2 ≤ 1 - C * t / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hC.le]
  apply h.trans
  rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - C * t / 2)]
  linarith
end Poincare.acI
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M45
theorem yq5 {V W : Type*} [Qd V] [Qd W]
    {a T b : ℝ} {U : Set V}
    {f g : ℝ × V → W}
    (hf : Qf f (Ioc a T ×ˢ U))
    (hg : Qf g (Icc T b ×ˢ U))
    (hjoin : ∀ x ∈ U, f (T, x) = g (T, x)) :
    Qf (fun p : ℝ × V => if p.1 < T then f p else g p) (Ioc a b ×ˢ U) := by
  have yq6 : closure {p : ℝ × V | p.1 < T} ⊆ {p | p.1 ≤ T} :=
    closure_minimal (fun p h => (show p.1 < T from h).le)
      (isClosed_le continuous_fst continuous_const)
  have yq7 : closure {p : ℝ × V | ¬p.1 < T} ⊆ {p | T ≤ p.1} :=
    closure_minimal (fun _ h => le_of_not_gt h) (isClosed_le continuous_const continuous_fst)
  apply ContinuousOn.if
  · intro p hp
    have cW := continuous_fst.frontier_preimage_subset (Iio T) hp.2
    have heq : p.1 = T := by simpa only [frontier_Iio, mem_preimage, mem_singleton_iff] using cW
    simpa only [← heq] using hjoin p.2 hp.1.2
  · exact hf.mono fun p hp => ⟨⟨hp.1.1.1, yq6 hp.2⟩, hp.1.2⟩
  · exact hg.mono fun p hp => ⟨⟨yq7 hp.2, hp.1.1.2⟩, hp.1.2⟩
variable {V W : Type*} [Qb V] [Qe ℝ V]
  [Qb W] [Qe ℝ W]
theorem yqM {a T b : ℝ} (hTb : T < b) {U : Set V}
    (hU : IsOpen U) {f g : ℝ × V → W}
    (hf : Qq ℝ ∞ f (Ioc a T ×ˢ U))
    (hg : Qq ℝ ∞ g (Icc T b ×ˢ U))
    (hjoin : ∀ x ∈ U, f (T, x) = g (T, x)) (m : ℕ) :
    Qf (fun p : ℝ × V => iteratedFDeriv ℝ m
      (fun x => if p.1 < T then f (p.1, x) else g (p.1, x)) p.2)
      (Ioc a b ×ˢ U) := by
  have aO6 := (rH.cSA hf (uniqueDiffOn_Ioc a T) hU m).continuousOn
  have bq4 := (rH.cSA hg (uniqueDiffOn_Icc hTb) hU m).continuousOn
  have heq (x : V) (hx : x ∈ U) :
      iteratedFDeriv ℝ m (fun y => f (T, y)) x =
        iteratedFDeriv ℝ m (fun y => g (T, y)) x := by
    have h : (fun y => f (T, y)) =ᶠ[𝓝 x] (fun y => g (T, y)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hjoin y hy
    exact (h.iteratedFDeriv ℝ m).eq_of_nhds
  have h := yq5 aO6 bq4 heq
  apply h.congr
  intro p _
  by_cases ht : p.1 < T <;> simp [ht]
theorem yqV {a T b : ℝ} (hTb : T < b)
    {U : Set V} (hU : IsOpen U) {f g : ℝ × V → W}
    (hinterior : Qq ℝ ∞ (fun p => if p.1 < T then f p else g p) (Ioo a b ×ˢ U))
    (hg : Qq ℝ ∞ g (Icc T b ×ˢ U)) :
    Qq ℝ ∞ (fun p => if p.1 < T then f p else g p) (Ioc a b ×ˢ U) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  by_cases htb : t < b
  · exact (hinterior.contDiffAt ((isOpen_Ioo.prod hU).mem_nhds
      ⟨⟨ht.1, htb⟩, hx⟩)).contDiffWithinAt
  · have heq : t = b := le_antisymm ht.2 (le_of_not_gt htb)
    subst t
    have hT : {p : ℝ × V | T < p.1} ∈ 𝓝[Ioc a b ×ˢ U] (b, x) :=
      mem_nhdsWithin_of_mem_nhds
        ((continuous_fst.isOpen_preimage _ isOpen_Ioi).mem_nhds hTb)
    have hdomain : Icc T b ×ˢ U ∈ 𝓝[Ioc a b ×ˢ U] (b, x) := by
      filter_upwards [self_mem_nhdsWithin, hT] with p hp hpT
      exact ⟨⟨hpT.le, hp.1.2⟩, hp.2⟩
    have h := (hg (b, x) ⟨⟨hTb.le, le_rfl⟩, hx⟩).mono_of_mem_nhdsWithin hdomain
    apply h.congr_of_eventuallyEq
    · filter_upwards [hT] with p hp
      exact if_neg (not_lt_of_gt hp)
    · exact if_neg (not_lt_of_gt hTb)
end PoincareMT.M45
end
section
open scoped ContDiff
namespace PoincareMT.adY
theorem xg9 {C q epsilon : ℝ} (hq : 0 < q) (s : ℝ) :
    Qg (aPf C q epsilon)
      (q / s ^ 2 * aPf C q epsilon s) s := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) (s / q)
  simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero,
    mul_one, Polynomial.eval_pow, Polynomial.eval_X] at h
  convert! (h.comp s ((hasDerivAt_id s).div_const q)).const_mul (C * epsilon) using 1
  simp only [aPf, inv_div]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [hq.ne', hs]
theorem gGR {C q epsilon : ℝ} (hq : 0 < q) (s : ℝ) :
    deriv (aPf C q epsilon) s = q / s ^ 2 * aPf C q epsilon s :=
  (xg9 hq s).deriv
theorem xha {C q epsilon : ℝ} (hq : 0 < q) (s : ℝ) :
    Qg (deriv (aPf C q epsilon))
      ((q ^ 2 / s ^ 4 - 2 * q / s ^ 3) * aPf C q epsilon s) s := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul
    (Polynomial.X ^ 2 : Polynomial ℝ) (s / q)
  simp only [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X] at h
  norm_num at h
  have hcomp := (h.comp s ((hasDerivAt_id s).div_const q)).const_mul
    (C * epsilon / q)
  have heq : deriv (aPf C q epsilon) =
      fun x => C * epsilon / q * ((x / q)⁻¹ ^ 2 * expNegInvGlue (x / q)) := by
    funext x
    rw [gGR hq]
    dsimp [aPf]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp [hq.ne', hx]
  rw [heq]
  convert! hcomp using 1
  · simp only [Function.comp_apply, id_eq, inv_pow]
  simp only [aPf]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp [hq.ne', hs]
theorem jR8 {C q epsilon : ℝ} (hq : 0 < q) (s : ℝ) :
    deriv (deriv (aPf C q epsilon)) s =
      (q ^ 2 / s ^ 4 - 2 * q / s ^ 3) * aPf C q epsilon s :=
  (xha hq s).deriv
end PoincareMT.adY
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.M32
theorem jPg
    {𝕜 : Type*} [Jd 𝕜]
    {E F G : Type*}
    [Qb E] [Qe 𝕜 E]
    [Qb F] [Qe 𝕜 F]
    [Qb G] [Qe 𝕜 G]
    {f : G × E → F} {J : Set G} {U V : Set E} {n : ℕ∞ω}
    (hf : Qq 𝕜 n f (J ×ˢ V)) (hJ : UniqueDiffOn 𝕜 J)
    (hV : IsOpen V) (hVU : V ⊆ U) {t : G} (ht : t ∈ J)
    {x : E} (hx : x ∈ V) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (fun y => f (t, y)) x =
      (iteratedFDerivWithin 𝕜 i f (J ×ˢ U) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr 𝕜 G E) := by
  have aKF : (J ×ˢ V) =ᶠ[𝓝 (t, x)] (J ×ˢ U) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hV.mem_nhds hx)] with z hz
    exact propext ⟨fun h => ⟨h.1, hVU h.2⟩, fun h => ⟨h.1, hz⟩⟩
  rw [← iteratedFDerivWithin_congr_set aKF i]
  exact flM hf hJ hV ht hx hi
end PoincareMT.M32
end
section
open Set
universe u v
namespace PoincareMT.M32
theorem xUl
    {M : Type u} {X : Type v} [Qd M] [Qd X]
    {U K : Set M} (hU : IsOpen U) (hKU : K ⊆ U) (e : U ≃ₜ X × ℝ)
    (h : X → ℝ) (hh : Qv h) (hint : (interior K).Nonempty)
    (cW : e '' ((Subtype.val : U → M) ⁻¹' frontier K) ⊆
      {z | z.2 = h z.1}) : ¬ Qp K := by
  let shear : (X × ℝ) ≃ₜ X × ℝ :=
    { toFun := fun z => (z.1, z.2 - h z.1)
      invFun := fun z => (z.1, z.2 + h z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hh.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hh.comp continuous_fst)) }
  apply pO3 hU hKU (e.trans shear) (a := 0) hint
  rintro z ⟨y, hy, rfl⟩
  change (e y).2 - h (e y).1 = 0
  exact sub_eq_zero.mpr (cW ⟨y, hy, rfl⟩)
end PoincareMT.M32
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aho
open RiemannianMetric
theorem x0V {κ ρ L : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    ∃ cnU : ℝ, 1 < cnU ∧ ∀ c : ℝ, 1 < c → c < cnU →
      ∀ r ∈ Icc ρ L,
        (3 / 4 : ℝ) * c ^ 6 < akE 3 κ (r / c ^ 2) / akE 3 κ r := by
  have ae3 : ∀ᶠ c : ℝ in 𝓝 1, ∀ r ∈ Icc ρ L,
      (3 / 4 : ℝ) * c ^ 6 < akE 3 κ (r / c ^ 2) / akE 3 κ r := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hrpos : 0 < r := hρ.trans_le hr.1
    have hnum : Jb (fun p : ℝ × ℝ => akE 3 κ (p.2 / p.1 ^ 2)) (1, r) :=
      (jnN 3 κ).continuousAt.comp
        (continuousAt_snd.div (continuousAt_fst.pow 2) (by norm_num))
    have hden : Jb (fun p : ℝ × ℝ => akE 3 κ p.2) (1, r) :=
      (jnN 3 κ).continuousAt.comp continuousAt_snd
    have hcont := hnum.div hden (bl1 (by norm_num) hκ hrpos).ne'
    have hleft : Jb (fun p : ℝ × ℝ => (3 / 4 : ℝ) * p.1 ^ 6) (1, r) :=
      continuousAt_const.mul (continuousAt_fst.pow 6)
    have hvalue : (3 / 4 : ℝ) * (1 : ℝ) ^ 6 -
        akE 3 κ (r / (1 : ℝ) ^ 2) / akE 3 κ r < 0 := by
      simp only [one_pow, mul_one, div_one, div_self
        (bl1 (n := 3) (by norm_num) hκ hrpos).ne']
      norm_num
    simpa only [Pi.sub_apply, Pi.div_apply, sub_lt_zero] using
      (hleft.sub hcont).eventually (Iio_mem_nhds hvalue)
  obtain ⟨δ, hδ, lZ⟩ := Metric.eventually_nhds_iff.mp ae3
  refine ⟨1 + δ / 2, by linarith, ?_⟩
  intro c hc aNQ
  apply lZ
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc)]
  linarith
end PoincareMT.aho
end
section
open Set
theorem ContinuousOn.wNR
    {f : ℝ → ℝ} {a b A B R : ℝ}
    (hf : Qf f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hA : 0 ≤ A) (hB : 0 < B) (hRB : R ≤ B) (oC : f a ≤ B)
    (hderiv : ∀ t ∈ Ioo a b, R ≤ f t → deriv f t ≤ A * (f t) ^ 2)
    (htime : 4 * A * B * (b - a) < 1) :
    ∀ t ∈ Icc a b, f t < 2 * B := by
  intro t ht
  by_contra abo
  obtain ⟨sigma, oO, gF4, aeP⟩ :=
    (hf.mono (Icc_subset_Icc_right ht.2)).pt9 ht.1
      (oC.trans (by linarith : B ≤ 2 * B)) (le_of_not_gt abo)
  have ebJ : Qf f (Icc a sigma) :=
    hf.mono (Icc_subset_Icc_right (oO.2.trans ht.2))
  have oW : (Icc a sigma ∩ f ⁻¹' {B}).Nonempty := by
    obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc oO.1 ebJ
      ⟨oC, by rw [gF4]; linarith⟩
    exact ⟨s, hs, hfs⟩
  have hcompact : Qp (Icc a sigma ∩ f ⁻¹' {B}) :=
    isCompact_Icc.of_isClosed_subset
      (ebJ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨alpha, aal⟩ := hcompact.exists_isGreatest oW
  have d5P : a ≤ alpha := aal.1.1.1
  have lPK : alpha ≤ sigma := aal.1.1.2
  have wYh : f alpha = B := aal.1.2
  have pwb : sigma ≤ b := oO.2.trans ht.2
  have hinterior : interior (Icc alpha sigma) ⊆ Ioo a b := by
    rw [interior_Icc]
    intro s hs
    exact ⟨d5P.trans_lt hs.1, hs.2.trans_le pwb⟩
  have hbound : ∀ s ∈ interior (Icc alpha sigma), deriv f s ≤ 4 * A * B ^ 2 := by
    intro s hs
    have hs' : s ∈ Ioo alpha sigma := by simpa only [interior_Icc] using hs
    have hlo : B < f s := by
      by_contra nW
      obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hs'.2.le
        (ebJ.mono (Icc_subset_Icc_left (d5P.trans hs'.1.le)))
        ⟨le_of_not_gt nW, by rw [gF4]; linarith⟩
      have hra : r ≤ alpha := aal.2
        ⟨⟨d5P.trans (hs'.1.le.trans hr.1), hr.2⟩, hfr⟩
      exact (not_le_of_gt (hs'.1.trans_le hr.1)) hra
    have hup : f s < 2 * B := aeP s ⟨d5P.trans hs'.1.le, hs'.2⟩
    calc
      deriv f s ≤ A * (f s) ^ 2 := hderiv s (hinterior hs) (hRB.trans hlo.le)
      _ ≤ A * (2 * B) ^ 2 := mul_le_mul_of_nonneg_left (by
        simpa only [pow_two] using mul_self_le_mul_self (hB.le.trans hlo.le) hup.le) hA
      _ = 4 * A * B ^ 2 := by ring
  have hgrowth := (convex_Icc alpha sigma).image_sub_le_mul_sub_of_deriv_le
    (hf.mono (Icc_subset_Icc d5P pwb)) (hd.mono hinterior) hbound
    alpha ⟨le_rfl, lPK⟩ sigma ⟨lPK, le_rfl⟩ lPK
  have uj : 4 * A * B ^ 2 * (sigma - alpha) ≤ 4 * A * B ^ 2 * (b - a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have cQ := mul_lt_mul_of_pos_right htime hB
  rw [gF4, wYh] at hgrowth
  nlinarith [hgrowth.trans uj]
end
section
open Set
theorem ContinuousOn.jPN
    {A B : Type*} [ConditionallyCompleteLinearOrder A] [DenselyOrdered A]
    [Qd A] [OrderTopology A]
    [LinearOrder B] [Qd B] [OrderClosedTopology B]
    {f : A → B} {a b : A} (hf : Qf f (Icc a b))
    (hab : a ≤ b) {c : B} (ha : f a ≤ c) (hb : c < f b) :
    ∃ t ∈ Ico a b, f t = c ∧ ∀ s ∈ Ioc t b, c < f s := by
  have hne : (Icc a b ∩ f ⁻¹' {c}).Nonempty := by
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf ⟨ha, hb.le⟩
    exact ⟨t, ht, hft⟩
  have hcompact : Qp (Icc a b ∩ f ⁻¹' {c}) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht⟩ := hcompact.exists_isGreatest hne
  have htb : t < b := by
    have hne : t ≠ b := by
      intro h
      have he : f b = c := h ▸ ht.1.2
      exact (ne_of_gt hb) he
    exact lt_of_le_of_ne ht.1.1.2 hne
  refine ⟨t, ⟨ht.1.1.1, htb⟩, ht.1.2, ?_⟩
  intro s hs
  by_contra hsc
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hs.2
    (hf.mono (Icc_subset_Icc_left (ht.1.1.1.trans hs.1.le)))
    ⟨le_of_not_gt hsc, hb.le⟩
  have hrt := ht.2 ⟨⟨(ht.1.1.1.trans hs.1.le).trans hr.1, hr.2⟩, hfr⟩
  exact (not_lt_of_ge hrt) (hs.1.trans_le hr.1)
end
section
open Set Topology
open scoped Manifold ContDiff
namespace OpenPartialHomeomorph
variable {𝕜 : Type*} [Jd 𝕜]
  {E : Type*} [Qb E] [Qe 𝕜 E]
  {H : Type*} [Qd H] (I : Jc 𝕜 E H)
  (e : Qi H H) {U : Set H} (hU : IsOpen U) [Nonempty U]
  {n : ℕ∞ω}
theorem wYq (he : Qr I I n e e.source)
    (htarget : e.target ⊆ U) :
    let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    Qr I I n (e.dEy hU) (e.dEy hU).source := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  rw [pv9 e hU htarget]
  have hc : Qx I I n (Subtype.val : U → H) :=
    contMDiff_isOpenEmbedding (I := I) hU.isOpenEmbedding_subtypeVal
  have hi := contMDiffOn_isOpenEmbedding_symm (I := I) (n := n)
    hU.isOpenEmbedding_subtypeVal
  have hcomp := he.comp hc.contMDiffOn (fun _ hx => hx)
  have akj := hi.comp hcomp (fun x hx =>
    (show e (x : H) ∈ range (Subtype.val : U → H) from
      ⟨⟨e (x : H), htarget (e.map_source hx)⟩, rfl⟩))
  simpa only [dEy, coe_trans,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply] using akj
end OpenPartialHomeomorph
end
section
open Set
namespace OpenPartialHomeomorph
variable {X Y : Type*} [Qd X] [Qd Y]
  (e : Qi X Y)
theorem wSL {S : Set X} (hS : S ⊆ e.source) :
    e '' interior S = interior (e '' S) := by
  have hi := ((OpenPartialHomeomorph.brh.dUd e) hS).interior
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (hi.apply_mem_iff (hS (interior_subset hx))).mpr hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    exact ⟨x, (hi.apply_mem_iff (hS hx)).mp hy, rfl⟩
theorem puq {S T : Set X}
    (hS : S ⊆ e.source) (hT : T ⊆ e.source) :
    e '' (S \ T) = e '' S \ e '' T := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro ⟨z, hz, he⟩
    exact hxT ((e.injOn (hT hz) (hS hxS) he) ▸ hz)
  · rintro ⟨⟨x, hx, rfl⟩, hnot⟩
    exact ⟨x, ⟨hx, fun ht => hnot ⟨x, ht, rfl⟩⟩, rfl⟩
theorem pur {S T : Set X}
    (hS : S ⊆ e.source) (hT : T ⊆ e.source) :
    e '' (S ∩ frontier T) = e '' S ∩ frontier (e '' T) := by
  have hf := ((OpenPartialHomeomorph.brh.dUd e) hT).frontier
  ext y
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    exact ⟨⟨x, hxS, rfl⟩, (hf.apply_mem_iff (hS hxS)).mpr hxT⟩
  · rintro ⟨⟨x, hxS, rfl⟩, hxT⟩
    exact ⟨x, ⟨hxS, (hf.apply_mem_iff (hS hxS)).mp hxT⟩, rfl⟩
end OpenPartialHomeomorph
end
section
open scoped ContDiff
namespace Real
variable {E : Type*} [Qb E] [Qe ℝ E]
noncomputable def cBW (a b : ℝ) (z : E) (s : ℝ) : E :=
  smoothTransition ((s - a) / (b - a)) • z
theorem wUt (a b : ℝ) (z : E) (s : ℝ) :
    ‖cBW a b z s‖ ≤ ‖z‖ := by
  rw [cBW, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg z) (smoothTransition.le_one _)
theorem wUv (a b : ℝ) (z : E) : cBW a b z a = 0 := by
  simp [cBW]
theorem wUw {a b : ℝ} (hab : a ≠ b) (z : E) :
    cBW a b z b = z := by
  simp [cBW, sub_ne_zero.mpr hab.symm]
theorem wUy (a b : ℝ) (z : E) :
    Qw ℝ ∞ (cBW a b z) := by
  exact ((smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_id.sub contDiff_const).div_const _)).smul contDiff_const
theorem puR (a b : ℝ) (z : E) (s : ℝ) :
    Qg (cBW a b z)
      ((deriv smoothTransition ((s - a) / (b - a)) / (b - a)) • z) s := by
  have ht := (smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
    (by simp)
  have harg := ((hasDerivAt_id s).sub_const a).div_const (b - a)
  change Qg (fun r => smoothTransition ((r - a) / (b - a)) • z) _ s
  simpa only [Function.comp_apply, id_eq, one_div, div_eq_mul_inv,
    one_mul] using
    ((ht _).hasDerivAt.comp s harg).smul_const z
theorem wUB {a b C : ℝ} (hab : a < b)
    (hC : ∀ x : ℝ, |deriv smoothTransition x| ≤ C) (z : E) (s : ℝ) :
    ‖deriv (cBW a b z) s‖ ≤ (C / (b - a)) * ‖z‖ := by
  rw [(puR a b z s).deriv, norm_smul, Real.norm_eq_abs,
    abs_div, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hC _) (sub_pos.mpr hab).le) (norm_nonneg z)
end Real
end
section
open Set Filter
open scoped Topology NNReal
theorem wYs
    {E : Type*} [Qb E] [Qe ℝ E]
    {f : ℝ → E} {a b C : ℝ} (hC : 0 ≤ C)
    (hf : Qf f (Ico a b))
    (hd : ∀ t ∈ Ioo a b, Qy ℝ f t)
    (hb : ∀ t ∈ Ioo a b, ‖deriv f t‖ ≤ C) :
    Qz ⟨C, hC⟩ f (Ico a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  let u := (max s t + b) / 2
  have hsu : s ≤ u := by dsimp [u]; linarith [le_max_left s t, max_lt hs.2 ht.2]
  have htu : t ≤ u := by dsimp [u]; linarith [le_max_right s t, max_lt hs.2 ht.2]
  have hub : u < b := by dsimp [u]; linarith [max_lt hs.2 ht.2]
  have hau : a < u := by
    dsimp [u]
    linarith [hs.1, le_max_left s t, max_lt hs.2 ht.2]
  have hsub : Icc a u ⊆ Ico a b := fun _ hv => ⟨hv.1, hv.2.trans_lt hub⟩
  have hsub' : Ioo a u ⊆ Ioo a b := fun _ hv => ⟨hv.1, hv.2.trans hub⟩
  change dist (f s) (f t) ≤ C * dist s t
  simpa only [dist_eq_norm, Real.norm_eq_abs] using
    lPO hau hC (hf.mono hsub)
      (fun v hv => hd v (hsub' hv)) (fun v hv => hb v (hsub' hv))
      ⟨ht.1, htu⟩ ⟨hs.1, hsu⟩
theorem LipschitzOnWith.pwe
    {E : Type*} [Qb E] [Je E]
    {f : ℝ → E} {a b : ℝ} {C : ℝ≥0} (hab : a < b)
    (hf : Qz C f (Ico a b)) :
    ∃ z : E, Tendsto f (𝓝[<] b) (𝓝 z) ∧
      ∀ t ∈ Ico a b, ‖f t - z‖ ≤ C * (b - t) := by
  have hc : Cauchy (𝓝[<] b) := cauchy_nhds.mono nhdsWithin_le_nhds
  obtain ⟨z, hz⟩ := cauchy_map_iff_exists_tendsto.mp
    (hc.map_of_le hf.uniformContinuousOn (le_principal_iff.mpr (Ico_mem_nhdsLT hab)))
  refine ⟨z, hz, ?_⟩
  intro t ht
  have hl : Tendsto (fun s => ‖f t - f s‖) (𝓝[<] b) (𝓝 ‖f t - z‖) :=
    (tendsto_const_nhds.sub hz).norm
  have hr : Tendsto (fun s : ℝ => (C : ℝ) * |t - s|)
      (𝓝[<] b) (𝓝 ((C : ℝ) * |t - b|)) :=
    tendsto_const_nhds.mul
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).abs
  have h := le_of_tendsto_of_tendsto hl hr (show ∀ᶠ s in 𝓝[<] b,
      ‖f t - f s‖ ≤ (C : ℝ) * |t - s| from by
    filter_upwards [Ico_mem_nhdsLT hab] with s hs
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hf.dist_le_mul t ht s hs)
  simpa only [abs_of_neg (sub_neg.mpr ht.2), neg_sub] using h
theorem wYt
    {X E : Type*} [Qb E]
    {f : ℝ → X → E} {g : X → E} {a b C : ℝ} {K : Set X}
    (hab : a < b)
    (hbound : ∀ t ∈ Ico a b, ∀ x ∈ K, ‖f t x - g x‖ ≤ C * (b - t)) :
    Qn f g (𝓝[<] b) K := by
  have cQ : Tendsto (fun t : ℝ => C * (b - t)) (𝓝[<] b) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => C * (b - t)) b := by fun_prop
    simpa only [sub_self, mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Ico_mem_nhdsLT hab, cQ.eventually (gt_mem_nhds hε)] with t ht hεt
  intro x hx
  rw [dist_comm, dist_eq_norm]
  exact (hbound t ht x hx).trans_lt hεt
end
section
open Set Metric
namespace Metric
theorem psS
    {X : Type*} [Jq X] [ProperSpace X] (x : X)
    (aAt : ∀ R r ε : ℝ, 0 ≤ r → r ≤ R → 0 < ε →
      closedBall x R ⊆ thickening (R - r + ε) (closedBall x r))
    {f : X → ℝ} (hf : Qv f) (hfx : 0 < f x) :
    ∃ r : ℝ, 0 < r ∧ r ≤ (Real.sqrt (f x))⁻¹ ∧
      sSup (f '' ball x r) = r⁻¹ ^ 2 := by
  let R := (Real.sqrt (f x))⁻¹
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hfx)
  let S := fun r : ℝ => sSup (f '' closedBall x r)
  have hc : Qf S (Ici 0) :=
    wYy aAt hf
  have ad7 : Qf (fun r => r ^ 2 * S r) (Icc 0 R) :=
    (continuousOn_id.pow 2).mul (hc.mono (fun _ h => h.1))
  have hbase : f x ≤ S R := le_csSup
    ((isCompact_closedBall x R).bddAbove_image hf.continuousOn)
    (mem_image_of_mem f (mem_closedBall_self hR.le))
  have jg : R ^ 2 * f x = 1 := by
    dsimp [R]
    rw [inv_pow, Real.sq_sqrt hfx.le, inv_mul_cancel₀ hfx.ne']
  have j4 : 1 ≤ R ^ 2 * S R := by
    rw [← jg]
    exact mul_le_mul_of_nonneg_left hbase (sq_nonneg R)
  obtain ⟨r, hr, oW⟩ := intermediate_value_Icc hR.le ad7
    (show (1 : ℝ) ∈ Icc (0 ^ 2 * S 0) (R ^ 2 * S R) from ⟨by simp, j4⟩)
  have hrpos : 0 < r := by
    apply lt_of_le_of_ne hr.1
    intro he
    subst r
    norm_num at oW
  refine ⟨r, hrpos, hr.2, ?_⟩
  rw [wYz aAt hf hrpos]
  change S r = r⁻¹ ^ 2
  apply (mul_left_cancel₀ (pow_ne_zero 2 hrpos.ne'))
  calc
    r ^ 2 * S r = 1 := oW
    _ = r ^ 2 * r⁻¹ ^ 2 := by field_simp
end Metric
end
section
open scoped ContDiff BigOperators
open Poincare.Analysis.Calculus
theorem wYJ
    {𝕜 E F ι : Type*} [Jd 𝕜]
    [Qb E] [Qe 𝕜 E]
    [Qb F] [Qe 𝕜 F] [Fintype ι]
    (e : ι → E) (ell : ι → E →L[𝕜] 𝕜)
    (hframe : ∀ v : E, ∑ i, ell i v • e i = v)
    {f : E → F} {x : E} (m : ℕ) (hf : Qm 𝕜 (m + 1) f x) :
    ‖iteratedFDeriv 𝕜 (m + 1) f x‖ ≤
      ∑ i, ‖ContinuousLinearMap.smulRightL 𝕜 E F (ell i)‖ *
        ‖iteratedFDeriv 𝕜 m (fun y => fderiv 𝕜 f y (e i)) x‖ := by
  classical
  let L (i : ι) : F →L[𝕜] E →L[𝕜] F :=
    ContinuousLinearMap.smulRightL 𝕜 E F (ell i)
  have heq : fderiv 𝕜 f = fun y => ∑ i, L i (fderiv 𝕜 f y (e i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv 𝕜 f y v = ∑ i, ell i v • fderiv 𝕜 f y (e i)
    calc
      _ = fderiv 𝕜 f y (∑ i, ell i v • e i) := congrArg (fderiv 𝕜 f y) (hframe v).symm
      _ = _ := by simp only [map_sum, map_smul]
  have hs (i : ι) : Qm 𝕜 m (fun y => fderiv 𝕜 f y (e i)) x :=
    (hf.fderiv_right (m := (m : ℕ∞ω)) (by simp)).clm_apply contDiffAt_const
  calc
    _ = ‖iteratedFDeriv 𝕜 m (fderiv 𝕜 f) x‖ := norm_iteratedFDeriv_fderiv.symm
    _ = ‖iteratedFDeriv 𝕜 m (fun y => ∑ i, L i (fderiv 𝕜 f y (e i))) x‖ :=
      congrArg (fun h => ‖iteratedFDeriv 𝕜 m h x‖) heq
    _ ≤ ∑ i, ‖iteratedFDeriv 𝕜 m (fun y => L i (fderiv 𝕜 f y (e i))) x‖ :=
      fl1 Finset.univ m
        (fun i _ => (L i).contDiff.contDiffAt.comp x (hs i))
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (L i).norm_iteratedFDeriv_comp_left (hs i) (le_refl _)
end
section
open Set Filter
open scoped ContDiff Topology
theorem jPg
    {𝕜 : Type*} [Jd 𝕜]
    {E F G : Type*}
    [Qb E] [Qe 𝕜 E]
    [Qb F] [Qe 𝕜 F]
    [Qb G] [Qe 𝕜 G]
    {f : G × E → F} {J : Set G} {U V : Set E} {n : ℕ∞ω}
    (hf : Qq 𝕜 n f (J ×ˢ V)) (hJ : UniqueDiffOn 𝕜 J)
    (hV : IsOpen V) (hVU : V ⊆ U) {t : G} (ht : t ∈ J)
    {x : E} (hx : x ∈ V) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv 𝕜 i (fun y => f (t, y)) x =
      (iteratedFDerivWithin 𝕜 i f (J ×ˢ U) (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr 𝕜 G E) := by
  have aKF : (J ×ˢ V) =ᶠ[𝓝 (t, x)] (J ×ˢ U) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hV.mem_nhds hx)] with z hz
    exact propext ⟨fun h => ⟨h.1, hVU h.2⟩, fun h => ⟨h.1, hz⟩⟩
  rw [← iteratedFDerivWithin_congr_set aKF i]
  exact flM hf hJ hV ht hx hi
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff
theorem ContDiffAt.a77
    {𝕜 E F I J : Type*} [Jd 𝕜]
    [Qb E] [Qe 𝕜 E]
    [Qb F] [Qe 𝕜 F]
    [Fintype I] [Fintype J]
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {n : ℕ∞ω} {f : E → I → J → F} {x : E}
    (hf : ∀ i j, Qm 𝕜 n (fun y => f y i j) x) :
    Qm 𝕜 n (fun y => ContinuousLinearMap.a77
      (p := p) (q := q) (𝕜 := 𝕜) (f y)) x := by
  let L : (I → J → F) →L[𝕜]
      (PiLp p fun _ : I => 𝕜) →L[𝕜] (PiLp q fun _ : J => 𝕜) →L[𝕜] F :=
    ContinuousLinearMap.a77
  exact L.contDiff.contDiffAt.comp x (contDiffAt_pi.2 (fun i => contDiffAt_pi.2 (hf i)))
theorem ContDiffAt.ewk
    {E F G : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F]
    [Qb G] [Qe ℝ G]
    {f : E → F} {B : F → F →L[ℝ] F →L[ℝ] G} {x : E}
    (hf : Qm ℝ ∞ f x) (hB : Qm ℝ ∞ B (f x)) :
    Qm ℝ ∞ (fun y => (B (f y)).bilinearComp
      (fderiv ℝ f y) (fderiv ℝ f y)) x := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have h₁ := ((hB.comp x hf).clm_comp hd)
  let A := (ContinuousLinearMap.flipₗᵢ ℝ E F G).toContinuousLinearEquiv.toContinuousLinearMap
  let D := (ContinuousLinearMap.flipₗᵢ ℝ E E G).toContinuousLinearEquiv.toContinuousLinearMap
  have h₂ := A.contDiff.contDiffAt.comp x h₁
  have h₃ := h₂.clm_comp hd
  exact D.contDiff.contDiffAt.comp x h₃
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff BigOperators
open Poincare.Analysis.Calculus
theorem irb
    {p q : ENNReal} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {𝕜 I J E F : Type*} [Jd 𝕜]
    [Fintype I] [Fintype J]
    [Qb E] [Qe 𝕜 E]
    [Qb F] [Qe 𝕜 F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (f : E → I → J → F) (x : E),
      (∀ i j, Qm 𝕜 m (fun y => f y i j) x) →
      ∀ A : ℝ, (∀ i j, ‖iteratedFDeriv 𝕜 m (fun y => f y i j) x‖ ≤ A) →
      ‖iteratedFDeriv 𝕜 m (fun y =>
        ContinuousLinearMap.a77 (p := p) (q := q) (𝕜 := 𝕜)
          (f y)) x‖ ≤ C * A := by
  classical
  let L : I × J → F →L[𝕜]
      (PiLp p fun _ : I => 𝕜) →L[𝕜] (PiLp q fun _ : J => 𝕜) →L[𝕜] F := fun ij =>
    (ContinuousLinearMap.smulRightL 𝕜 (PiLp p (fun _ : I => 𝕜))
      ((PiLp q fun _ : J => 𝕜) →L[𝕜] F) (PiLp.proj p (fun _ : I => 𝕜) ij.1)).comp
      (ContinuousLinearMap.smulRightL 𝕜 (PiLp q (fun _ : J => 𝕜)) F
        (PiLp.proj q (fun _ : J => 𝕜) ij.2))
  refine ⟨∑ ij : I × J, ‖L ij‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩
  intro m f x hs A hb
  have heq : (fun y =>
      ContinuousLinearMap.a77 (p := p) (q := q) (𝕜 := 𝕜)
        (f y)) = (fun y => ∑ ij : I × J, L ij (f y ij.1 ij.2)) := by
    funext y
    rw [ContinuousLinearMap.pwj, Fintype.sum_prod_type]
    rfl
  rw [heq]
  calc
    _ ≤ ∑ ij : I × J, ‖iteratedFDeriv 𝕜 m (fun y => L ij (f y ij.1 ij.2)) x‖ :=
      fl1 Finset.univ m
        (fun ij _ => (L ij).contDiff.contDiffAt.comp x (hs ij.1 ij.2))
    _ ≤ ∑ ij : I × J, ‖L ij‖ * A := by
      apply Finset.sum_le_sum
      intro ij _
      exact ((L ij).norm_iteratedFDeriv_comp_left (hs ij.1 ij.2) (le_refl _)).trans
        (mul_le_mul_of_nonneg_left (hb ij.1 ij.2) (norm_nonneg _))
    _ = _ := (Finset.sum_mul ..).symm
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
section Topological
variable {E : Type*} [Qd E] {U : Set E} (hU : IsOpen U) [Nonempty U]
theorem cBV :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ p q : U, chartAt E p = chartAt E q := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p q
  rfl
theorem gFF :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ p : U, (chartAt E p).target = U := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p
  change (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : U → E)).target = U
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe]
theorem flO :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ p q : U, (chartAt E p).symm (q : E) = q := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p q
  exact hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _
theorem pwc :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ (p : U) (x : E), x ∈ U → ((chartAt E p).symm x : E) = x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p x hx
  exact congrArg Subtype.val (flO hU p ⟨x, hx⟩)
end Topological
variable {𝕜 : Type*} [Jd 𝕜]
    {E : Type*} [Qb E] [Qe 𝕜 E]
    {U : Set E} (hU : IsOpen U) [Nonempty U]
theorem gFO :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    ∀ p : U, (extChartAt 𝓘(𝕜, E) p).target = U := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  intro p
  rw [extChartAt_target, gFF hU]
  simp
theorem fVH :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
    ∀ (p : U) (x : E), x ∈ U →
      mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (extChartAt 𝓘(𝕜, E) p).symm x =
        ContinuousLinearMap.id 𝕜 E := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  intro p x hx
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓘(𝕜, E)) (x := (⟨x, hx⟩ : U))
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  exact hd
theorem ise :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
    ∀ (p : U) (x : E), x ∈ U →
      Qs 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (extChartAt 𝓘(𝕜, E) p).symm x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  intro p x hx
  have hh := contMDiffOn_extChartAt_symm (I := 𝓘(𝕜, E)) (n := ∞) p
  rw [gFO hU] at hh
  exact (hh x hx).contMDiffAt (hU.mem_nhds hx)
theorem lOW
    {F H N : Type*} [Qb F] [Qe 𝕜 F]
    [Qd H] [Qd N]
    (I : Jc 𝕜 F H) [Qh H N]
    {e : E → N} {x : U} (he : Jf 𝓘(𝕜, E) I e (x : E)) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    mfderiv 𝓘(𝕜, E) I (fun y : U => e y) x = mfderiv 𝓘(𝕜, E) I e (x : E) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓘(𝕜, E)) (n := ∞)
  have hc : Jf 𝓘(𝕜, E) 𝓘(𝕜, E) (Subtype.val : U → E) x :=
    (contMDiff_isOpenEmbedding (I := 𝓘(𝕜, E)) (n := ∞)
      hU.isOpenEmbedding_subtypeVal).mdifferentiable (by simp) x
  have hh := mfderiv_comp x he hc
  rw [eT1 hU] at hh
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg (fun A => A v) hh
end
section
open Set Filter
open scoped ContDiff Topology
namespace Real.smoothTransition
theorem wYW (x : ℝ) :
    1 - smoothTransition x = smoothTransition (1 - x) := by
  have hne := (pos_denom x).ne'
  unfold smoothTransition
  rw [show 1 - (1 - x) = x by ring, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x)]
  field_simp
  ring
theorem pwl
    {E : Type*} [Qb E] [Qe ℝ E]
    {ρ : E → ℝ} (hρ : Qw ℝ ∞ ρ) {K : Set E} (hK : Qp K) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q : ℝ, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun y => smoothTransition (ρ y + q)) x‖ ≤ C := by
  cases m with
  | zero =>
      refine ⟨1, le_rfl, fun q x _ => ?_⟩
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (nonneg _)] using
        le_one (ρ x + q)
  | succ m =>
      obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
      let R := max A 0 + 2
      have hRA : A + 2 ≤ R := by dsimp [R]; linarith [le_max_left A 0]
      let f : ℝ × E → ℝ := fun p => smoothTransition (ρ p.2 + p.1)
      have hf : Qw ℝ ∞ f :=
        Real.smoothTransition.contDiff.comp ((hρ.comp contDiff_snd).add contDiff_fst)
      have hj : Qf
          (fun p : ℝ × E => iteratedFDeriv ℝ (m + 1) (fun y => f (p.1, y)) p.2)
          (Icc (-R) R ×ˢ K) :=
        (hf.contDiffOn.c2C (U := univ) (S := univ)
          isOpen_univ (m + 1)).continuousOn.mono (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hj
      refine ⟨max C 1, le_max_right _ _, fun q x hx => ?_⟩
      by_cases hq : q ∈ Icc (-R) R
      · exact (hC (q, x) ⟨hq, hx⟩).trans (le_max_left _ _)
      have hAx : |ρ x| ≤ A := hA x hx
      simp only [mem_Icc, not_and_or, not_le] at hq
      rcases hq with hq | hq
      · have hlt : ρ x + q < 0 := by linarith [(abs_le.mp hAx).2]
        have heq : (fun y => smoothTransition (ρ y + q)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt (hρ.continuous.add continuous_const)
            continuous_const).mem_nhds hlt] with y hy
          exact zero_of_nonpos hy.le
        rw [(heq.iteratedFDeriv (𝕜 := ℝ) (m + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
      · have hlt : 1 < ρ x + q := by linarith [(abs_le.mp hAx).1]
        have heq : (fun y => smoothTransition (ρ y + q)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const
            (hρ.continuous.add continuous_const)).mem_nhds hlt] with y hy
          exact one_of_one_le hy.le
        rw [(heq.iteratedFDeriv (𝕜 := ℝ) (m + 1)).eq_of_nhds,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, norm_zero]
        exact zero_le_one.trans (le_max_right _ _)
theorem wYX
    {E : Type*} [Qb E] [Qe ℝ E]
    {ρ : E → ℝ} (hρ : Qw ℝ ∞ ρ) {K : Set E} (hK : Qp K) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ m, ∀ q : ℝ, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (fun y => smoothTransition (ρ y + q)) x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun y => 1 - smoothTransition (ρ y + q)) x‖ ≤ C := by
  choose C hC hbC using fun j => pwl hρ hK j
  choose D hD hbD using fun j => pwl hρ.neg hK j
  let G := ∑ j ∈ Finset.range (m + 1), max (C j) (D j)
  have hG (j : ℕ) (hj : j ≤ m) : max (C j) (D j) ≤ G :=
    Finset.single_le_sum (fun i _ => (zero_le_one.trans (hC i)).trans (le_max_left _ _))
      (by simpa using hj)
  refine ⟨G, (hC 0).trans ((le_max_left _ _).trans (hG 0 (Nat.zero_le m))), ?_⟩
  intro j hj q x hx
  refine ⟨(hbC j q x hx).trans ((le_max_left _ _).trans (hG j hj)), ?_⟩
  have heq : (fun y => 1 - smoothTransition (ρ y + q)) =
      fun y => smoothTransition (-ρ y + (1 - q)) := by
    funext y
    rw [wYW]
    congr 1
    ring
  rw [heq]
  exact (hbD j (1 - q) x hx).trans ((le_max_right _ _).trans (hG j hj))
end Real.smoothTransition
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff RealInnerProductSpace
variable {E : Type*} [Qb E] [Ja ℝ E]
  {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
theorem gFp {m : ℕ∞ω} (q : sphere (0 : E) 1) :
    Qx (𝓡 n) (𝓡 n) m (chartAt (Qa ℝ (Fin n)) q).symm := by
  have ht : (chartAt (Qa ℝ (Fin n)) q).target = univ :=
    stereographic'_target (-q)
  rw [← contMDiffOn_univ, ← ht]
  exact contMDiffOn_chart_symm
theorem wYU (q : sphere (0 : E) 1)
    (x a b : Qa ℝ (Fin n)) :
    inner ℝ (fderiv ℝ (fun y => ((chartAt (Qa ℝ (Fin n)) q).symm y : E)) x a)
      (fderiv ℝ (fun y => ((chartAt (Qa ℝ (Fin n)) q).symm y : E)) x b) =
        16 / (‖x‖ ^ 2 + 4) ^ 2 * inner ℝ a b := by
  let v : sphere (0 : E) 1 := -q
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] Qa ℝ (Fin n) :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  let L : Qa ℝ (Fin n) →ₗᵢ[ℝ] E :=
    (ℝ ∙ (v : E))ᗮ.subtypeₗᵢ.comp U.symm.toLinearIsometry
  have heq : (fun y => ((chartAt (Qa ℝ (Fin n)) q).symm y : E)) =
      (fun y => stereoInvFunAux (v : E) (L y)) := by
    funext y
    change ((stereographic' n v).symm y : E) = stereoInvFunAux (v : E) (L y)
    simpa [stereoInvFunAux, smul_add, L, U] using stereographic'_symm_apply v y
  rw [heq]
  apply wYr L (v : E)
    (norm_eq_of_mem_sphere v)
  intro a
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (U.symm a).property
theorem jPZ (q : sphere (0 : E) 1)
    (x a b : Qa ℝ (Fin n)) :
    @inner ℝ E _
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (fun z : sphere (0 : E) 1 => (z : E))
        ((chartAt (Qa ℝ (Fin n)) q).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x a))
      (mfderiv (𝓡 n) 𝓘(ℝ, E) (fun z : sphere (0 : E) 1 => (z : E))
        ((chartAt (Qa ℝ (Fin n)) q).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x b)) =
      16 / (‖x‖ ^ 2 + 4) ^ 2 * inner ℝ a b := by
  have he (a : Qa ℝ (Fin n)) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) (fun z : sphere (0 : E) 1 => (z : E))
        ((chartAt (Qa ℝ (Fin n)) q).symm x)
        (mfderiv (𝓡 n) (𝓡 n) (chartAt (Qa ℝ (Fin n)) q).symm x a) =
      fderiv ℝ (fun y => ((chartAt (Qa ℝ (Fin n)) q).symm y : E)) x a := by
    have hc := mfderiv_comp x
      ((contMDiff_coe_sphere (n := n) (m := ∞)
        ((chartAt (EuclideanSpace ℝ (Fin n)) q).symm x)).mdifferentiableAt (by simp))
      ((gFp (m := ∞) q x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact (congrArg (fun A => A a) hc).symm
  rw [he, he]
  exact wYU q x a b
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Topology BigOperators
namespace MeasureTheory
theorem wXT
    {X F ι : Type*} [Qd X] [Qt X] [OpensMeasurableSpace X]
    [Qb F] [Qe ℝ F] [Fintype ι]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} (hU : IsOpen U) (q : F →L[ℝ] Qa ℝ ι)
    {φ : X → ℝ} (hφ : Qv φ) (hφc : Qj φ) (hφU : tsupport φ ⊆ U)
    {f : ℕ → X → F} {f₀ : X → F} (hf : ∀ k, Qf (f k) U)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ k x, x ∈ tsupport φ → ‖f k x‖ ≤ B)
    (hpoint : ∀ x ∈ tsupport φ, Tendsto (fun k => f k x) atTop (𝓝 (f₀ x))) :
    Tendsto (fun k => ∑ i, ∫ x, (φ x * q (f k x) i) ^ 2 ∂μ) atTop
      (𝓝 (∑ i, ∫ x, (φ x * q (f₀ x) i) ^ 2 ∂μ)) := by
  let C : ℝ := (‖q‖ * B) ^ 2
  have hC0 : 0 ≤ ‖q‖ * B := mul_nonneg (norm_nonneg _) hB
  have wXU : Qj (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have wXV : tsupport (fun x => φ x ^ 2) ⊆ U := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ)).trans hφU
  have fIy : Integrable (fun x => φ x ^ 2 * C) μ :=
    ewo hU ((hφ.pow 2).continuousOn) wXU wXV continuousOn_const
  apply tendsto_finsetSum
  intro i _hi
  apply tendsto_integral_of_dominated_convergence (fun x => φ x ^ 2 * C)
  · intro k
    have hc : Qf (fun x => q (f k x) i) U :=
      (EuclideanSpace.proj i : Qa ℝ ι →L[ℝ] ℝ).continuous.comp_continuousOn
        (q.continuous.comp_continuousOn (hf k))
    have hw : Qv (fun x => φ x * q (f k x) i) :=
      (hφ.continuousOn.mul hc).continuous_of_tsupport_subset hU
        (tsupport_mul_subset_left.trans hφU)
    exact (hw.pow 2).aestronglyMeasurable
  · exact fIy
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hc : |q (f k x) i| ≤ ‖q‖ * B :=
        (PiLp.norm_apply_le (q (f k x)) i).trans
          ((q.le_opNorm (f k x)).trans
            (mul_le_mul_of_nonneg_left (hbound k x hx) (norm_nonneg _)))
      have hs : q (f k x) i ^ 2 ≤ C :=
        sq_le_sq.mpr (hc.trans (le_of_eq (abs_of_nonneg hC0).symm))
      rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
        norm_zero, le_refl]
  · apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hc : Tendsto (fun k => q (f k x) i) atTop (𝓝 (q (f₀ x) i)) :=
        (((EuclideanSpace.proj i : Qa ℝ ι →L[ℝ] ℝ).comp q).continuous.tendsto
          (f₀ x)).comp (hpoint x hx)
      exact (hc.const_mul (φ x)).pow 2
    · simpa only [image_eq_zero_of_notMem_tsupport hx, zero_mul,
        zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
end MeasureTheory
end
section
open Set MeasureTheory
open scoped BigOperators
namespace MeasureTheory
theorem wQM
    {X I : Type*} [Qd X] [Qt X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] (s : Finset I)
    {U : Set X} (hU : IsOpen U) {φ : X → ℝ}
    (hφ : Qf φ U) (hφc : Qj φ) (hφU : tsupport φ ⊆ U)
    {f : I → X → ℝ} (hf : ∀ i ∈ s, Qf (f i) U) :
    (∫ x, φ x ^ 2 * (∑ i ∈ s, f i x ^ 2) ∂μ) =
      ∑ i ∈ s, ∫ x, (φ x * f i x) ^ 2 ∂μ := by
  have hwc : Qj (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwU : tsupport (fun x => φ x ^ 2) ⊆ U := by
    simpa only [pow_two] using (tsupport_mul_subset_left (f := φ) (g := φ)).trans hφU
  have hi (i : I) (hi : i ∈ s) : Integrable (fun x => φ x ^ 2 * f i x ^ 2) μ :=
    ewo hU (hφ.pow 2) hwc hwU ((hf i hi).pow 2)
  simpa only [Finset.mul_sum, mul_pow] using integral_finsetSum s hi
end MeasureTheory
end
section
open Set MeasureTheory
namespace MeasureTheory
theorem wQI
    {X : Type*} [Qd X] [Qt X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {U : Set X} (hU : IsOpen U) {φ : X → ℝ}
    (hφ : Qv φ) (hφc : Qj φ) (hφU : tsupport φ ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : X → ℝ, Qf ρ U →
      (∀ x ∈ tsupport φ, 0 ≤ ρ x) →
      (∫ x, φ x ^ 2 * ρ x ∂μ) ≤ B * ∫ x in tsupport φ, ρ x ∂μ := by
  obtain ⟨b, hb⟩ := hφc.exists_bound_of_continuousOn (hφ.pow 2).continuousOn
  let B := max b 0
  refine ⟨B, le_max_right _ _, ?_⟩
  intro ρ hρ hρ0
  have hB (x) (hx : x ∈ tsupport φ) : φ x ^ 2 ≤ B :=
    (le_abs_self _).trans ((hb x hx).trans (le_max_left _ _))
  have hwc : Qj (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwU : tsupport (fun x => φ x ^ 2) ⊆ U := by
    simpa only [pow_two] using
      (tsupport_mul_subset_left (f := φ) (g := φ)).trans hφU
  have hi : Integrable (fun x => φ x ^ 2 * ρ x) μ :=
    ewo hU (hφ.pow 2).continuousOn hwc hwU hρ
  have hρi : IntegrableOn ρ (tsupport φ) μ :=
    ContinuousOn.integrableOn_compact' hφc (isClosed_tsupport φ).measurableSet
      (hρ.mono hφU)
  have hpoint (x) : φ x ^ 2 * ρ x ≤ B * (tsupport φ).indicator ρ x := by
    by_cases hx : x ∈ tsupport φ
    · rw [indicator_of_mem hx]
      exact mul_le_mul_of_nonneg_right (hB x hx) (hρ0 x hx)
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  have aq1 := integral_mono hi
    ((hρi.integrable_indicator (isClosed_tsupport φ).measurableSet).const_mul B) hpoint
  simpa only [integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet] using aq1
end MeasureTheory
end
section
open Set Filter
open scoped Topology BigOperators
theorem wXW
    {E : ℕ → ℝ → ℝ} {a b C M : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i, Qf (E i) (Icc a b))
    (hd : ∀ i t, t ∈ Ioo a b → Qy ℝ (E i) t)
    (hzero : ∀ i, E i a = 0)
    (hn : ∀ i t, t ∈ Icc a b → 0 ≤ E i t)
    (hb : ∀ i t, t ∈ Icc a b → E i t ≤ M)
    (hr0 : ∀ t ∈ Ioo a b, deriv (E 0) t ≤ C * (E 0 t + E 1 t + E 2 t))
    (hr1 : ∀ t ∈ Ioo a b, deriv (E 1) t ≤ C * (E 0 t + E 1 t + E 2 t))
    (hrn : ∀ n t, t ∈ Ioo a b →
      deriv (E (n + 2)) t ≤ C * (E (n + 1) t + E (n + 2) t + E (n + 3) t)) :
    ∀ i, EqOn (E i) (fun _ => 0) (Icc a b) := by
  let F : ℕ → ℝ → ℝ := fun k t =>
    ∑ i ∈ Finset.range (k + 3), (1 / 2 : ℝ) ^ i * E i t
  have hFc (k) : Qf (F k) (Icc a b) :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_const.mul (hc i))
  have hFd (k) (t : ℝ) (ht : t ∈ Ioo a b) :
      Qg (F k) (∑ i ∈ Finset.range (k + 3), (1 / 2 : ℝ) ^ i * deriv (E i) t) t :=
    HasDerivAt.fun_sum (fun i _ => (hd i t ht).hasDerivAt.const_mul ((1 / 2 : ℝ) ^ i))
  have hF0 (k) : F k a = 0 := by simp only [F, hzero, mul_zero, Finset.sum_const_zero]
  have hFr (k) (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (F k) t ≤ 8 * C * F k t + 2 * C * M * (1 / 2 : ℝ) ^ (k + 3) := by
    rw [(hFd k t ht).deriv]
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    calc
      _ ≤ 8 * C * F k t + 2 * C * ((1 / 2 : ℝ) ^ (k + 3) * E (k + 3) t) :=
        wXX (fun i => hn i t ht') hC
          (hr0 t ht) (hr1 t ht) (fun n => hrn n t ht) k
      _ ≤ 8 * C * F k t + 2 * C * ((1 / 2 : ℝ) ^ (k + 3) * M) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb (k + 3) t ht')
            (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) (k + 3)))
          (show 0 ≤ 2 * C by positivity))
      _ = _ := by ring
  have hFg (k) (t : ℝ) (ht : t ∈ Icc a b) :
      F k t ≤ gronwallBound 0 (8 * C) (2 * C * M * (1 / 2 : ℝ) ^ (k + 3)) (t - a) :=
    pv6 (hFc k)
      (fun s hs => (hFd k s hs).differentiableAt) (by rw [hF0]) (hFr k) t ht
  intro i t ht
  have hle (n : ℕ) : (1 / 2 : ℝ) ^ i * E i t ≤
      gronwallBound 0 (8 * C) (2 * C * M * (1 / 2 : ℝ) ^ (n + i + 3)) (t - a) := by
    have hs : (1 / 2 : ℝ) ^ i * E i t ≤ F (n + i) t := by
      apply Finset.single_le_sum (s := Finset.range (n + i + 3))
        (f := fun j => (1 / 2 : ℝ) ^ j * E j t)
      · intro j _
        exact mul_nonneg (pow_nonneg (by norm_num) j) (hn j t ht)
      · exact Finset.mem_range.mpr (by omega)
    exact hs.trans (hFg (n + i) t ht)
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have oQ : Tendsto (fun n : ℕ => 2 * C * M * (1 / 2 : ℝ) ^ (n + i + 3))
      atTop (𝓝 0) := by
    simpa only [pow_add, mul_zero, zero_mul] using
      ((hp.mul_const ((1 / 2 : ℝ) ^ i)).mul_const ((1 / 2 : ℝ) ^ 3)).const_mul (2 * C * M)
  have hg : Tendsto (fun n : ℕ =>
      gronwallBound 0 (8 * C) (2 * C * M * (1 / 2 : ℝ) ^ (n + i + 3)) (t - a))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, gronwallBound_ε0_δ0] using
      ((gronwallBound_continuous_ε 0 (8 * C) (t - a)).tendsto 0).comp oQ
  have hz : (1 / 2 : ℝ) ^ i * E i t ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hg hle
  exact le_antisymm (nonpos_of_mul_nonpos_right hz (pow_pos (by norm_num) _)) (hn i t ht)
end
section
open scoped BigOperators
theorem wXP (j i : ℕ) :
    (1 / 2 : ℝ) ^ Nat.dist (i + 1) j ≤ 2 * (1 / 2 : ℝ) ^ Nat.dist i j ∧
    (1 / 2 : ℝ) ^ Nat.dist i j ≤ 2 * (1 / 2 : ℝ) ^ Nat.dist (i + 1) j := by
  have h₀ : Nat.dist i j ≤ Nat.dist (i + 1) j + 1 := by simp only [Nat.dist]; omega
  have h₁ : Nat.dist (i + 1) j ≤ Nat.dist i j + 1 := by simp only [Nat.dist]; omega
  have hq₀ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h₀
  have hq₁ := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) h₁
  simp only [pow_succ] at hq₀ hq₁
  constructor <;> linarith
theorem wXQ {E R w : ℕ → ℝ} {C : ℝ}
    (hn : ∀ i, 0 ≤ E i) (hw : ∀ i, 0 ≤ w i)
    (hwr : ∀ i, w (i + 1) ≤ 2 * w i ∧ w i ≤ 2 * w (i + 1))
    (hC : 0 ≤ C) (hzero : R 0 ≤ 0)
    (hr : ∀ n, R (n + 1) ≤ C * (E n + E (n + 1) + E (n + 2))) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 3), w i * R i) ≤
      9 * C * (∑ i ∈ Finset.range (k + 3), w i * E i) +
        2 * C * (w (k + 3) * E (k + 3)) := by
  let a := fun i => w i * E i
  let b := fun i => w i * R i
  have ha (i) : 0 ≤ a i := mul_nonneg (hw i) (hn i)
  have h0 : b 0 ≤ C * (a 0 + 2 * a 1 + 2 ^ 2 * a 2) := by
    have hz : b 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw 0) hzero
    exact hz.trans (mul_nonneg hC (by nlinarith [ha 0, ha 1, ha 2]))
  have hrow (n) : b (n + 1) ≤ C * (2 * a n + a (n + 1) + 2 * a (n + 2)) := by
    calc
      b (n + 1) ≤ w (n + 1) * (C * (E n + E (n + 1) + E (n + 2))) :=
        mul_le_mul_of_nonneg_left (hr n) (hw (n + 1))
      _ = C * (w (n + 1) * E n + w (n + 1) * E (n + 1) + w (n + 1) * E (n + 2)) :=
        by ring
      _ ≤ C * ((2 * w n) * E n + w (n + 1) * E (n + 1) + (2 * w (n + 2)) * E (n + 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right (hwr n).1 (hn n)) le_rfl)
          (mul_le_mul_of_nonneg_right (hwr (n + 1)).2 (hn (n + 2)))) hC
      _ = _ := by dsimp only [a]; ring
  have h1 : b 1 ≤ C * (2 * a 0 + a 1 + 2 * a 2) := hrow 0
  have htail (n) : b (n + 2) ≤ C * (2 * a (n + 1) + a (n + 2) + 2 * a (n + 3)) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using hrow (n + 1)
  have hh := pv5 h0 h1 htail k
  let A := ∑ i ∈ Finset.range (k + 3), a i
  have htwo : a 2 ≤ A := Finset.single_le_sum (fun i _ => ha i)
    (Finset.mem_range.mpr (by omega))
  have hinter : (2 + 1 + 2) * A - 2 * a 0 + 2 ^ 2 * a 2 -
      2 * a (k + 2) + 2 * a (k + 3) ≤ 9 * A + 2 * a (k + 3) := by
    nlinarith [ha 0, ha (k + 2)]
  exact hh.trans ((mul_le_mul_of_nonneg_left hinter hC).trans_eq (by ring))
end
section
open Set Filter
open scoped ContDiff Topology
theorem wYc
    {E V : Type*} [Qd E] [Qd V]
    {f g : ℝ × E → V} {a b c : ℝ}
    (hf : Qf f (Ioc a c ×ˢ univ))
    (hg : Qf g (Ico c b ×ˢ univ))
    (hfg : ∀ x, f (c, x) = g (c, x)) :
    Qf (fun p : ℝ × E => if p.1 < c then f p else g p) (Ioo a b ×ˢ univ) := by
  apply ContinuousOn.if
  · intro p hp
    have heq : p.1 = c := frontier_lt_subset_eq continuous_fst continuous_const hp.2
    simpa only [← heq] using hfg p.2
  · apply hf.mono
    intro p hp
    have hle : p.1 ≤ c := closure_lt_subset_le continuous_fst continuous_const hp.2
    exact ⟨⟨hp.1.1.1, hle⟩, hp.1.2⟩
  · apply hg.mono
    intro p hp
    have hle : c ≤ p.1 := by
      have hclosed : IsClosed {q : ℝ × E | ¬q.1 < c} := by
        simpa only [not_lt] using isClosed_le continuous_const continuous_fst
      have hp' := hp.2
      rw [hclosed.closure_eq] at hp'
      exact not_lt.mp hp'
    exact ⟨⟨hle, hp.1.1.2⟩, hp.1.2⟩
theorem wYd
    {E V : Type*} [Qb E] [Qe ℝ E]
    [Qb V] [Qe ℝ V]
    (f g : ℝ × E → V) (c : ℝ) (j : ℕ) (p : ℝ × E) :
    iteratedFDeriv ℝ j (fun x => if p.1 < c then f (p.1, x) else g (p.1, x)) p.2 =
      if p.1 < c then iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2
      else iteratedFDeriv ℝ j (fun x => g (p.1, x)) p.2 := by
  by_cases ht : p.1 < c <;> simp only [ht, if_true, if_false]
theorem wUD
    {E V : Type*} [Qb E] [Qe ℝ E]
    [Qb V] [Qe ℝ V]
    {f g : ℝ × E → V} {a b c : ℝ}
    (hf : Qq ℝ ∞ f (Ioc a c ×ˢ univ))
    (hg : Qq ℝ ∞ g (Ico c b ×ˢ univ))
    (hfg : ∀ x, f (c, x) = g (c, x)) (j : ℕ) :
    Qf
      (fun p : ℝ × E => iteratedFDeriv ℝ j
        (fun x => if p.1 < c then f (p.1, x) else g (p.1, x)) p.2)
      (Ioo a b ×ˢ univ) := by
  have h := wYc
    (hf.c2C isOpen_univ j).continuousOn
    (hg.c2C isOpen_univ j).continuousOn
    (fun x => congrArg (fun u => iteratedFDeriv ℝ j u x) (funext hfg))
  apply h.congr
  intro p _hp
  exact wYd f g c j p
theorem wUC
    {E V : Type*} [Qb E] [Qe ℝ E]
    [Qb V] [Qe ℝ V]
    {f g : ℝ × E → V} {a b c : ℝ}
    (hf : Qq ℝ ∞ f (Ioc a c ×ˢ univ))
    (hg : Qq ℝ ∞ g (Ico c b ×ˢ univ)) :
    Qq ℝ ∞ (fun p : ℝ × E => if p.1 < c then f p else g p)
      ((Ioo a b \ {c}) ×ˢ univ) := by
  intro p hp
  by_cases ht : p.1 < c
  · have hreg := (hf.mono (prod_mono Ioo_subset_Ioc_self (Subset.refl univ))).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hp.1.1.1, ht⟩, hp.2⟩)
    apply ContDiffAt.contDiffWithinAt
    apply hreg.congr_of_eventuallyEq
    filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds ht] with q hq
    exact if_pos hq
  · have hgt : c < p.1 := lt_of_le_of_ne (not_lt.mp ht) (Ne.symm hp.1.2)
    have hreg := (hg.mono (prod_mono Ioo_subset_Ico_self (Subset.refl univ))).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hgt, hp.1.1.2⟩, hp.2⟩)
    apply ContDiffAt.contDiffWithinAt
    apply hreg.congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hgt] with q hq
    exact if_neg (not_lt.mpr hq.le)
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
theorem wQi
    {E : Type*} [Qb E] [Qe ℝ E]
    [hfinite : FiniteDimensional ℝ E] [Nontrivial E]
    {M : Type*} [Qd M] [Qh E M]
    (x0 : M) (f : M → E) (hf : Qx 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x)) :
    ¬ Qp (univ : Set M) := by
  intro hcompact
  have hbij (x : M) : Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := by
    let : FiniteDimensional ℝ (Qc 𝓘(ℝ, E) x) := by
      unfold TangentSpace
      exact hfinite
    let : FiniteDimensional ℝ (Qc 𝓘(ℝ, E) (f x)) := by
      unfold TangentSpace
      exact hfinite
    have hd : Module.finrank ℝ (Qc 𝓘(ℝ, E) x) =
        Module.finrank ℝ (Qc 𝓘(ℝ, E) (f x)) := rfl
    exact ⟨hinj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (hinj x)⟩
  have hclosed := hcompact.image hf.continuous
  have hopen : IsOpen (f '' univ) :=
    lNd isOpen_univ hf.contMDiffOn
      (fun x _ => hbij x)
  have hall : f '' univ = univ :=
    (show IsClopen (f '' univ) from ⟨hclosed.isClosed, hopen⟩).eq_univ
      ⟨f x0, x0, mem_univ _, rfl⟩
  exact noncompact_univ E (hall ▸ hclosed)
end PoincareMT.nD
end
section
namespace Poincare
variable {E : Type*} [Qb E] [Ja ℝ E]
noncomputable def bXO (A B C : ℝ) (x u v : E) : E :=
  A • (inner ℝ x u • v + inner ℝ x v • u) +
    (B * inner ℝ u v) • x + (C * inner ℝ x u * inner ℝ x v) • x
theorem wYG (c b A B C : ℝ) (x u v w : E)
    (hr : c + b * ‖x‖ ^ 2 = 1) :
    c * inner ℝ (bXO A B C x u v) w +
        b * (inner ℝ x (bXO A B C x u v) * inner ℝ x w) =
      c * A * (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w) +
        B * inner ℝ u v * inner ℝ x w +
        (C + 2 * A * b) * inner ℝ x u * inner ℝ x v * inner ℝ x w := by
  simp only [bXO, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linear_combination
    (B * inner ℝ u v * inner ℝ x w +
      C * inner ℝ x u * inner ℝ x v * inner ℝ x w) * hr
theorem wXy (c b d e A B C : ℝ) (x u v w : E)
    (hr : c + b * ‖x‖ ^ 2 = 1) (hA : 2 * c * A = d)
    (hB : 2 * B = 2 * b - d) (hC : 2 * (C + 2 * A * b) = e) :
    2 * (c * inner ℝ (bXO A B C x u v) w +
      b * (inner ℝ x (bXO A B C x u v) * inner ℝ x w)) =
      (d * inner ℝ x u * inner ℝ v w +
        e * inner ℝ x u * (inner ℝ x v * inner ℝ x w) +
        b * (inner ℝ u v * inner ℝ x w + inner ℝ x v * inner ℝ u w)) +
      (d * inner ℝ x v * inner ℝ w u +
        e * inner ℝ x v * (inner ℝ x w * inner ℝ x u) +
        b * (inner ℝ v w * inner ℝ x u + inner ℝ x w * inner ℝ v u)) -
      (d * inner ℝ x w * inner ℝ u v +
        e * inner ℝ x w * (inner ℝ x u * inner ℝ x v) +
        b * (inner ℝ w u * inner ℝ x v + inner ℝ x u * inner ℝ w v)) := by
  rw [wYG c b A B C x u v w hr]
  rw [real_inner_comm u w, real_inner_comm u v, real_inner_comm v w]
  linear_combination
    (inner ℝ x u * inner ℝ v w + inner ℝ x v * inner ℝ u w) * hA +
    (inner ℝ u v * inner ℝ x w) * hB +
    (inner ℝ x u * inner ℝ x v * inner ℝ x w) * hC
end Poincare
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.nD
theorem lOX
    {E F : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F]
    {f : ℕ → ℝ × E → F} {g : ℝ × E → F} {K : Set (ℝ × E)} (m : ℕ)
    (hf : ∀ᶠ k : ℕ in atTop, ∀ p ∈ K, Qm ℝ ∞ (f k) p)
    (hg : ∀ p ∈ K, Qm ℝ ∞ g p)
    (hconv : Qn (fun k => iteratedFDeriv ℝ m (f k))
      (iteratedFDeriv ℝ m g) atTop K) :
    Qn
      (fun k p => iteratedFDeriv ℝ m (fun x => f k (p.1, x)) p.2)
      (fun p => iteratedFDeriv ℝ m (fun x => g (p.1, x)) p.2) atTop K := by
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (𝕜 := ℝ) (F := F) (fun _ : Fin m => ContinuousLinearMap.inr ℝ ℝ E)
  have h := P.uniformContinuous.comp_tendstoUniformlyOn hconv
  have hlim : EqOn (fun p => P (iteratedFDeriv ℝ m g p))
      (fun p => iteratedFDeriv ℝ m (fun x => g (p.1, x)) p.2) K := by
    intro p hp
    ext v
    exact (Poincare.Analysis.bPq g (hg p hp) m v).symm
  apply (h.congr_right hlim).congr
  filter_upwards [hf] with k hk p hp
  ext v
  exact (Poincare.Analysis.bPq (f k) (hk p hp) m v).symm
end PoincareMT.nD
end
section
open Set
open scoped Topology
namespace PoincareMT.nD
theorem jPp
    {E : Type*} [Qb E] [Qe ℝ E]
    {f : ℝ → E} {T C : ℝ} (hf : Qf f (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, Qy ℝ f t) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Ioo 0 T, ‖deriv f t‖ ≤ C * (1 + ‖f t‖))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖f t‖ ≤ max ‖f 0‖ 1 * Real.exp (2 * C * t) := by
  by_cases hT : 0 < T
  · have hinter (s : ℝ) (hs : s ∈ Ioo 0 T) :
        ‖f s‖ ≤ max ‖f 0‖ 1 * Real.exp (2 * C * s) := by
      have hshift (e : ℝ) (he : e ∈ Ioo 0 s) :
          ‖f s‖ ≤ max ‖f e‖ 1 * Real.exp (2 * C * (s - e)) := by
        have hmem (u : ℝ) (hu : u ∈ Icc 0 (s - e)) : e + u ∈ Ioo 0 T := by
          constructor <;> linarith [he.1, he.2, hu.1, hu.2, hs.2]
        have hg := aaI.fgB
          (f := fun u => f (e + u)) (convex_Icc 0 (s - e))
          (show (0 : ℝ) ∈ Icc 0 (s - e) by constructor <;> linarith [he.2])
          (fun u hu => ((hd _ (hmem u hu)).hasDerivAt.comp_const_add e u).differentiableAt)
          hC hC (show ‖f (e + 0)‖ ≤ ‖f e‖ by simp)
          (fun u hu => by
            simpa only [deriv_comp_const_add, mul_add, mul_one] using hb _ (hmem u hu))
          (show s - e ∈ Icc 0 (s - e) by constructor <;> linarith [he.2])
        simpa only [add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr he.2.le),
          ← two_mul C] using hg
      have hsub : Ioo 0 s ⊆ Icc 0 T :=
        fun _ hu => ⟨hu.1.le, hu.2.le.trans hs.2.le⟩
      have as4 : (0 : ℝ) ∈ closure (Ioo 0 s) := by
        rw [closure_Ioo hs.1.ne]
        exact ⟨le_rfl, hs.1.le⟩
      have hfzero := (hf 0 ⟨le_rfl, hT.le⟩).mono hsub
      have hexp : Continuous (fun e : ℝ => Real.exp (2 * C * (s - e))) := by fun_prop
      have hright : Jn
          (fun e : ℝ => max ‖f e‖ 1 * Real.exp (2 * C * (s - e))) (Ioo 0 s) 0 :=
        (hfzero.norm.max continuousWithinAt_const).mul hexp.continuousWithinAt
      simpa only [sub_zero] using
        ContinuousWithinAt.closure_le as4 continuousWithinAt_const hright hshift
    have bWK : t ∈ closure (Ioo 0 T) := by rwa [closure_Ioo hT.ne]
    exact ContinuousWithinAt.closure_le bWK
      ((hf t ht).mono Ioo_subset_Icc_self).norm
      (by fun_prop) hinter
  · have aBR : t = 0 := le_antisymm (ht.2.trans (le_of_not_gt hT)) ht.1
    subst t
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact le_max_left _ _
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped ContDiff Topology
namespace PoincareMT.nD
theorem jQg {a r : ℝ} (ha : 0 ≤ a) (hr : r ≤ a) :
    aSj a r = 2 * Real.sin (r / 2) := by
  have hd (x : ℝ) : Qg (fun s : ℝ => 2 * Real.sin (s / 2))
      (Real.cos (x / 2)) x := by
    exact (((hasDerivAt_id' x).div_const 2).sin.const_mul 2).congr_deriv (by ring)
  calc
    aSj a r = ∫ s in 0..r, Real.cos (s / 2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact isG (hs.2.trans (max_le ha hr))
    _ = 2 * Real.sin (r / 2) := by
      simpa only [zero_div, Real.sin_zero, mul_zero, sub_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((Real.continuous_cos.comp (continuous_id.div_const 2)).intervalIntegrable 0 r)
theorem pvY {a r s : ℝ}
    (hr : a + 1 / 2 ≤ r) (hs : a + 1 / 2 ≤ s) :
    aSj a r = aSj a s := by
  have hc := (ebI a).continuous
  have hz : (∫ x in r..s, a5Q a x) = 0 := by
    calc
      (∫ x in r..s, a5Q a x) = ∫ _ in r..s, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact lPE ((le_min hr hs).trans hx.1)
      _ = 0 := by simp
  simpa only [aSj, hz, add_zero] using
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable 0 r) (hc.intervalIntegrable r s)
theorem wW8 : aSj 0 Real.pi ≤ 1 / 2 := by
  rw [pvY (s := (1 / 2 : ℝ)) (by linarith [Real.pi_gt_three])
    (by norm_num)]
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1 / 2)
    (by norm_num) ((ebI 0).continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _) (fun x _ => lPw 0 x)
  simpa only [aSj, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] using h
theorem wW9 :
    Real.sqrt 2 < aSj (Real.pi / 2) Real.pi := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hbase : aSj (Real.pi / 2) (Real.pi / 2) = Real.sqrt 2 := by
    rw [jQg (by positivity) le_rfl]
    rw [show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    ring
  have htail : 0 < ∫ x in (Real.pi / 2)..Real.pi, a5Q (Real.pi / 2) x := by
    apply intervalIntegral.integral_pos (by linarith)
      (ebI (Real.pi / 2)).continuous.continuousOn
    · intro x hx
      exact jQe le_rfl (by linarith [hx.1])
    · refine ⟨Real.pi / 2, ⟨le_rfl, by linarith⟩, ?_⟩
      rw [isG le_rfl]
      exact Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hc := (ebI (Real.pi / 2)).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (Real.pi / 2))
    (hc.intervalIntegrable (Real.pi / 2) Real.pi)
  change aSj (Real.pi / 2) (Real.pi / 2) + _ =
    aSj (Real.pi / 2) Real.pi at hadd
  rw [hbase] at hadd
  linarith
theorem wXa :
    ∃ a ∈ Ioo (0 : ℝ) (Real.pi / 2), aSj a Real.pi = Real.sqrt 2 := by
  have hlo : aSj 0 Real.pi < Real.sqrt 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hn := Real.sqrt_nonneg (2 : ℝ)
    nlinarith [wW8]
  have hhi := wW9
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (wXb Real.pi).continuousOn ⟨hlo.le, hhi.le⟩
  refine ⟨a, ⟨?_, ?_⟩, heq⟩
  · by_contra h
    have he : a = 0 := le_antisymm (not_lt.mp h) ha.1
    subst a
    exact (ne_of_lt hlo) heq
  · by_contra h
    have he : a = Real.pi / 2 := le_antisymm ha.2 (not_lt.mp h)
    subst a
    exact (ne_of_gt hhi) heq
end PoincareMT.nD
end
section
open Set Filter
open scoped Topology
namespace Poincare
theorem wGS
    {X Y : Type*} [Jq X] [Jq Y]
    {K : Set X} (hK : Qp K) {H c L : ℝ}
    (hc : 0 ≤ c) (hcH : c ≤ H) (hL : 0 ≤ L)
    {endpoints : ℕ → ℝ} (j6 : Tendsto endpoints atTop (𝓝 c))
    (wGT : ∀ n, endpoints n ≤ H)
    {f : ℕ → ℝ × X → Y} {g : ℝ × X → Y}
    (hg : Qf g (Icc (0 : ℝ) H ×ˢ K))
    (ahL : Qn (fun n x => f n (0, x)) (fun x => g (0, x)) atTop K)
    (hinterior : ∀ b : ℝ, 0 ≤ b → b < c →
      Qn f g atTop (Icc (0 : ℝ) b ×ˢ K))
    (hmod : ∀ᶠ n in atTop, ∀ s ∈ Ico (0 : ℝ) (endpoints n),
      ∀ t ∈ Ico (0 : ℝ) (endpoints n), ∀ x ∈ K,
        dist (f n (t, x)) (f n (s, x)) ≤ L * |t - s|) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      ∀ t ∈ Ico (0 : ℝ) (endpoints n), ∀ x ∈ K,
        dist (f n (t, x)) (g (t, x)) < epsilon := by
  intro epsilon hepsilon
  have dPx : 0 < epsilon / 3 := by positivity
  obtain ⟨delta, hdelta, oq⟩ := hg.iqB isCompact_Icc hK dPx
  let h := min (delta / 4) (epsilon / (6 * (L + 1)))
  have hden : 0 < 6 * (L + 1) := by positivity
  have hh : 0 < h := lt_min (by positivity) (div_pos hepsilon hden)
  have hhd : 2 * h < delta := by
    have hd : h ≤ delta / 4 := min_le_left _ _
    linarith only [hd, hdelta]
  have hLh : L * (2 * h) ≤ epsilon / 3 := by
    have he : h * (6 * (L + 1)) ≤ epsilon :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith only [he, hh]
  let b := max 0 (c - h)
  have hb : 0 ≤ b := le_max_left _ _
  have hbc : b ≤ c := max_le hc (sub_le_self c hh.le)
  have o8 : c - b ≤ h := by
    have hcb : c - h ≤ b := le_max_right _ _
    linarith only [hcb]
  have nT : ∀ᶠ n in atTop, ∀ t ∈ Icc (0 : ℝ) b, ∀ x ∈ K,
      dist (f n (t, x)) (g (t, x)) < epsilon / 3 := by
    by_cases hc0 : c = 0
    · have hb0 : b = 0 := le_antisymm (hbc.trans_eq hc0) hb
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp ahL (epsilon / 3) dPx]
        with n hn
      intro t ht x hx
      have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hb0) ht.1
      subst t
      simpa only [dist_comm] using hn x hx
    · have hbc' : b < c := max_lt (lt_of_le_of_ne hc (Ne.symm hc0)) (sub_lt_self c hh)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hinterior b hb hbc')
        (epsilon / 3) dPx] with n hn
      intro t ht x hx
      simpa only [dist_comm] using hn (t, x) ⟨ht, hx⟩
  have j4 : ∀ᶠ n in atTop, endpoints n < c + h :=
    j6.eventually (gt_mem_nhds (lt_add_of_pos_right c hh))
  filter_upwards [hmod, nT, j4] with n wGU ppa wGV
  intro t ht x hx
  by_cases htb : t ≤ b
  · exact (ppa t ⟨ht.1, htb⟩ x hx).trans (by linarith)
  · have hbt : b < t := lt_of_not_ge htb
    have htime : t - b < 2 * h := by linarith only [ht.2, wGV, o8]
    have hbI : b ∈ Ico (0 : ℝ) (endpoints n) := ⟨hb, hbt.trans ht.2⟩
    have adD : dist (f n (t, x)) (f n (b, x)) ≤ epsilon / 3 := by
      have h := wGU b hbI t ht x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hbt.le)] at h
      exact h.trans ((mul_le_mul_of_nonneg_left htime.le hL).trans hLh)
    have aPF : dist (g (b, x)) (g (t, x)) < epsilon / 3 := by
      apply oq b ⟨hb, hbc.trans hcH⟩ t ⟨ht.1, ht.2.le.trans (wGT n)⟩ _ x hx
      rw [abs_of_neg (sub_neg.mpr hbt)]
      linarith only [htime, hhd]
    have agG := ppa b ⟨hb, le_rfl⟩ x hx
    calc
      _ ≤ dist (f n (t, x)) (f n (b, x)) + dist (f n (b, x)) (g (t, x)) :=
        dist_triangle _ _ _
      _ ≤ dist (f n (t, x)) (f n (b, x)) +
          (dist (f n (b, x)) (g (b, x)) + dist (g (b, x)) (g (t, x))) :=
        add_le_add_right (dist_triangle _ _ _) _
      _ < epsilon := by linarith only [adD, agG, aPF]
end Poincare
end
section
open Set Filter Metric
open scoped ContDiff Topology
theorem TendstoUniformlyOn.eTA
    {P E F ι : Type*} [UniformSpace E] [UniformSpace F] {l : Filter ι}
    {fseq : ι → P → E} {f : P → E} {aa1 : ι → P → F} {g : P → F} {K : Set P}
    (hf : Qn fseq f l K) (hg : Qn aa1 g l K) :
    Qn (fun i x => (fseq i x, aa1 i x)) (fun x => (f x, g x)) l K := by
  intro u hu
  exact (tendsto_id.prodMk tendsto_id).eventually ((hf.prodMk hg) u hu)
theorem poV
    {E F ι : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F] {l : Filter ι}
    {fseq : ι → E → F} {f : E → F} {K : Set E}
    (h : Qn (fun i => iteratedFDeriv ℝ 1 (fseq i))
      (iteratedFDeriv ℝ 1 f) l K) :
    Qn (fun i => fderiv ℝ (fseq i)) (fderiv ℝ f) l K := by
  have he (B : E → F) :
      (fun x => continuousMultilinearCurryFin1 ℝ E F (iteratedFDeriv ℝ 1 B x)) =
        fderiv ℝ B := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  simpa only [Function.comp_def, he] using
    (continuousMultilinearCurryFin1 ℝ E F).isometry.uniformContinuous.comp_tendstoUniformlyOn h
theorem lLl
    {E F ι : Type*} [Qb E] [Qe ℝ E]
    [Qb F] [Qe ℝ F] {l : Filter ι}
    {fseq : ι → E → F} {f : E → F} {K : Set E} {j : ℕ}
    (h : Qn (fun i => iteratedFDeriv ℝ (j + 1) (fseq i))
      (iteratedFDeriv ℝ (j + 1) f) l K) :
    Qn (fun i => iteratedFDeriv ℝ j (fderiv ℝ (fseq i)))
      (iteratedFDeriv ℝ j (fderiv ℝ f)) l K := by
  have he (B : E → F) (x : E) :
      continuousMultilinearCurryRightEquiv' ℝ j E F (iteratedFDeriv ℝ (j + 1) B x) =
        iteratedFDeriv ℝ j (fderiv ℝ B) x := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hc := (continuousMultilinearCurryRightEquiv' ℝ j E F).isometry.uniformContinuous
  simpa only [Function.comp_def, he] using hc.comp_tendstoUniformlyOn h
theorem TendstoUniformlyOn.lLm
    {P E ι : Type*} [MetricSpace E] {l : Filter ι}
    {fseq : ι → P → E} {f : P → E} {K : Set P} {U : Set E}
    (hconv : Qn fseq f l K)
    (hf : Qp (f '' K)) (hU : IsOpen U) (hfU : MapsTo f K U) :
    ∀ᶠ i in l, MapsTo (fseq i) K U := by
  obtain ⟨delta, hdelta, hthick⟩ :=
    hf.exists_cthickening_subset_open hU (image_subset_iff.mpr hfU)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconv delta hdelta] with i hi
  intro x hx
  exact hthick (mem_cthickening_of_dist_le (fseq i x) (f x) delta (f '' K)
    (mem_image_of_mem f hx) (by simpa only [dist_comm] using (hi x hx).le))
theorem poW
    {E F G ι : Type*}
    [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
    [Qb F] [Qe ℝ F] [FiniteDimensional ℝ F]
    [Qb G] [Qe ℝ G]
    {l : Filter ι} {fseq : ι → E → F} {f : E → F} {g : F → G}
    {K : Set E} {U : Set F} (hK : Qp K) (hU : IsOpen U)
    (hf : ∀ x ∈ K, Qm ℝ 1 f x) (hg : Qq ℝ 1 g U)
    (hfU : MapsTo f K U)
    (gxF : ∀ᶠ i in l, ∀ x ∈ K, Qy ℝ (fseq i) x)
    (hzero : Qn fseq f l K)
    (hone : Qn (fun i => fderiv ℝ (fseq i)) (fderiv ℝ f) l K) :
    Qn (fun i => fderiv ℝ (g ∘ fseq i)) (fderiv ℝ (g ∘ f)) l K := by
  let J (x : E) := (f x, fderiv ℝ f x)
  let poX (i : ι) (x : E) := (fseq i x, fderiv ℝ (fseq i) x)
  have hfcont : Qf f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have a6j : Qf (fderiv ℝ f) K := fun x hx =>
    ((hf x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hJ : Qn poX J l K := by
    intro u hu
    exact (tendsto_id.prodMk tendsto_id).eventually ((hzero.prodMk hone) u hu)
  let H (z : F × (E →L[ℝ] F)) : E →L[ℝ] G := (fderiv ℝ g z.1).comp z.2
  have hH : Qf H (U ×ˢ univ) :=
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp continuousOn_fst
      (fun _ hz => hz.1)).clm_comp continuousOn_snd
  have hlim := hH.iqA (hU.prod isOpen_univ)
    (hK.image_of_continuousOn (hfcont.prodMk a6j))
    (fun x hx => ⟨hfU hx, mem_univ _⟩) hJ
  have aSS := hzero.lLm
    (hK.image_of_continuousOn hfcont) hU hfU
  have heq : ∀ᶠ i in l, ∀ x ∈ K, fderiv ℝ (g ∘ fseq i) x = H (poX i x) := by
    filter_upwards [gxF, aSS] with i hi him
    intro x hx
    exact fderiv_comp x ((hg.contDiffAt (hU.mem_nhds (him hx))).differentiableAt one_ne_zero)
      (hi x hx)
  have wGB : ∀ x ∈ K, fderiv ℝ (g ∘ f) x = H (J x) := by
    intro x hx
    exact fderiv_comp x ((hg.contDiffAt (hU.mem_nhds (hfU hx))).differentiableAt one_ne_zero)
      ((hf x hx).differentiableAt one_ne_zero)
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro epsilon hepsilon
  filter_upwards [heq, hlim epsilon hepsilon] with i hi hdist
  intro x hx
  rw [hi x hx, wGB x hx]
  exact hdist x hx
end
section
open Set Filter Metric
open scoped Topology NNReal ContDiff
theorem wGm
    {E : Type*} [Qb E] [Qe ℝ E]
    {F G : E → E} {K : ℝ≥0} {R r T delta epsilon : ℝ}
    (hG : Qz K G (closedBall 0 R))
    (hdelta : 0 ≤ delta) (hepsilon : 0 ≤ epsilon)
    {γ η : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, Qg γ (F (γ t)) t)
    (hη : ∀ t ∈ Icc (0 : ℝ) T, Qg η (G (η t)) t)
    (fbf : ∀ t ∈ Icc (0 : ℝ) T, ‖η t‖ ≤ r)
    (hrR : r < R) (hstart : ‖γ 0‖ < R)
    (yJ : ∀ z ∈ closedBall 0 R, dist (F z) (G z) ≤ epsilon)
    (z5 : dist (γ 0) (η 0) ≤ delta)
    (aby : r + gronwallBound delta K epsilon T < R) :
    MapsTo γ (Icc (0 : ℝ) T) (ball 0 R) ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        dist (γ t) (η t) ≤ gronwallBound delta K epsilon T := by
  have hηU : MapsTo η (Icc (0 : ℝ) T) (closedBall 0 R) := by
    intro t ht
    simpa only [mem_closedBall, dist_zero_right] using (fbf t ht).trans hrR.le
  have hγU : MapsTo γ (Icc (0 : ℝ) T) (ball 0 R) := by
    intro t ht
    by_contra hout
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl ht.2
    have hcont : Qf γ (Icc (0 : ℝ) t) :=
      fun s hs => (hγ s (hsub hs)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, cW, _, bFZ⟩ := hcont.fll ht.1 isOpen_ball
      (by simpa only [mem_ball, dist_zero_right] using hstart) hout
    have hcT : c ∈ Icc (0 : ℝ) T := ⟨hc.1.le, hc.2.trans ht.2⟩
    have lLe : Icc (0 : ℝ) c ⊆ Icc (0 : ℝ) T := Icc_subset_Icc le_rfl hcT.2
    have wGn : MapsTo γ (Icc (0 : ℝ) c) (closedBall 0 R) :=
      fun s hs => closure_ball_subset_closedBall (bFZ hs)
    have hdist := poQ hG hdelta hepsilon
      (fun s hs => hγ s (lLe hs)) (fun s hs => hη s (lLe hs))
      wGn (fun s hs => hηU (lLe hs)) yJ z5
      (show c ∈ Icc (0 : ℝ) c from ⟨hc.1.le, le_rfl⟩)
    have ae8N := hdist.trans ((gronwallBound_mono hdelta hepsilon K.coe_nonneg) hcT.2)
    have hnorm : ‖γ c‖ < R := by
      have htri : ‖γ c‖ ≤ dist (γ c) (η c) + ‖η c‖ := by
        simpa only [dist_eq_norm] using norm_le_norm_sub_add (γ c) (η c)
      linarith [fbf c hcT]
    have hnot : γ c ∉ ball 0 R := by
      rw [frontier, isOpen_ball.interior_eq] at cW
      exact cW.2
    exact hnot (by simpa only [mem_ball, dist_zero_right] using hnorm)
  refine ⟨hγU, ?_⟩
  intro t ht
  exact poQ hG hdelta hepsilon hγ hη
    (fun s hs => ball_subset_closedBall (hγU hs)) hηU yJ z5 ht
theorem wGo
    {E P ι : Type*} [Qb E] [Qe ℝ E]
    {l : Filter ι} {F : ι → E → E} {G : E → E} {K : ℝ≥0} {R r T : ℝ}
    (hT : 0 ≤ T) (hrR : r < R) (hG : Qz K G (closedBall 0 R))
    {γ : ι → P → ℝ → E} {η : P → ℝ → E} {V : Set P}
    (hγ : ∀ᶠ i in l, ∀ p ∈ V, ∀ t ∈ Icc (0 : ℝ) T,
      Qg (γ i p) (F i (γ i p t)) t)
    (hη : ∀ p ∈ V, ∀ t ∈ Icc (0 : ℝ) T,
      Qg (η p) (G (η p t)) t)
    (fbf : ∀ p ∈ V, ∀ t ∈ Icc (0 : ℝ) T, ‖η p t‖ ≤ r)
    (aaL : Qn F G l (closedBall 0 R))
    (z5 : Qn (fun i p => γ i p 0) (fun p => η p 0) l V) :
    Qn (fun i (z : P × ℝ) => γ i z.1 z.2)
      (fun z => η z.1 z.2) l (V ×ˢ Icc (0 : ℝ) T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb := wGp (K := (K : ℝ)) (T := T) hd hd
  obtain ⟨n, hn, hn'⟩ := ((hb.eventually (gt_mem_nhds
    (lt_min hepsilon (sub_pos.mpr hrR)))).and
      (hd.eventually (gt_mem_nhds (sub_pos.mpr hrR)))).exists
  have akF : 0 < d n := by dsimp [d]; positivity
  have hnε : gronwallBound (d n) K (d n) T < epsilon := hn.trans_le (min_le_left _ _)
  have hnR : r + gronwallBound (d n) K (d n) T < R := by
    have h := hn.trans_le (min_le_right _ _)
    linarith
  filter_upwards [hγ, Metric.tendstoUniformlyOn_iff.mp aaL (d n) akF,
    Metric.tendstoUniformlyOn_iff.mp z5 (d n) akF] with i hi hif hii
  intro z hz
  have hin : dist (γ i z.1 0) (η z.1 0) ≤ d n := by
    simpa only [dist_comm] using (hii z.1 hz.1).le
  have hstart : ‖γ i z.1 0‖ < R := by
    have htri : ‖γ i z.1 0‖ ≤ dist (γ i z.1 0) (η z.1 0) + ‖η z.1 0‖ := by
      simpa only [dist_eq_norm] using norm_le_norm_sub_add (γ i z.1 0) (η z.1 0)
    have hm := fbf z.1 hz.1 0 ⟨le_rfl, hT⟩
    linarith
  have h := wGm hG akF.le akF.le
    (hi z.1 hz.1) (hη z.1 hz.1) (fbf z.1 hz.1) hrR hstart
    (fun y hy => by simpa only [dist_comm] using (hif y hy).le) hin hnR
  simpa only [dist_comm] using (h.2 z.2 hz.2).trans_lt hnε
theorem poR
    {E P ι : Type*} [Qb E] [Qe ℝ E]
    [FiniteDimensional ℝ E] [Qd P]
    {l : Filter ι} {F : ι → E → E} {G : E → E} {T : ℝ}
    (hT : 0 ≤ T) (hG : Qw ℝ 1 G)
    {γ : ι → P → ℝ → E} {η : P → ℝ → E} {K : Set P}
    (hK : Qp K)
    (fcH : Qf (fun z : P × ℝ => η z.1 z.2) (K ×ˢ Icc (0 : ℝ) T))
    (hγ : ∀ᶠ i in l, ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      Qg (γ i p) (F i (γ i p t)) t)
    (hη : ∀ p ∈ K, ∀ t ∈ Icc (0 : ℝ) T,
      Qg (η p) (G (η p t)) t)
    (aaL : ∀ R : ℝ, Qn F G l (closedBall 0 R))
    (z5 : Qn (fun i p => γ i p 0) (fun p => η p 0) l K) :
    Qn (fun i (z : P × ℝ) => γ i z.1 z.2)
      (fun z => η z.1 z.2) l (K ×ˢ Icc (0 : ℝ) T) := by
  obtain ⟨r, hr⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn fcH
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) (r + 1)).exists_bound_of_continuousOn
    ((hG.fderiv_right (m := 0) (by simp)).continuous.continuousOn)
  have zO : Qz ⟨max C 0, le_max_right _ _⟩ G (closedBall 0 (r + 1)) := by
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hG.differentiable one_ne_zero x) ?_ (convex_closedBall _ _)
    intro x hx
    exact (hC x hx).trans (le_max_left _ _)
  exact wGo hT (lt_add_one r) zO hγ hη
    (fun p hp t ht => hr (p, t) ⟨hp, ht⟩) (aaL (r + 1)) z5
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
theorem wHC
    {n : ℕ} {M N : Type*} [Qd M] [Qd N]
    [Qh (Qa ℝ (Fin n)) M]
    [Qh (Qa ℝ (Fin n)) N]
    [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N]
    {f : M → N} (hf : Qx (𝓡 n) (𝓡 n) ∞ f)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsLocalHomeomorph f := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  apply IsLocalHomeomorphOn.mk
  intro x _
  let c : Qi M (Qa ℝ (Fin n)) :=
    chartAt (Qa ℝ (Fin n)) x
  let d : Qi N (Qa ℝ (Fin n)) :=
    chartAt (Qa ℝ (Fin n)) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓡 n) x f
  have hF : Qm ℝ ∞ F (c x) := by
    simpa [F, c, contDiffWithinAt_univ] using (contMDiffAt_iff.mp (hf x)).2
  have hderiv : mfderiv (𝓡 n) (𝓡 n) f x = fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos ((hf x).mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by rw [← hderiv]; exact hbij x
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : Jk F (A : Qa ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) (c x) := (hF.differentiableAt (by simp)).hasFDerivAt
  let H := hF.toOpenPartialHomeomorph F hdF (by simp)
  have hJ4 : F = d ∘ f ∘ c.symm := by
    ext y
    simp [F, c, d, writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend]
  let e := ((c.trans H).trans d.symm).restrOpen (f ⁻¹' d.source)
    (d.open_source.preimage hf.continuous)
  have hcx : x ∈ c.source := mem_chart_source _ _
  have hdx : f x ∈ d.source := mem_chart_source _ _
  have hex : x ∈ e.source := by
    refine ⟨⟨⟨hcx, hF.mem_toOpenPartialHomeomorph_source hdF (by simp)⟩, ?_⟩, hdx⟩
    change F (c x) ∈ d.target
    rw [hJ4, Function.comp_apply, Function.comp_apply, c.left_inv hcx]
    exact d.map_source hdx
  refine ⟨e, hex, ?_⟩
  intro y hy
  change f y = d.symm (F (c y))
  rw [hJ4, Function.comp_apply, Function.comp_apply, c.left_inv hy.1.1.1,
    d.left_inv hy.2]
end Poincare
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.rH
variable {𝕜 : Type*} [Jd 𝕜]
  {E F : Type*} [Qb E] [Qe 𝕜 E]
  [Qb F] [Qe 𝕜 F]
  {H G : Type*} [Qd H] [Qd G]
  {I : Jc 𝕜 E H} {J : Jc 𝕜 F G}
  {M N : Type*} [Qd M] [Qd N]
  [Qh H M] [Qh G N]
def ebj (e : PartialDiffeomorph I J M N ∞)
    {V : Set M} (hV : IsOpen V) (hsub : V ⊆ e.source) :
    PartialDiffeomorph I J M N ∞ where
  toFun := e
  invFun := e.invFun
  source := V
  target := e '' V
  map_source' _ hx := mem_image_of_mem e hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    exact Eq.mpr (congrArg (fun z : M => z ∈ V) (e.toPartialEquiv.left_inv (hsub hx))) hx
  left_inv' _ hx := e.left_inv (hsub hx)
  right_inv' _ hy := e.right_inv (by
    obtain ⟨x, hx, rfl⟩ := hy
    exact e.map_source (hsub hx))
  open_source := hV
  open_target := e.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV hsub
  contMDiffOn_toFun := e.contMDiffOn.mono hsub
  contMDiffOn_invFun := e.contMDiffOn_invFun.mono (by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hsub hx))
theorem lLL (e : PartialDiffeomorph I J M N ∞)
    (p : (⟨e.target, e.open_target⟩ : TopologicalSpace.Opens N))
    {V : Set M} (hsub : V ⊆ e.source) :
    atK e p '' V = Subtype.val ⁻¹' (e '' V) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (cBQ e p (hsub hx)).symm⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, Subtype.ext ((cBQ e p (hsub hx)).trans hxy)⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare
variable {n : ℕ} {M N : Type*} [Qd M] [Qd N]
  [Qh (Qa ℝ (Fin n)) M]
  [Qh (Qa ℝ (Fin n)) N]
  [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N]
omit [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N] in
theorem lLM
    {f : M → N} {inverse : N → M} {U : Set M} (hU : IsOpen U)
    (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hi : Qr (𝓡 n) (𝓡 n) ∞ inverse (f '' U))
    (hleft : LeftInvOn inverse f U) {x : M} (hx : x ∈ U) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  have hfx := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have hunique := hU.uniqueMDiffWithinAt (I := 𝓡 n) hx
  have hcomp := mfderivWithin_comp (I := 𝓡 n) (I' := 𝓡 n) (I'' := 𝓡 n) x
    ((hi _ (mem_image_of_mem f hx)).mdifferentiableWithinAt (by simp))
    ((hf x hx).mdifferentiableWithinAt (by simp)) (mapsTo_image f U) hunique
  have hid : mfderivWithin (𝓡 n) (𝓡 n) (inverse ∘ f) U x =
      ContinuousLinearMap.id ℝ (Qc (𝓡 n) x) := by
    exact (mfderivWithin_congr_of_mem (I := 𝓡 n) (I' := 𝓡 n)
      (f₁ := inverse ∘ f) (f := id) (fun _ hy => hleft hy) hx).trans
      (mfderivWithin_id hunique)
  rw [hid, mfderivWithin_eq_mfderiv hunique
    (hfx.mdifferentiableAt (by simp))] at hcomp
  have ppK : Function.LeftInverse
      (mfderivWithin (𝓡 n) (𝓡 n) inverse (f '' U) (f x))
      (mfderiv (𝓡 n) (𝓡 n) f x) := by
    intro v
    exact (congrArg (fun L => L v) hcomp).symm
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qc (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  have hfin : Module.finrank ℝ (Qc (𝓡 n) x) =
      Module.finrank ℝ (Qc (𝓡 n) (f x)) := rfl
  exact ⟨ppK.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp ppK.injective⟩
theorem ev4
    {f : M → N} {inverse : N → M} {U : Set M} (hU : IsOpen U)
    (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hi : Qr (𝓡 n) (𝓡 n) ∞ inverse (f '' U))
    (hleft : LeftInvOn inverse f U) : IsOpen (f '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  rw [← bVy
    ((hf x hx).contMDiffAt (hU.mem_nhds hx))
    (lLM hU hf hi hleft hx)]
  exact image_mem_map (hU.mem_nhds hx)
end Poincare
end
section
set_option maxSynthPendingDepth 8
namespace PoincareMT.rH
variable {E : Type*} [Qb E] [Ja ℝ E]
theorem wF5
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hunit : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → R u v u v = 0)
    (u v : E) : R u v u v = 0 := by
  have horth (a b : E) (hab : inner ℝ a b = 0) : R a b a b = 0 := by
    by_cases ha : a = 0
    · subst a
      simp
    by_cases hb : b = 0
    · subst b
      simp
    have h := hunit (‖a‖⁻¹ • a) (‖b‖⁻¹ • b)
      (norm_smul_inv_norm ha) (norm_smul_inv_norm hb)
      (by simp only [real_inner_smul_left, inner_smul_right, hab, mul_zero])
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero,
      inv_eq_zero, norm_eq_zero, ha, hb, false_or] using h
  have lLc (a b c : E) : R a a b c = 0 := by
    linarith only [fO a a b c]
  have wF6 (a b c : E) : R a b c c = 0 := by
    linarith only [hlast a b c c]
  by_cases hu : u = 0
  · subst u
    simp
  have huu : inner ℝ u u ≠ 0 := (real_inner_self_pos.mpr hu).ne'
  let w := v - (inner ℝ u v / inner ℝ u u) • u
  have huw : inner ℝ u w = 0 := by
    dsimp [w]
    rw [inner_sub_right, inner_smul_right]
    rw [div_mul_cancel₀ _ huu, sub_self]
  have h := horth u w huw
  simpa only [w, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, lLc, wF6, mul_zero, sub_zero] using h
theorem wF7
    (R : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (bFz : ∀ a b c d, R a b c d + R b c a d + R c a b d = 0)
    (hunit : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 → R u v u v = 0)
    (a b c d : E) : R a b c d = 0 := by
  apply wF8 R fO hpair bFz
  apply wF5 R fO
  · intro u v w z
    rw [hpair u v w z, fO w z u v, hpair z w u v]
  · exact hunit
end PoincareMT.rH
end
section
open Set Filter
open scoped Topology BigOperators
theorem p60 {β : Type*}
    [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    [Qd β] [OrderClosedTopology β] [ContinuousAdd β]
    {f loss gain : ℝ → β} {a b : ℝ} (S : Finset ℝ)
    (hab : a ≤ b) (hS : (S : Set ℝ) ⊆ Ioc a b)
    (l7 : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      Disjoint (S : Set ℝ) (Ioc x y) → f y ≤ f x)
    (fpz : ∀ T ∈ S, ∃ L, Tendsto f (𝓝[<] T) (𝓝 L) ∧
      f T + loss T ≤ L + gain T) :
    f b + ∑ T ∈ S, loss T ≤ f a + ∑ T ∈ S, gain T := by
  classical
  induction S using Finset.induction_on_max generalizing a b with
  | empty =>
    simpa only [Finset.sum_empty, add_zero] using
      l7 a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab (by simp)
  | insert T S hST ih =>
    have hT : T ∈ Ioc a b := hS (Finset.mem_insert_self T S)
    let c := (insert a S).max' (Finset.insert_nonempty a S)
    have hac : a ≤ c := (insert a S).le_max' a (Finset.mem_insert_self a S)
    have hzc (z : ℝ) (hz : z ∈ S) : z ≤ c :=
      (insert a S).le_max' z (Finset.mem_insert_of_mem hz)
    have hcT : c < T := ((insert a S).max'_lt_iff _).mpr (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hT.1
      · exact hST z hz)
    obtain ⟨L, hlim, bqZ⟩ := fpz T (Finset.mem_insert_self T S)
    have hL : L + ∑ z ∈ S, loss z ≤ f a + ∑ z ∈ S, gain z := by
      apply le_of_tendsto (hlim.add_const (∑ z ∈ S, loss z))
      filter_upwards [Ioo_mem_nhdsLT hcT] with t ht
      apply ih (hac.trans ht.1.le)
      · intro z hz
        exact ⟨(hS (Finset.mem_insert_of_mem hz)).1, (hzc z hz).trans ht.1.le⟩
      · intro x hx y hy hxy hdisjoint
        apply l7 x ⟨hx.1, hx.2.trans (ht.2.le.trans hT.2)⟩
          y ⟨hy.1, hy.2.trans (ht.2.le.trans hT.2)⟩ hxy
        apply disjoint_left.mpr
        intro z hz hzxy
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (not_le_of_gt (hy.2.trans_lt ht.2)) hzxy.2
        · exact disjoint_left.mp hdisjoint hz hzxy
      · intro z hz
        exact fpz z (Finset.mem_insert_of_mem hz)
    have hlast : f b ≤ f T := by
      apply l7 T ⟨hT.1.le, hT.2⟩ b ⟨hab, le_rfl⟩ hT.2
      apply disjoint_left.mpr
      intro z hz hTz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (lt_irrefl _) hTz.1
      · exact (not_lt_of_gt (hST z hz)) hTz.1
    have hnot : T ∉ S := fun h => (lt_irrefl T) (hST T h)
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot]
    calc
      f b + (loss T + ∑ z ∈ S, loss z) =
          (f b + loss T) + ∑ z ∈ S, loss z := (add_assoc _ _ _).symm
      _ ≤ (L + gain T) + ∑ z ∈ S, loss z :=
        add_le_add ((add_le_add hlast le_rfl).trans bqZ) le_rfl
      _ = (L + ∑ z ∈ S, loss z) + gain T := by ac_rfl
      _ ≤ (f a + ∑ z ∈ S, gain z) + gain T := add_le_add hL le_rfl
      _ = f a + (gain T + ∑ z ∈ S, gain z) := by ac_rfl
end
section
open Set
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {Y : Type*} [Qb Y] [Qe ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem meO (g : RiemannianMetric n M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    {f : Qa ℝ (Fin n) → M} {y : Y}
    (hf : Jf (𝓡 n) (𝓡 n) f (L.symm y)) {r : ℝ}
    (hbound : ∀ v, g.cV (f (L.symm y))
      (mfderiv (𝓡 n) (𝓡 n) f (L.symm y) v) ≤ r * ‖L v‖)
    (v : Y) :
    g.cV ((f ∘ L.symm) y)
      (mfderiv 𝓘(ℝ, Y) (𝓡 n) (f ∘ L.symm) y v) ≤ r * ‖v‖ := by
  rw [mfderiv_comp y hf L.symm.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, L.symm.fderiv]
  change g.cV (f (L.symm y))
    (mfderiv (𝓡 n) (𝓡 n) f (L.symm y) (L.symm v)) ≤ r * ‖v‖
  simpa only [L.apply_symm_apply] using hbound (L.symm v)
set_option backward.isDefEq.respectTransparency false in
theorem meP (g : RiemannianMetric n M)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    (e : Qi (Qa ℝ (Fin n)) M)
    (he : e.MDifferentiable (𝓡 n) (𝓡 n)) {q : M} (hq : q ∈ e.target)
    {r : ℝ} (hr : 0 < r)
    (hbound : ∀ v, ‖L v‖ / r ≤ g.cV (e (e.symm q))
      (mfderiv (𝓡 n) (𝓡 n) e (e.symm q) v))
    (v : Qc (𝓡 n) q) :
    ‖mvfderiv (𝓡 n) (L ∘ e.symm) q v‖ ≤ r * g.cV q v := by
  have hcomp := congrArg (fun D ↦ D v) (he.comp_symm_deriv hq)
  change mfderiv (𝓡 n) (𝓡 n) e (e.symm q)
    (mfderiv (𝓡 n) (𝓡 n) e.symm q v) = v at hcomp
  have h := hbound (mfderiv (𝓡 n) (𝓡 n) e.symm q v)
  rw [hcomp, e.right_inv hq] at h
  have hchain : mvfderiv (𝓡 n) (L ∘ e.symm) q v =
      L (mfderiv (𝓡 n) (𝓡 n) e.symm q v) := by
    change mfderiv (𝓡 n) 𝓘(ℝ, Y) (L ∘ e.symm) q v = _
    rw [mfderiv_comp q L.differentiableAt.mdifferentiableAt
      (he.mdifferentiableAt_symm hq), mfderiv_eq_fderiv, L.fderiv]
    rfl
  rw [hchain]
  change ‖L (mfderiv (𝓡 n) (𝓡 n) e.symm q v)‖ ≤ r * g.cV q v
  exact (div_le_iff₀ hr).mp h |>.trans_eq (mul_comm _ _)
end PoincareMT.ahq.Measure
end
section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
noncomputable def axQ (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  (g.inner (f x)).bilinearComp (mfderiv (𝓡 n) (𝓡 n) f x)
    (mfderiv (𝓡 n) (𝓡 n) f x)
set_option backward.isDefEq.respectTransparency false in
theorem iCY
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x) (v : Qa ℝ (Fin n)) :
    Jb (fun y ↦ (⟨f y, mfderiv (𝓡 n) (𝓡 n) f y v⟩ :
      Jj (𝓡 n) M)) x := by
  have hD := (hf.mfderiv_const (m := 0) (by simp)).continuousAt
  have adi : Qv
      (fun y : Qa ℝ (Fin n) ↦
        (⟨y, v⟩ : Jj (𝓡 n) (Qa ℝ (Fin n)))) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  exact hD.clm_apply_of_inCoordinates adi.continuousAt hf.continuousAt
set_option backward.isDefEq.respectTransparency false in
theorem fVK (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x) :
    Jb (axQ g f) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  apply continuousAt_clm_apply.mpr
  intro v
  apply continuousAt_clm_apply.mpr
  intro w
  exact (iCY hf v).inner_bundle
    (iCY hf w)
set_option backward.isDefEq.respectTransparency false in
theorem meM (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) 1 f x)
    (hD : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ y in 𝓝 x, ∀ v : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) / r ≤
          g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ∧
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) ≤
          r * g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qc (𝓡 n) (f x) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap hD)
  have hcenter : ∀ v, axQ g f x v v = ‖L v‖ ^ 2 := by
    intro v
    exact real_inner_self_eq_norm_sq (L v)
  have h := meN
    (fVK g hf) L hcenter hr
  filter_upwards [h] with y hy
  intro v
  have hnorm : ‖L v‖ =
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) :=
    norm_eq_sqrt_real_inner (L v)
  have hvalue : Real.sqrt (axQ g f y v v) =
      g.cV (f y) (mfderiv (𝓡 n) (𝓡 n) f y v) := rfl
  simpa only [hnorm, hvalue] using hy v
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  {E : Type*} [Qb E] [Qe ℝ E]
set_option backward.isDefEq.respectTransparency false in
theorem me1
    (g : RiemannianMetric n M) {f : E → M}
    {S : Set E} (hS : Convex ℝ S) (hSopen : IsOpen S)
    (hf : Qr 𝓘(ℝ, E) (𝓡 n) 1 f S) {C : ℝ≥0}
    (hbound : ∀ x ∈ S, ∀ v : E,
      g.cV (f x) (mfderiv 𝓘(ℝ, E) (𝓡 n) f x v) ≤ C * ‖v‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hη : MapsTo η (Icc 0 1) S := by
    apply mapsTo_iff_image_subset.mpr
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      hS.segment_subset hx hy
  have bxM : Qx (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 1 η := η.contDiff.contMDiff
  have abf : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 (f ∘ η) (Icc 0 1) :=
    hf.comp bxM.contMDiffOn hη
  have hdist : g.edist (f x) (f y) ≤ Manifold.pathELength (𝓡 n) (f ∘ η) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hdist.trans
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hft := (hf.contMDiffAt (hSopen.mem_nhds (hη ht))).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp_mfderivWithin t hft
    (bxM.mdifferentiable one_ne_zero t).mdifferentiableWithinAt
    ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr (uniqueDiffOn_Icc zero_lt_one t ht))
  rw [hchain]
  change ‖mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t)
    (mfderivWithin (𝓘(ℝ, ℝ)) 𝓘(ℝ, E) η (Icc 0 1) t 1)‖ₑ ≤ _
  rw [mfderivWithin_eq_fderivWithin]
  let v := fderivWithin ℝ η (Icc 0 1) t 1
  have h := ENNReal.ofReal_le_ofReal (hbound (η t) (hη ht) v)
  have aB7 : ‖mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t) v‖ =
      g.cV (f (η t)) (mfderiv 𝓘(ℝ, E) (𝓡 n) f (η t) v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm, ofReal_norm] at h
  exact h
end PoincareMT.ahq.Measure
end
section
open MeasureTheory Set
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem isl
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    {S : Set (Qa ℝ (Fin n))} (hS : Convex ℝ S) (hSopen : IsOpen S)
    (hf : Qr (𝓡 n) (𝓡 n) 1 f S) {C : ℝ≥0}
    (hbound : ∀ x ∈ S, ∀ v : Qa ℝ (Fin n),
      g.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ C * ‖v‖)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) :
    g.edist (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) x y
  have hη : MapsTo η (Icc 0 1) S := by
    apply mapsTo_iff_image_subset.mpr
    simpa only [η, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap] using
      hS.segment_subset hx hy
  have bxM : Qx (𝓘(ℝ, ℝ)) (𝓡 n) 1 η :=
    η.contDiff.contMDiff
  have abf : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 (f ∘ η) (Icc 0 1) :=
    hf.comp bxM.contMDiffOn hη
  have hdist : g.edist (f x) (f y) ≤ Manifold.pathELength (𝓡 n) (f ∘ η) 0 1 :=
    Manifold.riemannianEDist_le_pathELength abf
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [η, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  apply hdist.trans
  rw [Manifold.pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_fderiv_lineMap_eq_edist,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hft := (hf.contMDiffAt (hSopen.mem_nhds (hη ht))).mdifferentiableAt one_ne_zero
  have hchain := mfderiv_comp_mfderivWithin t hft
    (bxM.mdifferentiable one_ne_zero t).mdifferentiableWithinAt
    ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt).mpr (uniqueDiffOn_Icc zero_lt_one t ht))
  rw [hchain]
  change ‖mfderiv (𝓡 n) (𝓡 n) f (η t)
    (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) η (Icc 0 1) t 1)‖ₑ ≤ _
  rw [mfderivWithin_eq_fderivWithin]
  let v := fderivWithin ℝ η (Icc 0 1) t 1
  have h := ENNReal.ofReal_le_ofReal (hbound (η t) (hη ht) v)
  have aB7 : ‖mfderiv (𝓡 n) (𝓡 n) f (η t) v‖ =
      g.cV (f (η t)) (mfderiv (𝓡 n) (𝓡 n) f (η t) v) :=
    norm_eq_sqrt_real_inner _
  rw [← aB7, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ofReal_norm, ofReal_norm] at h
  exact h
end PoincareMT.ahq.Measure
end
section
open Set Filter MeasureTheory
open scoped Topology
namespace PoincareMT.ahq.Measure
theorem meS {f B B' : ℝ → ℝ} {a b : ℝ}
    (hf : Qf f (Icc a b)) (hB : Qf B (Icc a b))
    (hB' : ∀ x ∈ Ico a b, Qg B (B' x) x)
    (ha : f a ≤ B a)
    (hsupport : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, ∃ d : ℝ,
      Qg g d x ∧ g x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ B' x) :
    ∀ x ∈ Icc a b, f x ≤ B x := by
  apply image_le_of_liminf_slope_right_le_deriv_boundary hf ha hB
    (fun x hx ↦ (hB' x hx).hasDerivWithinAt)
  intro x hx r hr
  obtain ⟨g, d, hd, heq, hdom, hbound⟩ := hsupport x hx
  exact iCZ hd heq hdom (hbound.trans_lt hr)
theorem meT {f h : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : Qf f (Icc a b)) (hh : Qv h)
    (hsupport : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, ∃ d : ℝ,
      Qg g d x ∧ g x = f x ∧
        (∀ᶠ y in 𝓝 x, f y ≤ g y) ∧ d ≤ h x) :
    f b - f a ≤ ∫ x in a..b, h x := by
  let B : ℝ → ℝ := fun t ↦ f a + ∫ x in a..t, h x
  have hB : ∀ t, Qg B (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable a t)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _
  have hBa : f a ≤ B a := by simp [B]
  have hcomp := meS hf
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt) (fun t _ ↦ hB t) hBa hsupport
      b ⟨hab, le_rfl⟩
  exact sub_le_iff_le_add.mpr (by simpa only [B, add_comm] using hcomp)
end PoincareMT.ahq.Measure
end
section
open Filter
open scoped BigOperators Topology
namespace PoincareMT.ahq.Measure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem meR
    {J : ℝ → ℝ} {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t : ℝ}
    (hJ : J =ᶠ[𝓝 t] (fun s ↦ Real.sqrt ((A s).det)))
    (hA : Qg A B t) (hAt : A t = 1) :
    Qg J (B.trace / 2) t := by
  exact (meG hA hAt).congr_of_eventuallyEq hJ
theorem gAt
    {J : ℝ → ℝ} {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t c : ℝ}
    (hc : c ≠ 0)
    (hJ : (fun s ↦ c * J s) =ᶠ[𝓝 t] (fun s ↦ Real.sqrt ((A s).det)))
    (hA : Qg A B t) (hAt : A t = 1) :
    Qg J (J t * (B.trace / 2)) t := by
  have hnorm : c * J t = 1 := by
    simpa only [hAt, Matrix.det_one, Real.sqrt_one] using hJ.eq_of_nhds
  have h := (meR hJ hA hAt).const_mul c⁻¹
  have hfun : (fun s ↦ c⁻¹ * (c * J s)) = J := by
    funext s
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rw [hfun] at h
  have hvalue : c⁻¹ = J t := by
    calc
      c⁻¹ = c⁻¹ * (c * J t) := by rw [hnorm, mul_one]
      _ = J t := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  simpa only [hvalue] using h
end PoincareMT.ahq.Measure
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.ahq
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [T3Space M]
theorem jLP (g : RiemannianMetric n M) (p : M) (r : ℝ) :
    IsOpen (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have he : g.ball p r = Metric.eball p (ENNReal.ofReal r) := by
    ext y
    change edist p y < ENNReal.ofReal r ↔ edist y p < ENNReal.ofReal r
    rw [edist_comm]
  rw [he]
  exact Metric.isOpen_eball
theorem yKx (g : RiemannianMetric n M) (p : M)
    {r R : ℝ} (hR : 0 < R) (hrR : r < R) :
    closure (g.ball p r) ⊆ g.ball p R := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hc : IsClosed {y : M | g.edist p y ≤ ENNReal.ofReal r} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hs : closure (g.ball p r) ⊆ {y : M | g.edist p y ≤ ENNReal.ofReal r} := by
    apply closure_minimal _ hc
    intro y hy
    exact (show g.edist p y < ENNReal.ofReal r from hy).le
  intro y hy
  exact (hs hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
end PoincareMT.ahq
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
def meA {n : ℕ} {M : Type u} {N : Type v}
    [Qd M] [Qd N]
    [Qh (Qa ℝ (Fin n)) M]
    [Qh (Qa ℝ (Fin n)) N]
    [Ql (𝓡 n) ∞ M] [Ql (𝓡 n) ∞ N]
    (f : M → N) (g : N → M) (U : Set M) (hU : IsOpen U)
    (hf : Qr (𝓡 n) (𝓡 n) ∞ f U)
    (hg : Qr (𝓡 n) (𝓡 n) ∞ g (f '' U))
    (hleft : LeftInvOn g f U)
    (hD : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qi M N where
  toFun := f
  invFun := g
  source := U
  target := f '' U
  map_source' := fun _ hx => mem_image_of_mem f hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [hleft hx]
  left_inv' := hleft
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hleft hx]
  open_source := hU
  open_target := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x, hx, rfl⟩
    rw [← Poincare.bVy
      (hf.contMDiffAt (hU.mem_nhds hx)) (hD x hx)]
    exact image_mem_map (hU.mem_nhds hx)
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT.RiemannianMetric
theorem ocp
    {F : ℝ → ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (b45 : ∀ t ∈ Icc 0 b,
      ConcaveOn ℝ (Icc 0 a) (fun s => F s t - s ^ 2))
    (gqB : ∀ s ∈ Icc 0 a,
      ConcaveOn ℝ (Icc 0 b) (fun t => F s t - t ^ 2))
    (bIb : ∀ s ∈ Icc 0 a, F s 0 = s ^ 2)
    (dOk : ∀ t ∈ Icc 0 b, F 0 t = t ^ 2) :
    ∀ s ∈ Icc 0 a, ∀ t ∈ Icc 0 b,
      F s t ≥ s ^ 2 + t ^ 2 -
        2 * s * t * ((a ^ 2 + b ^ 2 - F a b) / (2 * a * b)) := by
  exact Poincare.Analysis.txP ha hb b45 gqB
    bIb dOk
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
open Set Filter
open scoped Topology
namespace PoincareMT.Conjugate.Realization
theorem twq {E : Type*} [Qb E]
    [Qe ℝ E] {u : ℝ × ℝ → E} {U : Set E} {K : Set ℝ}
    (hK : Qp K) (hU : IsOpen U) (hcont : Qv u)
    (hmem : ∀ t ∈ K, u (0, t) ∈ U) :
    ∃ ε > 0, ∀ s ∈ Set.Ioo (-ε) ε, ∀ t ∈ K, u (s, t) ∈ U := by
  have key : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ∀ t ∈ K, u (s, t) ∈ U := by
    refine hK.eventually_forall_of_forall_eventually (fun t ht => ?_)
    have hpre : u ⁻¹' U ∈ 𝓝 ((0 : ℝ), t) := (hU.preimage hcont).mem_nhds (hmem t ht)
    filter_upwards [hpre] with z hz using hz
  rw [Metric.eventually_nhds_iff] at key
  obtain ⟨ε, hε, hkey⟩ := key
  refine ⟨ε, hε, fun s hs t ht => ?_⟩
  refine hkey ?_ t ht
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨hs.1, hs.2⟩
theorem obV {V : Set ℝ} {c d : ℝ} (hV : IsOpen V) (hcd : c ≤ d)
    (hsub : Set.Icc c d ⊆ V) :
    ∃ ρ > 0, Set.Icc (c - ρ) (d + ρ) ⊆ V := by
  have hK : Qp (Set.Icc c d) := isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hV hsub
  refine ⟨δ / 2, by linarith, fun x hx => hthick ?_⟩
  obtain ⟨hx1, hx2⟩ := hx
  rw [Metric.mem_thickening_iff]
  refine ⟨max c (min d x), ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩, ?_⟩
  rcases lt_or_ge x c with hxc | hxc
  · have hmin : min d x = x := min_eq_right (hxc.le.trans hcd)
    have hmax : max c x = c := max_eq_left hxc.le
    rw [hmin, hmax, Real.dist_eq, abs_of_neg (by linarith : x - c < 0)]
    linarith
  · rcases le_or_gt x d with hxd | hxd
    · have hmin : min d x = x := min_eq_right hxd
      have hmax : max c x = x := max_eq_right hxc
      rw [hmin, hmax, dist_self]
      linarith
    · have hmin : min d x = d := min_eq_left hxd.le
      have hmax : max c d = d := max_eq_right hcd
      rw [hmin, hmax, Real.dist_eq, abs_of_pos (by linarith : x - d > 0)]
      linarith
end PoincareMT.Conjugate.Realization
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PoincareMT.RiemannianMetric
theorem tu1 {F G : ℝ → ℝ≥0∞} (hF : Jl F) (hG : Jl G)
    {a b c : ℝ} (mD : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo b c,
      F s * G t ≤ F t * G s) :
    (∫⁻ s in Ioo b c, F s) * (∫⁻ t in Ioo a b, G t)
      ≤ (∫⁻ t in Ioo a b, F t) * (∫⁻ s in Ioo b c, G s) := by
  have hL : (∫⁻ s in Ioo b c, F s) * (∫⁻ t in Ioo a b, G t)
      = ∫⁻ s in Ioo b c, (∫⁻ t in Ioo a b, F s * G t) := by
    rw [← lintegral_mul_const _ hF]
    exact lintegral_congr fun s => (lintegral_const_mul (F s) hG).symm
  have hR : (∫⁻ t in Ioo a b, F t) * (∫⁻ s in Ioo b c, G s)
      = ∫⁻ s in Ioo b c, (∫⁻ t in Ioo a b, F t * G s) := by
    have hinner : ∀ s : ℝ,
        (∫⁻ t in Ioo a b, F t * G s) = (∫⁻ t in Ioo a b, F t) * G s :=
      fun s => lintegral_mul_const (G s) hF
    simp_rw [hinner]
    exact (lintegral_const_mul _ hG).symm
  rw [hL, hR]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  exact setLIntegral_mono' measurableSet_Ioo fun t ht => mD t ht s hs
theorem tu2 {Ω : Type*} [Qt Ω]
    (μ : Measure Ω) {A B : Ω → ℝ≥0∞} {C D : ℝ≥0∞}
    (hA : Jl A) (hB : Jl B)
    (mD : ∀ ω, B ω * C ≤ A ω * D) :
    (∫⁻ ω, B ω ∂μ) * C ≤ (∫⁻ ω, A ω ∂μ) * D := by
  rw [← lintegral_mul_const C hB, ← lintegral_mul_const D hA]
  exact lintegral_mono mD
theorem tu3 {Ω : Type*} [Qt Ω]
    (μ : Measure Ω) {F : Ω → ℝ → ℝ≥0∞} {G : ℝ → ℝ≥0∞}
    (hF : Jl (fun p : Ω × ℝ => F p.1 p.2)) (hG : Jl G)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂)
    (mD : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) r₁, ∀ s ∈ Ioo r₁ r₂,
      F ω s * G t ≤ F ω t * G s) :
    (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r₂, F ω t) ∂μ) *
        (∫⁻ t in Ioo (0 : ℝ) r₁, G t)
      ≤ (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r₁, F ω t) ∂μ) *
        (∫⁻ t in Ioo (0 : ℝ) r₂, G t) := by
  have tu4 : ∀ ω : Ω, Jl (F ω) :=
    fun ω => hF.comp measurable_prodMk_left
  have kUT : ∀ s : Set ℝ,
      Jl (fun ω : Ω => ∫⁻ t in s, F ω t) :=
    fun s => Measurable.lintegral_prod_right' (ν := volume.restrict s) hF
  have hsplit : ∀ H : ℝ → ℝ≥0∞,
      (∫⁻ t in Ioo (0 : ℝ) r₂, H t) =
        (∫⁻ t in Ioo (0 : ℝ) r₁, H t) + ∫⁻ t in Ioo r₁ r₂, H t := by
    intro H
    have hset : Ioo (0 : ℝ) r₁ ∪ Ico r₁ r₂ = Ioo (0 : ℝ) r₂ :=
      Set.Ioo_union_Ico_eq_Ioo hr₁ h12
    have hdisj : Disjoint (Ioo (0 : ℝ) r₁) (Ico r₁ r₂) :=
      Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_le.2 hx.2)
    rw [← hset, lintegral_union measurableSet_Ico hdisj]
    congr 1
    exact setLIntegral_congr (Ioo_ae_eq_Ico (a := r₁) (b := r₂)).symm
  let A : ℝ≥0∞ := ∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r₁, F ω t) ∂μ
  let B : ℝ≥0∞ := ∫⁻ ω, (∫⁻ t in Ioo r₁ r₂, F ω t) ∂μ
  let C : ℝ≥0∞ := ∫⁻ t in Ioo (0 : ℝ) r₁, G t
  let D : ℝ≥0∞ := ∫⁻ t in Ioo r₁ r₂, G t
  have o9 :
      (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r₂, F ω t) ∂μ) = A + B := by
    rw [show A = _ from rfl, show B = _ from rfl,
      ← lintegral_add_left (kUT (Ioo (0 : ℝ) r₁))]
    exact lintegral_congr fun ω => hsplit (F ω)
  have hBC : B * C ≤ A * D := by
    apply tu2 μ (kUT (Ioo (0 : ℝ) r₁))
      (kUT (Ioo r₁ r₂))
    intro ω
    exact tu1 (tu4 ω) hG (mD ω)
  rw [o9]
  rw [hsplit G]
  change (A + B) * C ≤ A * (C + D)
  calc
    (A + B) * C = A * C + B * C := by rw [add_mul]
    _ ≤ A * C + A * D := by
      simpa [add_comm] using add_le_add_left hBC (A * C)
    _ = A * (C + D) := by rw [mul_add]
theorem tuw {Ω : Type*} [Qt Ω]
    (μ : Measure Ω) {F : Ω → ℝ → ℝ≥0∞} {G : ℝ → ℝ≥0∞} {R : ℝ}
    (hF : Jl (fun p : Ω × ℝ => F p.1 p.2)) (hG : Jl G)
    (oq : ∀ r ∈ Ioo (0 : ℝ) R,
      (∫⁻ t in Ioo (0 : ℝ) r, G t) ≠ 0 ∧
        (∫⁻ t in Ioo (0 : ℝ) r, G t) ≠ ⊤)
    (mD : ∀ ω, ∀ t ∈ Ioo (0 : ℝ) R, ∀ s ∈ Ioo (0 : ℝ) R,
      t ≤ s → F ω s * G t ≤ F ω t * G s) :
    AntitoneOn (fun r : ℝ =>
      (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r, F ω t) ∂μ) /
        (∫⁻ t in Ioo (0 : ℝ) r, G t)) (Ioo 0 R) := by
  intro r hr s hs hrs
  have hc := tu3 μ hF hG hr.1 hrs
    (fun ω t ht u hu => mD ω t ⟨ht.1, ht.2.trans hr.2⟩
      u ⟨hr.1.trans hu.1, hu.2.trans hs.2⟩ (ht.2.trans hu.1).le)
  change
    (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) s, F ω t) ∂μ) /
        (∫⁻ t in Ioo (0 : ℝ) s, G t) ≤
      (∫⁻ ω, (∫⁻ t in Ioo (0 : ℝ) r, F ω t) ∂μ) /
        (∫⁻ t in Ioo (0 : ℝ) r, G t)
  apply (ENNReal.div_le_iff (oq s hs).1 (oq s hs).2).2
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
    (ENNReal.le_div_iff_mul_le (Or.inl (oq r hr).1)
      (Or.inl (oq r hr).2)).2 hc
end PoincareMT.RiemannianMetric
end
end
section
open Set
namespace PoincareMT.RiemannianMetric
private lemma tux (t : ℝ) : Real.sinh t ≤ t * Real.exp t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-2 * t)) (Real.exp_pos t).le
  rw [← Real.exp_add, show -2 * t + t = -t by ring] at h
  rw [Real.sinh_eq]
  nlinarith
lemma tuy {κ t : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) : t ≤ aI6 κ t := by
  by_cases hκ0 : κ = 0
  · simp [hκ0]
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))
    rw [aI6, if_neg hκ0, le_div_iff₀ hs]
    simpa only [mul_comm] using
      Real.self_le_sinh_iff.mpr (mul_nonneg hs.le ht)
lemma tuz {κ t : ℝ} (hκ : 0 ≤ κ) :
    aI6 κ t ≤ t * Real.exp (Real.sqrt κ * t) := by
  by_cases hκ0 : κ = 0
  · simp [hκ0]
  · have hs : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))
    rw [aI6, if_neg hκ0, div_le_iff₀ hs]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using tux (Real.sqrt κ * t)
lemma tuA {n : ℕ} {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) :
    akE n 0 r ≤ akE n κ r := by
  apply mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg n) (cF1 n))
  apply intervalIntegral.integral_mono_on hr
    (d2D n 0 0 r) (d2D n κ 0 r)
  intro t ht
  simp only [fb9]
  exact pow_le_pow_left₀ ht.1 (tuy hκ ht.1) _
lemma jeP {n : ℕ} {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) :
    akE n κ R ≤ akE n 0 R *
      Real.exp ((n - 1 : ℕ) * (Real.sqrt κ * R)) := by
  let E := Real.exp ((n - 1 : ℕ) * (Real.sqrt κ * R))
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 R) : aI6 κ t ^ (n - 1) ≤ t ^ (n - 1) * E := by
    have hs : aI6 κ t ≤ t * Real.exp (Real.sqrt κ * R) :=
      (tuz hκ).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (Real.sqrt_nonneg κ))) ht.1)
    have hp := pow_le_pow_left₀ (d2E hκ ht.1) hs (n - 1)
    simpa only [mul_pow, ← Real.exp_nat_mul, E] using hp
  have hi := intervalIntegral.integral_mono_on hR (d2D n κ 0 R)
    (((continuous_id.pow (n - 1)).mul continuous_const).intervalIntegrable 0 R) hpoint
  change (∫ u in (0 : ℝ)..R, aI6 κ u ^ (n - 1)) ≤
    ∫ u in (0 : ℝ)..R, u ^ (n - 1) * E at hi
  rw [intervalIntegral.integral_mul_const] at hi
  have h := mul_le_mul_of_nonneg_left hi
    (mul_nonneg (Nat.cast_nonneg n) (cF1 n))
  simpa only [akE, fb9, mul_assoc, E] using h
lemma nOc {n : ℕ} (hn : 1 ≤ n) {κ r R : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 < r) (hR : 0 ≤ R) :
    akE n κ R / akE n κ r ≤
      (R / r) ^ n * Real.exp ((n - 1 : ℕ) * (Real.sqrt κ * R)) := by
  have nW := tuA (n := n) hκ hr.le
  rw [c7h hn] at nW
  have hden : 0 < axf n * r ^ n :=
    mul_pos (bzK n) (pow_pos hr _)
  have h := div_le_div₀ (mul_nonneg (jeJ n (by norm_num) hR) (Real.exp_pos _).le)
    (jeP (n := n) hκ hR) hden nW
  rw [c7h hn] at h
  calc
    _ ≤ _ := h
    _ = _ := by
      rw [div_pow]
      field_simp [(bzK n).ne', hr.ne']
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
namespace PoincareMT.RiemannianMetric
theorem kUd {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    Qg (aI6 κ) (Real.cosh (Real.sqrt κ * t)) t := by
  by_cases hκ0 : κ = 0
  · subst κ
    change Qg (fun s => aI6 0 s) _ t
    simpa [aI6] using! hasDerivAt_id t
  · have yT : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))).ne'
    change Qg (fun s => aI6 κ s) _ t
    simpa [aI6, hκ0, yT] using
      (((hasDerivAt_id t).const_mul (Real.sqrt κ)).sinh).div_const (Real.sqrt κ)
theorem tuU {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    Qg (fun s => Real.cosh (Real.sqrt κ * s)) (κ * aI6 κ t) t := by
  by_cases hκ0 : κ = 0
  · subst κ
    simpa only [Real.sqrt_zero, zero_mul, Real.cosh_zero] using hasDerivAt_const t (1 : ℝ)
  · have yT : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hκ (Ne.symm hκ0))).ne'
    have heq : κ * aI6 κ t = Real.sinh (Real.sqrt κ * t) * Real.sqrt κ := by
      simp only [aI6, if_neg hκ0]
      rw [← mul_div_assoc]
      apply (div_eq_iff yT).2
      nlinarith only [congrArg (fun z : ℝ => z * Real.sinh (Real.sqrt κ * t))
        (Real.sq_sqrt hκ)]
    simpa only [id_eq, mul_one, heq] using
      (((hasDerivAt_id t).const_mul (Real.sqrt κ)).cosh)
theorem tuV
    {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 < R) {y y' y'' : ℝ → ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) R, Qg y (y' t) t)
    (hy' : Qf y' (Icc (0 : ℝ) R))
    (hy'' : ∀ t ∈ Ioo (0 : ℝ) R, Qg y' (y'' t) t)
    (hy0 : y 0 = 0)
    (hle : ∀ t ∈ Ioo (0 : ℝ) R, y'' t ≤ κ * y t) :
    AntitoneOn (fun t => y t / aI6 κ t) (Ioo (0 : ℝ) R) := by
  let W : ℝ → ℝ := fun t => y' t * aI6 κ t - y t * Real.cosh (Real.sqrt κ * t)
  have hyc : Qf y (Icc (0 : ℝ) R) :=
    fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hWc : Qf W (Icc (0 : ℝ) R) :=
    (hy'.mul (fG7 κ).continuousOn).sub
      (hyc.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).continuousOn)
  have hWd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      Qg W ((y'' t - κ * y t) * aI6 κ t) t := by
    convert! ((hy'' t ht).mul (kUd hκ t)).sub
      ((hy t ⟨ht.1.le, ht.2.le⟩).mul (tuU hκ t)) using 1
    ring
  have hWa : AntitoneOn W (Icc (0 : ℝ) R) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hWc
      (fun t ht => (hWd t (by simpa only [interior_Icc] using ht)).hasDerivWithinAt)
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) R := by simpa only [interior_Icc] using ht
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht'))
      (d2E hκ ht'.1.le)
  have hWle (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) : W t ≤ 0 := by
    simpa only [W, obr, hy0, mul_zero, zero_mul, sub_zero] using
      hWa ⟨le_rfl, hR.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
  have hquot (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      Qg (fun t => y t / aI6 κ t) (W t / aI6 κ t ^ 2) t :=
    (hy t ⟨ht.1.le, ht.2.le⟩).div (kUd hκ t) (d4P hκ ht.1).ne'
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun t ht => (hquot t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hquot t (by simpa only [interior_Ioo] using ht)).hasDerivWithinAt)
  intro t ht
  exact div_nonpos_of_nonpos_of_nonneg
    (hWle t (by simpa only [interior_Ioo] using ht)) (sq_nonneg _)
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
structure aO (g : RiemannianMetric n M) where
  connection : CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
    (Qc (𝓡 n) : M → Type _)
  smooth : CovariantDerivative.ContMDiffCovariantDerivative connection ∞
  aTg : connection.torsion = 0
  a7t :
    letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    connection.IsMetricCompatible
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {E : Type*} [Qb E] [Ja ℝ E]
  [FiniteDimensional ℝ E]
theorem bu6
    {A : E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hA : ∀ v, a * ‖v‖ ^ 2 ≤ A v v) : A.IsInvertible := by
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro v hv
    have hzero : A v v = 0 := by simp [hv]
    have hnorm : ‖v‖ = 0 := by
      by_contra hne
      have hn : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)
      have hp : 0 < a * ‖v‖ ^ 2 := mul_pos ha (sq_pos_of_pos hn)
      exact (not_lt_of_ge (hA v)) (by simpa [hzero] using hp)
    exact norm_eq_zero.mp hnorm
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ E).toLinearEquiv.finrank_eq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩
theorem kOM (a C : ℝ) :
    Qp {A : E →L[ℝ] E →L[ℝ] ℝ | ‖A‖ ≤ C ∧ ∀ v, a * ‖v‖ ^ 2 ≤ A v v} := by
  let : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) :=
    FiniteDimensional.proper ℝ (E →L[ℝ] E →L[ℝ] ℝ)
  apply (Metric.isCompact_iff_isClosed_bounded (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr
  constructor
  · have hn : IsClosed {A : E →L[ℝ] E →L[ℝ] ℝ | ‖A‖ ≤ C} :=
      isClosed_le (continuous_norm (E := E →L[ℝ] E →L[ℝ] ℝ)) continuous_const
    apply hn.inter
    change IsClosed {A : E →L[ℝ] E →L[ℝ] ℝ | ∀ v, a * ‖v‖ ^ 2 ≤ A v v}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous)
  · exact isBounded_iff_forall_norm_le.mpr ⟨C, fun _ hA => hA.1⟩
theorem hhX
    {a : ℝ} (ha : 0 < a) (C : ℝ) (n : ℕ) :
    aOZ n
      {A : E →L[ℝ] E →L[ℝ] ℝ | ‖A‖ ≤ C ∧ ∀ v, a * ‖v‖ ^ 2 ≤ A v v}
      (fun _ : Unit => ContinuousLinearMap.inverse) := by
  intro m _hm
  have hcont : Qf
      (iteratedFDeriv ℝ m (ContinuousLinearMap.inverse :
        (E →L[ℝ] E →L[ℝ] ℝ) → ((E →L[ℝ] ℝ) →L[ℝ] E)))
      {A : E →L[ℝ] E →L[ℝ] ℝ | ‖A‖ ≤ C ∧ ∀ v, a * ‖v‖ ^ 2 ≤ A v v} := by
    intro A hA
    exact ((bu6 ha hA.2).contDiffAt_map_inverse
      (n := m)).continuousAt_iteratedFDeriv le_rfl |>.continuousWithinAt
  obtain ⟨B, hB⟩ := (kOM (E := E) a C).exists_bound_of_continuousOn hcont
  exact ⟨B, fun _ A hA => hB A hA⟩
theorem sZP {ι : Type*} {U : Set E}
    (hU : IsOpen U) {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ i, Qq ℝ ∞ (A i) U) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i x, x ∈ U → ∀ v, a * ‖v‖ ^ 2 ≤ A i x v v) (i : ι) :
    Qq ℝ ∞ (fun x => (A i x).inverse) U := by
  intro x hx
  exact ((bu6 ha (hell i x hx)).contDiffAt_map_inverse.comp x
    ((hA i).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
theorem sZO {ι : Type*} {U : Set E}
    (hU : IsOpen U) {A : ι → E → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : ∀ i, Qq ℝ ∞ (A i) U)
    (qO : ∀ n, aOZ n U A) {a : ℝ} (ha : 0 < a)
    (hell : ∀ i x, x ∈ U → ∀ v, a * ‖v‖ ^ 2 ≤ A i x v v) (n : ℕ) :
    aOZ n U (fun i x => (A i x).inverse) := by
  obtain ⟨C, hC⟩ := qO 0 0 le_rfl
  let K := {B : E →L[ℝ] E →L[ℝ] ℝ | ‖B‖ ≤ C ∧ ∀ v, a * ‖v‖ ^ 2 ≤ B v v}
  let T := {B : E →L[ℝ] E →L[ℝ] ℝ | B.IsInvertible}
  have hT : IsOpen T := ContinuousLinearEquiv.isOpen
  have hK : K ⊆ T := fun B hB => bu6 ha hB.2
  have o9 : aOZ n K (fun _ : Unit => ContinuousLinearMap.inverse) := by
    intro m hm
    obtain ⟨B, hB⟩ := hhX (E := E) ha C n m hm
    exact ⟨B, fun _ x hx => hB () x hx⟩
  apply aOZ.sZF hU hT (qO n) o9
    (fun i => (hA i).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))
    (fun B hB => hB.contDiffAt_map_inverse.contDiffWithinAt) ?_ hK
  intro i x hx
  exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hC i x hx, hell i x hx⟩
end PoincareMT.aF4
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
theorem sZS
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M]
    {a b : ℝ} (hab : a < b) {γ : ℝ → M} {p : M}
    (hγ : Tendsto γ (𝓝[<] b) (𝓝 p)) :
    ∃ t₁ ∈ Ioo a b, ∃ K : Set (Qa ℝ (Fin n)),
      Qp K ∧ K ⊆ (extChartAt (𝓡 n) p).target ∧
      ∀ t ∈ Ioo t₁ b, γ t ∈ (extChartAt (𝓡 n) p).source ∧
        extChartAt (𝓡 n) p (γ t) ∈ K := by
  have hU : (extChartAt (𝓡 n) p).target ∈
      𝓝 (extChartAt (𝓡 n) p p) := by
    simpa using extChartAt_target_mem_nhdsWithin (I := 𝓡 n) p
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let K := Metric.closedBall (extChartAt (𝓡 n) p p) (r / 2)
  have hKU : K ⊆ (extChartAt (𝓡 n) p).target := by
    intro x hx
    apply hrU
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hx (by linarith))
  have c79 : (extChartAt (𝓡 n) p) ⁻¹' K ∈ 𝓝 p :=
    (continuousAt_extChartAt p).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ (half_pos hr))
  have htail : {t | γ t ∈ (extChartAt (𝓡 n) p).source ∧
      extChartAt (𝓡 n) p (γ t) ∈ K} ∈ 𝓝[<] b :=
    hγ (inter_mem (extChartAt_source_mem_nhds p) c79)
  obtain ⟨l, hl, hlγ⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp htail
  obtain ⟨t₁, hat, htb⟩ := exists_between (max_lt hab hl)
  refine ⟨t₁, ⟨lt_of_le_of_lt (le_max_left _ _) hat, htb⟩,
    K, isCompact_closedBall _ _, hKU, ?_⟩
  intro t ht
  exact hlγ ⟨lt_trans (lt_of_le_of_lt (le_max_right _ _) hat) ht.1, ht.2⟩
theorem sZU
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M]
    [Ql (𝓡 n) ∞ M] [T2Space M]
    (g : RiemannianMetric n M) {a b : ℝ} (hab : a < b)
    {γ : ℝ → M} {S : Set M} (hS : Qp S)
    (hγS : MapsTo γ (Ioo a b) S) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) ≤ C * EDist.edist s t) :
    ∃ p ∈ S, Tendsto γ (𝓝[<] b) (𝓝 p) := by
  let : Jr M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hI : Ioo a b ∈ 𝓝[<] b :=
    (mem_nhdsLT_iff_exists_Ioo_subset' hab).2 ⟨a, hab, Subset.rfl⟩
  have hL : Qz C γ (Ioo a b) := hC
  have hc : Cauchy (map γ (𝓝[<] b)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      hL.uniformContinuousOn (le_principal_iff.mpr hI)
  exact hS.isComplete _ hc (le_principal_iff.mpr (by
    change ∀ᶠ t in 𝓝[<] b, γ t ∈ S
    filter_upwards [hI] with t ht
    exact hγS ht))
theorem sXT
    {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M]
    [Ql (𝓡 n) ∞ M] [T2Space M]
    (g : RiemannianMetric n M) {a b : ℝ} (hab : a < b)
    {γ : ℝ → M} {S : Set M} (hS : Qp S)
    (hγS : MapsTo γ (Ioo a b) S) (C : ℝ≥0)
    (hC : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b,
      g.edist (γ s) (γ t) ≤ C * EDist.edist s t) :
    ∃ p ∈ S, ∃ t₁ ∈ Ioo a b, ∃ K : Set (Qa ℝ (Fin n)),
      Qp K ∧ K ⊆ (extChartAt (𝓡 n) p).target ∧
      ∀ t ∈ Ioo t₁ b, γ t ∈ (extChartAt (𝓡 n) p).source ∧
        extChartAt (𝓡 n) p (γ t) ∈ K := by
  obtain ⟨p, hpS, hp⟩ := sZU g hab hS hγS C hC
  exact ⟨p, hpS, sZS hab hp⟩
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set
open scoped ContDiff NNReal ENNReal
namespace Poincare.acI.Interior
section Compact
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem s4L {f : E → F}
    (hf : Qw ℝ ∞ f) (hc : Qj f) : MemHolder (1 / 2) f := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hf.fderiv_right (m := ∞) (by simp)).continuous
  let M' : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  let L' : ℝ≥0 := ⟨max 0 L, le_max_left _ _⟩
  have hnorm (x : E) : ‖f x‖ ≤ M' := (hM x).trans (le_max_right _ _)
  have hlip : LipschitzWith L' f :=
    lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) (fun x => by
      rw [← NNReal.coe_le_coe]
      exact (hL x).trans (le_max_right _ _))
  exact ((n1C hnorm).of_le_of_le hlip.holderWith
    (show (0 : ℝ≥0) ≤ 1 / 2 by positivity) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)).memHolder
theorem s4M {f : E → F}
    (hf : Qw ℝ ∞ f) (hc : Qj f) :
    MemHolder (1 / 2) (fderiv ℝ f) :=
  s4L (hf.fderiv_right (by simp)) (hc.fderiv ℝ)
end Compact
section Product
variable {X E F : Type*} [MetricSpace X]
  [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem s4z {A : X → E →L[ℝ] F} {f : X → E}
    {α HA Hf MA Mf : ℝ≥0} (hA : Jp HA α A) (hf : Jp Hf α f)
    (aUl : ∀ x, ‖A x‖ ≤ MA) (aDS : ∀ x, ‖f x‖ ≤ Mf) :
    Jp (MA * Hf + HA * Mf) α (fun x => A x (f x)) := by
  intro x y
  have hl6 : ‖A x - A y‖ ≤ (HA : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hA.dist_le x y
  have jky : ‖f x - f y‖ ≤ (Hf : ℝ) * dist x y ^ (α : ℝ) := by
    simpa only [dist_eq_norm] using hf.dist_le x y
  have hnorm : ‖A x (f x) - A y (f y)‖ ≤
      ((MA : ℝ) * (Hf : ℝ) + (HA : ℝ) * (Mf : ℝ)) * dist x y ^ (α : ℝ) := by
    have heq : A x (f x) - A y (f y) = A x (f x - f y) + (A x - A y) (f y) := by
      simp only [map_sub, sub_apply]
      abel
    calc
      _ ≤ ‖A x (f x - f y)‖ + ‖(A x - A y) (f y)‖ := by
        rw [heq]
        exact norm_add_le _ _
      _ ≤ ‖A x‖ * ‖f x - f y‖ + ‖A x - A y‖ * ‖f y‖ :=
        add_le_add ((A x).le_opNorm _) ((A x - A y).le_opNorm _)
      _ ≤ (MA : ℝ) * ((Hf : ℝ) * dist x y ^ (α : ℝ)) +
          ((HA : ℝ) * dist x y ^ (α : ℝ)) * (Mf : ℝ) :=
        add_le_add
          (mul_le_mul (aUl x) jky (norm_nonneg _) MA.coe_nonneg)
          (mul_le_mul hl6 (aDS y) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  rw [edist_nndist, edist_nndist,
    ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [coe_nndist, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_rpow,
    dist_eq_norm] using hnorm
end Product
section Absorption
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
theorem s4N {f : X → Y} {α a b : ℝ≥0}
    (hf : MemHolder α f) (ha : a < 1)
    (hstep : ∀ H : ℝ≥0, Jp H α f → Jp (a * H + b) α f) :
    Jp (b / (1 - a)) α f := by
  have hnorm : nnHolderNorm α f ≤ a * nnHolderNorm α f + b :=
    (hstep _ hf.holderWith).nnholderNorm_le
  apply hf.holderWith.mono
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_sub ha.le, NNReal.coe_one]
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  rw [le_div_iff₀ (show (0 : ℝ) < 1 - a by linarith)]
  have hn : (nnHolderNorm α f : ℝ) ≤ (a : ℝ) * nnHolderNorm α f + (b : ℝ) := by
    exact_mod_cast hnorm
  nlinarith only [hn]
end Absorption
section s4O
variable {E F : Type*} [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
theorem s4m {f : E → F}
    (hf : Qw ℝ ∞ f) (hc : Qj f) {a b : ℝ≥0} (ha : a < 1)
    (hstep : ∀ H : ℝ≥0, Jp H (1 / 2) (fderiv ℝ f) →
      Jp (a * H + b) (1 / 2) (fderiv ℝ f)) :
    Jp (b / (1 - a)) (1 / 2) (fderiv ℝ f) :=
  s4N (s4M hf hc) ha hstep
end s4O
end Poincare.acI.Interior
end
end
section
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace PoincareMT.atf
theorem n0s {n : ℕ}
    {μ : Measure (Qa ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qv f)
    {S : Set (Qa ℝ (Fin n))} (hS : Qp S) (q : ℝ≥0∞) :
    MemLp f q (μ.restrict S) := by
  let : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hS.bddAbove_image hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  exact hC (mem_image_of_mem _ hx)
theorem g9u {n : ℕ}
    {μ : Measure (Qa ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qv f)
    (z : Qa ℝ (Fin n)) (ρ : ℝ) (q : ℝ≥0∞) :
    MemLp f q (μ.restrict (Metric.closedBall z ρ)) :=
  n0s hf (isCompact_closedBall z ρ) q
theorem s10 {n : ℕ}
    {μ : Measure (Qa ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qv f)
    (z : Qa ℝ (Fin n)) (ρ : ℝ) (q : ℝ≥0∞) :
    MemLp f q (μ.restrict (Metric.ball z ρ)) :=
  (g9u hf z ρ q).mono_measure
    (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
theorem n0t {α : Type*} [Qt α]
    {μ : Measure α} {f : α → ℝ} (hfn : ∀ x, 0 ≤ f x)
    (q : ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (eLpNorm (fun x => f x ^ p) q μ).toReal ^ 2 =
      (eLpNorm f (q * ENNReal.ofReal p) μ).toReal ^ (2 * p) := by
  have heq := eLpNorm_norm_rpow (p := q) (μ := μ) f hp
  simp only [Real.norm_of_nonneg (hfn _)] at heq
  have hreal := congrArg ENNReal.toReal heq
  rw [← ENNReal.toReal_rpow] at hreal
  rw [hreal, ← Real.rpow_mul_natCast ENNReal.toReal_nonneg]
  congr 1
  norm_num
  ring
theorem s12 {n : ℕ}
    {μ : Measure (Qa ℝ (Fin n))} [IsFiniteMeasureOnCompacts μ]
    {S : Set (Qa ℝ (Fin n))} (hS : Qp S)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qv f)
    (hfn : ∀ x, 0 ≤ f x) {p : ℝ} (hp : 0 < p) :
    (∫ x in S, (f x ^ p) ^ 2 ∂μ) =
      (eLpNorm f (ENNReal.ofReal (2 * p)) (μ.restrict S)).toReal ^ (2 * p) := by
  have hfp : Qv (fun x => f x ^ p) := hf.rpow_const (fun _ => Or.inr hp.le)
  rw [← Poincare.Analysis.Sobolev.cYk
    (n0s hfp hS 2)]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    using n0t (μ := μ.restrict S) hfn 2 hp
end PoincareMT.atf
end
end
section
open Set Filter Manifold
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem kKk (g : RiemannianMetric n M) (q : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      let c := extChartAt (𝓡 n) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      Qp (c.symm '' Metric.closedBall (c q) r) ∧
      ∀ z ∈ Metric.closedBall (c q) r,
        (∀ v : Qa ℝ (Fin n),
          g.cV (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v) ≤ C * ‖v‖) ∧
        (∀ w : Qc (𝓡 n) (c.symm z),
          ‖mfderiv (𝓡 n) (𝓡 n) c (c.symm z) w‖ ≤ C * g.cV (c.symm z) w) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let c := extChartAt (𝓡 n) q
  obtain ⟨A, hA, yI⟩ := eventually_norm_mfderiv_extChartAt_lt (𝓡 n) q
  obtain ⟨B, hB, yQ⟩ :=
    eventually_norm_mfderivWithin_symm_extChartAt_lt (𝓡 n) q
  have dx4 : ∀ᶠ z in 𝓝 (c q), ‖mfderiv (𝓡 n) (𝓡 n) c.symm z‖ < B := by
    simpa [c, mfderivWithin_univ] using yQ
  have fE2 : ∀ᶠ z in 𝓝 (c q),
      ‖mfderiv (𝓡 n) (𝓡 n) c (c.symm z)‖ < A := by
    have hcont : Jb c.symm (c q) := continuousAt_extChartAt_symm q
    have heq : c.symm (c q) = q := by simp [c]
    have jjs : ∀ᶠ y in 𝓝 (c.symm (c q)),
        ‖mfderiv (𝓡 n) (𝓡 n) c y‖ < A := by
      simpa only [heq] using yI
    exact hcont.preimage_mem_nhds jjs
  have htarget : c.target ∈ 𝓝 (c q) := by
    simpa [c] using extChartAt_target_mem_nhdsWithin (I := 𝓡 n) q
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem htarget (dx4.and fE2))
  refine ⟨r, max A B, hr, lt_max_of_lt_left hA, ?_⟩
  dsimp only
  have hsub : Metric.closedBall (c q) r ⊆ c.target := fun z hz ↦ (hball hz).1
  refine ⟨hsub, (isCompact_closedBall (c q) r).image_of_continuousOn
    ((continuousOn_extChartAt_symm q).mono hsub), ?_⟩
  intro z hz
  obtain ⟨_, hzB, hzA⟩ := hball hz
  constructor
  · intro v
    have h := (mfderiv (𝓡 n) (𝓡 n) c.symm z).le_opNorm v
    have hnorm : ‖mfderiv (𝓡 n) (𝓡 n) c.symm z v‖ =
        g.cV (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v) := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hzB.le.trans (le_max_right A B))
      (norm_nonneg v))
  · intro w
    have h := (mfderiv (𝓡 n) (𝓡 n) c (c.symm z)).le_opNorm w
    have hnorm : ‖w‖ = g.cV (c.symm z) w := by
      rw [norm_eq_sqrt_real_inner]
      rfl
    rw [hnorm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hzA.le.trans (le_max_left A B))
      (Real.sqrt_nonneg _))
set_option backward.isDefEq.respectTransparency false in
theorem sXJ (g : RiemannianMetric n M) (q : M) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      let c := extChartAt (𝓡 n) q
      Metric.closedBall (c q) r ⊆ c.target ∧
      Qp (c.symm '' Metric.closedBall (c q) r) ∧
      ∀ z ∈ Metric.closedBall (c q) r, ∀ v : Qa ℝ (Fin n),
        ‖v‖ ≤ C * g.cV (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v) ∧
        g.cV (c.symm z) (mfderiv (𝓡 n) (𝓡 n) c.symm z v) ≤ C * ‖v‖ := by
  obtain ⟨r, C, hr, hC, htarget, hcompact, hbound⟩ := g.kKk q
  refine ⟨r, C, hr, hC, htarget, hcompact, ?_⟩
  intro z hz v
  refine ⟨?_, (hbound z hz).1 v⟩
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (htarget hz)
  have hcomp' : (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q)
      ((extChartAt (𝓡 n) q).symm z))
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v) = v := by
    have h := congrArg (fun L => L v) hcomp
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
    exact h
  simpa only [hcomp'] using (hbound z hz).2
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Filter Set TopologicalSpace
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
section sXF
variable {n : ℕ} {M : Type*} [Qd M]
    [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
    (lC : ∀ x y : M,
      chartAt (Qa ℝ (Fin n)) x = chartAt (Qa ℝ (Fin n)) y)
include lC
private lemma nYq (x y : M) :
    (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x).symmL ℝ y =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
  have hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
    rw [lC x y]
    exact mem_chart_source _ y
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  have kOh : achart (Qa ℝ (Fin n)) x =
      achart (Qa ℝ (Fin n)) y := Subtype.ext (lC x y)
  rw [kOh]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore (𝓡 n) M).coordChange_self
    (achart (Qa ℝ (Fin n)) y) y (mem_chart_source _ y) v
lemma dNh
    (x y : M) (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qc (𝓡 n))
      (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun z : M => Qc (𝓡 n) z →L[ℝ] ℝ) x y x y B = B := by
  have hy : y ∈ (trivializationAt (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun z : M => Qc (𝓡 n) z →L[ℝ] ℝ) x).baseSet := by
    simp [lC x y]
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp,
    Function.comp_apply, nYq lC]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy]
  simp +instances [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    nYq lC]
  rfl
private theorem sXG
    (B : M → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qx (𝓡 n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ B) :
    Qx (𝓡 n) ((𝓡 n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : M => Qc (𝓡 n) x →L[ℝ] Qc (𝓡 n) x →L[ℝ] ℝ)
        x (B x)) := by
  intro x
  rw [Bundle.contMDiffAt_section]
  simp only [hom_trivializationAt_apply, dNh lC]
  exact hB x
private noncomputable def sXH
    (B : M → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hsmooth : Qx (𝓡 n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ B)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (jG : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B x v v) :
    RiemannianMetric n M where
  inner x := B x
  symm := hsymm
  pos x := by
    change ∀ v : Qa ℝ (Fin n), v ≠ 0 → 0 < B x v v
    intro v hv
    obtain ⟨c, hc, hbound⟩ := jG x
    have hv' : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact (mul_pos hc hv').trans_le (hbound v)
  isVonNBounded x := by
    obtain ⟨c, hc, hbound⟩ := jG x
    change Bornology.IsVonNBounded ℝ
      {v : Qa ℝ (Fin n) | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ (Qa ℝ (Fin n)) (c⁻¹ + 1)).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < c⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hc]
      nlinarith [hbound v]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  contMDiff := sXG lC B hsmooth
theorem kOi
    (apT : ℕ → M → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : M → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hsmooth : Qx (𝓡 n)
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ B)
    (hsymm : ∀ k x v w, apT k x v w = apT k x w v)
    (hconv : ∀ x v w, Tendsto (fun k => apT k x v w) atTop (𝓝 (B x v w)))
    (jG : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ v, c * ‖v‖ ^ 2 ≤ apT k x v v) :
    ∃ g : RiemannianMetric n M, ∀ (x : M) (v w : Qc (𝓡 n) x),
      g.inner x v w = B x v w := by
  have sXI : ∀ x v w, B x v w = B x w v := by
    intro x v w
    apply tendsto_nhds_unique (hconv x v w)
    exact (hconv x w v).congr' (Eventually.of_forall fun k => hsymm k x w v)
  have jjr : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B x v v := by
    intro x
    obtain ⟨c, hc, hbound⟩ := jG x
    refine ⟨c, hc, fun v => ?_⟩
    exact ge_of_tendsto (hconv x v v) (hbound.mono fun k hk => hk v)
  exact ⟨sXH lC B hsmooth sXI jjr, fun _ _ _ => rfl⟩
end sXF
theorem kOj
    {n : ℕ} (U : Opens (Qa ℝ (Fin n)))
    (apT : ℕ → Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hsmooth : Qq ℝ ∞ B U)
    (hsymm : ∀ k x, x ∈ U → ∀ v w, apT k x v w = apT k x w v)
    (hconv : ∀ x, x ∈ U → ∀ v w,
      Tendsto (fun k => apT k x v w) atTop (𝓝 (B x v w)))
    (jG : ∀ x, x ∈ U → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      ∀ v, c * ‖v‖ ^ 2 ≤ apT k x v v) :
    ∃ g : RiemannianMetric n U, ∀ (x : U) (v w : Qc (𝓡 n) x),
      g.inner x v w = B x v w := by
  apply kOi (M := U) (fun x y => by simp [Opens.chartAt_eq])
    (fun k x => apT k x) (fun x => B x) ?_
    (fun k x => hsymm k x x.property) (fun x => hconv x x.property)
    (fun x => jG x x.property)
  intro x
  exact ((hsmooth x x.property).contDiffAt (U.isOpen.mem_nhds x.property)).contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓡 n) (U := U) x)
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aF4
variable {ι E F G : Type*}
  [Qb E] [Qe ℝ E]
  [Qb F] [Qe ℝ F]
  [Qb G] [Qe ℝ G]
private theorem nZn {n : ℕ} {s : Set E} {f : ι → E → F}
    (h : aOZ n s f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, m ≤ n → ∀ i x, x ∈ s →
      ‖iteratedFDeriv ℝ m (f i) x‖ ≤ C := by
  classical
  choose c hc using fun j : Finset.range (n + 1) =>
    h.bound_nonneg (Nat.le_of_lt_succ (Finset.mem_range.1 j.2))
  refine ⟨∑ j, c j, Finset.sum_nonneg (fun j _ => (hc j).1), ?_⟩
  intro m hm i x hx
  let j : Finset.range (n + 1) := ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm)⟩
  exact ((hc j).2 i x hx).trans
    (Finset.single_le_sum (fun k _ => (hc k).1) (Finset.mem_univ j))
theorem aOZ.congr {n : ℕ} {s : Set E} (hs : IsOpen s)
    {f g : ι → E → F} (h : aOZ n s f)
    (heq : ∀ i, EqOn (f i) (g i) s) : aOZ n s g :=
  (aOZ.congr_of_eventuallyEq hs heq).mp h
theorem aOZ.sub {n : ℕ} {s : Set E} (hs : IsOpen s)
    {f g : ι → E → F} (hf : aOZ n s f)
    (hg : aOZ n s g)
    (hcf : ∀ i, Qq ℝ ∞ (f i) s) (hcg : ∀ i, Qq ℝ ∞ (g i) s) :
    aOZ n s (fun i x => f i x - g i x) := by
  intro m hm
  obtain ⟨Cf, hCf⟩ := hf m hm
  obtain ⟨Cg, hCg⟩ := hg m hm
  refine ⟨Cf + Cg, fun i x hx => ?_⟩
  change ‖iteratedFDeriv ℝ m (f i - g i) x‖ ≤ Cf + Cg
  rw [iteratedFDeriv_sub_apply
    (((hcf i x hx).contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le_top))
    (((hcg i x hx).contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast le_top))]
  exact (norm_sub_le _ _).trans (add_le_add (hCf i x hx) (hCg i x hx))
theorem aOZ.clm {n : ℕ} {s : Set E} (hs : IsOpen s)
    {f : ι → E → F} (hf : aOZ n s f)
    (hcf : ∀ i, Qq ℝ ∞ (f i) s) (L : F →L[ℝ] G) :
    aOZ n s (fun i x => L (f i x)) := by
  intro m hm
  obtain ⟨C, hC⟩ := hf m hm
  refine ⟨‖L‖ * C, fun i x hx => ?_⟩
  exact (L.norm_iteratedFDeriv_comp_left ((hcf i x hx).contDiffAt (hs.mem_nhds hx))
    (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (hC i x hx) (norm_nonneg L))
theorem aOZ.bilinear {n : ℕ} {s : Set E} (hs : IsOpen s)
    {f : ι → E → F} {g : ι → E → G}
    {H : Type*} [Qb H] [Qe ℝ H]
    (hf : aOZ n s f) (hg : aOZ n s g)
    (hcf : ∀ i, Qq ℝ ∞ (f i) s) (hcg : ∀ i, Qq ℝ ∞ (g i) s)
    (B : F →L[ℝ] G →L[ℝ] H) :
    aOZ n s (fun i x => B (f i x) (g i x)) := by
  obtain ⟨Cf, hCf0, hCf⟩ := nZn hf
  obtain ⟨Cg, hCg0, hCg⟩ := nZn hg
  intro m hm
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Cf * Cg,
    fun i x hx => ?_⟩
  have hb := B.norm_iteratedFDerivWithin_le_of_bilinear
    (hcf i) (hcg i) hs.uniqueDiffOn hx (by exact_mod_cast le_top : (m : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (norm_nonneg B))
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  gcongr
  · exact hCf j (hjm.trans hm) i x hx
  · exact hCg (m - j) ((Nat.sub_le _ _).trans hm) i x hx
theorem aOZ.clm_comp {n : ℕ} {s : Set E} (hs : IsOpen s)
    {H : Type*} [Qb H] [Qe ℝ H]
    {f : ι → E → G →L[ℝ] H} {g : ι → E → F →L[ℝ] G}
    (hf : aOZ n s f) (hg : aOZ n s g)
    (hcf : ∀ i, Qq ℝ ∞ (f i) s) (hcg : ∀ i, Qq ℝ ∞ (g i) s) :
    aOZ n s (fun i x => (f i x).comp (g i x)) :=
  hf.bilinear hs hg hcf hcg (ContinuousLinearMap.compL ℝ F G H)
end PoincareMT.aF4
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [T3Space M]
theorem g93 (g : RiemannianMetric n M)
    (x y : M) (hxy : g.edist x y ≠ ⊤) {r ε : ℝ}
    (hr : 0 < r) (hε : 0 < ε) (hry : r < (g.edist x y).toReal) :
    ∃ z : M, g.edist x z = ENNReal.ofReal r ∧ g.edist z y ≠ ⊤ ∧
      (g.edist z y).toReal < (g.edist x y).toReal - r + ε := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have tO : g.edist x y < ENNReal.ofReal ((g.edist x y).toReal + ε) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hxy]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr
      (lt_add_of_pos_right _ hε)
  obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt tO
  have hcont : Qf (fun t => g.edist x (γ t)) (Icc (0 : ℝ) 1) :=
    (continuous_const.edist continuous_id).comp_continuousOn hγ.continuousOn
  have hrange : ENNReal.ofReal r ∈
      Icc (g.edist x (γ 0)) (g.edist x (γ 1)) := by
    rw [h0, h1]
    refine ⟨by simp only [edist, Manifold.riemannianEDist_self]; positivity, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal hxy]
    exact ENNReal.ofReal_le_ofReal hry.le
  obtain ⟨t, ht, hdist⟩ := intermediate_value_Icc zero_le_one hcont hrange
  have hleft : g.edist x (γ t) ≤ Manifold.pathELength (𝓡 n) γ 0 t :=
    Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1
  have hright : g.edist (γ t) y ≤ Manifold.pathELength (𝓡 n) γ t 1 :=
    Manifold.riemannianEDist_le_pathELength
      (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2
  have hsum : ENNReal.ofReal r + g.edist (γ t) y <
      ENNReal.ofReal ((g.edist x y).toReal + ε) := by
    rw [← hdist]
    exact (add_le_add hleft hright).trans_lt
      ((Manifold.pathELength_add ht.1 ht.2).trans_lt hlen)
  have hfinite : g.edist (γ t) y ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_add_self).trans hsum.le)
  refine ⟨γ t, hdist, hfinite, ?_⟩
  have hreal := (ENNReal.toReal_lt_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfinite⟩)
    ENNReal.ofReal_ne_top).mpr hsum
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hfinite,
    ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M] [T3Space M] [PreconnectedSpace M]
theorem edist_ne_top (g : RiemannianMetric n M) (x y : M) :
    g.edist x y ≠ ⊤ := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact Poincare.cOd x y
theorem toReal_edist_triangle (g : RiemannianMetric n M) (x y z : M) :
    (g.edist x z).toReal ≤ (g.edist x y).toReal + (g.edist y z).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [← ENNReal.toReal_add (g.edist_ne_top x y) (g.edist_ne_top y z)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨g.edist_ne_top x y, g.edist_ne_top y z⟩) Manifold.riemannianEDist_triangle
theorem cYB (g : RiemannianMetric n M) (O x y : M) :
    |(g.edist O x).toReal - (g.edist O y).toReal| ≤ (g.edist x y).toReal := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxy := g.toReal_edist_triangle O x y
  have hyx := g.toReal_edist_triangle O y x
  have hcomm : g.edist y x = g.edist x y := Manifold.riemannianEDist_comm
  rw [hcomm] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem aSv (g : RiemannianMetric n M) (O : M) :
    Qv (fun x ↦ (g.edist O x).toReal) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (ENNReal.continuousAt_toReal (g.edist_ne_top O x)).comp
    (continuous_const.edist continuous_id).continuousAt
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem crT (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b t : ℝ}
    (hγ : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    (ht : t ∈ Icc a b) :
    g.edist (γ a) (γ t) ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength
    (hγ.mono (Icc_subset_Icc_right ht.2)) rfl rfl ht.1).trans
      (Manifold.pathELength_mono le_rfl ht.2)
theorem eKs (g : RiemannianMetric n M)
    {γ : ℝ → M} {a b r : ℝ}
    (hγ : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    (hlen : g.pathELength γ a b < ENNReal.ofReal r) :
    MapsTo γ (Icc a b) (g.ball (γ a) r) := by
  intro t ht
  exact (g.crT hγ ht).trans_lt hlen
theorem cY5 (g : RiemannianMetric n M)
    (p q : M) {r : ℝ} (hq : q ∈ g.ball p r) :
    ∃ γ : ℝ → M, γ 0 = p ∧ γ 1 = q ∧
      Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc (0 : ℝ) 1) ∧
      g.pathELength γ 0 1 < ENNReal.ofReal r ∧
      MapsTo γ (Icc (0 : ℝ) 1) (g.ball p r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hq
  refine ⟨γ, h0, h1, hγ, hlen, ?_⟩
  simpa only [h0] using g.eKs hγ hlen
theorem n9u [T2Space M]
    (g : RiemannianMetric n M) (p : M) {r R : ℝ} (hR : 0 < R)
    (hrR : r < R) (hcompact : Qp (closure (g.ball p R))) :
    Qp {q | g.edist p q ≤ ENNReal.ofReal r} := by
  let : Jr M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply hcompact.of_isClosed_subset
  · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  · intro q hq
    exact subset_closure (hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR))
theorem to6 [T2Space M]
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qp (closure (g.ball p R))) (hq : q ∈ g.ball p R) :
    ∃ K : Set M, Qp K ∧ K ⊆ g.ball p R ∧
      ∀ l : ℝ≥0∞, g.edist p q < l → ∃ γ : ℝ → M,
        γ 0 = p ∧ γ 1 = q ∧
        Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc (0 : ℝ) 1) ∧
        g.pathELength γ 0 1 < l ∧ MapsTo γ (Icc (0 : ℝ) 1) K := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top)
  obtain ⟨r, hdr, hrR⟩ := exists_between (ENNReal.toReal_lt_of_lt_ofReal hq)
  have hdr' : g.edist p q < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hdr)).mpr hdr
  refine ⟨{x | g.edist p x ≤ ENNReal.ofReal r},
    g.n9u p hR hrR hcompact, ?_, ?_⟩
  · intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR)
  · intro l hl
    obtain ⟨γ, h0, h1, hγ, hlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (lt_min hl hdr')
    refine ⟨γ, h0, h1, hγ, hlen.trans_le (min_le_left _ _), ?_⟩
    intro t ht
    have hdist := g.crT hγ ht
    rw [h0] at hdist
    exact (hdist.trans_lt (hlen.trans_le (min_le_right _ _))).le
theorem toL [T2Space M]
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qp (closure (g.ball p R))) (hq : q ∈ g.ball p R) :
    ∃ K : Set M, Qp K ∧ K ⊆ g.ball p R ∧
      ∃ γ : ℕ → ℝ → M,
        (∀ k, γ k 0 = p ∧ γ k 1 = q ∧
          Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 (γ k) (Icc (0 : ℝ) 1) ∧
          MapsTo (γ k) (Icc (0 : ℝ) 1) K) ∧
        Tendsto (fun k => g.pathELength (γ k) 0 1) atTop (𝓝 (g.edist p q)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top)
  obtain ⟨K, hK, hKR, arf⟩ :=
    g.to6 p q hR hcompact hq
  have akM (k : ℕ) : g.edist p q <
      ENNReal.ofReal ((g.edist p q).toReal + 1 / ((k : ℝ) + 1)) := by
    apply (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  choose γ h0 h1 hγ hlen abP using fun k => arf _ (akM k)
  refine ⟨K, hK, hKR, γ, fun k => ⟨h0 k, h1 k, hγ k, abP k⟩, ?_⟩
  have ht : Tendsto (fun k : ℕ =>
      ENNReal.ofReal ((g.edist p q).toReal + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (g.edist p q)) := by
    have h : Tendsto (fun k : ℕ =>
        ENNReal.ofReal ((g.edist p q).toReal + 1 / ((k : ℝ) + 1)))
        atTop (𝓝 (ENNReal.ofReal ((g.edist p q).toReal + 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    simpa only [add_zero, ENNReal.ofReal_toReal hfinite] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro k
    exact Manifold.riemannianEDist_le_pathELength (hγ k) (h0 k) (h1 k) zero_le_one
  · exact fun k => (hlen k).le
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle Topology
open Filter Set Bundle Manifold
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem tpC (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qx (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f) (p : M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ∀ v,
      |mvfderiv (𝓡 n) f y v| ≤ B * g.cV y v := by
  let : RiemannianBundle (Qc (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let e := extChartAt (𝓡 n) p
  let F : Qa ℝ (Fin n) → ℝ := f ∘ e.symm
  have hF (y : M) (hy : y ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
      Qm ℝ ∞ F (e y) := by
    have h := (contMDiffAt_iff_source_of_mem_source hy).mp (hf.contMDiffAt (x := y))
    simpa [F, e, contMDiffWithinAt_iff_contDiffWithinAt, contDiffWithinAt_univ] using h
  have hc := (hF p (mem_chart_source _ p)).continuousAt_fderiv (by simp)
  have hb : ∀ᶠ z in 𝓝 (e p), ‖fderiv ℝ F z‖ < ‖fderiv ℝ F (e p)‖ + 1 :=
    hc.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨C, hC, lC⟩ := eventually_norm_mfderiv_extChartAt_lt (𝓡 n) p
  refine ⟨(‖fderiv ℝ F (e p)‖ + 1) * C, by positivity, ?_⟩
  have he : Jb e p := continuousAt_extChartAt p
  filter_upwards [he.eventually hb, lC,
    chart_source_mem_nhds (Qa ℝ (Fin n)) p] with y hy hcy hys
  intro v
  let := normedAddCommGroupTangentSpaceVectorSpace (e y)
  let := normedSpaceTangentSpaceVectorSpace (e y)
  have heq : f =ᶠ[𝓝 y] F ∘ e := by
    filter_upwards [(chartAt (Qa ℝ (Fin n)) p).open_source.mem_nhds hys] with z hz
    dsimp [F]
    rw [e.left_inv (by simpa [e] using hz)]
  have hmd : Jf (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) e y :=
    (contMDiffAt_extChartAt' (n := ∞) hys).mdifferentiableAt (by simp)
  rw [Poincare.aMc heq,
    mvfderiv_comp y ((hF y hys).differentiableAt (by simp)).mdifferentiableAt hmd]
  simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
  change |fderiv ℝ F (e y) (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) e y v)| ≤ _
  rw [← Real.norm_eq_abs]
  have hv := (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) e y).le_opNorm v
  have hfv := (fderiv ℝ F (e y)).le_opNorm
    (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) e y v)
  have hn : ‖v‖ = g.cV y v := rfl
  rw [hn] at hv
  apply hfv.trans
  calc
    ‖fderiv ℝ F (e y)‖ * ‖(mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) e y v :
      Qa ℝ (Fin n))‖
      ≤ (‖fderiv ℝ F (e p)‖ + 1) * (C * g.cV y v) :=
        mul_le_mul hy.le (hv.trans (mul_le_mul_of_nonneg_right hcy.le (Real.sqrt_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = ((‖fderiv ℝ F (e p)‖ + 1) * C) * g.cV y v := (mul_assoc _ _ _).symm
theorem n9D (g : RiemannianMetric n M)
    {f : M → ℝ} (hf : Qx (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f)
    {S : Set M} (hS : Qp S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ v,
      |mvfderiv (𝓡 n) f x v| ≤ B * g.cV x v := by
  classical
  choose B hB hlocal using tpC g hf
  let U (p : M) := {y | ∀ v, |mvfderiv (𝓡 n) f y v| ≤ B p * g.cV y v}
  obtain ⟨s, _, hs⟩ := hS.elim_nhds_subcover U (fun p _ ↦ hlocal p)
  refine ⟨∑ p ∈ s, B p, Finset.sum_nonneg (fun p _ ↦ hB p), ?_⟩
  intro x hx v
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact (hxp v).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun q _ ↦ hB q) hp) (Real.sqrt_nonneg _))
theorem g87 (g : RiemannianMetric n M)
    {f : M → ℝ} (hf : Qx (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f)
    (hc : Qj f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x v,
      |mvfderiv (𝓡 n) f x v| ≤ B * g.cV x v := by
  obtain ⟨B, hB, hbound⟩ := n9D g hf hc
  refine ⟨B, hB, ?_⟩
  intro x v
  by_cases hx : x ∈ tsupport f
  · exact hbound x hx v
  · have heq := notMem_tsupport_iff_eventuallyEq.mp hx
    rw [Poincare.aMc heq]
    change |mvfderiv (𝓡 n) (fun _ : M ↦ (0 : ℝ)) x v| ≤ _
    simpa only [mvfderiv_const, zero_apply, abs_zero, cV] using
      mul_nonneg hB (Real.sqrt_nonneg (g.inner x v v))
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem kTH
    (g : RiemannianMetric n M) {X : Type*} [Jo X]
    {γ : ℝ → M} {η : ℝ → X} {a b : ℝ}
    (hγ : Qr (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    (hη : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      EDist.edist (η s) (η t) ≤ g.edist (γ s) (γ t)) :
    eVariationOn η (Icc a b) ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply iSup_le
  rintro ⟨k, u, hmono, hu⟩
  have acW (i : ℕ) : EDist.edist (η (u (i + 1))) (η (u i)) ≤
      Manifold.pathELength (𝓡 n) γ (u i) (u (i + 1)) := by
    rw [edist_comm]
    exact (hη _ (hu i) _ (hu (i + 1))).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc (hu i).1 (hu (i + 1)).2)) rfl rfl
        (hmono (Nat.le_succ i)))
  have hsum (m : ℕ) :
      ∑ i ∈ Finset.range m, Manifold.pathELength (𝓡 n) γ (u i) (u (i + 1)) =
        Manifold.pathELength (𝓡 n) γ (u 0) (u m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih,
        Manifold.pathELength_add (hmono (Nat.zero_le m)) (hmono (Nat.le_succ m))]
  exact (Finset.sum_le_sum (fun i _ => acW i)).trans
    ((hsum k).trans_le (Manifold.pathELength_mono (hu 0).1 (hu k).2))
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem kKL
    {Ω : Set M} (hΩ : IsOpen Ω) {x : M} (hx : x ∈ Ω) :
    ∃ e : Qi (Qa ℝ (Fin n)) M,
      Qr (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qr (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ∃ K : Set (Qa ℝ (Fin n)), Qp K ∧ K ⊆ e.source ∧
        ∃ O : Set (Qa ℝ (Fin n)), IsOpen O ∧ O ⊆ K ∧
          x ∈ e '' O ∧ e '' O ⊆ Ω ∧ K ⊆ e ⁻¹' Ω := by
  let e := (chartAt (Qa ℝ (Fin n)) x).symm
  have hxT : x ∈ e.target := mem_chart_source _ _
  have hxS : e.symm x ∈ e.source ∩ e ⁻¹' Ω :=
    ⟨e.map_target hxT, by simpa only [mem_preimage, e.right_inv hxT] using hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((e.isOpen_inter_preimage hΩ).mem_nhds hxS)
  refine ⟨e, contMDiffOn_chart_symm, contMDiffOn_chart,
    Metric.closedBall (e.symm x) r, isCompact_closedBall _ _,
    hball.trans inter_subset_left, Metric.ball (e.symm x) r, Metric.isOpen_ball,
    Metric.ball_subset_closedBall, ?_, ?_, hball.trans inter_subset_right⟩
  · exact ⟨e.symm x, Metric.mem_ball_self hr, e.right_inv hxT⟩
  · rintro y ⟨z, hz, rfl⟩
    exact (hball (Metric.ball_subset_closedBall hz)).2
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M] [T2Space M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem tnd {K : Set M} (hK : Qp K) :
    ∃ (s : Finset M) (χ : M → M → ℝ),
      (∀ i, Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ (χ i)) ∧
      (∀ i, Qj (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ (chartAt (Qa ℝ (Fin n)) i).source) ∧
      (∀ i x, χ i x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ K, ∃ i ∈ s, χ i =ᶠ[𝓝 x] 1 := by
  classical
  let b (x : M) : SmoothBumpFunction (𝓡 n) x := Classical.choice inferInstance
  let U (x : M) := {y | (b x : M → ℝ) =ᶠ[𝓝 y] 1}
  have hU (x : M) : U x ∈ 𝓝 x := by
    exact eventually_eventually_nhds.mpr (b x).eventuallyEq_one
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨s, fun i => b i, fun i => (b i).contMDiff,
    fun i => (b i).hasCompactSupport, fun i => (b i).tsupport_subset_chartAt_source,
    fun i _ => (b i).mem_Icc, ?_⟩
  intro x hx
  obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hs hx)
  exact ⟨i, hi, hix⟩
theorem n80 {K : Set M} (hK : Qp K) :
    ∃ (s : Finset M) (ρ : SmoothPartitionOfUnity s (𝓡 n) M K),
      (∀ i, Qj (ρ i : M → ℝ)) ∧
      ∀ i, tsupport (ρ i : M → ℝ) ⊆
        (chartAt (Qa ℝ (Fin n)) (i : M)).source := by
  classical
  obtain ⟨s, χ, hχ, hχc, hχs, c7u, awy⟩ := tnd (n := n) hK
  let b : BumpCovering s M K :=
    { toFun := fun i => ⟨χ i, (hχ i).continuous⟩
      locallyFinite' := locallyFinite_of_finite _
      nonneg' := fun i x => (c7u i x).1
      le_one' := fun i x => (c7u i x).2
      eventuallyEq_one' := fun x hx => by
        obtain ⟨i, hi, hix⟩ := awy x hx
        exact ⟨⟨i, hi⟩, hix⟩ }
  let ρ := b.toSmoothPartitionOfUnity (fun i => hχ i)
  have hs (i : s) : tsupport (ρ i : M → ℝ) ⊆ tsupport (χ i) :=
    closure_mono (b.support_toPartitionOfUnity_subset i)
  exact ⟨s, ρ,
    fun i => (hχc i).of_isClosed_subset (isClosed_tsupport (ρ i : M → ℝ)) (hs i),
    fun i => (hs i).trans (hχs i)⟩
end PoincareMT.aO.Dirichlet
end
section
open scoped BigOperators RealInnerProductSpace
namespace PoincareMT.Homothety
variable {E : Type*} [Qb E] [Ja ℝ E]
  [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
theorem s6t
    (T U : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qu ι ℝ E) (c : Qu κ ℝ E) :
    (∑ i, ∑ j, ∑ k, ∑ l, T (b i) (b j) (b k) (b l) * U (b i) (b j) (b k) (b l)) =
      ∑ i, ∑ j, ∑ k, ∑ l, T (c i) (c j) (c k) (c l) * U (c i) (c j) (c k) (c l) := by
  have H := jkQ (T + U) b c
  simp only [LinearMap.add_apply, add_sq, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum] at H
  rw [jkQ T b c, jkQ U b c] at H
  linarith
def n2l (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ B u v • B)
    (fun u u' v ↦ by simp [add_smul])
    (fun a u v ↦ by simp [smul_smul])
    (fun u v v' ↦ by simp [add_smul])
    (fun a u v ↦ by simp [smul_smul])
omit [FiniteDimensional ℝ E] in
theorem s6u (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v w z : E) :
    n2l B u v w z = B u v * B w z := rfl
noncomputable def d4l (b : Qu ι ℝ E) (A : ι → ι → ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • ((innerₗ E (b i)).smulRight (innerₗ E (b j)))
omit [FiniteDimensional ℝ E] in
theorem jkU (b : Qu ι ℝ E)
    (A : ι → ι → ℝ) (i j : ι) : d4l b A (b i) (b j) = A i j := by
  classical
  simp [d4l, b.inner_eq_ite]
omit [FiniteDimensional ℝ E] in
theorem s6v (b : Qu ι ℝ E) (A : ι → ι → ℝ)
    (hA : ∀ i j, A i j = -A j i) (u v : E) :
    d4l b A u v = -d4l b A v u := by
  have H : d4l b A = -(d4l b A).flip := by
    apply b.toBasis.ext
    intro i
    apply b.toBasis.ext
    intro j
    change d4l b A (b i) (b j) = -d4l b A (b j) (b i)
    rw [jkU, jkU]
    exact hA i j
  exact congrArg (fun B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ ↦ B u v) H
noncomputable def goS (b : Qu ι ℝ E)
    (c : Qu κ ℝ E) (A : ι → ι → ℝ) : κ → κ → ℝ :=
  fun i j ↦ d4l b A (c i) (c j)
omit [FiniteDimensional ℝ E] in
theorem jkV (b : Qu ι ℝ E)
    (c : Qu κ ℝ E) (A : ι → ι → ℝ) (hA : ∀ i j, A i j = -A j i) :
    ∀ i j, goS b c A i j = -goS b c A j i :=
  fun i j ↦ s6v b A hA (c i) (c j)
theorem n2m (b : Qu ι ℝ E)
    (c : Qu κ ℝ E) (A : ι → ι → ℝ) :
    (∑ i, ∑ j, (A i j) ^ 2) = ∑ i, ∑ j, (goS b c A i j) ^ 2 := by
  simpa only [goS, jkU] using
    dkP (d4l b A) b c
noncomputable def d4k
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qu ι ℝ E) (A : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, A i j * A k l * T (b i) (b j) (b k) (b l)
theorem jkW
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qu ι ℝ E) (c : Qu κ ℝ E) (A : ι → ι → ℝ) :
    d4k T b A = d4k T c (goS b c A) := by
  simpa only [d4k, goS, s6u,
    jkU] using
    s6t (n2l (d4l b A)) T b c
theorem s6m
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qu ι ℝ E) (c : Qu κ ℝ E) :
    (∀ A : ι → ι → ℝ, (∀ i j, A i j = -A j i) → 0 ≤ d4k T b A) ↔
      ∀ A : κ → κ → ℝ, (∀ i j, A i j = -A j i) → 0 ≤ d4k T c A := by
  constructor
  · intro H A hA
    rw [jkW T c b A]
    exact H _ (jkV c b A hA)
  · intro H A hA
    rw [jkW T b c A]
    exact H _ (jkV b c A hA)
theorem s6n
    (T : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : Qu ι ℝ E) (c : Qu κ ℝ E) (K : ℝ) :
    (∀ A : ι → ι → ℝ, (∀ i j, A i j = -A j i) →
      |d4k T b A| ≤ K * ∑ i, ∑ j, (A i j) ^ 2) ↔
    ∀ A : κ → κ → ℝ, (∀ i j, A i j = -A j i) →
      |d4k T c A| ≤ K * ∑ i, ∑ j, (A i j) ^ 2 := by
  constructor
  · intro H A hA
    rw [jkW T c b A, n2m c b A]
    exact H _ (jkV c b A hA)
  · intro H A hA
    rw [jkW T b c A, n2m b c A]
    exact H _ (jkV b c A hA)
end PoincareMT.Homothety
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff Bundle ENNReal
namespace PoincareMT.LoopSpace
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
noncomputable def aPt (g : RiemannianMetric n M) (γ : ℝ → M) (t : ℝ) : ℝ :=
  g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
theorem cGn (g : RiemannianMetric n M) (γ : ℝ → M) (t : ℝ) :
    0 ≤ aPt g γ t := Real.sqrt_nonneg _
theorem bR2 (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : Qx 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) : Qv (aPt g γ) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have anc : Qv
      (fun t : ℝ => (⟨t, (1 : ℝ)⟩ : Jj 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have aev : Qv (fun t : ℝ =>
      (⟨γ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1⟩ : Jj (𝓡 n) M)) :=
    (hγ.continuous_tangentMap le_rfl).comp anc
  exact (aev.inner_bundle aev).sqrt
theorem cey
    (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : Qx 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) {a b : ℝ} (hab : a ≤ b) :
    g.pathELength γ a b = ENNReal.ofReal (∫ t in a..b, aPt g γ t) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hnorm (t : ℝ) : ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ₑ =
      ENNReal.ofReal (aPt g γ t) := by
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  simp_rw [hnorm]
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (bR2 g hγ).continuousOn.integrableOn_Icc
    (Eventually.of_forall (cGn g γ))).symm
end PoincareMT.LoopSpace
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qd M]
  [Qt M] [Ji M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
noncomputable def e6 (g : RiemannianMetric n M) : Measure M :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  Measure.euclideanHausdorffMeasure n
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
noncomputable def aO1 (n : ℕ) : ℝ≥0∞ :=
  MeasureTheory.volume (Metric.ball (0 : Qa ℝ (Fin n)) 1) /
    MeasureTheory.Measure.hausdorffMeasure (n : ℝ)
      (Metric.ball (0 : Qa ℝ (Fin n)) 1)
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M]
noncomputable def m7 [Qt M] [Ji M]
    [T3Space M] (g : RiemannianMetric n M) : MeasureTheory.Measure M :=
  letI : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qo (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Jh M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  aO1 n • MeasureTheory.Measure.hausdorffMeasure (n : ℝ)
end PoincareMT
end
section
open MeasureTheory Poincare.EuclideanSpace
namespace Poincare.bRN
def eoc (n : ℕ) :
    (ℝ × Qa ℝ (Fin n)) ≃ᵐ Qa ℝ (Fin (n + 1)) :=
  (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ))
@[simp]
lemma sWF {n : ℕ} (p : ℝ × Qa ℝ (Fin n)) :
    eoc n p = aJs p.1 p.2 := by
  simp [eoc, aJs, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv]
  exact ⟨rfl, rfl⟩
theorem kNU (n : ℕ) :
    MeasurePreserving (eoc n) := by
  exact (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.comp
      ((MeasurePreserving.id (volume : Measure ℝ)).prod
        (PiLp.volume_preserving_ofLp (Fin n))))
lemma ocM {n : ℕ} (t : ℝ) :
    Jl (aJs (n := n) t) := by
  simpa [Function.comp_def] using
    (eoc n).measurable.comp (measurable_const.prodMk measurable_id)
variable {n : ℕ} {E : Type*} [Qb E] [Qe ℝ E]
omit [Qe ℝ E] in
theorem ocN {F : Qa ℝ (Fin (n + 1)) → E} :
    Integrable (fun p : ℝ × Qa ℝ (Fin n) => F (aJs p.1 p.2)) ↔
      Integrable F := by
  simpa [Function.comp_def] using
    (kNU n).integrable_comp_emb
      (eoc n).measurableEmbedding (g := F)
theorem tzc {F : Qa ℝ (Fin (n + 1)) → E}
    (hF : Integrable F) :
    Integrable (fun t : ℝ => ∫ y : Qa ℝ (Fin n), F (aJs t y)) :=
  (ocN.mpr hF).integral_prod_left
theorem tzd {F : Qa ℝ (Fin (n + 1)) → E}
    (hF : Integrable F) :
    (∫ x, F x) = ∫ t : ℝ, ∫ y : Qa ℝ (Fin n), F (aJs t y) := by
  calc
    (∫ x, F x) = ∫ p : ℝ × Qa ℝ (Fin n), F (aJs p.1 p.2) := by
      simpa using ((kNU n).integral_comp' F).symm
    _ = _ := integral_prod _ (ocN.mpr hF)
theorem ty6
    {F : Qa ℝ (Fin (n + 1)) → E}
    {s : Set (Qa ℝ (Fin (n + 1)))}
    (hs : Jm s) (hF : IntegrableOn F s) :
    (∫ x in s, F x) =
      ∫ t : ℝ, ∫ y in aJs t ⁻¹' s, F (aJs t y) := by
  rw [← integral_indicator hs, tzd
    (hF.integrable_indicator hs)]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [← integral_indicator (hs.preimage (ocM t))]
  rfl
theorem ty5
    {F : Qa ℝ (Fin (n + 1)) → E}
    {s : Set (Qa ℝ (Fin (n + 1)))}
    (hs : Jm s) (hF : IntegrableOn F s) :
    Integrable (fun t : ℝ => ∫ y in aJs t ⁻¹' s, F (aJs t y)) := by
  have h := tzc (hF.integrable_indicator hs)
  convert h using 1
  funext t
  rw [← integral_indicator (hs.preimage (ocM t))]
  rfl
end Poincare.bRN
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qd M]
noncomputable def azX
    (e : Qi (Qa ℝ (Fin n)) M) (u : M → ℝ) :
    Qa ℝ (Fin n) → ℝ :=
  e.source.indicator (u ∘ e)
theorem b9z
    (e : Qi (Qa ℝ (Fin n)) M) (u : M → ℝ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    azX e u x = u (e x) :=
  indicator_of_mem hx _
theorem hE4
    (e : Qi (Qa ℝ (Fin n)) M) (u : M → ℝ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source) :
    azX e u =ᶠ[𝓝 x] u ∘ e := by
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact b9z e u hy
theorem fb0
    (e : Qi (Qa ℝ (Fin n)) M) {u : M → ℝ}
    (hc : Qj u) (hs : tsupport u ⊆ e.target) :
    tsupport (azX e u) ⊆ e.symm '' tsupport u := by
  have hK : Qp (e.symm '' tsupport u) :=
    hc.isCompact.image_of_continuousOn (e.symm.continuousOn.mono hs)
  apply closure_minimal _ hK.isClosed
  intro x hx
  have ax7 : x ∈ e.source := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  refine ⟨e x, subset_tsupport u ?_, e.left_inv ax7⟩
  simpa only [Function.mem_support, b9z e u ax7] using hx
theorem gp7
    (e : Qi (Qa ℝ (Fin n)) M) {u : M → ℝ}
    (hc : Qj u) (hs : tsupport u ⊆ e.target) :
    tsupport (azX e u) ⊆ e.source := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := fb0 e hc hs hx
  exact e.map_target (hs hy)
theorem dN8
    (e : Qi (Qa ℝ (Fin n)) M) {u : M → ℝ}
    (hc : Qj u) (hs : tsupport u ⊆ e.target) :
    Qj (azX e u) := by
  exact IsCompact.of_isClosed_subset
    (hc.isCompact.image_of_continuousOn (e.symm.continuousOn.mono hs))
    (isClosed_tsupport _) (fb0 e hc hs)
variable [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem eo5
    (e : Qi (Qa ℝ (Fin n)) M) {u : M → ℝ}
    (he : Qr (𝓡 n) (𝓡 n) ∞ e e.source)
    (hu : Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hc : Qj u) (hs : tsupport u ⊆ e.target) :
    Qw ℝ ∞ (azX e u) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ e.source
  · apply ContDiffAt.congr_of_eventuallyEq _ (hE4 e u hx)
    exact ((hu (e x)).comp x (he.contMDiffAt (e.open_source.mem_nhds hx))).contDiffAt
  · have hx' : x ∉ tsupport (azX e u) :=
      fun h => hx (gp7 e hc hs h)
    exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const
      (notMem_tsupport_iff_eventuallyEq.mp hx')
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qd M] [T3Space M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
  [SigmaCompactSpace M]
theorem ocy {u : M → ℝ}
    (hu : Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) (hc : Qj u) :
    ∃ (s : Finset M) (w : M → M → ℝ),
      (∀ i, Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) ∧
      (∀ i, Qj (w i)) ∧
      (∀ i, tsupport (w i) ⊆ (chartAt (Qa ℝ (Fin n)) i).source) ∧
      ∀ x, ∑ i ∈ s, w i x = u x := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 n) M
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact hc.isCompact
  refine ⟨hfinite.toFinset, fun i x => ρ i x * u x,
    (fun i => (ρ i).contMDiff.mul hu), (fun _ => hc.mul_left),
    (fun i => tsupport_mul_subset_left.trans (hρ i)), ?_⟩
  intro x
  have hs : Function.support (fun i => ρ i x * u x) ⊆ hfinite.toFinset := by
    intro i hi
    apply hfinite.mem_toFinset.mpr
    refine ⟨x, ?_, subset_tsupport u ?_⟩
    · exact (mul_ne_zero_iff.mp hi).1
    · exact (mul_ne_zero_iff.mp hi).2
  rw [← finsum_eq_sum_of_support_subset _ hs, ← finsum_mul,
    ρ.sum_eq_one (mem_univ x), one_mul]
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Poincare.dx2
theorem tym
    {n : ℕ} {M : Type*} [Jh M] [Qt M] [Ji M]
    (e : Qi (Qa ℝ (Fin n)) M)
    (A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    {U s : Set (Qa ℝ (Fin n))} (hU : U ⊆ e.source) (hs : s ⊆ U)
    {K : ℝ≥0}
    (hf : ∀ z ∈ U, ∀ w ∈ U, edist (e z) (e w) ≤ (K : ℝ≥0∞) * edist (A z) (A w))
    (hi : ∀ z ∈ U, ∀ w ∈ U, edist (A z) (A w) ≤ (K : ℝ≥0∞) * edist (e z) (e w)) :
    Measure.euclideanHausdorffMeasure n (e '' s) ≤
        (K : ℝ≥0∞) ^ n * (ENNReal.ofReal |A.toContinuousLinearMap.det| * volume s) ∧
      ENNReal.ofReal |A.toContinuousLinearMap.det| * volume s ≤
        (K : ℝ≥0∞) ^ n * Measure.euclideanHausdorffMeasure n (e '' s) := by
  have hvol : Measure.euclideanHausdorffMeasure n (A '' s) =
      ENNReal.ofReal |A.toContinuousLinearMap.det| * volume s := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Measure.addHaar_image_continuousLinearEquiv]
    rfl
  have yI : Qz K (e ∘ A.symm) (A '' s) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    simpa using hf z (hs hz) w (hs hw)
  have yQ : Qz K (A ∘ e.symm) (e '' s) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    simpa only [Function.comp_apply, e.left_inv (hU (hs hz)),
      e.left_inv (hU (hs hw))] using hi z (hs hz) w (hs hw)
  have himage : (e ∘ A.symm) '' (A '' s) = e '' s := by
    rw [← image_comp]
    simp [Function.comp_def]
  have gqC : (A ∘ e.symm) '' (e '' s) = A '' s := by
    rw [← image_comp]
    apply image_congr
    intro x hx
    simp [Function.comp_def, e.left_inv (hU (hs hx))]
  constructor
  · simpa only [himage, hvol] using eJb yI n
  · simpa only [gqC, hvol] using eJb yQ n
theorem tyn {X : Type*} [Qd X]
    {ρ : X → ℝ} {x : X} (hρ : Jb ρ x) (hpos : 0 < ρ x)
    {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ y in 𝓝 x, ρ x ≤ K * ρ y ∧ ρ y ≤ K * ρ x := by
  have hlt : ρ x < (K : ℝ) * ρ x := by
    exact lt_mul_of_one_lt_left hpos (by exact_mod_cast hK)
  filter_upwards [(continuousAt_const.mul hρ).eventually (lt_mem_nhds hlt),
    hρ.eventually (gt_mem_nhds hlt)] with y hy hy'
  exact ⟨hy.le, hy'.le⟩
theorem tyo
    {X M : Type*} [Qd X] [Qt X] [Ji X]
    [Qd M] [Qt M] [Ji M]
    (e : Qi X M) (μ : Measure M)
    {s : Set X} (hs : Jm s) (hse : s ⊆ e.source) :
    ((μ.restrict e.target).map e.symm) s = μ (e '' s) := by
  have hm : AEMeasurable e.symm (μ.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply' e.open_target.measurableSet,
    e.image_eq_target_inter_inv_preimage hse, inter_comm]
theorem tyq
    {X : Type*} [Qt X] {μ : Measure X} {s : Set X}
    (hs : Jm s) {ρ : X → ℝ} {c : ℝ} {K : ℝ≥0}
    (h : ∀ x ∈ s, c ≤ K * ρ x ∧ ρ x ≤ K * c) :
    ENNReal.ofReal c * μ s ≤ (K : ℝ≥0∞) * ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ ∧
      (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ) ≤ (K : ℝ≥0∞) * (ENNReal.ofReal c * μ s) := by
  constructor
  · calc
      ENNReal.ofReal c * μ s = ∫⁻ _ in s, ENNReal.ofReal c ∂μ := by simp
      _ ≤ ∫⁻ x in s, ENNReal.ofReal (K * ρ x) ∂μ :=
        setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (h x hx).1
      _ = (K : ℝ≥0∞) * ∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ := by
        simp_rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
  · calc
      (∫⁻ x in s, ENNReal.ofReal (ρ x) ∂μ) ≤ ∫⁻ _ in s, ENNReal.ofReal (K * c) ∂μ :=
        setLIntegral_mono' hs fun x hx ↦ ENNReal.ofReal_le_ofReal (h x hx).2
      _ = (K : ℝ≥0∞) * (ENNReal.ofReal c * μ s) := by
        simp [ENNReal.ofReal_mul K.coe_nonneg, mul_assoc]
theorem tyf
    {n : ℕ} {M : Type*} [Jh M] [Qt M] [Ji M]
    (e : Qi (Qa ℝ (Fin n)) M)
    {ρ : Qa ℝ (Fin n) → ℝ}
    (hρ : ∀ x ∈ e.source, Jb ρ x ∧ 0 < ρ x)
    (hlocal : ∀ x ∈ e.source, ∀ K : ℝ≥0, 1 < K →
      ∃ A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        |A.toContinuousLinearMap.det| = ρ x ∧
      ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
        (∀ z ∈ U, ∀ w ∈ U, edist (e z) (e w) ≤ (K : ℝ≥0∞) * edist (A z) (A w)) ∧
        (∀ z ∈ U, ∀ w ∈ U, edist (A z) (A w) ≤ (K : ℝ≥0∞) * edist (e z) (e w)))
    {s : Set (Qa ℝ (Fin n))} (hs : Jm s) (hse : s ⊆ e.source) :
    Measure.euclideanHausdorffMeasure n (e '' s) =
      ∫⁻ x in s, ENNReal.ofReal (ρ x) := by
  let μ := ((Measure.euclideanHausdorffMeasure n : Measure M).restrict e.target).map e.symm
  let ν := (volume : Measure (Qa ℝ (Fin n))).withDensity
    (fun x ↦ ENNReal.ofReal (ρ x))
  have hμ (t : Set (Qa ℝ (Fin n))) (ht : Jm t)
      (hte : t ⊆ e.source) : μ t = Measure.euclideanHausdorffMeasure n (e '' t) :=
    tyo e _ ht hte
  have hν (t : Set (Qa ℝ (Fin n))) (ht : Jm t) :
      ν t = ∫⁻ x in t, ENNReal.ofReal (ρ x) := withDensity_apply _ ht
  rw [← hμ s hs hse, ← hν s hs]
  apply tyl hs (n + 1)
  intro K hK x hx
  obtain ⟨A, hA, U, hUo, hUx, hUe, hUf, hUi⟩ := hlocal x (hse hx) K hK
  obtain ⟨V, asj, hVo, hVx⟩ := mem_nhds_iff.mp
    (tyn (hρ x (hse hx)).1 (hρ x (hse hx)).2 hK)
  refine ⟨U ∩ V, hUo.inter hVo, ⟨hUx, hVx⟩, fun t ht hts ↦ ?_⟩
  have htU : t ⊆ U := fun y hy ↦ (hts hy).1.1
  have htd := tyq (μ := volume) ht
    (fun y hy ↦ asj (hts hy).1.2)
  have htm := tym e A hUe htU hUf hUi
  rw [hA, ← hμ t ht (htU.trans hUe)] at htm
  rw [← hν t ht] at htd
  constructor
  · calc
      μ t ≤ (K : ℝ≥0∞) ^ n * (ENNReal.ofReal (ρ x) * volume t) := htm.1
      _ ≤ (K : ℝ≥0∞) ^ n * ((K : ℝ≥0∞) * ν t) := mul_le_mul_right htd.1 _
      _ = (K : ℝ≥0∞) ^ (n + 1) * ν t := by rw [pow_succ, mul_assoc]
  · calc
      ν t ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (ρ x) * volume t) := htd.2
      _ ≤ (K : ℝ≥0∞) * ((K : ℝ≥0∞) ^ n * μ t) := mul_le_mul_right htm.2 _
      _ = (K : ℝ≥0∞) ^ (n + 1) * μ t := by rw [pow_succ']; simp only [mul_assoc]
end Poincare.dx2
end
section
set_option autoImplicit true
open scoped ContDiff Manifold Topology
open Bundle
noncomputable section
namespace Poincare.Gluing
variable {E : Type*} [Qb E] [Qe ℝ E]
  {H : Type*} [Qd H] {I : Jc ℝ E H}
  {M : Type*} [Qd M] [Qh H M] [Ql I ∞ M]
  {E' : Type*} [Qb E'] [Qe ℝ E']
  {H' : Type*} [Qd H'] {J : Jc ℝ E' H'}
  {N : Type*} [Qd N] [Qh H' N] [Ql J ∞ N]
def bZ0 (g : Bundle.ContMDiffRiemannianMetric J ∞ E' (Qc J : N → Type _))
    (f : M → N) (x : M) :
    Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ :=
  let A : E →L[ℝ] E' := mfderiv I J f x
  let B : E' →L[ℝ] E' →L[ℝ] ℝ := g.inner (f x)
  (B.bilinearComp A A : E →L[ℝ] E →L[ℝ] ℝ)
theorem gnU (g : Bundle.ContMDiffRiemannianMetric J ∞ E' (Qc J : N → Type _)) {f : M → N} {x₀ : M}
    (hf : Qs I J ∞ f x₀) :
    Qs I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ (⟨x, bZ0 g f x⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ))) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set sT := trivializationAt E (Qc I) x₀ with hsT
  set tT := trivializationAt E' (Qc J) (f x₀) with htT
  have hx₀ : x₀ ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qc I) x₀
  have eI3 : f x₀ ∈ tT.baseSet := mem_baseSet_trivializationAt E' (Qc J) (f x₀)
  set D : M → (E →L[ℝ] E') :=
    inTangentCoordinates I J id f (fun x => mfderiv I J f x) x₀ with hD
  have cYD : Qs I 𝓘(ℝ, E →L[ℝ] E') ∞ D x₀ :=
    hf.mfderiv_const (by simp)
  set B : N → (E' →L[ℝ] E' →L[ℝ] ℝ) := fun y =>
    ContinuousLinearMap.inCoordinates E' (Qc J) (E' →L[ℝ] ℝ)
      (fun y => Qc J y →L[ℝ] ℝ) (f x₀) y (f x₀) y (g.inner y) with hB
  have aHj : Qs J 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ B (f x₀) :=
    ((contMDiffAt_hom_bundle _).mp g.contMDiff.contMDiffAt).2
  have hcomp : Qs I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x => ((D x).precomp ℝ).comp ((B (f x)).comp (D x))) x₀ := by
    have h1 : Qs I 𝓘(ℝ, E →L[ℝ] E' →L[ℝ] ℝ) ∞
        (fun x => (B (f x)).comp (D x)) x₀ :=
      (aHj.comp x₀ hf).clm_comp cYD
    exact (ContMDiffAt.clm_precomp (F₃ := ℝ) cYD).clm_comp h1
  refine hcomp.congr_of_eventuallyEq ?_
  have hUs : {x | x ∈ sT.baseSet} ∈ 𝓝 x₀ := sT.open_baseSet.mem_nhds hx₀
  have hUt : {x | f x ∈ tT.baseSet} ∈ 𝓝 x₀ :=
    hf.continuousAt (tT.open_baseSet.mem_nhds eI3)
  filter_upwards [hUs, hUt] with x hx hfx
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have hRHS : (((ContinuousLinearMap.precomp ℝ (D x)).comp ((B (f x)).comp (D x))) a) b
      = B (f x) (D x a) (D x b) := rfl
  have hkey : ∀ u : E, tT.symm (f x) (D x u) = mfderiv I J f x (sT.symm x u) := by
    intro u
    have hDu : D x u = tT.continuousLinearEquivAt ℝ (f x) hfx
        (mfderiv I J f x ((sT.continuousLinearEquivAt ℝ x hx).symm u)) := by
      rw [hD]
      simp only [inTangentCoordinates, id_eq]
      rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
      rfl
    have d32 : (tT.symm (f x) : E' → Qc J (f x))
        = ⇑(tT.continuousLinearEquivAt ℝ (f x) hfx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq tT hfx]
      funext y
      exact (tT.symmL_apply hfx y).symm
    have d33 : (sT.symm x : E → Qc I x)
        = ⇑(sT.continuousLinearEquivAt ℝ x hx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq sT hx]
      funext y
      exact (sT.symmL_apply hx y).symm
    rw [hDu, d32, ContinuousLinearEquiv.symm_apply_apply, d33]
  rw [hRHS, hB]
  have fEY : trivializationAt ℝ (Bundle.Trivial N ℝ) (f x₀) =
      Bundle.Trivial.trivialization N ℝ := Bundle.Trivial.eq_trivialization N ℝ _
  have eI4 : trivializationAt ℝ (Bundle.Trivial M ℝ) x₀ =
      Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial N ℝ) hfx hfx (by simp)]
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hx hx (by simp)]
  simp only [fEY, eI4, Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe,
    id_eq, bZ0, ← htT, ← hsT, hkey]
  rfl
omit [Ql I ∞ M] [Ql J ∞ N] in
theorem kNX {q : M → N} {s : N → M} {y : N}
    (hs : Jf J I s y) (hq : Jf I J q (s y))
    (hsec : ∀ᶠ z in 𝓝 y, q (s z) = z) (u : Qc J y) :
    mfderiv I J q (s y) (mfderiv J I s y u) = u := by
  have hEq : q ∘ s =ᶠ[𝓝 y] id := hsec
  have hd : mfderiv J J (q ∘ s) y = ContinuousLinearMap.id ℝ (Qc J y) := by
    rw [hEq.mfderiv_eq, mfderiv_id]
  rw [mfderiv_comp y hq hs] at hd
  exact congrArg (fun L : Qc J y →L[ℝ] Qc J y => L u) hd
end Poincare.Gluing
end
end
section
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.RiemannianMetric.Induced
open Bornology Bundle Manifold ContinuousLinearMap
open scoped Manifold ContDiff _root_.Topology
private theorem sXg {F : Type*} [Qb F] [Qe ℝ F]
    [FiniteDimensional ℝ F] (q : F →L[ℝ] F →L[ℝ] ℝ) (hpos : ∀ v : F, v ≠ 0 → 0 < q v v) :
    Bornology.IsVonNBounded ℝ {v : F | q v v < 1} := by
  rcases subsingleton_or_nontrivial F with hs | hn
  · exact Set.Finite.isVonNBounded (𝕜 := ℝ) (Set.toFinite _)
  have hcompact : Qp (Metric.sphere (0 : F) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : F) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Qv fun v : F => q v v := q.continuous.clm_apply continuous_id
  obtain ⟨v₀, g79, kJx⟩ := hcompact.exists_isMinOn hne hcont.continuousOn
  set c := q v₀ v₀ with hc_def
  have kJy : v₀ ≠ 0 := by
    intro h; rw [mem_sphere_iff_norm, sub_zero, h, norm_zero] at g79; norm_num at g79
  have hc : 0 < c := hpos v₀ kJy
  have bVM : ∀ v : F, c * ‖v‖ ^ 2 ≤ q v v := by
    intro v; rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      set u := ‖v‖⁻¹ • v with hu
      have hmem : u ∈ Metric.sphere (0 : F) 1 := by
        rw [mem_sphere_iff_norm, sub_zero, hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]
      have hqu : c ≤ q u u := kJx hmem
      have hexp : q v v = ‖v‖ ^ 2 * q u u := by
        rw [hu]; simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; field_simp
      rw [hexp]; nlinarith [hqu, sq_nonneg ‖v‖]
  apply Bornology.IsVonNBounded.subset _ (NormedSpace.isVonNBounded_ball ℝ F (Real.sqrt (1 / c) + 1))
  intro v hv; simp only [Set.mem_setOf_eq] at hv; rw [Metric.mem_ball, dist_zero_right]
  have h1 : c * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt (bVM v) hv
  have h2 : ‖v‖ ^ 2 < 1 / c := by rw [lt_div_iff₀ hc]; linarith [mul_comm c (‖v‖^2)]
  have h3 : ‖v‖ < Real.sqrt (1 / c) := by
    rw [show ‖v‖ = Real.sqrt (‖v‖^2) by rw [Real.sqrt_sq (norm_nonneg _)]]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) h2
  linarith [Real.sqrt_nonneg (1/c)]
section Pullback
variable
  {E : Type*} [Qb E] [Qe ℝ E]
  {H : Type*} [Qd H] {I : Jc ℝ E H}
  {M : Type*} [Qd M] [Qh H M] [Ql I ∞ M]
  {E' : Type*} [Qb E'] [Qe ℝ E']
  {H' : Type*} [Qd H'] {I' : Jc ℝ E' H'}
  {M' : Type*} [Qd M'] [Qh H' M'] [Ql I' ∞ M']
noncomputable def jjo
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ) (F : M → M') (p : M) :
    Qc I p →L[ℝ] Qc I p →L[ℝ] ℝ :=
  let A : E →L[ℝ] E' := mfderiv I I' F p
  let B : E' →L[ℝ] E' →L[ℝ] ℝ := b (F p)
  (B.bilinearComp A A : E →L[ℝ] E →L[ℝ] ℝ)
omit [Ql I ∞ M] [Ql I' ∞ M'] in
@[simp] theorem aeZb
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ) (F : M → M') (p : M)
    (v w : Qc I p) :
    jjo b F p v w = b (F p) (mfderiv I I' F p v) (mfderiv I I' F p w) :=
  rfl
noncomputable def d35 (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : M' → Type _)) (F : M → M') (p : M) :
    Qc I p →L[ℝ] Qc I p →L[ℝ] ℝ :=
  jjo (fun y => g'.inner y) F p
omit [Ql I ∞ M] in
@[simp] theorem jjl (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _)) (F : M → M') (p : M)
    (v w : Qc I p) :
    d35 g' F p v w = g'.inner (F p) (mfderiv I I' F p v) (mfderiv I I' F p w) :=
  rfl
omit [Ql I ∞ M] in
theorem sXh (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : M' → Type _)) (F : M → M') (p : M)
    (v w : Qc I p) :
    d35 g' F p v w = d35 g' F p w v := by
  simp only [jjl]
  exact g'.symm _ _ _
omit [Ql I ∞ M] in
theorem nYg (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : M' → Type _)) (F : M → M') :
    (∀ (p : M) (v : Qc I p), v ≠ 0 → 0 < d35 g' F p v v) ↔
      ∀ p : M, Function.Injective (mfderiv I I' F p) := by
  constructor
  ·
    intro hpos p
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have := hpos p v hv0
    rw [jjl, hv] at this
    simp at this
  ·
    intro ajq p v hv
    rw [jjl]
    exact g'.pos _ _ fun h => hv (ajq p (by rw [h, map_zero]))
noncomputable def nYh
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ) {F : M → M'}
    (A : ∀ x : M, Qc I x →L[ℝ] Qc I' (F x)) (p : M) :
    Qc I p →L[ℝ] Qc I p →L[ℝ] ℝ :=
  let A' : E →L[ℝ] E' := A p
  let B : E' →L[ℝ] E' →L[ℝ] ℝ := b (F p)
  (B.bilinearComp A' A' : E →L[ℝ] E →L[ℝ] ℝ)
omit [Ql I ∞ M] [Ql I' ∞ M'] in
@[simp] theorem sXi
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ) {F : M → M'}
    (A : ∀ x : M, Qc I x →L[ℝ] Qc I' (F x)) (p : M)
    (v w : Qc I p) :
    nYh b A p v w = b (F p) (A p v) (A p w) :=
  rfl
theorem sXj
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ)
    (hb : Qx I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun y ↦ (⟨y, b y⟩ :
        Bundle.TotalSpace (E' →L[ℝ] E' →L[ℝ] ℝ)
          (fun y ↦ Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ))))
    {F : M → M'} {x₀ : M} (hF : Qs I I' ∞ F x₀)
    (A : ∀ x : M, Qc I x →L[ℝ] Qc I' (F x))
    (hA : Qs I 𝓘(ℝ, E →L[ℝ] E') ∞ (inTangentCoordinates I I' id F A x₀) x₀) :
    Qs I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ (⟨x, nYh b A x⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ))) x₀ := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  set sT := trivializationAt E (Qc I) x₀ with hsT
  set tT := trivializationAt E' (Qc I' : M' → Type _) (F x₀) with htT
  have hx₀ : x₀ ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qc I) x₀
  have eI3 : F x₀ ∈ tT.baseSet := mem_baseSet_trivializationAt E' (Qc I' : M' → Type _) (F x₀)
  set D : M → (E →L[ℝ] E') := inTangentCoordinates I I' id F A x₀ with hD
  set G : M' → (E' →L[ℝ] E' →L[ℝ] ℝ) := fun y =>
    ContinuousLinearMap.inCoordinates E' (Qc I' : M' → Type _) (E' →L[ℝ] ℝ)
      (fun y => Qc I' y →L[ℝ] ℝ) (F x₀) y (F x₀) y (b y) with hG
  have c70 : Qs I' 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ G (F x₀) :=
    ((contMDiffAt_hom_bundle _).mp hb.contMDiffAt).2
  have hΨ : Qs I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x => ((D x).precomp ℝ).comp ((G (F x)).comp (D x))) x₀ := by
    have h1 : Qs I 𝓘(ℝ, E →L[ℝ] E' →L[ℝ] ℝ) ∞
        (fun x => (G (F x)).comp (D x)) x₀ :=
      (c70.comp x₀ hF).clm_comp hA
    exact (ContMDiffAt.clm_precomp (F₃ := ℝ) hA).clm_comp h1
  refine hΨ.congr_of_eventuallyEq ?_
  have hUs : {x | x ∈ sT.baseSet} ∈ 𝓝 x₀ := sT.open_baseSet.mem_nhds hx₀
  have hUt : {x | F x ∈ tT.baseSet} ∈ 𝓝 x₀ :=
    hF.continuousAt (tT.open_baseSet.mem_nhds eI3)
  filter_upwards [hUs, hUt] with x hx hfx
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b' => ?_
  have hRHS : (((ContinuousLinearMap.precomp ℝ (D x)).comp ((G (F x)).comp (D x))) a) b'
      = G (F x) (D x a) (D x b') := rfl
  have hkey : ∀ u : E, tT.symm (F x) (D x u) = A x (sT.symm x u) := by
    intro u
    have hDu : D x u = tT.continuousLinearEquivAt ℝ (F x) hfx
        (A x ((sT.continuousLinearEquivAt ℝ x hx).symm u)) := by
      rw [hD]
      simp only [inTangentCoordinates, id_eq]
      rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
      rfl
    have d32 : (tT.symm (F x) : E' → Qc I' (F x))
        = ⇑(tT.continuousLinearEquivAt ℝ (F x) hfx).symm := rfl
    have d33 : (sT.symm x : E → Qc I x)
        = ⇑(sT.continuousLinearEquivAt ℝ x hx).symm := rfl
    rw [hDu, d32, ContinuousLinearEquiv.symm_apply_apply, d33]
  rw [hRHS, hG]
  have sXk :
      trivializationAt ℝ (Bundle.Trivial M' ℝ) (F x₀) = Bundle.Trivial.trivialization M' ℝ :=
    Bundle.Trivial.eq_trivialization M' ℝ _
  have eI4 : trivializationAt ℝ (Bundle.Trivial M ℝ) x₀ = Bundle.Trivial.trivialization M ℝ :=
    Bundle.Trivial.eq_trivialization M ℝ _
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M' ℝ) hfx hfx (by simp)]
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hx hx (by simp)]
  simp only [sXk, eI4, Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    sXi, ← htT, ← hsT, hkey]
theorem sXl
    (b : ∀ y : M', Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ)
    (hb : Qx I' (I'.prod 𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ)) ∞
      (fun y ↦ (⟨y, b y⟩ :
        Bundle.TotalSpace (E' →L[ℝ] E' →L[ℝ] ℝ)
          (fun y ↦ Qc I' y →L[ℝ] Qc I' y →L[ℝ] ℝ))))
    {F : M → M'} (hF : Qx I I' ∞ F) :
    Qx I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ (⟨x, jjo b F x⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ))) := fun x₀ =>
  sXj b hb hF.contMDiffAt (fun x => mfderiv I I' F x)
    (hF.contMDiffAt.mfderiv_const (by simp))
theorem kNZ (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : M' → Type _)) {F : M → M'}
    (hF : Qx I I' ∞ F) :
    Qx I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ (⟨x, d35 g' F x⟩ :
        Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x ↦ Qc I x →L[ℝ] Qc I x →L[ℝ] ℝ))) :=
  sXl (fun y => g'.inner y) g'.contMDiff hF
variable [FiniteDimensional ℝ E]
noncomputable def aOU (g' : Bundle.ContMDiffRiemannianMetric I' ∞ E' (Qc I' : M' → Type _)) (F : M → M')
    (hF : Qx I I' ∞ F) (ajq : ∀ p : M, Function.Injective (mfderiv I I' F p)) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (Qc I : M → Type _) where
  inner p := d35 g' F p
  symm p v w := sXh g' F p v w
  pos p v hv := (nYg g' F).mpr ajq p v hv
  isVonNBounded p := by
    refine sXg (F := E) (d35 g' F p) (fun v hv => ?_)
    exact (nYg g' F).mpr ajq p v hv
  contMDiff := kNZ g' hF
end Pullback
end PoincareMT.RiemannianMetric.Induced
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem ceO
    {E : Type*} [Qb E] [Qe ℝ E]
    {f : E → M} {x : E}
    (hf : Qs 𝓘(ℝ, E) (𝓡 n) ∞ f x)
    (v : E) :
    Qs 𝓘(ℝ, E) ((𝓡 n).prod (𝓡 n)) ∞
      (fun y => TotalSpace.mk' (Qa ℝ (Fin n)) (f y)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) f y v)) x := by
  have hv : Qs 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y
        (E := Qc 𝓘(ℝ, E)) v) x := by
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const (c := v)⟩
  exact (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates hv hf
omit [Ql (𝓡 n) ∞ M] in
theorem dNd
    {E : Type*} [Qb E] [Qe ℝ E]
    {f : ℝ × E → M} {t : ℝ} {x : E}
    (hf : Jf 𝓘(ℝ, ℝ × E) (𝓡 n) f (t, x)) (v : E) :
    mfderiv 𝓘(ℝ, E) (𝓡 n) (fun y => f (t, y)) x v =
      mfderiv 𝓘(ℝ, ℝ × E) (𝓡 n) f (t, x) (0, v) := by
  have hi : Jk (fun y : E => (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h := mfderiv_comp x hf hi.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hi.fderiv] at h
  exact congrArg (fun A => A v) h
theorem faQ
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qs (𝓡 n) (𝓡 n) ∞ f x)
    (v w : Qa ℝ (Fin n)) :
    Qm ℝ ∞ (fun y =>
      g.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y v)
        (mfderiv (𝓡 n) (𝓡 n) f y w)) x := by
  have hg := (g.contMDiff (f x)).comp x hf
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (ceO hf v) (ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simp at hh
  convert! contMDiffAt_iff_contDiffAt.mp hh using 1
theorem jjf (g : RiemannianMetric n M) (x : M)
    (A : Qa ℝ (Fin n) →ₗ[ℝ] Qc (𝓡 n) x)
    (hA : Function.Injective A) :
    (Matrix.of (fun a b : Fin n => g.inner x
      (A (EuclideanSpace.basisFun (Fin n) ℝ a))
      (A (EuclideanSpace.basisFun (Fin n) ℝ b)))).det ≠ 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change (Matrix.gram ℝ (fun a => A (EuclideanSpace.basisFun (Fin n) ℝ a))).det ≠ 0
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.map' A
      (LinearMap.ker_eq_bot.mpr hA))
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh (Qa ℝ (Fin n)) M] [Ql (𝓡 n) ∞ M]
theorem aUb
    (g : RiemannianMetric n M) (γ : ℝ → M) (a b : ℝ) :
    g.pathELength γ a b = ∫⁻ u in Icc a b,
      ENNReal.ofReal (g.cV (γ u) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ u 1)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  rw [pathELength, Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  congr 1
  funext u
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
theorem dxh
    (g h : RiemannianMetric n M) (γ : ℝ → M) (a b C : ℝ)
    (hC : 0 ≤ C)
    (hbound : ∀ u ∈ Icc a b, ∀ v : Qc (𝓡 n) (γ u),
      h.cV (γ u) v ≤ C * g.cV (γ u) v) :
    h.pathELength γ a b ≤ ENNReal.ofReal C * g.pathELength γ a b := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro u hu
  exact (ENNReal.ofReal_le_ofReal (hbound u hu _)).trans_eq
    (ENNReal.ofReal_mul hC)
theorem dxi
    (g h : RiemannianMetric n M) (p : M) (r C : ℝ) (hC : 0 < C)
    (hbound : ∀ x ∈ g.ball p r, ∀ v : Qc (𝓡 n) x,
      h.cV x v ≤ C * g.cV x v) :
    g.ball p r ⊆ h.ball p (C * r) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro x hx
  obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
    Manifold.exists_lt_of_riemannianEDist_lt hx
  have bKQ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ g.ball p r := by
    intro u hu
    apply lt_of_le_of_lt _ bxq
    exact (Manifold.riemannianEDist_le_pathELength
      (aFm.mono (Icc_subset_Icc le_rfl hu.2)) hγ0 rfl hu.1).trans
      (Manifold.pathELength_mono le_rfl hu.2)
  have uj := dxh g h γ 0 1 C hC.le
    (fun u hu ↦ hbound (γ u) (bKQ u hu))
  have hdist : h.edist p x ≤ h.pathELength γ 0 1 := by
    let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_le_pathELength aFm hγ0 hγ1 zero_le_one
  change h.edist p x < ENNReal.ofReal (C * r)
  rw [ENNReal.ofReal_mul hC.le]
  exact (hdist.trans uj).trans_lt
    (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top bxq)
theorem fDc
    (g h : RiemannianMetric n M) (p : M) (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hbound : ∀ z ∈ g.ball p (3 * r), ∀ v : Qc (𝓡 n) z,
      h.cV z v ≤ C * g.cV z v)
    {x y : M} (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    h.edist x y ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxy : g.edist x y < ENNReal.ofReal (2 * r) := by
    calc
      g.edist x y ≤ g.edist x p + g.edist p y := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by simpa [ball, edist, Manifold.riemannianEDist_comm] using hx) hy
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le]; congr 1; ring
  have hdiv : h.edist x y / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (lt_min hb hxy)
    have bKQ : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ g.ball p (3 * r) := by
      intro u hu
      have hxu : g.edist x (γ u) < ENNReal.ofReal (2 * r) := by
        exact ((Manifold.riemannianEDist_le_pathELength
          (aFm.mono (Icc_subset_Icc le_rfl hu.2)) hγ0 rfl hu.1).trans
          (Manifold.pathELength_mono le_rfl hu.2)).trans_lt
          (bxq.trans_le (min_le_right _ _))
      calc
        g.edist p (γ u) ≤ g.edist p x + g.edist x (γ u) :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hx hxu
        _ = ENNReal.ofReal (3 * r) := by
          rw [← ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * r)]; congr 1; ring
    have uj := dxh g h γ 0 1 C hC.le
      (fun u hu ↦ hbound (γ u) (bKQ u hu))
    have hdist : h.edist x y ≤ h.pathELength γ 0 1 := by
      let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength aFm hγ0 hγ1 zero_le_one
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top).mpr
    calc
      h.edist x y ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := hdist.trans uj
      _ ≤ b * ENNReal.ofReal C := by
        rw [mul_comm b]
        exact mul_le_mul_right (bxq.le.trans (min_le_left _ _)) _
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top).mp hdiv
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.q6
variable {E H : Type*} [Qb E] [Qe ℝ E]
  [Qd H] {I : Jc ℝ E H}
  {X : Type*} [Qd X] [Qh H X] [Ql I 1 X]
theorem sPp
    {F : ℝ × X → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hF : Qr ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞ F (J ×ˢ univ)) :
    Qf (fun q : ℝ × X => fderiv ℝ (fun t => F (t, q.2)) q.1 1) (J ×ˢ univ) := by
  intro q hq
  have hFq := hF.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hq)
  let f := fun (r : ℝ × X) (t : ℝ) => F (t, r.2)
  have hf : Qs (((𝓘(ℝ, ℝ)).prod I).prod (𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (q, q.1) :=
    hFq.comp (q, q.1) (contMDiffAt_snd.prodMk contMDiffAt_fst.snd)
  have hd := hf.mfderiv (m := ∞) f Prod.fst contMDiffAt_fst (by simp)
  simp only [inTangentCoordinates_model_space, mfderiv_eq_fderiv] at hd
  exact (hd.clm_apply contMDiffAt_const).continuousAt.continuousWithinAt
theorem sIV [T2Space X] [CompactSpace X]
    [Qt X] [Ji X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {F : ℝ × X → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : Qr ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞ F
      (Ioo (-ε) ε ×ˢ univ)) :
    Qy ℝ (fun s => ∫ x, F (s, x) ∂μ) 0 := by
  let G := fun s x => fderiv ℝ (fun t => F (t, x)) s 1
  have hG : Qf (Function.uncurry G) (Ioo (-ε) ε ×ˢ univ) :=
    sPp isOpen_Ioo hF
  have sO (s : ℝ) (hs : s ∈ Ioo (-ε) ε) : Qv (fun x => F (s, x)) :=
    hF.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨hs, mem_univ x⟩)
  have hdiff (s : ℝ) (hs : s ∈ Ioo (-ε) ε) (x : X) :
      Qg (fun t => F (t, x)) (G s x) s := by
    have hsmooth : Qs ((𝓘(ℝ, ℝ)).prod I) 𝓘(ℝ, ℝ) ∞ F (s, x) := hF.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hs, mem_univ x⟩)
    have htime : Qs 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => F (t, x)) s :=
      hsmooth.comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    exact (contMDiffAt_iff_contDiffAt.mp htime).differentiableAt (by simp)
      |>.hasFDerivAt.hasDerivAt
  exact (kMi (μ := μ) isCompact_univ hε
    sO hG hdiff (fun _ _ x hx => False.elim (hx (mem_univ x)))).2.differentiableAt
end PoincareMT.q6
end
section
open Set Filter MeasureTheory Metric Complex
open scoped Topology ContDiff
namespace PoincareMT.q6
private theorem sPz (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  apply Complex.ext <;>
    simp [Complex.polarCoord_symm_apply, circleMap_zero_re, circleMap_zero_im,
      cos_ofReal_re, sin_ofReal_re]
private theorem sPA {r : ℝ} (hr : 0 < r)
    (hr3 : r < 3) (θ : ℝ) :
    r • cOP (circleMap 0 r θ) =
      (Real.pi⁻¹ : ℝ) • (circleMap 0 1 θ)⁻¹ := by
  have hm : circleMap 0 r θ ∈ ball (0 : ℂ) 3 := by
    simpa only [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr] using hr3
  rw [cOP, indicator_of_mem hm]
  simp only [circleMap_zero, ofReal_one, one_mul, real_smul, mul_inv_rev]
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  field_simp
variable {V : Type*} [Qb V] [Qe ℂ V]
  [Qe ℝ V] [IsScalarTower ℝ ℂ V]
theorem sPB (f : ℂ → V) (z : ℂ) :
    dkn f z =
      ∫ p in Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi,
        (Real.pi⁻¹ : ℝ) • ((circleMap 0 1 p.2)⁻¹ •
          f (z - circleMap 0 p.1 p.2)) := by
  classical
  let S : Set (ℝ × ℝ) := Iio (3 : ℝ) ×ˢ univ
  have hS : Jm S := measurableSet_Iio.prod MeasurableSet.univ
  have hset : S ∩ polarCoord.target =
      Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi := by
    ext p
    simp only [S, polarCoord_target, mem_inter_iff, mem_prod, mem_Iio,
      mem_univ, and_true, mem_Ioi, mem_Ioo]
    tauto
  change (∫ w : ℂ, cOP w • f (z - w)) = _
  rw [← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ p in polarCoord.target,
        S.indicator (fun p => (Real.pi⁻¹ : ℝ) •
          ((circleMap 0 1 p.2)⁻¹ • f (z - circleMap 0 p.1 p.2))) p := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hr : 0 < p.1 := hp.1
      dsimp only
      rw [sPz]
      by_cases hs : p ∈ S
      · rw [indicator_of_mem hs, ← smul_assoc,
          sPA hr hs.1, smul_assoc]
      · have hr3 : ¬p.1 < 3 := fun h => hs ⟨h, mem_univ _⟩
        have hm : circleMap 0 p.1 p.2 ∉ ball (0 : ℂ) 3 := by
          simpa only [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr] using hr3
        simp [cOP, indicator_of_notMem hm, indicator_of_notMem hs]
    _ = _ := by rw [integral_indicator hS, Measure.restrict_restrict hS, hset]
omit [IsScalarTower ℝ ℂ V] in
theorem sPC {f : ℂ → V} (hf : Qv f) (z : ℂ) :
    Qv (fun p : ℝ × ℝ => (Real.pi⁻¹ : ℝ) •
      ((circleMap 0 1 p.2)⁻¹ • f (z - circleMap 0 p.1 p.2))) := by
  simp only [circleMap_zero_inv]
  simp only [inv_one, circleMap_zero]
  fun_prop
theorem sPD [Je V]
    {f : ℂ → V} (hf : Qv f) (z : ℂ) :
    dkn f z =
      ∫ r in (0 : ℝ)..3, ∫ θ in (-Real.pi)..Real.pi,
        (Real.pi⁻¹ : ℝ) • ((circleMap 0 1 θ)⁻¹ •
          f (z - circleMap 0 r θ)) := by
  have hcont := sPC hf z
  have hint : IntegrableOn (fun p : ℝ × ℝ => (Real.pi⁻¹ : ℝ) •
      ((circleMap 0 1 p.2)⁻¹ • f (z - circleMap 0 p.1 p.2)))
      (Ioo (0 : ℝ) 3 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) :=
    (hcont.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono (Ioo_subset_Icc_self (a := (0 : ℝ)) (b := 3))
        (Ioo_subset_Icc_self (a := -Real.pi) (b := Real.pi)))
  rw [sPB, Measure.volume_eq_prod,
    setIntegral_prod _ hint,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 3 by norm_num),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r _
  dsimp only
  rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    integral_Ioc_eq_integral_Ioo]
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT.q6
noncomputable def ceF : ℝ := ∫ w : ℂ, ‖cOP w‖
theorem kMo : 0 ≤ ceF :=
  integral_nonneg (fun _ => norm_nonneg _)
theorem sPW
    {W : Type*} [Qb W] [Qe ℂ W]
    [Qe ℝ W] [IsScalarTower ℝ ℂ W]
    {f : ℂ → W} (hf : Qw ℝ 1 f) (hc : Qj f)
    {B : ℝ} (hB : 0 ≤ B) (hDf : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (dkn f) z‖ ≤ ceF * B := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg kMo hB)
  intro d
  rw [kMk hf hc]
  calc
    ‖dkn (fun w => fderiv ℝ f w d) z‖ ≤ ceF * (B * ‖d‖) :=
      nVf (fun w =>
        ((fderiv ℝ f w).le_opNorm d).trans
          (mul_le_mul_of_nonneg_right (hDf w) (norm_nonneg d))) z
    _ = ceF * B * ‖d‖ := by ring
variable {V : Type*} [Qb V] [Qe ℂ V]
  [Qe ℝ V] [IsScalarTower ℝ ℂ V]
theorem kMm {A B : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hB : Qw ℝ 1 B) :
    Qw ℝ 1 (fun z => A z * B z) :=
  ((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).isBoundedBilinearMap.contDiff.comp
    (hA.prodMk hB)
theorem sPX
    {A B : ℂ → V →L[ℂ] V} {z : ℂ}
    (hA : Qy ℝ A z) (hB : Qy ℝ B z) :
    ‖fderiv ℝ (fun w => A w * B w) z‖ ≤
      ‖A z‖ * ‖fderiv ℝ B z‖ + ‖fderiv ℝ A z‖ * ‖B z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro d
  let C := (ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ
  have hd := (C.isBoundedBilinearMap.hasFDerivAt (A z, B z)).comp z
    (hA.hasFDerivAt.prodMk hB.hasFDerivAt)
  change Jk (fun w => A w * B w) _ z at hd
  rw [hd.fderiv]
  change ‖A z * fderiv ℝ B z d + fderiv ℝ A z d * B z‖ ≤ _
  calc
    _ ≤ ‖A z‖ * ‖fderiv ℝ B z d‖ + ‖fderiv ℝ A z d‖ * ‖B z‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖A z‖ * (‖fderiv ℝ B z‖ * ‖d‖) +
        (‖fderiv ℝ A z‖ * ‖d‖) * ‖B z‖ := by
      gcongr
      · exact (fderiv ℝ B z).le_opNorm d
      · exact (fderiv ℝ A z).le_opNorm d
    _ = (‖A z‖ * ‖fderiv ℝ B z‖ + ‖fderiv ℝ A z‖ * ‖B z‖) * ‖d‖ := by ring
noncomputable def b4H (A : ℂ → V →L[ℂ] V) :
    ℕ → ℂ → V →L[ℂ] V
  | 0 => fun _ => 1
  | j + 1 => dkn (fun z => A z * b4H A j z)
theorem jic {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qj A) (j : ℕ) :
    Qw ℝ 1 (b4H A j) := by
  induction j with
  | zero => exact contDiff_const
  | succ j ih => exact sPE (kMm hA ih) hc.mul_right
theorem jib {A : ℂ → V →L[ℂ] V}
    (hA : Qw ℝ 1 A) (hc : Qj A)
    {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (cQ : 2 * ceF * a ≤ q)
    (hAb : ∀ z, ‖A z‖ ≤ a) (bVU : ∀ z, ‖fderiv ℝ A z‖ ≤ a) :
    ∀ j z, ‖b4H A j z‖ ≤ q ^ j ∧
      ‖fderiv ℝ (b4H A j) z‖ ≤ q ^ j := by
  have hCa : ceF * a ≤ q := by
    nlinarith [mul_nonneg kMo ha]
  intro j
  induction j with
  | zero =>
      intro z
      constructor
      · exact ContinuousLinearMap.norm_id_le
      · change ‖fderiv ℝ (fun _ : ℂ => (1 : V →L[ℂ] V)) z‖ ≤ q ^ 0
        rw [fderiv_const_apply, pow_zero]
        rw [ContinuousLinearMap.opNorm_zero]
        exact zero_le_one
  | succ j ih =>
      have hU := jic hA hc j
      have hprod := kMm hA hU
      have sPY : Qj (fun z => A z * b4H A j z) :=
        hc.mul_right
      have hb (z : ℂ) : ‖A z * b4H A j z‖ ≤ a * q ^ j :=
        (norm_mul_le _ _).trans (mul_le_mul (hAb z) (ih z).1 (norm_nonneg _) ha)
      have hDb (z : ℂ) :
          ‖fderiv ℝ (fun w => A w * b4H A j w) z‖ ≤
            2 * a * q ^ j := by
        apply (sPX
          ((hA.differentiable (by simp)) z) ((hU.differentiable (by simp)) z)).trans
        calc
          _ ≤ a * q ^ j + a * q ^ j := by
            gcongr
            · exact hAb z
            · exact (ih z).2
            · exact bVU z
            · exact (ih z).1
          _ = 2 * a * q ^ j := by ring
      intro z
      constructor
      · calc
          ‖b4H A (j + 1) z‖ ≤ ceF * (a * q ^ j) :=
            nVf hb z
          _ = (ceF * a) * q ^ j := by ring
          _ ≤ q * q ^ j := mul_le_mul_of_nonneg_right hCa (pow_nonneg hq _)
          _ = q ^ (j + 1) := by rw [pow_succ]; ring
      · calc
          ‖fderiv ℝ (b4H A (j + 1)) z‖ ≤
              ceF * (2 * a * q ^ j) :=
            sPW hprod sPY (by positivity) hDb z
          _ = (2 * ceF * a) * q ^ j := by ring
          _ ≤ q * q ^ j := mul_le_mul_of_nonneg_right cQ (pow_nonneg hq _)
          _ = q ^ (j + 1) := by rw [pow_succ]; ring
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Ja ℝ E]
theorem sPg (v : Fin 2 → E)
    (B : LinearMap.BilinForm ℝ E) {D : ℝ}
    (hbound : ∀ q : E, |B q q| ≤ D * inner ℝ q q)
    (hdet : 0 < Matrix.det (Matrix.gram ℝ v)) :
    |∑ i : Fin 2, ∑ j : Fin 2, ((Matrix.gram ℝ v)⁻¹) i j * B (v j) (v i)| ≤ 2 * D := by
  let a := inner ℝ (v 0) (v 0)
  let b := inner ℝ (v 0) (v 1)
  let c := inner ℝ (v 1) (v 1)
  let delta := a * c - b ^ 2
  have h10 : inner ℝ (v 1) (v 0) = b := real_inner_comm _ _
  have hdelta : 0 < delta := by
    simpa only [Matrix.det_fin_two, Matrix.gram_apply, real_inner_comm (v 1) (v 0),
      a, b, c, delta, pow_two] using hdet
  have ha : 0 < a := by
    have hnonneg : 0 ≤ a := real_inner_self_nonneg
    by_contra h
    have ha0 : a = 0 := le_antisymm (le_of_not_gt h) hnonneg
    have : delta ≤ 0 := by
      simpa only [delta, ha0, zero_mul, zero_sub, neg_nonpos] using sq_nonneg b
    exact (not_lt_of_ge this) hdelta
  let w := v 1 - (b / a) • v 0
  have hww : inner ℝ w w = delta / a := by
    simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [h10]
    change c - b / a * b - (b / a * b - b / a * (b / a * a)) = delta / a
    dsimp only [delta]
    field_simp
    ring
  have sPh : B w w = B (v 1) (v 1) - b / a * B (v 0) (v 1) -
      b / a * B (v 1) (v 0) + (b / a) ^ 2 * B (v 0) (v 0) := by
    simp only [w, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have htrace : (∑ i : Fin 2, ∑ j : Fin 2,
      ((Matrix.gram ℝ v)⁻¹) i j * B (v j) (v i)) =
      B (v 0) (v 0) / a + a / delta * B w w := by
    rw [nU9 (Matrix.gram ℝ v) (fun i j => B (v i) (v j))]
    simp only [Matrix.det_fin_two, Matrix.gram_apply, h10]
    rw [sPh]
    change (B (v 0) (v 0) * c + a * B (v 1) (v 1) - B (v 0) (v 1) * b -
      b * B (v 1) (v 0)) / (a * c - b * b) = _
    rw [← pow_two b]
    change (B (v 0) (v 0) * c + a * B (v 1) (v 1) - B (v 0) (v 1) * b -
      b * B (v 1) (v 0)) / delta = _
    field_simp [ha.ne', hdelta.ne']
    dsimp only [delta]
    ring
  have fO : |B (v 0) (v 0) / a| ≤ D := by
    rw [abs_div, abs_of_pos ha]
    exact (div_le_iff₀ ha).mpr (hbound (v 0))
  have kJ : |a / delta * B w w| ≤ D := by
    rw [abs_mul, abs_of_pos (div_pos ha hdelta)]
    have h := mul_le_mul_of_nonneg_left (hbound w) (div_pos ha hdelta).le
    rw [hww] at h
    calc
      a / delta * |B w w| ≤ a / delta * (D * (delta / a)) := h
      _ = D := by field_simp
  rw [htrace]
  exact (abs_add_le _ _).trans (by linarith)
end PoincareMT.q6
end
section
set_option autoImplicit true
open Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Qe ℝ E]
theorem sP6 (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v, 0 ≤ B v v) : ConvexOn ℝ univ (fun v => B v v) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb hab
  have hid : a * B v v + b * B w w - B (a • v + b • w) (a • v + b • w) =
      a * b * B (v - w) (v - w) := by
    rw [show a = 1 - b by linarith]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  change B (a • v + b • w) (a • v + b • w) ≤ a * B v v + b * B w w
  have := mul_nonneg (mul_nonneg ha hb) (hB (v - w))
  linarith
def a8K (B : E →L[ℝ] E →L[ℝ] ℝ) (c p : ℝ) (v : E) : ℝ :=
  (c + B v v) ^ p
theorem nVj (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v, 0 ≤ B v v) {c p : ℝ} (hc : 0 ≤ c) (hp : 1 ≤ p) :
    ConvexOn ℝ univ (a8K B c p) := by
  refine ⟨convex_univ, ?_⟩
  intro v _ w _ a b ha hb hab
  have hq := (sP6 B hB).2 (mem_univ v) (mem_univ w) ha hb hab
  have aPp : c + B (a • v + b • w) (a • v + b • w) ≤
      a * (c + B v v) + b * (c + B w w) := by
    change B (a • v + b • w) (a • v + b • w) ≤ a * B v v + b * B w w at hq
    nlinarith
  exact (Real.rpow_le_rpow (add_nonneg hc (hB _)) aPp (by linarith)).trans
    ((convexOn_rpow hp).2 (add_nonneg hc (hB v)) (add_nonneg hc (hB w)) ha hb hab)
section Measurable
variable {X : Type*} [Qt X] {mu : Measure X}
  [Qt E] [Ji E] [FiniteDimensional ℝ E]
local instance : Qt (E →L[ℝ] E →L[ℝ] ℝ) := borel _
local instance : Ji (E →L[ℝ] E →L[ℝ] ℝ) := ⟨rfl⟩
end Measurable
end PoincareMT.q6
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open ah8
variable {P E : Type*}
  [Qb P] [Qe ℝ P]
  [Qb E] [Qe ℝ E]
theorem nUW (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E)
    {V W : P → E} {p : P} (hV : Qy ℝ V p)
    (hW : Qy ℝ W p) (d : P) :
    aco Γ u (fun x => V x + W x) d p =
      aco Γ u V d p + aco Γ u W d p := by
  simp only [aco, fderiv_fun_add hV hW, add_apply, map_add]
  abel
theorem sOG
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E} {p : P} (d e : P)
    (hu : Qm ℝ ∞ u p) (hΓ : Qm ℝ ∞ Γ (u p))
    (hsymm : ∀ᶠ q in 𝓝 p, ∀ a b, Γ (u q) a b = Γ (u q) b a)
    (ai3 : ∀ᶠ q in 𝓝 p,
      aco Γ u (fun r => fderiv ℝ u r d) d q +
        aco Γ u (fun r => fderiv ℝ u r e) e q = 0) :
    aco Γ u (aco Γ u (fun r => fderiv ℝ u r d) d) d p +
      aco Γ u (aco Γ u (fun r => fderiv ℝ u r d) e) e p =
      aWd Γ (u p) (fderiv ℝ u p e) (fderiv ℝ u p d)
        (fderiv ℝ u p e) := by
  have hu2 : Qm ℝ 2 u p := hu.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdu (v : P) : Qm ℝ ∞ (fun r => fderiv ℝ u r v) p :=
    (hu.fderiv_right (by simp)).clm_apply contDiffAt_const
  have hH (v w : P) : Qm ℝ ∞
      (aco Γ u (fun r => fderiv ℝ u r v) w) p :=
    dxL hΓ hu (hdu v) w
  have hsum :
      aco Γ u (aco Γ u (fun r => fderiv ℝ u r d) d) d p +
      aco Γ u (aco Γ u (fun r => fderiv ℝ u r e) e) d p = 0 := by
    rw [← nUW Γ u ((hH d d).differentiableAt (by simp))
      ((hH e e).differentiableAt (by simp)),
      b4D Γ u ai3, kL9]
  have hswap : aco Γ u (fun r => fderiv ℝ u r d) e =ᶠ[𝓝 p]
      aco Γ u (fun r => fderiv ℝ u r e) d := by
    filter_upwards [hu2.eventually (by norm_num), hsymm] with q hq hsq
    exact d3N hq hsq e d
  have hcomm := fEj hu2 ((hdu e).of_le (WithTop.coe_le_coe.mpr le_top))
    (hΓ.differentiableAt (by simp)) e d
  rw [b4D Γ u hswap e]
  rw [eq_neg_of_add_eq_zero_left hsum]
  simpa only [sub_eq_add_neg, add_comm] using hcomm
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace PoincareMT.q6
variable {E : Type*} [Qb E] [Ja ℝ E]
theorem sP3 (c : ℝ) (hc : 0 < c) (p v : E) :
    fderiv ℝ (fun q => fderiv ℝ (fun r => Real.log (‖r‖ ^ 2 + c)) q v) p v =
      2 * ‖v‖ ^ 2 / (‖p‖ ^ 2 + c) -
        4 * (inner ℝ p v) ^ 2 / (‖p‖ ^ 2 + c) ^ 2 := by
  have fO (q : E) : fderiv ℝ (fun r : E => ‖r‖ ^ 2 + c) q v =
      2 * inner ℝ q v := by
    rw [fderiv_add_const, fderiv_norm_sq_apply]
    simp only [two_smul, add_apply, innerSL_apply_apply, two_mul]
  have hd : Jk (fun q => 2 * inner ℝ q v) ((2 : ℝ) • innerSL ℝ v) p := by
    convert! (innerSL ℝ v).hasFDerivAt.const_mul 2 using 1
    ext q
    exact congrArg (fun t : ℝ => 2 * t) (real_inner_comm v q)
  have kJ : fderiv ℝ (fun q => fderiv ℝ (fun r : E => ‖r‖ ^ 2 + c) q v) p v =
      2 * ‖v‖ ^ 2 := by
    simp_rw [fO]
    rw [hd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [jh5 (((contDiff_norm_sq ℝ).add contDiff_const).contDiffAt)
    (by positivity), kJ, fO]
  ring
end PoincareMT.q6
end
section
open Set
open scoped NNReal
namespace PoincareMT.q6
theorem sOR {E : Type*} [Jo E]
    {f : ℝ → E} {T : ℝ} (hp : Function.Periodic f T) (a b : ℝ) :
    variationOnFromTo f univ (a + T) (b + T) = variationOnFromTo f univ a b := by
  let tau := fun t : ℝ => t + T
  have himage : tau '' univ = univ :=
    image_univ_of_surjective (fun y => ⟨y - T, sub_add_cancel y T⟩)
  have hcomp : f ∘ tau = f := funext hp
  have h := variationOnFromTo.comp_eq_of_monotoneOn f tau
    ((monotone_id.add_const T).monotoneOn univ) (mem_univ a) (mem_univ b)
  rw [himage, hcomp] at h
  exact h.symm
theorem nRE {E : Type*} [Jo E]
    {f : ℝ → E} {T : ℝ} (hf : LocallyBoundedVariationOn f univ)
    (hp : Function.Periodic f T) (t : ℝ) :
    variationOnFromTo f univ 0 (t + T) =
      variationOnFromTo f univ 0 t + variationOnFromTo f univ 0 T := by
  have h := variationOnFromTo.add hf (mem_univ 0) (mem_univ T) (mem_univ (t + T))
  have hshift := sOR hp 0 t
  rw [zero_add] at hshift
  rw [hshift] at h
  exact h.symm.trans (add_comm _ _)
theorem sGz {E : Type*} [Jh E]
    {f : ℝ → E} {T : ℝ} (hf : LocallyBoundedVariationOn f univ)
    (hp : Function.Periodic f T) {s : ℝ}
    (hs : s ∈ range (variationOnFromTo f univ 0)) :
    naturalParameterization f univ 0 (s + variationOnFromTo f univ 0 T) =
      naturalParameterization f univ 0 s := by
  obtain ⟨t, rfl⟩ := hs
  rw [← nRE hf hp]
  have heq (x : ℝ) : naturalParameterization f univ 0 (variationOnFromTo f univ 0 x) = f x :=
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero hf (mem_univ 0) (mem_univ x))
  rw [heq, heq, hp]
theorem sGx {E : Type*} [Jo E]
    {f : ℝ → E} {C : ℝ≥0} (hf : LipschitzWith C f) :
    Convex ℝ (range (variationOnFromTo f univ 0)) := by
  have hc := (lipschitzOnWith_univ.mp
    (kJ5 hf.lipschitzOnWith (mem_univ 0))).continuous
  exact (isPreconnected_range hc).ordConnected.convex
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
variable {E : Type} [Qb E] [Qe ℝ E] [FiniteDimensional ℝ E]
def dMT (omega : E → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, omega (t • x) x
theorem nUB {omega : E → E →L[ℝ] ℝ}
    (a5f : ContDiff ℝ ∞ omega) : ContDiff ℝ ∞ (dMT omega) := by
  exact Poincare.Analysis.gna
    ((a5f.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst) 0 1
theorem jhP {omega : E → E →L[ℝ] ℝ}
    (a5f : ContDiff ℝ ∞ omega) {S : Set E} (hS : StarConvex ℝ 0 S)
    (hclosed : ∀ x ∈ S, ∀ v w, fderiv ℝ omega x v w = fderiv ℝ omega x w v)
    {x : E} (hx : x ∈ S) : HasFDerivAt (dMT omega) (omega x) x := by
  let F : E × ℝ → ℝ := fun p => omega (p.2 • p.1) p.1
  have hF : Qw ℝ ∞ F :=
    (a5f.comp (contDiff_snd.smul contDiff_fst)).clm_apply contDiff_fst
  let D : ℝ → E →L[ℝ] ℝ :=
    fun t => (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : Qv D :=
    ((hF.fderiv_right (m := 0) (by simp)).clm_comp contDiff_const).continuous.comp
      (continuous_const.prodMk continuous_id)
  have u7 := Poincare.Analysis.g9j hF 0 1 x
  have hcoeff (t : ℝ) (v : E) :
      D t v = omega (t • x) v + t * (fderiv ℝ omega (t • x) v x) := by
    have h1 : Jk (fun y => F (y, t)) (D t) x := by
      simpa only [D, Function.comp_def] using!
        ((hF.differentiable (by simp)) (x, t)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
    have h2 := (((a5f.differentiable (by simp)) (t • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul t)).clm_apply (hasFDerivAt_id x)
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
    simpa only [D, Function.comp_def, id_eq, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, map_smul,
      smul_apply, smul_eq_mul] using! h
  have hEq : (∫ t in (0 : ℝ)..1, D t) = omega x := by
    ext v
    rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable 0 1)]
    have abf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun s => s * omega (s • x) v) (D t v) t := by
      have hs := ((a5f.differentiable (by simp)) (t • x)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const x)
      have ha := hs.clm_apply (hasDerivAt_const t v)
      have h := (hasDerivAt_id t).mul ha
      have htS := hS.smul_mem hx ht.1 ht.2
      simpa only [Function.comp_def, id_eq, Pi.mul_def, one_smul,
        map_zero, add_zero, one_mul, hcoeff,
        hclosed (t • x) htS v x] using! h
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => abf t (by simpa only [uIcc_of_le zero_le_one] using ht))
      ((hD.clm_apply continuous_const).intervalIntegrable 0 1)
    simpa only [one_smul, one_mul, zero_mul, sub_zero] using hI
  change HasFDerivAt (dMT omega) (∫ t in (0 : ℝ)..1, D t) x at u7
  rwa [hEq] at u7
end PoincareMT.q6
end
end
section
set_option autoImplicit true
namespace PoincareMT.M02
export Poincare.Topology (Loop faB kLA)
end PoincareMT.M02
namespace PoincareMT.Proofs.M02
export Poincare.Topology (Loop faB kLA)
end PoincareMT.Proofs.M02
end
section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh (Qa ℝ (Fin n)) M]
  [Ql (𝓡 n) ∞ M] [T2Space M]
theorem sFb (x : M) (U : Set M)
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ f : M → ℝ, Qx (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ y, 0 ≤ f y) ∧ 0 < f x ∧ tsupport f ⊆ U := by
  classical
  let e := chartAt (Qa ℝ (Fin n)) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have hxt : e x ∈ e.target := e.map_source hxs
  have hN : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds hxt)
      ((e.continuousAt_symm hxt).preimage_mem_nhds
        (hU.mem_nhds (by simpa only [e.left_inv hxs] using hx)))
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hN
  let b : Qa ℝ (Fin n) → ℝ :=
    fun z => expNegInvGlue (R ^ 2 - ‖z - e x‖ ^ 2)
  have hb : Qw ℝ ∞ b :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))
  let f : M → ℝ := e.source.indicator (fun y => b (e y))
  let K : Set M := e.symm '' Metric.closedBall (e x) R
  have aB9 : IsClosed K :=
    ((isCompact_closedBall (e x) R).image_of_continuousOn
      (e.continuousOn_symm.mono (fun z hz => (hball hz).1))).isClosed
  have bn8 : K ⊆ e.source := by
    rintro y ⟨z, hz, rfl⟩
    exact e.map_target (hball hz).1
  have hKU : K ⊆ U := by
    rintro y ⟨z, hz, rfl⟩
    exact (hball hz).2
  have hsupp : Function.support f ⊆ K := by
    intro y hy
    have hys : y ∈ e.source := by
      by_contra h
      exact hy (by simp [f, h])
    have hnonzero : b (e y) ≠ 0 := by simpa [f, hys] using hy
    have hnorm : ‖e y - e x‖ ≤ R := by
      have hpos : 0 < R ^ 2 - ‖e y - e x‖ ^ 2 := by
        exact lt_of_not_ge (fun h => hnonzero (expNegInvGlue.zero_of_nonpos h))
      nlinarith [norm_nonneg (e y - e x)]
    exact ⟨e y, by simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm,
      e.left_inv hys⟩
  have eHV : tsupport f ⊆ K := closure_minimal hsupp aB9
  refine ⟨f, ?_, ?_, ?_, eHV.trans hKU⟩
  · apply contMDiff_of_tsupport
    intro y hy
    have hys := bn8 (eHV hy)
    have he : Qs (𝓡 n) (𝓡 n) ∞ e y :=
      contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hys)
    apply (hb.contMDiff.contMDiffAt.comp y he).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hys] with z hz
    simp [f, hz]
  · intro y
    by_cases hy : y ∈ e.source
    · simpa [f, hy, b] using expNegInvGlue.nonneg (R ^ 2 - ‖e y - e x‖ ^ 2)
    · simp [f, hy]
  · simpa [f, hxs, b] using expNegInvGlue.pos_of_pos (sq_pos_of_pos hR)
end PoincareMT
end
section
open Set Filter Metric
open scoped Topology
namespace Poincare.Riemannian.ayY
variable {M : Type*} [MetricSpace M]
theorem ces.continuousOn {curve : ℝ → M} {I : Set ℝ}
    (aak : ces curve I) : Qf curve I := by
  apply LipschitzOnWith.continuousOn (K := 1)
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  simp only [aak hs ht, Real.dist_eq, NNReal.coe_one, one_mul, le_refl]
private theorem sDr {curve : ℝ → M} {a b : ℝ}
    (hab : a ≤ b) (aak : Qf curve (Icc a b))
    {A : Set M} (hA : IsOpen A) (ha : curve a ∈ A) (hb : curve b ∉ A) :
    ∃ t ∈ Icc a b, curve t ∈ frontier A := by
  by_contra h
  push Not at h
  have hdisj : Disjoint (curve '' Icc a b) (frontier A) := by
    apply disjoint_left.mpr
    rintro y ⟨t, ht, rfl⟩ hy
    exact h t ht hy
  have hsub := Poincare.Topology.beV
    (isPreconnected_Icc.image curve aak) hdisj
    ⟨curve a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩, hA.interior_eq.symm ▸ ha⟩
  exact hb (interior_subset (hsub ⟨b, ⟨hab, le_rfl⟩, rfl⟩))
theorem ces.sDs
    {curve : ℝ → M} {L : ℝ} (aak : ces curve (Icc 0 L))
    {A : Set M} (hA : IsOpen A) (hout : curve L ∉ A)
    {C : ℝ} (hbound : ∀ y ∈ frontier A, dist (curve 0) y ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 L) (hmem : curve t ∈ A) :
    ∃ y ∈ frontier A, dist (curve t) y ≤ C - t := by
  obtain ⟨u, hu, huf⟩ := sDr ht.2
    (aak.continuousOn.mono (fun s hs => ⟨ht.1.trans hs.1, hs.2⟩)) hA hmem hout
  have huI : u ∈ Icc 0 L := ⟨ht.1.trans hu.1, hu.2⟩
  have hbound := hbound (curve u) huf
  rw [aak ⟨le_rfl, ht.1.trans ht.2⟩ huI, zero_sub, abs_neg,
    abs_of_nonneg huI.1] at hbound
  refine ⟨curve u, huf, ?_⟩
  rw [aak ht huI, abs_of_nonpos (by linarith [hu.1])]
  linarith
end Poincare.Riemannian.ayY
end
