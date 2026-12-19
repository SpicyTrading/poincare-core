/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright (c) 2026 The PoincareLib contributors. -/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import PoincareCore.Part038
import PoincareCore.Part037
import PoincareCore.Part036
import PoincareCore.Part039
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => OpenPartialHomeomorph
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => ContDiff
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => NormedSpace
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => MDifferentiableAt
local notation:max "Qn" => IsCompact
local notation:max "Qo" => Continuous
local notation:max "Qp" => AddCircle
local notation:max "Qq" => ContDiffOn
local notation:max "Qr" => HasCompactSupport
local notation:max "Qs" => AbstractSimplicialComplex
local notation:max "Qt" => MeasurableSpace
local notation:max "Qu" => IsLocalDiffeomorph
local notation:max "Qv" => DecidableEq
local notation:max "Qw" => ContDiffAt
local notation:max "Qx" => PathConnectedSpace
local notation:max "Qy" => IsPathConnected
local notation:max "Qz" => AffineIndependent
local notation:max "Ja" => SimplyConnectedSpace
local notation:max "Jb" => IsMIntegralCurve
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => InnerProductSpace
local notation:max "Je" => ContinuousAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M]
private theorem jgm {f : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hF : DifferentiableAt ℝ F (f x)) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (F ∘ f) x v = deriv F (f x) * mvfderiv (𝓡 n) f x v := by
  rw [mvfderiv_comp x hF.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv]
  rw [hF.hasDerivAt.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 n) f x v * deriv F (f x) = _
  exact mul_comm _ _
theorem tpF (δ : ℝ) (hδ : 0 < δ)
    {f h : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x) :
    Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => Poincare.bH8 δ hδ (f y) (h y)) x := by
  have ha := (Poincare.gqg δ hδ).contMDiff.contMDiffAt.comp x (hf.sub hh)
  have hp : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (f y + h y - Poincare.bsJ δ hδ (f y - h y)) * (2 : ℝ)⁻¹) x :=
    ((hf.add hh).sub ha).mul contMDiffAt_const
  simpa only [Poincare.bH8, div_eq_mul_inv] using hp
theorem tpG (δ : ℝ) (hδ : 0 < δ)
    {f h : M → ℝ} {x : M}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : Qm (𝓡 n) 𝓘(ℝ, ℝ) h x)
    (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun y => Poincare.bH8 δ hδ (f y) (h y)) x v =
      ((1 - deriv (Poincare.bsJ δ hδ) (f x - h x)) / 2) * mvfderiv (𝓡 n) f x v +
      ((1 + deriv (Poincare.bsJ δ hδ) (f x - h x)) / 2) * mvfderiv (𝓡 n) h x v := by
  have ha := (Poincare.gqg δ hδ).differentiable (by simp)
  have hsum : Qm (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y + h y) x := hf.add hh
  have hdiff : Qm (𝓡 n) 𝓘(ℝ, ℝ) (fun y => f y - h y) x := hf.sub hh
  have hcomp : Qm (𝓡 n) 𝓘(ℝ, ℝ)
      (fun y => Poincare.bsJ δ hδ (f y - h y)) x :=
    (ha (f x - h x)).mdifferentiableAt.comp x hdiff
  have heq : (fun y => Poincare.bH8 δ hδ (f y) (h y)) =
      fun y => (1 / 2 : ℝ) * (f y + h y - Poincare.bsJ δ hδ (f y - h y)) := by
    funext y
    unfold Poincare.bH8
    ring
  rw [heq, bsq, mvfderiv_fun_sub hsum hcomp, mvfderiv_fun_add hf hh]
  simp only [sub_apply, add_apply]
  have hchain := jgm hdiff (ha _) v
  change mvfderiv (𝓡 n) (fun y => Poincare.bsJ δ hδ (f y - h y)) x v = _ at hchain
  rw [hchain, mvfderiv_fun_sub hf hh]
  simp only [sub_apply]
  ring
namespace aO
variable [Qh (𝓡 n) ∞ M] {g : RiemannianMetric n M}
private theorem jni (D : aO g) {f h : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x) (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => f y + h y) x u v = D.k8 f x u v + D.k8 h x u v := by
  have hgf := (D.aH7 hf).mdifferentiableAt (by simp)
  have hgh := (D.aH7 hh).mdifferentiableAt (by simp)
  have hsum : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y + h y) x := hf.add hh
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have hhn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hh.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have heq : D.gradient (fun y => f y + h y) =ᶠ[𝓝 x] D.gradient f + D.gradient h := by
    filter_upwards [hfn, hhn] with y hfy hhy
    exact D.e8U (hfy.mdifferentiableAt (by simp)) (hhy.mdifferentiableAt (by simp))
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hsum).mdifferentiableAt (by simp))
    (mdifferentiableAt_add_section hgf hgh) (by simp) heq
  rw [D.aHf hsum,
    D.aHf hf, D.aHf hh,
    congrArg (fun F => F u) hc, D.connection.isCovariantDerivativeOn.add hgf hgh]
  simp only [add_apply, map_add]
private theorem n9X (D : aO g) {f h : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x) (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => f y - h y) x u v = D.k8 f x u v - D.k8 h x u v := by
  have heq : (fun y => f y - h y) = fun y => f y + (-1 : ℝ) * h y := by
    funext y
    ring
  have hneg : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-1 : ℝ) * h y) x :=
    contMDiffAt_const.mul hh
  rw [heq, jni D hf hneg, D.ceg]
  ring
private theorem tpV (D : aO g) {f : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hF : Qi ℝ ∞ F)
    (u v : Qb (𝓡 n) x) :
    D.k8 (F ∘ f) x u v = deriv F (f x) * D.k8 f x u v +
      deriv (deriv F) (f x) * mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) f x v := by
  have hcomp := hF.contMDiff.contMDiffAt.comp x hf
  have hdf := (hF.deriv' (n := ∞)).contMDiff.contMDiffAt.comp x hf
  have hgf := (D.aH7 hf).mdifferentiableAt (by simp)
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have heq : D.gradient (F ∘ f) =ᶠ[𝓝 x] (deriv F ∘ f) • D.gradient f := by
    filter_upwards [hfn] with y hy
    exact D.cx0 (hy.mdifferentiableAt (by simp)) (hF.differentiable (by simp) (f y))
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hcomp).mdifferentiableAt (by simp))
    ((hdf.mdifferentiableAt (by simp)).smul_section hgf) (by simp) heq
  rw [D.aHf hcomp,
    congrArg (fun F => F u) hc,
    D.connection.isCovariantDerivativeOn.leibniz hgf (hdf.mdifferentiableAt (by simp)),
    D.aHf hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, Function.comp_apply, D.aha]
  rw [jgm (hf.mdifferentiableAt (by simp))
    ((hF.deriv' (n := ∞)).differentiable (by simp) (f x))]
theorem tpK (D : aO g) (δ : ℝ) (hδ : 0 < δ)
    {f h : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (hh : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ h x) (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => Poincare.bH8 δ hδ (f y) (h y)) x u v =
      ((1 - deriv (Poincare.bsJ δ hδ) (f x - h x)) / 2) * D.k8 f x u v +
      ((1 + deriv (Poincare.bsJ δ hδ) (f x - h x)) / 2) * D.k8 h x u v -
      (deriv (deriv (Poincare.bsJ δ hδ)) (f x - h x) / 2) *
        (mvfderiv (𝓡 n) f x u - mvfderiv (𝓡 n) h x u) *
        (mvfderiv (𝓡 n) f x v - mvfderiv (𝓡 n) h x v) := by
  have hA := Poincare.gqg δ hδ
  have hsum : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y + h y) x := hf.add hh
  have hdiff : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y - h y) x := hf.sub hh
  have ha : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => Poincare.bsJ δ hδ (f y - h y)) x :=
    hA.contMDiff.contMDiffAt.comp x hdiff
  have heq : (fun y => Poincare.bH8 δ hδ (f y) (h y)) =
      fun y => (1 / 2 : ℝ) * (f y + h y - Poincare.bsJ δ hδ (f y - h y)) := by
    funext y
    unfold Poincare.bH8
    ring
  have hchain := tpV D hdiff hA u v
  change D.k8 (fun y => Poincare.bsJ δ hδ (f y - h y)) x u v = _ at hchain
  rw [heq, D.ceg, n9X D hsum ha,
    jni D hf hh, hchain,
    n9X D hf hh, mvfderiv_fun_sub (hf.mdifferentiableAt (by simp))
      (hh.mdifferentiableAt (by simp))]
  simp only [sub_apply]
  ring
end aO
end PoincareMT
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT
private def dla : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩
private theorem kSq :
    ∃ C : ℝ, 0 < C ∧ ∀ z, |deriv dla z| ≤ C := by
  obtain ⟨B, hB⟩ := dla.hasCompactSupport.deriv.exists_bound_of_continuous
    (dla.contDiff (n := 1)).continuous_deriv_one
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z
  exact (hB z).trans (le_max_right _ _)
noncomputable def bOC : ℝ :=
  Classical.choose kSq
theorem gpV : 0 < bOC :=
  (Classical.choose_spec kSq).1
private theorem thI (z : ℝ) :
    |deriv dla z| ≤ bOC :=
  (Classical.choose_spec kSq).2 z
namespace aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [T3Space M] [PreconnectedSpace M] {g : RiemannianMetric n M}
theorem n7A (D : aO g)
    (hcomplete : mC g) (O : M) {u : M → ℝ}
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (akM : ∀ x, |u x - (g.edist O x).toReal| ≤ 1)
    (oR : ∀ x, g.cV x (D.gradient u x) ≤ 2)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ η : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ Qr η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, (g.edist O x).toReal ≤ R → η x = 1) ∧
      (tsupport η ⊆ {x | (g.edist O x).toReal ≤ 5 * R}) ∧
      (∀ x, g.cV x (D.gradient η x) ≤ bOC / R) := by
  let f : ℝ → ℝ := fun z ↦ dla (z / (2 * R))
  let η : M → ℝ := f ∘ u
  have aja : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hden : 0 < 2 * R := by positivity
  have hf : Qi ℝ ∞ f := dla.contDiff.comp (contDiff_id.div_const _)
  have hη : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η := hf.contMDiff.comp hu
  have hout (x : M) (hx : 5 * R < (g.edist O x).toReal) : η x = 0 := by
    apply dla.zero_of_le_dist
    change 2 ≤ dist (u x / (2 * R)) 0
    rw [Real.dist_eq, sub_zero]
    have hu0 := (abs_le.mp (akM x)).1
    apply le_trans ?_ (le_abs_self _)
    apply (le_div_iff₀ hden).mpr
    linarith
  have hsupp : tsupport η ⊆ {x | (g.edist O x).toReal ≤ 5 * R} := by
    apply closure_minimal ?_ (isClosed_le (g.aSv O) continuous_const)
    intro x hx
    by_contra h
    exact hx (show η x = 0 from hout x (lt_of_not_ge h))
  have hcompact : Qr η := by
    apply HasCompactSupport.of_support_subset_isCompact
      (g.aEl hcomplete O (5 * R))
    intro x hx
    have hx' := hsupp (subset_closure hx)
    change g.edist O x ≤ ENNReal.ofReal (5 * R)
    rw [← ENNReal.ofReal_toReal (g.edist_ne_top O x)]
    exact ENNReal.ofReal_le_ofReal hx'
  refine ⟨η, hη, hcompact, ?_, ?_, hsupp, ?_⟩
  · intro x
    exact ⟨dla.nonneg, dla.le_one⟩
  · intro x hx
    apply dla.one_of_mem_closedBall
    change dist (u x / (2 * R)) 0 ≤ 1
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden, div_le_one hden]
    apply abs_le.mpr
    have hd : 0 ≤ (g.edist O x).toReal := ENNReal.toReal_nonneg
    have hu := abs_le.mp (akM x)
    constructor <;> linarith
  · intro x
    have hd : deriv f (u x) = deriv dla (u x / (2 * R)) / (2 * R) := by
      have hb : HasDerivAt (fun z : ℝ => dla z)
          (deriv dla (u x / (2 * R))) (u x / (2 * R)) :=
        (dla.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _ |>.hasDerivAt
      have hc : HasDerivAt (fun z : ℝ => z / (2 * R)) (1 / (2 * R)) (u x) :=
        (hasDerivAt_id (u x)).div_const (2 * R)
      have h := hb.comp (u x) hc
      simpa only [f, Function.comp_def, div_eq_mul_inv, one_mul] using h.deriv
    rw [show η = f ∘ u from rfl,
      D.cx0 ((hu x).mdifferentiableAt (by simp))
        (hf.differentiable (by simp) (u x))]
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    change ‖deriv f (u x) • D.gradient u x‖ ≤ bOC / R
    rw [norm_smul, Real.norm_eq_abs, hd, abs_div, abs_of_pos hden]
    have hbound := div_le_div_of_nonneg_right
      (thI (u x / (2 * R))) hden.le
    calc
      _ ≤ (bOC / (2 * R)) * 2 :=
        mul_le_mul hbound (oR x) (Real.sqrt_nonneg _)
          (div_nonneg (gpV.le) hden.le)
      _ = _ := by field_simp
theorem hx7 (D : aO g)
    (hcomplete : mC g) (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ η : M → ℝ, Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ η ∧ Qr η ∧
      (∀ x, η x ∈ Icc 0 1) ∧
      (∀ x, (g.edist O x).toReal ≤ R → η x = 1) ∧
      (tsupport η ⊆ {x | (g.edist O x).toReal ≤ 5 * R}) ∧
      (∀ x, g.inner x (D.gradient η x) (D.gradient η x) ≤
        (bOC / R) ^ 2) := by
  obtain ⟨u, hu, he, hd⟩ := g.kSm O
  have hg (x : M) : g.cV x (D.gradient u x) ≤ 2 :=
    (D.cq9 u x (by norm_num)).mpr (hd x)
  obtain ⟨η, hη, hc, hr, hone, hs, hgη⟩ := D.n7A
    hcomplete O hu he hg hR
  refine ⟨η, hη, hc, hr, hone, hs, fun x ↦ ?_⟩
  have hnonneg : 0 ≤ g.inner x (D.gradient η x) (D.gradient η x) := by
    by_cases hv : D.gradient η x = 0
    · simp [hv]
    · exact (g.pos x _ hv).le
  have h := (sq_le_sq₀ (Real.sqrt_nonneg
    (g.inner x (D.gradient η x) (D.gradient η x)))
    (le_trans (Real.sqrt_nonneg _) (hgη x))).mpr (hgη x)
  simpa only [RiemannianMetric.cV, Real.sq_sqrt hnonneg] using h
end aO
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle
namespace Poincare.Analysis.bkf
noncomputable def dk9 (s : ℝ) : ℝ :=
  ∫ z in 0..s, Real.smoothTransition z
theorem kSs (s : ℝ) :
    HasDerivAt dk9 (Real.smoothTransition s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable 0 s)
    Real.smoothTransition.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    Real.smoothTransition.continuous.continuousAt
theorem kSt : deriv dk9 = Real.smoothTransition :=
  funext fun s ↦ (kSs s).deriv
theorem kSl : Qi ℝ ∞ dk9 := by
  apply contDiff_infty_iff_deriv.mpr
  exact ⟨fun s ↦ (kSs s).differentiableAt,
    kSt ▸ Real.smoothTransition.contDiff⟩
theorem jmx {s : ℝ} (hs : s ≤ 0) :
    dk9 s = 0 := by
  rw [dk9, intervalIntegral.integral_symm]
  have he : (∫ z in s..0, Real.smoothTransition z) = 0 := by
    rw [intervalIntegral.integral_of_le hs]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact Real.smoothTransition.zero_of_nonpos hz.2
  rw [he, neg_zero]
theorem n7w (s : ℝ) : 0 ≤ dk9 s := by
  rcases le_total s 0 with hs | hs
  · rw [jmx hs]
  · exact intervalIntegral.integral_nonneg hs (fun _ _ ↦ Real.smoothTransition.nonneg _)
theorem tho (s : ℝ) : dk9 s ≤ max s 0 := by
  rcases le_total s 0 with hs | hs
  · rw [jmx hs, max_eq_right hs]
  · rw [max_eq_left hs]
    have h := intervalIntegral.integral_mono_on (μ := volume) hs
      (Real.smoothTransition.continuous.intervalIntegrable 0 s)
      (continuous_const.intervalIntegrable 0 s)
      (fun z _ ↦ Real.smoothTransition.le_one z)
    simpa [dk9] using h
theorem thK {s : ℝ} (hs : 0 < s) : 0 < dk9 s := by
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    (Real.smoothTransition.continuous.intervalIntegrable 0 s)
    (fun z hz ↦ Real.smoothTransition.pos_of_pos hz.1) hs
theorem thq (s : ℝ) : dk9 s = 0 ↔ s ≤ 0 := by
  constructor
  · intro h
    by_contra hs
    exact (thK (lt_of_not_ge hs)).ne' h
  · exact jmx
theorem thL (s : ℝ) :
    0 ≤ deriv (deriv dk9) s := by
  rw [kSt]
  exact Real.smoothTransition.monotone.deriv_nonneg
end Poincare.Analysis.bkf
namespace PoincareMT.aO
open Poincare.Analysis.bkf
theorem thr
    {n : ℕ} {M : Type*} [Qc M]
    [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g)
    {u : ℝ × M → ℝ} {t : ℝ} (x : M)
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ u (t, y)))
    (hut : DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hsub : deriv (fun s ↦ u (s, x)) t ≤ D.laplacian (fun y ↦ u (t, y)) x) :
    deriv (fun s ↦ dk9 (u (s, x))) t ≤
      D.laplacian (fun y ↦ dk9 (u (t, y))) x := by
  have hd := (kSs (u (t, x))).comp t hut.hasDerivAt
  have hl := D.c7B hu kSl x
  simp only [Function.comp_def] at hd hl
  rw [hd.deriv, hl]
  have hm := mul_le_mul_of_nonneg_left hsub (Real.smoothTransition.nonneg (u (t, x)))
  have hg : 0 ≤ g.inner x (D.gradient (fun y ↦ u (t, y)) x)
      (D.gradient (fun y ↦ u (t, y)) x) := by
    by_cases hv : D.gradient (fun y ↦ u (t, y)) x = 0
    · simp [hv]
    · exact (g.pos x _ hv).le
  have hp := mul_nonneg (thL (u (t, x))) hg
  rw [kSt] at *
  linarith
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma kST {χ : ℝ → ℝ} (hχ : Qi ℝ ∞ χ)
    {R : ℝ} (_hR : 0 < R) (r : ℝ) :
    deriv (fun s => χ (s / R)) r = deriv χ (r / R) / R := by
  have h := ((hχ.differentiable (by simp) (r / R)).hasDerivAt).comp r
    ((hasDerivAt_id r).div_const R)
  simpa only [one_div, div_eq_mul_inv, one_mul, Function.comp_def, id_eq] using h.deriv
private lemma tky {χ : ℝ → ℝ} (hχ : Qi ℝ ∞ χ)
    {R : ℝ} (hR : 0 < R) (r : ℝ) :
    deriv (deriv (fun s => χ (s / R))) r = deriv (deriv χ) (r / R) / R ^ 2 := by
  have he : deriv (fun s => χ (s / R)) = fun s => deriv χ (s / R) / R :=
    funext (kST hχ hR)
  rw [he, deriv_div_const, kST (hχ.deriv' (n := ∞)) hR]
  ring
lemma n8m (D : aO g)
    {ρ : M → ℝ} (hρ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ)
    {χ : ℝ → ℝ} (hχ : Qi ℝ ∞ χ) (hanti : Antitone χ)
    {A B C L R : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hA : ∀ r, deriv χ r ^ 2 ≤ A * χ r)
    (hB : ∀ r, -B ≤ deriv (deriv χ) r) (hC : ∀ r, -C ≤ deriv χ r)
    {x : M} (oR : g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1)
    (ab7 : D.laplacian ρ x ≤ L) :
    g.inner x (D.gradient (fun y => χ (ρ y / R)) x)
        (D.gradient (fun y => χ (ρ y / R)) x) ≤ A / R ^ 2 * χ (ρ x / R) ∧
      -(B / R ^ 2 + C * L / R) ≤ D.laplacian (fun y => χ (ρ y / R)) x := by
  let F := fun r => χ (r / R)
  have hF : Qi ℝ ∞ F := hχ.comp (contDiff_id.div_const R)
  have hd := kST hχ hR (ρ x)
  have hd2 := tky hχ hR (ρ x)
  have hg := D.cx0 ((hρ x).mdifferentiableAt (by simp))
    (hF.differentiable (by simp) (ρ x))
  have hl := D.c7B hρ hF x
  change D.gradient (fun y => χ (ρ y / R)) x = _ at hg
  change D.laplacian (fun y => χ (ρ y / R)) x = _ at hl
  constructor
  · rw [hg]
    simp only [map_smul, smul_apply, smul_eq_mul, oR, mul_one]
    rw [show deriv F (ρ x) = deriv χ (ρ x / R) / R from hd]
    have h := div_le_div_of_nonneg_right (hA (ρ x / R)) (sq_nonneg R)
    calc
      _ = deriv χ (ρ x / R) ^ 2 / R ^ 2 := by ring
      _ ≤ A * χ (ρ x / R) / R ^ 2 := h
      _ = _ := by ring
  · rw [hl, oR, mul_one]
    change _ ≤ deriv (fun s => χ (s / R)) (ρ x) * D.laplacian ρ x +
      deriv (deriv (fun s => χ (s / R))) (ρ x)
    rw [hd, hd2]
    have hc0 : deriv χ (ρ x / R) / R ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      hanti.deriv_nonpos hR.le
    have h1 := mul_le_mul_of_nonpos_left ab7 hc0
    have h2 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hC (ρ x / R)) hR.le) hL
    have h3 := div_le_div_of_nonneg_right (hB (ρ x / R)) (sq_nonneg R)
    have hsum := add_le_add (h2.trans h1) h3
    calc
      _ = -C / R * L + -B / R ^ 2 := by ring
      _ ≤ _ := hsum
lemma tkw [T2Space M] (D : aO g)
    {r : M → ℝ} {χ : ℝ → ℝ} (hχ : Qi ℝ ∞ χ) (hanti : Antitone χ)
    {A B C L R : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hA : ∀ s, deriv χ s ^ 2 ≤ A * χ s)
    (hB : ∀ s, -B ≤ deriv (deriv χ) s) (hC : ∀ s, -C ≤ deriv χ s)
    {x : M} {U : Set M} {ρ : M → ℝ} (hU : IsOpen U) (hx : x ∈ U)
    (hρ : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ ρ U)
    (heq : ρ x = r x) (hle : ∀ y ∈ U, r y ≤ ρ y)
    (oR : g.inner x (D.gradient ρ x) (D.gradient ρ x) = 1)
    (ab7 : D.laplacian ρ x ≤ L) :
    ∃ (V : Set M) (σ : M → ℝ), IsOpen V ∧ x ∈ V ∧
      Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ V ∧
      σ x = χ (r x / R) ∧ (∀ y ∈ V, σ y ≤ χ (r y / R)) ∧
      g.inner x (D.gradient σ x) (D.gradient σ x) ≤ A / R ^ 2 * χ (r x / R) ∧
      -(B / R ^ 2 + C * L / R) ≤ D.laplacian σ x := by
  obtain ⟨ρ', hρ', acP⟩ := Poincare.Manifold.cXY hU hρ hx
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hx) acP)
  have ckC : D.gradient ρ' x = D.gradient ρ x := by
    unfold gradient
    rw [Poincare.aMc acP]
  have hbounds := D.n8m hρ' hχ hanti hR hL hA hB hC (x := x)
    (by simpa only [ckC] using oR)
    (by simpa only [D.aUf acP] using ab7)
  have hx' : ρ' x = r x := acP.self_of_nhds.trans heq
  refine ⟨V, fun y => χ (ρ' y / R), hV, hxV, ?_, by dsimp; rw [hx'], ?_, ?_, hbounds.2⟩
  · exact (hχ.contMDiff.comp (hρ'.div_const R)).contMDiffOn
  · intro y hy
    obtain ⟨hyU, he⟩ := hVU hy
    apply hanti
    rw [he]
    exact div_le_div_of_nonneg_right (hle y hyU) hR.le
  · simpa only [hx'] using hbounds.1
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Analysis.bkf Set
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 1)) M] [Qh (𝓡 1) ∞ M]
  {g : RiemannianMetric 1 M}
theorem thZ (D : aO g)
    {f : M → ℝ} {x : M}
    (d7 : ∀ v w : Qb (𝓡 1) x,
      g.inner x v w = mvfderiv (𝓡 1) f x v * mvfderiv (𝓡 1) f x w) :
    g.inner x (D.gradient f x) (D.gradient f x) = 1 := by
  let : Nontrivial (Qb (𝓡 1) x) := by
    change Nontrivial (Qa ℝ (Fin 1))
    infer_instance
  obtain ⟨v, hv⟩ := exists_ne (0 : Qb (𝓡 1) x)
  have hdf : mvfderiv (𝓡 1) f x v ≠ 0 := by
    intro hz
    have hp := g.pos x v hv
    rw [d7, hz, zero_mul] at hp
    exact (lt_irrefl 0) hp
  have h := (d7 (D.gradient f x) v).symm.trans (D.aha f x v)
  rw [D.aha]
  exact mul_right_cancel₀ hdf (h.trans (one_mul _).symm)
theorem nXk (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : ∀ x, g.inner x (D.gradient f x) (D.gradient f x) = 1)
    (x : M) (v w : Qb (𝓡 1) x) : D.k8 f x v w = 0 := by
  have hdim : Module.finrank ℝ (Qb (𝓡 1) x) = 1 :=
    finrank_euclideanSpace_fin
  have hne : D.gradient f x ≠ 0 := by
    intro hz
    have hh := hunit x
    simp only [hz, map_zero] at hh
    norm_num at hh
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hne w
  have hd := D.emE (hf x) v
  have heq : (fun y => g.inner y (D.gradient f y) (D.gradient f y)) =
      fun _ => (1 : ℝ) := funext hunit
  rw [heq, mvfderiv_const] at hd
  have hz : D.k8 f x v (D.gradient f x) = 0 := by
    simpa only [zero_apply] using (mul_eq_zero.mp hd.symm).resolve_left (by norm_num)
  rw [D.aHf (hf x)] at hz ⊢
  simp only [map_smul, smul_eq_mul, hz, mul_zero]
theorem nXj (D : aO g)
    {f : M → ℝ} (hf : Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : ∀ x, g.inner x (D.gradient f x) (D.gradient f x) = 1) (x : M) :
    D.laplacian f x = 0 := by
  simp only [laplacian, D.nXk hf hunit, Finset.sum_const_zero]
section tjE
variable [Qt M] [Jc M] [T3Space M]
open PoincareMT.RiemannianMetric
end tjE
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem bLa (D : aO g)
    (X Y Z : (p : M) → Qb (𝓡 n) p) (x : M) :
    D.abO X Y Z x = -D.abO Y X Z x := by
  unfold aO.abO
  rw [VectorField.mlieBracket_swap_apply (V := X) (W := Y), map_neg]
  abel
theorem dNC (D : aO g)
    (Y Z : (p : M) → Qb (𝓡 n) p) (x : M)
    (hDZ : Qm (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)))
      (fun p ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q)
        p (D.connection Z p)) x) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun X ↦ D.abO X Y Z x) x where
  smul {f X} hf hX := by
    have hDX := hDZ.clm_bundle_apply hX
    have hfun : (fun p ↦ D.connection Z p ((f • X) p)) =
        f • (fun p ↦ D.connection Z p (X p)) := by
      funext p
      exact map_smul (D.connection Z p) (f p) (X p)
    unfold aO.abO
    rw [hfun, D.connection.isCovariantDerivativeOn.leibniz hDX hf,
      VectorField.mlieBracket_smul_left hf hX]
    rw [show (f • X) x = f x • X x from rfl, map_smul]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    module
  add {X X'} hX hX' := by
    have hDX := hDZ.clm_bundle_apply hX
    have g7N := hDZ.clm_bundle_apply hX'
    have hfun : (fun p ↦ D.connection Z p ((X + X') p)) =
        (fun p ↦ D.connection Z p (X p)) + (fun p ↦ D.connection Z p (X' p)) := by
      funext p
      exact map_add (D.connection Z p) (X p) (X' p)
    unfold aO.abO
    rw [hfun, D.connection.isCovariantDerivativeOn.add hDX g7N,
      VectorField.mlieBracket_add_left hX hX']
    simp only [Pi.add_apply, add_apply, map_add]
    abel
theorem goQ (D : aO g)
    (X Z : (p : M) → Qb (𝓡 n) p) (x : M)
    (hDZ : Qm (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)))
      (fun p ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q)
        p (D.connection Z p)) x) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Y ↦ D.abO X Y Z x) x where
  smul hf hY := by
    rw [bLa, (dNC D X Z x hDZ).smul hf hY,
      bLa D X _ Z x, smul_neg]
  add hY hY' := by
    rw [bLa,
      (dNC D X Z x hDZ).add hY hY',
      bLa D X _ Z x, bLa D X _ Z x, neg_add]
end PoincareMT.Homothety
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Metric
open scoped Manifold ContDiff Topology
attribute [local instance] Classical.propDecidable
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem cOx (g : RiemannianMetric n M)
    {f h : aW → M} {z : aW} (hf : f =ᶠ[𝓝 z] h) :
    abV g f z = abV g h z := by
  have hi (u v : Qa ℝ (Fin n)) : g.inner (f z) u v = g.inner (h z) u v :=
    congrArg (fun p : M => g.inner p u v) hf.eq_of_nhds
  simp only [abV, xZ, hf.mfderiv_eq, hi]
  rfl
theorem sFQ (g : RiemannianMetric n M)
    (f h : aW → M) (r : ℝ) :
    abV g ((Metric.closedBall (0 : aW) r).piecewise f h) =ᵐ[volume]
      (Metric.closedBall (0 : aW) r).piecewise
        (abV g f) (abV g h) := by
  filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume (0 : aW) r)]
    with z hz
  have hne : ‖z‖ ≠ r := by simpa only [mem_compl_iff, Metric.mem_sphere, dist_zero_right] using hz
  by_cases hi : z ∈ Metric.closedBall (0 : aW) r
  · have hb : z ∈ Metric.ball (0 : aW) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        lt_of_le_of_ne (by simpa only [Metric.mem_closedBall, dist_zero_right] using hi) hne
    have heq : (Metric.closedBall (0 : aW) r).piecewise f h =ᶠ[𝓝 z] f := by
      filter_upwards [isOpen_ball.mem_nhds hb] with x hx
      exact piecewise_eq_of_mem _ _ _ (Metric.ball_subset_closedBall hx)
    rw [piecewise_eq_of_mem _ _ _ hi]
    exact cOx g heq
  · have heq : (Metric.closedBall (0 : aW) r).piecewise f h =ᶠ[𝓝 z] h := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hi] with x hx
      exact piecewise_eq_of_notMem _ _ _ hx
    rw [piecewise_eq_of_notMem _ _ _ hi]
    exact cOx g heq
theorem sFR (g : RiemannianMetric n M)
    (f h : aW → M) (r : ℝ) (S : Set aW)
    (hf : IntegrableOn (abV g f) (Metric.closedBall 0 r ∩ S) volume)
    (hh : IntegrableOn (abV g h) ((Metric.closedBall 0 r)ᶜ ∩ S) volume) :
    IntegrableOn (abV g ((Metric.closedBall (0 : aW) r).piecewise f h))
      S volume ∧
      (∫ z in S, abV g ((Metric.closedBall (0 : aW) r).piecewise f h) z) =
        (∫ z in Metric.closedBall (0 : aW) r ∩ S, abV g f z) +
          ∫ z in (Metric.closedBall (0 : aW) r)ᶜ ∩ S, abV g h z := by
  have hfi : IntegrableOn (abV g f) (Metric.closedBall 0 r) (volume.restrict S) := by
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall] using hf
  have hhi : IntegrableOn (abV g h) (Metric.closedBall 0 r)ᶜ (volume.restrict S) := by
    simpa only [IntegrableOn, Measure.restrict_restrict measurableSet_closedBall.compl] using hh
  have heq := (sFQ g f h r).filter_mono
    (ae_mono (Measure.restrict_le_self (s := S)))
  refine ⟨(Integrable.piecewise measurableSet_closedBall hfi hhi).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_piecewise measurableSet_closedBall hfi hhi,
    Measure.restrict_restrict measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall.compl]
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.LoopSpace
noncomputable def lO (t : ℝ) : aW := !₂[Real.cos t, Real.sin t]
theorem amC (t : ℝ) : ‖lO t‖ = 1 := by
  simp [lO, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.cos_sq_add_sin_sq]
theorem kJR (t : ℝ) : lO t ∈ b84 := by
  change 1 / 2 < ‖lO t‖ ∧ ‖lO t‖ < 2
  rw [amC]
  norm_num
theorem aDi : Qi ℝ ∞ lO := by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
noncomputable def dME : q9 :=
  ⟨lO 0, amC 0⟩
theorem cOw (z : q9) :
    ∃ t ∈ Icc 0 acA, lO t = z.val := by
  let w : ℂ := ⟨z.val 0, z.val 1⟩
  have hw : ‖w‖ = 1 := by
    have hz := EuclideanSpace.real_norm_sq_eq z.val
    rw [z.property] at hz
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm]
      change z.val 0 * z.val 0 + z.val 1 * z.val 1 = 1
      simpa only [Fin.sum_univ_two, pow_two, one_mul] using hz.symm
    nlinarith [norm_nonneg w]
  have hcos : Real.cos w.arg = z.val 0 := by
    simpa [hw, w] using Complex.norm_mul_cos_arg w
  have hsin : Real.sin w.arg = z.val 1 := by
    simpa [hw, w] using Complex.norm_mul_sin_arg w
  by_cases harg : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨harg, ?_⟩, ?_⟩
    · dsimp [acA]
      linarith [Complex.arg_le_pi w, Real.pi_pos]
    · ext i
      fin_cases i
      · exact hcos
      · exact hsin
  · refine ⟨w.arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
    · dsimp [acA]
      linarith
    · ext i
      fin_cases i
      · simpa [lO, Real.cos_add_two_pi] using hcos
      · simpa [lO, Real.sin_add_two_pi] using hsin
variable {M : Type u} [Qc M]
  [Qg lQ M] [Qh (𝓡 3) ∞ M]
theorem bn9 (γ : yW (M := M)) :
    Qj 𝓘(ℝ, ℝ) (𝓡 3) 1 (qo γ) :=
  γ.regularity.comp_contMDiff (aDi.of_le (by simp)).contMDiff
    kJR
theorem dxo (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) :
    Qo (fun t => g.cV (qo γ t)
      (jV (qo γ) t)) :=
  bR2 g (bn9 γ)
theorem sFH (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) :
    g.pathELength (qo γ) 0 acA = ENNReal.ofReal (ayZ g γ) :=
  cey g (bn9 γ)
    (by dsimp [acA]; positivity)
theorem jgq (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) : 0 ≤ ayZ g γ :=
  intervalIntegral.integral_nonneg (by dsimp [acA]; positivity)
    (fun _ _ => Real.sqrt_nonneg _)
theorem sFI (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) {t : ℝ} (ht : t ∈ Icc 0 acA) :
    g.edist (qo γ 0) (qo γ t) ≤
      ENNReal.ofReal (ayZ g γ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hprefix : g.edist (qo γ 0) (qo γ t) ≤
      g.pathELength (qo γ) 0 t :=
    Manifold.riemannianEDist_le_pathELength
      (bn9 γ).contMDiffOn rfl rfl ht.1
  have hmono : g.pathELength (qo γ) 0 t ≤
      g.pathELength (qo γ) 0 acA :=
    Manifold.pathELength_mono le_rfl ht.2
  exact (hprefix.trans hmono).trans_eq (sFH g γ)
theorem sFJ (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (z : q9) :
    g.edist (γ dME) (γ z) ≤ ENNReal.ofReal (ayZ g γ) := by
  obtain ⟨t, ht, htz⟩ := cOw z
  have h0 : qo γ 0 = γ dME :=
    γ.boundary dME
  have hz : qo γ t = γ z := by
    change γ.extension (lO t) = γ z
    rw [htz]
    exact γ.boundary z
  simpa only [h0, hz] using sFI g γ ht
theorem sFK (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) {ζ : ℝ} (hζ : 0 < ζ)
    (tO : ayZ g γ < ζ) (z : q9) :
    γ z ∈ g.ball (γ dME) ζ :=
  (sFJ g γ z).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hζ).mpr tO)
end PoincareMT.LoopSpace
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal unitInterval
universe u
namespace PoincareMT
structure sFL where
  jgr : ∀ {M : Type u} [Qc M]
      [T2Space M] [SecondCountableTopology M]
      [Qg lQ M] [Qh (𝓡 3) ∞ M]
      (g : RiemannianMetric 3 M)
      (_compact : Qn (Set.univ : Set M))
      (basepoint : M)
      (aRI : Subsingleton
        (HomotopyGroup.Pi 2 M basepoint)),
      letI := aRI
      ∃ ζ : ℝ, 0 < ζ ∧
        ∀ source : beX (M := M),
          source.basepoint = basepoint →
          (∀ c : abk,
            ayZ g (source.family c) < ζ) →
              source.cYb = 1
  jgs : ∀ {M : Type u} [Qc M]
      [T2Space M] [SecondCountableTopology M]
      [Qg lQ M] [Qh (𝓡 3) ∞ M]
      (g : RiemannianMetric 3 M)
      (_compact : Qn (Set.univ : Set M))
      (_connected : IsConnected (Set.univ : Set M))
      (basepoint : M)
      (aRI : Subsingleton
        (HomotopyGroup.Pi 2 M basepoint)),
      letI := aRI
      ∃ ζ : ℝ, 0 < ζ ∧
        ∀ source : ContinuousMap abk
            (yW (M := M)),
          (∀ c, a9Q (source c)) →
          (∀ c, ayZ g (source c) < ζ) →
            source.Homotopic (dxp basepoint)
  gl4 : ∀ {M : Type u} [Qc M]
      [T2Space M] [SecondCountableTopology M]
      [Qg lQ M] [Qh (𝓡 3) ∞ M]
      (g : RiemannianMetric 3 M)
      (_compact : Qn (Set.univ : Set M)),
      ∀ η : ℝ, 0 < η →
        ∃ ζ : ℝ, 0 < ζ ∧ ζ < η / 2 ∧
          ∀ γ : yW (M := M),
            ayZ g γ < ζ →
              ∃ D : aok g γ, D.area < η
end PoincareMT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qt M] [Jc M] [T3Space M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem d4J (g : RiemannianMetric n M) (p : M)
    {R : ℝ} (hR : 0 < R) : 0 < g.e6 (g.ball p R) := by
  have cQ := g.kT8 p (K := 2) (by norm_num)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds hR)
  obtain ⟨r, hr, hrR, hbound⟩ :=
    (hpos.and (hlt.and cQ)).exists
  have hvol : 0 < volume (Metric.ball (0 : Qa ℝ (Fin n)) r) :=
    Metric.measure_ball_pos volume _ hr
  have hpos : 0 < g.e6 (g.ball p r) := by
    by_contra h
    have hz : g.e6 (g.ball p r) = 0 := le_antisymm (not_lt.mp h) zero_le
    simpa [hz] using hvol.trans_le hbound.2
  apply hpos.trans_le (measure_mono ?_)
  intro q hq
  exact (show g.edist p q < ENNReal.ofReal r from hq).trans_le
    (ENNReal.ofReal_le_ofReal hrR.le)
theorem cF4 (g : RiemannianMetric n M)
    (hcomplete : mC g) (p : M) (r : ℝ) :
    g.e6 (g.ball p r) < ⊤ := by
  apply (measure_mono (show g.ball p r ⊆ {q | g.edist p q ≤ ENNReal.ofReal r}
    from fun q hq => (show g.edist p q < ENNReal.ofReal r from hq).le)).trans_lt
  exact g.cy3 (g.aEl hcomplete p r)
end PoincareMT.RiemannianMetric
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qc M]
theorem ocI
    (e : Qe (Qa ℝ (Fin n)) M)
    {h : M → ℝ} (hh : Qo h) (hc : Qr h)
    (hs : tsupport h ⊆ e.target) : Qo (azX e h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ e.source
  · exact (hh.continuousAt.comp (e.continuousAt hx)).congr_of_eventuallyEq
      (hE4 e h hx)
  · have hx' : x ∉ tsupport (azX e h) :=
      fun ht => hx (gp7 e hc hs ht)
    exact continuousAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hx')
namespace RiemannianMetric
variable [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem tyX
    (g : RiemannianMetric n M)
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Qo h) (hc : Qr h)
    (hs : tsupport h ⊆ e.target) :
    Integrable (fun x => azX e h x * g.zR e x) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : ContinuousOn (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  have hU := ocI e hh hc hs
  have hUs := gp7 e hc hs
  have hUc := dN8 e hc hs
  apply Continuous.integrable_of_hasCompactSupport _ hUc.mul_right
  exact (hU.continuousOn.mul hρ).continuous_of_tsupport_subset e.open_source
    (tsupport_mul_subset_left.trans hUs)
theorem tyY
    (g : RiemannianMetric n M)
    (e : Qe (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {h : M → ℝ} (hh : Qo h) (hc : Qr h)
    (hs : tsupport h ⊆ e.target) :
    IntegrableOn (fun x => h (e x) * g.zR e x) e.source := by
  apply (g.tyX e he hei hh hc hs).integrableOn.congr_fun
    _ e.open_source.measurableSet
  intro x hx
  simp only [b9z e h hx]
end RiemannianMetric
end PoincareMT
end
section
open Poincare.bRN Poincare.EuclideanSpace
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin (n + 1))) M] [Qh (𝓡 (n + 1)) ∞ M]
omit [Qh (𝓡 (n + 1)) ∞ M] in
lemma tyU
    {e : Qa ℝ (Fin (n + 1)) → M} {t : ℝ}
    {y : Qa ℝ (Fin n)}
    (he : Qm (𝓡 (n + 1)) (𝓡 (n + 1)) e (aJs t y))
    (i : Fin n) :
    mfderiv (𝓡 n) (𝓡 (n + 1)) (e ∘ aJs t) y
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
    mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e (aJs t y)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i.succ) := by
  rw [mfderiv_comp y he
    (ocK t y).differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, tyV]
  change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) e (aJs t y)
    (epm n (EuclideanSpace.basisFun (Fin n) ℝ i)) = _
  rw [tyW]
theorem tyI (g : RiemannianMetric (n + 1) M)
    {e : Qa ℝ (Fin (n + 1)) → M} {t : ℝ}
    {y : Qa ℝ (Fin n)}
    (he : Qm (𝓡 (n + 1)) (𝓡 (n + 1)) e (aJs t y)) :
    g.fHi (e ∘ aJs t) y =
      g.dlA e (aJs t y) := by
  unfold fHi dlA
  congr 2
  ext i j
  simp only [Matrix.of_apply, tyU he]
  rfl
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qg (Qa ℝ (Fin n)) M]
  [Qg (Qa ℝ (Fin m)) N]
  [Qh (𝓡 n) ∞ M] [Qh (𝓡 m) ∞ N]
theorem syF
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N) {a : ℝ}
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      h.inner (e x) (mfderiv (𝓡 n) (𝓡 m) e x v)
        (mfderiv (𝓡 n) (𝓡 m) e x w) = a * g.inner x v w)
    (p : M)
    (x : Poincare.atD (Qa ℝ (Fin n)) p)
    (v w : Qb (𝓡 n) x) :
    (h.aFF (e p)).inner
        (Poincare.eG5 e p x)
        (mfderiv (𝓡 n) (𝓡 m) (Poincare.eG5 e p) x v)
        (mfderiv (𝓡 n) (𝓡 m) (Poincare.eG5 e p) x w) =
      a * (g.aFF p).inner x v w := by
  let U := Poincare.atD (Qa ℝ (Fin n)) p
  let V := Poincare.atD (Qa ℝ (Fin m)) (e p)
  let E := Poincare.eG5 e p
  have hchain (z : Qb (𝓡 n) x) :
      mfderiv (𝓡 m) (𝓡 m) (Subtype.val : V → N) (E x)
        (mfderiv (𝓡 n) (𝓡 m) E x z) =
      mfderiv (𝓡 n) (𝓡 m) e x.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x z) := by
    have h₁ := mfderiv_comp x
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) (E x))
      (E.contMDiff.mdifferentiable (by simp) x)
    have h₂ := mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) x.val)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x)
    have he : (Subtype.val : V → N) ∘ (E : U → V) =
        (e : M → N) ∘ (Subtype.val : U → M) := rfl
    rw [he, h₂] at h₁
    exact (congrArg (fun A => A z) h₁).symm
  change h.inner (e x.val)
      (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : V → N) (E x)
        (mfderiv (𝓡 n) (𝓡 m) E x v))
      (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : V → N) (E x)
        (mfderiv (𝓡 n) (𝓡 m) E x w)) =
    a * g.inner x.val
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w)
  rw [hchain, hchain]
  exact hinner x.val _ _
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.RiemannianMetric
variable {m k : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin (m + k))) M]
  [Qh (𝓡 (m + k)) ∞ M]
  {f : M → Fin k → ℝ}
  (hf : Qj (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) ∞ f) (U : Opens M)
  (hreg : ∀ x ∈ U, Surjective (mfderiv (𝓡 (m + k)) 𝓘(ℝ, Fin k → ℝ) f x))
  (c : Fin k → ℝ)
local instance aeZa :
    Fact (Module.finrank ℝ (Qa ℝ (Fin (m + k))) = m + k) :=
  ⟨finrank_euclideanSpace_fin⟩
def aoz (g : RiemannianMetric (m + k) M) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    RiemannianMetric m (afj f U c) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  exact Induced.aOU g (abe f U c)
    (aF1 hf U hreg c) (bRL hf U hreg c)
@[simp] theorem dMc (g : RiemannianMetric (m + k) M)
    (x : afj f U c) (v w : Qa ℝ (Fin m)) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    (aoz hf U hreg c g).inner x v w =
      g.inner (abe f U c x)
        (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v)
        (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x w) := rfl
theorem je5 (g : RiemannianMetric (m + k) M)
    (x : afj f U c) (v : Qa ℝ (Fin m)) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    (aoz hf U hreg c g).cV x v =
      g.cV (abe f U c x)
        (mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x v) := rfl
theorem sW2 [T3Space M]
    (g : RiemannianMetric (m + k) M) (hcomplete : mC g)
    (hclosed : IsClosed ((U : Set M) ∩ f ⁻¹' {c})) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    mC (aoz hf U hreg c g) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  apply je9 (aoz hf U hreg c g) g
    (aF1 hf U hreg c) ?_
    (dMc hf U hreg c g) hcomplete
  exact ⟨b8O f U c, by rwa [sqt]⟩
theorem je6
    (g : RiemannianMetric (m + k) M) {φ : M → ℝ}
    (hφ : Qj (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ) (x : afj f U c) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    letI : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
      unfold TangentSpace
      infer_instance
    mfderiv (𝓡 m) (𝓡 (m + k)) (abe f U c) x
        ((aoz hf U hreg c g).gradient (φ ∘ abe f U c) x) =
      (Submodule.span ℝ (Set.range (fun i : Fin k =>
        g.gradient (fun y => f y i) (abe f U c x))))ᗮ.starProjection
          (g.gradient φ (abe f U c x)) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
    unfold TangentSpace
    infer_instance
  have h := sXd (aoz hf U hreg c g) g
    ((aF1 hf U hreg c x).mdifferentiableAt (by simp))
    ((hφ (abe f U c x)).mdifferentiableAt (by simp))
    (dMc hf U hreg c g x)
  rw [kGg hf U hreg c x,
    sXe g (fun i y => f y i)
      (contMDiff_pi_space.mp hf) (abe f U c x)] at h
  exact h
theorem nOp
    (g : RiemannianMetric (m + k) M) {φ : M → ℝ}
    (hφ : Qj (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ) (x : afj f U c) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    letI : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
      unfold TangentSpace
      infer_instance
    (aoz hf U hreg c g).cV x
      ((aoz hf U hreg c g).gradient (φ ∘ abe f U c) x) =
      ‖(Submodule.span ℝ (Set.range (fun i : Fin k =>
        g.gradient (fun y => f y i) (abe f U c x))))ᗮ.starProjection
          (g.gradient φ (abe f U c x))‖ := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
    unfold TangentSpace
    infer_instance
  rw [je5, je6 hf U hreg c g hφ x]
  rfl
theorem kHn
    (g : RiemannianMetric (m + k) M) {φ : M → ℝ}
    (hφ : Qj (𝓡 (m + k)) 𝓘(ℝ, ℝ) ∞ φ) (x : afj f U c) :
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    (aoz hf U hreg c g).cV x
      ((aoz hf U hreg c g).gradient (φ ∘ abe f U c) x) ≤
      g.cV (abe f U c x) (g.gradient φ (abe f U c x)) := by
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let : Bundle.RiemannianBundle (Qb (𝓡 (m + k)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (m + k)) (abe f U c x)) := by
    unfold TangentSpace
    infer_instance
  rw [nOp hf U hreg c g hφ x]
  exact Submodule.norm_starProjection_apply_le _ _
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin (n + 1))) M]
  [Qh (𝓡 (n + 1)) ∞ M]
  {f h : M → ℝ} {U V : Opens M} {c d : ℝ}
  (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (hh : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
  (a47 : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (a1f : ∀ x ∈ V, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) h x ≠ 0)
  (he : ∀ x, (x ∈ U ∧ f x = c) ↔ (x ∈ V ∧ h x = d))
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem kGx
    (g : RiemannianMetric (n + 1) M) (x : akZ f U c)
    (v w : Qa ℝ (Fin n)) :
    letI := ahu hf U a47 n c
    letI := ahu hh V a1f n d
    letI := alx hf U a47 n c
    letI := alx hh V a1f n d
    (arI hf U a47 c g).inner x v w =
      (arI hh V a1f d g).inner (eGV he x)
        (mfderiv (𝓡 n) (𝓡 n) (eGV he) x v)
        (mfderiv (𝓡 n) (𝓡 n) (eGV he) x w) := by
  let := ahu hf U a47 n c
  let := ahu hh V a1f n d
  let := alx hf U a47 n c
  let := alx hh V a1f n d
  let e := g5U hf hh n a47 a1f he
  have hcomp := mfderiv_comp x
    ((aTb hh V a1f n d (e x)).mdifferentiableAt (by simp))
    (e.contMDiff.mdifferentiable (by simp) x)
  have heq : aai h V d ∘ e = aai f U c := rfl
  rw [heq] at hcomp
  change (arI hf U a47 c g).inner x v w =
    (arI hh V a1f d g).inner (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)
  simp only [d2y]
  rw [hcomp]
  rfl
theorem swK
    (g : RiemannianMetric (n + 1) M) (x y : akZ f U c) :
    letI := ahu hf U a47 n c
    letI := ahu hh V a1f n d
    letI := alx hf U a47 n c
    letI := alx hh V a1f n d
    (arI hh V a1f d g).edist
        (eGV he x) (eGV he y) =
      (arI hf U a47 c g).edist x y := by
  let := ahu hf U a47 n c
  let := ahu hh V a1f n d
  let := alx hf U a47 n c
  let := alx hh V a1f n d
  exact dLZ
    (arI hf U a47 c g) (arI hh V a1f d g)
    (g5U hf hh n a47 a1f he)
    (kGx hf hh a47 a1f he g) x y
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {W : Type*} [Qf W] [Qk ℂ W]
  [Qk ℝ W] [IsScalarTower ℝ ℂ W]
theorem sPR {P : ℂ → W} (hP : Differentiable ℝ P)
    (z₀ : ℂ) (r : ℝ) (z : ℂ) :
    bbO (fun w => P (r • (w - z₀))) z =
      r • bbO P (r • (z - z₀)) := by
  have hS : HasFDerivAt (fun w : ℂ => r • (w - z₀))
      (r • ContinuousLinearMap.id ℝ ℂ) z := by
    convert! (r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.sub_const (r • z₀) using 1
    ext w
    simp only [smul_sub, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply]
  have hD := (hP (r • (z - z₀))).hasFDerivAt.comp z hS
  change HasFDerivAt (fun w => P (r • (w - z₀))) _ z at hD
  simp only [bbO, hD.fderiv, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, map_smul]
  module
variable {V : Type*} [Qf V] [Qk ℂ V]
  [Qk ℝ V] [IsScalarTower ℝ ℂ V] [CompleteSpace V]
theorem sOU
    {A : ℂ → V →L[ℂ] V} {O : Set ℂ} (hO : IsOpen O)
    (hA : Qq ℝ 1 A O) {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ (s : ℝ) (P : ℂ → V →L[ℂ] V), 0 < s ∧ ball z₀ s ⊆ O ∧
      Qi ℝ 1 P ∧ (∀ z, IsUnit (P z)) ∧
      ∀ z ∈ ball z₀ s, bbO P z = (A z).comp (P z) := by
  obtain ⟨d, B, hd, hB, hBc, hdO, hBA⟩ :=
    sPS hO hA hz₀
  obtain ⟨L, hL, hLb, sPT⟩ := nVh hB hBc
  let oF : ContDiffBump (0 : ℂ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have alb : Qi ℝ 1 (oF : ℂ → ℝ) := oF.contDiff
  obtain ⟨D, hD, _, kMn⟩ := nVh alb oF.hasCompactSupport
  obtain ⟨epsilon, hepsilon, cQ⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 4)
    (2 * ceF * (D + 1) * L)
  let r : ℝ := min 1 epsilon
  have hr : 0 < r := lt_min zero_lt_one hepsilon
  have hr1 : r ≤ 1 := min_le_left _ _
  let a : ℝ := r * (D + 1) * L
  have ha : 0 ≤ a := by positivity
  have hCa : 2 * ceF * a ≤ 1 / 4 := by
    calc
      _ = (2 * ceF * (D + 1) * L) * r := by dsimp [a]; ring
      _ ≤ (2 * ceF * (D + 1) * L) * epsilon := by
        apply mul_le_mul_of_nonneg_left (min_le_right _ _)
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          kMo) (by linarith)) hL
      _ ≤ 1 / 4 := cQ.le
  let C := jid oF B z₀ r
  have hC : Qi ℝ 1 C := sPU alb hB z₀ r
  have hCs : tsupport C ⊆ closedBall (0 : ℂ) 1 := by
    apply Subset.trans (tsupport_smul_subset_left (fun z => r * oF z)
      (fun z => B (z₀ + r • z)))
    apply tsupport_mul_subset_right.trans
    exact oF.tsupport_eq.subset
  have hCc : Qr C :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _) hCs
  have hb (z : ℂ) : ‖C z‖ ≤ a ∧ ‖fderiv ℝ C z‖ ≤ a :=
    sPV alb hB hD hL hr.le hr1
      (fun _ => by rw [Real.norm_of_nonneg oF.nonneg]; exact oF.le_one)
      kMn hLb sPT z₀ z
  obtain ⟨Q, hQ, g9n, aoW⟩ := sPQ
    hC hCc hCs ha hCa (fun z => (hb z).1) (fun z => (hb z).2)
  let P : ℂ → V →L[ℂ] V := fun z => Q (r⁻¹ • (z - z₀))
  let s : ℝ := min d (r / 2)
  have hs : 0 < s := lt_min hd (half_pos hr)
  have hsd : s ≤ d := min_le_left _ _
  have hP : Qi ℝ 1 P := by
    apply hQ.comp
    exact (contDiff_id.sub contDiff_const).const_smul r⁻¹
  refine ⟨s, P, hs, (ball_subset_ball hsd).trans hdO,
    hP,
    fun z => g9n _, ?_⟩
  intro z hz
  let w : ℂ := r⁻¹ • (z - z₀)
  have hw : ‖w‖ < 1 / 2 := by
    have hz' : ‖z - z₀‖ < r / 2 :=
      (mem_ball_iff_norm.mp hz).trans_le (min_le_right _ _)
    change ‖r⁻¹ • (z - z₀)‖ < 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc
      _ < r⁻¹ * (r / 2) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hr)
      _ = 1 / 2 := by field_simp
  have hwr : z₀ + r • w = z := by
    change z₀ + r • (r⁻¹ • (z - z₀)) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have dMX : oF w = 1 := oF.one_of_mem_closedBall
    (by simpa only [mem_closedBall, dist_zero_right] using hw.le)
  have hCw : C w = r • A z := by
    change (r * oF w) • B (z₀ + r • w) = r • A z
    rw [dMX, mul_one, hwr, hBA ((ball_subset_ball hsd) hz)]
  change bbO (fun y => Q (r⁻¹ • (y - z₀))) z = (A z).comp (Q w)
  rw [sPR (hQ.differentiable (by simp))]
  change r⁻¹ • bbO Q w = _
  rw [aoW w (mem_ball_zero_iff.mpr (hw.trans (by norm_num))), hCw,
    ContinuousLinearMap.smul_comp, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
end PoincareMT.q6
end
section
open Complex
open scoped Topology ContDiff
namespace PoincareMT.q6
variable {E V : Type*} [Qf E] [Qk ℝ E]
  [Qf V] [Qk ℂ V]
noncomputable def amD (C : E →L[ℝ] V) (u : ℂ → E) (z : ℂ) : V :=
  C (fderiv ℝ u z 1) - I • C (fderiv ℝ u z I)
theorem sOT (C : E →L[ℝ] V) {u : ℂ → E} {z : ℂ}
    (hu : Qw ℝ 2 u z) : Qw ℝ 1 (amD C u) z := by
  have hd := hu.fderiv_right (m := 1) (by norm_num)
  exact (C.contDiff.contDiffAt.comp z (hd.clm_apply contDiffAt_const)).sub
    ((C.contDiff.contDiffAt.comp z (hd.clm_apply contDiffAt_const)).const_smul I)
theorem sOQ
    (C : E →L[ℝ] V) {u : ℂ → E} {z : ℂ} (hu : Qw ℝ 2 u z) :
    bbO (amD C u) z =
      (1 / 2 : ℝ) • C (fderiv ℝ (fderiv ℝ u) z 1 1 +
        fderiv ℝ (fderiv ℝ u) z I I) := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hcol (d : ℂ) : HasFDerivAt (fun w => C (fderiv ℝ u w d))
      (C.comp ((fderiv ℝ (fderiv ℝ u) z).flip d)) z := by
    have h := C.hasFDerivAt.comp z
      (hd.hasFDerivAt.clm_apply (hasFDerivAt_const d z))
    simpa only [Function.comp_def, fderiv_const, ContinuousLinearMap.comp_zero,
      zero_add] using h
  have hW := (hcol 1).sub ((hcol I).const_smul I)
  change HasFDerivAt (amD C u) _ z at hW
  have hsym := (hu.isSymmSndFDerivAt (by norm_num)).eq 1 I
  unfold bbO
  rw [hW.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, map_add, smul_sub, smul_smul, I_mul_I,
    neg_one_smul, sub_neg_eq_add, hsym]
  congr 1
  abel
end PoincareMT.q6
end
section
set_option autoImplicit true
namespace PoincareMT.M40
export PoincareMT.au6.Transport (b9c eIE g9k c7K bB1 faz gmT gmS gnb aVn faA gne g80 fEk fah bzT gmW bzU dxN dxO eID cOO cre gmU enQ gmV)
end PoincareMT.M40
namespace PoincareMT.M40.Topology
export PoincareMT.au6.Topology (eIF g9p)
end PoincareMT.M40.Topology
namespace PoincareMT.Proofs.M40
export PoincareMT.au6.Transport (b9c eIE g9k c7K bB1 faz gmT gmS gnb aVn faA gne g80 fEk fah bzT gmW bzU dxN dxO eID cOO cre gmU enQ gmV)
end PoincareMT.Proofs.M40
namespace PoincareMT.Proofs.M40.Topology
export PoincareMT.au6.Topology (eIF g9p)
end PoincareMT.Proofs.M40.Topology
namespace PoincareMT.Proofs.M40
export PoincareMT.au6.Topology (eIF g9p)
end PoincareMT.Proofs.M40
end
section
open scoped Manifold ContDiff Bundle
open Filter
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem d28 (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X Y Z x + D.abO Y Z X x +
      D.abO Z X Y x = 0 := by
  let cGk := fun A B : (y : M) → Qb (𝓡 n) y ↦
    fun y ↦ D.connection B y (A y)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (cGk A B)) U := by
    exact D.cGl hU A B hA hB
  have hAt (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U) :
      Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) x :=
    (hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have e9y (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (VectorField.mlieBracket (𝓡 n) A B)) U := by
    apply ((hN A B hA hB).sub_section (hN B A hB hA)).congr
    intro y hy
    simp only [Bundle.TotalSpace.mk_inj]
    exact ((D.connection.torsion_eq_zero_iff.mp D.aTg)
      ((hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hB.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))).symm
  have hT (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      D.connection (cGk A B) x - D.connection (cGk B A) x =
        D.connection (VectorField.mlieBracket (𝓡 n) A B) x := by
    have hsub : D.connection (cGk A B - cGk B A) x =
        D.connection (cGk A B) x - D.connection (cGk B A) x := by
      have hn := D.connection.isCovariantDerivativeOn.smul_const (-1 : ℝ)
        (hAt _ (hN B A hB hA))
      simp only [neg_one_smul] at hn
      rw [sub_eq_add_neg, D.connection.isCovariantDerivativeOn.add
        (hAt _ (hN A B hA hB))
        (mdifferentiableAt_neg_section (hAt _ (hN B A hB hA))), hn, sub_eq_add_neg]
    rw [← hsub]
    apply D.connection.isCovariantDerivativeOn.congr_of_eqOn
      (mdifferentiableAt_sub_section (hAt _ (hN A B hA hB)) (hAt _ (hN B A hB hA)))
      (hAt _ (e9y A B hA hB)) (hU.mem_nhds hx)
    intro y hy
    exact (D.connection.torsion_eq_zero_iff.mp D.aTg)
      ((hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hB.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L ↦ L (X x)) (hT Y Z hY hZ)
  have h2 := congrArg (fun L ↦ L (Y x)) (hT X Z hX hZ)
  have h3 := congrArg (fun L ↦ L (Z x)) (hT X Y hX hY)
  have t1 := (D.connection.torsion_eq_zero_iff.mp D.aTg)
    (hAt X hX) (hAt _ (e9y Y Z hY hZ))
  have t2 := (D.connection.torsion_eq_zero_iff.mp D.aTg)
    (hAt Y hY) (hAt _ (e9y X Z hX hZ))
  have t3 := (D.connection.torsion_eq_zero_iff.mp D.aTg)
    (hAt _ (e9y X Y hX hY)) (hAt Z hZ)
  have hi3 : Qh (𝓡 n) (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qh (𝓡 n) 3 M)
  have hle : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hj := VectorField.leibniz_identity_mlieBracket_apply
    ((hX.contMDiffAt (hU.mem_nhds hx)).of_le hle)
    ((hY.contMDiffAt (hU.mem_nhds hx)).of_le hle)
    ((hZ.contMDiffAt (hU.mem_nhds hx)).of_le hle)
  simp only [sub_apply, cGk] at h1 h2 h3
  unfold abO
  rw [VectorField.mlieBracket_swap_apply (V := Z) (W := X), map_neg]
  calc
    _ = ((D.connection (VectorField.mlieBracket (𝓡 n) Y Z) x) (X x) -
          (D.connection X x) (VectorField.mlieBracket (𝓡 n) Y Z x)) -
        ((D.connection (VectorField.mlieBracket (𝓡 n) X Z) x) (Y x) -
          (D.connection Y x) (VectorField.mlieBracket (𝓡 n) X Z x)) -
        ((D.connection Z x) (VectorField.mlieBracket (𝓡 n) X Y x) -
          (D.connection (VectorField.mlieBracket (𝓡 n) X Y) x) (Z x)) := by
      rw [← h1, ← h2, ← h3]
      abel
    _ = VectorField.mlieBracket (𝓡 n) X (VectorField.mlieBracket (𝓡 n) Y Z) x -
          VectorField.mlieBracket (𝓡 n) Y (VectorField.mlieBracket (𝓡 n) X Z) x -
          VectorField.mlieBracket (𝓡 n) (VectorField.mlieBracket (𝓡 n) X Y) Z x := by
      rw [t1, t2, t3]
    _ = 0 := by rw [hj]; abel
theorem dMv
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (f : M → ℝ) (X Y Z : (y : M) → Qb (𝓡 n) y)
    (hf : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f U)
    (hX : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (_hY : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO (f • X) Y Z x = f x • D.abO X Y Z x := by
  let cGk := fun A B : (y : M) → Qb (𝓡 n) y ↦
    fun y ↦ D.connection B y (A y)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (cGk A B)) U := by
    exact D.cGl hU A B hA hB
  have hAt (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U) :
      Qm (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) x :=
    (hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hF : Qm (𝓡 n) (𝓘(ℝ, ℝ)) f x :=
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hA := hN X Z hX hZ
  have glX := D.connection.isCovariantDerivativeOn.leibniz (hAt _ hA) hF
  have nQ6 := congrArg (fun L ↦ L (Y x)) glX
  dsimp [cGk] at nQ6
  have hinner : (fun y ↦ D.connection Z y ((f • X) y)) =
      f • (fun y ↦ D.connection Z y (X y)) := by
    funext y
    change D.connection Z y (f y • X y) = f y • D.connection Z y (X y)
    exact map_smul (D.connection Z y) (f y) (X y)
  unfold abO
  change D.connection (fun y ↦ D.connection Z y (Y y)) x (f x • X x) -
      D.connection (fun y ↦ D.connection Z y ((f • X) y)) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) (f • X) Y x) = _
  rw [map_smul, hinner, nQ6]
  rw [VectorField.mlieBracket_smul_left hF (hAt X hX)]
  simp only [map_add, map_smul, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  module
theorem d29
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X X' Y Z : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hX' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X') U)
    (_hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO (X + X') Y Z x =
      D.abO X Y Z x + D.abO X' Y Z x := by
  let cGk := fun A B : (y : M) → Qb (𝓡 n) y ↦
    fun y ↦ D.connection B y (A y)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (cGk A B)) U := by
    exact D.cGl hU A B hA hB
  have hAt (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U) :
      Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) x :=
    (hA.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hinner : (fun y ↦ D.connection Z y ((X + X') y)) =
      (fun y ↦ D.connection Z y (X y)) + (fun y ↦ D.connection Z y (X' y)) := by
    funext y
    change D.connection Z y (X y + X' y) = _
    exact map_add (D.connection Z y) (X y) (X' y)
  have hconn := D.connection.isCovariantDerivativeOn.add
    (hAt _ (hN X Z hX hZ)) (hAt _ (hN X' Z hX' hZ))
  have c7w := congrArg (fun L ↦ L (Y x)) hconn
  dsimp [cGk] at c7w
  unfold abO
  change D.connection (fun y ↦ D.connection Z y (Y y)) x (X x + X' x) -
      D.connection (fun y ↦ D.connection Z y ((X + X') y)) x (Y x) -
      D.connection Z x (VectorField.mlieBracket (𝓡 n) (X + X') Y x) = _
  rw [map_add, hinner, c7w, VectorField.mlieBracket_add_left
    (hAt X hX) (hAt X' hX')]
  simp only [map_add, add_apply, sub_eq_add_neg]
  abel
theorem kJr
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (f : M → ℝ) (X Y Z : (y : M) → Qb (𝓡 n) y)
    (hf : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X (f • Y) Z x = f x • D.abO X Y Z x := by
  rw [D.glY, D.dMv hU f Y X Z
    hf hY hX hZ hx]
  have hs := D.glY Y X Z x
  rw [hs]
  simp only [smul_neg]
theorem kJs
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Y' Z : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hY' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y') U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X (Y + Y') Z x =
      D.abO X Y Z x + D.abO X Y' Z x := by
  calc
    D.abO X (Y + Y') Z x =
        -D.abO (Y + Y') X Z x :=
      D.glY (Y + Y') X Z x
    _ = -(D.abO Y X Z x + D.abO Y' X Z x) := by
      rw [D.d29 hU Y Y' X Z hY hY' hX hZ hx]
    _ = D.abO X Y Z x + D.abO X Y' Z x := by
      rw [D.glY Y X Z x, D.glY Y' X Z x]
      module
theorem glW
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (f : M → ℝ) (X Y Z : (y : M) → Qb (𝓡 n) y)
    (hf : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X Y (f • Z) x = f x • D.abO X Y Z x := by
  have hB := D.d28 hU X Y (f • Z) hX hY
    (hf.smul_section hZ) hx
  have h0 := D.d28 hU X Y Z hX hY hZ hx
  have hYZ := D.kJr hU f Y Z X hf hY hZ hX hx
  have hZX := D.dMv hU f Z X Y hf hZ hX hY hx
  rw [hYZ, hZX] at hB
  have h0' := congrArg (fun q ↦ f x • q) h0
  simp only [smul_zero] at h0'
  apply sub_eq_zero.mp
  calc
    D.abO X Y (f • Z) x -
        f x • D.abO X Y Z x =
      (D.abO X Y (f • Z) x +
          f x • D.abO Y Z X x +
          f x • D.abO Z X Y x) -
        f x • (D.abO X Y Z x +
          D.abO Y Z X x + D.abO Z X Y x) := by
            module
    _ = 0 := by rw [hB, h0']; simp
theorem g77
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z Z' : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hZ' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z') U)
    {x : M} (hx : x ∈ U) :
    D.abO X Y (Z + Z') x =
      D.abO X Y Z x + D.abO X Y Z' x := by
  have hB := D.d28 hU X Y (Z + Z') hX hY
    (hZ.add_section hZ') hx
  have hB0 := D.d28 hU X Y Z hX hY hZ hx
  have hB1 := D.d28 hU X Y Z' hX hY hZ' hx
  have hYZ := D.kJs hU Y Z Z' X hY hZ hZ' hX hx
  have hZX := D.d29 hU Z Z' X Y hZ hZ' hX hY hx
  rw [hYZ, hZX] at hB
  apply sub_eq_zero.mp
  calc
    D.abO X Y (Z + Z') x -
        (D.abO X Y Z x + D.abO X Y Z' x) =
      (D.abO X Y (Z + Z') x +
          (D.abO Y Z X x + D.abO Y Z' X x) +
          (D.abO Z X Y x + D.abO Z' X Y x)) -
        (D.abO X Y Z x + D.abO Y Z X x +
          D.abO Z X Y x) -
        (D.abO X Y Z' x + D.abO Y Z' X x +
          D.abO Z' X Y x) := by
            module
    _ = 0 := by rw [hB, hB0, hB1]; simp
theorem kJq
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X X' Y Y' Z Z' : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hX' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X') U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hY' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y') U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hZ' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z') U)
    (hXe : ∀ y ∈ U, X y = X' y) (hYe : ∀ y ∈ U, Y y = Y' y)
    (hZe : ∀ y ∈ U, Z y = Z' y) {x : M} (hx : x ∈ U) :
    D.abO X Y Z x = D.abO X' Y' Z' x := by
  have hAt (A : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      {y : M} (hy : y ∈ U) :
      Qm (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% A) y :=
    (hA.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have nQ7
      (A A' B B' : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hA' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A') U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U)
      (hB' : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B') U)
      (heA : ∀ y ∈ U, A y = A' y) (heB : ∀ y ∈ U, B y = B' y) :
      ∀ y ∈ U, D.connection B y (A y) = D.connection B' y (A' y) := by
    intro y hy
    have hBA := D.connection.isCovariantDerivativeOn.congr_of_eqOn
      (hAt B hB hy) (hAt B' hB' hy) (hU.mem_nhds hy)
      (fun z hz ↦ heB z hz)
    exact congrArg (fun L ↦ L (A y)) hBA |>.trans
      (by rw [heA y hy])
  have sE3 : ∀ y ∈ U,
      (fun z ↦ D.connection Z z (Y z)) y =
        (fun z ↦ D.connection Z' z (Y' z)) y := by
    intro y hy
    exact nQ7 Y Y' Z Z' hY hY' hZ hZ' hYe hZe y hy
  have kJw : ∀ y ∈ U,
      (fun z ↦ D.connection Z z (X z)) y =
        (fun z ↦ D.connection Z' z (X' z)) y := by
    intro y hy
    exact nQ7 X X' Z Z' hX hX' hZ hZ' hXe hZe y hy
  have hbr : ∀ y ∈ U,
      VectorField.mlieBracket (𝓡 n) X Y y =
        VectorField.mlieBracket (𝓡 n) X' Y' y := by
    intro y hy
    have sE4 : X =ᶠ[nhds y] X' := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hXe z hz
    have sE5 : Y =ᶠ[nhds y] Y' := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hYe z hz
    exact sE4.mlieBracket_vectorField_eq sE5
  have sE6 := D.connection.isCovariantDerivativeOn.congr_of_eqOn
    ((D.cGl hU Y Z hY hZ).contMDiffAt
      (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
    ((D.cGl hU Y' Z' hY' hZ').contMDiffAt
      (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)) (hU.mem_nhds hx)
    sE3
  have sE7 := D.connection.isCovariantDerivativeOn.congr_of_eqOn
    ((D.cGl hU X Z hX hZ).contMDiffAt
      (hU.mem_nhds hx) |>.mdifferentiableAt (by simp))
    ((D.cGl hU X' Z' hX' hZ').contMDiffAt
      (hU.mem_nhds hx) |>.mdifferentiableAt (by simp)) (hU.mem_nhds hx)
    kJw
  unfold abO
  rw [sE6, sE7]
  have hZx := D.connection.isCovariantDerivativeOn.congr_of_eqOn
    (hAt Z hZ hx) (hAt Z' hZ' hx) (hU.mem_nhds hx) hZe
  rw [hZx]
  rw [hXe x hx, hYe x hx, hbr x hx]
theorem sE2
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Y Z W : (y : M) → Qb (𝓡 n) y)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (hW : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U) :
    Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun x ↦ g.inner x (D.abO X Y Z x) (W x)) U := by
  let cGk := fun A B : (y : M) → Qb (𝓡 n) y ↦
    fun y ↦ D.connection B y (A y)
  have hN (A B : (y : M) → Qb (𝓡 n) y)
      (hA : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% A) U)
      (hB : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% B) U) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (cGk A B)) U := by
    exact D.cGl hU A B hA hB
  have hbr : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) X Y)) U := by
    apply ((hN X Y hX hY).sub_section (hN Y X hY hX)).congr
    intro x hx
    simp only [Bundle.TotalSpace.mk_inj]
    exact ((D.connection.torsion_eq_zero_iff.mp D.aTg)
      ((hX.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hY.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))).symm
  have hxy := hN Y Z hY hZ
  have hyx := hN X Z hX hZ
  have hxyz := hN X (cGk Y Z) hX hxy
  have hyxz := hN Y (cGk X Z) hY hyx
  have sE8 := hN (VectorField.mlieBracket (𝓡 n) X Y) Z hbr hZ
  have kq : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (D.abO X Y Z)) U := by
    exact (hxyz.sub_section hyxz).sub_section sE8
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact kq.inner_bundle hW
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qh (𝓡 n) ∞ M] in
private theorem jgm {f : M → ℝ} {F : ℝ → ℝ} {x : M}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hF : DifferentiableAt ℝ F (f x)) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (F ∘ f) x v = deriv F (f x) * mvfderiv (𝓡 n) f x v := by
  rw [mvfderiv_comp x hF.mdifferentiableAt hf]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv, mfderiv_eq_fderiv]
  rw [hF.hasDerivAt.hasFDerivAt.fderiv]
  change mvfderiv (𝓡 n) f x v * deriv F (f x) = _
  exact mul_comm _ _
theorem sEH (D : aO g) {f : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => 1 - Real.exp (-f y)) x u v =
      Real.exp (-f x) *
        (D.k8 f x u v - mvfderiv (𝓡 n) f x u * mvfderiv (𝓡 n) f x v) := by
  let F : ℝ → ℝ := fun s => 1 - Real.exp (-s)
  have hF : ContDiff ℝ ∞ F := by fun_prop
  have hFd : deriv F = fun s => Real.exp (-s) := by
    funext s
    have hd : HasDerivAt F (Real.exp (-s)) s := by
      simpa [F] using
        (((hasDerivAt_id s).neg).exp).const_sub 1
    exact hd.deriv
  have eHS (s : ℝ) : deriv (fun r => Real.exp (-r)) s = -Real.exp (-s) := by
    simpa using (((hasDerivAt_id s).neg).exp).deriv
  have hcomp := hF.contMDiff.contMDiffAt.comp x hf
  have hdf := (hF.deriv' (n := ∞)).contMDiff.contMDiffAt.comp x hf
  have hgf := (D.aH7 hf).mdifferentiableAt (by simp)
  have hfn := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
  have heq : D.gradient (F ∘ f) =ᶠ[𝓝 x] (deriv F ∘ f) • D.gradient f := by
    filter_upwards [hfn] with y hy
    exact D.cx0 (hy.mdifferentiableAt (by simp))
      (hF.differentiable (by simp) (f y))
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((D.aH7 hcomp).mdifferentiableAt (by simp))
    ((hdf.mdifferentiableAt (by simp)).smul_section hgf) (by simp) heq
  change D.k8 (F ∘ f) x u v = _
  rw [D.aHf hcomp,
    congrArg (fun L => L u) hc,
    D.connection.isCovariantDerivativeOn.leibniz hgf (hdf.mdifferentiableAt (by simp)),
    D.aHf hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, Function.comp_apply, D.aha]
  rw [jgm (hf.mdifferentiableAt (by simp))
    ((hF.deriv' (n := ∞)).differentiable (by simp) (f x)), hFd, eHS]
  ring
theorem sEy
    (D : aO g) {f : M → ℝ} {x : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (w : Qb (𝓡 n) x) {a : ℝ} (ha : a ≤ 1)
    (hbound : D.k8 f x w w ≤
      -a * (g.inner x w w - (mvfderiv (𝓡 n) f x w) ^ 2)) :
    D.k8 (fun y => 1 - Real.exp (-f y)) x w w ≤
      -Real.exp (-f x) * a * g.inner x w w := by
  rw [D.sEH hf]
  have bHJ : (1 - a) * (mvfderiv (𝓡 n) f x w) ^ 2 ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _)
  have afR : D.k8 f x w w -
      mvfderiv (𝓡 n) f x w * mvfderiv (𝓡 n) f x w ≤ -a * g.inner x w w := by
    nlinarith only [hbound, bHJ]
  calc
    _ ≤ Real.exp (-f x) * (-a * g.inner x w w) :=
      mul_le_mul_of_nonneg_left afR (Real.exp_pos _).le
    _ = _ := by ring
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Bundle Set
namespace PoincareMT.RiemannianMetric
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem kNK
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hγ : Jb γ (D.gradient f)) (t : ℝ) :
    HasDerivAt (f ∘ γ)
      (mvfderiv (𝓡 n) f (γ t) (D.gradient f (γ t))) t := by
  have hFd : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) f (γ t)
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t)) :=
    ((hf (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := hFd.comp t (hγ t)
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply hcomp.congr_mfderiv
  ext
  exact (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (γ t))
    (one_smul ℝ (D.gradient f (γ t)))).trans (one_smul ℝ _).symm
theorem nXA
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f)
    (hγ : Jb γ (D.gradient f)) (t : ℝ) :
    HasDerivAt (f ∘ γ) 1 t := by
  have h := kNK hf hγ t
  have hu := hunit (γ t)
  rw [D.aha] at hu
  simpa [hu] using h
theorem sV8
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f)
    (hγ : Jb γ (D.gradient f)) :
    ∀ t, deriv (f ∘ γ) t = 1 := by
  intro t
  exact (nXA hf hunit hγ t).deriv
theorem sV9
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f)
    (hγ : Jb γ (D.gradient f)) (t : ℝ) :
    f (γ t) = f (γ 0) + t := by
  let φ : ℝ → ℝ := fun s => f (γ s)
  let ψ : ℝ → ℝ := fun s => f (γ 0) + s
  have hφ : DifferentiableOn ℝ φ (Set.univ : Set ℝ) := by
    intro s hs
    exact (nXA hf hunit hγ s).differentiableAt
      |>.differentiableWithinAt
  have hψ : DifferentiableOn ℝ ψ (Set.univ : Set ℝ) := by
    exact (differentiableOn_const (s := (Set.univ : Set ℝ)) (f (γ 0))).add
      differentiableOn_id
  have hderiv : (Set.univ : Set ℝ).EqOn (deriv φ) (deriv ψ) := by
    intro s hs
    change deriv (f ∘ γ) s = deriv ψ s
    rw [sV8 hf hunit hγ s]
    simp [ψ]
  have heq := IsOpen.eqOn_of_deriv_eq isOpen_univ
    (PreconnectedSpace.isPreconnected_univ : IsPreconnected (Set.univ : Set ℝ))
    hφ hψ hderiv (show (0 : ℝ) ∈ Set.univ by simp)
    (by simp [φ, ψ])
  simpa [φ, ψ] using heq (Set.mem_univ t)
theorem kNL
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f)
    (hγ : Jb γ (D.gradient f))
    {x : M} (hγ0 : γ 0 = x) (t : ℝ) :
    f (γ t) = f x + t := by
  rw [sV9 hf hunit hγ t, hγ0]
theorem sWa
    {D : aO g} {f : M → ℝ} {γ : ℝ → M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hunit : aJ6 D f)
    (hγ : Jb γ (D.gradient f))
    {x : M} (hγ0 : γ 0 = x) :
    f (γ (-f x)) = 0 := by
  rw [kNL hf hunit hγ hγ0]
  ring
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace CategoryTheory Opposite
open scoped Manifold ContDiff Topology
namespace PoincareMT.gnQ
variable {n : ℕ} {M : Type*} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
def sV7 (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ) :
    TopCat.PrelocalPredicate (fun _ : TopCat.of M => ℝ) where
  pred {U} f := ∃ k : M → ℝ, Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ k U ∧
    (∀ x ∈ U, mvfderiv (𝓡 n) k x = α x) ∧ ∀ x : U, k x = f x
  res {U V} i f hf := by
    obtain ⟨k, hk, hd, heq⟩ := hf
    exact ⟨k, hk.mono i.le, fun x hx => hd x (i.le hx),
      fun x => heq ⟨x, i.le x.property⟩⟩
def jja (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ) :
    TopCat.LocalPredicate (fun _ : TopCat.of M => ℝ) :=
  (sV7 α).sheafify
abbrev cYC (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ) :=
  (TopCat.subsheafToTypes (jja α)).presheaf
def bZN (U : Opens (TopCat.of M)) (f : U → ℝ) : M → ℝ := by
  classical
  exact fun x => if hx : x ∈ U then f ⟨x, hx⟩ else 0
theorem cyo (U : Opens (TopCat.of M)) (f : U → ℝ)
    {x : M} (hx : x ∈ U) : bZN U f x = f ⟨x, hx⟩ := by
  simp [bZN, hx]
omit [Qh (𝓡 n) ∞ M] in
theorem d24
    (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ)
    {U : Opens (TopCat.of M)} {f : U → ℝ} (hf : (jja α).pred f) :
    Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (bZN U f) U ∧
      ∀ x ∈ U, mvfderiv (𝓡 n) (bZN U f) x = α x := by
  have hlocal (x : M) (hx : x ∈ U) :
      ∃ k : M → ℝ, bZN U f =ᶠ[𝓝 x] k ∧
        Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ k x ∧ mvfderiv (𝓡 n) k x = α x := by
    obtain ⟨V, hxV, i, k, hk, hd, heq⟩ := hf ⟨x, hx⟩
    refine ⟨k, ?_, hk.contMDiffAt (V.isOpen.mem_nhds hxV), hd x hxV⟩
    filter_upwards [V.isOpen.mem_nhds hxV] with y hy
    rw [cyo U f (i.le hy)]
    exact (heq ⟨y, hy⟩).symm
  constructor
  · intro x hx
    obtain ⟨k, heq, hk, _⟩ := hlocal x hx
    exact (hk.congr_of_eventuallyEq heq).contMDiffWithinAt
  · intro x hx
    obtain ⟨k, heq, _, hd⟩ := hlocal x hx
    calc
      mvfderiv (𝓡 n) (bZN U f) x = mvfderiv (𝓡 n) k x := by
        unfold mvfderiv
        rw [heq.mfderiv_eq, heq.eq_of_nhds]
      _ = α x := hd
omit [Qh (𝓡 n) ∞ M] in
theorem nXy
    (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ)
    (U : Opens (TopCat.of M)) (f : M → ℝ)
    (hf : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hd : ∀ x ∈ U, mvfderiv (𝓡 n) f x = α x) :
    (jja α).pred (fun x : U => f x) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨f, hf, hd, fun _ => rfl⟩
theorem sV3
    (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ)
    {U V : Opens (TopCat.of M)} {x : M} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (cYC α).obj (_root_.Opposite.op U)) (t : (cYC α).obj (_root_.Opposite.op V))
    (heq : s.val ⟨x, hxU⟩ = t.val ⟨x, hxV⟩) :
    (cYC α).germ U x hxU s = (cYC α).germ V x hxV t := by
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin n)) M
  let W : Opens (TopCat.of M) :=
    ⟨connectedComponentIn ((U : Set M) ∩ V) x, (U.isOpen.inter V.isOpen).connectedComponentIn⟩
  have hWsub : (W : Set M) ⊆ (U : Set M) ∩ V := connectedComponentIn_subset _ _
  have hxW : x ∈ W := mem_connectedComponentIn ⟨hxU, hxV⟩
  let iU : W ⟶ U := homOfLE (fun _ hy => (hWsub hy).1)
  let iV : W ⟶ V := homOfLE (fun _ hy => (hWsub hy).2)
  obtain ⟨hs, hds⟩ := d24 α s.property
  obtain ⟨ht, hdt⟩ := d24 α t.property
  have h := nXz W isPreconnected_connectedComponentIn
    (hs.mono iU.le) (ht.mono iV.le)
    (fun y hy => (hds y (iU.le hy)).trans (hdt y (iV.le hy)).symm) hxW
    (by simpa only [cyo U s.val hxU, cyo V t.val hxV]
      using heq)
  apply (cYC α).germ_ext W hxW iU iV
  apply Subtype.ext
  funext y
  change s.val ⟨y, iU.le y.property⟩ = t.val ⟨y, iV.le y.property⟩
  simpa only [cyo U s.val (iU.le y.property),
    cyo V t.val (iV.le y.property)] using h y.property
theorem sV5
    (α : (x : M) → Qb (𝓡 n) x →L[ℝ] ℝ)
    (U : Opens (TopCat.of M)) (hUc : IsPreconnected (U : Set M))
    (x : M) (hx : x ∈ U) : Function.Injective ((cYC α).germ U x hx) := by
  intro s t hst
  have he : s.val ⟨x, hx⟩ = t.val ⟨x, hx⟩ := by
    obtain ⟨W, hxW, _, _, hres⟩ := (cYC α).germ_eq x hx hx s t hst
    exact congrArg (fun a : (cYC α).obj (_root_.Opposite.op W) => a.val ⟨x, hxW⟩) hres
  obtain ⟨hs, hds⟩ := d24 α s.property
  obtain ⟨ht, hdt⟩ := d24 α t.property
  have h := nXz U hUc hs ht
    (fun y hy => (hds y hy).trans (hdt y hy).symm) hx
    (by simpa only [cyo U s.val hx, cyo U t.val hx]
      using he)
  apply Subtype.ext
  funext y
  simpa only [cyo U s.val y.property,
    cyo U t.val y.property] using h y.property
end PoincareMT.gnQ
end
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
section LinearAlgebra
variable {E : Type*} [Qf E] [Jd ℝ E]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
def c8T (A : MultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ) :
    E →ₗ[ℝ] E →ₗ[ℝ] ℝ := by
  have hu0 (a b c : E) : Function.update ![a, b] 0 c = ![c, b] := by
    ext i
    fin_cases i <;> simp
  have hu1 (a b c : E) : Function.update ![a, b] 1 c = ![a, c] := by
    ext i
    fin_cases i <;> simp
  exact LinearMap.mk₂ ℝ (fun a b ↦ A ![a, b])
    (fun a a' b ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu0] using
        (A.toLinearMap ![a, b] 0).map_add a a')
    (fun c a b ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu0] using
        (A.toLinearMap ![a, b] 0).map_smul c a)
    (fun a b b' ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu1] using
        (A.toLinearMap ![a, b] 1).map_add b b')
    (fun c a b ↦ by
      simpa only [MultilinearMap.toLinearMap_apply, hu1] using
        (A.toLinearMap ![a, b] 1).map_smul c b)
@[simp]
lemma jot (A : MultilinearMap ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (a b : E) : c8T A a b = A ![a, b] := rfl
lemma bRM (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E) :
    ∑ i, B (b i) (b i) = ∑ j, B (c j) (c j) := by
  classical
  have hexpand (j : κ) : B (c j) (c j) =
      ∑ i, ∑ k, (inner ℝ (b i) (c j) * inner ℝ (b k) (c j)) * B (b i) (b k) := by
    conv_lhs => rw [← b.sum_repr' (c j)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext k
    ring
  symm
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hcoeff (k : ι) :
      ∑ j, inner ℝ (b i) (c j) * inner ℝ (b k) (c j) = inner ℝ (b i) (b k) := by
    simpa only [real_inner_comm (b k) (c _)] using c.sum_inner_mul_inner (b i) (b k)
  simp_rw [hcoeff]
  simp [b.inner_eq_ite]
lemma kIS (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (b : OrthonormalBasis ι ℝ E) (C : ι → E) :
    (∑ i, (B (C i) (b i) + B (b i) (C i))) =
      ∑ i, ∑ j, (inner ℝ (C i) (b j) + inner ℝ (b i) (C j)) * B (b i) (b j) := by
  have hleft (i : ι) : B (C i) (b i) =
      ∑ j, inner ℝ (C i) (b j) * B (b j) (b i) := by
    conv_lhs => rw [← b.sum_repr' (C i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [real_inner_comm (b _) (C i)]
  have hright (i : ι) : B (b i) (C i) =
      ∑ j, inner ℝ (b j) (C i) * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr' (C i)]
    simp only [map_sum, map_smul, smul_eq_mul]
  simp_rw [hleft, hright, Finset.sum_add_distrib, add_mul]
  rw [Finset.sum_comm (f := fun i j ↦ inner ℝ (C i) (b j) * B (b j) (b i))]
  simp_rw [real_inner_comm (C _) (b _)]
  rw [add_comm]
  simp_rw [Finset.sum_add_distrib]
lemma cew [Qv ι]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (b : Module.Basis ι ℝ E)
    (c : OrthonormalBasis κ ℝ E) :
    (∑ a, B (c a) (c a)) =
      ∑ i, ∑ j, (Matrix.of (fun i j ↦ inner ℝ (b i) (b j)))⁻¹ i j * B (b i) (b j) := by
  classical
  let G : Matrix ι ι ℝ := fun i j ↦ inner ℝ (b i) (b j)
  let C : Matrix ι ι ℝ := fun i j ↦ ∑ a, b.repr (c a) i * b.repr (c a) j
  have hGC : G * C = 1 := by
    ext i j
    change (∑ k, inner ℝ (b i) (b k) * ∑ a, b.repr (c a) k * b.repr (c a) j) = _
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have hinner (a : κ) :
        ∑ k, inner ℝ (b i) (b k) * b.repr (c a) k = inner ℝ (b i) (c a) := by
      conv_rhs => rw [← b.sum_repr (c a)]
      simp only [inner_sum, real_inner_smul_right, mul_comm]
    simp_rw [hinner]
    have h := congrArg (fun w ↦ b.repr w j) (c.sum_repr' (b i))
    simpa [map_sum, map_smul, real_inner_comm (c _) (b i), mul_comm,
      Matrix.one_apply, Finsupp.single_apply, eq_comm] using h
  have hC : G⁻¹ = C := Matrix.inv_eq_right_inv hGC
  change _ = ∑ i, ∑ j, G⁻¹ i j * B (b i) (b j)
  rw [hC]
  have hexpand (a : κ) : B (c a) (c a) =
      ∑ i, ∑ j, (b.repr (c a) i * b.repr (c a) j) * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (c a)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [C, Finset.sum_mul]
end LinearAlgebra
variable {n : ℕ} {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma vX.contMDiffAt_extend {k : ℕ}
    {T : r6 n M k} (hT : vX T)
    (x : M) (v : Fin k → Qb (𝓡 n) x) :
    Ql (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (fun y ↦ T y (fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y)) x := by
  classical
  choose s hs hsm using fun i ↦
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n)
      (Qa ℝ (Fin n)) (v i)
  let U : Set M := ⋂ i, interior (s i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ ↦ isOpen_interior
  have hx : x ∈ U := by
    exact Set.mem_iInter.mpr fun i ↦ mem_interior_iff_mem_nhds.mpr (hs i)
  apply (hT.2 U hU
    (fun i y ↦ FiberBundle.extend (Qa ℝ (Fin n)) (v i) y) ?_).contMDiffAt
    (hU.mem_nhds hx)
  intro i
  exact (hsm i).mono fun y hy ↦ interior_subset (Set.mem_iInter.mp hy i)
namespace aO
set_option backward.isDefEq.respectTransparency false in
lemma dMx {ι : Type} [Fintype ι]
    (f : ι → M → ℝ) (x : M) (v : Qb (𝓡 n) x)
    (hf : ∀ i, Qm (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x) :
    mvfderiv (𝓡 n) (fun y ↦ ∑ i, f i y) x v =
      ∑ i, mvfderiv (𝓡 n) (f i) x v := by
  have h : HasMFDerivAt (𝓡 n) (𝓘(ℝ, ℝ)) (∑ i, f i) x
      (∑ i, mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x) :=
    HasMFDerivAt.sum (fun i _ ↦ (hf i).hasMFDerivAt)
  have h' := DFunLike.congr_fun h.mfderiv v
  change (mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (fun y ↦ ∑ i, f i y) x) v =
    ∑ i, (mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x) v
  have heq : (∑ i, f i) = (fun y ↦ ∑ i, f i y) := by
    ext y
    simp
  rw [heq] at h'
  let ds : ι → Qb (𝓡 n) x →L[ℝ] ℝ :=
    fun i ↦ mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) (f i) x
  have hs : (∑ i, ds i) v = ∑ i, ds i v := sum_apply Finset.univ ds v
  exact h'.trans hs
lemma g7O (D : aO g) (x : M)
    (v a b : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n)
      (fun y ↦ g.inner y
        (FiberBundle.extend (Qa ℝ (Fin n)) a y)
        (FiberBundle.extend (Qa ℝ (Fin n)) b y)) x v =
      g.inner x
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) a) x v) b +
      g.inner x a
        (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) b) x v) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.connection.derivMetricTensor_apply_eq_extend v a b
  rw [D.a7t] at h
  change 0 = _ at h
  change (0 : ℝ) = mvfderiv (𝓡 n)
    (fun y ↦ g.inner y
      (FiberBundle.extend (Qa ℝ (Fin n)) a y)
      (FiberBundle.extend (Qa ℝ (Fin n)) b y)) x v -
    g.inner x (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) a) x v) b -
    g.inner x a (D.connection (FiberBundle.extend (Qa ℝ (Fin n)) b) x v) at h
  linarith
lemma hk9 (D : aO g)
    (x : M) (v a b : Qb (𝓡 n) x) :
    D.j7 (fun y w ↦ g.inner y (w 0) (w 1)) x ![v, a, b] = 0 := by
  simp only [j7, Fin.sum_univ_two]
  simp
  exact sub_eq_zero.mpr (D.g7O x v a b)
lemma tzA
    (D : aO g) {T : r6 n M 2}
    (hT : vX T) (x : M) (v : Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let X := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
    (∑ i, D.j7 T x ![v, b i, b i]) =
      mvfderiv (𝓡 n) (fun y ↦ ∑ i, T y ![X i y, X i y]) x v -
        ∑ i, ∑ j, mvfderiv (𝓡 n) (fun y ↦ g.inner y (X i y) (X j y)) x v *
          T x ![b i, b j] := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let b := g.orthonormalBasis x
  let X := fun i ↦ FiberBundle.extend (Qa ℝ (Fin n)) (b i)
  change (∑ i, D.j7 T x ![v, b i, b i]) =
    mvfderiv (𝓡 n) (fun y ↦ ∑ i, T y ![X i y, X i y]) x v -
      ∑ i, ∑ j, mvfderiv (𝓡 n) (fun y ↦ g.inner y (X i y) (X j y)) x v *
        T x ![b i, b j]
  have heval (i) : Qm (𝓡 n) (𝓘(ℝ, ℝ))
      (fun y ↦ T y ![X i y, X i y]) x := by
    convert (hT.contMDiffAt_extend x ![b i, b i]).mdifferentiableAt (by simp) using 1
    ext y
    congr 1
    ext j
    fin_cases j <;> rfl
  rw [dMx _ x v heval]
  rcases hT.1 x with ⟨A, hA⟩
  have hc := kIS (c8T A) b
    (fun i ↦ D.connection (X i) x v)
  simp only [jot, ← hA] at hc
  have d7 (i j) :
      mvfderiv (𝓡 n) (fun y ↦ g.inner y (X i y) (X j y)) x v =
        inner ℝ (D.connection (X i) x v) (b j) +
        inner ℝ (b i) (D.connection (X j) x v) :=
    D.g7O x v (b i) (b j)
  simp_rw [d7]
  rw [← hc, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [j7, Fin.sum_univ_two]
  simp
  congr 1
  · congr 2
    ext y
    congr 1
    ext j
    fin_cases j <;> rfl
  · congr 1 <;> congr 1 <;> ext j <;> fin_cases j <;> simp [X]
end aO
end PoincareMT
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
theorem ezm (A : apE n X) (b c : A.alS) :
    Qd (gI n) (gI n) ∞
      ((arN (A.box b)).trans (arN (A.box c)).symm)
      ((arN (A.box b)).trans (arN (A.box c)).symm).source := by
  let := aAo (A.box b).interval
  let := aAo (A.box c).interval
  intro p hp
  obtain ⟨T⟩ := j4E A b c p hp.2
  have aae := j4F (A.box b) (A.box c) p T
  let f : aYg (A.box b) → aYg (A.box c) :=
    (arN (A.box c)).symm ∘ (A.box b).tol9
  have ht : Ql (gI n) (𝓡∂ 1) ∞ (fun q ↦ (f q).1) p := by
    apply (mnS (A.box c).interval).mpr
    have hreal : Ql (gI n) 𝓘(ℝ) ∞
        (fun q : aYg (A.box b) ↦ q.1.val) p :=
      ((apO (A.box b).interval).aBh p.1).comp p contMDiffAt_fst
    apply hreal.congr_of_eventuallyEq
    exact aae.mono fun _ h ↦ h.1
  have hx : Ql (gI n) (𝓡 n) ∞ (fun q ↦ (f q).2) p := by
    apply (ContMDiffAt.subtypeVal_comp_iff (A.box c).wA _ p).mp
    have ag1 : Ql (gI n) (𝓡 n) ∞
        (fun q : aYg (A.box b) ↦ T.a9n q.2.val) p :=
      (T.smooth.contDiffAt
        (T.a9n.open_source.mem_nhds T.source_mem)).contMDiffAt.comp p
        (contMDiff_subtype_val.contMDiffAt.comp p contMDiffAt_snd)
    apply ag1.congr_of_eventuallyEq
    exact aae.mono fun _ h ↦ h.2
  exact (ht.prodMk hx).contMDiffWithinAt
theorem bUv (A : apE n X) :
    ∀ p : X, ∃ b, p ∈ (arN (A.box b)).target := by
  intro p
  obtain ⟨b, q, rfl⟩ := A.bIK p
  refine ⟨b, ?_⟩
  rw [zp6]
  exact ⟨q, rfl⟩
noncomputable abbrev aHZ (A : apE n X) :
    Qg (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n))) X :=
  dV6 (H := ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
    (fun b ↦ arN (A.box b)) (bUv A)
theorem cKK (A : apE n X) :
    letI := aHZ A
    Qh (gI n) ∞ X :=
  j4B (fun b ↦ arN (A.box b)) (bUv A)
    (ezm A)
theorem deP (A : apE n X) (b : A.alS) :
    letI := aAo (A.box b).interval
    letI := aHZ A
    Qu (gI n) (gI n) ∞ (A.box b).tol9 :=
  qlg (fun b ↦ arN (A.box b)) (bUv A)
    (ezm A) b (mnR (A.box b))
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X]
structure bDt
    (A : apE n X) extends GeneralizedFlowCarrierConclusion A where
  foR : ∀ (K L : mO)
    (h : L.domain ⊆ K.domain),
    IsOpen {t : K.domain | t.val ∈ L.domain} →
    Qu (𝓡∂ 1) (𝓡∂ 1) ∞
      (aGP (oZ.interval L)
        (oZ.interval K) h)
namespace bDt
variable {A : apE n X}
abbrev toConclusion (R : bDt A) :
    GeneralizedFlowCarrierConclusion A :=
  R.toGeneralizedFlowCarrierConclusion
@[simp] theorem toConclusion_timeIntervals
    (R : bDt A) :
    R.toConclusion.oZ = R.oZ := rfl
@[simp] theorem toConclusion_spacetime
    (R : bDt A) :
    R.toConclusion.e9 = R.e9 := rfl
end bDt
structure j4v (n : ℕ) : Prop
    extends dQ5.{u} n where
  zps : ∀ (X : Type u) [Qc X]
    [T2Space X] [SecondCountableTopology X]
    (A : apE n X),
    Nonempty (bDt A)
namespace j4v
variable {n : ℕ}
abbrev toGeometryTheory
    (H : j4v.{u} n) :
    dQ5.{u} n :=
  H.todQ5
end j4v
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {D : ayA K}
  {C : Type*} [Qc C] [Qg (Qa ℝ (Fin n)) C]
  [Qh (𝓡 n) ∞ C]
noncomputable def drh (e : auf F D C)
    (t : D.Point) (x : C) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := by
  let H : Submodule ℝ (ahC n) :=
    bUp F.rW (e.tol9 (t, x))
  exact (show H →L[ℝ] H →L[ℝ] ℝ from
    F.q8.inner (e.tol9 (t, x))).bilinearComp
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] H from
        (cce e t x).toContinuousLinearMap)
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] H from
        (cce e t x).toContinuousLinearMap)
theorem qk3 (e : auf F D C)
    (t : D.Point) (x : C) (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < drh e t x v v := by
  apply F.q8.pos
  exact fun h ↦ hv ((cce e t x).injective (h.trans (map_zero _).symm))
theorem qk4 (e : auf F D C) :
    Qj (gI n)
      ((𝓡 n).prod
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : D.Point × C ↦ TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : C ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
        p.2 (drh e p.1 p.2)) := by
  intro p
  rw [← contMDiffWithinAt_univ]
  apply jEV (IB := 𝓡 n) (J := gI n)
    (F := Qa ℝ (Fin n)) (E := (Qb (𝓡 n) : C → Type _))
    (b := Prod.snd) (g := fun p ↦ drh e p.1 p.2) contMDiffWithinAt_snd
  intro v w
  have hg := F.q8.contMDiff.contMDiffAt.comp p (e.smooth p)
  have hv := (qk5 e).contMDiffAt.comp p
    (contMDiffAt_fst.prodMk
      ((fPV (IB := 𝓡 n)
        (E := (Qb (𝓡 n) : C → Type _)) p.2 v).comp p contMDiffAt_snd))
  have hw := (qk5 e).contMDiffAt.comp p
    (contMDiffAt_fst.prodMk
      ((fPV (IB := 𝓡 n)
        (E := (Qb (𝓡 n) : C → Type _)) p.2 w).comp p contMDiffAt_snd))
  have h := ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : F.Point ↦ ℝ)
    (b := e.tol9) (ψ := fun q ↦ F.q8.inner (e.tol9 q)) hg hv hw
  exact (contMDiffAt_totalSpace.mp h).2.contMDiffWithinAt
noncomputable def zpD (e : auf F D C)
    (t : D.Point) : RiemannianMetric n C where
  inner := drh e t
  symm := fun x v w ↦ F.q8.symm (e.tol9 (t, x))
    (cce e t x v) (cce e t x w)
  pos := qk3 e t
  isVonNBounded := fun x ↦ iie (drh e t x)
    (qk3 e t x)
  contMDiff := (qk4 e).comp (contMDiff_const.prodMk contMDiff_id)
noncomputable def gNf (K : mO) (t : ℝ) : K.domain := by
  classical
  exact if ht : t ∈ K.domain then ⟨t, ht⟩
    else ⟨K.nontrivial.nonempty.some, K.nontrivial.nonempty.some_mem⟩
theorem j4z (K : mO) (t : K.domain) :
    gNf K t.val = t := by
  simp [gNf, t.property]
noncomputable def mnL
    (e : auf F (apO K) C) : aPa e where
  metric := fun t ↦ zpD e (gNf K t)
  smooth := by
    apply qk6 K (qk4 e)
    intro t x
    simp only [j4z]
    rfl
  abS := cce e
  abS_eq := f0r e
  ahN := by
    intro t x v w
    change drh e (gNf K t.val) x v w = _
    rw [j4z]
    rfl
end Poincare.l9.Realization
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {E : Type*} [Qf E] [Qk ℝ E]
theorem zqm (I : mO)
    {f : (apO I).Point → E} {g : ℝ → E}
    (hf : Qj (𝓡∂ 1) 𝓘(ℝ, E) ∞ f)
    (hg : ∀ t : (apO I).Point, g t.val = f t) :
    Qd 𝓘(ℝ) 𝓘(ℝ, E) ∞ g I.domain := by
  let := aAo I
  have h := qk6 (J := 𝓘(ℝ)) I
    (f := fun p : (apO I).Point × ℝ ↦ f p.1)
    (g := fun p : ℝ × ℝ ↦ g p.1) (hf.comp contMDiff_fst) (fun t _ ↦ hg t)
  exact h.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn
    (fun _ ht ↦ ⟨ht, mem_univ _⟩)
theorem zp0 (I : mO)
    {f : (apO I).Point → E}
    (hf : Qj (𝓡∂ 1) 𝓘(ℝ, E) ∞ f)
    (hz : ∀ t, mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t
      ((apO I).apD t) = 0)
    (s t : (apO I).Point) : f s = f t := by
  classical
  let := aAo I
  let g : ℝ → E := fun r ↦ if hr : r ∈ I.domain then f ⟨r, hr⟩ else 0
  have hg (r : (apO I).Point) : g r.val = f r := by
    dsimp [g]
    rw [dif_pos r.property]
  have hgs := zqm I hf hg
  have hgz (r : ℝ) (hr : r ∈ I.domain) : fderivWithin ℝ g I.domain r = 0 := by
    let q : (apO I).Point := ⟨r, hr⟩
    have hc := mfderivWithin_comp (I := 𝓡∂ 1) (I' := 𝓘(ℝ))
      (I'' := 𝓘(ℝ, E)) (s := univ) (u := I.domain) q
      ((hgs r hr).mdifferentiableWithinAt (by simp))
      (((apO I).aBh q).mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (fun p _ ↦ p.property) (uniqueMDiffWithinAt_univ (𝓡∂ 1))
    have he : g ∘ (Subtype.val : (apO I).Point → ℝ) = f := funext hg
    simp only [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hc
    have h := congrArg (fun L ↦ L ((apO I).apD q)) hc
    have hn : mfderiv (𝓡∂ 1) 𝓘(ℝ)
        (Subtype.val : (apO I).Point → ℝ) q
        ((apO I).apD q) = 1 := by
      rw [← (apO I).dQ3]
      exact ((apO I).aWs q).apply_symm_apply 1
    change mfderiv (𝓡∂ 1) 𝓘(ℝ, E) (g ∘ Subtype.val) q
        ((apO I).apD q) =
      fderivWithin ℝ g I.domain r (mfderiv (𝓡∂ 1) 𝓘(ℝ)
        (Subtype.val : (apO I).Point → ℝ) q
        ((apO I).apD q)) at h
    rw [he, hn, hz q] at h
    exact ContinuousLinearMap.ext_ring h.symm
  rw [← hg s, ← hg t]
  exact (gKH I).is_const_of_fderivWithin_eq_zero
    (fun r hr ↦ ((hgs r hr).mdifferentiableWithinAt (by simp)).differentiableWithinAt)
    hgz s.property t.property
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {E : Type*} [Qf E] [Qk ℝ E]
  {H : Type*} [Qc H] {IM : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qg H M]
  {F : Type*} [Qf F] [Qk ℝ F]
  {H' : Type*} [Qc H'] {IN : ModelWithCorners ℝ F H'}
  {N : Type*} [Qc N] [Qg H' N]
theorem zpR (K : mO)
    {B : Type*} (J : B → mO) (hsub : ∀ b, (J b).domain ⊆ K.domain)
    (ho : ∀ b, IsOpen {t : K.domain | t.val ∈ (J b).domain})
    (hc : ∀ t : K.domain, ∃ b, t.val ∈ (J b).domain)
    (f : (apO K).Point × M → N)
    (hf : ∀ b, Qj ((𝓡∂ 1).prod IM) IN ∞
      (f ∘ Prod.map (aGP (apO (J b))
        (apO K) (hsub b)) id)) :
    Qj ((𝓡∂ 1).prod IM) IN ∞ f := by
  let := aAo K
  intro p
  obtain ⟨b, hb⟩ := hc p.1
  let := aAo (J b)
  let e := gNl K (J b) (hsub b) (ho b)
  have hp : p.1 ∈ e.target := by
    dsimp [e, gNl]
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨⟨p.1.val, hb⟩, Subtype.ext rfl⟩
  have hi := (qlt K (J b) (hsub b) (ho b)).contMDiffAt
    (e.open_target.mem_nhds hp)
  apply ((hf b).contMDiffAt.comp p
    ((hi.comp p contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq
  filter_upwards [(e.open_target.preimage continuous_fst).mem_nhds hp] with q hq
  change f q = f (e (e.symm q.1), q.2)
  rw [e.right_inv hq]
theorem zpQ (K L : mO)
    (h : L.domain ⊆ K.domain) (ho : IsOpen {t : K.domain | t.val ∈ L.domain})
    (p : (apO L).Point × M) :
    Function.Surjective (mfderiv ((𝓡∂ 1).prod IM) ((𝓡∂ 1).prod IM)
      (Prod.map (aGP (apO L) (apO K) h)
        (id : M → M)) p) := by
  let := aAo K
  let := aAo L
  rw [mfderiv_prodMap ((gNg L K h p.1).mdifferentiableAt (by simp))
    mdifferentiableAt_id, mfderiv_id]
  intro v
  let e := (qkV K L h ho p.1).mfderivToContinuousLinearEquiv
    (by simp)
  obtain ⟨w, hw⟩ := e.surjective v.1
  exact ⟨(w, v.2), Prod.ext hw rfl⟩
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qc X]
  {time : X → ℝ} {I : mO}
def cKJ (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) (x : b.wA) : bes time t :=
  ⟨b.tol9 (⟨t, ht⟩, x), b.edC _⟩
theorem qlO (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) :
    range (cKJ b t ht) =
      (Subtype.val : bes time t → X) ⁻¹' (arN b).target := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact (arN b).map_source (mem_univ _)
  · intro hp
    let q := (arN b).symm p.val
    have htime : q.1 = ⟨t, ht⟩ :=
      Subtype.ext ((eXZ b hp).trans p.property)
    refine ⟨q.2, Subtype.ext ?_⟩
    change b.tol9 (⟨t, ht⟩, q.2) = p.val
    rw [← htime]
    exact drM b hp
theorem zq0 (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) : IsOpenEmbedding (cKJ b t ht) := by
  constructor
  · apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact b.cTR.isEmbedding.comp (isEmbedding_prodMkRight (⟨t, ht⟩ : b.interval.domain))
  · rw [qlO]
    exact (arN b).open_target.preimage continuous_subtype_val
noncomputable def bMW (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) : Qe b.wA (bes time t) := by
  letI : Nonempty b.wA := b.wA_nonempty.to_subtype
  exact (zq0 b t ht).toOpenPartialHomeomorph (cKJ b t ht)
theorem zqY (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) : (bMW b t ht).source = univ := rfl
theorem iGr (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) :
    (bMW b t ht).target =
      (Subtype.val : bes time t → X) ⁻¹' (arN b).target := by
  rw [← qlO b t ht]
  simp [bMW]
theorem zqX (b : byX n X time I) (t : ℝ)
    (ht : t ∈ b.interval.domain) (p : bes time t)
    (hp : p ∈ (bMW b t ht).target) :
    (bMW b t ht).symm p = ((arN b).symm p.val).2 := by
  have h := congrArg Subtype.val ((bMW b t ht).right_inv hp)
  change b.tol9 (⟨t, ht⟩, (bMW b t ht).symm p) = p.val at h
  have hq := congrArg (fun q : aYg b ↦ q.2)
    (congrArg (arN b).symm h)
  rw [f2o] at hq
  exact hq
theorem ezo (A : apE n X) (t : ℝ)
    (p : bes A.time t) :
    ∃ b : {b : A.alS // t ∈ (A.box b).interval.domain},
      p ∈ (bMW (A.box b.val) t b.property).target := by
  obtain ⟨b, q, hq⟩ := A.bIK p.val
  have ht : q.1.val = t := ((A.box b).edC q).symm.trans
    ((congrArg A.time hq).trans p.property)
  refine ⟨⟨b, ht ▸ q.1.property⟩, ?_⟩
  rw [iGr]
  change p.val ∈ (arN (A.box b)).target
  rw [← hq]
  exact (arN (A.box b)).map_source (mem_univ q)
end Poincare.l9.Realization
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X}
structure bJN (R : GeneralizedFlowCarrierConclusion A)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) where
  cik : qmi A Q hQ a
  realization : GeneralizedFlowCarrierConclusion cik.atlas
  dV5_eq : realization.oZ = R.oZ
  bQr : gNo R.oZ Q hQ a
  lxc : realization.e9.chartedSpace = R.e9.chartedSpace
  identification : Diffeomorph (gI n) (gI n)
    R.e9.Point realization.e9.Point ∞
  b5T : ∀ p : R.e9.Point, identification p = p
  qmj : ∀ (p : R.e9.Point)
    (Z : Qb (gI n) p),
    (show ahC n from
      mfderiv (gI n) (gI n) identification p Z) = Z
  qmk : ∀ (p : R.e9.Point)
    (Z : Qb (gI n) p),
    (show ℝ from mfderiv (gI n) 𝓘(ℝ)
      realization.e9.rW p Z) =
      Q * (show ℝ from
        mfderiv (gI n) 𝓘(ℝ) R.e9.rW p Z)
  ajt_eq : ∀ p : R.e9.Point,
    (show ahC n from realization.e9.ajt p) =
      (1 / Q : ℝ) • R.e9.ajt p
  horizontal : ∀ p : R.e9.Point,
    R.e9.Horizontal p ≃L[ℝ] realization.e9.Horizontal p
  zsy : ∀ (p : R.e9.Point) (v : R.e9.Horizontal p),
    (show ahC n from (horizontal p v).val) = v.val
  qml :
    Qj ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n)) R.e9.Horizontal ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := realization.e9.Horizontal) v.proj (horizontal v.proj v.2))
  qmm :
    Qj ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun v : Bundle.TotalSpace (Qa ℝ (Fin n))
          realization.e9.Horizontal ↦
        Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := R.e9.Horizontal) v.proj ((horizontal v.proj).symm v.2))
  clW : ∀ (p : R.e9.Point)
    (Z : Qb (gI n) p),
    realization.e9.aou p Z =
      horizontal p (R.e9.aou p Z)
  ahN : ∀ (p : R.e9.Point) (v w : R.e9.Horizontal p),
    realization.e9.q8.inner p (horizontal p v) (horizontal p w) =
      Q * R.e9.q8.inner p v w
  ag2 : ∀ t : ℝ,
    Diffeomorph (𝓡 n) (𝓡 n) (R.slices t).Point
      (realization.slices (afw Q a t)).Point ∞
  b1d : ∀ (t : ℝ) (x : (R.slices t).Point),
    (ag2 t x).val = x.val
  jGl : ∀ (t : ℝ) (x : (R.slices t).Point)
    (v : Qb (𝓡 n) x),
    (show ahC n from
      ((realization.slices (afw Q a t)).aoE
        (ag2 t x)
        (mfderiv (𝓡 n) (𝓡 n) (ag2 t) x v)).val) =
      (horizontal x.val ((R.slices t).aoE x v)).val
  ijE : ∀ t : ℝ,
    ame (R.slices t).abN
      (realization.slices (afw Q a t)).abN
      (ag2 t) Q
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u v
open PoincareMT.Homothety
namespace PoincareMT.aNR
variable {n : ℕ} {X : Type u} [Qc X]
  {A : apE n X} {R : GeneralizedFlowCarrierConclusion A}
  {Q : ℝ} {hQ : 0 < Q} {a : ℝ}
noncomputable def afud (T : a83)
    (b : A.alS) :
    (T.interval (alD Q hQ a (A.box b).interval)).Point ×
        (A.box b).wA →
      (T.interval (A.box b).interval).Point × (A.box b).wA :=
  fun p ↦ (
    ((bI2 T Q hQ a).diffeomorph (A.box b).interval).symm p.1,
    p.2)
theorem lxa
    {M : Type v} [Qc M]
    [Qg (Qa ℝ (Fin n)) M]
    [Qh (𝓡 n) ∞ M]
    (I : mO) (g : ℝ → RiemannianMetric n M)
    (hg : RiemannianMetric.ahF g I.domain)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ) :
    RiemannianMetric.ahF
      (fun s ↦ ado (g (am6 Q a s)) Q hQ)
      (alD Q hQ a I).domain := by
  unfold RiemannianMetric.ahF at hg ⊢
  let r : ℝ × M → ℝ × M := fun p ↦ (am6 Q a p.1, p.2)
  let f0W : ℝ × M → Bundle.TotalSpace
      (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
    fun p ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((g p.1).inner p.2)
  let edS : ℝ × M → Bundle.TotalSpace
      (Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
    fun p ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
      p.2 ((ado (g (am6 Q a p.1)) Q hQ).inner p.2)
  have hr : Qj ((𝓘(ℝ)).prod (𝓡 n)) ((𝓘(ℝ)).prod (𝓡 n)) ∞ r := by
    have ht : Qj ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ am6 Q a p.1) := by
      change Qj ((𝓘(ℝ)).prod (𝓡 n)) 𝓘(ℝ) ∞
        (fun p : ℝ × M ↦ a + p.1 / Q)
      have lB : Qi ℝ ∞ (fun t : ℝ ↦ a + t / Q) :=
        contDiff_const.add (contDiff_id.div_const Q)
      exact lB.contMDiff.comp contMDiff_fst
    exact ht.prodMk contMDiff_snd
  have hmap : (alD Q hQ a I).domain ×ˢ Set.univ ⊆
      r ⁻¹' (I.domain ×ˢ Set.univ) := by
    intro p hp
    exact ⟨(a4i Q hQ a I p.1).1 hp.1, trivial⟩
  have hcomp : Qd ((𝓘(ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (f0W ∘ r) ((alD Q hQ a I).domain ×ˢ Set.univ) := by
    exact hg.comp hr.contMDiffOn hmap
  intro p hp
  have hold := Bundle.contMDiffWithinAt_totalSpace.mp (hcomp p hp)
  let e := trivializationAt
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) p.2
  have hbase : (fun q : ℝ × M ↦ q.2) ⁻¹' e.baseSet ∈
      𝓝[(alD Q hQ a I).domain ×ˢ Set.univ] p := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (continuousAt_snd.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _)))
  let : ∀ x : M, IsTopologicalAddGroup (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : ∀ x : M, IsTopologicalAddGroup
      (Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : ∀ x : M, ContinuousAdd (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    exact (inferInstance :
      IsTopologicalAddGroup (Qb (𝓡 n) x →L[ℝ] ℝ)).toContinuousAdd
  let : ∀ x : M, ContinuousSMul ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := by
    intro x
    infer_instance
  let : e.IsLinear ℝ := by
    dsimp [e]
    rw [hom_trivializationAt]
    refine ⟨?_⟩
    intro b hb
    exact (Bundle.Pretrivialization.continuousLinearMap.isLinear
      (RingHom.id ℝ)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p.2)
      (trivializationAt (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun x : M ↦ Qb (𝓡 n) x →L[ℝ] ℝ) p.2)).linear b hb
  have jU := (contMDiffWithinAt_const (I := (𝓘(ℝ)).prod (𝓡 n))
      (I' := 𝓘(ℝ)) (n := ∞) (x := p) (c := Q)).smul hold.2
  change ContMDiffWithinAt ((𝓘(ℝ)).prod (𝓡 n))
    ((𝓡 n).prod 𝓘(ℝ,
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
    edS ((alD Q hQ a I).domain ×ˢ Set.univ) p
  refine Bundle.contMDiffWithinAt_totalSpace.mpr ⟨?_, ?_⟩
  · exact contMDiffWithinAt_snd
  · refine jU.congr_of_eventuallyEq ?_ ?_
    · apply Filter.eventually_of_mem
      · exact hbase
      · intro q hq
        change q.2 ∈ e.baseSet at hq
        change (e (edS q)).2 = Q • (e (f0W (r q))).2
        apply (e.linear ℝ hq).2
    · change (e (edS p)).2 = Q • (e (f0W (r p))).2
      apply (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' p.2)).2
noncomputable def f2t
    {C : Type v} [Qc C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (E : auf R.e9
      (R.oZ.interval K) C) :
    auf
      (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a K)) C := by
  let P := bI2 R.oZ Q hQ a
  let F := P.diffeomorph K
  let d := F.symm.prodCongr (Diffeomorph.refl (𝓡 n) C ∞)
  have qmy : Qj (gI n) (gI n) ∞ d :=
    d.contMDiff
  refine {
    adn := ?_
    tol9 := fun p ↦ E.tol9 (d p)
    embedding := E.embedding.comp d.toHomeomorph.isEmbedding
    asE := ?_
    bAu := ?_
    bqJ := ?_
    smooth := E.smooth.comp qmy
    b09 := ?_ }
  · exact cRX Q hQ a K A.interval E.adn
  · intro p
    change afw Q a (R.e9.rW (E.tol9 (d p))) = p.1.val
    rw [E.asE]
    change afw Q a
      (((P.diffeomorph K).symm p.1 : _).val) = p.1.val
    rw [P.inverse_eq]
    exact cgv Q hQ a p.1.val
  · intro x
    exact (E.bAu x).comp F.symm.contMDiff
  · intro t x
    change mfderiv (𝓡∂ 1) (gI n)
      ((fun s : (R.oZ.interval K).Point ↦ E.tol9 (s, x)) ∘ F.symm) t
      ((R.oZ.interval (alD Q hQ a K)).apD t) = _
    rw [mfderiv_comp t ((E.bAu x).mdifferentiable (by simp) _)
      (F.symm.mdifferentiable (by simp) _)]
    change mfderiv (𝓡∂ 1) (gI n)
      (fun s : (R.oZ.interval K).Point ↦ E.tol9 (s, x)) (F.symm t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) F.symm t
        ((R.oZ.interval (alD Q hQ a K)).apD t)) = _
    rw [P.ijG, map_smul, E.bqJ]
    rfl
  · intro p u v huv
    have hcomp := mfderiv_comp p
      (E.smooth.mdifferentiable (by simp) _) (qmy.mdifferentiable (by simp) _)
    have hdv : mfderiv (gI n) (gI n) d p u =
        mfderiv (gI n) (gI n) d p v := by
      apply E.b09 (d p)
      have huv' := huv
      change (mfderiv (gI n) (gI n)
        (E.tol9 ∘ d) p) u =
        (mfderiv (gI n) (gI n)
          (E.tol9 ∘ d) p) v at huv'
      rw [hcomp] at huv'
      exact huv'
    exact (d.mfderivToContinuousLinearEquiv (by simp) p).injective hdv
noncomputable def zsT (b : A.alS) :
    auf
      (aLp R.e9 Q hQ a)
      (R.oZ.interval (alD Q hQ a (A.box b).interval))
      (A.box b).wA :=
  f2t (R := R) (Q := Q) (hQ := hQ) (a := a)
    (A.box b).interval (R.cga b)
noncomputable def j4X
    {C : Type v} [Qc C]
    [Qg (Qa ℝ (Fin n)) C] [Qh (𝓡 n) ∞ C]
    (K : mO)
    (E : auf R.e9
      (R.oZ.interval K) C)
    (G : aPa E) :
    aPa (f2t (R := R) (Q := Q) (hQ := hQ)
      (a := a) K E) := by
  let P := bI2 R.oZ Q hQ a
  let g : ℝ → RiemannianMetric n C :=
    fun s ↦ ado (G.metric (am6 Q a s)) Q hQ
  refine {
    metric := g
    smooth := ?_
    abS := ?_
    abS_eq := ?_
    ahN := ?_ }
  · exact lxa K G.metric G.smooth Q hQ a
  · intro t x
    exact (G.abS ((P.diffeomorph K).symm t) x).trans
      (aB1 R.e9 Q hQ a
        (E.tol9 ((P.diffeomorph K).symm t, x)))
  · intro t x v
    change (show ahC n from
      ((G.abS ((P.diffeomorph K).symm t) x).trans
        (aB1 R.e9 Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x))) v).val) =
      mfderiv (𝓡 n) (gI n)
        (fun y : C ↦ E.tol9 ((P.diffeomorph K).symm t, y)) x v
    change (show ahC n from
      (aB1 R.e9 Q hQ a
        (E.tol9 ((P.diffeomorph K).symm t, x))
        ((G.abS ((P.diffeomorph K).symm t) x) v)).val) = _
    rw [ijz]
    exact G.abS_eq ((P.diffeomorph K).symm t) x v
  · intro t x v w
    change (ado (G.metric (am6 Q a (t : ℝ))) Q hQ).inner
        x v w =
      (aLp R.e9 Q hQ a).q8.inner
        (E.tol9 ((P.diffeomorph K).symm t, x))
        (aB1 R.e9 Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x))
          ((G.abS ((P.diffeomorph K).symm t) x) v))
        (aB1 R.e9 Q hQ a
          (E.tol9 ((P.diffeomorph K).symm t, x))
          ((G.abS ((P.diffeomorph K).symm t) x) w))
    rw [bHZ, dCC]
    exact congrArg (Q * ·) (G.ahN ((P.diffeomorph K).symm t) x v w)
noncomputable def qmz
    (L : cCK (cik A Q hQ a).atlas) :
    cCK A := by
  let bs3 : 0 < (1 / Q : ℝ) := one_div_pos.mpr hQ
  refine {
    slice := fun t ↦ {
      carrier := (L.slice (afw Q a t)).carrier
      topologicalSpace := (L.slice (afw Q a t)).topologicalSpace
      chartedSpace := (L.slice (afw Q a t)).chartedSpace
      isManifold := (L.slice (afw Q a t)).isManifold
      measurableSpace := (L.slice (afw Q a t)).measurableSpace
      borelSpace := (L.slice (afw Q a t)).borelSpace
      metric := ado (L.slice (afw Q a t)).metric (1 / Q) bs3
      tol9 := (L.slice (afw Q a t)).tol9
      embedding := (L.slice (afw Q a t)).embedding
      asE := ?_
      range_eq := ?_ }
    bUe := fun b t ht x ↦
      L.bUe b (afw Q a t)
        ((cmD Q hQ a (A.box b).interval t).2 ht) x
    gKD := ?_
    iBN := ?_
    ahN := ?_ }
  · intro x
    have h := (L.slice (afw Q a t)).asE x
    change A.time ((L.slice (afw Q a t)).tol9 x) = t
    have htime : (cik A Q hQ a).atlas.time
        ((L.slice (afw Q a t)).tol9 x) = afw Q a t := h
    change afw Q a
        (A.time ((L.slice (afw Q a t)).tol9 x)) = _ at htime
    have aI4 := congrArg (am6 Q a) htime
    simpa only [caW Q hQ a] using aI4
  · ext p
    constructor
    · intro hp
      rcases hp with ⟨x, rfl⟩
      have htime := (L.slice (afw Q a t)).asE x
      change A.time ((L.slice (afw Q a t)).tol9 x) = t
      change afw Q a
          (A.time ((L.slice (afw Q a t)).tol9 x)) =
        afw Q a t at htime
      have aI4 := congrArg (am6 Q a) htime
      simpa only [caW Q hQ a] using aI4
    · intro hp
      have hp' : (cik A Q hQ a).atlas.time p = afw Q a t := by
        change afw Q a (A.time p) = _
        rw [hp]
      have hmem : p ∈ Set.range (L.slice (afw Q a t)).tol9 := by
        rw [(L.slice (afw Q a t)).range_eq]
        exact hp'
      exact hmem
  · intro b t ht
    exact L.gKD b (afw Q a t)
      ((cmD Q hQ a (A.box b).interval t).2 ht)
  · intro b t ht x
    have h := L.iBN b (afw Q a t)
      ((cmD Q hQ a (A.box b).interval t).2 ht) x
    change (L.slice (afw Q a t)).tol9
        (L.bUe b (afw Q a t) _ x) = (A.box b).tol9 (⟨t, ht⟩, x)
    rw [h]
    exact (cik A Q hQ a).qmq b ⟨t, ht⟩ x
  · intro b t ht x v w
    have h := L.ahN b (afw Q a t)
      ((cmD Q hQ a (A.box b).interval t).2 ht) x v w
    change (ado (L.slice (afw Q a t)).metric (1 / Q) bs3).inner
        _ _ _ = _
    rw [bHZ, h]
    change (1 / Q : ℝ) *
        (((cik A Q hQ a).atlas.box
          (cast (cik A Q hQ a).eX1.symm b)).metric
          (afw Q a t, (x : Qa ℝ (Fin n))) v w) = _
    rw [(cik A Q hQ a).ahN]
    field_simp [hQ.ne']
    rw [caW Q hQ a]
theorem zsU
    (L : cCK (cik A Q hQ a).atlas) (t : ℝ) :
    Nonempty (fo5
      (aLp R.e9 Q hQ a) (afw Q a t)
      (bMf R.e9 R.slices Q hQ a (afw Q a t))
      (L.slice (afw Q a t))) := by
  cases (cik A Q hQ a).asE
  obtain ⟨I⟩ := R.jZc (qmz (A := A) (Q := Q) (hQ := hQ) (a := a) L) t
  dsimp [qmz] at I
  let g := dCB R.e9 R.slices Q hQ a t
  let f := I.identification
  refine ⟨{
    identification := f.trans g
    b5T := ?_
    iBO := ?_
    ahN := ?_
    measurable := ?_ }⟩
  · intro x
    change (g (f x)).val = (L.slice (afw Q a t)).tol9 x
    rw [gAw]
    exact I.b5T x
  · intro x v
    change (show ahC n from
      ((bMf R.e9 R.slices Q hQ a (afw Q a t)).aoE
        (g (f x)) (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x v)).val) = _
    rw [mfderiv_comp x (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
    exact (ijy R.e9 R.slices Q hQ a t
      (f x) (mfderiv (𝓡 n) (𝓡 n) f x v)).trans (I.iBO x v)
  · intro x v w
    change (bMf R.e9 R.slices Q hQ a
      (afw Q a t)).abN.inner
        (g (f x)) (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x v)
        (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x w) = _
    rw [mfderiv_comp x (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
    have hg := gAv R.e9 R.slices Q hQ a t
      (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
    calc
      _ = Q * (R.slices t).abN.inner (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := hg
      _ = Q * (ado (L.slice (afw Q a t)).metric
          (1 / Q) (one_div_pos.mpr hQ)).inner x v w := congrArg (Q * ·) (I.ahN x v w)
      _ = (L.slice (afw Q a t)).metric.inner x v w := by
        rw [bHZ]
        field_simp [hQ.ne']
  · constructor
    · exact g.continuous.measurable.comp I.measurable.1
    · exact I.measurable.2.comp g.symm.continuous.measurable
noncomputable def zsL
    (hc : dGw
      (aLp R.e9 Q hQ a) R.oZ)
    (hcc : dGw.{u, 0}
      (aLp R.e9 Q hQ a) R.oZ) :
    GeneralizedFlowCarrierConclusion (cik A Q hQ a).atlas := by
  cases (cik A Q hQ a).eX1
  let S := aLp R.e9 Q hQ a
  let D : ∀ t : ℝ, aFQ S t :=
    bMf R.e9 R.slices Q hQ a
  let P := bI2 R.oZ Q hQ a
  refine {
    oZ := R.oZ
    e9 := S
    slices := D
    cga := fun b ↦ zsT (R := R) (Q := Q) (hQ := hQ) (a := a) b
    ic6 := ?_
    ic5 := ?_
    dnp := fun b ↦ j4X (R := R) (Q := Q) (hQ := hQ) (a := a)
      (A.box b).interval (R.cga b) (R.dnp b)
    jZf := ?_
    dV4 := ?_
    mnH := ?_
    j4w := ?_
    mnI := ?_
    jZc := ?_
    mnJ := ?_
    compatible := hc
    fNs := hcc }
  · intro b p
    change (R.cga b).tol9
        (((P.diffeomorph (A.box b).interval).symm p.1), p.2) =
      (A.box b).tol9 ((dns Q hQ a (A.box b).interval).symm p.1, p.2)
    rw [R.ic6]
    have htime : (P.diffeomorph (A.box b).interval).symm p.1 =
        (dns Q hQ a (A.box b).interval).symm p.1 := by
      apply Subtype.ext
      rw [P.inverse_eq]
      rfl
    rw [htime]
  · intro b p
    change IsLocalDiffeomorphAt (gI n) (gI n) ∞
      ((R.cga b).tol9 ∘
        ((P.diffeomorph (A.box b).interval).symm.prodCongr
          (Diffeomorph.refl (𝓡 n) (A.box b).wA ∞))) p
    have hd := ((P.diffeomorph (A.box b).interval).symm.prodCongr
      (Diffeomorph.refl (𝓡 n) (A.box b).wA ∞)).isLocalDiffeomorph p
    exact IsLocalDiffeomorphAt.comp
      (hf := hd) (hg := R.ic5 b _)
  · intro b t x v w
    change (ado ((R.dnp b).metric (am6 Q a (t : ℝ))) Q hQ).inner
        x v w = ((cik A Q hQ a).atlas.box b).metric (t, x) v w
    rw [bHZ]
    exact congrArg (Q * ·) (R.jZf b
      ((P.diffeomorph (A.box b).interval).symm t) x v w)
  · intro b t ht x
    let t₀ : ℝ := am6 Q a t
    let ht₀ : t₀ ∈ (A.box b).interval.domain :=
      (a4i Q hQ a (A.box b).interval t).1 ht
    exact dGC R.e9 R.slices Q hQ a t
      (R.dV4 b t₀ ht₀ x)
  · intro b t ht x
    let t₀ : ℝ := am6 Q a t
    let ht₀ : t₀ ∈ (A.box b).interval.domain :=
      (a4i Q hQ a (A.box b).interval t).1 ht
    have sO := qmv R.e9 R.slices Q hQ a t
      (R.dV4 b t₀ ht₀ x)
    have agg := R.mnH b t₀ ht₀ x
    change (dGC R.e9 R.slices Q hQ a t
      (R.dV4 b t₀ ht₀ x)).val =
      (A.box b).tol9
        ((dns Q hQ a (A.box b).interval).symm ⟨t, ht⟩, x)
    rw [sO, agg]
    congr 2
  · intro b t ht
    let t₀ : ℝ := am6 Q a t
    let ht₀ : t₀ ∈ (A.box b).interval.domain :=
      (a4i Q hQ a (A.box b).interval t).1 ht
    intro p
    let f := R.dV4 b t₀ ht₀
    let g := dGC R.e9 R.slices Q hQ a t
    have hg := g.isLocalDiffeomorph (f p)
    exact IsLocalDiffeomorphAt.comp
      (hf := R.j4w b t₀ ht₀ p) (hg := hg)
  · intro b t ht x v w
    let t₀ : ℝ := am6 Q a t
    let ht₀ : t₀ ∈ (A.box b).interval.domain :=
      (a4i Q hQ a (A.box b).interval t).1 ht
    let f := R.dV4 b t₀ ht₀
    let g := dGC R.e9 R.slices Q hQ a t
    change (bMf R.e9 R.slices Q hQ a t).abN.inner
      (g (f x)) (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x v)
      (mfderiv (𝓡 n) (𝓡 n) (g ∘ f) x w) = _
    rw [mfderiv_comp x (g.mdifferentiable (by simp) _)
      ((R.j4w b t₀ ht₀ x).mdifferentiableAt (by simp))]
    have hg := qmx R.e9 R.slices Q hQ a t
      (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
    exact hg.trans (congrArg (Q * ·) (R.mnI b t₀ ht₀ x v w))
  · intro L t
    dsimp [S, D]
    have htime : afw Q a (am6 Q a t) = t :=
      cgv Q hQ a t
    have h := zsU (R := R) (Q := Q) (hQ := hQ) (a := a) L
      (am6 Q a t)
    rw [htime] at h
    exact h
  · intro U O hO hU p hp
    dsimp [S] at hU
    let : Qg (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin n)))
        R.e9.Point := R.e9.chartedSpace
    let : Qh (gI n) ∞ R.e9.Point := R.e9.isManifold
    let V : ∀ q : R.e9.Point, R.e9.Horizontal q := fun q ↦
      (aB1 R.e9 Q hQ a q).symm (U q)
    have hV : Qd (gI n)
        ((gI n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun q : R.e9.Point ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
          (E := R.e9.Horizontal) q (V q)) O :=
      (qmt R.e9 Q hQ a).comp_contMDiffOn hU
    have a3X := R.mnJ V O hO hV p hp
    change mfderiv (gI n) 𝓘(ℝ)
      (fun q : R.e9.Point ↦ afw Q a (R.e9.rW q)) p
      (VectorField.mlieBracket (gI n)
        ((1 / Q : ℝ) • R.e9.ajt) (fun q ↦ (V q).val) p) = 0
    have lB := fQC R.e9 Q a p
      (VectorField.mlieBracket (gI n)
        ((1 / Q : ℝ) • R.e9.ajt) (fun q ↦ (V q).val) p)
    calc
      _ = Q * (show ℝ from mfderiv (gI n) 𝓘(ℝ)
          R.e9.rW p
          (VectorField.mlieBracket (gI n)
            ((1 / Q : ℝ) • R.e9.ajt) (fun q ↦ (V q).val) p)) := lB
      _ = Q * ((1 / Q) *
          (show ℝ from mfderiv (gI n) 𝓘(ℝ)
            R.e9.rW p
            (VectorField.mlieBracket (gI n) R.e9.ajt
              (fun q ↦ (V q).val) p))) := by
        rw [VectorField.mlieBracket_const_smul_left
          (R.e9.b1a.mdifferentiable (by simp) p), map_smul]
        simp only [smul_eq_mul]
      _ = 0 := by
        have zsV :
            (show ℝ from mfderiv (gI n) 𝓘(ℝ)
              R.e9.rW p
              (VectorField.mlieBracket (gI n) R.e9.ajt
                (fun q ↦ (V q).val) p)) = 0 := a3X
        rw [zsV]
        field_simp [hQ.ne']
end PoincareMT.aNR
end
section
universe w
open Set Topology CategoryTheory
open scoped unitInterval Simplicial
namespace Poincare.Topology
theorem kAy
    (X : TopCat.{w}) (x : X) (N : ℕ)
    (H : ∀ (k : ℕ) (_hk : k ≤ N) (s : (TopCat.toSSet.obj X) _⦋k⦌),
      (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x))
    (dv6 : ∀ (k : ℕ) (hk : k + 1 ≤ N)
      (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) (i : Fin (k + 2))
      (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
      H (k + 1) hk s (t, stdSimplex.map i.succAbove z) =
        H k (Nat.le_trans (Nat.le_succ k) hk) ((TopCat.toSSet.obj X).δ i s) (t, z))
    (s : (TopCat.toSSet.obj X) _⦋N + 1⦌) :
    ∃ hb : C(unitInterval × {y : stdSimplex ℝ (Fin (N + 2)) // ∃ i, y i = 0}, X),
      (∀ y, hb (0, y) = X.toSSetObjEquiv _ s y.val) ∧
      (∀ y, hb (1, y) = x) ∧
      ∀ (i : Fin (N + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (N + 1)))
        (y : {y : stdSimplex ℝ (Fin (N + 2)) // ∃ i, y i = 0}),
        y.val = stdSimplex.map i.succAbove z →
          hb (t, y) = H N (Nat.le_refl N) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
  let h (i : Fin (N + 2)) : C(unitInterval × stdSimplex ℝ (Fin (N + 1)), X) :=
    (H N (Nat.le_refl N) ((TopCat.toSSet.obj X).δ i s)).toContinuousMap
  have lV : ∀ i j z w t,
      stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove w →
        h i (t, z) = h j (t, w) := by
    cases N with
    | zero => exact adTa h
    | succ n =>
      apply r5L n h
      intro i j t z
      change H (n + 1) _ ((TopCat.toSSet.obj X).δ i s)
          (t, stdSimplex.map j.succAbove z) =
        H (n + 1) _ ((TopCat.toSSet.obj X).δ (i.succAbove j) s)
          (t, stdSimplex.map (j.predAbove i).succAbove z)
      rw [dv6 n (Nat.le_refl _), dv6 n (Nat.le_refl _), r5M]
  obtain ⟨q, hq, aRd⟩ := r5N N
  obtain ⟨hb, htrace, _⟩ :=
    r5O N q hq aRd h lV
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨⟨i, z⟩, rfl⟩ := hq.surjective y
    rw [htrace]
    change H N _ ((TopCat.toSSet.obj X).δ i s) (0, z) =
      X.toSSetObjEquiv _ s (q ⟨i, z⟩).val
    rw [ContinuousMap.Homotopy.apply_zero, TopCat.toSSetObjEquiv_δ_apply, aRd]
  · intro y
    obtain ⟨⟨i, z⟩, rfl⟩ := hq.surjective y
    exact (htrace 1 i z).trans ((H N _ ((TopCat.toSSet.obj X).δ i s)).apply_one z)
  · intro i t z y hy
    have hyq : y = q ⟨i, z⟩ := Subtype.ext (hy.trans (aRd i z).symm)
    subst y
    exact htrace t i z
theorem r5P
    (X : TopCat.{w}) [Qx X] (x : X) (N : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ N → Subsingleton (HomotopyGroup.Pi k X x)) :
    ∃ H : ∀ (k : ℕ) (_hk : k ≤ N) (s : (TopCat.toSSet.obj X) _⦋k⦌),
      (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x),
      ∀ (k : ℕ) (hk : k + 1 ≤ N)
        (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) (i : Fin (k + 2))
        (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        H (k + 1) hk s (t, stdSimplex.map i.succAbove z) =
          H k (Nat.le_trans (Nat.le_succ k) hk) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
  classical
  induction N with
  | zero =>
    have H0 (s : (TopCat.toSSet.obj X) _⦋0⦌) :
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x) := by
      let z0 : stdSimplex ℝ (Fin 1) := default
      let p := PathConnectedSpace.somePath (X.toSSetObjEquiv _ s z0) x
      exact {
        toFun := fun u => p u.1
        continuous_toFun := p.continuous.comp continuous_fst
        map_zero_left := fun z => p.source.trans
          (congrArg (X.toSSetObjEquiv _ s) (Subsingleton.elim z0 z))
        map_one_left := fun _ => p.target
      }
    refine ⟨?_, ?_⟩
    · intro k hk s
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact H0 s
    · intro k hk
      exact (Nat.not_succ_le_zero k hk).elim
  | succ N ih =>
    obtain ⟨H, dv6⟩ := ih (fun k hk hkN => hpi k hk (Nat.le_trans hkN (Nat.le_succ N)))
    have hext (s : (TopCat.toSSet.obj X) _⦋N + 1⦌) :
        ∃ G : (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x),
          ∀ (i : Fin (N + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (N + 1))),
            G (t, stdSimplex.map i.succAbove z) =
              H N (Nat.le_refl N) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
      obtain ⟨hb, hb0, hb1, hbf⟩ :=
        kAy X x N H dv6 s
      obtain ⟨G, hG⟩ := r5Q N x
        (hpi (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) (Nat.le_refl _))
        (X.toSSetObjEquiv _ s) hb hb0 hb1
      refine ⟨G, fun i t z => ?_⟩
      have hz : stdSimplex.map i.succAbove z i = 0 := by
        have hz' : stdSimplex.map i.succAbove z ∈
            range (stdSimplex.map (S := ℝ) i.succAbove) := mem_range_self z
        rw [fAx] at hz'
        exact hz'
      let y : {y : stdSimplex ℝ (Fin (N + 2)) // ∃ i, y i = 0} :=
        ⟨stdSimplex.map i.succAbove z, i, hz⟩
      exact (hG t y).trans (hbf i t z y rfl)
    choose G hG using hext
    let K (k : ℕ) (hk : k ≤ N + 1) (s : (TopCat.toSSet.obj X) _⦋k⦌) :
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x) :=
      if hkN : k ≤ N then H k hkN s else by
        have heq : k = N + 1 := by omega
        subst k
        exact G s
    refine ⟨K, ?_⟩
    intro k hk s i t z
    by_cases hkN : k + 1 ≤ N
    · have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hkN
      simpa only [K, dif_pos hkN, dif_pos hk'] using dv6 k hkN s i t z
    · have hk' : k = N := by omega
      subst k
      simpa only [K, dif_neg (Nat.not_succ_le_self N), dif_pos (Nat.le_refl N)] using hG s i t z
theorem adSX
    (X : TopCat.{w}) [Qx X] (x : X) (n : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ n → Subsingleton (HomotopyGroup.Pi k X x)) :
    ∃ (K : ∀ (k : ℕ) (_hk : k ≤ n) (s : (TopCat.toSSet.obj X) _⦋k⦌),
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x))
      (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
      (H : ∀ s, (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ (r s))),
      (∀ (k : ℕ) (hk : k + 1 ≤ n)
        (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) (i : Fin (k + 2))
        (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        K (k + 1) hk s (t, stdSimplex.map i.succAbove z) =
          K k (Nat.le_trans (Nat.le_succ k) hk) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
      (∀ s (i : Fin (n + 2)),
        (TopCat.toSSet.obj X).δ i (r s) = aPm X n x) ∧
      ∀ s (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
        H s (t, stdSimplex.map i.succAbove z) =
          K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
  classical
  obtain ⟨K, dv6⟩ := r5P X x n hpi
  have hext (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
      ∃ (r : (TopCat.toSSet.obj X) _⦋n + 1⦌)
        (H : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r)),
        (∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i r = aPm X n x) ∧
        ∀ (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
          H (t, stdSimplex.map i.succAbove z) =
            K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
    obtain ⟨hb, hb0, _hb1, hbf⟩ :=
      kAy X x n K dv6 s
    obtain ⟨F, hF0, hFB⟩ :=
      nyn (n + 1) (X.toSSetObjEquiv _ s) hb hb0
    let f1 : C(stdSimplex ℝ (Fin (n + 2)), X) :=
      ⟨fun z => F (1, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let r : (TopCat.toSSet.obj X) _⦋n + 1⦌ :=
      (X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌)).symm f1
    have hr : X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌) r = f1 :=
      (X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌)).apply_symm_apply f1
    let H : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r) := {
      toContinuousMap := F
      map_zero_left := hF0
      map_one_left := fun z => (DFunLike.congr_fun hr z).symm
    }
    have htrace (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))) :
        H (t, stdSimplex.map i.succAbove z) =
          K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
      have hz : stdSimplex.map i.succAbove z i = 0 := by
        have hz' : stdSimplex.map i.succAbove z ∈
            range (stdSimplex.map (S := ℝ) i.succAbove) := mem_range_self z
        rw [fAx] at hz'
        exact hz'
      let y : {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0} :=
        ⟨stdSimplex.map i.succAbove z, i, hz⟩
      exact (hFB t y).trans (hbf i t z y rfl)
    refine ⟨r, H, ?_, htrace⟩
    intro i
    apply (X.toSSetObjEquiv _).injective
    ext z
    simp only [TopCat.toSSetObjEquiv_δ_apply, aPm,
      Equiv.apply_symm_apply, ContinuousMap.const_apply]
    exact (H.apply_one (stdSimplex.map i.succAbove z)).symm.trans
      ((htrace i 1 z).trans ((K n _ ((TopCat.toSSet.obj X).δ i s)).apply_one z))
  choose r H hr htrace using hext
  exact ⟨K, r, H, dv6, hr, htrace⟩
theorem adTb
    (X : TopCat.{w}) [Qx X] (x : X) (N : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ N → Subsingleton (HomotopyGroup.Pi k X x)) :
    ∃ H : ∀ (k : ℕ) (_hk : k ≤ N) (s : (TopCat.toSSet.obj X) _⦋k⦌),
      (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x),
      (∀ (k : ℕ) (hk : k + 1 ≤ N)
        (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) (i : Fin (k + 2))
        (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        H (k + 1) hk s (t, stdSimplex.map i.succAbove z) =
          H k (Nat.le_trans (Nat.le_succ k) hk) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
      ∀ (k : ℕ) (hk : k ≤ N) (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        H k hk (aPm X k x) (t, z) = x := by
  classical
  induction N with
  | zero =>
    obtain ⟨H, _hcoh⟩ := r5P X x 0 hpi
    have hzero (s : (TopCat.toSSet.obj X) _⦋0⦌) :
        ∃ G : (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x),
          s = aPm X 0 x →
            ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin 1)), G (t, z) = x := by
      by_cases hs : s = aPm X 0 x
      · subst s
        let G : (X.toSSetObjEquiv _ (aPm X 0 x)).Homotopy
            (ContinuousMap.const _ x) :=
          (ContinuousMap.Homotopy.refl (ContinuousMap.const _ x)).cast
            (by simp only [aPm, Equiv.apply_symm_apply]) rfl
        exact ⟨G, fun _ _ _ => rfl⟩
      · exact ⟨H 0 (Nat.le_refl 0) s, fun hs' => (hs hs').elim⟩
    choose H0 hH0 using hzero
    let K (k : ℕ) (hk : k ≤ 0) (s : (TopCat.toSSet.obj X) _⦋k⦌) :
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x) := by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact H0 s
    refine ⟨K, ?_, ?_⟩
    · intro k hk
      exact (Nat.not_succ_le_zero k hk).elim
    · intro k hk t z
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact hH0 (aPm X 0 x) rfl t z
  | succ N ih =>
    obtain ⟨H, dv6, hconst⟩ :=
      ih (fun k hk hkN => hpi k hk (Nat.le_trans hkN (Nat.le_succ N)))
    have hext (s : (TopCat.toSSet.obj X) _⦋N + 1⦌) :
        ∃ G : (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x),
          (∀ (i : Fin (N + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (N + 1))),
            G (t, stdSimplex.map i.succAbove z) =
              H N (Nat.le_refl N) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
          (s = aPm X (N + 1) x →
            ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin (N + 2))), G (t, z) = x) := by
      by_cases hs : s = aPm X (N + 1) x
      · subst s
        let G : (X.toSSetObjEquiv _ (aPm X (N + 1) x)).Homotopy
            (ContinuousMap.const _ x) :=
          (ContinuousMap.Homotopy.refl (ContinuousMap.const _ x)).cast
            (by simp only [aPm, Equiv.apply_symm_apply]) rfl
        refine ⟨G, ?_, fun _ _ _ => rfl⟩
        intro i t z
        change x = H N _ ((TopCat.toSSet.obj X).δ i
          (aPm X (N + 1) x)) (t, z)
        rw [g2T, hconst]
      · obtain ⟨hb, hb0, hb1, hbf⟩ :=
          kAy X x N H dv6 s
        obtain ⟨G, hG⟩ := r5Q N x
          (hpi (N + 1) (Nat.succ_le_succ (Nat.zero_le N)) (Nat.le_refl _))
          (X.toSSetObjEquiv _ s) hb hb0 hb1
        refine ⟨G, ?_, fun hs' => (hs hs').elim⟩
        intro i t z
        have hz : stdSimplex.map i.succAbove z i = 0 := by
          have hz' : stdSimplex.map i.succAbove z ∈
              range (stdSimplex.map (S := ℝ) i.succAbove) := mem_range_self z
          rw [fAx] at hz'
          exact hz'
        let y : {y : stdSimplex ℝ (Fin (N + 2)) // ∃ i, y i = 0} :=
          ⟨stdSimplex.map i.succAbove z, i, hz⟩
        exact (hG t y).trans (hbf i t z y rfl)
    choose G hG lhO using hext
    let K (k : ℕ) (hk : k ≤ N + 1) (s : (TopCat.toSSet.obj X) _⦋k⦌) :
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x) :=
      if hkN : k ≤ N then H k hkN s else by
        have heq : k = N + 1 := by omega
        subst k
        exact G s
    refine ⟨K, ?_, ?_⟩
    · intro k hk s i t z
      by_cases hkN : k + 1 ≤ N
      · have hk' : k ≤ N := Nat.le_trans (Nat.le_succ k) hkN
        simpa only [K, dif_pos hkN, dif_pos hk'] using dv6 k hkN s i t z
      · have hk' : k = N := by omega
        subst k
        simpa only [K, dif_neg (Nat.not_succ_le_self N), dif_pos (Nat.le_refl N)] using
          hG s i t z
    · intro k hk t z
      by_cases hkN : k ≤ N
      · simpa only [K, dif_pos hkN] using hconst k hkN t z
      · have hk' : k = N + 1 := by omega
        subst k
        simpa only [K, dif_neg (Nat.not_succ_le_self N)] using
          lhO (aPm X (N + 1) x) rfl t z
theorem adSO
    (X : TopCat.{w}) [Qx X] (x : X) (n : ℕ)
    (hpi : ∀ (k : ℕ), 1 ≤ k → k ≤ n → Subsingleton (HomotopyGroup.Pi k X x)) :
    ∃ (K : ∀ (k : ℕ) (_hk : k ≤ n) (s : (TopCat.toSSet.obj X) _⦋k⦌),
        (X.toSSetObjEquiv _ s).Homotopy (ContinuousMap.const _ x))
      (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
      (H : ∀ s, (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ (r s))),
      (∀ (k : ℕ) (hk : k + 1 ≤ n)
        (s : (TopCat.toSSet.obj X) _⦋k + 1⦌) (i : Fin (k + 2))
        (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        K (k + 1) hk s (t, stdSimplex.map i.succAbove z) =
          K k (Nat.le_trans (Nat.le_succ k) hk) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
      (∀ (k : ℕ) (hk : k ≤ n) (t : unitInterval) (z : stdSimplex ℝ (Fin (k + 1))),
        K k hk (aPm X k x) (t, z) = x) ∧
      (∀ s (i : Fin (n + 2)),
        (TopCat.toSSet.obj X).δ i (r s) = aPm X n x) ∧
      (∀ s (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
        H s (t, stdSimplex.map i.succAbove z) =
          K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
      ∀ s, (∀ i : Fin (n + 2),
        (TopCat.toSSet.obj X).δ i s = aPm X n x) →
          r s = s ∧ ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 2))),
            H s (t, z) = X.toSSetObjEquiv _ s z := by
  classical
  obtain ⟨K, dv6, hconst⟩ :=
    adTb X x n hpi
  have hext (s : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
      ∃ (r : (TopCat.toSSet.obj X) _⦋n + 1⦌)
        (H : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r)),
        (∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i r = aPm X n x) ∧
        (∀ (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
          H (t, stdSimplex.map i.succAbove z) =
            K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z)) ∧
        ((∀ i : Fin (n + 2), (TopCat.toSSet.obj X).δ i s = aPm X n x) →
          r = s ∧ ∀ (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 2))),
            H (t, z) = X.toSSetObjEquiv _ s z) := by
    by_cases hs : ∀ i : Fin (n + 2),
        (TopCat.toSSet.obj X).δ i s = aPm X n x
    · refine ⟨s, ContinuousMap.Homotopy.refl (X.toSSetObjEquiv _ s), hs, ?_,
        fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
      intro i t z
      change X.toSSetObjEquiv _ s (stdSimplex.map i.succAbove z) =
        K n _ ((TopCat.toSSet.obj X).δ i s) (t, z)
      rw [hs, hconst]
      have h := congrArg (fun u => X.toSSetObjEquiv (Opposite.op ⦋n⦌) u z) (hs i)
      simpa only [TopCat.toSSetObjEquiv_δ_apply, aPm,
        Equiv.apply_symm_apply, ContinuousMap.const_apply] using h
    · obtain ⟨hb, hb0, _hb1, hbf⟩ :=
        kAy X x n K dv6 s
      obtain ⟨F, hF0, hFB⟩ :=
        nyn (n + 1) (X.toSSetObjEquiv _ s) hb hb0
      let f1 : C(stdSimplex ℝ (Fin (n + 2)), X) :=
        ⟨fun z => F (1, z), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      let r : (TopCat.toSSet.obj X) _⦋n + 1⦌ :=
        (X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌)).symm f1
      have hr : X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌) r = f1 :=
        (X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌)).apply_symm_apply f1
      let H : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r) := {
        toContinuousMap := F
        map_zero_left := hF0
        map_one_left := fun z => (DFunLike.congr_fun hr z).symm
      }
      have htrace (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))) :
          H (t, stdSimplex.map i.succAbove z) =
            K n (Nat.le_refl n) ((TopCat.toSSet.obj X).δ i s) (t, z) := by
        have hz : stdSimplex.map i.succAbove z i = 0 := by
          have hz' : stdSimplex.map i.succAbove z ∈
              range (stdSimplex.map (S := ℝ) i.succAbove) := mem_range_self z
          rw [fAx] at hz'
          exact hz'
        let y : {y : stdSimplex ℝ (Fin (n + 2)) // ∃ i, y i = 0} :=
          ⟨stdSimplex.map i.succAbove z, i, hz⟩
        exact (hFB t y).trans (hbf i t z y rfl)
      refine ⟨r, H, ?_, htrace, fun hs' => (hs hs').elim⟩
      intro i
      apply (X.toSSetObjEquiv _).injective
      ext z
      simp only [TopCat.toSSetObjEquiv_δ_apply, aPm,
        Equiv.apply_symm_apply, ContinuousMap.const_apply]
      exact (H.apply_one (stdSimplex.map i.succAbove z)).symm.trans
        ((htrace i 1 z).trans ((K n _ ((TopCat.toSSet.obj X).δ i s)).apply_one z))
  choose r H hr htrace hfix using hext
  exact ⟨K, r, H, dv6, hconst, hr, htrace, hfix⟩
theorem adSR
    (X : TopCat.{w}) (n : ℕ)
    (r : (TopCat.toSSet.obj X) _⦋n + 1⦌ → (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (H : ∀ s, (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ (r s)))
    (K : (TopCat.toSSet.obj X) _⦋n⦌ → C(unitInterval × stdSimplex ℝ (Fin (n + 1)), X))
    (htrace : ∀ s (i : Fin (n + 2)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 1))),
      H s (t, stdSimplex.map i.succAbove z) = K ((TopCat.toSSet.obj X).δ i s) (t, z))
    (s : (TopCat.toSSet.obj X) _⦋n + 2⦌) :
    ∃ (r' : (TopCat.toSSet.obj X) _⦋n + 2⦌)
      (F : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r')),
      (∀ i : Fin (n + 3), (TopCat.toSSet.obj X).δ i r' = r ((TopCat.toSSet.obj X).δ i s)) ∧
      ∀ (i : Fin (n + 3)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 2))),
        F (t, stdSimplex.map i.succAbove z) = H ((TopCat.toSSet.obj X).δ i s) (t, z) := by
  let h (i : Fin (n + 3)) : C(unitInterval × stdSimplex ℝ (Fin (n + 2)), X) :=
    (H ((TopCat.toSSet.obj X).δ i s)).toContinuousMap
  have lV : ∀ i j z w t,
      stdSimplex.map i.succAbove z = stdSimplex.map j.succAbove w →
        h i (t, z) = h j (t, w) := by
    apply r5L n h
    intro i j t z
    change H ((TopCat.toSSet.obj X).δ i s) (t, stdSimplex.map j.succAbove z) =
      H ((TopCat.toSSet.obj X).δ (i.succAbove j) s)
        (t, stdSimplex.map (j.predAbove i).succAbove z)
    rw [htrace, htrace, r5M]
  obtain ⟨q, hq, aRd⟩ := r5N (n + 1)
  obtain ⟨hb, hbf, _hunique⟩ :=
    r5O (n + 1) q hq aRd h lV
  have hb0 (y : {y : stdSimplex ℝ (Fin (n + 3)) // ∃ i, y i = 0}) :
      hb (0, y) = X.toSSetObjEquiv _ s y.val := by
    obtain ⟨⟨i, z⟩, rfl⟩ := hq.surjective y
    rw [hbf]
    change H ((TopCat.toSSet.obj X).δ i s) (0, z) =
      X.toSSetObjEquiv _ s (q ⟨i, z⟩).val
    rw [ContinuousMap.Homotopy.apply_zero, TopCat.toSSetObjEquiv_δ_apply, aRd]
  obtain ⟨G, hG0, hGB⟩ :=
    nyn (n + 2) (X.toSSetObjEquiv _ s) hb hb0
  let f1 : C(stdSimplex ℝ (Fin (n + 3)), X) :=
    ⟨fun z => G (1, z), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let r' : (TopCat.toSSet.obj X) _⦋n + 2⦌ :=
    (X.toSSetObjEquiv (Opposite.op ⦋n + 2⦌)).symm f1
  have hr' : X.toSSetObjEquiv (Opposite.op ⦋n + 2⦌) r' = f1 :=
    (X.toSSetObjEquiv (Opposite.op ⦋n + 2⦌)).apply_symm_apply f1
  let F : (X.toSSetObjEquiv _ s).Homotopy (X.toSSetObjEquiv _ r') := {
    toContinuousMap := G
    map_zero_left := hG0
    map_one_left := fun z => (DFunLike.congr_fun hr' z).symm
  }
  have hF (i : Fin (n + 3)) (t : unitInterval) (z : stdSimplex ℝ (Fin (n + 2))) :
      F (t, stdSimplex.map i.succAbove z) = H ((TopCat.toSSet.obj X).δ i s) (t, z) := by
    change G (t, stdSimplex.map i.succAbove z) = h i (t, z)
    have heq := (hGB t (q ⟨i, z⟩)).trans (hbf t i z)
    simpa only [aRd] using heq
  refine ⟨r', F, ?_, hF⟩
  intro i
  apply (X.toSSetObjEquiv _).injective
  ext z
  rw [TopCat.toSSetObjEquiv_δ_apply]
  exact (F.apply_one (stdSimplex.map i.succAbove z)).symm.trans
    ((hF i 1 z).trans ((H ((TopCat.toSSet.obj X).δ i s)).apply_one z))
end Poincare.Topology
end
section
open CategoryTheory Simplicial
universe u
namespace Poincare.Topology
theorem adSz
    (X : TopCat.{u}) (n : Nat)
    (x : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk 0)))
    (rho : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk (n + 2))) ->
      (TopCat.toSSet.obj X).PtSimplex (n + 2) x)
    (jD : forall a : (TopCat.toSSet.obj X).PtSimplex (n + 2) x,
      rho (SSet.yonedaEquiv a.map) = a)
    (aAc : forall s :
        (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk (n + 3))),
      Exists fun F : (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 3))) ⟶
          TopCat.toSSet.obj X =>
        forall j : Fin (n + 4),
          SSet.stdSimplex.δ j ≫ F = (rho ((TopCat.toSSet.obj X).δ j s)).map)
    (a b : (TopCat.toSSet.obj X).PtSimplex (n + 2) x)
    (z w : ModuleCat.of Int (ULift.{u} Int) ⟶
      ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of Int (ULift.{u} Int))).cycles (n + 2))
    (hz : z ≫ ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of Int (ULift.{u} Int))).iCycles (n + 2) =
      (TopCat.toSSet.obj X).ιChainComplex (SSet.yonedaEquiv a.map) -
        (TopCat.toSSet.obj X).ιChainComplex
          (SSet.yonedaEquiv (SSet.const x :
            (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 2))) ⟶ TopCat.toSSet.obj X)))
    (hw : w ≫ ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of Int (ULift.{u} Int))).iCycles (n + 2) =
      (TopCat.toSSet.obj X).ιChainComplex (SSet.yonedaEquiv b.map) -
        (TopCat.toSSet.obj X).ιChainComplex
          (SSet.yonedaEquiv (SSet.const x :
            (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 2))) ⟶ TopCat.toSSet.obj X)))
    (heq : z ≫ ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of Int (ULift.{u} Int))).homologyπ (n + 2) =
      w ≫ ((TopCat.toSSet.obj X).chainComplex
        (ModuleCat.of Int (ULift.{u} Int))).homologyπ (n + 2)) :
    e69 X (n + 1) x a =
      e69 X (n + 1) x b := by
  let Y := TopCat.toSSet.obj X
  let : SSet.KanComplex Y := adSA X
  let A := Additive (HomotopyGroup (Fin (n + 2)) X (TopCat.toSSetObj₀Equiv x))
  let v (c : Y.PtSimplex (n + 2) x) : A :=
    Additive.ofMul (e69 X (n + 1) x c)
  have aom : v SSet.RelativeMorphism.const = 0 :=
    congrArg Additive.ofMul (adSt X (n + 1) x)
  have adSB (c d : Y.PtSimplex (n + 2) x) (i : Fin (n + 3))
      (r : SSet.PtSimplex.RelStruct c d i) : v c = v d :=
    congrArg Additive.ofMul (adSu X (n + 1) x c d i r)
  have adSC (c d e : Y.PtSimplex (n + 2) x)
      (r : SSet.PtSimplex.MulStruct c d e (0 : Fin (n + 2))) : v e = v c + v d :=
    congrArg Additive.ofMul (adSw X n x c d e r)
  have hv (s : Y.obj (Opposite.op (SimplexCategory.mk (n + 3)))) :
      (∑ j : Fin (n + 4), ((-1 : Int) ^ j.val) • v (rho (Y.δ j s))) = 0 := by
    obtain ⟨F, hF⟩ := aAc s
    exact adSa Y n x v aom adSB adSC F
      (fun j => rho (Y.δ j s)) hF
  have h := adSD Y (n + 1) A
    (fun s => v (rho s)) hv (SSet.yonedaEquiv a.map) (SSet.yonedaEquiv b.map)
    (SSet.yonedaEquiv (SSet.const x :
      (SSet.stdSimplex.{u}.obj (SimplexCategory.mk (n + 2))) ⟶ Y)) z w hz hw heq
  rw [jD, jD] at h
  exact congrArg Additive.toMul h
end Poincare.Topology
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qt M] [Jc M]
  [T3Space M] {g : RiemannianMetric 3 M}
theorem pWF
    (D : nJ g) {S : Set M} (hS : IsPreconnected S)
    (hdis : Disjoint S D.aa4)
    (kS : (frontier S ∩ D.core).Nonempty) : S ⊆ D.core := by
  obtain ⟨x, hx, hxD⟩ := kS
  obtain ⟨y, hyD, hy⟩ := mem_closure_iff.mp (frontier_subset_closure hx)
    D.core D.d9s hxD
  rcases D.e6E hS hdis with lP | hext
  · exact lP
  · exact False.elim (hext hy (D.aUF hyD))
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
private theorem adr1 : T2Space akp := by
  have hq := Poincare.Topology.fj6
    cby Neg.neg continuous_neg (fun _ _ => Iff.rfl)
  apply (t2Space_iff_of_isOpenQuotientMap hq).mpr
  have hrel : {z : vG × vG |
      Quotient.mk' z.1 = (Quotient.mk' z.2 : akp)} =
      {z | z.1 = z.2} ∪ {z | z.1 = -z.2} := by
    ext z
    exact Quotient.eq
  rw [hrel]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst continuous_snd.neg)
theorem adr2 (p : akp) :
    ¬ CompactSpace (byA p) := by
  intro hc
  let : T2Space akp := adr1
  have hcompact : Qn ({p}ᶜ : Set akp) :=
    isCompact_iff_compactSpace.mpr hc
  have hopen : IsOpen ({p} : Set akp) := by
    simpa using hcompact.isClosed.isOpen_compl
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective p
  have hpair : IsOpen ({v, -v} : Set vG) := by
    convert hopen.preimage continuous_quotient_mk' using 1
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_preimage]
    exact (@Quotient.eq vG cby x v).symm
  have hv : v ≠ -v := ne_neg_of_mem_unit_sphere ℝ v
  have hdiff : ({v, -v} : Set vG) \ {-v} = {v} := by
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.resolve_right hn
    · intro hx
      exact ⟨Or.inl hx, fun hn => hv (hx.symm.trans hn)⟩
  have af9 : IsOpen ({v} : Set vG) :=
    hdiff ▸ hpair.inter isClosed_singleton.isOpen_compl
  let : ConnectedSpace vG :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  have kL : ({v} : Set vG) = univ :=
    (show IsClopen ({v} : Set vG) from
      ⟨isClosed_singleton, af9⟩).eq_univ (singleton_nonempty v)
  have hneg : -v ∈ ({v} : Set vG) := kL.symm ▸ mem_univ (-v)
  exact hv hneg.symm
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
theorem aRl.dcu {kind : bkU}
    {p : akp} {carrier : Set M}
    (model : aRl kind p carrier) : ¬ Qn carrier := by
  intro hc
  let : Qc model.model := model.az6
  let : Qg (Qa ℝ (Fin 3)) model.model := model.aEV
  let : Qh (𝓡 3) ∞ model.model := model.aKT
  have himage : model.forward '' carrier = univ := by
    apply eq_univ_of_forall
    intro y
    exact ⟨model.inverse y, model.auh y, model.z7 y⟩
  have oq : Qn (univ : Set model.model) := by
    rw [← himage]
    exact hc.image_of_continuousOn model.aa6.continuousOn
  let : CompactSpace model.model := isCompact_univ_iff.mp oq
  cases kind with
  | euclidean =>
    let : CompactSpace (Qa ℝ (Fin 3)) :=
      (model.aXi.trans Homeomorph.ulift).compactSpace
    exact noncompact_univ (Qa ℝ (Fin 3)) isCompact_univ
  | bcw =>
    exact adr2 p
      (model.aXi.trans Homeomorph.ulift).compactSpace
variable [Qh (𝓡 3) ∞ M] [Qt M] [Jc M]
  [T2Space M] [T3Space M]
omit [T2Space M] in
theorem nJ.dcu {g : RiemannianMetric 3 M}
    (C : nJ g) : ¬ Qn C.carrier :=
  C.aIN.dcu
end PoincareMT
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
abbrev bev (p : akp) :=
  {q : vG // Quotient.mk' q ≠ p}
theorem myc (p : akp) :
    IsOpen {q : vG | Quotient.mk' q ≠ p} := by
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective p
  have he : {q : vG | Quotient.mk' q ≠ Quotient.mk' a} = {a, -a}ᶜ := by
    ext q
    simp only [mem_ofPred_eq, mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    exact not_congr Quotient.eq
  change IsOpen {q : vG | Quotient.mk' q ≠ Quotient.mk' a}
  rw [he]
  exact ((finite_singleton (-a)).insert a).isClosed.isOpen_compl
namespace bev
def antipode {p : akp} (q : bev p) :
    bev p :=
  ⟨-q.val, fun h => q.property ((Quotient.sound (Or.inr rfl)).symm.trans h)⟩
@[simp] theorem antipode_antipode {p : akp}
    (q : bev p) : antipode (antipode q) = q := by
  apply Subtype.ext
  exact neg_neg _
theorem adsd (p : akp) :
    Qo (antipode : bev p → bev p) :=
  continuous_subtype_val.neg.subtype_mk _
theorem adrN {p : akp} (q : bev p) :
    q ≠ antipode q := by
  intro h
  exact ne_neg_of_mem_unit_sphere ℝ q.val (congrArg Subtype.val h)
end bev
namespace ata
variable {Q : Type u} [Qc Q]
  [Qg (Qa ℝ (Fin 3)) Q]
  {p : akp} {U : Set Q}
  (S : ata Q p U)
def a0h : bev p → U :=
  fun q => ⟨S.cover q, S.image_eq.subset (mem_image_of_mem S.cover q.property)⟩
theorem e6i : Function.Surjective S.a0h := by
  intro y
  have hy : (y : Q) ∈ S.cover '' {x | Quotient.mk' x ≠ p} := by
    rw [S.image_eq]
    exact y.property
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
theorem i7v (x y : bev p) :
    S.a0h x = S.a0h y ↔
      x = y ∨ x = bev.antipode y := by
  constructor
  · intro h
    rcases (S.fibers x y x.property y.property).mp (congrArg Subtype.val h) with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · intro h
    apply Subtype.ext
    apply (S.fibers x y x.property y.property).mpr
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val h)
theorem adse (x : bev p) :
    S.a0h ⁻¹' {S.a0h x} =
      {x, bev.antipode x} := by
  ext y
  exact S.i7v y x
theorem i6G (y : U) :
    (S.a0h ⁻¹' {y}).Finite := by
  obtain ⟨x, rfl⟩ := S.e6i y
  rw [S.adse]
  exact (finite_singleton _).insert _
private theorem iYP :
    IsLocalHomeomorph (fun q : bev p => S.cover q) := by
  have hval : IsLocalHomeomorph
      (Subtype.val : bev p → vG) :=
    (myc p).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact S.aHq.isLocalHomeomorphOn.comp
    hval.isLocalHomeomorphOn (fun q _ => q.property)
include S in
theorem iJ1 : IsOpen U := by
  have he : range (fun q : bev p => S.cover q) = U := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      exact (S.a0h q).property
    · intro hy
      obtain ⟨q, hq, hqy⟩ := S.image_eq.symm.subset hy
      exact ⟨⟨q, hq⟩, hqy⟩
  rw [← he, ← image_univ]
  exact S.iYP.isOpenMap _ isOpen_univ
theorem dHj : IsLocalHomeomorph S.a0h := by
  apply IsLocalHomeomorph.of_comp (g := (Subtype.val : U → Q))
    S.iYP S.iJ1.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  exact S.iYP.continuous.subtype_mk _
theorem i6F : IsClosedMap S.a0h := by
  have hquot := S.dHj.isOpenMap.isQuotientMap
    S.dHj.continuous S.e6i
  intro A hA
  apply hquot.isClosed_preimage.mp
  have he : S.a0h ⁻¹' (S.a0h '' A) =
      A ∪ bev.antipode ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      rcases (S.i7v y x).mp hyx with h | h
      · exact Or.inl (h ▸ hy)
      · right
        change bev.antipode x ∈ A
        exact h ▸ hy
    · rintro (hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨bev.antipode x, hx,
          (S.i7v _ _).mpr (Or.inr rfl)⟩
  rw [he]
  exact hA.union (hA.preimage (bev.adsd p))
theorem i6B : IsCoveringMap S.a0h := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact S.i6F.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => S.i6G y)
    S.dHj.isLocalHomeomorphOn
theorem kxc : IsProperMap S.a0h :=
  isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨S.dHj.continuous, S.i6F,
      fun y => (S.i6G y).isCompact⟩
theorem qCk {K : Set Q} (hK : Qn K) (hKU : K ⊆ U) :
    Qn {q : vG | Quotient.mk' q ≠ p ∧ S.cover q ∈ K} := by
  have b1U : K ⊆ range (Subtype.val : U → Q) := by simpa using hKU
  have hK' : Qn ((Subtype.val : U → Q) ⁻¹' K) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK b1U
  have hlift := (S.kxc.isCompact_preimage hK').image
    (continuous_subtype_val : Qo (Subtype.val : bev p → vG))
  convert hlift using 1
  ext q
  constructor
  · rintro ⟨hq, hqK⟩
    exact ⟨⟨q, hq⟩, hqK, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, hx⟩
end ata
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qt M] [Jc M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
omit [T2Space M] in
theorem irv : C.aa4 ⊆ closure C.core := by
  intro x hx
  obtain ⟨U, f, hU, hxU, _, hdef, hzero, hf, d, _, hd⟩ :=
    C.bdR x hx
  by_contra hcl
  have hnonneg : ∀ y ∈ U \ closure C.core, 0 ≤ f y := by
    intro y hy
    by_contra h
    have hfy : f y < 0 := lt_of_not_ge h
    have adsb : Je f y :=
      (hf.continuousOn y hy.1).continuousAt (hU.mem_nhds hy.1)
    have lP : y ∈ C.core := by
      rw [C.ar6, mem_interior_iff_mem_nhds]
      apply mem_of_superset (inter_mem (hU.mem_nhds hy.1)
        (adsb.preimage_mem_nhds (Iio_mem_nhds hfy)))
      intro z hz
      exact (hdef z hz.1).mpr (le_of_lt hz.2)
    exact hy.2 (subset_closure lP)
  have hmin : IsLocalMin f x := by
    filter_upwards [(hU.sdiff isClosed_closure).mem_nhds ⟨hxU, hcl⟩] with y hy
    simpa [hzero] using hnonneg y hy
  have hfs : Ql (𝓡 3) 𝓘(ℝ, ℝ) 2 f x :=
    ((hf x hxU).contMDiffAt (hU.mem_nhds hxU)).of_le (by decide)
  have hz := aO.nSC hfs.neg hmin.neg
  have heval := congrArg (fun F => F d) hz
  change mvfderiv (𝓡 3) (-f) x d = 0 at heval
  rw [mvfderiv_neg] at heval
  apply hd
  simpa using heval
theorem dKV : closure C.core = C.vQ := by
  apply Subset.antisymm
  · exact C.eSu.closure_subset_iff.mpr C.aUF
  · rw [C.l7Y]
    exact union_subset subset_closure C.irv
theorem adr5 : frontier C.core = C.aa4 := by
  rw [frontier, C.dKV, C.d9s.interior_eq,
    C.ggT]
end PoincareMT.nJ
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qt M] [Jc M]
  [T2Space M] [T3Space M]
structure baL {g : RiemannianMetric 3 M} {X : Set M}
    (cap : nJ g) (iG : auu g X) (side : Bool) where
  b1q : ae2 (cap.carrier ∩ iG.carrier)
  iG_tail : ∃ a ∈ Set.Ioo (0 : ℝ) 1, iG.cylinder.tail side a ⊆ cap.carrier
  cl8 : ∃ s ∈ Set.Ioo 0 cap.epsilon⁻¹,
    cap.j9.region s cap.epsilon⁻¹ ⊆ iG.carrier
structure aKh (g : RiemannianMetric 3 M) where
  carrier : Set M
  cap : nJ g
  iG : auu g ∅
  dbn : cap.carrier ⊆ carrier
  iG_subset : iG.carrier ⊆ carrier
  aCZ_union : carrier = cap.carrier ∪ iG.carrier
  connected : IsConnected carrier
  aJb_side : Bool
  aJb : baL cap iG aJb_side
structure cgx (g : RiemannianMetric 3 M) where
  carrier : Set M
  as9 : nJ g
  azi : nJ g
  iG : auu g ∅
  fSl : as9.carrier ⊆ carrier
  fSm : azi.carrier ⊆ carrier
  iG_subset : iG.carrier ⊆ carrier
  aCZ_union : carrier = as9.carrier ∪ iG.carrier ∪ azi.carrier
  fSn : Disjoint as9.vQ azi.vQ
  connected : IsConnected carrier
  compact : Qn carrier
  eu1 : baL as9 iG false
  eR2 : baL azi iG true
structure bW5
    (g : RiemannianMetric 3 M) (X : Set M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  rOG : epsilon ≤ 1 / 200
  carrier : Set M
  aCA : X ⊆ carrier
  connected : IsConnected carrier
  compact : Qn carrier
  component : ∃ x : M, carrier = connectedComponent x
  model : dcw.{u}
  homeomorph :
    letI : Qc model.carrier := model.bXs
    carrier ≃ₜ model.carrier
  forward : M → model.carrier
  inverse : model.carrier → M
  ew2 :
    letI : Qc model.carrier := model.bXs
    ∀ x : carrier, forward x.1 = homeomorph x
  inverse_eq :
    letI : Qc model.carrier := model.bXs
    ∀ y, inverse y = (homeomorph.symm y).1
  aa6 :
    letI : Qc model.carrier := model.bXs
    letI : Qg (Qa ℝ (Fin 3)) model.carrier := model.fj9
    letI : Qh (𝓡 3) ∞ model.carrier := model.fka
    Qd (𝓡 3) (𝓡 3) ∞ forward carrier
  yF :
    letI : Qc model.carrier := model.bXs
    letI : Qg (Qa ℝ (Fin 3)) model.carrier := model.fj9
    letI : Qh (𝓡 3) ∞ model.carrier := model.fka
    Qj (𝓡 3) (𝓡 3) ∞ inverse
  vP : Set (d9 g)
  aR8 : ∀ N ∈ vP, N.epsilon = epsilon
  lpm : carrier = ⋃ N : {N // N ∈ vP}, N.1.carrier
  rOH : ∀ N ∈ vP, ∃ b : auS,
    at2 carrier N.lK
      {x | x ∈ carrier ∧ model.projection (forward x) = b}
inductive fhY (g : RiemannianMetric 3 M) (X : Set M)
  | cRN {Y : Set M} (kind : bay)
      (as9 azi : nJ g)
      (component : aDp kind Y)
      (union_eq : Y = as9.carrier ∪ azi.carrier)
      (aCA : X ⊆ Y)
  | cRO (certificate : cgx g)
      (kind : bay)
      (component : aDp kind certificate.carrier)
      (aCA : X ⊆ certificate.carrier)
  | dCc (cap : nJ g) (aCA : X ⊆ cap.carrier)
  | dRQ (certificate : aKh g)
      (aCA : X ⊆ certificate.carrier)
  | iG (iG : auu g X)
  | fibration (fibration : bW5 g X)
def l4F (g : RiemannianMetric 3 M)
    (H : avV g) : fhY g H.X → Prop
  | .cRN _kind as9 azi _component _union_eq _contains_X =>
      as9.epsilon = H.epsilon ∧ azi.epsilon = H.epsilon ∧
        as9.aan ≤ H.aan ∧ azi.aan ≤ H.aan
  | .cRO certificate _kind _component _contains_X =>
      certificate.as9.epsilon = H.epsilon ∧ certificate.azi.epsilon = H.epsilon ∧
        certificate.iG.epsilon = H.epsilon ∧
        certificate.as9.aan ≤ H.aan ∧
        certificate.azi.aan ≤ H.aan
  | .dCc cap _contains_X =>
      cap.epsilon = H.epsilon ∧ cap.aan ≤ H.aan
  | .dRQ certificate _contains_X =>
      certificate.cap.epsilon = H.epsilon ∧ certificate.iG.epsilon = H.epsilon ∧
        certificate.cap.aan ≤ H.aan ∧
        Nonempty (baL certificate.cap certificate.iG
          certificate.aJb_side)
  | .iG iG =>
      iG.epsilon = H.epsilon
  | .fibration fibration =>
      fibration.epsilon = H.epsilon ∧ H.X ⊆ fibration.carrier
structure ac6I (g : RiemannianMetric 3 M)
    (epsilon C : ℝ) where
  carrier : Set M
  shape :
    (∃ cap : nJ g,
      cap.carrier = carrier ∧ cap.epsilon = epsilon ∧
        cap.aan ≤ C ∧
        (cap.aqJ = bkU.euclidean ∨
          cap.aqJ = bkU.bcw)) ∨
    (∃ certificate : aKh g,
      certificate.carrier = carrier ∧ certificate.cap.epsilon = epsilon ∧
      certificate.iG.epsilon = epsilon ∧ certificate.cap.aan ≤ C ∧
        (certificate.cap.aqJ = bkU.euclidean ∨
          certificate.cap.aqJ = bkU.bcw))
  whole : Set.univ ⊆ carrier
inductive in0 (g : RiemannianMetric 3 M)
    (epsilon C : ℝ) (Y : Set M)
  | cRN (as9 azi : nJ g)
      (union_eq : Y = as9.carrier ∪ azi.carrier)
      (ac6J : as9.epsilon = epsilon)
      (ac6K : azi.epsilon = epsilon)
      (ac6L : as9.aan ≤ C)
      (ac6M : azi.aan ≤ C)
  | cRO (certificate : cgx g)
      (aCZ : certificate.carrier = Y)
      (ac6J : certificate.as9.epsilon = epsilon)
      (ac6K : certificate.azi.epsilon = epsilon)
      (iG_epsilon : certificate.iG.epsilon = epsilon)
      (ac6L : certificate.as9.aan ≤ C)
      (ac6M : certificate.azi.aan ≤ C)
inductive fjI (g : RiemannianMetric 3 M) (epsilon C : ℝ)
  | closed (Y : Set M) (kind : bay)
      (component : aDp kind Y)
      (whole : Set.univ ⊆ Y)
      (shape : in0 g epsilon C Y)
  | noncompact (certificate : ac6I g epsilon C)
  | iG (iG : auu g Set.univ)
      (aaX : iG.epsilon = epsilon)
      (aCZ_univ : iG.carrier = Set.univ)
  | fibration (fibration : bW5 g (Set.univ : Set M))
      (aaX : fibration.epsilon = epsilon)
      (aCZ_univ : fibration.carrier = Set.univ)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qt M] [Jc M]
  [T2Space M] [T3Space M]
def gJA (S : Set M) : Prop :=
  (Set.univ \ S).Nonempty ∧ ¬ IsConnected (Set.univ \ S)
def d9.IsSeparating {g : RiemannianMetric 3 M} (N : d9 g) : Prop :=
  (connectedComponent N.center \ N.lK).Nonempty ∧
    ¬ IsConnected (connectedComponent N.center \ N.lK)
def d9.bAz {g : RiemannianMetric 3 M} (N : d9 g) : Prop :=
  IsConnected (connectedComponent N.center \ N.lK)
namespace d9
variable {g : RiemannianMetric 3 M} (N : d9 g)
theorem bhJ : N.carrier ⊆ connectedComponent N.center :=
  N.aNT.subset_connectedComponent
    (N.abQ N.aay)
theorem iy2 :
    (connectedComponent N.center \ N.lK).Nonempty := by
  have he : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let z : axX N.epsilon :=
    ((N.dD N.center).1, ⟨N.epsilon⁻¹ / 2, by constructor <;> linarith⟩)
  refine ⟨N.coordinate z, N.bhJ (N.coordinate z).property, ?_⟩
  intro hz
  have hzero := ((N.aDr _).mp hz).2
  rw [N.dD_left] at hzero
  change N.epsilon⁻¹ / 2 = 0 at hzero
  linarith
theorem l4K : N.IsSeparating ↔ ¬ N.bAz :=
  and_iff_right N.iy2
omit [Qt M] [Jc M] [T2Space M] [T3Space M] in
theorem rOE (N' : d9 g) (e : M ≃ₜ M)
    (xO : e '' connectedComponent N.center = connectedComponent N'.center)
    (aaW : e '' N.lK = N'.lK) :
    N.bAz ↔ N'.bAz := by
  unfold bAz
  rw [← xO, ← aaW, ← Set.image_sdiff e.injective, e.isConnected_image]
theorem dqT (N' : d9 g) (e : M ≃ₜ M)
    (xO : e '' connectedComponent N.center = connectedComponent N'.center)
    (aaW : e '' N.lK = N'.lK) :
    N.IsSeparating ↔ N'.IsSeparating := by
  rw [N.l4K, N'.l4K,
    N.rOE N' e xO aaW]
end d9
end PoincareMT
end
section
open Set
open scoped ContDiff Manifold
namespace PoincareMT.M25.abJ
theorem adjW
    (h : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (jG : ∀ x : ℝ × ℝ, x.2 ≤ 0 → h x = x)
    (F G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ))
    (hF : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => F p.1 p.2))
    (hG : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2))
    {K Q : Set (ℝ × ℝ)} (hK : Qn K) (hQ : Qn Q)
    (arE : ∀ z x, x ∉ K → F z x = x)
    (atp : ∀ z x, x ∉ Q → G z x = x)
    (avB : ∀ z, z ≤ 0 → ∀ x, F z x = h x)
    (kxY : ∀ z, 1 ≤ z → ∀ x : ℝ × ℝ, 0 ≤ x.2 → F z x = x)
    {ε : ℝ} (hε : 0 < ε)
    (aa9 : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x : ℝ × ℝ, |x.2| < ε → F z x = x)
    (eFm : ∀ z, z ≤ 0 ∨ 1 ≤ z → ∀ x, G z x = x)
    (mJ : ∀ z u : ℝ, (G z (F z (u, 0))).2 = 0) :
    ∃ H : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => H p.1 p.2) ∧
      Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (H p.1).symm p.2) ∧
      (∀ z, z ≤ 0 → ∀ x, H z x = h x) ∧
      (∀ z, 1 ≤ z → ∀ x, H z x = x) ∧
      ∃ S : Set (ℝ × ℝ), Qn S ∧
        ∀ z x, x ∉ S → H z x = x ∧ (H z).symm x = x := by
  let L : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun z => (F z).trans (G z)
  have hL : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => L p.1 p.2) :=
    hG.comp (contDiff_fst.prodMk hF)
  have hLi := nrY L hL
  have cvR (z : ℝ) (x : ℝ × ℝ) (hx : x ∉ K ∪ Q) : L z x = x := by
    change G z (F z x) = x
    rw [arE z x (fun hxK => hx (Or.inl hxK)),
      atp z x (fun hxQ => hx (Or.inr hxQ))]
  have kxX (z : ℝ) (hz : z ≤ 0 ∨ 1 ≤ z) (x : ℝ × ℝ) (hx : |x.2| < ε) :
      L z x = x := by
    change G z (F z x) = x
    rw [aa9 z hz x hx, eFm z hz]
  obtain ⟨δ, hδ, C, hC, hCi, h9O, rUx, R, hR, bM2⟩ :=
    adlz L hL (hK.union hQ) cvR mJ hε kxX
  let J : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := fun z => (L z).trans (C z)
  have hJ : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => J p.1 p.2) :=
    hC.comp (contDiff_fst.prodMk hL)
  have hJi : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (J p.1).symm p.2) :=
    hLi.comp (contDiff_fst.prodMk hCi)
  have nr0 (z : ℝ) (x : ℝ × ℝ) (hx : |x.2| < δ) : J z x = x :=
    h9O z x hx.le
  let S := (K ∪ Q) ∪ R
  have hS : Qn S := (hK.union hQ).union hR
  have bXY (z : ℝ) (x : ℝ × ℝ) (hx : x ∉ S) : J z x = x := by
    change C z (L z x) = x
    rw [cvR z x (fun hxKQ => hx (Or.inl hxKQ)),
      (bM2 z x (fun hxR => hx (Or.inr hxR))).1]
  obtain ⟨H, hH, hHi, j4, rUy, _, _, auH, _⟩ :=
    adlH J hJ hJi hδ nr0 hS bXY
  refine ⟨H, hH, hHi, ?_, ?_, S, hS, auH⟩
  · intro z hz x
    by_cases hx : 0 ≤ x.2
    · rw [j4 z x hx]
      change C z (G z (F z x)) = h x
      rw [rUx z (Or.inl hz), eFm z (Or.inl hz), avB z hz]
    · rw [rUy z x (le_of_lt (lt_of_not_ge hx)),
        jG x (le_of_lt (lt_of_not_ge hx))]
  · intro z hz x
    by_cases hx : 0 ≤ x.2
    · rw [j4 z x hx]
      change C z (G z (F z x)) = x
      rw [rUx z (Or.inr hz), eFm z (Or.inr hz), kxY z hz x hx]
    · exact rUy z x (le_of_lt (lt_of_not_ge hx))
end PoincareMT.M25.abJ
end
section
open Set Metric Function
open scoped ContDiff Manifold Topology
namespace PoincareMT.M25.abJ
theorem adj4
    (D : (ℝ × ℝ) × ℝ → ℝ × ℝ) {R : ℝ} (hR : 0 < R)
    (hD : Qi ℝ ∞ D)
    (hinj : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Injective (fun u : ℝ => D (z, u)))
    (hreg : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ u : ℝ,
      fderiv ℝ (fun v : ℝ => D (z, v)) u 1 ≠ 0)
    (htail : ∀ z u, R ≤ |u| → D (z, u) = (u, 0))
    (a8G : ∀ t s u, t ≤ 0 ∨ 1 ≤ t → D ((t, s), u) = D ((t, 0), u)) :
    ∃ G : ℝ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
      Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
      Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (G p.1).symm p.2) ∧
      (∃ Q : Set (ℝ × ℝ), Qn Q ∧
        ∀ t x, x ∉ Q → G t x = x ∧ (G t).symm x = x) ∧
      (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, G t x = x ∧ (G t).symm x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        range (fun u : ℝ => G t (D ((t, 0), u))) =
          range (fun u : ℝ => D ((t, 1), u)) := by
  classical
  let I : Type := Icc (0 : ℝ) 1
  have hlocal (v : I) : ∃ r : ℝ, 0 < r ∧
      ∃ A : (ℝ × ℝ) → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
        Qi ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => A p.1 p.2) ∧
        Qi ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (A p.1).symm p.2) ∧
        ∃ Q : Set (ℝ × ℝ), Qn Q ∧
          (∀ z x, x ∉ Q → A z x = x ∧ (A z).symm x = x) ∧
          (∀ z, (∀ u, D (z, u) = D ((z.1, v.1), u)) →
            ∀ x, A z x = x ∧ (A z).symm x = x) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (v.1 - r) (v.1 + r),
            range (fun u : ℝ => A (t, s) (D ((t, v.1), u))) =
              range (fun u : ℝ => D ((t, s), u)) := by
    obtain ⟨r, hr, A, hA, hAi, ⟨Q, hQ, hfix⟩, _, kxT, eVP⟩ :=
      adj5 D (a := 0) (b := 1)
        (s0 := v.1) (R := R) (by norm_num) hR hD
        (fun t ht => hinj (t, v.1) ⟨ht, v.2⟩)
        (fun t ht u => hreg (t, v.1) ⟨ht, v.2⟩ u)
        htail
    refine ⟨r, hr, A, hA, hAi, Q, hQ, hfix, ?_, eVP⟩
    exact kxT
  choose r hr A hA hAi Q hQ hfix kxT eVP using hlocal
  let W : I → Set ℝ := fun v => Ioo (v.1 - r v) (v.1 + r v)
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ v : I, W v := by
    intro s hs
    refine mem_iUnion.mpr ⟨⟨s, hs⟩, ?_⟩
    change s ∈ Ioo (s - r ⟨s, hs⟩) (s + r ⟨s, hs⟩)
    constructor <;> linarith [hr ⟨s, hs⟩]
  obtain ⟨ε, hε, ko⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun v => (isOpen_Ioo : IsOpen (W v))) hcover
  obtain ⟨N, jDH⟩ := exists_nat_gt (2 / ε)
  have b43 : (0 : ℝ) < N :=
    (div_pos (by norm_num) hε).trans jDH
  have hN : 0 < N := by exact_mod_cast b43
  have aIG : 2 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ b43]
    have h := (div_lt_iff₀ hε).mp jDH
    nlinarith
  let u (k : ℕ) : ℝ := (k : ℝ) / N
  have hu (k : ℕ) (hk : k ≤ N) : u k ∈ Icc (0 : ℝ) 1 := by
    dsimp [u]
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) b43.le
    · apply (div_le_one b43).mpr
      exact_mod_cast hk
  have akf (i : Fin N) : ∃ v : I, ball (u i.val) ε ⊆ W v := by
    apply ko
    exact hu i.val i.isLt.le
  choose a3E rT6 using akf
  have hone : 1 / (N : ℝ) < ε := by
    have hp : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr b43
    have ckE : (2 : ℝ) / N = 2 * (1 / (N : ℝ)) := by ring
    rw [ckE] at aIG
    nlinarith [aIG]
  have hstep (k : ℕ) (hk : k < N) :
      ∃ B : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
        Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => B p.1 p.2) ∧
        Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (B p.1).symm p.2) ∧
        ∃ S : Set (ℝ × ℝ), Qn S ∧
          (∀ t x, x ∉ S → B t x = x ∧ (B t).symm x = x) ∧
          (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, B t x = x ∧ (B t).symm x = x) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            range (fun y : ℝ => B t (D ((t, u k), y))) =
              range (fun y : ℝ => D ((t, u (k + 1)), y)) := by
    let i : Fin N := ⟨k, hk⟩
    have hui : u k ∈ ball (u i.val) ε := by
      simp only [i]
      simpa only [mem_ball, dist_self] using hε
    have hdiff : u (k + 1) - u k = 1 / (N : ℝ) := by
      dsimp [u]
      push_cast
      ring
    have huip : u (k + 1) ∈ ball (u i.val) ε := by
      rw [mem_ball, Real.dist_eq, hdiff, abs_of_pos (one_div_pos.mpr b43)]
      exact hone
    have hwi : u k ∈ W (a3E i) := rT6 i hui
    have rT7 : u (k + 1) ∈ W (a3E i) := rT6 i huip
    have hwi' : u k ∈ Icc ((a3E i).1 - r (a3E i)) ((a3E i).1 + r (a3E i)) :=
      ⟨le_of_lt hwi.1, le_of_lt hwi.2⟩
    have adj8 : u (k + 1) ∈ Icc ((a3E i).1 - r (a3E i))
        ((a3E i).1 + r (a3E i)) :=
      ⟨le_of_lt rT7.1, le_of_lt rT7.2⟩
    let B : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) := fun t =>
      (A (a3E i) (t, u k)).symm.trans (A (a3E i) (t, u (k + 1)))
    have hcur : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        A (a3E i) (p.1, u k) p.2) :=
      (hA (a3E i)).comp
        (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    have adj9 : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        (A (a3E i) (p.1, u k)).symm p.2) :=
      (hAi (a3E i)).comp
        (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    have hnext : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        A (a3E i) (p.1, u (k + 1)) p.2) :=
      (hA (a3E i)).comp
        (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    have adka : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) =>
        (A (a3E i) (p.1, u (k + 1))).symm p.2) :=
      (hAi (a3E i)).comp
        (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
    have hB : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => B p.1 p.2) :=
      hnext.comp (contDiff_fst.prodMk adj9)
    have hBi : Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (B p.1).symm p.2) :=
      hcur.comp (contDiff_fst.prodMk adka)
    refine ⟨B, hB, hBi, Q (a3E i), hQ (a3E i), ?_, ?_, ?_⟩
    · intro t x hx
      change A (a3E i) (t, u (k + 1))
          ((A (a3E i) (t, u k)).symm x) = x ∧
        A (a3E i) (t, u k)
          ((A (a3E i) (t, u (k + 1))).symm x) = x
      rw [(hfix (a3E i) (t, u k) x hx).2,
        (hfix (a3E i) (t, u (k + 1)) x hx).1,
        (hfix (a3E i) (t, u (k + 1)) x hx).2,
        (hfix (a3E i) (t, u k) x hx).1]
      exact ⟨rfl, rfl⟩
    · intro t ht x
      have w8 (s : ℝ) (y : ℝ) :
          D ((t, s), y) = D ((t, (a3E i).1), y) := by
        rw [a8G t s y ht, a8G t (a3E i).1 y ht]
      have hleft := kxT (a3E i) (t, u k) (w8 (u k)) x
      have hright := kxT (a3E i) (t, u (k + 1)) (w8 (u (k + 1))) x
      change A (a3E i) (t, u (k + 1))
          ((A (a3E i) (t, u k)).symm x) = x ∧
        A (a3E i) (t, u k)
          ((A (a3E i) (t, u (k + 1))).symm x) = x
      rw [hleft.2, hright.1, hright.2, hleft.1]
      exact ⟨rfl, rfl⟩
    · intro t ht
      have hbase : u k ∈ Icc ((a3E i).1 - r (a3E i))
          ((a3E i).1 + r (a3E i)) := hwi'
      have adkb : u (k + 1) ∈ Icc ((a3E i).1 - r (a3E i))
          ((a3E i).1 + r (a3E i)) := adj8
      have adkc := eVP (a3E i) t ht (u k) hbase
      have adkd := eVP (a3E i) t ht (u (k + 1)) adkb
      have hinv : (A (a3E i) (t, u k)).symm ''
          range (fun y : ℝ => D ((t, u k), y)) =
          range (fun y : ℝ => D ((t, (a3E i).1), y)) := by
        rw [← adkc, ← range_comp']
        simp only [Diffeomorph.symm_apply_apply]
      dsimp [B]
      rw [range_comp']
      rw [range_comp']
      change (A (a3E i) (t, u (k + 1))) ''
          ((A (a3E i) (t, u k)).symm ''
            range (fun y : ℝ => D ((t, u k), y))) = _
      rw [hinv]
      rw [← range_comp']
      exact adkd
  have hind (k : ℕ) (hk : k ≤ N) :
      ∃ G : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)),
        Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => G p.1 p.2) ∧
        Qi ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (G p.1).symm p.2) ∧
        ∃ S : Set (ℝ × ℝ), Qn S ∧
          (∀ t x, x ∉ S → G t x = x ∧ (G t).symm x = x) ∧
          (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ x, G t x = x ∧ (G t).symm x = x) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            range (fun y : ℝ => G t (D ((t, 0), y))) =
              range (fun y : ℝ => D ((t, u k), y)) := by
    induction k with
    | zero =>
        let E : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) := fun _ =>
          Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞
        refine ⟨E, contDiff_snd, contDiff_snd, ∅, isCompact_empty, ?_, ?_, ?_⟩
        · intro t x hx
          exact ⟨rfl, rfl⟩
        · intro t ht x
          exact ⟨rfl, rfl⟩
        · intro t ht
          simp only [E, u, Nat.cast_zero, zero_div, Diffeomorph.coe_refl, id_eq]
    | succ k ih =>
        obtain ⟨G, hG, hGi, S, hS, c3T, kxU, nrF⟩ :=
          ih (by omega)
        have eoE : k < N := Nat.lt_of_succ_le hk
        obtain ⟨B, hB, hBi, Q', hQ', eZX, j0d, adke⟩ := hstep k eoE
        let H : ℝ → ((ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) := fun t => (G t).trans (B t)
        refine ⟨H, hB.comp (contDiff_fst.prodMk hG),
          hGi.comp (contDiff_fst.prodMk hBi), S ∪ Q', hS.union hQ', ?_, ?_, ?_⟩
        · intro t x hx
          have hxS : x ∉ S := fun h => hx (Or.inl h)
          have hxQ : x ∉ Q' := fun h => hx (Or.inr h)
          change B t (G t x) = x ∧ (G t).symm ((B t).symm x) = x
          rw [(c3T t x hxS).1, (eZX t x hxQ).1,
            (eZX t x hxQ).2, (c3T t x hxS).2]
          exact ⟨rfl, rfl⟩
        · intro t ht x
          change B t (G t x) = x ∧ (G t).symm ((B t).symm x) = x
          rw [(kxU t ht x).1, (j0d t ht x).1,
            (j0d t ht x).2, (kxU t ht x).2]
          exact ⟨rfl, rfl⟩
        · intro t ht
          change range (fun y : ℝ => B t (G t (D ((t, 0), y)))) = _
          rw [range_comp', nrF t ht]
          rw [← range_comp']
          exact adke t ht
  obtain ⟨G, hG, hGi, S, hS, c3T, kxU, nrF⟩ := hind N le_rfl
  refine ⟨G, hG, hGi, ⟨S, hS, c3T⟩, kxU, ?_⟩
  intro t ht
  simpa only [u, div_self (ne_of_gt b43)] using nrF t ht
end PoincareMT.M25.abJ
end
section
open Set Metric Filter
open scoped ContDiff NNReal Topology
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qf E] [Qk ℝ E] [CompleteSpace E]
variable (f : E → E) {K L : ℝ≥0}
variable (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L)
theorem adqU (c x : E) {d : ℝ} (hd : 0 < d)
    (hc : ∀ t ∈ Ioo (-d) d, f (x + t • c) = c) :
    EqOn (bxa f hK hL x) (fun t => x + t • c) (Ioo (-d) d) := by
  have hzero : (0 : ℝ) ∈ Ioo (-d) d := by constructor <;> linarith
  apply ODE_solution_unique_of_mem_Ioo
    (v := fun _ : ℝ => f) (s := fun _ => univ)
    (fun _ _ => hK.lipschitzOnWith) hzero
  · exact fun t _ => ⟨ggS f hK hL x t, mem_univ _⟩
  · intro t ht
    refine ⟨?_, mem_univ _⟩
    rw [hc t ht]
    simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const c).const_add x
  · simp only [fzU, zero_smul, add_zero]
theorem adqV (c : E) {R : ℝ}
    (hc : ∀ y, R < ‖y‖ → f y = c) (x : E) (hx : R + ‖c‖ + 1 < ‖x‖)
    (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    bxa f hK hL x t = x + t • c := by
  apply adqU f hK hL c x zero_lt_one ?_ ht
  intro u hu
  apply hc
  have eJz : |u| < 1 := abs_lt.mpr hu
  have huc : ‖u • c‖ ≤ ‖c‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg c) eJz.le
  have hnorm : ‖x‖ ≤ ‖x + u • c‖ + ‖u • c‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (x + u • c) (u • c)
  linarith
theorem adqW [FiniteDimensional ℝ E]
    (hf : Qi ℝ ∞ f) (c : E) (hs : Qr (fun x => f x - c)) :
    ∃ d > (0 : ℝ),
      Qq ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2)
        (univ ×ˢ Ioo (-d) d) := by
  classical
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E)
  have hc (y : E) (hy : R < ‖y‖) : f y = c := by
    apply sub_eq_zero.mp
    apply image_eq_zero_of_notMem_tsupport (f := fun x => f x - c)
    intro hy'
    have := hR hy'
    rw [mem_closedBall_zero_iff] at this
    exact (not_le.mpr hy) this
  choose U d hU hx hd hF using adqX f hK hL hf
  let W : Set (E × ℝ) := ⋃ x : E, U x ×ˢ Ioo (-d x) (d x)
  have hWo : IsOpen W := isOpen_iUnion fun x => (hU x).prod isOpen_Ioo
  have hWF : Qq ℝ ∞
      (fun p : E × ℝ => bxa f hK hL p.1 p.2) W := by
    intro p hp
    obtain ⟨x, hpx⟩ := mem_iUnion.mp hp
    exact ((hF x).contDiffAt (((hU x).prod isOpen_Ioo).mem_nhds hpx)).contDiffWithinAt
  let C : Set E := closedBall 0 (R + ‖c‖ + 1)
  have hcover : C ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst t
    exact mem_iUnion.mpr ⟨x, hx x, by constructor <;> linarith [hd x]⟩
  obtain ⟨A, B, _, hB, hA, hzero, hAB⟩ :=
    generalized_tube_lemma (isCompact_closedBall 0 (R + ‖c‖ + 1))
      isCompact_singleton hWo hcover
  obtain ⟨r, hr, hrB⟩ :=
    Metric.mem_nhds_iff.mp (hB.mem_nhds (hzero (mem_singleton 0)))
  have hIB : Ioo (-r) r ⊆ B := by
    intro t ht
    apply hrB
    change dist t 0 < r
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr ht
  let e := min r 1
  have he : 0 < e := lt_min hr zero_lt_one
  have her : e ≤ r := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  refine ⟨e, he, fun p hp => ?_⟩
  by_cases hpk : p.1 ∈ C
  · have hpW : p ∈ W := hAB ⟨hA hpk, hIB ⟨by linarith [hp.2.1],
        by linarith [hp.2.2]⟩⟩
    exact (hWF.contDiffAt (hWo.mem_nhds hpW)).contDiffWithinAt
  · have hpt : p.2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have ho : IsOpen (Cᶜ ×ˢ Ioo (-1 : ℝ) 1) :=
      isClosed_closedBall.isOpen_compl.prod isOpen_Ioo
    have heq : (fun q : E × ℝ => bxa f hK hL q.1 q.2) =ᶠ[𝓝 p]
        (fun q => q.1 + q.2 • c) := by
      filter_upwards [ho.mem_nhds ⟨hpk, hpt⟩] with q hq
      have bHB : R + ‖c‖ + 1 < ‖q.1‖ := by
        simpa only [C, mem_compl_iff, mem_closedBall_zero_iff, not_le] using hq.1
      exact adqV f hK hL c hc q.1 bHB q.2 hq.2
    exact ((contDiffAt_fst.add (contDiffAt_snd.smul_const c)).congr_of_eventuallyEq
      heq).contDiffWithinAt
theorem adp9 [FiniteDimensional ℝ E]
    (hf : Qi ℝ ∞ f) (c : E) (hs : Qr (fun x => f x - c)) :
    Qi ℝ ∞ (fun p : E × ℝ => bxa f hK hL p.1 p.2) := by
  obtain ⟨d, hd, aa9⟩ :=
    adqW f hK hL hf c hs
  exact adqY f hK hL hd aa9
end PoincareMT.M25.abJ
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem advH : advI.{u} := by
  intro h76 h77 h75 h78 M _ _ _ _ _ _
  let P : dsW (M := M) :=
    { connected := isConnected_univ
      nonempty := Set.univ_nonempty }
  rcases h76 M P with ⟨S⟩
  rcases h77 M P S with ⟨T⟩
  rcases h78 M P S T h75 with ⟨C⟩
  exact ⟨C.identification⟩
end PoincareMT
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
theorem f3F
    {M : Type*} [Qc M] {h : M -> Real}
    (e : Qe E2 M) (he0 : 0 ∈ e.source)
    (σ : Fin 2 -> Real) (hσ : ∀ i, σ i = -1 ∨ σ i = 1)
    (zF : ∀ x ∈ e.source, h (e x) = h (e 0) + ∑ i : Fin 2, σ i * x i ^ 2)
    (hmin : IsLocalMin h (e 0)) : ∀ i, σ i = 1 := by
  have hloc : IsLocalMin (h ∘ e) 0 := hmin.comp_continuous
    (e.continuousOn.continuousAt (e.open_source.mem_nhds he0))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_source.mem_nhds he0) hloc)
  intro i
  rcases hσ i with hi | hi
  · have hx : EuclideanSpace.single i (r / 2) ∈ ball (0 : E2) r := by
      simp only [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (half_pos hr)]
      linarith
    obtain ⟨hxs, crL⟩ := hball hx
    have hh := zF (EuclideanSpace.single i (r / 2)) hxs
    simp only [PiLp.single_apply, ite_pow, zero_pow (by norm_num : 2 ≠ 0),
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, hi] at hh
    change h (e 0) ≤ h (e (EuclideanSpace.single i (r / 2))) at crL
    nlinarith [sq_pos_of_pos (half_pos hr)]
  · exact hi
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing.Model
private abbrev E2 := Qa Real (Fin 2)
open Saddle.Nested
def cv0 (a z : Real) (q : E2) : Real :=
  1 + (z + q 0) - (z + q 0)^2 + a * b2O z q
def f3X (a z : Real) (q : E2) : Real :=
  -1 - a / (a0b (z + q 0) + a0b z) -
    a * z * (2*z + q 0) /
      (a0b z * (a0b (z + q 0) + a0b z)^2)
def j77 (a z : Real) (q : E2) : Real :=
  -a / (a0b (z + q 0) + b2O z q)
theorem zOI {a z : Real}
    (hz : 0 < 1 - z^2)
    (aqb : a0b z * (2*z - 1) = -a*z)
    {q : E2} (hq : q ∈ bhL z) :
    cv0 a z q = cv0 a z 0 +
      f3X a z q * (q 0)^2 + j77 a z q * (q 1)^2 := by
  let R := a0b (z + q 0)
  let R₀ := a0b z
  let T := b2O z q
  have hR₀ : 0 < R₀ := Real.sqrt_pos.mpr hz
  have hT : 0 < T := Real.sqrt_pos.mpr hq
  have hrad : 0 < 1 - (z + q 0)^2 := by
    change 0 < 1 - (z + q 0)^2 - (q 1)^2 at hq
    nlinarith [sq_nonneg (q 1)]
  have hR : 0 < R := Real.sqrt_pos.mpr hrad
  have hR₂ : R^2 = 1 - (z + q 0)^2 := Real.sq_sqrt hrad.le
  have mt6 : R₀^2 = 1 - z^2 := Real.sq_sqrt hz.le
  have hT₂ : T^2 = 1 - (z + q 0)^2 - (q 1)^2 := Real.sq_sqrt hq.le
  have hsum : R + R₀ ≠ 0 := ne_of_gt (add_pos hR hR₀)
  have mt7 : R + T ≠ 0 := ne_of_gt (add_pos hR hT)
  have hdiff : R₀ - R = (2*z + q 0) * q 0 / (R + R₀) := by
    apply (eq_div_iff hsum).mpr
    nlinarith [hR₂, mt6]
  have iIR : R - T = (q 1)^2 / (R + T) := by
    apply (eq_div_iff mt7).mpr
    nlinarith [hR₂, hT₂]
  have hc : 1 - 2*z = a*z/R₀ := by
    apply (eq_div_iff hR₀.ne').mpr
    dsimp [R₀]
    nlinarith [aqb]
  have hquot : -a * (2*z + q 0) / (R + R₀) + a*z/R₀ =
      -a * q 0 / (R + R₀) - a*z*(R₀ - R)/(R₀*(R+R₀)) := by
    field_simp
    ring
  have h1 : cv0 a z q - cv0 a z 0 =
      q 0 * ((1 - 2*z) - q 0 - a*(2*z + q 0)/(R+R₀)) - a*(q 1)^2/(R+T) := by
    have mt8 : T = R₀ - (2*z + q 0)*q 0/(R+R₀) - (q 1)^2/(R+T) := by
      linarith [hdiff, iIR]
    change (1 + (z + q 0) - (z + q 0)^2 + a*T) -
      (1 + (z + (0 : E2) 0) - (z + (0 : E2) 0)^2 + a*b2O z 0) = _
    have hzero : b2O z 0 = R₀ := by simp [b2O, R₀, a0b]
    rw [hzero]
    conv_lhs => rw [mt8]
    simp only [PiLp.zero_apply, add_zero]
    ring
  have xg : cv0 a z q - cv0 a z 0 =
      f3X a z q * (q 0)^2 + j77 a z q * (q 1)^2 := by
    rw [h1, hc]
    have mt9 : a*z/R₀-q 0-a*(2*z+q 0)/(R+R₀) =
        -q 0 + (-a*(2*z+q 0)/(R+R₀)+a*z/R₀) := by ring
    rw [mt9, hquot, hdiff]
    change _ = (-1-a/(R+R₀)-a*z*(2*z+q 0)/(R₀*(R+R₀)^2))*(q 0)^2+
      (-a/(R+T))*(q 1)^2
    field_simp
    ring
  linarith
theorem zOJ {a z : Real} (hz : 0 < 1-z^2) :
    Qq Real ∞ (f3X a z) (bhL z) ∧
      Qq Real ∞ (j77 a z) (bhL z) := by
  have hR₀ : 0 < a0b z := Real.sqrt_pos.mpr hz
  have hR (q : E2) (hq : q ∈ bhL z) : 0 < a0b (z+q 0) := by
    apply Real.sqrt_pos.mpr
    change 0 < 1-(z+q 0)^2-(q 1)^2 at hq
    nlinarith [sq_nonneg (q 1)]
  have hT (q : E2) (hq : q ∈ bhL z) : 0 < b2O z q :=
    Real.sqrt_pos.mpr hq
  have hRs : Qq Real ∞ (fun q : E2 => a0b (z+q 0)) (bhL z) := by
    apply (show ContDiffOn Real ∞ (fun q : E2 => 1-(z+q 0)^2) _ by fun_prop).sqrt
    exact fun q hq => ne_of_gt (Real.sqrt_pos.mp (hR q hq))
  have hTs : Qq Real ∞ (b2O z) (bhL z) := by
    apply (show ContDiffOn Real ∞ (fun q : E2 => 1-(z+q 0)^2-(q 1)^2) _ by fun_prop).sqrt
    exact fun q hq => ne_of_gt (Real.sqrt_pos.mp (hT q hq))
  constructor
  · unfold f3X
    apply (contDiffOn_const.sub (contDiffOn_const.div (hRs.add contDiffOn_const)
      (fun q hq => ne_of_gt (add_pos (hR q hq) hR₀)))).sub
    apply (show ContDiffOn Real ∞ (fun q : E2 => a*z*(2*z+q 0)) _ by fun_prop).div
      (contDiffOn_const.mul ((hRs.add contDiffOn_const).pow 2))
    exact fun q hq => mul_ne_zero hR₀.ne' (pow_ne_zero _ (ne_of_gt (add_pos (hR q hq) hR₀)))
  · exact contDiffOn_const.div (hRs.add hTs)
      (fun q hq => ne_of_gt (add_pos (hR q hq) (hT q hq)))
theorem zOK {a z : Real}
    (ha : a = -(3/10 : Real) ∨ a = 3/10) (hz : 0 < 1-z^2)
    (aqb : a0b z * (2*z-1) = -a*z) :
    f3X a z 0 ≠ 0 := by
  let R := a0b z
  have hR : 0 < R := Real.sqrt_pos.mpr hz
  have f3O : R^2 = 1-z^2 := Real.sq_sqrt hz.le
  have heq : f3X a z 0 = -1-a/(2*R^3) := by
    simp only [f3X, PiLp.zero_apply, add_zero]
    change -1-a/(R+R)-a*z*(2*z)/(R*(R+R)^2) = _
    field_simp
    nlinarith [congrArg (fun u : Real => a*u) f3O]
  rw [heq]
  intro hn
  have haR : a = -2*R^3 := by
    have hden : 2*R^3 ≠ 0 := by positivity
    have he : a/(2*R^3) = -1 := by linarith
    exact (div_eq_iff hden).mp he |>.trans (by ring)
  have hz3 : 2*z^3 = 1 := by
    have hc : R*(2*z-1) = 2*R^3*z := by simpa only [haR, neg_mul, neg_neg] using aqb
    have hcancel : 2*z-1 = 2*R^2*z := by
      apply (mul_left_cancel₀ hR.ne')
      nlinarith [hc]
    nlinarith [hcancel, congrArg (fun u : Real => u*z) f3O]
  have hR3 : R^3 = 3/20 := by
    rcases ha with ha | ha
    · linarith
    · have hp : 0 < R^3 := pow_pos hR 3
      linarith
  have hzpos : 0 < z := by nlinarith [sq_nonneg z]
  have bXe : z < (4/5 : Real) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num : (0 : Real) ≤ 4/5)
    norm_num
    linarith
  have b2d : R < (11/20 : Real) := by
    apply lt_of_pow_lt_pow_left₀ 3 (by norm_num : (0 : Real) ≤ 11/20)
    norm_num
    linarith
  nlinarith [f3O]
theorem zOA {a z : Real}
    (ha : a = -(3/10 : Real) ∨ a = 3/10) (hz : 0 < 1-z^2)
    (aqb : a0b z * (2*z-1) = -a*z) :
    ∃ e : Qe E2 E2, ∃ s t : Real,
      (s = -1 ∨ s = 1) ∧ (t = -1 ∨ t = 1) ∧
      0 ∈ e.source ∧ e 0 = 0 ∧ MapsTo e e.source (bhL z) ∧
      Qq Real ∞ e e.source ∧ Qq Real ∞ e.symm e.target ∧
      ∀ x ∈ e.source, cv0 a z (e x) =
        cv0 a z 0 + s*(x 0)^2+t*(x 1)^2 := by
  have h0 : (0 : E2) ∈ bhL z := by simpa [bhL] using hz
  obtain ⟨hA, hB⟩ := zOJ (a := a) hz
  apply mvi (qvh z) h0 hA hB
    (zOK ha hz aqb) ?_ (fun q hq => zOI hz aqb hq)
  unfold j77
  apply div_ne_zero
  · rcases ha with rfl | rfl <;> norm_num
  · exact ne_of_gt (add_pos (Real.sqrt_pos.mpr (by simpa using hz))
      (Real.sqrt_pos.mpr (by simpa [bhL] using h0)))
end Poincare.Manifold.kG.Saddle.af4.Closing.Model
end
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
theorem qvq :
    Nat.card {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) height p=0} ≤ 4 := by
  classical
  let P : Polynomial Real :=
    (1-Polynomial.X^2)*(2*Polynomial.X-1)^2-Polynomial.C (9/100)*Polynomial.X^2
  have hP : P ≠ 0 := by
    intro hp
    have h := congrArg (Polynomial.eval (0 : Real)) hp
    norm_num [P] at h
  have hdegree : P.natDegree ≤ 4 := by
    dsimp [P]
    compute_degree
  let f : {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) height p=0} → ↑P.roots.toFinset :=
    fun p => ⟨(p.val : E3) 2, by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      change Polynomial.eval _ P=0
      simpa [P, ciw] using iIS p.property⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    apply muf p.property q.property
    exact congrArg Subtype.val hpq
  calc
    Nat.card {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) height p=0}
        ≤ Nat.card ↑P.roots.toFinset := Nat.card_le_card_of_injective f hf
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 4 := hdegree
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.Nested
private abbrev E2 := Qa Real (Fin 2)
theorem zJ5 {z : Real}
    (hl : (3 / 5 : Real) < z) (hu : z < 5 / 8)
    (aqb : a0b z * (2*z - 1) = (3 / 10) * z) :
    ∃ e : Qe E2 E2,
      0 ∈ e.source ∧ e 0 = 0 ∧ MapsTo e e.source (bhL z) ∧
      Qq Real ∞ e e.source ∧ Qq Real ∞ e.symm e.target ∧
      ∀ x ∈ e.source, eAf z (e x) = eAf z 0 - (x 0)^2 + (x 1)^2 := by
  have hz : 0 < 1 - z^2 := by nlinarith
  have h0 : (0 : E2) ∈ bhL z := by simpa [bhL] using hz
  have hW := qvh z
  obtain ⟨ha, hb⟩ := dnu hz
  have hapos := zKz hl hu
  have hane : {q | 0 < dWz z q} ∈ 𝓝 (0 : E2) :=
    (ha.continuousOn 0 h0).continuousAt (hW.mem_nhds h0) |>.preimage_mem_nhds
      (Ioi_mem_nhds hapos)
  let U := bhL z ∩ interior {q | 0 < dWz z q}
  have hU : IsOpen U := hW.inter isOpen_interior
  have h0U : (0 : E2) ∈ U := ⟨h0, mem_interior_iff_mem_nhds.mpr hane⟩
  have haU (q : E2) (hq : q ∈ U) : 0 < dWz z q :=
    interior_subset (s := {q : E2 | 0 < dWz z q}) hq.2
  have hbU (q : E2) (hq : q ∈ U) : 0 < gOG z q := zKA hq.1
  obtain ⟨e, he0, as4, heU, he, hei, aae⟩ :=
    Poincare.Analysis.Calculus.Morse.qvi hU h0U
      ((ha.mono inter_subset_left).sqrt (fun q hq => (haU q hq).ne'))
      ((hb.mono inter_subset_left).sqrt (fun q hq => (hbU q hq).ne'))
      (Real.sqrt_pos.mpr hapos).ne' (Real.sqrt_pos.mpr (hbU 0 h0U)).ne'
  refine ⟨e, he0, as4, (fun x hx => (heU hx).1), he, hei, ?_⟩
  intro x hx
  have hxe := heU hx
  obtain ⟨hneg, hpos⟩ := aae x hx
  have hn : dWz z (e x) * (e x 0)^2 = (x 0)^2 := by
    simpa only [mul_pow, Real.sq_sqrt (haU _ hxe).le] using
      congrArg (fun y : Real => y^(2 : Nat)) hneg
  have hp : gOG z (e x) * (e x 1)^2 = (x 1)^2 := by
    simpa only [mul_pow, Real.sq_sqrt (hbU _ hxe).le] using
      congrArg (fun y : Real => y^(2 : Nat)) hpos
  rw [zKy hz aqb hxe.1, hn, hp]
end Poincare.Manifold.kG.Saddle.Nested
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qf E] [Jd ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
theorem zwo
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    (q0 : sphere (0 : E) 1) (c : sphere (0 : E) 1 → E)
    (T : Qe (ℝ × E) (ℝ × E))
    {L U w A : ℝ} (hw : w < 1)
    (hs : T.source = Ioo L U ×ˢ {x : E | |‖x‖ - 1| < w})
    (he : ∀ p : ℝ × E,
      T p = (p.1, bGF o q0 (fun _ => c) p))
    (hInv : Qq ℝ ∞ T.symm T.target)
    (γ : ℝ → E) (hγ : Qi ℝ ∞ γ) (hper : Periodic γ (2 * Real.pi))
    (hdom : ∀ s ∈ Icc 0 (2 * Real.pi),
      ((0, s), γ s) ∈ cKP e q0 T)
    (hpos : ∀ s ∈ Icc 0 (2 * Real.pi), 0 < fderiv ℝ
      (fun y : E => bBc e q0 T ((0, s), y)) (γ s) (deriv γ s))
    (hbound : ∀ s ∈ Icc 0 (2 * Real.pi), |coa T (0, γ s)| < A) :
    ∃ g : sphere (0 : E) 1 → ℝ,
      Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ q, |g q| < A) ∧
      range γ = range (fun q => c q + g q •
        bMY o (a14 q0 (fun _ => c)) (0, (q : E))) := by
  have hτ : 0 < 2 * Real.pi := by positivity
  have hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0 :=
    fun y hy => (mo2 o q0 (fun _ => c) T hw hs he hy).1
  have dO0 (s : ℝ) : ∃ m : ℤ,
      s - (m : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
    let m : ℤ := ⌊s / (2 * Real.pi)⌋
    have hlo : (m : ℝ) * (2 * Real.pi) ≤ s := (le_div_iff₀ hτ).mp (Int.floor_le _)
    have hhi : s < ((m : ℝ) + 1) * (2 * Real.pi) :=
      (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one _)
    exact ⟨m, ⟨by linarith, by nlinarith⟩⟩
  have mpz (s : ℝ) : ((0, s), γ s) ∈ cKP e q0 T := by
    obtain ⟨m, hm⟩ := dO0 s
    have zW : Circle.exp (-(s - (m : ℝ) * (2 * Real.pi))) = Circle.exp (-s) := by
      rw [show -(s - (m : ℝ) * (2 * Real.pi)) = -s + (m : ℝ) * (2 * Real.pi) by ring]
      exact Circle.periodic_exp.int_mul m (-s)
    have h := hdom (s - (m : ℝ) * (2 * Real.pi)) hm
    simpa only [cKP, mem_ofPred_eq, hper.sub_int_mul_eq m, zW] using h
  have zwp (s : ℝ) : |coa T (0, γ s)| < A := by
    obtain ⟨m, hm⟩ := dO0 s
    simpa only [hper.sub_int_mul_eq m] using hbound _ hm
  have aDX := zwq e q0 T hInv hx
    (K := {0}) (fun _ => γ) (hγ.comp contDiff_snd) (fun _ => hper)
    (fun z hz s hs => by
      have hz0 : z = 0 := hz
      subst z
      exact hdom s hs)
    (fun z hz s hs => by
      have hz0 : z = 0 := hz
      subst z
      exact hpos s hs)
  let α : ℝ → ℝ := fun s => bBc e q0 T ((0, s), γ s)
  obtain ⟨hV, hangle⟩ := f2J e q0 T hInv hx
  have hα : Qi ℝ ∞ α := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (hangle.contDiffAt (hV.mem_nhds (mpz s))).comp s
      (f := fun t => ((0, t), γ t))
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk hγ.contDiffAt)
  have fqL (s : ℝ) : α (s + 2 * Real.pi) = α s + 2 * Real.pi := by
    change ccB e
      (s + 2 * Real.pi, (bUw q0 T (0, γ (s + 2 * Real.pi)) : E)) = _
    rw [hper s]
    simpa only [Int.cast_one, one_mul, α, bBc] using
      qoI e s
        (bUw q0 T (0, γ s) : E) 1
  have deW (s : ℝ) : 0 < deriv α s := by
    exact aDX.2.2 0 (by simp) s
  obtain ⟨B, hB, hBi⟩ := qod
    (V := ℝ) hτ (hα.comp contDiff_snd) (fun _ s => fqL s) (fun _ s => deW s)
  let β : ℝ → ℝ := fun s => B (0, s)
  have hβ : Qi ℝ ∞ β := hB.comp (contDiff_const.prodMk contDiff_id)
  have hαβ (s : ℝ) : α (β s) = s := (hBi 0 s).1
  have hβα (s : ℝ) : β (α s) = s := (hBi 0 s).2.1
  have ezt (s : ℝ) : β (s + 2 * Real.pi) = β s + 2 * Real.pi := (hBi 0 s).2.2
  let H : ℝ → ℝ := fun s => coa T (0, γ (β s))
  have hH : Qi ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact ((qnU T hInv hx).contDiffAt
      (T.open_target.mem_nhds (mpz (β s)).1)).comp s
        (contDiffAt_const.prodMk (hγ.comp hβ).contDiffAt)
  have fIe : Periodic H (2 * Real.pi) := by
    intro s
    change coa T (0, γ (β (s + 2 * Real.pi))) = _
    rw [ezt, hper (β s)]
  let g : sphere (0 : E) 1 → ℝ := dV9 (2 * Real.pi) e H
  have hg : Qj (𝓡 1) 𝓘(ℝ, ℝ) ∞ g := by
    have h := j5m (V := ℝ) hτ e
      (fun _ => H) (hH.comp contDiff_snd) (fun _ => fIe)
    have hj : Qj (𝓡 1) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
        (fun q : sphere (0 : E) 1 => ((0 : ℝ), q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact h.comp (f := fun q : sphere (0 : E) 1 => ((0 : ℝ), q)) hj
  have aUM (q : sphere (0 : E) 1) : |g q| < A := zwp _
  have mkY (s : ℝ) : g (aSl e s) = H s := by
    simpa only [div_self hτ.ne', one_mul] using
      f2L hτ e fIe s
  have r8 (s : ℝ) : bUw q0 T (0, γ (β s)) =
      aSl e s := by
    rw [← j5k e q0 T ((0, β s), γ (β s))]
    change aSl e (α (β s)) = aSl e s
    rw [hαβ]
  have oA (s : ℝ) : γ (β s) = c (aSl e s) +
      g (aSl e s) •
        bMY o (a14 q0 (fun _ => c))
          (0, (aSl e s : E)) := by
    have h := (mo2 o q0 (fun _ => c) T hw hs he
      (mpz (β s)).1).2.2.2.2
    simpa only [r8, mkY, H] using h
  refine ⟨g, hg, aUM, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨s, rfl⟩
    exact ⟨aSl e (α s),
      (oA (α s)).symm.trans (congrArg γ (hβα s))⟩
  · rintro y ⟨q, rfl⟩
    obtain ⟨s, rfl⟩ := fqJ e q
    exact ⟨β s, oA s⟩
theorem zu5
    (e : ℂ ≃ₗᵢ[ℝ] E) (o : Orientation ℝ E (Fin 2))
    (q0 : sphere (0 : E) 1) (c : sphere (0 : E) 1 → E)
    (T : Qe (ℝ × E) (ℝ × E))
    {L U w A : ℝ} (hw : w < 1)
    (hs : T.source = Ioo L U ×ˢ {x : E | |‖x‖ - 1| < w})
    (he : ∀ p : ℝ × E,
      T p = (p.1, bGF o q0 (fun _ => c) p))
    (hfwd : Qq ℝ ∞ T T.source) (hInv : Qq ℝ ∞ T.symm T.target)
    (hL : L < 0) (hU : 0 < U) (hAw : A < w)
    (γ : ℝ → E) (hγ : Qi ℝ ∞ γ) (hper : Periodic γ (2 * Real.pi))
    (hdom : ∀ s ∈ Icc 0 (2 * Real.pi),
      ((0, s), γ s) ∈ cKP e q0 T)
    (hpos : ∀ s ∈ Icc 0 (2 * Real.pi), 0 < fderiv ℝ
      (fun y : E => bBc e q0 T ((0, s), y)) (γ s) (deriv γ s))
    (hbound : ∀ s ∈ Icc 0 (2 * Real.pi), |coa T (0, γ s)| < A) :
    ∃ F : E ≃ₘ[ℝ] E,
      (∃ K : Set E, Qn K ∧ ∀ x ∉ K, F x = x) ∧
      F '' range c = range γ := by
  obtain ⟨g, hg, aUM, heq⟩ :=
    zwo e o q0 c T hw hs he hInv
      γ hγ hper hdom hpos hbound
  obtain ⟨F, _, _, ⟨K, hK, hfix⟩, _, hF⟩ :=
    zwr o q0 (fun _ => c) T hw hs he hfwd hInv
      (a := 0) (b := 0) hL hU hAw (fun p => g p.2) (hg.comp contMDiff_snd)
      (fun p => aUM p.2)
  refine ⟨F 0, ⟨K, hK, fun x hx => (hfix 0 x hx).1⟩, ?_⟩
  rw [← range_comp, heq]
  congr 1
  funext q
  exact hF 0 (by simp) q
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace Poincare.Manifold.kG.Plane
variable {E : Type*} [Qf E] [Qk ℝ E] {n : ℕ}
def awZ (p : Polygon E n) : Set E :=
  {x | x ∉ p.boundary ℝ ∧ Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)}
def aHy (p : Polygon E n) : Set E :=
  {x | x ∉ p.boundary ℝ ∧ ¬ Bornology.IsBounded (connectedComponentIn (p.boundary ℝ)ᶜ x)}
variable [FiniteDimensional ℝ E] {p : Polygon E n}
theorem amq.cK2 (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    IsOpen (awZ p) ∧ IsOpen (aHy p) ∧
      Qy (awZ p) ∧ Qy (aHy p) ∧
      Disjoint (awZ p) (aHy p) ∧
      awZ p ∪ aHy p = (p.boundary ℝ)ᶜ ∧
      Bornology.IsBounded (awZ p) ∧ ¬ Bornology.IsBounded (aHy p) ∧
      frontier (awZ p) = p.boundary ℝ ∧
      frontier (aHy p) = p.boundary ℝ := by
  obtain ⟨U, V, hU, hV, hUp, hVp, hdis, hcover, hUb, hVb, hUf, hVf⟩ :=
    hp.zFQ hdim
  have hKU {x : E} (hx : x ∈ U) : connectedComponentIn (p.boundary ℝ)ᶜ x = U :=
    qsO hU hV hdis hcover
      hUp.isConnected.isPreconnected hx
  have hKV {x : E} (hx : x ∈ V) : connectedComponentIn (p.boundary ℝ)ᶜ x = V :=
    qsO hV hU hdis.symm
      ((union_comm V U).trans hcover) hVp.isConnected.isPreconnected hx
  have hI : awZ p = U := by
    ext x
    constructor
    · intro hx
      have msJ : x ∈ U ∪ V := hcover.symm ▸ hx.1
      rcases msJ with hxU | hxV
      · exact hxU
      · exact (hVb (hKV hxV ▸ hx.2)).elim
    · intro hx
      refine ⟨show x ∈ (p.boundary ℝ)ᶜ from hcover ▸ Or.inl hx, ?_⟩
      rw [hKU hx]
      exact hUb
  have hO : aHy p = V := by
    ext x
    constructor
    · intro hx
      have msJ : x ∈ U ∪ V := hcover.symm ▸ hx.1
      rcases msJ with hxU | hxV
      · exact (hx.2 ((hKU hxU).symm ▸ hUb)).elim
      · exact hxV
    · intro hx
      refine ⟨show x ∈ (p.boundary ℝ)ᶜ from hcover ▸ Or.inr hx, ?_⟩
      rw [hKV hx]
      exact hVb
  rw [hI, hO]
  exact ⟨hU, hV, hUp, hVp, hdis, hcover, hUb, hVb, hUf, hVf⟩
theorem amq.frf (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    closure (awZ p) = awZ p ∪ p.boundary ℝ := by
  rw [closure_eq_self_union_frontier,
    (hp.cK2 hdim).2.2.2.2.2.2.2.2.1]
theorem amq.j6Z (hp : amq p)
    (hdim : Module.finrank ℝ E = 2) :
    aHy p = (closure (awZ p))ᶜ := by
  obtain ⟨_, _, _, _, hdis, hcover, _⟩ := hp.cK2 hdim
  rw [hp.frf hdim]
  ext x
  constructor
  · intro hx hmem
    rcases hmem with hxI | hxC
    · exact Set.disjoint_left.mp hdis hxI hx
    · exact hx.1 hxC
  · intro hx
    have hxC : x ∉ p.boundary ℝ := fun hz => hx (Or.inr hz)
    have bci : x ∈ awZ p ∪ aHy p := hcover.symm ▸ hxC
    exact bci.resolve_left fun hz => hx (Or.inl hz)
end Poincare.Manifold.kG.Plane
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace Poincare.Manifold.kG.Plane
noncomputable def aP2 (j : ℤ) : ℂ :=
  Circle.exp ((2 * Real.pi / 3) * j)
private theorem qoe (i j : ℤ) :
    aP2 (i + j) = aP2 i * aP2 j := by
  simp only [aP2, Int.cast_add, mul_add, Circle.exp_add, Circle.coe_mul]
theorem qn3 :
    aP2 1 = (-1 / 2 : ℝ) + (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  simp only [aP2, Int.cast_one, mul_one, Circle.coe_exp]
  rw [Complex.exp_ofReal_mul_I, hcos, hsin]
theorem qn5 :
    aP2 (-1) = (-1 / 2 : ℝ) - (Real.sqrt 3 / 2 : ℝ) * Complex.I := by
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  simp only [aP2, Int.cast_neg, Int.cast_one, mul_neg, mul_one, Circle.coe_exp]
  rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, hcos, hsin]
  push_cast
  ring
noncomputable def bYf (ρ : ℝ → ℝ) (s : ℝ) : ℂ :=
  ((1 - 3 * ρ s / 2 : ℝ) : ℂ) + ((Real.sqrt 3 * s / 2 : ℝ) : ℂ) * Complex.I
theorem qoc (ρ : ℝ → ℝ) (j : ℤ) (s : ℝ) :
    aIp ρ (aP2 j)
    (aP2 j - aP2 (j - 1))
    (aP2 (j + 1) - aP2 j) s =
      aP2 j * bYf ρ s := by
  rw [show j - 1 = j + (-1) by omega, qoe, qoe,
    qn3, qn5]
  simp only [aIp, bYf, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
  ring
theorem mpb (ρ : ℝ → ℝ) (t : ℝ) :
    aFU ρ aP2 t =
      aP2 ⌊t + 1 / 2⌋ * bYf ρ (t - ⌊t + 1 / 2⌋) :=
  qoc ρ _ _
theorem qof {ρ : ℝ → ℝ} {δ s : ℝ}
    (hδ : δ < 1 / 4) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) (hs : |s| ≤ 1 / 2) :
    ρ s ≤ 1 / 2 := by
  by_cases h : δ ≤ |s|
  · rwa [htail s h]
  · have h' : |s| < δ := lt_of_not_ge h
    linarith [(hbound s).2]
theorem qoa {ρ : ℝ → ℝ} {δ s : ℝ}
    (hδ : δ < 1 / 4) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) (hs : |s| ≤ 1 / 2) :
    0 < (bYf ρ s).re := by
  have hρ := qof hδ htail hbound hs
  simp only [bYf, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linarith
theorem zvz {ρ : ℝ → ℝ} {δ s : ℝ}
    (hδ : δ < 1 / 4) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) (hs : |s| ≤ 1 / 2) :
    0 < (bYf ρ s * (Circle.exp (-(2 * Real.pi / 3 * s)) : ℂ)).re := by
  have hreal := qoa hδ htail hbound hs
  have hπ := Real.pi_pos
  have hs' := abs_le.mp hs
  have hangle : 2 * Real.pi / 3 * s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith
  have hcos := Real.cos_pos_of_mem_Ioo hangle
  have hsin : 0 ≤ s * Real.sin (2 * Real.pi / 3 * s) := by
    by_cases h : 0 ≤ s
    · exact mul_nonneg h (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
        nlinarith [hangle.2]))
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h)
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)) (by
            nlinarith [hangle.1]))
  have him : 0 ≤ (bYf ρ s).im * Real.sin (2 * Real.pi / 3 * s) := by
    simp only [bYf, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    nlinarith [Real.sqrt_nonneg (3 : ℝ), mul_nonneg (Real.sqrt_nonneg (3 : ℝ)) hsin]
  simpa only [Complex.mul_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, mul_neg, sub_neg_eq_add]
    using add_pos_of_pos_of_nonneg (mul_pos hreal hcos) him
theorem qob {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : δ < 1 / 4) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) (t : ℝ) :
    0 < (aFU ρ aP2 t *
      (Circle.exp (-(2 * Real.pi / 3 * t)) : ℂ)).re := by
  let j : ℤ := ⌊t + 1 / 2⌋
  have cku : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have cGq : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hs : |t - (j : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have zW : aP2 j * (Circle.exp (-(2 * Real.pi / 3 * t)) : ℂ) =
      (Circle.exp (-(2 * Real.pi / 3 * (t - j))) : ℂ) := by
    rw [aP2, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    ring
  rw [mpb]
  change 0 < (aP2 j * bYf ρ (t - j) * _).re
  rw [mul_right_comm, zW, mul_comm]
  exact zvz hδ htail hbound hs
theorem qn8 (ρ : ℝ → ℝ) :
    Periodic (aFU ρ aP2) 3 := by
  apply qnI ρ aP2 (3 : ℤ)
  intro j
  have he : (2 * Real.pi / 3) * ((j + 3 : ℤ) : ℝ) =
      (2 * Real.pi / 3) * j + 2 * Real.pi := by push_cast; ring
  simp only [aP2, he]
  exact congrArg Subtype.val (Circle.periodic_exp _)
theorem qn4 : Periodic aP2 3 := by
  intro j
  have he : (2 * Real.pi / 3) * ((j + 3 : ℤ) : ℝ) =
      (2 * Real.pi / 3) * j + 2 * Real.pi := by push_cast; ring
  simp only [aP2, he]
  exact congrArg Subtype.val (Circle.periodic_exp _)
noncomputable def deV (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ccB (LinearIsometryEquiv.refl ℝ ℂ)
    (2 * Real.pi / 3 * t, aFU ρ aP2 t)
theorem qn6 {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 1 / 4)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : Qi ℝ ∞ ρ) : Qi ℝ ∞ (aFU ρ aP2) := by
  have h := gNE (P := fun _ : ℝ => aP2)
    hδ (by linarith) htail hbound hρ (fun _ => contDiff_const)
  have hm : Qi ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
    contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using h.comp hm
theorem zvx {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (aqC : δ < 1 / 4)
    (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ)
    (hρ : Qi ℝ ∞ ρ) : Qi ℝ ∞ (deV ρ) := by
  have hγ := qn6 hδ aqC htail hbound hρ
  rw [contDiff_iff_contDiffAt]
  intro t
  have hmem : (2 * Real.pi / 3 * t, aFU ρ aP2 t) ∈
      {p : ℝ × ℂ | (LinearIsometryEquiv.refl ℝ ℂ).symm p.2 *
        (Circle.exp (-p.1) : ℂ) ∈ Complex.slitPlane} := by
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (qob
      aqC htail hbound t))
  exact ((mpc (LinearIsometryEquiv.refl ℝ ℂ)).contDiffAt
    ((j5n _).mem_nhds hmem)).comp t
      ((contDiff_const.mul contDiff_id).prodMk hγ).contDiffAt
theorem zvy (ρ : ℝ → ℝ) (t : ℝ) :
    deV ρ (t + 3) = deV ρ t + 2 * Real.pi := by
  have zW : (Circle.exp (-(2 * Real.pi / 3 * (t + 3))) : ℂ) =
      (Circle.exp (-(2 * Real.pi / 3 * t)) : ℂ) := by
    rw [show -(2 * Real.pi / 3 * (t + 3)) = -(2 * Real.pi / 3 * t) - 2 * Real.pi by ring]
    exact congrArg Subtype.val (Circle.periodic_exp.sub_eq _)
  simp only [deV, ccB,
    qn8 ρ t, zW]
  ring
theorem qn7 {ρ : ℝ → ℝ} {δ : ℝ}
    (hδ : δ < 1 / 4) (htail : ∀ t, δ ≤ |t| → ρ t = |t|)
    (hbound : ∀ t, |t| ≤ ρ t ∧ ρ t ≤ |t| + δ) (t : ℝ) :
    ‖aFU ρ aP2 t‖ ∈ Icc (1 / 4 : ℝ) 1 := by
  let j : ℤ := ⌊t + 1 / 2⌋
  let s : ℝ := t - j
  have cku : (j : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have cGq : t + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  rw [mpb, norm_mul]
  change ‖aP2 j‖ * ‖bYf ρ s‖ ∈ _
  rw [show ‖aP2 j‖ = 1 from Circle.norm_coe _, one_mul]
  have jD : ρ s ≤ 1 / 2 := qof hδ htail hbound hs
  have cOX : 0 ≤ ρ s := (abs_nonneg s).trans (hbound s).1
  have hsq : s ^ 2 ≤ (ρ s) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg s) cOX).mpr (hbound s).1
  have hnorm : ‖bYf ρ s‖ ^ 2 = (1 - 3 * ρ s / 2) ^ 2 + 3 * s ^ 2 / 4 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, bYf, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  constructor
  · have h := Complex.re_le_norm (bYf ρ s)
    simp only [bYf, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at h
    change 1 - 3 * ρ s / 2 ≤ ‖bYf ρ s‖ at h
    linarith
  · have ePk : (ρ s) ^ 2 ≤ ρ s := by nlinarith
    nlinarith [norm_nonneg (bYf ρ s)]
end Poincare.Manifold.kG.Plane
end
section
open Set Metric Function
open scoped ContDiff
namespace Poincare.Manifold.kG.Plane
theorem zu3
    {E : Type*} [Qf E] [Jd ℝ E]
    (e : ℂ ≃ₗᵢ[ℝ] E) (q0 : sphere (0 : E) 1)
    (T : Qe (ℝ × E) (ℝ × E))
    (hInv : Qq ℝ ∞ T.symm T.target)
    (hx : ∀ y ∈ T.target, (T.symm y).2 ≠ 0)
    {K : Set ℝ} (hK : Qn K) (c : ℝ → ℝ → E)
    (hc : Qi ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2))
    (hper : ∀ z, Periodic (c z) (2 * Real.pi))
    (htarget : ∀ z ∈ K, ∀ s ∈ Icc 0 (2 * Real.pi), (z, c z s) ∈ T.target)
    (r8 : ∀ z ∈ K, ∀ s : ℝ,
      bUw q0 T (z, c z s) = aSl e s)
    (hzero : ∀ z ∈ K, ∀ s ∈ Icc 0 (2 * Real.pi), coa T (z, c z s) = 0)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ n : ℕ, 3 ≤ n ∧
      let h : ℝ := 2 * Real.pi / n
      0 < h ∧ h < ε ∧
      (∀ z ∈ K, amq
        (ezs (c z) (fun i : Fin (n + 1) => h * (i.val : ℝ)))) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ ρ : ℝ → ℝ, Qi ℝ ∞ ρ →
        (∀ s, δ ≤ |s| → ρ s = |s|) →
        (∀ s, |s| ≤ ρ s ∧ ρ s ≤ |s| + δ) →
        (∀ s, |deriv ρ s| ≤ 1) →
        let G : ℝ → ℝ → E := fun z t =>
          aFU ρ (fun j : ℤ => c z (h * (j : ℝ))) (t / h)
        Qi ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
        (∀ z, Periodic (G z) (2 * Real.pi)) ∧
        ∀ z ∈ K, ∀ s ∈ Icc 0 (2 * Real.pi),
          ((z, s), G z s) ∈ cKP e q0 T ∧
          0 < fderiv ℝ (fun y : E => bBc e q0 T ((z, s), y)) (G z s)
            (deriv (G z) s) ∧ |coa T (z, G z s)| < A := by
  let C : ℝ × ℝ → E := fun p => c p.1 p.2
  let d : ℝ → ℝ → E := fun z t => fderiv ℝ C (z, t) (0, 1)
  have a6j : Qo (fun p : ℝ × ℝ => d p.1 p.2) :=
    ((hc.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hd (z t : ℝ) : HasDerivAt (c z) (d z t) t :=
    (hc.differentiable (by simp) (z, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
  obtain ⟨ηc, hηc, _, ahd⟩ := zvd e q0 T hInv hx hK
    hc.continuous.continuousOn (fun z _ t _ => hd z t) a6j.continuousOn htarget r8
  obtain ⟨ηp, hηp, _, mo⟩ := zvc e q0 T
    hInv hx hK hc.continuous.continuousOn (fun z _ t _ => hd z t)
    a6j.continuousOn htarget r8
  let W : Set (ℝ × E) := T.target ∩ coa T ⁻¹' Ioo (-A) A
  have hW : IsOpen W := (qnU T hInv hx).continuousOn.isOpen_inter_preimage
    T.open_target isOpen_Ioo
  let f : ℝ × ℝ → ℝ × E := fun p => (p.1, c p.1 p.2)
  have hf : Qo f := continuous_fst.prodMk hc.continuous
  have hS : Qn (f '' (K ×ˢ Icc 0 (2 * Real.pi))) :=
    (hK.prod isCompact_Icc).image hf
  have hSW : f '' (K ×ˢ Icc 0 (2 * Real.pi)) ⊆ W := by
    rintro y ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    refine ⟨htarget z hz s hs, ?_⟩
    change -A < coa T (z, c z s) ∧ coa T (z, c z s) < A
    rw [hzero z hz s hs]
    exact ⟨neg_neg_of_pos hA, hA⟩
  obtain ⟨ξ, hξ, hthick⟩ := hS.exists_thickening_subset_open hW hSW
  obtain ⟨ηh, hηh, _, aWf⟩ := qnT
    (l := 0) (u := 2 * Real.pi) hK hc.continuous.continuousOn
    (fun z _ t _ => hd z t) a6j.continuousOn hξ
  let η := min ε (min ηc (min ηp ηh))
  have hη : 0 < η := lt_min hε (lt_min hηc (lt_min hηp hηh))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 : ℝ) (2 * Real.pi / η))
  have hn2 : (2 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn3 : 3 ≤ n := by
    have : 2 < n := by exact_mod_cast hn2
    omega
  have hn0 : (0 : ℝ) < n := by linarith
  have : NeZero n := ⟨by omega⟩
  let h : ℝ := 2 * Real.pi / n
  have hh : 0 < h := div_pos (by positivity) hn0
  have hhη : h < η := by
    have hb := (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hn)
    exact (div_lt_iff₀ hn0).mpr (by simpa only [mul_comm] using hb)
  have hhε : h < ε := hhη.trans_le (min_le_left _ _)
  have hhc : h < ηc := hhη.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hhp : h < ηp := hhη.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hhh : h < ηh := hhη.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have p8 : h * (n : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hn0.ne'
  let s : Fin (n + 1) → ℝ := fun i => h * (i.val : ℝ)
  have hs : StrictMono s := fun i j hij =>
    mul_lt_mul_of_pos_left (by exact_mod_cast hij) hh
  have hs0 : s 0 = 0 := by simp only [s, Fin.val_zero, Nat.cast_zero, mul_zero]
  have hsN : s (Fin.last n) = 2 * Real.pi := p8
  have hsI (i : Fin (n + 1)) : s i ∈ Icc 0 (2 * Real.pi) := by
    rw [← hs0, ← hsN]
    exact ⟨hs.monotone (Fin.zero_le i), hs.monotone (Fin.le_last i)⟩
  have aIG (i : Fin n) : s i.succ - s i.castSucc < ηc := by
    change h * ((i.val + 1 : ℕ) : ℝ) - h * (i.val : ℝ) < ηc
    push_cast
    nlinarith
  refine ⟨n, hn3, hh, hhε, ?_, ?_⟩
  · intro z hz
    let p := ezs (c z) s
    let g : Fin n → ℝ → ℝ := fun i t =>
      bBc e q0 T ((z, s i.castSucc), p.edgePath ℝ i t)
    have aM0 : c z (2 * Real.pi) = c z 0 := (hper z).eq
    have u6 (i : Fin n) : p.edgePath ℝ i =
        AffineMap.lineMap (c z (s i.castSucc)) (c z (s i.succ)) :=
      qnW (c z) s (by simpa only [hsN, hs0] using aM0) i
    have hch (i : Fin n) := ahd z hz (s i.castSucc) (hsI i.castSucc)
      (s i.succ) (hsI i.succ) (hs (show i.castSucc < i.succ from Nat.lt_succ_self _))
      (aIG i)
    have hm (i : Fin n) : StrictMonoOn (g i) (Icc (0 : ℝ) 1) := by
      simpa only [g, u6] using (hch i).2.1
    have himg (i : Fin n) : g i '' Icc (0 : ℝ) 1 = Icc (s i.castSucc) (s i.succ) := by
      simpa only [g, u6] using (hch i).2.2
    have aMW (i : Fin n) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
        bUw q0 T (z, p.edgePath ℝ i t) = aSl e (g i t) :=
      (j5k e q0 T ((z, s i.castSucc), p.edgePath ℝ i t)).symm
    exact (zve e (c z)
      (fun y => bUw q0 T (z, y)) hn3 s hs hs0 hsN aM0 g hm himg aMW).1
  · intro δ hδ aqE ρ hρ htail hbound hder
    dsimp only
    have qnX := hρ.differentiable (by simp)
    have aeu (j : ℤ) : Qi ℝ ∞ (fun z => c z (h * (j : ℝ))) :=
      hc.comp (contDiff_id.prodMk contDiff_const)
    have hG := (gNE hδ aqE htail hbound hρ aeu).comp
      (contDiff_fst.prodMk (contDiff_snd.div_const h))
    refine ⟨hG, ?_, ?_⟩
    · intro z
      have hbase : Periodic (c z) (h * (n : ℝ)) := p8 ▸ hper z
      simpa only [p8] using zuU ρ (c z) hh.ne' hbase
    · intro z hz t ht
      have hdir := mo h hh hhp δ hδ aqE ρ qnX htail hbound hder z hz t ht
      refine ⟨hdir.1, hdir.2, ?_⟩
      have lZ := aWf h hh hhh δ hδ aqE ρ qnX htail hbound hder z hz t ht
      have hmem : (z, aFU ρ (fun j : ℤ => c z (h * (j : ℝ))) (t / h)) ∈ W := by
        apply hthick
        apply mem_thickening_iff.mpr
        refine ⟨f (z, t), ⟨(z, t), ⟨hz, ht⟩, rfl⟩, ?_⟩
        simpa only [f, dist_prod_same_left] using lZ.1
      exact abs_lt.mpr hmem.2
end Poincare.Manifold.kG.Plane
end
section
open Set
namespace amA
variable {X ι : Type*} [Qc X] [Finite ι]
  {F C K : Set X}
theorem abvQ
    (H : (F × Ioo (-1 : ℝ) 1) ≃ₜ C) (hC : IsOpen C)
    (hbase : ∀ s, (H (aT1 s) : X) = (s : X))
    (kH : ∀ z, (H z : X) ∈ K ↔ 0 ≤ (z.2 : ℝ))
    (S : ι → Set X) (acg : F = ⋃ i, S i)
    (hS : ∀ i, IsConnected (S i))
    (hopen : ∀ i, IsOpen ((Subtype.val : F → X) ⁻¹' S i))
    {x : X} (hx : x ∈ Kᶜ)
    (cW : frontier (connectedComponentIn Kᶜ x) ⊆ F)
    (hne : (frontier (connectedComponentIn Kᶜ x)).Nonempty) :
    ∃ J : Finset ι, J.Nonempty ∧
      frontier (connectedComponentIn Kᶜ x) = ⋃ i ∈ J, S i ∧
      ∀ i ∈ J, ∃ U : Set X, IsOpen U ∧ S i ⊆ U ∧ U ⊆ C ∧
        ∀ y ∈ U, y ∈ (connectedComponentIn Kᶜ x)ᶜ ↔ y ∈ K := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have aiE (i : ι) :
      ∃ U : Set X, IsOpen U ∧ S i ⊆ U ∧ U ⊆ C ∧
        ∃ q ∈ Kᶜ, S i ⊆ frontier (connectedComponentIn Kᶜ q) ∧
          ∀ z ∈ Kᶜ,
            ((frontier (connectedComponentIn Kᶜ z) ∩ S i).Nonempty ↔
              connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ q) ∧
            (connectedComponentIn Kᶜ z = connectedComponentIn Kᶜ q →
              ∀ y ∈ U, y ∈ (connectedComponentIn Kᶜ z)ᶜ ↔ y ∈ K) := by
    have m05 : S i ⊆ F := by
      rw [acg]
      exact subset_iUnion S i
    obtain ⟨U, hU, hSU, hUC, G, _, hGb, hGs⟩ :=
      abvG H hC hbase kH m05 (hopen i)
    have hSK : S i ⊆ K := by
      intro y hy
      have hm := (hGs (aT1 (⟨y, hy⟩ : S i))).mpr le_rfl
      simpa only [hGb] using hm
    obtain ⟨q, hq, ihF, ao3⟩ :=
      abvI G hU hGb hGs (hS i) hSK
    exact ⟨U, hU, hSU, hUC, q, hq, ihF, ao3⟩
  choose U hU hSU hUC q hq hSq ao3 using aiE
  let J : Finset ι := Finset.univ.filter fun i =>
    connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ (q i)
  have hJ (i : ι) : i ∈ J ↔
      connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ (q i) := by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
  have duO : frontier (connectedComponentIn Kᶜ x) = ⋃ i ∈ J, S i := by
    apply Subset.antisymm
    · intro y hy
      have hyF := cW hy
      rw [acg] at hyF
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hyF
      have hi : i ∈ J := (hJ i).mpr ((ao3 i x hx).1.mp ⟨y, hy, hyi⟩)
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hyi⟩⟩
    · intro y hy
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      rw [(hJ i).mp hi]
      exact hSq i hyi
  refine ⟨J, ?_, duO, ?_⟩
  · obtain ⟨y, hy⟩ := hne
    rw [duO] at hy
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp hy
    exact ⟨i, hi⟩
  · intro i hi
    exact ⟨U i, hU i, hSU i, hUC i, (ao3 i x hx).2 ((hJ i).mp hi)⟩
end amA
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qf E] [Qk ℝ E] [Qv E]
  (K : SimplicialComplex ℝ E)
noncomputable def cVS {u v : K.vertices}
    (h : K.lJ.pZ.Adj u v) :
    Path (⟨u, K.vertices_subset_space u.property⟩ : K.space)
      ⟨v, K.vertices_subset_space v.property⟩ :=
  Path.cU9 K.space _ _ (by
    have n8 := h.2
    change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
      at n8
    have he : ({(u : E), (v : E)} : Finset E) ∈ K.faces := by
      simpa only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
        using n8
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] using
      K.convexHull_subset_space he)
theorem aa2r {u v : K.vertices}
    (h : K.lJ.pZ.Adj u v) :
    K.cVS h.symm = (K.cVS h).symm := by
  ext t
  change Path.segment (v : E) (u : E) t = (Path.segment (u : E) (v : E)).symm t
  exact congrArg (fun p : Path (v : E) (u : E) => p t)
    (Path.segment_symm (u : E) (v : E)).symm
noncomputable def bBq {u v : K.vertices}
    (w : K.lJ.pZ.Walk u v) :
    Path (⟨u, K.vertices_subset_space u.property⟩ : K.space)
      ⟨v, K.vertices_subset_space v.property⟩ :=
  w.bpC (fun x : K.vertices => (⟨x, K.vertices_subset_space x.property⟩ : K.space))
    (fun h => K.cVS h)
end Geometry.SimplicialComplex
end
section
open Set Metric Topology
open scoped unitInterval
namespace PoincareMT.aY.dO
open PoincareMT Poincare.Manifold.kG
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
theorem iSp :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk acZ) ≠ 1 := by
  intro alR
  have aag : acZ.Homotopic (Path.refl ajf) :=
    Path.Homotopic.Quotient.eq.mp alR
  let p : Path (asV 0) (asV 0) := {
    toFun := fun t ↦ asV (t : ℝ)
    continuous_toFun := cvV.continuous.comp continuous_subtype_val
    source' := rfl
    target' := by simpa using iIw 0 }
  obtain ⟨gamma, kN⟩ := iSq p
  have hbase : gamma ajf = asV 0 := by
    simpa using kN 0
  have ecN := aag.map gamma
  have hleft : (acZ.map gamma.continuous).toContinuousMap = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact kN t
  have hright : ((Path.refl ajf).map gamma.continuous).toContinuousMap =
      ContinuousMap.const unitInterval (asV 0) := by
    apply ContinuousMap.ext
    intro t
    exact hbase
  change (acZ.map gamma.continuous).toContinuousMap.HomotopicRel
    ((Path.refl ajf).map gamma.continuous).toContinuousMap {0, 1} at ecN
  rw [hleft, hright] at ecN
  have hlift := c17.liftPath_apply_one_eq_of_homotopicRel
    ecN 0 rfl rfl
  have aa83 : (fun t : unitInterval ↦ (t : ℝ)) =
      c17.liftPath p.toContinuousMap 0 rfl :=
    (c17.eq_liftPath_iff rfl).mpr
      ⟨continuous_subtype_val, rfl, rfl⟩
  have jML : c17.liftPath
      (ContinuousMap.const unitInterval (asV 0)) 0 rfl =
        ContinuousMap.const unitInterval (0 : ℝ) :=
    c17.liftPath_const rfl
  rw [← aa83, jML] at hlift
  exact one_ne_zero hlift
theorem mS3
    {Y : Type*} [Qc Y]
    (gamma : C(Q2, Y)) (retract : C(Y, Q2))
    (hleft : ∀ x, retract (gamma x) = x) :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (acZ.map gamma.continuous)) ≠ 1 := by
  intro alR
  have aag : (acZ.map gamma.continuous).Homotopic
      (Path.refl (gamma ajf)) := Path.Homotopic.Quotient.eq.mp alR
  have h := aag.map retract
  have abf : ((acZ.map gamma.continuous).map retract.continuous).toContinuousMap =
      acZ.toContinuousMap := ContinuousMap.ext (fun t ↦ hleft (acZ t))
  have hconst : ((Path.refl (gamma ajf)).map retract.continuous).toContinuousMap =
      (Path.refl ajf).toContinuousMap :=
    ContinuousMap.ext (fun _ ↦ hleft ajf)
  change ((acZ.map gamma.continuous).map retract.continuous).toContinuousMap.HomotopicRel
    ((Path.refl (gamma ajf)).map retract.continuous).toContinuousMap {0, 1} at h
  rw [abf, hconst] at h
  exact iSp (Path.Homotopic.Quotient.eq.mpr h)
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "Q" => sphere (0 : V2) 1
def aK2 : Polygon V2 4 :=
  ⟨fun i => (bQS i : V2)⟩
private theorem q7L (x : V2) :
    x ∈ Q ↔ (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧ ∃ i, x i = -1 ∨ x i = 1 := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro hx
    have hb (i : Fin 2) : ‖x i‖ ≤ 1 := hx ▸ norm_le_pi_norm x i
    refine ⟨fun i => abs_le.mp (hb i), ?_⟩
    obtain ⟨i, hi⟩ := (IsGreatest.pi_norm x).1
    rw [hx] at hi
    refine ⟨i, ?_⟩
    change |x i| = 1 at hi
    rcases le_total 0 (x i) with h | h
    · rw [abs_of_nonneg h] at hi
      exact Or.inr hi
    · rw [abs_of_nonpos h] at hi
      exact Or.inl (by linarith)
  · rintro ⟨hb, i, hi⟩
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (fun i => abs_le.mpr (hb i))
    · have hn := norm_le_pi_norm x i
      rcases hi with hi | hi <;> simpa only [hi, norm_neg, norm_one] using hn
theorem fvl : Function.Injective aK2 := by
  intro i j hij
  have hzero := congrFun hij 0
  have hone := congrFun hij 1
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | exfalso
      first
      | exact (show (-1 : ℝ) ≠ 1 by norm_num) hzero
      | exact (show (1 : ℝ) ≠ -1 by norm_num) hzero
      | exact (show (-1 : ℝ) ≠ 1 by norm_num) hone
      | exact (show (1 : ℝ) ≠ -1 by norm_num) hone
theorem a7i : aK2.vH := by
  intro i j x hx
  by_cases hij : i = j
  · subst j
    rw [inter_self, ← aK2.brM]
    exact hx.1
  obtain ⟨a, ha, hax⟩ := hx.1
  obtain ⟨b, hb, hbx⟩ := hx.2
  have heq := hax.trans hbx.symm
  have hzero := congrFun heq 0
  have hone := congrFun heq 1
  rw [← hax]
  apply subset_convexHull ℝ _
  simp only [mem_inter_iff, Polygon.aq4, Finset.coe_pair,
    mem_insert_iff, mem_singleton_iff]
  fin_cases i <;> fin_cases j <;> norm_num at hij
  all_goals
    norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
      AffineMap.lineMap_apply_module] at hzero hone
  all_goals try (exfalso; linarith [ha.1, ha.2, hb.1, hb.2])
  all_goals
    constructor <;>
      first
      | left
        ext k
        fin_cases k <;>
          norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
            AffineMap.lineMap_apply_module] <;> linarith
      | right
        ext k
        fin_cases k <;>
          norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
            AffineMap.lineMap_apply_module] <;> linarith
theorem bD9 : aK2.boundary ℝ = Q := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hx
    apply (q7L _).mpr
    constructor
    · intro k
      fin_cases i <;> fin_cases k <;> constructor <;>
        norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module] <;> linarith [ht.1, ht.2]
    · fin_cases i
      · refine ⟨1, Or.inl ?_⟩
        norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
        ring
      · refine ⟨0, Or.inr ?_⟩
        norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
      · refine ⟨1, Or.inr ?_⟩
        norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
      · refine ⟨0, Or.inl ?_⟩
        norm_num [aK2, bQS, finRotate_apply, Fin.add_def,
          AffineMap.lineMap_apply_module]
        ring
  · intro hx
    obtain ⟨hb, i, hi⟩ := (q7L x).mp hx
    apply mem_iUnion.mpr
    fin_cases i
    · rcases hi with hi | hi
      · refine ⟨(3 : Fin 4), (1 - x 1) / 2,
          ⟨by linarith [(hb 1).2], by linarith [(hb 1).1]⟩, ?_⟩
        change x 0 = -1 at hi
        change AffineMap.lineMap (![-1, 1] : V2) ![-1, -1] ((1 - x 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
      · refine ⟨(1 : Fin 4), (x 1 + 1) / 2,
          ⟨by linarith [(hb 1).1], by linarith [(hb 1).2]⟩, ?_⟩
        change x 0 = 1 at hi
        change AffineMap.lineMap (![1, -1] : V2) ![1, 1] ((x 1 + 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
    · rcases hi with hi | hi
      · refine ⟨(0 : Fin 4), (x 0 + 1) / 2,
          ⟨by linarith [(hb 0).1], by linarith [(hb 0).2]⟩, ?_⟩
        change x 1 = -1 at hi
        change AffineMap.lineMap (![-1, -1] : V2) ![1, -1] ((x 0 + 1) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
      · refine ⟨(2 : Fin 4), (1 - x 0) / 2,
          ⟨by linarith [(hb 0).2], by linarith [(hb 0).1]⟩, ?_⟩
        change x 1 = 1 at hi
        change AffineMap.lineMap (![1, 1] : V2) ![-1, 1] ((1 - x 0) / 2) = x
        ext k
        fin_cases k <;>
          norm_num [AffineMap.lineMap_apply_module] <;> linarith
end PoincareMT.aY.dO
end
section
open Set
namespace Geometry
theorem abgX
    {E : Type*} [Qf E] [Qk ℝ E]
    (A : AffineSubspace ℝ E) (l : List E) (f : E → E) (T : Set E)
    (kO : ∀ (p : List E) (v : E) (q : List E), l = p ++ v :: q →
      ∀ S : Finset E, (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} →
        ¬A ≤ affineSpan ℝ (S : Set E) → f v ∉ affineSpan ℝ (S : Set E))
    (s t : Finset E) (hfree : ∃ v ∈ l, v ∈ s)
    (nT : ∀ w ∈ s, w ∉ l → f w ∈ T)
    (ht : (t : Set E) ⊆ T)
    (hsA : ∀ w ∈ s, f w ∈ A) (htA : ∀ w ∈ t, w ∈ A) :
    affineSpan ℝ (f '' (s : Set E) ∪ (t : Set E)) = A ∨
      Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' (s : Set E))))
        (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨p, v, q, he, hv, hq⟩ := l.q8e (s : Set E) hfree
  let S : Finset E := (s.erase v).image f ∪ t
  have iUx : (S : Set E) ⊆ f '' (s : Set E) ∪ (t : Set E) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Or.inl (mem_image_of_mem f (Finset.mem_erase.mp hw).2)
    · exact Or.inr hy
  by_cases htop : A ≤ affineSpan ℝ (S : Set E)
  · left
    apply le_antisymm
    · apply affineSpan_le.mpr
      intro y hy
      rcases hy with ⟨z, hz, rfl⟩ | hz
      · exact hsA z hz
      · exact htA y hz
    · exact htop.trans (affineSpan_mono ℝ iUx)
  · right
    have hST : (S : Set E) ⊆ T ∪ f '' {w | w ∈ p} := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
        have hwv := Finset.mem_erase.mp hw
        by_cases hwl : w ∈ l
        · have hwp : w ∈ p := by
            rw [he] at hwl
            rcases List.mem_append.mp hwl with hp | hq'
            · exact hp
            · rcases List.mem_cons.mp hq' with f94 | hwq
              · exact (hwv.1 f94).elim
              · exact (hq w hwq hwv.2).elim
          exact Or.inr ⟨w, hwp, rfl⟩
        · exact Or.inl (nT w hwv.2 hwl)
      · exact Or.inl (ht hy)
    have dEL := kO p v q he S hST htop
    apply AffineSubspace.q8f
      (mem_image_of_mem f hv)
    intro hmem
    apply dEL
    apply affineSpan_mono ℝ ?_ hmem
    rintro y (⟨⟨w, hw, rfl⟩, hne⟩ | hy)
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_erase.mpr ⟨?_, hw⟩, rfl⟩
      intro f94
      exact hne (congrArg f f94)
    · exact Finset.mem_union.mpr (Or.inr hy)
end Geometry
end
section
open Set
namespace AffineMap
variable {E F : Type*} [Qf E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
theorem bYI (a : E →ᵃ[ℝ] F) {C : Set E}
    (hC : Convex ℝ C) (hne : C.Nonempty) (ha : InjOn a C) :
    InjOn a (affineSpan ℝ C) := by
  have heq (x y : E) : a x = a y ↔ a.linear x = a.linear y := by
    have hd (z : E) : a z = a.linear z + a 0 := congrFun a.decomp z
    rw [hd x, hd y, add_right_cancel_iff]
  have hl : InjOn a.linear C := fun x hx y hy h => ha hx hy ((heq x y).mpr h)
  have hspan := a.linear.bYI hC hne hl
  exact fun x hx y hy h => hspan hx hy ((heq x y).mp h)
theorem c4o {ι : Type*} (a : E →ᵃ[ℝ] F)
    {p : ι → E} (hp : Qz ℝ p)
    (ha : InjOn a (convexHull ℝ (range p))) : Qz ℝ (a ∘ p) := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact affineIndependent_of_subsingleton ℝ _
  | inr h =>
    have hspan := a.bYI (convex_convexHull ℝ _)
      (range_nonempty p).convexHull ha
    rw [affineSpan_convexHull] at hspan
    exact hp.rMP a hspan
end AffineMap
end
section
open Set Geometry
namespace bnj
variable {ι : Type*} [Fintype ι] [Qv ι]
theorem ac25 (s : Finset ι) :
    aSo s = dKH s '' stdSimplex ℝ s := by
  apply Subset.antisymm
  · intro q hq
    let r : s → ℝ := fun i => q i
    have he : dKH s r = q := by
      ext i
      by_cases hi : i ∈ s
      · exact kv1 s r hi
      · rw [i42 s r hi, hq.2 i hi]
    refine ⟨r, ⟨fun i => hq.1.1 i, ?_⟩, he⟩
    rw [← rNA s r, he]
    exact hq.1.2
  · rintro _ ⟨q, hq, rfl⟩
    exact ac26 s (le_refl (0 : ℝ)) hq
omit [Fintype ι] in
theorem ac27 (s : Finset ι) (i : s) :
    dKH s (Pi.single i 1) = Pi.single i.val 1 := by
  ext j
  by_cases hj : j ∈ s
  · rw [kv1 s _ hj]
    simp only [Pi.single_apply, Subtype.ext_iff]
  · rw [i42 s _ hj]
    have hne : i.val ≠ j := fun he => hj (he ▸ i.property)
    simp [hne]
theorem f5x (s : Finset ι) :
    aSo s = convexHull ℝ ((fun i : ι => Pi.single i (1 : ℝ)) '' (s : Set ι)) := by
  rw [ac25, ← convexHull_rangle_single_eq_stdSimplex ℝ s]
  change (dKH s).toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, ← range_comp]
  congr 1
  ext q
  change (∃ i : s, dKH s (Pi.single i 1) = q) ↔ ∃ i ∈ s, Pi.single i 1 = q
  simp only [ac27, Subtype.exists, exists_prop]
variable {E : Type*} [Qf E] [Qk ℝ E]
noncomputable def bQ8 (v : ι → E) : (ι → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)
omit [Qv ι] in
theorem nlY (v : ι → E) (q : ι → ℝ) :
    bQ8 v q = ∑ i, q i • v i := by
  simp only [bQ8, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply]
theorem km8 (v : ι → E) (i : ι) : bQ8 v (Pi.single i 1) = v i := by
  simp [nlY, Pi.single_apply, ite_smul]
omit [Qv ι] in
theorem dY3 (v : ι → E) (s : Finset ι) :
    bQ8 v '' aSo s = convexHull ℝ (v '' (s : Set ι)) := by
  classical
  rw [f5x]
  change (bQ8 v).toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull, image_image]
  change convexHull ℝ ((fun i => bQ8 v (Pi.single i 1)) '' (s : Set ι)) = _
  simp only [km8]
end bnj
namespace Geometry.SimplicialComplex
open bnj
variable {E : Type*} [Qf E] [Qk ℝ E]
theorem nkd (K : SimplicialComplex ℝ E) [Fintype K.vertices] :
    bQ8 ((↑) : K.vertices → E) ''
      K.lJ.toPreAbstractSimplicialComplex.asf = K.space := by
  classical
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_iUnion₂.mp hq
    refine mem_space_iff.mpr ⟨s.map (Function.Embedding.subtype _), hs, ?_⟩
    rw [Finset.coe_map, Function.Embedding.coe_subtype,
      ← dY3 ((↑) : K.vertices → E) s]
    exact mem_image_of_mem _ hqs
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx
    obtain ⟨s, hs, he⟩ := K.gUE ▸ ht
    rw [he, ← dY3 ((↑) : K.vertices → E) s] at hxt
    obtain ⟨q, hq, rfl⟩ := hxt
    exact ⟨q, mem_iUnion₂.mpr ⟨s, hs, hq⟩, rfl⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
namespace bnj
variable {ι : Type*} [Fintype ι] [Qv ι]
omit [Fintype ι] in
theorem g0H (s : Finset ι) (q : ι → ℝ) (i : ι) :
    cFr s 0 q i = if i ∈ s then q i / (∑ j ∈ s, q j) else 0 := by
  simp only [cFr, e5S, sub_zero, mul_zero, sub_zero,
    zero_add, mul_one]
theorem rNI (s : Finset ι) {q : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i) (hm : 0 < ∑ i ∈ s, q i) :
    cFr s 0 q ∈ aSo s := by
  refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [g0H]
    split_ifs
    · exact div_nonneg (hq i) hm.le
    · exact le_refl _
  · have he : (∑ i, cFr s 0 q i) = ∑ i ∈ s, cFr s 0 q i := by
      symm
      apply Fintype.sum_subset
      intro i hi
      by_contra his
      exact hi (by simp [g0H, his])
    rw [he]
    exact acOi s 0 q (by simpa [e5S] using hm.ne')
  · intro i hi
    simp [g0H, hi]
omit [Fintype ι] in
theorem ac3A (s : Finset ι) {q : ι → ℝ} {i : ι}
    (hi : q i = 0) : cFr s 0 q i = 0 := by
  simp [g0H, hi]
theorem nmu {s t : Finset ι} {q : ι → ℝ}
    (hq : q ∈ aSo t) (hm : 0 < ∑ i ∈ s, q i) :
    cFr s 0 q ∈ aSo t :=
  ⟨(rNI s hq.1.1 hm).1,
    fun i hi => ac3A s (hq.2 i hi)⟩
omit [Fintype ι] in
theorem ac3c (s : Finset ι) :
    ContinuousOn (cFr s 0) {q | (∑ i ∈ s, q i) ≠ 0} := by
  apply continuousOn_pi.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [g0H, if_pos hi]
    exact (continuous_apply i).continuousOn.div
      (continuous_finsetSum s (fun j _ => continuous_apply j)).continuousOn (fun _ h => h)
  · simp only [g0H, if_neg hi]
    exact continuousOn_const
end bnj
end
section
open Set
namespace Polygon
variable {E : Type*} [Qf E] [Qk ℝ E] {N : ℕ}
theorem nmw (P : Polygon E (N + 3)) {x : E}
    (hx : x ∈ P.boundary ℝ) :
    ∃ (i : Fin (N + 3)) (t : ℝ), t ∈ Ico (0 : ℝ) 1 ∧
      AffineMap.lineMap (P i) (P (finRotate (N + 3) i)) t = x := by
  obtain ⟨i, t, ht, htx⟩ := mem_iUnion.mp hx
  by_cases ht1 : t = 1
  · refine ⟨finRotate (N + 3) i, 0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
    rw [AffineMap.lineMap_apply_zero]
    simpa only [ht1, AffineMap.lineMap_apply_one] using htx
  · exact ⟨i, t, ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, htx⟩
theorem acUP (P : Polygon E (N + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {a b : E} (ha : a ∈ P.boundary ℝ) (hb : b ∈ P.boundary ℝ) :
    ∃ (M : ℕ) (Q : Polygon E (M + 3)), Q.vH ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      a ∈ range Q ∧ b ∈ range Q := by
  classical
  obtain ⟨i, r, hr, hra⟩ := P.nmw ha
  obtain ⟨j, s, hs, hsb⟩ := P.nmw hb
  let T : Finset ℝ := {0, 1, r, s}
  have hT : (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hr.1, hr.2.le⟩
    · exact ⟨hs.1, hs.2.le⟩
  obtain ⟨m, t, ht, ht0, ht1, fuc, _⟩ :=
    T.iUL zero_lt_one hT (by simp [T]) (by simp [T])
  have hmarked (k : Fin (N + 3)) {z : ℝ} (hz : z ∈ T) (hz1 : z < 1) :
      AffineMap.lineMap (P k) (P (finRotate (N + 3) k)) z ∈ range (P.bNB t) := by
    obtain ⟨l, hl⟩ := fuc.symm ▸ (show z ∈ (T : Set ℝ) from hz)
    have hlast : l ≠ Fin.last (m + 1) := by
      intro h
      rw [h, ht1] at hl
      exact hz1.ne hl.symm
    obtain ⟨q, hq⟩ := Fin.eq_castSucc_of_ne_last hlast
    refine ⟨finProdFinEquiv (k, q), ?_⟩
    rw [P.duC, hq, hl]
  have hex : ∃ (L : ℕ) (Q : Polygon E L), 3 ≤ L ∧ Q.vH ∧
      Function.Injective Q ∧ Q.boundary ℝ = P.boundary ℝ ∧
      a ∈ range Q ∧ b ∈ range Q := by
    refine ⟨(N + 3) * (m + 1), P.bNB t, ?_,
      P.gVh hP hinj t ht ht0 ht1,
      P.gVi hP hinj t ht ht0 ht1,
      P.gVj t ht ht0 ht1, ?_, ?_⟩
    · have hmul : N + 3 ≤ (N + 3) * (m + 1) := by
        simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N + 3) (by omega : 1 ≤ m + 1)
      omega
    · exact hra ▸ hmarked i (by simp [T]) hr.2
    · exact hsb ▸ hmarked j (by simp [T]) hs.2
  obtain ⟨L, Q, hL, hQ⟩ := hex
  obtain ⟨M, hM⟩ : ∃ M, L = M + 3 := ⟨L - 3, by omega⟩
  subst L
  exact ⟨M, Q, hQ⟩
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qv E]
theorem rmb (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hAq : A q = 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (k9 : ∀ e ∈ K.faces, A.aJR e →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2)
    (e : K.cXi A) :
    ((K.du9 A q).neighborSet (some e)).ncard = 2 := by
  classical
  obtain ⟨t, u, htu, hset⟩ := Set.ncard_eq_two.mp
    (k9 e.val e.property.1 e.property.2)
  have ht : t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t := by
    change t ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert _ _
  have hu : u ∈ K.faces ∧ u.card = 3 ∧ e.val ⊆ u := by
    change u ∈ {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t}
    rw [hset]
    exact mem_insert_of_mem _ (mem_singleton _)
  obtain ⟨v, hv, njs⟩ := K.rHd
    A hAq hzero e ht.1 ht.2.1 ht.2.2
  obtain ⟨w, hw, njt⟩ := K.rHd
    A hAq hzero e hu.1 hu.2.1 hu.2.2
  have hvw : v ≠ w := by
    intro h
    subst w
    exact htu (hv.symm.trans hw)
  have ccA : (K.du9 A q).neighborSet (some e) = {v, w} := by
    ext k
    rw [SimpleGraph.mem_neighborSet, K.acLr]
    constructor
    · intro hk
      have i3Z : e.val ∪ K.kuk A q k ∈
          {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e.val ⊆ t} :=
        ⟨hk.1, hk.2, Finset.subset_union_left⟩
      rw [hset] at i3Z
      rcases mem_insert_iff.mp i3Z with hkt | hku
      · exact Or.inl (njs k hkt)
      · exact Or.inr (njt k (mem_singleton_iff.mp hku))
    · rintro (rfl | rfl)
      · rw [hv]
        exact ⟨ht.1, ht.2.1⟩
      · rw [hw]
        exact ⟨hu.1, hu.2.1⟩
  rw [ccA]
  exact ncard_pair hvw
theorem abPE (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) {q : E} (hAq : A q = 0)
    (hzero : ∀ v ∈ K.vertices, A v = 0 → v = q)
    (k9 : ∀ e ∈ K.faces, A.aJR e →
      {t : Finset E | t ∈ K.faces ∧ t.card = 3 ∧ e ⊆ t}.ncard = 2) :
    Even ((K.du9 A q).neighborSet none).ncard := by
  classical
  let := (K.rma A hK).fintype
  let G := K.du9 A q
  have hdeg (v : Option (K.cXi A)) :
      (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact G.card_neighborSet_eq_degree v
  rw [hdeg]
  by_contra h
  obtain ⟨w, hw, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree none
    (Nat.not_even_iff_odd.mp h)
  cases w with
  | none => exact hw rfl
  | some e =>
    have he : G.degree (some e) = 2 := by
      rw [← hdeg]
      exact K.rmb A hAq hzero k9 e
    rw [he] at hodd
    exact (Nat.not_odd_iff_even.mpr even_two) hodd
end Geometry.SimplicialComplex
end
section
open Set NormedSpace
open scoped unitInterval
namespace AbstractSimplicialComplex
variable {ι E : Type*} [Qf E] [Qk ℝ E]
abbrev cjr (A : Qs ι) (s : Set ι) (w : ι → E) :=
  {v : A.aKx E // EqOn v.val w s}
abbrev dhP (A : Qs ι) (s : Set ι) (w : ι → E) :=
  {v : A.cjq E // EqOn v.val.val w s}
variable {A : Qs ι} {s : Set ι} {w : ι → E}
noncomputable def cjr.normalized (hw : ∀ i ∈ s, ‖w i‖ = 1)
    (v : A.cjr s w) : A.dhP s w :=
  ⟨⟨v.val.normalized, v.val.acIn⟩, by
    intro i hi
    change NormedSpace.normalize (v.val.val i) = w i
    rw [v.property hi, normalize_eq_self_of_norm_eq_one (hw i hi)]⟩
def dhP.toFixedRadial (v : A.dhP s w) :
    A.cjr s w := ⟨v.val.val, v.property⟩
theorem cjr.kt2 (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    Qo (cjr.normalized hw :
      A.cjr s w → A.dhP s w) :=
  ((aKx.kt2.comp continuous_subtype_val).subtype_mk _).subtype_mk _
theorem dhP.acJe :
    Qo (dhP.toFixedRadial :
      A.dhP s w → A.cjr s w) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
noncomputable def cjr.interpolate (hw : ∀ i ∈ s, ‖w i‖ = 1)
    (t : I) (v : A.cjr s w) : A.cjr s w :=
  ⟨v.val.interpolate t, by
    intro i hi
    change (1 - (t : ℝ)) • v.val.val i + (t : ℝ) • NormedSpace.normalize (v.val.val i) = w i
    rw [v.property hi, normalize_eq_self_of_norm_eq_one (hw i hi), ← add_smul]
    simp⟩
theorem cjr.niH (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    Qo (fun tv : I × A.cjr s w => tv.2.interpolate hw tv.1) :=
  (aKx.niH.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
noncomputable def acJf (A : Qs ι)
    (s : Set ι) (w : ι → E) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    ContinuousMap.HomotopyEquiv (A.cjr s w) (A.dhP s w) := by
  let f : C(A.cjr s w, A.dhP s w) :=
    ⟨cjr.normalized hw, cjr.kt2 hw⟩
  let g : C(A.dhP s w, A.cjr s w) :=
    ⟨dhP.toFixedRadial, dhP.acJe⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id (A.cjr s w)) (g.comp f) :=
    { toFun := fun tv => tv.2.interpolate hw tv.1
      continuous_toFun := cjr.niH hw
      map_zero_left := fun v => Subtype.ext v.val.acIq
      map_one_left := fun v => Subtype.ext v.val.interpolate_one }
  refine ⟨f, g, ⟨H.symm⟩, ?_⟩
  have heq : f.comp g = ContinuousMap.id (A.dhP s w) := by
    apply ContinuousMap.ext
    intro v
    exact Subtype.ext (Subtype.ext (v.val.val.acIo v.val.property))
  rw [heq]
theorem abUj (A : Qs ι)
    (s : Set ι) (w : ι → E) (hw : ∀ i ∈ s, ‖w i‖ = 1) :
    ContractibleSpace (A.cjr s w) ↔
      ContractibleSpace (A.dhP s w) :=
  (acJf A s w hw).contractibleSpace_iff
end AbstractSimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Qv E]
private theorem kuh (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    {e f g : K.cpa A} {t : Finset E} (ht : t.card = 3)
    (het : e.val ⊆ t) (hft : f.val ⊆ t) (hgt : g.val ⊆ t) (hne : e ≠ f) :
    g = e ∨ g = f :=
  ((e.property.2).rG2 f.property.2 g.property.2 ht het hft hgt
    (fun h => hne (Subtype.ext h))).imp Subtype.ext Subtype.ext
theorem qRn (K : SimplicialComplex ℝ E) (A : E →ᵃ[ℝ] ℝ)
    (hreg : ∀ v ∈ K.vertices, A v ≠ 0) {e f g k : K.cpa A}
    (hef : (K.dtv A).Adj e f) (hgk : (K.dtv A).Adj g k) :
    segment ℝ (K.cpb A hreg e) (K.cpb A hreg f) ∩
      segment ℝ (K.cpb A hreg g) (K.cpb A hreg k) ⊆
        convexHull ℝ (({K.cpb A hreg e,
          K.cpb A hreg f} : Set E) ∩
          {K.cpb A hreg g, K.cpb A hreg k}) := by
  obtain ⟨t, ht, htcard, het, hft, eyh⟩ := K.kec A hreg hef
  obtain ⟨u, hu, hucard, hgu, hku, acKW⟩ := K.kec A hreg hgk
  intro x hx
  by_cases htu : t = u
  · subst u
    rcases kuh K A htcard het hft hgu hef.1 with rfl | rfl <;>
      rcases kuh K A htcard het hft hku hef.1 with rfl | rfl
    · exact (hgk.1 rfl).elim
    · simpa only [inter_self, convexHull_pair] using hx.1
    · simpa only [Set.pair_comm, inter_self, convexHull_pair] using hx.1
    · exact (hgk.1 rfl).elim
  · have hxt := hx.1
    have hxu := hx.2
    rw [eyh] at hxt
    rw [acKW] at hxu
    obtain ⟨q, hq, hqK, hqt, hqu, hpoint⟩ :=
      K.acKX A hreg ht hu htcard hucard htu
        hxt.1 hxu.1 hxt.2
    have cfr : ∀ v ∈ q, A v ≠ 0 := fun v hv => hreg v
      (K.down_closed hqK (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
    let q' : K.cpa A := ⟨q, hqK,
      (A.dtw q cfr).mp hq⟩
    have hxq : x = K.cpb A hreg q' := hpoint.symm
    rw [hxq]
    apply subset_convexHull ℝ _
    constructor
    · rcases kuh K A htcard het hft (g := q') hqt hef.1 with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
    · rcases kuh K A hucard hgu hku (g := q') hqu hgk.1 with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qf E] [Qk ℝ E] [Qv E]
omit [Qv E] in
theorem asy (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) : K.vertices.Finite :=
  hfinite.preimage Finset.singleton_injective.injOn
theorem fvP (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (u v : K.vertices)
    (hu : u.val ∈ s) (hv : v.val ∈ s) :
    K.lJ.pZ.Reachable u v := by
  by_cases huv : u = v
  · exact huv ▸ SimpleGraph.Reachable.refl u
  · apply SimpleGraph.Adj.reachable
    refine ⟨huv, ?_⟩
    change ({u, v} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces
    simp only [Finset.map_insert, Finset.map_singleton, Function.Embedding.coe_subtype]
    exact K.down_closed hs (by simpa only [Finset.insert_subset_iff,
      Finset.singleton_subset_iff] using And.intro hu hv) (Finset.insert_nonempty _ _)
variable [FiniteDimensional ℝ E]
theorem kiP (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (hc : IsPreconnected K.space) :
    K.lJ.pZ.Preconnected := by
  classical
  intro u v
  let G := K.lJ.pZ
  let r : E → ℝ := fun x => if hx : x ∈ K.vertices then
    if G.Reachable u ⟨x, hx⟩ then 0 else 1 else 0
  have hr (x : K.vertices) : r x = if G.Reachable u x then 0 else 1 := by
    simp only [r, dif_pos x.property]
  have lnJ : ∀ x, r x ∈ ({0, 1} : Set ℝ) := by
    intro x
    dsimp only [r]
    split_ifs <;> simp
  obtain ⟨f, hf, hfv⟩ := K.cMj r
  have bFy : MapsTo f K.space ({0, 1} : Set ℝ) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    have g0x : (s : Set E) ⊆ K.vertices := by
      rw [vertices_eq]
      exact subset_biUnion_of_mem hs
    let a' : K.vertices := ⟨a, g0x ha⟩
    obtain ⟨b, hb⟩ := hf s hs
    have heq : EqOn b.toAffineMap (AffineMap.const ℝ E (r a)) (s : Set E) := by
      intro y hy
      let y' : K.vertices := ⟨y, g0x hy⟩
      have hya : G.Reachable y' a' := K.fvP hs y' a' hy ha
      have hre : G.Reachable u y' ↔ G.Reachable u a' :=
        ⟨fun h => h.trans hya, fun h => h.trans hya.symm⟩
      have acX : r y = r a := by
        change r y' = r a'
        rw [hr, hr, hre]
      exact (hb (subset_convexHull ℝ _ hy)).symm.trans ((hfv (g0x hy)).trans acX)
    have hfx : f x = r a := (hb hxs).trans
      (AffineMap.eqOn_affineSpan heq (convexHull_subset_affineSpan _ hxs))
    rw [hfx]
    exact lnJ a
  have hconst : f u = f v := hc.constant_of_mapsTo ((finite_singleton (1 : ℝ)).insert 0).isDiscrete
    (hf.continuousOn hfinite) bFy
      (vertices_subset_space u.property) (vertices_subset_space v.property)
  rw [hfv u.property, hfv v.property, hr, hr,
    if_pos (SimpleGraph.Reachable.refl u)] at hconst
  by_contra hnot
  rw [if_neg hnot] at hconst
  exact zero_ne_one hconst
theorem bns (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite) (hc : IsConnected K.space) :
    K.lJ.pZ.Connected := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨s, hs, _⟩ := mem_space_iff.mp hx
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : v ∈ K.vertices := by
    rw [vertices_eq]
    exact mem_iUnion₂.mpr ⟨s, hs, hv⟩
  let : Nonempty K.vertices := ⟨⟨v, hvK⟩⟩
  exact ⟨K.kiP hfinite hc.2⟩
end Geometry.SimplicialComplex
end
section
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace ContinuousAffineMap
variable {X Y E F : Type*} [Qf X] [Qk ℝ X]
  [FiniteDimensional ℝ X] [Qf Y] [Qk ℝ Y]
  [FiniteDimensional ℝ Y] [Qf E] [Jd ℝ E]
  [FiniteDimensional ℝ E] [Qf F] [Jd ℝ F]
  [FiniteDimensional ℝ F]
theorem acHW (a : F →ᴬ[ℝ] E)
    (b : (X × Y) ≃L[ℝ] F) (Q0 : E →L[ℝ] F)
    (h0 : Function.RightInverse a.contLinear Q0)
    {C : Set X} (hC : Qn C) (hc : Convex ℝ C) (hi : (interior C).Nonempty)
    {P K : Set Y} (hP : Qn P) (hK : Qn K) (hKP : K ⊆ interior P)
    {G : E → E →L[ℝ] F} {V : Set E} (hV : IsOpen V) (hG : Qq ℝ ∞ G V)
    (hnorm : ∀ y ∈ V, Function.RightInverse a.contLinear (G y))
    (aSm : ∀ y ∈ V, ∀ᶠ w in 𝓝 y, w - y ∈ (G y).ker → G w = G y)
    (fq : (a ∘ b) '' (frontier C ×ˢ P) ⊆ V) (A : Set E)
    [ContractibleSpace {Q : E →L[ℝ] F // Function.RightInverse a.contLinear Q ∧
      Q.ker.aHD A}]
    (adx : ∀ z ∈ frontier C ×ˢ P, (G (a (b z))).ker.aHD A) :
    ∃ U : Set E, IsOpen U ∧ (a ∘ b) '' (C ×ˢ K) ⊆ U ∧
      ∃ g : E → E →L[ℝ] F, Qq ℝ ∞ g U ∧
        (∀ y ∈ U, Function.RightInverse a.contLinear (g y) ∧ (g y).ker.aHD A) ∧
        (∀ y ∈ U, ∀ᶠ w in 𝓝 y, w - y ∈ (g y).ker → g w = g y) ∧
        G =ᶠ[𝓝ˢ ((a ∘ b) '' (frontier C ×ˢ K))] g := by
  let H : X × Y → E →L[ℝ] F := fun z => G (a (b z))
  let D : Set (X × Y) := frontier C ×ˢ P
  let S : Set (X × Y) := frontier C ×ˢ K
  let T : Set (X × Y) := (a ∘ b) ⁻¹' V
  have hKP' : K ⊆ P := hKP.trans interior_subset
  have hSD : S ⊆ D := prod_mono Subset.rfl hKP'
  have hS : IsClosed S := isClosed_frontier.prod hK.isClosed
  have hD : IsClosed D := isClosed_frontier.prod hP.isClosed
  have hab : Qi ℝ ∞ (a ∘ b) := a.contDiff.comp b.contDiff
  have hT : IsOpen T := hV.preimage hab.continuous
  have hDT : D ⊆ T := fun z hz => fq ⟨z, hz, rfl⟩
  have hH : Qq ℝ ∞ H T := hG.comp hab.contDiffOn (fun _ hz => hz)
  obtain ⟨f, hfn, hfH⟩ := hH.continuousOn.acHX hD
    (hT.mem_nhdsSet.mpr hDT) a.contLinear Q0 h0 (fun z hz => hnorm _ hz)
  have rFr : (f : X × Y → E →L[ℝ] F) =ᶠ[𝓝ˢ S] H :=
    hfH.filter_mono (nhdsSet_mono hSD)
  obtain ⟨O, hO, hSO, bnl⟩ := eventually_nhdsSet_iff_exists.mp rFr
  have hTO : T ∩ O ∈ 𝓝ˢ S :=
    Filter.inter_mem (hT.mem_nhdsSet.mpr (hSD.trans hDT)) (hO.mem_nhdsSet.mpr hSO)
  have buX : Qq ℝ ∞ (f : X × Y → E →L[ℝ] F) (T ∩ O) :=
    (hH.mono inter_subset_left).congr (fun z hz => bnl z hz.2)
  have ftH : ∀ x ∈ frontier C, ∀ p ∈ P, (f (x, p)).ker.aHD A := by
    intro x hx p hp
    rw [hfH.self_of_nhdsSet ⟨hx, hp⟩]
    exact adx (x, p) ⟨hx, hp⟩
  obtain ⟨k, hk, hkn, hkeq, hkt⟩ :=
    f.continuous.acHY a.contLinear hfn (⊤ : ℕ∞)
      hC hc hi hP hK hKP hS (fun z hz => ⟨hz.1.2, hz.2⟩) hTO buX A ftH
  have hkH : k =ᶠ[𝓝ˢ S] H := hkeq.trans rFr
  let Q : F → E →L[ℝ] F := fun v => k (b.symm v)
  have hQ : Qi ℝ ∞ Q := hk.comp b.symm.contDiff
  have hQn (v : F) : Function.RightInverse a.contLinear (Q v) := hkn (b.symm v)
  let C' := b '' (C ×ˢ K)
  let S' := b '' S
  have hC' : Qn C' := (hC.prod hK).image b.continuous
  have acHZ : S' ⊆ C' := image_mono (prod_mono hC.isClosed.frontier_subset Subset.rfl)
  have hV' : V ∈ 𝓝ˢ (a '' S') := by
    apply hV.mem_nhdsSet.mpr
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact fq ⟨z, hSD hz, rfl⟩
  have sO : ∀ v ∈ S', (fun u => G (a u)) =ᶠ[𝓝 v] Q := by
    rintro _ ⟨z, hz, rfl⟩
    have bgZ : k =ᶠ[𝓝 z] H := eventually_nhdsSet_iff_forall.mp hkH z hz
    have hbeq : Tendsto b.symm (𝓝 (b z)) (𝓝 z) := by
      simpa only [b.symm_apply_apply] using
        (b.symm.continuous.continuousAt (x := b z)).tendsto
    filter_upwards [hbeq.eventually bgZ] with v hv
    simpa only [Q, H, b.apply_symm_apply] using hv.symm
  let W : Set (E →L[ℝ] F) :=
    {R | (cXg a.contLinear Q0 R).ker.aHD A}
  have hW : IsOpen W := niA a.contLinear Q0 h0 A
  have hQW : MapsTo Q C' W := by
    rintro _ ⟨z, hz, rfl⟩
    change (cXg a.contLinear Q0 (Q (b z))).ker.aHD A
    rw [gZU a.contLinear Q0 _ (hQn (b z))]
    simpa only [Q, b.symm_apply_apply] using hkt z hz
  obtain ⟨U, hU, hCU, g, hg, _, hgm, hgl, hgeq⟩ :=
    a.acHL hQ hQn hC' acHZ hW hQW hV'
      hG.continuousOn aSm sO
  refine ⟨U, hU, ?_, g, hg, ?_, hgl, ?_⟩
  · simpa only [C', image_image, Function.comp_def] using hCU
  · intro y hy
    obtain ⟨hgn, hgw⟩ := hgm y hy
    refine ⟨hgn, ?_⟩
    change (cXg a.contLinear Q0 (g y)).ker.aHD A at hgw
    rwa [gZU a.contLinear Q0 (g y) hgn] at hgw
  · simpa only [S', S, image_image, Function.comp_def] using hgeq
end ContinuousAffineMap
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
private theorem kuY (K : SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) {v : E} (hv : v ∈ s) : v ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
theorem rJv (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    (∀ x ∈ K.space, 0 ≤ A x) ∧ K.space ∩ {x | A x = 0} = {q} := by
  have am4 (v : E) (hv : v ∈ K.vertices) : 0 ≤ A v := by
    by_cases hvq : v = q
    · rw [hvq, hAq]
    · exact (hβ.trans (o8 v hv hvq)).le
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    exact convexHull_min (fun v hv => am4 v (kuY K hs hv))
      ((convex_Ici (0 : ℝ)).affine_preimage A) hxs
  · apply Subset.antisymm
    · rintro x ⟨hx, hAx⟩
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      have hz := s.ciY A
        (fun v hv => am4 v (kuY K hs hv)) hxs hAx
      have hsub : (s : Set E) ∩ {v | A v = 0} ⊆ {q} := by
        rintro v ⟨hv, hAv⟩
        change A v = 0 at hAv
        by_contra hvq
        have hvq' : v ≠ q := fun h => hvq h
        have hh := o8 v (kuY K hs hv) hvq'
        linarith
      simpa only [convexHull_singleton] using convexHull_mono hsub hz
    · rintro x rfl
      exact ⟨vertices_subset_space hqK, hAq⟩
theorem rJw (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β c : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v)
    (hc : c ∈ Ioc 0 β) :
    K.space ∩ {x | A x = c} = AffineMap.homothety q (c / β) ''
      (K.space ∩ {x | A x = β}) := by
  have hzero := (K.rJv A hqK hAq hβ o8).2
  have adp (s : Finset E) (hs : s ∈ K.faces) (hcard : s.card = 3) :
      convexHull ℝ (s : Set E) ∩ {x | A x = c} =
        AffineMap.homothety q (c / β) ''
          (convexHull ℝ (s : Set E) ∩ {x | A x = β}) := by
    apply K.nkD A hqK hAq hβ
      (fun v hv hvq => Or.inr (o8 v hv hvq)) hs hcard _ hc
    rintro x ⟨hx, hAx⟩
    exact hzero.subset ⟨K.convexHull_subset_space hs hx, hAx⟩
  ext x
  constructor
  · rintro ⟨hx, hAx⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hxt : x ∈ convexHull ℝ (t : Set E) ∩ {x | A x = c} :=
      ⟨convexHull_mono hst hxs, hAx⟩
    rw [adp t ht htc] at hxt
    obtain ⟨y, hy, hxy⟩ := hxt
    exact ⟨y, ⟨K.convexHull_subset_space ht hy.1, hy.2⟩, hxy⟩
  · rintro ⟨y, ⟨hy, hAy⟩, rfl⟩
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy
    obtain ⟨t, ht, htc, hst⟩ := hpure s hs
    have hyt : y ∈ convexHull ℝ (t : Set E) ∩ {x | A x = β} :=
      ⟨convexHull_mono hst hys, hAy⟩
    have hx := (adp t ht htc).symm.subset
      (mem_image_of_mem (AffineMap.homothety q (c / β)) hyt)
    exact ⟨K.convexHull_subset_space ht hx.1, hx.2⟩
theorem acQR (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    (K.space ∩ {x | A x = β}).Nonempty := by
  classical
  obtain ⟨s, hs, hsc, hqs⟩ := hpure {q} hqK
  have hq : q ∈ s := hqs (Finset.mem_singleton_self q)
  obtain ⟨v, hvs, hvq⟩ : ∃ v ∈ s, v ≠ q := by
    by_contra! h
    have hsub : s ⊆ {q} := fun v hv => Finset.mem_singleton.mpr (h v hv)
    have hcard := Finset.card_le_card hsub
    simp only [hsc, Finset.card_singleton] at hcard
    omega
  have hβv := o8 v (kuY K hs hvs) hvq
  have alA : 0 < A v := hβ.trans hβv
  have hr : β / A v ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hβ.le alA.le, (div_le_one alA).mpr hβv.le⟩
  refine ⟨AffineMap.lineMap q v (β / A v), ?_, ?_⟩
  · apply K.convexHull_subset_space hs
    exact (convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ hq) (subset_convexHull ℝ _ hvs)
      (lineMap_mem_segment ℝ q v hr)
  · change A (AffineMap.lineMap q v (β / A v)) = β
    rw [A.apply_lineMap, hAq, AffineMap.lineMap_apply_ring', sub_zero, add_zero,
      div_mul_cancel₀ β alA.ne']
theorem abEL (K : SimplicialComplex ℝ E)
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 3 ∧ s ⊆ t)
    (A : E →ᵃ[ℝ] ℝ) {q : E} (hqK : q ∈ K.vertices) (hAq : A q = 0)
    {β : ℝ} (hβ : 0 < β) (o8 : ∀ v ∈ K.vertices, v ≠ q → β < A v) :
    K.space ∩ {x | A x ≤ β} = convexJoin ℝ {q} (K.space ∩ {x | A x = β}) := by
  obtain ⟨hnonneg, hzero⟩ := K.rJv A hqK hAq hβ o8
  have htop := K.acQR hpure A hqK hAq hβ o8
  ext x
  constructor
  · rintro ⟨hx, hxβ⟩
    by_cases hx0 : A x = 0
    · have hxq : x = q := hzero.subset ⟨hx, hx0⟩
      subst x
      obtain ⟨y, hy⟩ := htop
      exact mem_convexJoin.mpr ⟨q, mem_singleton q, y, hy, left_mem_segment ℝ q y⟩
    · have hc : A x ∈ Ioc 0 β := ⟨lt_of_le_of_ne (hnonneg x hx) (Ne.symm hx0), hxβ⟩
      have bEx : x ∈ K.space ∩ {y | A y = A x} := ⟨hx, rfl⟩
      rw [K.rJw hpure A hqK hAq hβ o8 hc] at bEx
      obtain ⟨y, hy, hxy⟩ := bEx
      refine mem_convexJoin.mpr ⟨q, mem_singleton q, y, hy, ?_⟩
      rw [← hxy, AffineMap.homothety_eq_lineMap]
      exact lineMap_mem_segment ℝ q y ⟨div_nonneg hc.1.le hβ.le, (div_le_one hβ).mpr hc.2⟩
  · intro hx
    obtain ⟨a, ha, y, hy, hxy⟩ := mem_convexJoin.mp hx
    have haq : a = q := ha
    subst a
    rw [segment_eq_image_lineMap] at hxy
    obtain ⟨r, hr, rfl⟩ := hxy
    by_cases hr0 : r = 0
    · subst r
      rw [AffineMap.lineMap_apply_zero]
      refine ⟨vertices_subset_space hqK, ?_⟩
      change A q ≤ β
      rw [hAq]
      exact hβ.le
    · have hc : r * β ∈ Ioc 0 β := ⟨mul_pos (lt_of_le_of_ne hr.1 (Ne.symm hr0)) hβ,
        by nlinarith [hr.2]⟩
      have bEx : AffineMap.lineMap q y r ∈ K.space ∩ {x | A x = r * β} := by
        rw [K.rJw hpure A hqK hAq hβ o8 hc]
        refine ⟨y, hy, ?_⟩
        rw [mul_div_cancel_right₀ r hβ.ne', AffineMap.homothety_eq_lineMap]
      exact ⟨bEx.1, bEx.2.trans_le hc.2⟩
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
def bVp (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Set (Finset E) :=
  {e | e ∈ K.faces ∧ ∃ t ∈ K.faces, t.card = 3 ∧ e ⊆ t ∧ (A t).aJR e}
noncomputable def eE4 (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A) : Finset E :=
  e.property.2.choose
theorem e5X (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A) :
    K.eE4 A e ∈ K.faces ∧
      (K.eE4 A e).card = 3 ∧
      e.val ⊆ K.eE4 A e ∧
      (A (K.eE4 A e)).aJR e.val :=
  e.property.2.choose_spec
theorem i4N (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A) : e.val.card = 2 :=
  (K.e5X A e).2.2.2.card
noncomputable def dvO (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A) : E :=
  (A (K.eE4 A e)).bum e.val
    (K.e5X A e).2.2.2
theorem kvB (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A) :
    K.dvO A e ∈ convexHull ℝ (e.val : Set E) ∧
      A (K.eE4 A e) (K.dvO A e) = 0 :=
  (A (K.eE4 A e)).dix e.val
    (K.e5X A e).2.2.2
theorem e5Y (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (e : K.bVp A) {t : Finset E}
    (ht : t ∈ K.faces) (htc : t.card = 3) (het : e.val ⊆ t) :
    (A t).aJR e.val := by
  have hs := K.e5X A e
  exact (hA.acWe hs.1 hs.2.1 ht htc hs.2.2.1 het).mp hs.2.2.2
theorem g0r (K : SimplicialComplex ℝ E)
    {A : Finset E → E →ᵃ[ℝ] ℝ} (hA : K.cjk A)
    (e : K.bVp A) {t : Finset E}
    (ht : t ∈ K.faces) (htc : t.card = 3) (het : e.val ⊆ t)
    (he : (A t).aJR e.val) :
    K.dvO A e = (A t).bum e.val he := by
  have hs := K.e5X A e
  exact hA.acWf hs.1 hs.2.1 ht htc hs.2.2.1 het hs.2.2.2 he
theorem acWg (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) : Function.Injective (K.dvO A) := by
  intro e f h
  have he := K.kvB A e
  have hf := K.kvB A f
  apply Subtype.ext
  exact K.rLo (A (K.eE4 A e))
    e.property.1 f.property.1 (K.e5X A e).2.2.2
    (K.i4N A f) he.1 (h ▸ hf.1) he.2
theorem rLp (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (e : K.bVp A)
    {q : E} (hq : q ∈ K.vertices) : K.dvO A e ≠ q :=
  K.i4D (A (K.eE4 A e)) e.property.1
    (K.e5X A e).2.2.2 hq
theorem rLq (K : SimplicialComplex ℝ E)
    (A : Finset E → E →ᵃ[ℝ] ℝ) (hK : K.faces.Finite) :
    (K.bVp A).Finite := hK.subset (fun _ he => he.1)
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} {m n : ℕ}
theorem rLb (P : Polygon E n) (i : Fin n) :
    (P.aq4 i : Set E) ⊆ range P := by
  classical
  simp only [aq4, Finset.coe_pair, pair_subset_iff]
  exact ⟨mem_range_self i, mem_range_self (finRotate n i)⟩
theorem rKH (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hinj : Function.Injective (Fin.append u v)) :
    range (Fin.snoc u (v 0) : Fin ((m + 1) + 1) → E) ∩
      range (Fin.snoc v (u 0) : Fin ((n + 1) + 1) → E) = {u 0, v 0} := by
  rw [Fin.range_snoc, Fin.range_snoc]
  have hdis := (Fin.append_injective_iff.mp hinj).2.2
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    rcases hx with rfl | ⟨i, hi⟩
    · simp
    · rcases hy with rfl | ⟨j, hj⟩
      · simp
      · exact (hdis i j (hi.trans hj.symm)).elim
  · rintro x (rfl | hx)
    · exact ⟨Or.inr (mem_range_self 0), Or.inl rfl⟩
    · have hxb : x = v 0 := hx
      subst x
      exact ⟨Or.inl rfl, Or.inr (mem_range_self 0)⟩
variable [Qf E] [Qk ℝ E]
theorem acVl (u : Fin (m + 1) → E) (v : Fin (n + 1) → E)
    (hP : (mk (Fin.append u v)).vH)
    (hinj : Function.Injective (Fin.append u v))
    (ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆ {u 0, v 0}) :
    (mk (Fin.snoc u (v 0))).boundary ℝ ∩ (mk (Fin.snoc v (u 0))).boundary ℝ =
      segment ℝ (u 0) (v 0) := by
  have hd : segment ℝ ((mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)))
      ((mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))) ∩
        (mk (Fin.append u v)).boundary ℝ ⊆
      {(mk (Fin.append u v)) ((0 : Fin (m + 1)).castAdd (n + 1)),
        (mk (Fin.append u v)) (Fin.natAdd (m + 1) (0 : Fin (n + 1)))} := by
    simpa only [Fin.append_left, Fin.append_right] using ahd
  apply Subset.antisymm
  · rintro x ⟨hx, hy⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    rw [brM] at hi hj
    have lV := (mk (Fin.append u v)).rLc hP hinj _ _ hd
      (by simpa only [Fin.append_left, Fin.append_right] using rKX u v i)
      (by simpa only [Fin.append_left, Fin.append_right] using rKY u v j)
    have hsub :
        ((mk (Fin.snoc u (v 0))).aq4 i : Set E) ∩
          ((mk (Fin.snoc v (u 0))).aq4 j : Set E) ⊆ {u 0, v 0} := by
      rw [← rKH u v hinj]
      exact inter_subset_inter (rLb _ i) (rLb _ j)
    have hmem := convexHull_mono hsub (lV ⟨hi, hj⟩)
    simpa only [convexHull_pair] using hmem
  · intro x hx
    constructor
    · rw [rK7]
      exact Or.inr hx
    · rw [rK8]
      exact Or.inr hx
end Polygon
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
theorem i3K (K : SimplicialComplex ℝ E)
    (A : E →ᵃ[ℝ] ℝ) {α β : ℝ} {q : E}
    (hreg : ∀ z ∈ K.vertices, A z ∈ Icc α β → z = q)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hsc : s.card = 3) (htc : t.card = 3) (hne : s ≠ t) {x : E}
    (hxs : x ∈ convexHull ℝ (s : Set E)) (hxt : x ∈ convexHull ℝ (t : Set E))
    (hxA : A x ∈ Icc α β) (hxq : x ≠ q) :
    ∃ e : Finset E, e.card = 2 ∧ e ∈ K.faces ∧ e ⊆ s ∧ e ⊆ t ∧
      x ∈ convexHull ℝ (e : Set E) ∧ InjOn A (convexHull ℝ (e : Set E)) := by
  classical
  have hx : x ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    rw [Finset.coe_inter, ← K.convexHull_inter_convexHull hs ht]
    exact ⟨hxs, hxt⟩
  have agu (z : E) (hz : z ∈ s ∩ t) : z ∈ K.vertices :=
    K.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hz).1)
      (Finset.singleton_nonempty z)
  have gfv : s ∩ t ≠ s := fun heq => hne
    (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by omega))
  have hhi := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, gfv⟩)
  have hpos := (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x, hx⟩)).card_pos
  have hnotone : (s ∩ t).card ≠ 1 := by
    intro hcard
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
    have hzmem : z ∈ s ∩ t := by rw [hz]; exact Finset.mem_singleton_self z
    have hxz : x = z := by simpa only [hz, Finset.coe_singleton, convexHull_singleton,
      mem_singleton_iff] using hx
    exact hxq (hxz.trans (hreg z (agu z hzmem) (hxz ▸ hxA)))
  have hcard : (s ∩ t).card = 2 := by omega
  refine ⟨s ∩ t, hcard, K.down_closed hs Finset.inter_subset_left
    (Finset.card_pos.mp hpos), Finset.inter_subset_left, Finset.inter_subset_right, hx, ?_⟩
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hcard
  have cJu : a ∈ s ∩ t := by rw [heq]; simp
  have hbmem : b ∈ s ∩ t := by rw [heq]; simp
  have hba : A b ≠ A a := by
    intro ayt
    have hconstant : convexHull ℝ ({a, b} : Set E) ⊆ {y | A y = A a} := by
      apply convexHull_min ?_ ((convex_singleton (A a)).affine_preimage A)
      intro y hy
      rcases hy with rfl | rfl
      · rfl
      · exact ayt
    have hxa : A x = A a := hconstant (by simpa only [heq, Finset.coe_pair] using hx)
    have haA : A a ∈ Icc α β := hxa ▸ hxA
    have hbA : A b ∈ Icc α β := ayt.symm ▸ haA
    exact hab ((hreg a (agu a cJu) haA).trans (hreg b (agu b hbmem) hbA).symm)
  rw [heq, Finset.coe_pair]
  exact (A.ku9 hba).mono (convexHull_subset_affineSpan _)
end Geometry.SimplicialComplex
end
section
open Set Metric
namespace OpenPartialHomeomorph
theorem ac5f {E : Type*} [Qf E]
    {R : ℝ} (hR : 0 < R) :
    ∃ J : Qe E (closedBall (0 : E) R),
      J.source = ball (0 : E) R ∧ J.target = Subtype.val ⁻¹' ball (0 : E) R ∧
      (∀ x ∈ ball (0 : E) R, (J x : E) = x) ∧
      ∀ x : closedBall (0 : E) R, J.symm x = (x : E) := by
  classical
  let f : E → closedBall (0 : E) R := fun x =>
    if hx : x ∈ closedBall (0 : E) R then ⟨x, hx⟩ else ⟨0, mem_closedBall_self hR.le⟩
  have hf (x : E) (hx : x ∈ closedBall (0 : E) R) : (f x : E) = x := by
    simp only [f, dif_pos hx]
  have hfc : ContinuousOn f (ball (0 : E) R) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    exact continuousOn_id.congr (fun x hx => hf x (ball_subset_closedBall hx))
  let J : Qe E (closedBall (0 : E) R) :=
    { toFun := f
      invFun := Subtype.val
      source := ball (0 : E) R
      target := Subtype.val ⁻¹' ball (0 : E) R
      map_source' := fun x hx => by
        change (f x : E) ∈ ball (0 : E) R
        rwa [hf x (ball_subset_closedBall hx)]
      map_target' := fun _ hx => hx
      left_inv' := fun x hx => hf x (ball_subset_closedBall hx)
      right_inv' := fun x _ => Subtype.ext (hf x x.property)
      open_source := isOpen_ball
      open_target := isOpen_ball.preimage continuous_subtype_val
      continuousOn_toFun := hfc
      continuousOn_invFun := continuous_subtype_val.continuousOn }
  exact ⟨J, rfl, rfl, fun x hx => hf x (ball_subset_closedBall hx), fun _ => rfl⟩
end OpenPartialHomeomorph
namespace OpenPartialHomeomorph
theorem abLq
    {E F Y : Type*} [Qf E] [Qk ℝ E]
    [FiniteDimensional ℝ E] [Qf F] [Qk ℝ F]
    [FiniteDimensional ℝ F] [Qc Y] [T2Space Y] [CompactSpace Y]
    (hdim : 2 < Module.finrank ℝ (E × F)) (Q : Qe F Y)
    (h0 : (0 : F) ∈ Q.source) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {A : Set (closedBall (0 : E) R × Y)} (hA : Qn A)
    (hdis : Disjoint A {z | ‖(z.1 : E)‖ ≤ r ∧ z.2 = Q 0}) :
    ∃ K : Set (closedBall (0 : E) R × Y), Qn K ∧ A ⊆ interior K ∧
      Disjoint K {z | ‖(z.1 : E)‖ ≤ r ∧ z.2 = Q 0} ∧
      IsSimplyConnected (Kᶜ \ {z | ‖(z.1 : E)‖ ≤ r ∧ z.2 = Q 0}) := by
  obtain ⟨J, hJs, _, hJ, _⟩ := ac5f (E := E) (hr.trans_lt hrR)
  let T := J.prod Q
  have hsource : closedBall (0 : E) r ×ˢ {(0 : F)} ⊆ T.source := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change x ∈ J.source ∧ y ∈ Q.source
    refine ⟨?_, ?_⟩
    · rw [hJs]
      exact closedBall_subset_ball hrR hx
    · have hy0 : y = 0 := hy
      rwa [hy0]
  have himage : T '' (closedBall (0 : E) r ×ˢ {(0 : F)}) =
      {z : closedBall (0 : E) R × Y | ‖(z.1 : E)‖ ≤ r ∧ z.2 = Q 0} := by
    ext z
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      have hy0 : y = 0 := hxy.2
      change ‖(J x : E)‖ ≤ r ∧ Q y = Q 0
      rw [hJ x (closedBall_subset_ball hrR hxy.1), hy0]
      exact ⟨mem_closedBall_zero_iff.mp hxy.1, rfl⟩
    · intro hz
      refine ⟨((z.1 : E), 0), ⟨mem_closedBall_zero_iff.mpr hz.1, rfl⟩, ?_⟩
      apply Prod.ext
      · exact Subtype.ext (hJ z.1 (closedBall_subset_ball hrR
          (mem_closedBall_zero_iff.mpr hz.1)))
      · exact hz.2.symm
  simpa only [himage] using T.ac2A
    hdim hr hsource hA (by rwa [himage])
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qf E] [Qk ℝ E]
  [FiniteDimensional ℝ E] [Qf F] [Qk ℝ F]
  {K : SimplicialComplex ℝ E}
omit [FiniteDimensional ℝ E] in
private theorem kvJ (Q : E →L[ℝ] F) (s : Set E) :
    Q '' convexHull ℝ s = convexHull ℝ (Q '' s) := by
  simpa only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] using
    Q.toLinearMap.toAffineMap.image_convexHull s
theorem gWD (Q : E →L[ℝ] F) (hinj : InjOn Q K.space)
    {s : Finset E} (hs : s ∈ K.faces) :
    Qz ℝ ((↑) : ↥(Q '' (s : Set E)) → F) := by
  have hrange : range ((↑) : s → E) = (s : Set E) := Subtype.range_coe
  have h := Q.toLinearMap.c4o (K.indep hs)
    (by simpa only [hrange, ContinuousLinearMap.coe_coe] using
      hinj.mono (K.convexHull_subset_space hs))
  have he : range (Q ∘ ((↑) : s → E)) = Q '' (s : Set E) := by
    ext y
    simp
  have h' := h.range
  change Qz ℝ ((↑) : range (Q ∘ ((↑) : s → E)) → F) at h'
  rw [he] at h'
  exact h'
noncomputable def i4V (K : SimplicialComplex ℝ E)
    (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) : SimplicialComplex ℝ F := by
  classical
  refine { K.toPreAbstractSimplicialComplex.map Q with
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro _ ⟨s, hs, rfl⟩
    change Qz ℝ ((↑) : ↥((s.image Q : Finset F) : Set F) → F)
    rw [Finset.coe_image]
    exact K.gWD Q hinj hs
  · rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hxs, hxt⟩
    simp only [Finset.coe_image] at hxs hxt ⊢
    rw [← kvJ] at hxs hxt
    obtain ⟨y, hy, hyx⟩ := hxs
    obtain ⟨z, hz, hzx⟩ := hxt
    have he : y = z := hinj (K.convexHull_subset_space hs hy)
      (K.convexHull_subset_space ht hz) (hyx.trans hzx.symm)
    have i4U := K.inter_subset_convexHull hs ht ⟨hy, he.symm ▸ hz⟩
    have aIa : x ∈ convexHull ℝ (Q '' ((s : Set E) ∩ t)) := by
      rw [← kvJ]
      exact ⟨y, i4U, hyx⟩
    apply convexHull_mono (s := Q '' ((s : Set E) ∩ t)) ?_ aIa
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨mem_image_of_mem Q hv.1, mem_image_of_mem Q hv.2⟩
theorem g0y [Qv F]
    (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) :
    (K.i4V Q hinj).faces =
      (fun s : Finset E => s.image Q) '' K.faces := by
  classical
  change (fun s : Finset E => @Finset.image E F (Classical.decEq F) Q s) '' K.faces = _
  congr 1
  funext s
  ext y
  simp only [Finset.mem_image]
theorem rMe (Q : E →L[ℝ] F) (hinj : InjOn Q K.space) :
    (K.i4V Q hinj).space = Q '' K.space := by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.mp hy
    rw [g0y] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    rw [Finset.coe_image, ← kvJ] at hyt
    obtain ⟨x, hx, hxy⟩ := hyt
    exact ⟨x, K.convexHull_subset_space hs hx, hxy⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    apply convexHull_subset_space (s := s.image Q)
      (show s.image Q ∈ (K.i4V Q hinj).faces from
        (g0y Q hinj) ▸ mem_image_of_mem _ hs)
    rw [Finset.coe_image, ← kvJ]
    exact mem_image_of_mem Q hxs
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.aY.aeQ
theorem qYu
    {X A : Type*} [Qc X] [Qc A]
    [LocallyPathConnectedSpace A] {K S O V : Set X}
    (W : (A × unitInterval) ≃ₜ K) (a : A)
    (hO : IsOpen O) (hV : IsOpen V)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (ha : (W (a,⟨1/2,by norm_num,by norm_num⟩) : X) ∈ V ∩ O) :
    ∃ (u : Set A) (lo hi : unitInterval),
      IsOpen u ∧ a ∈ u ∧ Qy u ∧
      (lo : ℝ) < 1/2 ∧ 1/2 < (hi : ℝ) ∧
      (∀ z ∈ u ×ˢ Ioo lo hi, (W z : X) ∈ V ∩ O) ∧
      ∀ b : Bool,
        let t := if b then Ioo (⟨1/2,by norm_num,by norm_num⟩ : unitInterval) hi
          else Ioo lo (⟨1/2,by norm_num,by norm_num⟩ : unitInterval)
        IsPreconnected ((fun z => (W z : X)) '' (u ×ˢ t)) ∧
        ((fun z => (W z : X)) '' (u ×ˢ t)) ⊆ (V ∩ O) \ S := by
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hopen : IsOpen ((fun z => (W z : X)) ⁻¹' (V ∩ O)) :=
    (hV.inter hO).preimage (continuous_subtype_val.comp W.continuous)
  obtain ⟨u₀,j,hu₀,hj,hau,hmj,afm⟩ := isOpen_prod_iff.mp hopen a m ha
  obtain ⟨u,⟨hu,hau,fuu⟩,huu⟩ :=
    (isOpen_isPathConnected_basis a).mem_iff.mp (hu₀.mem_nhds hau)
  obtain ⟨lo,hi,hbounds,ahM⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' (a := m)
      ⟨0,by change (0 : ℝ) < 1/2; norm_num⟩
      ⟨1,by change (1/2 : ℝ) < 1; norm_num⟩).mp (hj.mem_nhds hmj)
  have qYO : ∀ z ∈ u ×ˢ Ioo lo hi, (W z : X) ∈ V ∩ O :=
    fun z hz => afm ⟨huu hz.1,ahM hz.2⟩
  refine ⟨u,lo,hi,hu,hau,fuu,hbounds.1,hbounds.2,qYO,?_⟩
  intro b
  have ht : IsPreconnected (if b then Ioo m hi else Ioo lo m) := by
    cases b <;> exact isPreconnected_Ioo
  refine ⟨(fuu.isConnected.isPreconnected.prod ht).image _
    (continuous_subtype_val.comp W.continuous).continuousOn,?_⟩
  rintro x ⟨z,hz,rfl⟩
  have hzi : z.2 ∈ Ioo lo hi := by
    cases b
    · exact ⟨hz.2.1,hz.2.2.trans hbounds.2⟩
    · exact ⟨hbounds.1.trans hz.2.1,hz.2.2⟩
  refine ⟨qYO z ⟨hz.1,hzi⟩,?_⟩
  rw [hcenter]
  cases b
  · exact ne_of_lt hz.2.2
  · exact ne_of_gt hz.2.1
theorem qYv
    {X A : Type*} [Qc X] [Qc A]
    {K O : Set X} (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K)
    {u : Set A} (hu : IsOpen u) {lo hi : unitInterval}
    (γ : C(unitInterval,X)) (z : A × unitInterval)
    (hz : z ∈ u ×ˢ Ioo lo hi) (hzero : γ 0 = W z) (dgP : γ 0 ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧
      ∀ t : unitInterval, (t : ℝ) < ε →
        γ t ∈ (fun z => (W z : X)) '' (u ×ˢ Ioo lo hi) := by
  have hopen := W.isOpenMap (u ×ˢ Ioo lo hi) (hu.prod isOpen_Ioo)
  obtain ⟨v,hv,biB⟩ := isOpen_induced_iff.mp hopen
  have aNU : γ 0 ∈ v := by
    rw [hzero]
    change W z ∈ Subtype.val ⁻¹' v
    rw [biB]
    exact mem_image_of_mem W hz
  obtain ⟨r,hr,ckX⟩ := Metric.isOpen_iff.mp
    ((hO.inter hv).preimage γ.continuous) 0 ⟨dgP,aNU⟩
  refine ⟨min r (1/2),lt_min hr (by norm_num),min_le_right _ _,?_⟩
  intro t ht
  have bxE : dist t (0 : unitInterval) < r := by
    change dist (t : ℝ) 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact ht.trans_le (min_le_left _ _)
  have htv := ckX bxE
  have hmem : (⟨γ t,hOK htv.1⟩ : K) ∈ W '' (u ×ˢ Ioo lo hi) := by
    rw [← biB]
    exact htv.2
  obtain ⟨w,hw,he⟩ := hmem
  exact ⟨w,hw,congrArg Subtype.val he⟩
theorem qYz
    {X : Type*} [Qc X] (γ : C(unitInterval,X))
    {C : Set X} {ε : ℝ} (hε : 0 < ε) (a1J : ε ≤ 1)
    (hmem : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < ε → γ t ∈ C) :
    γ 0 ∈ closure C := by
  let e : unitInterval := ⟨ε,hε.le,a1J⟩
  have he : (0 : unitInterval) < e := hε
  have hzero : (0 : unitInterval) ∈ closure (Ioo 0 e) := by
    rw [closure_Ioo he.ne]
    exact ⟨le_rfl,he.le⟩
  exact (closure_mono (show γ '' Ioo 0 e ⊆ C by
    rintro _ ⟨t,ht,rfl⟩
    exact hmem t ht.1 ht.2))
    (image_closure_subset_closure_image γ.continuous
      (mem_image_of_mem γ hzero))
end PoincareMT.aY.aeQ
end
section
open Set Metric
namespace PoincareMT.aY.aeQ
theorem qYM
    {P X A : Type*} [Qc P] [Qc X] [Qc A]
    {S O K : Set X} (W : (A × unitInterval) ≃ₜ K)
    (hO : IsOpen O) (hOK : O ⊆ K)
    (hcenter : ∀ z, (W z : X) ∈ S ↔ (z.2 : ℝ) = 1/2)
    (Γ : C(P × unitInterval,X))
    (aHg : ∀ p (t : unitInterval), 0 < (t : ℝ) → (t : ℝ) < 1 → Γ (p,t) ∉ S)
    (p : P) (dgP : Γ (p,0) ∈ O) :
    ∃ (V : Set P) (ε : ℝ) (positive : Bool),
      IsOpen V ∧ p ∈ V ∧ 0 < ε ∧ ε ≤ 1/2 ∧
      (∀ q ∈ V, ∀ t : unitInterval, (t : ℝ) < ε → Γ (q,t) ∈ O) ∧
      ∀ q ∈ V, ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < ε →
        ∀ z : A × unitInterval, (W z : X) = Γ (q,t) →
          if positive then 1/2 < (z.2 : ℝ) else (z.2 : ℝ) < 1/2 := by
  classical
  obtain ⟨u,j,hu,hj,hpu,h0j,afm⟩ := isOpen_prod_iff.mp
    (hO.preimage Γ.continuous) p 0 dgP
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hj 0 h0j
  let ε := min r (1/2)
  have hε : 0 < ε := lt_min hr (by norm_num)
  have aHu : ε ≤ 1/2 := min_le_right _ _
  have hmaps (q : u) (t : unitInterval) (ht : (t : ℝ) < ε) : Γ (q,t) ∈ O := by
    apply afm
    refine ⟨q.property,hball ?_⟩
    change dist (t : ℝ) 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact ht.trans_le (min_le_left _ _)
  let T := Ioo (0 : ℝ) ε
  let time (t : T) : unitInterval :=
    ⟨t,t.property.1.le,t.property.2.le.trans (aHu.trans (by norm_num))⟩
  let lift (z : u × T) : K := ⟨Γ (z.1,time z.2),hOK (hmaps z.1 _ z.2.property.2)⟩
  have hlift : Qo lift := (Γ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))).subtype_mk _
  let height (z : u × T) : ℝ := (W.symm (lift z)).2
  have hh : Qo height :=
    continuous_subtype_val.comp (continuous_snd.comp (W.symm.continuous.comp hlift))
  have hne (q : u) (t : T) : height (q,t) ≠ 1/2 := by
    intro he
    have hs := (hcenter (W.symm (lift (q,t)))).mpr he
    rw [W.apply_symm_apply] at hs
    exact aHg q (time t) t.property.1
      (t.property.2.trans_le (aHu.trans (by norm_num))) hs
  let t₀ : T := ⟨ε/2,by constructor <;> linarith⟩
  let positive : Bool := decide (1/2 < height (⟨p,hpu⟩,t₀))
  let U : Set u := {q | if positive then 1/2 < height (q,t₀) else height (q,t₀) < 1/2}
  have hU : IsOpen U := by
    have hc : Qo (fun q : u => height (q,t₀)) := hh.comp (continuous_id.prodMk continuous_const)
    dsimp only [U]
    cases positive
    · exact isOpen_lt hc continuous_const
    · exact isOpen_lt continuous_const hc
  have hpU : (⟨p,hpu⟩ : u) ∈ U := by
    dsimp only [U,mem_ofPred_eq,positive]
    split_ifs with hp
    · exact of_decide_eq_true hp
    · have hn : ¬ 1/2 < height (⟨p,hpu⟩,t₀) := by simpa using hp
      exact lt_of_le_of_ne (le_of_not_gt hn) (hne _ _)
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hsign (q : u) (hq : q ∈ U) (t : T) :
      if positive then 1/2 < height (q,t) else height (q,t) < 1/2 := by
    have hc : Qo (fun t : T => height (q,t)) := hh.comp (continuous_const.prodMk continuous_id)
    rcases isPreconnected_univ.mapsTo_Ioi_or_Iio hc.continuousOn (fun t _ => hne q t) with hp | hn
    · cases hpos : positive
      · have hqt : height (q,t₀) < 1/2 := by simpa [U,hpos] using hq
        exact (lt_asymm hqt (hp (mem_univ t₀))).elim
      · exact hp (mem_univ t)
    · cases hpos : positive
      · exact hn (mem_univ t)
      · have hqt : 1/2 < height (q,t₀) := by simpa [U,hpos] using hq
        exact (lt_asymm hqt (hn (mem_univ t₀))).elim
  refine ⟨Subtype.val '' U,ε,positive,hu.isOpenMap_subtype_val U hU,
    ⟨⟨p,hpu⟩,hpU,rfl⟩,hε,aHu,?_,?_⟩
  · rintro q ⟨q,hq,rfl⟩ t ht
    exact hmaps q t ht
  · rintro q ⟨q,hq,rfl⟩ t ht hte z hz
    let v : T := ⟨t,ht,hte⟩
    have hv : W z = lift (q,v) := Subtype.ext hz
    have hsymm : W.symm (lift (q,v)) = z := by rw [← hv,W.symm_apply_apply]
    simpa only [height,hsymm] using hsign q hq v
end PoincareMT.aY.aeQ
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY.acr
open VanKampen
set_option backward.isDefEq.respectTransparency false in
theorem abYE
    {X : Type*} [Qc X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hVs : IsSimplyConnected V) (hW : Qy (U ∩ V))
    (b : U) (hb : b.1 ∈ V) (x y : U) (q : Path.Homotopic.Quotient x.1 y.1) :
    ∃ p : Path.Homotopic.Quotient x y, p.map (inclusion U) = q := by
  classical
  let c := eP7 U V hcover hVs b hb
  let P : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop := fun {x y} p =>
    ∃ r : Path.Homotopic.Quotient (anchor U b x) (anchor U b y),
      p = (Path.Homotopic.Quotient.mk (c x)).symm.trans
        ((r.map (inclusion U)).trans (Path.Homotopic.Quotient.mk (c y)))
  have hgen : ∀ {a d : X} (p : Path.Homotopic.Quotient a d), P p := by
    intro a d p
    refine Path.kpu (cover U V)
      (dvo U V hU hV) (eq_univ_of_univ_subset (dvp U V hcover))
      P ?_ ?_ ?_ p
    · intro a
      refine ⟨Path.Homotopic.Quotient.refl (anchor U b a), ?_⟩
      simp only [Path.Homotopic.Quotient.map_refl, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.symm_trans]
    · intro a d e p q hp hq
      obtain ⟨p', hp⟩ := hp
      obtain ⟨q', hq⟩ := hq
      refine ⟨p'.trans q', ?_⟩
      rw [hp, hq, Path.Homotopic.Quotient.map_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.iZ2]
    · intro a d p i hp
      cases i with
      | false =>
        change ∀ t, p t ∈ U at hp
        have ha : a ∈ U := by simpa using hp 0
        have hd : d ∈ U := by simpa using hp 1
        let pU : Path (anchor U b a) (anchor U b d) :=
          ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩,
            Subtype.ext (by simpa only [d0j U b a ha] using p.source),
            Subtype.ext (by simpa only [d0j U b d hd] using p.target)⟩
        refine ⟨Path.Homotopic.Quotient.mk pU, ?_⟩
        exact (Path.Homotopic.Quotient.eq.mpr
          (Path.Homotopic.iZ3 (c a) (c d) (pU.map (inclusion U).continuous) p
            (e4T U V hcover hVs b hb a ha)
            (e4T U V hcover hVs b hb d hd) (fun _ => rfl))).symm
      | true =>
        change ∀ t, p t ∈ V at hp
        have ha : a ∈ V := by simpa using hp 0
        have hd : d ∈ V := by simpa using hp 1
        let : Qx ↥(U ∩ V) := isPathConnected_iff_pathConnectedSpace.mp hW
        let pW := PathConnectedSpace.somePath
          (⟨(anchor U b a).1, (anchor U b a).2, gXU U V b hb a ha⟩ : ↥(U ∩ V))
          ⟨(anchor U b d).1, (anchor U b d).2, gXU U V b hb d hd⟩
        let pU : Path (anchor U b a) (anchor U b d) :=
          pW.map (dvr U V).continuous
        let r := (c a).symm.trans ((pU.map (inclusion U).continuous).trans (c d))
        have hrange : Set.range r ⊆ V := by
          rw [Path.trans_range, Path.trans_range, Path.symm_range]
          exact union_subset
            (range_subset_iff.mpr (kpv U V hcover hVs b hb a ha))
            (union_subset (range_subset_iff.mpr (fun t => (pW t).2.2))
              (range_subset_iff.mpr (kpv U V hcover hVs b hb d hd)))
        refine ⟨Path.Homotopic.Quotient.mk pU, ?_⟩
        exact Path.Homotopic.Quotient.eq.mpr
          (hVs.rpb p r hp (range_subset_iff.mp hrange))
  obtain ⟨r, hr⟩ := hgen q
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective r
  let r' : Path x y := r.cast (d0j U b x.1 x.2).symm (d0j U b y.1 y.2).symm
  refine ⟨Path.Homotopic.Quotient.mk r', ?_⟩
  have h := Path.Homotopic.iZ3 (c x.1) (c y.1)
    (r.map (inclusion U).continuous) (r'.map (inclusion U).continuous)
    (e4T U V hcover hVs b hb x.1 x.2)
    (e4T U V hcover hVs b hb y.1 y.2) (fun _ => rfl)
  exact (hr.trans (Path.Homotopic.Quotient.eq.mpr h)).symm
theorem abYF
    {X : Type*} [Qc X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hVs : IsSimplyConnected V) (hW : Qy (U ∩ V))
    (b : U) (hb : b.1 ∈ V) :
    Function.Surjective (FundamentalGroup.map (inclusion U) b) :=
  fun q => abYE U V hU hV hcover hVs hW b hb b b q
theorem abYG
    {X : Type*} [Qc X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hUp : Qy U) (hVs : IsSimplyConnected V)
    (hW : Qy (U ∩ V)) (b : ↥(U ∩ V))
    (dhW : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) b)) :
    Ja X := by
  let bU : U := ⟨b, b.property.1⟩
  let bV : V := ⟨b, b.property.2⟩
  let : Ja V := hVs
  let : Qx X := pathConnectedSpace_iff_univ.mpr
    (hcover ▸ hUp.union (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) ⟨b, b.property⟩)
  have hsurj := abYF U V hU hV hcover hVs hW
    bU b.property.2
  have cii (a : FundamentalGroup X (b : X)) : a = 1 := by
    obtain ⟨c, rfl⟩ := hsurj a
    obtain ⟨d, rfl⟩ := dhW c
    change FundamentalGroup.map (inclusion U)
      (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U) b)
      (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : U ∩ V ⊆ U)) b d) = 1
    rw [← FundamentalGroup.map_comp_apply]
    change FundamentalGroup.map ((inclusion V).comp
      (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V))) b d = 1
    rw [FundamentalGroup.map_comp_apply]
    have hd : FundamentalGroup.map
        (ContinuousMap.inclusion (inter_subset_right : U ∩ V ⊆ V)) b d = 1 :=
      Subsingleton.elim _ _
    rw [hd, map_one]
  let : Subsingleton (FundamentalGroup X (b : X)) :=
    ⟨fun a c => (cii a).trans (cii c).symm⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x p => ?_⟩
  have hx : Subsingleton (FundamentalGroup X x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (b : X) x).symm.injective.subsingleton
  have hp : (Path.Homotopic.Quotient.mk p : FundamentalGroup X x) =
      Path.Homotopic.Quotient.mk (Path.refl x) := hx.elim _ _
  exact Path.Homotopic.Quotient.eq.mp hp
end PoincareMT.aY.acr
end
section
open Set
namespace PoincareMT.aY.aqa
local notation "P2" => (ℝ × ℝ)
theorem actz
    {p : ℝ} [Fact (0 < p)] {I J : Type*} [Finite I] [Finite J]
    (a b : I → P2) (c d : J → P2) (hcd : ∀ j, c j ≠ d j)
    (ej2 : ∀ i k, i ≠ k →
      segment ℝ (a i) (b i) ∩ segment ℝ (a k) (b k) ⊆ {a i, b i})
    (ej3 : ∀ j k, j ≠ k →
      segment ℝ (c j) (d j) ∩ segment ℝ (c k) (d k) ⊆ {c j, d j})
    (C₀ C₁ : Set (Qp p × Qp p))
    (ej4 : ∀ z ∈ Icc (-p) (2 * p) ×ˢ Icc (-p) (2 * p),
      ((z.1 : Qp p), (z.2 : Qp p)) ∈ C₀ ↔
        z ∈ ⋃ i, segment ℝ (a i) (b i))
    (gd5 : ∀ z ∈ Icc (-p) (2 * p) ×ˢ Icc (-p) (2 * p),
      ((z.1 : Qp p), (z.2 : Qp p)) ∈ C₁ ↔
        z ∈ ⋃ j, segment ℝ (c j) (d j)) :
    ∃ v : P2, ‖v‖ < p / 4 ∧
      (C₀ ∩ (fun q => q + ((v.1 : Qp p), (v.2 : Qp p))) '' C₁).Finite ∧
      ∀ q ∈ C₀ ∩ (fun q => q + ((v.1 : Qp p), (v.2 : Qp p))) '' C₁,
        ∃ (A : P2 ≃ᴬ[ℝ] P2) (U : Set P2),
          IsOpen U ∧ A 0 ∈ U ∧ (((A 0).1 : Qp p), ((A 0).2 : Qp p)) = q ∧
          (∀ z, A z ∈ U →
            ((((A z).1 : Qp p), ((A z).2 : Qp p)) ∈ C₀ ↔ z.2 = 0)) ∧
          ∀ z, A z ∈ U →
            ((((A z).1 : Qp p), ((A z).2 : Qp p)) ∈
              (fun q => q + ((v.1 : Qp p), (v.2 : Qp p))) '' C₁ ↔ z.1 = 0) := by
  have hp : 0 < p := Fact.out
  let π (z : P2) := ((z.1 : Qp p), (z.2 : Qp p))
  let W : Set P2 := Ioo (-p) (2 * p) ×ˢ Ioo (-p) (2 * p)
  obtain ⟨v, hv, hfinite, abp⟩ :=
    eEP.actA a b c d hcd
      ej2 ej3 (show 0 < p / 4 by positivity)
  have aXZ (z : P2) :
      z ∈ (⋃ j, segment ℝ (c j + v) (d j + v)) ↔
        z - v ∈ ⋃ j, segment ℝ (c j) (d j) := by
    simp only [mem_iUnion]
    apply exists_congr
    intro j
    have hzv : v + (z - v) = z := by abel
    simpa only [hzv, add_comm v (c j), add_comm v (d j)] using
      (mem_segment_translate ℝ v (x := z - v) (b := c j) (c := d j))
  have actB (z : P2) : π z ∈ (fun q => q + π v) '' C₁ ↔ π (z - v) ∈ C₁ := by
    have hsub : π (z - v) = π z - π v := by
      simp only [π, AddCircle.coe_sub, Prod.sub_def]
    rw [hsub]
    constructor
    · rintro ⟨q, hq, heq⟩
      rwa [(sub_eq_iff_eq_add.mpr heq.symm : π z - π v = q)]
    · intro hz
      exact ⟨π z - π v, hz, sub_add_cancel _ _⟩
  have hWclosed : W ⊆ Icc (-p) (2 * p) ×ˢ Icc (-p) (2 * p) := by
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have nfr (z : P2) (hz : z - v ∈ W) :
      π z ∈ (fun q => q + π v) '' C₁ ↔ z ∈ ⋃ j, segment ℝ (c j + v) (d j + v) := by
    rw [actB, gd5 _ (hWclosed hz), aXZ]
  have hrep (q : Qp p × Qp p) :
      ∃ z : P2, π z = q ∧ z ∈ W ∧ z - v ∈ W := by
    obtain ⟨w, hw⟩ := e5f p q
    let z : P2 := (w.1, w.2)
    have hx := w.1.property
    have hy := w.2.property
    have hvx : |v.1| < p / 4 := (show |v.1| ≤ ‖v‖ by
      simpa only [Real.norm_eq_abs] using norm_fst_le v).trans_lt hv
    have hvy : |v.2| < p / 4 := (show |v.2| ≤ ‖v‖ by
      simpa only [Real.norm_eq_abs] using norm_snd_le v).trans_lt hv
    refine ⟨z, hw, ?_, ?_⟩
    · change (-p < (w.1 : ℝ) ∧ (w.1 : ℝ) < 2 * p) ∧
        (-p < (w.2 : ℝ) ∧ (w.2 : ℝ) < 2 * p)
      constructor <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    · change (-p < (w.1 : ℝ) - v.1 ∧ (w.1 : ℝ) - v.1 < 2 * p) ∧
        (-p < (w.2 : ℝ) - v.2 ∧ (w.2 : ℝ) - v.2 < 2 * p)
      have hvx' := abs_lt.mp hvx
      have hvy' := abs_lt.mp hvy
      constructor <;> constructor <;>
        linarith [hx.1, hx.2, hy.1, hy.2, hvx'.1, hvx'.2, hvy'.1, hvy'.2]
  refine ⟨v, hv, ?_, ?_⟩
  · apply (hfinite.image π).subset
    intro q hq
    obtain ⟨z, hzq, hzW, ksj⟩ := hrep q
    refine ⟨z, ⟨?_, ?_⟩, hzq⟩
    · exact (ej4 z (hWclosed hzW)).mp (show π z ∈ C₀ from hzq.symm ▸ hq.1)
    · exact (nfr z ksj).mp (hzq.symm ▸ hq.2)
  · intro q hq
    obtain ⟨z, hzq, hzW, ksj⟩ := hrep q
    have iup := (ej4 z (hWclosed hzW)).mp
      (show π z ∈ C₀ from hzq.symm ▸ hq.1)
    have e3E := (nfr z ksj).mp (hzq.symm ▸ hq.2)
    let O := W ∩ (fun z : P2 => z - v) ⁻¹' W
    have hW : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
    have hO : IsOpen O := hW.inter (hW.preimage (continuous_id.sub continuous_const))
    obtain ⟨A, U, hU, hzU, hUO, hA0, dHQ, b45⟩ :=
      abp z ⟨iup, e3E⟩ O hO ⟨hzW, ksj⟩
    refine ⟨A, U, hU, hA0.symm ▸ hzU, ?_, ?_, ?_⟩
    · change π (A 0) = q
      rwa [hA0]
    · intro w hw
      exact (ej4 (A w) (hWclosed (hUO hw).1)).trans (dHQ w hw)
    · intro w hw
      exact (nfr (A w) (hUO hw).2).trans (b45 w hw)
end PoincareMT.aY.aqa
end
section
open Set SignType Filter Topology
namespace PoincareMT.aY.dO.Annuli.aqN
variable {X P B C ι : Type*} [Qc X]
  [Qf P] [Qk ℝ P] [Qc B] [Qc C]
private theorem ack2 {Q : ℝ → Prop}
    (hQ : ∀ᶠ t in 𝓝 (0 : ℝ), Q t) : ∃ t, 0 < t ∧ Q t := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hQ
  refine ⟨r / 2, by linarith, hball ?_⟩
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  rw [abs_of_pos (by linarith : 0 < r / 2)]
  linarith
omit [Qk ℝ P] in
private theorem dib.rxC
    {E : ι → Qe X (P × ℝ)} {F : B × ℝ → X}
    {p : B} {s : SignType} (hs : dib E F p s) :
    ∃ i, F (p, 0) ∈ (E i).source ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → sign (E i (F (p, t))).2 = s := by
  obtain ⟨_, i, W, _, hpW, r, hr, hbase, hsign⟩ := hs
  refine ⟨i, hbase p hpW, ?_⟩
  filter_upwards [Iio_mem_nhds hr] with t ht hpos
  exact hsign p hpW t ⟨hpos, ht⟩
omit [Qk ℝ P] in
private theorem rxD
    (T E : Qe X (P × ℝ))
    (F : ℝ → X) (hF : Je F 0)
    (hT : F 0 ∈ T.source) (q : P) (hq : T (F 0) = (q, 0))
    (s v : SignType) (hs : amA.bwU (T.symm.trans E) q s)
    (κ : ℝ) (ju : ∀ᶠ t in 𝓝 (0 : ℝ), (T (F t)).2 = κ * t)
    (hv : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → sign (E (F t)).2 = v) :
    v = s * sign κ := by
  obtain ⟨_, U, hU, hqU, _, hsign⟩ := hs
  have hTF : Je (fun t => T (F t)) 0 :=
    (T.continuousAt hT).comp hF
  have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), T (F t) ∈ U :=
    hTF.preimage_mem_nhds (hU.mem_nhds (hq.symm ▸ hqU))
  have hsource : ∀ᶠ t in 𝓝 (0 : ℝ), F t ∈ T.source :=
    hF.preimage_mem_nhds (T.open_source.mem_nhds hT)
  obtain ⟨t, ht, htu, hts, hth, htv⟩ :=
    ack2 (htarget.and (hsource.and (ju.and hv)))
  have he := hsign (T (F t)) htu
  change sign (E (T.symm (T (F t)))).2 = s * sign (T (F t)).2 at he
  rw [T.left_inv hts, hth, sign_mul, sign_pos ht, mul_one] at he
  exact (htv ht).symm.trans he
theorem ack3
    {S : Set X} (E : ι → Qe X (P × ℝ))
    (hpair : ∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0))
    (lV : ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
      ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
        EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V)
    (T : Qe X (P × ℝ))
    (bTd : ∀ y ∈ T.source, y ∈ S ↔ (T y).2 = 0)
    (F : B × ℝ → X) (G : C × ℝ → X) (p : B) (q : C)
    (hF : Je F (p, (0 : ℝ))) (hG : Je G (q, (0 : ℝ)))
    (hbase : F (p, 0) = G (q, 0)) (hS : F (p, 0) ∈ S)
    (hT : F (p, 0) ∈ T.source) (v w : SignType)
    (hv : dib E F p v) (hw : dib E G q w)
    (κ : ℝ)
    (iZg : ∀ᶠ t in 𝓝 (0 : ℝ), (T (F (p, t))).2 = κ * t)
    (gO4 : ∀ᶠ t in 𝓝 (0 : ℝ), (T (G (q, t))).2 = t) :
    v = sign κ * w := by
  obtain ⟨i, hFi, hv⟩ := hv.rxC
  obtain ⟨j, hGj, hw⟩ := hw.rxC
  have hGi : G (q, 0) ∈ (E i).source := hbase ▸ hFi
  have hGS : G (q, 0) ∈ S := hbase ▸ hS
  obtain ⟨V, hV, hGV, heq⟩ := lV i j ⟨G (q, 0), hGS⟩ ⟨hGi, hGj⟩
  have hFp : Je (fun t : ℝ => F (p, t)) 0 :=
    hF.comp (continuous_const.prodMk continuous_id).continuousAt
  have hGq : Je (fun t : ℝ => G (q, t)) 0 :=
    hG.comp (continuous_const.prodMk continuous_id).continuousAt
  have hw' : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → sign (E i (G (q, t))).2 = w := by
    filter_upwards [hGq.preimage_mem_nhds (hV.mem_nhds hGV), hw] with t ht hwt hpos
    exact (heq ht).trans (hwt hpos)
  let a := (T (F (p, 0))).1
  have ha : T (F (p, 0)) = (a, (0 : ℝ)) :=
    Prod.ext rfl ((bTd _ hT).mp hS)
  have hat : (a, (0 : ℝ)) ∈ T.target := ha ▸ T.map_source hT
  have hai : T.symm (a, (0 : ℝ)) ∈ (E i).source := by
    rw [← ha, T.left_inv hT]
    exact hFi
  have adx : ∀ z ∈ (T.symm.trans (E i)).source,
      ((T.symm.trans (E i)) z).2 = 0 ↔ z.2 = 0 := by
    intro z hz
    change (E i (T.symm z)).2 = 0 ↔ z.2 = 0
    calc
      _ ↔ T.symm z ∈ S := (hpair i (T.symm z) hz.2).symm
      _ ↔ (T (T.symm z)).2 = 0 := bTd (T.symm z) (T.map_target hz.1)
      _ ↔ z.2 = 0 := by rw [T.right_inv hz.1]
  obtain ⟨s, hs⟩ := amA.mZU (T.symm.trans (E i)) adx a ⟨hat, hai⟩
  have hvs := rxD T (E i) (fun t => F (p, t))
    hFp hT a ha s v hs κ iZg hv
  have hws := rxD T (E i) (fun t => G (q, t))
    hGq (hbase ▸ hT) a (hbase ▸ ha) s w hs 1
    (by simpa only [one_mul] using gO4) hw'
  simp only [sign_one, mul_one] at hws
  rw [hvs, hws, mul_comm]
end PoincareMT.aY.dO.Annuli.aqN
end
section
open Set
open scoped unitInterval
namespace PoincareMT.aY.dh7
variable {X : Type*} [Qc X]
private noncomputable def ruB {A : Type*} [Group A]
    (a : (∀ c, cp7 X c) →* A) :
    buB (fun _ : Unit => (univ : Set X)) A where
  value p := a (b3N p)
  map_const x := by rw [acci, map_one]
  square S _ _ := by
    simpa only [map_mul] using congrArg a (acck S)
private noncomputable def ncc {A : Type*} [Group A]
    (U V : Set X)
    (L : buB (fun _ : Unit => (univ : Set U)) A)
    (R : buB (fun _ : Unit => (univ : Set V)) A)
    (hLR : ∀ (p : C(unitInterval, X)) (hU : ∀ t, p t ∈ U) (hV : ∀ t, p t ∈ V),
      L.value (p.bRn U hU) = R.value (p.bRn V hV)) :
    buB (VanKampen.cover U V) A := by
  classical
  let val (p : C(unitInterval, X)) : A :=
    if hp : ∀ t, p t ∈ U then L.value (p.bRn U hp)
    else if hp : ∀ t, p t ∈ V then R.value (p.bRn V hp) else 1
  have hleft (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
      val p = L.value (p.bRn U hp) := by
    simp only [val, dif_pos hp]
  have hright (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ V) :
      val p = R.value (p.bRn V hp) := by
    by_cases h : ∀ t, p t ∈ U
    · rw [hleft p h]; exact hLR p h hp
    · simp only [val, dif_neg h, dif_pos hp]
  refine ⟨val, ?_, ?_⟩
  · intro x
    by_cases hxU : x ∈ U
    · rw [hleft _ (fun _ => hxU)]
      exact L.map_const ⟨x, hxU⟩
    · by_cases hxV : x ∈ V
      · rw [hright _ (fun _ => hxV)]
        exact R.map_const ⟨x, hxV⟩
      · have hnU : ¬ ∀ t : unitInterval, (ContinuousMap.const unitInterval x) t ∈ U :=
          fun h => hxU (h 0)
        have hnV : ¬ ∀ t : unitInterval, (ContinuousMap.const unitInterval x) t ∈ V :=
          fun h => hxV (h 0)
        simp only [val, dif_neg hnU, dif_neg hnV]
  · intro S i hS
    cases i with
    | false =>
      have hU : ∀ z, S z ∈ U := hS
      rw [hleft _ (fun t => hU (t, 0)), hleft _ (fun t => hU (1, t)),
        hleft _ (fun t => hU (0, t)), hleft _ (fun t => hU (t, 1))]
      exact L.square (S.bRn U hU) () (fun _ => mem_univ _)
    | true =>
      have hV : ∀ z, S z ∈ V := hS
      rw [hright _ (fun t => hV (t, 0)), hright _ (fun t => hV (1, t)),
        hright _ (fun t => hV (0, t)), hright _ (fun t => hV (t, 1))]
      exact R.square (S.bRn V hV) () (fun _ => mem_univ _)
private theorem accy {A : Type*} [Group A]
    (U V : Set X)
    (L : buB (fun _ : Unit => (univ : Set U)) A)
    (R : buB (fun _ : Unit => (univ : Set V)) A)
    (hLR : ∀ (p : C(unitInterval, X)) (hU : ∀ t, p t ∈ U) (hV : ∀ t, p t ∈ V),
      L.value (p.bRn U hU) = R.value (p.bRn V hV))
    (p : C(unitInterval, X)) (hp : ∀ t, p t ∈ U) :
    (ncc U V L R hLR).value p = L.value (p.bRn U hp) := by
  simp only [ncc, dif_pos hp]
set_option backward.isDefEq.respectTransparency false in
theorem ruC
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    (hf : ∀ x : (U ∩ V : Set X), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) x))
    (hg : ∀ x : (U ∩ V : Set X), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right) x))
    (x : U) : Function.Injective (FundamentalGroup.map (VanKampen.inclusion U) x) := by
  classical
  let GU := ∀ c, cp7 U c
  let GV := ∀ c, cp7 V c
  let A := Equiv.Perm (GU × GV)
  let f : C((U ∩ V : Set X), U) := ContinuousMap.inclusion inter_subset_left
  let g : C((U ∩ V : Set X), V) := ContinuousMap.inclusion inter_subset_right
  let a : GU →* A := gdI GU GV
  let b : GV →* A := kqE GU GV
  obtain ⟨frame, hframe⟩ := accq f g hf hg
  let kqI (y : V) : A := if hy : y.1 ∈ U then frame ⟨y.1, hy, y.2⟩ else 1
  let L := ruB a
  let R := accz (ruB b) kqI
  have hLR (p : C(unitInterval, X)) (hpU : ∀ t, p t ∈ U) (hpV : ∀ t, p t ∈ V) :
      L.value (p.bRn U hpU) = R.value (p.bRn V hpV) := by
    let pW := p.bRn (U ∩ V) (fun t => ⟨hpU t, hpV t⟩)
    have heq := hframe pW
    have hfp : f.comp pW = p.bRn U hpU := by ext t; rfl
    have hgp : g.comp pW = p.bRn V hpV := by ext t; rfl
    rw [hfp, hgp] at heq
    change a (b3N (p.bRn U hpU)) =
      kqI ⟨p 0, hpV 0⟩ * b (b3N (p.bRn V hpV)) *
        (kqI ⟨p 1, hpV 1⟩)⁻¹
    simp only [kqI, dif_pos (hpU 0), dif_pos (hpU 1)]
    convert heq using 1
    congr 1
  let T := ncc U V L R hLR
  let ruD := T.global (VanKampen.dvo U V hU hV)
    (VanKampen.dvp U V hcover)
  have cFZ {y z : U} (p : Path y z) :
      ruD.value (p.map (VanKampen.inclusion U).continuous).toContinuousMap =
        a (b3N p.toContinuousMap) := by
    change T.extend (VanKampen.dvo U V hU hV)
      (VanKampen.dvp U V hcover) _ = _
    rw [T.fyw (VanKampen.dvo U V hU hV)
      (VanKampen.dvp U V hcover) _ false (fun t => (p t).2)]
    exact accy U V L R hLR _ (fun t => (p t).2)
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      have hhom : (p.map (VanKampen.inclusion U).continuous).Homotopic
          (q.map (VanKampen.inclusion U).continuous) := Path.Homotopic.Quotient.eq.mp hpq
      have ht := ruD.ruE hhom
      rw [cFZ, cFZ] at ht
      have hc := acct (G := GU) GV ht
      have hq : kqD x (MulOpposite.op (Path.Homotopic.Quotient.mk p)) =
          kqD x (MulOpposite.op (Path.Homotopic.Quotient.mk q)) := by
        simpa only [accl] using hc
      exact MulOpposite.op_injective (accm x hq)
end PoincareMT.aY.dh7
end
section
open Set
namespace cxa
variable {B X : Type*} [Qc B] [Qc X]
noncomputable def fwG (z : B × Icc (-1 : ℝ) 1) : B × Ioo (-1 : ℝ) 1 :=
  (z.1, ⟨(z.2 : ℝ) / 2, by
    constructor <;> linarith [z.2.property.1, z.2.property.2]⟩)
theorem abrw : Qo (fwG (B := B)) := by
  unfold fwG
  fun_prop
noncomputable def a4W (e : Qe (B × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) : C(B × Icc (-1 : ℝ) 1, X) :=
  ⟨e ∘ fwG,
    (e.isOpenEmbedding hes).continuous.comp abrw⟩
def c5I (e : Qe (B × Ioo (-1 : ℝ) 1) X) : Set X :=
  range (fun b => e (amA.aT1 b))
def e3K (e : Qe (B × Ioo (-1 : ℝ) 1) X) : Set X :=
  e '' {z | -(1 / 2 : ℝ) < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 / 2}
theorem abrx (e : Qe (B × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) : Function.Injective (a4W e hes) := by
  intro z w h
  have he := (e.isOpenEmbedding hes).isEmbedding.injective h
  refine Prod.ext (congrArg (fun v : B × Ioo (-1 : ℝ) 1 => v.1) he) (Subtype.ext ?_)
  have ht := congrArg (fun v : B × Ioo (-1 : ℝ) 1 => (v.2 : ℝ)) he
  change (z.2 : ℝ) / 2 = (w.2 : ℝ) / 2 at ht
  linarith
theorem abry (e : Qe (B × Ioo (-1 : ℝ) 1) X)
    (hes : e.source = univ) : IsOpen (e3K e) := by
  apply (e.isOpenEmbedding hes).isOpenMap
  have ht : Qo (fun z : B × Ioo (-1 : ℝ) 1 => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const)
theorem mZ9 (e : Qe (B × Ioo (-1 : ℝ) 1) X) :
    c5I e ⊆ e3K e := by
  rintro x ⟨b, rfl⟩
  exact ⟨amA.aT1 b, by constructor <;> norm_num [amA.aT1], rfl⟩
theorem m0a
    (e : Qe (B × Ioo (-1 : ℝ) 1) X) (hes : e.source = univ)
    (z : B × Ioo (-1 : ℝ) 1) : e z ∈ c5I e ↔ (z.2 : ℝ) = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    have he := (e.isOpenEmbedding hes).isEmbedding.injective hb
    exact (congrArg (fun v : B × Ioo (-1 : ℝ) 1 => (v.2 : ℝ)) he).symm
  · intro hz
    exact ⟨z.1, congrArg e (Prod.ext rfl (Subtype.ext hz.symm))⟩
theorem rc5
    (e : Qe (B × Ioo (-1 : ℝ) 1) X) (hes : e.source = univ)
    (z : B × Icc (-1 : ℝ) 1) :
    a4W e hes z ∈ e3K e ↔ -1 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hwz := (e.isOpenEmbedding hes).isEmbedding.injective he
    have ht := congrArg (fun v : B × Ioo (-1 : ℝ) 1 => (v.2 : ℝ)) hwz
    change (w.2 : ℝ) = (z.2 : ℝ) / 2 at ht
    constructor <;> linarith [hw.1, hw.2]
  · intro hz
    refine ⟨fwG z, ?_, rfl⟩
    change -(1 / 2 : ℝ) < (z.2 : ℝ) / 2 ∧ (z.2 : ℝ) / 2 < 1 / 2
    constructor <;> linarith [hz.1, hz.2]
theorem rc6
    (e : Qe (B × Ioo (-1 : ℝ) 1) X) (hes : e.source = univ) :
    e3K e ⊆ range (a4W e hes) := by
  rintro x ⟨z, hz, rfl⟩
  let w : B × Icc (-1 : ℝ) 1 := (z.1, ⟨2 * (z.2 : ℝ), by
    constructor <;> linarith [hz.1, hz.2]⟩)
  refine ⟨w, congrArg e (Prod.ext rfl (Subtype.ext ?_))⟩
  change 2 * (z.2 : ℝ) / 2 = (z.2 : ℝ)
  ring
variable [Nonempty B]
theorem abrz
    (e : Qe (B × Ioo (-1 : ℝ) 1) X) (hes : e.source = univ)
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hunion : U ∪ V = (c5I e)ᶜ)
    (hneg : ∀ z, (z.2 : ℝ) < 0 → e z ∈ U)
    (hpos : ∀ z, 0 < (z.2 : ℝ) → e z ∈ V) :
    ∃ A D : Set X, IsClosed A ∧ IsClosed D ∧ Disjoint A D ∧
      A ⊆ U ∧ D ⊆ V ∧ A.Nonempty ∧ D.Nonempty ∧
      A ∪ range (a4W e hes) ∪ D = univ ∧
      (∀ z, a4W e hes z ∈ A ↔ (z.2 : ℝ) = -1) ∧
      (∀ z, a4W e hes z ∈ D ↔ (z.2 : ℝ) = 1) := by
  classical
  let A := Vᶜ \ e3K e
  let D := Uᶜ \ e3K e
  have hM := abry e hes
  have hAS : A ⊆ U := by
    intro x hx
    have hxP : x ∉ c5I e := fun h => hx.2 (mZ9 e h)
    exact ((hunion.symm.subset hxP)).resolve_right hx.1
  have hDS : D ⊆ V := by
    intro x hx
    have hxP : x ∉ c5I e := fun h => hx.2 (mZ9 e h)
    exact ((hunion.symm.subset hxP)).resolve_left hx.1
  have abrA (z : B × Ioo (-1 : ℝ) 1) : e z ∈ V ↔ 0 < (z.2 : ℝ) := by
    constructor
    · intro hz
      by_contra hn
      have hle : (z.2 : ℝ) ≤ 0 := le_of_not_gt hn
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Set.disjoint_left.mp hUV (hneg z hlt) hz
      · exact (hunion.subset (Or.inr hz)) ((m0a e hes z).mpr heq)
    · exact hpos z
  have mvb (z : B × Ioo (-1 : ℝ) 1) : e z ∈ U ↔ (z.2 : ℝ) < 0 := by
    constructor
    · intro hz
      by_contra hn
      have hle : 0 ≤ (z.2 : ℝ) := le_of_not_gt hn
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Set.disjoint_left.mp hUV hz (hpos z hlt)
      · exact (hunion.subset (Or.inl hz)) ((m0a e hes z).mpr heq.symm)
    · exact hneg z
  have bVa (z : B × Icc (-1 : ℝ) 1) :
      a4W e hes z ∈ A ↔ (z.2 : ℝ) = -1 := by
    change (a4W e hes z ∉ V ∧
      a4W e hes z ∉ e3K e) ↔ _
    rw [rc5]
    change (¬ e (fwG z) ∈ V) ∧ _ ↔ _
    rw [abrA]
    change (¬ 0 < (z.2 : ℝ) / 2) ∧ ¬ (-1 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) ↔ _
    constructor
    · rintro ⟨hnpos, m0b⟩
      have ht : (z.2 : ℝ) ≤ 0 := by linarith [le_of_not_gt hnpos]
      have abrB : ¬ -1 < (z.2 : ℝ) := fun h => m0b ⟨h, by linarith⟩
      exact le_antisymm (le_of_not_gt abrB) z.2.property.1
    · intro hz
      rw [hz]
      norm_num
  have klJ (z : B × Icc (-1 : ℝ) 1) :
      a4W e hes z ∈ D ↔ (z.2 : ℝ) = 1 := by
    change (a4W e hes z ∉ U ∧
      a4W e hes z ∉ e3K e) ↔ _
    rw [rc5]
    change (¬ e (fwG z) ∈ U) ∧ _ ↔ _
    rw [mvb]
    change (¬ (z.2 : ℝ) / 2 < 0) ∧ ¬ (-1 < (z.2 : ℝ) ∧ (z.2 : ℝ) < 1) ↔ _
    constructor
    · rintro ⟨dPn, m0b⟩
      have ht : 0 ≤ (z.2 : ℝ) := by linarith [le_of_not_gt dPn]
      have hnup : ¬ (z.2 : ℝ) < 1 := fun h => m0b ⟨by linarith, h⟩
      exact le_antisymm z.2.property.2 (le_of_not_gt hnup)
    · intro hz
      rw [hz]
      norm_num
  let b : B := Classical.choice inferInstance
  refine ⟨A, D, hV.isClosed_compl.sdiff hM, hU.isClosed_compl.sdiff hM,
    hUV.mono hAS hDS, hAS, hDS, ?_, ?_, ?_, bVa, klJ⟩
  · exact ⟨a4W e hes (b, ⟨-1, by constructor <;> norm_num⟩),
      (bVa _).mpr rfl⟩
  · exact ⟨a4W e hes (b, ⟨1, by constructor <;> norm_num⟩),
      (klJ _).mpr rfl⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hxM : x ∈ e3K e
    · exact Or.inl (Or.inr (rc6 e hes hxM))
    · by_cases hxU : x ∈ U
      · exact Or.inl (Or.inl ⟨fun hxV => Set.disjoint_left.mp hUV hxU hxV, hxM⟩)
      · exact Or.inr ⟨hxU, hxM⟩
end cxa
end
section
open Set
namespace Homeomorph
end Homeomorph
namespace Homeomorph
variable {X Y : Type*} [Qc X] [Qc Y]
theorem abq4 (H : X ≃ₜ Y) {f : X → Y}
    (hf : Function.Surjective f) {P : Set X} {B : Set Y}
    (hH : EqOn H f P) (hmark : ∀ x, f x ∈ B ↔ x ∈ P) (x : X) :
    H x ∈ B ↔ x ∈ P := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hf (H x)
    have hyP : y ∈ P := (hmark y).mp (hy.symm ▸ hx)
    have hyx : y = x := H.injective ((hH hyP).trans hy)
    exact hyx ▸ hyP
  · intro hx
    rw [hH hx]
    exact (hmark x).mpr hx
end Homeomorph
end
section
open Set Topology
namespace ContinuousMap
variable {E X Y : Type*} [Qf E] [Qk ℝ E] [ProperSpace E]
  [Infinite E] [Qc X] [T2Space X] [RegularSpace X]
  [Qc Y] [RegularSpace Y] [T1Space Y]
theorem abs8 (q : C(X, Y)) (hq : IsQuotientMap q)
    (a b : Y) (hab : a ≠ b)
    (abD : ∀ x y, q x = q y ↔ x = y ∨
      (q x = a ∧ q y = a) ∨ (q x = b ∧ q y = b))
    (hA : Qn (q ⁻¹' {a})) (hB : Qn (q ⁻¹' {b}))
    (C : Qe X E) (hCs : C.source = univ) (hCt : C.target = univ)
    (D : Qe Y E) (hDs : D.source = univ) (hDt : D.target = univ)
    {U : Set X} (hU : IsOpen U) (hBU : q ⁻¹' {b} ⊆ U) :
    ∃ K : Set X, Qn K ∧ q ⁻¹' {b} ⊆ interior K ∧ K ⊆ U ∧
      aPk E K (frontier K) := by
  obtain ⟨Q, hQ, rdo, _, b1I⟩ := C.absM hCt
    (hA.union hB) (fun x _ => hCs.symm ▸ mem_univ x)
  have hAQ : q ⁻¹' {a} ⊆ interior Q := fun x hx => rdo (Or.inl hx)
  have hBQ : q ⁻¹' {b} ⊆ interior Q := fun x hx => rdo (Or.inr hx)
  have hsat : q ⁻¹' (q '' interior Q) = interior Q := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rcases (abD x y).mp he.symm with hxy | hAx | hBx
      · exact hxy.symm ▸ hy
      · exact hAQ hAx.1
      · exact hBQ hBx.1
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hqI : IsOpen (q '' interior Q) :=
    hq.rdf isOpen_interior hsat
  have haqI : a ∈ q '' interior Q := by
    obtain ⟨x, hx⟩ := hq.surjective a
    exact ⟨x, hAQ hx, hx⟩
  have abtf (y : Y) : y ∈ D.source := hDs.symm ▸ mem_univ y
  obtain ⟨h, hhs, hht, V, hV, haV, hfix⟩ := D.rdk hDt
    (abtf a) (hqI.sdiff isClosed_singleton) ⟨haqI, hab⟩
  have hhs' : h.source = univ := hhs.trans hDs
  have hb : b ∉ h.target := fun hb => (hht hb).2 rfl
  have hT : IsOpen (({a, b} : Set Y)ᶜ) :=
    ((Set.finite_singleton b).insert a).isClosed.isOpen_compl
  have bqc : (({a, b} : Set Y)ᶜ).Nonempty := by
    obtain ⟨z, hz⟩ := ((Set.finite_singleton (D b)).insert (D a)).exists_notMem
    have hzt : z ∈ D.target := hDt.symm ▸ mem_univ z
    refine ⟨D.symm z, ?_⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro he
      have hv : z = D a := (D.right_inv hzt).symm.trans (congrArg D he)
      exact hz (by simp [hv])
    · intro he
      have hv : z = D b := (D.right_inv hzt).symm.trans (congrArg D he)
      exact hz (by simp [hv])
  have hinj : InjOn q (q ⁻¹' ({a, b} : Set Y)ᶜ) := by
    intro x hx y _ he
    rcases (abD x y).mp he with hxy | hAx | hBx
    · exact hxy
    · exact False.elim (hx (by simp [hAx.1]))
    · exact False.elim (hx (by simp [hBx.1]))
  obtain ⟨R, hRs, hRt, hRq⟩ := hq.absV hT bqc hinj
  have hRs' : R.source = (q ⁻¹' ({a, b} : Set Y))ᶜ := by
    simpa only [preimage_compl] using hRs
  have hRq' : EqOn R q R.source := by
    intro x hx
    exact hRq (hRs ▸ hx)
  obtain ⟨g, c, hc, hpre, e3M, _, ⟨Rg, gWj, iV4, m0j⟩, edc⟩ :=
    q.absm hq a b hab abD R hRs' hRt hRq'
      h hhs' hb hV haV hfix
  have hfcQ : g ⁻¹' {c} ⊆ interior Q := by simpa only [hpre] using hBQ
  have l79 : g ⁻¹' {c} ⊆ U := by simpa only [hpre] using hBU
  obtain ⟨K, hK, hfK, hKU, ga9⟩ := g.abtk c hc e3M
    C hCs hCt Rg gWj iV4 m0j hQ b1I hfcQ
      (edc (interior Q) isOpen_interior hAQ hBQ) hU l79
  exact ⟨K, hK, hpre ▸ hfK, hKU, ga9⟩
end ContinuousMap
end
section
open Set Geometry NormedSpace
namespace PoincareMT.aY.Smoothing
variable {n : ℕ} {theta : ℝ}
noncomputable def dhO (w : a0f n theta)
    (i : Fin (n + 3)) : Finset ℂ := by
  classical
  exact {bzt w i, bzt w (i + 1)}
private theorem abTK (w : a0f n theta) :
    ∀ s ∈ range (dhO w), Qz ℝ ((↑) : s → ℂ) := by
  rintro _ ⟨i, rfl⟩
  have h := (m7x w i).affineIndependent
  have he : (dhO w i : Set ℂ) =
      {bzt w i, bzt w (i + 1)} := by
    simp only [dhO, Finset.coe_pair]
  rw [← he] at h
  exact h
private theorem abTL (w : a0f n theta) :
    ∀ s ∈ range (dhO w), ∀ t ∈ range (dhO w),
      convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ) ⊆
        convexHull ℝ ((s : Set ℂ) ∩ t) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simpa only [dhO, Finset.coe_pair, convexHull_pair, cE6] using
    rm8 w i j
noncomputable def dZ9 (w : a0f n theta) : SimplicialComplex ℝ ℂ :=
  SimplicialComplex.dYo (range (dhO w))
    (abTK w) (abTL w)
theorem m7A (w : a0f n theta) (s : Finset ℂ) :
    s ∈ (dZ9 w).faces ↔ s.Nonempty ∧ ∃ i, s ⊆ dhO w i := by
  change (s.Nonempty ∧ ∃ t ∈ range (dhO w), s ⊆ t) ↔ _
  constructor
  · rintro ⟨hs, _, ⟨i, rfl⟩, hsi⟩
    exact ⟨hs, i, hsi⟩
  · rintro ⟨hs, i, hsi⟩
    exact ⟨hs, _, mem_range_self i, hsi⟩
theorem abTM (w : a0f n theta) :
    (dZ9 w).faces.Finite :=
  SimplicialComplex.gcD (finite_range _) _ _
theorem m7B (w : a0f n theta) :
    (dZ9 w).space = ⋃ i, cE6 w i := by
  rw [dZ9, SimplicialComplex.gXB]
  ext x
  constructor
  · intro hx
    obtain ⟨_, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨i, by
      simpa only [dhO, Finset.coe_pair, convexHull_pair, cE6]
        using hxi⟩
  · intro hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    refine mem_iUnion₂.mpr ⟨_, mem_range_self i, ?_⟩
    simpa only [dhO, Finset.coe_pair, convexHull_pair, cE6] using hxi
theorem rm9 (w : a0f n theta)
    {s : Finset ℂ} (hs : s ∈ (dZ9 w).faces) :
    LinearIndependent ℝ ((↑) : s → ℂ) := by
  obtain ⟨_, i, hsi⟩ := (m7A w s).mp hs
  change LinearIndepOn ℝ id (s : Set ℂ)
  have hi : LinearIndepOn ℝ id
      ({bzt w i, bzt w (i + 1)} : Set ℂ) :=
    m7x w i
  apply hi.mono
  change (s : Set ℂ) ⊆ (dhO w i : Set ℂ) at hsi
  simpa only [dhO, Finset.coe_pair] using hsi
theorem rna (w : a0f n theta) :
    InjOn (NormedSpace.normalize : ℂ → ℂ) (dZ9 w).space := by
  rw [m7B]
  exact abTH w
theorem abTN (w : a0f n theta) :
    NormedSpace.normalize '' (dZ9 w).space = Metric.sphere (0 : ℂ) 1 := by
  rw [m7B]
  exact abTI w
def bbA (n : ℕ) : Qs (Fin (n + 3)) where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ {i, i + 1}}
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, hsi⟩
    exact ⟨hs, fun t hts ht => ⟨ht, i, hts.trans hsi⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, i, by simp⟩
theorem abTO (w : a0f n theta) :
    (dZ9 w).faces =
      {t : Finset ℂ | ∃ s ∈ (bbA n).faces,
        (t : Set ℂ) = bzt w '' (s : Set (Fin (n + 3)))} := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨hne, i, hti⟩ := (m7A w t).mp ht
    have hsub : t ⊆ ({i, i + 1} : Finset (Fin (n + 3))).image (bzt w) := by
      simpa only [Finset.image_insert, Finset.image_singleton, dhO] using hti
    obtain ⟨s, hsi, rfl⟩ := Finset.subset_image_iff.mp hsub
    exact ⟨s, ⟨Finset.image_nonempty.mp hne, i, hsi⟩, Finset.coe_image⟩
  · rintro ⟨s, ⟨hs, i, hsi⟩, hts⟩
    have ht : t = s.image (bzt w) :=
      Finset.coe_injective (hts.trans Finset.coe_image.symm)
    rw [ht, m7A]
    refine ⟨Finset.image_nonempty.mpr hs, i, ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton, dhO] using
      Finset.image_subset_image (f := bzt w) hsi
theorem abTP (w : a0f n theta) :
    (bbA n).bVf (bzt w) :=
  ⟨rm1 w, dZ9 w, abTO w,
    fun _ hs => rm9 w hs,
    rna w⟩
noncomputable def gXC (w : a0f n theta) :
    (bbA n).cjq ℂ :=
  ⟨⟨bzt w, abTP w⟩, abTB w⟩
theorem abTQ :
    Qo (gXC : a0f n theta →
      (bbA n).cjq ℂ) :=
  (abTD.subtype_mk _).subtype_mk _
end PoincareMT.aY.Smoothing
end
section
open Set Topology Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aakc {δ : ℝ} (hδ : 0 < δ) :
    Ja (aZ × Ioo (-δ) δ) := by
  let : Ja aZ := Poincare.Topology.dbA 0
  let : ContractibleSpace (Ioo (-δ) δ) :=
    (convex_Ioo (-δ) δ).contractibleSpace ⟨0, neg_lt_zero.mpr hδ, hδ⟩
  exact ((ContinuousMap.HomotopyEquiv.refl aZ).prodCongr
    (ContractibleSpace.hequiv (Ioo (-δ) δ) Unit).some |>.trans
      (Homeomorph.prodUnique aZ Unit).toHomotopyEquiv).simplyConnectedSpace
theorem aakd
    {A Q : l5.{u}}
    (q : A.carrier → Q.carrier)
    (hq : Qu (𝓡 3) (𝓡 3) ∞ q)
    {U : Set e8} (hU : IsOpen U)
    (c : e8 → Q.carrier)
    (hc : Qd CylModel (𝓡 3) ∞ c U)
    (L : e8 → A.carrier) (hL : ContinuousOn L U)
    (hlift : ∀ p ∈ U, q (L p) = c p) :
    Qd CylModel (𝓡 3) ∞ L U := by
  intro p hp
  let h := hq (L p)
  have yQ : Ql (𝓡 3) (𝓡 3) ∞ h.localInverse (c p) := by
    rw [← hlift p hp]
    exact h.localInverse_contMDiffAt
  have hsmooth := yQ.comp p ((hc p hp).contMDiffAt (hU.mem_nhds hp))
  have iJ : ∀ᶠ x in 𝓝 p, L x ∈ h.localInverse.target :=
    ((hL p hp).continuousAt (hU.mem_nhds hp)).preimage_mem_nhds
      (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  apply (hsmooth.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU.mem_nhds hp, iJ] with x hx htarget
  change L x = h.localInverse (c x)
  rw [← hlift x hx, h.localInverse_left_inv htarget]
theorem z7F
    {A Q : l5.{u}}
    (q : A.carrier → Q.carrier)
    (hq : Qu (𝓡 3) (𝓡 3) ∞ q) (hcover : IsCoveringMap q)
    (c : Qe e8 Q.carrier)
    (hc : Qd CylModel (𝓡 3) ∞ c c.source)
    (hci : Qd (𝓡 3) CylModel ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : c.source = univ ×ˢ Ioo (-δ) δ)
    (z₀ : aZ) (a₀ : A.carrier) (ha₀ : q a₀ = c (z₀, 0)) :
    ∃ C : Qe e8 A.carrier,
      C.source = c.source ∧ C (z₀, 0) = a₀ ∧
      Qd CylModel (𝓡 3) ∞ C C.source ∧
      Qd (𝓡 3) CylModel ∞ C.symm C.target ∧
        ∀ p ∈ c.source, q (C p) = c p := by
  classical
  let D := aZ × Ioo (-δ) δ
  let : Ja D := aakc hδ
  let : LocallyPathConnectedSpace aZ :=
    ChartedSpace.locallyPathConnectedSpace (Qa ℝ (Fin 2)) aZ
  let : LocallyPathConnectedSpace (Ioo (-δ) δ) := isOpen_Ioo.locallyPathConnectedSpace
  let e : D ≃ₜ c.source :=
    ((Homeomorph.Set.univ aZ).symm.prodCongr
      (Homeomorph.refl (Ioo (-δ) δ))).trans
        ((Homeomorph.Set.prod univ (Ioo (-δ) δ)).symm.trans
          (Homeomorph.setCongr hsource.symm))
  let f : D → Q.carrier := fun p => c (e p).val
  have hf : IsOpenEmbedding f := c.isOpenEmbedding_restrict.comp e.isOpenEmbedding
  let d₀ : D := (z₀, ⟨0, neg_lt_zero.mpr hδ, hδ⟩)
  obtain ⟨F, hF₀, hqF, aRc⟩ :=
    Poincare.Topology.aake hcover hf d₀ a₀ ha₀
  let L : e8 → A.carrier :=
    fun p => if hp : p ∈ c.source then F (e.symm ⟨p, hp⟩) else a₀
  have hL (p : c.source) : L p.val = F (e.symm p) := by
    simp only [L, dif_pos p.property]
  have qK2 : ContinuousOn L c.source := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert F.continuous.comp e.symm.continuous using 1
    funext p
    exact hL p
  have hlift (p : e8) (hp : p ∈ c.source) : q (L p) = c p := by
    rw [hL ⟨p, hp⟩]
    have hh := congrFun hqF (e.symm ⟨p, hp⟩)
    change q (F (e.symm ⟨p, hp⟩)) = c (e (e.symm ⟨p, hp⟩)).val at hh
    simpa only [e.apply_symm_apply] using hh
  have himage : L '' c.source = range F := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e.symm ⟨p, hp⟩, (hL ⟨p, hp⟩).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(e p).val, (e p).property, (hL (e p)).trans
        (congrArg F (e.symm_apply_apply p))⟩
  have yQ : ∀ p ∈ c.source, c.symm (q (L p)) = p := by
    intro p hp
    rw [hlift p hp, c.left_inv hp]
  have hmaps : MapsTo q (L '' c.source) c.target := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hlift p hp]
    exact c.map_source hp
  let C : Qe e8 A.carrier := {
    toFun := L
    invFun := c.symm ∘ q
    source := c.source
    target := L '' c.source
    map_source' := fun _ hp => mem_image_of_mem L hp
    map_target' := by
      rintro _ ⟨p, hp, rfl⟩
      change c.symm (q (L p)) ∈ c.source
      rw [yQ p hp]
      exact hp
    left_inv' := yQ
    right_inv' := by
      rintro _ ⟨p, hp, rfl⟩
      change L (c.symm (q (L p))) = L p
      rw [yQ p hp]
    open_source := c.open_source
    open_target := himage.symm ▸ aRc.isOpen_range
    continuousOn_toFun := qK2
    continuousOn_invFun := c.symm.continuousOn.comp hq.contMDiff.continuous.continuousOn hmaps }
  refine ⟨C, rfl, ?_, ?_, ?_, hlift⟩
  · have hp : (z₀, (0 : ℝ)) ∈ c.source := hsource.symm ▸ ⟨mem_univ _, neg_lt_zero.mpr hδ, hδ⟩
    change L (z₀, 0) = a₀
    rw [hL ⟨(z₀, 0), hp⟩]
    exact hF₀
  · exact aakd q hq c.open_source c hc L qK2 hlift
  · exact hci.comp hq.contMDiff.contMDiffOn hmaps
end PoincareMT.M38
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.M38
variable {M : Type*} [Qc M] [T2Space M]
  [Qg (Qa ℝ (Fin 3)) M]
theorem aaau
    {G : Type*} [Group G] [MulAction G vG]
    (q : vG → M) (hq : Qu (𝓡 3) (𝓡 3) ∞ q)
    (hsurj : Function.Surjective q)
    (e : G → Diffeomorph (𝓡 3) (𝓡 3) vG vG ∞)
    (he : ∀ (g : G) (x : vG), e g x = g • x)
    (av3 : ∀ (g : G) (x : vG), q (g • x) = q x)
    (hfree : ∀ (g : G) (x : vG), g • x = x → g = 1)
    (hfibers : ∀ (x y : vG), q x = q y → ∃ g : G, y = g • x)
    (f : aZ → M) (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) :
    ∃ F : G → aZ → vG,
      (∀ g, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (F g)) ∧
      (∀ g z, q (F g z) = f z) ∧
      (∀ g h z, F (g * h) z = g • F h z) ∧
      (∀ g h, g ≠ h → Disjoint (range (F g)) (range (F h))) ∧
      q ⁻¹' range f = ⋃ g, range (F g) := by
  let z₀ : aZ := Poincare.Topology.by8 0
  obtain ⟨p₀, hp₀⟩ := hsurj (f z₀)
  have hcover : IsCoveringMap q :=
    isLocalHomeomorph_iff_isCoveringMap.mp hq.isLocalHomeomorph
  obtain ⟨L, hL, _, hqL⟩ := z9x q hq hcover f hf z₀ p₀ hp₀
  let F : G → aZ → vG := fun g z => e g (L z)
  have hF (g : G) : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (F g) :=
    hL.emA (e g).isLocalDiffeomorph
      ((e g).injective.comp hL.isEmbedding.injective)
  have hqF (g : G) (z : aZ) : q (F g z) = f z := by
    change q (e g (L z)) = f z
    rw [he, av3, hqL]
  refine ⟨F, hF, hqF, ?_, ?_, ?_⟩
  · intro g h z
    change e (g * h) (L z) = g • e h (L z)
    rw [he, he, mul_smul]
  · intro g h hgh
    apply disjoint_left.mpr
    rintro x ⟨a, ha⟩ ⟨b, hb⟩
    have hab : a = b := hf.isEmbedding.injective
      ((hqF g a).symm.trans ((congrArg q (ha.trans hb.symm)).trans (hqF h b)))
    subst b
    have heq : g • L a = h • L a := by
      simpa only [F, he] using ha.trans hb.symm
    have hfix : (h⁻¹ * g) • L a = L a := by
      rw [mul_smul, heq, inv_smul_smul]
    have hunit := hfree (h⁻¹ * g) (L a) hfix
    exact hgh (by simpa using congrArg (h * ·) hunit)
  · ext x
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨g, hg⟩ := hfibers (L z) x ((hqL z).trans hz)
      exact mem_iUnion.mpr ⟨g, z, by simpa only [F, he] using hg.symm⟩
    · intro hx
      obtain ⟨g, z, rfl⟩ := mem_iUnion.mp hx
      exact ⟨z, (hqF g z).symm⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.M38
theorem z88 (Q : l5)
    (f : Q.carrier → ℝ) (hf : Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ X : (x : Q.carrier) → Qb (𝓡 3) x,
      Qj (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% X) ∧
      ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (X x) = 1 := by
  classical
  let : LocallyCompactSpace Q.carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) Q.carrier
  let t (x : Q.carrier) : Set (Qb (𝓡 3) x) :=
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v = 1}
  have hconv (x : Q.carrier) : Convex ℝ (t x) := by
    intro v hv w hw a b _ _ hab
    change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (a • v + b • w) = 1
    rw [map_add, map_smul, map_smul, hv, hw]
    simpa only [smul_eq_mul, mul_one] using hab
  have hlocal (x : Q.carrier) :
      ∃ U ∈ 𝓝 x, ∃ X : (y : Q.carrier) → Qb (𝓡 3) y,
        Qd (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% X) U ∧
        ∀ y ∈ U, X y ∈ t y := by
    obtain ⟨w, hw⟩ : ∃ w : Qb (𝓡 3) x,
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x w ≠ 0 := by
      by_contra h
      push Not at h
      exact hreg x (ContinuousLinearMap.ext h)
    let e := trivializationAt (Qa ℝ (Fin 3)) (Qb (𝓡 3)) x
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    let v := (e ⟨x, w⟩).2
    let Y (y : Q.carrier) : Qb (𝓡 3) y := e.symm y v
    have hYx : Y x = w := e.symm_apply_apply_mk hx w
    have hY : Qd (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ (T% Y) e.baseSet := by
      apply e.contMDiffOn_section_baseSet_iff.mpr
      apply contMDiffOn_const.congr
      intro y hy
      change (e ⟨y, e.symm y v⟩).2 = v
      rw [e.apply_mk_symm hy]
    let d (y : Q.carrier) : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (Y y)
    have hd : Qd (𝓡 3) 𝓘(ℝ, ℝ) ∞ d e.baseSet :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp_contMDiffOn
        ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp_contMDiffOn hY)
    have hdx : d x ≠ 0 := by simpa only [d, hYx] using hw
    let U := e.baseSet ∩ {y | d y ≠ 0}
    have hU : U ∈ 𝓝 x := inter_mem (e.open_baseSet.mem_nhds hx)
      ((hd.continuousOn.continuousAt (e.open_baseSet.mem_nhds hx)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hdx))
    refine ⟨U, hU, fun y => (d y)⁻¹ • Y y, ?_, ?_⟩
    · exact ((hd.mono inter_subset_left).inv₀ (fun y hy => hy.2)).smul_section
        (hY.mono inter_subset_left)
    · intro y hy
      change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y ((d y)⁻¹ • Y y) = 1
      rw [map_smul]
      exact inv_mul_cancel₀ hy.2
  obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 3) (n := ⊤) (Qb (𝓡 3) : Q.carrier → Type) t hconv hlocal
  exact ⟨X, X.contMDiff, hX⟩
end PoincareMT.M38
end
section
set_option backward.isDefEq.respectTransparency false
open Set Topology Filter
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
noncomputable def c4g (Q : l5.{u})
    (π : Q.carrier → auS) (hπ : Qj (𝓡 3) (𝓡 1) ∞ π) :
    l5.{u} := by
  let h := a03.mz3 π hπ.continuous
  let := Poincare.Manifold.cj1.chartedSpace
    (H := Qa ℝ (Fin 3)) h
  let := Poincare.Manifold.cj1.isManifold h (𝓡 3) ∞
  let : Qt (a03 π) := borel (a03 π)
  let : Jc (a03 π) := ⟨rfl⟩
  let : SecondCountableTopology (Q.carrier × ℝ) := inferInstance
  let : SecondCountableTopology (a03 π) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact {
    carrier := a03 π
    topologicalSpace := inferInstance
    measurableSpace := inferInstance
    borelSpace := inferInstance
    chartedSpace := inferInstance
    isManifold := inferInstance
    t2Space := inferInstanceAs (T2Space {p : Q.carrier × ℝ // π p.1 = asV p.2})
    t3Space := inferInstanceAs (T3Space {p : Q.carrier × ℝ // π p.1 = asV p.2})
    abd := inferInstance }
def dsK (Q : l5.{u})
    (π : Q.carrier → auS) (hπ : Qj (𝓡 3) (𝓡 1) ∞ π) :
    (c4g Q π hπ).carrier → Q.carrier := a03.projection π
def fr8 (Q : l5.{u})
    (π : Q.carrier → auS) (hπ : Qj (𝓡 3) (𝓡 1) ∞ π) :
    (c4g Q π hπ).carrier → ℝ := a03.height π
variable (Q : l5.{u})
  (π : Q.carrier → auS) (hπ : Qj (𝓡 3) (𝓡 1) ∞ π)
theorem gPO :
    Qu (𝓡 3) (𝓡 3) ∞
      (dsK Q π hπ) :=
  Poincare.Manifold.cj1.isLocalDiffeomorph
    (a03.mz3 π hπ.continuous) (𝓡 3) ∞
theorem mAf :
    Qj (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fr8 Q π hπ) := by
  intro a
  let h := g53 (a03.height π a)
  have yQ : Ql (𝓡 1) 𝓘(ℝ, ℝ) ∞ h.localInverse
      (π (a03.projection π a)) := by
    rw [a03.eA7 π a]
    exact h.localInverse_contMDiffAt
  have hs := yQ.comp a
    ((hπ.comp (gPO Q π hπ).contMDiff) a)
  apply hs.congr_of_eventuallyEq
  filter_upwards [(a03.eA6 π).continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with b hb
  change a03.height π b = h.localInverse (π (a03.projection π b))
  rw [a03.eA7 π b, h.localInverse_left_inv hb]
end PoincareMT.M38
end
section
open Set Filter Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem z9z
    {E H M : Type*} [Qf E] [Qk ℝ E]
    [Qc H] (I : ModelWithCorners ℝ E H)
    [Qc M] [Qg H M]
    {A Q : l5}
    (q : A.carrier → Q.carrier)
    (hq : Qu (𝓡 3) (𝓡 3) ∞ q)
    (L : M → A.carrier) (hL : Qo L)
    (hc : Qj I (𝓡 3) ∞ (q ∘ L)) : Qj I (𝓡 3) ∞ L := by
  intro p
  let h := hq (L p)
  have hs := h.localInverse_contMDiffAt.comp p (hc p)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hL.continuousAt.preimage_mem_nhds
    (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)] with x hx
  exact (h.localInverse_left_inv hx).symm
end PoincareMT.M38
end
section
noncomputable section
open Set Metric
open scoped BigOperators Manifold ContDiff Topology NNReal
universe u
namespace Poincare.Topology
set_option maxHeartbeats 4000000 in
theorem zYO
    {N : Nat} (hN : 3 < N) {M : Type u} [Qc M]
    [Qg (Qa Real (Fin 3)) M]
    [Qh (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    (e : C(M, Qa Real (Fin N)))
    (hs : Qj (𝓡 3) (𝓘(Real, Qa Real (Fin N))) ∞ e)
    (he : _root_.Topology.IsClosedEmbedding e)
    (hi : ∀ p : M, Function.Injective
      (mfderiv (𝓡 3) (𝓘(Real, Qa Real (Fin N))) e p))
    (epsilon : NNReal) (hepsilon : 0 < epsilon)
    (oQ : (epsilon : Real) ≤ brC N (N - 4) / (1000 * (N + 1)))
    (hmax : Real) (iJJ : 0 < hmax) :
    ∃ h : Real, 0 < h ∧ h < hmax ∧
    ∃ rho : Real, 0 < rho ∧ 6 * (N + 1 : Real) * h < rho ∧
    ∃ K : Geometry.SimplicialComplex Real (Qa Real (Fin N)),
      Set.Finite K.faces ∧
      (∀ x, infDist x (Set.range e) ≤ 10 * (N + 1 : Real) * h → x ∈ K.space) ∧
      (∀ s ∈ K.faces, s.card ≤ N + 1 ∧
        diam (convexHull Real (s : Set (Qa Real (Fin N)))) ≤
          2 * (N + 1 : Real) * h ∧
        (2 ≤ s.card → ∀ v ∈ s,
          h / 4 ≤ infDist v
            (affineSpan Real ((s.erase v : Finset (Qa Real (Fin N))) :
              Set (Qa Real (Fin N))) : Set (Qa Real (Fin N))))) ∧
      (∀ s ∈ K.faces, s.card + 3 ≤ N →
        ∀ x ∈ convexHull Real (s : Set (Qa Real (Fin N))),
          brC N (N - 4) * h < infDist x (Set.range e)) ∧
      (∀ p : M, ∃ g : Qe (aP3 e p) M,
        g.source = ball 0 (2 * rho) ∧ g 0 = p ∧
        (∀ v ∈ g.source,
          (aP3 e p).orthogonalProjectionOnto (e (g v) - e p) = v) ∧
        LipschitzOnWith epsilon (fun v : aP3 e p =>
          e (g v) - e p - (v : Qa Real (Fin N))) g.source ∧
        (∀ q : M, dist (e q) (e p) < rho → q ∈ g.target)) ∧
      (∀ s ∈ K.faces,
        (∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) →
        N - 2 ≤ s.card ∧
        (∀ v ∈ s, ∃ t ∈ dHh (Set.range e) (N - 2) s, v ∈ t) ∧
        ∃ w : Qa Real (Fin N) → Real,
          (∀ v ∈ s, 0 ≤ w v) ∧ (∑ v ∈ s, w v) = 1 ∧
          (∑ v ∈ s, w v • v) = ccI (Set.range e) (N - 2) s ∧
          ∀ v ∈ s, brC N (N - 4) /
            (2 * (N + 1 : Real) * (2 : Real) ^ (N + 1)) ≤ w v) ∧
      (∀ s ∈ K.faces, s.card = N - 2 →
        (∃ q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) →
        ∃! q : M, e q ∈ convexHull Real (s : Set (Qa Real (Fin N)))) := by
  classical
  let E := Qa Real (Fin N)
  let L : Real := N + 1
  let b := brC N (N - 4)
  have hL : 0 < L := by dsimp [L]; positivity
  have hb : 0 < b := by
    dsimp [b, brC, b2R, dWO]
    positivity
  obtain ⟨h, hh, iJK, rho, jD, bz9, K, iJL, eZd,
      eZl, iJM, hg, hlocal⟩ :=
    zYP hN e hs he hi epsilon hepsilon oQ hmax iJJ
  have ahv (s : Finset E) (hsK : s ∈ K.faces)
      (nZ : ∃ q : M, e q ∈ convexHull Real (s : Set E)) :
      ∀ v ∈ s, ∃ t : Finset E, t ∈ K.faces ∧ t ⊆ s ∧ v ∈ t ∧ t.card = N - 2 ∧
        ∃! q : M, e q ∈ convexHull Real (t : Set E) := by
    obtain ⟨q0, hq0⟩ := nZ
    have hsize : ∀ x ∈ convexHull Real (s : Set E), ‖x - e q0‖ ≤ 6 * L * h := by
      intro x hx
      calc
        ‖x - e q0‖ = dist x (e q0) := (dist_eq_norm _ _).symm
        _ ≤ diam (convexHull Real (s : Set E)) :=
          dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull Real).isBounded hx hq0
        _ ≤ 2 * L * h := (eZl s hsK).2.1
        _ ≤ 6 * L * h := by nlinarith [mul_pos hL hh]
    intro v hv
    obtain ⟨t, htK, hts, hvt, htc, x0, hx0, ciy, q, hq, zL, huniq⟩ :=
      (hlocal q0 s hsK hsize).2 v hv ⟨q0, hq0⟩
    exact ⟨t, htK, hts, hvt, htc, q, hq, huniq⟩
  refine ⟨h, hh, iJK, rho, jD, bz9, K, iJL, eZd,
    eZl, iJM, hg, ?_, ?_⟩
  · intro s hsK nZ
    have hinc : ∀ v ∈ s, ∃ t : Finset E, t ⊆ s ∧ v ∈ t ∧ t.card = N - 2 ∧
        ∃ x ∈ convexHull Real (t : Set E), x ∈ Set.range e := by
      intro v hv
      obtain ⟨t, _, hts, hvt, htc, q, hq, _⟩ := ahv s hsK nZ v hv
      exact ⟨t, hts, hvt, htc, e q, hq, Set.mem_range_self q⟩
    have nW : N - 2 ≤ s.card := by
      obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hsK
      obtain ⟨t, hts, _, htc, _⟩ := hinc v hv
      rw [← htc]
      exact Finset.card_le_card hts
    have o8 : ∀ t : Finset E, t ⊆ s → t.card < N - 2 →
        ∀ y ∈ convexHull Real (t : Set E), b * h ≤ infDist y (Set.range e) := by
      intro t hts htcard y hy
      have htne : t.Nonempty := by
        by_contra hn
        have ht := Finset.not_nonempty_iff_eq_empty.mp hn
        simp only [ht, Finset.coe_empty, convexHull_empty, Set.mem_empty_iff_false] at hy
      exact (iJM t (K.down_closed hsK hts htne) (by omega) y hy).le
    obtain ⟨w, hw, bDH, eIq, a8M⟩ := qAV
      (Set.range e) (N - 2) (by omega) s (K.nonempty_of_mem_faces hsK)
        (b * h) (2 * L * h) (mul_pos hb hh) (by positivity)
        (eZl s hsK).2.1 o8 hinc
    refine ⟨nW, ?_, w, hw, bDH, eIq, ?_⟩
    · intro v hv
      obtain ⟨t, hts, hvt, htc, htm⟩ := hinc v hv
      exact ⟨t, (efq (Set.range e) (N - 2) s t).mpr
        ⟨hts, htc, htm⟩, hvt⟩
    · intro v hv
      have hpow : (2 : Real) ^ s.card ≤ (2 : Real) ^ (N + 1) :=
        pow_le_pow_right₀ (by norm_num) (eZl s hsK).1
      calc
        b / (2 * L * (2 : Real) ^ (N + 1)) ≤ b / (2 * L * (2 : Real) ^ s.card) :=
          div_le_div_of_nonneg_left hb.le (by positivity)
            (mul_le_mul_of_nonneg_left hpow (by positivity))
        _ = b * h / ((2 * L * h) * (2 : Real) ^ s.card) := by
          field_simp
        _ ≤ w v := a8M v hv
  · intro s hsK hcard nZ
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hsK
    obtain ⟨t, htK, hts, hvt, htc, huniq⟩ := ahv s hsK nZ v hv
    have heq : t = s := Finset.eq_of_subset_of_card_le hts (by omega)
    simpa only [heq] using huniq
end Poincare.Topology
end
end
section
open Set Metric
open scoped BigOperators
universe u v
namespace Poincare.Topology
open scoped Classical in
theorem zZ8
    {E : Type u} [Qf E] [Qk Real E]
    {I : Type v} [PartialOrder I]
    (s : I → Finset E) (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (hsne : ∀ i, (s i).Nonempty)
    (a : Real) (ha : 0 < a)
    (halt : ∀ i, ∀ v ∈ s i,
      a ≤ infDist v (affineSpan Real (((s i).erase v : Finset E) : Set E) : Set E))
    (c d : I → E) (eta : Real) (jh : 0 < eta)
    (hc : ∀ i, ∃ w : E → Real, (∀ v ∈ s i, eta ≤ w v) ∧
      (∑ v ∈ s i, w v) = 1 ∧ (∑ v ∈ s i, w v • v) = c i)
    (delta : Real) (hdelta : 0 ≤ delta) (hd : ∀ i, ‖d i - c i‖ ≤ delta)
    (t : Finset I) (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (w : I → Real) (f4n : ∑ i ∈ t, w i = 0) :
    ‖∑ i ∈ t, w i • (d i - c i)‖ ≤
      (delta / a * ((1 + eta⁻¹) ^ t.card - 1)) * ‖∑ i ∈ t, w i • c i‖ := by
  classical
  by_cases ht : t.Nonempty
  swap
  · have ht0 := Finset.not_nonempty_iff_eq_empty.mp ht
    simp only [ht0, Finset.sum_empty, norm_zero, mul_zero, le_refl]
  obtain ⟨j, hj, mxL⟩ := Finset.exists_maximal ht
  have hsub (i : t) : s i.val ⊆ s j := by
    rcases hchain i i.property j hj with hij | hji
    · exact (horder i j).mp hij
    · exact (horder i j).mp (mxL i.property hji)
  choose W hW zZ9 dnq using hc
  let C (i : t) (v : s j) : Real := if (v : E) ∈ s i.val then W i.val v else 0
  let S (i : t) : Finset (s j) := Finset.univ.filter (fun v => (v : E) ∈ s i.val)
  have bdI (i : t) (v : s j) : 0 ≤ C i v := by
    dsimp [C]
    split_ifs with hv
    · exact jh.le.trans (hW i v hv)
    · exact le_rfl
  have hC (i : t) (v : s j) : C i v ≠ 0 ↔ v ∈ S i := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hv : (v : E) ∈ s i.val
    · simp only [C, if_pos hv, hv, iff_true]
      exact ne_of_gt (jh.trans_le (hW i v hv))
    · simp only [C, if_neg hv, ne_eq, not_true_eq_false, hv]
  have hSne (i : t) : (S i).Nonempty := by
    obtain ⟨v, hv⟩ := hsne i
    exact ⟨⟨v, hsub i hv⟩, by simp only [S, Finset.mem_filter, Finset.mem_univ,
      true_and, hv]⟩
  have z0a {i k : t} (hik : i < k) : S i ⊂ S k := by
    have z0b : s i.val ⊆ s k.val := (horder i k).mp hik.le
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_, ?_⟩
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z0b (Finset.mem_filter.mp hv).2⟩
    · intro heq
      have hrev : s k.val ⊆ s i.val := by
        intro v hv
        let v' : s j := ⟨v, hsub k hv⟩
        have hmem : v' ∈ S k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [← heq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      exact (not_le_of_gt hik) ((horder k i).mpr hrev)
  have z0c (i : t) (v : s j) (hv : v ∈ S i) : eta ≤ |C i v| := by
    have hv' := (Finset.mem_filter.mp hv).2
    rw [abs_of_nonneg (bdI i v)]
    rw [show C i v = W i.val v from if_pos hv']
    exact hW i v hv'
  have fnp (i : t) : ∑ v : s j, C i v = 1 := by
    calc
      (∑ v : s j, C i v) =
          ∑ v ∈ s j, if v ∈ s i.val then W i.val v else 0 :=
        Finset.sum_coe_sort (s j) (fun v : E => if v ∈ s i.val then W i.val v else 0)
      _ =
          ∑ v ∈ s i.val, if v ∈ s i.val then W i.val v else 0 :=
        (Finset.sum_subset (hsub i) (fun v _ hv => if_neg hv)).symm
      _ = ∑ v ∈ s i.val, W i.val v :=
        Finset.sum_congr rfl (fun v hv => if_pos hv)
      _ = 1 := zZ9 i
  have aMK (i : t) : (∑ v : s j, C i v • (v : E)) = c i.val := by
    calc
      (∑ v : s j, C i v • (v : E)) =
          ∑ v ∈ s j, (if v ∈ s i.val then W i.val v else 0) • v :=
        Finset.sum_coe_sort (s j)
          (fun v : E => (if v ∈ s i.val then W i.val v else 0) • v)
      _ =
          ∑ v ∈ s i.val, (if v ∈ s i.val then W i.val v else 0) • v :=
        (Finset.sum_subset (hsub i) (fun v _ hv => by rw [if_neg hv, zero_smul])).symm
      _ = ∑ v ∈ s i.val, W i.val v • v :=
        Finset.sum_congr rfl (fun v hv => by rw [if_pos hv])
      _ = c i.val := dnq i
  have fGZ (i : t) : ‖C i‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (bdI i v)]
    calc
      C i v ≤ ∑ v' : s j, C i v' :=
        Finset.single_le_sum (fun v' _ => bdI i v') (Finset.mem_univ v)
      _ = 1 := fnp i
  have hsum : ∑ i : t, w i.val = 0 :=
    (Finset.sum_coe_sort t w).trans f4n
  have hbound := zZ5 (s j) a ha (halt j)
    C S hC hSne z0a eta jh z0c fGZ fnp
    (fun i : t => d i.val - c i.val) delta hdelta Finset.univ
    (fun i _ k _ => hchain i i.property k k.property)
    (fun i _ => hd i) (fun i : t => w i.val) hsum
  simp only [aMK, Finset.card_univ, Fintype.card_coe] at hbound
  rw [Finset.sum_coe_sort t (fun i : I => w i • (d i - c i)),
    Finset.sum_coe_sort t (fun i : I => w i • c i)] at hbound
  exact hbound
open scoped Classical in
theorem z0d
    {E : Type u} [Qf E] [Qk Real E]
    {I : Type v} [PartialOrder I]
    (s : I → Finset E) (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (hsne : ∀ i, (s i).Nonempty)
    (a : Real) (ha : 0 < a)
    (halt : ∀ i, ∀ v ∈ s i,
      a ≤ infDist v (affineSpan Real (((s i).erase v : Finset E) : Set E) : Set E))
    (c d : I → E) (eta : Real) (jh : 0 < eta)
    (hc : ∀ i, ∃ w : E → Real, (∀ v ∈ s i, eta ≤ w v) ∧
      (∑ v ∈ s i, w v) = 1 ∧ (∑ v ∈ s i, w v • v) = c i)
    (delta : Real) (hdelta : 0 ≤ delta) (hd : ∀ i, ‖d i - c i‖ ≤ delta)
    (m : Nat) (t : Finset I) (hcard : t.card ≤ m)
    (hchain : ∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i)
    (w : I → Real) (f4n : ∑ i ∈ t, w i = 0) :
    ‖∑ i ∈ t, w i • (d i - c i)‖ ≤
      (delta / a * ((1 + eta⁻¹) ^ m - 1)) * ‖∑ i ∈ t, w i • c i‖ := by
  have h := zZ8 s horder hsne a ha halt c d eta jh
    hc delta hdelta hd t hchain w f4n
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hdelta ha.le)
  exact sub_le_sub_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.mpr jh.le)) hcard) 1
open scoped Classical in
theorem zZc
    {E : Type u} [Qf E] [Qk Real E]
    {I : Type v} [PartialOrder I] [Fintype I]
    (s : I → Finset E) (horder : ∀ i j, i ≤ j ↔ s i ⊆ s j)
    (hsne : ∀ i, (s i).Nonempty)
    (a : Real) (ha : 0 < a)
    (halt : ∀ i, ∀ v ∈ s i,
      a ≤ infDist v (affineSpan Real (((s i).erase v : Finset E) : Set E) : Set E))
    (c d : I → E) (eta : Real) (jh : 0 < eta)
    (hc : ∀ i, ∃ w : E → Real, (∀ v ∈ s i, eta ≤ w v) ∧
      (∑ v ∈ s i, w v) = 1 ∧ (∑ v ∈ s i, w v • v) = c i)
    (delta : Real) (hdelta : 0 ≤ delta) (hd : ∀ i, ‖d i - c i‖ ≤ delta)
    (m : Nat) (hcard : ∀ t : Finset I,
      (∀ i ∈ t, ∀ j ∈ t, i ≤ j ∨ j ≤ i) → t.card ≤ m)
    (hinj : Function.Injective (a3o I c))
    (kappa : NNReal)
    (aaS : delta / a * ((1 + eta⁻¹) ^ m - 1) ≤ (kappa : Real))
    (U : Set E) (hU : Convex Real U)
    (hUr : U ⊆ Set.range (a3o I c)) :
    LipschitzOnWith kappa (fun x => efr c d hinj x - x) U := by
  apply z0e c d hinj kappa _ U hU hUr
  intro t hchain w hsum
  exact (z0d s horder hsne a ha halt
    c d eta jh hc delta hdelta hd m t (hcard t hchain) hchain w hsum).trans
      (mul_le_mul_of_nonneg_right aaS (norm_nonneg _))
end Poincare.Topology
end
section
set_option autoImplicit true
open Set Filter Topology Metric
open scoped Topology
noncomputable section
namespace Poincare.GromovHausdorff
theorem adHZ
    (X : Nat -> axe.{0})
    [forall k, CompleteSpace (X k).carrier]
    (azd : forall delta radius, 0 < delta -> exists N : Nat, forall k n,
      n ∈ b0p (X k).base delta radius → n ≤ N) :
    exists phi : Nat -> Nat,
      exists S : aQW.{0},
        StrictMono phi /\
          (∀ i, Metric.ball (S.stage (i + 1)).base (i : Real) ⊆
            Set.range (S.transition i)) /\
          forall i, exists R : beS
              (fun n => ((bok X azd (phi n) i)
                |>.toaIy).toaxe)
              ((S.stage i).toaIy
                |>.toaxe),
            Tendsto
                (fun n => @Metric.hausdorffDist (R.ambient n).carrier
                  inferInstance (Set.range (R.left n)) (Set.range (R.right n)))
                atTop (nhds 0) /\
              cOf
                (fun n => (bok X azd (phi n) i)
                  |>.toaIy)
                (S.stage i).toaIy := by
  obtain ⟨phi, Y, jw, hmarked⟩ :=
    adH0
      X azd
  have hconv : forall i, cOf
      (fun n => (bok X azd (phi n) i)
        |>.toaIy)
      (Y i).toaIy := by
    intro i
    exact (Classical.choose_spec (hmarked i)).2
  have hexists (i : Nat) :
      exists e : (Y i).carrier -> (Y (i + 1)).carrier,
        Isometry e /\ e (Y i).base = (Y (i + 1)).base /\
          Metric.ball (Y (i + 1)).base (i : Real) ⊆ Set.range e :=
    adH1
      X azd phi Y hconv i
  choose transition dv2 g2k adH2
    using hexists
  let S : aQW.{0} :=
    { stage := Y
      transition := transition
      dv2 := dv2
      g2k := g2k }
  refine ⟨phi, S, jw, ?_, ?_⟩
  · intro i
    simpa [S] using adH2 i
  · intro i
    change exists R : beS
        (fun n => ((bok X azd (phi n) i)
          |>.toaIy).toaxe)
        ((Y i).toaIy.toaxe),
      Tendsto
          (fun n => @Metric.hausdorffDist (R.ambient n).carrier inferInstance
            (Set.range (R.left n)) (Set.range (R.right n)))
          atTop (nhds 0) /\
        cOf
          (fun n => (bok X azd (phi n) i)
            |>.toaIy)
          (Y i).toaIy
    exact hmarked i
theorem tzq
    (X : Nat -> axe.{0})
    [forall k, CompleteSpace (X k).carrier]
    (azd : forall delta radius, 0 < delta -> exists N : Nat, forall k n,
      n ∈ b0p (X k).base delta radius → n ≤ N) :
    exists phi : Nat -> Nat,
      exists S : aQW.{0},
        StrictMono phi /\
          ProperSpace S.aoy.carrier /\
          (∀ i, Metric.ball (S.stage (i + 1)).base (i : Real) ⊆
            Set.range (S.transition i)) /\
          forall i, exists R : beS
              (fun n => ((bok X azd (phi n) i)
                |>.toaIy).toaxe)
              ((S.stage i).toaIy
                |>.toaxe),
            Tendsto
                (fun n => @Metric.hausdorffDist (R.ambient n).carrier
                  inferInstance (Set.range (R.left n)) (Set.range (R.right n)))
                atTop (nhds 0) /\
              cOf
                (fun n => (bok X azd (phi n) i)
                  |>.toaIy)
                (S.stage i).toaIy := by
  obtain ⟨phi, S, jw, hinner, hreal⟩ :=
    adHZ
      X azd
  have hcover :=
    S.ocR hinner
  letI : ProperSpace S.aoy.carrier :=
    S.adH3 hcover
  exact ⟨phi, S, jw, inferInstance, hinner, hreal⟩
end Poincare.GromovHausdorff
end
end
section
open Set Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 2)) M]
theorem eFC (x : M) {r : ℝ}
    (hsub : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    ar0 x r ⊆ (chartAt (Qa ℝ (Fin 2)) x).source := by
  rintro p ⟨z, hz, rfl⟩
  exact (chartAt (Qa ℝ (Fin 2)) x).map_target (hsub (sphere_subset_closedBall hz))
theorem eFD (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    {p : M} (hp : p ∈ (chartAt (Qa ℝ (Fin 2)) x).source) :
    p ∈ ar0 x r ↔
      ‖chartAt (Qa ℝ (Fin 2)) x p - chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 = r ^ 2 := by
  let e := chartAt (Qa ℝ (Fin 2)) x
  constructor
  · rintro ⟨z, hz, rfl⟩
    change ‖e (e.symm z) - e x‖ ^ 2 = r ^ 2
    rw [e.right_inv (hsub (sphere_subset_closedBall hz)), ← dist_eq_norm, mem_sphere.mp hz]
  · intro h
    refine ⟨e p, ?_, e.left_inv hp⟩
    rw [mem_sphere, dist_eq_norm]
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h
theorem adK5
    (c : Qa ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {z : Qa ℝ (Fin 2)} (hz : z ∈ sphere c r) :
    Qw ℝ ∞ (fun w => ‖w - c‖ ^ 2) z ∧
      fderiv ℝ (fun w => ‖w - c‖ ^ 2) z ≠ 0 := by
  refine ⟨((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt, ?_⟩
  have hd := ((hasFDerivAt_id z).sub_const c).norm_sq
  simp only [id_eq] at hd
  have ads : fderiv ℝ (fun w => ‖w - c‖ ^ 2) z (z - c) = 2 * r ^ 2 := by
    rw [hd.fderiv]
    rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, two_smul, ← two_mul,
      ← dist_eq_norm, mem_sphere.mp hz]
  intro hzero
  have heval := congrArg (fun L : (Qa ℝ (Fin 2)) →L[ℝ] ℝ => L (z - c)) hzero
  rw [ads, zero_apply] at heval
  nlinarith [sq_pos_of_pos hr]
theorem nw8 (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    {p : M} (hp : p ∈ ar0 x r) :
    Qw ℝ ∞ (fun z => ‖z - chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2)
        (chartAt (Qa ℝ (Fin 2)) x p) ∧
      fderiv ℝ (fun z => ‖z - chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2)
        (chartAt (Qa ℝ (Fin 2)) x p) ≠ 0 := by
  apply adK5 _ hr
  obtain ⟨z, hz, rfl⟩ := hp
  rwa [(chartAt (EuclideanSpace ℝ (Fin 2)) x).right_inv (hsub (sphere_subset_closedBall hz))]
theorem adK6 (x y : M) {rx ry : ℝ}
    (hrx : 0 < rx) (hry : 0 < ry)
    (c6h : closedBall (chartAt (Qa ℝ (Fin 2)) x x) rx ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    (cE7 : closedBall (chartAt (Qa ℝ (Fin 2)) y y) ry ⊆
      (chartAt (Qa ℝ (Fin 2)) y).target)
    {p : M} (hpx : p ∈ ar0 x rx) (hpy : p ∈ ar0 y ry) :
    ∃ N : Set (Qa ℝ (Fin 2)), IsOpen N ∧
      chartAt (Qa ℝ (Fin 2)) y p ∈ N ∧
      N ⊆ (chartAt (Qa ℝ (Fin 2)) y).target ∧
      (∀ z ∈ N, (chartAt (Qa ℝ (Fin 2)) y).symm z ∈ ar0 y ry ↔
        ‖z - chartAt (Qa ℝ (Fin 2)) y y‖ ^ 2 = ry ^ 2) ∧
      (∀ z ∈ N, (chartAt (Qa ℝ (Fin 2)) y).symm z ∈ ar0 x rx ↔
        ‖chartAt (Qa ℝ (Fin 2)) x ((chartAt (Qa ℝ (Fin 2)) y).symm z) -
          chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2 = rx ^ 2) := by
  let ex := chartAt (Qa ℝ (Fin 2)) x
  let ey := chartAt (Qa ℝ (Fin 2)) y
  have i8C := eFC x c6h hpx
  have eFE := eFC y cE7 hpy
  refine ⟨(ey.symm.trans ex).source, (ey.symm.trans ex).open_source, ?_,
    fun _ hz => hz.1, ?_, ?_⟩
  · refine ⟨ey.map_source eFE, ?_⟩
    change ey.symm (ey p) ∈ ex.source
    rw [ey.left_inv eFE]
    exact i8C
  · intro z hz
    have h := eFD y hry cE7 (ey.map_target hz.1)
    change ey.symm z ∈ ar0 y ry ↔ ‖ey (ey.symm z) - ey y‖ ^ 2 = ry ^ 2 at h
    rwa [ey.right_inv hz.1] at h
  · intro z hz
    exact eFD x hrx c6h hz.2
variable [Qh (𝓡 2) ∞ M]
theorem r2r (x y : M) {rx ry : ℝ}
    (hrx : 0 < rx) (hry : 0 < ry)
    (c6h : closedBall (chartAt (Qa ℝ (Fin 2)) x x) rx ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target)
    (cE7 : closedBall (chartAt (Qa ℝ (Fin 2)) y y) ry ⊆
      (chartAt (Qa ℝ (Fin 2)) y).target)
    {p : M} (hpx : p ∈ ar0 x rx) (hpy : p ∈ ar0 y ry)
    (l7 : cjO x rx y ry) :
    let z := chartAt (Qa ℝ (Fin 2)) y p
    let f := fun w : Qa ℝ (Fin 2) =>
      ‖w - chartAt (Qa ℝ (Fin 2)) y y‖ ^ 2
    let g := fun w : Qa ℝ (Fin 2) =>
      ‖chartAt (Qa ℝ (Fin 2)) x ((chartAt (Qa ℝ (Fin 2)) y).symm w) -
        chartAt (Qa ℝ (Fin 2)) x x‖ ^ 2
    f z = ry ^ 2 ∧ g z = rx ^ 2 ∧ Qw ℝ ∞ f z ∧ Qw ℝ ∞ g z ∧
      fderiv ℝ f z ≠ 0 ∧ ∃ v, fderiv ℝ f z v = 0 ∧ fderiv ℝ g z v ≠ 0 := by
  let ex := chartAt (Qa ℝ (Fin 2)) x
  let ey := chartAt (Qa ℝ (Fin 2)) y
  let z := ey p
  let f := fun w : Qa ℝ (Fin 2) => ‖w - ey y‖ ^ 2
  let g := fun w : Qa ℝ (Fin 2) => ‖ex (ey.symm w) - ex x‖ ^ 2
  change f z = ry ^ 2 ∧ g z = rx ^ 2 ∧ Qw ℝ ∞ f z ∧ Qw ℝ ∞ g z ∧
    fderiv ℝ f z ≠ 0 ∧ ∃ v, fderiv ℝ f z v = 0 ∧ fderiv ℝ g z v ≠ 0
  have i8C := eFC x c6h hpx
  have eFE := eFC y cE7 hpy
  have e8y : ey.symm z = p := ey.left_inv eFE
  have hf : Qw ℝ ∞ f z ∧ fderiv ℝ f z ≠ 0 :=
    nw8 y hry cE7 hpy
  have hg : Qw ℝ ∞ g z := by
    have hey := (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞) (x := y)).contMDiffAt
      (ey.open_target.mem_nhds (ey.map_source eFE))
    have hex := (contMDiffOn_chart (I := 𝓡 2) (n := ∞) (x := x)).contMDiffAt
      (ex.open_source.mem_nhds i8C)
    have aNA : Qw ℝ ∞ (ex ∘ ey.symm) z := by
      have hex' : Ql (𝓡 2) (𝓡 2) ∞ ex (ey.symm z) := e8y.symm ▸ hex
      exact (hex'.comp z hey).contDiffAt
    exact (contDiff_norm_sq ℝ).contDiffAt.comp z (aNA.sub contDiffAt_const)
  refine ⟨(eFD y hry cE7 eFE).mp hpy, ?_, hf.1, hg, hf.2, ?_⟩
  · change ‖ex (ey.symm z) - ex x‖ ^ 2 = rx ^ 2
    rw [e8y]
    exact (eFD x hrx c6h i8C).mp hpx
  · obtain ⟨w, hw, hwp⟩ := hpy
    rw [← r2k (ey y) hry] at hw
    obtain ⟨i, t, ht, htw⟩ := mem_iUnion.mp hw
    let arc := bxc (ey y) ry ((i : ℝ) * Real.pi)
    have hpt : g2t y ry i t = p := (congrArg ey.symm htw).trans hwp
    have ghA : t ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · apply lt_of_le_of_ne ht.1
        intro heq
        exact (l7 i).1 (heq ▸ (hpt.symm ▸ hpx))
      · apply lt_of_le_of_ne ht.2
        intro heq
        exact (l7 i).2.1 (heq ▸ (hpt.symm ▸ hpx))
    have adK7 (u : ℝ) : arc u ∈ ey.target :=
      cE7 (sphere_subset_closedBall (fAl (ey y) hry.le _ u))
    have kzR : arc t = z := by
      rw [← ey.right_inv (adK7 t)]
      exact congrArg ey hpt
    have afn : Qi ℝ ∞ arc :=
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.comp
        ((contDiff_circleMap _ _).comp (contDiff_const.add (contDiff_id.mul contDiff_const)))
    have hconst : f ∘ arc = fun _ => ry ^ 2 := by
      funext u
      have hu := fAl (ey y) hry.le ((i : ℝ) * Real.pi) u
      change ‖arc u - ey y‖ ^ 2 = ry ^ 2
      rw [← dist_eq_norm, mem_sphere.mp hu]
    have hfd := fderiv_comp_deriv t
      (kzR.symm ▸ hf.1.differentiableAt (by simp))
      (afn.differentiable (by simp)).differentiableAt
    have hgd := fderiv_comp_deriv t
      (kzR.symm ▸ hg.differentiableAt (by simp))
      (afn.differentiable (by simp)).differentiableAt
    refine ⟨deriv arc t, ?_, ?_⟩
    · rw [kzR] at hfd
      rw [← hfd, hconst, deriv_const]
    · rw [kzR] at hgd
      rw [← hgd]
      exact (l7 i).2.2 t ghA (hpt.symm ▸ hpx)
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M]
  [Qg (Qa ℝ (Fin 2)) M]
theorem r2v (x : M) {r : ℝ}
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) x x) r ⊆
      (chartAt (Qa ℝ (Fin 2)) x).target) :
    Qn (ar0 x r) :=
  (isCompact_sphere _ _).image_of_continuousOn
    ((chartAt (Qa ℝ (Fin 2)) x).continuousOn_symm.mono
      (sphere_subset_closedBall.trans htarget))
variable [T2Space M]
theorem nxb (s : Finset M) (r : M → ℝ)
    (hpos : ∀ x ∈ s, 0 < r x)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target) :
    acU s r = ⋃ x ∈ s, ar0 x (r x) := by
  unfold acU
  apply iUnion_congr
  intro x
  apply iUnion_congr
  intro hx
  rw [i8A x (isCompact_closedBall _ _) (htarget x hx),
    frontier_closedBall _ (hpos x hx).ne']
  rfl
theorem adLc (s : Finset M) (r : M → ℝ)
    (htarget : ∀ x ∈ s,
      closedBall (chartAt (Qa ℝ (Fin 2)) x x) (r x) ⊆
        (chartAt (Qa ℝ (Fin 2)) x).target)
    (a4A : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z →
      ∀ p ∈ ar0 x (r x), p ∈ ar0 y (r y) →
        p ∉ ar0 z (r z))
    {p : M} (hp : p ∈ ⋃ x ∈ s, ar0 x (r x)) :
    ∃ N : Set M, IsOpen N ∧ p ∈ N ∧
      ((∃ i ∈ s, p ∈ ar0 i (r i) ∧
        N ∩ (⋃ x ∈ s, ar0 x (r x)) = N ∩ ar0 i (r i)) ∨
      (∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧
        p ∈ ar0 i (r i) ∩ ar0 j (r j) ∧
        N ∩ (⋃ x ∈ s, ar0 x (r x)) =
          N ∩ (ar0 i (r i) ∪ ar0 j (r j)))) := by
  classical
  let absent := s.filter (fun x => p ∉ ar0 x (r x))
  let K := ⋃ x ∈ absent, ar0 x (r x)
  have hKcompact : Qn K := absent.isCompact_biUnion (fun x hx =>
    r2v x (htarget x (Finset.mem_filter.mp hx).1))
  have hpK : p ∉ K := by
    intro h
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_filter.mp hx).2 hpx
  have a2U {q : M} (hq : q ∉ K)
      (iJg : q ∈ ⋃ x ∈ s, ar0 x (r x)) :
      ∃ x ∈ s, p ∈ ar0 x (r x) ∧ q ∈ ar0 x (r x) := by
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp iJg
    refine ⟨x, hx, ?_, hqx⟩
    by_contra hpx
    exact hq (mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hpx⟩, hqx⟩)
  refine ⟨Kᶜ, hKcompact.isClosed.isOpen_compl, hpK, ?_⟩
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
  by_cases htwo : ∃ j ∈ s, j ≠ i ∧ p ∈ ar0 j (r j)
  · obtain ⟨j, hj, hji, hpj⟩ := htwo
    refine Or.inr ⟨i, hi, j, hj, hji.symm, ⟨hpi, hpj⟩, ?_⟩
    ext q
    constructor
    · rintro ⟨hqN, hqK⟩
      obtain ⟨x, hx, hpx, hqx⟩ := a2U hqN hqK
      refine ⟨hqN, ?_⟩
      by_cases hxi : x = i
      · exact Or.inl (hxi ▸ hqx)
      by_cases hxj : x = j
      · exact Or.inr (hxj ▸ hqx)
      exact (a4A i hi j hj x hx hji.symm (Ne.symm hxi) (Ne.symm hxj)
        p hpi hpj hpx).elim
    · rintro ⟨hqN, hqi | hqj⟩
      · exact ⟨hqN, mem_iUnion₂.mpr ⟨i, hi, hqi⟩⟩
      · exact ⟨hqN, mem_iUnion₂.mpr ⟨j, hj, hqj⟩⟩
  · refine Or.inl ⟨i, hi, hpi, ?_⟩
    ext q
    constructor
    · rintro ⟨hqN, hqK⟩
      obtain ⟨x, hx, hpx, hqx⟩ := a2U hqN hqK
      have hxi : x = i := by
        by_contra h
        exact htwo ⟨x, hx, h, hpx⟩
      exact ⟨hqN, hxi ▸ hqx⟩
    · rintro ⟨hqN, hqi⟩
      exact ⟨hqN, mem_iUnion₂.mpr ⟨i, hi, hqi⟩⟩
end PoincareMT.Topology.Surface
end
section
open Set Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.Topology.Surface
universe u
variable {M : Type u} [Qc M] [T2Space M]
  [Qg (Qa ℝ (Fin 2)) M]
theorem adNo (q : M) {r : ℝ}
    (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    {A : Set M} (hA : IsPreconnected A) (hdisjoint : Disjoint A (ar0 q r)) :
    A ⊆ (chartAt (Qa ℝ (Fin 2)) q).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) q q) r ∨
      A ⊆ ((chartAt (Qa ℝ (Fin 2)) q).symm ''
        closedBall (chartAt (Qa ℝ (Fin 2)) q q) r)ᶜ := by
  let D := (chartAt (Qa ℝ (Fin 2)) q).symm ''
    closedBall (chartAt (Qa ℝ (Fin 2)) q q) r
  have hclosed : IsClosed D := (e6u q htarget).isClosed
  have hinterior : interior D = (chartAt (Qa ℝ (Fin 2)) q).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) q q) r := by
    dsimp only [D]
    rw [nw5 q htarget, interior_closedBall _ hr.ne']
  have afW : frontier D = ar0 q r := by
    dsimp only [D]
    rw [i8A q (isCompact_closedBall _ _) htarget,
      frontier_closedBall _ hr.ne']
    rfl
  have hcover : A ⊆ interior D ∪ interior Dᶜ := by
    rw [← compl_frontier_eq_union_interior, afW]
    exact disjoint_left.mp hdisjoint
  have hsep : Disjoint (interior D) (interior Dᶜ) :=
    disjoint_left.mpr fun x hx hx' => (interior_subset hx') (interior_subset hx)
  simpa only [hinterior, hclosed.isOpen_compl.interior_eq] using
    hA.subset_or_subset isOpen_interior isOpen_interior hsep hcover
theorem adNp (q : M) {r : ℝ}
    (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    {K : Set M} (agL : ar0 q r ⊆ K) (x : M) :
    connectedComponentIn Kᶜ x ⊆
        (chartAt (Qa ℝ (Fin 2)) q).symm ''
          ball (chartAt (Qa ℝ (Fin 2)) q q) r ∨
      connectedComponentIn Kᶜ x ⊆
        ((chartAt (Qa ℝ (Fin 2)) q).symm ''
          closedBall (chartAt (Qa ℝ (Fin 2)) q q) r)ᶜ := by
  apply adNo q hr htarget
    isPreconnected_connectedComponentIn
  exact disjoint_left.mpr fun z hz adNq =>
    connectedComponentIn_subset Kᶜ x hz (agL adNq)
theorem adNr (q : M) {r : ℝ}
    (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    {K : Set M} (agL : ar0 q r ⊆ K)
    {x y : M} (hx : x ∉ K) (hy : y ∉ K)
    (lU : x ∈ (chartAt (Qa ℝ (Fin 2)) q).symm ''
      ball (chartAt (Qa ℝ (Fin 2)) q q) r)
    (abY : y ∉ (chartAt (Qa ℝ (Fin 2)) q).symm ''
      closedBall (chartAt (Qa ℝ (Fin 2)) q q) r) :
    connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ y := by
  intro heq
  rcases adNp q hr htarget agL x with hin | hout
  · have hymem : y ∈ connectedComponentIn Kᶜ x := heq.symm ▸ mem_connectedComponentIn hy
    exact abY (image_mono ball_subset_closedBall (hin hymem))
  · exact hout (mem_connectedComponentIn hx) (image_mono ball_subset_closedBall lU)
theorem adNs (q : M) {r : ℝ}
    (hr : 0 < r)
    (htarget : closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ⊆
      (chartAt (Qa ℝ (Fin 2)) q).target)
    {K : Set M} (agL : ar0 q r ⊆ K)
    {p : M} (hp : p ∈ ar0 q r) {N s : Set M}
    (hN : N ∈ 𝓝 p) (hlocal : ∀ z ∈ N, z ∈ K ↔ z ∈ ar0 q r)
    (hs : s ∈ 𝓝 p) :
    ∃ x ∈ s, ∃ y ∈ s, x ∉ K ∧ y ∉ K ∧
      x ∈ (chartAt (Qa ℝ (Fin 2)) q).symm ''
        ball (chartAt (Qa ℝ (Fin 2)) q q) r ∧
      y ∉ (chartAt (Qa ℝ (Fin 2)) q).symm ''
        closedBall (chartAt (Qa ℝ (Fin 2)) q q) r ∧
      connectedComponentIn Kᶜ x ≠ connectedComponentIn Kᶜ y := by
  let D := (chartAt (Qa ℝ (Fin 2)) q).symm ''
    closedBall (chartAt (Qa ℝ (Fin 2)) q q) r
  let U := (chartAt (Qa ℝ (Fin 2)) q).symm ''
    ball (chartAt (Qa ℝ (Fin 2)) q q) r
  have hclosed : IsClosed D := (e6u q htarget).isClosed
  have hinterior : interior D = U := by
    dsimp only [D]
    rw [nw5 q htarget, interior_closedBall _ hr.ne']
  have afW : frontier D = ar0 q r := by
    dsimp only [D]
    rw [i8A q (isCompact_closedBall _ _) htarget,
      frontier_closedBall _ hr.ne']
    rfl
  have ah0 : p ∈ frontier D := afW.symm ▸ hp
  have hpU : p ∈ closure U := by
    rw [show closure U = D from r2g q hr htarget]
    exact hclosed.frontier_subset ah0
  have aKQ : p ∈ closure Dᶜ := by
    apply frontier_subset_closure
    simpa only [frontier_compl] using ah0
  obtain ⟨x, ⟨hxs, hxN⟩, hxU⟩ :=
    mem_closure_iff_nhds.mp hpU (s ∩ N) (Filter.inter_mem hs hN)
  obtain ⟨y, ⟨hys, hyN⟩, aoF⟩ :=
    mem_closure_iff_nhds.mp aKQ (s ∩ N) (Filter.inter_mem hs hN)
  have hxK : x ∉ K := by
    intro hxK
    have ag8 : x ∈ frontier D := afW.symm ▸ (hlocal x hxN).mp hxK
    exact ag8.2 (hinterior.symm ▸ hxU)
  have hyK : y ∉ K := by
    intro hyK
    have auv : y ∈ frontier D := afW.symm ▸ (hlocal y hyN).mp hyK
    exact aoF (hclosed.frontier_subset auv)
  exact ⟨x, hxs, y, hys, hxK, hyK, hxU, aoF,
    adNr q hr htarget agL hxK hyK hxU aoF⟩
end PoincareMT.Topology.Surface
end
