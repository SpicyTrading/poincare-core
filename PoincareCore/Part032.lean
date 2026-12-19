/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases
import Mathlib.Topology.LocalAtTarget
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import PoincareCore.Part027
import PoincareCore.Part028
import PoincareCore.Part026
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => IsContinuousRiemannianBundle
local notation:max "Qh" => ContMDiffAt
local notation:max "Qi" => NormedAddCommGroup
local notation:max "Qj" => ContMDiff
local notation:max "Qk" => MDifferentiableAt
local notation:max "Ql" => MeasurableSpace
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => Continuous
local notation:max "Qo" => ContMDiffWithinAt
local notation:max "Qp" => HasCompactSupport
local notation:max "Qq" => BorelSpace
local notation:max "Qr" => NormedSpace
local notation:max "Qs" => EMetricSpace
local notation:max "Qt" => OpenPartialHomeomorph
local notation:max "Qu" => CompleteSpace
local notation:max "Qv" => IsCompact
local notation:max "Qw" => ContDiffOn
local notation:max "Qx" => IntervalIntegrable
local notation:max "Qy" => HasDerivAt
local notation:max "Qz" => TangentBundle
local notation:max "Ja" => MetricSpace
local notation:max "Jb" => Diffeomorph
local notation:max "Jc" => ContDiff
local notation:max "Jd" => HasDerivWithinAt
local notation:max "Je" => TendstoUniformlyOn
local notation:max "Jf" => ProperSpace
local notation:max "Jg" => LocallyCompactSpace
local notation:max "Jh" => IsLocalDiffeomorph
local notation:max "Ji" => InnerProductSpace
local notation:max "Jj" => ContDiffWithinAt
local notation:max "Jk" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
private noncomputable def dne (s : ℝ) : ℝ := Real.smoothTransition (2 - 2 * s)
noncomputable def aXe (s : ℝ) : ℝ := dne s ^ 2
private theorem liQ : Jc ℝ ∞ dne :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
theorem ffR : Jc ℝ ∞ aXe := liQ.pow 2
private theorem liR (s : ℝ) : 0 ≤ dne s :=
  Real.smoothTransition.nonneg _
private theorem uWL (s : ℝ) : dne s ≤ 1 :=
  Real.smoothTransition.le_one _
private theorem oKX {s : ℝ} (hs : s ≤ 1 / 2) : dne s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
private theorem oKY {s : ℝ} (hs : 1 ≤ s) : dne s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem uWM : Antitone dne := by
  intro s t hst
  exact Real.smoothTransition.monotone (by linarith)
theorem liK (s : ℝ) : aXe s ∈ Icc 0 1 := by
  constructor
  · exact sq_nonneg _
  · have h0 := liR s
    have h1 := uWL s
    dsimp [aXe]
    nlinarith
theorem jze {s : ℝ} (hs : s ≤ 1 / 2) : aXe s = 1 := by
  simp only [aXe, oKX hs, one_pow]
theorem liN {s : ℝ} (hs : 1 ≤ s) : aXe s = 0 := by
  simp only [aXe, oKY hs, zero_pow (by decide : 2 ≠ 0)]
theorem liO : Antitone aXe := by
  intro s t hst
  exact (sq_le_sq₀ (liR t) (liR s)).2
    (uWM hst)
private theorem oKZ {f : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hleft : ∀ x ≤ 0, f x = c₀) (hright : ∀ x, 1 ≤ x → f x = c₁)
    {x : ℝ} (hx : x ∉ Icc 0 1) :
    ∃ c : ℝ, f =ᶠ[𝓝 x] (fun _ => c) := by
  by_cases hx0 : x < 0
  · refine ⟨c₀, ?_⟩
    filter_upwards [gt_mem_nhds hx0] with y hy
    exact hleft y hy.le
  · have hx1 : 1 < x := lt_of_not_ge (fun hx1 => hx ⟨le_of_not_gt hx0, hx1⟩)
    refine ⟨c₁, ?_⟩
    filter_upwards [lt_mem_nhds hx1] with y hy
    exact hright y hy.le
private theorem oK0 {f : ℝ → ℝ} {c₀ c₁ : ℝ}
    (hf : Jc ℝ ∞ f)
    (hleft : ∀ x ≤ 0, f x = c₀) (hright : ∀ x, 1 ≤ x → f x = c₁) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      (∀ x, |deriv f x| ≤ B) ∧ (∀ x, |deriv (deriv f) x| ≤ C) := by
  have hf' : Jc ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  have hf'' : Jc ℝ ∞ (deriv (deriv f)) := (contDiff_infty_iff_deriv.mp hf').2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf'.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf''.continuous.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max 1 B, max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hxb : |deriv f x| ≤ B := by simpa only [Real.norm_eq_abs] using hB x hx
      exact hxb.trans (le_max_right _ _)
    · obtain ⟨c, hc⟩ := oKZ hleft hright hx
      rw [hc.deriv_eq, deriv_const, abs_zero]
      exact (zero_le_one.trans (le_max_left _ _))
  · intro x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hxc : |deriv (deriv f) x| ≤ C := by
        simpa only [Real.norm_eq_abs] using hC x hx
      exact hxc.trans (le_max_right _ _)
    · obtain ⟨c, hc⟩ := oKZ hleft hright hx
      have hd : deriv f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hc.deriv] with y hy
        simpa only [deriv_const] using hy
      rw [hd.deriv_eq, deriv_const, abs_zero]
      exact (zero_le_one.trans (le_max_left _ _))
theorem uWG :
    ∃ C₁ C₂ G : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < G ∧
      ∀ s : ℝ, -C₁ ≤ deriv aXe s ∧ deriv aXe s ≤ 0 ∧
        |deriv (deriv aXe) s| ≤ C₂ ∧
        (deriv aXe s) ^ 2 ≤ G * aXe s := by
  obtain ⟨B, _, hB, _, a34, _⟩ := oK0 liQ
    (fun x hx => oKX (by linarith)) (fun _ hx => oKY hx)
  obtain ⟨C₁, C₂, hC₁, hC₂, fO, kJ⟩ := oK0
    ffR (fun x hx => jze (by linarith))
    (fun _ hx => liN hx)
  refine ⟨C₁, C₂, 4 * B ^ 2, hC₁, hC₂, by positivity, ?_⟩
  intro s
  refine ⟨(abs_le.mp (fO s)).1, liO.deriv_nonpos,
    kJ s, ?_⟩
  have hd : deriv aXe s = 2 * dne s * deriv dne s := by
    rw [show aXe = dne ^ 2 from rfl]
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      ((liQ.differentiable (by simp) s).hasDerivAt.pow 2).deriv
  have hsq : (deriv dne s) ^ 2 ≤ B ^ 2 := by
    nlinarith [sq_abs (deriv dne s), a34 s, abs_nonneg (deriv dne s)]
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4 * dne s ^ 2 by positivity)
  rw [hd]
  dsimp only [aXe]
  nlinarith only [hm]
private theorem liS (b s : ℝ) :
    deriv (fun r => aXe (b * r)) s = b * deriv aXe (b * s) := by
  have h := (ffR.differentiable (by simp) (b * s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_mul b)
  simpa only [Function.comp_def, mul_one, mul_comm] using h.deriv
private theorem uWN (b s : ℝ) :
    deriv (deriv (fun r => aXe (b * r))) s =
      b ^ 2 * deriv (deriv aXe) (b * s) := by
  have he : deriv (fun r => aXe (b * r)) =
      fun r => b * deriv aXe (b * r) := funext (liS b)
  rw [he]
  have hd : Jc ℝ ∞ (deriv aXe) :=
    (contDiff_infty_iff_deriv.mp ffR).2
  have h := ((hd.differentiable (by simp) (b * s)).hasDerivAt.comp s
    ((hasDerivAt_id s).const_mul b)).const_mul b
  convert! h.deriv using 1; ring
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option backward.isDefEq.respectTransparency false in
theorem uWO
    (g : RiemannianMetric n M) {U : Set M} {u : M → ℝ}
    (hU : IsOpen U) (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    {x : M} (hx : x ∈ U) (b : ℝ) :
    aOX g (fun y => aXe (b * u y)) x =
      b ^ 2 * (deriv aXe (b * u x)) ^ 2 * aOX g u x := by
  let φ := fun s => aXe (b * s)
  have hφ : Jc ℝ ∞ φ :=
    ffR.comp (contDiff_const.mul contDiff_id)
  have hud := (hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hdir (v : Qb (𝓡 n) x) :
      mvfderiv (𝓡 n) (fun y => aXe (b * u y)) x v =
        (b * deriv aXe (b * u x)) * mvfderiv (𝓡 n) u x v := by
    calc
      _ = deriv φ (u x) * mvfderiv (𝓡 n) u x v := by
        change mvfderiv (𝓡 n) (φ ∘ u) x v = _
        rw [mvfderiv_comp_apply x
          ((hφ.differentiable (by simp)) (u x)).mdifferentiableAt hud v]
        simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
        exact fderiv_eq_deriv_mul (𝕜 := ℝ)
      _ = _ := by rw [liS]
  unfold aOX
  simp only [hdir, mul_pow, ← Finset.mul_sum]
theorem uWQ
    (D : aO g) {U : Set M} {u : M → ℝ}
    (hU : IsOpen U) (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    {x : M} (hx : x ∈ U) (b : ℝ) :
    D.laplacian (fun y => aXe (b * u y)) x =
      b * deriv aXe (b * u x) * D.laplacian u x +
        b ^ 2 * deriv (deriv aXe) (b * u x) * aOX g u x := by
  have hφ : Jc ℝ ∞ (fun s => aXe (b * s)) :=
    ffR.comp (contDiff_const.mul contDiff_id)
  have h := c7B D hU hu hφ hx
  rw [liS, uWN] at h
  exact h
set_option maxHeartbeats 800000 in
theorem uWK
    (D : aO g) {U : Set M} {u : M → ℝ}
    (hU : IsOpen U) (hu : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ u U)
    {x : M} (hx : x ∈ U) {b κ ε C₁ C₂ G : ℝ}
    (hb : 0 < b) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hG : 0 ≤ G)
    (aDT : -C₁ ≤ deriv aXe (b * u x) ∧
      deriv aXe (b * u x) ≤ 0 ∧
      |deriv (deriv aXe) (b * u x)| ≤ C₂ ∧
      (deriv aXe (b * u x)) ^ 2 ≤ G * aXe (b * u x))
    (hd : 0 < u x) (kF : 1 / 2 ≤ b * u x) (hone : b * u x ≤ 1)
    (oR : aOX g u x ≤ 1)
    (ab7 : D.laplacian u x ≤ (n : ℝ) / u x + κ * u x + ε) :
    aOX g (fun y => aXe (b * u y)) x ≤
        G * b ^ 2 * aXe (b * u x) ∧
      -D.laplacian (fun y => aXe (b * u y)) x ≤
        (2 * (n : ℝ) * C₁ + C₂) * b ^ 2 + C₁ * κ + C₁ * b * ε := by
  have d3G : 0 ≤ aOX g u x :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hp0 := (liK (b * u x)).1
  constructor
  · rw [uWO g hU hu hx b]
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left aDT.2.2.2 (sq_nonneg b)) d3G
    have h2 := mul_le_mul_of_nonneg_left oR
      (show 0 ≤ b ^ 2 * (G * aXe (b * u x)) by positivity)
    nlinarith only [h1, h2]
  · rw [uWQ D hU hu hx b]
    have hA0 : 0 ≤ -(b * deriv aXe (b * u x)) :=
      neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le aDT.2.1)
    have hA1 : -(b * deriv aXe (b * u x)) ≤ b * C₁ := by
      have h := mul_le_mul_of_nonneg_left aDT.1 hb.le
      linarith
    have hR : 0 ≤ (n : ℝ) / u x + κ * u x + ε := by positivity
    have h1 := (mul_le_mul_of_nonneg_left ab7 hA0).trans
      (mul_le_mul_of_nonneg_right hA1 hR)
    have kJ : -deriv (deriv aXe) (b * u x) ≤ C₂ := by
      linarith [(abs_le.mp aDT.2.2.1).1]
    have h2a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left kJ (sq_nonneg b)) d3G
    have h2b := mul_le_mul_of_nonneg_left oR (mul_nonneg (sq_nonneg b) hC₂)
    have hratio : b / u x ≤ 2 * b ^ 2 := by
      apply (div_le_iff₀ hd).2
      have h := mul_le_mul_of_nonneg_left kF (show 0 ≤ 2 * b by positivity)
      nlinarith only [h]
    have hn : b * C₁ * ((n : ℝ) / u x) ≤ 2 * (n : ℝ) * C₁ * b ^ 2 := by
      calc
        _ = ((n : ℝ) * C₁) * (b / u x) := by ring
        _ ≤ ((n : ℝ) * C₁) * (2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg (Nat.cast_nonneg _) hC₁)
        _ = _ := by ring
    have hk := mul_le_mul_of_nonneg_left hone (mul_nonneg hC₁ hκ)
    nlinarith only [h1, h2a, h2b, hn, hk]
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Generalized.asS
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K0 K : mO} {F : ald n X time I}
  {D0 : ayA K0} {D : ayA K}
  {V : TopologicalSpace.Opens (Qa ℝ (Fin n))}
theorem u6M
    (e0 : auf F D0 V)
    (q0 : D0.Point × V)
    (hlocal : IsLocalDiffeomorphAt (gI n) (gI n) ∞
      e0.tol9 q0)
    (p : F.Point) (hp : p ∈ hlocal.localInverse.source) :
    mfderiv (gI n) (𝓡 n)
      (fun z : F.Point => (hlocal.localInverse z).2.val) p
      (F.ajt p) = 0 := by
  let q := hlocal.localInverse p
  let kappa := fun z : F.Point => (hlocal.localInverse z).2.val
  have hq : q ∈ hlocal.localInverse.target := hlocal.localInverse.map_source hp
  have hqp : e0.tol9 q = p := hlocal.localInverse_right_inv hp
  have hk : Qf (gI n) (𝓡 n) ∞ kappa
      hlocal.localInverse.source :=
    (contMDiff_subtype_val.comp contMDiff_snd).comp_contMDiffOn
      hlocal.localInverse_contMDiffOn
  have ae3 : (fun s : D0.Point => kappa (e0.tol9 (s, q.2)))
      =ᶠ[𝓝 q.1] (fun _ => q.2.val) := by
    have hn : ∀ᶠ s : D0.Point in 𝓝 q.1, (s, q.2) ∈ hlocal.localInverse.target :=
      (continuous_id.prodMk continuous_const).continuousAt
        (hlocal.localInverse.open_target.mem_nhds hq)
    filter_upwards [hn] with s hs
    dsimp only [kappa]
    rw [hlocal.localInverse_left_inv hs]
  have hzero : mfderiv (𝓡∂ 1) (𝓡 n)
      (fun s : D0.Point => kappa (e0.tol9 (s, q.2))) q.1
      (D0.apD q.1) = 0 := by
    rw [ae3.mfderiv_eq, mfderiv_const]
    rfl
  have hkp : Qk (gI n) (𝓡 n) kappa
      (e0.tol9 (q.1, q.2)) := by
    rw [Prod.mk.eta, hqp]
    exact ((hk p hp).contMDiffAt
      (hlocal.localInverse.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  change mfderiv (𝓡∂ 1) (𝓡 n)
    (kappa ∘ (fun s : D0.Point => e0.tol9 (s, q.2))) q.1
      (D0.apD q.1) = 0 at hzero
  rw [mfderiv_comp_apply q.1 hkp
    ((e0.bAu q.2 q.1).mdifferentiableAt (by simp)),
    e0.bqJ] at hzero
  change mfderiv (gI n) (𝓡 n) kappa (e0.tol9 q)
    (F.ajt (e0.tol9 q)) = 0 at hzero
  rwa [hqp] at hzero
theorem jAU
    (e0 : auf F D0 V)
    (q0 : D0.Point × V)
    (hlocal : IsLocalDiffeomorphAt (gI n) (gI n) ∞
      e0.tol9 q0)
    {C : Type v} [Qc C]
    (e : a7V F D C) (c : C)
    (a b : D.Point) (hab : a.val ≤ b.val)
    (acW : ∀ t : D.Point, a.val ≤ t.val → t.val ≤ b.val →
      e.tol9 (t, c) ∈ hlocal.localInverse.source) :
    (hlocal.localInverse (e.tol9 (a, c))).2 =
      (hlocal.localInverse (e.tol9 (b, c))).2 := by
  let kappa := fun z : F.Point => (hlocal.localInverse z).2.val
  let U := (fun t : D.Point => e.tol9 (t, c)) ⁻¹' hlocal.localInverse.source
  have hU : IsOpen U := hlocal.localInverse.open_source.preimage
    (e.bAu c).continuous
  have hk : Qf (gI n) (𝓡 n) ∞ kappa
      hlocal.localInverse.source :=
    (contMDiff_subtype_val.comp contMDiff_snd).comp_contMDiffOn
      hlocal.localInverse_contMDiffOn
  have hf : Qf (𝓡∂ 1) (𝓡 n) ∞
      (fun t : D.Point => kappa (e.tol9 (t, c))) U :=
    hk.comp (e.bAu c).contMDiffOn (fun _ ht => ht)
  have hz (t : D.Point) (ht : t ∈ U) :
      mfderiv (𝓡∂ 1) (𝓡 n) (fun t : D.Point => kappa (e.tol9 (t, c))) t
        (D.apD t) = 0 := by
    change mfderiv (𝓡∂ 1) (𝓡 n)
      (kappa ∘ (fun s : D.Point => e.tol9 (s, c))) t
        (D.apD t) = 0
    rw [mfderiv_comp_apply t
      (((hk _ ht).contMDiffAt (hlocal.localInverse.open_source.mem_nhds ht)).mdifferentiableAt
        (by simp)) ((e.bAu c t).mdifferentiableAt (by simp)),
      e.bqJ]
    exact u6M e0 q0 hlocal _ ht
  apply Subtype.ext
  exact u6N D hU hf hz a b hab acW
end PoincareMT.Generalized.asS
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization
  (jEV fPV iiV cIN bTp dCs jFE iie byu)
end PoincareMT.Proofs.M11
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [Ja X] {p : X}
instance ae7c [Jf X] (mK : ap7 p) :
    Jf (AsymptoticCone p mK) where
  isCompact_closedBall a r := by
    apply (pko mK
      (alk mK a + r.toNNReal)).of_isClosed_subset
      Metric.isClosed_closedBall
    intro b hb
    have hr := (fkJ mK).dist_le_mul b a
    simp only [NNReal.coe_one, one_mul, NNReal.dist_eq] at hr
    have hb' : dist b a ≤ r := hb
    change alk mK b ≤ alk mK a + r.toNNReal
    rw [← NNReal.coe_le_coe, NNReal.coe_add]
    have hmax : r ≤ (r.toNNReal : ℝ) := Real.le_coe_toNNReal r
    linarith [le_abs_self ((alk mK b : ℝ) -
      alk mK a)]
def at4 (p : X) (mK : ap7 p) :=
  {a : AsymptoticCone p mK // alk mK a = 1}
instance ae7d (mK : ap7 p) :
    Ja (at4 p mK) := inferInstanceAs
      (Ja {a : AsymptoticCone p mK // alk mK a = 1})
def evH (mK : ap7 p)
    (l : a3f p mK) : at4 p mK :=
  ⟨b6C mK (1, l), rfl⟩
theorem jMv (mK : ap7 p) :
    Isometry (evH mK) := by
  apply isometry_iff_dist_eq.mpr
  intro l k
  exact (wtK mK).dist_eq l k
theorem ipe (mK : ap7 p) :
    Function.Surjective (evH mK) := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨r, l⟩, hr⟩ := cBB mK a
  have enj : r = 1 := by
    have h := congrArg (alk mK) hr
    simpa only [fkK, ha] using h
  subst r
  exact ⟨l, Subtype.ext hr⟩
def lIr (mK : ap7 p) :
    a3f p mK ≃ᵢ at4 p mK :=
  { Equiv.ofBijective (evH mK)
      ⟨(jMv mK).injective,
        ipe mK⟩ with
    isometry_toFun := jMv mK }
instance wt2 [Jf X] (mK : ap7 p) :
    CompactSpace (at4 p mK) :=
  (ipe mK).compactSpace
    (jMv mK).continuous
theorem pkv [Jf X] (mK : ap7 p) :
    Qv {a : AsymptoticCone p mK | alk mK a = 1} :=
  isCompact_iff_compactSpace.mpr (wt2 mK)
theorem pjT (mK : ap7 p)
    (h : Nonempty (awm p)) : Nonempty (at4 p mK) := by
  obtain ⟨γ⟩ := h
  exact ⟨evH mK (byF mK γ)⟩
theorem c2g (mK : ap7 p)
    (a : AsymptoticCone p mK) : aGL mK 1 a = a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := cBB mK a
  simp only [ipj, one_mul]
theorem dTA (mK : ap7 p) (c d : ℝ≥0)
    (a : AsymptoticCone p mK) :
    aGL mK c (aGL mK d a) =
      aGL mK (c * d) a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := cBB mK a
  simp only [ipj, mul_assoc]
theorem lIb (mK : ap7 p) (c d : ℝ≥0)
    (a : AsymptoticCone p mK) :
    dist (aGL mK c a) (aGL mK d a) =
      |(c : ℝ) - d| * alk mK a := by
  obtain ⟨⟨r, l⟩, rfl⟩ := cBB mK a
  rw [ipj, ipj,
    wtJ, fkK, NNReal.dist_eq]
  simp only [NNReal.coe_mul, ← sub_mul, abs_mul, abs_of_nonneg r.coe_nonneg]
theorem wt3 (mK : ap7 p) (c d : ℝ≥0)
    (a b : AsymptoticCone p mK) :
    dist (aGL mK c a) (aGL mK d b) ≤
      c * dist a b + |(c : ℝ) - d| * alk mK b := by
  simpa only [pjC, lIb] using
    dist_triangle (aGL mK c a)
      (aGL mK c b) (aGL mK d b)
theorem gDQ (mK : ap7 p) :
    Qn (fun q : ℝ≥0 × AsymptoticCone p mK =>
      aGL mK q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hbound : Qn (fun a : ℝ≥0 × AsymptoticCone p mK =>
      (a.1 : ℝ) * dist a.2 q.2 + |(a.1 : ℝ) - q.1| * alk mK q.2) := by
    fun_prop
  have wt4 : Tendsto (fun a : ℝ≥0 × AsymptoticCone p mK =>
      (a.1 : ℝ) * dist a.2 q.2 + |(a.1 : ℝ) - q.1| * alk mK q.2)
      (𝓝 q) (𝓝 0) := by
    simpa only [dist_self, mul_zero, sub_self, abs_zero, zero_mul, add_zero] using hbound.tendsto q
  exact squeeze_zero
    (fun a : ℝ≥0 × AsymptoticCone p mK =>
      show 0 ≤ dist (aGL mK a.1 a.2)
        (aGL mK q.1 q.2) from dist_nonneg)
    (fun a => wt3 mK a.1 q.1 a.2 q.2) wt4
abbrev aLt (p : X) (mK : ap7 p) :=
  {a : AsymptoticCone p mK // 0 < alk mK a}
def fkI (mK : ap7 p)
    (a : aLt p mK) : at4 p mK :=
  ⟨aGL mK (alk mK a.1)⁻¹ a.1, by
    rw [eaC]
    exact inv_mul_cancel₀ a.property.ne'⟩
theorem wto (mK : ap7 p) :
    Qn (fkI mK) := by
  have hr : Qn (fun a : aLt p mK =>
      alk mK a.1) :=
    (fkJ mK).continuous.comp continuous_subtype_val
  have hi : Qn (fun a : aLt p mK =>
      (alk mK a.1)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact hr.continuousAt.inv₀ a.property.ne'
  apply Continuous.subtype_mk
  exact (gDQ mK).comp (hi.prodMk continuous_subtype_val)
end Poincare.air.alU
end
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
open Splitting (bMq)
variable {X : Type*} [Ja X] {p : X}
theorem wtk :
    Qn (fun a : ℝ≥0 × awm p => a.2.1 a.1) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr : ∀ᶠ b : ℝ≥0 × awm p in 𝓝 a, dist b.1 a.1 < ε / 2 :=
    continuous_fst.continuousAt.eventually (Metric.ball_mem_nhds a.1 (half_pos hε))
  have heval : Qn (fun b : ℝ≥0 × awm p => b.2.1 a.1) :=
    (continuous_apply a.1).comp (continuous_subtype_val.comp continuous_snd)
  have hγ : ∀ᶠ b : ℝ≥0 × awm p in 𝓝 a,
      dist (b.2.1 a.1) (a.2.1 a.1) < ε / 2 :=
    heval.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
  filter_upwards [hr, hγ] with b hbr hbγ
  have ht := dist_triangle (b.2.1 b.1) (b.2.1 a.1) (a.2.1 a.1)
  rw [b.2.2.2.dist_eq] at ht
  linarith
theorem pj6 (L : ℝ) :
    Qn (fun a : ℝ≥0 × awm p => ai6 a.2 (a.1 * L)) := by
  have ht : Qn (fun a : ℝ≥0 × awm p =>
      (((a.1 : ℝ) * L).toNNReal, a.2)) := by fun_prop
  exact wtk.comp ht
def aZY (mK : ap7 p)
    (a : ℝ≥0 × awm p) : AsymptoticCone p mK :=
  b6C mK (a.1, byF mK a.2)
theorem pj7 (mK : ap7 p) :
    Qn (aZY mK) := by
  exact (pj8 mK).comp
    (continuous_fst.prodMk ((jMr mK).comp continuous_snd))
private theorem lIz (γ η : awm p)
    (s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (ai6 γ ((0 : ℝ≥0) * L)) (ai6 η (s * L)) / L = s := by
  simp only [NNReal.coe_zero, zero_mul, b6D]
  have hd := cm4 η le_rfl (mul_nonneg s.coe_nonneg hL.le)
  rw [b6D, zero_sub, abs_neg,
    abs_of_nonneg (mul_nonneg s.coe_nonneg hL.le)] at hd
  rw [hd]
  exact mul_div_cancel_right₀ (s : ℝ) hL.ne'
private theorem pj9 (γ η : awm p)
    (r : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (ai6 γ (r * L)) (ai6 η ((0 : ℝ≥0) * L)) / L = r := by
  rw [dist_comm]
  exact lIz η γ r hL
theorem pka (mK : ap7 p)
    (γ η : awm p) (r s : ℝ≥0) :
    AntitoneOn (fun L : ℝ => dist (ai6 γ (r * L)) (ai6 η (s * L)) / L)
      (Ioi 0) := by
  intro a ha b hb hab
  dsimp only
  change 0 < a at ha
  change 0 < b at hb
  by_cases hr : r = 0
  · subst r
    simp only [lIz γ η s ha, lIz γ η s hb,
      le_refl]
  by_cases hs : s = 0
  · subst s
    simp only [pj9 γ η r ha, pj9 γ η r hb,
      le_refl]
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hr)
  have agR : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
  have h := mK γ η (r * b) (s * b) (mul_pos hrpos hb) (mul_pos agR hb)
    (r * a) ⟨mul_nonneg r.coe_nonneg ha.le, mul_le_mul_of_nonneg_left hab r.coe_nonneg⟩
    (s * a) ⟨mul_nonneg s.coe_nonneg ha.le, mul_le_mul_of_nonneg_left hab s.coe_nonneg⟩
  have heq : ((r : ℝ) * a) ^ 2 + ((s : ℝ) * a) ^ 2 - 2 * (r * a) * (s * a) *
      bMq (ai6 γ) (ai6 η) (r * b) (s * b) =
      (a * (dist (ai6 γ (r * b)) (ai6 η (s * b)) / b)) ^ 2 := by
    unfold bMq
    field_simp [hrpos.ne', agR.ne', hb.ne']
    ring
  rw [heq] at h
  apply (le_div_iff₀ ha).mpr
  have hnonneg := mul_nonneg ha.le
    (div_nonneg (dist_nonneg (x := ai6 γ (r * b))
      (y := ai6 η (s * b))) hb.le)
  nlinarith [dist_nonneg (x := ai6 γ (r * a)) (y := ai6 η (s * a))]
theorem jMs (mK : ap7 p)
    (γ η : awm p) (r s : ℝ≥0) {L : ℝ} (hL : 0 < L) :
    dist (aZY mK (r, γ))
      (aZY mK (s, η)) ≤
        dist (ai6 γ (r * L)) (ai6 η (s * L)) / L := by
  apply le_of_tendsto (pkb mK γ η r s)
  filter_upwards [eventually_ge_atTop L] with a ha
  exact pka mK γ η r s hL (hL.trans_le ha) ha
theorem wtl [Jf X]
    (mK : ap7 p) (R : ℝ≥0) :
    Je
      (fun L : ℝ => fun q : (ℝ≥0 × awm p) × (ℝ≥0 × awm p) =>
        dist (ai6 q.1.2 (q.1.1 * L)) (ai6 q.2.2 (q.2.1 * L)) / L)
      (fun q => dist (aZY mK q.1)
        (aZY mK q.2)) atTop
      ((Icc (0 : ℝ≥0) R ×ˢ (univ : Set (awm p))) ×ˢ
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (awm p)))) := by
  let F := fun L : ℝ => fun q :
      (ℝ≥0 × awm p) × (ℝ≥0 × awm p) =>
    dist (ai6 q.1.2 (q.1.1 * max L 1))
      (ai6 q.2.2 (q.2.1 * max L 1)) / max L 1
  have hcompact : Qv
      ((Icc (0 : ℝ≥0) R ×ˢ (univ : Set (awm p))) ×ˢ
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (awm p)))) :=
    (isCompact_Icc.prod isCompact_univ).prod (isCompact_Icc.prod isCompact_univ)
  have hcont (L : ℝ) : Qn (F L) :=
    (((pj6 (max L 1)).comp continuous_fst).dist
      ((pj6 (max L 1)).comp continuous_snd)).div_const _
  have abE : Qn (fun q :
      (ℝ≥0 × awm p) × (ℝ≥0 × awm p) =>
      dist (aZY mK q.1)
        (aZY mK q.2)) :=
    ((pj7 mK).comp continuous_fst).dist
      ((pj7 mK).comp continuous_snd)
  have hanti (q : (ℝ≥0 × awm p) × (ℝ≥0 × awm p)) :
      Antitone (fun L => F L q) := by
    intro a b hab
    exact pka mK q.1.2 q.2.2 q.1.1 q.2.1
      (zero_lt_one.trans_le (le_max_right a 1)) (zero_lt_one.trans_le (le_max_right b 1))
      (max_le_max_right 1 hab)
  have hpoint (q : (ℝ≥0 × awm p) × (ℝ≥0 × awm p)) :
      Tendsto (fun L => F L q) atTop
        (𝓝 (dist (aZY mK q.1)
          (aZY mK q.2))) := by
    apply (pkb mK q.1.2 q.2.2 q.1.1 q.2.1).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    simp only [F, max_eq_left hL]
  have huni := Antitone.tendstoUniformlyOn_of_forall_tendsto hcompact
    (fun L => (hcont L).continuousOn) (fun q _ => hanti q) abE.continuousOn
    (fun q _ => hpoint q)
  rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
  intro ε hε
  filter_upwards [huni ε hε, eventually_ge_atTop (1 : ℝ)] with L hL ie8 q hq
  simpa only [F, max_eq_left ie8] using hL q hq
theorem pj3 [Jf X]
    (mK : ap7 p) (R : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ r s : ℝ≥0, r ≤ R → s ≤ R → ∀ γ η : awm p,
      0 ≤ dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
        dist (aZY mK (r, γ))
          (aZY mK (s, η)) ∧
      dist (ai6 γ (r * L)) (ai6 η (s * L)) / L -
        dist (aZY mK (r, γ))
          (aZY mK (s, η)) < ε := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (wtl mK R)) ε hε)
  refine ⟨max L₀ 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro L hL r s hr hs γ η
  have alq : 0 < L := (lt_max_of_lt_right zero_lt_one).trans_le hL
  refine ⟨sub_nonneg.mpr (jMs mK γ η r s alq), ?_⟩
  have h := hL₀ L ((le_max_left L₀ 1).trans hL) ((r, γ), (s, η))
    ⟨⟨⟨zero_le, hr⟩, mem_univ _⟩, ⟨⟨zero_le, hs⟩, mem_univ _⟩⟩
  rw [Real.dist_eq, abs_sub_comm] at h
  exact (le_abs_self _).trans_lt h
end Poincare.air.alU
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
private theorem wuK
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {p : M} {V : Set M}
    (hV : V ∈ 𝓝 p) : ∃ c > (0 : ℝ≥0), {y | g.edist p y < c} ⊆ V := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact setOfPred_riemannianEDist_lt_subset_nhds (𝓡 n) hV
private theorem wuL
    {n : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {c : ℝ≥0∞} (hc : 0 < c) :
    ∀ᶠ y in 𝓝 p, g.edist p y < c := by
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  exact eventually_riemannianEDist_lt (𝓡 n) p hc
theorem wuM
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y) :
    Qm f U := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨c, hc, hsub⟩ := wuK h hV
  filter_upwards [hU.mem_nhds hp, wuL g p
    (show (0 : ℝ≥0∞) < c by exact_mod_cast hc)] with y hy hdy
  exact hsub (by simpa only [mem_ofPred_eq, hdist p hp y hy] using hdy)
private theorem pkJ
    {n : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (p : Qa ℝ (Fin n)) :
    ∃ A : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
    ∃ U : Set (Qa ℝ (Fin n)), IsOpen U ∧ p ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U,
        g.edist x y ≤ 2 * EDist.edist (A x) (A y) ∧
        EDist.edist (A x) (A y) ≤ 2 * g.edist x y := by
  let e := OpenPartialHomeomorph.refl (Qa ℝ (Fin n))
  have he : Qf (𝓡 n) (𝓡 n) ∞ e e.source := contMDiff_id.contMDiffOn
  have hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiff_id.contMDiffOn
  obtain ⟨A, hA, _⟩ := g.dlk (f := e) (x := p)
    (by
      change Function.Injective (mfderiv (𝓡 n) (𝓡 n) id p)
      rw [mfderiv_id]
      exact fun _ _ h => h)
  obtain ⟨U, hU, hp, _, hcomp⟩ := g.fb5
    e he hei (show p ∈ e.source from mem_univ _) A (K := 2) (by norm_num)
      (g.eKt contMDiffAt_id A hA (by norm_num))
  exact ⟨A, U, hU, hp, by simpa [e] using hcomp⟩
theorem wut
    {n m : ℕ} (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (h : RiemannianMetric m (Qa ℝ (Fin m)))
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin m)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdist : ∀ x ∈ U, ∀ y ∈ U, h.edist (f x) (f y) = g.edist x y)
    {p : Qa ℝ (Fin n)} (hp : p ∈ U) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∃ C : ℝ≥0, LipschitzOnWith C f V := by
  obtain ⟨A, V, hV, hpV, hcomp⟩ := pkJ g p
  obtain ⟨B, W, hW, hpW, hcomp'⟩ := pkJ h (f p)
  have hN : U ∩ V ∩ f ⁻¹' W ∈ 𝓝 p := inter_mem
    (inter_mem (hU.mem_nhds hp) (hV.mem_nhds hpV))
    (((g.wuM h hU hdist).continuousAt (hU.mem_nhds hp)).preimage_mem_nhds
      (hW.mem_nhds hpW))
  obtain ⟨Z, hZN, hZ, hpZ⟩ := mem_nhds_iff.mp hN
  refine ⟨Z, hZ, hpZ, fun x hx => (hZN hx).1.1,
    ‖B.symm.toContinuousLinearMap‖₊ * 2 * 2 * ‖A.toContinuousLinearMap‖₊, ?_⟩
  intro x hx y hy
  have hx' := hZN hx
  have hy' := hZN hy
  calc
    EDist.edist (f x) (f y) ≤ (‖B.symm.toContinuousLinearMap‖₊ : ℝ≥0∞) *
        EDist.edist (B (f x)) (B (f y)) := by
      simpa using B.symm.toContinuousLinearMap.lipschitz (B (f x)) (B (f y))
    _ ≤ (‖B.symm.toContinuousLinearMap‖₊ : ℝ≥0∞) * (2 * g.edist x y) := by
      gcongr
      simpa only [hdist x hx'.1.1 y hy'.1.1] using (hcomp' _ hx'.2 _ hy'.2).2
    _ ≤ (‖B.symm.toContinuousLinearMap‖₊ : ℝ≥0∞) * (2 *
        (2 * ((‖A.toContinuousLinearMap‖₊ : ℝ≥0∞) * EDist.edist x y))) := by
      gcongr
      apply (hcomp x hx'.1.2 y hy'.1.2).1.trans
      gcongr
      exact A.toContinuousLinearMap.lipschitz x y
    _ = _ := by push_cast; ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Bundle
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
private theorem wxN
    {m n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin m)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 m) ∞ M] [Qe (𝓡 n) ∞ N]
    {g : ℝ → RiemannianMetric n N} {J : Set ℝ}
    (hg : ahF g J)
    {f : M → N} {x₀ : M} (hf : Qh (𝓡 m) (𝓡 n) ∞ f x₀)
    {t : ℝ} (ht : t ∈ J) :
    Qo (𝓘(ℝ, ℝ).prod (𝓡 m))
      ((𝓡 m).prod 𝓘(ℝ,
        Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, Induced.d35 (g p.1) f p.2⟩ :
        Bundle.TotalSpace
          (Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin m) →L[ℝ] ℝ)
          (fun x => Qb (𝓡 m) x →L[ℝ] Qb (𝓡 m) x →L[ℝ] ℝ)))
      (J ×ˢ univ) (t, x₀) := by
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let E := Qa ℝ (Fin m)
  let E' := Qa ℝ (Fin n)
  set sT := trivializationAt E (Qb (𝓡 m) : M → Type _) x₀ with hsT
  set tT := trivializationAt E' (Qb (𝓡 n) : N → Type _) (f x₀) with htT
  have hx₀ : x₀ ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qb (𝓡 m)) x₀
  have eI3 : f x₀ ∈ tT.baseSet := mem_baseSet_trivializationAt E' (Qb (𝓡 n)) (f x₀)
  set D : M → E →L[ℝ] E' :=
    inTangentCoordinates (𝓡 m) (𝓡 n) id f
      (fun x => mfderiv (𝓡 m) (𝓡 n) f x) x₀ with hD
  have cYD : Qh (𝓡 m) 𝓘(ℝ, E →L[ℝ] E') ∞ D x₀ :=
    hf.mfderiv_const (by simp)
  have faS : Qo (𝓘(ℝ, ℝ).prod (𝓡 m))
      𝓘(ℝ, E →L[ℝ] E') ∞ (fun p : ℝ × M => D p.2) (J ×ˢ univ) (t, x₀) :=
    (cYD.comp (t, x₀) contMDiffAt_snd).contMDiffWithinAt
  set B : ℝ × N → E' →L[ℝ] E' →L[ℝ] ℝ := fun p =>
    ContinuousLinearMap.inCoordinates E' (Qb (𝓡 n)) (E' →L[ℝ] ℝ)
      (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      (f x₀) p.2 (f x₀) p.2 ((g p.1).inner p.2) with hB
  have aHj : Qo (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞ B (J ×ˢ univ) (t, f x₀) :=
    ((contMDiffWithinAt_hom_bundle _).mp (hg (t, f x₀) ⟨ht, mem_univ _⟩)).2
  have eJa : Qo (𝓘(ℝ, ℝ).prod (𝓡 m))
      𝓘(ℝ, E' →L[ℝ] E' →L[ℝ] ℝ) ∞
      (fun p : ℝ × M => B (p.1, f p.2)) (J ×ˢ univ) (t, x₀) := by
    have hmap : Qh (𝓘(ℝ, ℝ).prod (𝓡 m))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M => (p.1, f p.2)) (t, x₀) :=
      contMDiffAt_fst.prodMk (hf.comp (t, x₀) contMDiffAt_snd)
    have hmaps : MapsTo (fun p : ℝ × M => (p.1, f p.2))
        (J ×ˢ univ) (J ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
    exact aHj.comp (t, x₀) hmap.contMDiffWithinAt hmaps
  have hcomp : Qo (𝓘(ℝ, ℝ).prod (𝓡 m))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : ℝ × M => ((D p.2).precomp ℝ).comp
        ((B (p.1, f p.2)).comp (D p.2))) (J ×ˢ univ) (t, x₀) :=
    (ContMDiffWithinAt.clm_precomp (F₃ := ℝ) faS).clm_comp
      (eJa.clm_comp faS)
  refine hcomp.congr_of_eventuallyEq_of_mem ?_ ⟨ht, mem_univ _⟩
  have hUs : {p : ℝ × M | p.2 ∈ sT.baseSet} ∈ 𝓝 (t, x₀) :=
    continuousAt_snd (sT.open_baseSet.mem_nhds hx₀)
  have hUt : {p : ℝ × M | f p.2 ∈ tT.baseSet} ∈ 𝓝 (t, x₀) :=
    (hf.continuousAt.comp continuousAt_snd) (tT.open_baseSet.mem_nhds eI3)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hUs, mem_nhdsWithin_of_mem_nhds hUt]
    with p hx hfx
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have hRHS : (((D p.2).precomp ℝ).comp ((B (p.1, f p.2)).comp (D p.2))) a b =
      B (p.1, f p.2) (D p.2 a) (D p.2 b) := rfl
  have hkey : ∀ u : E, tT.symm (f p.2) (D p.2 u) =
      mfderiv (𝓡 m) (𝓡 n) f p.2 (sT.symm p.2 u) := by
    intro u
    have hDu : D p.2 u = tT.continuousLinearEquivAt ℝ (f p.2) hfx
        (mfderiv (𝓡 m) (𝓡 n) f p.2
          ((sT.continuousLinearEquivAt ℝ p.2 hx).symm u)) := by
      rw [hD]
      simp only [inTangentCoordinates, id_eq]
      rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
      rfl
    have d32 : (tT.symm (f p.2) : E' → Qb (𝓡 n) (f p.2)) =
        ⇑(tT.continuousLinearEquivAt ℝ (f p.2) hfx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq tT hfx]
      funext y
      exact (tT.symmL_apply hfx y).symm
    have d33 : (sT.symm p.2 : E → Qb (𝓡 m) p.2) =
        ⇑(sT.continuousLinearEquivAt ℝ p.2 hx).symm := by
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
  simp only [fEY, eI4, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, Induced.d35, Induced.jjo,
    ← htT, ← hsT, hkey]
  rfl
theorem ahF.lDG
    {m n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin m)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 m) ∞ M] [Qe (𝓡 n) ∞ N]
    {g : ℝ → RiemannianMetric n N} {J : Set ℝ}
    (hg : ahF g J) (f : M → N)
    (hf : Qj (𝓡 m) (𝓡 n) ∞ f)
    (ajq : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡 n) f x)) :
    ahF (fun t => Induced.aOU (g t) f hf ajq) J := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  exact wxN hg (hf x) ht
open Poincare.Geometry.Manifold.ahV
theorem ahF.arI
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    {g : ℝ → RiemannianMetric (n + 1) M} {J : Set ℝ}
    (hg : ahF g J)
    {f : M → ℝ} (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ) :
    let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let := ahu hf U hreg n c
    let := alx hf U hreg n c
    ahF (fun t => arI hf U hreg c (g t)) J := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  exact hg.lDG (aai f U c)
    (aTb hf U hreg n c)
    (eGW hf U hreg n c)
end PoincareMT.RiemannianMetric
namespace PoincareMT.bY
open Poincare.Geometry.Manifold.ahV
theorem wxO
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M] {J : Set ℝ}
    (F : bY (n + 1) M J)
    {f : M → ℝ} (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : TopologicalSpace.Opens M)
    (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ) :
    let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let := ahu hf U hreg n c
    let := alx hf U hreg n c
    ∀ t ∈ J, ∀ x : akZ f U c, ∀ v w : Qb (𝓡 n) x,
      Jd
        (fun s => (RiemannianMetric.arI hf U hreg c (F.metric s)).inner x v w)
        (-2 * (F.connection t).e4 (aai f U c x)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) x v)
          (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) x w)) J t := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  dsimp only
  intro t ht x v w
  exact F.equation t ht (aai f U c x) _ _
end PoincareMT.bY
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace Poincare.Geometry.bY.ad8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] {J : Set ℝ}
theorem pht
    (F : PoincareMT.bY n M J) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b)) :
    Qm (fun t ↦ (F.metric t).inner (γ t)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ (Icc a b) t 1)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ (Icc a b) t 1)) (Icc a b) := by
  have azZ := hγ.contMDiffOn_tangentMapWithin (m := 0) (by simp)
    (uniqueDiffOn_Icc hab).uniqueMDiffOn
  have hunit : Qf (𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) 0
      (fun t : ℝ ↦ (⟨t, 1⟩ : Qz (𝓘(ℝ, ℝ)) ℝ)) (Icc a b) := by
    intro t ht
    simp only [Bundle.contMDiffWithinAt_totalSpace,
      trivializationAt_model_space_apply]
    exact ⟨contMDiffWithinAt_id, contMDiffWithinAt_const⟩
  have hv := azZ.comp hunit (fun t ht ↦ ht)
  have hg := (F.smooth.of_le (show (0 : WithTop ℕ∞) ≤ ∞ from by simp)).comp
    (contMDiffOn_id.prodMk (hγ.of_le (by simp)))
    (fun t ht ↦ ⟨hJ ht, mem_univ (γ t)⟩)
  have heval := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hv hv
  intro t ht
  have hpoint := heval t ht
  simp only [Bundle.contMDiffWithinAt_totalSpace] at hpoint
  exact hpoint.2.continuousWithinAt
theorem phu
    (F : PoincareMT.bY n M J) (γ : ℝ → M) (a b : ℝ) :
    EqOn (fun t ↦ (F.metric t).inner (γ t)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ (Icc a b) t 1)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ (Icc a b) t 1))
      (fun t ↦ (F.metric t).inner (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) (Ioo a b) := by
  intro t ht
  dsimp only
  rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
    (Icc_mem_nhds ht.1 ht.2)]
theorem jLL
    (F : PoincareMT.bY n M J) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b)) :
    Qx (fun t ↦ (F.metric t).inner (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) volume a b := by
  have hc := pht F hab hJ γ hγ
  apply (hc.intervalIntegrable_of_Icc hab.le).congr_uIoo
  rw [uIoo_of_le hab.le]
  exact phu F γ a b
theorem phv
    (F : PoincareMT.bY n M J) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b)) :
    Qm (fun t ↦ (F.metric t).inner (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)) (Ioo a b) := by
  have hc := pht F hab hJ γ hγ
  exact (hc.mono Ioo_subset_Icc_self).congr
    (phu F γ a b).symm
end Poincare.Geometry.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter Set
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {g : ℝ → RiemannianMetric n M}
theorem ahF.dQ6
    (hg : ahF g J) {t : ℝ} (ht : t ∈ J)
    (x : M) (u v : Qb (𝓡 n) x) :
    Jj ℝ ∞ (fun s => (g s).inner x u v) J t := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hX := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) u
  have hY := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) v
  have hX' : Qo (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2))
      (J ×ˢ univ) (t, x) := (hX.comp (t, x) contMDiffAt_snd).contMDiffWithinAt
  have hY' : Qo (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Y p.2))
      (J ×ˢ univ) (t, x) := (hY.comp (t, x) contMDiffAt_snd).contMDiffWithinAt
  have h := (contMDiffWithinAt_totalSpace.mp
    ((hg (t, x) ⟨ht, mem_univ x⟩).clm_bundle_apply₂
      (F₃ := ℝ) (E₃ := fun _ : M => ℝ) hX' hY')).2
  have h' := h.comp t (contMDiffWithinAt_id.prodMk contMDiffWithinAt_const)
    (show MapsTo (fun s : ℝ => (s, x)) J (J ×ˢ univ) from
      fun s hs => ⟨hs, mem_univ _⟩)
  simpa [X, Y, Function.comp_def] using h'.contDiffWithinAt
theorem ahF.jn6
    (hg : ahF g J) (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J)
    (x : M) (u v : Qb (𝓡 n) x) :
    Qy (fun s => (g s).inner x u v)
      (deriv (fun s => (g s).inner x u v) t) t :=
  (((hg.dQ6 ht x u v).contDiffAt (hJ.mem_nhds ht)).differentiableAt
    (by simp)).hasDerivAt
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem vTp (D D' : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    D.abO X Y Z x = D'.abO X Y Z x := by
  have hconn (W : (y : M) → Qb (𝓡 n) y)
      (hW : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) U) :
      D.connection (fun y ↦ D.connection Z y (W y)) x =
        D'.connection (fun y ↦ D'.connection Z y (W y)) x := by
    have hD := D.baN hU W Z hW hZ
    have hD' := D'.baN hU W Z hW hZ
    rw [D.jHR D' _
      ((hD.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    apply D'.connection.isCovariantDerivativeOn.congr_of_eqOn
      ((hD.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hD'.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (hU.mem_nhds hx)
    intro y hy
    rw [D.jHR D' Z
      ((hZ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))]
  unfold abO
  rw [hconn Y hY, hconn X hX, D.jHR D' Z
    ((hZ.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
theorem vTq (D D' : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w = D'.curvature x u v w := by
  obtain ⟨U, hU, hu⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) u
  obtain ⟨V, hV, hv⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) v
  obtain ⟨W, hW, hw⟩ :=
    FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 n) (Qa ℝ (Fin n)) w
  obtain ⟨S, hS, hSopen, hx⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem hU (Filter.inter_mem hV hW))
  exact D.vTp D' hSopen _ _ _
    (hu.mono fun _ hy ↦ (hS hy).1)
    (hv.mono fun _ hy ↦ (hS hy).2.1)
    (hw.mono fun _ hy ↦ (hS hy).2.2) hx
theorem lzQ (D D' : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z = D'.jW x u v w z := by
  unfold jW
  rw [D.vTq D']
theorem b86 (D D' : aO g) (x : M)
    (u v : Qb (𝓡 n) x) :
    D.e4 x u v = D'.e4 x u v := by
  simp only [e4, D.lzQ D']
theorem vTr (D D' : aO g) (x : M)
    (u v : Qb (𝓡 n) x) :
    D.oH x u v = D'.oH x u v := by
  simp only [oH, D.lzQ D']
theorem vTs (D D' : aO g) (x : M) :
    D.iQ x = D'.iQ x := by
  simp only [iQ, D.lzQ D']
end PoincareMT.aO
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ctC {n : ℕ} {M : Type u}
    [Qc M] [T2Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Nonempty (aO g) := by
  exact bY.Local.vTd g
end PoincareMT
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem dSw
    {F G : Type*} [Qi F] [Qr ℝ F]
    [Qi G] [Qr ℝ G] [FiniteDimensional ℝ F]
    {f : ℝ × M → F →L[ℝ] G} {S : Set (ℝ × M)} {p : ℝ × M} :
    Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, F →L[ℝ] G) ∞ f S p ↔
      ∀ v : F, Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞
        (fun q ↦ f q v) S p := by
  constructor
  · intro h v
    exact h.clm_apply contMDiffWithinAt_const
  · intro h
    let d := Module.finrank ℝ F
    have hd : d = Module.finrank ℝ (Fin d → ℝ) :=
      (Module.finrank_fin_fun ℝ).symm
    let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
    let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qo (𝓘(ℝ, ℝ).prod (𝓡 n))
        𝓘(ℝ, Fin d → G) ∞ (fun q ↦ e₂ (f q)) S p := by
      apply contMDiffWithinAt_pi_space.mpr
      intro i
      change Qo (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, G) ∞
        (fun q ↦ f q (e₁.symm (Pi.single i 1))) S p
      exact h (e₁.symm (Pi.single i 1))
    have hb := (contMDiffWithinAt_const
      (c := e₂.symm.toContinuousLinearMap)).clm_apply hc
    simpa only [ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using hb
theorem contMDiffOn_family_metric_pair
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {U : Set M} (X Y : (x : M) → Qb (𝓡 n) x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% X) U)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% Y) U) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (g p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ U) := by
  have hX' : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        (X p.2)) (J ×ˢ U) :=
    hX.comp contMDiffOn_snd (fun _ hp => hp.2)
  have hY' : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2
        (Y p.2)) (J ×ˢ U) :=
    hY.comp contMDiffOn_snd (fun _ hp => hp.2)
  have hg' := hg.mono (Set.prod_mono subset_rfl (subset_univ U))
  have fO : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, ((g p.1).inner p.2) (X p.2)⟩ :
          TotalSpace (Qa ℝ (Fin n) →L[ℝ] ℝ)
            (fun x => Qb (𝓡 n) x →L[ℝ] ℝ))) (J ×ˢ U) := by
    exact ContMDiffOn.clm_bundle_apply
      (F₁ := Qa ℝ (Fin n))
      (F₂ := Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E₁ := fun x : M => Qb (𝓡 n) x)
      (E₂ := fun x : M => Qb (𝓡 n) x →L[ℝ] ℝ)
      (ϕ := fun p : ℝ × M => (g p.1).inner p.2)
      (b := fun p : ℝ × M => p.2) hg' hX'
  have hpair := ContMDiffOn.clm_bundle_apply
    (F₁ := Qa ℝ (Fin n)) (F₂ := ℝ)
    (E₁ := fun x : M => Qb (𝓡 n) x)
    (E₂ := fun _ : M => ℝ)
    (ϕ := fun p : ℝ × M => ((g p.1).inner p.2) (X p.2))
    (b := fun p : ℝ × M => p.2) fO hY'
  intro p hp
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (hpair p hp)).2
theorem eRh
    {f : ℝ → M → ℝ} {J : Set ℝ} {U : Set M} (hU : IsOpen U)
    (hf : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry f) (J ×ˢ U))
    (X : (x : M) → Qb (𝓡 n) x)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U) :
    Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ mvfderiv (𝓡 n) (f p.1) p.2 (X p.2)) (J ×ˢ U) := by
  intro p hp
  have hf' : Qo
      (((𝓘(ℝ, ℝ)).prod (𝓡 n)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × M) × M => f q.1.1 q.2) ((J ×ˢ U) ×ˢ U) (p, p.2) :=
    (hf (p.1, p.2) hp).comp (p, p.2)
      (contMDiffWithinAt_fst.fst.prodMk contMDiffWithinAt_snd)
      (fun (_q : (ℝ × M) × M) (hq : _q ∈ (J ×ˢ U) ×ˢ U) =>
        ⟨hq.1.1, hq.2⟩)
  have hderiv := ContMDiffWithinAt.mfderivWithin
    (n := ∞) (m := ∞) (f := fun q : ℝ × M => f q.1) (g := Prod.snd) hf'
    contMDiffWithinAt_snd hp (fun q hq => hq.2) (by norm_num) hU.uniqueMDiffOn
  have hX' : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) q.2
        (X q.2)) (J ×ˢ U) p :=
    (hX p.2 hp.2).comp p contMDiffWithinAt_snd (fun _ hq => hq.2)
  have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (b₁ := Prod.snd) (b₂ := fun q : ℝ × M => f q.1 q.2)
    hderiv hX' (hf p hp)
  have hscalar : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => mfderivWithin (𝓡 n) 𝓘(ℝ, ℝ)
        (f q.1) U q.2 (X q.2)) (J ×ˢ U) p := by
    have hs := (Bundle.contMDiffWithinAt_totalSpace.mp happ).2
    simpa only [trivializationAt_model_space_apply] using hs
  apply hscalar.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hq.2)]
  rfl
theorem vTk
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U) :
    Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦
        mvfderiv (𝓡 n) (fun y ↦ (g p.1).inner y (Y y) (Z y)) p.2 (X p.2) +
        mvfderiv (𝓡 n) (fun y ↦ (g p.1).inner y (Z y) (X y)) p.2 (Y p.2) -
        mvfderiv (𝓡 n) (fun y ↦ (g p.1).inner y (X y) (Y y)) p.2 (Z p.2) +
        (g p.1).inner p.2 (VectorField.mlieBracket (𝓡 n) X Y p.2) (Z p.2) -
        (g p.1).inner p.2 (Y p.2) (VectorField.mlieBracket (𝓡 n) X Z p.2) -
        (g p.1).inner p.2 (X p.2) (VectorField.mlieBracket (𝓡 n) Y Z p.2)) (J ×ˢ U) := by
  letI : Qe (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  letI : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  have hYZ := contMDiffOn_family_metric_pair hg Y Z hY hZ
  have hZX := contMDiffOn_family_metric_pair hg Z X hZ hX
  have hXY := contMDiffOn_family_metric_pair hg X Y hX hY
  have g8f := eRh (f := fun t x =>
      (g t).inner x (Y x) (Z x)) (J := J) (U := U) hU hYZ X hX
  have g8g := eRh (f := fun t x =>
      (g t).inner x (Z x) (X x)) (J := J) (U := U) hU hZX Y hY
  have g8h := eRh (f := fun t x =>
      (g t).inner x (X x) (Y x)) (J := J) (U := U) hU hXY Z hZ
  have vTl := hX.mlieBracketWithin_vectorField (m := ⊤) (n := ⊤)
    hY hU.uniqueMDiffOn (by simp)
  have vTm := hX.mlieBracketWithin_vectorField (m := ⊤) (n := ⊤)
    hZ hU.uniqueMDiffOn (by simp)
  have vTn := hY.mlieBracketWithin_vectorField (m := ⊤) (n := ⊤)
    hZ hU.uniqueMDiffOn (by simp)
  have fDx : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) X Y)) U := by
    intro x hx
    apply (vTl x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin] with q hq
    change (⟨q, VectorField.mlieBracket (𝓡 n) X Y q⟩ : Qz (𝓡 n) M) =
      (⟨q, VectorField.mlieBracketWithin (𝓡 n) X Y U q⟩ : Qz (𝓡 n) M)
    rw [VectorField.mlieBracketWithin_of_isOpen hU hq]
  have fDy : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) X Z)) U := by
    intro x hx
    apply (vTm x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin] with q hq
    change (⟨q, VectorField.mlieBracket (𝓡 n) X Z q⟩ : Qz (𝓡 n) M) =
      (⟨q, VectorField.mlieBracketWithin (𝓡 n) X Z U q⟩ : Qz (𝓡 n) M)
    rw [VectorField.mlieBracketWithin_of_isOpen hU hq]
  have fDz : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (VectorField.mlieBracket (𝓡 n) Y Z)) U := by
    intro x hx
    apply (vTn x hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin] with q hq
    change (⟨q, VectorField.mlieBracket (𝓡 n) Y Z q⟩ : Qz (𝓡 n) M) =
      (⟨q, VectorField.mlieBracketWithin (𝓡 n) Y Z U q⟩ : Qz (𝓡 n) M)
    rw [VectorField.mlieBracketWithin_of_isOpen hU hq]
  have kJB := contMDiffOn_family_metric_pair hg
    (VectorField.mlieBracket (𝓡 n) X Y) Z fDx hZ
  have kJC := contMDiffOn_family_metric_pair hg
    Y (VectorField.mlieBracket (𝓡 n) X Z) hY fDy
  have kJD := contMDiffOn_family_metric_pair hg
    X (VectorField.mlieBracket (𝓡 n) Y Z) hX fDz
  have hsum := (((((g8f.add g8g).sub g8h).add kJB).sub
    kJC).sub kJD)
  convert hsum using 1
  funext p
  rfl
theorem lzg
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t))
    {U : Set M} (hU : IsOpen U)
    (Y : (x : M) → Qb (𝓡 n) x)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) p.2
        (E := fun x : M =>
          Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
        ((D p.1).connection Y p.2)) (J ×ˢ U) := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) p.2
  have hep : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
  let frame (v : Qa ℝ (Fin n)) (q : M) : Qb (𝓡 n) q :=
    e.symmL ℝ q v
  have hframe (v : Qa ℝ (Fin n)) : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (frame v)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := v)).congr ?_
    intro q hq
    simpa [frame, Trivialization.symmL_apply _ hq] using
      congrArg Prod.snd (e.apply_mk_symm hq v)
  let G (q : ℝ × M) :
      Qa ℝ (Fin n) →L[ℝ]
        (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n)) (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x => Qb (𝓡 n) x →L[ℝ] ℝ) p.2 q.2 p.2 q.2
      ((g q.1).inner q.2)
  let B (q : ℝ × M) :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n)) (Qa ℝ (Fin n))
      (Qb (𝓡 n)) p.2 q.2 p.2 q.2
      ((D q.1).connection Y q.2)
  have hG : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        (Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      G (J ×ˢ U) p := by
    have hg' := hg.mono (Set.prod_mono subset_rfl (subset_univ U))
    let H : ℝ × M →
        TotalSpace (Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ)
          (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ) :=
      fun q => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ) q.2
        (E := fun x : M =>
          Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
        ((g q.1).inner q.2)
    have d7 := (contMDiffWithinAt_hom_bundle H
      (s := J ×ˢ U) (x₀ := p)).mp (hg' p hp)
    simpa [G, H] using d7.2
  have apS (q : ℝ × M) (hq : q.2 ∈ e.baseSet) : (G q).IsInvertible := by
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(g q.1).toRiemannianMetric⟩
    rw [show G q =
        (e.continuousLinearEquivAt ℝ q.2 hq).arrowCongr
          (1 : ℝ ≃L[ℝ] ℝ) ∘L ((g q.1).inner q.2) ∘L
          (e.continuousLinearEquivAt ℝ q.2 hq).symm by
      ext a b
      dsimp [G]
      rw [inCoordinates_apply_eq₂
        (F₁ := EuclideanSpace ℝ (Fin n))
        (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hq hq (by simp)]
      simp [e]
      rfl]
    letI : FiniteDimensional ℝ (Qb (𝓡 n) q.2) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) q.2
    have hinj : Function.Injective ((g q.1).inner q.2).toLinearMap := by
      intro a b hab
      apply ext_inner_right ℝ
      intro c
      exact congrArg (fun L : Qb (𝓡 n) q.2 →L[ℝ] ℝ => L c) hab
    have hdim : Module.finrank ℝ (Qb (𝓡 n) q.2) =
        Module.finrank ℝ (Qb (𝓡 n) q.2 →L[ℝ] ℝ) := by
      calc
        _ = Module.finrank ℝ (Module.Dual ℝ (Qb (𝓡 n) q.2)) :=
          Subspace.dual_finrank_eq.symm
        _ = _ := (LinearMap.toContinuousLinearMap :
          (Qb (𝓡 n) q.2 →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
            (Qb (𝓡 n) q.2 →L[ℝ] ℝ)).finrank_eq
    let j : Qb (𝓡 n) q.2 ≃L[ℝ]
        (Qb (𝓡 n) q.2 →L[ℝ] ℝ) :=
      ((g q.1).inner q.2).toLinearMap.linearEquivOfInjective hinj hdim
        |>.toContinuousLinearEquiv
    have hi : ((g q.1).inner q.2).IsInvertible := by
      rw [show (g q.1).inner q.2 = j by
        ext a b
        rfl]
      exact ContinuousLinearMap.isInvertible_equiv
    have ays : ((e.continuousLinearEquivAt ℝ q.2 hq).arrowCongr
        (1 : ℝ ≃L[ℝ] ℝ) :
        (Qb (𝓡 n) q.2 →L[ℝ] ℝ) →L[ℝ]
          (Qa ℝ (Fin n) →L[ℝ] ℝ)).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    have hT : ((e.continuousLinearEquivAt ℝ q.2 hq).symm :
        Qa ℝ (Fin n) →L[ℝ] Qb (𝓡 n) q.2).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    exact ays.comp (hi.comp hT)
  have g8i : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      𝓘(ℝ, (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
        Qa ℝ (Fin n)) ∞
      (fun q => ContinuousLinearMap.inverse (G q)) (J ×ˢ U) p :=
    ContMDiffAt.comp_contMDiffWithinAt p
      ((apS p hep).contDiffAt_map_inverse.contMDiffAt) hG
  have lzP : ∀ᶠ q in 𝓝[J ×ˢ U] p, q.2 ∈ e.baseSet :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hep))
  have vTo : J ×ˢ (U ∩ e.baseSet) ∈ 𝓝[J ×ˢ U] p := by
    filter_upwards [self_mem_nhdsWithin, lzP] with q hq hqe
    exact ⟨hq.1, hq.2, hqe⟩
  have hB : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) ∞
      B (J ×ˢ U) p := by
    apply dSw.mpr
    intro v
    have hQv : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] ℝ) ∞
        (fun q => (G q).comp (B q) v) (J ×ˢ U) p := by
      apply dSw.mpr
      intro w
      have hR := vTk hg
        (hU.inter e.open_baseSet) (frame v) Y (frame w)
        ((hframe v).mono inter_subset_right)
        (hY.mono inter_subset_left)
        ((hframe w).mono inter_subset_right)
      have fRj := (hR p ⟨hp.1, ⟨hp.2, hep⟩⟩).mono_of_mem_nhdsWithin vTo
      have heq : ∀ᶠ q in 𝓝[J ×ˢ U] p,
          (G q) (B q v) w = (1 / 2 : ℝ) *
            (mvfderiv (𝓡 n) (fun y => (g q.1).inner y (Y y) (frame w y)) q.2
                (frame v q.2) +
             mvfderiv (𝓡 n) (fun y => (g q.1).inner y (frame w y) (frame v y)) q.2
                (Y q.2) -
             mvfderiv (𝓡 n) (fun y => (g q.1).inner y (frame v y) (Y y)) q.2
                (frame w q.2) +
             (g q.1).inner q.2 (VectorField.mlieBracket (𝓡 n) (frame v) Y q.2)
                (frame w q.2) -
             (g q.1).inner q.2 (Y q.2)
                (VectorField.mlieBracket (𝓡 n) (frame v) (frame w) q.2) -
             (g q.1).inner q.2 (frame v q.2)
                (VectorField.mlieBracket (𝓡 n) Y (frame w) q.2)) := by
        filter_upwards [self_mem_nhdsWithin, lzP] with q hq hqe
        have hXq := ((hframe v q.2 hqe).contMDiffAt
          (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        have hYq := ((hY q.2 hq.2).contMDiffAt
          (hU.mem_nhds hq.2)).mdifferentiableAt (by simp)
        have hZq := ((hframe w q.2 hqe).contMDiffAt
          (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        rw [show (G q) (B q v) w =
            (g q.1).inner q.2 ((D q.1).connection Y q.2 (frame v q.2))
              (frame w q.2) by
          dsimp [G, B]
          rw [inCoordinates_apply_eq₂
            (F₁ := EuclideanSpace ℝ (Fin n))
            (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
            (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
            (E₃ := fun _ : M => ℝ) hqe hqe (by simp)]
          rw [ContinuousLinearMap.inCoordinates_eq hqe hqe]
          simp only [Trivial.fiberBundle_trivializationAt',
            Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
            ContinuousLinearMap.comp_apply]
          have hcancel (z : TangentSpace (𝓡 n) q.2) :
              e.symmL ℝ q.2 ((e.continuousLinearEquivAt ℝ q.2 hqe) z) = z := by
            rw [← e.symm_continuousLinearEquivAt_eq' hqe]
            exact (e.continuousLinearEquivAt ℝ q.2 hqe).symm_apply_apply z
          rw [← Trivialization.symmL_apply (R := ℝ) e hqe]
          rw [Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e hqe]
          change (g q.1).inner q.2
            (e.symmL ℝ q.2 ((e.continuousLinearEquivAt ℝ q.2 hqe)
              ((D q.1).connection Y q.2 (e.symmL ℝ q.2 v))))
            (e.symm q.2 w) = _
          rw [hcancel]
          rw [← Trivialization.symmL_apply (R := ℝ) e hqe w]]
        linarith only [(D q.1).eRv _ _ _ hXq hYq hZq]
      have kF : Qo ((𝓘(ℝ, ℝ)).prod (𝓡 n))
          𝓘(ℝ, ℝ) ∞ (fun _ => (1 / 2 : ℝ)) (J ×ˢ U) p :=
        contMDiffWithinAt_const
      have hscalar := (kF.smul fRj).congr_of_eventuallyEq_of_mem heq hp
      simpa only [ContinuousLinearMap.comp_apply] using hscalar
    have hBv := g8i.clm_apply hQv
    have heq : ∀ᶠ q in 𝓝[J ×ˢ U] p,
        (ContinuousLinearMap.inverse (G q)) ((G q).comp (B q) v) = B q v := by
      filter_upwards [lzP] with q hq
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : Qa ℝ (Fin n) →L[ℝ]
            Qa ℝ (Fin n) => L (B q v))
          (ContinuousLinearMap.IsInvertible.inverse_comp_self (apS q hq))
    exact hBv.congr_of_eventuallyEq_of_mem (Filter.EventuallyEq.symm heq) hp
  let F : ℝ × M →
      TotalSpace (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x) :=
    fun q => TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) q.2
      (E := fun x : M =>
        Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
      ((D q.1).connection Y q.2)
  have ajC := (contMDiffWithinAt_hom_bundle F
    (s := J ×ˢ U) (x₀ := p)).mpr ⟨contMDiffWithinAt_snd, hB⟩
  exact ajC
theorem contMDiffOn_connection_family_apply
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    (D : (t : ℝ) → aO (g t))
    {U : Set M} (hU : IsOpen U)
    (Y Z : (x : M) → Qb (𝓡 n) x)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U) :
    Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) p.2
        (E := fun x : M => Qb (𝓡 n) x)
        ((D p.1).connection Y p.2 (Z p.2))) (J ×ˢ U) := by
  have hZ' : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n)) p.2
        (E := fun x : M => Qb (𝓡 n) x) (Z p.2)) (J ×ˢ U) :=
    hZ.comp contMDiffOn_snd (fun _ hp => hp.2)
  exact ContMDiffOn.clm_bundle_apply
    (lzg hg D hU Y hY) hZ'
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Local
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem bLa {g : RiemannianMetric n M}
    (D : aO g)
    (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) :
    D.abO X Y Z x = -D.abO Y X Z x := by
  delta aO.abO
  rw [VectorField.mlieBracket_swap_apply (I := 𝓡 n) (V := X) (W := Y)]
  simp only [map_neg]
  module
theorem dNC {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (Y Z : (x : M) → Qb (𝓡 n) x)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun X : (y : M) → Qb (𝓡 n) y => D.abO X Y Z x) x := by
  let : Qe (𝓡 n) 2 M := IsManifold.of_le (n := ∞)
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hconn := ((D.o4d hU Z hZ).contMDiffAt
    (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hN (X : (y : M) → Qb (𝓡 n) y)
      (hX : Qk (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x) :
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        (T% (fun y => D.connection Z y (X y))) x :=
    hconn.clm_bundle_apply hX
  have hc := D.connection.isCovariantDerivativeOn (s := Set.univ)
  constructor
  · intro f X hf hX
    have hNX : (fun y => D.connection Z y ((f • X) y)) =
        f • (fun y => D.connection Z y (X y)) := by
      funext y
      exact map_smul (D.connection Z y) (f y) (X y)
    delta aO.abO
    rw [hNX, hc.leibniz (hN X hX) hf,
      VectorField.mlieBracket_smul_left hf hX]
    simp only [Pi.smul_apply', map_smul, map_add,
      add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    module
  · intro X X' hX hX'
    have hNX : (fun y => D.connection Z y ((X + X') y)) =
        (fun y => D.connection Z y (X y)) + (fun y => D.connection Z y (X' y)) := by
      funext y
      exact map_add (D.connection Z y) (X y) (X' y)
    delta aO.abO
    rw [hNX, hc.add (hN X hX) (hN X' hX'),
      VectorField.mlieBracket_add_left hX hX']
    simp only [Pi.add_apply, map_add, add_apply]
    module
theorem goQ {g : RiemannianMetric n M}
    (D : aO g) {U : Set M} (hU : IsOpen U)
    (X Z : (x : M) → Qb (𝓡 n) x)
    (hZ : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    {x : M} (hx : x ∈ U) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Y : (y : M) → Qb (𝓡 n) y => D.abO X Y Z x) x := by
  have h := dNC D hU X Z hZ hx
  constructor
  · intro f Y hf hY
    change D.abO X (f • Y) Z x = f x • D.abO X Y Z x
    rw [bLa D X (f • Y) Z x, h.smul hf hY,
      bLa D X Y Z x, smul_neg]
  · intro Y Y' hY hY'
    rw [bLa D X (Y + Y') Z x, h.add hY hY',
      bLa D X Y Z x, bLa D X Y' Z x, neg_add]
end PoincareMT.bY.Local
end
section
open scoped BigOperators
namespace PoincareMT.bY.Local
theorem o3j
    {X I B M : Type*} [Qc X]
    [Fintype I] [Fintype B]
    (s : Finset M) (K : M → Set X)
    (hK : ∀ a ∈ s, Qv (K a))
    (c : M → X → I → B → ℝ)
    (hc : ∀ a ∈ s, ∀ i b, Qm (fun x => c a x i b) (K a)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a ∈ s, ∀ x ∈ K a, (∑ i, ∑ b, (c a x i b) ^ 2) ≤ C := by
  classical
  let D : M → ℝ := fun a =>
    if ha : a ∈ s then
      Classical.choose (ika
        (hK a ha) (fun x i b => c a x i b) (fun i b => hc a ha i b))
    else 0
  have hD (a : M) (ha : a ∈ s) :
      0 ≤ D a ∧ ∀ x ∈ K a, (∑ i, ∑ b, (c a x i b) ^ 2) ≤ D a := by
    dsimp [D]
    rw [dif_pos ha]
    exact Classical.choose_spec (ika
      (hK a ha) (fun x i b => c a x i b) (fun i b => hc a ha i b))
  let C : ℝ := s.sum D
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg (fun a ha => (hD a ha).1)
  refine ⟨C, hC, ?_⟩
  intro a ha x hx
  have hlocal := (hD a ha).2 x hx
  have hDa : D a ≤ s.sum D := by
    exact Finset.single_le_sum (fun b hb => (hD b hb).1) ha
  exact hlocal.trans (by simpa [C] using hDa)
end PoincareMT.bY.Local
end
section
open Set Metric Manifold
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.o4B
variable {E M : Type*} [Qi E] [Qr ℝ E]
  [Qu E] [FiniteDimensional ℝ E]
  [Qc M] [Qd E M] [Qe 𝓘(ℝ, E) ∞ M]
local notation "I" => 𝓘(ℝ, E)
def jHJ (V : (x : M) → Qb I x) (p : M) (y : E) : E :=
  tangentCoordChange I ((extChartAt I p).symm y) p ((extChartAt I p).symm y)
    (V ((extChartAt I p).symm y))
set_option backward.isDefEq.respectTransparency false in
theorem vRX {k : ℕ∞}
    (V : (x : M) → Qb I x)
    (hV : Qj I (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun x => (⟨x, V x⟩ : Qz I M))) (p : M) :
    Qw ℝ k (jHJ V p) (extChartAt I p).target := by
  let e := trivializationAt E (Qb I) p
  have jU : Qf I 𝓘(ℝ, E) k
      (fun x => (e (⟨x, V x⟩ : Qz I M)).2) e.baseSet :=
    e.contMDiffOn_section_baseSet_iff.mp hV.contMDiffOn
  have hcomp := jU.comp (contMDiffOn_extChartAt_symm p)
    (show MapsTo (extChartAt I p).symm (extChartAt I p).target e.baseSet by
      simpa only [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I p).mapsTo_symm)
  apply hcomp.contDiffOn.congr
  intro y _
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem vRY
    {V : (x : M) → Qb I x} {p : M} {u : ℝ → E} {t : ℝ}
    (htarget : u t ∈ (extChartAt I p).target)
    (hu : Qy u (jHJ V p (u t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I p).symm ∘ u) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V ((extChartAt I p).symm (u t)))) := by
  let q := (extChartAt I p).symm (u t)
  have hqp : q ∈ (extChartAt I p).source := (extChartAt I p).map_target htarget
  have hqq : q ∈ (extChartAt I q).source := mem_extChartAt_source q
  have apo : HasFDerivAt ((extChartAt I q) ∘ (extChartAt I p).symm)
      (tangentCoordChange I p q q) (u t) := by
    have h := hasFDerivWithinAt_tangentCoordChange
      (x := p) (y := q) (z := q) ⟨hqp, hqq⟩
    have h' := h.hasFDerivAt (by simp : range I ∈ 𝓝 (extChartAt I p q))
    simpa only [q, (extChartAt I p).right_inv htarget] using h'
  have aev : tangentCoordChange I p q q (jHJ V p (u t)) = V q := by
    change tangentCoordChange I p q q (tangentCoordChange I q p q (V q)) = V q
    rw [tangentCoordChange_comp ⟨⟨hqq, hqp⟩, hqq⟩, tangentCoordChange_self hqq]
  have hderiv := (apo.comp_hasDerivAt t hu).congr_deriv aev
  refine ⟨(continuousAt_extChartAt_symm'' htarget).comp hu.continuousAt, ?_⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ]
  simpa [q, extChartAt_coe, extChartAt_coe_symm, Function.comp_def,
    ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using hderiv.hasFDerivAt
theorem vRv {k : ℕ∞} (hk : k ≠ 0)
    (V : (x : M) → Qb I x)
    (hV : Qj I (ModelWithCorners.prod I 𝓘(ℝ, E)) k
      (fun x => (⟨x, V x⟩ : Qz I M))) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ ε > 0, ∃ α : M × ℝ → M,
      (∀ x ∈ U, α (x, 0) = x) ∧
      (∀ x ∈ U, IsMIntegralCurveOn (fun t => α (x, t)) V (Ioo (-ε) ε)) ∧
      Qf (ModelWithCorners.prod I 𝓘(ℝ, ℝ)) I k α (U ×ˢ Ioo (-ε) ε) := by
  obtain ⟨r, hr, ε, hε, A, hzero, hder, hA⟩ :=
    o4x.vRt hk
      (jHJ V p) (by simpa using (chartAt E p).open_target)
      (vRX V hV p) (extChartAt I p p)
      (mem_extChartAt_target p) (extChartAt_target_mem_nhds p)
  let U : Set M := (extChartAt I p).source ∩
    (extChartAt I p) ⁻¹' ball (extChartAt I p p) r
  have hUo : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have d9t : x ∈ (chartAt E p).source := by
      simpa only [extChartAt_source] using hx.1
    have hsource : (extChartAt I p).source ∈ 𝓝 x := by
      simpa only [extChartAt_source] using (chartAt E p).open_source.mem_nhds d9t
    exact Filter.inter_mem hsource
      ((continuousAt_extChartAt' hx.1).preimage_mem_nhds (isOpen_ball.mem_nhds hx.2))
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, mem_ball_self hr⟩
  let α : M × ℝ → M := fun q => (extChartAt I p).symm (A (extChartAt I p q.1, q.2))
  refine ⟨U, hUo, hpU, ε, hε, α, ?_, ?_, ?_⟩
  · intro x hx
    change (extChartAt I p).symm (A (extChartAt I p x, 0)) = x
    rw [hzero _ hx.2, (extChartAt I p).left_inv hx.1]
  · intro x hx t ht
    obtain ⟨hd, htarget⟩ := hder _ hx.2 t ht
    exact (vRY htarget hd).hasMFDerivWithinAt
  · have eIo : Qf I 𝓘(ℝ, E) k (extChartAt I p)
        (extChartAt I p).source := by
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    have lC : Qf (ModelWithCorners.prod I 𝓘(ℝ, ℝ))
        𝓘(ℝ, E × ℝ) k
        (fun q : M × ℝ => (extChartAt I p q.1, q.2)) (U ×ˢ Ioo (-ε) ε) := by
      apply (contMDiffOn_prod_module_iff _).mpr
      exact ⟨eIo.comp contMDiffOn_fst (fun q hq => hq.1.1), contMDiffOn_snd⟩
    have jU := hA.contMDiffOn.comp lC (fun q hq => ⟨hq.1.2, hq.2⟩)
    exact (contMDiffOn_extChartAt_symm p).comp jU
      (fun q hq => (hder _ hq.1.2 _ hq.2).2)
end PoincareMT.o4B
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [CompactSpace M]
namespace jHN
structure Certificate (g₀ : RiemannianMetric n M) where
  T : ℝ
  hT : 0 < T
  metric : ℝ → RiemannianMetric n M
  connection : ∀ t : ℝ, aO (metric t)
  smooth : RiemannianMetric.ahF metric (Set.Ico 0 T)
  initial : metric 0 = g₀
  source : ∀ (t : ℝ) (x : M),
    Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ
  dCW : ∀ (t : ℝ) (x : M),
    Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ
  en7 : ∀ (x : M) (u v : Qb (𝓡 n) x),
    Qm (fun s => source s x u v - dCW s x u v)
      (Set.Ico 0 T)
  o4X : ∀ (t : ℝ), t ∈ Set.Ico 0 T → ∀ (x : M)
    (u v : Qb (𝓡 n) x),
    (metric t).inner x u v = g₀.inner x u v +
      ∫ s in (0 : ℝ)..t, source s x u v - dCW s x u v
  cancellation : ∀ (t : ℝ), t ∈ Set.Ico 0 T →
    ∀ (D : aO (metric t)) (x : M)
      (u v : Qb (𝓡 n) x),
      source t x u v - dCW t x u v = -2 * D.e4 x u v
theorem derivative
    {g₀ : RiemannianMetric n M} (C : Certificate (n := n) (M := M) g₀)
    (t : ℝ) (ht : t ∈ Set.Ico 0 C.T) (D : aO (C.metric t))
    (x : M) (u v : Qb (𝓡 n) x) :
    Jd (fun s => (C.metric s).inner x u v)
      (-2 * D.e4 x u v) (Set.Ico 0 C.T) t := by
  have hsrc : Qm
      (fun s => C.source s x u v - C.dCW s x u v)
      (Set.Ico 0 C.T) := C.en7 x u v
  have hderiv := anS.vSH
    (g₀ := g₀) (g := C.metric)
    (h := fun s p a b => C.source s p a b - C.dCW s p a b)
    (hcont := fun p a b => C.en7 p a b)
    (hint := C.o4X) ht x u v
  exact hderiv.congr_deriv (C.cancellation t ht D x u v)
theorem ij9
    {g₀ : RiemannianMetric n M} (C : Certificate (n := n) (M := M) g₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ g : ℝ → RiemannianMetric n M,
      g 0 = g₀ ∧ RiemannianMetric.ahF g (Set.Ico 0 T) ∧
      ∀ (t : ℝ), t ∈ Set.Ico 0 T → ∀ (D : aO (g t))
        (x : M) (u v : Qb (𝓡 n) x),
        Jd (fun s ↦ (g s).inner x u v)
          (-2 * D.e4 x u v) (Set.Ico 0 T) t := by
  refine ⟨C.T, C.hT, C.metric, C.initial, C.smooth, ?_⟩
  intro t ht D x u v
  exact derivative C t ht D x u v
end jHN
end PoincareMT
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u
namespace PoincareMT.bY.Local
theorem vNH
    {n : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [CompactSpace M] :
    let FM := Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ
    let EM := fun x : M => Qb (𝓡 n) x →L[ℝ]
      Qb (𝓡 n) x →L[ℝ] ℝ
    let d := Module.finrank ℝ FM
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
    ∃ (q : FM ≃L[ℝ] Qa ℝ (Fin d))
      (s : Finset M) (φ : M → Qa ℝ (Fin n) → ℝ) (C : ℝ),
      0 ≤ C ∧
      (∀ a ∈ s, Jc ℝ ∞ (φ a) ∧ Qp (φ a) ∧
        tsupport (φ a) ⊆ (chartAt (Qa ℝ (Fin n)) a).target) ∧
      (∀ x : M, ∃ a ∈ s,
        x ∈ (chartAt (Qa ℝ (Fin n)) a).source ∧
        φ a (chartAt (Qa ℝ (Fin n)) a x) = 1) ∧
      ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J')
        (K : Set ℝ), Qv K → K ⊆ J ∩ J' →
        let c := chartAt (Qa ℝ (Fin n))
        let e := trivializationAt FM EM
        let h : (t : ℝ) → (x : M) → EM x :=
          fun t x => (F.metric t).inner x - (F'.metric t).inner x
        let f : M → Fin d → ℝ × Qa ℝ (Fin n) → ℝ :=
          fun a i p => q ((e a) (TotalSpace.mk' FM
            ((c a).symm p.2) (h p.1 ((c a).symm p.2)))).2 i
        let energy : ℝ → ℝ :=
          fun t => ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
        Qm energy K ∧
        (∀ t ∈ K, 0 ≤ energy t) ∧
        (∀ t ∈ K, energy t = 0 ↔ F.metric t = F'.metric t) ∧
        (∀ t ∈ interior K, Qy energy
          (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
            fderiv ℝ (f a i) (t, z) (1, 0)) t) ∧
        (∀ t ∈ K, ∀ a ∈ s,
          (∫ z in tsupport (φ a), ∑ i, (f a i (t, z)) ^ 2) ≤ C * energy t) := by
  let FM := Qa ℝ (Fin n) →L[ℝ]
    Qa ℝ (Fin n) →L[ℝ] ℝ
  let EM := fun x : M => Qb (𝓡 n) x →L[ℝ]
    Qb (𝓡 n) x →L[ℝ] ℝ
  let : Qi FM := inferInstance
  let : Qr ℝ FM := inferInstance
  let : ∀ x, AddCommGroup (EM x) := inferInstance
  let : ∀ x, Module ℝ (EM x) := inferInstance
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  obtain ⟨q, _, _, _⟩ := lyB (F := FM)
  obtain ⟨s, r, R, φ, j8, hcover⟩ := vNB (n := n) (M := M)
  have hφ : ∀ a ∈ s, Jc ℝ ∞ (φ a) ∧ Qp (φ a) ∧
      tsupport (φ a) ⊆ (chartAt (Qa ℝ (Fin n)) a).target := by
    intro a ha
    obtain ⟨_, _, htarget, hsmooth, hcompact, _, _, hsupp, _, _⟩ := j8 a ha
    exact ⟨hsmooth, hcompact, hsupp.trans htarget⟩
  have asK : ∀ x : M, ∃ a ∈ s,
      x ∈ (chartAt (Qa ℝ (Fin n)) a).source ∧
      φ a (chartAt (Qa ℝ (Fin n)) a x) = 1 := by
    intro x
    obtain ⟨a, ha, hx, hz⟩ := hcover x
    obtain ⟨_, _, _, _, _, _, hone, _, _, _⟩ := j8 a ha
    exact ⟨a, ha, hx, hone (Metric.ball_subset_closedBall hz)⟩
  have hbase : ∀ a ∈ s, (chartAt (Qa ℝ (Fin n)) a).source ⊆
      (trivializationAt FM EM a).baseSet := by
    intro a _
    simp only [FM, EM, hom_trivializationAt_baseSet,
      TangentBundle.trivializationAt_baseSet]
    intro x hx
    exact ⟨hx, hx, mem_univ x⟩
  obtain ⟨C, hC0, hC⟩ := lyx (E := EM) q s φ
    (fun a ha => (hφ a ha).1.continuous) (fun a ha => (hφ a ha).2.1)
    (fun a ha => (hφ a ha).2.2) hbase asK
  refine ⟨q, s, φ, C, hC0, hφ, asK, ?_⟩
  intro J J' F F' K hK hKsub
  let h : (t : ℝ) → (x : M) → EM x :=
    fun t x => (F.metric t).inner x - (F'.metric t).inner x
  have hF : RiemannianMetric.ahF F.metric K :=
    F.smooth.mono (Set.prod_mono (fun _ ht => (hKsub ht).1) subset_rfl)
  have hF' : RiemannianMetric.ahF F'.metric K :=
    F'.smooth.mono (Set.prod_mono (fun _ ht => (hKsub ht).2) subset_rfl)
  have hh : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, FM)) ∞
      (fun p : ℝ × M => TotalSpace.mk' FM p.2 (h p.1 p.2)) (K ×ˢ Set.univ) := by
    intro p hp
    apply Bundle.contMDiffWithinAt_totalSpace.mpr
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hc := (Bundle.contMDiffWithinAt_totalSpace.mp (hF p hp)).2
    have hc' := (Bundle.contMDiffWithinAt_totalSpace.mp (hF' p hp)).2
    let e := trivializationAt FM EM p.2
    have he : p.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p.2
    have iJ : ∀ᶠ z in 𝓝[K ×ˢ (Set.univ : Set M)] p, z.2 ∈ e.baseSet :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he))
    apply (hc.sub hc').congr_of_eventuallyEq_of_mem _ hp
    filter_upwards [iJ] with z hz
    exact (e.linearEquivAt ℝ z.2 hz).map_sub
      ((F.metric z.1).inner z.2) ((F'.metric z.1).inner z.2)
  obtain ⟨hcont, hnonneg, hzero, hderiv, hbound⟩ := hC K hK h hh
  refine ⟨hcont, hnonneg, ?_, hderiv, hbound⟩
  intro t ht
  refine (hzero t ht).trans ?_
  constructor
  · intro hzero'
    have hinner : (F.metric t).inner = (F'.metric t).inner := by
      funext x
      exact sub_eq_zero.mp (hzero' x)
    have hext (g g' : RiemannianMetric n M) (heq : g.inner = g'.inner) : g = g' := by
      cases g
      cases g'
      cases heq
      rfl
    exact hext _ _ hinner
  · intro heq x
    exact sub_eq_zero.mpr (congrArg (fun g : RiemannianMetric n M => g.inner x) heq)
end PoincareMT.bY.Local
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (F : bY n M J)
theorem p8p (hJ : Convex ℝ J)
    (m5 : ∀ t ∈ J, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    (x : M) (v : Qb (𝓡 n) x) :
    (F.metric t).inner x v v ≤ (F.metric s).inner x v v := by
  have hm : AntitoneOn (fun t ↦ (F.metric t).inner x v v) J := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos hJ
      (fun t ht ↦ (F.equation t ht x v v).continuousWithinAt)
      (f' := fun t ↦ -2 * (F.connection t).e4 x v v)
    · intro t ht
      exact (F.equation t (interior_subset ht) x v v).mono interior_subset
    · intro t ht
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (m5 t (interior_subset ht) x v)
  exact hm hs ht hst
variable [T3Space M] [Ql M] [Qq M] [SecondCountableTopology M]
theorem yzD (hJ : Convex ℝ J)
    (m5 : ∀ t ∈ J, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      0 ≤ (F.connection t).e4 x v v)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t)
    {A : Set M} (hA : MeasurableSet A) :
    (F.metric t).e6 A ≤ (F.metric s).e6 A :=
  (F.metric s).tx1 (F.metric t)
    (F.p8p hJ m5 hs ht hst) hA
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem ahF.atF
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {g : ℝ → RiemannianMetric n N} {J : Set ℝ}
    (hg : ahF g J) (f : M → N)
    (hf : Jh (𝓡 n) (𝓡 n) ∞ f) :
    ahF (fun t => (g t).atF f hf) J := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  exact Poincare.Gluing.dOx hg (hf.contMDiff x) ht
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
theorem ahF.cbK
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : ahF g J) (hJ : IsOpen J)
    {f : Qa ℝ (Fin n) → M}
    {x : Qa ℝ (Fin n)}
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f x) {t : ℝ} (ht : t ∈ J) :
    ContDiffAt ℝ ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (g p.1).c7 f p.2)
      (t, x) := by
  have hs := Poincare.Gluing.dOx hg hf ht
  have hdom : J ×ˢ (univ : Set (Qa ℝ (Fin n))) ∈ 𝓝 (t, x) :=
    prod_mem_nhds (hJ.mem_nhds ht) Filter.univ_mem
  have hc := ((contMDiffWithinAt_hom_bundle _).mp hs).2.contMDiffAt hdom
  simp only [dNh
    (n := n) (M := EuclideanSpace ℝ (Fin n)) (fun _ _ => rfl)] at hc
  have hid : Qh 𝓘(ℝ, ℝ × Qa ℝ (Fin n))
      (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun p : ℝ × Qa ℝ (Fin n) => (p.1, p.2)) (t, x) :=
    contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
  convert! (hc.comp (t, x) hid).contDiffAt using 1
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
noncomputable def jV (γ : ℝ → M) (τ : ℝ) : Qb (𝓡 n) (γ τ) :=
  (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ τ) 1
structure yVB (I : Set ℝ) (γ : ℝ → M)
    (Y : ∀ τ, Qb (𝓡 n) (γ τ)) where
  extension : ∀ τ, τ ∈ I → Cₛ^∞⟮(𝓡 n); Qa ℝ (Fin n),
    (Qb (𝓡 n) : M → Type _)⟯
  afpm : ∀ τ (hτ : τ ∈ I), ∃ δ > 0, ∀ σ ∈ I, |σ - τ| < δ →
    extension τ hτ (γ σ) = Y σ
noncomputable def dkC {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (γ : ℝ → M)
    (Y : ∀ τ, Qb (𝓡 n) (γ τ))
    (I : Set ℝ) (E : yVB I γ Y)
    (V : ∀ τ, Qb (𝓡 n) (γ τ)) (τ : ℝ) (hτ : τ ∈ I) :
    Qb (𝓡 n) (γ τ) :=
  (F.connection (time τ)).connection (E.extension τ hτ) (γ τ) (V τ)
noncomputable def acy (γ : ℝ → M) (I : Set ℝ) (s : ℝ) :
    Qb (𝓡 n) (γ s) :=
  (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) γ I s) 1
structure agB (I : Set ℝ) (γ : ℝ → M)
    (Y : ∀ s, Qb (𝓡 n) (γ s)) where
  extension : ℝ → (x : M) → Qb (𝓡 n) x
  domain : Set (ℝ × M)
  acq : IsOpen domain
  arY : ∀ s ∈ I, (s, γ s) ∈ domain
  smooth : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
    (fun z : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n))
      z.2 (extension z.1 z.2)) domain
  agrees : ∀ s ∈ I, extension s (γ s) = Y s
noncomputable def ajM {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (γ : ℝ → M)
    (Y : ∀ s, Qb (𝓡 n) (γ s)) (I : Set ℝ)
    (E : agB I γ Y) (s : ℝ) :
    Qb (𝓡 n) (γ s) :=
  deriv (fun r ↦ E.extension r (γ s)) s +
    (F.connection (time s)).connection (E.extension s) (γ s)
      (acy (n := n) γ I s)
noncomputable def cJL {J : Set ℝ} (F : bY n M J)
    (time : ℝ → ℝ) (γ : ℝ → M) (τ : ℝ) :
    Qb (𝓡 n) (γ τ) →L[ℝ] ℝ :=
  mvfderiv (𝓡 n) (fun y ↦ (F.connection (time τ)).aF y) (γ τ)
noncomputable def aBX {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (τ : ℝ) : ℝ :=
  Real.sqrt τ * ((F.connection (T - τ)).aF (γ τ) +
    (F.metric (T - τ)).inner (γ τ) (jV (n := n) γ τ)
      (jV (n := n) γ τ))
noncomputable def ag4 {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (γ : ℝ → M) : ℝ :=
  ∫ τ in τ₁..τ₂, aBX F T γ τ
structure adA {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) where
  curve : ℝ → M
  nonnegative : 0 ≤ τ₁
  ordered : τ₁ < τ₂
  bhj : T ∈ J
  agF : ∀ τ ∈ Set.Icc τ₁ τ₂, T - τ ∈ J
  continuous : Qm curve (Set.Icc τ₁ τ₂)
  regular : Qf (𝓘(ℝ, ℝ)) (𝓡 n) 1 curve (Set.Ioo τ₁ τ₂)
  a1G : Qx (aBX F T curve)
    MeasureTheory.volume τ₁ τ₂
noncomputable def f1i {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (I : Set ℝ)
    (E : agB I γ (acy (n := n) γ I))
    (τ : ℝ) (W : Qb (𝓡 n) (γ τ)) : ℝ :=
  (F.metric (T - τ)).inner (γ τ)
      (ajM F (fun r ↦ T - r) γ
        (acy (n := n) γ I) I E τ) W -
    (1 / 2 : ℝ) * cJL F (fun r ↦ T - r) γ τ W +
    (1 / (2 * τ) : ℝ) * (F.metric (T - τ)).inner (γ τ)
      (acy (n := n) γ I τ) W +
    2 * (F.connection (T - τ)).e4 (γ τ) (acy (n := n) γ I τ) W
def yVC {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (I : Set ℝ)
    (E : agB I γ (acy (n := n) γ I)) (τ : ℝ) : Prop :=
  ∀ W : Qb (𝓡 n) (γ τ), f1i F T γ I E τ W = 0
def ccp {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂) : Prop :=
  ∃ E : agB (Set.Ioo τ₁ τ₂) p.curve
      (acy (n := n) p.curve (Set.Ioo τ₁ τ₂)),
    ∀ τ ∈ Set.Ioo τ₁ τ₂,
      yVC F T p.curve (Set.Ioo τ₁ τ₂) E τ
def aB2 (γ : ℝ → M) : ℝ → M := fun s ↦ γ (s ^ 2)
def abF (τ₁ τ₂ : ℝ) : Set ℝ :=
  Set.Icc (Real.sqrt τ₁) (Real.sqrt τ₂)
structure a1F {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) where
  curve : ℝ → M
  domain : Set ℝ
  acq : IsOpen domain
  adn : abF τ₁ τ₂ ⊆ domain
  smooth : Qf (𝓘(ℝ, ℝ)) (𝓡 n) ∞ curve domain
  agrees : ∀ s ∈ abF τ₁ τ₂, curve s = p.curve (s ^ 2)
noncomputable def aUN {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (I : Set ℝ)
    (E : agB I α (acy (n := n) α I))
    (s : ℝ) (W : Qb (𝓡 n) (α s)) : ℝ :=
  (F.metric (T - s ^ 2)).inner (α s)
      (ajM F (fun r ↦ T - r ^ 2) α
        (acy (n := n) α I) I E s) W -
    2 * s ^ 2 * cJL F (fun r ↦ T - r ^ 2) α s W +
    4 * s * (F.connection (T - s ^ 2)).e4
      (α s) (acy (n := n) α I s) W
def aTN {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (I : Set ℝ)
    (E : agB I α (acy (n := n) α I)) (s : ℝ) : Prop :=
  ∀ W : Qb (𝓡 n) (α s), aUN F T α I E s W = 0
structure bGh {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) where
  path : a1F p
  aNZ : agB (abF τ₁ τ₂)
    path.curve (acy (n := n) path.curve (abF τ₁ τ₂))
  equation : ∀ s ∈ abF τ₁ τ₂,
    aTN F T path.curve (abF τ₁ τ₂)
      aNZ s
def aEx {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂) : Prop :=
  ∀ q : adA F T τ₁ τ₂,
    q.curve τ₁ = p.curve τ₁ → q.curve τ₂ = p.curve τ₂ →
      ag4 F T τ₁ τ₂ p.curve ≤ ag4 F T τ₁ τ₂ q.curve
structure aqx {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂) where
  family : ℝ → ℝ → M
  at_zero : ∀ τ, family τ 0 = p.curve τ
  radius : ℝ
  radius_pos : 0 < radius
  wJ : ℝ → ℝ → M
  awH : Set (ℝ × ℝ)
  aKW : IsOpen awH
  aA2 : abF τ₁ τ₂ ×ˢ Set.Ioo (-radius) radius ⊆ awH
  azM : Qf ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞
    (fun z : ℝ × ℝ ↦ wJ z.1 z.2) awH
  azL : ∀ s ∈ abF τ₁ τ₂,
    ∀ u ∈ Set.Ioo (-radius) radius, wJ s u = family (s ^ 2) u
  a1G : ∀ u ∈ Set.Ioo (-radius) radius,
    Qx (aBX F T (fun τ ↦ family τ u))
      MeasureTheory.volume τ₁ τ₂
def aqx.afZ {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : Set ℝ := Set.Ioo (-V.radius) V.radius
def aqx.ac1 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : ℝ → M := fun s ↦ V.wJ s 0
structure b2D {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂)
    extends aqx F T τ₁ τ₂ p where
  cPC : ∀ u ∈ Set.Ioo (-radius) radius, family τ₁ u = p.curve τ₁
structure dey {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂)
    extends b2D F T τ₁ τ₂ p where
  gqv : ∀ u ∈ Set.Ioo (-radius) radius, family τ₂ u = p.curve τ₂
noncomputable def brw {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (u : ℝ) : ℝ :=
  ag4 F T τ₁ τ₂ (fun τ ↦ V.family τ u)
noncomputable def aTj {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (τ : ℝ) : Qb (𝓡 n) (p.curve τ) :=
  (V.at_zero τ) ▸ jV (fun u ↦ V.family τ u) 0
noncomputable def atq {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (s : ℝ) :
    Qb (𝓡 n) (V.ac1 s) :=
  jV (fun u ↦ V.wJ s u) 0
structure aHY {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) where
  aNZ : agB (abF τ₁ τ₂)
    V.ac1 (acy (n := n) V.ac1 (abF τ₁ τ₂))
  aD9 : agB (abF τ₁ τ₂)
    V.ac1 (atq V)
  c1o : ∀ s ∈ abF τ₁ τ₂,
    agB V.afZ (V.wJ s)
      (acy (n := n) (V.wJ s) V.afZ)
noncomputable def dex {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : ℝ :=
  let B := fun s ↦ (F.metric (T - s ^ 2)).inner (V.ac1 s)
    (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
    (atq V s)
  B (Real.sqrt τ₂) - B (Real.sqrt τ₁)
noncomputable def dVN {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
    -aUN F T V.ac1 (abF τ₁ τ₂)
      D.aNZ s (atq V s)
noncomputable def cCU {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
    Qb (𝓡 n) (V.ac1 s) :=
  ajM F (fun _ ↦ T - s ^ 2) (V.wJ s)
    (acy (n := n) (V.wJ s) V.afZ) V.afZ
    (D.c1o s hs) 0
noncomputable def cKx {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) : ℝ :=
  let B := fun s (hs : s ∈ abF τ₁ τ₂) ↦
    (F.metric (T - s ^ 2)).inner (V.ac1 s)
      (acy (n := n) V.ac1 (abF τ₁ τ₂) s)
      (cCU V D s hs)
  B (Real.sqrt τ₂) ⟨Real.sqrt_le_sqrt (le_of_lt p.ordered), le_rfl⟩ -
    B (Real.sqrt τ₁) ⟨le_rfl, Real.sqrt_le_sqrt (le_of_lt p.ordered)⟩
noncomputable def aOD {g : RiemannianMetric n M}
    (D : aO g) (x : M) (U V W : Qb (𝓡 n) x) : ℝ :=
  D.j7 D.v9 x ![U, V, W]
noncomputable def cuc {g : RiemannianMetric n M}
    (D : aO g) (x : M) (U V W : Qb (𝓡 n) x) : ℝ :=
  aOD D x U V W + aOD D x V U W -
    aOD D x W U V
noncomputable def bDB {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) (s : ℝ) : ℝ :=
  let x := V.ac1 s
  let A := acy (n := n) V.ac1 (abF τ₁ τ₂) s
  let Y := atq V s
  let DY := ajM F (fun r ↦ T - r ^ 2)
    V.ac1 (atq V) (abF τ₁ τ₂)
    D.aD9 s
  let connection := F.connection (T - s ^ 2)
  (F.metric (T - s ^ 2)).inner x DY DY + connection.jW x Y A A Y +
    2 * s ^ 2 * connection.k8 connection.aF x Y Y -
    4 * s * aOD connection x Y A Y +
    2 * s * aOD connection x A Y Y
noncomputable def by1 {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, bDB V D s
structure bJJ {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : a1F p) (Y : ∀ τ, Qb (𝓡 n) (p.curve τ)) where
  field : ∀ s, Qb (𝓡 n) (R.curve s)
  agrees : ∀ s (hs : s ∈ abF τ₁ τ₂),
    field s = (R.agrees s hs).symm ▸ Y (s ^ 2)
  extension : agB (abF τ₁ τ₂) R.curve field
  bCX : agB (abF τ₁ τ₂) R.curve
    (ajM F (fun r ↦ T - r ^ 2) R.curve field
      (abF τ₁ τ₂) extension)
noncomputable def bJJ.cCV {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    {R : a1F p} {Y : ∀ τ, Qb (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (s : ℝ) : Qb (𝓡 n) (R.curve s) :=
  ajM F (fun r ↦ T - r ^ 2) R.curve Q.field
    (abF τ₁ τ₂) Q.extension s
noncomputable def bJJ.eyX {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    {R : a1F p} {Y : ∀ τ, Qb (𝓡 n) (p.curve τ)}
    (Q : bJJ R Y) (s : ℝ) : Qb (𝓡 n) (R.curve s) :=
  ajM F (fun r ↦ T - r ^ 2) R.curve Q.cCV
    (abF τ₁ τ₂) Q.bCX s
noncomputable def fpP {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : bGh p) {Y : ∀ τ, Qb (𝓡 n) (p.curve τ)}
    (Q : bJJ R.path Y) (s : ℝ)
    (W : Qb (𝓡 n) (R.path.curve s)) : ℝ :=
  let x := R.path.curve s
  let A := acy (n := n) R.path.curve (abF τ₁ τ₂) s
  let connection := F.connection (T - s ^ 2)
  (F.metric (T - s ^ 2)).inner x (Q.eyX s) W +
    connection.jW x (Q.field s) A W A -
    2 * s * cuc connection x A (Q.field s) W -
    2 * s ^ 2 * connection.k8 connection.aF x (Q.field s) W +
    4 * s * aOD connection x (Q.field s) A W +
    4 * s * connection.e4 x (Q.cCV s) W
def dVO {J : Set ℝ} (F : bY n M J)
    (T τ₁ τ₂ : ℝ) (p : adA F T τ₁ τ₂)
    (Y : ∀ τ, Qb (𝓡 n) (p.curve τ)) : Prop :=
  ∃ R : bGh p, ∃ Q : bJJ R.path Y,
    Y τ₁ = 0 ∧ ∀ s ∈ abF τ₁ τ₂,
      ∀ W : Qb (𝓡 n) (R.path.curve s), fpP R Q s W = 0
def f1h {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (R : bGh p) (Y : ∀ τ, Qb (𝓡 n) (p.curve τ))
    (Z : Qb (𝓡 n) (p.curve τ₁)) : Prop :=
  ∃ Q : bJJ R.path Y,
    let hbase : R.path.curve (Real.sqrt τ₁) = p.curve τ₁ :=
      (R.path.agrees (Real.sqrt τ₁)
        ⟨le_rfl, Real.sqrt_le_sqrt (le_of_lt p.ordered)⟩).trans
          (congrArg p.curve (Real.sq_sqrt p.nonnegative))
    Q.cCV (Real.sqrt τ₁) = hbase.symm ▸ Z
def azg {J : Set ℝ} (F : bY n M J)
    (I : Set ℝ) [T3Space M] : Prop :=
  (∀ t ∈ I, mC (F.metric t)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ I, ∀ x : M,
      |(F.connection t).iQ x| ≤ K
noncomputable def aat {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p q : M) (τ : ℝ) : ℝ :=
  if _hτ : 0 < τ then
    sInf {L : ℝ |
      ∃ path : adA F T 0 τ,
        path.curve 0 = p ∧ path.curve τ = q ∧
          L = ag4 F T 0 τ path.curve} / (2 * Real.sqrt τ)
  else 0
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.acL
variable {E : Type*} [Qi E] [Ji ℝ E] [Qu E]
theorem erq {a b : ℝ} (hab : a < b)
    (u q : ℝ → E) (hq : Qm q (Icc a b))
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) :
    (∀ s ∈ Icc a b, Jd u (q s) (Icc a b) s) ∧
      Qw ℝ 1 u (Icc a b) := by
  have aEo : Qx q volume a b := hq.intervalIntegrable_of_Icc hab.le
  have hderiv (s : ℝ) (hs : s ∈ Icc a b) :
      Jd u (q s) (Icc a b) s := by
    haveI : Fact (s ∈ Icc a b) := ⟨hs⟩
    have hint : Qx q volume a s := aEo.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc_right hs.2)
    have hd := (intervalIntegral.integral_hasDerivWithinAt_right
      (s := Icc a b) (t := Icc a b) hint
      (hq.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hq s hs)).const_add
        (u a)
    exact hd.congr_of_mem anz hs
  refine ⟨hderiv, ?_⟩
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)]
  refine ⟨fun s hs ↦ (hderiv s hs).differentiableWithinAt, hq.congr ?_⟩
  intro s hs
  exact (hderiv s hs).derivWithin (uniqueDiffOn_Icc hab s hs)
theorem iBn {a b : ℝ} (hab : a < b)
    (u : ℝ → E) (w : axc E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (A B : ℝ → E →L[ℝ] E)
    (hA : Qm A (Icc a b)) (hB : Qm B (Icc a b))
    (hinv : ∀ s ∈ Icc a b, ∀ v : E, B s (A s v) = v)
    (Q : ℝ → E) (hQ : Qx Q volume a b)
    (hP : Qx (fun s ↦ A s (w s)) volume a b)
    (aaj : ∀ φ : ℝ → ℝ, Jc ℝ ∞ φ → Qp φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • A s (w s)) =
        -(∫ s in a..b, φ s • Q s)) :
    ∃ (c : E) (q : ℝ → E),
      (∀ s, q s = B s (c + ∫ r in a..s, Q r)) ∧
      Qm q (Icc a b) ∧
      (w : ℝ → E) =ᵐ[volume.restrict (Icc a b)] q ∧
      (∀ s ∈ Icc a b, A s (q s) = c + ∫ r in a..s, Q r) ∧
      (∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) ∧
      (∀ s ∈ Icc a b, Jd u (q s) (Icc a b) s) ∧
      Qw ℝ 1 u (Icc a b) := by
  obtain ⟨c, hc⟩ := eNe hab (fun s ↦ A s (w s)) Q hP hQ aaj
  let q : ℝ → E := fun s ↦ B s (c + ∫ r in a..s, Q r)
  have hH : Qm (fun s ↦ c + ∫ r in a..s, Q r) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hq : Qm q (Icc a b) := hB.clm_apply hH
  have hwq : (w : ℝ → E) =ᵐ[volume.restrict (Icc a b)] q := by
    filter_upwards [hc, ae_restrict_mem measurableSet_Icc] with s hs hmem
    dsimp only [q]
    rw [← hs]
    exact (hinv s hmem (w s)).symm
  have boN : ∀ s ∈ Icc a b, A s (q s) = c + ∫ r in a..s, Q r := by
    apply Measure.eqOn_Icc_of_ae_eq volume hab.ne
    · filter_upwards [hc, hwq] with s hs hws
      rw [← hws]
      exact hs
    · exact hA.clm_apply hq
    · exact hH
  have iEJ (s : ℝ) (hs : s ∈ Icc a b) :
      u s = u a + ∫ r in a..s, q r := by
    rw [anz s hs]
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hs.1]
    exact ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) le_rfl) hwq
  obtain ⟨hderiv, hC1⟩ := erq hab u q hq iEJ
  exact ⟨c, q, fun _ ↦ rfl, hq, hwq, boN, iEJ, hderiv, hC1⟩
end PoincareMT.acL
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
theorem y8V {X : Type*} [Qs X] [ConnectedSpace X]
    (x y : X) : edist x y ≠ ⊤ := by
  have hball : Metric.eball x ⊤ = Set.univ :=
    IsClopen.eq_univ ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
      ⟨x, Metric.mem_eball_self (by simp)⟩
  have hy : y ∈ Metric.eball x ⊤ := by rw [hball]; trivial
  apply ne_of_lt
  simpa only [Metric.mem_eball, edist_comm] using hy
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T3Space M] [ConnectedSpace M]
@[reducible] noncomputable def btR (g : RiemannianMetric n M) : MetricSpace M :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  EMetricSpace.toMetricSpace y8V
theorem ebu (g : RiemannianMetric n M) (x y : M) :
    letI : Ja M := btR g
    edist x y = g.edist x y := rfl
theorem y8W (g : RiemannianMetric n M) (hcomplete : mC g) :
    letI : Ja M := btR g
    Qu M := hcomplete
theorem gFw (g : RiemannianMetric n M) :
    letI : Ja M := btR g
    ∀ (x : M) (R r ε : ℝ), 0 ≤ r → r ≤ R → 0 < ε →
      Metric.closedBall x R ⊆ Metric.thickening (R - r + ε) (Metric.closedBall x r) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Ja M := btR g
  have hed (a b : M) : Manifold.riemannianEDist (𝓡 n) a b = ENNReal.ofReal (dist a b) :=
    edist_dist a b
  intro x R r ε hr hrR hε y hy
  have hδ : 0 < R - r + ε := by linarith
  by_cases cQ : dist x y ≤ r
  · apply Metric.mem_thickening_iff.mpr
    refine ⟨y, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_comm] using cQ
    · simpa only [dist_self] using hδ
  have dAz : r < dist x y := lt_of_not_ge cQ
  have tO : Manifold.riemannianEDist (𝓡 n) x y <
      ENNReal.ofReal (dist x y + ε) := by
    rw [hed]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mpr
      (by linarith)
  obtain ⟨γ, hγ0, hγ1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt tO
  have hcont : Qm (fun t ↦ dist x (γ t)) (Set.Icc 0 1) :=
    continuous_dist.comp_continuousOn (continuousOn_const.prodMk hγ.continuousOn)
  have hrange : r ∈ Set.Icc (dist x (γ 0)) (dist x (γ 1)) := by
    simpa only [Set.mem_Icc, hγ0, hγ1, dist_self] using And.intro hr dAz.le
  obtain ⟨s, hs, hdist⟩ := intermediate_value_Icc zero_le_one hcont hrange
  change dist x (γ s) = r at hdist
  have hp := Manifold.riemannianEDist_le_pathELength
    (hγ.mono (Set.Icc_subset_Icc le_rfl hs.2)) hγ0 rfl hs.1
  have htail := Manifold.riemannianEDist_le_pathELength
    (hγ.mono (Set.Icc_subset_Icc hs.1 le_rfl)) rfl hγ1 hs.2
  rw [hed, hdist] at hp
  rw [hed] at htail
  have hsum : ENNReal.ofReal (r + dist (γ s) y) < ENNReal.ofReal (dist x y + ε) := by
    rw [ENNReal.ofReal_add hr dist_nonneg]
    exact (add_le_add hp htail).trans_lt
      ((Manifold.pathELength_add hs.1 hs.2).trans_lt uj)
  have hsum' : r + dist (γ s) y < dist x y + ε :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith [dist_nonneg (x := x) (y := y)])).mp hsum
  apply Metric.mem_thickening_iff.mpr
  refine ⟨γ s, ?_, ?_⟩
  · change dist (γ s) x ≤ r
    rw [dist_comm, hdist]
  · have hy' : dist x y ≤ R := by simpa only [Metric.mem_closedBall, dist_comm] using hy
    rw [dist_comm]
    linarith
theorem fVd (g : RiemannianMetric n M) (hcomplete : mC g) :
    letI : Ja M := btR g
    Jf M := by
  letI : Ja M := btR g
  letI : Qu M := y8W g hcomplete
  letI : Jg M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  exact y8I (gFw g)
theorem bri (g : RiemannianMetric n M)
    (hcomplete : mC g) (p : M) (r : ℝ) : Qv (closure (g.ball p r)) := by
  letI : Ja M := btR g
  letI : Jf M := fVd g hcomplete
  have hball : g.ball p r = Metric.ball p r := by
    have he : g.ball p r = Metric.eball p (ENNReal.ofReal r) := by
      ext y
      change g.edist p y < ENNReal.ofReal r ↔ edist y p < ENNReal.ofReal r
      rw [← ebu g p y, edist_comm]
    exact he.trans Metric.eball_ofReal
  rw [hball]
  exact (isCompact_closedBall p r).of_isClosed_subset isClosed_closure
    Metric.closure_ball_subset_closedBall
end PoincareMT.xT
end
section
open scoped ContDiff Topology
open Set
namespace PoincareMT.xT
variable {E : Type*} [Qi E] [Qr ℝ E]
  [FiniteDimensional ℝ E]
theorem h4V (S : Set (ℝ × E)) (hS : IsOpen S)
    (f : ℝ × E → E) (hf : Qw ℝ ∞ f S) (z0 : ℝ × E) (hz0 : z0 ∈ S) :
    ∃ (beta : (ℝ × E) × ℝ → E) (V : Set (ℝ × E)) (d : ℝ),
      IsOpen V ∧ z0 ∈ V ∧ V ⊆ S ∧ 0 < d ∧
      Qw ℝ ∞ beta (V ×ˢ Set.Ioo (-d) d) ∧
      (∀ z ∈ V, beta (z, 0) = z.2) ∧
      ∀ z ∈ V, ∀ t ∈ Set.Ioo (-d) d,
        (z.1 + t, beta (z, t)) ∈ S ∧
        Qy (fun a ↦ beta (z, a)) (f (z.1 + t, beta (z, t))) t := by
  let A : ℝ × E → ℝ × E := fun z ↦ (1, f z)
  have hA : Qw ℝ ∞ A S := contDiffOn_const.prodMk hf
  obtain ⟨alpha, V, d, hV, hzV, hVS, hd, drG, iFC, iFD⟩ :=
    y7M S hS A hA z0 hz0
  let beta : (ℝ × E) × ℝ → E := fun z ↦ (alpha z).2
  have hzero : (0 : ℝ) ∈ Set.Ioo (-d) d := by constructor <;> linarith
  have htime : ∀ z ∈ V, ∀ t ∈ Set.Ioo (-d) d, (alpha (z, t)).1 = z.1 + t := by
    intro z hz
    have fO : ∀ t ∈ Set.Ioo (-d) d,
        Qy (fun a ↦ (alpha (z, a)).1) 1 t := by
      intro t ht
      exact hasFDerivAt_fst.comp_hasDerivAt t (iFD z hz t ht).2
    have aj7 (t : ℝ) : Qy (fun a : ℝ ↦ z.1 + a) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).const_add z.1
    have aap : Set.EqOn (fun t ↦ (alpha (z, t)).1) (fun t ↦ z.1 + t)
        (Set.Ioo (-d) d) :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht ↦ (fO t ht).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ (aj7 t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (fO t ht).deriv.trans (aj7 t).deriv.symm) hzero
        (by simpa only [add_zero] using congrArg Prod.fst (iFC z hz))
    exact fun t ht ↦ aap ht
  refine ⟨beta, V, d, hV, hzV, hVS, hd, contDiff_snd.comp_contDiffOn drG, ?_, ?_⟩
  · intro z hz
    exact congrArg Prod.snd (iFC z hz)
  · intro z hz t ht
    have hpair : alpha (z, t) = (z.1 + t, beta (z, t)) := by
      apply Prod.ext
      · exact htime z hz t ht
      · rfl
    refine ⟨hpair ▸ (iFD z hz t ht).1, ?_⟩
    have hder : Qy (fun a ↦ beta (z, a)) (f (alpha (z, t))) t :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := E)).comp_hasDerivAt t
        (iFD z hz t ht).2
    rwa [hpair] at hder
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
noncomputable def dCn (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (q : M) :
    Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) q) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) q
  exact fpL (hT.1 q).choose
theorem d82 (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (q : M)
    (v w : Qb (𝓡 n) q) : dCn g T hT q v w = T q ![v, w] := by
  simp only [dCn, iFO]
  exact ((hT.1 q).choose_spec ![v, w]).symm
noncomputable def cKw (g : RiemannianMetric n M) (p q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (g.inner q).bilinearComp (aO4 p q) (aO4 p q)
theorem gLX (g : RiemannianMetric n M) (p q : M)
    (v w : Qb (𝓡 n) p) :
    cKw g p q v w = g.inner q (aO4 p q v) (aO4 p q w) := rfl
theorem iDP (g : RiemannianMetric n M) (p : M) :
    cKw g p p = g.inner p := by
  ext v w
  simp only [gLX, fII, ContinuousLinearMap.id_apply]
noncomputable def d6G (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (p q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (dCn g T hT q).bilinearComp (aO4 p q) (aO4 p q)
theorem guW (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (p q : M)
    (v w : Qb (𝓡 n) p) :
    d6G g T hT p q v w = T q ![aO4 p q v, aO4 p q w] :=
  d82 g T hT q _ _
theorem zcs (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (p : M) :
    d6G g T hT p p = dCn g T hT p := by
  ext v w
  simp only [guW, d82, fII,
    ContinuousLinearMap.id_apply]
theorem iDQ (g : RiemannianMetric n M) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qf (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
      Qb (𝓡 n) p →L[ℝ] ℝ)) ∞ (cKw g p)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  apply gLV.mpr
  intro v w
  have h := g.contMDiff.contMDiffOn.clm_bundle_apply₂
    (eLR p v) (eLR p w)
  intro q hq
  exact (Bundle.contMDiffWithinAt_totalSpace.mp (h q hq)).2
theorem jv4 (g : RiemannianMetric n M)
    (T : r6 n M 2) (hT : vX T) (p : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    Qf (𝓡 n) (𝓘(ℝ, Qb (𝓡 n) p →L[ℝ]
      Qb (𝓡 n) p →L[ℝ] ℝ)) ∞ (d6G g T hT p)
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) p
  apply gLV.mpr
  intro v w
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have h := hT.2 e.baseSet e.open_baseSet
    (fun i q ↦ aO4 p q (![v, w] i)) (fun i ↦ eLR p _)
  have heq : (fun q ↦ d6G g T hT p q v w) =
      (fun q ↦ T q (fun i ↦ aO4 p q (![v, w] i))) := by
    funext q
    rw [guW]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [heq]
  exact h
theorem j1l {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ cKw g p q v w) p X =
      g.inner p (bsW D p X v) w +
        g.inner p v (bsW D p X w) :=
  mhg D p X v w
theorem qhs {g : RiemannianMetric n M}
    (D : aO g) (T : r6 n M 2)
    (hT : vX T) (p : M) (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ d6G g T hT p q v w) p X =
      D.j7 T p ![X, v, w] +
        T p ![bsW D p X v, w] +
        T p ![v, bsW D p X w] := by
  have h := jrb D T p X ![v, w]
  have heq : (fun q ↦ T q (fun i ↦ aO4 p q (![v, w] i))) =
      (fun q ↦ d6G g T hT p q v w) := by
    funext q
    rw [guW]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [heq] at h
  have hzero (a : Qb (𝓡 n) p) : Function.update ![v, w] (0 : Fin 2) a = ![a, w] := by
    funext i
    fin_cases i <;> simp
  have hone (a : Qb (𝓡 n) p) : Function.update ![v, w] (1 : Fin 2) a = ![v, a] := by
    funext i
    fin_cases i <;> simp
  simpa [Fin.sum_univ_two, hzero, hone, add_assoc] using h
end PoincareMT.xT
end
section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ContDiff Convolution Topology NNReal
namespace PoincareMT.abG
variable {E : Type*} [Qi E] [Ji ℝ E]
  [FiniteDimensional ℝ E] [Ql E] [Qq E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
include μ in
theorem y1Z {u : E → ℝ} {x₀ : E} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hu : Qm u (ball x₀ (4 * r)))
    (hc : ConcaveOn ℝ (ball x₀ (4 * r)) (fun x ↦ u x - cT7 K x)) :
    ∃ (f : ℕ → E → ℝ) (ε : ℕ → ℝ) (G : ℝ), 0 ≤ G ∧
      Tendsto ε atTop (𝓝 0) ∧ (∀ j, 0 ≤ ε j) ∧
      (∀ j, Jc ℝ ∞ (f j)) ∧
      (∀ j, ∀ x ∈ ball x₀ r, |f j x - u x| ≤ ε j) ∧
      (∀ j, ∀ x ∈ ball x₀ r, ‖fderiv ℝ (f j) x‖ ≤ G) ∧
      (∀ j, ∀ x ∈ ball x₀ r, ∀ v, fderiv ℝ (fderiv ℝ (f j)) x v v ≤ K * ‖v‖ ^ 2) ∧
      (∀ x ∈ ball x₀ r, ContDiffAt ℝ 2 u x →
        Tendsto (fun j ↦ fderiv ℝ (f j) x) atTop (𝓝 (fderiv ℝ u x)) ∧
        Tendsto (fun j ↦ fderiv ℝ (fderiv ℝ (f j)) x) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ u) x))) := by
  let β := fun x ↦ u x - cT7 K x
  have hq := mjM (E := E) K
  have hq2 := hq.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  obtain ⟨L, g, hg, heq⟩ := y02 hr
    (hu.sub hq.continuous.continuousOn) hc
  let κ : ℕ → ContDiffBump (0 : E) := aE0 r hr
  let b : ℕ → E → ℝ := fun j ↦ (κ j).normed μ ⋆[lsmul ℝ ℝ, μ] g
  let f : ℕ → E → ℝ := fun j x ↦ b j x + cT7 K x
  let ε : ℕ → ℝ := fun j ↦ L * (κ j).rOut
  let G : ℝ := L + K * (‖x₀‖ + r)
  have hk : Tendsto (fun j ↦ (κ j).rOut) atTop (𝓝 0) := y2a r hr
  have hb (j : ℕ) : Jc ℝ ∞ (b j) := y2b (κ j) hg.continuous
  have hb2 (j : ℕ) := (hb j).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hgc : ConcaveOn ℝ (ball x₀ (2 * r)) g :=
    (hc.subset (ball_subset_ball (by linarith)) (convex_ball _ _)).congr heq
  have hbc (j : ℕ) : ConcaveOn ℝ (ball x₀ r) (b j) :=
    y2c (κ j) hg.continuous (y2d r hr j) hgc
  have hbl (j : ℕ) : LipschitzWith L (b j) := f1Q (κ j) hg
  have cQ : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have yJ (j : ℕ) (x : E) (hx : x ∈ ball x₀ r) : |f j x - u x| ≤ ε j := by
    have h := y2e (μ := μ) (κ j) hg x
    have he : g x = u x - cT7 K x := (heq (cQ hx)).symm
    have hid : f j x - u x = b j x - g x := by dsimp only [f]; rw [he]; ring
    simpa only [hid, Real.dist_eq, b, ε] using h
  refine ⟨f, ε, G, by dsimp only [G]; positivity, ?_, ?_, ?_, yJ, ?_, ?_, ?_⟩
  · simpa only [ε, mul_zero] using (tendsto_const_nhds (x := (L : ℝ))).mul hk
  · intro j
    exact mul_nonneg L.coe_nonneg (κ j).rOut_pos.le
  · intro j
    exact (hb j).add hq
  · intro j x hx
    exact y2f (hbl j) ((hb2 j).differentiable two_ne_zero) hK hx
  · intro j x hx v
    exact y2g isOpen_ball (hb2 j) (hbc j) hx K v
  · intro x hx hux
    have he : β =ᶠ[𝓝 x] g := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (cQ hx))
    have hgx : ContDiffAt ℝ 2 g x :=
      (hux.sub hq2.contDiffAt).congr_of_eventuallyEq he.symm
    have hj := y1V (μ := μ) hk hgx
    have hug : u =ᶠ[𝓝 x] fun y ↦ g y + cT7 K y := by
      filter_upwards [he] with y hy
      dsimp only [β] at hy
      linarith
    have hu1 := hug.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_fun_add (hgx.differentiableAt two_ne_zero)
      (hq2.differentiable two_ne_zero x)] at hu1
    have hu2 := (hug.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    rw [qdE hgx hq2.contDiffAt] at hu2
    constructor
    · rw [hu1]
      have hj' := hj.1.add (tendsto_const_nhds (x := fderiv ℝ (cT7 K) x))
      convert hj' using 1
      funext j
      exact fderiv_fun_add ((hb2 j).differentiable two_ne_zero x)
        (hq2.differentiable two_ne_zero x)
    · rw [hu2]
      have hj' := hj.2.add
        (tendsto_const_nhds (x := fderiv ℝ (fderiv ℝ (cT7 K)) x))
      convert hj' using 1
      funext j
      exact qdE (hb2 j).contDiffAt hq2.contDiffAt
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem qdO (q : M) (τ : ℝ)
    (v w : Qb (𝓡 n) q) :
    bGw F T q (extChartAt (𝓡 n) q q, τ) v w =
      (F.metric (T - τ)).inner q v w := by
  have hc := eei (F := F) (T := T) q (q, τ)
    (FiberBundle.mem_baseSet_trivializationAt' q) v w
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
    mfderiv_extChartAt_self] at hc
  simpa only [bGw, extChartAt_to_inv,
    ContinuousLinearMap.id_apply] using! hc
theorem qdz
    (ko : Icc (T - iE) T ⊆ J) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (q : M) (v w : Qb (𝓡 n) q) :
    Qy (fun s ↦ (F.metric (T - s)).inner q v w)
      (2 * (F.connection (T - τ)).e4 q v w) τ := by
  have hi : T - τ ∈ Ioo (T - iE) T := by constructor <;> linarith
  have hJ : J ∈ 𝓝 (T - τ) :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hi)
      (fun _ hs ↦ ko ⟨hs.1.le, hs.2.le⟩)
  have hd := (F.equation (T - τ) (ko ⟨hi.1.le, hi.2.le⟩) q v w).hasDerivAt hJ
  have ht := hd.comp τ ((hasDerivAt_id τ).const_sub T)
  simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using ht
set_option backward.isDefEq.respectTransparency false in
theorem qdA
    (ko : Icc (T - iE) T ⊆ J) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (q : M) (v w : Qb (𝓡 n) q) :
    fderiv ℝ (bGw F T q) (extChartAt (𝓡 n) q q, τ) (0, 1) v w =
      2 * (F.connection (T - τ)).e4 q v w := by
  let v' : Qa ℝ (Fin n) := v
  let w' : Qa ℝ (Fin n) := w
  have hB : Jk ℝ (bGw F T q)
      (extChartAt (𝓡 n) q q, τ) :=
    (f1M (F := F) ko q hτ hmax).differentiableAt (by simp)
  have ht := dGk (X := Qa ℝ (Fin n))
    (Y := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) hB
  have hv := ht.clm_apply (hasDerivAt_const τ v')
  have jU := hv.clm_apply (hasDerivAt_const τ w')
  simp only [map_zero, add_zero] at jU
  have d7 := (qdz ko hτ hmax q v w).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s ↦
      qdO (F := F) (T := T) q s v w))
  exact jU.unique d7
end PoincareMT.abG
end
section
open Bundle ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y1G
    (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J) (p : M) :
    ContinuousWithinAt (cn6 F T p)
      (univ ×ˢ Icc 0 iE) (p, 0) := by
  have hm := F.smooth.continuousOn (T, p) ⟨hT, mem_univ p⟩
  rw [continuousWithinAt_hom_bundle] at hm
  have hc := hm.2
  have hc' : ContinuousWithinAt
      (fun z : ℝ × M ↦ inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
        (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun q ↦ Qb (𝓡 n) q →L[ℝ] ℝ)
        p z.2 p z.2 ((F.metric z.1).inner z.2))
      (J ×ˢ univ) (T - (0 : ℝ), p) := by
    simpa only [sub_zero] using hc
  apply hc'.comp (x := (p, 0))
    ((continuousAt_const.sub continuousAt_snd).prodMk continuousAt_fst).continuousWithinAt
  intro z hz
  refine ⟨ko ?_, mem_univ _⟩
  change T - iE ≤ T - z.2 ∧ T - z.2 ≤ T
  constructor <;> linarith [hz.2.1, hz.2.2]
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem mjK (q₀ : M) (w : M × ℝ)
    (hw : w.1 ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).baseSet) (u v : Qa ℝ (Fin n)) :
    cn6 F T q₀ w u v =
      (F.metric (T - w.2)).inner w.1
        ((trivializationAt (Qa ℝ (Fin n))
          (Qb (𝓡 n)) q₀).symmL ℝ w.1 u)
        ((trivializationAt (Qa ℝ (Fin n))
          (Qb (𝓡 n)) q₀).symmL ℝ w.1 v) := by
  have h := eei (F := F) (T := T) q₀ w hw
    ((trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).symmL ℝ w.1 u)
    ((trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).symmL ℝ w.1 v)
  simpa only [Bundle.Trivialization.continuousLinearMapAt_symmL _ hw] using h
theorem y1g (q₀ : M) (w : M × ℝ)
    (hw : w.1 ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).baseSet) (u v : Qa ℝ (Fin n)) :
    cn6 F T q₀ w u v = cn6 F T q₀ w v u := by
  rw [mjK q₀ w hw,
    mjK q₀ w hw]
  exact (F.metric (T - w.2)).symm w.1 _ _
theorem y1h (q₀ : M) (w : M × ℝ)
    (hw : w.1 ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).baseSet) (u : Qa ℝ (Fin n)) (hu : u ≠ 0) :
    0 < cn6 F T q₀ w u u := by
  rw [mjK q₀ w hw]
  apply (F.metric (T - w.2)).pos w.1 _
  intro hz
  have h := congrArg ((trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n)) q₀).continuousLinearMapAt ℝ w.1) hz
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hw, map_zero] at h
  exact hu h
theorem y1i (q₀ : M) (w : Qa ℝ (Fin n) × ℝ)
    (hw : w.1 ∈ (extChartAt (𝓡 n) q₀).target) (u v : Qa ℝ (Fin n)) :
    bGw F T q₀ w u v = bGw F T q₀ w v u := by
  apply y1g q₀ ((extChartAt (𝓡 n) q₀).symm w.1, w.2)
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt (𝓡 n) q₀).map_target hw
theorem qda (q₀ : M)
    (w : Qa ℝ (Fin n) × ℝ)
    (hw : w.1 ∈ (extChartAt (𝓡 n) q₀).target) :
    (bGw F T q₀ w).IsInvertible := by
  apply f1O
  intro u hu
  apply y1h q₀ ((extChartAt (𝓡 n) q₀).symm w.1, w.2) _ u hu
  simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt (𝓡 n) q₀).map_target hw
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem iE6 (q : M) (v : Qb (𝓡 n) q) {x : M}
    (hx : x ∈ (chartAt (Qa ℝ (Fin n)) q).source) :
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) q).continuousLinearMapAt
      ℝ x (FiberBundle.extend (Qa ℝ (Fin n)) v x) = v := by
  let v' : Qa ℝ (Fin n) := v
  have he := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hx
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at he
  have he' : (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) q).symmL ℝ x v =
      FiberBundle.extend (Qa ℝ (Fin n)) v x := by
    simpa only [f1N q v hx] using!
      congrArg (fun D ↦ D (v : Qa ℝ (Fin n))) he
  rw [← he']
  exact Bundle.Trivialization.continuousLinearMapAt_symmL _ hx v'
set_option backward.isDefEq.respectTransparency false in
theorem y1c (q : M) (τ : ℝ)
    {x : M} (hx : x ∈ (chartAt (Qa ℝ (Fin n)) q).source)
    (v w : Qb (𝓡 n) q) :
    bGw F T q (extChartAt (𝓡 n) q x, τ) v w =
      (F.metric (T - τ)).inner x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)
        (FiberBundle.extend (Qa ℝ (Fin n)) w x) := by
  have hx' : x ∈ (extChartAt (𝓡 n) q).source := by
    simpa only [extChartAt_source] using hx
  dsimp only [bGw]
  rw [(extChartAt (𝓡 n) q).left_inv hx']
  have h := eei (F := F) (T := T) q (x, τ) hx
      (FiberBundle.extend (Qa ℝ (Fin n)) v x)
      (FiberBundle.extend (Qa ℝ (Fin n)) w x)
  simpa only [iE6 q v hx, iE6 q w hx] using h
set_option backward.isDefEq.respectTransparency false in
theorem qdm
    (ko : Icc (T - iE) T ⊆ J) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (q : M) (u v w : Qb (𝓡 n) q) :
    fderiv ℝ (bGw F T q) (extChartAt (𝓡 n) q q, τ) (u, 0) v w =
      mvfderiv (𝓡 n) (fun x ↦ (F.metric (T - τ)).inner x
        (FiberBundle.extend (Qa ℝ (Fin n)) v x)
        (FiberBundle.extend (Qa ℝ (Fin n)) w x)) q u := by
  let m : M → ℝ := fun x ↦ (F.metric (T - τ)).inner x
    (FiberBundle.extend (Qa ℝ (Fin n)) v x)
    (FiberBundle.extend (Qa ℝ (Fin n)) w x)
  let v' : Qa ℝ (Fin n) := v
  let w' : Qa ℝ (Fin n) := w
  have hm : Qk (𝓡 n) (𝓘(ℝ, ℝ)) m q := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - τ)).toRiemannianMetric⟩
    exact (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v).inner_bundle
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) w)
  have heq : m ∘ (extChartAt (𝓡 n) q).symm =ᶠ[𝓝 (extChartAt (𝓡 n) q q)]
      (fun y ↦ bGw F T q (y, τ) v w) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 n) q] with y hy
    have hx : (extChartAt (𝓡 n) q).symm y ∈
        (chartAt (Qa ℝ (Fin n)) q).source := by
      simpa only [extChartAt_source] using (extChartAt (𝓡 n) q).map_target hy
    have h := y1c (F := F) (T := T) q τ hx v w
    rw [(extChartAt (𝓡 n) q).right_inv hy] at h
    exact h.symm
  have hB := (f1M (F := F) ko q hτ hmax).differentiableAt
    (by simp)
  have aZA := (hB.hasFDerivAt.clm_apply
    (hasFDerivAt_const v' (extChartAt (𝓡 n) q q, τ))).clm_apply
      (hasFDerivAt_const w' (extChartAt (𝓡 n) q q, τ))
  simp only [ContinuousLinearMap.comp_zero, zero_add] at aZA
  have hs := gMv aZA.differentiableAt u
  rw [aZA.fderiv] at hs
  simp only [ContinuousLinearMap.flip_apply] at hs
  rw [← heq.fderiv_eq, qdn q hm u] at hs
  exact hs
end PoincareMT.abG
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem zc4
    (g : RiemannianMetric n M) {F : ℝ → M → M} {t : ℝ} {x : M}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => F p.1 p.2) (t, x)) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun y : M => Qb (𝓡 n) y →L[ℝ]
          Qb (𝓡 n) y →L[ℝ] ℝ)
        p.2 (Poincare.Gluing.bZ0 g (F p.1) p.2)) (t, x) := by
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_snd, ?_⟩
  let E := Qa ℝ (Fin n)
  let sT := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let tT := trivializationAt E (Qb (𝓡 n) : M → Type _) (F t x)
  have hx : x ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qb (𝓡 n)) x
  have hFx : F t x ∈ tT.baseSet :=
    mem_baseSet_trivializationAt E (Qb (𝓡 n)) (F t x)
  let D : ℝ × M → E →L[ℝ] E :=
    inTangentCoordinates (𝓡 n) (𝓡 n) Prod.snd (fun p => F p.1 p.2)
      (fun p => mfderiv (𝓡 n) (𝓡 n) (F p.1) p.2) (t, x)
  have cYD : Qh (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E) ∞ D (t, x) := by
    have hh : Qh ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) (𝓡 n) ∞
        (fun p : (ℝ × M) × M => F p.1.1 p.2) ((t, x), x) :=
      hF.comp ((t, x), x)
        ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
    exact hh.mfderiv (fun p : ℝ × M => F p.1) Prod.snd contMDiffAt_snd (by simp)
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    ContinuousLinearMap.inCoordinates E (Qb (𝓡 n)) (E →L[ℝ] ℝ)
      (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      (F t x) y (F t x) y (g.inner y)
  have aHj : Qh (𝓡 n) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B (F t x) :=
    ((contMDiffAt_hom_bundle _).mp (g.contMDiff (F t x))).2
  have hcomp := (ContMDiffAt.clm_precomp (F₃ := ℝ) cYD).clm_comp
    ((aHj.comp (t, x) hF).clm_comp cYD)
  apply hcomp.congr_of_eventuallyEq
  have hUs : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.2 ∈ sT.baseSet :=
    continuousAt_snd (sT.open_baseSet.mem_nhds hx)
  have hUt : ∀ᶠ p : ℝ × M in 𝓝 (t, x), F p.1 p.2 ∈ tT.baseSet :=
    hF.continuousAt (tT.open_baseSet.mem_nhds hFx)
  filter_upwards [hUs, hUt] with p hp hFp
  refine ContinuousLinearMap.ext fun a => ContinuousLinearMap.ext fun b => ?_
  have hkey (u : E) : tT.symm (F p.1 p.2) (D p u) =
      mfderiv (𝓡 n) (𝓡 n) (F p.1) p.2 (sT.symm p.2 u) := by
    have hDu : D p u = tT.continuousLinearEquivAt ℝ (F p.1 p.2) hFp
        (mfderiv (𝓡 n) (𝓡 n) (F p.1) p.2
          ((sT.continuousLinearEquivAt ℝ p.2 hp).symm u)) := by
      dsimp only [D, inTangentCoordinates]
      rw [ContinuousLinearMap.inCoordinates_eq hp hFp]
      rfl
    have d32 : (tT.symm (F p.1 p.2) : E → Qb (𝓡 n) (F p.1 p.2)) =
        ⇑(tT.continuousLinearEquivAt ℝ (F p.1 p.2) hFp).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq tT hFp]
      funext y
      exact (tT.symmL_apply hFp y).symm
    have d33 : (sT.symm p.2 : E → Qb (𝓡 n) p.2) =
        ⇑(sT.continuousLinearEquivAt ℝ p.2 hp).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq sT hp]
      funext y
      exact (sT.symmL_apply hp y).symm
    rw [hDu, d32, ContinuousLinearEquiv.symm_apply_apply, d33]
  symm
  change B (F p.1 p.2) (D p a) (D p b) = _
  dsimp only [B]
  have htriv : trivializationAt ℝ (Bundle.Trivial M ℝ) (F t x) =
      Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
  have zc5 : trivializationAt ℝ (Bundle.Trivial M ℝ) x =
      Bundle.Trivial.trivialization M ℝ := Bundle.Trivial.eq_trivialization M ℝ _
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hFp hFp (by simp)]
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial M ℝ) hp hp (by simp)]
  simp only [htriv, zc5, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, Poincare.Gluing.bZ0]
  change g.inner (F p.1 p.2) (tT.symm (F p.1 p.2) (D p a))
    (tT.symm (F p.1 p.2) (D p b)) = g.inner (F p.1 p.2)
      (mfderiv (𝓡 n) (𝓡 n) (F p.1) p.2 (sT.symm p.2 a))
      (mfderiv (𝓡 n) (𝓡 n) (F p.1) p.2 (sT.symm p.2 b))
  rw [hkey, hkey]
theorem zc0
    (g : RiemannianMetric n M) {F : ℝ → M → M} {a : ℝ × M → ℝ}
    {t : ℝ} {x : M}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => F p.1 p.2) (t, x))
    (ha : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ a (t, x)) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun y : M => Qb (𝓡 n) y →L[ℝ]
          Qb (𝓡 n) y →L[ℝ] ℝ)
        p.2 (a p • Poincare.Gluing.bZ0 g (F p.1) p.2)) (t, x) := by
  have hs := zc4 g hF
  rw [Bundle.contMDiffAt_totalSpace] at hs ⊢
  refine ⟨hs.1, ?_⟩
  let E := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ
  let : Qi E := inferInstanceAs
    (Qi
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))
  let : Qr ℝ E := inferInstanceAs
    (Qr ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ))
  let V := fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y →L[ℝ] ℝ
  let (y : M) : ContinuousAdd (Qb (𝓡 n) y →L[ℝ] ℝ) :=
    inferInstanceAs (ContinuousAdd (Qa ℝ (Fin n) →L[ℝ] ℝ))
  let : VectorBundle ℝ E V := inferInstanceAs
    (VectorBundle ℝ
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y →L[ℝ] ℝ))
  let e := trivializationAt E V x
  let : e.IsLinear ℝ := trivialization_linear ℝ (F := E) (E := V) e
  have he : ∀ᶠ p : ℝ × M in 𝓝 (t, x), p.2 ∈ e.baseSet :=
    continuousAt_snd (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E V x))
  apply (ha.smul hs.2).congr_of_eventuallyEq
  filter_upwards [he] with p hp
  exact (e.linear ℝ hp).map_smul (a p) (Poincare.Gluing.bZ0 g (F p.1) p.2)
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qc M] [T3Space M]
  [Ql M] [Qq M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem mmK (g h : RiemannianMetric 2 M)
    {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : M, ∀ v : Qb (𝓡 2) x,
      h.inner x v v ≤ c * g.inner x v v) :
    h.e6.real univ ≤ c * g.e6.real univ := by
  have hnorm (x : M) (v : Qb (𝓡 2) x) :
      h.cV x v ≤ Real.sqrt c * g.cV x v := by
    change Real.sqrt (h.inner x v v) ≤ Real.sqrt c * Real.sqrt (g.inner x v v)
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (hbound x v)
  have hvol := g.g6Y h
    (f := id) (U := univ) (s := univ) isOpen_univ isCompact_univ (Subset.refl _)
    contMDiff_id.contMDiffOn (Real.sqrt_pos.mpr hc) (by
      intro x _ v
      simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using hnorm x v)
  simp only [image_id, ← ENNReal.ofReal_pow (Real.sqrt_nonneg c), Real.sq_sqrt hc.le] at hvol
  have hfinite : ENNReal.ofReal c * g.e6 univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.cy3 isCompact_univ).ne
  have hreal := ENNReal.toReal_mono hfinite hvol
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] using hreal
theorem zff (g h : RiemannianMetric 2 M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (yJ : ∀ x : M, ∀ v : Qb (𝓡 2) x,
      |h.inner x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    (1 - ε) * g.e6.real univ ≤ h.e6.real univ ∧
      h.e6.real univ ≤ (1 + ε) * g.e6.real univ := by
  have j4 : h.e6.real univ ≤ (1 + ε) * g.e6.real univ := by
    apply g.mmK h (by linarith)
    intro x v
    have he := (le_abs_self (h.inner x v v - g.inner x v v)).trans (yJ x v)
    linarith
  have jG : g.e6.real univ ≤ (1 - ε)⁻¹ * h.e6.real univ := by
    apply h.mmK g (inv_pos.mpr (sub_pos.mpr hε1))
    intro x v
    have he := (neg_le_abs (h.inner x v v - g.inner x v v)).trans (yJ x v)
    rw [mul_comm ((1 - ε)⁻¹)]
    apply (le_mul_inv_iff₀ (sub_pos.mpr hε1)).mpr
    linarith
  refine ⟨?_, j4⟩
  have hh := mul_le_mul_of_nonneg_left jG (sub_pos.mpr hε1).le
  simpa only [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hε1).ne', one_mul] using hh
theorem zfg
    {ι : Type*} {l : Filter ι} (aa1 : ι → RiemannianMetric 2 M) (g : RiemannianMetric 2 M)
    (d7 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
      ∀ x : M, ∀ v : Qb (𝓡 2) x,
        |(aa1 i).inner x v v - g.inner x v v| ≤ ε * g.inner x v v) :
    Tendsto (fun i => (aa1 i).e6.real univ) l (𝓝 (g.e6.real univ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let A := g.e6.real univ
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  let δ := min (1 / 2) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδA : δ * A < ε := by
    have hh : δ * (A + 1) ≤ ε :=
      (le_div_iff₀ (by linarith : 0 < A + 1)).mp (min_le_right _ _)
    nlinarith
  filter_upwards [d7 δ hδ] with i hi
  obtain ⟨jG, j4⟩ := g.zff (aa1 i) hδ hδ1 hi
  have aeW : |(aa1 i).e6.real univ - A| ≤ δ * A := by
    apply abs_le.mpr
    constructor <;> dsimp only [A] at * <;> nlinarith
  rw [Real.dist_eq]
  exact aeW.trans_lt hδA
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Manifold.ahV
namespace Poincare.Manifold
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 (n + 1)) ∞ M] [Qe (𝓡 n) ∞ N]
  {f : M → ℝ} (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
  (c : ℝ)
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem qiM
    (F : N → akZ f U c)
    (hF : Qj (𝓡 n) (𝓡 (n + 1)) ∞ (aai f U c ∘ F))
    (hinj : ∀ x, Injective
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c ∘ F) x)) :
    letI := ahu hf U hreg n c
    Jh (𝓡 n) (𝓡 n) ∞ F := by
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  have hFs : Qj (𝓡 n) (𝓡 n) ∞ F := fun x =>
    (cxU hf n c U hreg F x).mpr (hF x)
  apply Poincare.cd8 hFs
  intro x
  have hcomp := mfderiv_comp x
    ((aTb hf U hreg n c (F x)).mdifferentiableAt (by simp))
    ((hFs x).mdifferentiableAt (by simp))
  have hFi : Injective (mfderiv (𝓡 n) (𝓡 n) F x) := by
    apply Function.Injective.of_comp
      (f := mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) (F x))
    change Injective ((mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) (F x)).comp
      (mfderiv (𝓡 n) (𝓡 n) F x))
    rw [← hcomp]
    exact hinj x
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) F x
  exact ⟨hFi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hFi⟩
end Poincare.Manifold
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.Proofs.je
open nD
private theorem xvZ {theta : ℝ} (lX : 0 < theta) (T S : ℝ) :
    T ^ 2 ≤ (1 + theta) * S ^ 2 + (1 + theta⁻¹) * (T - S) ^ 2 := by
  have hid : theta * ((1 + theta) * S ^ 2 + (1 + theta⁻¹) * (T - S) ^ 2 - T ^ 2) =
      (theta * S - (T - S)) ^ 2 := by
    field_simp
    ring
  have hnonneg := sq_nonneg (theta * S - (T - S))
  rw [← hid] at hnonneg
  have h := nonneg_of_mul_nonneg_right hnonneg lX
  linarith
theorem xv0
    {iota kappa : Type*} [Fintype iota] [Fintype kappa]
    [DecidableEq iota] [DecidableEq kappa]
    (d : kappa → ℝ) (hd : ∀ i, 0 ≤ d i)
    (T S : (iota → kappa) → ℝ) {theta : ℝ} (lX : 0 < theta) :
    (∑ a : iota → kappa, ∑ b : iota → kappa,
      (∏ i, Matrix.diagonal d (a i) (b i)) * T a * T b) ≤
      (1 + theta) * (∑ a : iota → kappa, ∑ b : iota → kappa,
        (∏ i, Matrix.diagonal d (a i) (b i)) * S a * S b) +
      (1 + theta⁻¹) * (∑ a : iota → kappa, ∑ b : iota → kappa,
        (∏ i, Matrix.diagonal d (a i) (b i)) * (T a - S a) * (T b - S b)) := by
  simp only [flK, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, d (a i) := Finset.prod_nonneg fun i _ => hd (a i)
  have h := mul_le_mul_of_nonneg_left (xvZ lX (T a) (S a)) hw
  nlinarith
theorem lXD
    {u : ℝ} (hu : u < 1) (q : aZ) (z : ℝ) {r : ℕ}
    (T S : (Fin r → Fin 3) → ℝ) {theta : ℝ} (lX : 0 < theta) :
    akP u (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, z) T ≤
      (1 + theta) * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, z) S +
      (1 + theta⁻¹) * akP u
        (chartAt (Qa ℝ (Fin 2)) q)
        (chartAt (Qa ℝ (Fin 2)) q q, z) (fun a => T a - S a) := by
  unfold akP
  rw [ebr hu.ne q z]
  apply xv0 _ _ T S lX
  intro i
  fin_cases i
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · exact inv_nonneg.mpr (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.le))
  · norm_num
theorem jSZ
    {u : ℝ} (hu : u ≤ 0) (B D : abl) (m : ℕ)
    (z : e8) {theta eta : ℝ} (lX : 0 < theta)
    (nQ : ∀ k ≤ m, ∀ a : Fin (2 + k) → Fin 3,
      |abt u (chartAt (Qa ℝ (Fin 2)) z.1) B k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
        abt u (chartAt (Qa ℝ (Fin 2)) z.1) D k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ eta) :
    ah1 u B m z ≤
      (1 + theta) * ah1 u D m z +
      (1 + theta⁻¹) * (∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2) * eta ^ 2 := by
  let error (k : ℕ) := akP u
    (chartAt (Qa ℝ (Fin 2)) z.1)
    (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
    (fun a =>
      abt u (chartAt (Qa ℝ (Fin 2)) z.1) B k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
        abt u (chartAt (Qa ℝ (Fin 2)) z.1) D k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a)
  have fO : ah1 u B m z ≤
      (1 + theta) * ah1 u D m z +
        (1 + theta⁻¹) * ∑ k ∈ Finset.range (m + 1), error k := by
    unfold ah1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ =>
      lXD (hu.trans_lt zero_lt_one) _ _ _ _ lX
  have hsum : (∑ k ∈ Finset.range (m + 1), error k) ≤
      (∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2) * eta ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    simpa only [one_pow, mul_one] using lNo
      (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (fun a =>
        abt u (chartAt (Qa ℝ (Fin 2)) z.1) B k
            (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
          abt u (chartAt (Qa ℝ (Fin 2)) z.1) D k
            (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a)
      (M := 1) zero_le_one (psP hu z.1 z.2)
      (nQ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  apply fO.trans
  simpa only [mul_assoc] using add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 + theta⁻¹))
theorem pHD
    {epsilon : ℝ} (_hepsilon : 0 < epsilon) (D : abl)
    (hD : acF epsilon 0 D) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ B : abl,
      akJ epsilon B →
      (∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ k ≤ Nat.floor epsilon⁻¹, ∀ a : Fin (2 + k) → Fin 3,
          |abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
              (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a -
            abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) D k
              (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ eta) →
      acF epsilon 0 B := by
  obtain ⟨_, b, hb, hbound⟩ := hD
  let theta := (epsilon ^ 2 - b) / (2 * (|b| + 1))
  have lX : 0 < theta := div_pos (sub_pos.mpr hb) (by positivity)
  have fXw : theta * (|b| + 1) = (epsilon ^ 2 - b) / 2 := by
    dsimp only [theta]
    field_simp
  have abK : theta * b ≤ (epsilon ^ 2 - b) / 2 := by
    calc
      _ ≤ theta * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) lX.le
      _ ≤ theta * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) lX.le
      _ = _ := fXw
  have hbase : (1 + theta) * b < epsilon ^ 2 := by nlinarith
  let W : ℝ := ∑ k ∈ Finset.range (Nat.floor epsilon⁻¹ + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let A := (1 + theta⁻¹) * W
  have hA : 0 ≤ A := mul_nonneg (by positivity) hW
  let gamma := epsilon ^ 2 - (1 + theta) * b
  have kN : 0 < gamma := sub_pos.mpr hbase
  let eta := min 1 (gamma / (2 * (A + 1)))
  have jh : 0 < eta := lt_min zero_lt_one (div_pos kN (by positivity))
  have a0o : eta ≤ 1 := min_le_left _ _
  have cQ : (A + 1) * eta ≤ gamma / 2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp
      (min_le_right (1 : ℝ) (gamma / (2 * (A + 1))))
    change eta * (2 * (A + 1)) ≤ gamma at h
    nlinarith
  have ivV : eta ^ 2 ≤ eta := by nlinarith
  have lXE : A * eta ^ 2 ≤ gamma / 2 := by
    calc
      _ ≤ A * eta := mul_le_mul_of_nonneg_left ivV hA
      _ ≤ (A + 1) * eta := mul_le_mul_of_nonneg_right (by linarith) jh.le
      _ ≤ _ := cQ
  refine ⟨eta, jh, ?_⟩
  intro B hs nQ
  refine ⟨hs, (1 + theta) * b + A * eta ^ 2, ?_, ?_⟩
  · dsimp only [gamma] at lXE
    nlinarith
  · intro z hz
    apply (jSZ (by norm_num : (0 : ℝ) ≤ 0)
      B D (Nat.floor epsilon⁻¹) z lX (nQ z hz)).trans
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)) le_rfl
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
universe u v w
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem xrf
    {ι : Type u} {X : Type v} [Qc X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T3Space X]
    (c : ι → PartialDiffeomorph (𝓡 3) (𝓡 3) X E ∞)
    (hcover : ∀ x : X, ∃ i, x ∈ (c i).source)
    (M : ℕ → Type w) [∀ k, Ja (M k)]
    (point : ∀ k, M k) (f : ∀ k, X → M k) (e : ∀ k, ι → E → M k)
    (b : ι → ℝ)
    (hbase : ∀ k i z, z ∈ (c i).target → dist (point k) (e k i z) ≤ b i)
    (akM : ∀ i K, Qv K → K ⊆ (c i).target →
      Je (fun k z => dist (f k ((c i).symm z)) (e k i z))
        (fun _ => 0) atTop K)
    {C : Set X} (hC : Qv C) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ k in atTop, MapsTo (f k) C (Metric.ball (point k) R) := by
  classical
  rcases C.eq_empty_or_nonempty with h7x | aYC
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro k
    simp only [h7x, mapsTo_empty]
  obtain ⟨s, _hs, index, K, hK, htarget, hfinite⟩ :=
    iu8 c hC aYC
      (fun x _ => hcover x)
  let R : ℝ := 2 + ∑ j : s, max (b (index j)) 0
  have hsum : 0 ≤ ∑ j : s, max (b (index j)) 0 :=
    Finset.sum_nonneg (fun j _ => le_max_right _ _)
  have htail : ∀ᶠ k in atTop, ∀ j : s, ∀ z ∈ K j,
      dist (f k ((c (index j)).symm z)) (e k (index j) z) < 1 := by
    apply Filter.eventually_all.mpr
    intro j
    have ht := (Metric.tendstoUniformlyOn_iff.mp
      (akM (index j) (K j) (hK j) (htarget j))) 1 zero_lt_one
    filter_upwards [ht] with k hk
    intro z hz
    simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] using hk z hz
  refine ⟨R, by dsimp only [R]; linarith, ?_⟩
  filter_upwards [htail] with k hk
  intro x hx
  obtain ⟨j, hsource, jU⟩ := hfinite x hx
  have yJ := hk j (c (index j) x) jU
  have yQ : (c (index j)).symm (c (index j) x) = x :=
    (c (index j)).left_inv hsource
  change dist (f k ((c (index j)).symm (c (index j) x)))
    (e k (index j) (c (index j) x)) < 1 at yJ
  rw [yQ] at yJ
  have hb := hbase k (index j) (c (index j) x) (htarget j jU)
  have hentry : b (index j) ≤ ∑ i : s, max (b (index i)) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum
      (fun i _ => le_max_right (b (index i)) 0) (Finset.mem_univ j))
  have adp := dist_triangle (point k) (e k (index j) (c (index j) x)) (f k x)
  rw [dist_comm (e k (index j) (c (index j) x)) (f k x)] at adp
  rw [Metric.mem_ball, dist_comm]
  dsimp only [R]
  linarith
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : ℕ → Type u} {rho : ℕ → ℝ} {N : ℕ → ℕ}
noncomputable def btV (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (k j : ℕ) (i : Fin (N j + 1)) : aYc (rho j) → M k :=
  if hjk : j ≤ k then e k j hjk i
  else e k 0 (Nat.zero_le k) 0 ∘ dqz (jD 0) (jD j)
theorem ech (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    {k j : ℕ} (hjk : j ≤ k) (i : Fin (N j + 1)) :
    btV jD e k j i = e k j hjk i := by
  simp only [btV, dif_pos hjk]
variable [∀ k, Ja (M k)] [∀ k, Qd E (M k)]
theorem jTh (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (hopen : ∀ k j hjk i, Topology.IsOpenEmbedding (e k j hjk i))
    (hsmooth : ∀ k j hjk i, Jh (𝓡 3) (𝓡 3) ∞ (e k j hjk i)) :
    ∀ k j i, Topology.IsOpenEmbedding (btV jD e k j i) ∧
      Jh (𝓡 3) (𝓡 3) ∞ (btV jD e k j i) := by
  intro k j i
  by_cases hjk : j ≤ k
  · rw [ech jD e hjk i]
    exact ⟨hopen k j hjk i, hsmooth k j hjk i⟩
  · rw [btV, dif_neg hjk]
    obtain ⟨ho, hs⟩ := xsG (jD 0) (jD j)
    refine ⟨(hopen k 0 (Nat.zero_le k) 0).comp ho, ?_⟩
    intro x
    exact (hs x).comp (𝓡 3) (M k)
      (hsmooth k 0 (Nat.zero_le k) 0 (dqz (jD 0) (jD j) x))
omit [∀ k, Qd E (M k)] in
theorem lWz (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (hdist : ∀ k j hjk i x y,
      (1 / 2 : ℝ) * dist x y ≤ dist (e k j hjk i x) (e k j hjk i y) ∧
        dist (e k j hjk i x) (e k j hjk i y) ≤ (3 / 2 : ℝ) * dist x y) :
    (∀ j, 0 < cCl (rho 0) (rho j) / 2) ∧
      ∀ k j i x y,
        (cCl (rho 0) (rho j) / 2) * dist x y ≤
            dist (btV jD e k j i x)
              (btV jD e k j i y) ∧
          dist (btV jD e k j i x)
              (btV jD e k j i y) ≤ (3 / 2 : ℝ) * dist x y := by
  refine ⟨fun j => half_pos (ivq (jD 0) (jD j)).1,
    ?_⟩
  intro k j i x y
  have aaY := (ivq (jD 0) (jD j)).2.1
  by_cases hjk : j ≤ k
  · rw [ech jD e hjk i]
    obtain ⟨hl, hu⟩ := hdist k j hjk i x y
    refine ⟨?_, hu⟩
    apply le_trans _ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [aaY]) dist_nonneg
  · simp only [btV, dif_neg hjk, Function.comp_apply]
    obtain ⟨hl, hu⟩ := hdist k 0 (Nat.zero_le k) 0
      (dqz (jD 0) (jD j) x)
      (dqz (jD 0) (jD j) y)
    rw [xsF] at hl hu
    refine ⟨by nlinarith only [hl], hu.trans ?_⟩
    have jg := mul_le_mul_of_nonneg_right aaY (dist_nonneg (x := x) (y := y))
    nlinarith only [jg]
omit [∀ k, Qd E (M k)] in
theorem pFZ (jD : ∀ j, 0 < rho j)
    (e : ∀ k j, j ≤ k → Fin (N j + 1) → aYc (rho j) → M k)
    (p : ∀ k, M k) (B : ℕ → ℝ)
    (hzero : ∀ k, e k 0 (Nat.zero_le k) 0 (bDq (jD 0)) = p k)
    (j4 : ∀ k j hjk i x y,
      dist (e k j hjk i x) (e k j hjk i y) ≤ (3 / 2 : ℝ) * dist x y)
    (hbase : ∀ k j hjk i x, dist (p k) (e k j hjk i x) ≤ B j) :
    (∀ k j i x, dist (p k) (btV jD e k j i x) ≤
      max (B j) (rho 0 / 2)) ∧
      ∀ k j i x j' i' y,
        dist (btV jD e k j i x)
            (btV jD e k j' i' y) ≤
          max (B j) (rho 0 / 2) + max (B j') (rho 0 / 2) := by
  have hbound (k j : ℕ) (i : Fin (N j + 1)) (x : aYc (rho j)) :
      dist (p k) (btV jD e k j i x) ≤ max (B j) (rho 0 / 2) := by
    by_cases hjk : j ≤ k
    · rw [ech jD e hjk i]
      exact (hbase k j hjk i x).trans (le_max_left _ _)
    · simp only [btV, dif_neg hjk, Function.comp_apply]
      have hu := j4 k 0 (Nat.zero_le k) 0 (bDq (jD 0))
        (dqz (jD 0) (jD j) x)
      rw [hzero k] at hu
      have hd : dist (bDq (jD 0))
          (dqz (jD 0) (jD j) x) =
            ‖(dqz (jD 0) (jD j) x : E)‖ := by
        change dist (0 : E) _ = _
        exact dist_zero_left _
      rw [hd] at hu
      have hn := xsE (jD 0) (jD j) x
      have cQ : dist (p k)
          (e k 0 (Nat.zero_le k) 0 (dqz (jD 0) (jD j) x)) ≤
          rho 0 / 2 := by nlinarith only [hu, hn, jD 0]
      exact cQ.trans (le_max_right _ _)
  refine ⟨hbound, ?_⟩
  intro k j i x j' i' y
  calc
    _ ≤ dist (btV jD e k j i x) (p k) +
        dist (p k) (btV jD e k j' i' y) := dist_triangle _ _ _
    _ = dist (p k) (btV jD e k j i x) +
        dist (p k) (btV jD e k j' i' y) := by rw [dist_comm]
    _ ≤ _ := add_le_add (hbound k j i x) (hbound k j' i' y)
end PoincareMT.je
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.c0H
variable {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {J : Set ℝ}
def bPD (b : c0H S g J)
    (p : b.interval × b.carrier.carrier) : Σ t, (S t).carrier :=
  ⟨p.1.val, b.forward p.1.val p.1.property p.2⟩
theorem ybn (b : c0H S g J) :
    Function.Injective b.bPD := by
  rintro ⟨⟨t, ht⟩, x⟩ ⟨⟨s, hs⟩, y⟩ h
  have hts : t = s := congrArg Sigma.fst h
  subst s
  have hxy : b.forward t ht x = b.forward t hs y := eq_of_heq (Sigma.mk.inj h).2
  have : x = y := (b.az5 t ht).injective hxy
  subst y
  rfl
end PoincareMT.c0H
namespace PoincareMT.alE.fZH
variable {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {J : Set ℝ}
  {ι : Type v} (B : ι → c0H S g J)
@[instance_reducible] def topology : TopologicalSpace (Σ t, (S t).carrier) :=
  ⨆ b, TopologicalSpace.coinduced (B b).bPD inferInstance
theorem isOpen_iff (U : Set (Σ t, (S t).carrier)) :
    @IsOpen _ (topology B) U ↔ ∀ b, IsOpen ((B b).bPD ⁻¹' U) := by
  exact isOpen_iSup_iff
theorem pVN (b : ι) :
    @Continuous _ _ inferInstance (topology B) (B b).bPD :=
  continuous_iSup_rng continuous_coinduced_rng
theorem cf8 :
    @Continuous _ ℝ (topology B) inferInstance Sigma.fst := by
  rw [topology, continuous_iSup_dom]
  intro b
  rw [continuous_coinduced_dom]
  exact continuous_subtype_val.comp continuous_fst
variable (compat : ∀ b c t ht hc x y,
  (B b).forward t ht x = (B c).forward t hc y →
  ∀ s hs hs', (B b).forward s hs x = (B c).forward s hs' y)
include compat
theorem ybo (b c : ι) (U : Set ((B b).interval × (B b).carrier.carrier))
    (hU : IsOpen U) : IsOpen ((B c).bPD ⁻¹' ((B b).bPD '' U)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨t, htc⟩, x⟩ ⟨⟨⟨s, hsb⟩, y⟩, hy, he⟩
  have hst : s = t := congrArg Sigma.fst he
  subst s
  have hxy : (B b).forward t hsb y = (B c).forward t htc x :=
    eq_of_heq (Sigma.mk.inj he).2
  obtain ⟨A, V, hA, htA, hV, hyV, hAV⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hy)
  obtain ⟨A₀, hA₀, aH8⟩ := isOpen_induced_iff.mp hA
  obtain ⟨I, hI, hIb⟩ := (B b).bi9
  let C : Set (B c).interval := Subtype.val ⁻¹' (I ∩ A₀)
  let D : Set (B c).carrier.carrier :=
    (B c).forward t htc ⁻¹' ((B b).forward t hsb '' V)
  have hC : IsOpen C := (hI.inter hA₀).preimage continuous_subtype_val
  have hD : IsOpen D := ((B b).az5 t hsb).isOpenMap V hV |>.preimage
    ((B c).az5 t htc).continuous
  have htC : (⟨t, htc⟩ : (B c).interval) ∈ C := by
    refine ⟨?_, ?_⟩
    · exact (hIb ▸ hsb).2
    · have : (⟨t, hsb⟩ : (B b).interval) ∈ Subtype.val ⁻¹' A₀ := aH8 ▸ htA
      exact this
  have hxD : x ∈ D := ⟨y, hyV, hxy⟩
  apply Filter.mem_of_superset ((hC.prod hD).mem_nhds ⟨htC, hxD⟩)
  rintro ⟨⟨s, hsc⟩, z⟩ ⟨hsC, zD⟩
  obtain ⟨w, hwV, hwz⟩ := zD
  have hsJ : s ∈ J := (B c).bi9.choose_spec.2 ▸ hsc |>.1
  have gHd : s ∈ (B b).interval := hIb ▸ (show s ∈ J ∩ I from ⟨hsJ, hsC.1⟩)
  refine ⟨(⟨s, gHd⟩, w), hAV ⟨?_, hwV⟩, ?_⟩
  · rw [← aH8]
    exact hsC.2
  · exact Sigma.ext rfl (heq_of_eq (compat b c t hsb htc w z hwz s gHd hsc))
theorem gJJ (b : ι) :
    @IsOpenEmbedding _ _ inferInstance (topology B) (B b).bPD := by
  let := topology B
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (pVN B b)
    (B b).ybn
  intro U hU
  exact (isOpen_iff B _).mpr fun c => ybo B compat b c U hU
variable (covers : ∀ t (x : (S t).carrier),
  ∃ b, ∃ ht : t ∈ (B b).interval, ∃ y, (B b).forward t ht y = x)
include covers
theorem t2Space : @T2Space (Σ t, (S t).carrier) (topology B) := by
  let := topology B
  constructor
  rintro ⟨t, x⟩ ⟨s, y⟩ hne
  by_cases hts : t = s
  · subst s
    have hxy : x ≠ y := fun h => hne (by cases h; rfl)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    obtain ⟨b, htb, z, rfl⟩ := covers t x
    obtain ⟨c, htc, w, rfl⟩ := covers t y
    let A := (B b).forward t htb ⁻¹' U
    let C := (B c).forward t htc ⁻¹' V
    refine ⟨(B b).bPD '' (univ ×ˢ A), (B c).bPD '' (univ ×ˢ C),
      (gJJ B compat b).isOpenMap _
        (isOpen_univ.prod (hU.preimage ((B b).az5 t htb).continuous)),
      (gJJ B compat c).isOpenMap _
        (isOpen_univ.prod (hV.preimage ((B c).az5 t htc).continuous)),
      ⟨(⟨t, htb⟩, z), ⟨mem_univ _, hxU⟩, rfl⟩,
      ⟨(⟨t, htc⟩, w), ⟨mem_univ _, hyV⟩, rfl⟩, ?_⟩
    apply disjoint_left.mpr
    rintro p ⟨⟨⟨r, hrb⟩, z'⟩, ⟨_, hz'⟩, hbp⟩
      ⟨⟨⟨q, hqc⟩, w'⟩, ⟨_, hw'⟩, hcp⟩
    have he := hbp.trans hcp.symm
    have hrq : r = q := congrArg Sigma.fst he
    subst q
    have he' : (B b).forward r hrb z' = (B c).forward r hqc w' :=
      eq_of_heq (Sigma.mk.inj he).2
    have ht' := compat b c r hrb hqc z' w' he' t htb htc
    exact disjoint_left.mp hUV hz' (ht' ▸ hw')
  · obtain ⟨U, V, hU, hV, htU, hsV, hUV⟩ := t2_separation hts
    exact ⟨Sigma.fst ⁻¹' U, Sigma.fst ⁻¹' V,
      hU.preimage (cf8 B), hV.preimage (cf8 B),
      htU, hsV, hUV.preimage _⟩
omit compat in
theorem ybq (t : ℝ) :
    @Continuous _ _ inferInstance (topology B) (@Sigma.mk ℝ (fun s => (S s).carrier) t) := by
  let := topology B
  apply continuous_def.mpr
  intro V hV
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨b, htb, y, rfl⟩ := covers t x
  let f : (B b).carrier.carrier → Σ s, (S s).carrier :=
    fun z => (B b).bPD (⟨t, htb⟩, z)
  have hf : Qn f := (pVN B b).comp
    (continuous_const.prodMk continuous_id)
  have hU : IsOpen (f ⁻¹' V) := hV.preimage hf
  apply Filter.mem_of_superset
    (((B b).az5 t htb).isOpenMap _ hU |>.mem_nhds ⟨y, hx, rfl⟩)
  rintro z ⟨w, hw, rfl⟩
  exact hw
theorem ybr (t : ℝ) (U : Set (S t).carrier) (hU : IsOpen U) :
    ∃ V, @IsOpen _ (topology B) V ∧ Sigma.mk t ⁻¹' V = U := by
  let := topology B
  let V : Set (Σ s, (S s).carrier) := ⋃ b, ⋃ ht : t ∈ (B b).interval,
    (B b).bPD '' (univ ×ˢ ((B b).forward t ht ⁻¹' U))
  refine ⟨V, isOpen_iUnion fun b => isOpen_iUnion fun ht => ?_, ?_⟩
  · exact (gJJ B compat b).isOpenMap _
      (isOpen_univ.prod (hU.preimage ((B b).az5 t ht).continuous))
  · ext x
    constructor
    · intro hx
      change Sigma.mk t x ∈ V at hx
      simp only [V, mem_iUnion] at hx
      obtain ⟨b, ht, ⟨⟨s, hs⟩, y⟩, hy, he⟩ := hx
      have hst : s = t := congrArg Sigma.fst he
      subst s
      have he' : (B b).forward t hs y = x := eq_of_heq (Sigma.mk.inj he).2
      exact he' ▸ hy.2
    · intro hx
      obtain ⟨b, ht, y, rfl⟩ := covers t x
      change Sigma.mk t ((B b).forward t ht y) ∈ V
      apply mem_iUnion.mpr
      refine ⟨b, mem_iUnion.mpr ⟨ht, ?_⟩⟩
      exact ⟨(⟨t, ht⟩, y), ⟨mem_univ _, hx⟩, rfl⟩
theorem dBs (t : ℝ) :
    @IsEmbedding _ _ inferInstance (topology B) (@Sigma.mk ℝ (fun s => (S s).carrier) t) := by
  let := topology B
  refine ⟨⟨?_⟩, sigma_mk_injective⟩
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · exact ybr B compat covers t U
  · rintro ⟨V, hV, rfl⟩
    exact hV.preimage (ybq B covers t)
theorem abd [Countable ι] :
    @SecondCountableTopology (Σ t, (S t).carrier) (topology B) := by
  let := topology B
  let U : ι → Set (Σ t, (S t).carrier) := fun b => range (B b).bPD
  have (b : ι) : SecondCountableTopology (U b) :=
    (gJJ B compat b).isEmbedding.toHomeomorph.symm.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun b => (gJJ B compat b).isOpen_range)
  ext ⟨t, x⟩
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨b, ht, y, rfl⟩ := covers t x
  exact ⟨b, (⟨(⟨t, ht⟩, y), rfl⟩ : _ ∈ U b)⟩
end PoincareMT.alE.fZH
end
end
section
noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.uO
theorem ya6 {G : uO.{u}}
    {X : Type v} [Qc X] {J : Set ℝ} {origin scale : ℝ}
    (jg : 0 < scale) (htime : ∀ s ∈ J, origin + s / scale ∈ G.interval)
    (f : ∀ s : ℝ, s ∈ J → X → (G.slice (origin + s / scale)).carrier)
    (hlocal : ∀ (s : ℝ) (_hs : s ∈ J), ∃ b : G.alS,
      ∃ _hb : origin + s / scale ∈ (G.box b).interval,
      ∃ y : X → (G.box b).carrier.carrier, IsEmbedding y ∧
        ∀ t ht (htb : origin + t / scale ∈ (G.box b).interval) x,
          f t ht x = (G.box b).forward (origin + t / scale) htb (y x)) :
    IsEmbedding (fun p : J × X =>
      (⟨origin + p.1.val / scale, f p.1.val p.1.property p.2⟩ : G.point)) := by
  classical
  choose b hb y hy heq using (fun s : J => hlocal s.val s.property)
  choose I hI hrel using (fun s : J => (G.box (b s)).bi9)
  let clock : ℝ → ℝ := fun t => origin + t / scale
  have lB : IsEmbedding clock := by
    apply IsEmbedding.of_leftInverse
      (f := fun t : ℝ => (t - origin) * scale)
      (g := clock)
    · intro t
      dsimp [clock]
      rw [add_sub_cancel_left, div_mul_cancel₀ _ (ne_of_gt jg)]
    · fun_prop
    · exact continuous_const.add (continuous_id.div_const scale)
  let K : J → Set J := fun s => {t | clock t.val ∈ I s}
  have hK (s : J) : IsOpen (K s) :=
    (hI s).preimage (lB.continuous.comp continuous_subtype_val)
  have hself (s : J) : s ∈ K s := (hrel s ▸ hb s).2
  let V : J → Type _ := fun s => K s × X
  let iV : ∀ s : J, V s → J × X := fun _ p => (p.1.val, p.2)
  have hiV (s : J) : IsOpenEmbedding (iV s) :=
    (hK s).isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let bPD : J × X → G.point := fun p =>
    ⟨clock p.1.val, f p.1.val p.1.property p.2⟩
  have hV (s : J) : IsEmbedding (bPD ∘ iV s) := by
    let c1E : K s → (G.box (b s)).interval := fun t =>
      ⟨clock t.val.val, (hrel s).symm ▸ ⟨htime t.val.val t.val.property, t.property⟩⟩
    have ht : IsEmbedding c1E :=
      ((lB.comp IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal).codRestrict _ _
    let bUe : (G.box (b s)).interval × (G.box (b s)).carrier.carrier → G.point :=
      fun p => ⟨p.1.val, (G.box (b s)).forward p.1.val p.1.property p.2⟩
    have hfun : bPD ∘ iV s = bUe ∘ Prod.map c1E (y s) := by
      funext p
      exact Sigma.ext rfl (heq_of_eq (heq s p.1.val.val p.1.val.property
        (c1E p.1).property p.2))
    rw [hfun]
    exact (G.ctu (b s)).isEmbedding.comp (ht.prodMap (hy s))
  have hf : Qn bPD := by
    apply continuous_def.mpr
    intro O hO
    have hpre : bPD ⁻¹' O =
        ⋃ s : J, iV s '' ((bPD ∘ iV s) ⁻¹' O) := by
      ext p
      constructor
      · intro hp
        exact mem_iUnion.mpr ⟨p.1, ⟨(⟨p.1, hself p.1⟩, p.2), hp, rfl⟩⟩
      · intro hp
        obtain ⟨s, q, hq, rfl⟩ := mem_iUnion.mp hp
        exact hq
    rw [hpre]
    exact isOpen_iUnion fun s => (hiV s).isOpenMap _ (hO.preimage (hV s).continuous)
  let target : J → Opens G.point := fun s =>
    ⟨Sigma.fst ⁻¹' I s, (hI s).preimage G.cf8⟩
  apply isEmbedding_of_iSup_eq_top_of_preimage_subset_range bPD hf target ?_ V iV
    (fun s => (hiV s).continuous) ?_ hV
  · rintro _ ⟨p, rfl⟩
    exact (le_iSup target p.1) (hself p.1)
  · intro s p hp
    exact ⟨(⟨p.1, hp⟩, p.2), rfl⟩
end PoincareMT.uO
end
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {P : ι → Type v}
  [∀ i, Qc (P i)]
  [∀ i, Qd (Qa ℝ (Fin 3)) (P i)]
  [∀ i, Qe (𝓡 3) ∞ (P i)]
  [∀ i, SecondCountableTopology (P i)]
  (O : Poincare.Gluing.avO P)
  (hs : ∀ i j, Qf (𝓡 3) (𝓡 3) ∞
    (O.transition i j) (O.transition i j).source)
  (hc : ∀ i j, IsClosed {q : P i × P j | O.Rel ⟨i, q.1⟩ ⟨j, q.2⟩})
@[implicit_reducible]
def carrier : l5.{max u v} := by
  let := chartedSpace O
  let := isManifold O hs
  let : T2Space (Quotient O.setoid) := O.ePa hc
  let : Jg (Quotient O.setoid) :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) _
  let : SecondCountableTopology (Quotient O.setoid) := O.gxI
  let : Ql (Quotient O.setoid) := borel (Quotient O.setoid)
  let : Qq (Quotient O.setoid) := ⟨rfl⟩
  exact
    { carrier := Quotient O.setoid
      topologicalSpace := inferInstance
      measurableSpace := inferInstance
      borelSpace := inferInstance
      chartedSpace := chartedSpace O
      isManifold := inferInstance
      t2Space := inferInstance
      t3Space := inferInstance
      abd := inferInstance }
theorem jX0 (i : ι) :
    let C := carrier O hs hc
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin 3)) (Quotient O.setoid) := C.chartedSpace
    Jh (𝓡 3) (𝓡 3) ∞
      (O.include i : P i → C.carrier) :=
  cxX O hs i
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.dD2
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def c2o (g0 : RiemannianMetric n M) : Set ℝ :=
  {T | 0 < T ∧ ∃ F : bY n M (Ico 0 T), F.metric 0 = g0}
def c2p (g0 : RiemannianMetric n M) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ T ∈ c2o g0, t < T}
theorem jM0 (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : (c2o g0).Nonempty := by
  obtain ⟨T, hT, F, hF⟩ := h03.1 g0
  exact ⟨T, hT, F, hF⟩
theorem pnK (g0 : RiemannianMetric n M) {T : ℝ}
    (hT : T ∈ c2o g0) : Ico 0 T ⊆ c2p g0 :=
  fun _ ht => ⟨ht.1, T, hT, ht.2⟩
theorem pmJ (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : IsLeast (c2p g0) 0 := by
  obtain ⟨T, hT⟩ := jM0 h03 g0
  exact ⟨⟨le_rfl, T, hT, hT.1⟩, fun _ ht => ht.1⟩
theorem wDX (g0 : RiemannianMetric n M) :
    (c2p g0).OrdConnected := by
  refine ⟨?_⟩
  intro x hx y hy z hz
  obtain ⟨T, hT, hyT⟩ := hy.2
  exact ⟨hx.1.trans hz.1, T, hT, hz.2.trans_lt hyT⟩
theorem wDY (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : (c2p g0).Nontrivial := by
  obtain ⟨T, hT⟩ := jM0 h03 g0
  refine ⟨0, (pmJ h03 g0).1, T / 2,
    pnK g0 hT ⟨?_, ?_⟩, ?_⟩ <;> linarith [hT.1]
structure fUn (g0 : RiemannianMetric n M) where
  lifetime : ℝ
  ayl : 0 < lifetime
  flow : bY n M (Ico 0 lifetime)
  aPW : flow.metric 0 = g0
theorem fUn.wDZ {g0 : RiemannianMetric n M}
    (C : fUn g0) : C.lifetime ∈ c2o g0 :=
  ⟨C.ayl, C.flow, C.aPW⟩
theorem pnL (g0 : RiemannianMetric n M) {t : ℝ}
    (ht : t ∈ c2p g0) : ∃ C : fUn g0, t < C.lifetime := by
  obtain ⟨T, hT, htT⟩ := ht.2
  obtain ⟨F, hF⟩ := hT.2
  exact ⟨⟨T, hT.1, F, hF⟩, htT⟩
noncomputable def pnM (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : fUn g0 :=
  Classical.choice (by
    obtain ⟨T, hT, F, hF⟩ := h03.1 g0
    exact ⟨⟨T, hT, F, hF⟩⟩)
noncomputable def fUo (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (t : ℝ) : fUn g0 := by
  classical
  exact if ht : t ∈ c2p g0 then
    Classical.choose (pnL g0 ht)
  else pnM h03 g0
theorem lKr (h03 : a6O n M)
    (g0 : RiemannianMetric n M) {t : ℝ} (ht : t ∈ c2p g0) :
    t ∈ Ico 0 (fUo h03 g0 t).lifetime := by
  refine ⟨ht.1, ?_⟩
  simpa only [fUo, dif_pos ht] using
    Classical.choose_spec (pnL g0 ht)
theorem wD0 (h03 : a6O n M)
    {g0 : RiemannianMetric n M} (C C' : fUn g0) {t : ℝ}
    (ht : t ∈ Ico 0 C.lifetime) (ht' : t ∈ Ico 0 C'.lifetime) :
    C.flow.metric t = C'.flow.metric t :=
  h03.2.1 (Ico 0 C.lifetime) (Ico 0 C'.lifetime) C.flow C'.flow
    ⟨⟨le_rfl, C.ayl⟩, fun _ hs => hs.1⟩
    ⟨⟨le_rfl, C'.ayl⟩, fun _ hs => hs.1⟩
    (C.aPW.trans C'.aPW.symm) ⟨ht, ht'⟩
noncomputable def pnN (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (t : ℝ) :
    Σ g : RiemannianMetric n M, aO g :=
  ⟨(fUo h03 g0 t).flow.metric t,
    (fUo h03 g0 t).flow.connection t⟩
noncomputable def ipZ (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (t : ℝ) : RiemannianMetric n M :=
  (pnN h03 g0 t).1
noncomputable def pnO (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (t : ℝ) :
    aO (ipZ h03 g0 t) :=
  (pnN h03 g0 t).2
theorem lKs (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (C : fUn g0) :
    EqOn (ipZ h03 g0) C.flow.metric (Ico 0 C.lifetime) := by
  intro t ht
  have hD := pnK g0 C.wDZ ht
  exact wD0 h03 (fUo h03 g0 t) C
    (lKr h03 g0 hD) ht
theorem wD1 (h03 : a6O n M)
    (g0 : RiemannianMetric n M) :
    RiemannianMetric.ahF (ipZ h03 g0) (c2p g0) := by
  unfold RiemannianMetric.ahF
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  let C := fUo h03 g0 p.1
  let U : Set (ℝ × M) := {q | q.1 < C.lifetime}
  have hpC : p.1 ∈ Ico 0 C.lifetime := lKr h03 g0 hp.1
  refine ⟨U, isOpen_Iio.preimage continuous_fst, hpC.2, ?_⟩
  have hf := C.flow.smooth
  unfold RiemannianMetric.ahF at hf
  refine (hf.mono (t := (c2p g0 ×ˢ univ) ∩ U) ?_).congr ?_
  · intro q hq
    exact ⟨⟨hq.1.1.1, hq.2⟩, mem_univ _⟩
  · intro q hq
    rw [lKs h03 g0 C ⟨hq.1.1.1, hq.2⟩]
theorem wD2 (h03 : a6O n M)
    (g0 : RiemannianMetric n M) (t : ℝ) (ht : t ∈ c2p g0)
    (x : M) (v w : Qb (𝓡 n) x) :
    Jd (fun s => (ipZ h03 g0 s).inner x v w)
      (-2 * (pnO h03 g0 t).e4 x v w) (c2p g0) t := by
  let C := fUo h03 g0 t
  have htC : t ∈ Ico 0 C.lifetime := lKr h03 g0 ht
  have hlocal : Ico 0 C.lifetime ∈ 𝓝[c2p g0] t :=
    mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htC.2))
      (fun _ hs => ⟨hs.1.1, hs.2⟩)
  have he := C.flow.equation t htC x v w
  apply (he.mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [hlocal] with s hs
  rw [lKs h03 g0 C hs]
noncomputable def jM1 (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : bY n M (c2p g0) where
  metric := ipZ h03 g0
  connection := pnO h03 g0
  interval := wDX g0
  nontrivial := wDY h03 g0
  smooth := wD1 h03 g0
  equation := wD2 h03 g0
@[simp] theorem pmI (h03 : a6O n M)
    (g0 : RiemannianMetric n M) : (jM1 h03 g0).metric 0 = g0 := by
  let C := pnM h03 g0
  exact (lKs h03 g0 C ⟨le_rfl, C.ayl⟩).trans
    C.aPW
end PoincareMT.dD2
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.M45
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def cgd (D : aO g) (x : M)
    (v : Fin 4 → Qb (𝓡 n) x) : ℝ :=
  D.aua x (v 0) (v 1) (v 2) (v 3) -
    D.aua x (v 0) (v 1) (v 3) (v 2) -
    D.aua x (v 0) (v 3) (v 1) (v 2) +
    D.aua x (v 0) (v 2) (v 1) (v 3)
theorem lk2
    (D : aO g) (x : M) (v : Fin 4 → Qb (𝓡 n) x) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (Qb (𝓡 n) x)
    D.aMV x (v 0) (v 1) (v 2) (v 3) =
      2 * cgd D x v -
        ∑ j : Fin 4, ∑ l : Fin d,
          D.e4 x (v j) (b l) *
            D.wX x (Function.update v j (b l)) := by
  classical
  simp [aO.aMV, cgd,
    Fin.sum_univ_four, aO.wX,
    Finset.sum_add_distrib, Function.update]
theorem lk3
    (D : aO g) (x : M) :
    let b := g.orthonormalBasis x
    let d := Module.finrank ℝ (Qb (𝓡 n) x)
    4 * (∑ a : Fin 4 → Fin d,
      D.wX x (fun i => b (a i)) *
        cgd D x (fun i => b (a i))) ≤
      16 * (D.iQ x) ^ 3 := by
  classical
  let b := g.orthonormalBasis x
  let d := Module.finrank ℝ (Qb (𝓡 n) x)
  let R (i j k l : Fin d) := D.jW x (b i) (b j) (b k) (b l)
  let B (i j k l : Fin d) := D.aua x (b i) (b j) (b k) (b l)
  let N := D.iQ x
  have hnorm : (∑ i, ∑ j, ∑ k, ∑ l, R i j k l ^ 2) = N ^ 2 := by
    symm
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hB : (∑ i, ∑ j, ∑ k, ∑ l, B i j k l ^ 2) ≤ N ^ 4 := by
    have h := yrf R
    rw [hnorm] at h
    change (∑ i, ∑ j, ∑ k, ∑ l, (∑ p, ∑ q, R i p j q * R k p l q) ^ 2) ≤ N ^ 4
    nlinarith only [h]
  have hR : (∑ a : Fin 4 → Fin d, R (a 0) (a 1) (a 2) (a 3) ^ 2) = N ^ 2 := by
    rw [Fintype.iBA]
    exact hnorm
  have h₁ : (∑ a : Fin 4 → Fin d, B (a 0) (a 1) (a 2) (a 3) ^ 2) ≤ N ^ 4 := by
    rw [Fintype.iBA]
    exact hB
  have h₂ : (∑ a : Fin 4 → Fin d, B (a 0) (a 1) (a 3) (a 2) ^ 2) ≤ N ^ 4 := by
    rw [Fintype.iBA]
    change (∑ i, ∑ j, ∑ k, ∑ l, B i j l k ^ 2) ≤ N ^ 4
    have heq : (∑ i, ∑ j, ∑ k, ∑ l, B i j l k ^ 2) =
        ∑ i, ∑ j, ∑ k, ∑ l, B i j k l ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    rw [heq]
    exact hB
  have h₃ : (∑ a : Fin 4 → Fin d, B (a 0) (a 3) (a 1) (a 2) ^ 2) ≤ N ^ 4 := by
    rw [Fintype.iBA]
    change (∑ i, ∑ j, ∑ k, ∑ l, B i l j k ^ 2) ≤ N ^ 4
    have heq : (∑ i, ∑ j, ∑ k, ∑ l, B i l j k ^ 2) =
        ∑ i, ∑ j, ∑ k, ∑ l, B i j k l ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ j, ∑ l, ∑ k, B i l j k ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [heq]
    exact hB
  have h₄ : (∑ a : Fin 4 → Fin d, B (a 0) (a 2) (a 1) (a 3) ^ 2) ≤ N ^ 4 := by
    rw [Fintype.iBA]
    change (∑ i, ∑ j, ∑ k, ∑ l, B i k j l ^ 2) ≤ N ^ 4
    have heq : (∑ i, ∑ j, ∑ k, ∑ l, B i k j l ^ 2) =
        ∑ i, ∑ j, ∑ k, ∑ l, B i j k l ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [heq]
    exact hB
  exact yre
    (fun a : Fin 4 → Fin d => R (a 0) (a 1) (a 2) (a 3))
    (fun a => B (a 0) (a 1) (a 2) (a 3))
    (fun a => B (a 0) (a 1) (a 3) (a 2))
    (fun a => B (a 0) (a 3) (a 1) (a 2))
    (fun a => B (a 0) (a 2) (a 1) (a 3))
    (Real.sqrt_nonneg _) hR h₁ h₂ h₃ h₄
end PoincareMT.M45
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M45
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem yrM
    (hunique : cIT n M) (g₀ : RiemannianMetric n M)
    {S : ℝ} (hS : 0 < S)
    (hcover : ∀ t ∈ Ico 0 S, ∃ T : ℝ, t < T ∧ 0 < T ∧
      ∃ F : bY n M (Ico 0 T), F.metric 0 = g₀) :
    ∃ F : bY n M (Ico 0 S), F.metric 0 = g₀ := by
  classical
  choose tau htime hpos flow oC using hcover
  have hzero : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, hS⟩
  let d (t : ℝ) : (T : ℝ) × bY n M (Ico 0 T) :=
    if ht : t ∈ Ico 0 S then ⟨tau t ht, flow t ht⟩
    else ⟨tau 0 hzero, flow 0 hzero⟩
  have hd (t : ℝ) (ht : t ∈ Ico 0 S) :
      0 < (d t).1 ∧ t < (d t).1 ∧ (d t).2.metric 0 = g₀ := by
    have hdt : d t = ⟨tau t ht, flow t ht⟩ := dif_pos ht
    rw [hdt]
    exact ⟨hpos t ht, htime t ht, oC t ht⟩
  let g (t : ℝ) := (d t).2.metric t
  have heq (s t : ℝ) (hs : s ∈ Ico 0 S) (ht : t ∈ Ico 0 S)
      (hst : s < (d t).1) : g s = (d t).2.metric s := by
    apply hunique (Ico 0 (d s).1) (Ico 0 (d t).1) (d s).2 (d t).2
      ⟨⟨le_rfl, (hd s hs).1⟩, fun _ hx => hx.1⟩
      ⟨⟨le_rfl, (hd t ht).1⟩, fun _ hx => hx.1⟩
      ((hd s hs).2.2.trans (hd t ht).2.2.symm)
    exact ⟨⟨hs.1, (hd s hs).2.1⟩, ⟨hs.1, hst⟩⟩
  let F : bY n M (Ico 0 S) :=
    { metric := g
      connection := fun t => (d t).2.connection t
      interval := ordConnected_Ico
      nontrivial := ⟨0, hzero, S / 2, ⟨by linarith, by linarith⟩, by linarith⟩
      smooth := by
        intro p hp
        have iJ : Ico 0 (d p.1).1 ×ˢ (univ : Set M) ∈
            𝓝[Ico 0 S ×ˢ univ] p := by
          have hlt := (continuous_fst.tendsto p).eventually
            (gt_mem_nhds (hd p.1 hp.1).2.1)
          filter_upwards [self_mem_nhdsWithin,
            hlt.filter_mono nhdsWithin_le_nhds] with q hq hqt
          exact ⟨⟨hq.1.1, hqt⟩, mem_univ _⟩
        have hsm := (d p.1).2.smooth p
          ⟨⟨hp.1.1, (hd p.1 hp.1).2.1⟩, mem_univ _⟩
        apply (hsm.mono_of_mem_nhdsWithin iJ).congr_of_eventuallyEq_of_mem _ hp
        filter_upwards [self_mem_nhdsWithin, iJ] with q hq hqt
        rw [heq q.1 p.1 hq.1 hp.1 hqt.1.2]
      equation := by
        intro t ht x v w
        have iJ : Ico 0 (d t).1 ∈ 𝓝[Ico 0 S] t := by
          filter_upwards [self_mem_nhdsWithin,
            (gt_mem_nhds (hd t ht).2.1).filter_mono nhdsWithin_le_nhds] with s hs hst
          exact ⟨hs.1, hst⟩
        have hderiv := (d t).2.equation t ⟨ht.1, (hd t ht).2.1⟩ x v w
        apply (hderiv.mono_of_mem_nhdsWithin iJ).congr_of_eventuallyEq _ rfl
        filter_upwards [self_mem_nhdsWithin, iJ] with s hs hst
        rw [heq s t hs ht hst.2] }
  exact ⟨F, (hd 0 hzero).2.2⟩
theorem yrN
    (hlocal : a6O n M) (g₀ : RiemannianMetric n M)
    {B C : ℝ}
    (hbound : ∀ T : ℝ, 0 < T → T ≤ B →
      ∀ F : bY n M (Ico 0 T), F.metric 0 = g₀ →
        ∀ t ∈ Ico 0 T, ∀ x : M, (F.connection t).iQ x ≤ C) :
    ∃ T : ℝ, B < T ∧ 0 < T ∧
      ∃ F : bY n M (Ico 0 T), F.metric 0 = g₀ := by
  classical
  by_contra hno
  let E : Set ℝ := {T | 0 < T ∧
    ∃ F : bY n M (Ico 0 T), F.metric 0 = g₀}
  obtain ⟨T₀, hT₀, F₀, hF₀⟩ := hlocal.1 g₀
  have hE : T₀ ∈ E := ⟨hT₀, F₀, hF₀⟩
  have j4 : ∀ T ∈ E, T ≤ B := by
    intro T hT
    by_contra hle
    exact hno ⟨T, lt_of_not_ge hle, hT⟩
  have hbdd : BddAbove E := ⟨B, j4⟩
  have hS : 0 < sSup E := hT₀.trans_le (le_csSup hbdd hE)
  have hSB : sSup E ≤ B := csSup_le ⟨T₀, hE⟩ j4
  obtain ⟨F, hF⟩ := yrM hlocal.2.1 g₀ hS (by
    intro t ht
    obtain ⟨T, hT, htT⟩ := exists_lt_of_lt_csSup ⟨T₀, hE⟩ ht.2
    exact ⟨T, htT, hT⟩)
  obtain ⟨T', hT', F', hFF'⟩ := hlocal.2.2 (sSup E) hS F
    ⟨C, hbound (sSup E) hS hSB F hF⟩
  have hF' : F'.metric 0 = g₀ := (hFF' ⟨le_rfl, hS⟩).symm.trans hF
  exact (not_lt_of_ge (le_csSup hbdd ⟨hS.trans hT', F', hF'⟩)) hT'
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "C" => n6
theorem ePF (theta : aZ) (s : ℝ)
    {r : ℕ} (T : C → (Fin r → Fin 3) → ℝ) (a : Fin (r + 1) → Fin 3) :
    awk 0 (chartAt E₂ theta) T (0, s) a =
      fderiv ℝ (fun p => T p (fun i => a i.succ)) (0, s)
        (oK (a 0)) := by
  simp only [awk, dBL,
    zero_mul, Finset.sum_const_zero, sub_zero]
theorem xgg (theta : aZ) (s : ℝ)
    {r : ℕ} (T : C → (Fin r → Fin 3) → ℝ)
    (hT : ∀ a, ContDiffAt ℝ ∞ (fun p => T p a) (0, s))
    (a : Fin (r + 1) → Fin 3) (v : C) :
    fderiv ℝ (fun p => awk 0 (chartAt E₂ theta) T p a) (0, s) v =
      fderiv ℝ (fun p => fderiv ℝ (fun q => T q (fun i => a i.succ)) p
        (oK (a 0))) (0, s) v -
      ∑ i : Fin r, ∑ j : Fin 3,
        fderiv ℝ (fun p => akc 0 (chartAt E₂ theta) p
          j (a 0) (a i.succ)) (0, s) v *
          T (0, s) (Function.update (fun k => a k.succ) i j) := by
  have hlead : Jk ℝ
      (fun p => fderiv ℝ (fun q => T q (fun i => a i.succ)) p
        (oK (a 0))) (0, s) :=
    (((hT _).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have hG (i : Fin r) (j : Fin 3) : Jk ℝ
      (fun p => akc 0 (chartAt E₂ theta) p j (a 0) (a i.succ))
      (0, s) :=
    (xfc theta j (a 0) (a i.succ)).differentiable
      (by simp) _
  have hprod (i : Fin r) (j : Fin 3) : Jk ℝ
      (fun p => akc 0 (chartAt E₂ theta) p j (a 0) (a i.succ) *
        T p (Function.update (fun k => a k.succ) i j)) (0, s) :=
    (hG i j).mul ((hT _).differentiableAt (by simp))
  have hsum (i : Fin r) := DifferentiableAt.fun_sum (fun j (_ : j ∈ Finset.univ) => hprod i j)
  unfold awk
  rw [fderiv_fun_sub hlead (DifferentiableAt.fun_sum (fun i _ => hsum i)),
    fderiv_fun_sum (fun i _ => hsum i)]
  simp only [sub_apply, sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_sum (fun j _ => hprod i j)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (hG i j) ((hT _).differentiableAt (by simp))]
  simp only [dBL, zero_smul,
    smul_apply, smul_eq_mul, zero_add]
  ring
theorem lTU {epsilon : ℝ}
    {B : abl} (hB : acF epsilon 0 B)
    (z : e8) (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin 2 → Fin 3) :
    ContDiffAt ℝ ∞
      (fun p => abt 0 (chartAt E₂ z.1) B 0 p a) (0, z.2) := by
  have hc : (0 : E₂) ∈ (chartAt E₂ z.1).target := by
    rw [← aVm z.1]
    exact (chartAt E₂ z.1).map_source (mem_chart_source E₂ z.1)
  have hopen : IsOpen ((chartAt E₂ z.1).target ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    (chartAt E₂ z.1).open_target.prod isOpen_Ioo
  have hmem : (0, z.2) ∈
      (chartAt E₂ z.1).target ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹ := ⟨hc, hz⟩
  have hco := (hB.1 z.1 (a 0) (a 1)).contDiffAt (hopen.mem_nhds hmem)
  exact hco.sub (xfa z.1 (a 0) (a 1)).contDiffAt
theorem xfz {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 1 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (i a b : Fin 3) :
    |fderiv ℝ (fun p => vh B (chartAt E₂ z.1) p a b -
      ab6 0 (chartAt E₂ z.1) p a b) (0, z.2)
        (oK i)| ≤ 3 * epsilon := by
  have h := xge hepsilon hB horder z hz ![i, a, b]
  rw [aVm] at h
  change |awk 0 (chartAt E₂ z.1)
    (abt 0 (chartAt E₂ z.1) B 0) (0, z.2) ![i, a, b]| ≤ _ at h
  rw [ePF] at h
  exact h
theorem xfA {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (k i a b : Fin 3) :
    |fderiv ℝ (fun p => fderiv ℝ
        (fun q => vh B (chartAt E₂ z.1) q a b -
          ab6 0 (chartAt E₂ z.1) q a b) p
        (oK i)) (0, z.2)
      (oK k)| ≤ 10 * epsilon := by
  let T := abt 0 (chartAt E₂ z.1) B 0
  let U : Fin 3 → Fin 3 := ![i, a, b]
  let correction := ∑ l : Fin 2, ∑ j : Fin 3,
    fderiv ℝ (fun p => akc 0 (chartAt E₂ z.1) p
      j (U 0) (U l.succ)) (0, z.2) (oK k) *
      T (0, z.2) (Function.update (fun m => U m.succ) l j)
  let ordinary := fderiv ℝ
    (fun p => fderiv ℝ (fun q => T q (fun m => U m.succ)) p
      (oK (U 0))) (0, z.2) (oK k)
  have h2 := xgf hepsilon hB horder z hz ![k, i, a, b]
  rw [aVm] at h2
  change |awk 0 (chartAt E₂ z.1)
    (awk 0 (chartAt E₂ z.1) T) (0, z.2) ![k, i, a, b]| ≤ _ at h2
  rw [ePF] at h2
  change |fderiv ℝ (fun p => awk 0 (chartAt E₂ z.1) T p U)
    (0, z.2) (oK k)| ≤ _ at h2
  rw [xgg z.1 z.2 T
    (lTU hB z hz) U] at h2
  change |ordinary - correction| ≤ 4 * epsilon at h2
  have h0 (c : Fin 2 → Fin 3) : |T (0, z.2) c| ≤ 2 * epsilon := by
    have hc := pBM hepsilon hB (Nat.zero_le _) z hz c
    rw [aVm] at hc
    norm_num at hc
    have yT : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simpa only [T, yT] using hc
  have hterm (l : Fin 2) (j : Fin 3) :
      |fderiv ℝ (fun p => akc 0 (chartAt E₂ z.1) p
        j (U 0) (U l.succ)) (0, z.2) (oK k) *
        T (0, z.2) (Function.update (fun m => U m.succ) l j)| ≤ epsilon := by
    rw [abs_mul]
    calc
      _ ≤ (1 / 2 : ℝ) * (2 * epsilon) :=
        mul_le_mul (xfe z.1 z.2 _ _ _ k)
          (h0 _) (abs_nonneg _) (by norm_num)
      _ = epsilon := by ring
  have bn1 : |correction| ≤ 6 * epsilon := by
    calc
      |correction| ≤ ∑ l : Fin 2, ∑ j : Fin 3,
          |fderiv ℝ (fun p => akc 0 (chartAt E₂ z.1) p
            j (U 0) (U l.succ)) (0, z.2) (oK k) *
            T (0, z.2) (Function.update (fun m => U m.succ) l j)| := by
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        exact Finset.sum_le_sum (fun l _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _l : Fin 2, ∑ _j : Fin 3, epsilon :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => hterm l j
      _ = 6 * epsilon := by simp; ring
  change |ordinary| ≤ 10 * epsilon
  rcases abs_le.mp h2 with ⟨hlo, hhi⟩
  rcases abs_le.mp bn1 with ⟨hclo, alb⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end PoincareMT.adY
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
open MeasureTheory
universe u v
namespace PoincareMT.adY
theorem jSI
    {n : ℕ} {X : Type u} [Qc X]
    [Qd (Qa ℝ (Fin n)) X] [Qe (𝓡 n) ∞ X]
    (g : RiemannianMetric n X) (gamma : ℝ → X) (a b : ℝ) :
    g.pathELength gamma a b =
      ∫⁻ t in Set.Ioo a b, ENNReal.ofReal (dcQ g gamma t) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) gamma a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  erw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qd (Qa ℝ (Fin 3)) Y]
  [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y]
omit [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y] in
theorem pDP {f : X → Y} {U : Set X}
    (hf : ∀ x ∈ U, Qh (𝓡 3) (𝓡 3) ∞ f x)
    {gamma : ℝ → X}
    (kN : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc (0 : ℝ) 1))
    (hU : gamma '' Set.Icc (0 : ℝ) 1 ⊆ U) :
    Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 (f ∘ gamma) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  exact ((hf (gamma t) (hU ⟨t, ht, rfl⟩)).of_le (by simp)).comp_contMDiffWithinAt t
    (kN t ht)
set_option backward.isDefEq.respectTransparency false in
theorem pDQ (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X}
    (hf : ∀ x ∈ U, Qh (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v w : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
        g.inner x v w)
    {gamma : ℝ → X}
    (kN : Qf 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma (Set.Icc (0 : ℝ) 1))
    (hU : gamma '' Set.Icc (0 : ℝ) 1 ⊆ U) :
    h.pathELength (f ∘ gamma) 0 1 = g.pathELength gamma 0 1 := by
  rw [jSI, jSI]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have dmM := ((kN t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
    (by simp)
  have cmI := (hf (gamma t) (hU ⟨t, ht', rfl⟩)).mdifferentiableAt (by simp)
  change ENNReal.ofReal (h.cV (f (gamma t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ gamma) t 1)) =
    ENNReal.ofReal (g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1))
  rw [mfderiv_comp t cmI dmM]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, RiemannianMetric.cV,
    d7 (gamma t) (hU ⟨t, ht', rfl⟩)]
theorem pDR (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {U : Set X}
    (hf : ∀ x ∈ U, Qh (𝓡 3) (𝓡 3) ∞ f x)
    (d7 : ∀ x ∈ U, ∀ v w : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
        g.inner x v w)
    (x y : X) :
    adk h (f '' U) (f x) (f y) ≤ adk g U x y := by
  apply le_sInf
  rintro L ⟨gamma, kN, hzero, hone, hU, rfl⟩
  apply sInf_le
  refine ⟨f ∘ gamma, pDP hf kN hU, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hzero]
  · simp only [Function.comp_apply, hone]
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨gamma t, hU ⟨t, ht, rfl⟩, rfl⟩
  · exact (pDQ g h hf d7 kN hU).symm
theorem xhJ (g : RiemannianMetric 3 X)
    (h : RiemannianMetric 3 Y) {f : X → Y} {k : Y → X} {U : Set X}
    (hf : ∀ x ∈ U, Qh (𝓡 3) (𝓡 3) ∞ f x)
    (hk : ∀ y ∈ f '' U, Qh (𝓡 3) (𝓡 3) ∞ k y)
    (hinv : Set.LeftInvOn k f U)
    (d7 : ∀ x ∈ U, ∀ v w : Qb (𝓡 3) x,
      h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
        g.inner x v w)
    (xjX : ∀ y ∈ f '' U, ∀ v w : Qb (𝓡 3) y,
      g.inner (k y) (mfderiv (𝓡 3) (𝓡 3) k y v) (mfderiv (𝓡 3) (𝓡 3) k y w) =
        h.inner y v w)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    adk h (f '' U) (f x) (f y) = adk g U x y := by
  apply le_antisymm (pDR g h hf d7 x y)
  have himage : k '' (f '' U) = U := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa only [hinv hw] using hw
    · intro hz
      exact ⟨f z, ⟨z, hz, rfl⟩, hinv hz⟩
  have hle := pDR h g hk xjX (f x) (f y)
  simpa only [himage, hinv hx, hinv hy] using hle
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aOB
local notation "Cyl" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem l5x {k : ℝ → ℝ} {a : ℝ}
    (z : e8) (hk : Qy k a z.2)
    (v : aiK z) :
    mfderiv Cyl Cyl (fun p : e8 => (p.1, k p.2)) z v =
      (v.1, a * v.2) := by
  have hkd : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k z.2 :=
    hk.differentiableAt.mdifferentiableAt
  have hcomp : Qk Cyl 𝓘(ℝ, ℝ)
      (fun p : e8 => k p.2) z := hkd.comp z mdifferentiableAt_snd
  erw [mfderiv_prodMk mdifferentiableAt_fst hcomp,
    mfderiv_fst, mfderiv_comp z hkd mdifferentiableAt_snd,
    mfderiv_snd, mfderiv_eq_fderiv]
  change (v.1, fderiv ℝ k z.2 v.2) = (v.1, a * v.2)
  rw [fderiv_eq_deriv_mul, hk.deriv]
theorem x4H {k : ℝ → ℝ} {a : ℝ}
    (z : e8) (hk : Qy k a z.2) (ha : 1 ≤ a)
    (v : aiK z) :
    ada 0 z v v ≤
      ada 0 (z.1, k z.2)
        (mfderiv Cyl Cyl (fun p : e8 => (p.1, k p.2)) z v)
        (mfderiv Cyl Cyl (fun p : e8 => (p.1, k p.2)) z v) := by
  rw [l5x z hk]
  dsimp [ada]
  have hh : v.2 ^ 2 ≤ (a * v.2) ^ 2 := by
    nlinarith [sq_nonneg v.2, mul_nonneg (show 0 ≤ a ^ 2 - 1 by nlinarith) (sq_nonneg v.2)]
  nlinarith
theorem x4G
    (J : Jb Cyl Cyl e8 e8 ∞)
    (a : ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (hJ : ∀ p : e8,
      J p = (p.1, p.2 + d * Real.smoothTransition ((p.2 - a) / δ)))
    (z : e8) (v : aiK z) :
    ada 0 (J.symm z)
        (mfderiv Cyl Cyl J.symm z v) (mfderiv Cyl Cyl J.symm z v) ≤
      ada 0 z v v := by
  let k : ℝ → ℝ := fun t => t + d * Real.smoothTransition ((t - a) / δ)
  have czG (t : ℝ) : Qy k
      (1 + d * (deriv Real.smoothTransition ((t - a) / δ) / δ)) t := by
    have hs := (((Real.smoothTransition.contDiff :
      ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp))
      ((t - a) / δ)).hasDerivAt
    convert (hasDerivAt_id t).add ((hs.comp t
      (((hasDerivAt_id t).sub_const a).div_const δ)).const_mul d) using 1 <;>
      first | rfl | simp [div_eq_mul_inv]
  have hge (t : ℝ) : 1 ≤ 1 + d *
      (deriv Real.smoothTransition ((t - a) / δ) / δ) := by
    have hnonneg := Real.smoothTransition.monotone.deriv_nonneg (x := (t - a) / δ)
    exact le_add_of_nonneg_right (mul_nonneg hd (div_nonneg hnonneg hδ.le))
  have kYd : (J : e8 → e8) =
      fun p => (p.1, k p.2) := funext hJ
  have hbound := x4H (J.symm z)
    (czG (J.symm z).2) (hge (J.symm z).2) (mfderiv Cyl Cyl J.symm z v)
  rw [← kYd] at hbound
  have hcomp := mfderiv_comp z
    (J.contMDiff.mdifferentiable (by simp) (J.symm z))
    (J.symm.contMDiff.mdifferentiable (by simp) z)
  have hid : (J : e8 → e8) ∘ J.symm = id :=
    funext J.apply_symm_apply
  rw [hid, mfderiv_id] at hcomp
  have hv : mfderiv Cyl Cyl J (J.symm z) (mfderiv Cyl Cyl J.symm z v) = v :=
    (congrArg (fun L => L v) hcomp).symm
  have hpoint : ((J.symm z).1, k (J.symm z).2) = z :=
    (hJ (J.symm z)).symm.trans (J.apply_symm_apply z)
  dsimp only [TangentSpace] at hv hbound
  rw [hv, hpoint] at hbound
  exact hbound
end PoincareMT.aOB
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M]
theorem x3k (g : RiemannianMetric n M)
    (f : M → ℝ) (hf : Qn f) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcompact : Qv (closure (g.ball p R))) :
    ContinuousAt (fun s : ℝ => sSup (f '' g.ball p s)) r := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply aho.x3e (g.edist p) f
    (continuous_const.edist continuous_id) hf p
    Manifold.riemannianEDist_self hr hrR
  · rwa [g.gJd p (hr.trans hrR)] at hcompact
  · rw [← g.gJd p hr]
    exact Subset.rfl
end PoincareMT.RiemannianMetric
namespace PoincareMT
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T3Space M]
theorem x3l (g : RiemannianMetric 3 M)
    (D : aO g) (hD : Qn D.aF) (p : M)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcompact : Qv (closure (g.ball p R))) :
    ContinuousAt (fun s : ℝ => aem g D (g.ball p s)) r := by
  simpa only [aem, image_eq_range] using
    g.x3k D.aF hD p hr hrR hcompact
theorem x3m (g : RiemannianMetric 3 M)
    (D : aO g) (hD : Qn D.aF) (p : M)
    {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hcompact : Qv (closure (g.ball p R)))
    (hleft : aem g D (g.ball p a) ≤ a⁻¹ ^ 2)
    (hright : b⁻¹ ^ 2 ≤ aem g D (g.ball p b)) :
    ∃ r ∈ Icc a b, aem g D (g.ball p r) = r⁻¹ ^ 2 := by
  have hcont : Qm
      (fun r : ℝ => aem g D (g.ball p r) - r⁻¹ ^ 2) (Icc a b) := by
    intro r hr
    have hr0 : 0 < r := ha.trans_le hr.1
    exact ((x3l g D hD p hr0
      (hr.2.trans_lt hbR) hcompact).sub
      ((continuousAt_id.inv₀ (ne_of_gt hr0)).pow 2)).continuousWithinAt
  obtain ⟨r, hr, atI⟩ := intermediate_value_Icc hab hcont
    (show (0 : ℝ) ∈ Icc
      (aem g D (g.ball p a) - a⁻¹ ^ 2)
      (aem g D (g.ball p b) - b⁻¹ ^ 2) from
        ⟨sub_nonpos.mpr hleft, sub_nonneg.mpr hright⟩)
  exact ⟨r, hr, sub_eq_zero.mp atI⟩
theorem x2N (g : RiemannianMetric 3 M)
    (D : aO g) (hD : Qn D.aF) (p : M)
    {a b R q δ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbR : b < R)
    (hcompact : Qv (closure (g.ball p R)))
    {S : Set M} (cQ : g.ball p a ⊆ S) (abo : S ⊆ g.ball p b)
    (yJ : |q - aem g D S| ≤ δ)
    (hleft : q + δ ≤ a⁻¹ ^ 2) (hright : b⁻¹ ^ 2 ≤ q - δ) :
    ∃ r ∈ Icc a b, aem g D (g.ball p r) = r⁻¹ ^ 2 := by
  have hmono {A B : Set M} (hA : A.Nonempty) (hAB : A ⊆ B)
      (hBR : B ⊆ g.ball p R) :
      aem g D A ≤ aem g D B := by
    have hbdd : BddAbove (D.aF '' B) :=
      (hcompact.image hD).bddAbove.mono
        (image_mono (hBR.trans subset_closure))
    simp only [aem, ← image_eq_range]
    exact csSup_le_csSup hbdd (hA.image _) (image_mono hAB)
  have hpa : p ∈ g.ball p a := by
    change g.edist p p < ENNReal.ofReal a
    simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_self] using
      ENNReal.ofReal_pos.mpr ha
  have pS7 : g.ball p b ⊆ g.ball p R := by
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal hbR.le)
  have nW := hmono ⟨p, hpa⟩ cQ (abo.trans pS7)
  have tW := hmono ⟨p, cQ hpa⟩ abo pS7
  obtain ⟨afkK, afkL⟩ := abs_sub_le_iff.mp yJ
  apply x3m g D hD p ha hab hbR hcompact
  · linarith
  · linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem pSm (a δ d : aZ → ℝ)
    (ha : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ a)
    (hδ : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ δ)
    (hd : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ d)
    (hδpos : ∀ q, 0 < δ q) (ePA : ∀ q, 0 ≤ d q) :
    ∃ D : Jb CylModel CylModel e8 e8 ∞,
      (∀ p : e8,
        D p = (p.1, p.2 + d p.1 * Real.smoothTransition ((p.2 - a p.1) / δ p.1))) ∧
      (∀ q : aZ, StrictMono (fun t : ℝ => (D (q, t)).2)) := by
  let k : e8 → ℝ :=
    fun p => p.2 + d p.1 * Real.smoothTransition ((p.2 - a p.1) / δ p.1)
  have hk : Qj CylModel 𝓘(ℝ, ℝ) ∞ k :=
    contMDiff_snd.add ((hd.comp contMDiff_fst).mul
      (Real.smoothTransition.contDiff.contMDiff.comp
        ((contMDiff_snd.sub (ha.comp contMDiff_fst)).div₀
          (hδ.comp contMDiff_fst) (fun p => (hδpos p.1).ne'))))
  have dU9 (q : aZ) : StrictMono (fun t => k (q, t)) := by
    intro s t hst
    have hstep := Real.smoothTransition.monotone
      ((div_le_div_iff_of_pos_right (hδpos q)).mpr (sub_le_sub_right hst.le (a q)))
    exact add_lt_add_of_lt_of_le hst (mul_le_mul_of_nonneg_left hstep (ePA q))
  have eVQ (q : aZ) : Function.Surjective (fun t => k (q, t)) := by
    intro y
    have hleft : k (q, y - d q) ≤ y := by
      have hstep := mul_le_mul_of_nonneg_left
        (Real.smoothTransition.le_one ((y - d q - a q) / δ q)) (ePA q)
      dsimp [k]
      linarith
    have hright : y ≤ k (q, y) :=
      le_add_of_nonneg_right (mul_nonneg (ePA q) (Real.smoothTransition.nonneg _))
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (sub_le_self y (ePA q))
      (hk.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn ⟨hleft, hright⟩
    exact ⟨t, ht⟩
  have czG (q : aZ) (t : ℝ) : Qy (fun s => k (q, s))
      (1 + d q * (deriv Real.smoothTransition ((t - a q) / δ q) / δ q)) t := by
    have hs := (((Real.smoothTransition.contDiff :
      ContDiff ℝ ∞ Real.smoothTransition).differentiable (by simp))
      ((t - a q) / δ q)).hasDerivAt
    convert (hasDerivAt_id t).add ((hs.comp t
      (((hasDerivAt_id t).sub_const (a q)).div_const (δ q))).const_mul (d q)) using 1 <;>
      first | rfl | simp [div_eq_mul_inv]
  have hkpos (q : aZ) (t : ℝ) :
      0 < 1 + d q * (deriv Real.smoothTransition ((t - a q) / δ q) / δ q) := by
    have hnonneg := Real.smoothTransition.monotone.deriv_nonneg (x := (t - a q) / δ q)
    have hδq := hδpos q
    have hdq := ePA q
    positivity
  obtain ⟨D, hD⟩ := izj k hk
    (fun q => ⟨(dU9 q).injective, eVQ q⟩)
    (fun p => ⟨_, (hkpos p.1 p.2).ne', czG p.1 p.2⟩)
  refine ⟨D, hD, ?_⟩
  intro q s t hst
  simpa only [hD] using dU9 q hst
theorem pSo {l b r : ℝ} (hlb : l < b)
    (h : aZ → ℝ) (hh : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hlo : ∀ q, b < h q) (hhi : ∀ q, h q < r) :
    ∃ D : Jb CylModel CylModel e8 e8 ∞,
      (∀ p : e8, (D p).1 = p.1) ∧
      (∀ p : e8, p.2 ≤ l ∨ r ≤ p.2 → D p = p) ∧
      (∀ q : aZ, D (q, b) = (q, h q)) := by
  let δL := (b - l) / 2
  let aR : aZ → ℝ := fun q => (h q + r) / 2
  let δR : aZ → ℝ := fun q => (r - h q) / 2
  let d : aZ → ℝ := fun q => h q - b
  have hδL : 0 < δL := by dsimp [δL]; linarith
  have hδR (q : aZ) : 0 < δR q := by dsimp [δR]; linarith [hhi q]
  have hd : Qj (𝓡 2) 𝓘(ℝ, ℝ) ∞ d := hh.sub contMDiff_const
  obtain ⟨L, hL, _⟩ := pSm (fun _ => l) (fun _ => δL) d
    contMDiff_const contMDiff_const hd (fun _ => hδL) (fun q => (sub_pos.mpr (hlo q)).le)
  obtain ⟨R, hR, _⟩ := pSm aR δR d
    ((hh.add contMDiff_const).div_const 2) ((contMDiff_const.sub hh).div_const 2)
    hd hδR (fun q => (sub_pos.mpr (hlo q)).le)
  have l4T (p : e8) (hp : p.2 ≤ l) : L p = p := by
    rw [hL, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) hδL.le)]
    simp only [mul_zero, add_zero, Prod.eta]
  have fXO (p : e8) (hp : p.2 ≤ aR p.1) : R p = p := by
    rw [hR, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp) (hδR p.1).le)]
    simp only [mul_zero, add_zero, Prod.eta]
  have eVR (p : e8) (hp : l + δL ≤ p.2) :
      L p = (p.1, p.2 + d p.1) := by
    rw [hL, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hδL).mpr (by linarith)), mul_one]
  have fgF (p : e8) (hp : r ≤ p.2) :
      R p = (p.1, p.2 + d p.1) := by
    rw [hR, Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (hδR p.1)).mpr (by dsimp [δR, aR]; linarith)), mul_one]
  have izk (p : e8) : (R.symm p).1 = p.1 := by
    have hRp := R.apply_symm_apply p
    rw [hR] at hRp
    simpa only using congrArg Prod.fst hRp
  refine ⟨L.trans R.symm, ?_, ?_, ?_⟩
  · intro p
    change (R.symm (L p)).1 = p.1
    rw [izk, hL]
  · intro p hp
    change R.symm (L p) = p
    apply R.injective
    change R (R.symm (L p)) = R p
    rw [R.apply_symm_apply]
    rcases hp with hp | hp
    · rw [l4T p hp, fXO p (by dsimp [aR]; linarith [hlo p.1, hhi p.1])]
    · rw [eVR p (by dsimp [δL]; linarith [hlo p.1, hhi p.1]), fgF p hp]
  · intro q
    change R.symm (L (q, b)) = (q, h q)
    apply R.injective
    change R (R.symm (L (q, b))) = R (q, h q)
    rw [R.apply_symm_apply, eVR _ (by dsimp [δL]; linarith),
      fXO _ (by dsimp [aR]; linarith [hhi q])]
    dsimp [d]
    congr 1
    ring
end PoincareMT.aOB
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aho
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def gJb
    (B : ∀ x : M, Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (q : M) (z : Qa ℝ (Fin n)) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := by
  let c := extChartAt (𝓡 n) q
  let : Qi (Qb (𝓡 n) (c.symm z)) :=
    inferInstanceAs (Qi (Qa ℝ (Fin n)))
  let : Qr ℝ (Qb (𝓡 n) (c.symm z)) :=
    inferInstanceAs (Qr ℝ (Qa ℝ (Fin n)))
  let A := mfderiv (𝓡 n) (𝓡 n) c.symm z
  exact ContinuousLinearMap.bilinearComp (B (c.symm z)) A A
omit [Qe (𝓡 n) ∞ M] in
theorem x0W
    (B : ∀ x : M, Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (q : M) (z v w : Qa ℝ (Fin n)) :
    gJb B q z v w =
      B ((extChartAt (𝓡 n) q).symm z)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z v)
        (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm z w) := rfl
theorem l40
    (B : ∀ x : M, Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (q y : M) (hy : y ∈ (extChartAt (𝓡 n) q).source) :
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
      (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x : M => Qb (𝓡 n) x →L[ℝ] ℝ) q y q y (B y) =
        gJb B q (extChartAt (𝓡 n) q y) := by
  have hyt : y ∈ (trivializationAt (Qa ℝ (Fin n))
      (TangentSpace (𝓡 n)) q).baseSet := by simpa using hy
  have hD : (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q).symmL ℝ y =
        mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm
          (extChartAt (𝓡 n) q y) := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      (TangentBundle.symmL_trivializationAt (I := 𝓡 n) (by simpa using hy))
  ext v w
  rw [inCoordinates_apply_eq₂ hyt hyt (by simp)]
  rw [← Trivialization.symmL_apply (R := ℝ) _ hyt v,
    ← Trivialization.symmL_apply (R := ℝ) _ hyt w, hD]
  rw [x0W]
  have hB : (B ((extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q y)) :
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) = B y := by
    change M → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ at B
    exact congrArg B ((extChartAt (𝓡 n) q).left_inv hy)
  rw [hB]
  simp [Trivialization.linearMapAt_def_of_mem]
  rfl
theorem x0X
    (B : ∀ x : M, Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (hsmooth : ∀ q : M, ContDiffAt ℝ ∞ (gJb B q)
      (extChartAt (𝓡 n) q q)) :
    Qj (𝓡 n) ((𝓡 n).prod
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun y : M => Qb (𝓡 n) y →L[ℝ] Qb (𝓡 n) y →L[ℝ] ℝ)
        x (B x)) := by
  intro q
  rw [Bundle.contMDiffAt_section]
  simp only [hom_trivializationAt_apply]
  have hcomp := (hsmooth q).contMDiffAt.comp q
    (contMDiffAt_extChartAt (I := 𝓡 n) (n := ∞) (x := q))
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := 𝓡 n) q).mem_nhds
    (mem_extChartAt_source q)] with y hy
  exact l40 B q y hy
def x0U
    (B : ∀ x : M, Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
    (hsymm : ∀ x v w, B x v w = B x w v)
    (hpos : ∀ x v, v ≠ 0 → 0 < B x v v)
    (hsmooth : ∀ q : M, ContDiffAt ℝ ∞ (gJb B q)
      (extChartAt (𝓡 n) q q)) : RiemannianMetric n M where
  inner := B
  symm := hsymm
  pos := hpos
  isVonNBounded x := by
    let E := Qa ℝ (Fin n)
    obtain ⟨c, hc, hbound⟩ := bVW
      (B := fun _ : E => (B x : E →L[ℝ] E →L[ℝ] ℝ))
      (K := {(0 : E)}) isCompact_singleton continuousOn_const (fun _ _ => hpos x)
    change Bornology.IsVonNBounded ℝ {v : E | B x v v < 1}
    apply (NormedSpace.isVonNBounded_closedBall ℝ E (c⁻¹ + 1)).subset
    intro v hv
    change B x v v < 1 at hv
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖v‖ ^ 2 < c⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ hc]
      rw [mul_comm]
      exact (hbound 0 (mem_singleton 0) v).trans_lt hv
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  contMDiff := x0X B hsmooth
end PoincareMT.aho
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.nD
open Poincare.Analysis.Calculus
variable {n : ℕ} {F : Type*}
  [Qi F] [Qr ℝ F]
  {ι : Type*} [Fintype ι]
noncomputable def dp7 (q : F →L[ℝ] Qa ℝ ι)
    (φ : Qa ℝ (Fin n) → ℝ) (h : Qa ℝ (Fin n) → F) : ℝ :=
  letI : Ql (Qa ℝ (Fin n)) := borel _
  letI : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
  ∑ i, ∫ x, (φ x * q (h x) i) ^ 2
theorem wV5 (q : F →L[ℝ] Qa ℝ ι)
    (φ : Qa ℝ (Fin n) → ℝ) (h : Qa ℝ (Fin n) → F) :
    0 ≤ dp7 q φ h := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
theorem wX6
    [FiniteDimensional ℝ F]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (q : F →L[ℝ] Qa ℝ ι) (hq : Function.Injective q)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qn φ) (hφc : Qp φ) (hφU : tsupport φ ⊆ U)
    {f : ℕ → Qa ℝ (Fin n) → F}
    (hf : ∀ k, Qw ℝ ∞ (f k) U)
    (hbound : ax4 U f)
    (hL : Tendsto (fun k => dp7 q φ (f k)) atTop (𝓝 0))
    {x : Qa ℝ (Fin n)} (hx : φ x ≠ 0) :
    Tendsto (fun k => f k x) atTop (𝓝 0) := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
  have hxφ : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hx)
  obtain ⟨B, hB0, dqb⟩ :=
    isI hU f hf hbound hφc.isCompact hφU 0
  have hnorm (k : ℕ) (y : Qa ℝ (Fin n)) (hy : y ∈ tsupport φ) :
      ‖f k y‖ ≤ B := by
    simpa [norm_iteratedFDeriv_zero] using dqb k y hy
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨S⟩ := gF3 hU (fun k => f (ns k))
    (fun k => hf (ns k)) (by
      intro K hK hKU m
      obtain ⟨C, hC⟩ := hbound K hK hKU m
      exact ⟨C, hns.eventually hC⟩)
  have dOP := S.fl5 0 (tsupport φ) hφc.isCompact hφU
  have hval : Je (fun j => f (ns (S.subsequence j))) S.limit
      atTop (tsupport φ) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.uniformContinuous_eval_const
        (0 : Fin 0 → Qa ℝ (Fin n))).comp_tendstoUniformlyOn dOP
  have hE : Tendsto (fun j => dp7 q φ (f (ns (S.subsequence j))))
      atTop (𝓝 (dp7 q φ S.limit)) := by
    simpa [dp7] using
      wXT (μ := volume) hU q hφ hφc hφU
        (fun j => (hf (ns (S.subsequence j))).continuousOn) hB0
        (fun j y hy => hnorm (ns (S.subsequence j)) y hy)
        (fun y hy => hval.tendsto_at hy)
  have hE0 : Tendsto (fun j => dp7 q φ (f (ns (S.subsequence j))))
      atTop (𝓝 0) :=
    hL.comp (hns.comp S.ahP.tendsto_atTop)
  have cOU : dp7 q φ S.limit = 0 :=
    tendsto_nhds_unique hE hE0
  have wX7 : ∀ y, φ y ≠ 0 → (q ∘ S.limit) y = 0 :=
    (ptg hU
      (q.continuous.comp_continuousOn S.jQj.continuousOn)
      hφ hφc hφU).mp (by simpa [dp7] using cOU)
  have dOw : S.limit x = 0 :=
    hq ((wX7 x hx).trans q.map_zero.symm)
  refine ⟨S.subsequence, ?_⟩
  simpa [dOw] using hval.tendsto_at hxφ
theorem wX8
    [FiniteDimensional ℝ F]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (q : F →L[ℝ] Qa ℝ ι) (hq : Function.Injective q)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qn φ) (hφc : Qp φ) (hφU : tsupport φ ⊆ U)
    {f : ℕ → Qa ℝ (Fin n) → F}
    (hf : ∀ k, Qw ℝ ∞ (f k) U)
    (hbound : ax4 U f)
    (hL : Tendsto (fun k => dp7 q φ (f k)) atTop (𝓝 0))
    (m : ℕ) {K : Set (Qa ℝ (Fin n))}
    (hK : Qv K) (hKφ : K ⊆ {y | φ y ≠ 0}) :
    Je (fun k => iteratedFDeriv ℝ m (f k)) 0 atTop K := by
  let Ω : Set (Qa ℝ (Fin n)) := {y | φ y ≠ 0}
  have hΩ : IsOpen Ω := (isClosed_singleton.preimage hφ).isOpen_compl
  have hΩU : Ω ⊆ U := fun y hy =>
    hφU (subset_tsupport φ (Function.mem_support.mpr hy))
  have hpoint : ∀ y ∈ Ω, Tendsto (fun k => f k y) atTop (𝓝 0) :=
    fun y hy => wX6 hU q hq hφ hφc hφU hf hbound hL hy
  have hsmooth : ∀ᶠ k in atTop, Qw ℝ ∞ (f k) Ω :=
    Eventually.of_forall fun k => (hf k).mono hΩU
  have wX9 : ax4 Ω f :=
    fun A hA hAΩ l => hbound A hA (hAΩ.trans hΩU) l
  simpa [iteratedFDeriv_zero] using
    fTP hΩ hpoint hsmooth
      wX9 m hK hKφ
theorem wV6
    [FiniteDimensional ℝ F]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (q : F →L[ℝ] Qa ℝ ι) (hq : Function.Injective q)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qn φ) (hφc : Qp φ) (hφU : tsupport φ ⊆ U)
    {T : ℝ} {H : ℕ → ℝ → Qa ℝ (Fin n) → F}
    (hf : ∀ k t, t ∈ Icc (0 : ℝ) T → Qw ℝ ∞ (H k t) U)
    (hbound : ∀ K, Qv K → K ⊆ U → ∀ m : ℕ, ∃ M : ℝ,
      ∀ k t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (H k t) x‖ ≤ M)
    (hL : Je (fun k t => dp7 q φ (H k t))
      (fun _ => 0) atTop (Icc (0 : ℝ) T))
    (m : ℕ) {K : Set (Qa ℝ (Fin n))}
    (hK : Qv K) (hKφ : K ⊆ {y | φ y ≠ 0}) :
    ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (H k t) x‖ < ε := by
  intro ε hε
  by_contra aKA
  push Not at aKA
  have hfreq : ∃ᶠ k in atTop, ∃ t ∈ Icc (0 : ℝ) T, ∃ x ∈ K,
      ε ≤ ‖iteratedFDeriv ℝ m (H k t) x‖ :=
    frequently_atTop.mpr fun N => aKA N
  obtain ⟨js, hjs, wYa⟩ := exists_seq_forall_of_frequently hfreq
  choose t ht using wYa
  choose x hx using fun k => (ht k).2
  let g : ℕ → Qa ℝ (Fin n) → F := fun k => H (js k) (t k)
  have hfg : ∀ k, Qw ℝ ∞ (g k) U :=
    fun k => hf (js k) (t k) (ht k).1
  have wYb : ax4 U g := by
    intro A hA hAU l
    obtain ⟨M, hM⟩ := hbound A hA hAU l
    exact ⟨M, Eventually.of_forall fun k y hy => hM (js k) (t k) (ht k).1 y hy⟩
  have hLg : Tendsto (fun k => dp7 q φ (g k)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hL) δ hδ)
    filter_upwards [hjs.eventually (eventually_ge_atTop N)] with k hk
    simpa [g, dist_comm] using hN (js k) hk (t k) (ht k).1
  have nQ := wX8
    hU q hq hφ hφc hφU hfg wYb hLg m hK hKφ
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp nQ) ε hε)
  have hdist : ‖iteratedFDeriv ℝ m (g N) (x N)‖ < ε := by
    have := hN N le_rfl (x N) (hx N).1
    rwa [dist_comm, dist_eq_norm, Pi.zero_apply, sub_zero] at this
  exact (hx N).2.not_gt hdist
end PoincareMT.nD
end
section
open scoped ContDiff Topology BigOperators
open MeasureTheory Set PoincareMT.Proofs.M03
set_option maxHeartbeats 1800000 in
theorem wQy
    {n : ℕ} {I : Type*} [Fintype I]
    {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Jc ℝ 1 φ) (hφc : Qp φ)
    (hφV : tsupport φ ⊆ V) {lambda M CU CR : ℝ}
    (aaY : 0 < lambda) (hM : 0 ≤ M) (hCU : 0 ≤ CU) (hCR : 0 ≤ CR) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ a : Qa ℝ (Fin n) → Fin n → Fin n → ℝ,
      (∀ i j, Qw ℝ 1 (fun x => a x i j) V) →
      (∀ x ∈ tsupport φ, ∀ z : Fin n → ℝ,
        lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a x i j * z i * z j) →
      (∀ x ∈ tsupport φ, ∀ i j, |a x i j| ≤ M) →
      ∀ f : I → Qa ℝ (Fin n) → ℝ,
      (∀ i, Qw ℝ 2 (f i) V) →
      ∀ U : I → Qa ℝ (Fin n) → Fin n → ℝ,
      (∀ i j, Qw ℝ 1 (fun x => U i x j) V) →
      ∀ (eta : ℝ) (W v : I → Qa ℝ (Fin n) → ℝ),
      (∀ i, Qm (W i) V) →
      ∀ rho : Qa ℝ (Fin n) → ℝ, Qm rho V →
      (∀ x ∈ tsupport φ, 0 ≤ rho x) →
      (∀ x ∈ tsupport φ, (∑ i, f i x ^ 2) ≤ rho x) →
      (∀ x ∈ tsupport φ, (∑ i, ∑ j, (U i x j) ^ 2) ≤ CU * rho x) →
      (∀ x ∈ tsupport φ, (∑ i, 2 * f i x * W i x) ≤
        eta * (∑ i, ∑ j,
          (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) + CR * rho x) →
      (∀ i, ∀ x ∈ V, v i x =
        (∑ j, fderiv ℝ
          (fun y => ∑ k, a y j k * fderiv ℝ (f i) y (EuclideanSpace.single k 1))
          x (EuclideanSpace.single j 1)) +
        (∑ j, fderiv ℝ (fun y => U i y j) x (EuclideanSpace.single j 1)) + W i x) →
      (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) ≤
        C * (∫ x in tsupport φ, rho x) - (3 * lambda / 4 - eta) *
          (∑ i, ∫ x, φ x ^ 2 * ∑ j,
            (fderiv ℝ (f i) x (EuclideanSpace.single j 1)) ^ 2) := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qq (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  obtain ⟨C0, hC0, wX5⟩ := wX4 hφ hφc hM
  let CE := (2 / lambda) * C0
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  obtain ⟨CD, hCD, hdiv⟩ := lyC hV hφ hφc hφV
  obtain ⟨b, hb⟩ := hφc.exists_bound_of_continuousOn (hφ.continuous.pow 2).continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  have a34 (x) (hx : x ∈ tsupport φ) : φ x ^ 2 ≤ B :=
    (le_abs_self _).trans ((hb x hx).trans (le_max_left _ _))
  let cU := 1 + 1 / (4 * (lambda / 8))
  have hcU : 0 ≤ cU := by dsimp [cU]; positivity
  let C := 2 * (CE + CD) + (2 * cU * CU + CR) * B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro a ha eRe hab f hf U hU eta W v hW rho jD cOX hfs hUs hWs heq
  let e (j : Fin n) := EuclideanSpace.single j (1 : ℝ)
  let q (i : I) (x : Qa ℝ (Fin n)) (j : Fin n) :=
    ∑ k, a x j k * fderiv ℝ (f i) x (e k)
  let El (i : I) (x : Qa ℝ (Fin n)) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y => q i y j) x (e j)
  let Di (i : I) (x : Qa ℝ (Fin n)) :=
    φ x ^ 2 * f i x * ∑ j, fderiv ℝ (fun y => U i y j) x (e j)
  let Re (i : I) (x : Qa ℝ (Fin n)) :=
    φ x ^ 2 * (2 * f i x * W i x)
  let Gr (i : I) (x : Qa ℝ (Fin n)) :=
    φ x ^ 2 * ∑ j, (fderiv ℝ (f i) x (e j)) ^ 2
  let Fl (i : I) (x : Qa ℝ (Fin n)) := φ x ^ 2 * ∑ j, (U i x j) ^ 2
  let Z (x : Qa ℝ (Fin n)) := φ x ^ 2 * rho x
  have amm (Q : Qa ℝ (Fin n) → ℝ) (hQ : Qm Q V)
      (hzero : ∀ x ∉ tsupport φ, Q x = 0) : Integrable Q := by
    have hQc : Qp Q := by
      apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
    have dSs : Qn Q := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ V
      · exact hQ.continuousAt (hV.mem_nhds hx)
      · apply (show ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x from
          continuousAt_const).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
          (show x ∉ tsupport φ from fun h => hx (hφV h))] with y hy
        exact hzero y hy
    exact dSs.integrable_of_hasCompactSupport hQc
  have hpartial (i : I) (j : Fin n) : Qw ℝ 1
      (fun x => fderiv ℝ (f i) x (e j)) V :=
    ((hf i).fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : I) (j : Fin n) : Qw ℝ 1 (fun x => q i x j) V :=
    ContDiffOn.sum (fun k _ => (ha j k).mul (hpartial i k))
  have hEl (i : I) : Integrable (El i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hq i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx => by simp [El, image_eq_zero_of_notMem_tsupport hx])
  have hDi (i : I) : Integrable (Di i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul (hf i).continuousOn).mul
      (continuousOn_finsetSum _ (fun j _ =>
        ((hU i j).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const)))
    (fun x hx => by simp [Di, image_eq_zero_of_notMem_tsupport hx])
  have hRe (i : I) : Integrable (Re i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      ((continuousOn_const.mul (hf i).continuousOn).mul (hW i)))
    (fun x hx => by simp [Re, image_eq_zero_of_notMem_tsupport hx])
  have hGr (i : I) : Integrable (Gr i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ => (hpartial i j).continuousOn.pow 2)))
    (fun x hx => by simp [Gr, image_eq_zero_of_notMem_tsupport hx])
  have hFl (i : I) : Integrable (Fl i) := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun j _ => (hU i j).continuousOn.pow 2)))
    (fun x hx => by simp [Fl, image_eq_zero_of_notMem_tsupport hx])
  have hZ : Integrable Z := amm _
    ((hφ.continuous.continuousOn.pow 2).mul jD)
    (fun x hx => by simp [Z, image_eq_zero_of_notMem_tsupport hx])
  have d49 : IntegrableOn rho (tsupport φ) :=
    ContinuousOn.integrableOn_compact hφc (jD.mono hφV)
  have hfi (i : I) : IntegrableOn (fun x => f i x ^ 2) (tsupport φ) :=
    ContinuousOn.integrableOn_compact hφc (((hf i).continuousOn.pow 2).mono hφV)
  let G := ∑ i, ∫ x, Gr i x
  let H := ∑ i, ∫ x in tsupport φ, f i x ^ 2
  let Rho := ∫ x in tsupport φ, rho x
  have hH : H ≤ Rho := by
    dsimp only [H, Rho]
    rw [← integral_finsetSum _ (fun i _ => hfi i)]
    exact setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hfi i))
      d49 (isClosed_tsupport φ).measurableSet hfs
  have fLr : (∫ x, Z x) ≤ B * Rho := by
    have hi := d49.integrable_indicator (isClosed_tsupport φ).measurableSet
    have hpoint (x) : Z x ≤ B * (tsupport φ).indicator rho x := by
      by_cases hx : x ∈ tsupport φ
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (a34 x hx) (cOX x hx)
      · simp [Z, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono hZ (hi.const_mul B) hpoint
    simpa only [integral_const_mul, integral_indicator (isClosed_tsupport φ).measurableSet,
      Rho] using h
  have fEI : (∑ i, ∫ x, Fl i x) ≤ CU * ∫ x, Z x := by
    have hpoint (x) : (∑ i, Fl i x) ≤ CU * Z x := by
      by_cases hx : x ∈ tsupport φ
      · have h := mul_le_mul_of_nonneg_left (hUs x hx) (sq_nonneg (φ x))
        simpa only [Fl, Z, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using h
      · simp [Fl, Z, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => hFl i))
      (hZ.const_mul CU) hpoint
    simpa only [integral_finsetSum _ (fun i _ => hFl i), integral_const_mul] using h
  have eOk : (∑ i, ∫ x, Re i x) ≤ eta * G + CR * ∫ x, Z x := by
    have hpoint (x) : (∑ i, Re i x) ≤ eta * (∑ i, Gr i x) + CR * Z x := by
      by_cases hx : x ∈ tsupport φ
      · have h := mul_le_mul_of_nonneg_left (hWs x hx) (sq_nonneg (φ x))
        simpa only [Re, Gr, Z, e, mul_add, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm] using h
      · simp [Re, Gr, Z, image_eq_zero_of_notMem_tsupport hx]
    have h := integral_mono (integrable_finsetSum _ (fun i _ => hRe i))
      (((integrable_finsetSum _ (fun i _ => hGr i)).const_mul _).add
        (hZ.const_mul CR)) hpoint
    simpa only [Pi.add_apply, integral_finsetSum _ (fun i _ => hRe i), integral_add
      ((integrable_finsetSum _ (fun i _ => hGr i)).const_mul eta)
      (hZ.const_mul CR), integral_const_mul,
      integral_finsetSum _ (fun i _ => hGr i), G] using h
  have lyO : (∑ i, ∫ x, El i x) ≤ -(lambda / 2) * G + CE * H := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      wX3 hV ha hφ hφc hφV aaY eRe
        (wX5 a hab) (hf i))
    simpa only [El, q, Gr, e, G, H, CE, Finset.sum_add_distrib, Finset.mul_sum] using h
  have lyP : (∑ i, ∫ x, Di i x) ≤ lambda / 8 * G + CD * H +
      cU * (∑ i, ∫ x, Fl i x) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      hdiv (lambda / 8) (by positivity) (f i) ((hf i).of_le (by norm_num))
        (U i) (hU i))
    simpa only [Di, Gr, Fl, e, G, H, cU,
      Finset.sum_add_distrib, Finset.mul_sum] using h
  have ikj : (∑ i, ∫ x, 2 * φ x ^ 2 * f i x * v i x) =
      2 * (∑ i, ∫ x, El i x) + 2 * (∑ i, ∫ x, Di i x) +
        (∑ i, ∫ x, Re i x) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hsum : Integrable (fun x => 2 * El i x + 2 * Di i x) :=
      ((hEl i).const_mul 2).add ((hDi i).const_mul 2)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hEl i).const_mul 2) ((hDi i).const_mul 2),
      ← integral_add hsum (hRe i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [heq i x (hφV hx)]
      dsimp only [El, Di, Re, q, e]
      ring
    · simp [El, Di, Re, image_eq_zero_of_notMem_tsupport hx]
  rw [ikj]
  change _ ≤ C * Rho - (3 * lambda / 4 - eta) * G
  have hHF := mul_le_mul_of_nonneg_left hH
    (show 0 ≤ 2 * (CE + CD) by positivity)
  have hUF := mul_le_mul_of_nonneg_left fEI (show 0 ≤ 2 * cU by positivity)
  have hZF := mul_le_mul_of_nonneg_left fLr
    (show 0 ≤ 2 * cU * CU + CR by positivity)
  dsimp only [C]
  nlinarith only [lyO, lyP, eOk, hHF, hUF, hZF]
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem lO4 {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [T3Space M] [CompactSpace M] (g : RiemannianMetric n M) : mC g := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  change Qu M
  infer_instance
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M] [T3Space M]
@[instance_reducible] noncomputable def btQ (g : RiemannianMetric n M) :
    PseudoEMetricSpace M :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  (EMetricSpace.ofRiemannianMetric (𝓡 n) M).toPseudoEMetricSpace
theorem lOP (g : RiemannianMetric n M) :
    g.btQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : Qc M) := rfl
theorem lOQ (g : RiemannianMetric n M) (x y : M) :
    g.btQ.edist x y = g.edist x y := rfl
theorem wT2 (g : RiemannianMetric n M) :
    mC g ↔ @CompleteSpace M g.btQ.toUniformSpace := Iff.rfl
theorem jPT
    [PreconnectedSpace M] (g h : RiemannianMetric n M) (p : M)
    (hg : mC g) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x (v : Qb (𝓡 n) x), g.cV x v ≤ C * h.cV x v) :
    mC h := by
  rw [wT2] at hg ⊢
  apply Poincare.ibk
    g.btQ h.btQ p hg
  · rw [lOP, lOP]
    exact continuous_id
  · have hpc : @PreconnectedSpace M
        h.btQ.toUniformSpace.toTopologicalSpace := by
      rw [lOP]
      infer_instance
    exact fun x => @Poincare.cOd M h.btQ hpc x p
  · intro R
    let r : ℝ := R + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hR : (R : ℝ≥0∞) < ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (by dsimp [r]; linarith)
    have hmem (z : M) (hz : h.btQ.edist z p ≤ R) :
        z ∈ h.ball p r := by
      change h.edist p z < ENNReal.ofReal r
      rw [← lOQ, h.btQ.edist_comm]
      exact hz.trans_lt hR
    refine ⟨Real.toNNReal C, fun x y hx hy => ?_⟩
    rw [lOQ, lOQ]
    change g.edist x y ≤ ENNReal.ofReal C * h.edist x y
    exact fDc h g p r C hr hC
      (fun z _ v => hbound z v) (hmem x hx) (hmem y hy)
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (aol)
end PoincareMT.M13
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (homothety_ball_image)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (dkN)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (aUb)
end PoincareMT.M13
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem wPW (g : RiemannianMetric n M)
    (a : M) {H : Set (Qa ℝ (Fin n))} (hH : Qv H)
    (hHt : H ⊆ (extChartAt (𝓡 n) a).target) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ K : ℝ, 1 ≤ K ∧ ∀ y ∈ H,
      ‖y‖ ≤ K ∧
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j
        (g.c7 (extChartAt (𝓡 n) a).symm) y‖ ≤ K) ∧
      (∀ v : Qa ℝ (Fin n), b * ‖v‖ ^ 2 ≤
        g.c7 (extChartAt (𝓡 n) a).symm y v v) := by
  classical
  let c := extChartAt (𝓡 n) a
  let B := g.c7 c.symm
  have hs : Qw ℝ ∞ B c.target := g.apf a
  have hpos (y : Qa ℝ (Fin n)) (hy : y ∈ H)
      (v : Qa ℝ (Fin n)) (hv : v ≠ 0) : 0 < B y v v := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) c.symm y).IsInvertible := by
      simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        isInvertible_mfderivWithin_extChartAt_symm (hHt hy)
    apply g.pos
    intro hz
    apply hv
    apply hi.injective
    rw [map_zero]
    convert! hz using 1
  obtain ⟨b, hb, nW⟩ := bVW hH
    (hs.continuousOn.mono hHt) hpos
  obtain ⟨K0, hK0⟩ := hH.exists_bound_of_continuousOn continuousOn_id
  have hfinite (j : Fin (m + 1)) : ∃ C : ℝ,
      ∀ y ∈ H, ‖iteratedFDeriv ℝ (j : ℕ) B y‖ ≤ C :=
    hH.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv hs (isOpen_extChartAt_target a)
        (by exact_mod_cast le_top)).mono hHt)
  choose K hK using hfinite
  obtain ⟨K1, hK1⟩ := Finite.exists_le K
  refine ⟨b, hb, max 1 (max K0 K1), le_max_left _ _, ?_⟩
  intro y hy
  refine ⟨(hK0 y hy).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_,
    nW y hy⟩
  intro j hj
  exact ((hK ⟨j, by omega⟩ y hy).trans (hK1 ⟨j, by omega⟩)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter Set
universe u
namespace PoincareMT.bY
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
lemma zo6
    {k : ℕ} {T W : ℝ → r6 n M k} {t : ℝ}
    (hT : ∀ s, vX (T s))
    (hreg : ∀ (y : M) (X : Fin k → (z : M) → Qb (𝓡 n) z),
      (∀ i, Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (X i)) y) →
      Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => T p.1 p.2 (fun i => X i p.2)) (t, y))
    (hW : ∀ (y : M) (z : Fin k → Qb (𝓡 n) y),
      Qy (fun s => T s y z) (W t y z) t) :
    vX (W t) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin k ↦ Qb (𝓡 n) x) ℝ :=
      { toFun := W t x
        map_update_add' {kVJ} := by
          intro v i p q
          have hEq : (fun s : ℝ => T s x (Function.update v i (p + q))) =
              (fun s : ℝ => T s x (Function.update v i p)) +
                (fun s : ℝ => T s x (Function.update v i q)) := by
            funext s
            obtain ⟨B, hB⟩ := (hT s).1 x
            change T s x (Function.update v i (p + q)) =
              T s x (Function.update v i p) + T s x (Function.update v i q)
            rw [hB, hB, hB, B.map_update_add]
          have hl := hW x (Function.update v i (p + q))
          have hr := (hW x (Function.update v i p)).add
            (hW x (Function.update v i q))
          have hr' := hr.congr_of_eventuallyEq
            (Eventually.of_forall (fun s => congrFun hEq s))
          exact hl.unique hr'
        map_update_smul' {kVJ} := by
          intro v i c p
          have hEq : (fun s : ℝ => T s x (Function.update v i (c • p))) =
              c • (fun s : ℝ => T s x (Function.update v i p)) := by
            funext s
            obtain ⟨B, hB⟩ := (hT s).1 x
            change T s x (Function.update v i (c • p)) =
              c * T s x (Function.update v i p)
            rw [hB, hB, B.map_update_smul]
            simp [smul_eq_mul]
          have hl := hW x (Function.update v i (c • p))
          have hr := (hW x (Function.update v i p)).const_smul c
          have hr' := hr.congr_of_eventuallyEq
            (Eventually.of_forall (fun s => congrFun hEq s))
          exact hl.unique hr' }
    exact ⟨A, fun v => rfl⟩
  · intro U hU X hX x hx
    have hXx (i : Fin k) :
        Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
          (T% (X i)) x :=
      (hX i).contMDiffAt (hU.mem_nhds hx)
    have hsp := hreg x X hXx
    have zo7 : (fun y : M => deriv (fun s => T s y (fun i => X i y)) t) =
        (fun y => W t y (fun i => X i y)) := by
      funext y
      exact (hW y (fun i => X i y)).deriv
    have hcont := Poincare.Manifold.cNZ hsp
    change Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => deriv (fun s => T s p.2 (fun i => X i p.2)) p.1) (t, x) at hcont
    have iGg := hcont.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    change Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => deriv (fun s => T s y (fun i => X i y)) t) x at iGg
    rw [zo7] at iGg
    exact iGg.contMDiffWithinAt
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.ahq
theorem yKC (q : aZ) :
    ∃ r d a : ℝ, 0 < r ∧ 0 < d ∧ 0 < a ∧
      ∀ p : n6,
        p.1 ∈ Metric.ball ((chartAt (Qa ℝ (Fin 2)) q) q) r →
        p.1 ∈ (chartAt (Qa ℝ (Fin 2)) q).target ∧
        ∀ A : Matrix (Fin 3) (Fin 3) ℝ,
          (∀ i j, |A i j - ab6 0
              (chartAt (Qa ℝ (Fin 2)) q) p i j| ≤
            d * Real.sqrt (ab6 0
              (chartAt (Qa ℝ (Fin 2)) q) p i i) *
              Real.sqrt (ab6 0
                (chartAt (Qa ℝ (Fin 2)) q) p j j)) →
          a ≤ Real.sqrt A.det := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let p0 : n6 := (c q, 0)
  let G0 := ab6 0 c p0
  have hcq : c q ∈ c.target := c.map_source (mem_chart_source _ _)
  have hG0 : G0.PosDef := iol 0 (by norm_num) q p0 hcq
  have hJ : 0 < Real.sqrt G0.det := Real.sqrt_pos.2 hG0.det_pos
  obtain ⟨eta, jh, bgT⟩ := Matrix.yJZ G0 hJ
  let L : ℝ := 1 + ∑ i : Fin 3, |G0 i i|
  have hsum : 0 ≤ ∑ i : Fin 3, |G0 i i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hL : 0 < L := by dsimp [L]; linarith
  have hcont : ContinuousAt (fun x : Qa ℝ (Fin 2) =>
      ab6 0 c (x, 0)) (c q) :=
    (yKD 0 q (p := p0) hcq).comp
      (f := fun x : Qa ℝ (Fin 2) => (x, (0 : ℝ)))
      (continuousAt_id.prodMk continuousAt_const)
  have yKE : 0 < min (eta / 2) 1 := lt_min (half_pos jh) zero_lt_one
  obtain ⟨s, hs, iJ⟩ := (Metric.continuousAt_iff
    (α := Qa ℝ (Fin 2)) (β := Fin 3 → Fin 3 → ℝ)).mp hcont _ yKE
  obtain ⟨t, ht, htarget⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds hcq)
  refine ⟨min s t, eta / (2 * L), Real.sqrt G0.det / 2,
    lt_min hs ht, div_pos jh (mul_pos (by norm_num) hL), half_pos hJ, ?_⟩
  intro p hp
  have hps : dist p.1 (c q) < s := (Metric.mem_ball.mp hp).trans_le (min_le_left _ _)
  have hpt : p.1 ∈ c.target :=
    htarget ((Metric.mem_ball.mp hp).trans_le (min_le_right _ _))
  refine ⟨hpt, ?_⟩
  have lZ (i j : Fin 3) :
      |ab6 0 c p i j - G0 i j| < min (eta / 2) 1 := by
    have o9 := dist_le_pi_dist
      (show Fin 3 → Fin 3 → ℝ from ab6 0 c (p.1, 0)) G0 i
    have hinner := dist_le_pi_dist
      (ab6 0 c (p.1, 0) i) (G0 i) j
    have hi := (hinner.trans o9).trans_lt (iJ hps)
    rw [Real.dist_eq] at hi
    simpa only [yKF] using hi
  have hdiag (i : Fin 3) : ab6 0 c p i i ≤ L := by
    have he := (abs_lt.mp ((lZ i i).trans_le (min_le_right _ _))).2
    have hi : |G0 i i| ≤ ∑ j : Fin 3, |G0 j j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (G0 j j)) (Finset.mem_univ i)
    have hi0 := le_abs_self (G0 i i)
    dsimp [L]
    linarith
  intro A hA
  apply bgT A
  intro i j
  have yT : Real.sqrt (ab6 0 c p i i) *
      Real.sqrt (ab6 0 c p j j) ≤ L := by
    calc
      _ ≤ Real.sqrt L * Real.sqrt L := mul_le_mul
        (Real.sqrt_le_sqrt (hdiag i)) (Real.sqrt_le_sqrt (hdiag j))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = L := Real.mul_self_sqrt hL.le
  have yJ : |A i j - ab6 0 c p i j| ≤ eta / 2 := by
    calc
      _ ≤ eta / (2 * L) * Real.sqrt (ab6 0 c p i i) *
          Real.sqrt (ab6 0 c p j j) := hA i j
      _ = eta / (2 * L) * (Real.sqrt (ab6 0 c p i i) *
          Real.sqrt (ab6 0 c p j j)) := mul_assoc _ _ _
      _ ≤ eta / (2 * L) * L := mul_le_mul_of_nonneg_left yT
        (div_nonneg jh.le (mul_nonneg (by norm_num) hL.le))
      _ = eta / 2 := by field_simp
  have oq := ((lZ i j).trans_le (min_le_left _ _)).le
  calc
    |A i j - G0 i j| ≤ |A i j - ab6 0 c p i j| +
        |ab6 0 c p i j - G0 i j| := abs_sub_le _ _ _
    _ ≤ eta := by linarith
end PoincareMT.ahq
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.ahq
noncomputable def wP :
    Qa ℝ (Fin 3) ≃L[ℝ] n6 :=
  EuclideanSpace.finAddEquivProd.trans
    ((ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin 2))).prodCongr
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)))
theorem iCX (x : Qa ℝ (Fin 3)) :
    wP x = (WithLp.toLp 2 ![x 0, x 1], x 2) := by
  apply Prod.ext
  · ext i
    fin_cases i <;> rfl
  · rfl
theorem cTh (i : Fin 3) :
    wP (EuclideanSpace.basisFun (Fin 3) ℝ i) =
      oK i := by
  rw [iCX]
  fin_cases i
  · apply Prod.ext
    · ext j
      fin_cases j <;> simp [oK, EuclideanSpace.basisFun_apply]
    · simp [oK, EuclideanSpace.basisFun_apply]
  · apply Prod.ext
    · ext j
      fin_cases j <;> simp [oK, EuclideanSpace.basisFun_apply]
    · simp [oK, EuclideanSpace.basisFun_apply]
  · simp [oK, EuclideanSpace.basisFun_apply]
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
def gLo (N : d9 g) :
    Qt e8 M where
  toFun := N.cO
  invFun := N.dD
  source := univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹
  target := N.carrier
  map_source' := by
    intro z hz
    have h := (N.coordinate (z.1, ⟨z.2, hz.2⟩)).property
    simpa only [N.cO_eq] using h
  map_target' := N.aa3
  left_inv' := by
    intro z hz
    have h := N.dD_left (z.1, ⟨z.2, hz.2⟩)
    simpa only [N.cO_eq] using h
  right_inv' := by
    intro x hx
    have h := congrArg Subtype.val (N.dD_right x hx)
    simpa only [N.cO_eq] using h
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.rO
  continuousOn_toFun := N.acz.continuousOn
  continuousOn_invFun := N.afX.continuousOn
theorem meH (N : d9 g) (a b : ℝ)
    (ha : -N.epsilon⁻¹ ≤ a) (hb : b ≤ N.epsilon⁻¹) :
    gLo N '' (univ ×ˢ Ioo a b) = N.region a b := by
  let e := gLo N
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzs : z ∈ e.source := ⟨mem_univ _, ha.trans_lt hz.2.1, hz.2.2.trans_le hb⟩
    refine ⟨e.map_source hzs, ?_⟩
    change a < (e.symm (e z)).2 ∧ (e.symm (e z)).2 < b
    rw [e.left_inv hzs]
    exact hz.2
  · intro hx
    exact ⟨e.symm x, ⟨mem_univ _, hx.2⟩, e.right_inv hx.1⟩
noncomputable def c3x (N : d9 g) (q : aZ) :
    Qt (Qa ℝ (Fin 3)) M :=
  (wP.toHomeomorph.toOpenPartialHomeomorph.trans
    ((chartAt (Qa ℝ (Fin 2)) q).symm.prod
      (OpenPartialHomeomorph.refl ℝ))).trans (gLo N)
theorem j0w (N : d9 g) (q : aZ) :
    (c3x N q).source = wP ⁻¹'
      ((chartAt (Qa ℝ (Fin 2)) q).target ×ˢ
        Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) := by
  ext x
  simp [c3x, gLo]
theorem p7j (N : d9 g) (q : aZ) :
    Qf (𝓡 3) (𝓡 3) ∞ (c3x N q)
      (c3x N q).source := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  intro x hx
  have hx0 : (wP x).1 ∈ c.target ∧
      (wP x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    simpa only [j0w, mem_preimage, mem_prod] using hx
  have fO : Qh (𝓡 3) (𝓡 2) ∞
      (fun y => (wP y).1) x :=
    (contDiff_fst.comp wP.contDiff).contMDiff.contMDiffAt
  have kJ : Qh (𝓡 3) 𝓘(ℝ, ℝ) ∞
      (fun y => (wP y).2) x :=
    (contDiff_snd.comp wP.contDiff).contMDiff.contMDiffAt
  have hcs : Qh (𝓡 2) (𝓡 2) ∞ c.symm (wP x).1 :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hx0.1)
  have hpair := (hcs.comp x fO).prodMk kJ
  have hN : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO
      (c.symm (wP x).1, (wP x).2) :=
    N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hx0.2⟩)
  exact (hN.comp x hpair).contMDiffWithinAt
theorem yKQ
    (N : d9 g) (q : aZ) :
    Qf (𝓡 3) (𝓡 3) ∞ (c3x N q).symm
      (c3x N q).target := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  intro y hy
  have hy0 : y ∈ N.carrier ∧ (N.dD y).1 ∈ c.source := by
    simpa [c3x, gLo] using hy
  have hi : Qh (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ N.dD y :=
    N.afX.contMDiffAt (N.rO.mem_nhds hy0.1)
  have hc : Qh (𝓡 2) (𝓡 2) ∞ c (N.dD y).1 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hy0.2)
  have hpair := (hc.comp y hi.fst).prodMk_space hi.snd
  exact (wP.symm.contDiff.contMDiff.contMDiffAt.comp y
    hpair).contMDiffWithinAt
end PoincareMT.ahq
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace Poincare.ODE.Jacobi
private theorem trw (a b : ℝ) :
    (∫ t in (0 : ℝ)..1, a * (1 - 2 * t) ^ 2 - b * (t * (1 - t)) ^ 2) =
      a / 3 - b / 30 := by
  have hi (j : ℕ) : Qx (fun t : ℝ => t ^ j) volume 0 1 :=
    (continuous_id.pow j).intervalIntegrable _ _
  have hid : (∫ t in (0 : ℝ)..1, (4 * a) * t) = 2 * a := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num
    ring
  calc
    _ = ∫ t in (0 : ℝ)..1,
        a - (4 * a) * t + (4 * a - b) * t ^ 2 + (2 * b) * t ^ 3 - b * t ^ 4 := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub
        (by apply Continuous.intervalIntegrable; fun_prop) ((hi 4).const_mul b),
        intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop) ((hi 3).const_mul (2 * b)),
        intervalIntegral.integral_add
        (by apply Continuous.intervalIntegrable; fun_prop) ((hi 2).const_mul (4 * a - b)),
        intervalIntegral.integral_sub intervalIntegrable_const
          (by apply Continuous.intervalIntegrable; fun_prop)]
      rw [hid]
      simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_pow]
      norm_num
      ring
theorem trx {n : ℕ}
    {R : ℝ → Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    {k : ℝ} (hR : Qm R (Icc 0 1))
    (htrace : ∀ t ∈ Icc (0 : ℝ) 1,
      k ≤ LinearMap.trace ℝ (Qa ℝ (Fin n)) (R t).toLinearMap)
    (hindex : ∀ i : Fin n, 0 ≤ aXM R 0 1
      (crU (EuclideanSpace.basisFun (Fin n) ℝ i))
      (cZa (EuclideanSpace.basisFun (Fin n) ℝ i))
      (crU (EuclideanSpace.basisFun (Fin n) ℝ i))
      (cZa (EuclideanSpace.basisFun (Fin n) ℝ i))) :
    k ≤ 10 * (n : ℝ) := by
  classical
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let f := fun i : Fin n => a0m R
    (crU (e i)) (cZa (e i))
    (crU (e i)) (cZa (e i))
  have hint (i : Fin n) : Qx (f i) volume 0 1 := by
    apply djS <;> rw [uIcc_of_le zero_le_one]
    exacts [hR, (jns _).continuousOn,
      (jnt _).continuousOn, (jns _).continuousOn,
      (jnt _).continuousOn]
  have hsum (t : ℝ) : (∑ i : Fin n, f i t) =
      (n : ℝ) * (1 - 2 * t) ^ 2 - (t * (1 - t)) ^ 2 *
        LinearMap.trace ℝ (Qa ℝ (Fin n)) (R t).toLinearMap := by
    simp only [f, a0m, crU, bbV,
      cZa, bmj, real_inner_smul_left, real_inner_smul_right,
      map_smul, Finset.sum_sub_distrib]
    have he (i : Fin n) : inner ℝ (e i) (e i) = 1 := by
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
    simp only [he, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [LinearMap.trace_eq_sum_inner _ e]
    simp only [ContinuousLinearMap.coe_coe, real_inner_comm (e _) (R _ _)]
    ring
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, ∑ i : Fin n, f i t := by
    rw [intervalIntegral.integral_finsetSum fun i _ => hint i]
    exact Finset.sum_nonneg fun i _ => hindex i
  have j4 : (∫ t in (0 : ℝ)..1, ∑ i : Fin n, f i t) ≤
      (n : ℝ) / 3 - k / 30 := by
    rw [← trw (n : ℝ) k]
    apply intervalIntegral.integral_mono_on zero_le_one
      (by
        convert (IntervalIntegrable.sum Finset.univ fun i _ => hint i) using 1
        · rfl
        · ext t
          simp)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    rw [hsum]
    nlinarith [mul_le_mul_of_nonneg_left (htrace t ht) (sq_nonneg (t * (1 - t)))]
  linarith
end Poincare.ODE.Jacobi
end
end
section
noncomputable section
open scoped BigOperators
namespace PoincareMT.RiemannianMetric
variable {m : ℕ} {E : Type*} [Qi E] [Ji ℝ E]
theorem jnQ
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (Qa ℝ (Fin (m + 1))), b 0 = θ := by
  have ho : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ => θ)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hθ
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 0 (by simp)⟩
theorem tvm
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E) (t : ℝ)
    (hrad : A (b 0) = t • b 0) :
    (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).det =
      t * ((LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).submatrix
        Fin.succ Fin.succ).det := by
  have hcol (i : Fin (m + 1)) :
      LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap i 0 =
        if i = 0 then t else 0 := by
    simp [LinearMap.toMatrix_apply, hrad]
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hcol]
theorem tvn
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) (A : E →L[ℝ] E)
    (hA : LinearMap.IsSymmetric A.toLinearMap) :
    ((LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap).submatrix
      Fin.succ Fin.succ).IsSymm := by
  have h := (LinearMap.isHermitian_toMatrix_iff b).mpr hA
  rw [Matrix.isHermitian_iff_isSymm] at h
  exact h.submatrix _
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open PoincareMT Filter Set
open scoped ContDiff Topology Manifold Bundle
namespace Poincare.Geometry.Riemannian.Convexity
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def fDL (D : aO g) (f : M → ℝ)
    (x : M) : Qb (𝓡 n) x :=
  -(g.inner x (D.gradient f x) (D.gradient f x))⁻¹ • D.gradient f x
theorem n9h (D : aO g)
    {f : M → ℝ} {x : M} (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (l7 : g.inner x (D.gradient f x) (D.gradient f x) ≠ 0) :
    Qh (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (fDL D f)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have oR := D.aH7 hf
  have hpair : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (D.gradient f y) (D.gradient f y)) x :=
    oR.inner_bundle oR
  exact (((contDiffAt_inv ℝ l7).contMDiffAt.comp x hpair).neg).smul_section oR
theorem nSj
    (D : aO g) {f a : M → ℝ} {x : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x)
    (ha : Qk (𝓡 n) 𝓘(ℝ, ℝ) a x)
    (v : Qb (𝓡 n) x) (hv : mvfderiv (𝓡 n) f x v = 0) :
    g.inner x (D.connection (fun y => a y • D.gradient f y) x v) v =
      a x * D.k8 f x v v := by
  have oR := (D.aH7 hf).mdifferentiableAt (by simp)
  have glX := D.connection.isCovariantDerivativeOn.leibniz oR ha
  have he := congrArg (fun A => g.inner x (A v) v) glX
  simpa only [Pi.smul_def', Pi.smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_apply,
    smul_eq_mul, D.aha, hv, mul_zero, add_zero, zero_add,
    D.aHf hf] using he
theorem sH9
    {q q' : ℝ → ℝ} {a b c : ℝ}
    (hq : Qm q (Icc a b))
    (hq' : ∀ t ∈ Ico a b, Qy q (q' t) t)
    (hbound : ∀ t ∈ Ico a b, q' t ≤ -2 * c * q t) :
    ∀ t ∈ Icc a b, q t ≤ q a * Real.exp (-2 * c * (t - a)) := by
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (f := q) (f' := q') (δ := q a) (K := -2 * c) (ε := 0) hq
    (fun t ht r hr => (hq' t ht).hasDerivWithinAt.liminf_right_slope_le hr)
    le_rfl (by simpa only [add_zero] using hbound)
  simpa only [gronwallBound_ε0] using h
end Poincare.Geometry.Riemannian.Convexity
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nZo
    (g : RiemannianMetric n M) (p : M)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {R r a : ℝ} (hr : 0 < r) (hrR : 3 * r ≤ R) (ha : 0 < a)
    (hsource : Φ.source = Metric.ball 0 R) (htarget : Φ.target = g.ball p R)
    (hdist : ∀ x ∈ Metric.ball 0 R, g.edist p (Φ x) = ENNReal.ofReal ‖x‖)
    (jG : ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      a * ‖v‖ ^ 2 ≤ g.c7 Φ x v v)
    {x y : Qa ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 r) (hy : y ∈ Metric.ball 0 r) :
    EDist.edist x y ≤ ENNReal.ofReal ((Real.sqrt a)⁻¹) * g.edist (Φ x) (Φ y) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K : ℝ≥0 := ⟨(Real.sqrt a)⁻¹, (inv_pos.mpr (Real.sqrt_pos.mpr ha)).le⟩
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hK : 0 < K := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hcast : (r' : ℝ≥0∞) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have h3 : 3 * (r' : ℝ≥0∞) = ENNReal.ofReal (3 * r) := by
    rw [hcast, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hD : Φ.toOpenPartialHomeomorph.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨Φ.mdifferentiableOn (by simp), Φ.symm.mdifferentiableOn (by simp)⟩
  have ht (q : M) (hq : g.edist p q < 3 * (r' : ℝ≥0∞)) : q ∈ Φ.target := by
    rw [htarget]
    rw [h3] at hq
    exact hq.trans_le (ENNReal.ofReal_le_ofReal hrR)
  have yQ (q : M) (hq : g.edist p q < 3 * (r' : ℝ≥0∞)) :
      Φ.symm q ∈ Metric.ball 0 (3 * r) := by
    have hqt := ht q hq
    have hw : Φ.symm q ∈ Metric.ball 0 R := hsource ▸ Φ.map_target hqt
    have heq := hdist (Φ.symm q) hw
    have hright : Φ (Φ.symm q) = q := Φ.right_inv hqt
    rw [hright] at heq
    rw [heq, h3] at hq
    simpa only [Metric.mem_ball, dist_zero_right] using
      (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 3 * r)).mp hq
  have hbound (q : M) (hq : g.edist p q < 3 * (r' : ℝ≥0∞)) :
      ‖mfderiv (𝓡 n) (𝓡 n) Φ.symm q‖ₑ ≤ K := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro v
    have hinv : mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm q)
        (mfderiv (𝓡 n) (𝓡 n) Φ.symm q v) = v := by
      have hh := hD.comp_symm_deriv (ht q hq)
      exact congrArg (fun L => L v) hh
    have hh := Real.sqrt_le_sqrt
      (jG (Φ.symm q) (yQ q hq) (mfderiv (𝓡 n) (𝓡 n) Φ.symm q v))
    rw [Real.sqrt_mul ha.le, Real.sqrt_sq (norm_nonneg _)] at hh
    change Real.sqrt a * ‖mfderiv (𝓡 n) (𝓡 n) Φ.symm q v‖ ≤
      g.cV (Φ (Φ.symm q))
        (mfderiv (𝓡 n) (𝓡 n) Φ (Φ.symm q)
          (mfderiv (𝓡 n) (𝓡 n) Φ.symm q v)) at hh
    have hright : Φ (Φ.symm q) = q := Φ.right_inv (ht q hq)
    rw [hinv] at hh
    have hh' : Real.sqrt a * ‖mfderiv (𝓡 n) (𝓡 n) Φ.symm q v‖ ≤
        g.cV q v := by
      exact hh.trans_eq (congrArg
        (fun z => g.cV z (v : Qa ℝ (Fin n))) hright)
    change ‖mfderiv (𝓡 n) (𝓡 n) Φ.symm q v‖ ≤ (Real.sqrt a)⁻¹ * g.cV q v
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mpr (by simpa only [mul_comm] using hh')
  have hrR' : r ≤ R := by linarith
  have cQ (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 r) :
      g.edist p (Φ z) < (r' : ℝ≥0∞) := by
    rw [hdist z (Metric.ball_subset_ball hrR' hz), hcast]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hh := Poincare.kOJ
    (I := 𝓡 n) (f := Φ.symm) hK
    (fun q hq => (Φ.symm.contMDiffOn.contMDiffAt
      (Φ.open_target.mem_nhds (ht q hq))).of_le (by simp))
    hbound (cQ x hx) (cQ y hy)
  have hleft (z : Qa ℝ (Fin n)) (hz : z ∈ Metric.ball 0 r) :
      Φ.symm (Φ z) = z := Φ.left_inv (hsource.symm ▸ Metric.ball_subset_ball hrR' hz)
  rw [hleft x hx, hleft y hy] at hh
  change EDist.edist x y ≤ ENNReal.ofReal (K : ℝ) * g.edist (Φ x) (Φ y)
  rw [ENNReal.ofReal_coe_nnreal]
  exact hh
theorem toReal_edist_bounds_of_normal_pullback_bounds
    (g : RiemannianMetric n M) (p : M)
    (Φ : PartialDiffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞)
    {R r a b : ℝ} (hr : 0 < r) (hrR : 3 * r ≤ R) (ha : 0 < a) (hb : 0 ≤ b)
    (hsource : Φ.source = Metric.ball 0 R) (htarget : Φ.target = g.ball p R)
    (hdist : ∀ x ∈ Metric.ball 0 R, g.edist p (Φ x) = ENNReal.ofReal ‖x‖)
    (hbound : ∀ x ∈ Metric.ball 0 (3 * r), ∀ v,
      a * ‖v‖ ^ 2 ≤ g.c7 Φ x v v ∧
        g.c7 Φ x v v ≤ b * ‖v‖ ^ 2)
    {x y : Qa ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 r) (hy : y ∈ Metric.ball 0 r) :
    Real.sqrt a * dist x y ≤ (g.edist (Φ x) (Φ y)).toReal ∧
      (g.edist (Φ x) (Φ y)).toReal ≤ Real.sqrt b * dist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hrR' : r ≤ R := by linarith
  have hxp : g.edist (Φ x) p ≠ ⊤ := by
    rw [show g.edist (Φ x) p = g.edist p (Φ x) from Manifold.riemannianEDist_comm,
      hdist x (Metric.ball_subset_ball hrR' hx)]
    exact ENNReal.ofReal_ne_top
  have hpy : g.edist p (Φ y) ≠ ⊤ := by
    rw [hdist y (Metric.ball_subset_ball hrR' hy)]
    exact ENNReal.ofReal_ne_top
  have hxy : g.edist (Φ x) (Φ y) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hxp, hpy⟩)
      Manifold.riemannianEDist_triangle
  constructor
  · have hh := g.nZo p Φ hr hrR ha
      hsource htarget hdist (fun z hz v => (hbound z hz v).1) hx hy
    have hfinite : ENNReal.ofReal ((Real.sqrt a)⁻¹) * g.edist (Φ x) (Φ y) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hxy
    have hh' := ENNReal.toReal_mono hfinite hh
    simp only [edist_dist, ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (inv_pos.mpr (Real.sqrt_pos.mpr ha)).le] at hh'
    rw [← div_eq_inv_mul] at hh'
    simpa only [mul_comm] using (le_div_iff₀ (Real.sqrt_pos.mpr ha)).mp hh'
  · apply g.toReal_edist_le_of_pullback_upper Metric.isOpen_ball (convex_ball _ _)
      (Φ.contMDiffOn.mono ?_) hb (fun z hz v => (hbound z ?_ v).2) hx hy
    · rw [hsource]
      exact Metric.ball_subset_ball (by linarith)
    · exact Metric.ball_subset_ball (by linarith) hz
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Topology
namespace PoincareMT
theorem b4G
    {X E : Type*} [Qc X] [Qi E] [Qr ℝ E]
    [FiniteDimensional ℝ E]
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {K : Set X} (hK : Qv K)
    (hB : Qm B K) (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ B x v v := by
  have hcompact := hK.prod (isCompact_sphere (0 : E) 1)
  have hcoeff : Qm (fun z : X × E => B z.1) (K ×ˢ Metric.sphere 0 1) :=
    hB.comp continuousOn_fst (fun z hz => hz.1)
  have zQ := (hcoeff.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨c, hc, hbound⟩ := hcompact.exists_forall_le' zQ (fun z hz =>
    hpos z.1 hz.1 z.2 (by
      have hn : ‖z.2‖ = 1 := by simpa [Metric.mem_sphere] using hz.2
      intro hzero
      simp [hzero] at hn))
  refine ⟨c, hc, fun x hx v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := norm_smul_inv_norm hv
  have h := hbound (x, (‖v‖⁻¹ : ℝ) • v) ⟨hx, by simpa [Metric.mem_sphere] using hnorm⟩
  calc
    c * ‖v‖ ^ 2 ≤ B x ((‖v‖⁻¹ : ℝ) • v) ((‖v‖⁻¹ : ℝ) • v) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖v‖)
    _ = B x v v := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      field_simp [norm_ne_zero_iff.mpr hv]
theorem nYm
    {X E : Type*} [Qc X] [Qi E] [Qr ℝ E]
    [FiniteDimensional ℝ E]
    {apT : ℕ → X → E →L[ℝ] E →L[ℝ] ℝ} {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    {K : Set X} (hK : Qv K) (hB : Qm B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v)
    (hconv : Je apT B atTop K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ K, ∀ v w : E,
      B x v v ≤ 1 → B x w w ≤ 1 → |apT k x v w - B x v w| < ε := by
  let : Qi (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  obtain ⟨c, hc, hbound⟩ := b4G hK hB hpos
  let R := c⁻¹ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hnorm (x : X) (hx : x ∈ K) (v : E) (hv : B x v v ≤ 1) : ‖v‖ ≤ R := by
    have hs : ‖v‖ ^ 2 ≤ c⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ hc]
      nlinarith [hbound x hx v]
    dsimp [R]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  have bgT : 0 < ε / R ^ 2 := div_pos hε (sq_pos_of_pos hR)
  filter_upwards [(Metric.tendstoUniformlyOn_iff
    (α := E →L[ℝ] E →L[ℝ] ℝ)).mp hconv (ε / R ^ 2) bgT]
    with k hk x hx v w hv hw
  have hd : ‖apT k x - B x‖ < ε / R ^ 2 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hk x hx
  have hb := (apT k x - B x).le_opNorm₂ v w
  have hn : ‖v‖ * ‖w‖ ≤ R ^ 2 := by
    simpa only [pow_two] using mul_le_mul (hnorm x hx v hv) (hnorm x hx w hw)
      (norm_nonneg _) hR.le
  calc
    |apT k x v w - B x v w| ≤ ‖apT k x - B x‖ * (‖v‖ * ‖w‖) := by
      simpa only [sub_apply, Real.norm_eq_abs, mul_assoc] using hb
    _ ≤ ‖apT k x - B x‖ * R ^ 2 := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ < ε := (lt_div_iff₀ (sq_pos_of_pos hR)).mp hd
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace PoincareMT.atf
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem s0w (x : Qa ℝ (Fin n))
    {T : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hT : T.IsInvertible)
    (hiso : ∀ v w, g.inner x (T v) (T w) = inner ℝ v w)
    (v w : Qa ℝ (Fin n)) :
    g.inner x v w = inner ℝ (T.inverse v) (T.inverse w) := by
  simpa only [hT.self_apply_inverse] using hiso (T.inverse v) (T.inverse w)
theorem nZP (x : Qa ℝ (Fin n))
    {T : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hT : T.IsInvertible)
    (hiso : ∀ v w, g.inner x (T v) (T w) = inner ℝ v w)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (lZ : ∀ v, ‖T.inverse v - v‖ ≤ δ * ‖v‖)
    (v : Qa ℝ (Fin n)) :
    |g.inner x v v - ‖v‖ ^ 2| ≤ δ * (2 + δ) * ‖v‖ ^ 2 := by
  have habs : |‖T.inverse v‖ - ‖v‖| ≤ δ * ‖v‖ :=
    (abs_norm_sub_norm_le _ _).trans (lZ v)
  have hsum : ‖T.inverse v‖ + ‖v‖ ≤ (2 + δ) * ‖v‖ := by
    have h := (norm_sub_norm_le (T.inverse v) v).trans (lZ v)
    linarith
  rw [s0w x hT hiso, real_inner_self_eq_norm_sq,
    show ‖T.inverse v‖ ^ 2 - ‖v‖ ^ 2 =
      (‖T.inverse v‖ - ‖v‖) * (‖T.inverse v‖ + ‖v‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc
    _ ≤ (δ * ‖v‖) * ((2 + δ) * ‖v‖) :=
      mul_le_mul habs hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg hδ (norm_nonneg _))
    _ = _ := by ring
private theorem s0x (x : Qa ℝ (Fin n))
    (z : Qa ℝ (Fin n)) {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (jG : a * ‖z‖ ^ 2 ≤ g.inner x z z)
    (ays : g.inner x z z ≤ c * ‖z‖) :
    g.cV x z ≤ c / Real.sqrt a := by
  have hnorm : ‖z‖ ≤ c / a := by
    by_cases hz : z = 0
    · simp only [hz, norm_zero]
      positivity
    · have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
      apply (le_div_iff₀ ha).mpr
      have h := jG.trans ays
      nlinarith
  have zQ : g.inner x z z ≤ c ^ 2 / a := by
    calc
      _ ≤ c * ‖z‖ := ays
      _ ≤ c * (c / a) := mul_le_mul_of_nonneg_left hnorm hc
      _ = _ := by ring
  have h := Real.sqrt_le_sqrt zQ
  simpa only [RiemannianMetric.cV, Real.sqrt_div (sq_nonneg c),
    Real.sqrt_sq hc] using h
theorem s0y (D : aO g)
    (x : Qa ℝ (Fin n))
    {T : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hT : T.IsInvertible)
    (hiso : ∀ v w, g.inner x (T v) (T w) = inner ℝ v w)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (lZ : ∀ v, ‖T.inverse v - v‖ ≤ δ * ‖v‖)
    (e : Qa ℝ (Fin n)) :
    g.cV x ((show EuclideanSpace ℝ (Fin n) from
      D.gradient (innerSL ℝ e) x) - T e) ≤ δ * ‖e‖ / Real.sqrt a := by
  let z : Qa ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) from D.gradient (innerSL ℝ e) x) - T e
  have hframe (v : Qa ℝ (Fin n)) :
      g.inner x (T e) v = inner ℝ e (T.inverse v) := by
    simpa only [hT.self_apply_inverse] using hiso e (T.inverse v)
  have oR (v : Qa ℝ (Fin n)) :
      g.inner x (D.gradient (innerSL ℝ e) x) v = inner ℝ e v := by
    rw [D.aha]
    have hmf : mvfderiv (𝓡 n) (innerSL ℝ e) x = fderiv ℝ (innerSL ℝ e) x := by
      ext u
      simp [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace]
      rfl
    rw [hmf, ContinuousLinearMap.fderiv]
    rfl
  have ays (v : Qa ℝ (Fin n)) :
      g.inner x z v = inner ℝ e (v - T.inverse v) := by
    change g.inner x (D.gradient (innerSL ℝ e) x -
      (show TangentSpace (𝓡 n) x from T e)) v = _
    rw [map_sub, sub_apply, oR, hframe, inner_sub_right]
  have hbound : g.inner x z z ≤ (δ * ‖e‖) * ‖z‖ := by
    rw [ays]
    calc
      _ ≤ |inner ℝ e (z - T.inverse z)| := le_abs_self _
      _ ≤ ‖e‖ * ‖z - T.inverse z‖ := abs_real_inner_le_norm _ _
      _ = ‖e‖ * ‖T.inverse z - z‖ := by rw [norm_sub_rev]
      _ ≤ ‖e‖ * (δ * ‖z‖) := mul_le_mul_of_nonneg_left (lZ z) (norm_nonneg _)
      _ = _ := by ring
  exact s0x x z ha (mul_nonneg hδ (norm_nonneg e))
    (jG z) hbound
theorem nZQ (D : aO g)
    (x : Qa ℝ (Fin n))
    {T : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)}
    (hT : T.IsInvertible)
    (hiso : ∀ v w, g.inner x (T v) (T w) = inner ℝ v w)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (jG : ∀ v : Qa ℝ (Fin n), a * ‖v‖ ^ 2 ≤ g.inner x v v)
    (lZ : ∀ v, ‖T.inverse v - v‖ ≤ δ * ‖v‖)
    (i : Fin n) :
    g.cV x ((show EuclideanSpace ℝ (Fin n) from
      D.gradient (fun y => y i) x) - T (EuclideanSpace.basisFun (Fin n) ℝ i)) ≤
        δ / Real.sqrt a := by
  have aj7 : (innerSL ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) :
      Qa ℝ (Fin n) → ℝ) = fun y => y i := by
    funext y
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  simpa only [aj7, OrthonormalBasis.norm_eq_one, mul_one] using
    s0y D x hT hiso ha hδ jG lZ
      (EuclideanSpace.basisFun (Fin n) ℝ i)
end PoincareMT.atf
end
end
section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology NNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
variable {V F : Type*}
  [Qi V] [Ji ℝ V] [FiniteDimensional ℝ V]
  [Ql V] [Qq V] [Nontrivial V]
  [Qi F] [Qr ℝ F] [Qu F]
omit [FiniteDimensional ℝ V] [Ql V] [Qq V] [Nontrivial V] in
private theorem s2u (t : ℝ) (v w : V) :
    Qn (d4d t v w) := by
  unfold d4d eJv auo aQ3
  fun_prop
def jkf (t : ℝ) (v w : V) (f : V → F) (x : V) : V →L[ℝ] F :=
  ∫ y, (d4d t v w (x - y)).smulRight (f y)
omit [FiniteDimensional ℝ V] [Ql V] [Qq V] [Nontrivial V]
  [Qu F] in
private theorem n0D {f : V → F} (hf : Qn f)
    (t : ℝ) (v w : V) :
    Qn (fun q : V × V => (d4d t v w (q.1 - q.2)).smulRight (f q.2)) := by
  have hk := s2u t v w
  fun_prop
omit [Nontrivial V] [Qu F] in
private theorem n0E {f : V → F} (hf : Qn f)
    (hc : Qp f) (t : ℝ) (v w x : V) :
    Integrable (fun y => (d4d t v w (x - y)).smulRight (f y)) := by
  apply ((n0D hf t v w).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro y hy
  by_contra hy'
  exact hy (by simp [image_eq_zero_of_notMem_tsupport hy'])
omit [Nontrivial V] [Qu F] in
theorem s2v {f : V → F} (hf : Qn f)
    (hc : Qp f) (t : ℝ) (v w x u : V) :
    jkf t v w f x u = jkg t u v w f x := by
  unfold jkf jkg
  rw [ContinuousLinearMap.integral_apply (n0E hf hc t v w x) u]
  simp only [ContinuousLinearMap.smulRight_apply, s2w]
  rw [← MeasureTheory.convolution_lsmul_swap]
  rfl
omit [Nontrivial V] [Qu F] in
theorem s2x {f : V → F} (hf : Qn f)
    (hc : Qp f) (t : ℝ) (v w x : V) :
    HasFDerivAt (bK9 t v w f) (jkf t v w f x) x := by
  let G := fun z y => aYF t v w (z - y) • f y
  let DG := fun z y => (d4d t v w (z - y)).smulRight (f y)
  have bZ8 (z) : Qn (G z) := by
    dsimp [G]
    unfold aYF cO4 auo aQ3
    fun_prop
  have hGc (z) : Qp (G z) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro y hy
    by_contra hy'
    exact hy (by simp [G, image_eq_zero_of_notMem_tsupport hy'])
  have kPr : Qn (fun q : V × V => DG q.1 q.2) :=
    n0D hf t v w
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (1 : ℝ)).prod hc).exists_bound_of_continuousOn
    kPr.continuousOn
  let bound := (tsupport f).indicator (fun _ => max 0 C)
  have dNt : Integrable bound := by
    dsimp [bound]
    rw [integrable_indicator_iff hc.measurableSet]
    exact integrableOn_const hc.measure_lt_top.ne
  have hbound : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x 1,
      ‖DG z y‖ ≤ bound y := by
    filter_upwards with y z hz
    by_cases hy : y ∈ tsupport f
    · rw [show bound y = max 0 C from indicator_of_mem hy _]
      exact (hC (z, y) ⟨Metric.ball_subset_closedBall hz, hy⟩).trans (le_max_right _ _)
    · simp [bound, hy, DG, image_eq_zero_of_notMem_tsupport hy]
  have hdiff : ∀ᵐ y ∂(volume : Measure V), ∀ z ∈ Metric.ball x 1,
      HasFDerivAt (G · y) (DG z y) z := by
    filter_upwards with y z _
    have hsub : HasFDerivAt (fun q : V => q - y) (ContinuousLinearMap.id ℝ V) z :=
      (hasFDerivAt_id z).sub_const y
    dsimp [G, DG]
    simpa using ((s2y v w (z - y)).comp z hsub).smul_const (f y)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := G) (F' := DG) (bound := bound)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z => (bZ8 z).aestronglyMeasurable)
    ((bZ8 x).integrable_of_hasCompactSupport (hGc x))
    (n0E hf hc t v w x).aestronglyMeasurable
    hbound dNt hdiff
  have heq : (fun z => ∫ y, G z y) = bK9 t v w f := by
    funext z
    unfold G bK9
    rw [← MeasureTheory.convolution_lsmul_swap]
    rfl
  rw [heq] at h
  exact h
theorem s2z {f : V → F} (hc : Qp f)
    {K : ℝ≥0} (hf : HolderWith K (1 / 2) f) {t : ℝ} (ht : 0 < t) (v w x : V) :
    ‖jkf t v w f x‖ ≤
      dNu V * (K : ℝ) * ‖v‖ * ‖w‖ * t ^ (-(5 : ℝ) / 4) := by
  have hC := jkh (V := V)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [s2v (hf.continuous (by norm_num)) hc,
    s2A ht hf]
  exact (s2B ht hf u v w x).trans_eq (by ring)
theorem s2C {f : V → F} (hc : Qp f)
    {K : ℝ≥0} (hf : HolderWith K (1 / 2) f) {t : ℝ} (ht : 0 < t) (v w x y : V) :
    ‖bK9 t v w f x - bK9 t v w f y‖ ≤
      dNu V * (K : ℝ) * ‖v‖ * ‖w‖ * t ^ (-(5 : ℝ) / 4) * ‖x - y‖ := by
  exact (convex_univ : Convex ℝ (univ : Set V)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (s2x (hf.continuous (by norm_num))
      hc t v w z).hasFDerivWithinAt)
    (fun z _ => s2z hc hf ht v w z)
    (mem_univ y) (mem_univ x)
theorem s2D {f : V → F}
    {K : ℝ≥0} (hf : HolderWith K (1 / 2) f) {t : ℝ} (ht : 0 < t) (v w x y : V) :
    ‖bK9 t v w f x - bK9 t v w f y‖ ≤
      2 * dNv V * (K : ℝ) * ‖v‖ * ‖w‖ * t ^ (-(3 : ℝ) / 4) := by
  rw [kPs ht hf, kPs ht hf]
  exact (norm_sub_le _ _).trans
    ((add_le_add (kPt ht hf v w x) (kPt ht hf v w y)).trans_eq
      (by unfold crv; ring))
end Poincare.acI.Interior.Kernel
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
universe u v w
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
  {E : Type w} [Qi E] [Qr ℝ E]
theorem kOO
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (d : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (d x)
        (mfderiv (𝓡 n) (𝓡 n) d x v) (mfderiv (𝓡 n) (𝓡 n) d x w))
    (f : E → M) :
    gM.aiY f = gN.aiY (d ∘ f) := by
  funext x
  by_cases hf : Qk 𝓘(ℝ, E) (𝓡 n) f x
  · ext v w
    simp only [cGz]
    rw [hinner, mfderiv_comp x (d.mdifferentiable (by simp) (f x)) hf]
    rfl
  · have hdf : ¬ Qk 𝓘(ℝ, E) (𝓡 n) (d ∘ f) x := by
      intro h
      apply hf
      have wL := (d.symm.mdifferentiable (by simp) (d (f x))).comp x h
      simpa only [Function.comp_def, d.symm_apply_apply] using wL
    ext v w
    rw [cGz, cGz,
      mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt hdf]
    change gM.inner (f x) 0 0 = gN.inner (d (f x)) 0 0
    simp
theorem nZz
    (g : RiemannianMetric n N) (d : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) (f : E → M) :
    (g.atF d d.isLocalDiffeomorph).aiY f =
      g.aiY (d ∘ f) :=
  kOO _ g d (fun _ _ _ => rfl) f
end PoincareMT.RiemannianMetric
namespace Diffeomorph
end Diffeomorph
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def adt {g : RiemannianMetric n M} (D : aO g) : Prop :=
  vX D.wX ∧
  vX D.v9 ∧
  (∀ (k : ℕ) (T : r6 n M k), vX T →
    vX (D.j7 T)) ∧
  (∀ (x : M) (u v w z : Qb (𝓡 n) x),
    D.jW x u v w z = -D.jW x u v z w ∧
    D.jW x u v w z = D.jW x w z u v ∧
    D.jW x u v w z + D.jW x v w u z +
      D.jW x w u v z = 0 ∧
    D.e4 x u v = D.e4 x v u) ∧
  (∀ U : Set M, IsOpen U →
    ∀ X Y Z : (x : M) → Qb (𝓡 n) x,
      Qf (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n)))) ∞ (T% X) U →
      Qf (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n)))) ∞ (T% Y) U →
      Qf (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n)))) ∞ (T% Z) U →
      ∀ x ∈ U, D.abO X Y Z x = D.curvature x (X x) (Y x) (Z x))
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M]
theorem aEl (g : RiemannianMetric n M)
    (hcomplete : mC g) (p : M) (r : ℝ) :
    Qv {q | g.edist p q ≤ ENNReal.ofReal r} := by
  let : Jg M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qu M := hcomplete
  let C := Metric.eball p ⊤
  have hC : IsClosed C := Metric.isClosed_eball_top
  let : Jg C := hC.locallyCompactSpace
  let : Qu C := hC.isComplete.completeSpace_coe
  have hfinite (a b : C) : EDist.edist a b ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (edist_triangle a.val p b.val)
    refine ENNReal.add_ne_top.mpr ⟨a.property.ne, ?_⟩
    rw [edist_comm]
    exact b.property.ne
  let : Ja C := EMetricSpace.toMetricSpace hfinite
  let : Jf C := Poincare.tov (fun a b s ε hs hε hsb => by
    obtain ⟨z, hz, hzy, hrest⟩ :=
      g.g93 a.val b.val (hfinite a b) hs hε hsb
    have hzC : z ∈ C := by
      apply lt_of_le_of_lt (edist_triangle z a.val p)
      apply ENNReal.add_lt_top.mpr
      refine ⟨?_, a.property⟩
      change g.edist z a.val < ⊤
      rw [show g.edist z a.val = g.edist a.val z from edist_comm z a.val, hz]
      exact ENNReal.ofReal_lt_top
    refine ⟨⟨z, hzC⟩, ?_, hrest⟩
    change (g.edist a.val z).toReal ≤ s
    rw [hz, ENNReal.toReal_ofReal hs.le])
  let pC : C := ⟨p, Metric.mem_eball_self (by simp)⟩
  have himage : (Subtype.val : C → M) '' Metric.closedBall pC (max r 0) =
      {q | g.edist p q ≤ ENNReal.ofReal r} := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : (g.edist p z.val).toReal ≤ max r 0 := by
        change dist pC z ≤ max r 0
        rw [dist_comm]
        exact hz
      have hfin : g.edist p z.val ≠ ⊤ := by
        change EDist.edist p z.val ≠ ⊤
        rw [edist_comm]
        exact z.property.ne
      calc
        g.edist p z.val = ENNReal.ofReal (g.edist p z.val).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal (max r 0) := ENNReal.ofReal_le_ofReal hz'
        _ = ENNReal.ofReal r := by simp
    · intro hq
      have hqC : q ∈ C := by
        change EDist.edist q p < ⊤
        rw [edist_comm]
        exact lt_of_le_of_lt hq ENNReal.ofReal_lt_top
      refine ⟨⟨q, hqC⟩, ?_, rfl⟩
      change (g.edist q p).toReal ≤ max r 0
      rw [show g.edist q p = g.edist p q from edist_comm q p]
      simpa only [ENNReal.toReal_ofReal'] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
  rw [← himage]
  exact (isCompact_closedBall pC (max r 0)).image continuous_subtype_val
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle BigOperators NNReal Topology
namespace PoincareMT.RiemannianMetric
private theorem to7 {ι : Type*} [Encodable ι] (s : Finset ι) :
    ∑ i ∈ s, (1 / (2 : ℝ)) ^ Encodable.encode i ≤ 2 := by
  classical
  have h := (summable_geometric_two.sum_le_tsum
    (s.map ⟨Encodable.encode, Encodable.encode_injective⟩) (fun _ _ ↦ by positivity)).trans_eq
      tsum_geometric_two
  simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using h
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem to8 {ι : Type*} [Countable ι]
    (g : RiemannianMetric n M) (r : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M)
    (B : ι → ℝ) (cF7 : ∀ i, 0 ≤ B i)
    (hB : ∀ i x v, |mvfderiv (𝓡 n) (ρ i) x v| ≤ B i * g.cV x v)
    (hlocal : ∀ i (ε : ℝ), 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ tsupport (ρ i), Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ tsupport (ρ i), |f x - r x| ≤ ε) ∧
      (∀ x ∈ tsupport (ρ i), ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ (3 / 2 : ℝ) * g.cV x v)) :
    ∃ u : M → ℝ, Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ 1) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let ε : ι → ℝ := fun i ↦ min 1 ((1 / 2 : ℝ) ^ Encodable.encode i / (4 * (B i + 1)))
  have hεpos : ∀ i, 0 < ε i := by
    intro i
    dsimp [ε]
    exact lt_min one_pos (div_pos (by positivity) (by have := cF7 i; positivity))
  choose f hsmooth zL oR using (fun i ↦ hlocal i (ε i) (hεpos i))
  refine ⟨fun x ↦ ∑ᶠ i, ρ i x * f i x, ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using ρ.contMDiff_finsum_smul hsmooth
  · intro x
    apply Poincare.nLX ρ f x (r x) 1
    intro i hi
    exact (zL i x hi).trans (min_le_left _ _)
  · intro x v
    have hN : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    apply (Poincare.nLY ρ f x v (r x) (3 / 2)
      (g.cV x v)
      (fun i hi ↦ (hsmooth i x hi).mdifferentiableAt (by simp))
      (fun i hi ↦ oR i x hi v)).trans
    have eJ2 : ∀ i ∈ ρ.fintsupport x,
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v| ≤
          ((1 / 2 : ℝ) ^ Encodable.encode i / 4) * g.cV x v := by
      intro i hi
      have aed : ε i * B i ≤ (1 / 2 : ℝ) ^ Encodable.encode i / 4 := by
        have hle := min_le_right (1 : ℝ)
          ((1 / 2 : ℝ) ^ Encodable.encode i / (4 * (B i + 1)))
        have hden : 0 < 4 * (B i + 1) := by have := cF7 i; positivity
        have hmul := (le_div_iff₀ hden).mp hle
        change ε i * (4 * (B i + 1)) ≤ (1 / 2 : ℝ) ^ Encodable.encode i at hmul
        have := hεpos i
        nlinarith
      calc
        |f i x - r x| * |mvfderiv (𝓡 n) (ρ i) x v|
          ≤ ε i * (B i * g.cV x v) :=
            mul_le_mul (zL i x ((ρ.mem_fintsupport_iff x i).mp hi)) (hB i x v)
              (abs_nonneg _) (hεpos i).le
        _ ≤ ((1 / 2 : ℝ) ^ Encodable.encode i / 4) * g.cV x v := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right aed hN
    have hsum := Finset.sum_le_sum eJ2
    rw [← Finset.sum_mul, ← Finset.sum_div] at hsum
    have ad5 := to7 (ρ.fintsupport x)
    have ajC := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ad5 (by norm_num : (0 : ℝ) ≤ 4)) hN
    nlinarith
theorem to9 [T2Space M] [SigmaCompactSpace M]
    (g : RiemannianMetric n M) (r : M → ℝ)
    (hlocal : ∀ p : M, ∃ U : Set M, U ∈ 𝓝 p ∧ ∀ ε : ℝ, 0 < ε → ∃ f : M → ℝ,
      (∀ x ∈ U, Qh (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f x) ∧
      (∀ x ∈ U, |f x - r x| ≤ ε) ∧
      (∀ x ∈ U, ∀ v,
        |mvfderiv (𝓡 n) f x v| ≤ (3 / 2 : ℝ) * g.cV x v)) :
    ∃ u : M → ℝ, Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - r x| ≤ 1) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  classical
  choose U hU hf using hlocal
  obtain ⟨ι, fs, hfs⟩ := SmoothBumpCovering.exists_isSubordinate (𝓡 n)
    isClosed_univ (fun p _ ↦ hU p)
  let : Encodable ι := fs.locallyFinite.encodable (fun i ↦ (fs i).nonempty_support)
  let ρ := fs.toSmoothPartitionOfUnity
  have hc (i : ι) : Qp (ρ i) :=
    (fs i).hasCompactSupport.mono (fs.support_toSmoothPartitionOfUnity_subset i)
  choose B hB hBd using fun i ↦
    g.g87 (ρ i).contMDiff (hc i)
  apply g.to8 r ρ B hB hBd
  intro i ε hε
  obtain ⟨f, hsm, he, hd⟩ := hf (fs.c i) ε hε
  have hs : tsupport (ρ i) ⊆ U (fs.c i) := hfs.toSmoothPartitionOfUnity i
  exact ⟨f, fun x hx ↦ hsm x (hs hx), fun x hx ↦ he x (hs hx),
    fun x hx ↦ hd x (hs hx)⟩
theorem kSm [T3Space M] [PreconnectedSpace M]
    (g : RiemannianMetric n M) (O : M) :
    ∃ u : M → ℝ, Qj (𝓡 n) (𝓘(ℝ, ℝ)) ∞ u ∧
      (∀ x, |u x - (g.edist O x).toReal| ≤ 1) ∧
      (∀ x v, |mvfderiv (𝓡 n) u x v| ≤ 2 * g.cV x v) := by
  let : SecondCountableTopology M := g.secondCountableTopology
  let : Jg M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  exact g.to9 _ (g.n8n O)
end PoincareMT.RiemannianMetric
end
section
open MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Ql M] [Qq M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
structure bke (g : RiemannianMetric n M) where
  connection : aO g
  kernel : M → M → ℝ → ℝ
  positive : ∀ x y t, 0 < t → 0 < kernel x y t
  smooth : ∀ x y t, 0 < t →
    Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => kernel z y t) x
  tik : ∀ x y t, 0 < t →
    Jk ℝ (fun s => kernel x y s) t
  jmw : ∀ x t, 0 < t →
    ∫ y, kernel x y t ∂e6 g = 1
  initial : ∀ (φ : M → ℝ), Qn φ → Qp φ →
    ∀ x, Tendsto (fun t => ∫ y, kernel x y t * φ y ∂e6 g)
      (𝓝[>] 0) (𝓝 (φ x))
  aKK_equation : ∀ x y t, 0 < t →
    deriv (fun s => kernel x y s) t =
      connection.laplacian (fun z => kernel z y t) x
  kSk : ∀ x t, 0 < t →
    Integrable (fun y => (g.edist x y).toReal * kernel x y t)
      (e6 g)
  n7l : ∃ C : ℝ, 0 < C ∧
    ∀ x t, 0 < t → t ≤ 1 →
      ∫ y, (g.edist x y).toReal * kernel x y t ∂e6 g ≤ C
  n7m :
    Tendsto (fun t => ⨆ x, ∫ y, (g.edist x y).toReal * kernel x y t
      ∂e6 g) (𝓝[>] 0) (𝓝 0)
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
  [T3Space M] [Ql M] [Qq M]
  [T3Space N] [Ql N] [Qq N]
structure aI5 (g : RiemannianMetric n M)
    (h : RiemannianMetric n N) (f : Jb (𝓡 n) (𝓡 n) M N ∞)
    (Q : ℝ) : Prop where
  n16 : ∀ (x : M) (u : Qb (𝓡 n) x),
    h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) =
      Real.sqrt Q * g.cV x u
  n17 : ∀ (x : M) (u : Qb (𝓡 n) x),
    (h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)) ^ 2 =
      Q * (g.cV x u) ^ 2
  fFG : ∀ (a b : ℝ), a ≤ b → ∀ γ : ℝ → M,
    Qf 𝓘(ℝ) (𝓡 n) 1 γ (Set.Icc a b) →
      h.pathELength (f ∘ γ) a b = ENNReal.ofReal (Real.sqrt Q) * g.pathELength γ a b
  edist_eq : ∀ x y : M,
    h.edist (f x) (f y) = ENNReal.ofReal (Real.sqrt Q) * g.edist x y
  ceW : ∀ (x : M) (r : ℝ),
    f '' g.ball x r = h.ball (f x) (Real.sqrt Q * r)
  fbh : mC h ↔ mC g
  s59 : ∀ E : Set M, Qv (f '' E) ↔ Qv E
  n18 : m7 h =
    ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) •
      MeasureTheory.Measure.map f (m7 g)
  b4V : ∀ E : Set M,
    m7 h (f '' E) =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * m7 g E
  a9U : ∀ (D : aO g) (D' : aO h)
    (U : Set M), IsOpen U →
    ∀ (V : (x : M) → Qb (𝓡 n) x)
      (W : (y : N) → Qb (𝓡 n) y),
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U →
      Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) (f '' U) →
      (∀ x ∈ U, W (f x) = mfderiv (𝓡 n) (𝓡 n) f x (V x)) →
      ∀ x ∈ U, ∀ u : Qb (𝓡 n) x,
        D'.connection W (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) =
          mfderiv (𝓡 n) (𝓡 n) f x (D.connection V x u)
  jkG : ∀ (D : aO g) (D' : aO h)
    (x : M) (u v w : Qb (𝓡 n) x),
    D'.curvature (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) =
        mfderiv (𝓡 n) (𝓡 n) f x (D.curvature x u v w)
  dNA : ∀ (D : aO g) (D' : aO h)
    (x : M) (u v w z : Qb (𝓡 n) x),
    D'.jW (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w)
      (mfderiv (𝓡 n) (𝓡 n) f x z) = Q * D.jW x u v w z
  b86 : ∀ (D : aO g) (D' : aO h)
    (x : M) (u v : Qb (𝓡 n) x),
    D'.e4 (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x v) =
      D.e4 x u v
  scalar_eq : ∀ (D : aO g) (D' : aO h) (x : M),
    D'.aF (f x) = D.aF x / Q
  fbi : ∀ (D : aO g) (D' : aO h)
    (x : M) (u v : Qb (𝓡 n) x),
    D'.oH (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
      (mfderiv (𝓡 n) (𝓡 n) f x v) = D.oH x u v / Q
  bEU : ∀ (D : aO g) (D' : aO h) (x : M),
    D'.iQ (f x) = D.iQ x / Q
  s6a : ∀ (D : aO g) (D' : aO h) (x : M),
    (D'.iQ (f x)) ^ 2 = (D.iQ x) ^ 2 / Q ^ 2
  s6c : ∀ (D : aO g) (D' : aO h)
    (E : Set M) (K : ℝ),
    (∀ y ∈ f '' E, D'.iQ y ≤ K / Q) ↔
      ∀ x ∈ E, D.iQ x ≤ K
  jkP : ∀ (D : aO g) (D' : aO h) (x : M),
    D'.aaO (f x) ↔ D.aaO x
  p2Y_iff : ∀ (D : aO g) (D' : aO h) (K : ℝ) (x : M),
    D'.bEA (K / Q) (f x) ↔ D.bEA K x
  s6g : ∀ (D : aO g) (D' : aO h),
    (∃ y : N, D'.iQ y ≠ 0) ↔ ∃ x : M, D.iQ x ≠ 0
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle NNReal ENNReal
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T3Space M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T3Space N]
theorem jkO (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) : mC h ↔ mC g := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qs N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  change Qu N ↔ Qu M
  let c : ℝ≥0 := ⟨Real.sqrt Q, Real.sqrt_nonneg Q⟩
  have hc : (c : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt Q) :=
    ENNReal.ofReal_coe_nnreal.symm
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by
    rw [hc]
    exact (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  have yI : LipschitzWith c f := by
    intro x y
    change h.edist (f x) (f y) ≤ (c : ℝ≥0∞) * g.edist x y
    rw [b0d g h f Q hQ hf, hc]
  have yQ : LipschitzWith c⁻¹ f.symm := by
    intro x y
    change g.edist (f.symm x) (f.symm y) ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * h.edist x y
    have heq := b0d g h f Q hQ hf (f.symm x) (f.symm y)
    rw [f.apply_symm_apply, f.apply_symm_apply, ← hc] at heq
    rw [ENNReal.coe_inv (ENNReal.coe_ne_zero.1 hc0), heq,
      ENNReal.inv_mul_cancel_left hc0 ENNReal.coe_ne_top]
  let e : M ≃ᵤ N :=
    { f.toEquiv with
      uniformContinuous_toFun := yI.uniformContinuous
      uniformContinuous_invFun := yQ.uniformContinuous }
  exact e.completeSpace_iff.symm
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff Topology
namespace PoincareMT.Homothety
theorem s6E {E : Type*} [Qi E]
    [Ji ℝ E] (c : E) (R : ℝ) (hR : 0 < R) :
    ∃ b : E → ℝ, Jc ℝ ∞ b ∧ Function.support b ⊆ Metric.closedBall c R ∧
      b =ᶠ[nhds c] (fun _ ↦ 1) := by
  let phi : E → ℝ := fun y ↦ 2 - 2 * ‖y - c‖ ^ 2 / R ^ 2
  have hnorm : Jc ℝ ∞ (fun y : E ↦ ‖y - c‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have jw : Jc ℝ ∞ phi :=
    contDiff_const.sub ((contDiff_const.mul hnorm).div_const _)
  refine ⟨Real.smoothTransition ∘ phi, Real.smoothTransition.contDiff.comp jw, ?_, ?_⟩
  · intro y hy
    have hpos : 0 < phi y := lt_of_not_ge fun h ↦ hy (Real.smoothTransition.zero_of_nonpos h)
    have cQ : 2 * ‖y - c‖ ^ 2 < 2 * R ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hR)).mp (sub_pos.mp hpos)
    change dist y c ≤ R
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (y - c)]
  · have iJ : ∀ᶠ y in nhds c, 1 ≤ phi y :=
      jw.continuous.continuousAt.eventually (le_mem_nhds (by simp [phi]))
    exact iJ.mono fun _ hy ↦ Real.smoothTransition.one_of_one_le hy
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T2Space M]
theorem goU (U : Set M) (hU : IsOpen U) (x : M) (hx : x ∈ U) :
    ∃ b : M → ℝ, Qj (𝓡 n) 𝓘(ℝ) ∞ b ∧ tsupport b ⊆ U ∧
      b =ᶠ[nhds x] (fun _ ↦ 1) := by
  classical
  let e := chartAt (Qa ℝ (Fin n)) x
  have ax7 : x ∈ e.source := ChartedSpace.mem_chart_source x
  have cGG : e.target ∩ e.symm ⁻¹' U ∈ nhds (e x) :=
    (e.isOpen_inter_preimage_symm hU).mem_nhds
      ⟨e.map_source ax7, by change e.symm (e x) ∈ U; rwa [e.left_inv ax7]⟩
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp cGG
  obtain ⟨b0, hb0, s6F, dkQ⟩ := s6E (e x) R hR
  let b : M → ℝ := e.source.indicator (b0 ∘ e)
  let K := e.symm '' Metric.closedBall (e x) R
  have hKcompact : Qv K := (isCompact_closedBall _ _).image_of_continuousOn
    (e.symm.continuousOn.mono (fun _ hp ↦ (hball hp).1))
  have bn8 : K ⊆ e.source := by
    rintro p ⟨y, hy, rfl⟩
    exact e.map_target (hball hy).1
  have hKU : K ⊆ U := by
    rintro p ⟨y, hy, rfl⟩
    exact (hball hy).2
  have hsupp : Function.support b ⊆ K := by
    intro p hp
    change b p ≠ 0 at hp
    have hps : p ∈ e.source := by
      by_contra hps
      exact hp (Set.indicator_of_notMem hps _)
    have hp0 : b0 (e p) ≠ 0 := by
      simpa only [b, Set.indicator_of_mem hps, Function.comp_apply] using hp
    exact ⟨e p, s6F hp0, e.left_inv hps⟩
  have eHV : tsupport b ⊆ K := closure_minimal hsupp hKcompact.isClosed
  have heq {p : M} (hp : p ∈ e.source) : b =ᶠ[nhds p] b0 ∘ e :=
    Set.eqOn_indicator.eventuallyEq_of_mem (e.open_source.mem_nhds hp)
  have hb : Qj (𝓡 n) 𝓘(ℝ) ∞ b := by
    apply contMDiff_of_tsupport
    intro p hp
    have hps := bn8 (eHV hp)
    have he : Qh (𝓡 n) (𝓡 n) ∞ e p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hps
    exact (hb0.contDiffAt.contMDiffAt.comp p he).congr_of_eventuallyEq (heq hps)
  refine ⟨b, hb, eHV.trans hKU, ?_⟩
  exact (heq ax7).trans (dkQ.comp_tendsto (e.continuousAt ax7))
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
omit [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] in
theorem dNE
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (x : M) :
    (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible :=
  ⟨f.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
omit [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] in
theorem fFJ
    (f : Jb (𝓡 n) (𝓡 n) M N ∞)
    (V : (y : N) → Qb (𝓡 n) y) (x : M) :
    mfderiv (𝓡 n) (𝓡 n) f x (VectorField.mpullback (𝓡 n) (𝓡 n) f V x) = V (f x) :=
  (dNE f x).self_apply_inverse _
theorem goT
    (f : Jb (𝓡 n) (𝓡 n) M N ∞)
    (V : (y : N) → Qb (𝓡 n) y) (x : M)
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% V) (f x)) :
    Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (VectorField.mpullback (𝓡 n) (𝓡 n) f V)) x :=
  hV.mpullback_vectorField f.contMDiffAt (dNE f x) (by decide)
theorem jkT
    (f : Jb (𝓡 n) (𝓡 n) M N ∞)
    (V W : (y : N) → Qb (𝓡 n) y) (x : M)
    (hV : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% V) (f x))
    (hW : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% W) (f x)) :
    VectorField.mpullback (𝓡 n) (𝓡 n) f (VectorField.mlieBracket (𝓡 n) V W) x =
      VectorField.mlieBracket (𝓡 n) (VectorField.mpullback (𝓡 n) (𝓡 n) f V)
        (VectorField.mpullback (𝓡 n) (𝓡 n) f W) x := by
  have : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qe (𝓡 n) 2 M)
  have : Qe (𝓡 n) (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using
      (inferInstance : Qe (𝓡 n) 2 N)
  exact VectorField.mpullback_mlieBracket hV hW f.contMDiffAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
theorem jkX (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (V W : (y : N) → Qb (𝓡 n) y) (x : M) :
    h.inner (f x) (V (f x)) (W (f x)) =
      Q * g.inner x (VectorField.mpullback (𝓡 n) (𝓡 n) f V x)
        (VectorField.mpullback (𝓡 n) (𝓡 n) f W x) := by
  have H := hf x (VectorField.mpullback (𝓡 n) (𝓡 n) f V x)
    (VectorField.mpullback (𝓡 n) (𝓡 n) f W x)
  simpa only [fFJ] using H
theorem kQf
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (X Y Z : (y : N) → Qb (𝓡 n) y) (x : M)
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (f x))
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) (f x)) :
    mvfderiv (𝓡 n) (fun y ↦ h.inner y (Y y) (Z y)) (f x) (X (f x)) =
      Q * mvfderiv (𝓡 n) (fun p ↦ g.inner p
        (VectorField.mpullback (𝓡 n) (𝓡 n) f Y p)
        (VectorField.mpullback (𝓡 n) (𝓡 n) f Z p)) x
          (VectorField.mpullback (𝓡 n) (𝓡 n) f X x) := by
  have hYZ := n2o h Y Z (f x) hY hZ
  have H := mvfderiv_comp_apply x hYZ (f.mdifferentiable (by simp) x)
    (VectorField.mpullback (𝓡 n) (𝓡 n) f X x)
  rw [fFJ] at H
  rw [← H]
  have heq : (fun y ↦ h.inner y (Y y) (Z y)) ∘ f =
      (fun p ↦ Q * g.inner p (VectorField.mpullback (𝓡 n) (𝓡 n) f Y p)
        (VectorField.mpullback (𝓡 n) (𝓡 n) f Z p)) :=
    funext (jkX g h f Q hf Y Z)
  rw [heq]
  exact n2p g Q _ _ x
    (goT f Y x hY) (goT f Z x hZ) _
theorem s6B
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h)
    (X Y Z : (y : N) → Qb (𝓡 n) y) (x : M)
    (hX : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% X) (f x))
    (hY : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) (f x))
    (hZ : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) (f x)) :
    h.inner (f x) (D'.connection Y (f x) (X (f x))) (Z (f x)) =
      Q * g.inner x
        (D.connection (VectorField.mpullback (𝓡 n) (𝓡 n) f Y) x
          (VectorField.mpullback (𝓡 n) (𝓡 n) f X x))
        (VectorField.mpullback (𝓡 n) (𝓡 n) f Z x) := by
  have hK := D.glZ (VectorField.mpullback (𝓡 n) (𝓡 n) f X)
    (VectorField.mpullback (𝓡 n) (𝓡 n) f Y)
    (VectorField.mpullback (𝓡 n) (𝓡 n) f Z)
    (goT f X x hX)
    (goT f Y x hY)
    (goT f Z x hZ)
  have hK' := D'.glZ X Y Z hX hY hZ
  rw [kQf g h f Q hf X Y Z x hY hZ,
    kQf g h f Q hf Y Z X x hZ hX,
    kQf g h f Q hf Z X Y x hX hY,
    jkX g h f Q hf (VectorField.mlieBracket (𝓡 n) X Y) Z x,
    jkX g h f Q hf Y (VectorField.mlieBracket (𝓡 n) X Z) x,
    jkX g h f Q hf X (VectorField.mlieBracket (𝓡 n) Y Z) x,
    jkT f X Y x hX hY,
    jkT f X Z x hX hZ,
    jkT f Y Z x hY hZ] at hK'
  linear_combination (hK' - Q * hK) / 2
theorem kQd
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h)
    (W : (y : N) → Qb (𝓡 n) y) (x : M)
    (hW : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% W) (f x)) (u : Qb (𝓡 n) x) :
    D'.connection W (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) =
      mfderiv (𝓡 n) (𝓡 n) f x
        (D.connection (VectorField.mpullback (𝓡 n) (𝓡 n) f W) x u) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  change h.inner (f x) (D'.connection W (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)) v =
    h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x
      (D.connection (VectorField.mpullback (𝓡 n) (𝓡 n) f W) x u)) v
  have hX : VectorField.mpullback (𝓡 n) (𝓡 n) f
      (FiberBundle.extend (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x u)) x = u := by
    rw [VectorField.mpullback_apply, FiberBundle.extend_apply_self]
    exact (dNE f x).inverse_apply_self u
  have H := s6B g h f Q hf D D'
    (FiberBundle.extend (Qa ℝ (Fin n)) (mfderiv (𝓡 n) (𝓡 n) f x u)) W
    (FiberBundle.extend (Qa ℝ (Fin n)) v) x
    (FiberBundle.mdifferentiableAt_extend ..) hW (FiberBundle.mdifferentiableAt_extend ..)
  simp only [FiberBundle.extend_apply_self, hX] at H
  rw [H, ← hf, fFJ, FiberBundle.extend_apply_self]
theorem n19
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Jb (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hf : ame g h f Q)
    (D : aO g) (D' : aO h) (U : Set M) (hU : IsOpen U)
    (V : (x : M) → Qb (𝓡 n) x) (W : (y : N) → Qb (𝓡 n) y)
    (hV : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% V) U)
    (hW : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% W) (f '' U))
    (ace : ∀ p ∈ U, W (f p) = mfderiv (𝓡 n) (𝓡 n) f p (V p))
    (x : M) (hx : x ∈ U) (u : Qb (𝓡 n) x) :
    D'.connection W (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) =
      mfderiv (𝓡 n) (𝓡 n) f x (D.connection V x u) := by
  have hVx := (hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hWx := (hW.contMDiffAt
    ((f.toHomeomorph.isOpenMap U hU).mem_nhds ⟨x, hx, rfl⟩)).mdifferentiableAt (by simp)
  have heq : VectorField.mpullback (𝓡 n) (𝓡 n) f W =ᶠ[nhds x] V := by
    filter_upwards [hU.mem_nhds hx] with p hp
    rw [VectorField.mpullback_apply, ace p hp]
    exact (dNE f p).inverse_apply_self (V p)
  have hconn := D.connection.isCovariantDerivativeOn.congr_of_eventuallyEq
    (goT f W x hWx) hVx Filter.univ_mem heq
  rw [kQd g h f Q hf D D' W x hWx u, hconn]
end PoincareMT.Homothety
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Riemannian.aIX
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem n9e
    {m : ℕ} (hm : 1 ≤ m) {S : Type*} [Qc S]
    [Qd (E m) S] [Qe (𝓡 m) ∞ S]
    [CompactSpace S] [Nonempty S]
    (N : S → E (m + 1)) (hN : Qj (𝓡 m) (𝓡 (m + 1)) ∞ N)
    (hunit : ∀ z, ‖N z‖ = 1)
    (hinj : ∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡 (m + 1)) N z)) :
    Function.Surjective (fun z : S =>
      (⟨N z, by simpa only [Metric.mem_sphere, dist_zero_right] using hunit z⟩ :
        Metric.sphere (0 : E (m + 1)) 1)) := by
  let : Fact (Module.finrank ℝ (E (m + 1)) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hrank : 1 < Module.rank ℝ (E (m + 1)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < m + 1 by omega)
  let : ConnectedSpace (Metric.sphere (0 : E (m + 1)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere hrank 0 zero_le_one)
  have hmem : ∀ z, N z ∈ Metric.sphere (0 : E (m + 1)) 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunit
  let F : S → Metric.sphere (0 : E (m + 1)) 1 := Set.codRestrict N _ hmem
  have hF : Qj (𝓡 m) (𝓡 m) ∞ F := hN.codRestrict_sphere hmem
  have hlocal := Convexity.n9f hF hinj
  have hclosed : IsClosed (range F) := (isCompact_range hF.continuous).isClosed
  have hrange : range F = univ :=
    (show IsClopen (range F) from ⟨hclosed, hlocal.isOpen_range⟩).eq_univ
      (range_nonempty F)
  exact range_eq_univ.mp hrange
theorem tn8
    {m : ℕ} (hm : 1 ≤ m) {S : Type*} [Qc S]
    [Qd (E m) S] [Qe (𝓡 m) ∞ S]
    [CompactSpace S] [ConnectedSpace S]
    (f N : S → E (m + 1))
    (hf : Qj (𝓡 m) (𝓡 (m + 1)) ∞ f)
    (hN : Qj (𝓡 m) (𝓡 (m + 1)) ∞ N)
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 m) (𝓡 (m + 1)) f z))
    (hunit : ∀ z, ‖N z‖ = 1)
    (hderiv : ∀ z, mfderiv (𝓡 m) (𝓡 (m + 1)) N z =
      mfderiv (𝓡 m) (𝓡 (m + 1)) f z) :
    ∃ c : E (m + 1), (∀ z, f z - N z = c) ∧ range f = Metric.sphere c 1 := by
  have hconst : IsLocallyConstant (f - N) :=
    PoincareMT.nMt
      ((hf.sub hN).mdifferentiable (by simp)) (fun z => by
        rw [mfderiv_sub (hf.mdifferentiable (by simp) z)
          (hN.mdifferentiable (by simp) z), hderiv z, sub_self])
  obtain ⟨c, hc⟩ := hconst.exists_eq_const
  have hcenter (z : S) : f z - N z = c := congrFun hc z
  have hsurj := n9e hm N hN hunit
    (fun z => by rw [hderiv z]; exact ajq z)
  refine ⟨c, hcenter, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : f z - c = N z := by rw [← hcenter z]; abel
    rw [hsub, hunit z]
  · intro y hy
    have hmem : y - c ∈ Metric.sphere (0 : E (m + 1)) 1 := by
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hy
    obtain ⟨z, hz⟩ := hsurj ⟨y - c, hmem⟩
    have hz' : N z = y - c := congrArg Subtype.val hz
    refine ⟨z, ?_⟩
    calc
      f z = c + N z := sub_eq_iff_eq_add.mp (hcenter z)
      _ = y := by rw [hz']; abel
end Poincare.Geometry.Riemannian.aIX
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sFV (g : RiemannianMetric n M)
    (e : Qt M (Qa ℝ (Fin n)))
    (he : e.MDifferentiable (𝓡 n) (𝓡 n))
    (hei : Qf (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : Qm f U) (hmaps : MapsTo f U e.source) (i j : Fin 2) :
    AEStronglyMeasurable (fun z => xZ g f z i j) (volume.restrict U) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let B := fun p : Qa ℝ (Fin n) ×
      (Qa ℝ (Fin n) × Qa ℝ (Fin n)) =>
    g.inner (e.symm p.1)
      (mfderiv (𝓡 n) (𝓡 n) e.symm p.1 p.2.1)
      (mfderiv (𝓡 n) (𝓡 n) e.symm p.1 p.2.2)
  let V := e.target ×ˢ (univ : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n)))
  let B' := V.piecewise B (fun _ => (0 : ℝ))
  have hB : Qm B V := q6.kJS e.open_target hei
  have hB' : Measurable B' := hB.measurable_piecewise continuous_const.continuousOn
    (e.open_target.prod isOpen_univ).measurableSet
  have hp : AEMeasurable (e ∘ f) (volume.restrict U) :=
    (e.continuousOn.comp hf hmaps).aemeasurable hU.measurableSet
  have hd (k : Fin 2) : Measurable (fun z : aW =>
      fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ k)) :=
    measurable_fderiv_apply_const ℝ (e ∘ f) _
  have hm := (hB'.comp_aemeasurable
    (hp.prodMk ((hd i).aemeasurable.prodMk (hd j).aemeasurable))).aestronglyMeasurable
  apply hm.congr
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have hsrc := hmaps hz
  have hpoint : e.symm (e (f z)) = f z := e.left_inv hsrc
  have hinner (v w : Qa ℝ (Fin n)) :
      g.inner (e.symm (e (f z))) v w = g.inner (f z) v w :=
    congrArg (fun p : M => g.inner p v w) hpoint
  have hdf := q6.nRk e he
    ((hf z hz).continuousAt (hU.mem_nhds hz)) hsrc
  change B' ((e ∘ f) z,
    fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i),
    fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) = _
  have hV : ((e ∘ f) z,
      fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i),
      fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) ∈ V :=
    ⟨e.map_source hsrc, mem_univ _⟩
  rw [show B' = V.piecewise B (fun _ => 0) from rfl,
    piecewise_eq_of_mem _ _ _ hV]
  simp only [B, Function.comp_apply, xZ, hdf, hinner]
  rfl
theorem sFW (g : RiemannianMetric n M)
    (e : Qt M (Qa ℝ (Fin n)))
    (he : e.MDifferentiable (𝓡 n) (𝓡 n))
    (hei : Qf (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {f : aW → M} {U : Set aW} (hU : IsOpen U)
    (hf : Qm f U) (hmaps : MapsTo f U e.source) :
    AEStronglyMeasurable (abV g f) (volume.restrict U) := by
  have hG := sFV g e he hei hU hf hmaps
  have hdet := ((hG 0 0).mul (hG 1 1)).sub ((hG 0 1).mul (hG 1 0))
  have hmax := (show Continuous (fun x : ℝ => max 0 x) from
    continuous_const.max continuous_id).comp_aestronglyMeasurable hdet
  change AEStronglyMeasurable (fun z => abV g f z) (volume.restrict U)
  simpa [abV, Matrix.det_fin_two] using
    Real.continuous_sqrt.comp_aestronglyMeasurable hmax
theorem jgu (g : RiemannianMetric n M)
    {f : aW → M} {S : Set aW} (hS : IsOpen S) (hf : Qm f S) :
    AEStronglyMeasurable (abV g f) (volume.restrict S) := by
  apply q6.sFX volume
    (HereditarilyLindelofSpace.isLindelof S)
  intro x hx
  let e := chartAt (Qa ℝ (Fin n)) (f x)
  let U := S ∩ f ⁻¹' e.source
  have hU : IsOpen U := hf.isOpen_inter_preimage hS e.open_source
  have hxU : x ∈ U := ⟨hx, mem_chart_source _ _⟩
  refine ⟨U, hU.mem_nhds hxU, ?_⟩
  exact sFW g e (mdifferentiable_chart (f x))
    contMDiffOn_chart_symm hU (hf.mono inter_subset_left) (fun _ hy => hy.2)
end PoincareMT
end
section
open Set Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem nRo (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 3) 1 F) (i : Fin 2) :
    Qn (fun z => g.cV (F z)
      (mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ i))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg lQ (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  exact ((jgy hF i).inner_bundle
    (jgy hF i)).sqrt
theorem sF5 (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Qj (𝓡 2) (𝓡 3) 1 F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ n7, ∀ v : aW,
      g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z v) ≤ K * ‖v‖ := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let S : aW → ℝ := fun z =>
    g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ 0)) +
    g.cV (F z) (mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have hS : Qn S := (nRo g hF 0).add
    (nRo g hF 1)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : aW) 1).exists_bound_of_continuousOn
    hS.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro z hz v
  have hsum : S z ≤ max B 0 :=
    (le_abs_self _).trans ((hB z hz).trans (le_max_left _ _))
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
      v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simpa only [Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  let D := mfderiv (𝓡 2) (𝓡 3) F z
  have hD : D v = v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
      v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    calc
      D v = D (v 0 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          v 1 • EuclideanSpace.basisFun (Fin 2) ℝ 1) := congrArg D hv
      _ = _ := by erw [map_add, map_smul, map_smul]
  change ‖D v‖ ≤ max B 0 * ‖v‖
  rw [hD]
  calc
    _ ≤ ‖v 0 • D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1 • D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := norm_add_le _ _
    _ = ‖v 0‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖v 1‖ * ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖ := by rw [norm_smul, norm_smul]
    _ ≤ ‖v‖ * (‖D (EuclideanSpace.basisFun (Fin 2) ℝ 0)‖ +
        ‖D (EuclideanSpace.basisFun (Fin 2) ℝ 1)‖) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 0) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v 1) (norm_nonneg _))
    _ ≤ ‖v‖ * max B 0 := mul_le_mul_of_nonneg_left hsum (norm_nonneg v)
    _ = max B 0 * ‖v‖ := mul_comm _ _
end PoincareMT.LoopSpace
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
set_option backward.isDefEq.respectTransparency false in
theorem cYg
    {n : ℕ} {M : Type u} [Qc M]
    [Ql M] [Qq M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {s : Set (Qa ℝ (Fin n))} (hs : MeasurableSet s)
    (hse : s ⊆ e.source) :
    g.e6 (e '' s) =
      ∫⁻ x in s, ENNReal.ofReal (g.zR e x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have bZS : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  change Measure.euclideanHausdorffMeasure n (e '' s) = _
  apply Poincare.dx2.tyf
    e ?_ ?_ hs hse
  · intro x hx
    have h := g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx)) (bZS.mfderiv_injective hx)
    exact ⟨h.1.continuousAt, h.2⟩
  · intro x hx K hK
    obtain ⟨A, hA, hdet⟩ := g.dlk (bZS.mfderiv_injective hx)
    obtain ⟨U, hU, hxU, hUe, hcomp⟩ :=
      g.fb5 e he hei hx A hK
        (g.eKt
          (he.contMDiffAt (e.open_source.mem_nhds hx)) A hA hK)
    exact ⟨A, hdet, U, hU, hxU, hUe,
      fun z hz w hw ↦ (hcomp z hz w hw).1,
      fun z hz w hw ↦ (hcomp z hz w hw).2⟩
theorem dxu
    {n : ℕ} {M : Type u} [Qc M]
    [Ql M] [Qq M] [T3Space M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (e : Qt (Qa ℝ (Fin n)) M)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target) :
    ((g.e6.restrict e.target).map e.symm) =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (g.zR e x))).restrict
        e.source := by
  ext s hs
  have hm : AEMeasurable e.symm (g.e6.restrict e.target) :=
    e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hset : e.symm ⁻¹' s ∩ e.target = e '' (s ∩ e.source) := by
    ext y
    constructor
    · intro hy
      exact ⟨e.symm y, ⟨hy.1, e.map_target hy.2⟩, e.right_inv hy.2⟩
    · rintro ⟨x, ⟨hxs, hxe⟩, rfl⟩
      exact ⟨by simpa only [mem_preimage, e.left_inv hxe], e.map_source hxe⟩
  rw [Measure.map_apply_of_aemeasurable hm hs,
    Measure.restrict_apply' e.open_target.measurableSet, hset,
    g.cYg e he hei
      (hs.inter e.open_source.measurableSet) inter_subset_right,
    Measure.restrict_apply hs, withDensity_apply _ (hs.inter e.open_source.measurableSet)]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def aFF (g : RiemannianMetric n M) (p : M) :
    RiemannianMetric n (Poincare.atD (Qa ℝ (Fin n)) p) :=
  g.atF Subtype.val
    (Poincare.auM (𝓡 n) _)
omit [Qe (𝓡 n) ∞ M] in
private theorem sWG {U : Opens M} {γ : ℝ → M}
    (hγ : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (hU : ∀ t, γ t ∈ U) :
    Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun t => (⟨γ t, hU t⟩ : U)) := by
  intro t
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℝ, ℝ) (𝓡 n) 1)
    (fun t => (⟨γ t, hU t⟩ : U)) univ t).mp (hγ t)
theorem nXW {U : Opens M}
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (γ : ℝ → U) (hγ : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (a b : ℝ) :
    gU.pathELength γ a b = g.pathELength (Subtype.val ∘ γ) a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  unfold pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
  apply NNReal.eq
  change ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ =
    ‖mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (hinner (γ t) _ _)
theorem dw7 {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (x y : U) : gU.edist x y = g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have hU : ∀ t, γ t ∈ U := by
      intro t
      apply (show IsClopen (U : Set M) from ⟨hclosed, U.isOpen⟩).connectedComponent_subset
        (show γ 0 ∈ U by simpa [h0] using x.property)
      apply hγ.continuous.mapsTo_connectedComponent 0
      simp
    let γU : ℝ → U := fun t => ⟨γ t, hU t⟩
    have hγU : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γU := sWG hγ hU
    have hle : gU.edist x y ≤ gU.pathELength γU 0 1 :=
      Manifold.riemannianEDist_le_pathELength hγU.contMDiffOn
        (Subtype.ext h0) (Subtype.ext h1) zero_le_one
    rw [nXW g gU hinner γU hγU] at hle
    exact hle.trans_lt hlen
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have hle : g.edist x y ≤ g.pathELength (Subtype.val ∘ γ) 0 1 :=
      Manifold.riemannianEDist_le_pathELength
        (contMDiff_subtype_val.comp hγ).contMDiffOn
        (congrArg Subtype.val h0) (congrArg Subtype.val h1) zero_le_one
    rw [← nXW g gU hinner γ hγ] at hle
    exact hle.trans_lt hlen
theorem jew {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) {x y : M} (hx : x ∈ U)
    (hxy : g.edist x y < ⊤) : y ∈ U := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, h0, h1, hγ, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hxy zero_lt_one
  apply (show IsClopen (U : Set M) from ⟨hclosed, U.isOpen⟩).connectedComponent_subset hx
  rw [← h0, ← h1]
  apply hγ.continuous.mapsTo_connectedComponent 0
  simp
theorem jje {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (x : U) (r : ℝ) :
    Subtype.val '' gU.ball x r = g.ball x r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [ball, mem_ofPred_eq, dw7 hclosed g gU hinner] using hz
  · intro hy
    have hyU : y ∈ U := jew hclosed g x.property
      ((show g.edist x y < ENNReal.ofReal r from hy).trans_le le_top)
    refine ⟨⟨y, hyU⟩, ?_, rfl⟩
    simpa only [ball, mem_ofPred_eq, dw7 hclosed g gU hinner] using hy
theorem jey [T3Space M] {U : Opens M}
    (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (hcomplete : mC g) : mC gU := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mM : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Qu M := hcomplete
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mU : Qs U := EMetricSpace.ofRiemannianMetric (𝓡 n) U
  have hi : @Isometry U M mU.toPseudoEMetricSpace mM.toPseudoEMetricSpace Subtype.val :=
    fun x y => (dw7 hclosed g gU hinner x y).symm
  have hui := @Isometry.isUniformInducing U M mU.toPseudoEMetricSpace
    mM.toPseudoEMetricSpace Subtype.val hi
  apply @IsUniformInducing.completeSpace U M mU.toUniformSpace mM.toUniformSpace
    Subtype.val hui
  rw [Subtype.range_coe_subtype]
  change @IsComplete M mM.toUniformSpace (U : Set M)
  exact @IsClosed.isComplete M mM.toUniformSpace hcomplete (U : Set M) hclosed
theorem kHo [T3Space M] [Ql M] [Qq M]
    {U : Opens M} (hclosed : IsClosed (U : Set M))
    (g : RiemannianMetric n M) (gU : RiemannianMetric n U)
    (hinner : ∀ (x : U) (v w : Qb (𝓡 n) x),
      gU.inner x v w = g.inner x
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w))
    (x : U) (r : ℝ) :
    gU.e6 (gU.ball x r) = g.e6 (g.ball x r) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mM : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : U → Type _) :=
    ⟨gU.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : U → Type _) :=
    ⟨⟨gU.inner, gU.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let mU : Qs U := EMetricSpace.ofRiemannianMetric (𝓡 n) U
  have hi : @Isometry U M mU.toPseudoEMetricSpace mM.toPseudoEMetricSpace Subtype.val :=
    fun x y => (dw7 hclosed g gU hinner x y).symm
  have h := @Isometry.euclideanHausdorffMeasure_image U M mU _ _ mM _ _
    Subtype.val n hi (gU.ball x r)
  change g.e6 (Subtype.val '' gU.ball x r) =
    gU.e6 (gU.ball x r) at h
  simpa only [jje hclosed g gU hinner] using h.symm
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u v
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
theorem nXX
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (γ : ℝ → M) (hγ : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (a b : ℝ) :
    gM.pathELength γ a b = gN.pathELength (e ∘ γ) a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  unfold pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t (e.mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
  apply NNReal.eq
  change ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ =
    ‖mfderiv (𝓡 n) (𝓡 n) e (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (hinner (γ t) _ _)
theorem cN0
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (x y : M) : gM.edist x y = gN.edist (e x) (e y) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have hγM : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 (e.symm ∘ γ) :=
      (e.symm.contMDiff.of_le (by simp)).comp hγ
    have hle : gM.edist x y ≤ gM.pathELength (e.symm ∘ γ) 0 1 :=
      Manifold.riemannianEDist_le_pathELength hγM.contMDiffOn
        (by simp [h0]) (by simp [h1]) zero_le_one
    rw [nXX gM gN e hinner (e.symm ∘ γ) hγM] at hle
    have heq : e ∘ (e.symm ∘ γ) = γ := by funext s; simp
    rw [heq] at hle
    exact hle.trans_lt hlen
  · apply le_of_forall_gt
    intro r hr
    obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
    have hγN : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 (e ∘ γ) :=
      (e.contMDiff.of_le (by simp)).comp hγ
    have hle : gN.edist (e x) (e y) ≤ gN.pathELength (e ∘ γ) 0 1 :=
      Manifold.riemannianEDist_le_pathELength hγN.contMDiffOn
        (congrArg e h0) (congrArg e h1) zero_le_one
    rw [← nXX gM gN e hinner γ hγ] at hle
    exact hle.trans_lt hlen
theorem g6l
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (x : M) (r : ℝ) : e '' gM.ball x r = gN.ball (e x) r := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [ball, mem_ofPred_eq, cN0 gM gN e hinner] using hz
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simpa only [ball, mem_ofPred_eq, cN0 gM gN e hinner,
      e.apply_symm_apply] using hy
theorem g6m [T3Space M] [T3Space N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)) :
    mC gM ↔ mC gN := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨gM.inner, gM.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let mM : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let mN : Qs N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let ei : M ≃ᵢ N :=
    { e.toEquiv with
      isometry_toFun := fun x y => (cN0 gM gN e hinner x y).symm }
  exact ei.completeSpace_iff
theorem jev [T3Space M] [T3Space N]
    [Ql M] [Qq M] [Ql N] [Qq N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (s : Set M) : gN.e6 (e '' s) = gM.e6 s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨gM.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨gM.inner, gM.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let mM : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨gN.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let mN : Qs N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  have hi : @Isometry M N mM.toPseudoEMetricSpace mN.toPseudoEMetricSpace e :=
    fun x y => (cN0 gM gN e hinner x y).symm
  exact @Isometry.euclideanHausdorffMeasure_image M N mM _ _ mN _ _ e n hi s
theorem fEX [T3Space M] [T3Space N]
    [Ql M] [Qq M] [Ql N] [Qq N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric n N)
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (x : M) (r : ℝ) :
    gM.e6 (gM.ball x r) = gN.e6 (gN.ball (e x) r) := by
  rw [← g6l gM gN e hinner x r]
  exact (jev gM gN e hinner _).symm
end PoincareMT.RiemannianMetric
end
end
section
open scoped Manifold ContDiff Bundle
open Bundle
namespace PoincareMT
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
namespace RiemannianMetric
noncomputable def gradient (g : RiemannianMetric n M) (f : M → ℝ) (x : M) :
    Qb (𝓡 n) x :=
  (g.inner x).inverse (mvfderiv (𝓡 n) f x)
theorem aha (g : RiemannianMetric n M) (f : M → ℝ) (x : M)
    (v : Qb (𝓡 n) x) :
    g.inner x (g.gradient f x) v = mvfderiv (𝓡 n) f x v := by
  have hi : mvfderiv (𝓡 n) f x = g.inner x (g.gradient f x) :=
    (g.akx x).inverse_apply_eq.mp
      (rfl : (g.inner x).inverse (mvfderiv (𝓡 n) f x) = g.gradient f x)
  exact (congrArg (fun q ↦ q v) hi).symm
theorem aH7 (g : RiemannianMetric n M) {f : M → ℝ} {x : M}
    (hf : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
    Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (g.gradient f)) x := by
  apply g.fDJ
  have heq (y : M) : g.inner y (g.gradient f y) = mvfderiv (𝓡 n) f y := by
    ext v
    exact g.aha f y v
  simp_rw [heq]
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  convert hf.mfderiv_const (m := ∞) (by simp) using 1
  funext y
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv,
    NormedSpace.fromTangentSpace]
  rfl
theorem bp1 (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (g.gradient f)) :=
  fun x => g.aH7 (hf x)
theorem bBL (g : RiemannianMetric n M) {f h : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) :
    Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (g.gradient f x) (g.gradient h x)) := by
  intro x
  have hi := ((g.contMDiff x).clm_bundle_apply (g.aH7 (hf x))).clm_bundle_apply
    (g.aH7 (hh x))
  simpa using (contMDiffAt_totalSpace.mp hi).2
theorem cqP (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) :
    Qn (fun x => g.cV x (g.gradient f x)) :=
  (g.bBL hf hf).continuous.sqrt
theorem dw2 (g : RiemannianMetric n M)
    (f : M → ℝ) (x : M) :
    g.gradient f x = 0 ↔ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x = 0 := by
  constructor
  · intro h
    ext v
    have hi := g.aha f x v
    simpa [h, mvfderiv, NormedSpace.fromTangentSpace] using hi.symm
  · intro h
    simp [gradient, mvfderiv, h]
theorem b8S (g : RiemannianMetric n M)
    (f : M → ℝ) (x : M) :
    0 < g.cV x (g.gradient f x) ↔
      mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change 0 < ‖g.gradient f x‖ ↔ _
  rw [norm_pos_iff, ne_eq, g.dw2]
end RiemannianMetric
theorem aO.c7j {g : RiemannianMetric n M}
    (D : aO g) (f : M → ℝ) : D.gradient f = g.gradient f := rfl
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin m)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 m) ∞ N]
theorem nYi
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N) {F : M → N}
    (hF : Qj (𝓡 n) (𝓡 m) ∞ F)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (F x)
        (mfderiv (𝓡 n) (𝓡 m) F x v) (mfderiv (𝓡 n) (𝓡 m) F x w))
    (γ : ℝ → M) (hγ : Qj 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (a b : ℝ) :
    gM.pathELength γ a b = gN.pathELength (F ∘ γ) a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨gM.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 m) : N → Type _) := ⟨gN.toRiemannianMetric⟩
  unfold pathELength
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
    Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t (hF.mdifferentiable (by simp) (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  simp only [enorm_eq_nnnorm, ENNReal.coe_inj]
  apply NNReal.eq
  change ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1‖ =
    ‖mfderiv (𝓡 n) (𝓡 m) F (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)‖
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
  exact congrArg Real.sqrt (hinner (γ t) _ _)
theorem cN9
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N) {F : M → N}
    (hF : Qj (𝓡 n) (𝓡 m) ∞ F)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (F x)
        (mfderiv (𝓡 n) (𝓡 m) F x v) (mfderiv (𝓡 n) (𝓡 m) F x w))
    (x y : M) : gN.edist (F x) (F y) ≤ gM.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨gM.toRiemannianMetric⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 m) : N → Type _) := ⟨gN.toRiemannianMetric⟩
  apply le_of_forall_gt
  intro r hr
  obtain ⟨γ, h0, h1, hγ, hlen, _⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hle : gN.edist (F x) (F y) ≤ gN.pathELength (F ∘ γ) 0 1 :=
    Manifold.riemannianEDist_le_pathELength
      ((hF.of_le (by simp)).comp hγ).contMDiffOn
      (congrArg F h0) (congrArg F h1) zero_le_one
  rw [← nYi gM gN hF hinner γ hγ] at hle
  exact hle.trans_lt hlen
theorem je9 [T3Space M] [T3Space N]
    (gM : RiemannianMetric n M) (gN : RiemannianMetric m N) {F : M → N}
    (hF : Qj (𝓡 n) (𝓡 m) ∞ F) (hemb : Topology.IsClosedEmbedding F)
    (hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      gM.inner x v w = gN.inner (F x)
        (mfderiv (𝓡 n) (𝓡 m) F x v) (mfderiv (𝓡 n) (𝓡 m) F x w))
    (hc : mC gN) : mC gM := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) := ⟨gM.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨gM.inner, gM.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  letI mM : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 m) : N → Type _) := ⟨gN.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin m))
      (Qb (𝓡 m) : N → Type _) :=
    ⟨⟨gN.inner, gN.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  letI mN : Qs N := EMetricSpace.ofRiemannianMetric (𝓡 m) N
  let : Qu N := hc
  have zO : LipschitzWith 1 F := by
    intro x y
    change gN.edist (F x) (F y) ≤ (1 : ℝ≥0∞) * gM.edist x y
    simpa only [one_mul] using
      cN9 gM gN hF hinner x y
  apply EMetric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (zO.uniformContinuous.comp_cauchySeq hu)
  have hyr : y ∈ range F := hemb.isClosed_range.mem_of_tendsto hy
    (Eventually.of_forall (fun k => mem_range_self (u k)))
  obtain ⟨x, rfl⟩ := hyr
  exact ⟨x, hemb.isEmbedding.isInducing.tendsto_nhds_iff.mpr hy⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Manifold.ahV
variable {E : Type*} [Qi E] [Qr ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [Qc H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [Qc M]
  [Qd H M] [Qe I ∞ M] [I.Boundaryless]
  {E' : Type*} [Qi E'] [Qr ℝ E']
  {H' : Type*} [Qc H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [Qc N] [Qd H' N]
  {f : M → ℝ} (hf : Qj I 𝓘(ℝ, ℝ) ∞ f)
  (n : ℕ) [Fact (Module.finrank ℝ E = n + 1)]
  (U : Opens M) (hreg : ∀ x ∈ U, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ)
theorem kN3 (F : N → akZ f U c)
    {V : Set N} (hV : IsOpen V) :
    letI := ahu hf U hreg n c
    Qf J (𝓡 n) ∞ F V ↔
      Qf J I ∞ (aai f U c ∘ F) V := by
  let := ahu hf U hreg n c
  constructor
  · intro hF x hx
    exact ((cxU hf n c U hreg F x).mp
      ((hF x hx).contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt
  · intro hF x hx
    exact ((cxU hf n c U hreg F x).mpr
      ((hF x hx).contMDiffAt (hV.mem_nhds hx))).contMDiffWithinAt
end Poincare.Geometry.Manifold.ahV
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M]
  {f : M → ℝ} (hf : Qj (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
  (U : Opens M)
  (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0) (c : ℝ)
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem nYf (g : RiemannianMetric (n + 1) M)
    (x : akZ f U c) (v : Qa ℝ (Fin n)) :
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    (arI hf U hreg c g).cV x v =
      g.cV (aai f U c x)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c) x v) := rfl
theorem kN4
    {E' : Type*} [Qi E'] [Qr ℝ E']
    {H' : Type*} [Qc H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [Qc N] [Qd H' N]
    (g : RiemannianMetric (n + 1) M) (F : N → akZ f U c)
    {x : N} (hF : Qh J (𝓡 (n + 1)) ∞ (aai f U c ∘ F) x)
    (v : Qb J x) :
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    (arI hf U hreg c g).cV (F x)
        (mfderiv J (𝓡 n) F x v) =
      g.cV (aai f U c (F x))
        (mfderiv J (𝓡 (n + 1)) (aai f U c ∘ F) x v) := by
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  have fE0 := (cxU hf n c U hreg F x).mpr hF
  rw [nYf, mfderiv_comp x
    ((aTb hf U hreg n c (F x)).mdifferentiableAt (by simp))
    (fE0.mdifferentiableAt (by simp))]
  rfl
end PoincareMT.RiemannianMetric
end
section
open Set
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin (n+1))) M] [Qe (𝓡 (n+1)) ∞ M]
  {f : M → ℝ} (hf : Qj (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f)
  (U : TopologicalSpace.Opens M)
  (hreg : ∀ x∈U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x ≠ 0) (t : ℝ)
local instance : Fact (Module.finrank ℝ (Qa ℝ (Fin (n+1))) = n+1) :=
  ⟨finrank_euclideanSpace_fin⟩
theorem sW5 (g : RiemannianMetric (n+1) M)
    (c : ℝ) (hc : 0<c) :
    letI := ahu hf U hreg n t
    letI := alx hf U hreg n t
    (ac3 g c hc).arI hf U hreg t =
      ac3 (g.arI hf U hreg t) c hc := by
  rfl
theorem swL (g : RiemannianMetric (n+1) M)
    (c : ℝ) (hc : 0<c) (x y : akZ f U t) :
    letI := ahu hf U hreg n t
    letI := alx hf U hreg n t
    ((ac3 g c hc).arI hf U hreg t).edist x y =
      ENNReal.ofReal (Real.sqrt c) * (g.arI hf U hreg t).edist x y := by
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  rw [sW5]
  exact beT _ c hc x y
end PoincareMT.RiemannianMetric
end
section
open Complex Set MeasureTheory Metric
open scoped Topology ContDiff Convolution
namespace PoincareMT.q6
variable {V : Type*} [Qi V] [Qr ℂ V]
  [Qr ℝ V] [IsScalarTower ℝ ℂ V] [Qu V]
omit [Qu V] in
theorem sPF {f : ℂ → V}
    (hf : Jc ℝ 1 f) (hc : Qp f) (z : ℂ) :
    bbO (dkn f) z =
      dkn (bbO f) z := by
  have hi (d : ℂ) : Integrable (fun w : ℂ =>
      cOP w • fderiv ℝ f (z - w) d) :=
    (hc.fderiv_apply ℝ d).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℂ)
      g9m.locallyIntegrable
      ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) z
  unfold bbO
  rw [kMk hf hc, kMk hf hc]
  change (1 / 2 : ℝ) • ((∫ w : ℂ, cOP w •
      fderiv ℝ f (z - w) 1) + I •
      (∫ w : ℂ, cOP w • fderiv ℝ f (z - w) I)) =
    ∫ w : ℂ, cOP w • ((1 / 2 : ℝ) •
      (fderiv ℝ f (z - w) 1 + I • fderiv ℝ f (z - w) I))
  simp_rw [smul_comm (cOP _) (1 / 2 : ℝ), smul_add,
    smul_comm (cOP _) I]
  have h1 : Integrable (fun w : ℂ => (1 / 2 : ℝ) •
      cOP w • fderiv ℝ f (z - w) 1) := (hi 1).smul _
  have h2 : Integrable (fun w : ℂ => (1 / 2 : ℝ) • I •
      cOP w • fderiv ℝ f (z - w) I) := ((hi I).smul I).smul _
  rw [integral_add h1 h2]
  simp only [integral_smul]
theorem sPG {f : ℂ → V}
    (hf : Jc ℝ 1 f) (hc : Qp f)
    (hs : tsupport f ⊆ closedBall (0 : ℂ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bbO (dkn f) z = f z := by
  rw [sPF hf hc,
    sPH hf]
  have hzero (θ : ℝ) : f (z - circleMap 0 3 θ) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    have hb := hs ht
    rw [mem_closedBall_zero_iff] at hb
    have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hn := norm_sub_le z (z - circleMap 0 3 θ)
    have he : z - (z - circleMap 0 3 θ) = circleMap 0 3 θ := by abel
    rw [he, norm_circleMap_zero] at hn
    norm_num at hn
    linarith
  simp_rw [hzero, zero_sub]
  rw [intervalIntegral.integral_const, smul_smul]
  have hp : -(1 / (2 * Real.pi)) * (Real.pi - -Real.pi) = (-1 : ℝ) := by
    field_simp
    ring
  rw [hp, neg_one_smul, neg_neg]
end PoincareMT.q6
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem d3x (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) (i j : Fin 2) :
    xZ g f z i j = xZ g f z j i :=
  g.symm _ _ _
theorem bZU (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) (i : Fin 2) :
    0 ≤ xZ g f z i i := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact real_inner_self_nonneg
    (x := mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
theorem dj4 (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) :
    0 ≤ Matrix.det (xZ g f z) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let d := mfderiv (𝓡 2) (𝓡 n) f z
  let v := fun i => d (EuclideanSpace.basisFun (Fin 2) ℝ i)
  rw [Matrix.det_fin_two, d3x g f z 1 0]
  exact sub_nonneg.mpr (real_inner_mul_inner_self_le (v 0) (v 1))
theorem ckn (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : 0 ≤ abV g f z :=
  Real.sqrt_nonneg _
theorem ckr (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : 0 ≤ agl g f z := by
  unfold agl
  rw [Matrix.trace_fin_two]
  exact mul_nonneg (by norm_num)
    (add_nonneg (bZU g f z 0)
      (bZU g f z 1))
theorem fDD (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) :
    abV g f z ≤ agl g f z := by
  unfold abV
  apply Real.sqrt_le_iff.mpr
  refine ⟨ckr g f z, ?_⟩
  rw [max_le_iff]
  refine ⟨sq_nonneg _, ?_⟩
  unfold agl
  rw [Matrix.trace_fin_two, Matrix.det_fin_two, d3x g f z 1 0]
  nlinarith [sq_nonneg (xZ g f z 0 0 - xZ g f z 1 1),
    sq_nonneg (xZ g f z 0 1)]
theorem sIW (g : RiemannianMetric n M)
    (f : aW → M) (z : aW)
    (ayt : xZ g f z 0 0 = xZ g f z 1 1)
    (kKY : xZ g f z 0 1 = 0) :
    abV g f z = agl g f z := by
  have hnonneg := bZU g f z 1
  unfold abV agl
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, kKY, zero_mul, sub_zero, ayt]
  rw [max_eq_right (mul_nonneg hnonneg hnonneg), Real.sqrt_mul_self hnonneg]
  ring
theorem g8J (g : RiemannianMetric n M)
    (f : aZ → M) : 0 ≤ aGY g f :=
  integral_nonneg (ckn g (f ∘ aeJ))
theorem jhd (g : RiemannianMetric n M)
    (f : aZ → M) : 0 ≤ aOV g f :=
  integral_nonneg (ckr g (f ∘ aeJ))
theorem kKZ (g : RiemannianMetric n M)
    (f : aZ → M) (zQ : Integrable (bBX g f) volume) :
    aGY g f ≤ aOV g f :=
  integral_mono_of_nonneg
    (Filter.Eventually.of_forall (ckn g (f ∘ aeJ)))
    zQ
    (Filter.Eventually.of_forall (fDD g (f ∘ aeJ)))
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Bundle
open scoped Topology ENNReal Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def g9r (g : RiemannianMetric n M) (e : Qt M E)
    (y : E) : E →L[ℝ] E →L[ℝ] ℝ := q6.aGB g e.symm y
theorem sQx (g : RiemannianMetric n M)
    (e : Qt M E) (y v w : E) :
    g9r g e y v w = g.inner (e.symm y)
      (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y w) := rfl
theorem sQy (g : RiemannianMetric n M)
    (e : Qt M E)
    (hei : Qf (𝓡 n) (𝓡 n) 1 e.symm e.target) :
    Qm (g9r g e) e.target := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg E (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have aPw (v : E) : Qm (fun y : E =>
      (⟨e.symm y, mfderiv (𝓡 n) (𝓡 n) e.symm y v⟩ : Qz (𝓡 n) M))
      e.target := by
    have ht := hei.continuousOn_tangentMapWithin le_rfl e.open_target.uniqueMDiffOn
    have hp := ht.comp
      ((tangentBundleModelSpaceHomeomorph (𝓡 n)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := v)))).continuousOn (fun _ hy => hy)
    apply hp.congr
    intro y hy
    change (⟨e.symm y, mfderiv (𝓡 n) (𝓡 n) e.symm y v⟩ : Qz (𝓡 n) M) =
      ⟨e.symm y, mfderivWithin (𝓡 n) (𝓡 n) e.symm e.target y v⟩
    erw [mfderivWithin_of_mem_nhds (e.open_target.mem_nhds hy)]
  apply continuousOn_clm_apply.mpr
  intro v
  apply continuousOn_clm_apply.mpr
  intro w
  change Qm (fun y => g.inner (e.symm y)
    (mfderiv (𝓡 n) (𝓡 n) e.symm y v) (mfderiv (𝓡 n) (𝓡 n) e.symm y w)) e.target
  exact (aPw v).inner_bundle (aPw w)
theorem sQz (g : RiemannianMetric n M)
    (e : Qt M E) (he : e.MDifferentiable (𝓡 n) (𝓡 n))
    {f : aW → M} {z : aW} (hf : ContinuousAt f z) (hz : f z ∈ e.source)
    (i j : Fin 2) :
    xZ g f z i j = g9r g e (e (f z))
      (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  have hd := q6.nRk e he hf hz
  have heq := e.left_inv hz
  have hi (v w : E) : g.inner (e.symm (e (f z))) v w = g.inner (f z) v w :=
    congrArg (fun p : M => g.inner p v w) heq
  simp only [xZ, sQx, hd, hi]
  rfl
end PoincareMT
end
end
section
open scoped Manifold ContDiff Bundle Topology
open Bundle Manifold Set
universe u
namespace PoincareMT.beW
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
private theorem g8b
    [Qe (𝓡 n) ∞ M]
    {F G : Type*} [Qi F] [Qr ℝ F]
    [Qi G] [Qr ℝ G] [FiniteDimensional ℝ F]
    {f : M → F →L[ℝ] G} {p : M} :
    Qh (𝓡 n) 𝓘(ℝ, F →L[ℝ] G) ∞ f p ↔
      ∀ v : F, Qh (𝓡 n) 𝓘(ℝ, G) ∞ (fun q => f q v) p := by
  constructor
  · intro h v
    exact h.clm_apply (contMDiffAt_const (c := v))
  · intro h
    rw [contMDiffAt_iff_source]
    rw [contMDiffWithinAt_iff_contDiffWithinAt]
    apply contDiffWithinAt_infty.mpr
    intro m
    let d := Module.finrank ℝ F
    have hd : d = Module.finrank ℝ (Fin d → ℝ) :=
      (Module.finrank_fin_fun ℝ).symm
    let e₁ := ContinuousLinearEquiv.ofFinrankEq hd
    let e₂ := (e₁.arrowCongr (ContinuousLinearEquiv.refl ℝ G)).trans
      (ContinuousLinearEquiv.piRing (Fin d))
    let c : (Qa ℝ (Fin n)) → F →L[ℝ] G := fun z => f ((extChartAt (𝓡 n) p).symm z)
    have hs : ∀ i : Fin d, Jj ℝ m
        (fun z => (e₂ (c z)) i) (Set.range (𝓡 n)) (extChartAt (𝓡 n) p p) := by
      intro i
      have hi := (contMDiffAt_iff_source.mp (h (e₁.symm (Pi.single i 1)))).contDiffWithinAt
      have hi' : Jj ℝ m
          (fun z => f ((extChartAt (𝓡 n) p).symm z) (e₁.symm (Pi.single i 1)))
          (Set.range (𝓡 n)) (extChartAt (𝓡 n) p p) := by
        exact hi.of_le (mod_cast le_top)
      have heq : (fun z => e₂ (c z) i) =
          (fun z => f ((extChartAt (𝓡 n) p).symm z)
            (e₁.symm (Pi.single i 1))) := by
        funext z
        simp [c, e₂, ContinuousLinearEquiv.trans_apply,
          ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.refl_apply,
          ContinuousLinearEquiv.piRing, LinearEquiv.piRing_apply]
      rw [heq]
      exact hi'
    have hc : Jj ℝ m (fun z => e₂ (c z))
        (Set.range (𝓡 n)) (extChartAt (𝓡 n) p p) := by
      rw [contDiffWithinAt_pi]
      exact hs
    have wL : Jj ℝ m (fun z => e₂.symm (e₂ (c z)))
        (Set.range (𝓡 n)) (extChartAt (𝓡 n) p p) :=
      (contDiffWithinAt_const (c := e₂.symm.toContinuousLinearMap)).clm_apply hc
    simpa [c, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using wL
variable [Qe (𝓡 n) ∞ M]
private noncomputable def oX (p : M) (v : (Qa ℝ (Fin n))) (q : M) :
    Qb (𝓡 n) q :=
  (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).symmL ℝ q v
private theorem aXO (p : M) (v : (Qa ℝ (Fin n))) :
    Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (fun q =>
      TotalSpace.mk' (Qa ℝ (Fin n)) q (oX p v q))
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).baseSet := by
  rw [(trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
    p).contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
  refine (contMDiffOn_const (c := v)).congr ?_
  intro q hq
  simpa [oX, Bundle.Trivialization.symmL_apply _ hq] using
    congrArg Prod.snd
      ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p).apply_mk_symm hq v)
private theorem sFl
    (g : RiemannianMetric n M)
    {U : Set M} (hU : IsOpen U)
    (X Y Z : (x : M) → Qb (𝓡 n) x)
    (hX : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% X) U)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Y) U)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Z) U) :
    Qf (𝓡 n) 𝓘(ℝ) ∞ (bp2 g X Y Z) U := by
  intro x hx
  have hXp := (hX x hx).contMDiffAt (hU.mem_nhds hx)
  have hYp := (hY x hx).contMDiffAt (hU.mem_nhds hx)
  have hZp := (hZ x hx).contMDiffAt (hU.mem_nhds hx)
  let : Qe (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞)
      (by
        rw [minSmoothness_of_isRCLikeNormedField]
        exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  let : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hXY : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun q => g.inner q (X q) (Y q)) U := hX.inner_bundle hY
  have hZX : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun q => g.inner q (Z q) (X q)) U := hZ.inner_bundle hX
  have hYZ : Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun q => g.inner q (Y q) (Z q)) U := hY.inner_bundle hZ
  have g8c := (hXY x hx).contMDiffAt (hU.mem_nhds hx)
  have g8d := (hZX x hx).contMDiffAt (hU.mem_nhds hx)
  have g8e := (hYZ x hx).contMDiffAt (hU.mem_nhds hx)
  have g8f := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q => (g.inner q) (Y q) (Z q))
    (g8e.mfderiv_const (m := ∞) (n := ∞) (by simp)) hXp g8e
  have g8g := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q => (g.inner q) (Z q) (X q))
    (g8d.mfderiv_const (m := ∞) (n := ∞) (by simp)) hYp g8d
  have g8h := ContMDiffAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := fun q => (g.inner q) (X q) (Y q))
    (g8c.mfderiv_const (m := ∞) (n := ∞) (by simp)) hZp g8c
  have fDx := hXp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hYp (by simp)
  have fDy := hXp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZp (by simp)
  have fDz := hYp.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZp (by simp)
  have kJB := fDx.inner_bundle hZp
  have kJC := hYp.inner_bundle fDy
  have kJD := hXp.inner_bundle fDz
  have kJE := (Bundle.contMDiffAt_totalSpace.mp g8f).2
  have kJF := (Bundle.contMDiffAt_totalSpace.mp g8g).2
  have kJG := (Bundle.contMDiffAt_totalSpace.mp g8h).2
  have hsum := (((((kJE.add kJF).sub kJG).add kJB).sub
    kJC).sub kJD)
  convert (hsum.contMDiffWithinAt.mono (subset_univ U)) using 1
  funext y
  simp only [id_eq, trivializationAt_model_space_apply, Pi.add_apply]
  change
    (NormedSpace.fromTangentSpace _
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (Y q)) (Z q)) y (X y)) +
        NormedSpace.fromTangentSpace _
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (Z q)) (X q)) y (Y y)) -
      NormedSpace.fromTangentSpace _
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (X q)) (Y q)) y (Z y))) +
      inner ℝ (VectorField.mlieBracket (𝓡 n) X Y y) (Z y) -
        inner ℝ (Y y) (VectorField.mlieBracket (𝓡 n) X Z y) -
      inner ℝ (X y) (VectorField.mlieBracket (𝓡 n) Y Z y) =
    (NormedSpace.fromTangentSpace _
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (Y q)) (Z q)) y (X y)) +
        NormedSpace.fromTangentSpace _
          (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (Z q)) (X q)) y (Y y)) -
      NormedSpace.fromTangentSpace _
        (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun q => ((g.inner q) (X q)) (Y q)) y (Z y))) +
      inner ℝ (VectorField.mlieBracket (𝓡 n) X Y y) (Z y) -
        inner ℝ (Y y) (VectorField.mlieBracket (𝓡 n) X Z y) -
      inner ℝ (X y) (VectorField.mlieBracket (𝓡 n) Y Z y)
  ring
theorem g8a
    (g : RiemannianMetric n M)
    (A : (Y : (x : M) → Qb (𝓡 n) x) →
      (x : M) → Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)
    (hA : ∀ (X Y Z : (x : M) → Qb (𝓡 n) x) {x : M},
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% X) x →
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% Y) x →
      Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) (T% Z) x →
      g.inner x (A Y x (X x)) (Z x) =
        (1 / 2 : ℝ) * bp2 g X Y Z x)
    {U : Set M} (hU : IsOpen U)
    (Y : (x : M) → Qb (𝓡 n) x)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞ (T% Y) U) :
    Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)))) ∞
      (fun x => TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ]
        (Qa ℝ (Fin n))) x (A Y x)) U := by
  intro p hp
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) p
  have hep : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have e9A : IsOpen e.baseSet := e.open_baseSet
  let G : (q : M) → (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ := fun q =>
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
      ((Qa ℝ (Fin n)) →L[ℝ] ℝ) (fun x => Qb (𝓡 n) x →L[ℝ] ℝ)
      p q p q (g.inner q)
  let B : (q : M) → (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) := fun q =>
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
      (Qa ℝ (Fin n)) (Qb (𝓡 n)) p q p q (A Y q)
  have hG : Qh (𝓡 n)
      𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ) ∞ G p := by
    dsimp [G]
    have hg := g.contMDiff p
    have hc := (contMDiffAt_hom_bundle (fun q =>
      (TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ]
        (Qa ℝ (Fin n)) →L[ℝ] ℝ) q (g.inner q) :
        TotalSpace ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)) →L[ℝ] ℝ)
          (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)))).mp hg
    exact hc.2
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) p
  let : Qu (Qb (𝓡 n) p) := FiniteDimensional.complete ℝ _
  have apS : (G p).IsInvertible := by
    let eT := e.continuousLinearEquivAt ℝ p hep
    let kJH := eT.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    rw [show G p =
      (kJH : (TangentSpace (𝓡 n) p →L[ℝ] ℝ) →L[ℝ] ((EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)) ∘L
        (g.inner p) ∘L (eT.symm : (EuclideanSpace ℝ (Fin n)) →L[ℝ] TangentSpace (𝓡 n) p) by
      ext v w
      dsimp [G]
      rw [inCoordinates_apply_eq₂ (F₁ := EuclideanSpace ℝ (Fin n))
        (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
        (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
        (E₃ := fun _ : M => ℝ) hep hep (by simp)]
      simp [e, eT, kJH, ContinuousLinearEquiv.arrowCongr_apply,
        ContinuousLinearEquiv.refl_apply]
    ]
    have hi : (g.inner p).IsInvertible := nQ8 g p
    have ays : (kJH : (Qb (𝓡 n) p →L[ℝ] ℝ) →L[ℝ]
        ((Qa ℝ (Fin n)) →L[ℝ] ℝ)).IsInvertible := ContinuousLinearMap.isInvertible_equiv
    have hT : (eT.symm : (Qa ℝ (Fin n)) →L[ℝ] Qb (𝓡 n) p).IsInvertible :=
      ContinuousLinearMap.isInvertible_equiv
    exact ays.comp (hi.comp hT)
  have g8i : Qh (𝓡 n)
      𝓘(ℝ, ((Qa ℝ (Fin n)) →L[ℝ] ℝ) →L[ℝ] (Qa ℝ (Fin n))) ∞
      (fun q => ContinuousLinearMap.inverse (G q)) p := by
    exact (apS.contDiffAt_map_inverse.contMDiffAt.comp p hG)
  have hB : Qh (𝓡 n)
      𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) ∞ B p := by
    apply (g8b).2
    intro v
    have hQv : Qh (𝓡 n) 𝓘(ℝ, (Qa ℝ (Fin n)) →L[ℝ] ℝ) ∞
        (fun q => (G q).comp (B q) v) p := by
      apply (g8b).2
      intro w
      have hv : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
          (T% (oX p v)) p := by
        exact (aXO p v p hep).contMDiffAt
          (e.open_baseSet.mem_nhds hep)
      have hw : Qh (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
          (T% (oX p w)) p := by
        exact (aXO p w p hep).contMDiffAt
          (e.open_baseSet.mem_nhds hep)
      have hvU : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
          (T% (oX p v)) (U ∩ e.baseSet) :=
        (aXO p v).mono inter_subset_right
      have hwU : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
          (T% (oX p w)) (U ∩ e.baseSet) :=
        (aXO p w).mono inter_subset_right
      have hYU : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n)))) ∞
          (T% Y) (U ∩ e.baseSet) :=
        hY.mono inter_subset_left
      have hR := sFl g (hU.inter e.open_baseSet)
        (oX p v) Y (oX p w) hvU hYU hwU
      have heq : ∀ᶠ q in 𝓝 p, (G q) (B q v) w =
          (1 / 2 : ℝ) * bp2 g (oX p v) Y (oX p w) q := by
        filter_upwards [hU.mem_nhds hp, e.open_baseSet.mem_nhds hep] with q hq hqe
        have hXq : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n))))
            (T% (oX p v)) q :=
          ((aXO p v q hqe).contMDiffAt
            (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq) |>.mdifferentiableAt (by simp)
        have hZq : Qk (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, (Qa ℝ (Fin n))))
            (T% (oX p w)) q :=
          ((aXO p w q hqe).contMDiffAt
            (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
        rw [show (G q) (B q v) w =
          g.inner q (A Y q (oX p v q)) (oX p w q) by
          dsimp [G, B]
          rw [inCoordinates_apply_eq₂ (F₁ := EuclideanSpace ℝ (Fin n))
            (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
            (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
            (E₃ := fun _ : M => ℝ) hqe hqe (by simp)]
          rw [ContinuousLinearMap.inCoordinates_eq hqe hqe]
          simp only [Trivial.fiberBundle_trivializationAt',
            Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
            ContinuousLinearMap.comp_apply]
          have hcancel : ∀ z : TangentSpace (𝓡 n) q,
              e.symmL ℝ q ((e.continuousLinearEquivAt ℝ q hqe) z) = z := by
            intro z
            rw [← e.symm_continuousLinearEquivAt_eq' hqe]
            exact (e.continuousLinearEquivAt ℝ q hqe).symm_apply_apply z
          have g5V : ∀ z : TangentSpace (𝓡 n) q,
              (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p).symmL ℝ q
                  ((trivializationAt (EuclideanSpace ℝ (Fin n))
                    (TangentSpace (𝓡 n)) p).continuousLinearEquivAt ℝ q hqe z) = z := by
            simpa [e] using hcancel
          rw [← Bundle.Trivialization.symmL_apply (R := ℝ) e hqe]
          rw [Bundle.Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) e hqe]
          dsimp [e]
          rw [g5V]
          simp only [oX]
          rw [Bundle.Trivialization.symmL_apply (R := ℝ)
            (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) p) hqe w]
        ]
        exact hA _ _ _ hXq hYq hZq
      have kF : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (1 / 2 : ℝ)) p :=
        contMDiffAt_const
      have hscalar : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun q => (G q) (B q v) w) p :=
        (kF.smul
          ((hR p ⟨hp, hep⟩).contMDiffAt
            ((hU.inter e.open_baseSet).mem_nhds ⟨hp, hep⟩))).congr_of_eventuallyEq
          heq
      convert hscalar using 1
      simp only [ContinuousLinearMap.comp_apply]
    have kJI := g8i.clm_apply hQv
    have e9B : ∀ᶠ q in 𝓝 p,
        (ContinuousLinearMap.inverse (G q)) ((G q).comp (B q) v) = B q v := by
      filter_upwards [hU.mem_nhds hp, e.open_baseSet.mem_nhds hep] with q hq hqe
      have hGq : (G q).IsInvertible := by
        rw [show G q =
          (e.continuousLinearEquivAt ℝ q hqe).arrowCongr (1 : ℝ ≃L[ℝ] ℝ) ∘L
            (g.inner q) ∘L
            (e.continuousLinearEquivAt ℝ q hqe).symm by
          ext a b
          dsimp [G]
          rw [inCoordinates_apply_eq₂ (F₁ := EuclideanSpace ℝ (Fin n))
            (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
            (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
            (E₃ := fun _ : M => ℝ) hqe hqe (by simp)]
          simp [e]
          rfl
        ]
        have hi : (g.inner q).IsInvertible := nQ8 g q
        have ays :
            ((e.continuousLinearEquivAt ℝ q hqe).arrowCongr
              (1 : ℝ ≃L[ℝ] ℝ) :
              (Qb (𝓡 n) q →L[ℝ] ℝ) →L[ℝ]
                ((Qa ℝ (Fin n)) →L[ℝ] ℝ)).IsInvertible :=
          ContinuousLinearMap.isInvertible_equiv
        have hT :
            ((e.continuousLinearEquivAt ℝ q hqe).symm :
              (Qa ℝ (Fin n)) →L[ℝ] Qb (𝓡 n) q).IsInvertible :=
          ContinuousLinearMap.isInvertible_equiv
        exact ays.comp (hi.comp hT)
      have hcomp := ContinuousLinearMap.IsInvertible.inverse_comp_self hGq
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        congrArg (fun L : (Qa ℝ (Fin n)) →L[ℝ]
          (Qa ℝ (Fin n)) => L ((B q) v)) hcomp
    change Qh (𝓡 n) 𝓘(ℝ, (Qa ℝ (Fin n))) ∞ (fun q => (B q) v) p
    exact kJI.congr_of_eventuallyEq (Filter.EventuallyEq.symm e9B)
  have ajC := (contMDiffAt_hom_bundle (fun q =>
      (TotalSpace.mk' ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n))) q (A Y q) :
        TotalSpace ((Qa ℝ (Fin n)) →L[ℝ] (Qa ℝ (Fin n)))
          (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x)))).mpr
      ⟨contMDiffAt_id, hB⟩
  simpa [TotalSpace.mk'] using ajC.contMDiffWithinAt
end PoincareMT.beW
end
section
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Ql M] [Qq M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem djz (g : RiemannianMetric n M) (c : ℝ)
    (hc : 0 < c) :
    (ac3 g c hc).e6 =
      ENNReal.ofReal (Real.sqrt c) ^ n • g.e6 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₁ : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let H₁ := @Measure.hausdorffMeasure M m₁ inferInstance inferInstance (n : ℝ)
  let g' := ac3 g c hc
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g'.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g'.inner, g'.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₂ : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let H₂ := @Measure.hausdorffMeasure M m₂ inferInstance inferInstance (n : ℝ)
  let C : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have aLJ : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt c) :=
    ENNReal.ofReal_coe_nnreal.symm
  have aYC : C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hne : (C : ℝ≥0∞) ≠ 0 := by
    rw [aLJ]
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  have zO : @LipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C id := by
    intro x y
    change g'.edist x y ≤ (C : ℝ≥0∞) * g.edist x y
    rw [beT, ← aLJ]
  have fDA : @AntilipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C⁻¹ id := by
    intro x y
    change g.edist x y ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * g'.edist x y
    rw [beT, ENNReal.coe_inv aYC, ← aLJ]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.coe_ne_top, one_mul]
  have hH : H₂ = (C : ℝ≥0∞) ^ n • H₁ := by
    ext s hs
    have hup : H₂ s ≤ (C : ℝ≥0∞) ^ n * H₁ s := by
      simpa only [Set.image_id, ENNReal.rpow_natCast] using
        (@LipschitzWith.hausdorffMeasure_image_le M M m₁ m₂
          inferInstance inferInstance inferInstance inferInstance (K := C) (f := id)
          zO (d := (n : ℝ)) (by positivity) s)
    have hlo : H₁ s ≤ ((C : ℝ≥0∞) ^ n)⁻¹ * H₂ s := by
      simpa only [Set.image_id, ENNReal.rpow_natCast,
        ENNReal.coe_inv aYC, ENNReal.inv_pow] using
        (@AntilipschitzWith.le_hausdorffMeasure_image M M m₁ m₂
          inferInstance inferInstance inferInstance inferInstance (K := C⁻¹) (f := id)
          (d := (n : ℝ)) fDA (by positivity) s)
    have hmul : (C : ℝ≥0∞) ^ n * H₁ s ≤
        (C : ℝ≥0∞) ^ n * (((C : ℝ≥0∞) ^ n)⁻¹ * H₂ s) := by
      gcongr
    rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hne)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul] at hmul
    exact le_antisymm hup hmul
  change _ • H₂ = ENNReal.ofReal (Real.sqrt c) ^ n • (_ • H₁)
  rw [hH, aLJ, smul_comm]
end PoincareMT
end
end
section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
section Balls
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem d2v [Ql M] [Qq M] [T3Space M]
    (g : RiemannianMetric n M) (c : ℝ) (hc : 0 < c)
    (x : M) (r : ℝ) :
    (ac3 g c hc).ball x r = g.ball x (r / Real.sqrt c) := by
  have yT : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hne : ENNReal.ofReal (Real.sqrt c) ≠ 0 := (ENNReal.ofReal_pos.mpr yT).ne'
  ext y
  simp only [RiemannianMetric.ball, Set.mem_ofPred_eq, beT,
    ENNReal.ofReal_div_of_pos yT]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
end Balls
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
variable [Ql M] [Qq M] [T3Space M]
theorem nRa (g : RiemannianMetric 3 M) (c : ℝ)
    (hc : 0 < c) (s : Set M) :
    (ac3 g c hc).cOu s =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * g.cOu s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₁ : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have je1 : @Measure.hausdorffMeasure M m₁ inferInstance inferInstance (3 : ℝ) =
      g.cOu := rfl
  let g' := ac3 g c hc
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g'.toRiemannianMetric⟩
  let : Qg (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g'.inner, g'.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let m₂ : Qs M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  have je2 : @Measure.hausdorffMeasure M m₂ inferInstance inferInstance (3 : ℝ) =
      g'.cOu := rfl
  let C : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg c⟩
  have aLJ : (C : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt c) :=
    ENNReal.ofReal_coe_nnreal.symm
  have aYC : C ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hne : (C : ℝ≥0∞) ≠ 0 := by
    rw [aLJ]
    exact (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hc)).ne'
  have zO : @LipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C id := by
    intro x y
    change g'.edist x y ≤ (C : ℝ≥0∞) * g.edist x y
    rw [beT, ← aLJ]
  have fDA : @AntilipschitzWith M M m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace C⁻¹ id := by
    intro x y
    change g.edist x y ≤ ((C⁻¹ : ℝ≥0) : ℝ≥0∞) * g'.edist x y
    rw [beT, ENNReal.coe_inv aYC, ← aLJ]
    rw [← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.coe_ne_top, one_mul]
  have hup : g'.cOu s ≤ (C : ℝ≥0∞) ^ 3 * g.cOu s := by
    simpa only [Set.image_id, Nat.cast_ofNat, ENNReal.rpow_ofNat, je1, je2] using
      (@LipschitzWith.hausdorffMeasure_image_le M M m₁ m₂
        inferInstance inferInstance inferInstance inferInstance (K := C) (f := id)
        zO (d := (3 : ℕ)) (by positivity) s)
  have hlo : g.cOu s ≤ ((C : ℝ≥0∞) ^ 3)⁻¹ * g'.cOu s := by
    simpa only [Set.image_id, Nat.cast_ofNat, ENNReal.rpow_ofNat,
      ENNReal.coe_inv aYC, ENNReal.inv_pow, je1, je2] using
      (@AntilipschitzWith.le_hausdorffMeasure_image M M m₁ m₂
        inferInstance inferInstance inferInstance inferInstance (K := C⁻¹) (f := id)
        (d := (3 : ℕ)) fDA (by positivity) s)
  have hmul : (C : ℝ≥0∞) ^ 3 * g.cOu s ≤
      (C : ℝ≥0∞) ^ 3 * (((C : ℝ≥0∞) ^ 3)⁻¹ * g'.cOu s) := by
    gcongr
  rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero _ hne)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top), one_mul] at hmul
  simpa only [aLJ] using le_antisymm hup hmul
theorem sFo (g : RiemannianMetric 3 M) (c : ℝ)
    (hc : 0 < c) (s : Set M) :
    dj0 (ac3 g c hc) s =
      ENNReal.ofReal (Real.sqrt c) ^ 3 * dj0 g s := by
  simp only [sEK, Measure.smul_apply, smul_eq_mul,
    nRa]
  ac_rfl
end PoincareMT
end
section
open Bundle Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace PoincareMT
variable {E : Type*} [Qi E] [Qr ℝ E]
  {M : Type u} [Qc M] [Qd E M]
  [Qe 𝓘(ℝ, E) 1 M]
  [RiemannianBundle (Qb 𝓘(ℝ, E) : M → Type _)]
  [Qg E (Qb 𝓘(ℝ, E) : M → Type _)]
  [∀ z : E, Qi (Qb 𝓘(ℝ, E) z)]
theorem sFC
    [∀ z : E, Qr ℝ (Qb 𝓘(ℝ, E) z)]
    (x : M) {C : ℝ} (hC : 1 < C) :
    ∃ e : Qt M (Qb 𝓘(ℝ, E) x),
      x ∈ e.source ∧
      Qf 𝓘(ℝ, E) 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 1 e e.source ∧
      Qf 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 𝓘(ℝ, E) 1 e.symm e.target ∧
      (∀ᶠ y in 𝓝 x,
        ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qb 𝓘(ℝ, E) x) e y‖ < C) ∧
      (∀ᶠ a in 𝓝 (e x),
        ‖mfderiv 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 𝓘(ℝ, E) e.symm a‖ < C) := by
  let t := trivializationAt E (Qb 𝓘(ℝ, E) : M → Type _) x
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let A := t.continuousLinearEquivAt ℝ x hx
  let L := t.symmL ℝ x
  let e : Qt M (Qb 𝓘(ℝ, E) x) :=
    (chartAt E x).trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsource : e.source = (extChartAt 𝓘(ℝ, E) x).source := by
    simp [e]
  have htarget : e.target = A ⁻¹' (extChartAt 𝓘(ℝ, E) x).target := by
    ext a
    simp [e]
  have he : (e : M → Qb 𝓘(ℝ, E) x) =
      L ∘ extChartAt 𝓘(ℝ, E) x := by
    change (A.symm : E → Qb 𝓘(ℝ, E) x) ∘ extChartAt 𝓘(ℝ, E) x = _
    rw [show (A.symm : E → TangentSpace 𝓘(ℝ, E) x) = L from
      t.symm_continuousLinearEquivAt_eq hx]
  have hei : (e.symm : Qb 𝓘(ℝ, E) x → M) =
      (extChartAt 𝓘(ℝ, E) x).symm ∘ A := rfl
  have hxe : x ∈ e.source := by rw [hsource]; exact mem_extChartAt_source x
  have hf : Qf 𝓘(ℝ, E) 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 1 e e.source := by
    rw [he, hsource]
    simpa only [extChartAt_source] using
      L.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (x := x))
  have hh : Qf 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 𝓘(ℝ, E) 1 e.symm e.target := by
    rw [hei, htarget]
    exact (contMDiffOn_extChartAt_symm x).comp
      A.toContinuousLinearMap.contMDiff.contMDiffOn (fun _ ha => ha)
  have hd (y : M) (hy : y ∈ e.source) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Qb 𝓘(ℝ, E) x) e y =
        L ∘L t.continuousLinearMapAt ℝ y := by
    have hy' : y ∈ (chartAt E x).source := by
      simpa only [hsource, extChartAt_source] using hy
    rw [he, mfderiv_comp y L.differentiableAt.mdifferentiableAt
      (mdifferentiableAt_extChartAt hy'), mfderiv_eq_fderiv, L.fderiv]
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy']
    rfl
  have hdi (a : Qb 𝓘(ℝ, E) x) (ha : a ∈ e.target) :
      mfderiv 𝓘(ℝ, Qb 𝓘(ℝ, E) x) 𝓘(ℝ, E) e.symm a =
        (t.symmL ℝ (e.symm a)) ∘L (A : Qb 𝓘(ℝ, E) x →L[ℝ] E) := by
    have hAa : A a ∈ (extChartAt 𝓘(ℝ, E) x).target := by
      simpa only [htarget, mem_preimage] using ha
    have hy : e.symm a ∈ (chartAt E x).source := by
      simpa only [hsource, extChartAt_source] using e.map_target ha
    have jU : extChartAt 𝓘(ℝ, E) x (e.symm a) = A a := by
      change extChartAt 𝓘(ℝ, E) x ((extChartAt 𝓘(ℝ, E) x).symm (A a)) = A a
      exact (extChartAt 𝓘(ℝ, E) x).right_inv hAa
    have hsymm := TangentBundle.symmL_trivializationAt (I := 𝓘(ℝ, E)) hy
    rw [jU, ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hsymm
    rw [hei, mfderiv_comp a
      ((mdifferentiableWithinAt_extChartAt_symm hAa).mdifferentiableAt
        (by simp only [ModelWithCorners.range_eq_univ, univ_mem]))
      A.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, A.fderiv]
    rw [← hsymm]
    rfl
  refine ⟨e, hxe, hf, hh, ?_, ?_⟩
  · filter_upwards [eventually_norm_symmL_trivializationAt_self_comp_lt E
      (Qb 𝓘(ℝ, E) : M → Type _) x hC, e.open_source.mem_nhds hxe] with y hy hys
    rwa [hd y hys]
  · have hcont : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hxe)
    have htend : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hxe] using hcont.tendsto
    have hnorm : ∀ᶠ y in 𝓝 x,
        ‖t.symmL ℝ y ∘L (A : Qb 𝓘(ℝ, E) x →L[ℝ] E)‖ < C := by
      simpa only [A, t.coe_continuousLinearEquivAt_eq' hx] using
        (eventually_norm_symmL_trivializationAt_comp_self_lt E
          (Qb 𝓘(ℝ, E) : M → Type _) x hC)
    have hev := htend.eventually hnorm
    filter_upwards [hev, e.open_target.mem_nhds (e.map_source hxe)] with a ha hat
    rw [hdi a hat]
    exact ha
end PoincareMT
end
section
open MeasureTheory Metric
open scoped ENNReal
namespace PoincareMT
theorem sFt :
    e9x < ⊤ := by
  let := nRd
  exact Metric.isBounded_ball.measure_lt_top
variable {F : Type*} [Qi F] [Qr ℝ F]
  [Ql F] [Qq F]
theorem sFu
    (e : F ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (a : F) {r : ℝ} (hr : 0 < r) :
    Measure.hausdorffMeasure (3 : ℝ) (Metric.ball a r) =
      ENNReal.ofReal r ^ 3 * e9x := by
  rw [← e.toIsometryEquiv.hausdorffMeasure_image (3 : ℝ) (Metric.ball a r),
    e.toIsometryEquiv.image_ball]
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [← hdim]
  rw [Measure.addHaar_ball_of_pos _ _ hr]
  have sFv : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [sFv, ENNReal.ofReal_pow hr.le]
  rfl
theorem sFw
    (e : F ≃ₗᵢ[ℝ] Qa ℝ (Fin 3)) (a : F) {r : ℝ} (hr : 0 < r) :
    enk * Measure.hausdorffMeasure (3 : ℝ) (Metric.ball a r) =
      a3R * ENNReal.ofReal r ^ 3 := by
  rw [sFu e a hr]
  calc
    enk *
        (ENNReal.ofReal r ^ 3 * e9x) =
        (a3R / e9x *
          e9x) * ENNReal.ofReal r ^ 3 := by
      unfold enk
      ac_rfl
    _ = a3R * ENNReal.ofReal r ^ 3 := by
      rw [ENNReal.div_mul_cancel nRe.ne'
        sFt.ne]
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem e9I (D : aO g)
    (f h : M → ℝ) (x : M) :
    (∑ i, mvfderiv (𝓡 n) f x (g.orthonormalBasis x i) *
      mvfderiv (𝓡 n) h x (g.orthonormalBasis x i)) =
        g.inner x (D.gradient f x) (D.gradient h x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  simp_rw [← D.aha]
  have hp := (g.orthonormalBasis x).sum_inner_mul_inner (D.gradient f x) (D.gradient h x)
  convert hp using 1 <;> try rfl
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (D.gradient f x) (g.orthonormalBasis x i) *
    inner ℝ (D.gradient h x) (g.orthonormalBasis x i) = _
  rw [real_inner_comm (D.gradient h x)]
theorem d3p (D : aO g)
    (f : M → ℝ) (x : M) :
    g.inner x (D.gradient f x) (D.gradient f x) =
      ∑ i, (mvfderiv (𝓡 n) f x (g.orthonormalBasis x i)) ^ 2 := by
  simpa only [pow_two] using (D.e9I f f x).symm
theorem enr (D : aO g)
    {F : ℝ × M → ℝ} {dF : M → ℝ} {t : ℝ} {x : M}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (hdF : ∀ y, Qy (fun s => F (s, y)) (dF y) t) :
    Qy
      (fun s => g.inner x (D.gradient (fun y => F (s, y)) x)
        (D.gradient (fun y => F (s, y)) x))
      (2 * mvfderiv (𝓡 n) dF x (D.gradient (fun y => F (t, y)) x)) t := by
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    (Poincare.Manifold.c64 hF hdF (g.orthonormalBasis x i)).pow 2)
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hsum
  have heq : (∑ i, (fun s => mvfderiv (𝓡 n) (fun y => F (s, y)) x
      (g.orthonormalBasis x i)) ^ 2) =
      (fun s => g.inner x (D.gradient (fun y => F (s, y)) x)
        (D.gradient (fun y => F (s, y)) x)) := by
    funext s
    simp only [Finset.sum_apply, Pi.pow_apply]
    exact (D.d3p _ _).symm
  rw [heq] at hsum
  apply hsum.congr_deriv
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  have hp := D.e9I (fun y => F (t, y)) dF x
  rw [hp, g.symm, D.aha]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma e8U (D : aO g) {f h : M → ℝ} {x : M}
    (hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hh : Qk (𝓡 n) 𝓘(ℝ, ℝ) h x) :
    D.gradient (fun y => f y + h y) x = D.gradient f x + D.gradient h x := by
  apply (g.akx x).injective
  ext v
  rw [D.aha, mvfderiv_fun_add hf hh]
  simp only [map_add, add_apply, D.aha]
lemma g6V (D : aO g) {f h : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    (x : M) (u v : Qb (𝓡 n) x) :
    D.k8 (fun y => f y + h y) x u v =
      D.k8 f x u v + D.k8 h x u v := by
  have heq : D.gradient (fun y => f y + h y) = D.gradient f + D.gradient h := by
    funext y
    exact D.e8U ((hf y).mdifferentiableAt (by simp))
      ((hh y).mdifferentiableAt (by simp))
  have hfh : Qh (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => f y + h y) x :=
    (hf x).add (hh x)
  rw [D.aHf hfh,
    D.aHf (hf x),
    D.aHf (hh x), heq,
    D.connection.isCovariantDerivativeOn.add
      ((D.aH7 (hf x)).mdifferentiableAt (by simp))
      ((D.aH7 (hh x)).mdifferentiableAt (by simp))]
  simp only [add_apply, map_add]
lemma laplacian_add (D : aO g) {f h : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    D.laplacian (fun y => f y + h y) x = D.laplacian f x + D.laplacian h x := by
  simp only [laplacian, D.g6V hf hh, Finset.sum_add_distrib]
lemma laplacian_sub (D : aO g) {f h : M → ℝ}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    D.laplacian (fun y => f y - h y) x = D.laplacian f x - D.laplacian h x := by
  have heq : (fun y => f y - h y) = (fun y => f y + (-1) * h y) := by
    funext y; ring
  have hneg : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => (-1 : ℝ) * h y) := by
    simpa using hh.neg
  rw [heq, D.laplacian_add hf hneg, D.beZ]
  ring
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.vX
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {k : ℕ} {S T : r6 n M k}
lemma sub (hS : vX S) (hT : vX T) :
    vX (fun x v ↦ S x v - T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    exact ⟨A - B, fun v ↦ by simp only [hA, hB, sub_apply]⟩
  · intro U hU X hX
    exact (hS.2 U hU X hX).sub (hT.2 U hU X hX)
lemma add (hS : vX S) (hT : vX T) :
    vX (fun x v => S x v + T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hS.1 x
    obtain ⟨B, hB⟩ := hT.1 x
    exact ⟨A + B, fun v => by simp only [hA, hB, add_apply]⟩
  · intro U hU X hX
    exact (hS.2 U hU X hX).add (hT.2 U hU X hX)
lemma const_mul (hT : vX T) (c : ℝ) :
    vX (fun x v => c * T x v) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    exact ⟨c • A, fun v => by simp only [hA, smul_apply, smul_eq_mul]⟩
  · intro U hU X hX
    exact contMDiffOn_const.mul (hT.2 U hU X hX)
lemma perm (hT : vX T) (σ : Equiv.Perm (Fin k)) :
    vX (fun x v ↦ T x (v ∘ σ)) := by
  constructor
  · intro x
    obtain ⟨A, hA⟩ := hT.1 x
    exact ⟨A.domDomCongr σ, fun v ↦ hA _⟩
  · intro U hU X hX
    exact hT.2 U hU (fun i ↦ X (σ i)) (fun i ↦ hX (σ i))
end PoincareMT.vX
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
def rXa : Prop :=
  ∀ (M : Type u) [Qc M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M]
    [Qd (Qa ℝ (Fin 3)) M]
    [SimplyConnectedSpace M]
    (P : dsW (M := M))
    (S : gQx P)
    (T : ntv P S)
    (_hSmooth : ggV.{u}),
    Nonempty (advL P S T)
end PoincareMT
end
