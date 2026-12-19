/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import PoincareCore.Part296
import PoincareCore.Part297
import PoincareCore.Part298
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => AddCircle
local notation:max "Qf" => IsManifold
local notation:max "Qg" => Continuous
local notation:max "Qh" => ContinuousOn
local notation:max "Qi" => ContDiff
local notation:max "Qj" => MDifferentiableAt
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => TangentBundle
local notation:max "Qm" => ContMDiffOn
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => NormedAddCommGroup
local notation:max "Qp" => HasDerivAt
local notation:max "Qq" => ContDiffAt
local notation:max "Qr" => OpenPartialHomeomorph
local notation:max "Qs" => ContDiffOn
local notation:max "Qt" => IsCompact
local notation:max "Qu" => LipschitzWith
local notation:max "Qv" => MeasurableSet
local notation:max "Qw" => TendstoUniformlyOn
local notation:max "Qx" => HasFDerivAt
local notation:max "Qy" => IsContinuousRiemannianBundle
local notation:max "Qz" => DifferentiableAt
local notation:max "Ja" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem dPK : closure ay3 = pJ := by
  let H := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  change closure (H ⁻¹' pi univ (fun i : Fin 2 => Ioo (0 : ℝ) (![c9, 1] i))) = _
  rw [← H.preimage_closure, closure_pi_set]
  have hclosure (i : Fin 2) : closure (Ioo (0 : ℝ) (![c9, 1] i)) =
      Icc (0 : ℝ) (![c9, 1] i) := by
    apply closure_Ioo
    fin_cases i
    · change 0 ≠ c9
      exact ne_of_lt (by unfold c9; positivity)
    · norm_num
  simp_rw [hclosure]
  ext p
  simp only [mem_preimage, Set.mem_pi, mem_univ, forall_const, Fin.forall_fin_two, mem_Icc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((0 ≤ p 0 ∧ p 0 ≤ c9) ∧ (0 ≤ p 1 ∧ p 1 ≤ 1)) ↔
    (0 ≤ p 0 ∧ p 0 ≤ c9 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1)
  tauto
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Complex Metric
open scoped ContDiff
namespace PoincareMT.M64
def dP8 (r : ℝ) (hr : r ≠ 0) (upper : Bool) : ℂ ≃L[ℝ] aW where
  toFun z := g8 (r * z.re) (if upper then -z.im else z.im)
  invFun p := (r⁻¹ * p 0 : ℝ) + (if upper then -(p 1) else p 1 : ℝ) * I
  map_add' z w := by
    cases upper <;> ext i <;> fin_cases i <;> simp [g8, mul_add, add_comm]
  map_smul' c z := by
    cases upper <;> ext i <;> fin_cases i <;> simp [g8, mul_left_comm]
  left_inv z := by
    cases upper <;> apply Complex.ext <;> simp [g8, hr]
  right_inv p := by
    cases upper <;> ext i <;> fin_cases i <;> simp [g8, hr]
  continuous_toFun := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      unfold g8 <;> fun_prop
  continuous_invFun := by
    cases upper <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
theorem laO (r : ℝ) (hr : r ≠ 0) (upper : Bool) :
    dP8 r hr upper 1 = r • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  cases upper <;> ext i <;> fin_cases i <;>
    simp [dP8, g8, EuclideanSpace.basisFun_apply]
theorem h8s (r : ℝ) (hr : r ≠ 0) (upper : Bool) :
    dP8 r hr upper I = if upper then
      -EuclideanSpace.basisFun (Fin 2) ℝ 1 else EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  cases upper <;> ext i <;> fin_cases i <;>
    simp [dP8, g8, EuclideanSpace.basisFun_apply]
def bSH (r : ℝ) (hr : r ≠ 0) (upper : Bool) (x : ℝ) (z : ℂ) : aW :=
  g8 x (if upper then 1 else 0) + dP8 r hr upper z
theorem h8t (r : ℝ) (hr : r ≠ 0) (upper : Bool) (x : ℝ) (z : ℂ) :
    bSH r hr upper x z =
      g8 (x + r * z.re) (if upper then 1 - z.im else z.im) := by
  cases upper <;> ext i <;> fin_cases i <;>
    simp [bSH, dP8, g8, sub_eq_add_neg]
theorem jv8 (r : ℝ) (hr : r ≠ 0) (upper : Bool) (x t : ℝ) :
    bSH r hr upper x (t : ℂ) =
      g8 (x + r * t) (if upper then 1 else 0) := by
  rw [h8t]
  cases upper <;> simp
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
noncomputable def aE9 (g : RiemannianMetric n M) (r : ℝ)
    (f : aW → M) (p : aW) : ℝ :=
  (r * xZ g f p 0 0 + r⁻¹ * xZ g f p 1 1) / 2
theorem k6Z
    (g : RiemannianMetric n M) (r : ℝ) {f h : aW → M} {p : aW}
    (heq : f =ᶠ[𝓝 p] h) : aE9 g r f p = aE9 g r h p := by
  have hi (v w : Qa ℝ (Fin n)) : g.inner (f p) v w = g.inner (h p) v w :=
    congrArg (fun q : M => g.inner q v w) heq.eq_of_nhds
  simp only [aE9, xZ, heq.mfderiv_eq, hi]
  rfl
theorem h6L
    (g : RiemannianMetric n M) (r : ℝ) {f h : aW → M}
    (heq : EqOn f h pJ) :
    aE9 g r f =ᵐ[volume.restrict pJ]
      aE9 g r h := by
  rw [dAh]
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
  apply k6Z g r
  filter_upwards [isOpen_interior.mem_nhds hp] with q hq
  exact heq (interior_subset hq)
theorem k61 (g : RiemannianMetric n M) (b : M)
    {f : aW → M} {p : aW}
    (hf : Qj (𝓡 2) (𝓡 n) f p)
    (hp : f p ∈ (extChartAt (𝓡 n) b).source) (i j : Fin 2) :
    xZ g f p i j =
      g.c7 (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b (f p))
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ f) p (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ f) p (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  have hc : Qj (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) (f p) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hp)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp p hc hf
  rw [mfderiv_eq_fderiv] at hd
  rw [hd]
  exact (aRH.c7J g b hp _ _).symm
theorem ues (g : RiemannianMetric n M) (b : M)
    {v : ℝ × aW → M} {p : ℝ × aW}
    (hv : Qj 𝓘(ℝ, ℝ × aW) (𝓡 n) v p)
    (hp : v p ∈ (extChartAt (𝓡 n) b).source) (i j : Fin 2) :
    xZ g (fun z => v (p.1, z)) p.2 i j =
      g.c7 (extChartAt (𝓡 n) b).symm (extChartAt (𝓡 n) b (v p))
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ v) p (0, EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ ((extChartAt (𝓡 n) b) ∘ v) p (0, EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  have hi : Qj (𝓡 2) 𝓘(ℝ, ℝ × aW) (fun z => (p.1, z)) p.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).differentiableAt.mdifferentiableAt
  have sO : Qj (𝓡 2) (𝓡 n) (fun z => v (p.1, z)) p.2 :=
    hv.comp p.2 hi
  rw [k61 g b sO hp]
  have hc : Qj (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b) (v p) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hp)).mdifferentiableAt (by simp)
  have hu : Qz ℝ ((extChartAt (𝓡 n) b) ∘ v) p :=
    (hc.comp p hv).differentiableAt
  have hd : Qx (fun z => extChartAt (𝓡 n) b (v (p.1, z)))
      ((fderiv ℝ ((extChartAt (𝓡 n) b) ∘ v) p).comp
        (ContinuousLinearMap.inr ℝ ℝ aW)) p.2 :=
    HasFDerivAt.comp p.2 (f := fun z : aW => (p.1, z))
      (g := (extChartAt (𝓡 n) b) ∘ v) hu.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
  dsimp only [Function.comp_def] at hd ⊢
  rw [hd.fderiv]
  rfl
theorem ouv (g : RiemannianMetric n M)
    {v : ℝ × aW → M} {p : ℝ × aW}
    (hv : Qn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v p) (i j : Fin 2) :
    Qq ℝ ∞ (fun q : ℝ × aW => xZ g (fun z => v (q.1, z)) q.2 i j) p := by
  let b := v p
  let c := extChartAt (𝓡 n) b
  let u := c ∘ v
  let B := g.c7 c.symm
  have hc : Qn (𝓡 n) (𝓡 n) ∞ c (v p) := contMDiffAt_extChartAt
  have hu : Qq ℝ ∞ u p := contMDiffAt_iff_contDiffAt.mp (hc.comp p hv)
  have hB : Qq ℝ ∞ B (u p) :=
    (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (c.map_source (mem_extChartAt_source b)))
  have hdu (k : Fin 2) : Qq ℝ ∞
      (fun q => fderiv ℝ u q (0, EuclideanSpace.basisFun (Fin 2) ℝ k)) p :=
    (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have oA := ((hB.comp p hu).clm_apply (hdu i)).clm_apply (hdu j)
  apply oA.congr_of_eventuallyEq
  have lC : ∀ᶠ q in 𝓝 p, v q ∈ c.source :=
    hv.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source b).mem_nhds (mem_extChartAt_source b))
  have iJ : ∀ᶠ q in 𝓝 p, Qn 𝓘(ℝ, ℝ × aW) (𝓡 n) 1 v q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hv.of_le (by simp))
  filter_upwards [lC, iJ] with q hq hvq
  exact ues g b (hvq.mdifferentiableAt one_ne_zero) hq i j
theorem k60 (g : RiemannianMetric n M) (r : ℝ)
    {v : ℝ × aW → M} {p : ℝ × aW}
    (hv : Qn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v p) :
    Qq ℝ ∞ (fun q : ℝ × aW =>
      aE9 g r (fun z => v (q.1, z)) q.2) p := by
  exact ((contDiffAt_const.mul (ouv g hv 0 0)).add
    (contDiffAt_const.mul (ouv g hv 1 1))).div_const 2
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem udK
    (D : aO g) (x : M) {K : ℝ}
    (hunit : ∀ v : Fin 4 → Qd (𝓡 n) x,
      (∀ i, g.cV x (v i) ≤ 1) →
        |D.jW x (v 0) (v 1) (v 2) (v 3)| ≤ K)
    (u v : Qd (𝓡 n) x) :
    |D.jW x u v u v| ≤ K * g.inner x u u * g.inner x v v := by
  have h := oY.bz6 g D.wX
    (M04.isSmoothCovariantTensor_riemannEvaluation D) x hunit ![u, v, u, v]
  have hnorm (w : Qd (𝓡 n) x) : g.cV x w ^ 2 = g.inner x w w :=
    Real.sq_sqrt ((g.toRiemannianMetric.toCore x).re_inner_nonneg w)
  have hprod : (∏ i : Fin 4, g.cV x (![u, v, u, v] i)) =
      g.cV x u ^ 2 * g.cV x v ^ 2 := by
    simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one]
    ring
  change |D.jW x u v u v| ≤ _ at h
  rw [hprod, hnorm, hnorm] at h
  exact h.trans_eq (by ring)
theorem ouf
    (D : aO g) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hunit : ∀ v : Fin 4 → Qd (𝓡 n) x,
      (∀ i, g.cV x (v i) ≤ 1) →
        |D.jW x (v 0) (v 1) (v 2) (v 3)| ≤ K)
    (u v : Qd (𝓡 n) x) : |D.oH x u v| ≤ K := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_cases hu : g.inner x u u = 0
  · have hu0 : u = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hu
    have acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0 := by
      simp [hu0]
    rw [D.gk2 x u v acN, abs_zero]
    exact hK
  let c := g.inner x u v / g.inner x u u
  let w := v + (-c) • u
  have hnum : D.jW x u w u w = D.jW x u v u v := by
    simp only [w, D.cki, D.b8Z,
      D.bxr, D.bst,
      D.cec, D.cGe,
      mul_zero, add_zero]
  have acN : g.inner x u u * g.inner x w w =
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
    change (inner ℝ u u) * inner ℝ w w =
      (inner ℝ u u) * inner ℝ v v - (inner ℝ u v) ^ 2
    simp only [w, inner_add_left, inner_add_right, real_inner_smul_right, real_inner_comm]
    change g.inner x u u *
      (g.inner x v v + -c * g.inner x u v +
        (-c * g.inner x u v + -c * (-c * g.inner x u u))) =
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2
    dsimp [c]
    field_simp [hu]
    ring
  have hbound := udK D x hunit u w
  rw [hnum, mul_assoc, acN] at hbound
  have hnonneg : 0 ≤ g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
    rw [← acN]
    exact mul_nonneg ((g.toRiemannianMetric.toCore x).re_inner_nonneg u)
      ((g.toRiemannianMetric.toCore x).re_inner_nonneg w)
  by_cases hz : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0
  · rw [D.gk2 x u v hz, abs_zero]
    exact hK
  have hpos := lt_of_le_of_ne hnonneg (Ne.symm hz)
  unfold aO.oH
  rw [abs_div, abs_of_pos hpos]
  exact (div_le_iff₀ hpos).mpr hbound
variable [T2Space M] {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem udL
    (P : oY.ac5 F circumference) (hn : 1 ≤ n)
    (t : ℝ) {K : ℝ} (hK : 0 ≤ K) (q : P.charts.Point)
    (hunit : ∀ v : Fin 4 → Qd (𝓡 n) q.1,
      (∀ i, (F.metric t).cV q.1 (v i) ≤ 1) →
        |(F.connection t).jW q.1 (v 0) (v 1) (v 2) (v 3)| ≤ K)
    (v : Qd (𝓡 (n + 1)) q) :
    |(P.flow.connection t).e4 q v v| ≤
      ((n : ℝ) - 1) * K * (P.flow.metric t).inner q v v := by
  have hbase := (F.connection t).kIZ
    q.1 K (ouf (F.connection t) q.1 hK hunit)
    (P.charts.split q v).1
  have d7 :
      (F.metric t).inner q.1 (P.charts.split q v).1 (P.charts.split q v).1 ≤
        (P.flow.metric t).inner q v v := by
    rw [P.ahN]
    exact le_add_of_nonneg_right
      ((P.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
  have hcoef : 0 ≤ ((n : ℝ) - 1) * K := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (sub_nonneg.mpr hn') hK
  rw [oY.ep1 (F.metric t) (F.connection t) P.circle P.charts
    (P.flow.metric t) (P.flow.connection t) (P.ahN t)]
  exact hbase.trans (mul_le_mul_of_nonneg_left d7 hcoef)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set
open scoped Manifold ContDiff ENNReal
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem ouB
    (g : RiemannianMetric n M) {c0 c1 : ℝ → M}
    (hc0 : Function.Periodic c0 c9) (hc1 : Function.Periodic c1 c9)
    (f : aW → M) (hf : Qm (𝓡 2) (𝓡 n) 1 f pJ)
    (ajN : ∀ s ∈ Icc (0 : ℝ) 1,
      f (g8 c9 s) = f (g8 0 s))
    (jG : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 0) = c0 x)
    (j4 : ∀ x ∈ Icc (0 : ℝ) c9, f (g8 x 1) = c1 x) :
    ∃ A : agw g c0 c1, EqOn A.map f pJ := by
  obtain ⟨K, hK⟩ := uew g hf
  apply k7g g hc0 hc1 f hf.continuousOn
    ajN jG j4 K.coe_nonneg
  intro x y
  simpa only [ENNReal.ofReal_coe_nnreal] using hK x y
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
namespace PoincareMT
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem k8K {u : aW → E} (hu : MemLp u 2 mu) :
    ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      MemLp (fun x => u (g8 x s)) 2 (volume.restrict (Icc (0 : ℝ) c9)) := by
  have hp := hu.comp_measurePreserving bO0
  have hs := (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp
  filter_upwards [hp.aestronglyMeasurable.prodMk_right, hs.prod_left_ae] with s hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi
theorem umT
    (f : ℕ → aW → E) (hf : ∀ j, Qi ℝ 1 (f j))
    (u v : aW → E) (hu : MemLp u 2 mu) (hv : MemLp v 2 mu)
    (hval : Tendsto (fun j => ∫ p in S, ‖f j p - u p‖ ^ 2) atTop (𝓝 0))
    (hder : Tendsto (fun j => ∫ p in S,
      ‖fderiv ℝ (f j) p (EuclideanSpace.single (0 : Fin 2) 1) - v p‖ ^ 2) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) 1),
      ∃ W : ℝ → E, Qh W (Icc (0 : ℝ) c9) ∧
        W =ᵐ[volume.restrict (Icc (0 : ℝ) c9)] (fun x => u (g8 x s)) ∧
        Qw (fun j x => f (k j) (g8 x s)) W
          atTop (Icc (0 : ℝ) c9) := by
  let d := fun j p => fderiv ℝ (f j) p (EuclideanSpace.single (0 : Fin 2) 1)
  have hd (j : ℕ) : Qg (d j) :=
    ((hf j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hfl (j : ℕ) : MemLp (f j) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (hf j).continuous.aestronglyMeasurable).mpr
    exact ((hf j).continuous.norm.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  have hdl (j : ℕ) : MemLp (d j) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (hd j).aestronglyMeasurable).mpr
    exact ((hd j).norm.pow 2).continuousOn.integrableOn_compact
      aR3 |>.mono_set interior_subset
  let F := fun j (i : Fin 2) => if i = 0 then f j else d j
  let U := fun i : Fin 2 => if i = 0 then u else v
  have hint (j : ℕ) (i : Fin 2) : IntegrableOn (fun p => ‖F j i p - U i p‖ ^ 2) S volume := by
    have hh : MemLp (F j i - U i) 2 mu := by
      dsimp only [F, U]
      split_ifs
      · exact (hfl j).sub hu
      · exact (hdl j).sub hv
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  have hlim (i : Fin 2) : Tendsto (fun j => ∫ p in S, ‖F j i p - U i p‖ ^ 2) atTop (𝓝 0) := by
    fin_cases i
    · simpa [F, U] using hval
    · simpa [F, U, d] using hder
  obtain ⟨k, hk, sO⟩ := oxP F U hint hlim
  refine ⟨k, hk, ?_⟩
  filter_upwards [sO, k8K hu, k8K hv]
    with s hs hus hvs
  have hpoint : Continuous (fun x => g8 x s) := by unfold g8; fun_prop
  apply ueA
    (fun j x => f (k j) (g8 x s)) (fun j x => d (k j) (g8 x s))
    (fun j => (hd (k j)).comp hpoint)
    (fun j x => ((hf (k j)).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
      (c9W s x))
    (by unfold c9; positivity) (fun x => u (g8 x s))
    (fun x => v (g8 x s)) hus hvs
  · simpa [F, U] using hs 0
  · simpa [F, U] using hs 1
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.bgM
variable {E : Type*} [Qo E] [InnerProductSpace ℝ E] [CompleteSpace E]
theorem ouC
    (w d : ℕ → ℝ → E) (hd : ∀ j, Qg (d j))
    (hw : ∀ j t, Qp (w j) (d j t) t) {T : ℝ} (hT : 0 < T)
    (v W : ℝ → E) (hv : MemLp v 2 (volume.restrict (Icc (0 : ℝ) T)))
    (hder : Tendsto (fun j => ∫ t in Icc (0 : ℝ) T, ‖d j t - v t‖ ^ 2) atTop (𝓝 0))
    (hW : Qw w W atTop (Icc (0 : ℝ) T)) :
    ∀ x ∈ Icc (0 : ℝ) T, W x - W 0 = ∫ t in (0 : ℝ)..x, v t := by
  let mu := volume.restrict (Icc (0 : ℝ) T)
  have hdL (j : ℕ) : MemLp (d j) 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm (hd j).aestronglyMeasurable).mpr
    exact ((hd j).norm.pow 2).integrableOn_Icc
  have hn (j : ℕ) : ‖(hdL j).toLp (d j) - hv.toLp v‖ ^ 2 =
      ∫ t in Icc (0 : ℝ) T, ‖d j t - v t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hdL j).toLp (d j)) (hv.toLp v),
      (hdL j).coeFn_toLp, hv.coeFn_toLp] with t ht hdt hvt
    simp only [ht, Pi.sub_apply, hdt, hvt]
  have hL : Tendsto (fun j => (hdL j).toLp (d j)) atTop (𝓝 (hv.toLp v)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hs : Tendsto (fun j => ‖(hdL j).toLp (d j) - hv.toLp v‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hn] using hder
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt
  intro x hx
  let phi := (Ioc (0 : ℝ) x).indicator (fun _ : ℝ => (1 : ℝ))
  have hp : MemLp phi 2 mu :=
    (memLp_const (1 : ℝ)).indicator measurableSet_Ioc
  have hsub : Ioc (0 : ℝ) x ⊆ Icc (0 : ℝ) T :=
    fun t ht => ⟨ht.1.le, ht.2.trans hx.2⟩
  have heq (u : ℝ → E) (hu : MemLp u 2 mu) :
      bqv phi hp (hu.toLp u) = ∫ t in (0 : ℝ)..x, u t := by
    rw [dPN]
    have hi : (fun t => phi t • u t) = (Ioc (0 : ℝ) x).indicator u := by
      funext t
      by_cases ht : t ∈ Ioc (0 : ℝ) x <;> simp [phi, ht]
    rw [hi, integral_indicator measurableSet_Ioc]
    change (∫ t, u t ∂(volume.restrict (Icc (0 : ℝ) T)).restrict (Ioc (0 : ℝ) x)) = _
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      intervalIntegral.integral_of_le hx.1]
  have hint := ((bqv phi hp).continuous.tendsto (hv.toLp v)).comp hL
  simp only [Function.comp_def, heq] at hint
  have avp (j : ℕ) : (∫ t in (0 : ℝ)..x, d j t) = w j x - w j 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hw j t)
      ((hd j).intervalIntegrable 0 x)
  simp only [avp] at hint
  exact tendsto_nhds_unique ((hW.tendsto_at hx).sub (hW.tendsto_at ⟨le_rfl, hT.le⟩)) hint
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem jvs {f phi : aW → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f pJ) (jw : Qi ℝ 1 phi) (i : Fin 2) :
    IntegrableOn (fun p => phi p * fderiv ℝ f p (EuclideanSpace.single i 1)) S volume ∧
      IntegrableOn (fun p => fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) S volume := by
  constructor
  · obtain ⟨C, hC⟩ := aR3.bddAbove_image jw.continuous.continuousOn.norm
    apply (uos hf i).bdd_mul (c := C)
      jw.continuous.aestronglyMeasurable
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact hC (mem_image_of_mem _ (interior_subset hp))
  · have hc := ((jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i 1))).continuousOn.mul hf.continuousOn
    exact (hc.integrableOn_compact aR3).mono_set interior_subset
theorem uow
    {f phi : aW → ℝ} {K : ℝ≥0} (hf : Qu K f)
    (jw : Qi ℝ 1 phi) :
    (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) * f p) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) * f (g8 x 1) -
          phi (g8 x 0) * f (g8 x 0) := by
  obtain ⟨hleft, hright⟩ := jvs hf.lipschitzOnWith jw 1
  rw [← integral_add hleft hright,
    fej
      (fun p => phi p * fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1) +
        fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) * f p) (hleft.add hright)]
  have hdiff := bO0.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)))
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hdiff] with x hx
  have sO := hf.comp (k8V x)
  have hac := (sO.lipschitzOnWith (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  have hpc : Qi ℝ 1 (fun s => phi (g8 x s)) := jw.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id)
  have hpac := (hpc.contDiffOn (s := uIcc (0 : ℝ) 1)).absolutelyContinuousOnInterval
  calc
    _ = ∫ s in Icc (0 : ℝ) 1,
        deriv (fun t => phi (g8 x t)) s * f (g8 x s) +
          phi (g8 x s) * deriv (fun t => f (g8 x t)) s := by
      apply integral_congr_ae
      filter_upwards [hx] with s hs
      have hd := (hs.hasFDerivAt.comp_hasDerivAt s
        (cZT x s)).deriv
      have hp := ((jw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (cZT x s)).deriv
      simp only [Function.comp_def] at hd hp
      rw [hd, hp]
      ring
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      exact hpac.integral_deriv_mul_eq_sub hac
theorem uox
    {f phi : aW → ℝ} {K : ℝ≥0} (hf : Qu K f)
    (jw : Qi ℝ 1 phi) :
    (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) * f p) =
      ∫ s in Icc (0 : ℝ) 1,
        phi (g8 c9 s) * f (g8 c9 s) -
          phi (g8 0 s) * f (g8 0 s) := by
  obtain ⟨hleft, hright⟩ := jvs hf.lipschitzOnWith jw 0
  rw [← integral_add hleft hright,
    fKa
      (fun p => phi p * fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1) +
        fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) * f p) (hleft.add hright)]
  have hdiff := bO0.quasiMeasurePreserving.ae
    (ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume)))
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with s hs
  have sO := hf.comp (k8W s)
  have hac := (sO.lipschitzOnWith
    (s := uIcc (0 : ℝ) c9)).absolutelyContinuousOnInterval
  have hpc : Qi ℝ 1 (fun x => phi (g8 x s)) := jw.comp (by
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const)
  have hpac := (hpc.contDiffOn
    (s := uIcc (0 : ℝ) c9)).absolutelyContinuousOnInterval
  calc
    _ = ∫ x in Icc (0 : ℝ) c9,
        deriv (fun t => phi (g8 t s)) x * f (g8 x s) +
          phi (g8 x s) * deriv (fun t => f (g8 t s)) x := by
      apply integral_congr_ae
      filter_upwards [hs] with x hx
      have hd := (hx.hasFDerivAt.comp_hasDerivAt x
        (c9W s x)).deriv
      have hp := ((jw.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
        (c9W s x)).deriv
      simp only [Function.comp_def, Prod.swap] at hd hp
      rw [hd, hp]
      ring
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by unfold c9; positivity : 0 ≤ c9)]
      exact hpac.integral_deriv_mul_eq_sub hac
theorem oys
    {f phi : aW → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f pJ)
    (jw : Qi ℝ 1 phi) :
    (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single (1 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (1 : Fin 2) 1) * f p) =
      ∫ x in Icc (0 : ℝ) c9,
        phi (g8 x 1) * f (g8 x 1) -
          phi (g8 x 0) * f (g8 x 0) := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hd : ∀ᵐ p ∂mu, fderiv ℝ f p = fderiv ℝ F p := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    apply EventuallyEq.fderiv_eq
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact heq (interior_subset hq)
  have hv : f =ᵐ[mu] F := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact heq (interior_subset hp)
  have hi (i : Fin 2) :
      (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single i 1)) =
        ∫ p in S, phi p * fderiv ℝ F p (EuclideanSpace.single i 1) :=
    integral_congr_ae (hd.mono fun p hp =>
      congrArg (fun L : aW →L[ℝ] ℝ => phi p * L (EuclideanSpace.single i 1)) hp)
  have hj (i : Fin 2) :
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) =
        ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * F p :=
    integral_congr_ae (hv.mono fun p hp =>
      congrArg (fun t : ℝ => fderiv ℝ phi p (EuclideanSpace.single i 1) * t) hp)
  rw [hi, hj, uow hF jw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  have h0 := heq (show g8 x 0 ∈ pJ from
    ⟨hx.1, hx.2, le_rfl, zero_le_one⟩)
  have h1 := heq (show g8 x 1 ∈ pJ from
    ⟨hx.1, hx.2, zero_le_one, le_rfl⟩)
  rw [h0, h1]
theorem oyt
    {f phi : aW → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f pJ)
    (jw : Qi ℝ 1 phi) :
    (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single (0 : Fin 2) 1)) +
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single (0 : Fin 2) 1) * f p) =
      ∫ s in Icc (0 : ℝ) 1,
        phi (g8 c9 s) * f (g8 c9 s) -
          phi (g8 0 s) * f (g8 0 s) := by
  obtain ⟨F, hF, heq⟩ := hf.extend_real
  have hd : ∀ᵐ p ∂mu, fderiv ℝ f p = fderiv ℝ F p := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    apply EventuallyEq.fderiv_eq
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    exact heq (interior_subset hq)
  have hv : f =ᵐ[mu] F := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with p hp
    exact heq (interior_subset hp)
  have hi (i : Fin 2) :
      (∫ p in S, phi p * fderiv ℝ f p (EuclideanSpace.single i 1)) =
        ∫ p in S, phi p * fderiv ℝ F p (EuclideanSpace.single i 1) :=
    integral_congr_ae (hd.mono fun p hp =>
      congrArg (fun L : aW →L[ℝ] ℝ => phi p * L (EuclideanSpace.single i 1)) hp)
  have hj (i : Fin 2) :
      (∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * f p) =
        ∫ p in S, fderiv ℝ phi p (EuclideanSpace.single i 1) * F p :=
    integral_congr_ae (hv.mono fun p hp =>
      congrArg (fun t : ℝ => fderiv ℝ phi p (EuclideanSpace.single i 1) * t) hp)
  rw [hi, hj, uox hF jw]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hP : 0 ≤ c9 := by unfold c9; positivity
  have h0 := heq (show g8 0 s ∈ pJ from
    ⟨le_rfl, hP, hs.1, hs.2⟩)
  have h1 := heq (show g8 c9 s ∈ pJ from
    ⟨hP, le_rfl, hs.1, hs.2⟩)
  rw [h0, h1]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT
open abq ah8 aRH
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem uin (g : RiemannianMetric n M) (q : M)
    {u : aW → Qa ℝ (Fin n)} {f : aW → M}
    {p : aW} (hu : Qz ℝ u p)
    (hut : u p ∈ (extChartAt (𝓡 n) q).target)
    (hmap : ((extChartAt (𝓡 n) q).symm ∘ u) =ᶠ[𝓝 p] f) (i j : Fin 2) :
    g.c7 (extChartAt (𝓡 n) q).symm (u p)
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
        xZ g f p i j := by
  let c := extChartAt (𝓡 n) q
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hut)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp p hc (mdifferentiableAt_iff_differentiableAt.mpr hu)
  rw [mfderiv_eq_fderiv] at hd
  have heq := hmap.mfderiv_eq (I := 𝓡 2) (I' := 𝓡 n)
  have hp : c.symm (u p) = f p := hmap.self_of_nhds
  change g.inner (c.symm (u p))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (u p)
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (u p)
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ j))) = _
  rw [xZ, ← heq, hd]
  exact congrArg (fun z : M => g.inner z
    (mfderiv (𝓡 n) (𝓡 n) c.symm (u p)
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (u p)
      (fderiv ℝ u p (EuclideanSpace.basisFun (Fin 2) ℝ j)))) hp
theorem uio (g : RiemannianMetric n M) (q : M)
    {u : aW → EuclideanSpace ℝ (Fin n)} {f : aW → M}
    {O : Set aW} (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O)
    (hut : MapsTo u O (extChartAt (𝓡 n) q).target)
    (hmap : EqOn ((extChartAt (𝓡 n) q).symm ∘ u) f O)
    {p : aW} (hp : p ∈ O)
    (ai3 : (∑ i : Fin 2,
      aco (aaZ
        (g.c7 (extChartAt (𝓡 n) q).symm)) u
        (fun z => fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (EuclideanSpace.basisFun (Fin 2) ℝ i) p) = 0) :
    let G := xZ g f
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    fderiv ℝ (fun z => G z 0 0 - G z 1 1) p (e 0) =
        fderiv ℝ (fun z => -2 * G z 0 1) p (e 1) ∧
      fderiv ℝ (fun z => G z 0 0 - G z 1 1) p (e 1) =
        -fderiv ℝ (fun z => -2 * G z 0 1) p (e 0) := by
  let B := g.c7 (extChartAt (𝓡 n) q).symm
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hup := hu.contDiffAt (hO.mem_nhds hp)
  have hB : ContDiffAt ℝ ∞ B (u p) := (g.apf q).contDiffAt
    ((isOpen_extChartAt_target q).mem_nhds (hut hp))
  have hdu (i : Fin 2) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ u z (e i)) p :=
    (hup.fderiv_right (by simp)).clm_apply contDiffAt_const
  have lV (v : aW) (b d : EuclideanSpace ℝ (Fin n)) :
      fderiv ℝ (fun z => B (u z) b d) p v =
        B (u p) (aaZ B (u p) (fderiv ℝ u p v) b) d +
          B (u p) b (aaZ B (u p) (fderiv ℝ u p v) d) := by
    have hd := (((hB.differentiableAt (by simp)).hasFDerivAt.comp p
      (hup.differentiableAt (by simp)).hasFDerivAt).clm_apply
      (hasFDerivAt_const b p)).clm_apply (hasFDerivAt_const d p)
    dsimp only [Function.comp_def] at hd
    rw [hd.fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add]
    exact cYl g q (hut hp) _ _ _
  have bl7 := d3N
    (hup.of_le (WithTop.coe_le_coe.mpr le_top))
    (c7E g q (u p)) (e 0) (e 1)
  have hcr := q6.kMq
    (Γ := q6.dkg (aaZ B) u) (e 0) (e 1)
    ((hB.comp p hup).differentiableAt (by simp))
    ((hdu 0).differentiableAt (by simp)) ((hdu 1).differentiableAt (by simp))
    lV (fun _ _ => g.symm _ _ _) bl7
    (by simpa only [q6.kMe, Fin.sum_univ_two]
      using ai3)
  have hpair (i j : Fin 2) :
      (fun z => B (u z) (fderiv ℝ u z (e i)) (fderiv ℝ u z (e j))) =ᶠ[𝓝 p]
        (fun z => xZ g f z i j) := by
    filter_upwards [hO.mem_nhds hp] with z hz
    exact uin g q
      ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)) (hut hz)
      (hmap.eventuallyEq_of_mem (hO.mem_nhds hz)) i j
  have hA := (hpair 0 0).sub (hpair 1 1)
  have hC := (EventuallyEq.refl (𝓝 p) (fun _ : aW => (-2 : ℝ))).mul (hpair 0 1)
  dsimp only [Function.comp_def] at hcr
  erw [hA.fderiv_eq (𝕜 := ℝ), hC.fderiv_eq (𝕜 := ℝ)] at hcr
  exact hcr
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "Q" => ay3
private theorem gub {p : aW} (hp : p ∈ Q) :
    0 < p 0 ∧ p 0 < c9 ∧ 0 < p 1 ∧ p 1 < 1 := by
  have h0 := hp 0 (mem_univ _)
  have h1 := hp 1 (mem_univ _)
  exact ⟨h0.1, h0.2, h1.1, h1.2⟩
private theorem b0J : Q ⊆ pJ := by
  intro p hp
  obtain ⟨h0, hT, h1, h2⟩ := gub hp
  exact ⟨h0.le, hT.le, h1.le, h2.le⟩
private theorem h6T : volume.restrict Q = volume.restrict S := by
  rw [← dAh]
  exact Measure.restrict_congr_set cfM.symm
private theorem h6U (a : aW) {rho : ℝ} (jD : 0 < rho) :
    InjOn (aWn a rho) Q := by
  intro p hp q hq heq
  exact ufK a jD
    (show 0 < p 0 ∧ p 0 < c9 from ⟨(gub hp).1, (gub hp).2.1⟩)
    (show 0 < q 0 ∧ q 0 < c9 from ⟨(gub hq).1, (gub hq).2.1⟩) heq
theorem juB
    {E : Type*} [Qo E] [Ja ℝ E]
    (a : aW) {rho : ℝ} (jD : 0 < rho) {F : aW → E}
    (hF : IntegrableOn F (Metric.closedBall a rho) volume) :
    IntegrableOn (fun p => F (aWn a rho p)) S volume := by
  let P := aWn a rho
  let J := fun p : aW => (rho * Real.exp (-p 1)) ^ 2
  let c := (rho * Real.exp (-1)) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hPQ : P '' Q ⊆ Metric.closedBall a rho :=
    (juC a jD.le).image_subset.trans'
      (image_mono b0J)
  have hw := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    a8W.measurableSet
    (fun p _ =>
      ((fel a rho).differentiable (by simp) p)
        |>.hasFDerivAt.hasFDerivWithinAt)
    (h6U a jD) F).mp (hF.mono_set hPQ)
  have hw' : IntegrableOn (fun p => J p • F (P p)) Q volume := by
    simpa only [h6V, abs_sq] using hw
  have hJ : Qg (fun p => (J p)⁻¹) := by
    apply Continuous.inv₀
    · dsimp [J]; fun_prop
    · intro p; dsimp [J]; positivity
  have hb : ∀ᵐ p ∂volume.restrict Q, ‖(J p)⁻¹‖ ≤ c⁻¹ := by
    filter_upwards [ae_restrict_mem a8W.measurableSet] with p hp
    have hj := ou5 a jD (b0J hp)
    rw [h6V, abs_of_nonneg (sq_nonneg _)] at hj
    rw [Real.norm_eq_abs, abs_of_pos (by dsimp [J]; positivity)]
    exact inv_anti₀ hc hj
  have hi := hw'.bdd_smul c⁻¹ hJ.aestronglyMeasurable hb
  have heq : (fun p => (J p)⁻¹ • (J p • F (P p))) = (fun p => F (P p)) := by
    funext p
    rw [smul_smul, inv_mul_cancel₀ (by dsimp [J]; positivity), one_smul]
  change IntegrableOn (fun p => (J p)⁻¹ • (J p • F (P p))) Q volume at hi
  rw [heq] at hi
  change Integrable _ (volume.restrict Q) at hi
  rwa [h6T] at hi
theorem ou0 (a : aW) {rho : ℝ} (jD : 0 < rho)
    {F : aW → ℝ} (hF : IntegrableOn F (Metric.closedBall a rho) volume)
    (hpos : ∀ p, 0 ≤ F p) :
    (∫ p in S, F (aWn a rho p)) ≤
      ((rho * Real.exp (-1)) ^ 2)⁻¹ * ∫ p in Metric.closedBall a rho, F p := by
  let P := aWn a rho
  let c := (rho * Real.exp (-1)) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hPQ : P '' Q ⊆ Metric.closedBall a rho :=
    (juC a jD.le).image_subset.trans'
      (image_mono b0J)
  have hw := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    a8W.measurableSet
    (fun p _ =>
      ((fel a rho).differentiable (by simp) p)
        |>.hasFDerivAt.hasFDerivWithinAt)
    (h6U a jD) F).mp (hF.mono_set hPQ)
  have hi : IntegrableOn (fun p => F (P p)) Q volume := by
    change Integrable _ (volume.restrict Q)
    rw [h6T]
    exact juB a jD hF
  have hb : c * (∫ p in S, F (P p)) ≤ ∫ p in Metric.closedBall a rho, F p := by
    calc
      _ = ∫ p in Q, c * F (P p) := by rw [integral_const_mul, h6T]
      _ ≤ ∫ p in Q, |(fderiv ℝ P p).det| • F (P p) := by
        apply setIntegral_mono_on (hi.const_mul c) hw a8W.measurableSet
        intro p hp
        exact mul_le_mul_of_nonneg_right
          (ou5 a jD (b0J hp)) (hpos _)
      _ = ∫ p in P '' Q, F p :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume
          a8W.measurableSet
          (fun p _ => ((fel a rho).differentiable (by simp) p)
            |>.hasFDerivAt.hasFDerivWithinAt)
          (h6U a jD) F).symm
      _ ≤ _ := setIntegral_mono_set hF (by filter_upwards [] with p; exact hpos p)
        (Filter.Eventually.of_forall hPQ)
  simpa only [div_eq_inv_mul] using (le_div_iff₀' hc).mpr hb
theorem k7A
    {E : Type*} [Qo E] [Ja ℝ E]
    (a : aW) {rho : ℝ} (jD : 0 < rho) {u : aW → E}
    (hu : MemLp u 2 (volume.restrict (Metric.closedBall a rho))) :
    MemLp (fun p => u (aWn a rho p)) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall a rho)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall a rho).measure_lt_top.ne
  have hi := juB a jD (hu.integrable (by norm_num))
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr
  exact juB a jD
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
theorem ou2
    {E : Type*} [Qo E] [Ja ℝ E]
    (a : aW) {rho : ℝ} (jD : 0 < rho) (f : ℕ → aW → E) (u : aW → E)
    (hi : ∀ j, IntegrableOn (fun p => ‖f j p - u p‖ ^ 2) (Metric.closedBall a rho) volume)
    (hlim : Tendsto (fun j => ∫ p in Metric.closedBall a rho, ‖f j p - u p‖ ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ p in S,
      ‖f j (aWn a rho p) - u (aWn a rho p)‖ ^ 2)
      atTop (𝓝 0) := by
  have j4 := hlim.const_mul (((rho * Real.exp (-1)) ^ 2)⁻¹)
  simp only [mul_zero] at j4
  apply squeeze_zero (fun j => integral_nonneg (fun p => sq_nonneg _))
    (fun j => ou0 a jD (hi j) (fun p => sq_nonneg _)) j4
theorem ufL
    (a : aW) {rho : ℝ} (jD : 0 < rho) {F : aW → ℝ}
    (hF : IntegrableOn F (Metric.closedBall a rho) volume) :
    IntegrableOn (fun p => (rho * Real.exp (-p 1)) ^ 2 *
      F (aWn a rho p)) S volume := by
  have hPQ : aWn a rho '' Q ⊆ Metric.closedBall a rho :=
    (juC a jD.le).image_subset.trans'
      (image_mono b0J)
  have hw := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    a8W.measurableSet
    (fun p _ => ((fel a rho).differentiable (by simp) p)
      |>.hasFDerivAt.hasFDerivWithinAt) (h6U a jD) F).mp (hF.mono_set hPQ)
  simpa only [h6V, abs_sq, smul_eq_mul, IntegrableOn, h6T] using hw
theorem ufM
    (a : aW) {rho : ℝ} (jD : 0 < rho) {F : aW → ℝ}
    (hF : IntegrableOn F (Metric.closedBall a rho) volume) (hpos : ∀ p, 0 ≤ F p) :
    (∫ p in S, (rho * Real.exp (-p 1)) ^ 2 * F (aWn a rho p)) ≤
      (∫ p in Metric.closedBall a rho, F p) -
        ∫ p in Metric.closedBall a (rho * Real.exp (-1)), F p := by
  let P := aWn a rho
  have hinner : Metric.closedBall a (rho * Real.exp (-1)) ⊆ Metric.closedBall a rho :=
    Metric.closedBall_subset_closedBall
      (mul_le_of_le_one_right jD.le (Real.exp_le_one_iff.mpr (by norm_num)))
  have hPQ : P '' Q ⊆ Metric.closedBall a rho \ Metric.closedBall a (rho * Real.exp (-1)) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨juC a jD.le (b0J hp), ?_⟩
    have hn : dist (P p) a = rho * Real.exp (-p 1) := by
      rw [dist_eq_norm]
      change ‖a + (rho * Real.exp (-p 1)) • Proofs.lT.lO (p 0 - Real.pi) - a‖ = _
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        Proofs.lT.amC, mul_one]
    rw [Metric.mem_closedBall, hn, not_le]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith [(gub hp).2.2.2])) jD
  calc
    _ = ∫ p in Q, |(fderiv ℝ P p).det| • F (P p) := by
      simp only [P, h6V, abs_sq, smul_eq_mul, h6T]
    _ = ∫ p in P '' Q, F p :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume
        a8W.measurableSet
        (fun p _ => ((fel a rho).differentiable (by simp) p)
          |>.hasFDerivAt.hasFDerivWithinAt) (h6U a jD) F).symm
    _ ≤ ∫ p in Metric.closedBall a rho \ Metric.closedBall a (rho * Real.exp (-1)), F p :=
      setIntegral_mono_set (hF.mono_set sdiff_subset)
        (Eventually.of_forall hpos) (Eventually.of_forall hPQ)
    _ = _ := setIntegral_sdiff measurableSet_closedBall hF hinner
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
noncomputable section
open Set Filter MeasureTheory Bundle
open scoped Topology Manifold ContDiff BigOperators
namespace PoincareMT.M64
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference auxiliary : ℝ}
theorem ugL
    (P : oY.ac5 F circumference)
    (Q : oY.ac5 P.flow auxiliary)
    (hn : 1 ≤ n) (time : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (q : Q.charts.Point)
    (kq : (F.connection time).iQ q.1.1 ≤ K)
    (v : Qd (𝓡 ((n + 1) + 1)) q) :
    |(Q.flow.connection time).e4 q v v| ≤
      ((n : ℝ) - 1) * K * (Q.flow.metric time).inner q v v := by
  have hbase := uhw P hn time hK q.1
    kq (Q.charts.split q v).1
  have d7 : (P.flow.metric time).inner q.1
      (Q.charts.split q v).1 (Q.charts.split q v).1 ≤
      (Q.flow.metric time).inner q v v := by
    rw [Q.ahN]
    exact le_add_of_nonneg_right
      ((Q.circle.abN.toRiemannianMetric.toCore q.2).re_inner_nonneg _)
  have hcoef : 0 ≤ ((n : ℝ) - 1) * K := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (sub_nonneg.mpr hn') hK
  rw [oY.ep1 (P.flow.metric time) (P.flow.connection time)
    Q.circle Q.charts (Q.flow.metric time) (Q.flow.connection time) (Q.ahN time)]
  exact hbase.trans (mul_le_mul_of_nonneg_left d7 hcoef)
end PoincareMT.M64
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option warningAsError true
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace PoincareMT
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
local notation "nu" => volume.restrict (Icc (0 : ℝ) c9)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
theorem umF
    (f : ℕ → aW → ℝ) (hf : ∀ j, Qi ℝ 1 (f j))
    {u V : aW → ℝ} (hu : MemLp u 2 mu) (hV : MemLp V 2 mu)
    (hval : Tendsto (fun j => eLpNorm (f j - u) 2 mu) atTop (𝓝 0))
    (hcol : Tendsto (fun j => eLpNorm (fun p => fderiv ℝ (f j) p e1 - V p) 2 mu)
      atTop (𝓝 0))
    (b : ℝ → ℝ) (hb : MemLp b 2 nu)
    (alh : ∀ phi : aW → ℝ, Qi ℝ 1 phi →
      (∀ x : ℝ, phi (g8 x 1) = 0) →
      (∫ p in S, phi p * V p) + (∫ p in S, fderiv ℝ phi p e1 * u p) =
        -(∫ x in Icc (0 : ℝ) c9, phi (g8 x 0) * b x)) :
    Tendsto (fun j => eLpNorm (fun x => f j (g8 x 0) - b x) 2 nu)
      atTop (𝓝 0) := by
  have hF (j : ℕ) : MemLp (f j) 2 mu :=
    (memLp_two_iff_integrable_sq (hf j).continuous.aestronglyMeasurable).mpr
      (((hf j).continuous.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset)
  have hD (j : ℕ) : MemLp (fun p => fderiv ℝ (f j) p e1) 2 mu := by
    have hc := ((hf j).continuous_fderiv one_ne_zero).clm_apply
      (continuous_const : Qg (fun _ : aW => e1))
    exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact
        aR3 |>.mono_set interior_subset)
  have umG := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hF u hu).mpr hval
  have dzV := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j p => fderiv ℝ (f j) p e1) hD V hV).mpr hcol
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ dzV).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ (mem_range_self 0))
  have hbound (j : ℕ) : (∫ p in S, (fderiv ℝ (f j) p e1) ^ 2) ≤ C ^ 2 := by
    have hn : ‖(hD j).toLp (fun p => fderiv ℝ (f j) p e1)‖ ^ 2 =
        ∫ p in S, (fderiv ℝ (f j) p e1) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hD j).coeFn_toLp] with p hp
      simp only [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [← hn]
    exact (sq_le_sq₀ (norm_nonneg _) hC0).mpr (hC _ (mem_range_self j))
  obtain ⟨hT, htrace⟩ := umH f hf hF hD umG
    (fun L => (L.continuous.tendsto (hV.toLp V)).comp dzV) hbound b hb (by
      intro phi jw htop
      have k8I : (∫ p in S, fderiv ℝ phi p e1 * hu.toLp u p) =
          ∫ p in S, fderiv ℝ phi p e1 * u p := by
        apply integral_congr_ae
        filter_upwards [hu.coeFn_toLp] with p hp
        rw [hp]
      have k8J : (∫ p in S, phi p * hV.toLp V p) = ∫ p in S, phi p * V p := by
        apply integral_congr_ae
        filter_upwards [hV.coeFn_toLp] with p hp
        rw [hp]
      rw [k8I, k8J]
      exact alh phi jw htop)
  exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun j x => f j (g8 x 0)) hT b hb).mp htrace
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {c0 c1 : ℝ → M}
omit [T2Space M] in
theorem ouu
    (A : agw g c0 c1) (b : M) {U : Set aW}
    (hfU : MapsTo A.map U (chartAt (Qa ℝ (Fin n)) b).source)
    (V : aW → Qa ℝ (Fin n)) (s : ℝ) {p : aW}
    (hp : p ∉ tsupport V) :
    q6.fay (chartAt (Qa ℝ (Fin n)) b)
      U A.map V (s, p) = A.map p := by
  apply M40.eIE (chartAt (Qa ℝ (Fin n)) b)
    (Prod.snd ⁻¹' U) (A.map ∘ Prod.snd)
    (fun q : ℝ × aW => q.1 • V q.2) (fun _ hq => hfU hq)
  simp only [image_eq_zero_of_notMem_tsupport hp, smul_zero]
theorem ueo
    (A : agw g c0 c1) (b : M) {U : Set aW}
    (hU : IsOpen U) (dPL : U ⊆ ay3)
    (hf : ContMDiffOn (𝓡 2) (𝓡 n) ∞ A.map U)
    (hfU : MapsTo A.map U (chartAt (EuclideanSpace ℝ (Fin n)) b).source)
    (V : aW → EuclideanSpace ℝ (Fin n)) (hV : ContDiff ℝ ∞ V)
    (hcompact : HasCompactSupport V) (hsupport : tsupport V ⊆ U) :
    let c := chartAt (EuclideanSpace ℝ (Fin n)) b
    let v := q6.fay c U A.map V
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ContMDiffOn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v
        (Ioo (-epsilon) epsilon ×ˢ U) ∧
      (∀ s ∈ Ioo (-epsilon) epsilon, ∀ z ∈ U,
        v (s, z) ∈ c.source ∧ c (v (s, z)) = c (A.map z) + s • V z) ∧
      ∀ s ∈ Ioo (-epsilon) epsilon,
        ∃ B : agw g c0 c1, EqOn B.map (fun p => v (s, p)) pJ := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) b
  let v := q6.fay c U A.map V
  obtain ⟨epsilon, hepsilon, hrange⟩ := q6.nVc
    c hU hf.continuousOn hV.continuous hcompact hsupport hfU
  have hv : ContMDiffOn 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞ v
      (Ioo (-epsilon) epsilon ×ˢ U) := by
    intro q hq
    have hbase : ContMDiffAt 𝓘(ℝ, ℝ × aW) (𝓡 n) ∞
        (A.map ∘ Prod.snd) q :=
      (hf.contMDiffAt (hU.mem_nhds hq.2)).comp q
        contDiff_snd.contMDiff.contMDiffAt
    have jU : ContMDiffAt 𝓘(ℝ, ℝ × aW)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (c ∘ (A.map ∘ Prod.snd)) q :=
      ((contMDiffOn_chart (A.map q.2) (hfU hq.2)).contMDiffAt
        (c.open_source.mem_nhds (hfU hq.2))).comp q hbase
    have hdelta : ContMDiffAt 𝓘(ℝ, ℝ × aW)
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun p : ℝ × aW => p.1 • V p.2) q :=
      (contDiff_fst.smul (hV.comp contDiff_snd)).contMDiff.contMDiffAt
    exact (M40.faz c
      (hU.preimage continuous_snd) hq.2 (jU.add hdelta)
      contMDiffOn_chart_symm (hrange q.1 hq.1 q.2 hq.2)).contMDiffWithinAt
  refine ⟨epsilon, hepsilon, hv, ?_, ?_⟩
  · intro s hs z hz
    change v (s, z) ∈ c.source ∧ c (v (s, z)) = c (A.map z) + s • V z
    rw [show v (s, z) = c.symm (c (A.map z) + s • V z) from
      q6.nVb c U A.map V s hz]
    exact ⟨c.map_target (hrange s hs z hz), c.right_inv (hrange s hs z hz)⟩
  · intro s hs
    apply uhC
      (f := fun p => v (s, p)) A hU hcompact
      hsupport (hsupport.trans dPL)
    · intro p hp
      have hvp := hv.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds
        (show (s, p) ∈ Ioo (-epsilon) epsilon ×ˢ U from ⟨hs, hp⟩))
      exact ((hvp.comp p (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).of_le
        (m := 1) (by simp)).contMDiffWithinAt
    · intro p hp
      exact ouu A b hfU V s hp
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
open Proofs.lT
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem ujq (z : Cover) :
    ‖fderiv ℝ afM z (1, 0)‖ = 1 := by
  have heq : fderiv ℝ afM z (1, 0) = lO (2 * Real.pi * z.2) := by
    rw [owj]
    ext i
    fin_cases i <;> simp [lO]
  rw [heq, amC]
theorem ujr {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    {z : Cover} (hz : z ∈ ajY) :
    |fderiv ℝ (H ∘ afM) z (1, 0)| ≤ ‖fderiv ℝ H (afM z)‖ := by
  have hHd := (contMDiffAt_iff_contDiffAt.mp
    (hHs.contMDiffAt (a5t.mem_nhds (bWw hz)))).differentiableAt
      (by simp)
  rw [fderiv_comp z hHd (bfx.differentiable (by simp) z)]
  change |fderiv ℝ H (afM z) (fderiv ℝ afM z (1, 0))| ≤ _
  simpa only [ujq, mul_one, Real.norm_eq_abs] using
    (fderiv ℝ H (afM z)).le_opNorm (fderiv ℝ afM z (1, 0))
theorem owf {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP) :
    IntegrableOn (fun z : Cover => (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2)
      (Ioo (1 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := by
  have hc : Qh (fun z : Cover => fderiv ℝ (H ∘ afM) z (1, 0))
      ajY :=
    ((eq9 hHs).continuousOn_fderiv_of_isOpen
      bO2 (by simp)).clm_apply continuousOn_const
  apply (owr hHs hE).mono_nonneg
    (((hc.pow 2).mono (fun _ hz => hz.1)).aestronglyMeasurable
      (measurableSet_Ioo.prod measurableSet_Ioo)) (ae_of_all _ (fun _ => sq_nonneg _))
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  change (fderiv ℝ (H ∘ afM) z (1, 0)) ^ 2 ≤
    ‖fderiv ℝ H (afM z)‖ ^ 2
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (ujr hHs hz.1)
theorem ujs {H : Plane → ℝ}
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      MemLp (fun r : ℝ => fderiv ℝ (H ∘ afM) (r, t) (1, 0)) 2
        (volume.restrict (Ioc (1 : ℝ) 2)) := by
  have hi := owf hHs hE
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  filter_upwards [hi.prod_left_ae] with t ht
  have hc : Qh (fun r : ℝ => fderiv ℝ (H ∘ afM) (r, t) (1, 0))
      (Ioo (1 : ℝ) 2) :=
    (((eq9 hHs).continuousOn_fderiv_of_isOpen
      bO2 (by simp)).clm_apply continuousOn_const).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => hr)
  have hLp := (memLp_two_iff_integrable_sq
    (hc.aestronglyMeasurable measurableSet_Ioo)).mpr ht
  rwa [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)))]
theorem ui4 {H : Plane → ℝ} (hHc : Qg H)
    (hHs : Qm (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hE : IntegrableOn (fun x => ‖fderiv ℝ H x‖ ^ 2) aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), ∀ r ∈ Ioo (1 : ℝ) 2,
      H (afM (r, t)) ^ 2 ≤ (r - 1) *
        ∫ s in (1 : ℝ)..r, (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) ^ 2 ∧
      (1 - H (afM (r, t))) ^ 2 ≤ (2 - r) *
        ∫ s in r..(2 : ℝ), (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) ^ 2 := by
  filter_upwards [ujs hHs hE] with t hLp
  intro r hr
  exact ⟨ujt hHc hHs hinner t hr
      (MemLp.mono_measure
        (Measure.restrict_mono_set volume (Ioc_subset_Ioc le_rfl hr.2.le)) hLp),
    uju hHc hHs o9 t hr
      (MemLp.mono_measure
        (Measure.restrict_mono_set volume (Ioc_subset_Ioc hr.1.le le_rfl)) hLp)⟩
end PoincareMT.agK
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace PoincareMT
open Poincare.Analysis.Sobolev.Weak Poincare.Analysis.Sobolev.bgM
variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "S" => interior pJ
local notation "mu" => volume.restrict S
theorem unm
    (u : ℕ → aW → E) (V : ℕ → Fin 2 → aW → E)
    (hu : ∀ j, MemLp (u j) 2 mu) (hV : ∀ j i, MemLp (V j i) 2 mu)
    (aaj : ∀ j i b, aaK i (fun p => V j i p b) (fun p => u j p b) S)
    {A C : ℝ} (hA : ∀ j p, ‖u j p‖ ≤ A)
    (hC : ∀ j i, (∫ p in S, ‖V j i p‖ ^ 2) ≤ C) :
    ∃ (k : ℕ → ℕ) (U : Lp E 2 mu) (W : Fin 2 → Lp E 2 mu),
      StrictMono k ∧ Tendsto (fun j => (hu (k j)).toLp (u (k j))) atTop (𝓝 U) ∧
      (∀ i, aLL (fun j => (hV (k j) i).toLp (V (k j) i)) (W i)) ∧
      ∀ᵐ p ∂mu, Tendsto (fun j => u (k j) p) atTop (𝓝 (U p)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨hU, hc⟩ := unn u V hu hV aaj hA hC
  obtain ⟨z, -, k0, hk0, hz⟩ := hc.isSeqCompact
    (fun j => subset_closure (mem_range_self j))
  have hmu : mu ≤ (1 : ℝ≥0∞) • volume := by
    simpa only [one_smul] using (Measure.restrict_le_self : mu ≤ volume)
  let R : Lp E 2 (volume : Measure aW) →L[ℝ] Lp E 2 mu :=
    Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hmu
  have czZ (j : ℕ) : R ((hU j).toLp ((S).indicator (u j))) = (hu j).toLp (u j) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hmu
      ((hU j).toLp ((S).indicator (u j))), ae_restrict_of_ae (hU j).coeFn_toLp,
      (hu j).coeFn_toLp, ae_restrict_mem isOpen_interior.measurableSet] with p hp hp0 hp1 hpS
    rw [hp, hp0, hp1]
    exact indicator_of_mem hpS _
  have awx : Tendsto (fun j => (hu (k0 j)).toLp (u (k0 j))) atTop (𝓝 (R z)) := by
    exact ((R.continuous.tendsto z).comp hz).congr' (Eventually.of_forall fun j => czZ (k0 j))
  have hnorm (j : ℕ) (i : Fin 2) :
      ‖(hV j i).toLp (V j i)‖ ≤ Real.sqrt (max C 0) := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    calc
      _ = ∫ p in S, ‖V j i p‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [(hV j i).coeFn_toLp] with p hp
        rw [hp]
      _ ≤ C := hC j i
      _ ≤ max C 0 := le_max_left _ _
  obtain ⟨w0, k1, hk1, hw0⟩ := fKc
    (fun j => (hV (k0 j) 0).toLp (V (k0 j) 0)) (fun j => hnorm (k0 j) 0)
  obtain ⟨w1, k2, hk2, hw1⟩ := fKc
    (fun j => (hV (k0 (k1 j)) 1).toLp (V (k0 (k1 j)) 1))
      (fun j => hnorm (k0 (k1 j)) 1)
  have ox1 := (awx.comp hk1.tendsto_atTop).comp hk2.tendsto_atTop
  obtain ⟨k3, hk3, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ox1).exists_seq_tendsto_ae
  let k := k0 ∘ k1 ∘ k2 ∘ k3
  let W : Fin 2 → Lp E 2 mu := ![w0, w1]
  refine ⟨k, R z, W, hk0.comp (hk1.comp (hk2.comp hk3)),
    ox1.comp hk3.tendsto_atTop, ?_, ?_⟩
  · intro i
    fin_cases i
    · intro L
      exact ((hw0 L).comp hk2.tendsto_atTop).comp hk3.tendsto_atTop
    · intro L
      exact (hw1 L).comp hk3.tendsto_atTop
  · have hcoe : ∀ᵐ p ∂mu, ∀ j, ((hu (k j)).toLp (u (k j))) p = u (k j) p :=
      ae_all_iff.mpr (fun j => (hu (k j)).coeFn_toLp)
    filter_upwards [hae, hcoe] with p hp hrep
    exact hp.congr' (Eventually.of_forall hrep)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Bundle
open scoped Manifold ContDiff Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem otY
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M) :
    ∃ S H : ℝ, 0 ≤ S ∧ 0 ≤ H ∧
      (∀ x ∈ Icc 0 c9, ∀ t ∈ Icc a b,
        g.cV (c x t) (jV (fun y => c y t) x) ≤ S) ∧
      (∀ x ∈ Icc 0 c9, ∀ t ∈ Icc a b,
        g.cV (c x t) (adK F c t x) ≤ H) := by
  let : RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have aev : Qh (fun z : ℝ × ℝ =>
      g.cV (c z.1 z.2) (jV (fun y => c y z.2) z.1))
      (univ ×ˢ Icc a b) :=
    Proofs.lT.eH1.comp_continuousOn hc.bbX
  have acn : Qh (fun z : ℝ × ℝ =>
      g.cV (c z.1 z.2) (adK F c z.2 z.1))
      (univ ×ˢ Icc a b) :=
    Proofs.lT.eH1.comp_continuousOn hc.bdC
  have hsub : Icc 0 c9 ×ˢ Icc a b ⊆ univ ×ˢ Icc a b :=
    prod_mono (subset_univ _) Subset.rfl
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (aev.mono hsub)
  obtain ⟨H, hH⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
    (acn.mono hsub)
  refine ⟨max S 0, max H 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro x hx t ht
    exact (hS ⟨(x, t), ⟨hx, ht⟩, rfl⟩).trans (le_max_left _ _)
  · intro x hx t ht
    exact (hH ⟨(x, t), ⟨hx, ht⟩, rfl⟩).trans (le_max_left _ _)
theorem udm
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) (x : ℝ) :
    Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun t => c x t) (Ioo a b) := by
  have hpair : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun t : ℝ => (x, t)) :=
    contMDiff_iff_contDiff.mpr (contDiff_const.prodMk contDiff_id)
  apply hc.bE3.comp hpair.contMDiffOn
  intro t ht
  change (x, t) ∈ univ ×ˢ interior (Icc a b)
  rw [interior_Icc]
  exact ⟨mem_univ _, ht⟩
theorem otV [T2Space M]
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {x H : ℝ} (hH : 0 ≤ H)
    (hbound : ∀ t ∈ Icc a b, g.cV (c x t) (adK F c t x) ≤ H)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    g.edist (c x s) (c x t) ≤ ENNReal.ofReal H * ENNReal.ofReal |s - t| := by
  apply otZ g hH (udm hc x)
    (hc.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => ⟨mem_univ _, hu⟩)) ?_ s hs t ht
  intro u hu
  rw [hc.equation u (by simpa only [interior_Icc] using hu) x]
  exact hbound u ⟨hu.1.le, hu.2.le⟩
theorem k6S [T2Space M]
    {F : bY n M (Icc a b)} {c : ℝ → ℝ → M}
    (hc : akG F c (Icc a b)) (g : RiemannianMetric n M)
    {t S : ℝ} (ht : t ∈ Icc a b) (hS : 0 ≤ S)
    (hbound : ∀ x ∈ Icc 0 c9,
      g.cV (c x t) (jV (fun y => c y t) x) ≤ S)
    {x y : ℝ} (hx : x ∈ Icc 0 c9) (hy : y ∈ Icc 0 c9) :
    g.edist (c x t) (c y t) ≤ ENNReal.ofReal S * ENNReal.ofReal |x - y| := by
  have hreg : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 (fun x => c x t) :=
    (hc.wA_regular t ht).of_le (by norm_num)
  exact otZ g hS hreg.contMDiffOn
    hreg.continuous.continuousOn (fun x hx => hbound x ⟨hx.1.le, hx.2.le⟩) x hx y hy
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT
noncomputable def fJ4 (c : ℝ) : aW →L[ℝ] aW :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).smulRight
      (c • EuclideanSpace.basisFun (Fin 2) ℝ 1)
noncomputable def bFr (c d : ℝ) (p : aW) : aW :=
  g8 (p 0) (c * p 1 + d)
theorem udr (c d : ℝ) (p : aW) :
    bFr c d p = fJ4 c p + g8 0 d := by
  ext i
  fin_cases i <;>
    simp [bFr, fJ4, g8, EuclideanSpace.basisFun_apply]
  ring
theorem juu (c d : ℝ) (p : aW) :
    Qx (bFr c d) (fJ4 c) p := by
  have heq : bFr c d = fun p => fJ4 c p + g8 0 d :=
    funext (udr c d)
  rw [heq]
  exact (fJ4 c).hasFDerivAt.add_const _
theorem ot4 (c : ℝ) : (fJ4 c).det = c := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, fJ4, EuclideanSpace.basisFun_apply]
theorem ot5 {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : aW) :
    bFr c⁻¹ (-d / c) (bFr c d p) = p := by
  ext i
  fin_cases i <;> simp [bFr, g8]
  field_simp
  ring
theorem uds {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : aW) :
    bFr c d (bFr c⁻¹ (-d / c) p) = p := by
  ext i
  fin_cases i <;> simp [bFr, g8]
  field_simp
  ring
theorem udt {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    Function.Injective (bFr c d) :=
  Function.LeftInverse.injective (ot5 hc d)
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem otW (g : RiemannianMetric n M)
    (f : aW → M) {c : ℝ} (hc : c ≠ 0) (d : ℝ) (p : aW) :
    abV g (f ∘ bFr c d) p =
      |c| * abV g f (bFr c d p) := by
  by_cases hf : Qj (𝓡 2) (𝓡 n) f (bFr c d p)
  · have h := q6.gmN g hf
      (juu c d p).differentiableAt
    simpa only [(juu c d p).fderiv, ot4] using h
  · have hcomp : ¬Qj (𝓡 2) (𝓡 n) (f ∘ bFr c d) p := by
      intro h
      have wL := h.comp_of_eq (bFr c d p)
        (juu c⁻¹ (-d / c)
          (bFr c d p)).hasMFDerivAt.mdifferentiableAt
        (ot5 hc d p)
      have hfun : (f ∘ bFr c d) ∘ bFr c⁻¹ (-d / c) = f := by
        funext x
        exact congrArg f (uds hc d x)
      exact hf (hfun ▸ wL)
    have hzero {h : aW → M} {z : aW}
        (hh : ¬Qj (𝓡 2) (𝓡 n) h z) : abV g h z = 0 := by
      have acN : xZ g h z = 0 := by
        ext i j
        simp only [xZ, mfderiv_zero_of_not_mdifferentiableAt hh]
        change g.inner (h z) 0 0 = 0
        simp
      simp [abV, acN]
    rw [hzero hf, hzero hcomp, mul_zero]
theorem ot6 (g : RiemannianMetric n M)
    (f : aW → M) {c : ℝ} (hc : c ≠ 0) (d : ℝ)
    {S : Set aW} (hS : Qv S) :
    (∫ p in S, abV g (f ∘ bFr c d) p) =
      ∫ p in bFr c d '' S, abV g f p := by
  simp_rw [otW g f hc d]
  symm
  simpa only [ot4, smul_eq_mul] using
    integral_image_eq_integral_abs_det_fderiv_smul volume hS
      (fun p _ => (juu c d p).hasFDerivWithinAt)
      (udt hc d).injOn (abV g f)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem ub7
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qf (𝓡 3) ∞ M]
    {a b : ℝ} {F : bY 3 M (Set.Icc a b)}
    {circumference : ℝ} (P : oY.ac5 F circumference) (t : ℝ) :
    d51 P t := by
  intro c0 c1 A ad9 agM h0 h1
  obtain ⟨_, B, _, aeW, _, _⟩ := gtV P t c0 c1 A
  apply ucT P t A ad9 agM
  · intro eta jh D0
    obtain ⟨D1, hD1⟩ := otF B ad9 agM h0 h1 D0
    rw [aeW] at hD1
    exact ⟨D1, by linarith⟩
  · intro eta jh D1
    obtain ⟨D0, hD0⟩ := otF
      (fJ0 B) agM ad9 h1 h0 D1
    rw [gtW, aeW] at hD0
    exact ⟨D0, by linarith⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Matrix
namespace PoincareMT
private theorem oDA
    {f : ℝ → ℝ} {v : ℝ} (hf : Qp f v 0) (hzero : f 0 = 0) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
  have hs := hf.tendsto_slope_zero_right.eventually_const_lt hv
  filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
  have lcg : 0 < t := htpos
  simp only [zero_add, hzero, sub_zero, smul_eq_mul] at ht
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr lcg)).mp ht
private theorem uC6 (p : ℝ) (w : d6) :
    (inner ℝ (r9 1 p) w) • r9 1 p +
      (inner ℝ (!₂[-Real.sin p, Real.cos p] : d6) w) •
        !₂[-Real.sin p, Real.cos p] = w := by
  ext i
  fin_cases i
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, r9,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.inner_apply, one_mul]
  · change (Real.cos p * w 0 + Real.sin p * w 1) * Real.cos p +
        (-Real.sin p * w 0 + Real.cos p * w 1) * (-Real.sin p) = w 0
    linear_combination (w 0) * (Real.sin_sq_add_cos_sq p)
  · change (Real.cos p * w 0 + Real.sin p * w 1) * Real.sin p +
        (-Real.sin p * w 0 + Real.cos p * w 1) * Real.cos p = w 1
    linear_combination (w 1) * (Real.sin_sq_add_cos_sq p)
theorem uC7
    {a b p : ℝ}
    (hinj : InjOn (r9 1) (Icc a b)) (hp : p ∈ Ioo a b)
    {C U V : Set d6} (hC : Qt C)
    (hpC : r9 1 p ∉ C)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = r9 1 '' Icc a b ∪ C)
    (hfV : frontier V = frontier U) (hsub : closure U ⊆ ap4)
    {q : ℝ → d6} {v : d6}
    (hq0 : q 0 = r9 1 p) (hdq : Qp q v 0)
    (as2 : 0 < inner ℝ (r9 1 p) v) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ t ∈ Ioo (0 : ℝ) epsilon, q t ∈ U := by
  let tangent : d6 := !₂[-Real.sin p, Real.cos p]
  have azZ : Qp (r9 1) tangent p := by
    simpa only [tangent, one_mul, neg_one_mul] using
      oDB 1 p
  have l7 : deriv (r9 1) p ≠ 0 := by
    rw [azZ.deriv]
    intro hz
    have hs := congrArg (fun w : d6 => w 0) hz
    have hc := congrArg (fun w : d6 => w 1) hz
    change -Real.sin p = 0 at hs
    change Real.cos p = 0 at hc
    nlinarith [Real.sin_sq_add_cos_sq p]
  have hnorm (s : ℝ) : ‖r9 1 s‖ = 1 := by
    have h := feK 1 s
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (r9 1 s)]
  obtain ⟨phi, ell, c7M, hzero, hell, kH⟩ :=
    oDC (bqB 1)
      hinj hp l7 hC hpC hU hV hdisj hfU hfV
  have ai4 : IsLocalMin (phi ∘ r9 1) p := by
    have iJ := ((bqB 1).continuous.tendsto p).eventually kH
    filter_upwards [iJ, isOpen_Ioo.mem_nhds hp] with s hs hsab
    change phi (r9 1 p) ≤ phi (r9 1 s)
    rw [hzero]
    apply hs.mp
    apply frontier_subset_closure
    rw [hfU]
    exact Or.inl ⟨s, Ioo_subset_Icc_self hsab, rfl⟩
  have uC8 : ell tangent = 0 :=
    ai4.hasDerivAt_eq_zero (c7M.comp_hasDerivAt p azZ)
  have ads (w : d6) :
      ell w = inner ℝ (r9 1 p) w *
        ell (r9 1 p) := by
    calc
      ell w = ell ((inner ℝ (r9 1 p) w) •
          r9 1 p + (inner ℝ tangent w) • tangent) :=
        congrArg ell (uC6 p w).symm
      _ = _ := by
        rw [map_add, map_smul, map_smul, uC8, smul_zero, add_zero, smul_eq_mul]
  have uC9 : ell (r9 1 p) ≠ 0 := by
    intro hz
    apply hell
    ext w
    change ell w = 0
    rw [ads w, hz, mul_zero]
  have uDa : 0 < ell (r9 1 p) := by
    apply lt_of_le_of_ne _ (Ne.symm uC9)
    by_contra hn
    have uDb : ell (r9 1 p) < 0 := lt_of_not_ge hn
    let ray : ℝ → d6 := fun t =>
      (1 - t) • r9 1 p
    have aUc : ray 0 = r9 1 p := by simp only [ray, sub_zero, one_smul]
    have oDD : Qp ray (-r9 1 p) 0 := by
      convert!
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))).smul_const
          (r9 1 p) using 1
      simp only [zero_sub, neg_one_smul]
    have lch : Qx phi ell (ray 0) := aUc.symm ▸ c7M
    have hdf : Qp (phi ∘ ray) (-ell (r9 1 p)) 0 := by
      simpa only [map_neg] using lch.comp_hasDerivAt 0 oDD
    have hfpos := oDA hdf
      (by simpa only [Function.comp_apply, aUc] using hzero) (neg_pos.mpr uDb)
    have uDc := oDD.continuousAt.tendsto.eventually (aUc.symm ▸ kH)
    have cQ : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, ht, htpos, lck⟩ :=
      (cQ.and (hfpos.and (uDc.filter_mono nhdsWithin_le_nhds))).exists
    have hbad := (hsub (lck.mpr htpos.le)).1
    change 1 ≤ ‖(1 - t) • r9 1 p‖ at hbad
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht.2), hnorm, mul_one] at hbad
    linarith [ht.1]
  have b5D : 0 < ell v := by rw [ads]; exact mul_pos as2 uDa
  have lch : Qx phi ell (q 0) := hq0.symm ▸ c7M
  have mo := oDA (lch.comp_hasDerivAt 0 hdq)
    (by simpa only [Function.comp_apply, hq0] using hzero) b5D
  have cHJ := hdq.continuousAt.tendsto.eventually (hq0.symm ▸ kH)
  have kO : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∉ C :=
    hdq.continuousAt.preimage_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds (hq0.symm ▸ hpC))
  obtain ⟨eta, jh, lU⟩ := oDE hq0 hdq as2
  have hentry : ∀ᶠ t in 𝓝[>] (0 : ℝ), q t ∈ U := by
    filter_upwards [mo, cHJ.filter_mono nhdsWithin_le_nhds,
      kO.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT jh] with t htpos lck htC hX4
    have hcl : q t ∈ closure U := lck.mpr htpos.le
    have feW : q t ∉ frontier U := by
      rw [hfU]
      rintro (⟨s, _, hs⟩ | uDd)
      · have hgt := (lU t hX4).1
        rw [← hs, hnorm] at hgt
        exact (lt_irrefl (1 : ℝ)) hgt
      · exact htC uDd
    by_contra hn
    exact feW ⟨hcl, by simpa only [hU.interior_eq] using hn⟩
  obtain ⟨epsilon, hepsilon, ahM⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hentry
  exact ⟨epsilon, hepsilon, fun t ht => ahM ⟨ht.1, ht.2.le⟩⟩
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Matrix
namespace PoincareMT
theorem uGl
    (N : ajz) {A τ : ℝ} (hA : 0 ≤ A) (hτ : 3 < τ)
    (T : Set (ℝ × ℝ))
    (hT : ∀ p ∈ T, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < acA)
    (hfocus : ∀ p ∈ T,
      aki N.metric 1 p.1 p.2 ≤
          A * aMs N.metric N.connection 1 p.1 p.2 ∨
      aki N.metric 1 p.2 (p.1 + acA) ≤
          A * aMs N.metric N.connection 1
            p.2 (p.1 + acA)) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc (0 : ℝ) acA ∧
      (∀ p ∈ T, Icc p.1 p.2 ⊆ E ∨
        Icc p.2 acA ∪ Icc 0 p.1 ⊆ E) ∧
      (∫ x in E, aot N.metric 1 x) ≤
        (2 * τ * A) *
          aMs N.metric N.connection 1 0 acA := by
  exact uGm
    (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
    (b5B N (by norm_num : (1 : ℝ) ≠ 0))
    (dQa N (by norm_num : (1 : ℝ) ≠ 0))
    (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (ldC N 1)
    (uGn N (by norm_num : (1 : ℝ) ≠ 0))
    Real.two_pi_pos hA hτ T hT hfocus
theorem uGo
    (N : ajz) (e : d6 → d6)
    (height : ℝ → ℝ) {X : Set ℝ} (hX : X ⊆ Ico (0 : ℝ) acA)
    {A τ : ℝ} (hA : 0 ≤ A) (hτ : 3 < τ)
    (acX : ∀ a ∈ X, InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ X, ∀ b ∈ X, a < b →
      (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
      aki N.metric 1 a b ≤
          A * aMs N.metric N.connection 1 a b ∨
      aki N.metric 1 b (a + acA) ≤
          A * aMs N.metric N.connection 1 b (a + acA)) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc (0 : ℝ) acA ∧
      (∫ x in E, aot N.metric 1 x) ≤
        (2 * τ * A) *
          aMs N.metric N.connection 1 0 acA ∧
      InjOn e {z : d6 | z 0 ∈ X \ E ∧ z 1 ∈ Icc 0 (height (z 0))} := by
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 < p.2 ∧
    ∃ t ∈ Icc 0 (height p.1), ∃ s ∈ Icc 0 (height p.2), e !₂[p.1, t] = e !₂[p.2, s]}
  have hT (p : ℝ × ℝ) (hp : p ∈ T) :
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < acA :=
    ⟨(hX hp.1).1, hp.2.2.1, (hX hp.2.1).2⟩
  obtain ⟨E, hE, bai, hcover, hbound⟩ :=
    uGl N hA hτ T hT
      (fun p hp => hfocus p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2)
  have hleft (p : ℝ × ℝ) (hp : p ∈ T) : p.1 ∈ E := by
    rcases hcover p hp with hf | hw
    · exact hf ⟨le_rfl, hp.2.2.1.le⟩
    · exact hw (Or.inr ⟨(hX hp.1).1, le_rfl⟩)
  refine ⟨E, hE, bai, hbound, ?_⟩
  have azW (z : d6) : !₂[z 0, z 1] = z := by
    ext i
    fin_cases i <;> rfl
  intro x hx y hy hxy
  have heq : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hlt
    · have hpair : (x 0, y 0) ∈ T :=
        ⟨hx.1.1, hy.1.1, hlt, x 1, hx.2, y 1, hy.2, by simpa only [azW] using hxy⟩
      exact False.elim (hx.1.2 (hleft _ hpair))
    · exact heq
    · have hpair : (y 0, x 0) ∈ T :=
        ⟨hy.1.1, hx.1.1, hlt, y 1, hy.2, x 1, hx.2, by simpa only [azW] using hxy.symm⟩
      exact False.elim (hy.1.2 (hleft _ hpair))
  have ldD : !₂[x 0, y 1] = y := by rw [heq, azW]
  have ht : x 1 = y 1 := acX (x 0) hx.1.1 hx.2
    (by simpa only [heq] using hy.2) (by simpa only [azW, ldD] using hxy)
  ext i
  fin_cases i
  · exact heq
  · exact ht
theorem uGp
    (N : ajz) (e : d6 → d6)
    (height : ℝ → ℝ) {X : Set ℝ} (hX : X ⊆ Ico (0 : ℝ) acA)
    {delta r R kappa : ℝ} (hdelta : 0 < delta) (hr : 0 < r)
    (fO : r < aki N.metric 1 0 acA)
    (aqn : N.bdL delta r)
    (hR : 0 < R) (aaS : 0 < kappa) (hangle : kappa * R ≤ Real.pi / 4)
    (cQ : R ≤ 3 * r / (1600 * delta))
    (acX : ∀ a ∈ X, InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ X, ∀ b ∈ X, a < b →
      (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
      Real.cos (kappa * R) * aki N.metric 1 a b ≤
          (Real.sin (kappa * R) / kappa) *
            aMs N.metric N.connection 1 a b ∨
      Real.cos (kappa * R) * aki N.metric 1 b (a + acA) ≤
          (Real.sin (kappa * R) / kappa) *
            aMs N.metric N.connection 1 b (a + acA)) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc (0 : ℝ) acA ∧
      (∫ x in E, aot N.metric 1 x) <
        3 * aki N.metric 1 0 acA / 50 ∧
      InjOn e {z : d6 | z 0 ∈ X \ E ∧ z 1 ∈ Icc 0 (height (z 0))} := by
  obtain ⟨E, hE, bai, hbound, hinj⟩ :=
    uGo N e height hX
      (A := 2 * R) (τ := 4) (by positivity) (by norm_num) acX (by
        intro a ha b hb hab nZ
        rcases hfocus a ha b hb hab nZ with hf | hw
        · exact Or.inl (h9z
            hR aaS hangle (c0d N 1 a b hab.le)
            (h9A N 1 a b hab.le) hf)
        · have cfU : b ≤ a + acA := by
            have ha0 := (hX ha).1
            have hbP := (hX hb).2
            linarith
          exact Or.inr (h9z
            hR aaS hangle
            (c0d N 1 b (a + acA) cfU)
            (h9A N 1 b (a + acA) cfU) hw))
  refine ⟨E, hE, bai, ?_, hinj⟩
  have h8W := oDp N hdelta hr fO aqn
  have aB6 : (2 * 4 * (2 * R)) * (2 * delta / r) ≤ (3 / 50 : ℝ) := by
    have abK := (le_div_iff₀ (by positivity : 0 < 1600 * delta)).mp cQ
    calc
      _ = (32 * R * delta) / r := by ring
      _ ≤ 3 / 50 := (div_le_iff₀ hr).mpr (by nlinarith only [abK])
  calc
    _ ≤ (2 * 4 * (2 * R)) *
        aMs N.metric N.connection 1 0 acA := hbound
    _ < (2 * 4 * (2 * R)) * ((2 * delta / r) *
        aki N.metric 1 0 acA) :=
      mul_lt_mul_of_pos_left h8W (by positivity)
    _ ≤ 3 * aki N.metric 1 0 acA / 50 := by
      have h := mul_le_mul_of_nonneg_right aB6 (hr.trans fO).le
      nlinarith only [h]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves
namespace PoincareMT
theorem oDR
    {gamma : ℝ → d6} (hg : Continuous gamma) {A B a b : ℝ}
    (hinj : InjOn gamma (Icc A B)) (hab : a < b) (hcell : Icc a b ⊆ Icc A B)
    {E K U : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Icc a b, gamma t ∉ K)
    (cW : frontier U = gamma '' Icc A B ∪ E ∪ K)
    (L : d6 ≃L[ℝ] (ℝ × ℝ))
    (G : OpenPartialHomeomorph ℝ ℝ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f G.target)
    (hI : Icc a b ⊆ G.source) (hmono : StrictMonoOn G G.source)
    (r7 : ∀ t ∈ G.source, L (gamma t) = (G t, f (G t)))
    (himage : G '' Icc a b = Icc (G a) (G b))
    (htarget : Icc (G a) (G b) ⊆ G.target)
    {ua wa ub wb : ℝ} (P : aF9 f (G a) (G b) ua wa ub wb)
    {rho : ℝ} (jD : 0 < rho) :
    let S := P.aIh L.symm G.open_target hf
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < rho → S (t, z) ∈ E → z = 0) →
    ∃ delta > 0, delta ≤ rho ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z| < delta →
        (t, z) ∈ S.source ∧ (S (t, z) ∈ frontier U ↔ z = 0) := by
  intro S abZ
  have hGab := hmono (hI (left_mem_Icc.mpr hab.le)) (hI (right_mem_Icc.mpr hab.le)) hab
  have mJ := feS L G hf hI hGab.le r7 himage P
  let tail := gamma '' (Icc A B \ G.source)
  have htail : IsClosed tail := ((isCompact_Icc.diff G.open_source).image hg).isClosed
  let W := S.source ∩ S ⁻¹' (tail ∪ K)ᶜ
  have hW : IsOpen W := S.isOpen_inter_preimage (htail.union hK.isClosed).isOpen_compl
  let H := S.restrOpen W hW
  have h9g (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (t, (0 : ℝ)) ∈ H.source := by
    have hs := P.d6L L.symm G.open_target hf hGab htarget ht
    refine ⟨hs, hs, ?_⟩
    have hp : S (t, 0) ∈ gamma '' Icc a b := mJ.subset ⟨t, ht, rfl⟩
    obtain ⟨s, hsab, hst⟩ := hp
    rintro (⟨u, hu, hut⟩ | feZ)
    · exact hu.2 ((hinj hu.1 (hcell hsab) (hut.trans hst.symm)) ▸ hI hsab)
    · exact kO s hsab (hst ▸ feZ)
  obtain ⟨eta, jh, aa9⟩ := fe0 H h9g
  refine ⟨min rho eta, lt_min jD jh, min_le_left _ _, ?_⟩
  intro t ht z hz
  have hze : |z| < eta := hz.trans_le (min_le_right _ _)
  have hzr : |z| < rho := hz.trans_le (min_le_left _ _)
  have hq : (t, z) ∈ H.source := aa9 (show (t, z) ∈
    Icc (0 : ℝ) 1 ×ˢ Ioo (-eta) eta from ⟨ht, abs_lt.mp hze⟩)
  refine ⟨hq.1, ?_⟩
  constructor
  · intro hp
    rw [cW] at hp
    rcases hp with (⟨s, hs, hsz⟩ | hpE) | hpK
    · have hsG : s ∈ G.source := by
        by_contra hn
        exact hq.2.2 (Or.inl ⟨s, ⟨hs, hn⟩, hsz⟩)
      have hzero : (L (S (t, z))).2 = f (L (S (t, z))).1 := by
        rw [← hsz, r7 s hsG]
      change (L (P.aIh L.symm G.open_target hf (t, z))).2 =
        f (L (P.aIh L.symm G.open_target hf (t, z))).1 at hzero
      rw [P.eNA, L.apply_symm_apply, P.a33] at hzero
      exact add_eq_left.mp hzero
    · exact abZ t ht z hzr hpE
    · exact False.elim (hq.2.2 (Or.inr hpK))
  · rintro rfl
    rw [cW]
    exact Or.inl (Or.inl ((image_mono hcell) (mJ.subset ⟨t, ht, rfl⟩)))
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem uDQ
    (G : RiemannianMetric 2 d6) {K : Set d6}
    (hK : Qt K) {a b : ℝ} (hab : a < b) {q : ℝ → d6}
    (ow : G.og q (Ioo a b)) (hmap : MapsTo q (Ioo a b) K)
    (hc : ContinuousWithinAt q (Ici a) a)
    (hunit : ∀ t ∈ Ioo a b, G.cV (q t) (deriv q t) = 1)
    {v : d6} (hv : HasDerivWithinAt q v (Ioi a) a) :
    G.cV (q a) v = 1 := by
  obtain ⟨epsilon, hepsilon, eta, heq, jh⟩ :=
    jwZ G hK hab ow hmap hc
  have haJ : a ∈ Ioo (a - epsilon) b := ⟨by linarith, hab⟩
  have hd : Qp eta (deriv eta a) a :=
    (contMDiffAt_iff_contDiffAt.mp (jh.contMDiffAt haJ)).differentiableAt
      (by simp) |>.hasDerivAt
  have hdq : HasDerivWithinAt q (deriv eta a) (Ioi a) a := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      exact (heq ⟨ht.1.le, ht.2⟩).symm
    · exact (heq ⟨le_rfl, hab⟩).symm
  have biB : v = deriv eta a :=
    (hv.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
      (hdq.derivWithin (uniqueDiffWithinAt_Ioi a))
  obtain ⟨C, hC⟩ := jh.bxo (by linarith : a - epsilon < b)
  have hconstant (t : ℝ) (ht : t ∈ Ioo (a - epsilon) b) :
      G.cV (eta t) (deriv eta t) = C := by
    have hh := hC t ht
    change G.cV (eta t) (jV (n := 2) eta t) = C at hh
    rwa [a4e] at hh
  let c := (a + b) / 2
  have hcI : c ∈ Ioo a b := by dsimp only [c]; constructor <;> linarith
  have iJ : eta =ᶠ[𝓝 c] q := by
    filter_upwards [isOpen_Ioo.mem_nhds hcI] with t ht
    exact heq ⟨ht.1.le, ht.2⟩
  have lcy : (C : ℝ) = 1 := by
    rw [← hconstant c ⟨by linarith [hcI.1], hcI.2⟩,
      iJ.self_of_nhds, iJ.deriv_eq]
    exact hunit c hcI
  rw [biB, ← heq ⟨le_rfl, hab⟩]
  exact (hconstant a haJ).trans lcy
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal Manifold ContDiff Bundle
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oHt
    (G : RiemannianMetric 2 d6)
    {alpha : ℝ → d6} (ha : Qi ℝ ∞ alpha) {a b p : ℝ}
    (hinj : InjOn alpha (Icc a b)) (hp : p ∈ Ioo a b) (l7 : deriv alpha p ≠ 0)
    {W U V : Set d6} (hW : Qt W) (hpW : alpha p ∉ W)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = alpha '' Icc a b ∪ W) (hfV : frontier V = frontier U)
    (hK : Qt (closure U)) {gamma : ℝ → d6} {L u : ℝ}
    (hc : Qh gamma (Icc 0 L))
    (abP : MapsTo gamma (Icc 0 L) (closure U))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      G.edist (gamma s) (gamma t) ≤ ENNReal.ofReal |s - t|)
    (hmin : ∀ c ∈ Icc 0 L, ∀ d ∈ Icc 0 L, c ≤ d →
      ∀ tau : ℝ → d6, Qh tau (Icc 0 1) →
        tau 0 = gamma c → tau 1 = gamma d → MapsTo tau (Icc 0 1) (closure U) →
        ENNReal.ofReal (d - c) ≤ a7Q G tau 0 1)
    (hu : u ∈ Ioo 0 L) (hpoint : gamma u = alpha p)
    (ow : G.og gamma (Ioo u L)) :
    ∃ v : d6, HasDerivWithinAt gamma v (Ioi u) u ∧ v ≠ 0 ∧
      ∃ c : ℝ, c ≠ 0 ∧ v = c • deriv alpha p := by
  obtain ⟨v, hv⟩ := uM3 G hK hu.2 ow
    (fun t ht => abP ⟨hu.1.le.trans ht.1.le, ht.2.le⟩)
    (hc.continuousAt (Icc_mem_nhds hu.1 hu.2)).continuousWithinAt
  let t := (u + L) / 2
  have ht : t ∈ Ioo u L := ⟨by dsimp only [t]; linarith [hu.2],
    by dsimp only [t]; linarith [hu.2]⟩
  have hne : gamma u ≠ gamma t := by
    intro aap
    have ai4 := hmin u ⟨hu.1.le, hu.2.le⟩ t ⟨hu.1.le.trans ht.1.le, ht.2.le⟩
      ht.1.le (fun _ => gamma u) continuousOn_const rfl aap (fun _ _ => abP ⟨hu.1.le, hu.2.le⟩)
    have uj : a7Q G (fun _ => gamma u) 0 1 ≤ ENNReal.ofReal 0 := by
      apply gvD G le_rfl
      intro s _ t _
      simpa only [sub_self, abs_zero, zero_mul] using hlip u ⟨hu.1.le, hu.2.le⟩ u ⟨hu.1.le, hu.2.le⟩
    have atw := (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 0 from le_rfl)).mp
      (ai4.trans uj)
    linarith [ht.1]
  have aZy : v ≠ 0 := uM4 G hK hu.2
    ow (fun t ht => abP ⟨hu.1.le.trans ht.1.le, ht.2.le⟩)
    (hc.continuousAt (Icc_mem_nhds hu.1 hu.2)).continuousWithinAt ht hne hv
  obtain ⟨H, h0, hbase, hH, hHi, cW, kH⟩ :=
    uHV ha hinj hp l7 hW hpW hU hV hdisj hfU hfV
  have htarget : gamma u ∈ H.target := by rw [hpoint, ← hbase]; exact H.map_source h0
  have hDi : H.symm.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hHi.mdifferentiableOn (by simp), hH.mdifferentiableOn (by simp)⟩
  let J : d6 ≃L[ℝ] d6 := hDi.mfderiv htarget
  have hJ : Qx H.symm J.toContinuousLinearMap (gamma u) := by
    change HasFDerivAt H.symm (mfderiv (𝓡 2) (𝓡 2) H.symm (gamma u)) (gamma u)
    rw [mfderiv_eq_fderiv]
    exact ((contMDiffOn_iff_contDiffOn.mp hHi _ htarget).contDiffAt
      (H.open_target.mem_nhds htarget)).differentiableAt (by simp) |>.hasFDerivAt
  have apV : HasDerivWithinAt (fun r : ℝ => H.symm (gamma (u + r)))
      (J v) (Ioi 0) 0 := by
    have hcomp := hJ.comp_hasDerivWithinAt u hv
    have hh := hcomp.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add u).hasDerivWithinAt
      (show MapsTo (fun r : ℝ => u + r) (Ioi 0) (Ioi u) from fun r hr => by
        change u < u + r
        change 0 < r at hr
        linarith)
      (by simp)
    simpa only [Function.comp_def, one_smul, id_eq] using! hh
  let P : d6 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have d7l (ell : d6 →L[ℝ] ℝ)
      (wD : ∀ᶠ z in 𝓝 (0 : d6), H z ∈ closure U ↔ 0 ≤ ell z) :
      ell (J v) = 0 := by
    let C := (ConvexCone.positive ℝ ℝ).comap ell.toLinearMap
    have hC : IsClosed (C : Set d6) :=
      isClosed_le continuous_const ell.continuous
    have hC0 : (0 : d6) ∈ C := by change 0 ≤ ell 0; simp
    obtain ⟨hpos, hneg⟩ := uNc
      G hc abP hlip hmin H h0 hH hHi C hC hC0 wD hu
      (hpoint.trans hbase.symm) apV
    change 0 ≤ ell (J v) at hpos
    change 0 ≤ ell (-J v) at hneg
    rw [map_neg] at hneg
    linarith
  have hJv : (J v) 1 = 0 := by
    rcases kH with hpos | hneg
    · exact d7l P hpos
    · have hh := d7l (-P) (by
        filter_upwards [hneg] with z hz
        change H z ∈ closure U ↔ 0 ≤ -(z 1)
        exact hz.trans neg_nonneg.symm)
      exact neg_eq_zero.mp hh
  have uNd : Qx H.symm J.toContinuousLinearMap (alpha p) := hpoint ▸ hJ
  have hzero : H.symm (alpha p) = 0 := by rw [← hbase, H.left_inv h0]
  have oHy : alpha p ∈ H.target := hpoint ▸ htarget
  have halimit : Tendsto (fun s : ℝ => H.symm (alpha s)) (𝓝 p)
      (𝓝 (0 : d6)) := by
    have hcont := (H.continuousAt_symm oHy).comp ha.continuous.continuousAt
    simpa only [Function.comp_def, hzero] using! hcont.tendsto
  have lgr : ∀ᶠ s in 𝓝 p, alpha s ∈ H.target :=
    ha.continuous.continuousAt.preimage_mem_nhds (H.open_target.mem_nhds oHy)
  have uNe : (fun s : ℝ => (H.symm (alpha s)) 1) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [halimit.eventually cW, lgr, Ioo_mem_nhds hp.1 hp.2] with s hs ht hi
    apply hs.mp
    rw [H.right_inv ht, hfU]
    exact Or.inl ⟨s, Ioo_subset_Icc_self hi, rfl⟩
  have hda := uNd.comp_hasDerivAt p ((ha.differentiable (by simp) p).hasDerivAt)
  have aAt : Qp (fun s : ℝ => (H.symm (alpha s)) 1) (J (deriv alpha p) 1) p :=
    P.hasFDerivAt.comp_hasDerivAt p hda
  have hJa : J (deriv alpha p) 1 = 0 :=
    aAt.unique ((hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq uNe)
  have hJa0 : J (deriv alpha p) 0 ≠ 0 := by
    intro heq
    apply l7
    apply J.injective
    rw [map_zero]
    ext i
    fin_cases i
    · exact heq
    · exact hJa
  have oHz : v = ((J v) 0 / J (deriv alpha p) 0) • deriv alpha p := by
    apply J.injective
    rw [map_smul]
    ext i
    fin_cases i
    · change (J v) 0 = ((J v) 0 / J (deriv alpha p) 0) * J (deriv alpha p) 0
      field_simp
    · change (J v) 1 = ((J v) 0 / J (deriv alpha p) 0) * J (deriv alpha p) 1
      rw [hJv, hJa, mul_zero]
  refine ⟨v, hv, aZy, (J v) 0 / J (deriv alpha p) 0, ?_, oHz⟩
  intro hzero
  exact aZy (by simpa only [hzero, zero_smul] using oHz)
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Matrix
namespace PoincareMT
theorem uHP
    (N : ajz) (e : d6 → d6)
    (height : ℝ → ℝ) {l u : ℝ} (hlu : l < u)
    {X : Set ℝ} (hX : X ⊆ Ioo l u)
    {A τ : ℝ} (hA : 0 ≤ A) (hτ : 3 < τ)
    (acX : ∀ a ∈ X, InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ X, ∀ b ∈ X, a < b →
      (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
      aki N.metric 1 a b ≤
        A * aMs N.metric N.connection 1 a b) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc l u ∧
      (∫ x in E, aot N.metric 1 x) ≤
        (τ * A) * aMs N.metric N.connection 1 l u ∧
      InjOn e {z : d6 | z 0 ∈ X \ E ∧ z 1 ∈ Icc 0 (height (z 0))} := by
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 < p.2 ∧
    ∃ t ∈ Icc 0 (height p.1), ∃ s ∈ Icc 0 (height p.2), e !₂[p.1, t] = e !₂[p.2, s]}
  have hT (p : ℝ × ℝ) (hp : p ∈ T) :
      l ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ u :=
    ⟨(hX hp.1).1.le, hp.2.2.1, (hX hp.2.1).2.le⟩
  obtain ⟨E, hE, bai, hcover, hbound⟩ :=
    uAQ
      (bWE N (by norm_num : (1 : ℝ) ≠ 0)).continuous
      (b5B N (by norm_num : (1 : ℝ) ≠ 0))
      (dQa N (by norm_num : (1 : ℝ) ≠ 0))
      (fun _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      hlu hA hτ T hT (fun p hp => hfocus p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2)
  refine ⟨E, hE, bai, hbound, ?_⟩
  have azW (z : d6) : !₂[z 0, z 1] = z := by
    ext i
    fin_cases i <;> rfl
  intro x hx y hy hxy
  have heq : x 0 = y 0 := by
    rcases lt_trichotomy (x 0) (y 0) with hlt | heq | hlt
    · have hpair : (x 0, y 0) ∈ T :=
        ⟨hx.1.1, hy.1.1, hlt, x 1, hx.2, y 1, hy.2, by simpa only [azW] using hxy⟩
      exact False.elim (hx.1.2 (hcover _ hpair ⟨le_rfl, hlt.le⟩))
    · exact heq
    · have hpair : (y 0, x 0) ∈ T :=
        ⟨hy.1.1, hx.1.1, hlt, y 1, hy.2, x 1, hx.2, by simpa only [azW] using hxy.symm⟩
      exact False.elim (hy.1.2 (hcover _ hpair ⟨le_rfl, hlt.le⟩))
  have ldD : !₂[x 0, y 1] = y := by rw [heq, azW]
  have ht : x 1 = y 1 := acX (x 0) hx.1.1 hx.2
    (by simpa only [heq] using hy.2) (by simpa only [azW, ldD] using hxy)
  ext i
  fin_cases i
  · exact heq
  · exact ht
theorem uHM
    (N : ajz) (e : d6 → d6)
    (height : ℝ → ℝ) {l u : ℝ} (hlu : l < u)
    {X : Set ℝ} (hX : X ⊆ Ioo l u)
    {rho kappa : ℝ} (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4)
    (acX : ∀ a ∈ X, InjOn (fun t => e !₂[a, t]) (Icc 0 (height a)))
    (hfocus : ∀ a ∈ X, ∀ b ∈ X, a < b →
      (∃ t ∈ Icc 0 (height a), ∃ s ∈ Icc 0 (height b), e !₂[a, t] = e !₂[b, s]) →
      Real.cos (kappa * rho) * aki N.metric 1 a b ≤
        (Real.sin (kappa * rho) / kappa) *
          aMs N.metric N.connection 1 a b) :
    ∃ E : Set ℝ, Qv E ∧ E ⊆ Icc l u ∧
      (∫ x in E, aot N.metric 1 x) ≤
        8 * rho * aMs N.metric N.connection 1 l u ∧
      InjOn e {z : d6 | z 0 ∈ X \ E ∧ z 1 ∈ Icc 0 (height (z 0))} := by
  obtain ⟨E, hE, bai, hbound, hinj⟩ :=
    uHP N e height hlu hX
      (A := 2 * rho) (τ := 4) (by positivity) (by norm_num) acX
      (fun a ha b hb hab nZ =>
        h9z jD aaS hangle
          (c0d N 1 a b hab.le)
          (h9A N 1 a b hab.le)
          (hfocus a ha b hb hab nZ))
  refine ⟨E, hE, bai, ?_, hinj⟩
  simpa only [show (4 : ℝ) * (2 * rho) = 8 * rho by ring] using hbound
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped intervalIntegral
namespace PoincareMT
theorem uHy (N : ajz) (a b : ℝ) :
    aki N.metric 1 a b +
      aki N.metric 1 b (a + acA) =
        aki N.metric 1 0 acA := by
  have hs := (bWE N one_ne_zero).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hs.intervalIntegrable a b) (hs.intervalIntegrable b (a + acA))
  have p8 := (ldC N 1).intervalIntegral_add_eq a 0
  simpa only [aki, zero_add] using hadd.trans p8
theorem uHz
    (N : ajz) {a b rho kappa M : ℝ}
    (hab : a < b) (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4) (cQ : 2 * rho * M < 1)
    (kq : ∀ p ∈ Icc a b, aD1 N.metric N.connection 1 p ≤ M)
    (hfocus : Real.cos (kappa * rho) * aki N.metric 1 a b ≤
      (Real.sin (kappa * rho) / kappa) *
        aMs N.metric N.connection 1 a b) : False := by
  have hlen := uHA N one_ne_zero hab
  have hs := (bWE N one_ne_zero).continuous
  have ht := dQa N one_ne_zero
  have aqn : aMs N.metric N.connection 1 a b ≤
      M * aki N.metric 1 a b := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hab.le (ht.intervalIntegrable a b)
      ((continuous_const.mul hs).intervalIntegrable a b)
      (fun p hp => mul_le_mul_of_nonneg_right (kq p hp)
        (ld3 N 1 p))
    simpa only [aMs, aki,
      Pi.mul_apply, intervalIntegral.integral_const_mul] using h
  have hbound := h9z jD aaS
    hangle hlen.le (h9A N 1 a b hab.le) hfocus
  have j4 := mul_le_mul_of_nonneg_left aqn (by positivity : 0 ≤ 2 * rho)
  have hstrict := mul_lt_mul_of_pos_right cQ hlen
  nlinarith only [hbound, j4, hstrict]
theorem uHB
    (N : ajz) {a b q rho kappa M : ℝ}
    (hab : a < b) (jD : 0 < rho) (aaS : 0 < kappa)
    (hangle : kappa * rho ≤ Real.pi / 4) (cQ : 2 * rho * M < 1)
    (kq : ∀ p ∈ Icc a b, aD1 N.metric N.connection 1 p ≤ M)
    (o8 : aki N.metric 1 a b <
      aki N.metric 1 0 acA - 2 * q)
    (hfocus :
      (aki N.metric 1 a b ≤ 2 * q ∧
        Real.cos (kappa * rho) * aki N.metric 1 a b ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 a b) ∨
      (aki N.metric 1 b (a + acA) ≤ 2 * q ∧
        Real.cos (kappa * rho) * aki N.metric 1 b (a + acA) ≤
          (Real.sin (kappa * rho) / kappa) *
            aMs N.metric N.connection 1 b (a + acA))) :
    False := by
  rcases hfocus with hfocus | hfocus
  · exact uHz N hab jD aaS hangle cQ
      kq hfocus.2
  · have hsum := uHy N a b
    linarith only [o8, hsum, hfocus.1]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
open aOe ah8
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem oH1
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0) (a : ℝ) :
    N.metric.inner (r9 radius a)
      (bFq N.metric radius a)
      (bFq N.metric radius a) = 1 := by
  have hs := b5B N aao a
  have hsq : aot N.metric radius a ^ 2 =
      N.metric.inner (r9 radius a)
        (jV (n := 2) (r9 radius) a)
        (jV (n := 2) (r9 radius) a) :=
    Real.sq_sqrt (Real.sqrt_pos.mp hs).le
  simp only [bFq, map_smul, smul_apply, smul_eq_mul, ← hsq]
  field_simp
theorem uOy
    (N : ajz) {radius : ℝ} (aao : radius ≠ 0) (a : ℝ)
    {normal : d6}
    (hunit : N.metric.inner (r9 radius a) normal normal = 1)
    (horth : N.metric.inner (r9 radius a) normal
      (jV (n := 2) (r9 radius) a) = 0)
    {q : ℝ → d6} {I : Set ℝ} {b : ℝ} (hb : 0 < b)
    (hI : IsOpen I) (hq : Qm 𝓘(ℝ, ℝ) (𝓡 2) ∞ q I)
    (hsub : Icc (0 : ℝ) b ⊆ I) (ow : N.metric.og q I)
    (ajO : q 0 = r9 radius a)
    (lgK : Qp q normal 0) :
    ∃ P : ℝ → d6 →L[ℝ] d6,
      P 0 !₂[1, 0] = normal ∧
      P 0 !₂[0, 1] = bFq N.metric radius a ∧
      (∀ t ∈ Icc (0 : ℝ) b, (P t).IsInvertible) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ u,
        Qq ℝ ∞ (af5 q (q t) (fun s => P s u)) t ∧
        afs N.metric q (fun s => P s u) 1 t = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) b, ∀ u v,
        N.metric.inner (q t) (P t u) (P t v) = inner ℝ u v) ∧
      ∀ t ∈ Icc (0 : ℝ) b, P t !₂[1, 0] = jV (n := 2) q t := by
  let T : d6 := bFq N.metric radius a
  let L : d6 →L[ℝ] d6 :=
    (EuclideanSpace.proj 0).smulRight normal + (EuclideanSpace.proj 1).smulRight T
  have gwd := oH1 N aao a
  change N.metric.inner (r9 radius a) T T = 1 at gwd
  have hNT : N.metric.inner (r9 radius a) normal T = 0 := by
    change N.metric.inner (r9 radius a) normal
      ((aot N.metric radius a)⁻¹ •
        jV (n := 2) (r9 radius) a) = 0
    rw [map_smul, smul_eq_mul, horth, mul_zero]
  have hTN : N.metric.inner (r9 radius a) T normal = 0 := by
    rw [N.metric.symm]
    exact hNT
  have hL (u v : d6) :
      N.metric.inner (q 0) (L u) (L v) = inner ℝ u v := by
    rw [ajO]
    change N.metric.inner (r9 radius a)
      (u 0 • normal + u 1 • T) (v 0 • normal + v 1 • T) = inner ℝ u v
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hunit, gwd, hNT, hTN, mul_zero, mul_one, zero_add, add_zero,
      PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
    ring
  have hL0 : L !₂[1, 0] = normal := by
    change (1 : ℝ) • normal + (0 : ℝ) • T = normal
    simp
  have hL1 : L !₂[0, 1] = T := by
    change (0 : ℝ) • normal + (1 : ℝ) • T = T
    simp
  obtain ⟨P, hP0, hPi, hP, hpair⟩ :=
    N.metric.obB hb hI hq hsub L hL
  refine ⟨P, hP0 ▸ hL0, hP0 ▸ hL1, hPi, hP, hpair, ?_⟩
  intro t ht
  apply N.metric.jnJ hb hI ow hq hsub hPi hP !₂[1, 0] _ ht
  change P 0 !₂[1, 0] = jV (n := 2) q 0
  rw [hP0, hL0, a4e, lgK.deriv]
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set MeasureTheory
open scoped Topology Manifold ContDiff intervalIntegral
open PoincareMT.Topology.Surface
namespace PoincareMT
private theorem uJP
    {gamma eta : ℝ → d6} {a b : ℝ}
    (iak : Qh gamma (Icc a b))
    (dQe : InjOn gamma (Icc a b))
    (leA : Qh eta (Icc (0 : ℝ) 1))
    (uJQ : InjOn eta (Icc (0 : ℝ) 1))
    (himage : eta '' Icc (0 : ℝ) 1 = gamma '' Icc a b) :
    ({eta 0, eta 1} : Set d6) = {gamma a, gamma b} := by
  let phi : ℝ → ℝ := fun t => Function.invFunOn gamma (Icc a b) (eta t)
  have hpre (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ∃ s ∈ Icc a b, gamma s = eta t := by
    have le4 : eta t ∈ gamma '' Icc a b := by
      rw [← himage]
      exact mem_image_of_mem eta ht
    obtain ⟨s, hs, hst⟩ := le4
    exact ⟨s, hs, hst⟩
  have hmap : MapsTo phi (Icc (0 : ℝ) 1) (Icc a b) :=
    fun t ht => Function.invFunOn_mem (hpre t ht)
  have heq : EqOn eta (gamma ∘ phi) (Icc (0 : ℝ) 1) :=
    fun t ht => (Function.invFunOn_eq (hpre t ht)).symm
  let H : Icc a b ≃ₜ gamma '' Icc a b :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn gamma (Icc a b) dQe)
      (iak.domRestrict.subtype_mk _)
  let d7b : Icc (0 : ℝ) 1 → gamma '' Icc a b :=
    fun t => ⟨eta t, by rw [← himage]; exact mem_image_of_mem eta t.property⟩
  have leB : Qg d7b := leA.domRestrict.subtype_mk _
  have leC (t : Icc (0 : ℝ) 1) : phi t = (H.symm (d7b t)).val := by
    apply dQe (hmap t.property) (H.symm (d7b t)).property
    have hH := congrArg Subtype.val (H.apply_symm_apply (d7b t))
    exact (heq t.property).symm.trans hH.symm
  have le5 : Qh phi (Icc (0 : ℝ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hfun : (Icc (0 : ℝ) 1).domRestrict phi =
        fun t => (H.symm (d7b t)).val := funext leC
    rw [hfun]
    exact continuous_subtype_val.comp (H.symm.continuous.comp leB)
  have d7e : InjOn phi (Icc (0 : ℝ) 1) := by
    intro s hs t ht hst
    apply uJQ hs ht
    exact (heq hs).trans ((congrArg gamma hst).trans (heq ht).symm)
  have uJR : SurjOn phi (Icc (0 : ℝ) 1) (Icc a b) := by
    intro s hs
    have le6 : gamma s ∈ eta '' Icc (0 : ℝ) 1 := by
      rw [himage]
      exact mem_image_of_mem gamma hs
    obtain ⟨t, ht, hts⟩ := le6
    refine ⟨t, ht, ?_⟩
    apply dQe (hmap ht) hs
    exact (heq ht).symm.trans hts
  have oGd : phi '' Icc (0 : ℝ) 1 = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact hmap ht
    · exact uJR
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have oGe : eta 0 = gamma (phi 0) := heq hzero
  have ial : eta 1 = gamma (phi 1) := heq hone
  rcases le5.strictMonoOn_of_injOn_Icc' zero_le_one d7e with hmono | hanti
  · have ahM : Icc (phi 0) (phi 1) = Icc a b :=
      (le5.image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn).symm.trans oGd
    have rP := (Icc_eq_Icc_iff
      (hmono.monotoneOn hzero hone zero_le_one)).mp ahM
    rw [oGe, ial, rP.1, rP.2]
  · have ahM : Icc (phi 1) (phi 0) = Icc a b :=
      (le5.image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn).symm.trans oGd
    have rP := (Icc_eq_Icc_iff
      (hanti.antitoneOn hzero hone zero_le_one)).mp ahM
    rw [oGe, ial, rP.2, rP.1, pair_comm]
private theorem uJS
    {A : Type*} (N : ajz) (T : Finset A)
    {lo hi : A → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hbounds : ∀ p ∈ T, a ≤ lo p ∧ lo p ≤ hi p ∧ hi p ≤ b)
    (hdisj : (T : Set A).PairwiseDisjoint (fun p => Ioo (lo p) (hi p))) :
    (∑ p ∈ T, aMs
      N.metric N.connection 1 (lo p) (hi p)) ≤
        aMs N.metric N.connection 1 a b := by
  classical
  let density : ℝ → ℝ := fun s =>
    aD1 N.metric N.connection 1 s *
      aot N.metric 1 s
  have hdensity : Qg density :=
    dQa N (by norm_num : (1 : ℝ) ≠ 0)
  have hint : IntegrableOn density (Ioc a b) :=
    hdensity.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub (p : A) (hp : p ∈ T) : Ioc (lo p) (hi p) ⊆ Ioc a b := by
    intro s hs
    exact ⟨(hbounds p hp).1.trans_lt hs.1, hs.2.trans (hbounds p hp).2.2⟩
  have hdisj' : (T : Set A).PairwiseDisjoint (fun p => Ioc (lo p) (hi p)) := by
    intro p hp q hq hpq
    exact Ioc_disjoint_Ioc.mpr (Ioo_disjoint_Ioo.mp (hdisj hp hq hpq))
  have hunion : (⋃ p ∈ T, Ioc (lo p) (hi p)) ⊆ Ioc a b := by
    intro s hs
    obtain ⟨p, hs⟩ := mem_iUnion.mp hs
    obtain ⟨hp, hs⟩ := mem_iUnion.mp hs
    exact hsub p hp hs
  have hsum := integral_biUnion_finset T
    (fun _ _ => measurableSet_Ioc) hdisj'
    (fun p hp => hint.mono_set (hsub p hp))
  have hmono : (∫ s in ⋃ p ∈ T, Ioc (lo p) (hi p), density s) ≤
      ∫ s in Ioc a b, density s := by
    apply setIntegral_mono_set hint
    · exact Filter.Eventually.of_forall (fun s =>
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · exact Filter.Eventually.of_forall (fun s hs => hunion hs)
  rw [hsum] at hmono
  change (∑ p ∈ T, aMs
    N.metric N.connection 1 (lo p) (hi p)) ≤ _
  calc
    _ = ∑ p ∈ T, ∫ s in Ioc (lo p) (hi p), density s := by
      apply Finset.sum_congr rfl
      intro p hp
      exact intervalIntegral.integral_of_le (hbounds p hp).2.1
    _ ≤ ∫ s in Ioc a b, density s := hmono
    _ = aMs N.metric N.connection 1 a b := by
      exact (intervalIntegral.integral_of_le hab).symm
theorem uJT
    {I : Type*} (N : ajz)
    (face : I → auq d6)
    (F : I → Qr d6 d6)
    (basis : I → AffineBasis (Fin 3) ℝ d6)
    (hsource : ∀ i, convexHull ℝ (range (basis i)) ⊆ (F i).source)
    (fq : ∀ i k, ((face i).boundary k).map = F i ∘
      adz (basis i (k.succAbove 0)) (basis i (k.succAbove 1)))
    (hinj : ∀ i k, InjOn ((face i).boundary k).map (Icc (0 : ℝ) 1))
    (hinter : ∀ i j, i ≠ j →
      (∃ k l : Fin 3, (face i).carrier ∩ (face j).carrier =
          ((face i).boundary k).map '' Icc (0 : ℝ) 1 ∧
        ((face i).boundary k).map '' Icc (0 : ℝ) 1 =
          ((face j).boundary l).map '' Icc (0 : ℝ) 1) ∨
      ∃ w : Fin 3, (face i).carrier ∩ (face j).carrier ⊆ {F i (basis i w)})
    {a b : ℝ} (hab : a ≤ b) (gamma : ℝ → d6)
    (iak : Qh gamma (Icc a b))
    (dQe : InjOn gamma (Icc a b))
    (T : Finset (I × Fin 3)) (lo hi : I × Fin 3 → ℝ)
    (hbounds : ∀ p ∈ T, a ≤ lo p ∧ lo p < hi p ∧ hi p ≤ b)
    (dak : ∀ p ∈ T, ∀ q : I × Fin 3,
      au9 face q.1 q.2 = au9 face p.1 p.2 → q = p)
    (himage : ∀ p ∈ T, ((face p.1).boundary p.2).map '' Icc (0 : ℝ) 1 =
      gamma '' Icc (lo p) (hi p)) :
    (T : Set (I × Fin 3)).PairwiseDisjoint (fun p => Ioo (lo p) (hi p)) ∧
      (∑ p ∈ T, aMs
        N.metric N.connection 1 (lo p) (hi p)) ≤
          aMs N.metric N.connection 1 a b := by
  classical
  let side : I × Fin 3 → ℝ → d6 :=
    fun p => ((face p.1).boundary p.2).map
  have rP (p : I × Fin 3) (hp : p ∈ T) :
      ({side p 0, side p 1} : Set d6) =
        {gamma (lo p), gamma (hi p)} := by
    have hsub : Icc (lo p) (hi p) ⊆ Icc a b :=
      Icc_subset_Icc (hbounds p hp).1 (hbounds p hp).2.2
    exact uJP
      (iak.mono hsub) (dQe.mono hsub)
      ((face p.1).boundary p.2).smooth.continuousOn (hinj p.1 p.2)
      (himage p hp)
  have hpair : (T : Set (I × Fin 3)).PairwiseDisjoint
      (fun p => Ioo (lo p) (hi p)) := by
    intro p hp q hq hpq
    apply disjoint_left.mpr
    intro x hxp hxq
    have jxG : Icc (lo p) (hi p) ⊆ Icc a b :=
      Icc_subset_Icc (hbounds p hp).1 (hbounds p hp).2.2
    have hne : side p '' Icc (0 : ℝ) 1 ≠ side q '' Icc (0 : ℝ) 1 := by
      intro heq
      have u6 := (dkW face p.1 q.1 p.2 q.2).mpr heq
      exact hpq (dak p hp q u6.symm).symm
    have agh : gamma x ∈
        side p '' Icc (0 : ℝ) 1 ∩ side q '' Icc (0 : ℝ) 1 := by
      constructor
      · rw [himage p hp]
        exact mem_image_of_mem gamma (Ioo_subset_Icc_self hxp)
      · rw [himage q hq]
        exact mem_image_of_mem gamma (Ioo_subset_Icc_self hxq)
    have arW := Euler.iaj face F basis hsource fq hinj hinter
      p.1 q.1 p.2 q.2 hne agh
    change gamma x ∈ ({side p 0, side p 1} : Set d6) at arW
    rw [rP p hp] at arW
    rcases Set.mem_insert_iff.mp arW with a1i | bn4
    · have heq := dQe (jxG (Ioo_subset_Icc_self hxp))
        (jxG (left_mem_Icc.mpr (hbounds p hp).2.1.le)) a1i
      exact hxp.1.ne' heq
    · have heq := dQe (jxG (Ioo_subset_Icc_self hxp))
        (jxG (right_mem_Icc.mpr (hbounds p hp).2.1.le))
        (mem_singleton_iff.mp bn4)
      exact hxp.2.ne heq
  refine ⟨hpair, ?_⟩
  exact uJS N T hab
    (fun p hp => ⟨(hbounds p hp).1, (hbounds p hp).2.1.le, (hbounds p hp).2.2⟩) hpair
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem lgg
    {gamma : ℝ → d6} (hg : Qi ℝ ∞ gamma) {T p : ℝ}
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hp : p ∈ Ioo (0 : ℝ) T)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    {K : Set d6} (hK : IsClosed K)
    (bSL : closure (interior K) = K) (hKsub : K ⊆ closure U)
    (hpK : gamma p ∈ K) {N : Set d6} (hN : N ∈ 𝓝 (gamma p))
    (aHS : N ∩ frontier K ⊆ gamma '' Icc 0 T) :
    ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ K := by
  obtain ⟨e, O, he, gvL, ae1B, hO, hpO, oIL⟩ :=
    uOU hg j6 hinj l7 hp
  have erN := caC hU hV hdisj (hfU.trans hfV.symm)
  have d7a := caC hV hU hdisj.symm (hfV.trans hfU.symm)
  have aG1 : interior (e.map '' Icc (0 : ℝ) 1) = ∅ := by
    apply subset_empty_iff.mp
    rw [← interior_frontier (isClosed_closure : IsClosed (closure U))]
    apply interior_mono
    rwa [erN.2, hfU]
  have hdisjoint : Disjoint (interior K) (interior (closure V)) := by
    rw [d7a.1]
    apply hdisj.mono_left
    rw [← erN.1]
    exact interior_mono hKsub
  have hpV : gamma p ∈ closure V := by
    apply frontier_subset_closure
    rw [hfV]
    exact ⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩
  have bV1 : N ∩ O ∈ 𝓝 (e.map (1 / 2)) := by
    rw [he]
    exact inter_mem hN (hO.mem_nhds hpO)
  have h9U : gamma p ∈ interior (K ∪ closure V) := by
    rw [← he]
    apply e.gvM (0 : d6)
      gvL (by intro z _; simp) aG1 hK isClosed_closure bSL
      (by rw [d7a.1]) hdisjoint (by norm_num)
      (he ▸ hpK) (he ▸ hpV) bV1
    · intro z hz
      exact oIL ⟨hz.1.2, aHS ⟨hz.1.1, hz.2⟩⟩
    · intro z hz
      apply oIL
      refine ⟨hz.1.2, ?_⟩
      simpa only [d7a.2, hfV] using hz.2
  refine ⟨interior (K ∪ closure V), isOpen_interior, h9U, ?_⟩
  intro z hz
  apply hK.closure_subset
  apply mem_closure_iff.mpr
  intro O hO hzO
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp hz.2
    (O ∩ interior (K ∪ closure V)) (hO.inter isOpen_interior) ⟨hzO, hz.1⟩
  refine ⟨y, hy.1, ?_⟩
  rcases interior_subset hy.2 with hyK | hyV
  · exact hyK
  · exact False.elim (disjoint_left.mp (hdisj.closure_right hU) hyU hyV)
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem h9c
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {X : Set ℝ} (hX : IsOpen X) (hf : ContDiffOn ℝ ∞ f X)
    {a b ua wa ub wb : ℝ} (hab : a < b) (hI : Icc a b ⊆ X)
    (P : aF9 f a b ua wa ub wb)
    {delta : ℝ} (hdelta : 0 < delta) :
    let C := (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
    ∃ epsilon > 0, ∀ ra ∈ Ioo (0 : ℝ) epsilon, ∀ rb ∈ Ioo (0 : ℝ) epsilon,
      ∃ B : ajc C f a b ua wa ub wb ra rb,
        B.cuts.left = P.left ∧ B.cuts.right = P.right ∧
        (∀ q, B.coordinates q = P.aIh L hX hf (m8 q)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, B.height t < delta) ∧
        B.carrier = P.aIh L hX hf ''
          {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ q.2 ∧ q.2 ≤ B.height q.1} ∧
        B.akV = segment ℝ (L (a, f a)) (L (a, f a) + ra • L (ua, wa)) ∧
        B.ajW = segment ℝ (L (b, f b)) (L (b, f b) + rb • L (ub, wb)) := by
  let C := (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
  have hC : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C C.source :=
    contMDiffOn_iff_contDiffOn.mpr (m8.trans L).contDiff.contDiffOn
  have hCi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ C.symm C.target :=
    contMDiffOn_iff_contDiffOn.mpr (m8.trans L).symm.contDiff.contDiffOn
  let radius := min P.radius delta
  have aao : 0 < radius := lt_min P.radius_pos hdelta
  have hrP : radius ≤ P.radius := min_le_left _ _
  let Q : aF9 f a b ua wa ub wb := {
    left := P.left
    right := P.right
    radius := radius
    radius_pos := aao
    ffe := fun _ hz => P.ffe ⟨by linarith [hz.1], hz.2.trans_le hrP⟩
    separated := fun z hz => P.separated z ⟨by linarith [hz.1], hz.2.trans_le hrP⟩ }
  obtain ⟨epsilon, hepsilon, uGk⟩ := oE4 Q hab hX hf hI
  refine ⟨epsilon, hepsilon, ?_⟩
  intro ra hra rb hrb
  obtain ⟨I⟩ := uGk ra hra rb hrb
  let B := oE5 C hC hCi hX hf hI Q hra.1 hrb.1 I
    (by intro x hx z hz hzr; exact mem_univ _) (0 : d6)
    (by intro x hx; simp)
  have aM4 (q : d6) :
      B.coordinates q = P.aIh L hX hf (m8 q) := by
    change C (m8.symm (Q.coordinates hX hf (m8 q))) = _
    change L (m8
      (m8.symm (Q.coordinates hX hf (m8 q)))) = _
    rw [m8.apply_symm_apply, P.eNA,
      Q.a33, P.a33]
  refine ⟨B, rfl, rfl, aM4, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [← B.dkT] at ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    rw [B.ce4 hi]
    exact ((B.interface.aKJ B.acq B.ajT i).c8z
      hi).2.trans_le (min_le_right P.radius delta)
  · rw [B.bOw, B.a7A]
    ext p
    constructor
    · rintro ⟨q, hq, heq⟩
      exact ⟨m8 q, hq, (aM4 q).symm.trans heq⟩
    · rintro ⟨q, hq, heq⟩
      refine ⟨m8.symm q, ?_, ?_⟩
      · simpa only [mem_ofPred_eq, m8.apply_symm_apply] using hq
      · rw [aM4, m8.apply_symm_apply]
        exact heq
  · change (fun q : ℝ × ℝ => L (m8 (m8.symm q))) ''
        segment ℝ (a, f a) (a + ra * ua, f a + ra * wa) = _
    simp only [m8.apply_symm_apply]
    change L.toLinearMap.toAffineMap '' segment ℝ (a, f a)
      (a + ra * ua, f a + ra * wa) = _
    rw [image_segment ℝ L.toLinearMap.toAffineMap]
    congr 1
    rw [← map_smul, ← map_add]
    rfl
  · change (fun q : ℝ × ℝ => L (m8 (m8.symm q))) ''
        segment ℝ (b, f b) (b + rb * ub, f b + rb * wb) = _
    simp only [m8.apply_symm_apply]
    change L.toLinearMap.toAffineMap '' segment ℝ (b, f b)
      (b + rb * ub, f b + rb * wb) = _
    rw [image_segment ℝ L.toLinearMap.toAffineMap]
    congr 1
    rw [← map_smul, ← map_add]
    rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem uBs
    (g : RiemannianMetric n M) {f F : aW → M} {S : Set aW}
    (hS : Qt S)
    (hfinite : ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≠ (⊤ : ENNReal))
    (hF : ∀ x ∈ S, Qn (𝓡 2) (𝓡 n) 1 F x)
    (hEq : EqOn f F S) :
    ∃ K : ℝ≥0, ∀ x ∈ S, ∀ y ∈ S,
      g.edist (f x) (f y) ≤
        (K : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖ := by
  let : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qy (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : IsRiemannianManifold (𝓡 n) M := ⟨fun _ _ => rfl⟩
  have hloc : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨K, U, hU, hK⟩ :=
      uBt g (hF x hx) hEq
    refine ⟨K, U ∩ S,
      inter_mem (nhdsWithin_le_nhds hU) self_mem_nhdsWithin, ?_⟩
    intro y hy z hz
    change g.edist (f y) (f z) ≤ (K : ℝ≥0∞) * edist y z
    simpa only [edist_dist, dist_eq_norm] using hK y hy z hz
  obtain ⟨K, hK⟩ := q6.fDH
    hS hloc hfinite
  refine ⟨K, ?_⟩
  intro x hx y hy
  have h := hK hx hy
  change g.edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y at h
  simpa only [edist_dist, dist_eq_norm] using h
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M]
theorem uA3 (x : aW) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 0) x
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
  rw [mfderiv_eq_fderiv]
  have hderiv : fderiv ℝ (fun y : aW => y 0) x =
      (EuclideanSpace.proj 0 : aW →L[ℝ] ℝ) :=
    (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).fderiv
  rw [hderiv]
  change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0
  simp [EuclideanSpace.basisFun_apply]
theorem uA4 (x : aW) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 1) x
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 1 := by
  rw [mfderiv_eq_fderiv]
  have hderiv : fderiv ℝ (fun y : aW => y 1) x =
      (EuclideanSpace.proj 1 : aW →L[ℝ] ℝ) :=
    (show aW →L[ℝ] ℝ from EuclideanSpace.proj 1).fderiv
  rw [hderiv]
  change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 1 = 1
  simp [EuclideanSpace.basisFun_apply]
omit [T2Space M] in
theorem uA5
    {g : RiemannianMetric 3 M} {D : aO g}
    {N : ℕ} (polygon : aO2 g D N)
    {gamma : ℝ → M} {U : Set (M × M)} {H : ℝ × (M × M) → M}
    (hU : IsOpen U)
    (hH : Qm
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) ∞ H
      (Ioo (-1 : ℝ) 2 ×ˢ U))
    (kN : Qm 𝓘(ℝ, ℝ) (𝓡 3) 1 gamma Set.univ)
    (hpair : ∀ j : Fin N, ∀ p ∈ baj j,
      (gamma (p 0), (polygon.side j).map
        (p 0 - acv N j)) ∈ U)
    (j : Fin N) {x : aW} (hx : x ∈ baj j)
    {r : ℝ}
    (hpq : g.edist (gamma (x 0)) ((polygon.side j).map
      (x 0 - acv N j)) < ENNReal.ofReal r)
    (ad5 : g.edist (gamma (x 0)) ((polygon.side j).map
      (x 0 - acv N j)) < ENNReal.ofReal r →
      H (0, gamma (x 0), (polygon.side j).map (x 0 - acv N j)) =
          gamma (x 0) ∧
        H (1, gamma (x 0), (polygon.side j).map (x 0 - acv N j)) =
          (polygon.side j).map (x 0 - acv N j) ∧
        g.og
          (fun t => H (t, gamma (x 0),
            (polygon.side j).map (x 0 - acv N j)))
          (Ioo (-1 : ℝ) 2) ∧
        (∀ t ∈ Ioo (-1 : ℝ) 2,
          g.cV
            (H (t, gamma (x 0), (polygon.side j).map
              (x 0 - acv N j)))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
              (fun s => H (s, gamma (x 0),
                (polygon.side j).map (x 0 - acv N j))) t 1) =
              (g.edist (gamma (x 0))
                ((polygon.side j).map (x 0 - acv N j))).toReal) ∧
        g.pathELength
            (fun t => H (t, gamma (x 0),
              (polygon.side j).map (x 0 - acv N j))) 0 1 =
          g.edist (gamma (x 0)) ((polygon.side j).map
            (x 0 - acv N j))) :
    g.cV
      (H (x 1, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j)))
      (mfderiv (𝓡 2) (𝓡 3)
        (fun p : aW => H (p 1, gamma (p 0),
          (polygon.side j).map (p 0 - acv N j))) x
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)) =
      (g.edist (gamma (x 0)) ((polygon.side j).map
        (x 0 - acv N j))).toReal := by
  change acv N j ≤ x 0 ∧
    x 0 ≤ acv N j + agY N ∧
      0 ≤ x 1 ∧ x 1 ≤ 1 at hx
  have htime : x 1 ∈ Ioo (-1 : ℝ) 2 := by
    constructor <;> linarith [hx.2.2.1, hx.2.2.2]
  have hleft : x 0 - acv N j ∈ (polygon.side j).domain := by
    apply (polygon.side j).adn
    constructor <;> linarith [hx.1, hx.2.1]
  have lbL : (gamma (x 0), (polygon.side j).map
      (x 0 - acv N j)) ∈ U := hpair j x ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  have hp0 : Qj (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hp1 : Qj (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 1) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 1).contDiff
      (n := ∞) |>.of_le (m := 1) (by norm_num) |>.contMDiff.contMDiffAt
      |>.mdifferentiableAt (by simp)
  let phi : aW → ℝ := fun p => p 0 - acv N j
  have jw : Qj (𝓡 2) 𝓘(ℝ, ℝ) phi x := by
    have h8M : Qn (𝓡 2) 𝓘(ℝ, ℝ) ∞
        (fun p : aW => p 0) x := by
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) 0).contDiff
        (n := ∞) |>.contMDiff.contMDiffAt
    have hc := h8M.add (contMDiffAt_const (x := x)
      (c := -(acv N j)))
    have hc1 := hc.of_le (m := 1) (by norm_num)
    have cs3 : Qn (𝓡 2) 𝓘(ℝ, ℝ) 1
        (fun p : aW => p 0 + -(acv N j)) x := by
      convert hc1 using 1
      rfl
    simpa only [phi, sub_eq_add_neg] using cs3.mdifferentiableAt (by simp)
  have dmM : Qj 𝓘(ℝ, ℝ) (𝓡 3) gamma (x 0) :=
    (kN.contMDiffAt (isOpen_univ.mem_nhds (mem_univ _))).mdifferentiableAt
      (by simp)
  have d6J : Qj 𝓘(ℝ, ℝ) (𝓡 3)
      (polygon.side j).map (x 0 - acv N j) :=
    (polygon.side j).smooth.contMDiffAt
      ((polygon.side j).aHN.mem_nhds hleft) |>.mdifferentiableAt
      (by simp)
  let input : aW → ℝ × (M × M) := fun p =>
    (p 1, (gamma (p 0), (polygon.side j).map (phi p)))
  have anc : Qj (𝓡 2)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) input x := by
    exact hp1.prodMk ((dmM.comp x hp0).prodMk
      (d6J.comp x jw))
  have hpoint : (x 1, (gamma (x 0), (polygon.side j).map
      (x 0 - acv N j))) ∈ Ioo (-1 : ℝ) 2 ×ˢ U :=
    ⟨htime, lbL⟩
  have cHA : Qj
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
      (x 1, (gamma (x 0), (polygon.side j).map
        (x 0 - acv N j))) :=
    (hH.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds hpoint)).mdifferentiableAt
      (by simp)
  let b : Qd (𝓡 2) x := EuclideanSpace.basisFun (Fin 2) ℝ 1
  have hchain := mfderiv_comp_apply x cHA anc b
  have hb0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 0) x b = 0 := by
    exact uA3 x
  have hb1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
      (fun p : aW => p 1) x b = 1 := by
    exact uA4 x
  have lbJ : mfderiv (𝓡 2) (𝓡 3)
      (fun p : aW => gamma (p 0)) x b = 0 := by
    have hc := mfderiv_comp_apply x dmM hp0 b
    rw [hb0] at hc
    simpa only [Function.comp_def, map_zero] using hc
  have uA6 : mfderiv (𝓡 2) (𝓡 3)
      (fun p : aW => (polygon.side j).map (phi p)) x b = 0 := by
    have hc := mfderiv_comp_apply x d6J jw b
    rw [show mfderiv (𝓡 2) 𝓘(ℝ, ℝ) phi x b = 0 by
      dsimp only [phi]
      rw [mfderiv_eq_fderiv, fderiv_sub_const]
      have r8 : fderiv ℝ (fun p : aW => p 0) x =
          (EuclideanSpace.proj 0 : aW →L[ℝ] ℝ) :=
        (show aW →L[ℝ] ℝ from EuclideanSpace.proj 0).fderiv
      rw [r8]
      change (EuclideanSpace.basisFun (Fin 2) ℝ 1) 0 = 0
      simp [EuclideanSpace.basisFun_apply]] at hc
    simpa only [Function.comp_def, map_zero] using hc
  have lbK : mfderiv (𝓡 2)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3)))
      (fun p : aW => (p 1, (gamma (p 0),
        (polygon.side j).map (phi p)))) x b = (1, (0, 0)) := by
    have hprod := mfderiv_prodMk hp1
      ((dmM.comp x hp0).prodMk (d6J.comp x jw))
    have hev := congrArg (fun L => L b) hprod
    erw [mfderiv_prodMk (dmM.comp x hp0) (d6J.comp x jw)] at hev
    change _ = ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun p : aW => p 1) x) b,
      ((mfderiv (𝓡 2) (𝓡 3) (fun p : aW => gamma (p 0)) x) b,
        (mfderiv (𝓡 2) (𝓡 3)
          (fun p : aW => (polygon.side j).map (phi p)) x) b)) at hev
    simpa only [Function.comp_def, hb1, lbJ, uA6] using hev
  let v : Qd ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3)))
      (x 1, (gamma (x 0), (polygon.side j).map
        (x 0 - acv N j))) := (1, (0, 0))
  have dw3 : mfderiv (𝓡 2) (𝓡 3)
      (fun p : aW => H (p 1, gamma (p 0),
        (polygon.side j).map (p 0 - acv N j))) x b =
      mfderiv ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
        (x 1, (gamma (x 0), (polygon.side j).map
          (x 0 - acv N j))) v := by
    have hbeq : mfderiv (𝓡 2)
        ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) input x b = v := by
      simpa only [input] using lbK
    have bK1 := hchain.trans (congrArg
      (fun w => mfderiv ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3)))
        (𝓡 3) H (input x) w) hbeq)
    simpa only [Function.comp_def, input] using bK1
  let time : ℝ → ℝ × (M × M) := fun t =>
    (t, (gamma (x 0), (polygon.side j).map (x 0 - acv N j)))
  have uA7 : Qj 𝓘(ℝ, ℝ)
      ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) time (x 1) := by
    exact mdifferentiableAt_id.prodMk
      (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
  have jwK := mfderiv_comp_apply (x 1) cHA uA7 (1 : ℝ)
  erw [mfderiv_prodMk mdifferentiableAt_id
      (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
    mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_const] at jwK
  simp only [mfderiv_const, mfderiv_id] at jwK
  erw [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prod_apply] at jwK
  have uA8 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t : ℝ => H (t, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j))) (x 1) 1 =
      mfderiv ((𝓘(ℝ, ℝ)).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) H
        (x 1, (gamma (x 0), (polygon.side j).map
          (x 0 - acv N j))) v := by
    simpa [Function.comp_def, time, v] using jwK
  change g.cV
      (H (x 1, gamma (x 0), (polygon.side j).map
        (x 0 - acv N j)))
      (mfderiv (𝓡 2) (𝓡 3)
        (fun p : aW => H (p 1, gamma (p 0),
          (polygon.side j).map (p 0 - acv N j))) x b) = _
  rw [dw3, ← uA8]
  exact (ad5 hpq).2.2.2.1 (x 1) htime
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory Bundle
open scoped Manifold ContDiff Topology Bundle ENNReal NNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem uBg
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (hN : 0 < N)
    (polygon : aO2 g D N)
    {gamma : ℝ → M} {H : ℝ × (M × M) → M}
    {f : aW → M} {K : ℝ}
    (hf : f = (fun p : aW =>
      H (p 1, gamma (p 0), polygon.map (p 0))))
    (aPw : ∀ j : Fin N, ∀ z ∈ interior (baj j),
      g.cV
          (H (z 1, gamma (z 0),
            (polygon.side j).map (z 0 - acv N j)))
          (mfderiv (𝓡 2) (𝓡 n)
            (fun p : aW => H (p 1, gamma (p 0),
              (polygon.side j).map (p 0 - acv N j))) z
            (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ K) :
    ∀ᵐ z ∂volume.restrict pJ,
      g.cV (f z)
          (mfderiv (𝓡 2) (𝓡 n) f z
            (EuclideanSpace.basisFun (Fin 2) ℝ 1)) ≤ K := by
  filter_upwards [oC1 hN] with z hz
  obtain ⟨j, hzj⟩ := hz
  have uBh :=
    oC2
      (gamma := gamma) (H := H) polygon j hzj
  have ae3 : f =ᶠ[𝓝 z]
      (fun p : aW => H (p 1, gamma (p 0),
        (polygon.side j).map (p 0 - acv N j))) := by
    rw [hf]
    exact uBh
  have hvalue : f z = H (z 1, gamma (z 0),
      (polygon.side j).map (z 0 - acv N j)) := ae3.self_of_nhds
  have hderiv : mfderiv (𝓡 2) (𝓡 n) f z =
      mfderiv (𝓡 2) (𝓡 n)
        (fun p : aW => H (p 1, gamma (p 0),
          (polygon.side j).map (p 0 - acv N j))) z :=
    ae3.mfderiv_eq
  rw [hvalue, hderiv]
  exact aPw j z hzj
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set
open scoped Manifold ContDiff Topology Bundle
universe u
namespace PoincareMT
theorem lbF : c9 ≠ 0 := by
  dsimp [c9]
  positivity
noncomputable def fKT : Qe c9 ≃ₜ q9 := by
  exact (AddCircle.homeomorphCircle lbF).trans
    enq.symm
theorem jwJ (x : ℝ) :
    fKT (x : Qe c9) = bWs x := by
  change enq.symm (AddCircle.homeomorphCircle
    lbF (x : Qe c9)) = bWs x
  apply enq.injective
  rw [enq.apply_symm_apply]
  change (AddCircle.homeomorphCircle lbF) (x : AddCircle c9) =
    enq
      ⟨Proofs.lT.lO x, Proofs.lT.amC x⟩
  rw [c7A]
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  simp [c9]
noncomputable def fKU
    (N : ℕ) (hN : 0 < N) : q9 ≃ₜ q9 := by
  classical
  let e : Qe c9 ≃ₜ Qe c9 :=
    Classical.choose (fHq hN)
  have he : ∀ x : ℝ, e (x : Qe c9) =
      (aM1 N x : Qe c9) :=
    Classical.choose_spec (fHq hN)
  let h : q9 ≃ₜ q9 :=
    fKT.symm.trans (e.symm.trans fKT)
  exact h
noncomputable def lbG
    (N : ℕ) (hN : 0 < N) : b4v := {
  map := fKU N hN
  inverse := (fKU N hN).symm
  tA := (fKU N hN).left_inv
  z7 := (fKU N hN).right_inv
  continuous_map := (fKU N hN).continuous
  bp3 := (fKU N hN).symm.continuous }
theorem uAX
    (N : ℕ) (hN : 0 < N) (x : ℝ) :
    (lbG N hN).map
        (bWs (aM1 N x)) =
      bWs x := by
  classical
  let e : Qe c9 ≃ₜ Qe c9 :=
    Classical.choose (fHq hN)
  have he : ∀ x : ℝ, e (x : Qe c9) =
      (aM1 N x : Qe c9) :=
    Classical.choose_spec (fHq hN)
  change (fKU N hN)
      (bWs (aM1 N x)) = bWs x
  let h : q9 ≃ₜ q9 :=
    fKT.symm.trans (e.symm.trans fKT)
  change h (bWs (aM1 N x)) = bWs x
  rw [← jwJ x, ← jwJ (aM1 N x)]
  dsimp [h]
  rw [fKT.symm_apply_apply, ← he, e.symm_apply_apply]
theorem uAY
    {M : Type u} [Qb M]
    [Qc lQ M] [Qf (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g}
    {N : ℕ} (hN : 0 < N)
    {polygon : aO2 g D N}
    {boundary : eqS polygon}
    {family : yW (M := M)}
    (acg : ∀ x, qo family x = aZx polygon x) :
    ∀ w : q9,
      boundary.map w = family ((lbG N hN).map w) := by
  classical
  intro w
  let e : Qe c9 ≃ₜ Qe c9 :=
    Classical.choose (fHq hN)
  have he : ∀ x : ℝ, e (x : Qe c9) =
      (aM1 N x : Qe c9) :=
    Classical.choose_spec (fHq hN)
  obtain ⟨x, hx, hwx⟩ := Proofs.lT.cOw w
  let y : Qe c9 := e.symm (x : Qe c9)
  obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective y
  have hflat : (aM1 N v : Qe c9) =
      (x : Qe c9) := by
    rw [← he v, hv, e.apply_symm_apply]
  have u7 : bWs (aM1 N v) = w := by
    have hangle := congrArg fKT hflat
    rw [jwJ (aM1 N v),
      jwJ x] at hangle
    exact hangle.trans (by
      apply Subtype.ext
      simpa [bWs, Proofs.lT.lO] using hwx)
  rw [← u7, boundary.eK4]
  rw [uAX N hN v]
  have fq : qo family v =
      family (bWs v) := by
    change family.extension (bWs v).1 =
      family.toFun (bWs v)
    exact family.boundary _
  rw [← fq, acg v]
  rfl
theorem uAZ
    {M : Type u} [Qb M]
    [Qc lQ M] [Qf (𝓡 3) ∞ M]
    {family : yW (M := M)}
    (acg : a9Q family)
    (reparam : b4v)
    {boundary : ContinuousMap q9 M}
    (fq : ∀ w : q9,
      boundary w = family (reparam.map w)) :
    otq boundary := by
  have aaW : Metric.sphere (0 : aW) 1 = {z : aW | ‖z‖ = 1} := by
    ext z
    simp only [Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
  let e : Metric.sphere (0 : aW) 1 ≃ₜ q9 :=
    Homeomorph.setCongr aaW
  let lbH : C(Metric.sphere (0 : aW) 1, Metric.sphere (0 : aW) 1) := {
    toFun := fun z => e.symm (reparam.map (e z))
    continuous_toFun := e.symm.continuous.comp
      (reparam.continuous_map.comp e.continuous) }
  have uA0 : (eru family).Nullhomotopic :=
    (lbI family).mp acg
  obtain ⟨extension, h8L⟩ := Proofs.M59.oCY
    ((eru family).comp lbH) (uA0.comp_left lbH)
  refine ⟨extension, extension.continuous, ?_⟩
  intro z
  let zs : Metric.sphere (0 : aW) 1 :=
    ⟨z.val, by simpa [Metric.mem_sphere, dist_zero_right] using z.property⟩
  have he : e zs = z := by
    apply Subtype.ext
    rfl
  have hres := h8L zs
  rw [fq z]
  change extension z.val = family (reparam.map z)
  rw [hres]
  dsimp [ContinuousMap.comp, eru, lbH, zs]
  rw [he]
  rfl
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M]
  [Qf (𝓡 n) ∞ M]
theorem lbO
    (g : RiemannianMetric n M) {gamma : ℝ → M}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    {S s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ c9)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (gamma x) (jV gamma x) ≤ S) :
    g.edist (gamma s) (gamma t) ≤ ENNReal.ofReal (S * (t - s)) := by
  have hd := g.crT kN.contMDiffOn
    (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
  rw [M04.cey g kN hst] at hd
  apply hd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hst
    ((M04.bR2 g kN).intervalIntegrable s t)
    (continuous_const.intervalIntegrable s t)
    (fun x hx => hbound x ⟨hs.trans hx.1, hx.2.trans ht⟩)
  simpa only [M04.aPt, jV, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm] using hi
theorem uBE
    {g : RiemannianMetric n M} {D : aO g}
    {ell s : ℝ} {p q : M}
    (side : cfk g D ell p q)
    (hs : s ∈ Icc (0 : ℝ) ell) :
    g.edist p (side.map s) ≤ g.edist p q := by
  have kH : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 side.map (Icc (0 : ℝ) ell) :=
    (side.smooth.of_le (m := 1) (by norm_num)).mono side.adn
  have hd := g.crT kH hs
  simpa only [side.start, side.minimizing] using hd
theorem uBF
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (hN : 0 < N) (polygon : aO2 g D N)
    {gamma : ℝ → M}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (aDY : Function.Periodic gamma c9)
    (aeu : ∀ j : Fin N, polygon.vertices j = gamma (acv N j))
    {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (gamma x) (jV gamma x) ≤ S)
    (j : Fin N) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (agY N)) :
    g.edist (gamma (acv N j + s))
      (polygon.map (acv N j + s)) ≤
        ENNReal.ofReal (2 * S * agY N) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hell : 0 < agY N := bve hN
  have hleft : 0 ≤ acv N j :=
    mul_nonneg (Nat.cast_nonneg _) hell.le
  have hj : (j.val : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hright : acv N j + agY N ≤ c9 := by
    calc
      _ = ((j.val : ℝ) + 1) * agY N := by
        dsimp only [acv]
        ring
      _ ≤ (N : ℝ) * agY N :=
        mul_le_mul_of_nonneg_right hj hell.le
      _ = c9 := bLm hN
  have hadj : g.edist (polygon.vertices j) (polygon.vertices (finRotate N j)) ≤
      ENNReal.ofReal (S * agY N) := by
    rw [aeu j, aeu (finRotate N j),
      fcy aDY hN j]
    simpa only [add_sub_cancel_left] using
      lbO g kN hleft
        (le_add_of_nonneg_right hell.le) hright hbound
  have kH : g.edist (polygon.vertices j) ((polygon.side j).map s) ≤
      ENNReal.ofReal (S * agY N) :=
    (uBE (polygon.side j) hs).trans hadj
  have bon : g.edist (polygon.vertices j)
      (gamma (acv N j + s)) ≤
        ENNReal.ofReal (S * agY N) := by
    rw [aeu j]
    have h := lbO g kN hleft
      (le_add_of_nonneg_right hs.1)
      (by linarith [hs.2]) hbound
    apply h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left hs.2 hS
  rw [polygon.d42 j s hs]
  have htri : g.edist (gamma (acv N j + s)) ((polygon.side j).map s) ≤
      g.edist (gamma (acv N j + s)) (polygon.vertices j) +
        g.edist (polygon.vertices j) ((polygon.side j).map s) :=
    Manifold.riemannianEDist_triangle
  have hrev : g.edist (gamma (acv N j + s)) (polygon.vertices j) =
      g.edist (polygon.vertices j) (gamma (acv N j + s)) :=
    Manifold.riemannianEDist_comm
  rw [hrev] at htri
  apply (htri.trans (add_le_add bon kH)).trans_eq
  rw [← ENNReal.ofReal_add (mul_nonneg hS hell.le) (mul_nonneg hS hell.le)]
  congr 1
  ring
theorem oC4
    {g : RiemannianMetric n M} {D : aO g}
    {N : ℕ} (hN : 0 < N) (polygon : aO2 g D N)
    {gamma : ℝ → M}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma)
    (aDY : Function.Periodic gamma c9)
    (aeu : ∀ j : Fin N, polygon.vertices j = gamma (acv N j))
    {S : ℝ} (hS : 0 ≤ S)
    (hbound : ∀ x ∈ Icc (0 : ℝ) c9,
      g.cV (gamma x) (jV gamma x) ≤ S) :
    ∀ x : ℝ, g.edist (gamma x) (polygon.map x) ≤
      ENNReal.ofReal (2 * S * agY N) := by
  have hon {x : ℝ} (hx : x ∈ Icc (0 : ℝ) c9) :
      g.edist (gamma x) (polygon.map x) ≤
        ENNReal.ofReal (2 * S * agY N) := by
    obtain ⟨j, hj⟩ := oC5 hN (g8 x 0)
      (show g8 x 0 ∈ pJ from
        ⟨hx.1, hx.2, le_rfl, zero_le_one⟩)
    change acv N j ≤ x ∧
      x ≤ acv N j + agY N ∧
        0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 at hj
    have hs : x - acv N j ∈ Icc (0 : ℝ) (agY N) := by
      constructor <;> linarith [hj.1, hj.2.1]
    have hh := uBF hN polygon kN aDY
      aeu hS hbound j hs
    rw [show acv N j + (x - acv N j) = x by ring] at hh
    exact hh
  intro x
  let k : ℤ := Int.floor (x / c9)
  let y : ℝ := x - (k : ℝ) * c9
  have hy : y ∈ Icc (0 : ℝ) c9 := by
    have h0 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / c9))
    have h1 := (div_lt_iff₀ Real.two_pi_pos).mp
      (Int.lt_floor_add_one (x / c9))
    dsimp only [y, k]
    dsimp only [c9] at h0 h1 ⊢
    constructor <;> linarith only [h0, h1]
  have hx : x = y + (k : ℝ) * c9 := by dsimp only [y]; ring
  rw [hx, aDY.int_mul k y, polygon.periodic.int_mul k y]
  exact hon hy
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {D : aO g}
theorem uBu
    (hcompact : Qt (univ : Set M))
    (huniform : ∀ X : Set (yW (M := M)), Qt X →
      ∀ zeta : ℝ, 0 < zeta → ∃ N0 : ℕ, 0 < N0 ∧
        ∀ N : ℕ, N0 ≤ N → ∀ gamma : yW (M := M), gamma ∈ X →
          ∃ polygon : aO2 g D N,
            csF gamma polygon ∧
            (∀ other : aO2 g D N, csF gamma other →
              ∀ x, other.map x = polygon.map x) ∧
            Nonempty (eqS polygon) ∧
            (0 ≤ ayZ g gamma - dmo polygon ∧
              ayZ g gamma - dmo polygon < zeta) ∧
            ∃ A : agw g (qo gamma) polygon.map,
              eqT A ∧ eqU D A ∧
                0 ≤ A.area ∧ A.area < zeta)
    (z8 : ∀ Gamma : ContinuousMap abk
        (yW (M := M)), a0w Gamma →
      ∀ zeta : ℝ, 0 < zeta → ∃ N0 : ℕ, 0 < N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          ∃ A : feb g D Gamma zeta, A.count = N) :
    k6s g D := by
  obtain ⟨bWD, uj⟩ := uBx (g := g) (D := D) hcompact
  exact {
    ucf := bWD
    k6o := uj
    ucg := huniform
    h5e := z8 }
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem uBZ
    (hcompact : IsCompact (univ : Set M))
    (X : Set (yW (M := M))) (hX : IsCompact X) :
    ∀ zeta : ℝ, 0 < zeta → ∃ N0 : ℕ, 0 < N0 ∧
      ∀ N : ℕ, N0 ≤ N → ∀ gamma : yW (M := M), gamma ∈ X →
        let chord := ∑ j : Fin N,
          (g.edist
            (qo gamma (acv N j))
            (qo gamma (acv N (finRotate N j)))).toReal
        0 ≤ ayZ g gamma - chord ∧
          ayZ g gamma - chord < zeta := by
  intro zeta axi
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  obtain ⟨N0, hN0, ahd⟩ :=
    uB0 (g := g) hcompact
      (Z := X) (fun gamma : X => gamma.1) continuous_subtype_val axi
  refine ⟨N0, hN0, ?_⟩
  intro N hN gamma kN
  simpa only using ahd N hN ⟨gamma, kN⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.M64.aES
theorem uxb
    {n : ℕ} {M : Type*} [Qb M] [T2Space M] [CompactSpace M]
    [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
    {W : Type*} [Qo W] [Ja ℝ W]
    (g : RiemannianMetric n M)
    {e : M → W} (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {rho : W → M}
    (jD : Qm 𝓘(ℝ, W) (𝓡 n) ∞ rho U) (hre : ∀ p, rho (e p) = p)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ p q : M,
      ‖e p - e q‖ < delta → g.edist p q < ENNReal.ofReal epsilon := by
  have hK : Qt (range e) := isCompact_range he.continuous
  obtain ⟨C, hC, V, hV, hdiag, d7⟩ := ugG
    g hK hU heU (jD.of_le (by simp))
  let diagonal := fun z : W => (z, z)
  have hdiagonal : Qt (diagonal '' range e) :=
    hK.image (continuous_id.prodMk continuous_id)
  have hsub : diagonal '' range e ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hdiag z hz
  obtain ⟨eta, jh, hthick⟩ := hdiagonal.exists_thickening_subset_open hV hsub
  let delta := min (eta / 2) (epsilon / C)
  have hdelta : 0 < delta := lt_min (half_pos jh) (div_pos hepsilon hC)
  have bHO : delta < eta := (min_le_left _ _).trans_lt (half_lt_self jh)
  refine ⟨delta, hdelta, ?_⟩
  intro p q hpq
  have hpair : (e p, e q) ∈ V := by
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨diagonal (e p), mem_image_of_mem diagonal (mem_range_self p), ?_⟩
    rw [dist_eq_norm]
    change max ‖e p - e p‖ ‖e q - e p‖ < eta
    rw [sub_self, norm_zero, norm_sub_rev (e q) (e p)]
    exact max_lt jh (hpq.trans bHO)
  have hbound : C * ‖e p - e q‖ < epsilon := by
    calc
      C * ‖e p - e q‖ < C * delta := mul_lt_mul_of_pos_left hpq hC
      _ ≤ C * (epsilon / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = epsilon := by field_simp
  have h := d7 (e p, e q) hpair
  rw [hre, hre] at h
  exact h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hepsilon).mpr hbound)
end PoincareMT.M64.aES
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Filter Set
open scoped Topology ContDiff SchwartzMap ComplexConjugate
namespace Complex
private def k5M (f : ℂ → ℂ)
    (hbij : ∀ z, Function.Bijective (fderiv ℝ f z)) (z : ℂ) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr (hbij z).1) (LinearMap.range_eq_top.mpr (hbij z).2)
private theorem t7m (f : ℂ → ℂ)
    (hbij : ∀ z, Function.Bijective (fderiv ℝ f z)) (z : ℂ) :
    (k5M f hbij z : ℂ →L[ℝ] ℂ) = fderiv ℝ f z :=
  ContinuousLinearEquiv.coe_ofBijective _ _ _
private theorem t7n (f : ℂ → ℂ)
    (kZ : IsProperMap f) (hlocal : IsLocalHomeomorph f) :
    ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = f := by
  have aiS (y : ℂ) : (f ⁻¹' {y}).Finite := by
    apply (kZ.isCompact_preimage isCompact_singleton).finite
    apply IsDiscrete.of_openPartialHomeomorph f Subset.rfl
    intro x _
    obtain ⟨e, hx, he⟩ := hlocal x
    exact ⟨e, hx, he.symm⟩
  have hcover : IsCoveringMap f :=
    isCoveringMap_iff_isCoveringMapOn_univ.mpr
      (kZ.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun y _ => aiS y) hlocal.isLocalHomeomorphOn)
  obtain ⟨g, hg, _⟩ := hcover.existsUnique_continuousMap_lifts
    (ContinuousMap.id ℂ) (f 0) 0 rfl
  have hright : f ∘ g = id := hg.2
  have hleft : (g : ℂ → ℂ) ∘ f = id := by
    apply hcover.eq_of_comp_eq (g.continuous.comp kZ.continuous) continuous_id
      (a := (0 : ℂ))
    · funext z
      exact congrFun hright (f z)
    · exact hg.1
  refine ⟨{ toFun := f
            invFun := g
            left_inv := fun z => congrFun hleft z
            right_inv := fun z => congrFun hright z
            continuous_toFun := kZ.continuous
            continuous_invFun := g.continuous }, rfl⟩
theorem t7o (f : ℂ → ℂ)
    (hf : Qi ℝ ∞ f) (kZ : IsProperMap f)
    (hbij : ∀ z, Function.Bijective (fderiv ℝ f z)) :
    ∃ e : ℂ ≃ₜ ℂ, (e : ℂ → ℂ) = f ∧ Qi ℝ ∞ (e.symm : ℂ → ℂ) := by
  have hD (z : ℂ) : Qx f (k5M f hbij z : ℂ →L[ℝ] ℂ) z := by
    rw [t7m]
    exact (hf.differentiable (by simp) z).hasFDerivAt
  have hlocal : IsLocalHomeomorph f := by
    intro z
    exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f (hD z) (by simp),
      hf.contDiffAt.mem_toOpenPartialHomeomorph_source (hD z) (by simp), rfl⟩
  obtain ⟨e, he⟩ := t7n f kZ hlocal
  refine ⟨e, he, ?_⟩
  apply e.contDiff_symm (f₀' := k5M f hbij)
  · simpa only [he] using hD
  · simpa only [he] using hf
theorem t69 (μ : 𝓢(ℂ, ℂ))
    (hμ : HasCompactSupport (μ : ℂ → ℂ)) {k : ℝ} (hk : k < 1)
    (hbound : ∀ z, ‖μ z‖ ≤ k) :
    ∃ e : ℂ ≃ₜ ℂ, Qi ℝ ∞ (e : ℂ → ℂ) ∧ Qi ℝ ∞ (e.symm : ℂ → ℂ) ∧
      Tendsto (fderiv ℝ (e : ℂ → ℂ)) (cocompact ℂ) (𝓝 (ContinuousLinearMap.id ℝ ℂ)) ∧
      ∀ z, fderiv ℝ (e : ℂ → ℂ) z 1 + I * fderiv ℝ (e : ℂ → ℂ) z I =
        μ z * (fderiv ℝ (e : ℂ → ℂ) z 1 - I * fderiv ℝ (e : ℂ → ℂ) z I) := by
  obtain ⟨f, hf, kZ, hlim, hbij, heq⟩ :=
    t6B μ hμ hk hbound
  obtain ⟨e, he, yQ⟩ := t7o f hf kZ hbij
  refine ⟨e, ?_, yQ, ?_, ?_⟩
  · simpa only [he] using hf
  · simpa only [he] using hlim
  · simpa only [he] using heq
end Complex
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {X : Type v} [Qb X]
theorem onp
    (C : ℝ × (M × M) → M) (gamma eta : X → yW (M := M))
    (kN : Qg gamma) (jh : Qg eta)
    (hC : ∀ q : X × aW,
      Qn (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (Real.smoothTransition (q.2 1), qo (eta q.1) (q.2 0),
          qo (gamma q.1) (q.2 0))) (i : Fin 2) :
    Qg (fun q : X × aW =>
      (⟨cZJ C (gamma q.1) (eta q.1) q.2,
        mfderiv (𝓡 2) (𝓡 3) (cZJ C (gamma q.1) (eta q.1)) q.2
          (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ : Ql (𝓡 3) M)) := by
  have hg : Qg (fun q : X × aW =>
      (⟨qo (gamma q.1) (q.2 0),
        jV (qo (gamma q.1)) (q.2 0)⟩ : Ql (𝓡 3) M)) :=
    ono.comp
      ((kN.comp continuous_fst).prodMk (by fun_prop))
  have he : Qg (fun q : X × aW =>
      (⟨qo (eta q.1) (q.2 0),
        jV (qo (eta q.1)) (q.2 0)⟩ : Ql (𝓡 3) M)) :=
    ono.comp
      ((jh.comp continuous_fst).prodMk (by fun_prop))
  have ag6 : Qg (fun q : X × aW => qo (gamma q.1) (q.2 0)) :=
    (FiberBundle.continuous_proj lQ (Qd (𝓡 3))).comp hg
  have heval : Qg (fun q : X × aW => qo (eta q.1) (q.2 0)) :=
    (FiberBundle.continuous_proj lQ (Qd (𝓡 3))).comp he
  have hsmooth : Qi ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have ht : Qg (fun q : X × aW => Real.smoothTransition (q.2 1)) := by
    fun_prop
  have htd : Qg (fun q : X × aW => deriv Real.smoothTransition (q.2 1)) :=
    (hsmooth.continuous_deriv le_rfl).comp (by fun_prop)
  fin_cases i
  · have hpair : Qg (fun q : X × aW =>
        (⟨(qo (eta q.1) (q.2 0), qo (gamma q.1) (q.2 0)),
          (jV (qo (eta q.1)) (q.2 0),
            jV (qo (gamma q.1)) (q.2 0))⟩ :
          Ql ((𝓡 3).prod (𝓡 3)) (M × M))) :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓡 3) (I' := 𝓡 3)
        (M := M) (M' := M) (n := 0)).continuous.comp (he.prodMk hg)
    have hreal : Qg (fun q : X × aW =>
        (⟨Real.smoothTransition (q.2 1), 0⟩ : Ql 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (ht.prodMk continuous_const)
    have anc := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
      (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
        (hreal.prodMk hpair)
    have hout : Qg (fun q : X × aW =>
        tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          ⟨(Real.smoothTransition (q.2 1), qo (eta q.1) (q.2 0),
              qo (gamma q.1) (q.2 0)),
            (0, jV (qo (eta q.1)) (q.2 0),
              jV (qo (gamma q.1)) (q.2 0))⟩) :=
      continuous_iff_continuousAt.mpr fun q =>
        (c7z (hC q)).comp anc.continuousAt
    convert hout using 1
    funext q
    apply TotalSpace.ext
    · rfl
    · apply heq_of_eq
      simpa +instances [EuclideanSpace.basisFun_apply, EuclideanSpace.single, tangentMap] using!
        onq C (gamma q.1) (eta q.1) q.2
          (EuclideanSpace.basisFun (Fin 2) ℝ 0) (hC q)
  · have hpair : Qg (fun q : X × aW =>
        (⟨(qo (eta q.1) (q.2 0), qo (gamma q.1) (q.2 0)), 0⟩ :
          Ql ((𝓡 3).prod (𝓡 3)) (M × M))) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ).comp (heval.prodMk ag6)
    have hreal : Qg (fun q : X × aW =>
        (⟨Real.smoothTransition (q.2 1), deriv Real.smoothTransition (q.2 1)⟩ :
          Ql 𝓘(ℝ, ℝ) ℝ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (ht.prodMk htd)
    have anc := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
      (I' := (𝓡 3).prod (𝓡 3)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
        (hreal.prodMk hpair)
    have hout : Qg (fun q : X × aW =>
        tangentMap (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          ⟨(Real.smoothTransition (q.2 1), qo (eta q.1) (q.2 0),
              qo (gamma q.1) (q.2 0)),
            (deriv Real.smoothTransition (q.2 1), 0, 0)⟩) :=
      continuous_iff_continuousAt.mpr fun q =>
        (c7z (hC q)).comp anc.continuousAt
    convert hout using 1
    funext q
    apply TotalSpace.ext
    · rfl
    · apply heq_of_eq
      simpa +instances [EuclideanSpace.basisFun_apply, EuclideanSpace.single, tangentMap] using!
        onq C (gamma q.1) (eta q.1) q.2
          (EuclideanSpace.basisFun (Fin 2) ℝ 1) (hC q)
theorem tVG
    (g : RiemannianMetric 3 M) (C : ℝ × (M × M) → M)
    (gamma eta : X → yW (M := M))
    (kN : Qg gamma) (jh : Qg eta)
    (hC : ∀ q : X × aW,
      Qn (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C
        (Real.smoothTransition (q.2 1), qo (eta q.1) (q.2 0),
          qo (gamma q.1) (q.2 0))) :
    Qg (fun q : X × aW =>
      abV g (cZJ C (gamma q.1) (eta q.1)) q.2) := by
  let : RiemannianBundle (Qd (𝓡 3) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : Qy lQ (Qd (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have acN : Qg (fun q : X × aW =>
      xZ g (cZJ C (gamma q.1) (eta q.1)) q.2) :=
    continuous_pi fun i => continuous_pi fun j =>
      (onp C gamma eta kN jh hC i).inner_bundle
        (onp C gamma eta kN jh hC j)
  exact (continuous_const.max acN.matrix_det).sqrt
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
theorem tVH (g : RiemannianMetric 3 M)
    (C : ℝ × (M × M) → M) (hdiag : ∀ s p, C (s, p, p) = p)
    (gamma : yW (M := M)) (p : aW) :
    abV g (cZJ C gamma gamma) p = 0 := by
  have heq : cZJ C gamma gamma =
      qo gamma ∘ (fun q : aW => q 0) :=
    funext fun q => hdiag _ _
  rw [heq]
  have jU : Qj (𝓡 2) 𝓘(ℝ, ℝ)
      (fun q : aW => q 0) p :=
    (show DifferentiableAt ℝ (fun q : aW => q 0) p from
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).mdifferentiableAt
  have hd : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun q : aW => q 0) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0
    rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hzero : mfderiv (𝓡 2) (𝓡 3)
      (qo gamma ∘ (fun q : aW => q 0)) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) = 0 := by
    erw [mfderiv_comp_apply p
      ((bn9 gamma).mdifferentiableAt one_ne_zero) jU, hd, map_zero]
  unfold abV xZ
  dsimp only
  erw [Matrix.det_fin_two, hzero]
  simp
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} {F : bY 3 M (Icc a b)} {G : bbY F}
  {Gamma : ContinuousMap abk (yW (M := M))} {zeta : ℝ}
set_option maxHeartbeats 1200000 in
theorem uaa (C : bmm G Gamma zeta)
    (circumference : ℕ → ℝ) (h : ∀ k, 0 < circumference k)
    (hlt : ∀ k, circumference k < 1)
    (hzero : Tendsto circumference atTop (𝓝 0)) (z : abk)
    {r s ell : ℝ} (hrs : r ≤ s) (hsub : Icc r s ⊆ Ioo a b) (hell : 0 < ell)
    (uj : ∀ k, ell ≤ aik (G.product (circumference k) (h k)).flow
      ((C.solutions (circumference k) (h k)).curve z) r)
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i)
    (qO : ∀ k t x, t ∈ Icc r s → ∀ i,
      aiN (G.product (circumference k) (h k)).flow
        ((C.solutions (circumference k) (h k)).curve z) i t x ≤ B i) :
    ∃ phi : ℕ → (ℝ ≃o ℝ),
      (∀ k, phi k 0 = 0 ∧ (∀ x, phi k (x + c9) = phi k x + c9) ∧
        ContDiff ℝ ∞ (phi k : ℝ → ℝ) ∧ (∀ x, 0 < deriv (phi k : ℝ → ℝ) x)) ∧
      let c := fun k x t => (C.solutions (circumference k) (h k)).curve z (phi k x) t
      (∀ k, aeE (G.product (circumference k) (h k)).flow (c k)) ∧
      (∀ k x, oc (G.product (circumference k) (h k)).flow (c k) r x =
        aik (G.product (circumference k) (h k)).flow
          ((C.solutions (circumference k) (h k)).curve z) r / c9) ∧
      ∃ bCw dml : ℝ, 0 < bCw ∧ 0 ≤ dml ∧
        (∀ k t x, t ∈ Icc r s → bCw ≤
          oc (G.product (circumference k) (h k)).flow (c k) t x ∧
          |oc (G.product (circumference k) (h k)).flow (c k) t x| ≤ dml) ∧
        (∀ i, ∃ J : ℝ, 0 ≤ J ∧ ∀ k t x, t ∈ Icc r s →
          ((G.product (circumference k) (h k)).flow.metric t).cV (c k x t)
            (cao (G.product (circumference k) (h k)).flow
              (c k) i t x) ≤ J) ∧
        (∀ t ∈ Icc r s, ∀ x, Tendsto
          (fun k => aoD (G.product (circumference k) (h k)) (c k) t x)
            atTop (𝓝 0)) := by
  classical
  have cld := hsub (show r ∈ Icc r s from ⟨le_rfl, hrs⟩)
  have p8 : 0 < c9 := by unfold c9; positivity
  let rate := G.K2 + B 0
  have apU : 0 ≤ rate := add_nonneg G.nonnegative.2.2 (hB 0)
  let L := C.dyY * Real.exp (G.K2 * (b - a))
  have hL : 0 < L := mul_pos C.hOy (Real.exp_pos _)
  have hdist (t : ℝ) (ht : t ∈ Icc r s) : |t - r| ≤ b - a := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [cld.1, (hsub ht).2]
  have kq (k : ℕ) (t : ℝ) (ht : t ∈ Icc r s) (x : ℝ) :
      abB (G.product (circumference k) (h k)).flow
        ((C.solutions (circumference k) (h k)).curve z) t x ≤ B 0 :=
    qO k t x ht 0
  have osO (k : ℕ) : aik (G.product (circumference k) (h k)).flow
      ((C.solutions (circumference k) (h k)).curve z) r ≤ L := by
    calc
      _ ≤ (cr1 (F.metric a) Gamma + 1) * Real.exp (G.K2 * (r - a)) :=
        C.hOG (circumference k) (h k) (hlt k) z r (Ioo_subset_Icc_self cld)
      _ ≤ C.dyY * Real.exp (G.K2 * (r - a)) :=
        mul_le_mul_of_nonneg_right C.joQ (Real.exp_nonneg _)
      _ ≤ L := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [cld.2])
          G.nonnegative.2.2)) C.hOy.le
  have jqf (t : ℝ) (ht : t ∈ Icc r s) :
      Real.exp (-rate * (b - a)) ≤ Real.exp (-rate * |t - r|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hdist t ht) (neg_nonpos.mpr apU))
  have uab (t : ℝ) (ht : t ∈ Icc r s) :
      Real.exp (rate * |t - r|) ≤ Real.exp (rate * (b - a)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hdist t ht) apU)
  let eMA := Real.exp (-rate * (b - a)) * ell
  have fd7 : 0 < eMA := mul_pos (Real.exp_pos _) hell
  have uac (k : ℕ) (t : ℝ) (ht : t ∈ Icc r s) : eMA ≤
      aik (G.product (circumference k) (h k)).flow
        ((C.solutions (circumference k) (h k)).curve z) t := by
    calc
      _ ≤ Real.exp (-rate * |t - r|) * ell :=
        mul_le_mul_of_nonneg_right (jqf t ht) hell.le
      _ ≤ Real.exp (-rate * |t - r|) *
          aik (G.product (circumference k) (h k)).flow
            ((C.solutions (circumference k) (h k)).curve z) r :=
        mul_le_mul_of_nonneg_left (uj k) (Real.exp_nonneg _)
      _ ≤ _ := (t9V _ ((C.solutions _ _).shrinking z)
        (G.cPJ _ _) (convex_Icc r s) hsub (kq k)
        (show r ∈ Icc r s from ⟨le_rfl, hrs⟩) ht).1
  choose phi hpzero k56 jw hpos hc oM using fun k =>
    uad
      ((C.solutions (circumference k) (h k)).curve z)
      ((C.solutions (circumference k) (h k)).shrinking z) cld
  let c := fun k x t => (C.solutions (circumference k) (h k)).curve z (phi k x) t
  let bCw := Real.exp (-rate * (b - a)) * (ell / c9)
  let dml := Real.exp (rate * (b - a)) * (L / c9)
  have b0I : 0 < bCw := mul_pos (Real.exp_pos _) (div_pos hell p8)
  have gtK : 0 < dml := mul_pos (Real.exp_pos _) (div_pos hL p8)
  refine ⟨phi, fun k => ⟨hpzero k, k56 k, jw k, hpos k⟩,
    hc, oM, bCw, dml, b0I, gtK.le, ?_, ?_, ?_⟩
  · intro k t x ht
    have acM := uae
      ((C.solutions (circumference k) (h k)).curve z)
      ((C.solutions (circumference k) (h k)).shrinking z)
      (G.cPJ _ _) (convex_Icc r s) hsub (kq k)
      ((jw k).differentiable (by simp)) (hpos k)
      (show r ∈ Icc r s from ⟨le_rfl, hrs⟩) ht x
    rw [oM k x] at acM
    have gtL := (div_nonneg (hell.le.trans (uj k)) p8.le)
    constructor
    · calc
        _ ≤ Real.exp (-rate * |t - r|) * (ell / c9) :=
          mul_le_mul_of_nonneg_right (jqf t ht) (div_nonneg hell.le p8.le)
        _ ≤ Real.exp (-rate * |t - r|) *
            (aik (G.product (circumference k) (h k)).flow
              ((C.solutions (circumference k) (h k)).curve z) r / c9) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (uj k) p8.le)
            (Real.exp_nonneg _)
        _ ≤ _ := acM.1
    · rw [abs_of_nonneg (oY.aPJ _ _ _ _)]
      exact acM.2.trans
        ((mul_le_mul_of_nonneg_right (uab t ht) gtL).trans
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (osO k) p8.le) (Real.exp_nonneg _)))
  · intro i
    cases i with
    | zero =>
      refine ⟨1, zero_le_one, ?_⟩
      intro k t x ht
      exact (oY.bxQ _ (c k) (hc k) (Ioo_subset_Icc_self (hsub ht)) x).le
    | succ i =>
      refine ⟨Real.sqrt (B i), Real.sqrt_nonneg _, ?_⟩
      intro k t x ht
      have hj := uaf
        ((C.solutions (circumference k) (h k)).curve z)
        ((C.solutions (circumference k) (h k)).shrinking z)
        ((C.solutions (circumference k) (h k)).odF z)
        ((jw k).differentiable (by simp)) (hpos k) (hsub ht) i x
      change Real.sqrt (aiN
        (G.product (circumference k) (h k)).flow (c k) i t x) ≤ _
      rw [hj]
      exact Real.sqrt_le_sqrt (qO k t (phi k x) ht i)
  · intro t ht x
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hslope⟩ := uag C fd7
      (Real.sqrt_nonneg (B 0)) epsilon hepsilon
    have cQ : ∀ᶠ k in atTop, circumference k < delta :=
      hzero.eventually (gt_mem_nhds hdelta)
    filter_upwards [cQ] with k hk
    have uah := hslope (circumference k) (h k) hk z (Icc r s)
      (hsub.trans Ioo_subset_Icc_self) (uac k)
      (fun q hq y => Real.sqrt_le_sqrt (kq k q hq y)) t ht (phi k x)
    have hunit := osP
      ((C.solutions (circumference k) (h k)).curve z)
      ((C.solutions (circumference k) (h k)).shrinking z)
      (((jw k).differentiable (by simp)) x).hasDerivAt (hpos k x)
      (Ioo_subset_Icc_self (hsub ht))
    simpa only [Real.dist_eq, sub_zero, aoD, hunit] using uah
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qf (𝓡 3) ∞ M]
  {a b : ℝ} (F : bY 3 M (Icc a b))
theorem t9K (compact : Qt (univ : Set M))
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∃ G : ℝ, 0 < G ∧ ∃ U : ℝ, 0 < U ∧
      ∀ (f : ℝ → ℝ) (n : ℕ) (time : ℕ → ℝ) (good : Finset ℕ) (delta error : ℝ),
        (∀ t ∈ Icc a b, |f t| ≤ A) →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f t - f s| ≤ L * |t - s|) →
        time 0 = a → time n = b → (∀ i ≤ n, time i ∈ Icc a b) →
        (∀ i < n, time i ≤ time (i + 1)) → 0 ≤ error →
        (∀ i < n, i ∈ good → f (time (i + 1)) ≤
          cQh F (time i) (f (time i)) (time (i + 1)) + error) →
        (∑ i ∈ Finset.range n, if i ∈ good then 0 else time (i + 1) - time i) ≤ delta →
        f b ≤ aVD F (f a) b +
          (G * delta + U * (n : ℝ) * error) / aNI F b := by
  obtain ⟨G, hG, o8⟩ := t9Q F compact hA hL
  obtain ⟨U, hU, _, _, aiL, _, _⟩ := osA F compact
  refine ⟨G, hG, U, hU, ?_⟩
  intro f n time good delta error hbound hlip hstart j6 htime aj4 yJ adX hdelta
  let gap : ℕ → ℝ := fun i => if i ∈ good then 0 else time (i + 1) - time i
  have hstep (i : ℕ) (hi : i < n) :
      bFm F f (time (i + 1)) - bFm F f (time i) ≤
        G * gap i + U * error := by
    have hs := htime i hi.le
    have ht := htime (i + 1) (Nat.succ_le_of_lt hi)
    by_cases hg : i ∈ good
    · have hw := t9W F (time i) (time (i + 1))
        (f a) (f (time i)) (f (time (i + 1))) error (adX i hi hg)
      change aNI F (time (i + 1)) *
          (f (time (i + 1)) - aVD F (f a) (time (i + 1))) ≤
        aNI F (time i) * (f (time i) - aVD F (f a) (time i)) +
          aNI F (time (i + 1)) * error at hw
      rw [← h5i F f (f a) (time (i + 1)),
        ← h5i F f (f a) (time i)] at hw
      have he := mul_le_mul_of_nonneg_right
        ((le_abs_self _).trans (aiL _ ht)) yJ
      simp only [gap, if_pos hg, mul_zero, zero_add]
      linarith
    · have hw := (le_abs_self
        (bFm F f (time (i + 1)) - bFm F f (time i))).trans
          (o8 f hbound hlip _ hs _ ht)
      rw [abs_of_nonneg (sub_nonneg.mpr (aj4 i hi))] at hw
      simp only [gap, if_neg hg]
      exact hw.trans (le_add_of_nonneg_right (mul_nonneg hU.le yJ))
  have hsum : bFm F f b - f a ≤ G * delta + U * (n : ℝ) * error := by
    calc
      _ = ∑ i ∈ Finset.range n,
          (bFm F f (time (i + 1)) - bFm F f (time i)) := by
        rw [Finset.sum_range_sub (fun i => bFm F f (time i)),
          hstart, j6, tWu]
      _ ≤ ∑ i ∈ Finset.range n, (G * gap i + U * error) :=
        Finset.sum_le_sum (fun i hi => hstep i (Finset.mem_range.mp hi))
      _ = G * (∑ i ∈ Finset.range n, gap i) + U * (n : ℝ) * error := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdelta hG.le) le_rfl
  rw [h5i] at hsum
  have cZc : f b - aVD F (f a) b ≤
      (G * delta + U * (n : ℝ) * error) / aNI F b :=
    (le_div_iff₀ (h5h F b)).mpr (by simpa only [mul_comm] using hsum)
  linarith
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem ubJ (P : oY.ac5 F circumference)
    {gamma : ℝ → P.charts.Point}
    {Y : ∀ y, Qd (𝓡 (n + 1)) (gamma y)}
    (hY : Qk 𝓘(ℝ, ℝ) (𝓡 (n + 1)).tangent ∞
      (fun y => (⟨gamma y, Y y⟩ : Ql (𝓡 (n + 1)) P.charts.Point))) :
    Qk 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun y => (⟨(gamma y).1, (P.charts.split (gamma y) (Y y)).1⟩ :
        Ql (𝓡 n) M)) := by
  let := P.charts.chartedSpace
  have hfst : Qk (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.charts.Point → M) :=
    contMDiff_fst.comp P.charts.aI7
  have h := (hfst.contMDiff_tangentMap (m := ∞) (by simp)).comp hY
  intro x
  apply (h x).congr_of_eventuallyEq
  filter_upwards [] with y
  dsimp only [Function.comp_apply, tangentMap]
  rw [TotalSpace.mk_inj, ← P.charts.bmo]
theorem otf [T2Space M]
    (P : oY.ac5 F circumference)
    (c : ℝ → ℝ → P.charts.Point) (hc : aeE P.flow c)
    {t : ℝ} (ht : t ∈ Ioo a b) (i : ℕ) :
    Qk 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun y => (⟨(c y t).1,
        (P.charts.split (c y t) (cao P.flow c i t y)).1⟩ :
        Ql (𝓡 n) M)) := by
  apply ubJ P
  exact (juj c hc i).comp_contMDiff
    (contDiff_id.prodMk contDiff_const).contMDiff (fun _ => ⟨mem_univ _, ht⟩)
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
namespace PoincareMT
theorem h4n : UniqueMDiffOn (𝓡 2) n7 := by
  apply UniqueDiffOn.uniqueMDiffOn
  apply uniqueDiffOn_convex (convex_closedBall (0 : aW) 1)
  rw [interior_closedBall _ one_ne_zero]
  exact Metric.nonempty_ball.mpr zero_lt_one
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
theorem tVD
    (f : aW → M) (hf : Qm (𝓡 2) (𝓡 n) 1 f n7)
    (V : (z : aW) → Qd (𝓡 n) (f z)) (v : aW)
    (hV : Qh (fun z => (⟨f z, V z⟩ : Ql (𝓡 n) M)) n7)
    (hVi : ∀ z ∈ Metric.ball (0 : aW) 1, V z = mfderiv (𝓡 2) (𝓡 n) f z v)
    {z : aW} (hz : z ∈ n7) :
    V z = mfderivWithin (𝓡 2) (𝓡 n) f n7 z v := by
  let : T2Space (Ql (𝓡 n) M) := Proofs.M09.h5a
  have hD : Qh (fun z => (⟨f z,
      mfderivWithin (𝓡 2) (𝓡 n) f n7 z v⟩ : Ql (𝓡 n) M))
      n7 :=
    (hf.continuousOn_tangentMapWithin le_rfl h4n).comp
      (((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn) (fun _ hw => hw)
  have heq : EqOn (fun z => (⟨f z, V z⟩ : Ql (𝓡 n) M))
      (fun z => (⟨f z, mfderivWithin (𝓡 2) (𝓡 n) f n7 z v⟩ :
        Ql (𝓡 n) M)) (Metric.ball (0 : aW) 1) := by
    intro w hw
    have hv : V w = mfderivWithin (𝓡 2) (𝓡 n) f n7 w v := by
      have hmem : n7 ∈ 𝓝 w :=
        mem_of_superset (Metric.isOpen_ball.mem_nhds hw) Metric.ball_subset_closedBall
      have hd : mfderivWithin (𝓡 2) (𝓡 n) f n7 w =
          mfderiv (𝓡 2) (𝓡 n) f w := mfderivWithin_of_mem_nhds hmem
      exact (hVi w hw).trans (congrArg (fun L : Qd (𝓡 2) w →L[ℝ]
        Qd (𝓡 n) (f w) => L v) hd).symm
    exact congrArg (fun a : Qd (𝓡 n) (f w) =>
      (⟨f w, a⟩ : Ql (𝓡 n) M)) hv
  have hall := heq.of_subset_closure hV hD Metric.ball_subset_closedBall (by
    rw [closure_ball (0 : aW) one_ne_zero]
    exact Subset.rfl)
  exact congrArg (fun q : Ql (𝓡 n) M =>
    (show EuclideanSpace ℝ (Fin n) from q.2)) (hall hz)
theorem tQU
    (f : aW → M) (hf : Qm (𝓡 2) (𝓡 n) 1 f n7)
    (E : (z : aW) → Fin 2 → Qd (𝓡 n) (f z))
    (hE : ∀ i, Qh (fun z => (⟨f z, E z i⟩ : Ql (𝓡 n) M)) n7)
    (hEi : ∀ z ∈ Metric.ball (0 : aW) 1, ∀ i,
      E z i = mfderiv (𝓡 2) (𝓡 n) f z (EuclideanSpace.basisFun (Fin 2) ℝ i)) :
    Qk (𝓘(ℝ, ℝ)) (𝓡 n) 1 (f ∘ Proofs.lT.lO) ∧
      ∀ θ : ℝ, jV (f ∘ Proofs.lT.lO) θ =
        ∑ i : Fin 2, (Proofs.lT.aoc θ) i • E (Proofs.lT.lO θ) i := by
  have agL (θ : ℝ) : Proofs.lT.lO θ ∈ n7 := by
    simp only [n7, mem_closedBall_zero_iff, Proofs.lT.amC, le_refl]
  have hc : Qk (𝓘(ℝ, ℝ)) (𝓡 2) 1 Proofs.lT.lO :=
    (Proofs.lT.aDi.of_le (by simp)).contMDiff
  refine ⟨contMDiffOn_univ.mp (hf.comp hc.contMDiffOn (fun θ _ => agL θ)), ?_⟩
  intro θ
  have hchain := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓡 n) θ
    ((hf _ (agL θ)).mdifferentiableWithinAt (by decide))
    ((hc θ).mdifferentiableAt (by decide)).mdifferentiableWithinAt
    (show univ ⊆ Proofs.lT.lO ⁻¹' n7 from fun s _ => agL s)
    (uniqueMDiffWithinAt_univ (𝓘(ℝ, ℝ)))
  simp only [mfderivWithin_univ] at hchain
  have aev : mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) Proofs.lT.lO θ 1 =
      Proofs.lT.aoc θ := by
    simpa +instances only [mfderiv_eq_fderiv, fderiv_apply_one_eq_deriv] using!
      (Proofs.lT.b4w θ).deriv
  change mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (f ∘ Proofs.lT.lO) θ 1 = _
  rw [hchain]
  change mfderivWithin (𝓡 2) (𝓡 n) f n7 (Proofs.lT.lO θ)
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 2) Proofs.lT.lO θ 1) = _
  rw [aev]
  have hv : Proofs.lT.aoc θ = ∑ i : Fin 2,
      (Proofs.lT.aoc θ) i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, EuclideanSpace.single]
  nth_rw 1 [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, ← tVD f hf (fun z => E z i)
    (EuclideanSpace.basisFun (Fin 2) ℝ i) (hE i) (fun z hz => hEi z hz i) (agL θ)]
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.avb
set_option maxHeartbeats 1200000 in
theorem t3t {M : Type u} [Qb M]
    [Qc lQ M] [Qf (𝓡 3) ∞ M] {N : ℕ}
    (e : M → Qa ℝ (Fin N)) (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    (hemb : Topology.IsEmbedding e)
    (C : ℝ → M) (hC : Qk (𝓘(ℝ, ℝ)) (𝓡 3) ∞ C)
    (s : ℝ) (l7 : jV (n := 3) C s ≠ 0) :
    ∃ (j : Fin 3) (H : Qa ℝ (Fin N) → lQ)
      (A : lQ → M) (L : NNReal) (ρ δ η K : ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < η ∧ 0 < K ∧ H (e (C s)) = 0 ∧ A 0 = C s ∧
      Qi ℝ 1 H ∧ Qu L H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ K) ∧
      Qm (𝓡 3) (𝓡 3) 1 A (ball 0 (2 * ρ)) ∧
      (∀ y ∈ closedBall (0 : lQ) ρ, ‖fderiv ℝ (e ∘ A) y‖ ≤ K) ∧
      (∀ q : M, dist (e q) (e (C s)) < δ →
        ‖H (e q)‖ < ρ / 4 ∧ A (H (e q)) = q) ∧
      ∀ t ∈ Ioo (s - η) (s + η),
        H (e (C t)) = (t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j ∧
        A ((t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j) = C t := by
  obtain ⟨T, P, hP0, hP, czK⟩ := jsK e he hinj (C s)
  let c := fun t : ℝ => T (e (C t) - e (C s))
  have hc : Qi ℝ ∞ c :=
    T.contDiff.comp ((he.comp hC).contDiff.sub contDiff_const)
  have hcs : c s = 0 := by simp [c]
  have hPC : (P ∘ c) =ᶠ[𝓝 s] C := hC.continuous.continuousAt.eventually czK
  have hcne : deriv c s ≠ 0 := by
    intro hz
    apply l7
    have t4T : Qn (𝓡 3) (𝓡 3) ∞ P (c s) := hcs.symm ▸ hP
    have hh := congrArg (fun L : ℝ →L[ℝ] lQ => L 1)
      (mfderiv_comp s (t4T.mdifferentiableAt (by simp))
        (hc.contMDiff.contMDiffAt.mdifferentiableAt (by simp)))
    rw [hPC.mfderiv_eq] at hh
    rw [mfderiv_eq_fderiv] at hh
    change jV C s =
      mfderiv (𝓡 3) (𝓡 3) P (c s) ((fderiv ℝ c s) 1) at hh
    rwa [fderiv_apply_one_eq_deriv, hz, map_zero] at hh
  obtain ⟨j, J, E, hJ, hsJ, _, bmz, hE0, hmap, hE, k5e, mJ, _⟩ :=
    opB isOpen_univ (mem_univ s) hc.contDiffOn hcne
  have hsrc : (0 : lQ) ∈ E.source := hcs ▸ bmz
  have bqq : E (0 : lQ) = 0 := by
    have h := mJ s hsJ
    simpa only [hcs, sub_self, zero_smul] using h
  have oqv : E.symm (0 : lQ) = 0 := by
    simpa only [bqq] using E.left_inv hsrc
  let coordinate := fun y : Qa ℝ (Fin N) => E (T (y - e (C s)))
  have jU : Qq ℝ 1 coordinate (e (C s)) := by
    have k5f : Qq ℝ ∞ E (T (e (C s) - e (C s))) := by
      simpa only [sub_self, map_zero] using (hE.contDiffAt (E.open_source.mem_nhds hsrc))
    exact (k5f.comp (e (C s))
      (T.contDiff.contDiffAt.comp (e (C s)) (contDiffAt_id.sub contDiffAt_const))).of_le
        (by simp)
  obtain ⟨H, L, hH, hHD, aYL⟩ := aLT.h5r jU
  have zO : Qu L H := lipschitzWith_of_nnnorm_fderiv_le
    (hH.differentiable one_ne_zero) (fun y => by exact_mod_cast hHD y)
  have hH0 : H (e (C s)) = 0 := by
    rw [aYL.self_of_nhds]
    simpa only [coordinate, sub_self, map_zero] using bqq
  let A := P ∘ E.symm
  have hA0 : A 0 = C s := by simp only [A, Function.comp_apply, oqv, hP0]
  have hA : Qn (𝓡 3) (𝓡 3) ∞ A 0 := by
    have hPs : Qn (𝓡 3) (𝓡 3) ∞ P (E.symm 0) := oqv.symm ▸ hP
    exact hPs.comp 0 (k5e.contDiffAt (E.open_target.mem_nhds hE0)).contMDiffAt
  obtain ⟨W, hW, hAW⟩ :=
    (contMDiffAt_iff_contMDiffOn_nhds (by simp)).mp (hA.of_le (by simp : 1 ≤ ∞))
  have heA : Qq ℝ ∞ (e ∘ A) 0 :=
    contMDiffAt_iff_contDiffAt.mp (he.contMDiffAt.comp 0 hA)
  let K0 := ‖fderiv ℝ (e ∘ A) 0‖ + 1
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  have hKn : ∀ᶠ y in 𝓝 (0 : lQ), ‖fderiv ℝ (e ∘ A) y‖ < K0 :=
    ((heA.fderiv_right (m := 0) (by simp)).continuousAt.norm).eventually
      (Iio_mem_nhds (by dsimp only [K0]; linarith))
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (inter_mem hW hKn)
  let ρ := r / 3
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have h6d : Qm (𝓡 3) (𝓡 3) 1 A (ball 0 (2 * ρ)) :=
    hAW.mono (fun y hy => (hrW (ball_subset_ball
      (show 2 * ρ ≤ r by dsimp only [ρ]; linarith) hy)).1)
  have hAD (y : lQ) (hy : y ∈ closedBall 0 ρ) :
      ‖fderiv ℝ (e ∘ A) y‖ ≤ K0 :=
    (hrW ((closedBall_subset_ball (by dsimp only [ρ]; linarith)) hy)).2.le
  have dyK : Qg (fun q : M => T (e q - e (C s))) :=
    T.continuous.comp (he.continuous.sub continuous_const)
  have k5g : ∀ᶠ q in 𝓝 (C s), T (e q - e (C s)) ∈ E.source := by
    apply dyK.continuousAt.preimage_mem_nhds
    simpa only [sub_self, map_zero] using E.open_source.mem_nhds hsrc
  have yQ : ∀ᶠ q in 𝓝 (C s), A (H (e q)) = q := by
    filter_upwards [he.continuous.continuousAt.eventually aYL, czK, k5g]
      with q hh hq jtz
    rw [hh]
    change P (E.symm (E (T (e q - e (C s))))) = q
    rw [E.left_inv jtz, hq]
  have dx4 : ∀ᶠ y in 𝓝 (e (C s)), ∀ q : M, e q = y → A (H (e q)) = q := by
    rw [hemb.isInducing.nhds_eq_comap (C s), Filter.eventually_comap] at yQ
    exact yQ
  have cQ : ∀ᶠ y in 𝓝 (e (C s)), ‖H y‖ < ρ / 4 := by
    have hh : ‖H (e (C s))‖ < ρ / 4 := by rw [hH0, norm_zero]; positivity
    exact hH.continuous.continuousAt.norm.eventually (Iio_mem_nhds hh)
  obtain ⟨δ, hδ, k3T⟩ := Metric.mem_nhds_iff.mp (dx4.and cQ)
  have htarget : ∀ᶠ t in 𝓝 s,
      H (e (C t)) = (t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j ∧
        A ((t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j) = C t := by
    filter_upwards [hJ.mem_nhds hsJ, (he.continuous.comp hC.continuous).continuousAt.eventually
      aYL, hPC] with t ht hHt hPt
    have hXt : E (c t) = (t - s) • EuclideanSpace.basisFun (Fin 3) ℝ j := mJ t ht
    constructor
    · dsimp only [Function.comp_apply] at hHt
      rw [hHt]
      exact hXt
    · rw [← hXt]
      change P (E.symm (E (c t))) = C t
      rw [E.left_inv (hmap ht)]
      exact hPt
  obtain ⟨η, hη, eql⟩ := Metric.mem_nhds_iff.mp htarget
  let K := (L : ℝ) + K0 + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨j, H, A, L, ρ, δ, η, K, hρ, hδ, hη, hK, hH0, hA0,
    hH, zO, ?_, h6d, ?_, ?_, ?_⟩
  · intro y
    exact (hHD y).trans (by dsimp only [K]; linarith)
  · intro y hy
    exact (hAD y hy).trans (by dsimp only [K]; linarith [L.coe_nonneg])
  · intro q hq
    have hh := k3T (show e q ∈ ball (e (C s)) δ from hq)
    exact ⟨hh.2, hh.1 q rfl⟩
  · intro t ht
    apply eql
    rw [mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
end PoincareMT.avb
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
theorem t3o {b : ℝ} (hb : 1 < b) (hb2 : b < 2)
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (f : aW → ℝ) (hf : Integrable f) {U : Set aW} (hU : IsOpen U)
    {R : ℝ} (hfs : Function.support f ⊆ closedBall (0 : aW) R)
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single i 1)))
    (heq : ∀ φ : 𝓢(aW, ℝ), HasCompactSupport φ → tsupport φ ⊆ U →
      (∑ i : Fin 2, ⟪d i, (∂_{EuclideanSpace.single i (1 : ℝ)} φ).toLp 2 volume⟫_ℝ) =
        -(∫ z, f z * φ z))
    {p : aW} (hp : p ∈ U) :
    ∃ r > 0, closedBall p r ⊆ U ∧ ∃ A ≥ 0, ∃ C > 0, ∀ x ∈ ball p r,
      Integrable (fun w => |f w| * ‖w - x‖ ^ (1 - b)) →
      IntegrableOn (fun z => ‖z - x‖ ^ (-b) * (∑ i : Fin 2, |d i z|)) (ball p r) ∧
      (∫ z in ball p r, ‖z - x‖ ^ (-b) * (∑ i : Fin 2, |d i z|)) ≤
        A + C * ∫ w, |f w| * ‖w - x‖ ^ (1 - b) := by
  let e := orthonormalBasisOneI.repr
  let W : ℂ → ℂ := fun z => (d 0 (e z) : ℂ) - I * (d 1 (e z) : ℂ)
  let h : ℂ → ℂ := fun z => (2 : ℂ)⁻¹ * (f (e z) : ℂ)
  let k : ℝ := ‖(2 : ℂ)⁻¹‖
  have hk : 0 < k := norm_pos_iff.mpr (inv_ne_zero (by norm_num))
  have hd (i : Fin 2) : LocallyIntegrable (fun z : ℂ => (d i (e z) : ℂ)) volume :=
    ((Lp.memLp (d i)).comp_measurePreserving
      orthonormalBasisOneI.measurePreserving_repr).ofReal.locallyIntegrable (by norm_num)
  have hW : LocallyIntegrable W volume := by
    simpa +instances only [W, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using!
      (hd 0).sub ((hd 1).smul I)
  have hfc : Integrable h :=
    ((orthonormalBasisOneI.measurePreserving_repr.integrable_comp_emb
      e.toHomeomorph.measurableEmbedding |>.mpr hf).ofReal).const_mul _
  have hhc : Function.support h ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    have hfz : f (e z) ≠ 0 := by
      intro hzero
      apply hz
      simp only [h, hzero, ofReal_zero, mul_zero]
    have hzR := hfs hfz
    simpa only [mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map] using hzR
  have hpC : e.symm p ∈ e ⁻¹' U := by
    change e (e.symm p) ∈ U
    simpa only [e.apply_symm_apply] using hp
  obtain ⟨r0, hr0, A, hA, C, hC, oR⟩ :=
    t24 hb hb2 hW hfc hhc (hU.preimage e.continuous)
      (opG u d f hf hw heq) hpC
  obtain ⟨s, hs, hps⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  let r := min r0 s / 2
  have hr : 0 < r := by dsimp only [r]; positivity
  have cPZ : r ≤ r0 := by
    have hmin := min_le_left r0 s
    dsimp only [r]
    linarith
  have hrs : r ≤ s := by
    have hmin := min_le_right r0 s
    dsimp only [r]
    linarith
  refine ⟨r, hr, (closedBall_subset_closedBall hrs).trans hps,
    2 * A, by positivity, 2 * C * k, by positivity, ?_⟩
  intro x hx fad
  have hxC : e.symm x ∈ ball (e.symm p) r0 := by
    rw [mem_ball, e.symm.isometry.dist_eq]
    exact (mem_ball.mp hx).trans_le cPZ
  have op5 (z : ℂ) : ‖h z‖ * ‖z - e.symm x‖ ^ (1 - b) =
      k * (|f (e z)| * ‖e z - x‖ ^ (1 - b)) := by
    have hn : ‖e z - x‖ = ‖z - e.symm x‖ := by
      simpa only [dist_eq_norm, e.apply_symm_apply] using e.isometry.dist_eq z (e.symm x)
    rw [hn]
    simp only [h, k, norm_mul, norm_real, Real.norm_eq_abs]
    ring
  have hwc : Integrable (fun z : ℂ => ‖h z‖ * ‖z - e.symm x‖ ^ (1 - b)) := by
    have hi := orthonormalBasisOneI.measurePreserving_repr.integrable_comp_emb
      e.toHomeomorph.measurableEmbedding |>.mpr fad
    exact (hi.const_mul k).congr (ae_of_all _ fun z => (op5 z).symm)
  have t3p : (∫ z : ℂ, ‖h z‖ * ‖z - e.symm x‖ ^ (1 - b)) =
      k * ∫ z : aW, |f z| * ‖z - x‖ ^ (1 - b) := by
    simp_rw [op5]
    rw [integral_const_mul]
    congr 1
    exact orthonormalBasisOneI.measurePreserving_repr.integral_comp
      e.toHomeomorph.measurableEmbedding (fun z => |f z| * ‖z - x‖ ^ (1 - b))
  obtain ⟨hWi, hWb⟩ := oR (e.symm x) hxC hwc
  let G : aW → ℝ := fun z =>
    ‖z - x‖ ^ (-b) * ‖(d 0 z : ℂ) - I * (d 1 z : ℂ)‖
  have c9N (z : ℂ) : G (e z) = ‖e.symm x - z‖ ^ (-b) * ‖W z‖ := by
    have hn : ‖e z - x‖ = ‖e.symm x - z‖ := by
      simpa only [dist_eq_norm, e.apply_symm_apply, norm_sub_rev] using
        e.isometry.dist_eq z (e.symm x)
    simp only [G, W, hn]
  have hGi : IntegrableOn G (ball p r0) := by
    rw [← orthonormalBasisOneI.measurePreserving_repr.integrableOn_comp_preimage
      e.toHomeomorph.measurableEmbedding, e.preimage_ball]
    exact hWi.congr (ae_of_all _ fun z => (c9N z).symm)
  have aQ4 : (∫ z in ball p r0, G z) =
      ∫ z in ball (e.symm p) r0, ‖e.symm x - z‖ ^ (-b) * ‖W z‖ := by
    have hh := (orthonormalBasisOneI.measurePreserving_repr.restrict_preimage_emb
      e.toHomeomorph.measurableEmbedding (ball p r0)).integral_comp
        e.toHomeomorph.measurableEmbedding G
    rw [e.preimage_ball] at hh
    exact hh.symm.trans (integral_congr_ae (ae_of_all _ c9N))
  have hG0 (z : aW) : 0 ≤ G z := by dsimp only [G]; positivity
  have c9O := hGi.mono_set (ball_subset_ball cPZ)
  have a1t : (∫ z in ball p r, G z) ≤
      A + C * (k * ∫ w, |f w| * ‖w - x‖ ^ (1 - b)) := by
    refine (setIntegral_mono_set hGi (ae_of_all _ hG0)
      (ball_subset_ball cPZ).eventuallyLE).trans ?_
    rw [aQ4]
    exact hWb.trans_eq (by rw [t3p])
  have hpoint (z : aW) : ‖z - x‖ ^ (-b) * (∑ i : Fin 2, |d i z|) ≤ 2 * G z := by
    let w : ℂ := (d 0 z : ℂ) - I * (d 1 z : ℂ)
    have h0 : |d 0 z| ≤ ‖w‖ := by
      simpa only [w, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im,
        zero_mul, one_mul, sub_self, sub_zero] using abs_re_le_norm w
    have h1 : |d 1 z| ≤ ‖w‖ := by
      simpa only [w, sub_im, ofReal_im, mul_im, I_re, I_im, ofReal_re,
        zero_mul, one_mul, zero_add, zero_sub, abs_neg] using abs_im_le_norm w
    have hh := mul_le_mul_of_nonneg_left (add_le_add h0 h1)
      (Real.rpow_nonneg (norm_nonneg (z - x)) (-b))
    simpa only [Fin.sum_univ_two, G, w, mul_add, two_mul] using hh
  have hi : IntegrableOn (fun z => ‖z - x‖ ^ (-b) * (∑ i : Fin 2, |d i z|))
      (ball p r) := by
    apply (c9O.const_mul 2).mono'
    · have hm : Measurable (fun z : aW => ‖z - x‖ ^ (-b)) := by fun_prop
      simpa +instances only [Real.norm_eq_abs, Pi.mul_apply] using! (hm.aestronglyMeasurable.mul
        (Finset.aestronglyMeasurable_fun_sum _
          fun i _ => (Lp.aestronglyMeasurable (d i)).norm)).restrict
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpoint z
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z in ball p r, 2 * G z :=
      integral_mono_ae hi (c9O.const_mul 2) (ae_of_all _ hpoint)
    _ = 2 * ∫ z in ball p r, G z := integral_const_mul _ _
    _ ≤ 2 * (A + C * (k * ∫ w, |f w| * ‖w - x‖ ^ (1 - b))) :=
      mul_le_mul_of_nonneg_left a1t (by norm_num)
    _ = _ := by ring
theorem t3q {b ρ : ℝ} (hb : 1 < b) (hρ : 0 < ρ) :
    ∃ K ≥ 0, ∀ (x : aW) (u : Lp ℝ 2 (volume : Measure aW)),
      IntegrableOn (fun z => ‖z - x‖ ^ (-b) * |u z|) (closedBall x ρ)ᶜ ∧
      (∫ z in (closedBall x ρ)ᶜ, ‖z - x‖ ^ (-b) * |u z|) ≤ K + ‖u‖ ^ 2 := by
  let P : aW → ℝ := fun z => ‖z‖ ^ (-2 * b)
  have hPi : IntegrableOn P (closedBall (0 : aW) ρ)ᶜ := by
    let radial : ℝ → ℝ := (Ioi ρ).indicator (fun r => r ^ (-2 * b))
    have hbase : Integrable ((Ioi ρ).indicator (fun r : ℝ => r ^ (1 - 2 * b))) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1) hρ).integrable_indicator
        measurableSet_Ioi
    have hrad : Integrable (fun z : aW => radial ‖z‖) := by
      rw [integrable_fun_norm_addHaar volume]
      apply hbase.integrableOn.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hρr : ρ < r
      · simp only [radial, mem_Ioi, indicator, hρr, ↓reduceIte,
          finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, pow_one, smul_eq_mul]
        rw [show 1 - 2 * b = 1 + (-2 * b) by ring, Real.rpow_add hr, Real.rpow_one]
      · simp only [radial, indicator, mem_Ioi, hρr, ↓reduceIte, smul_zero]
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    apply hrad.congr
    filter_upwards [] with z
    simp only [radial, P, indicator, mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_Ioi]
  let K := ∫ z in (closedBall (0 : aW) ρ)ᶜ, P z
  have hK : 0 ≤ K := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _
  refine ⟨K, hK, ?_⟩
  intro x u
  let k : aW → ℝ := (closedBall (0 : aW) ρ)ᶜ.indicator P
  have hk : Integrable k := hPi.integrable_indicator isClosed_closedBall.measurableSet.compl
  have hshift : Integrable (fun z => k (z - x)) :=
    (measurePreserving_sub_right volume x).integrable_comp_emb
      (Homeomorph.subRight x).measurableEmbedding |>.mpr hk
  have op6 (z : aW) : k (z - x) =
      (closedBall x ρ)ᶜ.indicator (fun w => ‖w - x‖ ^ (-2 * b)) z := by
    simp only [k, P, indicator, mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero]
  have hwi : IntegrableOn (fun z => ‖z - x‖ ^ (-2 * b)) (closedBall x ρ)ᶜ := by
    rw [← integrable_indicator_iff isClosed_closedBall.measurableSet.compl]
    exact hshift.congr (ae_of_all _ op6)
  have t3r : (∫ z in (closedBall x ρ)ᶜ, ‖z - x‖ ^ (-2 * b)) = K := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    calc
      _ = ∫ z, k (z - x) := integral_congr_ae (ae_of_all _ fun z => (op6 z).symm)
      _ = ∫ z, k z := integral_sub_right_eq_self k x
      _ = K := integral_indicator isClosed_closedBall.measurableSet.compl
  have hui := (Lp.memLp u).integrable_sq
  have hbound (z : aW) : ‖z - x‖ ^ (-b) * |u z| ≤
      ‖z - x‖ ^ (-2 * b) + u z ^ 2 := by
    have hs : (‖z - x‖ ^ (-b)) ^ 2 = ‖z - x‖ ^ (-2 * b) := by
      rw [← Real.rpow_natCast (‖z - x‖ ^ (-b)) 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    nlinarith [sq_nonneg (‖z - x‖ ^ (-b) - |u z|), sq_abs (u z)]
  have hi : IntegrableOn (fun z => ‖z - x‖ ^ (-b) * |u z|) (closedBall x ρ)ᶜ := by
    apply (hwi.add hui.integrableOn).mono'
    · have hm : Measurable (fun z : aW => ‖z - x‖ ^ (-b)) := by fun_prop
      simpa +instances only [Pi.mul_apply, Real.norm_eq_abs] using!
        (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u).norm).restrict
    · filter_upwards [] with z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hbound z
  refine ⟨hi, ?_⟩
  have hsum : IntegrableOn (fun z => ‖z - x‖ ^ (-2 * b) + u z ^ 2)
      (closedBall x ρ)ᶜ := by
    simpa +instances only [Pi.add_apply] using! hwi.add hui.integrableOn
  calc
    _ ≤ ∫ z in (closedBall x ρ)ᶜ, ‖z - x‖ ^ (-2 * b) + u z ^ 2 :=
      integral_mono_ae hi hsum (ae_of_all _ hbound)
    _ = K + ∫ z in (closedBall x ρ)ᶜ, u z ^ 2 := by
      rw [integral_add hwi hui.integrableOn, t3r]
    _ ≤ K + ∫ z, u z ^ 2 := add_le_add le_rfl
      (setIntegral_le_integral hui (ae_of_all _ fun z => sq_nonneg (u z)))
    _ = _ := by rw [bOV.fJE]
end PoincareMT.avb
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PoincareMT.avb
open Classical in
private theorem t5q
    {X Y : Type*} [Qb X] [Qb Y]
    [CompactSpace X] [T2Space Y] (h : X ≃ₜ Y) (A : Set X) (hA : IsClosed A)
    (L : X → Y) (hL : Qh L A) (cW : EqOn L h (frontier A))
    (hinj : InjOn L A) (himage : L '' A = h '' A) :
    ∃ H : X ≃ₜ Y, ∀ x, H x = if x ∈ A then L x else h x := by
  classical
  let F : X → Y := A.piecewise L h
  have hc : Qg F := continuous_piecewise cW
    (by rwa [hA.closure_eq]) h.continuous.continuousOn
  have hi : Function.Injective F := by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact hinj hx hy (by simp only [F, piecewise, hx, hy, ↓reduceIte] at hxy; exact hxy)
    · have he : L x = h y := by
        simpa only [F, piecewise, hx, hy, ↓reduceIte] using hxy
      have hm : h y ∈ h '' A := himage ▸ (he ▸ mem_image_of_mem L hx)
      obtain ⟨z, hz, hzy⟩ := hm
      exact (hy (h.injective hzy ▸ hz)).elim
    · have he : h x = L y := by
        simpa only [F, piecewise, hx, hy, ↓reduceIte] using hxy
      have hm : h x ∈ h '' A := himage ▸ (he.symm ▸ mem_image_of_mem L hy)
      obtain ⟨z, hz, hzx⟩ := hm
      exact (hx (h.injective hzx ▸ hz)).elim
    · exact h.injective (by simpa only [F, piecewise, hx, hy, ↓reduceIte] using hxy)
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := h.surjective y
    by_cases hx : x ∈ A
    · have hm : h x ∈ L '' A := himage.symm ▸ mem_image_of_mem h hx
      obtain ⟨z, hz, he⟩ := hm
      exact ⟨z, by simpa only [F, piecewise, hz, ↓reduceIte] using he⟩
    · exact ⟨x, by simp only [F, piecewise, hx, ↓reduceIte]⟩
  let H : X ≃ₜ Y := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hi, hs⟩) hc
  exact ⟨H, fun _ => rfl⟩
open Classical in
def eMn (A : Set q9) (q : q9 → ℝ)
    (s : ℝ → q9) (E : Qr q9 ℝ)
    (f : q9 → q9) (z : q9) : q9 :=
  if z ∈ A then E.symm (AffineMap.lineMap (E (f (s 0))) (E (f (s 1))) (q z)) else f z
private theorem oqJ
    (E : Qr q9 ℝ) (hconv : Convex ℝ E.target)
    {u v : q9} (hu : u ∈ E.source) (hv : v ∈ E.source)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (E u) (E v) t ∈ E.target :=
  hconv.mapsTo_lineMap (E.map_source hu) (E.map_source hv) ht
theorem t5r
    (A : Set q9) (hA : IsClosed A)
    (q : q9 → ℝ) (s : ℝ → q9)
    (hq : Qh q A) (hs : Qh s (Icc (0 : ℝ) 1))
    (hqA : MapsTo q A (Icc (0 : ℝ) 1))
    (hsA : MapsTo s (Icc (0 : ℝ) 1) A)
    (hqs : ∀ t ∈ Icc (0 : ℝ) 1, q (s t) = t)
    (hsq : ∀ z ∈ A, s (q z) = z)
    (cW : ∀ z ∈ frontier A, q z = 0 ∨ q z = 1)
    (E : Qr q9 ℝ) (hconv : Convex ℝ E.target)
    (h : q9 ≃ₜ q9) (hcap : MapsTo h A E.source) :
    ∃ H : q9 ≃ₜ q9, ∀ z, H z = eMn A q s E h z := by
  classical
  have hs0 : s 0 ∈ A := hsA (by norm_num)
  have hs1 : s 1 ∈ A := hsA (by norm_num)
  let f : ℝ → ℝ := fun t => E (h (s t))
  have hfc : Qh f (Icc (0 : ℝ) 1) :=
    E.continuousOn.comp (h.continuous.comp_continuousOn hs) (hcap.comp hsA)
  have hfi : InjOn f (Icc (0 : ℝ) 1) := by
    intro t ht u hu heq
    have he := h.injective (E.injOn (hcap (hsA ht)) (hcap (hsA hu)) heq)
    simpa only [hqs t ht, hqs u hu] using congrArg q he
  have rP : f 0 ≠ f 1 := fun he =>
    (by norm_num : (0 : ℝ) ≠ 1) (hfi (by norm_num) (by norm_num) he)
  have himage : f '' Icc (0 : ℝ) 1 = uIcc (f 0) (f 1) := by
    rcases hfc.strictMonoOn_of_injOn_Icc' (by norm_num) hfi with hm | hm
    · rw [hfc.image_Icc_of_monotoneOn (by norm_num) hm.monotoneOn,
        uIcc_of_le (hm.monotoneOn (by norm_num) (by norm_num) (by norm_num))]
    · rw [hfc.image_Icc_of_antitoneOn (by norm_num) hm.antitoneOn,
        uIcc_of_ge (hm.antitoneOn (by norm_num) (by norm_num) (by norm_num))]
  let L : q9 → q9 := fun z => E.symm
    (AffineMap.lineMap (f 0) (f 1) (q z))
  have hLt (z : q9) (hz : z ∈ A) :
      AffineMap.lineMap (f 0) (f 1) (q z) ∈ E.target :=
    oqJ E hconv (hcap hs0) (hcap hs1) (hqA hz)
  have hLc : Qh L A :=
    E.symm.continuousOn.comp (AffineMap.lineMap_continuous.comp_continuousOn hq) hLt
  have hLf : EqOn L h (frontier A) := by
    intro z hz
    have hzA : z ∈ A := hA.closure_eq ▸ frontier_subset_closure hz
    have he := hsq z hzA
    rcases cW z hz with hzq | hzq <;>
      dsimp only [L] <;> rw [hzq] at he ⊢
    · rw [AffineMap.lineMap_apply_zero]
      exact (E.left_inv (hcap hs0)).trans (congrArg h he)
    · rw [AffineMap.lineMap_apply_one]
      exact (E.left_inv (hcap hs1)).trans (congrArg h he)
  have hLi : InjOn L A := by
    intro z hz w hw he
    have heq := (E.symm.injOn (hLt z hz) (hLt w hw)) he
    have hqeq := AffineMap.lineMap_injective ℝ rP heq
    exact (hsq z hz).symm.trans ((congrArg s hqeq).trans (hsq w hw))
  have eMu : L '' A = h '' A := by
    have t5s : q '' A = Icc (0 : ℝ) 1 := by
      apply Subset.antisymm hqA.image_subset
      intro t ht
      exact ⟨s t, hsA ht, hqs t ht⟩
    have bSy : s '' Icc (0 : ℝ) 1 = A := by
      apply Subset.antisymm hsA.image_subset
      intro z hz
      exact ⟨q z, hqA hz, hsq z hz⟩
    calc
      _ = E.symm '' (AffineMap.lineMap (f 0) (f 1) '' (q '' A)) := by
        simp only [image_image, L]
      _ = E.symm '' uIcc (f 0) (f 1) := by
        rw [t5s, ← segment_eq_image_lineMap, segment_eq_uIcc]
      _ = E.symm '' (f '' Icc (0 : ℝ) 1) := by rw [himage]
      _ = (fun t => h (s t)) '' Icc (0 : ℝ) 1 := by
        rw [image_image]
        exact image_congr (fun t ht => E.left_inv (hcap (hsA ht)))
      _ = _ := by rw [← image_image, bSy]
  obtain ⟨H, hH⟩ := t5q h A hA L hLc hLf hLi eMu
  exact ⟨H, hH⟩
set_option maxHeartbeats 1200000 in
theorem oqK
    (A : Set q9) (hA : IsClosed A)
    (q : q9 → ℝ) (s : ℝ → q9)
    (hq : Qh q A) (hqA : MapsTo q A (Icc (0 : ℝ) 1))
    (hsA : MapsTo s (Icc (0 : ℝ) 1) A)
    (hsq : ∀ z ∈ A, s (q z) = z)
    (cW : ∀ z ∈ frontier A, q z = 0 ∨ q z = 1)
    (E : Qr q9 ℝ) (hconv : Convex ℝ E.target) :
    Qh (fun p : C(q9, q9) × q9 =>
      eMn A q s E p.1 p.2)
      ({f : C(q9, q9) | MapsTo f A E.source} ×ˢ univ) := by
  classical
  let V : Set C(q9, q9) := {f | MapsTo f A E.source}
  let D : Set (C(q9, q9) × q9) := Prod.snd ⁻¹' A
  let L (p : C(q9, q9) × q9) :=
    E.symm (AffineMap.lineMap (E (p.1 (s 0))) (E (p.1 (s 1))) (q p.2))
  have hs0 : s 0 ∈ A := hsA (by norm_num)
  have hs1 : s 1 ∈ A := hsA (by norm_num)
  have hD : IsClosed D := hA.preimage continuous_snd
  have h0 : Qh (fun p : C(q9, q9) × q9 => E (p.1 (s 0)))
      (V ×ˢ A) := E.continuousOn.comp
        ((continuous_eval_const (s 0)).comp continuous_fst).continuousOn (fun p hp => hp.1 hs0)
  have h1 : Qh (fun p : C(q9, q9) × q9 => E (p.1 (s 1)))
      (V ×ˢ A) := E.continuousOn.comp
        ((continuous_eval_const (s 1)).comp continuous_fst).continuousOn (fun p hp => hp.1 hs1)
  have hq' : Qh (fun p : C(q9, q9) × q9 => q p.2)
      (V ×ˢ A) := hq.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hLc : Qh L (V ×ˢ A) := E.symm.continuousOn.comp
    (AffineMap.lineMap_continuous_uncurry.comp_continuousOn (h0.prodMk (h1.prodMk hq')))
    (fun p hp => oqJ E hconv (hp.1 hs0) (hp.1 hs1) (hqA hp.2))
  have hLf : ∀ p ∈ (V ×ˢ univ) ∩ frontier D, L p = p.1 p.2 := by
    intro p hp
    have hz : p.2 ∈ frontier A := continuous_snd.frontier_preimage_subset A hp.2
    have hzA : p.2 ∈ A := hA.closure_eq ▸ frontier_subset_closure hz
    have he := hsq p.2 hzA
    rcases cW p.2 hz with hzq | hzq <;>
      dsimp only [L] <;> rw [hzq] at he ⊢
    · rw [AffineMap.lineMap_apply_zero]
      exact (E.left_inv (hp.1.1 hs0)).trans (congrArg p.1 he)
    · rw [AffineMap.lineMap_apply_one]
      exact (E.left_inv (hp.1.1 hs1)).trans (congrArg p.1 he)
  have hpart : (V ×ˢ univ) ∩ closure D = V ×ˢ A := by
    rw [hD.closure_eq]
    ext p
    simp only [D, mem_inter_iff, mem_prod, mem_univ, and_true, mem_preimage]
  have hh := ContinuousOn.piecewise (t := D) hLf (hpart ▸ hLc)
    (continuous_eval.continuousOn : Qh
      (fun p : C(q9, q9) × q9 => p.1 p.2) ((V ×ˢ univ) ∩ closure Dᶜ))
  exact hh
set_option maxHeartbeats 1200000 in
theorem t4o
    (A : Set q9) (hA : IsClosed A)
    (q : q9 → ℝ) (s : ℝ → q9)
    (hq : Qh q A) (hs : Qh s (Icc (0 : ℝ) 1))
    (hqA : MapsTo q A (Icc (0 : ℝ) 1))
    (hsA : MapsTo s (Icc (0 : ℝ) 1) A)
    (hqs : ∀ t ∈ Icc (0 : ℝ) 1, q (s t) = t)
    (hsq : ∀ z ∈ A, s (q z) = z)
    (cW : ∀ z ∈ frontier A, q z = 0 ∨ q z = 1)
    (E : Qr q9 ℝ) (hconv : Convex ℝ E.target)
    (β : C(q9, q9)) (hβ : czF β)
    (hcap : MapsTo β A E.source) :
    ∃ B : C(q9, q9), czF B ∧
      ∀ z, B z = eMn A q s E β z := by
  let V : Set C(q9, q9) := {f | MapsTo f A E.source}
  let H : Set C(q9, q9) := range (fun h : q9 ≃ₜ q9 =>
    (⟨h, h.continuous⟩ : C(q9, q9)))
  let T : C(q9, q9) → C(q9, q9) := fun f =>
    ContinuousMap.mkD (eMn A q s E f) β
  have hV : IsOpen V := ContinuousMap.isOpen_setOfPred_mapsTo hA.isCompact E.open_source
  have hTc : Qh T V := ContinuousMap.continuousOn_mkD_of_uncurry _ β
    (oqK A hA q s hq hqA hsA hsq cW E hconv)
  have hfun (f : C(q9, q9)) (hf : f ∈ V) :
      Qg (eMn A q s E f) := by
    have hh := oqK A hA q s hq hqA hsA hsq cW E hconv
    exact hh.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hf, mem_univ _⟩)
  have himage : T β ∈ closure (T '' (H ∩ V)) := by
    apply mem_closure_image ((hTc β hcap).continuousAt (hV.mem_nhds hcap))
    exact (mem_closure_iff_nhds.mpr (by
      intro U hU
      obtain ⟨f, hfU, hfH⟩ := mem_closure_iff_nhds.mp hβ _ (inter_mem hU (hV.mem_nhds hcap))
      exact ⟨f, hfU.1, hfH, hfU.2⟩))
  have hsub : T '' (H ∩ V) ⊆ H := by
    rintro _ ⟨f, ⟨⟨h, rfl⟩, hfV⟩, rfl⟩
    obtain ⟨h', hh'⟩ := t5r A hA q s hq hs hqA hsA hqs hsq
      cW E hconv h hfV
    refine ⟨h', ?_⟩
    apply ContinuousMap.ext
    intro z
    change h' z = ContinuousMap.mkD (eMn A q s E h) β z
    have hhc : Qg (eMn A q s E h) := by
      simpa only [ContinuousMap.coe_mk] using hfun ⟨h, h.continuous⟩ hfV
    rw [ContinuousMap.mkD_of_continuous hhc]
    exact hh' z
  refine ⟨T β, (closure_mono hsub) himage, ?_⟩
  intro z
  change ContinuousMap.mkD (eMn A q s E β) β z = _
  rw [ContinuousMap.mkD_of_continuous (hfun β hcap)]
  rfl
end PoincareMT.avb
end
end
section
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology SchwartzMap LineDeriv InnerProductSpace
namespace PoincareMT.avb
open Classical in
private theorem opU {E : Type*} [Qo E]
    {Z : Set aW} (hZ : Qv Z) {f g : aW → E}
    (hf : MemLp f 2 (volume.restrict Z))
    (hg : MemLp g 2 (volume.restrict n7)) :
    MemLp (Z.piecewise f g) 2 (volume.restrict n7) := by
  classical
  apply MemLp.piecewise hZ _ (hg.restrict Zᶜ)
  apply hf.mono_measure
  rw [Measure.restrict_restrict hZ]
  exact Measure.restrict_mono_set volume inter_subset_left
open Classical in
private theorem t3a {Z : Set aW} (hZ : Qv Z)
    (hZD : Z ⊆ n7) {f g : aW → ℝ}
    (hf : IntegrableOn f Z) (hg : IntegrableOn g n7) :
    (∫ z in n7, Z.piecewise f g z) =
      (∫ z in Z, f z) + (∫ z in n7, g z) - ∫ z in Z, g z := by
  classical
  have hh := integral_piecewise (μ := volume.restrict n7) hZ
    (hf.restrict (t := n7)) (hg.integrableOn (s := Zᶜ))
  rw [Measure.restrict_restrict_of_subset hZD, Measure.restrict_restrict hZ.compl,
    inter_comm Zᶜ n7, ← Set.sdiff_eq n7 Z,
    setIntegral_sdiff hZ hg hZD] at hh
  rw [hh]
  ring
private theorem jtn {N : ℕ}
    (U : Lp (Qa ℝ (Fin N)) 2 (volume.restrict n7))
    {u : aW → Qa ℝ (Fin N)}
    (hu : U =ᵐ[volume.restrict n7] u) (j : Fin N) (test : 𝓢(aW, ℝ)) :
    ⟪bmx U j, cHr test⟫_ℝ =
      ∫ z in n7, u z j * test z := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cHp U j, hu,
    ((test.memLp 2 volume).restrict n7).coeFn_toLp] with z hz hu' ht
  simp only [cHr, hz, hu', ht, Real.inner_apply]
private theorem opV (B : Lp ℝ 2 aER)
    {b : ℝ → ℝ}
    (hb : a5q B =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)] b)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) :
    ⟪a5q B, d6c test i⟫_ℝ =
      ∫ t in Icc (-Real.pi) Real.pi, b t * b5r test i t := by
  rw [L2.inner_def]
  have ht : d6c test i =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      b5r test i := by
    unfold d6c
    exact MemLp.coeFn_toLp _
  apply integral_congr_ae
  filter_upwards [hb, ht] with t hb' ht'
  simp only [hb', ht', Real.inner_apply]
private theorem opW {N : ℕ} {K : Set aW}
    {u d : aW → Qa ℝ (Fin N)}
    (hu : MemLp u 2 (volume.restrict K)) (hd : MemLp d 2 (volume.restrict K))
    (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
    IntegrableOn (fun z => d z j * test z +
      u z j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) K := by
  have h1 := (hd.eval_piLp j).integrable_mul ((test.memLp 2 volume).restrict K)
  have h2 := (hu.eval_piLp j).integrable_mul
    (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test).memLp 2 volume).restrict K)
  simpa +instances only [Pi.add_apply, Pi.mul_apply, IntegrableOn,
    SchwartzMap.lineDerivOp_apply_eq_fderiv] using! h1.add h2
end PoincareMT.avb
namespace PoincareMT.awE
open avb
variable {M : Type*} [Qb M] {N : ℕ}
  {e : M → Qa ℝ (Fin N)} {gamma : q9 → M}
open Classical in
theorem k30 (F : awE e gamma)
    (he : Qg e) (kN : Qg gamma)
    {Z : Set aW} (hZ : Qt Z) (hZD : Z ⊆ n7)
    (q : aW → M) (d : Fin 2 → aW → Qa ℝ (Fin N))
    (hq : MemLp (fun z => e (q z)) 2 (volume.restrict Z))
    (hd : ∀ i, MemLp (d i) 2 (volume.restrict Z))
    (B : C(q9, q9)) (hB : czF B)
    (alh : ∀ (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N),
      (∫ z in Z, (d i z j - F.derivative i z j) * test z +
        (e (q z) j - e (F.value z) j) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ∫ t in Icc (-Real.pi) Real.pi,
          (e (gamma (B ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j -
            e (gamma (F.parameter
              ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j) *
              b5r test i t) :
    ∃ G : awE e gamma,
      G.parameter = B ∧
      (∀ z ∈ Z, G.value z = q z) ∧ (∀ z ∉ Z, G.value z = F.value z) ∧
      ∀ i, G.derivative i =ᵐ[volume.restrict n7]
        Z.piecewise (d i) (fun z => F.derivative i z) := by
  classical
  let value := Z.piecewise q F.value
  let field (i : Fin 2) := Z.piecewise (d i) (fun z => F.derivative i z)
  have hF : MemLp (fun z => e (F.value z)) 2 (volume.restrict n7) :=
    (Lp.memLp F.bAb).ae_eq F.czJ
  have hv : MemLp (fun z => e (value z)) 2 (volume.restrict n7) := by
    have hh := opU hZ.measurableSet hq hF
    apply hh.ae_eq
    filter_upwards with z
    by_cases hz : z ∈ Z <;> simp [value, hz]
  have hf (i : Fin 2) : MemLp (field i) 2 (volume.restrict n7) :=
    opU hZ.measurableSet (hd i) (Lp.memLp (F.derivative i))
  let U := hv.toLp (fun z => e (value z))
  let D (i : Fin 2) := (hf i).toLp (field i)
  let opX (j : Fin N) : C(q9, ℝ) :=
    ⟨fun z => e (gamma (B z)) j,
      (EuclideanSpace.proj j).continuous.comp (he.comp (kN.comp B.continuous))⟩
  choose boundary fq using fun j => k4k (opX j)
  have htrace (j : Fin N) : bvq (bmx U j)
      (fun i => bmx (D i) j) (a5q (boundary j)) := by
    intro test i
    rw [jtn (D i) (hf i).coeFn_toLp j test,
      jtn U hv.coeFn_toLp j,
      opV (boundary j) (fq j) test i]
    let A := fun z => d i z j * test z +
      e (q z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)
    let C := fun z => F.derivative i z j * test z +
      e (F.value z) j * fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)
    have hAI : IntegrableOn A Z := opW hq (hd i) test i j
    have hCI : IntegrableOn C n7 :=
      opW hF (Lp.memLp (F.derivative i)) test i j
    have hvI : IntegrableOn (fun z => e (value z) j *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) n7 := by
      simpa +instances only [Pi.mul_def, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        IntegrableOn] using! (hv.eval_piLp j).integrable_mul
          (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test).memLp 2 volume).restrict n7)
    have hdI : IntegrableOn (fun z => field i z j * test z) n7 := by
      simpa +instances only [Pi.mul_def, IntegrableOn] using!
        ((hf i).eval_piLp j).integrable_mul ((test.memLp 2 volume).restrict n7)
    simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [← integral_add hdI hvI]
    have aqP : (fun z => field i z j * test z + e (value z) j *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = Z.piecewise A C := by
      funext z
      by_cases hz : z ∈ Z <;> simp [field, value, A, C, hz]
    rw [aqP, t3a hZ.measurableSet hZD hAI hCI]
    have hold := F.d56 j test i
    rw [jtn (F.derivative i) (Filter.EventuallyEq.rfl) j test,
      jtn F.bAb F.czJ j,
      opV (F.boundary j) (F.eqq j) test i] at hold
    have hoD : IntegrableOn (fun z => F.derivative i z j * test z) n7 := by
      simpa +instances only [Pi.mul_def, IntegrableOn] using!
        ((Lp.memLp (F.derivative i)).eval_piLp j).integrable_mul
          ((test.memLp 2 volume).restrict n7)
    have hoV : IntegrableOn (fun z => e (F.value z) j *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) n7 := by
      simpa +instances only [Pi.mul_def, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        IntegrableOn] using! (hF.eval_piLp j).integrable_mul
          (((∂_{EuclideanSpace.basisFun (Fin 2) ℝ i} test).memLp 2 volume).restrict n7)
    simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv] at hold
    rw [← integral_add hoD hoV] at hold
    let bn := fun t => e (gamma (B
      ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j
    let bo := fun t => e (gamma (F.parameter
      ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩)) j
    have hbn : Qg bn := (opX j).continuous.comp
      (Proofs.lT.aDi.continuous.subtype_mk _)
    have hbo : Qg bo := (EuclideanSpace.proj j).continuous.comp
      (he.comp (kN.comp (F.parameter.continuous.comp
        (Proofs.lT.aDi.continuous.subtype_mk _))))
    have hbt : Qg (b5r test i) :=
      (test.continuous.comp Proofs.lT.aDi.continuous).mul
        ((EuclideanSpace.proj i).continuous.comp Proofs.lT.aDi.continuous)
    have hnI : IntegrableOn (fun t => bn t * b5r test i t)
        (Icc (-Real.pi) Real.pi) :=
      (hbn.mul hbt).continuousOn.integrableOn_compact isCompact_Icc
    have hoI : IntegrableOn (fun t => bo t * b5r test i t)
        (Icc (-Real.pi) Real.pi) :=
      (hbo.mul hbt).continuousOn.integrableOn_compact isCompact_Icc
    have hdiff := alh test i j
    have gtq : (fun z => (d i z j - F.derivative i z j) * test z +
        (e (q z) j - e (F.value z) j) *
          fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = fun z => A z - C z := by
      funext z
      dsimp only [A, C]
      ring
    rw [gtq, integral_sub hAI (hCI.mono_set hZD)] at hdiff
    change (∫ z in Z, A z) - (∫ z in Z, C z) =
      ∫ t in Icc (-Real.pi) Real.pi, (bn t - bo t) * b5r test i t at hdiff
    simp_rw [sub_mul] at hdiff
    rw [integral_sub hnI hoI] at hdiff
    change (∫ z in n7, C z) =
      ∫ t in Icc (-Real.pi) Real.pi, bo t * b5r test i t at hold
    change (∫ z in Z, A z) + (∫ z in n7, C z) - (∫ z in Z, C z) =
      ∫ t in Icc (-Real.pi) Real.pi, bn t * b5r test i t
    linarith only [hold, hdiff]
  let G : awE e gamma :=
    { value := value
      bAb := U
      czJ := hv.coeFn_toLp
      derivative := D
      parameter := B
      cZG := hB
      boundary := boundary
      eqq := fq
      d56 := htrace }
  refine ⟨G, rfl, ?_, ?_, fun i => (hf i).coeFn_toLp⟩
  · intro z hz
    exact piecewise_eq_of_mem Z q F.value hz
  · intro z hz
    exact piecewise_eq_of_notMem Z q F.value hz
end PoincareMT.awE
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Convolution SchwartzMap InnerProductSpace
namespace PoincareMT.aqW
theorem tXe
    (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (hw : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    {S : Set aW} {Λ β R : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 < β) (hR : 0 < R)
    (hE : ∀ x ∈ S, ∀ r ∈ Ioc 0 R,
      (∫ z in closedBall x r, ∑ i : Fin 2, (d i z) ^ 2) ≤ Λ * r ^ (2 * β)) :
    ∃ (v : aW → ℝ) (K : ℝ), 0 < K ∧ Qh v S ∧
      Qw (fun r x => a7L u r x) v (𝓝[>] 0) S ∧
      ∀ x ∈ S, ∀ r ∈ Ioc 0 R, |a7L u r x - v x| ≤ K * r ^ β := by
  classical
  obtain ⟨C, hC, hD⟩ := onI (β := β) hΛ
  have hu := (Lp.memLp u).locallyIntegrable (by norm_num)
  have hdiff (x : aW) (r : ℝ) (hr : 0 < r) :
      Qz ℝ (fun s => a7L u s x) r := by
    have hj : Qz ℝ
        (fun p : ℝ × aW => a7L u p.1 p.2) (r, x) :=
      (on0 hu hr x).differentiableAt (by simp)
    have ha : Qz ℝ (fun s : ℝ => (s, x)) r :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    have hout := hj.comp r ha
    exact hout
  have hex (x : aW) : ∃ a : ℝ, x ∈ S →
      Tendsto (fun r => a7L u r x) (𝓝[>] 0) (𝓝 a) ∧
      ∀ r ∈ Ioc 0 R, |a7L u r x - a| ≤ (C / β) * r ^ β := by
    by_cases hx : x ∈ S
    · obtain ⟨a, ha⟩ := tWR hC.le hβ hR
        (fun r hr => hdiff x r hr.1)
        (fun r hr => (hD u d hw x r hr.1 (hE x hx r hr)).2)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose v hv using hex
  let K := C / β
  have hK : 0 < K := div_pos hC hβ
  have hp : Tendsto (fun r : ℝ => K * r ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hβ.ne', mul_zero] using
      (tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.mono_left
          nhdsWithin_le_nhds) :
        Tendsto (fun r : ℝ => K * r ^ β) (𝓝[>] 0) (𝓝 (K * 0 ^ β)))
  have hlim : Qw (fun r x => a7L u r x) v (𝓝[>] 0) S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hR, hp.eventually (gt_mem_nhds hε)] with r hr he x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact ((hv x hx).2 r ⟨hr.1, hr.2.le⟩).trans_lt he
  refine ⟨v, K, hK, ?_, hlim, fun x hx => (hv x hx).2⟩
  apply hlim.continuousOn
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : Qg (a7L u r) := by
    exact ((h5v hr).contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hu (eqf r)).continuous
  exact hc.continuousOn
end PoincareMT.aqW
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
theorem ooz {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {N : ℕ} (e : M → Qa ℝ (Fin N))
    (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p)) (p : M) :
    ∃ (H : Qa ℝ (Fin N) → Qa ℝ (Fin 3)) (C : NNReal),
      Qi ℝ 1 H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ (C : ℝ)) ∧
        Qu C H ∧ ∀ᶠ q in 𝓝 p, H (e q) = extChartAt (𝓡 3) p q := by
  let c := extChartAt (𝓡 3) p
  obtain ⟨L, P, hP0, hP, czK⟩ := jsK e he hinj p
  have hcP : Qq ℝ ∞ (fun y => c (P y)) 0 := by
    have hc : Qn (𝓡 3) (𝓡 3) ∞ c (P 0) :=
      hP0.symm ▸ (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞))
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp 0 hP)
  have hlin : Qq ℝ ∞ (fun y => L (y - e p)) (e p) :=
    L.contDiff.contDiffAt.comp (e p) (contDiffAt_id.sub contDiffAt_const)
  have hh : Qq ℝ 1 (fun y => c (P (L (y - e p)))) (e p) := by
    have k34 : Qq ℝ ∞ (fun y => c (P y)) (L (e p - e p)) := by
      simpa only [sub_self, map_zero] using hcP
    exact (ContDiffAt.comp (f := fun y => L (y - e p))
      (g := fun y => c (P y)) (e p) k34 hlin).of_le (by simp)
  obtain ⟨H, C, hH, hC, aYL⟩ := h5r hh
  have zO : Qu C H := lipschitzWith_of_nnnorm_fderiv_le
    (hH.differentiable one_ne_zero) (fun y => by exact_mod_cast hC y)
  refine ⟨H, C, hH, hC, zO, ?_⟩
  filter_upwards [he.continuous.continuousAt.eventually aYL, czK] with q hHq hPq
  rw [hHq, hPq]
set_option maxHeartbeats 1600000 in
theorem tXi {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
    {N : ℕ} (e : M → Qa ℝ (Fin N))
    (he : Qk (𝓡 3) (𝓡 N) ∞ e)
    (hinj : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 N) e p))
    {U V : Set aW} (hU : IsOpen U) (hV : IsOpen V)
    (F : atO e U)
    (X : atO (fun y : Qa ℝ (Fin 3) => y) V)
    (q : aW → M) (aVd : Qh q U)
    (hq : q =ᵐ[volume.restrict U] F.value) {x : aW} (hxU : x ∈ U) (hxV : x ∈ V)
    (hX : ∀ z ∈ V, X.value z = extChartAt (𝓡 3) (q x) (q z)) :
    ∃ r : ℝ, 0 < r ∧ closedBall x (4 * r) ⊆ U ∩ V ∧
      ∃ (H : Qa ℝ (Fin N) → Qa ℝ (Fin 3)) (C : NNReal),
        Qi ℝ 1 H ∧ (∀ y, ‖fderiv ℝ H y‖ ≤ (C : ℝ)) ∧ Qu C H ∧
        (∀ z ∈ ball x (2 * r), X.value z = H (e (q z))) ∧
        ∀ i, X.derivative i =ᵐ[volume.restrict (ball x (2 * r))] fun z =>
          fderiv ℝ H (e (q z)) (F.derivative i z) := by
  obtain ⟨H, C, hH, hC, zO, hcap⟩ := ooz e he hinj (q x)
  have hqc := aVd.continuousAt (hU.mem_nhds hxU)
  have iJ : ∀ᶠ z in 𝓝 x,
      z ∈ U ∩ V ∧ H (e (q z)) = extChartAt (𝓡 3) (q x) (q z) :=
    Filter.Eventually.and ((hU.inter hV).mem_nhds ⟨hxU, hxV⟩) (hqc.eventually hcap)
  obtain ⟨η, hη, eql⟩ := Metric.mem_nhds_iff.mp iJ
  let r := η / 8
  have hr : 0 < r := by dsimp only [r]; positivity
  have h4η : closedBall x (4 * r) ⊆ ball x η :=
    closedBall_subset_ball (by dsimp only [r]; linarith)
  have k35 : closedBall x (4 * r) ⊆ U ∩ V := fun z hz => (eql (h4η hz)).1
  have h24 : closedBall x (2 * r) ⊆ closedBall x (4 * r) :=
    closedBall_subset_closedBall (by linarith)
  have h2U : closedBall x (2 * r) ⊆ U := (h24.trans k35).trans inter_subset_left
  have h2V : ball x (2 * r) ⊆ V :=
    (ball_subset_closedBall.trans (h24.trans k35)).trans inter_subset_right
  have hvalue (z : aW) (hz : z ∈ ball x (2 * r)) : X.value z = H (e (q z)) :=
    (hX z (h2V hz)).trans (eql (h4η (h24 (ball_subset_closedBall hz)))).2.symm
  let Fq := jsY F q (hq.mono (fun _ hz => congrArg e hz))
  let Y := gs0 Fq hU x (show 0 ≤ 2 * r by positivity) h2U H hH C hC
  let ooB := restrict_map X h2V
  have heq : (fun z => (fun y : Qa ℝ (Fin 3) => y) (ooB.value z))
      =ᵐ[volume.restrict (ball x (2 * r))] Y.value := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact hvalue z hz
  refine ⟨r, hr, k35, H, C, hH, hC, zO, hvalue, ?_⟩
  intro i
  exact jsF isOpen_ball ooB Y heq i
end PoincareMT.aLT
end
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap
universe u
namespace PoincareMT.aLT
set_option maxHeartbeats 1800000 in
theorem tWC {M : Type u} {N K : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (F : atO e U) (x : aW) {R : ℝ} (hR : 0 < R)
    (hDU : closedBall x (2 * R) ⊆ U)
    (X : atO (fun y : Qa ℝ (Fin K) => y) (ball x (8 * R)))
    (ψ : Qa ℝ (Fin K) → M)
    (B : Qa ℝ (Fin K) → Qa ℝ (Fin N))
    (hB : Qi ℝ 1 B) (CB : NNReal) (hCB : ∀ y, ‖fderiv ℝ B y‖ ≤ (CB : ℝ))
    (a : Qa ℝ (Fin K)) {ε : ℝ} (hε : 0 < ε)
    (hX : MapsTo X.value (ball x (8 * R)) (ball a (ε / 2)))
    (hBψ : ∀ y ∈ ball a ε, e (ψ y) = B y)
    (hvalue : (fun z => B (X.value z)) =ᵐ[volume.restrict (ball x (8 * R))]
      fun z => e (F.value z))
    (aaL : ∀ i, (fun z => fderiv ℝ B (X.value z) (X.derivative i z))
      =ᵐ[volume.restrict (ball x (8 * R))] F.derivative i)
    (V : Qa ℝ (Fin K) → Qa ℝ (Fin K))
    (hV : Qi ℝ 1 V) (CV : NNReal) (hCV : ∀ y, ‖fderiv ℝ V y‖ ≤ (CV : ℝ))
    (φ : 𝓢(aW, ℝ)) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ ball x R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∃ H : atO e U,
      (∀ z ∈ closedBall x (2 * R),
        H.value z = ψ (bSw X.value V φ t z) ∧
          ∀ i, H.derivative i z = fderiv ℝ B (bSw X.value V φ t z)
            (aTj X.value X.derivative V φ t i z)) ∧
      ∀ z ∉ closedBall x (2 * R), H.value z = F.value z ∧
        ∀ i, H.derivative i z = F.derivative i z := by
  obtain ⟨δ, hδ, w7⟩ := k3m X.value V hV.continuous φ hc a hε hX
  have h68 : closedBall x (6 * R) ⊆ ball x (8 * R) := closedBall_subset_ball (by linarith)
  have h46 : closedBall x (4 * R) ⊆ ball x (6 * R) := closedBall_subset_ball (by linarith)
  have h24 : closedBall x (2 * R) ⊆ ball x (4 * R) := closedBall_subset_ball (by linarith)
  have h48 : ball x (4 * R) ⊆ ball x (8 * R) := ball_subset_ball (by linarith)
  have h28 := h24.trans h48
  have hφ6 : tsupport φ ⊆ ball x (6 * R) := hs.trans (ball_subset_ball (by linarith))
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  let Z := onK X isOpen_ball x (show 0 ≤ 6 * R by positivity)
    h68 V hV CV hCV φ hc hφ6 t
  let Q := gs0 Z isOpen_ball x (show 0 ≤ 4 * R by positivity)
    h46 B hB CB hCB
  let qt (z : aW) := ψ (bSw X.value V φ t z)
  have hqt : (fun z => e (qt z)) =ᵐ[volume.restrict (ball x (4 * R))] Q.value := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    change e (ψ (bSw X.value V φ t z)) = B (bSw X.value V φ t z)
    exact hBψ _ (w7 t ht (h48 hz))
  let G := tWD Q e qt hqt
  have hmatch : ∀ᵐ z ∂volume.restrict (closedBall x (2 * R)),
      z ∉ closedBall x R → e (G.value z) = e (F.value z) ∧
        ∀ i, G.derivative i z = F.derivative i z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset h28 hvalue,
      ae_all_iff.mpr (fun i => ae_restrict_of_ae_restrict_of_subset h28 (aaL i)),
      ae_restrict_mem measurableSet_closedBall] with z hv hd hz
    intro hn
    have hnφ : z ∉ tsupport φ := fun hm => hn (ball_subset_closedBall (hs hm))
    have hφ := image_eq_zero_of_notMem_tsupport hnφ
    have hDφ := fderiv_of_notMem_tsupport ℝ hnφ
    have hval : bSw X.value V φ t z = X.value z := by
      simp only [bSw, hφ, zero_smul, smul_zero, add_zero]
    have hder (i : Fin 2) : aTj X.value X.derivative V φ t i z = X.derivative i z := by
      simp only [aTj, hφ, hDφ, zero_apply, zero_smul, add_zero, smul_zero]
    change e (ψ (bSw X.value V φ t z)) = e (F.value z) ∧
      ∀ i, fderiv ℝ B (bSw X.value V φ t z)
        (aTj X.value X.derivative V φ t i z) = F.derivative i z
    rw [hBψ _ (w7 t ht (h28 hz)), hval]
    exact ⟨hv, fun i => by rw [hder i]; exact hd i⟩
  obtain ⟨H, hin, hout⟩ := tWE F G x hR.le (by linarith)
    hDU h24 hmatch
  exact ⟨H, hin, hout⟩
end PoincareMT.aLT
end
end
section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap LineDeriv
universe u
namespace PoincareMT.awE
def bb7 {M : Type u} {N : ℕ} {e : M → Qa ℝ (Fin N)}
    {γ : q9 → M} (F : awE e γ) :
    atO e (ball (0 : aW) 1) where
  value := F.value
  derivative i z := F.derivative i z
  bmw K _hK hKU :=
    ((Lp.memLp F.bAb).ae_eq F.czJ).mono_measure
      (Measure.restrict_mono_set volume (hKU.trans ball_subset_closedBall))
  a0B i K _hK hKU := (Lp.memLp (F.derivative i)).mono_measure
    (Measure.restrict_mono_set volume (hKU.trans ball_subset_closedBall))
  aUg test _hc hs i j := by
    let b := EuclideanSpace.basisFun (Fin 2) ℝ i
    have hw := oox (F.d56 j) test hs i
    have hleft : (∫ z in n7, bmx (F.derivative i) j z * test z) =
        ∫ z in n7, test z * F.derivative i z j := by
      apply integral_congr_ae
      filter_upwards [cHp (F.derivative i) j] with z hz
      rw [hz, mul_comm]
    have hright : (∫ z in n7, bmx F.bAb j z *
        fderiv ℝ test z b) = ∫ z in n7, fderiv ℝ test z b * e (F.value z) j := by
      apply integral_congr_ae
      filter_upwards [cHp F.bAb j, F.czJ]
        with z hz hv
      rw [hz, hv, mul_comm]
    change (∫ z in n7, bmx (F.derivative i) j z * test z) =
      -(∫ z in n7, bmx F.bAb j z * fderiv ℝ test z b) at hw
    rw [hleft, hright] at hw
    have hL (S : Set aW) (hS : tsupport test ⊆ S) :
        (∫ z in S, test z * F.derivative i z j) = ∫ z, test z * F.derivative i z j :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (hS hm)), zero_mul])
    have hV (S : Set aW) (hS : tsupport test ⊆ S) :
        (∫ z in S, fderiv ℝ test z b * e (F.value z) j) =
          ∫ z, fderiv ℝ test z b * e (F.value z) j :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hz (hS hm)), zero_apply, zero_mul])
    rw [hL n7 (hs.trans ball_subset_closedBall),
      hV n7 (hs.trans ball_subset_closedBall)] at hw
    rw [hL _ hs, hV _ hs]
    exact hw
end PoincareMT.awE
namespace PoincareMT.aLT
set_option maxHeartbeats 1200000 in
theorem oou {M : Type u} {N : ℕ}
    {e : M → Qa ℝ (Fin N)} {U : Set aW}
    (hU : IsOpen U) (F G : atO e U)
    (x : aW) {R : ℝ} (hR : 0 ≤ R) (hRU : closedBall x R ⊆ U)
    (hmatch : G.value =ᵐ[volume.restrict (U \ closedBall x R)] F.value)
    (test : 𝓢(aW, ℝ)) (i : Fin 2) (j : Fin N) :
    (∫ z in closedBall x R, (G.derivative i z j - F.derivative i z j) * test z +
      (e (G.value z) j - e (F.value z) j) *
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 2) ℝ i)) = 0 := by
  let Z := closedBall x R
  let b := EuclideanSpace.basisFun (Fin 2) ℝ i
  have abY : IsOpen (U \ Z) := hU.sdiff isClosed_closedBall
  have aKL : G.derivative i =ᵐ[volume.restrict (U \ Z)] F.derivative i := by
    apply jsF abY (restrict_map G sdiff_subset) (restrict_map F sdiff_subset)
    filter_upwards [hmatch] with z hz
    exact congrArg e hz
  obtain ⟨θ, hc, hs, hθ⟩ := aqW.eqh hU x hR hRU
  let p := SchwartzMap.smulLeftCLM ℝ θ test
  have hp : (p : aW → ℝ) = fun z => θ z * test z :=
    SchwartzMap.smulLeftCLM_apply θ.hasTemperateGrowth test
  have hps : tsupport p ⊆ tsupport θ :=
    (SchwartzMap.tsupport_smulLeftCLM_subset θ test).trans inter_subset_right
  have hpc : HasCompactSupport p := hc.of_isClosed_subset isClosed_closure hps
  have hpU := hps.trans hs
  have hpd (z : aW) : fderiv ℝ p z b =
      θ z * fderiv ℝ test z b + fderiv ℝ θ z b * test z := by
    rw [hp, fderiv_fun_mul θ.differentiableAt test.differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let diff (φ : 𝓢(aW, ℝ)) (z : aW) :=
    (G.derivative i z j - F.derivative i z j) * φ z +
      (e (G.value z) j - e (F.value z) j) * fderiv ℝ φ z b
  have hzero : (∫ z in U, diff p z) = 0 := by
    have hDG := G.eL6 p hpc hpU i j
    have hDF := F.eL6 p hpc hpU i j
    have hVG := G.fJd p hpc hpU i j
    have hVF := F.fJd p hpc hpU i j
    have heq : diff p = fun z =>
        (p z * G.derivative i z j - p z * F.derivative i z j) +
          (fderiv ℝ p z b * e (G.value z) j - fderiv ℝ p z b * e (F.value z) j) := by
      funext z
      dsimp only [diff]
      ring
    dsimp only [b] at heq ⊢
    have hsum := integral_add (hDG.sub hDF) (hVG.sub hVF)
    simp only [Pi.sub_apply] at hsum
    rw [heq, hsum, integral_sub hDG hDF,
      integral_sub hVG hVF, G.aUg p hpc hpU i j,
      F.aUg p hpc hpU i j]
    ring
  have tYS : diff p =ᵐ[volume.restrict (U \ Z)] 0 := by
    filter_upwards [aKL, hmatch] with z hd hv
    simp only [diff, hd, hv, sub_self, zero_mul, add_zero, Pi.zero_apply]
  have hint : (∫ z in Z, diff p z) = ∫ z in U, diff p z :=
    (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.measurableSet.nullMeasurableSet hRU
      ((ae_restrict_iff' abY.measurableSet).mp tYS)).symm
  calc
    _ = ∫ z in Z, diff p z := by
      apply setIntegral_congr_fun measurableSet_closedBall
      intro z hz
      dsimp only [diff]
      rw [hpd, congrFun hp z, (hθ z hz).2.1, (hθ z hz).2.2]
      simp only [one_mul, zero_apply, zero_mul, add_zero]
      rfl
    _ = 0 := hint.trans hzero
end PoincareMT.aLT
end
end
section
open Set Filter
open scoped Topology ContDiff Manifold
universe u
namespace PoincareMT.aLT
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M] {N : ℕ}
theorem tWK (g : RiemannianMetric 3 M)
    (e : M → Qa ℝ (Fin N)) (ψ : Qa ℝ (Fin 3) → M)
    (y : Qa ℝ (Fin 3))
    (he : Qj (𝓡 3) (𝓡 N) e (ψ y))
    (hψ : Qj (𝓡 3) (𝓡 3) ψ y)
    (hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 N) e (ψ y)))
    (v w : Qa ℝ (Fin 3)) :
    aTv g e (ψ y) (fderiv ℝ (e ∘ ψ) y v) (fderiv ℝ (e ∘ ψ) y w) =
      g.inner (ψ y) (mfderiv (𝓡 3) (𝓡 3) ψ y v) (mfderiv (𝓡 3) (𝓡 3) ψ y w) := by
  have hd : fderiv ℝ (e ∘ ψ) y =
      (mfderiv (𝓡 3) (𝓡 N) e (ψ y)).comp (mfderiv (𝓡 3) (𝓡 3) ψ y) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp y he hψ
  rw [hd]
  exact jsA g e (ψ y) hinj _ _
end PoincareMT.aLT
end
section
open Set MeasureTheory Filter
open scoped Topology SchwartzMap LineDeriv InnerProductSpace ContDiff ENNReal
namespace PoincareMT.aqW
open bOV b99 bFo
private theorem tXJ (t : ℝ) :
    Proofs.lT.lO t =
      Real.cos t • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        Real.sin t • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i
  fin_cases i <;> simp [Proofs.lT.lO, EuclideanSpace.basisFun_apply]
private theorem tXK (x : aW) (r t : ℝ) :
    Qp (fun s => ad2 x (r, s))
      ((-r * Real.sin t) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.cos t) • EuclideanSpace.basisFun (Fin 2) ℝ 1) t := by
  have h := (((Real.hasDerivAt_cos t).const_mul r).smul_const
    (EuclideanSpace.basisFun (Fin 2) ℝ 0)).add
      (((Real.hasDerivAt_sin t).const_mul r).smul_const
        (EuclideanSpace.basisFun (Fin 2) ℝ 1))
  have heq : (fun s => ad2 x (r, s)) =
      (fun s => x + (r * Real.cos s) • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        (r * Real.sin s) • EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    funext s
    simp only [ad2, tXJ, smul_add, smul_smul, add_assoc]
  rw [heq]
  simpa only [mul_neg, neg_mul, add_assoc, Pi.add_apply] using h.const_add x
theorem tXs (u : Lp ℝ 2 (volume : Measure aW))
    (d : Fin 2 → Lp ℝ 2 (volume : Measure aW))
    (aaj : ∀ i (φ : 𝓢(aW, ℝ)),
      ⟪d i, φ.toLp 2 volume⟫_ℝ =
        -(∫ z, u z * fderiv ℝ φ z (EuclideanSpace.basisFun (Fin 2) ℝ i)))
    (x : aW) {ε : ℝ} (R : ℝ) (hε : 0 < ε) :
    ∀ᵐ r ∂(volume.restrict (Icc ε R)),
      MemLp (fun t => -r * Real.sin t * d 0 (ad2 x (r, t)) +
        r * Real.cos t * d 1 (ad2 x (r, t))) 2
          (volume.restrict (Icc (-Real.pi) Real.pi)) ∧
      ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v (-Real.pi) Real.pi ∧
        (v =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
          fun t => u (ad2 x (r, t))) ∧
        v (-Real.pi) = v Real.pi ∧
        ∀ s ∈ Icc (-Real.pi) Real.pi, ∀ t ∈ Icc (-Real.pi) Real.pi,
          v t - v s = ∫ θ in s..t,
            -r * Real.sin θ * d 0 (ad2 x (r, θ)) +
              r * Real.cos θ * d 1 (ad2 x (r, θ)) := by
  let mu := volume.restrict (Icc ε R)
  let nu := mu.prod (volume.restrict (Icc (-Real.pi) Real.pi))
  let T := eqe (E := ℝ) x R hε
  let D := k3t x R hε
  have hT (w : Lp ℝ 2 (volume : Measure aW)) :
      T w =ᵐ[nu] fun p => w (ad2 x p) := gs2 x R hε w
  have hD (w : Fin 2 → Lp ℝ 2 (volume : Measure aW)) :
      D w =ᵐ[nu] fun p => -p.1 * Real.sin p.2 * w 0 (ad2 x p) +
        p.1 * Real.cos p.2 * w 1 (ad2 x p) := k3u x R hε w
  have hcomp {f g : aW → ℝ} (hfg : f =ᵐ[volume] g) :
      (fun p => f (ad2 x p)) =ᵐ[nu] fun p => g (ad2 x p) :=
    ae_of_ae_map (csr x).measurable.aemeasurable
      (ae_mono (eL8 x hε)
        (Measure.ae_smul_measure hfg (ENNReal.ofReal ε)⁻¹))
  let eta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have jh (n : ℕ) : 0 < eta n := by dsimp only [eta]; positivity
  have aqQ : Tendsto eta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) (r t : ℝ) := aW5 (jh n) u (ad2 x (r, t))
  have hf (n : ℕ) (r : ℝ) : Qi ℝ 1 (f n r) := by
    have agL : Qi ℝ ∞ (fun t => ad2 x (r, t)) := by
      change ContDiff ℝ ∞ (fun t => x + r • Proofs.lT.lO t)
      exact contDiff_const.add (Proofs.lT.aDi.const_smul r)
    exact ((eqm (jh n) u).comp agL).of_le (by simp)
  have hfd (n : ℕ) (r t : ℝ) : deriv (f n r) t =
      -r * Real.sin t * aW5 (jh n) (d 0) (ad2 x (r, t)) +
        r * Real.cos t * aW5 (jh n) (d 1) (ad2 x (r, t)) := by
    have h := ((eqm (jh n) u).differentiable (by simp)
      (ad2 x (r, t))).hasFDerivAt.comp_hasDerivAt t
        (tXK x r t)
    change HasDerivAt (f n r) _ t at h
    rw [h.deriv, map_add, map_smul, map_smul,
      fJn (jh n) u (d 0) _ (aaj 0),
      fJn (jh n) u (d 1) _ (aaj 1)]
    rfl
  have hfu (n : ℕ) : T (bCt (jh n) u) =ᵐ[nu] fun p => f n p.1 p.2 :=
    (hT _).trans (hcomp (c9H (jh n) u))
  have eoj (n : ℕ) : D (fun i => bCt (jh n) (d i)) =ᵐ[nu]
      fun p => deriv (f n p.1) p.2 := by
    filter_upwards [hD (fun i => bCt (jh n) (d i)),
      hcomp (c9H (jh n) (d 0)),
      hcomp (c9H (jh n) (d 1))] with p hp hd0 hd1
    rw [hp, hd0, hd1, hfd]
  have dzT := (T.continuous.tendsto u).comp (dzU eta jh aqQ u)
  have dzV := (D.continuous.tendsto d).comp
    (tendsto_pi_nhds.mpr (fun i => dzU eta jh aqQ (d i)))
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have p8 (n : ℕ) (r : ℝ) : f n r (-Real.pi) = f n r Real.pi := by
    dsimp only [f]
    simp only [ad2, Proofs.lT.lO, Real.cos_neg, Real.sin_neg,
      Real.cos_pi, Real.sin_pi, neg_zero]
  have hzero (n : ℕ) : ∀ᵐ r ∂mu,
      (∫ t in -Real.pi..Real.pi, D (fun i => bCt (jh n) (d i)) (r, t)) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (eoj n)] with r hr
    have heq : (∫ t in -Real.pi..Real.pi, D (fun i => bCt (jh n) (d i)) (r, t)) =
        ∫ t in -Real.pi..Real.pi, deriv (f n r) t := by
      apply intervalIntegral.integral_congr_ae_restrict
      exact ae_restrict_of_ae_restrict_of_subset
        (by simpa only [uIoc_of_le hπ.le] using Ioc_subset_Icc_self) hr
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((hf n r).differentiable one_ne_zero t).hasDerivAt)
      (((hf n r).continuous_deriv (by norm_num)).intervalIntegrable (-Real.pi) Real.pi),
      ← p8, sub_self]
  have aJx := tWT hπ.le dzV hzero
  have hAC := tXL hπ f hf
    (fun n => T (bCt (jh n) u))
    (fun n => D (fun i => bCt (jh n) (d i)))
    (T u) (D d) hfu eoj dzT dzV
  have hmem : ∀ᵐ r ∂mu, MemLp (fun t => D d (r, t)) 2
      (volume.restrict (Icc (-Real.pi) Real.pi)) := by
    filter_upwards [(Lp.memLp (D d)).integrable_sq.prod_right_ae] with r hr
    have hm : StronglyMeasurable (fun t => D d (r, t)) :=
      (Lp.stronglyMeasurable (D d)).comp_measurable measurable_prodMk_left
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hr
  filter_upwards [hAC, hmem, Measure.ae_ae_of_ae_prod (hT u),
    Measure.ae_ae_of_ae_prod (hD d), aJx] with r hr hmr hur hdr tXM
  obtain ⟨v, hv, hvu, hvd⟩ := hr
  refine ⟨hmr.ae_eq hdr, v, hv, hvu.trans hur, ?_, ?_⟩
  · have heq := hvd (-Real.pi) ⟨le_rfl, hπ.le⟩ Real.pi ⟨hπ.le, le_rfl⟩
    rw [tXM] at heq
    exact (sub_eq_zero.mp heq).symm
  intro s hs t ht
  rw [hvd s hs t ht]
  apply intervalIntegral.integral_congr_ae_restrict
  exact ae_restrict_of_ae_restrict_of_subset
    ((uIoc_subset_uIcc).trans (uIcc_subset_Icc hs ht)) hdr
end PoincareMT.aqW
end
section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace intervalIntegral
namespace PoincareMT
private theorem k4t {X : Type*} [MeasurableSpace X]
    {mu : Measure X} (u : Lp ℝ 2 mu) (f : X → ℝ) (h : u =ᵐ[mu] f) :
    ‖u‖ ^ 2 = ∫ x, f x ^ 2 ∂mu := by
  rw [bg2.k4u]
  exact integral_congr_ae (h.mono fun _ hx => congrArg (fun t : ℝ => t ^ 2) hx)
private theorem t1s (f : aW → ℝ) (hf : Qg f) :
    MemLp f 2 aER := by
  have hA := Proofs.lT.aDi.continuous
  apply (memLp_map_measure_iff hf.aestronglyMeasurable
    hA.measurable.aemeasurable).mpr
  exact (memLp_two_iff_integrable_sq (hf.comp hA).aestronglyMeasurable).mpr
    (((hf.comp hA).pow 2).continuousOn.integrableOn_compact isCompact_Icc)
private theorem t1t (f : aW → ℝ) (hf : Qi ℝ 1 f)
    (A : Lp ℝ 2 (volume.restrict n7))
    (B : Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (C : Lp ℝ 2 aER)
    (hA : A =ᵐ[volume.restrict n7] f)
    (hB : ∀ i, B i =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hC : C =ᵐ[aER] f) :
    ‖C‖ ^ 2 ≤ 3 * ‖A‖ ^ 2 + ∑ i : Fin 2, ‖B i‖ ^ 2 := by
  have hPC : a5q C =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
      fun t => f (Proofs.lT.lO t) :=
    (d6a C).trans
      (ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable hC)
  have fGZ : ‖C‖ ^ 2 =
      ∫ t in (-Real.pi)..Real.pi, f (Proofs.lT.lO t) ^ 2 := by
    rw [← a5q.norm_map C,
      k4t _ _ hPC,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  rw [fGZ, k4t _ _ hA]
  simp_rw [k4t _ _ (hB _)]
  exact t1u f hf
private theorem t1v
    (f : ℕ → aW → ℝ) (hf : ∀ n, Qi ℝ 1 (f n))
    (A : ℕ → Lp ℝ 2 (volume.restrict n7))
    (B : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict n7))
    (C : ℕ → Lp ℝ 2 aER)
    (hA : ∀ n, A n =ᵐ[volume.restrict n7] f n)
    (hB : ∀ n i, B n i =ᵐ[volume.restrict n7]
      fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
    (hC : ∀ n, C n =ᵐ[aER] f n)
    (hAc : CauchySeq A) (hBc : ∀ i, CauchySeq (fun n => B n i)) :
    CauchySeq C := by
  have hbound (n m : ℕ) :
      dist (C n) (C m) ^ 2 ≤ 3 * dist (A n) (A m) ^ 2 +
        dist (B n 0) (B m 0) ^ 2 + dist (B n 1) (B m 1) ^ 2 := by
    have hAs : A n - A m =ᵐ[volume.restrict n7] fun z => f n z - f m z := by
      filter_upwards [Lp.coeFn_sub (A n) (A m), hA n, hA m] with z hz hn hm
      simp only [hz, Pi.sub_apply, hn, hm]
    have hBs (i : Fin 2) : B n i - B m i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ (fun w => f n w - f m w) z
          (EuclideanSpace.basisFun (Fin 2) ℝ i) := by
      filter_upwards [Lp.coeFn_sub (B n i) (B m i), hB n i, hB m i] with z hz hn hm
      rw [hz, Pi.sub_apply, hn, hm,
        fderiv_fun_sub ((hf n).differentiable one_ne_zero z)
          ((hf m).differentiable one_ne_zero z), sub_apply]
    have hCs : C n - C m =ᵐ[aER] fun z => f n z - f m z := by
      filter_upwards [Lp.coeFn_sub (C n) (C m), hC n, hC m] with z hz hn hm
      simp only [hz, Pi.sub_apply, hn, hm]
    have hb := t1t _ ((hf n).sub (hf m))
      (A n - A m) (fun i => B n i - B m i) (C n - C m) hAs hBs hCs
    simpa only [← dist_eq_norm, Fin.sum_univ_two, add_assoc] using hb
  apply Metric.cauchySeq_iff.mpr
  intro eps oQ
  have dPx : 0 < eps / 3 := by positivity
  obtain ⟨NA, hNA⟩ := Metric.cauchySeq_iff.mp hAc (eps / 3) dPx
  obtain ⟨N0, hN0⟩ := Metric.cauchySeq_iff.mp (hBc 0) (eps / 3) dPx
  obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp (hBc 1) (eps / 3) dPx
  refine ⟨max NA (max N0 N1), ?_⟩
  intro n hn m hm
  have hna := le_trans (le_max_left _ _) hn
  have hma := le_trans (le_max_left _ _) hm
  have hn0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hm0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hn1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hm1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have ha := (sq_lt_sq₀ dist_nonneg dPx.le).mpr (hNA n hna m hma)
  have h0 := (sq_lt_sq₀ dist_nonneg dPx.le).mpr (hN0 n hn0 m hm0)
  have h1 := (sq_lt_sq₀ dist_nonneg dPx.le).mpr (hN1 n hn1 m hm1)
  nlinarith [hbound n m, dist_nonneg (x := C n) (y := C m)]
theorem js2
    {u : Lp ℝ 2 (volume.restrict n7)}
    {d : Fin 2 → Lp ℝ 2 (volume.restrict n7)}
    {b : Lp ℝ 2 aER}
    (htrace : bvq u d (a5q b)) :
    ∃ (f : ℕ → aW → ℝ)
      (A : ℕ → Lp ℝ 2 (volume.restrict n7))
      (B : ℕ → Fin 2 → Lp ℝ 2 (volume.restrict n7))
      (C : ℕ → Lp ℝ 2 aER),
      (∀ n, Qi ℝ ∞ (f n)) ∧
      (∀ n, A n =ᵐ[volume.restrict n7] f n) ∧
      (∀ n i, B n i =ᵐ[volume.restrict n7]
        fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) ∧
      (∀ n, C n =ᵐ[aER] f n) ∧
      Tendsto A atTop (𝓝 u) ∧
      (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (d i))) ∧
      Tendsto C atTop (𝓝 b) := by
  obtain ⟨f, A, B, hf, hA, hB, a0q, a7x⟩ :=
    tZX htrace
  have opl (n : ℕ) := t1s (f n) (hf n).continuous
  let C (n : ℕ) : Lp ℝ 2 aER := (opl n).toLp (f n)
  have hC (n : ℕ) : C n =ᵐ[aER] f n := (opl n).coeFn_toLp
  have hPC (n : ℕ) : a5q (C n)
      =ᵐ[volume.restrict (Icc (-Real.pi) Real.pi)]
        fun t => f n (Proofs.lT.lO t) :=
    (d6a (C n)).trans
      (ae_of_ae_map Proofs.lT.aDi.continuous.measurable.aemeasurable (hC n))
  have hCc := t1v f (fun n => (hf n).of_le (by simp))
    A B C hA hB hC a0q.cauchySeq (fun i => (a7x i).cauchySeq)
  obtain ⟨c, csA⟩ := cauchySeq_tendsto_of_complete hCc
  have eMh (n : ℕ) : bvq (A n) (B n)
      (a5q (C n)) := by
    have hfa : MemLp (f n) 2 (volume.restrict n7) :=
      (Lp.memLp (A n)).ae_eq (hA n)
    have hfb (i : Fin 2) : MemLp
        (fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i)) 2
          (volume.restrict n7) := (Lp.memLp (B n i)).ae_eq (hB n i)
    have hfc : MemLp (fun t => f n (Proofs.lT.lO t)) 2
        (volume.restrict (Icc (-Real.pi) Real.pi)) :=
      (Lp.memLp (a5q (C n))).ae_eq (hPC n)
    have bgS : hfa.toLp (f n) = A n := Lp.ext (hfa.coeFn_toLp.trans (hA n).symm)
    have hbeq : (fun i => (hfb i).toLp
        (fun z => fderiv ℝ (f n) z (EuclideanSpace.basisFun (Fin 2) ℝ i))) = B n := by
      funext i
      exact Lp.ext ((hfb i).coeFn_toLp.trans (hB n i).symm)
    have bK1 : hfc.toLp (fun t => f n (Proofs.lT.lO t)) =
        a5q (C n) := Lp.ext (hfc.coeFn_toLp.trans (hPC n).symm)
    have hh := js1 (f n) ((hf n).of_le (by simp)) hfa hfb hfc
    rwa [bgS, hbeq, bK1] at hh
  have t1w : bvq u d (a5q c) :=
    h5C eMh a0q
      (fun i v => (a7x i).inner tendsto_const_nhds)
      ((a5q.continuous.tendsto c).comp csA)
  have hcb : c = b := t0M t1w htrace
  exact ⟨f, A, B, C, hf, hA, hB, hC, a0q, a7x, hcb ▸ csA⟩
end PoincareMT
end
section
noncomputable section
open Set Filter Complex
open scoped Topology
namespace PoincareMT
private def dPw (z : q9) : Circle :=
  ⟨orthonormalBasisOneI.repr.symm z, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [LinearIsometryEquiv.norm_map, z.property]⟩
private theorem k4f : Qg dPw :=
  (orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk _
private theorem k4g : Function.Injective dPw := by
  intro z w h
  apply Subtype.ext
  exact orthonormalBasisOneI.repr.symm.injective (congrArg (fun x : Circle => (x : ℂ)) h)
private theorem t0q (z w : q9) :
    dist (dPw z) (dPw w) = dist z w := by
  change dist (orthonormalBasisOneI.repr.symm z) (orthonormalBasisOneI.repr.symm w) =
    dist (z : aW) (w : aW)
  rw [dist_eq_norm, dist_eq_norm]
  rw [← map_sub, LinearIsometryEquiv.norm_map]
private theorem oo6 {z p : Circle} (h : z ≠ p) :
    ((-z / p : Circle) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  refine ⟨?_, Circle.coe_ne_zero _⟩
  intro he
  have heq : -z / p = (-1 : Circle) := Circle.injective_arg
    (he.trans (by simp))
  have hdiv : z / p = 1 := neg_injective (by simpa only [neg_div] using heq)
  exact h (div_eq_one.mp hdiv)
def bOT (p z : q9) : ℝ :=
  Complex.arg (-orthonormalBasisOneI.repr.symm z / orthonormalBasisOneI.repr.symm p)
theorem js8 {p z : q9} (h : z ≠ p) :
    ContinuousAt (fun q : q9 × q9 => bOT q.1 q.2) (p, z) := by
  have hc : Qg (fun q : q9 × q9 =>
      ((-dPw q.2 / dPw q.1 : Circle) : ℂ)) := by
    exact continuous_subtype_val.comp
      ((k4f.comp continuous_snd).neg.div'
        (k4f.comp continuous_fst))
  exact ContinuousAt.comp (f := fun q : q9 × q9 =>
      ((-dPw q.2 / dPw q.1 : Circle) : ℂ)) (x := (p, z))
    (Complex.continuousAt_arg (oo6 (k4g.ne h))) hc.continuousAt
private theorem t0r (x y : ℝ) : dist (Circle.exp x) (Circle.exp y) ≤ |x - y| := by
  change dist (Complex.exp (x * I)) (Complex.exp (y * I)) ≤ |x - y|
  rw [dist_eq_norm]
  have he : Complex.exp (x * I) - Complex.exp (y * I) =
      Complex.exp (y * I) * (Complex.exp ((x - y) * I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [mul_comm, Real.norm_eq_abs, Complex.ofReal_sub] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))
private theorem t0t (z w : Circle) : dist z w ≤ |Complex.arg z - Complex.arg w| := by
  simpa only [Circle.exp_arg] using t0r (Complex.arg z) (Complex.arg w)
private theorem t0u (p z w : Circle) :
    dist (-z / p) (-w / p) = dist z w := by
  change dist (-(z : ℂ) / (p : ℂ)) (-(w : ℂ) / (p : ℂ)) = dist (z : ℂ) (w : ℂ)
  rw [dist_eq_norm, dist_eq_norm]
  rw [← sub_div, norm_div, Circle.norm_coe, div_one, neg_sub_neg, norm_sub_rev]
private theorem t0v
    (h : q9 ≃ₜ q9) (s : ℝ → q9) {a b : ℝ} (hab : a ≤ b)
    (hs : Qh s (Icc a b)) (hsi : InjOn s (Icc a b))
    (p : q9) (hp : ∀ t ∈ Icc a b, s t ≠ p)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    dist (h (s t)) (h (s u)) ≤
      |bOT (h p) (h (s a)) - bOT (h p) (h (s b))| := by
  let w (v : ℝ) : Circle := -dPw (h (s v)) / dPw (h p)
  let A (v : ℝ) := Complex.arg (w v)
  have hw : Qh w (Icc a b) :=
    (k4f.comp_continuousOn
      (h.continuous.comp_continuousOn hs)).neg.div' continuousOn_const
  have hcoe : Qh (fun v => (w v : ℂ)) (Icc a b) :=
    continuous_subtype_val.comp_continuousOn hw
  have hA : Qh A (Icc a b) := by
    intro v hv
    exact ContinuousAt.comp_continuousWithinAt (f := fun v : ℝ => (w v : ℂ))
      (x := v) (s := Icc a b)
      (Complex.continuousAt_arg
        (oo6 (k4g.ne (h.injective.ne (hp v hv)))))
      (hcoe v hv)
  have hAi : InjOn A (Icc a b) := by
    intro x hx y hy he
    have fJv : w x = w y := Circle.injective_arg he
    have hc : dPw (h (s x)) = dPw (h (s y)) :=
      neg_injective ((div_left_inj).mp fJv)
    exact hsi hx hy (h.injective (k4g hc))
  have hmon := hA.strictMonoOn_of_injOn_Icc' hab hAi
  have harg : |A t - A u| ≤ |A a - A b| := by
    rcases hmon with hm | hm
    · have hta := hm.monotoneOn ⟨le_rfl, hab⟩ ht ht.1
      have htb := hm.monotoneOn ht ⟨hab, le_rfl⟩ ht.2
      have hua := hm.monotoneOn ⟨le_rfl, hab⟩ hu hu.1
      have hub := hm.monotoneOn hu ⟨hab, le_rfl⟩ hu.2
      rw [abs_sub_comm (A a), abs_of_nonneg (by linarith : 0 ≤ A b - A a)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hta := hm.antitoneOn ⟨le_rfl, hab⟩ ht ht.1
      have htb := hm.antitoneOn ht ⟨hab, le_rfl⟩ ht.2
      have hua := hm.antitoneOn ⟨le_rfl, hab⟩ hu hu.1
      have hub := hm.antitoneOn hu ⟨hab, le_rfl⟩ hu.2
      rw [abs_of_nonneg (by linarith : 0 ≤ A a - A b)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : dist (w t) (w u) = dist (h (s t)) (h (s u)) :=
    (t0u _ _ _).trans (t0q _ _)
  rw [← he]
  exact (t0t _ _).trans harg
theorem olr
    (β : C(q9, q9)) (hβ : czF β)
    (s : ℝ → q9) {a b : ℝ} (hab : a ≤ b)
    (hs : Qh s (Icc a b)) (hsi : InjOn s (Icc a b))
    (p : q9) (hp : ∀ t ∈ Icc a b, s t ≠ p)
    (ha : β (s a) ≠ β p) (hb : β (s b) ≠ β p)
    {t u : ℝ} (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    dist (β (s t)) (β (s u)) ≤
      |bOT (β p) (β (s a)) - bOT (β p) (β (s b))| := by
  let S := range (fun h : q9 ≃ₜ q9 =>
    (⟨h, h.continuous⟩ : C(q9, q9)))
  let l := 𝓝[S] β
  have : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hβ
  have heval (z : q9) :
      Tendsto (fun f : C(q9, q9) => f z) l (𝓝 (β z)) :=
    (continuous_eval_const z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hleft := (heval (s t)).dist (heval (s u))
  have ha' := (js8 ha).tendsto.comp
    ((heval p).prodMk_nhds (heval (s a)))
  have hb' := (js8 hb).tendsto.comp
    ((heval p).prodMk_nhds (heval (s b)))
  apply le_of_tendsto_of_tendsto hleft ((ha'.sub hb').abs)
  filter_upwards [eventually_mem_nhdsWithin (a := β) (s := S)] with f hf
  obtain ⟨h, rfl⟩ := hf
  exact t0v h s hab hs hsi p hp ht hu
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT.awE
variable {M : Type u} [Qb M] [Qc lQ M]
  [Qf (𝓡 3) ∞ M] {N : ℕ} {e : M → Qa ℝ (Fin N)} {γ : q9 → M}
def Conformal (F : awE e γ) (g : RiemannianMetric 3 M) : Prop :=
  ∀ᵐ z ∂volume.restrict n7,
    let H := aTv g e (F.value z)
    H (F.derivative 0 z) (F.derivative 0 z) = H (F.derivative 1 z) (F.derivative 1 z) ∧
      H (F.derivative 0 z) (F.derivative 1 z) = 0
def opg (F : awE e γ) (g : RiemannianMetric 3 M) (z : aW) : ℝ :=
  let H := aTv g e (F.value z)
  Real.sqrt (H (F.derivative 0 z) (F.derivative 0 z) *
    H (F.derivative 1 z) (F.derivative 1 z) - (H (F.derivative 0 z) (F.derivative 1 z)) ^ 2)
def area (F : awE e γ) (g : RiemannianMetric 3 M) : ℝ :=
  ∫ z in n7, F.opg g z
theorem tY2 (F : awE e γ) (g : RiemannianMetric 3 M)
    (hF : F.Conformal g) : F.energy g = F.area g := by
  unfold energy area
  apply integral_congr_ae
  filter_upwards [hF] with z hz
  dsimp only [opg, axJ]
  rw [Fin.sum_univ_two, ← hz.1, hz.2, zero_pow (by norm_num), sub_zero, ← pow_two,
    Real.sqrt_sq (h5w g e (F.value z) (F.derivative 0 z))]
  ring
end PoincareMT.awE
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Set.Icc a b)}
theorem tVZ {K0 K1 K2 : ℝ}
    (bounds : awg F K0 K1 K2) (hK2 : 0 ≤ K2)
    {c : ℝ → ℝ → M} (hc : aeE F c)
    {s t q : ℝ} (has : a < s) (hst : s ≤ t) (htb : t < b)
    (hq : q ∈ Set.Icc a b) :
    (gsZ (F.metric q) hc has hst htb).area ≤
      Real.exp ((2 * K2) * (b - a)) * ∫ r in s..t, aDk F c r := by
  let tau : ℝ → ℝ := fun y => s + (t - s) * Real.smoothTransition y
  let factor := Real.exp ((2 * K2) * (b - a))
  let density : aW → ℝ := fun p => factor *
    (((t - s) * deriv Real.smoothTransition (p 1)) *
      (ah2 F c (tau (p 1)) (p 0) * oc F c (tau (p 1)) (p 0)))
  have kB (y : ℝ) : tau y ∈ Set.Icc a b :=
    ⟨has.le.trans (eqa hst y).1, (eqa hst y).2.trans htb.le⟩
  have z4 : Qg (fun p : aW =>
      ah2 F c (tau (p 1)) (p 0) * oc F c (tau (p 1)) (p 0)) :=
    ((oY.dl5 F c hc).mul (oY.bdE F c hc)).comp_continuous
      (f := fun p : aW => (p 0, tau (p 1))) (by dsimp [tau]; fun_prop)
      (fun p => ⟨Set.mem_univ _, kB (p 1)⟩)
  have hderiv : Qg (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hdensity : Qg density := continuous_const.mul
    ((continuous_const.mul (hderiv.comp (by fun_prop : Continuous (fun p : aW => p 1)))).mul
      z4)
  have hbound : (gsZ (F.metric q) hc has hst htb).area ≤
      ∫ p in pJ, density p := by
    apply setIntegral_mono_on
      (gsZ (F.metric q) hc has hst htb).a2y
      (hdensity.continuousOn.integrableOn_compact gsY)
      gsY.isClosed.measurableSet
    intro p _
    have hp : g8 (p 0) (p 1) = p := by
      ext i
      fin_cases i <;> rfl
    have h := tVV bounds hK2 hc has hst htb hq (p 0) (p 1)
    rw [hp] at h
    simpa only [tV9, density, factor, tau, mul_assoc] using h
  have hinner (y : ℝ) :
      (∫ x in (0 : ℝ)..c9, density (g8 x y)) =
        factor * (((t - s) * deriv Real.smoothTransition y) * aDk F c (tau y)) := by
    change (∫ x in (0 : ℝ)..c9, factor *
      (((t - s) * deriv Real.smoothTransition y) *
        (ah2 F c (tau y) x * oc F c (tau y) x))) = _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  have hint : (∫ p in pJ, density p) =
      factor * ∫ r in s..t, aDk F c r := by
    rw [tV8 hdensity]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact Real.tWa hst
      ((oY.fcs F c hc).mono
        (fun _ hr => ⟨has.le.trans hr.1, hr.2.trans htb.le⟩))
  exact hbound.trans_eq hint
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open MeasureTheory AddCircle Filter Set
open scoped NNReal ENNReal Topology intervalIntegral
namespace PoincareMT.u9
theorem tFQ
    {L : ℝ} [Fact (0 < L)]
    {E : Type*} [Qo E] [Ja ℝ E]
    [FiniteDimensional ℝ E]
    (f h : ℕ → C(Qe L, E)) (psi : ℕ → ℝ → ℝ)
    {ell : ℝ} (hell : 0 < ell) {k : ℝ≥0}
    (aad : ∀ j, Qi ℝ 1 (psi j))
    (hshift : ∀ j x, psi j (x + L) = psi j x + L)
    (hderiv : ∀ j x, ell ≤ deriv (psi j) x)
    (ae0 : ∀ eps : ℝ, 0 < eps → ∃ N : ℕ,
      ∀ j ≥ N, ∀ m ≥ N, ∀ x ∈ Icc 0 L, |psi j x - psi m x| < eps)
    (hL2 : CauchySeq (fun j =>
      ContinuousMap.toLp 2 (haarAddCircle (T := L)) ℝ (f j)))
    (hcomp : ∀ (j : ℕ) (x : ℝ), h j (x : Qe L) =
      f j (psi j x : Qe L))
    (zO : ∀ j, Qu k (fun x : ℝ => h j (x : Qe L))) :
    CauchySeq h := by
  classical
  have hL : 0 < L := Fact.out
  let T : C(Qe L, E) →L[ℝ] Lp E 2 (haarAddCircle (T := L)) :=
    ContinuousMap.toLp 2 haarAddCircle ℝ
  have hp (j : ℕ) : Function.Periodic (fun x : ℝ => (psi j x : Qe L)) L := by
    intro x
    change (psi j (x + L) : AddCircle L) = (psi j x : AddCircle L)
    rw [hshift j, AddCircle.coe_add_period]
  let dQ (j : ℕ) : C(Qe L, Qe L) :=
    ⟨(hp j).lift,
      (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples L)).continuous_iff.mpr
        ((AddCircle.continuous_mk' L).comp (aad j).continuous)⟩
  have aaV (j : ℕ) (x : ℝ) : dQ j (x : Qe L) = (psi j x : Qe L) :=
    Function.Periodic.lift_coe (hp j) x
  have hident (j : ℕ) : h j = (f j).comp (dQ j) := by
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    change h j (x : AddCircle L) = f j (dQ j (x : AddCircle L))
    rw [aaV]
    exact hcomp j x
  have hnorm (u : C(Qe L, E)) :
      ‖T u‖ ^ 2 = ∫ z : Qe L, ‖u z‖ ^ 2 ∂haarAddCircle := by
    rw [Lp.norm_def, eLpNorm_congr_ae
      (ContinuousMap.coeFn_toLp (p := 2) haarAddCircle (𝕜 := ℝ) u),
      toReal_eLpNorm (u.memLp (p := 2) (μ := haarAddCircle) ℝ).1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        (u.memLp (p := 2) (μ := haarAddCircle) ℝ).1]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, inv_eq_one_div, ← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  have p8 (u : C(Qe L, E)) :
      Function.Periodic (fun x : ℝ => u (x : Qe L)) L := by
    intro x
    change u ((x + L : ℝ) : AddCircle L) = u (x : AddCircle L)
    rw [AddCircle.coe_add_period]
  have bED (u : C(Qe L, E)) :
      (∫ z : Qe L, ‖u z‖ ^ 2 ∂haarAddCircle) =
        L⁻¹ * ∫ x in (0 : ℝ)..L, ‖u (x : Qe L)‖ ^ 2 := by
    rw [integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage L 0]
    simp only [zero_add, smul_eq_mul]
  have hsq (j : ℕ) (u : C(Qe L, E)) :
      ‖T (u.comp (dQ j))‖ ^ 2 ≤ ell⁻¹ * ‖T u‖ ^ 2 := by
    have hsub := (p8 u).oi9
      (u.continuous.comp (AddCircle.continuous_mk' L)) hL
      (aad j) (hshift j) hell (hderiv j)
    rw [hnorm, hnorm, bED, bED]
    calc
      _ = L⁻¹ * ∫ x in (0 : ℝ)..L, ‖u (psi j x : Qe L)‖ ^ 2 := rfl
      _ ≤ L⁻¹ * (ell⁻¹ * ∫ x in (0 : ℝ)..L, ‖u (x : Qe L)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL.le)
      _ = _ := by ring
  let C : ℝ := Real.sqrt ell⁻¹
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hbound (j : ℕ) (u : C(Qe L, E)) :
      ‖T (u.comp (dQ j))‖ ≤ C * ‖T u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hell.le)]
    exact hsq j u
  have ate (u : C(Qe L, E)) : ‖T u‖ ≤ ‖u‖ := by
    have hT : ‖T‖ ≤ 1 := by
      simpa [T, measureUnivNNReal] using
        (ContinuousMap.toLp_norm_le (p := 2) (𝕜 := ℝ) (E := E) haarAddCircle)
    calc
      _ ≤ ‖T‖ * ‖u‖ := T.le_opNorm u
      _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg u)
      _ = ‖u‖ := one_mul _
  apply ofL h _ zO
  apply Metric.cauchySeq_iff.mpr
  intro eps oQ
  let d : ℝ := eps / (8 * (C + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  have b4M : 8 * (C + 1) * d = eps := by dsimp [d]; field_simp
  have cQ : C * d < eps / 4 := by nlinarith [mul_nonneg hC hd.le]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL2 d hd
  obtain ⟨eta, jh, hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (f N).continuous)
    (eps / 4) (by positivity)
  obtain ⟨M, hM⟩ := ae0 eta jh
  refine ⟨max N M, fun j hj m hm => ?_⟩
  have hjN : N ≤ j := (le_max_left N M).trans hj
  have hmN : N ≤ m := (le_max_left N M).trans hm
  have hjM : M ≤ j := (le_max_right N M).trans hj
  have hmM : M ≤ m := (le_max_right N M).trans hm
  have hleft : ‖T ((f j - f N).comp (dQ j))‖ < eps / 4 := by
    have hn : ‖T (f j - f N)‖ < d := by
      simpa only [T, map_sub, dist_eq_norm] using hN j hjN N le_rfl
    exact (hbound j _).trans_lt
      ((mul_le_mul_of_nonneg_left hn.le hC).trans_lt cQ)
  have hright : ‖T ((f N - f m).comp (dQ m))‖ < eps / 4 := by
    have hn : ‖T (f N - f m)‖ < d := by
      simpa only [T, map_sub, dist_eq_norm] using hN N le_rfl m hmN
    exact (hbound m _).trans_lt
      ((mul_le_mul_of_nonneg_left hn.le hC).trans_lt cQ)
  have agG : ‖T ((f N).comp (dQ j) - (f N).comp (dQ m))‖ ≤ eps / 4 := by
    apply (ate _).trans
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    let x : ℝ := equivIco L 0 z
    have hx : x ∈ Icc 0 L := by
      have hx' := (equivIco L 0 z).property
      exact ⟨hx'.1, by simpa only [zero_add] using hx'.2.le⟩
    have hz : (x : Qe L) = z := coe_equivIco
    rw [← hz]
    change ‖f N (dQ j (x : AddCircle L)) - f N (dQ m (x : AddCircle L))‖ ≤ _
    rw [aaV, aaV]
    have hdist : dist (psi j x : Qe L) (psi m x : Qe L) < eta := by
      calc
        _ = ‖((psi j x - psi m x : ℝ) : Qe L)‖ := by
          rw [dist_eq_norm, QuotientAddGroup.mk_sub]
        _ ≤ ‖psi j x - psi m x‖ := QuotientAddGroup.norm_mk_le_norm
        _ < eta := by simpa only [Real.norm_eq_abs] using hM j hjM m hmM x hx
    exact (by simpa only [dist_eq_norm] using (hcont hdist).le)
  have hdecomp : h j - h m = (f j - f N).comp (dQ j) +
      ((f N).comp (dQ j) - (f N).comp (dQ m)) + (f N - f m).comp (dQ m) := by
    rw [hident j, hident m]
    ext z
    change f j (dQ j z) - f m (dQ m z) =
      (f j (dQ j z) - f N (dQ j z)) +
        (f N (dQ j z) - f N (dQ m z)) + (f N (dQ m z) - f m (dQ m z))
    abel
  change dist (T (h j)) (T (h m)) < eps
  rw [dist_eq_norm, ← map_sub, hdecomp, map_add, map_add]
  have tL6 := norm_add_le
    (T ((f j - f N).comp (dQ j)) + T ((f N).comp (dQ j) - (f N).comp (dQ m)))
    (T ((f N - f m).comp (dQ m)))
  have tL7 := norm_add_le (T ((f j - f N).comp (dQ j)))
    (T ((f N).comp (dQ j) - (f N).comp (dQ m)))
  linarith
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set MeasureTheory
open scoped Manifold ContDiff intervalIntegral
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
theorem tCU (P : oY.ac5 F circumference)
    (t : ℝ) {N : ℕ} (polygon : aO2 (F.metric t) (F.connection t) N)
    (hN : 0 < N) (j : Fin N) :
    let gamma := aOo P (aZx polygon)
    let density := fun x => ah2 P.flow (fun s _ => gamma s) t x *
      oc P.flow (fun s _ => gamma s) t x
    IntervalIntegrable density volume (acv N j)
        (acv N j + agY N) ∧
      (∫ x in acv N j..(acv N j + agY N), density x) ≤
        Real.pi := by
  let A := (polygon.side j).speed
  let B := circumference / c9
  let density := fun x =>
    ah2 P.flow (fun s _ => aOo P (aZx polygon) s) t x *
      oc P.flow (fun s _ => aOo P (aZx polygon) s) t x
  let q := fun x => A * B * |deriv (aPH N) x| /
    (A ^ 2 * aPH N x ^ 2 + B ^ 2)
  have hB : 0 < B := div_pos P.circle.positive Real.two_pi_pos
  have hD (x : ℝ) : 0 < A ^ 2 * aPH N x ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg A) (sq_nonneg (aPH N x)))
      (sq_pos_of_pos hB)
  have hf : Continuous (aPH N) := (d45 N).continuous
  have hdf : Continuous (deriv (aPH N)) :=
    ((d45 N).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).continuous_deriv_one
  have hq : Continuous q := (continuous_const.mul hdf.abs).div
    ((continuous_const.mul (hf.pow 2)).add continuous_const) (fun x => (hD x).ne')
  have hab : acv N j ≤ acv N j + agY N :=
    le_add_of_nonneg_right (bve hN).le
  have heq : EqOn density q (Ioo (acv N j)
      (acv N j + agY N)) := fun _ hx =>
    tCV P t polygon hN j hx
  constructor
  · apply (hq.intervalIntegrable _ _).congr_uIoo
    rw [uIoo_of_le hab]
    exact heq.symm
  · change (∫ x in acv N j..(acv N j + agY N), density x) ≤ _
    rw [intervalIntegral.integral_congr_Ioo_of_le hab heq]
    exact tB9 hN (polygon.side j).eK1 hB _
theorem oep (P : oY.ac5 F circumference)
    (t : ℝ) {N : ℕ} (polygon : aO2 (F.metric t) (F.connection t) N)
    (hN : 0 < N) :
    aDk P.flow
      (fun x _ => aOo P (aZx polygon) x) t ≤
        (N : ℝ) * Real.pi := by
  let ell := agY N
  let density := fun x =>
    ah2 P.flow (fun s _ => aOo P (aZx polygon) s) t x *
      oc P.flow (fun s _ => aOo P (aZx polygon) s) t x
  have hcell := tCU P t polygon hN
  have hint (k : ℕ) (hk : k < N) :
      IntervalIntegrable density volume ((k : ℝ) * ell) (((k + 1 : ℕ) : ℝ) * ell) := by
    simpa only [acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      (hcell ⟨k, hk⟩).1
  have hsum : (∑ j : Fin N,
      ∫ x in acv N j..(acv N j + ell), density x) =
        ∫ x in (0 : ℝ)..c9, density x := by
    have bH9 := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k : ℕ => (k : ℝ) * ell) (n := N) (μ := volume) hint
    rw [← Fin.sum_univ_eq_sum_range] at bH9
    simpa only [ell, acv, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      Nat.cast_zero, zero_mul, bLm hN, c9] using bH9
  change (∫ x in (0 : ℝ)..c9, density x) ≤ (N : ℝ) * Real.pi
  rw [← hsum]
  calc
    _ ≤ ∑ _j : Fin N, Real.pi := Finset.sum_le_sum (fun j _ => (hcell j).2)
    _ = (N : ℝ) * Real.pi := by simp
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) {c d : ℝ → ℝ → M}
  {phi : ℝ → ℝ} {t : ℝ}
theorem tPI (hd : aeE F d)
    (jw : Qi ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    (∫ y in (0 : ℝ)..c9, abB F c t y * oc F c t y) =
      ∫ y in (0 : ℝ)..c9, abB F d t y * oc F d t y := by
  calc
    _ = ∫ y in (0 : ℝ)..c9,
        abB F (fun z s => d (phi z) s) t y *
          oc F (fun z s => d (phi z) s) t y := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [fH7 F hcd, d5e F hcd]
    _ = _ := tPJ F d hd jw hpos hshift ht
theorem tPy (hd : aeE F d)
    (jw : Qi ℝ 1 phi) (hpos : ∀ y, 0 < deriv phi y)
    (hshift : ∀ y, phi (y + c9) = phi y + c9)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    {K0 K1 K2 : ℝ} (hE : epu F d K0 K1 K2) (ht : t ∈ Ioo a b) :
    deriv (aik F c) t +
        (∫ y in (0 : ℝ)..c9, abB F c t y * oc F c t y) ≤
      K2 * aik F c t := by
  have ht' := Ioo_subset_Icc_self ht
  have c9r : Qg (fun y => abB F d t y * oc F d t y) :=
    ((oY.c8X F d hd).mul
      (oY.bdE F d hd)).comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht'⟩)
  have bFi : IntervalIntegrable
      (fun y => abB F d t y * oc F d t y)
      MeasureTheory.volume 0 c9 := c9r.intervalIntegrable 0 c9
  have hvint := hE.fdw t ht'
  have tPK : (∫ y in (0 : ℝ)..c9,
      (K2 - abB F d t y) * oc F d t y) =
      K2 * aik F d t -
        ∫ y in (0 : ℝ)..c9, abB F d t y * oc F d t y := by
    simp_rw [sub_mul]
    rw [intervalIntegral.integral_sub (hvint.const_mul K2) bFi,
      intervalIntegral.integral_const_mul]
    rfl
  have hbound := hE.hOG t ht
  rw [tPK] at hbound
  have heq : aik F c =ᶠ[𝓝 t] aik F d := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact h3V F hd jw hpos hshift hs (hcd s hs)
  rw [heq.deriv_eq, tPI F hd jw hpos hshift ht' (hcd t ht'),
    h3V F hd jw hpos hshift ht' (hcd t ht')]
  linarith only [hbound]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) {c d : ℝ → ℝ → M}
  {phi : ℝ → ℝ} {t x : ℝ}
theorem tPT (hd : aeE F d)
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    oc F c t x = deriv phi x * oc F d t (phi x) := by
  rw [d5e F hcd]
  exact cr5 F d
    ((hd.wA_regular t ht (phi x)).mdifferentiableAt (by norm_num))
    (jw x).hasDerivAt (hpos x).le
theorem k1F (hd : aeE F d)
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    abB F c t x = abB F d t (phi x) := by
  rw [fH7 F hcd]
  exact fcZ F d
    ((hd.wA_regular t ht).mdifferentiable (by norm_num)) jw hpos
    ((oY.dO3 F d hd ht (phi x)).mdifferentiableAt (by simp))
theorem tPG (hd : aeE F d)
    (jw : Qi ℝ 2 phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    Qi ℝ 1 (oc F c t) := by
  have heq : oc F c t = fun y => deriv phi y * oc F d t (phi y) :=
    funext fun _ => tPT F hd
      (jw.differentiable (by norm_num)) hpos ht hcd
  rw [heq]
  have c9o : Qi ℝ 1 (deriv phi) := jw.deriv'
  exact c9o.mul ((oY.c8U F d hd ht).comp (jw.of_le (by norm_num)))
theorem okN (hd : aeE F d)
    (jw : Qi ℝ 2 phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Ioo a b) (hcd : ∀ y, c y t = d (phi y) t) :
    Qi ℝ 2 (abB F c t) := by
  have heq : abB F c t = fun y => abB F d t (phi y) :=
    funext fun _ => k1F F hd
      (jw.differentiable (by norm_num)) hpos (Ioo_subset_Icc_self ht) hcd
  rw [heq]
  have hq : Qi ℝ ∞ (abB F d t) :=
    (oY.cG9 F d hd).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)
  exact (hq.of_le (by decide)).comp jw
theorem tPH (hd : aeE F d)
    (jw : Qi ℝ 2 phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Ioo a b) (hcd : ∀ y, c y t = d (phi y) t)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    Qi ℝ 2 (ati F c epsilon t) := by
  exact ((okN F hd jw hpos ht hcd).add
    contDiff_const).sqrt (fun y => (oY.h4c F c hepsilon t y).ne')
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff intervalIntegral
universe u
namespace PoincareMT
open oY
variable {n : Nat} {M : Type u} [Qb M]
  [Qc (Qa Real (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : Real}
theorem okp
    (F : bY n M (Icc a b)) (c : Real → Real → M)
    (hc : aeE F c) {s r alpha beta : Real}
    (hs : s ∈ Icc a b) (hr : 0 < r) (hrL : r ≤ aik F c s)
    (hab : alpha ≤ beta) (_habPeriod : beta ≤ alpha + c9)
    (cQ : akH F c s alpha beta ≤ r / 2) :
    ∃ lo x0 hi : Real,
      lo ≤ alpha ∧ alpha ≤ x0 ∧ x0 ≤ beta ∧ beta ≤ hi ∧
      hi ≤ lo + c9 ∧
      akH F c s lo x0 = r / 2 ∧
      akH F c s x0 hi = r / 2 ∧
      akH F c s lo hi = r ∧
      akH F c s alpha x0 = akH F c s alpha beta / 2 ∧
      akH F c s x0 beta = akH F c s alpha beta / 2 := by
  obtain ⟨_, sigma, oA, _, _, _, hpos, _, hshift, _⟩ :=
    u9.hT6 F (fun x => c x s) s
      (hc.periodic s hs) (hc.wA_regular s hs) (hc.immersed s hs)
  have hmono : StrictMono (sigma : Real → Real) := strictMono_of_deriv_pos hpos
  have hV : Qg (oc F c s) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, hs⟩)
  have anz (u v : Real) :
      akH F c s u v = sigma v - sigma u := by
    rw [oA v, oA u]
    exact (intervalIntegral.integral_interval_sub_left
      (hV.intervalIntegrable 0 v) (hV.intervalIntegrable 0 u)).symm
  have cZy (x : Real) :
      sigma (x + c9) = sigma x + aik F c s := hshift x
  let middle : Real := (sigma alpha + sigma beta) / 2
  let lo : Real := sigma.symm (middle - r / 2)
  let x0 : Real := sigma.symm middle
  let hi : Real := sigma.symm (middle + r / 2)
  have hlo : sigma lo = middle - r / 2 := sigma.apply_symm_apply _
  have hx0 : sigma x0 = middle := sigma.apply_symm_apply _
  have hhi : sigma hi = middle + r / 2 := sigma.apply_symm_apply _
  have hab' := hmono.monotone hab
  have aEn : sigma beta - sigma alpha ≤ r / 2 := by
    rwa [anz] at cQ
  refine ⟨lo, x0, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply hmono.le_iff_le.mp
    rw [hlo]
    dsimp only [middle]
    linarith
  · apply hmono.le_iff_le.mp
    rw [hx0]
    dsimp only [middle]
    linarith
  · apply hmono.le_iff_le.mp
    rw [hx0]
    dsimp only [middle]
    linarith
  · apply hmono.le_iff_le.mp
    rw [hhi]
    dsimp only [middle]
    linarith
  · apply hmono.le_iff_le.mp
    rw [hhi, cZy, hlo]
    linarith
  · rw [anz, hx0, hlo]
    ring
  · rw [anz, hhi, hx0]
    ring
  · rw [anz, hhi, hlo]
    ring
  · rw [anz, anz, hx0]
    dsimp only [middle]
    ring
  · rw [anz, anz, hx0]
    dsimp only [middle]
    ring
theorem tOy
    (F : bY n M (Icc a b)) (c : Real → Real → M)
    (hc : aeE F c) {K0 K1 K2 : Real}
    (af6 : awg F K0 K1 K2)
    {s t r alpha beta x0 : Real}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hr : 0 < r) (hleft : alpha ≤ x0) (hright : x0 ≤ beta)
    (tOz : akH F c s alpha x0 ≤ r / 4)
    (tOA : akH F c s x0 beta ≤ r / 4)
    (hexp : Real.exp (K2 * (t - s)) ≤ 3 / 2)
    (psi : Real → Real)
    (bu5 : ∀ z, |z| ≤ 3 / 8 → psi z = 1) :
    ∀ x ∈ Icc alpha beta, psi (akH F c t x0 x / r) = 1 := by
  have jrn : akH F c t alpha x0 ≤ 3 * r / 8 := by
    calc
      _ ≤ akH F c s alpha x0 * Real.exp (K2 * (t - s)) :=
        jro F c hc af6 hleft hs ht hst
      _ ≤ (r / 4) * Real.exp (K2 * (t - s)) :=
        mul_le_mul_of_nonneg_right tOz (Real.exp_pos _).le
      _ ≤ (r / 4) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * r / 8 := by ring
  have k1C : akH F c t x0 beta ≤ 3 * r / 8 := by
    calc
      _ ≤ akH F c s x0 beta * Real.exp (K2 * (t - s)) :=
        jro F c hc af6 hright hs ht hst
      _ ≤ (r / 4) * Real.exp (K2 * (t - s)) :=
        mul_le_mul_of_nonneg_right tOA (Real.exp_pos _).le
      _ ≤ (r / 4) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 3 * r / 8 := by ring
  have hV : Qg (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, ht⟩)
  intro x hx
  have hbound : |akH F c t x0 x| ≤ 3 * r / 8 := by
    obtain hxx0 | hx0x := le_total x x0
    · have hnonneg : 0 ≤ akH F c t x x0 :=
        intervalIntegral.integral_nonneg_of_forall hxx0 (aPJ F c t)
      have acM : akH F c t x x0 ≤
          akH F c t alpha x0 :=
        intervalIntegral.integral_mono_interval hx.1 hxx0 le_rfl
          (Filter.Eventually.of_forall (aPJ F c t))
          (hV.intervalIntegrable _ _)
      have ano : akH F c t x0 x = -akH F c t x x0 :=
        intervalIntegral.integral_symm x x0
      rw [ano, abs_neg, abs_of_nonneg hnonneg]
      exact acM.trans jrn
    · have hnonneg : 0 ≤ akH F c t x0 x :=
        intervalIntegral.integral_nonneg_of_forall hx0x (aPJ F c t)
      have acM : akH F c t x0 x ≤
          akH F c t x0 beta :=
        intervalIntegral.integral_mono_interval le_rfl hx0x hx.2
          (Filter.Eventually.of_forall (aPJ F c t))
          (hV.intervalIntegrable _ _)
      rw [abs_of_nonneg hnonneg]
      exact acM.trans k1C
  apply bu5
  rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
  linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNv [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (j : ℕ)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let R := D.wX
    let T := D.j7 D.v9
    let U := D.j7 T
    let J := D.j7 R
    let S := afv F c t
    let H := abb F c 0 t
    let B := abb F c 1 t
    let Z := abb F c j t
    let W := abb F c (j + 1) t
    let E := fun y => R (c y t) ![H y, S y, Z y, S y] -
      2 * T (c y t) ![S y, S y, Z y] + T (c y t) ![Z y, S y, S y]
    DifferentiableAt ℝ E x ∧
      ab4 F c t E x =
        (R (c x t) ![H x, S x, W x, S x] -
          2 * T (c x t) ![S x, S x, W x] + T (c x t) ![W x, S x, S x]) +
        (J (c x t) ![S x, H x, S x, Z x, S x] +
          R (c x t) ![B x, S x, Z x, S x] + R (c x t) ![H x, S x, Z x, H x] -
          2 * U (c x t) ![S x, S x, S x, Z x] + U (c x t) ![S x, Z x, S x, S x] -
          2 * T (c x t) ![H x, S x, Z x] - 2 * T (c x t) ![S x, H x, Z x] +
          2 * T (c x t) ![Z x, S x, H x]) := by
  let D := F.connection t
  let R := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 R
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 0 z.2 z.1
  let B : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 1 z.2 z.1
  let Z : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c j z.2 z.1
  let W : (y : ℝ) → TangentSpace (𝓡 n) (c y t) := abb F c (j + 1) t
  let YR : Fin 4 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![H, S, Z, S]
  let YT : Fin 3 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![S, S, Z]
  let YT' : Fin 3 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![Z, S, S]
  let fR : ℝ → ℝ := fun y => R (c y t) ![H (y, t), S (y, t), Z (y, t), S (y, t)]
  let fT : ℝ → ℝ := fun y => T (c y t) ![S (y, t), S (y, t), Z (y, t)]
  let fT' : ℝ → ℝ := fun y => T (c y t) ![Z (y, t), S (y, t), S (y, t)]
  have h2W (z : ℝ × ℝ) : (fun i => YR i z) = ![H z, S z, Z z, S z] := by
    funext i
    fin_cases i <;> rfl
  have fIC (z : ℝ × ℝ) : (fun i => YT i z) = ![S z, S z, Z z] := by
    funext i
    fin_cases i <;> rfl
  have h2Y (z : ℝ × ℝ) : (fun i => YT' i z) = ![Z z, S z, S z] := by
    funext i
    fin_cases i <;> rfl
  change DifferentiableAt ℝ (fun y => fR y - 2 * fT y + fT' y) x ∧
    ab4 F c t (fun y => fR y - 2 * fT y + fT' y) x =
      (R (c x t) ![H (x, t), S (x, t), W x, S (x, t)] -
        2 * T (c x t) ![S (x, t), S (x, t), W x] +
        T (c x t) ![W x, S (x, t), S (x, t)]) +
      (J (c x t) ![S (x, t), H (x, t), S (x, t), Z (x, t), S (x, t)] +
        R (c x t) ![B (x, t), S (x, t), Z (x, t), S (x, t)] +
        R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)] -
        2 * U (c x t) ![S (x, t), S (x, t), S (x, t), Z (x, t)] +
        U (c x t) ![S (x, t), Z (x, t), S (x, t), S (x, t)] -
        2 * T (c x t) ![H (x, t), S (x, t), Z (x, t)] -
        2 * T (c x t) ![S (x, t), H (x, t), Z (x, t)] +
        2 * T (c x t) ![Z (x, t), S (x, t), H (x, t)])
  have hS := czy F c hc
  have hH := u9.bsO F c hc 0
  have hZ := u9.bsO F c hc j
  have hYR (i : Fin 4) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YR i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hH
    · exact hS
    · exact hZ
    · exact hS
  have hYT (i : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YT i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hS
    · exact hS
    · exact hZ
  have h3d (i : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YT' i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hZ
    · exact hS
    · exact hS
  have hR := M04.isSmoothCovariantTensor_riemannEvaluation D
  have hT := M04.aBA D
    (M04.isSmoothCovariantTensor_ricciEvaluation D)
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have hRs : DifferentiableAt ℝ fR x := by
    have h := (dlM D R hR aak (fun i y => YR i (y, t))
      (fun i => (((hYR i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [h2W] using h
  have hTs : DifferentiableAt ℝ fT x := by
    have h := (dlM D T hT aak (fun i y => YT i (y, t))
      (fun i => (((hYT i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [fIC] using h
  have czz : DifferentiableAt ℝ fT' x := by
    have h := (dlM D T hT aak (fun i y => YT' i (y, t))
      (fun i => (((h3d i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [h2Y] using h
  refine ⟨hRs.sub (hTs.const_mul 2) |>.add czz, ?_⟩
  have csn := dO6 F c hc R hR YR hYR ht x
  have cZB := dO6 F c hc T hT YT hYT ht x
  have d5K := dO6 F c hc T hT YT' h3d ht x
  have h3h (i : Fin 4) :
      R (c x t) (Function.update (fun l => YR l (x, t)) i
        (arh F c t (fun y => YR i (y, t)) x)) =
      (![R (c x t) ![B (x, t), S (x, t), Z (x, t), S (x, t)],
        R (c x t) ![H (x, t), H (x, t), Z (x, t), S (x, t)],
        R (c x t) ![H (x, t), S (x, t), W x, S (x, t)],
        R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)]] : Fin 4 → ℝ) i := by
    fin_cases i <;> apply congrArg (R (c x t)) <;> funext l <;> fin_cases l <;> rfl
  have fID (i : Fin 3) :
      T (c x t) (Function.update (fun l => YT l (x, t)) i
        (arh F c t (fun y => YT i (y, t)) x)) =
      (![T (c x t) ![H (x, t), S (x, t), Z (x, t)],
        T (c x t) ![S (x, t), H (x, t), Z (x, t)],
        T (c x t) ![S (x, t), S (x, t), W x]] : Fin 3 → ℝ) i := by
    fin_cases i <;> apply congrArg (T (c x t)) <;> funext l <;> fin_cases l <;> rfl
  have k0Q (i : Fin 3) :
      T (c x t) (Function.update (fun l => YT' l (x, t)) i
        (arh F c t (fun y => YT' i (y, t)) x)) =
      (![T (c x t) ![W x, S (x, t), S (x, t)],
        T (c x t) ![Z (x, t), H (x, t), S (x, t)],
        T (c x t) ![Z (x, t), S (x, t), H (x, t)]] : Fin 3 → ℝ) i := by
    fin_cases i <;> apply congrArg (T (c x t)) <;> funext l <;> fin_cases l <;> rfl
  simp_rw [h3h] at csn
  simp_rw [fID] at cZB
  simp_rw [k0Q] at d5K
  simp only [h2W] at csn
  simp only [fIC] at cZB
  simp only [h2Y] at d5K
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at csn cZB d5K
  change ab4 F c t fR x =
    J (c x t) ![S (x, t), H (x, t), S (x, t), Z (x, t), S (x, t)] +
      (R (c x t) ![B (x, t), S (x, t), Z (x, t), S (x, t)] +
        (R (c x t) ![H (x, t), H (x, t), Z (x, t), S (x, t)] +
          (R (c x t) ![H (x, t), S (x, t), W x, S (x, t)] +
            R (c x t) ![H (x, t), S (x, t), Z (x, t), H (x, t)]))) at csn
  change ab4 F c t fT x =
    U (c x t) ![S (x, t), S (x, t), S (x, t), Z (x, t)] +
      (T (c x t) ![H (x, t), S (x, t), Z (x, t)] +
        (T (c x t) ![S (x, t), H (x, t), Z (x, t)] +
          T (c x t) ![S (x, t), S (x, t), W x])) at cZB
  change ab4 F c t fT' x =
    U (c x t) ![S (x, t), Z (x, t), S (x, t), S (x, t)] +
      (T (c x t) ![W x, S (x, t), S (x, t)] +
        (T (c x t) ![Z (x, t), H (x, t), S (x, t)] +
          T (c x t) ![Z (x, t), S (x, t), H (x, t)])) at d5K
  have hzero : R (c x t) ![H (x, t), H (x, t), Z (x, t), S (x, t)] = 0 := by
    change D.jW (c x t) (H (x, t)) (H (x, t)) (Z (x, t)) (S (x, t)) = 0
    rw [aO.jW, M04.fdg, map_zero]
    rfl
  have hsym : T (c x t) ![Z (x, t), H (x, t), S (x, t)] =
      T (c x t) ![Z (x, t), S (x, t), H (x, t)] :=
    M04.gsl D (c x t) _ _ _
  have cyf : ab4 F c t (fun y => fR y - 2 * fT y + fT' y) x =
      ab4 F c t fR x - 2 * ab4 F c t fT x +
        ab4 F c t fT' x := by
    have hd : HasDerivAt (fun y => fR y - 2 * fT y + fT' y)
        (deriv fR x - 2 * deriv fT x + deriv fT' x) x :=
      (hRs.hasDerivAt.sub (hTs.hasDerivAt.const_mul 2)).add czz.hasDerivAt
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  rw [cyf, csn, cZB, d5K, hzero, hsym]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem tNw [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let R := D.wX
    let T := D.j7 D.v9
    let U := D.j7 T
    let J := D.j7 R
    let S := afv F c t
    let H := abb F c 0 t
    let B := abb F c 1 t
    let C := abb F c 2 t
    let E := fun y => R (c y t) ![H y, S y, B y, S y] -
      2 * T (c y t) ![S y, S y, B y] + T (c y t) ![B y, S y, S y]
    DifferentiableAt ℝ E x ∧
      ab4 F c t E x =
        (R (c x t) ![H x, S x, C x, S x] -
          2 * T (c x t) ![S x, S x, C x] + T (c x t) ![C x, S x, S x]) +
        (J (c x t) ![S x, H x, S x, B x, S x] +
          R (c x t) ![B x, S x, B x, S x] + R (c x t) ![H x, S x, B x, H x] -
          2 * U (c x t) ![S x, S x, S x, B x] + U (c x t) ![S x, B x, S x, S x] -
          2 * T (c x t) ![H x, S x, B x] - 2 * T (c x t) ![S x, H x, B x] +
          2 * T (c x t) ![B x, S x, H x]) := by
  let D := F.connection t
  let R := D.wX
  let T := D.j7 D.v9
  let U := D.j7 T
  let J := D.j7 R
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 0 z.2 z.1
  let B : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 1 z.2 z.1
  let C : (y : ℝ) → TangentSpace (𝓡 n) (c y t) := abb F c 2 t
  let YR : Fin 4 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![H, S, B, S]
  let YT : Fin 3 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![S, S, B]
  let YT' : Fin 3 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![B, S, S]
  let fR : ℝ → ℝ := fun y => R (c y t) ![H (y, t), S (y, t), B (y, t), S (y, t)]
  let fT : ℝ → ℝ := fun y => T (c y t) ![S (y, t), S (y, t), B (y, t)]
  let fT' : ℝ → ℝ := fun y => T (c y t) ![B (y, t), S (y, t), S (y, t)]
  have h2W (z : ℝ × ℝ) : (fun i => YR i z) = ![H z, S z, B z, S z] := by
    funext i
    fin_cases i <;> rfl
  have fIC (z : ℝ × ℝ) : (fun i => YT i z) = ![S z, S z, B z] := by
    funext i
    fin_cases i <;> rfl
  have h2Y (z : ℝ × ℝ) : (fun i => YT' i z) = ![B z, S z, S z] := by
    funext i
    fin_cases i <;> rfl
  change DifferentiableAt ℝ (fun y => fR y - 2 * fT y + fT' y) x ∧
    ab4 F c t (fun y => fR y - 2 * fT y + fT' y) x =
      (R (c x t) ![H (x, t), S (x, t), C x, S (x, t)] -
        2 * T (c x t) ![S (x, t), S (x, t), C x] +
        T (c x t) ![C x, S (x, t), S (x, t)]) +
      (J (c x t) ![S (x, t), H (x, t), S (x, t), B (x, t), S (x, t)] +
        R (c x t) ![B (x, t), S (x, t), B (x, t), S (x, t)] +
        R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)] -
        2 * U (c x t) ![S (x, t), S (x, t), S (x, t), B (x, t)] +
        U (c x t) ![S (x, t), B (x, t), S (x, t), S (x, t)] -
        2 * T (c x t) ![H (x, t), S (x, t), B (x, t)] -
        2 * T (c x t) ![S (x, t), H (x, t), B (x, t)] +
        2 * T (c x t) ![B (x, t), S (x, t), H (x, t)])
  have hS := czy F c hc
  have hH := u9.bsO F c hc 0
  have hB := u9.bsO F c hc 1
  have hYR (i : Fin 4) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YR i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hH
    · exact hS
    · exact hB
    · exact hS
  have hYT (i : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YT i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hS
    · exact hS
    · exact hB
  have h3d (i : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YT' i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hB
    · exact hS
    · exact hS
  have hR := M04.isSmoothCovariantTensor_riemannEvaluation D
  have hT := M04.aBA D
    (M04.isSmoothCovariantTensor_ricciEvaluation D)
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have hRs : DifferentiableAt ℝ fR x := by
    have h := (dlM D R hR aak (fun i y => YR i (y, t))
      (fun i => (((hYR i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [h2W] using h
  have hTs : DifferentiableAt ℝ fT x := by
    have h := (dlM D T hT aak (fun i y => YT i (y, t))
      (fun i => (((hYT i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [fIC] using h
  have czz : DifferentiableAt ℝ fT' x := by
    have h := (dlM D T hT aak (fun i y => YT' i (y, t))
      (fun i => (((h3d i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [h2Y] using h
  refine ⟨hRs.sub (hTs.const_mul 2) |>.add czz, ?_⟩
  have csn := dO6 F c hc R hR YR hYR ht x
  have cZB := dO6 F c hc T hT YT hYT ht x
  have d5K := dO6 F c hc T hT YT' h3d ht x
  have h3h (i : Fin 4) :
      R (c x t) (Function.update (fun j => YR j (x, t)) i
        (arh F c t (fun y => YR i (y, t)) x)) =
      (![R (c x t) ![B (x, t), S (x, t), B (x, t), S (x, t)],
        R (c x t) ![H (x, t), H (x, t), B (x, t), S (x, t)],
        R (c x t) ![H (x, t), S (x, t), C x, S (x, t)],
        R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)]] : Fin 4 → ℝ) i := by
    fin_cases i <;> apply congrArg (R (c x t)) <;> funext j <;> fin_cases j <;> rfl
  have fID (i : Fin 3) :
      T (c x t) (Function.update (fun j => YT j (x, t)) i
        (arh F c t (fun y => YT i (y, t)) x)) =
      (![T (c x t) ![H (x, t), S (x, t), B (x, t)],
        T (c x t) ![S (x, t), H (x, t), B (x, t)],
        T (c x t) ![S (x, t), S (x, t), C x]] : Fin 3 → ℝ) i := by
    fin_cases i <;> apply congrArg (T (c x t)) <;> funext j <;> fin_cases j <;> rfl
  have k0Q (i : Fin 3) :
      T (c x t) (Function.update (fun j => YT' j (x, t)) i
        (arh F c t (fun y => YT' i (y, t)) x)) =
      (![T (c x t) ![C x, S (x, t), S (x, t)],
        T (c x t) ![B (x, t), H (x, t), S (x, t)],
        T (c x t) ![B (x, t), S (x, t), H (x, t)]] : Fin 3 → ℝ) i := by
    fin_cases i <;> apply congrArg (T (c x t)) <;> funext j <;> fin_cases j <;> rfl
  simp_rw [h3h] at csn
  simp_rw [fID] at cZB
  simp_rw [k0Q] at d5K
  simp only [h2W] at csn
  simp only [fIC] at cZB
  simp only [h2Y] at d5K
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at csn cZB d5K
  change ab4 F c t fR x =
    J (c x t) ![S (x, t), H (x, t), S (x, t), B (x, t), S (x, t)] +
      (R (c x t) ![B (x, t), S (x, t), B (x, t), S (x, t)] +
        (R (c x t) ![H (x, t), H (x, t), B (x, t), S (x, t)] +
          (R (c x t) ![H (x, t), S (x, t), C x, S (x, t)] +
            R (c x t) ![H (x, t), S (x, t), B (x, t), H (x, t)]))) at csn
  change ab4 F c t fT x =
    U (c x t) ![S (x, t), S (x, t), S (x, t), B (x, t)] +
      (T (c x t) ![H (x, t), S (x, t), B (x, t)] +
        (T (c x t) ![S (x, t), H (x, t), B (x, t)] +
          T (c x t) ![S (x, t), S (x, t), C x])) at cZB
  change ab4 F c t fT' x =
    U (c x t) ![S (x, t), B (x, t), S (x, t), S (x, t)] +
      (T (c x t) ![C x, S (x, t), S (x, t)] +
        (T (c x t) ![B (x, t), H (x, t), S (x, t)] +
          T (c x t) ![B (x, t), S (x, t), H (x, t)])) at d5K
  have hzero : R (c x t) ![H (x, t), H (x, t), B (x, t), S (x, t)] = 0 := by
    change D.jW (c x t) (H (x, t)) (H (x, t)) (B (x, t)) (S (x, t)) = 0
    rw [aO.jW, M04.fdg, map_zero]
    rfl
  have hsym : T (c x t) ![B (x, t), H (x, t), S (x, t)] =
      T (c x t) ![B (x, t), S (x, t), H (x, t)] :=
    M04.gsl D (c x t) _ _ _
  have cyf : ab4 F c t (fun y => fR y - 2 * fT y + fT' y) x =
      ab4 F c t fR x - 2 * ab4 F c t fT x +
        ab4 F c t fT' x := by
    have hd : HasDerivAt (fun y => fR y - 2 * fT y + fT' y)
        (deriv fR x - 2 * deriv fT x + deriv fT' x) x :=
      (hRs.hasDerivAt.sub (hTs.hasDerivAt.const_mul 2)).add czz.hasDerivAt
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  rw [cyf, csn, cZB, d5K, hzero, hsym]
  ring
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
set_option maxHeartbeats 800000 in
theorem tNj [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) (j : ℕ) {K : ℝ} (_hK : 0 ≤ K)
    (af6 : awg F K K K)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ)
    (bFf : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          (F.connection t).wX (c x t) v| ≤ K)
    (k0J : ∀ v : Fin 6 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).wX) (c x t) v| ≤ K)
    (aZC : ∀ v : Fin 4 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            (F.connection t).v9) (c x t) v| ≤ K)
    (fIB : ∀ v : Fin 5 → TangentSpace (𝓡 n) (c x t),
      (∀ i, (F.metric t).cV (c x t) (v i) ≤ 1) →
        |(F.connection t).j7
          ((F.connection t).j7
            ((F.connection t).j7
              (F.connection t).v9)) (c x t) v| ≤ K) :
    let D := F.connection t
    let R := D.wX
    let R1 := D.j7 R
    let T := D.j7 D.v9
    let U := D.j7 T
    let S := afv F c t
    let H := abb F c 0 t
    let B := abb F c 1 t
    let E := fun (i : ℕ) y =>
      let Z := abb F c i t y
      R1 (c y t) ![S y, H y, S y, Z, S y] +
        R (c y t) ![B y, S y, Z, S y] + 2 * R (c y t) ![H y, S y, Z, H y] -
        2 * U (c y t) ![S y, S y, S y, Z] + U (c y t) ![S y, Z, S y, S y] -
        3 * T (c y t) ![H y, S y, Z] - 3 * T (c y t) ![S y, H y, Z] +
        3 * T (c y t) ![Z, S y, H y]
    let g := F.metric t
    let k := g.cV (c x t) (H x)
    let u := g.cV (c x t) (B x)
    let w := g.cV (c x t) (abb F c 2 t x)
    DifferentiableAt ℝ (E j) x ∧
      |ab4 F c t (E j) x - E (j + 1) x| ≤
        K * (w + 11 * u + 19 * k + 14 * k ^ 2 + 6 * k * u + 2 * k ^ 3 + 3) *
          g.cV (c x t) (abb F c j t x) := by
  classical
  let D := F.connection t
  let g := F.metric t
  let p := c x t
  let R := D.wX
  let R1 := D.j7 R
  let T := D.j7 D.v9
  let U := D.j7 T
  let V : ℕ → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2)
    | 0, z => afv F c z.2 z.1
    | i + 1, z => abb F c i z.2 z.1
  let N : ℕ → ℝ := fun i => g.cV p (V i (x, t))
  let k := N 1
  let u := N 2
  let w := N 3
  let z := N (j + 1)
  have hV (i : ℕ) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun q => (⟨c q.1 q.2, V i q⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact u9.bsO F c hc i
  have hrec (i : ℕ) : arh F c t (fun y => V i (y, t)) x =
      V (i + 1) (x, t) := by
    cases i <;> rfl
  have hN0 : N 0 = 1 := bxQ F c hc (Ioo_subset_Icc_self ht) x
  have hN1 : N 1 = k := rfl
  have hN2 : N 2 = u := rfl
  have hN3 : N 3 = w := rfl
  have hNz : N (j + 1) = z := rfl
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have bb3 {d : ℕ} (Q : r6 n M d)
      (hQ : vX Q)
      (bsX : ∀ v : Fin d → TangentSpace (𝓡 n) p,
        (∀ i, g.cV p (v i) ≤ 1) → |Q p v| ≤ K)
      (k1m : ∀ v : Fin (d + 1) → TangentSpace (𝓡 n) p,
        (∀ i, g.cV p (v i) ≤ 1) → |D.j7 Q p v| ≤ K)
      (alpha : Fin d → ℕ) (eLT : Fin d) :
      DifferentiableAt ℝ (fun y => Q (c y t) ((fun l => V l (y, t)) ∘ alpha)) x ∧
        |ab4 F c t (fun y => Q (c y t)
            ((fun l => V l (y, t)) ∘ alpha)) x -
          Q p ((fun l => V l (x, t)) ∘ Function.update alpha eLT (alpha eLT + 1))| ≤
          K * ((∏ i, N (alpha i)) +
            ∑ i ∈ Finset.univ.erase eLT,
              ∏ l, N (Function.update alpha i (alpha i + 1) l)) := by
    let Y := fun i q => V (alpha i) q
    have hYs (i : Fin d) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun y => (⟨c y t, Y i (y, t)⟩ : TangentBundle (𝓡 n) M)) x :=
      (((hV (alpha i)).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp)
    refine ⟨(dlM D Q hQ aak
      (fun i y => Y i (y, t)) hYs).differentiableAt, ?_⟩
    have aFt (i : Fin d) :
        Function.update (fun l => Y l (x, t)) i
            (arh F c t (fun y => Y i (y, t)) x) =
          fun l => V (Function.update alpha i (alpha i + 1) l) (x, t) := by
      funext l
      by_cases hli : l = i
      · subst l
        simp only [Function.update_self]
        exact hrec (alpha i)
      · simp only [Function.update_of_ne hli]
        rfl
    have hlead := bz6 g (D.j7 Q)
      (M04.aBA D hQ) p k1m
      (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))
    have k1n : |D.j7 Q p
        (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| ≤
        K * ∏ i, N (alpha i) := by
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hlead
      change |D.j7 Q p
          (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| ≤
        K * (N 0 * ∏ i, N (alpha i)) at hlead
      simpa only [hN0, one_mul] using hlead
    have c9l (i : Fin d) : |Q p
        (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t))| ≤
        K * ∏ l, N (Function.update alpha i (alpha i + 1) l) :=
      bz6 g Q hQ p bsX _
    have afn := dO6 F c hc Q hQ Y
      (fun i => hV (alpha i)) ht x
    simp_rw [aFt] at afn
    change ab4 F c t (fun y => Q (c y t)
        ((fun l => V l (y, t)) ∘ alpha)) x =
      D.j7 Q p
        (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t))) +
        ∑ i, Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t)) at afn
    have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
      (fun i => Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t)))
      (Finset.mem_univ eLT)
    have hres : ab4 F c t (fun y => Q (c y t)
          ((fun l => V l (y, t)) ∘ alpha)) x -
        Q p ((fun l => V l (x, t)) ∘ Function.update alpha eLT (alpha eLT + 1)) =
        D.j7 Q p
          (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t))) +
          ∑ i ∈ Finset.univ.erase eLT,
            Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t)) := by
      rw [afn, ← hsum]
      simp only [Function.comp_def]
      ring
    rw [hres]
    calc
      _ ≤ |D.j7 Q p
          (Fin.cons (V 0 (x, t)) (fun i => Y i (x, t)))| +
          |∑ i ∈ Finset.univ.erase eLT,
            Q p (fun l => V (Function.update alpha i (alpha i + 1) l) (x, t))| :=
        abs_add_le _ _
      _ ≤ K * (∏ i, N (alpha i)) +
          ∑ i ∈ Finset.univ.erase eLT,
            K * ∏ l, N (Function.update alpha i (alpha i + 1) l) :=
        add_le_add k1n ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => c9l i))
      _ = _ := by rw [← Finset.mul_sum, ← mul_add]
  have hR := M04.isSmoothCovariantTensor_riemannEvaluation D
  have hR1 := M04.aBA D hR
  have hT := M04.aBA D
    (M04.isSmoothCovariantTensor_ricciEvaluation D)
  have hU := M04.aBA D hT
  have oj0 := af6.cPK t (Ioo_subset_Icc_self ht) p
  have dPb := af6.e4_derivative t (Ioo_subset_Icc_self ht) p
  let f0 (i : ℕ) : ℝ → ℝ := fun y => R1 (c y t)
    ((fun l => V l (y, t)) ∘ ![0, 1, 0, i + 1, 0])
  let f1 (i : ℕ) : ℝ → ℝ := fun y => R (c y t)
    ((fun l => V l (y, t)) ∘ ![2, 0, i + 1, 0])
  let f2 (i : ℕ) : ℝ → ℝ := fun y => R (c y t)
    ((fun l => V l (y, t)) ∘ ![1, 0, i + 1, 1])
  let f3 (i : ℕ) : ℝ → ℝ := fun y => U (c y t)
    ((fun l => V l (y, t)) ∘ ![0, 0, 0, i + 1])
  let f4 (i : ℕ) : ℝ → ℝ := fun y => U (c y t)
    ((fun l => V l (y, t)) ∘ ![0, i + 1, 0, 0])
  let f5 (i : ℕ) : ℝ → ℝ := fun y => T (c y t)
    ((fun l => V l (y, t)) ∘ ![1, 0, i + 1])
  let f6 (i : ℕ) : ℝ → ℝ := fun y => T (c y t)
    ((fun l => V l (y, t)) ∘ ![0, 1, i + 1])
  let f7 (i : ℕ) : ℝ → ℝ := fun y => T (c y t)
    ((fun l => V l (y, t)) ∘ ![i + 1, 0, 1])
  obtain ⟨hd0, hb0⟩ := bb3 R1 hR1 bFf k0J ![0, 1, 0, j + 1, 0] 3
  obtain ⟨hd1, hb1⟩ := bb3 R hR oj0 bFf ![2, 0, j + 1, 0] 2
  obtain ⟨hd2, hb2⟩ := bb3 R hR oj0 bFf ![1, 0, j + 1, 1] 2
  obtain ⟨hd3, hb3⟩ := bb3 U hU aZC fIB ![0, 0, 0, j + 1] 3
  obtain ⟨hd4, hb4⟩ := bb3 U hU aZC fIB ![0, j + 1, 0, 0] 1
  obtain ⟨hd5, hb5⟩ := bb3 T hT dPb aZC ![1, 0, j + 1] 2
  obtain ⟨hd6, hb6⟩ := bb3 T hT dPb aZC ![0, 1, j + 1] 2
  obtain ⟨hd7, hb7⟩ := bb3 T hT dPb aZC ![j + 1, 0, 1] 0
  have h0 : |ab4 F c t (f0 j) x - f0 (j + 1) x| ≤
      K * (k + u + 3 * k ^ 2) * z := by
    have hnext : Function.update (![0, 1, 0, j + 1, 0] : Fin 5 → ℕ) 3
        ((![0, 1, 0, j + 1, 0] : Fin 5 → ℕ) 3 + 1) = ![0, 1, 0, j + 1 + 1, 0] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb0
    rw [hnext] at hb0
    change |ab4 F c t (f0 j) x - f0 (j + 1) x| ≤ _ at hb0
    convert hb0 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hNz]
    ring
  have h1 : |ab4 F c t (f1 j) x - f1 (j + 1) x| ≤
      K * (u + w + 2 * k * u) * z := by
    have hnext : Function.update (![2, 0, j + 1, 0] : Fin 4 → ℕ) 2
        ((![2, 0, j + 1, 0] : Fin 4 → ℕ) 2 + 1) = ![2, 0, j + 1 + 1, 0] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb1
    rw [hnext] at hb1
    change |ab4 F c t (f1 j) x - f1 (j + 1) x| ≤ _ at hb1
    convert hb1 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hN3, hNz]
    ring
  have h2 : |ab4 F c t (f2 j) x - f2 (j + 1) x| ≤
      K * (k ^ 2 + 2 * k * u + k ^ 3) * z := by
    have hnext : Function.update (![1, 0, j + 1, 1] : Fin 4 → ℕ) 2
        ((![1, 0, j + 1, 1] : Fin 4 → ℕ) 2 + 1) = ![1, 0, j + 1 + 1, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb2
    rw [hnext] at hb2
    change |ab4 F c t (f2 j) x - f2 (j + 1) x| ≤ _ at hb2
    convert hb2 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hNz]
    ring
  have h3 : |ab4 F c t (f3 j) x - f3 (j + 1) x| ≤
      K * (1 + 3 * k) * z := by
    have hnext : Function.update (![0, 0, 0, j + 1] : Fin 4 → ℕ) 3
        ((![0, 0, 0, j + 1] : Fin 4 → ℕ) 3 + 1) = ![0, 0, 0, j + 1 + 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb3
    rw [hnext] at hb3
    change |ab4 F c t (f3 j) x - f3 (j + 1) x| ≤ _ at hb3
    convert hb3 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hNz]
    ring
  have h4 : |ab4 F c t (f4 j) x - f4 (j + 1) x| ≤
      K * (1 + 3 * k) * z := by
    have hnext : Function.update (![0, j + 1, 0, 0] : Fin 4 → ℕ) 1
        ((![0, j + 1, 0, 0] : Fin 4 → ℕ) 1 + 1) = ![0, j + 1 + 1, 0, 0] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb4
    rw [hnext] at hb4
    change |ab4 F c t (f4 j) x - f4 (j + 1) x| ≤ _ at hb4
    convert hb4 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hNz]
    ring
  have h5 : |ab4 F c t (f5 j) x - f5 (j + 1) x| ≤
      K * (k + u + k ^ 2) * z := by
    have hnext : Function.update (![1, 0, j + 1] : Fin 3 → ℕ) 2
        ((![1, 0, j + 1] : Fin 3 → ℕ) 2 + 1) = ![1, 0, j + 1 + 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb5
    rw [hnext] at hb5
    change |ab4 F c t (f5 j) x - f5 (j + 1) x| ≤ _ at hb5
    convert hb5 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hNz]
    ring
  have h6 : |ab4 F c t (f6 j) x - f6 (j + 1) x| ≤
      K * (k + u + k ^ 2) * z := by
    have hnext : Function.update (![0, 1, j + 1] : Fin 3 → ℕ) 2
        ((![0, 1, j + 1] : Fin 3 → ℕ) 2 + 1) = ![0, 1, j + 1 + 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb6
    rw [hnext] at hb6
    change |ab4 F c t (f6 j) x - f6 (j + 1) x| ≤ _ at hb6
    convert hb6 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hNz]
    ring
  have h7 : |ab4 F c t (f7 j) x - f7 (j + 1) x| ≤
      K * (k + u + k ^ 2) * z := by
    have hnext : Function.update (![j + 1, 0, 1] : Fin 3 → ℕ) 0
        ((![j + 1, 0, 1] : Fin 3 → ℕ) 0 + 1) = ![j + 1 + 1, 0, 1] := by
      funext i
      fin_cases i <;> rfl
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)] at hb7
    rw [hnext] at hb7
    change |ab4 F c t (f7 j) x - f7 (j + 1) x| ≤ _ at hb7
    convert hb7 using 1
    simp [Fin.prod_univ_succ, Fin.sum_univ_succ, Function.update_apply,
      hN0, hN1, hN2, hNz]
    ring
  let E (i : ℕ) : ℝ → ℝ := fun y => f0 i y + f1 i y + 2 * f2 i y -
    2 * f3 i y + f4 i y - 3 * f5 i y - 3 * f6 i y + 3 * f7 i y
  have hE (i : ℕ) : E i = fun y =>
      R1 (c y t) ![V 0 (y, t), V 1 (y, t), V 0 (y, t), V (i + 1) (y, t), V 0 (y, t)] +
        R (c y t) ![V 2 (y, t), V 0 (y, t), V (i + 1) (y, t), V 0 (y, t)] +
        2 * R (c y t) ![V 1 (y, t), V 0 (y, t), V (i + 1) (y, t), V 1 (y, t)] -
        2 * U (c y t) ![V 0 (y, t), V 0 (y, t), V 0 (y, t), V (i + 1) (y, t)] +
        U (c y t) ![V 0 (y, t), V (i + 1) (y, t), V 0 (y, t), V 0 (y, t)] -
        3 * T (c y t) ![V 1 (y, t), V 0 (y, t), V (i + 1) (y, t)] -
        3 * T (c y t) ![V 0 (y, t), V 1 (y, t), V (i + 1) (y, t)] +
        3 * T (c y t) ![V (i + 1) (y, t), V 0 (y, t), V 1 (y, t)] := by
    simp only [E, f0, f1, f2, f3, f4, f5, f6, f7, Matrix.vecCons,
      Fin.comp_cons, Matrix.empty_eq]
  suffices h : DifferentiableAt ℝ (E j) x ∧
      |ab4 F c t (E j) x - E (j + 1) x| ≤
        K * (w + 11 * u + 19 * k + 14 * k ^ 2 + 6 * k * u + 2 * k ^ 3 + 3) * z by
    simpa only [hE, V, D, R, R1, T, U] using h
  have hd := ((((((hd0.hasDerivAt.add hd1.hasDerivAt).add
    (hd2.hasDerivAt.const_mul 2)).sub (hd3.hasDerivAt.const_mul 2)).add
    hd4.hasDerivAt).sub (hd5.hasDerivAt.const_mul 3)).sub
    (hd6.hasDerivAt.const_mul 3)).add (hd7.hasDerivAt.const_mul 3)
  change HasDerivAt (E j)
    (deriv (f0 j) x + deriv (f1 j) x + 2 * deriv (f2 j) x - 2 * deriv (f3 j) x +
      deriv (f4 j) x - 3 * deriv (f5 j) x - 3 * deriv (f6 j) x +
      3 * deriv (f7 j) x) x at hd
  refine ⟨hd.differentiableAt, ?_⟩
  have cyf : ab4 F c t (E j) x =
      ab4 F c t (f0 j) x + ab4 F c t (f1 j) x +
        2 * ab4 F c t (f2 j) x - 2 * ab4 F c t (f3 j) x +
        ab4 F c t (f4 j) x - 3 * ab4 F c t (f5 j) x -
        3 * ab4 F c t (f6 j) x + 3 * ab4 F c t (f7 j) x := by
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  rw [cyf]
  dsimp only [E]
  apply abs_le.mpr
  constructor
  · nlinarith only [(abs_le.mp h0).1, (abs_le.mp h1).1, (abs_le.mp h2).1,
      (abs_le.mp h3).2, (abs_le.mp h4).1, (abs_le.mp h5).2,
      (abs_le.mp h6).2, (abs_le.mp h7).1]
  · nlinarith only [(abs_le.mp h0).2, (abs_le.mp h1).2, (abs_le.mp h2).2,
      (abs_le.mp h3).1, (abs_le.mp h4).2, (abs_le.mp h5).1,
      (abs_le.mp h6).1, (abs_le.mp h7).2]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral Topology
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
theorem tNS (hc : aeE F c)
    {K0 K1 K2 : ℝ} (h0 : 0 ≤ K0) (h1 : 0 ≤ K1) (h2 : 0 ≤ K2)
    (af6 : awg F K0 K1 K2)
    {alpha beta x0 : ℝ} (hab : alpha ≤ beta) (hx0 : x0 ∈ Icc alpha beta)
    {r P1 P2 : ℝ} (hr : 0 < r) (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2)
    (psi : ℝ → ℝ) (aad : ContDiff ℝ 2 psi)
    (d5O : ∀ z, 0 ≤ psi z ∧ psi z ≤ 1)
    (b9W : tsupport psi ⊆ Ioo (-(9 / 20 : ℝ)) (9 / 20 : ℝ))
    (dzs : ∀ z, |deriv psi z| ≤ P1)
    (fdl : ∀ z, |deriv (deriv psi) z| ≤ P2)
    {s T cfD clg : ℝ} (hs : a ≤ s) (hT : T ≤ b) (hsT : s < T)
    (tNT : 0 ≤ cfD) (tNU : 0 ≤ clg)
    (hL : ∀ tau ∈ Ioo s T, akH F c tau alpha beta ≤ cfD)
    (jrc : ∀ tau ∈ Ioo s T,
      aNF F c tau alpha beta ≤ clg)
    (bdD : ∀ tau ∈ Ioo s T, ∀ x ∈ Icc alpha beta,
      abB F c tau x ≤ 2 / (tau - s))
    (clh : ∀ tau ∈ Ioo s T, (9 / 20 : ℝ) * r ≤ akH F c tau alpha x0)
    (b9X : ∀ tau ∈ Ioo s T, (9 / 20 : ℝ) * r ≤ akH F c tau x0 beta)
    {t : ℝ} (ht : t ∈ Icc s T) :
    let I : ℝ → ℝ := fun tau => ∫ x in alpha..beta,
      psi (akH F c tau x0 x / r) *
        ah2 F c tau x * oc F c tau x
    let C1 := aAS K0 K1 K2
    let A := C1 + K2
    let D0 := (P2 / r ^ 2 + (P1 / r) * K2 * cfD + A) * clg + C1 * cfD
    let D1 := (P1 / r) * Real.sqrt 2 * clg ^ 2
    I t ≤ I s + D0 * (t - s) + 2 * D1 * Real.sqrt (t - s) := by
  let I : ℝ → ℝ := fun tau => ∫ x in alpha..beta,
    psi (akH F c tau x0 x / r) *
      ah2 F c tau x * oc F c tau x
  let Iε : ℝ → ℝ → ℝ := fun ε tau => ∫ x in alpha..beta,
    psi (akH F c tau x0 x / r) *
      ati F c ε tau x * oc F c tau x
  let L : ℝ → ℝ := fun tau => akH F c tau alpha beta
  let Theta : ℝ → ℝ := fun tau => aNF F c tau alpha beta
  let C1 := aAS K0 K1 K2
  let A := C1 + K2
  let D0 := (P2 / r ^ 2 + (P1 / r) * K2 * cfD + A) * clg + C1 * cfD
  let D1 := (P1 / r) * Real.sqrt 2 * clg ^ 2
  let fdm : ℝ → ℝ := fun ε => clg + ε * cfD
  let dzA : ℝ → ℝ := fun ε =>
    (P2 / r ^ 2 + (P1 / r) * K2 * cfD + A) * fdm ε + C1 * cfD
  let dzB : ℝ → ℝ := fun ε => (P1 / r) * Real.sqrt 2 * clg * fdm ε
  change I t ≤ I s + D0 * (t - s) + 2 * D1 * Real.sqrt (t - s)
  have hclosed (tau : ℝ) (kB : tau ∈ Icc s T) : tau ∈ Icc a b :=
    ⟨hs.trans kB.1, kB.2.trans hT⟩
  have hinner (tau : ℝ) (kB : tau ∈ Ioo s T) : tau ∈ Ioo a b :=
    ⟨hs.trans_lt kB.1, kB.2.trans_le hT⟩
  have hC1 : 0 ≤ C1 := by dsimp only [C1, aAS, aPK]; positivity
  have hA : 0 ≤ A := add_nonneg hC1 h2
  have jrd : 0 ≤ P1 / r := div_nonneg hP1 hr.le
  have hL0 (tau : ℝ) : 0 ≤ L tau :=
    intervalIntegral.integral_nonneg_of_forall hab (aPJ F c tau)
  have gst (tau : ℝ) : 0 ≤ Theta tau :=
    intervalIntegral.integral_nonneg_of_forall hab
      (fun x => mul_nonneg (bIe F c tau x) (aPJ F c tau x))
  have tNV (tau : ℝ) (kB : tau ∈ Icc a b) : I tau ≤ Theta tau := by
    have hv : Continuous (oc F c tau) :=
      (bdE F c hc).comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, kB⟩)
    have hk : Continuous (ah2 F c tau) :=
      (dl5 F c hc).comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, kB⟩)
    have oO : Continuous (fun x => akH F c tau x0 x) :=
      (k1g F c hc x0).comp_continuous
        (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, kB⟩)
    have jw : Continuous (fun x => psi (akH F c tau x0 x / r)) :=
      aad.continuous.comp (oO.div_const r)
    apply intervalIntegral.integral_mono_on hab
      (((jw.mul hk).mul hv).intervalIntegrable alpha beta)
      ((hk.mul hv).intervalIntegrable alpha beta)
    intro x _hx
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (bIe F c tau x) (d5O _).2)
      (aPJ F c tau x)
  have yJ (ε : ℝ) (hε : 0 ≤ ε) (tau : ℝ) (kB : tau ∈ Icc a b) :
      0 ≤ Iε ε tau - I tau ∧ Iε ε tau - I tau ≤ ε * L tau :=
    tNW F c hc hab x0 r psi aad.continuous d5O hε kB
  have h3z (ε : ℝ) (hε : 0 < ε) :
      Iε ε t ≤ Iε ε s + dzA ε * (t - s) + 2 * dzB ε * Real.sqrt (t - s) := by
    have hderiv (tau : ℝ) (kB : tau ∈ Ioo s T) :
        DifferentiableAt ℝ (Iε ε) tau ∧
          deriv (Iε ε) tau ≤ dzA ε + dzB ε / Real.sqrt (tau - s) := by
      let B := Real.sqrt 2 / Real.sqrt (tau - s)
      have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hcap (x : ℝ) (hx : x ∈ Icc alpha beta) : ah2 F c tau x ≤ B :=
        (Real.sqrt_le_sqrt (bdD tau kB x hx)).trans_eq
          (Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) (tau - s))
      have z8 := tNX F c hc h0 h1 h2 af6
        hab hx0 (hinner tau kB) hε hr hB hP1 hP2 hcap psi aad d5O
        b9W dzs fdl (clh tau kB) (b9X tau kB)
      refine ⟨z8.1, ?_⟩
      have hsum : Theta tau + ε * L tau ≤ fdm ε :=
        add_le_add (jrc tau kB) (mul_le_mul_of_nonneg_left (hL tau kB) hε.le)
      have cZD : 0 ≤ Theta tau + ε * L tau :=
        add_nonneg (gst tau) (mul_nonneg hε.le (hL0 tau))
      have hIe : Iε ε tau ≤ fdm ε := by
        have zL := (yJ ε hε.le tau (Ioo_subset_Icc_self (hinner tau kB))).2
        have hI := tNV tau (Ioo_subset_Icc_self (hinner tau kB))
        linarith only [zL, hI, hsum]
      have hcoef : P2 / r ^ 2 + (P1 / r) * (K2 * L tau + B * Theta tau) ≤
          P2 / r ^ 2 + (P1 / r) * (K2 * cfD + B * clg) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (hL tau kB) h2)
            (mul_le_mul_of_nonneg_left (jrc tau kB) hB)) jrd)
      have eph : 0 ≤ P2 / r ^ 2 + (P1 / r) * (K2 * cfD + B * clg) :=
        add_nonneg (div_nonneg hP2 (sq_nonneg r))
          (mul_nonneg jrd (add_nonneg (mul_nonneg h2 tNT) (mul_nonneg hB tNU)))
      calc
        deriv (Iε ε) tau ≤
            (P2 / r ^ 2 + (P1 / r) * (K2 * L tau + B * Theta tau)) *
              (Theta tau + ε * L tau) + A * Iε ε tau + C1 * L tau := z8.2
        _ ≤ (P2 / r ^ 2 + (P1 / r) * (K2 * cfD + B * clg)) *
              fdm ε + A * fdm ε + C1 * cfD := by
          exact add_le_add
            (add_le_add (mul_le_mul hcoef hsum cZD eph)
              (mul_le_mul_of_nonneg_left hIe hA))
            (mul_le_mul_of_nonneg_left (hL tau kB) hC1)
        _ = dzA ε + dzB ε / Real.sqrt (tau - s) := by
          dsimp only [dzA, dzB, B]
          ring
    let G : ℝ → ℝ := fun tau => Iε ε tau - dzA ε * (tau - s) -
      2 * dzB ε * Real.sqrt (tau - s)
    have tNY : ContinuousOn (Iε ε) (Icc s T) :=
      (ojZ F c hc alpha beta x0 r hε psi aad).1.mono
        (Icc_subset_Icc hs hT)
    have hGc : ContinuousOn G (Icc s T) :=
      (tNY.sub (by fun_prop)).sub (by fun_prop)
    have hGd (tau : ℝ) (kB : tau ∈ Ioo s T) :
        HasDerivAt G
          (deriv (Iε ε) tau - dzA ε - dzB ε / Real.sqrt (tau - s)) tau := by
      have hroot : Real.sqrt (tau - s) ≠ 0 :=
        (Real.sqrt_pos.mpr (sub_pos.mpr kB.1)).ne'
      have aj7 := ((hasDerivAt_id tau).sub_const s).const_mul (dzA ε)
      have yT := (((hasDerivAt_id tau).sub_const s).sqrt
        (sub_pos.mpr kB.1).ne').const_mul (2 * dzB ε)
      apply (((hderiv tau kB).1.hasDerivAt.sub aj7).sub yT).congr_deriv
      simp only [id_eq]
      field_simp [hroot]
    have hmono : AntitoneOn G (Icc s T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s T) hGc
        (fun tau kB => (hGd tau (by simpa only [interior_Icc] using kB)).hasDerivWithinAt)
        (fun tau kB => by
          have hd := (hderiv tau (by simpa only [interior_Icc] using kB)).2
          linarith only [hd])
    have h := hmono (show s ∈ Icc s T from ⟨le_rfl, hsT.le⟩) ht ht.1
    dsimp only [G] at h
    simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero] at h
    linarith only [h]
  have ae3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      I t ≤ I s + ε * L s + dzA ε * (t - s) + 2 * dzB ε * Real.sqrt (t - s) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with ε hε
    have hcomp := h3z ε hε
    have tNZ := (yJ ε hε.le t (hclosed t ht)).1
    have h3B := (yJ ε hε.le s (hclosed s ⟨le_rfl, hsT.le⟩)).2
    linarith only [hcomp, tNZ, h3B]
  have hlim : Tendsto
      (fun ε : ℝ => I s + ε * L s + dzA ε * (t - s) +
        2 * dzB ε * Real.sqrt (t - s)) (𝓝[>] 0)
      (𝓝 (I s + D0 * (t - s) + 2 * D1 * Real.sqrt (t - s))) := by
    have hcont : Continuous (fun ε : ℝ => I s + ε * L s + dzA ε * (t - s) +
        2 * dzB ε * Real.sqrt (t - s)) := by
      dsimp only [dzA, dzB, fdm]
      fun_prop
    have hvalue : I s + (0 : ℝ) * L s + dzA 0 * (t - s) +
        2 * dzB 0 * Real.sqrt (t - s) =
        I s + D0 * (t - s) + 2 * D1 * Real.sqrt (t - s) := by
      dsimp only [dzA, dzB, fdm, D0, D1]
      ring
    rw [← hvalue]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim ae3
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
noncomputable def bmu
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    {k : Nat} (T : r6 n M k)
    (A : aMr k) (t : ℝ)
    (Z : (y : ℝ) -> Qd (𝓡 n) (c y t)) (x : ℝ) : ℝ :=
  let K : Nat -> Qd (𝓡 n) (c x t) := fun r =>
    match r with
    | 0 => afv F c t x
    | i + 1 => abb F c i t x
  (F.connection t).aaC T A.order (c x t)
    (fun i => if i = A.test then Z x else K (A.jet i))
noncomputable def bfm
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    {k : Nat} (T : r6 n M k)
    (P : List (Int × aMr k)) (t : ℝ)
    (Z : (y : ℝ) -> Qd (𝓡 n) (c y t)) (x : ℝ) : ℝ :=
  (P.map (fun q => (q.1 : ℝ) * bmu F c T q.2 t Z x)).sum
theorem k0Z [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ -> ℝ -> M)
    (hc : aeE F c)
    {k : Nat} (T : r6 n M k)
    (hT : vX T)
    (P : List (Int × aMr k))
    (Z : (z : ℝ × ℝ) -> TangentSpace (𝓡 n) (c z.1 z.2))
    (hZ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Z z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b))
    {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let Zt := fun y => Z (y, t)
    let dZt := arh F c t Zt
    let f := fun y => bfm F c T P t Zt y
    let Df :=
      bfm F c T (b9T P) t Zt x +
      bfm F c T P t dZt x
    HasDerivAt f (oc F c t x * Df) x ∧
      ab4 F c t f x = Df := by
  classical
  let D := F.connection t
  let V : (i : Nat) -> (z : ℝ × ℝ) -> TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun i z => match i with
      | 0 => afv F c z.2 z.1
      | j + 1 => abb F c j z.2 z.1
  let Zt := fun y => Z (y, t)
  let dZt := arh F c t Zt
  have hV (i : Nat) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, V i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    cases i with
    | zero => exact czy F c hc
    | succ i => exact u9.bsO F c hc i
  have tOx (i : Nat) (y : ℝ) :
      arh F c t (fun s => V i (s, t)) y = V (i + 1) (y, t) := by
    cases i <;> rfl
  have hiter (i : Nat) : vX (D.aaC T i) := by
    induction i with
    | zero => exact hT
    | succ i ih => exact M04.aBA D ih
  have heval (A : aMr k)
      (W : (y : ℝ) -> TangentSpace (𝓡 n) (c y t)) (y : ℝ) :
      bmu F c T A t W y =
        D.aaC T A.order (c y t)
          (fun i => if i = A.test then W y else V (A.jet i) (y, t)) := rfl
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have hv : oc F c t x ≠ 0 := (aDl F c hc (Ioo_subset_Icc_self ht) x).ne'
  have hterm (A : aMr k) :
      HasDerivAt (fun y => bmu F c T A t Zt y)
        (oc F c t x *
          ((A.cZz.map (fun B => bmu F c T B t Zt x)).sum +
            bmu F c T A t dZt x)) x := by
    let U := D.aaC T A.order
    let Y : Fin (k + A.order) -> (z : ℝ × ℝ) -> TangentSpace (𝓡 n) (c z.1 z.2) :=
      fun i z => if i = A.test then Z z else V (A.jet i) z
    have hY (i : Fin (k + A.order)) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
        (fun z => (⟨c z.1 z.2, Y i z⟩ : TangentBundle (𝓡 n) M))
        (univ ×ˢ Ioo a b) := by
      by_cases hi : i = A.test
      · simpa only [Y, hi, if_true] using hZ
      · simpa only [Y, hi, if_false] using hV (A.jet i)
    have hYs (i : Fin (k + A.order)) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun y => (⟨c y t, Y i (y, t)⟩ : TangentBundle (𝓡 n) M)) x :=
      (((hY i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt (by simp)
    have z8 := dlM D U (hiter A.order) aak
      (fun i y => Y i (y, t)) hYs
    have afn := dO6 F c hc U (hiter A.order) Y hY ht x
    let f := fun y => bmu F c T A t Zt y
    let slot := fun i => U (c x t) (Function.update (fun j => Y j (x, t)) i
      (arh F c t (fun y => Y i (y, t)) x))
    have hlead : D.j7 U (c x t)
        (Fin.cons (afv F c t x) (fun i => Y i (x, t))) =
        bmu F c T A.h1J t Zt x := by
      have aWX :
          Fin.cons (afv F c t x) (fun i => Y i (x, t)) =
            (fun i : Fin (k + A.order + 1) =>
              if i = A.test.succ then Zt x else
                V ((Fin.cons 0 A.jet : Fin (k + A.order + 1) -> Nat) i) (x, t)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [V, (Fin.succ_ne_zero A.test).symm]
        · simp [Y, Zt]
      simpa only [heval, aMr.h1J,
        aO.aaC, U] using!
        congrArg (D.j7 U (c x t)) aWX
    have hmark : slot A.test = bmu F c T A t dZt x := by
      rw [heval]
      change U (c x t) (Function.update (fun j => Y j (x, t)) A.test
        (arh F c t (fun y => Y A.test (y, t)) x)) = _
      apply congrArg (U (c x t))
      funext i
      by_cases hi : i = A.test
      · subst i
        simp only [Function.update_self, Y, if_true]
        rfl
      · simp only [Function.update_of_ne hi, Y, hi, if_false]
    have aFt (i : Fin (k + A.order)) (hi : i ∈ Finset.univ.erase A.test) :
        slot i = bmu F c T (A.cHd i) t Zt x := by
      have okn : i ≠ A.test := (Finset.mem_erase.mp hi).1
      have hYi : (fun y => Y i (y, t)) = (fun y => V (A.jet i) (y, t)) := by
        funext y
        simp only [Y, okn, if_false]
      rw [heval]
      simp only [aMr.cHd]
      change U (c x t) (Function.update (fun j => Y j (x, t)) i
        (arh F c t (fun y => Y i (y, t)) x)) =
        U (c x t) (fun j => if j = A.test then Zt x else
          V (Function.update A.jet i (A.jet i + 1) j) (x, t))
      rw [hYi, tOx]
      apply congrArg (U (c x t))
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, okn, if_false]
      · simp only [Function.update_of_ne hji]
        by_cases dzD : j = A.test <;> simp [Y, Zt, dzD]
    have hsum : (∑ i, slot i) =
        (Finset.sum (Finset.univ.erase A.test)
          (fun i => bmu F c T (A.cHd i) t Zt x)) +
            bmu F c T A t dZt x := by
      rw [← Finset.sum_erase_add Finset.univ slot (Finset.mem_univ A.test), hmark]
      congr 1
      exact Finset.sum_congr rfl aFt
    have bfn :
        (A.cZz.map (fun B => bmu F c T B t Zt x)).sum =
          bmu F c T A.h1J t Zt x +
            Finset.sum (Finset.univ.erase A.test)
              (fun i => bmu F c T (A.cHd i) t Zt x) := by
      simp only [aMr.cZz, List.map_cons, List.sum_cons,
        List.map_map, Function.comp_def, Finset.sum_map_toList]
    have k1B : ab4 F c t f x =
        (A.cZz.map (fun B => bmu F c T B t Zt x)).sum +
          bmu F c T A t dZt x := by
      change ab4 F c t f x =
        D.j7 U (c x t)
          (Fin.cons (afv F c t x) (fun i => Y i (x, t))) +
          ∑ i, slot i at afn
      rw [hlead, hsum] at afn
      rw [bfn]
      exact afn.trans (add_assoc _ _ _).symm
    have hdiff : DifferentiableAt ℝ f x := z8.differentiableAt
    apply hdiff.hasDerivAt.congr_deriv
    calc
      deriv f x = oc F c t x * ab4 F c t f x := by
        rw [ab4, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
      _ = _ := by rw [k1B]
  have oko (Q : List (Int × aMr k)) :
      HasDerivAt (fun y => bfm F c T Q t Zt y)
        (oc F c t x *
          (bfm F c T (b9T Q) t Zt x +
            bfm F c T Q t dZt x)) x := by
    have dlZ (z : Int) (L : List (aMr k)) :
        bfm F c T (L.map (fun A => (z, A))) t Zt x =
          (z : ℝ) * (L.map (fun A => bmu F c T A t Zt x)).sum := by
      induction L with
      | nil => simp [bfm]
      | cons A L ih =>
        change (z : ℝ) * bmu F c T A t Zt x +
          bfm F c T (L.map (fun B => (z, B))) t Zt x = _
        rw [ih]
        simp only [List.map_cons, List.sum_cons, mul_add]
    have happend (L R : List (Int × aMr k)) :
        bfm F c T (L ++ R) t Zt x =
          bfm F c T L t Zt x +
            bfm F c T R t Zt x := by
      simp only [bfm, List.map_append, List.sum_append]
    induction Q with
    | nil => simpa [bfm, b9T] using
        hasDerivAt_const x (0 : ℝ)
    | cons q Q ih =>
      have hd := ((hterm q.2).const_mul (q.1 : ℝ)).add ih
      apply hd.congr_deriv
      change _ = oc F c t x *
        (bfm F c T
          (q.2.cZz.map (fun A => (q.1, A)) ++
            b9T Q) t Zt x +
          ((q.1 : ℝ) * bmu F c T q.2 t dZt x +
            bfm F c T Q t dZt x))
      rw [happend, dlZ]
      ring
  refine ⟨oko P, ?_⟩
  rw [ab4, (oko P).deriv, ← mul_assoc, inv_mul_cancel₀ hv, one_mul]
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
open oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem kYg [T2Space M]
    (F : bY n M (Icc a b)) (c : ℝ → ℝ → M)
    (hc : aeE F c) {t : ℝ} (ht : t ∈ Ioo a b) (x : ℝ) :
    let D := F.connection t
    let T := D.j7 D.v9
    let U := D.j7 T
    let S := afv F c t x
    let H := abb F c 0 t x
    let B := abb F c 1 t x
    ab4 F c t (ajm F c t) x =
        T (c x t) ![S, S, S] + 2 * D.e4 (c x t) H S ∧
      am2 F c t (ajm F c t) x =
        U (c x t) ![S, S, S, S] + T (c x t) ![H, S, S] +
          4 * T (c x t) ![S, H, S] + 2 * D.e4 (c x t) B S +
          2 * D.e4 (c x t) H H := by
  let D := F.connection t
  let T := D.j7 D.v9
  let U := D.j7 T
  let S : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => afv F c z.2 z.1
  let H : (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) :=
    fun z => abb F c 0 z.2 z.1
  let B := abb F c 1 t x
  let YS : Fin 2 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![S, S]
  let YT : Fin 3 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![S, S, S]
  let YH : Fin 2 → (z : ℝ × ℝ) → TangentSpace (𝓡 n) (c z.1 z.2) := ![H, S]
  have hS := czy F c hc
  have hH := u9.bsO F c hc 0
  have hYS (i : Fin 2) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YS i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i <;> exact hS
  have hYT (i : Fin 3) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YT i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i <;> exact hS
  have hYH (i : Fin 2) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, YH i z⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ Ioo a b) := by
    fin_cases i
    · exact hH
    · exact hS
  have dlQ (z : ℝ × ℝ) : (fun i => YS i z) = ![S z, S z] := by
    funext i
    fin_cases i <;> rfl
  have bmv (z : ℝ × ℝ) : (fun i => YT i z) = ![S z, S z, S z] := by
    funext i
    fin_cases i <;> rfl
  have anh (z : ℝ × ℝ) : (fun i => YH i z) = ![H z, S z] := by
    funext i
    fin_cases i <;> rfl
  have m5 := M04.isSmoothCovariantTensor_ricciEvaluation D
  have hT := M04.aBA D m5
  have fO (y : ℝ) : ab4 F c t (ajm F c t) y =
      T (c y t) ![S (y, t), S (y, t), S (y, t)] +
        2 * D.e4 (c y t) (H (y, t)) (S (y, t)) := by
    have h := dO6 F c hc D.v9 m5 YS hYS ht y
    have aFt (i : Fin 2) :
        D.v9 (c y t) (Function.update (fun j => YS j (y, t)) i
          (arh F c t (fun z => YS i (z, t)) y)) =
        (![D.v9 (c y t) ![H (y, t), S (y, t)],
          D.v9 (c y t) ![S (y, t), H (y, t)]] : Fin 2 → ℝ) i := by
      fin_cases i <;> apply congrArg (D.v9 (c y t)) <;>
        funext j <;> fin_cases j <;> rfl
    simp_rw [aFt] at h
    simp only [dlQ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, add_zero] at h
    change ab4 F c t (ajm F c t) y =
      T (c y t) ![S (y, t), S (y, t), S (y, t)] +
        (D.e4 (c y t) (H (y, t)) (S (y, t)) +
          D.e4 (c y t) (S (y, t)) (H (y, t))) at h
    rw [M04.ricci_symm D (c y t) (S (y, t)) (H (y, t))] at h
    linarith only [h]
  refine ⟨fO x, ?_⟩
  let fT : ℝ → ℝ := fun y => T (c y t) ![S (y, t), S (y, t), S (y, t)]
  let fR : ℝ → ℝ := fun y => D.v9 (c y t) ![H (y, t), S (y, t)]
  have hopen : IsOpen (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hmem : (x, t) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) := ⟨mem_univ _, ht⟩
  have hs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y : ℝ => (y, t)) x :=
    (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have aak : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => c y t) x :=
    (hc.aoa.contMDiffAt (hopen.mem_nhds hmem)).comp x hs
  have hTs : DifferentiableAt ℝ fT x := by
    have h := (dlM D T hT aak (fun i y => YT i (y, t))
      (fun i => (((hYT i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [bmv] using h
  have hRs : DifferentiableAt ℝ fR x := by
    have h := (dlM D D.v9 m5 aak
      (fun i y => YH i (y, t))
      (fun i => (((hYH i).contMDiffAt (hopen.mem_nhds hmem)).comp x hs).mdifferentiableAt
        (by simp))).differentiableAt
    simpa only [anh] using h
  have cZB := dO6 F c hc T hT YT hYT ht x
  have csn := dO6 F c hc D.v9 m5 YH hYH ht x
  have fID (i : Fin 3) :
      T (c x t) (Function.update (fun j => YT j (x, t)) i
        (arh F c t (fun y => YT i (y, t)) x)) =
      (![T (c x t) ![H (x, t), S (x, t), S (x, t)],
        T (c x t) ![S (x, t), H (x, t), S (x, t)],
        T (c x t) ![S (x, t), S (x, t), H (x, t)]] : Fin 3 → ℝ) i := by
    fin_cases i <;> apply congrArg (T (c x t)) <;> funext j <;> fin_cases j <;> rfl
  have h3h (i : Fin 2) :
      D.v9 (c x t) (Function.update (fun j => YH j (x, t)) i
        (arh F c t (fun y => YH i (y, t)) x)) =
      (![D.v9 (c x t) ![B, S (x, t)],
        D.v9 (c x t) ![H (x, t), H (x, t)]] : Fin 2 → ℝ) i := by
    fin_cases i <;> apply congrArg (D.v9 (c x t)) <;>
      funext j <;> fin_cases j <;> rfl
  simp_rw [fID] at cZB
  simp_rw [h3h] at csn
  simp only [bmv, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at cZB
  simp only [anh, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero] at csn
  change ab4 F c t fT x =
    U (c x t) ![S (x, t), S (x, t), S (x, t), S (x, t)] +
      (T (c x t) ![H (x, t), S (x, t), S (x, t)] +
        (T (c x t) ![S (x, t), H (x, t), S (x, t)] +
          T (c x t) ![S (x, t), S (x, t), H (x, t)])) at cZB
  change ab4 F c t fR x =
    T (c x t) ![S (x, t), H (x, t), S (x, t)] +
      (D.e4 (c x t) B (S (x, t)) + D.e4 (c x t) (H (x, t)) (H (x, t))) at csn
  have hsym : T (c x t) ![S (x, t), S (x, t), H (x, t)] =
      T (c x t) ![S (x, t), H (x, t), S (x, t)] :=
    M04.gsl D (c x t) _ _ _
  have cyf : ab4 F c t (fun y => fT y + 2 * fR y) x =
      ab4 F c t fT x + 2 * ab4 F c t fR x := by
    have hd : HasDerivAt (fun y => fT y + 2 * fR y)
        (deriv fT x + 2 * deriv fR x) x := hTs.hasDerivAt.add (hRs.hasDerivAt.const_mul 2)
    rw [ab4, hd.deriv]
    dsimp only [ab4]
    ring
  change ab4 F c t (fun y => ab4 F c t (ajm F c t) y) x =
    U (c x t) ![S (x, t), S (x, t), S (x, t), S (x, t)] +
      T (c x t) ![H (x, t), S (x, t), S (x, t)] +
      4 * T (c x t) ![S (x, t), H (x, t), S (x, t)] +
      2 * D.e4 (c x t) B (S (x, t)) + 2 * D.e4 (c x t) (H (x, t)) (H (x, t))
  rw [show (fun y => ab4 F c t (ajm F c t) y) =
      (fun y => fT y + 2 * fR y) from funext fO, cyf, cZB, csn, hsym]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ ι
theorem hS8
    {g : RiemannianMetric n M} (D : aO g) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e) {gamma : ℝ → M} {x : ℝ}
    (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma x)
    (Y : (s : ℝ) → Qd (𝓡 n) (gamma s))
    (hY : Qn 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) 1
      (fun s => (⟨gamma s, Y s⟩ : Ql (𝓡 n) M)) x) :
    Qp (fun s => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma s) (Y s) : W))
      (HAdd.hAdd (α := W) (β := W) (γ := W)
        (auE D e (gamma x) (jV gamma x) (Y x))
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x)
          (adf D gamma Y x))) x := by
  obtain ⟨Vg, hVg, hg⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by norm_num)).mp kN
  obtain ⟨VY, hVY, tHS⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by norm_num)).mp hY
  obtain ⟨O, b0w, hO, xQ⟩ := mem_nhds_iff.mp (inter_mem hVg hVY)
  have hgO := hg.mono (b0w.trans inter_subset_left)
  have hYO := tHS.mono (b0w.trans inter_subset_right)
  let p := gamma x
  let c := chartAt E p
  let U := O ∩ gamma ⁻¹' c.source
  have hU : IsOpen U := hgO.continuousOn.isOpen_inter_preimage hO c.open_source
  have hx : x ∈ U := ⟨xQ, mem_chart_source E p⟩
  have hgU : Qm 𝓘(ℝ, ℝ) (𝓡 n) 1 gamma U := hgO.mono inter_subset_left
  let z : ℝ → E := fun r => c (gamma r)
  let w : ℝ → E := fun r => mfderiv (𝓡 n) (𝓡 n) c (gamma r) (Y r)
  let f : E → W := e ∘ c.symm
  have hz : Qs ℝ 1 z U :=
    (contMDiffOn_chart.comp hgU (fun _ hr => hr.2)).contDiffOn
  have lC : Qm (𝓡 n) (𝓡 n) 2 c c.source := contMDiffOn_chart
  have tHT := (lC.contMDiffOn_tangentMapWithin (m := 1) (by norm_num)
    c.open_source.uniqueMDiffOn).comp (hYO.mono inter_subset_left) (fun _ hr => hr.2)
  have hw : Qs ℝ 1 w U := by
    have h := ((contMDiff_snd_tangentBundle_modelSpace (n := 1) E (𝓡 n)).comp_contMDiffOn
      tHT).contDiffOn
    apply h.congr
    intro r hr
    change mfderiv (𝓡 n) (𝓡 n) c (gamma r) (Y r) =
      mfderivWithin (𝓡 n) (𝓡 n) c c.source (gamma r) (Y r)
    rw [mfderivWithin_of_isOpen c.open_source hr.2]
  have aaL (r : ℝ) (hr : r ∈ U) :
      aaf p (w r) (gamma r) = Y r := by
    have hi : (mfderiv (𝓡 n) (𝓡 n) c (gamma r)).IsInvertible :=
      ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv hr.2, rfl⟩
    exact hi.inverse_apply_self (Y r)
  have hdz : Qp z (deriv z x) x :=
    ((hz.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hdw : Qp w (deriv w x) x :=
    ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have abx : aaf p (deriv z x) (gamma x) = jV gamma x :=
    bOK p gamma x (deriv z x) hx.2
      (kN.mdifferentiableAt (by norm_num)) hdz
  have hf : Qs ℝ ∞ f c.target :=
    (he.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
  have hpush (r : ℝ) (hr : r ∈ U) (v : E) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma r) (aaf p v (gamma r)) =
        fderiv ℝ f (z r) v := by
    have htarget : z r ∈ c.target := c.map_source hr.2
    have hchain := mfderiv_comp (z r) (he.mdifferentiable (by simp)).mdifferentiableAt
      ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm htarget)
    rw [mfderiv_eq_fderiv] at hchain
    have hv := congrArg (fun L : E →L[ℝ] W => L v) hchain
    change fderiv ℝ f (z r) v =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c.symm (z r))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (z r) v) at hv
    rw [← aUn p v (z r) htarget, c.left_inv hr.2] at hv
    exact hv.symm
  have hlocal : (fun r => mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma r) (Y r)) =ᶠ[𝓝 x]
      (fun r => fderiv ℝ f (z r) (w r)) := by
    filter_upwards [hU.mem_nhds hx] with r hr
    rw [← aaL r hr]
    exact hpush r hr (w r)
  have hD : Qx (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (z x)) (z x) :=
    (((hf.contDiffAt (c.open_target.mem_nhds (c.map_source hx.2))).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hd := ((hD.comp_hasDerivAt x hdz).clm_apply hdw).congr_of_eventuallyEq hlocal
  have hconn := gq2 D p (z x)
    (c.map_source hx.2) (deriv z x) (w x)
  have hbase : c.symm (z x) = gamma x := c.left_inv hx.2
  rw [hbase, abx] at hconn
  have hcov : adf D gamma Y x =
      aaf p (deriv w x +
        ajp (g.c7 c.symm) (z x) (deriv z x) (w x))
        (gamma x) := by
    calc
      _ = adf D gamma
          (fun r => aaf p (w r) (gamma r)) x :=
        oY.bsN D (γ := gamma) (Y := Y)
          (Z := fun r => aaf p (w r) (gamma r)) (by
          filter_upwards [hU.mem_nhds hx] with r hr
          exact (aaL r hr).symm)
      _ = aaf p (deriv w x) (gamma x) +
          D.connection (aaf p (w x)) (gamma x) (jV gamma x) :=
        grL D p (kN.mdifferentiableAt (by norm_num))
          hx.2 hU hx w hw
      _ = _ := by
        rw [← hconn]
        simp only [aaf, VectorField.mpullback, map_add, c]
  have agQ := kYH D he p (gamma x) hx.2 (deriv z x) (w x)
  dsimp only at agQ
  rw [abx, aaL x hx] at agQ
  convert! hd using 1
  rw [agQ, hcov, hpush x hx, map_add]
  abel
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι]
local notation "W" => EuclideanSpace ℝ ι
theorem hV7 {g : RiemannianMetric n M}
    (D : aO g) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {gamma : ℝ → M} {x : ℝ}
    (kN : Qn 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma x)
    (Y : (s : ℝ) → Qd (𝓡 n) (gamma s))
    (hY : Qj 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Y s⟩ : Ql (𝓡 n) M)) x) :
    Qp (fun s => (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma s) (Y s) : W))
      (HAdd.hAdd (α := W) (β := W) (γ := W)
        (auE D e (gamma x) (jV gamma x) (Y x))
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x)
          (adf D gamma Y x))) x := by
  classical
  have jU (i : ι) :
      Qp (fun s => EuclideanSpace.proj i
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma s) (Y s)))
        (EuclideanSpace.proj i (HAdd.hAdd (α := W) (β := W) (γ := W)
          (auE D e (gamma x) (jV gamma x) (Y x))
          (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x)
            (adf D gamma Y x)))) x := by
    let f : M → ℝ := fun p => e p i
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    let T0 : r6 n M 0 := fun p _ => f p
    have hT0 : vX T0 := by
      constructor
      · intro p
        exact ⟨MultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => Qd (𝓡 n) p) (f p), fun _ => rfl⟩
      · intro U hU Z hZ
        exact hf.contMDiffOn
    let T1 := D.j7 T0
    have hT1 : vX T1 :=
      M04.aBA D hT0
    have hdf (p : M) (w : Fin 1 → Qd (𝓡 n) p) :
        T1 p w = mvfderiv (𝓡 n) f p (w 0) := by
      simp [T1, T0, aO.j7]
    have dxC (p : M) (w : Fin 2 → Qd (𝓡 n) p) :
        D.j7 T1 p w = D.k8 f p (w 0) (w 1) := by
      have h01 : (Fin.succ 0 : Fin 2) = 1 := by decide
      rw [aO.j7]
      simp only [hdf, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Function.update_self, aO.k8, aO.axg,
        FiberBundle.extend_apply_self, add_zero, h01]
    have r8 (p : M) (V : Qd (𝓡 n) p) :
        mvfderiv (𝓡 n) f p V =
          EuclideanSpace.proj i (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V) := by
      let L : W →L[ℝ] ℝ := EuclideanSpace.proj i
      change mvfderiv (𝓡 n) (L ∘ e) p V = _
      rw [mvfderiv_comp_apply p L.differentiableAt.mdifferentiableAt
        (he.mdifferentiable (by simp) p) V]
      simpa only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply] using!
        congrArg (fun K : W →L[ℝ] ℝ => K (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V))
          (L.fderiv (x := e p))
    have hscalar := dlM D T1 hT1 kN
      (fun (_ : Fin 1) s => Y s) (fun _ => hY)
    simpa [hdf, dxC, r8, Fin.sum_univ_succ, auE, f] using hscalar
  let L : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hpi := hasDerivAt_pi.mpr jU
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hpi
  convert! h using 1
theorem ofs {g : RiemannianMetric n M}
    (D : aO g) {e : M → W}
    (he : ContMDiff (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {gamma : ℝ → M} {x : ℝ}
    (kN : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma x)
    (Y Z : (s : ℝ) → TangentSpace (𝓡 n) (gamma s))
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Y s⟩ : TangentBundle (𝓡 n) M)) x)
    (hZ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun s => (⟨gamma s, Z s⟩ : TangentBundle (𝓡 n) M)) x) :
    let T : ι → r6 n M 2 :=
      fun i p w => D.k8 (fun q => e q i) p (w 0) (w 1)
    HasDerivAt (fun s => auE D e (gamma s) (Y s) (Z s))
      (WithLp.toLp 2 (fun i => D.j7 (T i) (gamma x)
          ![jV gamma x, Y x, Z x]) +
        auE D e (gamma x) (adf D gamma Y x)
          (Z x) +
        auE D e (gamma x) (Y x)
          (adf D gamma Z x)) x := by
  classical
  dsimp only
  let T : ι → r6 n M 2 :=
    fun i p w => D.k8 (fun q => e q i) p (w 0) (w 1)
  have jU (i : ι) :
      HasDerivAt (fun s => (auE D e (gamma s) (Y s) (Z s)) i)
        ((WithLp.toLp 2 (fun j => D.j7 (T j) (gamma x)
            ![jV gamma x, Y x, Z x]) +
          auE D e (gamma x) (adf D gamma Y x)
            (Z x) +
          auE D e (gamma x) (Y x)
            (adf D gamma Z x)) i) x := by
    have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun p => e p i) :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    have hT : vX (T i) := M04.cG3 D hf
    have aKL : ∀ j : Fin 2, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n).tangent
        (fun s => (⟨gamma s, ![Y, Z] j s⟩ : TangentBundle (𝓡 n) M)) x := by
      intro j
      fin_cases j
      · exact hY
      · exact hZ
    have hscalar := dlM D (T i) hT kN ![Y, Z] aKL
    have aWX : (fun j : Fin 2 => ![Y, Z] j x) = ![Y x, Z x] := by
      funext j
      fin_cases j <;> rfl
    rw [aWX] at hscalar
    simpa [T, Fin.sum_univ_succ, auE, add_assoc] using hscalar
  let L : (ι → ℝ) ≃L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  have hpi := hasDerivAt_pi.mpr jU
  have h := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hpi
  convert! h using 1
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
theorem epv
    (F : bY n M (Icc a b)) (hcompact : Qt (univ : Set M))
    {e : M → W} (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e) :
    ∃ E1 E2 E3 : ℝ, (0 ≤ E1 ∧ 0 ≤ E2 ∧ 0 ≤ E3) ∧
      ∀ t ∈ Icc a b, ∀ p : M, ∀ V Y Z : Qd (𝓡 n) p,
        Norm.norm (E := W) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V) ≤
            E1 * (F.metric t).cV p V ∧
          ‖auE (F.connection t) e p V Y‖ ≤
            E2 * (F.metric t).cV p V * (F.metric t).cV p Y ∧
          ‖WithLp.toLp 2 (fun i : ι => (F.connection t).j7
              (fun q w => (F.connection t).k8 (fun z => e z i) q (w 0) (w 1))
              p ![V, Y, Z])‖ ≤
            E3 * (F.metric t).cV p V * (F.metric t).cV p Y *
              (F.metric t).cV p Z := by
  classical
  let grm : {k : ℕ} → (ℝ → r6 n M k) → Prop :=
    fun {k} T => ∀ U : Set M, IsOpen U →
      ∀ X : Fin k → (p : M) → Qd (𝓡 n) p,
        (∀ j, Qm (𝓡 n) (𝓡 n).tangent ∞ (T% (X j)) U) →
        Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun p : ℝ × M => T p.1 p.2 (fun j => X j p.2)) (Icc a b ×ˢ U)
  have hstep {k : ℕ} (T : ℝ → r6 n M k)
      (hT : ∀ t, vX (T t)) (aLS : grm T) :
      grm (fun t => (F.connection t).j7 (T t)) := by
    intro U hU X hX
    exact M04.fHR F hT aLS hU hX
  have bsQ (i : ι) : ∃ K1 K2 K3 : ℝ, (0 ≤ K1 ∧ 0 ≤ K2 ∧ 0 ≤ K3) ∧
      ∀ t ∈ Icc a b, ∀ p : M, ∀ V Y Z : Qd (𝓡 n) p,
        |EuclideanSpace.proj i (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V)| ≤
            K1 * (F.metric t).cV p V ∧
          |(F.connection t).k8 (fun z => e z i) p V Y| ≤
            K2 * (F.metric t).cV p V * (F.metric t).cV p Y ∧
          |(F.connection t).j7
              (fun q w => (F.connection t).k8 (fun z => e z i) q (w 0) (w 1))
              p ![V, Y, Z]| ≤
            K3 * (F.metric t).cV p V * (F.metric t).cV p Y *
              (F.metric t).cV p Z := by
    let f : M → ℝ := fun p => e p i
    have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
      (EuclideanSpace.proj i).contDiff.contMDiff.comp he
    let T0 : ℝ → r6 n M 0 := fun _ p _ => f p
    let T1 : ℝ → r6 n M 1 :=
      fun t => (F.connection t).j7 (T0 t)
    let T2 : ℝ → r6 n M 2 :=
      fun t => (F.connection t).j7 (T1 t)
    let T3 : ℝ → r6 n M 3 :=
      fun t => (F.connection t).j7 (T2 t)
    have hs0 (t : ℝ) : vX (T0 t) := by
      constructor
      · intro p
        exact ⟨MultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => Qd (𝓡 n) p) (f p), fun _ => rfl⟩
      · intro U _hU _X _hX
        exact hf.contMDiffOn
    have ht0 : grm T0 := by
      intro U _hU _X _hX
      exact (hf.comp contMDiff_snd).contMDiffOn
    have hs1 (t : ℝ) : vX (T1 t) :=
      M04.aBA (F.connection t) (hs0 t)
    have ht1 : grm T1 := hstep T0 hs0 ht0
    have hs2 (t : ℝ) : vX (T2 t) :=
      M04.aBA (F.connection t) (hs1 t)
    have ht2 : grm T2 := hstep T1 hs1 ht1
    have hs3 (t : ℝ) : vX (T3 t) :=
      M04.aBA (F.connection t) (hs2 t)
    have ht3 : grm T3 := hstep T2 hs2 ht2
    have hdf (t : ℝ) (p : M) (w : Fin 1 → Qd (𝓡 n) p) :
        T1 t p w = mvfderiv (𝓡 n) f p (w 0) := by
      simp [T1, T0, aO.j7]
    have agQ (t : ℝ) (p : M) (w : Fin 2 → Qd (𝓡 n) p) :
        T2 t p w = (F.connection t).k8 f p (w 0) (w 1) := by
      have h01 : (Fin.succ 0 : Fin 2) = 1 := by decide
      change (F.connection t).j7 (T1 t) p w = _
      rw [aO.j7]
      simp only [hdf, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.update_self,
        aO.k8, aO.axg,
        FiberBundle.extend_apply_self, add_zero, h01]
    have hT2 (t : ℝ) : T2 t =
        (fun p w => (F.connection t).k8 f p (w 0) (w 1)) := by
      funext p w
      exact agQ t p w
    have r8 (p : M) (V : Qd (𝓡 n) p) :
        mvfderiv (𝓡 n) f p V = EuclideanSpace.proj i (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V) := by
      let L : W →L[ℝ] ℝ := EuclideanSpace.proj i
      change mvfderiv (𝓡 n) (L ∘ e) p V = _
      rw [mvfderiv_comp_apply p L.differentiableAt.mdifferentiableAt
        (he.mdifferentiable (by simp) p) V]
      simpa only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
        ContinuousLinearMap.comp_apply] using!
        congrArg (fun K : W →L[ℝ] ℝ => K (mfderiv (𝓡 n) 𝓘(ℝ, W) e p V))
          (L.fderiv (x := e p))
    obtain ⟨K1, hK1, h1⟩ := oY.dlN F hcompact T1 hs1 ht1
    obtain ⟨K2, hK2, h2⟩ := oY.dlN F hcompact T2 hs2 ht2
    obtain ⟨K3, hK3, h3⟩ := oY.dlN F hcompact T3 hs3 ht3
    refine ⟨K1, K2, K3, ⟨hK1, hK2, hK3⟩, ?_⟩
    intro t ht p V Y Z
    refine ⟨?_, ?_, ?_⟩
    · simpa [hdf, r8, Fin.prod_univ_succ] using
        oY.bz6 (F.metric t) (T1 t) (hs1 t) p (h1 t ht p) ![V]
    · simpa [agQ, f, Fin.prod_univ_succ, mul_assoc] using
        oY.bz6 (F.metric t) (T2 t) (hs2 t) p (h2 t ht p) ![V, Y]
    · simpa [T3, hT2, f, Fin.prod_univ_succ, mul_assoc] using
        oY.bz6 (F.metric t) (T3 t) (hs3 t) p (h3 t ht p) ![V, Y, Z]
  choose K1 K2 K3 hK hcoeff using bsQ
  let L : (ι → ℝ) →L[ℝ] W :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  have hnorm {f : ι → ℝ} {K : ι → ℝ} (hK : ∀ i, 0 ≤ K i) {r : ℝ} (hr : 0 ≤ r)
      (hbound : ∀ i, |f i| ≤ K i * r) : ‖L f‖ ≤ (‖L‖ * ∑ i, K i) * r := by
    have hsum : 0 ≤ ∑ i, K i := Finset.sum_nonneg (fun i _ => hK i)
    have hV8 : ‖f‖ ≤ (∑ i, K i) * r := by
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum hr)).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (hbound i).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) hr)
    calc
      ‖L f‖ ≤ ‖L‖ * ‖f‖ := L.le_opNorm f
      _ ≤ ‖L‖ * ((∑ i, K i) * r) := mul_le_mul_of_nonneg_left hV8 (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨‖L‖ * ∑ i, K1 i, ‖L‖ * ∑ i, K2 i, ‖L‖ * ∑ i, K3 i, ?_, ?_⟩
  · exact ⟨mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => (hK i).1),
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => (hK i).2.1),
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun i _ => (hK i).2.2)⟩
  · intro t ht p V Y Z
    have hV : 0 ≤ (F.metric t).cV p V := Real.sqrt_nonneg _
    have hY : 0 ≤ (F.metric t).cV p Y := Real.sqrt_nonneg _
    have hZ : 0 ≤ (F.metric t).cV p Z := Real.sqrt_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · exact hnorm (fun i => (hK i).1) hV (fun i => (hcoeff i t ht p V Y Z).1)
    · have h := hnorm (fun i => (hK i).2.1) (mul_nonneg hV hY)
        (fun i => by simpa only [mul_assoc] using (hcoeff i t ht p V Y Z).2.1)
      simpa only [auE, L, mul_assoc] using! h
    · have h := hnorm (fun i => (hK i).2.2) (mul_nonneg (mul_nonneg hV hY) hZ)
        (fun i => by simpa only [mul_assoc] using (hcoeff i t ht p V Y Z).2.2)
      simpa only [L, mul_assoc] using! h
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {a b : ℝ}
local notation "W" => EuclideanSpace ℝ ι
local notation "X" => C(AddCircle c9, W)
local notation "XR" => C(AddCircle c9, ℝ)
theorem ofR
    (F : bY n M (Icc a b)) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {ρ : W → M}
    (hρ : Qm 𝓘(ℝ, W) (𝓡 n) ∞ ρ U) (hρe : ∀ p, ρ (e p) = p)
    (c : ℕ → ℝ → ℝ → M) (R S H : ℕ → C(Icc a b, X))
    (r s h : C(Icc a b, X))
    (hR : Tendsto R atTop (𝓝 r)) (hS : Tendsto S atTop (𝓝 s))
    (hH : Tendsto H atTop (𝓝 h))
    (a2L : ∀ j (t : Icc a b) (x : ℝ),
      R j t (x : Qe c9) = e (c j x t))
    (bz5 : ∀ j (t : Icc a b) (x : ℝ), S j t (x : Qe c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (afv F (c j) t x))
    (biO : ∀ j (t : Icc a b) (x : ℝ), H j t (x : Qe c9) =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c j x t) (adK F (c j) t x))
    (hrU : ∀ (t : Icc a b) z, r t z ∈ U) :
    ∃ (A : ℕ → C(Icc a b, XR)) (A0 : C(Icc a b, XR)),
      Tendsto A atTop (𝓝 A0) ∧
      (∀ j (t : Icc a b) (x : ℝ), A j t (x : Qe c9) =
        ajm F (c j) t x + abB F (c j) t x) ∧
      ∀ (t : Icc a b) z, A0 t z =
        (F.connection t).e4 (ρ (r t z))
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t z) (s t z))
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t z) (s t z)) +
        (F.metric t).inner (ρ (r t z))
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t z) (h t z))
          (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (r t z) (h t z)) := by
  let : Fact (0 < c9) := ⟨by unfold c9; positivity⟩
  let Y := Icc a b × Qe c9
  let D := (Icc a b × U) × (W × W)
  have m5 := (jpD F hU hρ).continuousOn
  have hzero : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun _ : M => (0 : ℝ)) :=
    contMDiff_const
  have d7 := (cG1 F hU hρ hzero).1.continuousOn
  have hbase : Qg (fun z : D => (z.1.1.1, z.1.2.1)) :=
    (continuous_subtype_val.comp continuous_fst.fst).prodMk
      (continuous_subtype_val.comp continuous_fst.snd)
  let N : C(D, ℝ) := ⟨fun z =>
    (F.connection z.1.1).e4 (ρ z.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.1) +
    (F.metric z.1.1).inner (ρ z.1.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2)
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ z.1.2 z.2.2),
    (m5.comp_continuous (hbase.prodMk continuous_snd.fst)
      (fun z => ⟨⟨z.1.1.2, z.1.2.2⟩, mem_univ _⟩)).add
    (d7.comp_continuous (hbase.prodMk continuous_snd.snd)
      (fun z => ⟨⟨z.1.1.2, z.1.2.2⟩, mem_univ _⟩))⟩
  have hRU (j : ℕ) (y : Y) : (R j).uncurry y ∈ U := by
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective y.2
    change R j y.1 y.2 ∈ U
    rw [← hx, a2L]
    exact heU (mem_range_self _)
  let Rn (j : ℕ) : C(Y, U) :=
    ⟨fun y => ⟨(R j).uncurry y, hRU j y⟩, (R j).uncurry.continuous.subtype_mk _⟩
  let r0 : C(Y, U) :=
    ⟨fun y => ⟨r.uncurry y, hrU y.1 y.2⟩, r.uncurry.continuous.subtype_mk _⟩
  let inc : C(U, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hRn : Tendsto Rn atTop (𝓝 r0) := by
    apply (inc.isEmbedding_postcomp Topology.IsEmbedding.subtypeVal).tendsto_nhds_iff.mpr
    exact (ContinuousMap.continuous_uncurry.tendsto r).comp hR
  have hSn := (ContinuousMap.continuous_uncurry.tendsto s).comp hS
  have hHn := (ContinuousMap.continuous_uncurry.tendsto h).comp hH
  let T : C(Y, Icc a b) := ContinuousMap.fst
  let bundle (q : C(Y, U) × (C(Y, W) × C(Y, W))) : C(Y, D) :=
    (T.prodMk q.1).prodMk (q.2.1.prodMk q.2.2)
  have d5h : Qg bundle := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((T.continuous.comp continuous_snd).prodMk
      (continuous_fst.fst.eval continuous_snd)).prodMk
      ((continuous_fst.snd.fst.eval continuous_snd).prodMk
        (continuous_fst.snd.snd.eval continuous_snd))
  let An (j : ℕ) : C(Y, ℝ) :=
    N.comp (bundle (Rn j, (S j).uncurry, (H j).uncurry))
  let A0 : C(Y, ℝ) := N.comp (bundle (r0, s.uncurry, h.uncurry))
  have hAn : Tendsto An atTop (𝓝 A0) :=
    (N.continuous_postcomp.tendsto _).comp
      ((d5h.tendsto _).comp (hRn.prodMk_nhds (hSn.prodMk_nhds hHn)))
  refine ⟨fun j => (An j).curry, A0.curry,
    (ContinuousMap.continuous_curry.tendsto A0).comp hAn, ?_, fun _ _ => rfl⟩
  intro j t x
  change (F.connection t).e4 (ρ (R j t (x : AddCircle c9)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R j t (x : Qe c9))
        (S j t (x : Qe c9)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R j t (x : Qe c9))
        (S j t (x : Qe c9))) +
    (F.metric t).inner (ρ (R j t (x : Qe c9)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R j t (x : Qe c9))
        (H j t (x : Qe c9)))
      (mfderiv 𝓘(ℝ, W) (𝓡 n) ρ (R j t (x : Qe c9))
        (H j t (x : Qe c9))) = _
  rw [a2L, bz5, biO]
  have hleft := (boq he hU heU hρ hρe).2.2
  rw [hleft, hleft, hρe]
  rfl
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv
variable {L : ℝ} {ι : Type*} [Fintype ι]
local notation "S" => State ((ℤ × Fin 2) × ι)
local notation "H" => lp (fun _ : ℤ => ℂ) 2
local notation "lambda" => (fun p : (ℤ × Fin 2) × ι => aTn L (Prod.fst p))
theorem tHV
    (M : H →L[ℝ] S →L[ℝ] S) (G : ℝ × S → H) (Q : ℝ × S → S)
    (hM : ∀ s c u, arK (L := L) s (M c u) =
      M (bIi (L := L) s c)
        (arK (L := L) s u))
    {O : Set (ℝ × S)}
    (hcoeff : ∀ s t u, 0 ≤ t → (t, u) ∈ O →
      (t, arK (L := L) s u) ∈ O →
      G (t, arK (L := L) s u) =
          bIi (L := L) s (G (t, u)) ∧
        Q (t, arK (L := L) s u) =
          arK (L := L) s (Q (t, u)))
    {T : ℝ} (hT : 0 ≤ T) (w : S) (F : aiB ((ℤ × Fin 2) × ι) T)
    (heq : ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      F t = M (G (t, avR lambda w hT F ⟨t, ht⟩))
          (aII lambda w t + awD hT lambda F t -
            aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
        Q (t, avR lambda w hT F ⟨t, ht⟩))
    (s : ℝ)
    (lU : ∀ t : Icc (0 : ℝ) T,
      ((t : ℝ), avR lambda w hT F t) ∈ O)
    (b5g : ∀ t : Icc (0 : ℝ) T,
      ((t : ℝ), arK (L := L) s
        (avR lambda w hT F t)) ∈ O) :
    ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
      ((arK (L := L) s).compLpL 2 (aeL T) F) t =
        M (G (t, avR lambda
            (arK (L := L) s w) hT
            ((arK (L := L) s).compLpL 2 (aeL T) F)
              ⟨t, ht⟩))
          (aII lambda (arK (L := L) s w) t +
            awD hT lambda
              ((arK (L := L) s).compLpL 2 (aeL T) F) t -
            aea lambda (avR lambda
              (arK (L := L) s w) hT
              ((arK (L := L) s).compLpL 2 (aeL T) F)
                ⟨t, ht⟩)) +
          Q (t, avR lambda (arK (L := L) s w) hT
            ((arK (L := L) s).compLpL 2 (aeL T) F)
              ⟨t, ht⟩) := by
  filter_upwards [heq,
    (arK (L := L) s).coeFn_compLpL F,
    tHW (L := L) hT F s,
    ae_restrict_mem measurableSet_Ioc] with t c8h hact tW htime
  intro ht
  have hc := hcoeff s t (avR lambda w hT F ⟨t, ht⟩)
    ht.1 (lU ⟨t, ht⟩) (b5g ⟨t, ht⟩)
  have htrace : avR lambda (arK (L := L) s w)
      hT ((arK (L := L) s).compLpL 2 (aeL T) F)
        ⟨t, ht⟩ =
      arK (L := L) s
        (avR lambda w hT F ⟨t, ht⟩) :=
    kXP (L := L) hT w F s ⟨t, ht⟩
  have alz : aII lambda (arK (L := L) s w) t =
      arK (L := L) s (aII lambda w t) :=
    tHX (L := L) w s htime.1
  have hJ (v : S) : arK (L := L) s
      (aea lambda v) =
      aea lambda (arK (L := L) s v) :=
    jp0 (L := L) v s
  change awD hT lambda
      ((arK (L := L) s).compLpL 2 (aeL T) F) t =
      arK (L := L) s (awD hT lambda F t)
    at tW
  rw [hact, c8h ht, map_add, hM, htrace, hc.1, hc.2, alz, tW,
    ← hJ, ← map_add, ← map_sub]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u v w
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι] {V : Type w} [Qo V] [Ja ℝ V]
local notation "W" => EuclideanSpace ℝ ι
theorem epD {a b : ℝ}
    (F : bY n M (Icc a b)) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set V} (hU : IsOpen U) {ρ : V → M}
    (hρ : Qm 𝓘(ℝ, V) (𝓡 n) ∞ ρ U) :
    Qs ℝ ∞
      (fun z : (ℝ × V) × (V × V) => auE (F.connection z.1.1) e (ρ z.1.2)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.1)
        (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.2)) ((Icc a b ×ˢ U) ×ˢ univ) := by
  let S : Set ((ℝ × V) × (V × V)) := (Icc a b ×ˢ U) ×ˢ univ
  let H : (ℝ × V) × V → W := fun z => auE (F.connection z.1.1) e (ρ z.1.2)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
    (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2)
  have hH : Qs ℝ ∞ H ((Icc a b ×ˢ U) ×ˢ univ) :=
    fHs F he hU hρ
  have hsum : Qs ℝ ∞ (fun z : (ℝ × V) × (V × V) => H (z.1, z.2.1 + z.2.2)) S :=
    hH.comp (contDiff_fst.prodMk (contDiff_snd.fst.add contDiff_snd.snd)).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hfst : Qs ℝ ∞ (fun z : (ℝ × V) × (V × V) => H (z.1, z.2.1)) S :=
    hH.comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hsnd : Qs ℝ ∞ (fun z : (ℝ × V) × (V × V) => H (z.1, z.2.2)) S :=
    hH.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  apply (((hsum.sub hfst).sub hsnd).const_smul (1 / 2 : ℝ)).congr
  intro z _hz
  change auE (F.connection z.1.1) e (ρ z.1.2)
      (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.1)
      (mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.2) =
    (1 / 2 : ℝ) • (H (z.1, z.2.1 + z.2.2) - H (z.1, z.2.1) - H (z.1, z.2.2))
  dsimp only [H]
  erw [map_add]
  ext i
  let D := F.connection z.1.1
  let p := ρ z.1.2
  let X := mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.1
  let Y := mfderiv 𝓘(ℝ, V) (𝓡 n) ρ z.1.2 z.2.2
  let f : M → ℝ := fun q => e q i
  have hf : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ f :=
    (EuclideanSpace.proj i).contDiff.contMDiff.comp he
  obtain ⟨A, hA⟩ := (M04.cG3 D hf).1 p
  have hrep (v w : Qd (𝓡 n) p) : D.k8 f p v w = A ![v, w] :=
    hA ![v, w]
  have tIe (v w r : Qd (𝓡 n) p) :
      D.k8 f p (v + w) r = D.k8 f p v r + D.k8 f p w r := by
    rw [hrep, hrep, hrep]
    simpa only [Matrix.vecCons] using A.cons_add ![r] v w
  have ohr (v w r : Qd (𝓡 n) p) :
      D.k8 f p v (w + r) = D.k8 f p v w + D.k8 f p v r := by
    rw [hrep, hrep, hrep]
    simpa only [MultilinearMap.curryLeft_apply, Matrix.vecCons] using
      (A.curryLeft v).cons_add ![] w r
  have hsym : D.k8 f p X Y = D.k8 f p Y X :=
    M04.hY7 D isOpen_univ hf.contMDiffOn (mem_univ p) X Y
  have fEo : D.k8 f p (X + Y) (X + Y) =
      (D.k8 f p X X + D.k8 f p X Y) +
        (D.k8 f p Y X + D.k8 f p Y Y) := by
    rw [tIe, ohr, ohr]
  change D.k8 f p X Y =
    (1 / 2 : ℝ) * (D.k8 f p (X + Y) (X + Y) - D.k8 f p X X - D.k8 f p Y Y)
  linarith only [fEo, hsym]
end PoincareMT.u9
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ ι
theorem tHB {g : RiemannianMetric n M}
    (D : aO g) {e : M → W} (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e)
    {U : Set W} (hU : IsOpen U) (heU : range e ⊆ U) {r : W → W}
    (hr : Qs ℝ 2 r U) (hre : ∀ p, r (e p) = e p)
    (p : M) (v w : Qd (𝓡 n) p) :
    fderiv ℝ (fderiv ℝ r) (e p)
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e p v) (mfderiv (𝓡 n) 𝓘(ℝ, W) e p w) +
      fderiv ℝ r (e p) (auE D e p v w) = auE D e p v w := by
  let c := chartAt E p
  let f : E → W := e ∘ c.symm
  let v0 := mfderiv (𝓡 n) (𝓡 n) c p v
  let w0 := mfderiv (𝓡 n) (𝓡 n) c p w
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : c p ∈ c.target := c.map_source hp
  have hf : Qs ℝ ∞ f c.target :=
    (he.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
  have hfc : f (c p) = e p := congrArg e (c.left_inv hp)
  have hv : aaf p v0 p = v := bms p p v hp
  have hw : aaf p w0 p = w := bms p p w hp
  have hdf : fderiv ℝ f (c p) =
      (mfderiv (𝓡 n) 𝓘(ℝ, W) e (c.symm (c p))).comp
        (mfderiv (𝓡 n) (𝓡 n) c.symm (c p)) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp (c p) (he.mdifferentiable (by simp)).mdifferentiableAt
      ((mdifferentiable_chart (I := 𝓡 n) p).symm.mdifferentiableAt hy)
  have hd (u : E) : fderiv ℝ f (c p) u =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e p (aaf p u p) := by
    have h := congrArg (fun L : E →L[ℝ] W => L u) hdf
    change fderiv ℝ f (c p) u = mfderiv (𝓡 n) 𝓘(ℝ, W) e (c.symm (c p))
      (mfderiv (𝓡 n) (𝓡 n) c.symm (c p) u) at h
    erw [← aUn p u (c p) hy, c.left_inv hp] at h
    exact h
  have hH : auE D e p v w =
      fderiv ℝ (fderiv ℝ f) (c p) v0 w0 -
        fderiv ℝ f (c p)
          (ajp (g.c7 c.symm) (c p) v0 w0) := by
    have h := kYH D he p p hp v0 w0
    dsimp only at h
    rw [hv, hw] at h
    exact h
  have h := (tHC c.open_target hU
    (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) hr
    (fun y _ => heU (mem_range_self (c.symm y))) (fun y _ => hre (c.symm y)) hy).2
      v0 w0 (ajp (g.c7 c.symm) (c p) v0 w0)
  rw [← hH, hfc, hd v0, hd w0, hv, hw] at h
  exact h
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv cfq gry
  c88
theorem ogn
    {iota E : Type*} [Countable iota] [Qo E] [Ja ℝ E]
    (lambda : iota → NNReal) {T : ℝ} (hT : 0 ≤ T) {k : ℕ∞}
    (M : E →L[ℝ] State iota →L[ℝ] State iota)
    (G : ℝ × State iota → E) (Q : ℝ × State iota → State iota)
    (hG : Qi ℝ k G) (hQ : Qi ℝ k Q) :
    ∃ R : State iota × aiB iota T → aiB iota T,
      Qi ℝ k R ∧ ∀ w F, ∀ᵐ t ∂aeL T, ∀ ht : t ∈ Icc (0 : ℝ) T,
        R (w, F) t =
          M (G (t, avR lambda w hT F ⟨t, ht⟩))
            (aII lambda w t + awD hT lambda F t -
              aea lambda (avR lambda w hT F ⟨t, ht⟩)) +
            Q (t, avR lambda w hT F ⟨t, ht⟩) := by
  obtain ⟨V0, _, hV0⟩ := jpN lambda hT
  obtain ⟨P, _, hP⟩ := tF3 lambda hT
  let S := State iota
  let X := State iota × aiB iota T
  let V : X →L[ℝ] bLr iota T :=
    V0.comp (ContinuousLinearMap.fst ℝ S (aiB iota T)) +
      (c89 hT lambda).comp (ContinuousLinearMap.snd ℝ S (aiB iota T))
  let J := aea lambda
  let Jp := J.compLeftContinuous ℝ (Icc (0 : ℝ) T)
  let H : X →L[ℝ] aiB iota T :=
    P.comp (ContinuousLinearMap.fst ℝ S (aiB iota T)) +
      (awD hT lambda).comp (ContinuousLinearMap.snd ℝ S (aiB iota T)) -
      (bIg hT).comp (Jp.comp V)
  let Z0 : C(Icc (0 : ℝ) T, ℝ × S) :=
    ⟨fun t => ((t : ℝ), 0), continuous_subtype_val.prodMk continuous_const⟩
  let I := (ContinuousLinearMap.inr ℝ ℝ S).compLeftContinuous ℝ (Icc (0 : ℝ) T)
  let Z : X → C(Icc (0 : ℝ) T, ℝ × S) := fun z => Z0 + I (V z)
  have hZ : Qi ℝ k Z := contDiff_const.add (I.contDiff.comp V.contDiff)
  let G0 : C(ℝ × S, E) := ⟨G, hG.continuous⟩
  let Q0 : C(ℝ × S, S) := ⟨Q, hQ.continuous⟩
  let A : X → b9O E T := fun z => G0.comp (Z z)
  let B : X → bLr iota T := fun z => Q0.comp (Z z)
  have hA : Qi ℝ k A :=
    (hV6 (Icc (0 : ℝ) T) G0 hG).comp hZ
  have hB : Qi ℝ k B :=
    (hV6 (Icc (0 : ℝ) T) Q0 hQ).comp hZ
  let R : X → aiB iota T := fun z =>
    eLr hT M (A z) (H z) + bIg hT (B z)
  have hR : Qi ℝ k R :=
    (((eLr hT M).contDiff.comp hA).clm_apply H.contDiff).add
      ((bIg (E := S) hT).contDiff.comp hB)
  have hV (w : S) (F : aiB iota T) (t : Icc (0 : ℝ) T) :
      V (w, F) t = avR lambda w hT F t := by
    change V0 w t + bSt hT lambda F t = _
    rw [hV0]
    rfl
  have kYr (z : X) (t : Icc (0 : ℝ) T) : Z z t = ((t : ℝ), V z t) := by
    change ((t : ℝ) + 0, 0 + V z t) = _
    simp only [add_zero, zero_add]
  refine ⟨R, hR, ?_⟩
  intro w F
  filter_upwards [jpO hT M (A (w, F)) (H (w, F)),
    fH4 hT (B (w, F)),
    Lp.coeFn_add (product hT M (A (w, F)) (H (w, F))) (bIg hT (B (w, F))),
    Lp.coeFn_sub (P w + awD hT lambda F) (bIg hT (Jp (V (w, F)))),
    Lp.coeFn_add (P w) (awD hT lambda F), hP w,
    fH4 hT (Jp (V (w, F)))] with t hprod a2K hadd hsub hsum hp hJ
  intro ht
  have hH : H (w, F) t = aII lambda w t + awD hT lambda F t -
      J (V (w, F) ⟨t, ht⟩) := by
    change (P w + awD hT lambda F - bIg hT (Jp (V (w, F)))) t = _
    rw [hsub, Pi.sub_apply, hsum, Pi.add_apply, hp, hJ ht]
    rfl
  change (product hT M (A (w, F)) (H (w, F)) + bIg hT (B (w, F))) t = _
  rw [hadd, Pi.add_apply, hprod ht, a2K ht, hH]
  change M (G (Z (w, F) ⟨t, ht⟩))
      (aII lambda w t + awD hT lambda F t -
        J (V (w, F) ⟨t, ht⟩)) + Q (Z (w, F) ⟨t, ht⟩) = _
  rw [kYr, hV]
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open AddCircle PoincareMT.amv
open scoped ContDiff
namespace PoincareMT.u9
theorem kYo
    {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
    (f : C(AddCircle L, ι → ℝ))
    (hf : ContDiff ℝ ∞ (fun x : ℝ => f (x : AddCircle L))) :
    let fi : ι → C(AddCircle L, ℝ) := fun i =>
      (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ (AddCircle L) f
    ∃ w : State ((ℤ × Fin 2) × ι),
      (∀ i (n : ℤ), aDm.symm (aC4 ℝ w i) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
          fourierCoeff (Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle L) (fi i)) n) ∧
      akB (L := L) 1 0 (by omega) w = f ∧
      akB (L := L) 0 0 (by omega)
        (aea (fun p : (ℤ × Fin 2) × ι => aTn L p.1) w) = f ∧
      ContDiff ℝ ∞ (fun s : ℝ => arK (L := L) s w) := by
  classical
  dsimp only
  let fi : ι → C(AddCircle L, ℝ) := fun i =>
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).compLeftContinuous ℝ (AddCircle L) f
  let A := Complex.ofRealCLM.compLeftContinuous ℝ (AddCircle L)
  obtain ⟨W, hW, hrec⟩ := tFY f hf
  have hz (g : C(AddCircle L, ℝ)) : aAv 0 g = g := by
    ext x
    change g (x - (0 : AddCircle L)) = g x
    rw [sub_zero]
  have hzv : aAv 0 f = f := by
    apply ContinuousMap.ext
    intro x
    change f (x - (0 : AddCircle L)) = f x
    rw [sub_zero]
  have hcoeff (i : ι) (n : ℤ) :
      aDm.symm (aC4 ℝ (W 0) i) n =
        ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) * fourierCoeff (A (fi i)) n := by
    simpa only [hz] using (hrec 0).1 i n
  have amZ (s : ℝ) : W s = arK (L := L) s (W 0) := by
    apply (aC4 (α := ℤ × Fin 2) (ι := ι) (E := ℝ) ℝ).injective
    funext i
    apply aDm.symm.injective
    rw [(epJ s (W 0)).1 i,
      (fcU s _).1]
    apply lp.ext
    funext n
    rw [(hrec s).1 i n, (kYp s _).1 n, hcoeff]
    have hshift : fourierCoeff (A (aAv s (fi i))) n =
        fourier n (-(s : AddCircle L)) * fourierCoeff (A (fi i)) n := by
      change fourierCoeff (fun x => A (fi i) (x - (s : AddCircle L))) n = _
      simpa only [smul_eq_mul] using tFZ (A (fi i)) s n
    change ((1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 : ℝ) : ℂ) *
      fourierCoeff (A (aAv s (fi i))) n = _
    rw [hshift]
    ring
  refine ⟨W 0, hcoeff, ?_, ?_, ?_⟩
  · simpa only [hzv] using (hrec 0).2.1
  · simpa only [hzv] using (hrec 0).2.2
  · have heq : (fun s : ℝ => arK (L := L) s (W 0)) = W :=
      funext (fun s => (amZ s).symm)
    rw [heq]
    exact hW
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ}
theorem ogy (F : bY n M (Icc a b))
    (q : ℝ → ℝ → M) {t : ℝ}
    (oD : Qk 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun x => q x t))
    (ajq : ∀ x, jV (n := n) (fun y => q y t) x ≠ 0) :
    Qi ℝ ∞ (oc F q t) := by
  have hone : Qk 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
      (fun x : ℝ => (⟨x, 1⟩ : Ql 𝓘(ℝ, ℝ) ℝ)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have hX : Qk 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun x => (⟨q x t, jV (n := n) (fun y => q y t) x⟩ :
        Ql (𝓡 n) M)) :=
    (oD.contMDiff_tangentMap (m := ∞) (by simp)).comp hone
  have hpair : Qk 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun x => Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (q x t)
        ((F.metric t).inner (q x t) (jV (fun y => q y t) x)
          (jV (fun y => q y t) x))) :=
    ((F.metric t).contMDiff.comp oD).clm_bundle_apply₂ hX hX
  have hsq : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x => (F.metric t).inner (q x t) (jV (fun y => q y t) x)
        (jV (fun y => q y t) x)) := by
    intro x
    exact (Bundle.contMDiffAt_totalSpace.mp (hpair x)).2
  exact hsq.contDiff.sqrt fun x => ((F.metric t).pos _ _ (ajq x)).ne'
theorem tF8 (F : bY n M (Icc a b))
    (gamma : ℝ → M) (t : ℝ) (p8 : Function.Periodic gamma c9)
    (kN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ gamma)
    (ajq : ∀ x, jV (n := n) gamma x ≠ 0) :
    let v := oc F (fun x _ => gamma x) t
    let ell := ∫ x in (0 : ℝ)..c9, v x
    0 < ell ∧ ∃ sigma : ℝ ≃ₜ ℝ,
      (∀ x, sigma x = ∫ y in (0 : ℝ)..x, v y) ∧
      ContDiff ℝ ∞ (sigma : ℝ → ℝ) ∧ ContDiff ℝ ∞ (sigma.symm : ℝ → ℝ) ∧
      sigma 0 = 0 ∧ (∀ x, 0 < deriv sigma x) ∧ (∀ y, 0 < deriv sigma.symm y) ∧
      (∀ x, sigma (x + c9) = sigma x + ell) ∧
      (∀ y, sigma.symm (y + ell) = sigma.symm y + c9) ∧
      Function.Periodic (fun y => gamma (sigma.symm y)) ell ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun y => gamma (sigma.symm y)) ∧
      (∀ y, jV (n := n) (fun z => gamma (sigma.symm z)) y ≠ 0) ∧
      (∀ y, oc F (fun z _ => gamma (sigma.symm z)) t y = 1) ∧
      (∀ y, (oc F (fun z _ => gamma (sigma.symm z)) t y ^ 2)⁻¹ = 1) ∧
      ∀ x, gamma (sigma.symm (sigma x)) = gamma x := by
  let v := oc F (fun x _ => gamma x) t
  obtain ⟨hell, sigma, oA, oO, _hinv, hzero, hpos, eLe, hshift,
      dy8, hper, _hreg, jpQ, hunit, aCM, dlS⟩ :=
    hT6 F gamma t p8
      (kN.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) ajq
  have hv : ContDiff ℝ ∞ v :=
    ogy F (fun x _ => gamma x) kN ajq
  have hd (x : ℝ) : HasDerivAt sigma (v x) x := by
    have anz : (sigma : ℝ → ℝ) = fun x => ∫ y in (0 : ℝ)..x, v y :=
      funext oA
    rw [anz]
    exact intervalIntegral.integral_hasDerivAt_right
      (hv.continuous.intervalIntegrable 0 x) (hv.continuous.stronglyMeasurableAtFilter _ _)
      hv.continuous.continuousAt
  have hderiv : deriv sigma = v := funext fun x => (hd x).deriv
  have hsmooth : ContDiff ℝ ∞ (sigma : ℝ → ℝ) :=
    contDiff_infty_iff_deriv.mpr
      ⟨oO.differentiable (by norm_num), hderiv ▸ hv⟩
  have d5t : ContDiff ℝ ∞ (sigma.symm : ℝ → ℝ) :=
    sigma.contDiff_symm_deriv (fun x => by simpa only [← hderiv] using (hpos x).ne')
      hd hsmooth
  exact ⟨hell, sigma, oA, hsmooth, d5t, hzero, hpos, eLe, hshift,
    dy8, hper, kN.comp d5t.contMDiff, jpQ, hunit, aCM, dlS⟩
end PoincareMT.u9
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
namespace PoincareMT.u9
open amv
variable {L : ℝ} [Fact (0 < L)] {ι : Type*} [Fintype ι]
theorem oe7 (k j : ℕ) (hj : j ≤ k)
    (u : State ((ℤ × Fin 2) × ι)) :
    akB (L := L) k j hj
        (aea (fun p : (ℤ × Fin 2) × ι => aTn L p.1) u) =
      akB (L := L) (k + 1) j (hj.trans (Nat.le_add_right k 1)) u := by
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  have hJ : aea lambda u = aIe lambda 1 u := by
    apply lp.ext
    funext i
    simp only [aea, eIy, c80,
      bqk, pow_one, one_div]
  change akB (L := L) k j hj (aea lambda u) = _
  rw [hJ, oe8]
theorem tDV
    (H V : State ((ℤ × Fin 2) × ι))
    (htrace : aea
      (fun p : (ℤ × Fin 2) × ι => aTn L p.1) H = V) (x : ℝ) :
    HasDerivAt (fun y : ℝ => akB (L := L) 1 1 (by omega) V (y : AddCircle L))
        (akB (L := L) 2 2 (by omega) H (x : AddCircle L)) x ∧
      iteratedDeriv 2 (fun y : ℝ =>
        akB (L := L) 1 0 (by omega) V (y : AddCircle L)) x =
          akB (L := L) 2 2 (by omega) H (x : AddCircle L) := by
  have fO : deriv (fun y : ℝ =>
      akB (L := L) 1 0 (by omega) V (y : AddCircle L)) =
      fun y : ℝ => akB (L := L) 1 1 (by omega) V (y : AddCircle L) := by
    funext y
    exact (eLg (L := L) (k := 1) (j := 0) (by omega) V y).deriv
  have hderiv : Qp
      (fun y : ℝ => akB (L := L) 1 1 (by omega) V (y : AddCircle L))
      (akB (L := L) 2 2 (by omega) H (x : AddCircle L)) x := by
    rw [← htrace, oe7]
    exact eLg (L := L) (k := 2) (j := 1) (by omega) H x
  refine ⟨hderiv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, fO]
  exact hderiv.deriv
theorem tDW
    (w : State ((ℤ × Fin 2) × ι)) {T : ℝ} (hT : 0 ≤ T)
    (F : aiB ((ℤ × Fin 2) × ι) T) :
    let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
    ∀ᵐ t ∂aeL T, ∀ _ht : t ∈ Icc (0 : ℝ) T,
      akB (L := L) 0 0 (by omega)
          (-bff lambda w t + a2M lambda F t) =
        akB (L := L) 2 2 (by omega)
            (aII lambda w t + awD hT lambda F t) +
          akB (L := L) 0 0 (by omega) (F t) := by
  dsimp only
  let lambda := fun p : (ℤ × Fin 2) × ι => aTn L p.1
  filter_upwards [tDX lambda w hT F,
    (dOA lambda w hT F).2.2.2] with t hgen htrace
  intro ht
  let H := aII lambda w t + awD hT lambda F t
  let V := avR lambda w hT F ⟨t, ht⟩
  let J := aea lambda
  have hJV : J V = aIe lambda 2 H := by
    change aea lambda
        (avR lambda w hT F ⟨t, ht⟩) = _
    rw [← htrace ht]
    apply lp.ext
    funext i
    simp only [aea, eIy, c80,
      bqk, one_div, pow_two, mul_inv]
    ring
  have hD : -bff lambda w t + a2M lambda F t =
      F t - (H - J V) := by
    have h1 := (hgen ht).1
    have h2 := (hgen ht).2
    change H - J V = bff lambda w t + bsP lambda F t at h1
    rw [h1]
    exact eq_sub_iff_add_eq.mpr h2
  rw [hD, map_sub]
  have ab7 := oe9 (L := L) H
  rw [← hJV] at ab7
  rw [ab7]
  abel
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.u9
open Proofs.M09
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {ι : Type v} [Fintype ι]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "W" => EuclideanSpace ℝ ι
theorem gqT
    {g : RiemannianMetric n M} (D : aO g) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e) {gamma : ℝ → M}
    (kN : Qk 𝓘(ℝ, ℝ) (𝓡 n) 2 gamma) (x : ℝ) :
    deriv (deriv (fun y => e (gamma y))) x =
      HAdd.hAdd (α := W) (β := W) (γ := W)
        (auE D e (gamma x) (jV gamma x) (jV gamma x))
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x)
          (adf D gamma (fun y => jV gamma y) x)) := by
  let p := gamma x
  let c := chartAt E p
  let U := gamma ⁻¹' c.source
  let z : ℝ → E := fun y => c (gamma y)
  let f : E → W := e ∘ c.symm
  have hU : IsOpen U := c.open_source.preimage kN.continuous
  have hx : x ∈ U := mem_chart_source E p
  have hmap : MapsTo gamma U c.source := fun _ hy => hy
  have hz : Qs ℝ 2 z U :=
    (contMDiffOn_chart.comp kN.contMDiffOn hmap).contDiffOn
  have hf : Qs ℝ ∞ f c.target :=
    (he.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓡 n) (x := p))).contDiffOn
  have htarget : z x ∈ c.target := c.map_source hx
  have hbase : c.symm (z x) = gamma x := c.left_inv hx
  have abx : aaf p (deriv z x) (gamma x) = jV gamma x :=
    bOK p gamma x (deriv z x) hx
      ((kN x).mdifferentiableAt (by norm_num))
      (((hz.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt)
  have hacc := oiu D p hU kN.contMDiffOn hmap hx
  have agQ := kYH D he p (gamma x) hx (deriv z x) (deriv z x)
  dsimp only at hacc agQ
  rw [abx] at agQ
  have hpush (v : E) :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (gamma x) (aaf p v (gamma x)) =
        fderiv ℝ f (z x) v := by
    have hchain := mfderiv_comp (z x) (he.mdifferentiable (by simp)).mdifferentiableAt
      ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm htarget)
    rw [mfderiv_eq_fderiv] at hchain
    have hv := congrArg (fun L : E →L[ℝ] W => L v) hchain
    change fderiv ℝ f (z x) v =
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (c.symm (z x))
        (mfderiv (𝓡 n) (𝓡 n) c.symm (z x) v) at hv
    rw [← aUn p v (z x) htarget, hbase] at hv
    exact hv.symm
  have hlocal : (fun y => e (gamma y)) =ᶠ[𝓝 x] (fun y => f (z y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    dsimp only [f, z, Function.comp_def]
    rw [c.left_inv hy]
  have kJ := oiv f z x
    ((hf.contDiffAt (c.open_target.mem_nhds htarget)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2))
    (hz.contDiffAt (hU.mem_nhds hx))
  rw [hlocal.deriv.deriv_eq, kJ, agQ, hacc, hpush, map_add]
  abel
variable {a b : ℝ}
theorem fHL
    (F : bY n M (Icc a b)) {e : M → W}
    (he : Qk (𝓡 n) 𝓘(ℝ, W) ∞ e) (q : ℝ → ℝ → M) {t : ℝ}
    (oD : Qk 𝓘(ℝ, ℝ) (𝓡 n) 2 (fun y => q y t))
    (ajq : ∀ y, jV (n := n) (fun z => q z t) y ≠ 0) (x : ℝ) :
    mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t) (adK F q t x) =
      (oc F q t x ^ 2)⁻¹ •
          (deriv (deriv (fun y => e (q y t))) x -
            auE (F.connection t) e (q x t)
              (jV (fun y => q y t) x) (jV (fun y => q y t) x)) -
        (deriv (oc F q t) x / oc F q t x ^ 3) •
          deriv (fun y => e (q y t)) x := by
  have hX := ((jpH oD) x).mdifferentiableAt (by simp)
  have hv := ((fHM F q oD ajq).differentiable (by simp) x).hasDerivAt
  have hne : oc F q t x ≠ 0 :=
    (Real.sqrt_pos.mpr ((F.metric t).pos _ _ (ajq x))).ne'
  have hacc := gqT (F.connection t) he oD x
  have tJ9 :
      mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)
          (adf (F.connection t) (fun y => q y t)
            (fun y => jV (fun z => q z t) y) x) =
        deriv (deriv (fun y => e (q y t))) x -
          auE (F.connection t) e (q x t)
            (jV (fun y => q y t) x) (jV (fun y => q y t) x) := by
    rw [hacc]
    abel
  have tKa : mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)
      (jV (fun y => q y t) x) = deriv (fun y => e (q y t)) x := by
    have hchain : fderiv ℝ (fun y => e (q y t)) x =
        (mfderiv (𝓡 n) 𝓘(ℝ, W) e (q x t)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun y => q y t) x) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp x (he.mdifferentiable (by simp)).mdifferentiableAt
        ((oD x).mdifferentiableAt (by norm_num))
    exact (congrArg (fun L : ℝ →L[ℝ] W => L 1) hchain).symm
  rw [oe0 F q hX hv hne,
    map_sub, map_smul, map_smul, tJ9, tKa]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.u9
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qf (𝓡 n) ∞ M]
  {a b : ℝ} {F : bY n M (Icc a b)} {circumference : ℝ}
  (P : oY.ac5 F circumference) {c d : ℝ → ℝ → P.charts.Point}
  {phi : ℝ → ℝ} {t x : ℝ}
theorem jq1 (hd : aeE P.flow d)
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (ht : t ∈ Icc a b) (hcd : ∀ y, c y t = d (phi y) t) :
    aoD P c t x = aoD P d t (phi x) := by
  let := P.charts.chartedSpace
  exact (kXn P hcd).trans (slope_comp P d
    ((hd.wA_regular t ht (phi x)).mdifferentiableAt (by norm_num))
    (jw x) (hpos x))
theorem ojB (hd : aeE P.flow d)
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s) (ht : t ∈ Ioo a b) :
    Qp (fun s => aoD P c s x)
      (am2 P.flow c t (aoD P c t) x +
        (abB P.flow c t x + ajm P.flow c t x) *
          aoD P c t x) t := by
  let := P.charts.chartedSpace
  have ht' := Ioo_subset_Icc_self ht
  have hdiff := (hd.wA_regular t ht').mdifferentiable (by norm_num)
  have hscalar : aoD P c t = fun y => aoD P d t (phi y) :=
    funext fun _ => jq1 P hd jw hpos ht' (hcd t ht')
  have hf : Qi ℝ 2 (aoD P d t) :=
    ((ojs P d hd).comp_contDiff
      (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _, ht⟩)).of_le (by decide)
  have kJ : am2 P.flow c t (aoD P c t) x =
      am2 P.flow d t (aoD P d t) (phi x) := by
    rw [ojC P.flow (hcd t ht'), hscalar]
    exact ojD P.flow hd jw hpos ht' hf
  have hk : abB P.flow c t x = abB P.flow d t (phi x) :=
    (fH7 P.flow (hcd t ht')).trans
      (fcZ P.flow d hdiff jw hpos
        ((oY.dO3 P.flow d hd ht' (phi x)).mdifferentiableAt (by simp)))
  have m5 : ajm P.flow c t x = ajm P.flow d t (phi x) :=
    (k0F P.flow (hcd t ht')).trans
      (k0G P.flow d (hdiff (phi x)) (jw x) (hpos x))
  have heq : (fun s => aoD P c s x) =ᶠ[𝓝 t] (fun s => aoD P d s (phi x)) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact jq1 P hd jw hpos hs (hcd s hs)
  rw [kJ, hk, m5, jq1 P hd jw hpos ht' (hcd t ht')]
  exact (oY.jq7 P d hd ht (phi x)).congr_of_eventuallyEq heq
theorem tM8 (hd : aeE P.flow d)
    (jw : Differentiable ℝ phi) (hpos : ∀ y, 0 < deriv phi y)
    (hcd : ∀ s ∈ Icc a b, ∀ y, c y s = d (phi y) s)
    {K0 K1 K2 : ℝ} (af6 : awg P.flow K0 K1 K2)
    (ht : t ∈ Ioo a b) (hu : 0 ≤ aoD P c t x) :
    am2 P.flow c t (aoD P c t) x - K2 * aoD P c t x ≤
      deriv (fun s => aoD P c s x) t := by
  let := P.charts.chartedSpace
  have ht' := Ioo_subset_Icc_self ht
  have tNa : ajm P.flow c t x = ajm P.flow d t (phi x) :=
    (k0F P.flow (hcd t ht')).trans
      (k0G P.flow d
        ((hd.wA_regular t ht' (phi x)).mdifferentiableAt (by norm_num))
        (jw x) (hpos x))
  have hS := (oY.bxQ P.flow d hd ht' (phi x)).le
  have m5 : -K2 ≤ ajm P.flow c t x := by
    rw [tNa]
    exact (abs_le.mp (af6.e4 t ht' (d (phi x) t) _ _ hS hS)).1
  have hk := oY.bOJ P.flow c t x
  have hcoef : 0 ≤ abB P.flow c t x + ajm P.flow c t x + K2 :=
    by linarith
  rw [(ojB P hd jw hpos hcd ht).deriv]
  nlinarith only [mul_nonneg hcoef hu]
end PoincareMT.u9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v w
namespace PoincareMT.M30.j1i
open PoincareMT.nF.iG PoincareMT.Proofs.nF.bFS
open PoincareMT.Proofs.nF.aUz PoincareMT.Proofs.nF.bvM
variable {M : Type v} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qf (𝓡 3) ∞ M]
  {X : ℕ → Type u} [∀ k, Qb (X k)]
  [∀ k, Qc (Qa ℝ (Fin 3)) (X k)]
  [∀ k, Qf (𝓡 3) ∞ (X k)] {ι : Type w} [Finite ι]
theorem yS6
    (g : RiemannianMetric 3 M) (h : ∀ k, RiemannianMetric 3 (X k))
    (e : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) M (X k) ∞)
    (N : ∀ k, d9 (h k)) {epsilon eta : ℝ}
    (hepsilon : 0 < epsilon) (byr : epsilon ≤ eta) (jh : eta < 1 / 2)
    (oQ : ∀ k, (N k).epsilon = epsilon)
    {U K : Set M} (hsource : ∀ k, (e k).source = U) (hKU : K ⊆ U)
    (w7 : ∀ k, (N k).carrier ⊆ (e k) '' K)
    {etK B : ℝ} (lqa : 0 < etK)
    (jg : ∀ k, etK ≤ (N k).scale ^ 2 ∧ (N k).scale ^ 2 ≤ B)
    (q : ι → M) (L : ι → Set (Qa ℝ (Fin 3)))
    (hL : ∀ i, Qt (L i))
    (htarget : ∀ i, L i ⊆ (extChartAt (𝓡 3) (q i)).target)
    (hcover : K ⊆ ⋃ i, (extChartAt (𝓡 3) (q i)).symm '' L i)
    (m : ℕ) (hm : m + 1 ≤ ⌊epsilon⁻¹⌋₊)
    (qO : ∀ i r, r ≤ m + 1 → Qw
      (fun k => iteratedFDeriv ℝ r
        ((h k).c7 (e k ∘ (extChartAt (𝓡 3) (q i)).symm)))
      (iteratedFDeriv ℝ r (g.c7 (extChartAt (𝓡 3) (q i)).symm))
      atTop (L i)) :
    ∀ rho : ℝ, 0 < rho → ∃ K0 : ℕ, ∀ k ≥ K0, ∀ z : e8,
      z.2 ∈ Ioo (-eta⁻¹) eta⁻¹ → ∀ r ≤ m,
        ‖iteratedFDeriv ℝ r (fun x =>
          g.c7 (cIo (e k) (N k) z.1 z.2) x -
          (h k).c7 (aqY (N k) z.1 z.2) x) 0‖ ≤ rho := by
  classical
  have hcap (k : ℕ) : (N k).carrier ⊆ (e k).target := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := w7 k hx
    exact (e k).map_source (by rw [hsource]; exact hKU hy)
  have hinv (k : ℕ) {x : X k} (hx : x ∈ (N k).carrier) : (e k).symm x ∈ K := by
    obtain ⟨y, hy, rfl⟩ := w7 k hx
    have hxy : (e k).symm (e k y) = y :=
      (e k).left_inv (by rw [hsource]; exact hKU hy)
    exact hxy.symm ▸ hy
  obtain ⟨c, B0, hc, _, hbounds⟩ :=
    yS7 g h e q L hL htarget (m + 1) qO
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp hbounds
  let J := {z : ℕ × e8 × ι // K0 ≤ z.1 ∧
    z.2.1.2 ∈ Ioo (-eta⁻¹) eta⁻¹ ∧
    (e z.1).symm ((N z.1).cO z.2.1) ∈
      (extChartAt (𝓡 3) (q z.2.2)).symm '' L z.2.2}
  let y := fun i : J => bTe (e i.1.1) (N i.1.1)
    i.1.2.1.1 i.1.2.1.2 (q i.1.2.2) 0
  have hy (i : J) : y i ∈ L i.1.2.2 := by
    change (extChartAt (𝓡 3) (q i.1.2.2))
      ((e i.1.1).symm (aqY (N i.1.1) i.1.2.1.1 i.1.2.1.2 0)) ∈ _
    rw [dRy]
    obtain ⟨z, hz, heq⟩ := i.2.2.2
    rw [← heq, (extChartAt (𝓡 3) (q i.1.2.2)).right_inv (htarget _ hz)]
    exact hz
  have hp (i : J) : (e i.1.1).symm ((N i.1.1).cO i.1.2.1) ∈
      (extChartAt (𝓡 3) (q i.1.2.2)).source := by
    obtain ⟨z, hz, heq⟩ := i.2.2.2
    rw [← heq]
    exact (extChartAt (𝓡 3) (q i.1.2.2)).map_target (htarget _ hz)
  have hs (i : J) : i.1.2.1.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ :=
    cIp hepsilon byr i.2.2.1
  have hsN (i : J) : i.1.2.1.2 ∈
      Ioo (-(N i.1.1).epsilon⁻¹) (N i.1.1).epsilon⁻¹ := by
    simpa only [oQ] using hs i
  have hAj := yS8 (fun i : J => N i.1.1)
    hepsilon (by linarith) (fun i => oQ i.1.1) (fun i => (jg i.1.1).2)
    (fun i => i.1.2.1.1) (fun i => i.1.2.1.2) hs (m + 1) hm
  have hBj : akd (m + 1)
      (fun i : J => (h i.1.1).c7
        (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) y := by
    intro r hr
    exact ⟨B0, fun i => (hK0 i.1.1 i.2.1 i.1.2.2 (y i) (hy i)).2 r hr⟩
  have yS9 : 0 < etK * (1 - epsilon) := mul_pos lqa (by linarith)
  have hAe (i : J) (v : Qa ℝ (Fin 3)) :
      (etK * (1 - epsilon)) * ‖v‖ ^ 2 ≤
        (h i.1.1).c7
          (aqY (N i.1.1) i.1.2.1.1 i.1.2.1.2) 0 v v := by
    rw [jCB]
    change _ ≤ (N i.1.1).scale ^ 2 *
      bmL (N i.1.1) i.1.2.1.1 i.1.2.1.2 0 v v
    have nW := (jCC
      (N i.1.1) i.1.2.1.1 (hsN i) v).1
    rw [oQ] at nW
    calc
      _ = etK * ((1 - epsilon) * ‖v‖ ^ 2) := by ring
      _ ≤ (N i.1.1).scale ^ 2 * ((1 - epsilon) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (jg i.1.1).1
          (mul_nonneg (by linarith) (sq_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left nW (sq_nonneg _)
  have hmap := jCD
    (fun i : J => h i.1.1) (fun i => e i.1.1) (fun i => N i.1.1)
    (fun i => hcap i.1.1) (fun i => i.1.2.1.1) (fun i => i.1.2.1.2)
    (fun i => q i.1.2.2) hsN hp m hAj hBj yS9 hc hAe
    (fun i v => (hK0 i.1.1 i.2.1 i.1.2.2 (y i) (hy i)).1 v)
  have yJ : ∀ delta : ℝ, 0 < delta → ∃ K1 : ℕ, ∀ i : J, K1 ≤ i.1.1 →
      ∀ r ≤ m, ‖iteratedFDeriv ℝ r
          ((h i.1.1).c7
            (e i.1.1 ∘ (extChartAt (𝓡 3) (q i.1.2.2)).symm)) (y i) -
        iteratedFDeriv ℝ r
          (g.c7 (extChartAt (𝓡 3) (q i.1.2.2)).symm) (y i)‖ ≤ delta := by
    intro delta hdelta
    have hall := Filter.eventually_all.mpr (fun i : ι × Fin (m + 1) =>
      Metric.tendstoUniformlyOn_iff.mp (qO i.1 i.2 (by omega)) delta hdelta)
    obtain ⟨K1, hK1⟩ := eventually_atTop.mp hall
    refine ⟨K1, ?_⟩
    intro i hi r hr
    have hh := hK1 i.1.1 hi (i.1.2.2, ⟨r, Nat.lt_succ_of_le hr⟩) (y i) (hy i)
    exact le_of_lt (by simpa only [dist_eq_norm, norm_sub_rev] using hh)
  have hmap' : akd m
      (fun i : J => fderiv ℝ (bTe (e i.1.1) (N i.1.1)
        i.1.2.1.1 i.1.2.1.2 (q i.1.2.2))) (fun _ => 0) :=
    fun r hr => hmap r (hr.trans (Nat.le_succ m))
  have htail := loa g
    (fun i : J => h i.1.1) (fun i => e i.1.1) (fun i => N i.1.1)
    (fun i => hcap i.1.1) (fun i => i.1.2.1.1) (fun i => i.1.2.1.2)
    (fun i => q i.1.2.2) hsN hp m (fun i => i.1.1) hmap' yJ
  intro rho jD
  obtain ⟨K1, hK1⟩ := htail rho jD
  refine ⟨max K0 K1, ?_⟩
  intro k hk z hz r hr
  have hk0 : K0 ≤ k := (le_max_left _ _).trans hk
  have hzN : z.2 ∈ Ioo (-(N k).epsilon⁻¹) (N k).epsilon⁻¹ := by
    rw [oQ]
    exact cIp hepsilon byr hz
  have hzK := hinv k ((N k).btu z hzN)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hzK)
  let j : J := ⟨(k, z, i), hk0, hz, hi⟩
  exact hK1 j ((le_max_right _ _).trans hk) r hr
end PoincareMT.M30.j1i
end
section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace PoincareMT.nF
theorem u8T
    {n : ℕ} {M : ℕ → Type u} [∀ k, MetricSpace (M k)]
    [∀ k, MeasurableSpace (M k)] [∀ k, BorelSpace (M k)]
    [∀ k, SecondCountableTopology (M k)] [∀ k, PreconnectedSpace (M k)]
    [∀ k, Qc (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qf (𝓡 n) ∞ (M k)]
    (g : ∀ k, RiemannianMetric n (M k)) (D : ∀ k, aO (g k))
    (p : ∀ k, M k) (hn : 1 ≤ n)
    (hdist : ∀ k (x y : M k), edist x y = (g k).edist x y)
    {δ₀ r₀ κ V : ℝ} (hδ₀ : 0 < δ₀) (hr₀ : 0 < r₀) (hκ : 0 < κ) (hV : 0 ≤ V)
    (hbase : ∀ᶠ k in atTop, p k ∈ baB (g k) δ₀)
    (z9 : ∀ᶠ k in atTop, (g k).e6 univ ≤ ENNReal.ofReal V)
    (ark : ∀ᶠ k in atTop, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ q ∈ aYY (g k) (p k) r,
        (∀ x ∈ (g k).ball q r, |(D k).iQ x| ≤ r⁻¹ ^ 2) →
        ENNReal.ofReal (κ * r ^ n) ≤ (g k).e6 ((g k).ball q r))
    (kq : ∀ δ : ℝ, 0 < δ → ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) δ,
        (D k).aah l x ≤ C) :
    Nonempty (asG g p) := by
  classical
  let δ : ℕ → ℝ := fun j => (δ₀ / 4) * (1 / 2 : ℝ) ^ j
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have u8U (j : ℕ) : 4 * δ j ≤ δ₀ := by
    have hp : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := mul_le_mul_of_nonneg_left hp hδ₀.le
    dsimp [δ]
    nlinarith only [h]
  have hstep (j : ℕ) : 4 * δ (j + 1) ≤ 2 * δ j := by
    apply le_of_eq
    dsimp [δ]
    rw [pow_succ]
    ring
  have aV7 (ε : ℝ) (hε : 0 < ε) : ∃ j, 4 * δ j ≤ ε := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
    have ht : Tendsto (fun j => 4 * δ j) atTop (𝓝 (0 : ℝ)) := by
      simpa only [δ, mul_zero] using (hp.const_mul (δ₀ / 4)).const_mul 4
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨j, hj.le⟩
  have oPw : ∀ j l, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      ∀ x ∈ aYY (g k) (p k) (2 * δ j),
        (D k).aah l x ≤ C := by
    intro j l
    exact kq (2 * δ j) (mul_pos (by norm_num) (hδ j)) l
  choose K hK u8V using fun j => oPw j 0
  choose R ρ N hρ hρR _hRδ _hρr₀ llU using fun j =>
    u8W n hn (hK j) (hδ j) hr₀ hκ hV
  have hcovers : ∀ j, ∀ᶠ k in atTop,
      Nonempty (bS0 (g k) (p k) (δ j) (R j) (ρ j) (N j)) := by
    intro j
    filter_upwards [hbase, z9, ark, u8V j] with k hbk hvk hnk hck
    apply llU j (M k) (g k) (D k) (p k)
      (gxN (g k) (u8U j) hbk) ?_ hnk hvk
    intro x hx
    simpa only [(D k).aXU] using hck x hx
  exact u8H D hρ hρR hstep
    aV7 hdist oPw hcovers
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
namespace PoincareMT.nF
open iG RiemannianMetric
private abbrev E := Qa ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qf (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
private theorem oTg (N : d9 g)
    (cQ : N.epsilon ≤ (1 / 200 : ℝ)) (q : aZ) :
    Metric.closedBall (0 : E) 1 ⊆ bTg N q 0 := by
  have hinv := one_div_le_one_div_of_le N.epsilon_pos cQ
  norm_num only [one_div, inv_div, inv_one, div_one] at hinv
  exact loH N cQ
    (show (1 : ℝ) ≤ N.epsilon⁻¹ / 16 by linarith) q (by norm_num)
theorem vhw (N : d9 g)
    (cQ : N.epsilon ≤ (1 / 200 : ℝ)) (q : aZ) {x y : E}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    g.edist (aqY N q 0 x) (aqY N q 0 y) ≤
      ENNReal.ofReal (4 * N.scale) * edist x y := by
  let : Bundle.RiemannianBundle (Qd (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let c : ℝ≥0 := ⟨4 * N.scale, mul_nonneg (by norm_num) N.iO.le⟩
  have hdomain := oTg N cQ q
  have hsmooth (z : E) (hz : z ∈ Metric.closedBall (0 : E) 1) :
      Qn (𝓡 3) (𝓡 3) 1 (aqY N q 0) z :=
    ((dBS N q 0).contMDiffAt
      ((bTf N q 0).mem_nhds (hdomain hz))).of_le (by simp)
  have hbound (z : E) (hz : z ∈ Metric.closedBall (0 : E) 1) :
      ‖mfderiv (𝓡 3) (𝓡 3) (aqY N q 0) z‖ₑ ≤ c := by
    rw [← ofReal_norm, ENNReal.ofReal_le_coe]
    apply ContinuousLinearMap.opNorm_le_bound _ c.coe_nonneg
    intro v
    exact oTc N q 0 (hdomain hz) v
  have h := Poincare.dNp
    (convex_closedBall (0 : E) 1) hsmooth hbound hx hy
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h
theorem vhx
    [MeasurableSpace M] [BorelSpace M] [T3Space M]
    (N : d9 g) (cQ : N.epsilon ≤ (1 / 200 : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (aqC : δ ≤ N.scale / 8) :
    ENNReal.ofReal (dnP * δ ^ 3) ≤
      g.e6 (g.ball N.center δ) := by
  let q := (N.dD N.center).1
  let b := δ / (4 * N.scale)
  have hb : 0 < b := div_pos hδ (mul_pos (by norm_num) N.iO)
  have cY6 : b ≤ 1 / 32 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) N.iO)).mpr
    linarith
  have hunit : Metric.ball (0 : E) b ⊆ Metric.closedBall 0 1 := by
    intro x hx
    have hxnorm : ‖x‖ < b := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hdomain := oTg N cQ q
  have hUe : Metric.ball (0 : E) b ⊆ (dnO N q 0).source := by
    rw [gyq]
    exact hunit.trans hdomain
  have heq := g.cYg
    (dnO N q 0) (jCP N q 0)
    (loz N q 0) measurableSet_ball hUe
  change g.e6 (aqY N q 0 '' Metric.ball (0 : E) b) =
    ∫⁻ x in Metric.ball (0 : E) b,
      ENNReal.ofReal (g.zR (aqY N q 0) x) at heq
  have z9 : ENNReal.ofReal (N.scale ^ 3 / 48) * volume (Metric.ball (0 : E) b) ≤
      g.e6 (aqY N q 0 '' Metric.ball (0 : E) b) := by
    rw [heq, ← setLIntegral_const]
    apply setLIntegral_mono' measurableSet_ball
    intro x hx
    exact ENNReal.ofReal_le_ofReal (vht N q 0
      (hdomain (hunit hx))
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hunit hx))
  have aro : ENNReal.ofReal (N.scale ^ 3 / 48) * volume (Metric.ball (0 : E) b) =
      ENNReal.ofReal (dnP * δ ^ 3) := by
    rw [gqt 3 hb,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg N.iO.le 3) (by norm_num))]
    congr 1
    dsimp only [b, dnP]
    field_simp [N.iO.ne']
  rw [aro] at z9
  have hcenter : aqY N q 0 0 = N.center := by
    rw [dRy]
    have hc := N.abQ N.aay
    have hzero := (N.bqW hc).mp N.aay
    have hz : (q, (0 : ℝ)) = N.dD N.center := by
      apply Prod.ext
      · rfl
      · exact hzero.symm
    rw [hz]
    exact N.aif hc
  have w7 : aqY N q 0 '' Metric.ball (0 : E) b ⊆
      g.ball N.center δ := by
    rintro _ ⟨x, hx, rfl⟩
    have hxnorm : ‖x‖ < b := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hdist := vhw N cQ q
      (by simp : (0 : E) ∈ Metric.closedBall 0 1) (hunit hx)
    rw [hcenter] at hdist
    apply hdist.trans_lt
    rw [edist_eq_enorm_sub, zero_sub, enorm_neg, ← ofReal_norm,
      ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) N.iO.le)]
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mpr
    have h := (lt_div_iff₀ (mul_pos (by norm_num) N.iO)).mp hxnorm
    nlinarith only [h]
  exact z9.trans (measure_mono w7)
end PoincareMT.nF
end
