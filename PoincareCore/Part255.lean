/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Geometry.Euclidean.Angle.Oriented.Basic
import PoincareCore.Part252
import PoincareCore.Part253
import PoincareCore.Part254
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => NormedAddCommGroup
local notation:max "Qf" => ChartedSpace
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => IsManifold
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => ContDiffOn
local notation:max "Qk" => Continuous
local notation:max "Ql" => IsCompact
local notation:max "Qm" => MDifferentiableAt
local notation:max "Qn" => ConnectedSpace
local notation:max "Qo" => ContinuousOn
local notation:max "Qp" => MeasurableSpace
local notation:max "Qq" => TangentBundle
local notation:max "Qr" => AffineBasis
local notation:max "Qs" => Orientation
local notation:max "Qt" => BorelSpace
local notation:max "Qu" => ContMDiff
local notation:max "Qv" => Diffeomorph
local notation:max "Qw" => UniqueDiffOn
local notation:max "Qx" => HasDerivAt
local notation:max "Qy" => PartialDiffeomorph
local notation:max "Qz" => DifferentiableAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem h6Z
    (g : RiemannianMetric n M) (e : M → E) (he : Qu (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (acN : ∀ (f : aW → M), Qu (𝓡 2) (𝓡 n) 1 f → ∀ z i j,
      B (f z) (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
          xZ g f z i j)
    (q : M) (w : Qc (𝓡 n) q) :
    B q (mfderiv (𝓡 n) (𝓡 m) e q w) (mfderiv (𝓡 n) (𝓡 m) e q w) = g.inner q w w := by
  obtain ⟨f, hf, h0, hw⟩ := umN q w
  have auN : fderiv ℝ (e ∘ f) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      mfderiv (𝓡 n) (𝓡 m) e q w := by
    have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 n) (I'' := 𝓡 m)
      (f := f) (g := e) (0 : aW)
      (he.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)
    have h := congrArg (fun L => L (EuclideanSpace.basisFun (Fin 2) ℝ 0)) hcomp
    rw [mfderiv_eq_fderiv] at h
    change fderiv ℝ (e ∘ f) 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      mfderiv (𝓡 n) (𝓡 m) e (f 0)
        (mfderiv (𝓡 2) (𝓡 n) f 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)) at h
    erw [hw, h0] at h
    exact h
  have h := acN f hf 0 0 0
  erw [auN, h0] at h
  change B q _ _ = g.inner (f 0)
    (mfderiv (𝓡 2) (𝓡 n) f 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0))
    (mfderiv (𝓡 2) (𝓡 n) f 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)) at h
  erw [hw, h0] at h
  exact h
theorem ovJ [CompactSpace M]
    (g : RiemannianMetric n M) (e : M → E) (he : Qu (𝓡 n) (𝓡 m) 1 e)
    (B : M → E →L[ℝ] E →L[ℝ] ℝ)
    (acN : ∀ (f : aW → M), Qu (𝓡 2) (𝓡 n) 1 f → ∀ z i j,
      B (f z) (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (fderiv ℝ (e ∘ f) z (EuclideanSpace.basisFun (Fin 2) ℝ j)) =
          xZ g f z i j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : M) (v : E), v ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) →
      ‖v‖ ^ 2 ≤ C * B q v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨D, hD, hbound⟩ := q6.jiq g e he
  refine ⟨D ^ 2, sq_nonneg D, ?_⟩
  rintro q v ⟨w, rfl⟩
  have hnorm : ‖(show E from mfderiv (𝓡 n) (𝓡 m) e q w)‖ ≤ D * ‖w‖ := by
    rw [← norm_tangentSpace_vectorSpace (x := e q)]
    exact ((mfderiv (𝓡 n) (𝓡 m) e q).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hbound q) (norm_nonneg w))
  have dz0 : ‖w‖ ^ 2 = g.inner q w w := (real_inner_self_eq_norm_sq w).symm
  have hdiag := h6Z g e he B acN q w
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hD (norm_nonneg w))).mpr hnorm
  simpa only [mul_pow, dz0, hdiag] using hs
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qp M] [Qt M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M] {K : oz n M}
theorem p43 (S : afq K)
    (P : agf K) {σ : ℕ → ℕ}
    (kH : ∀ j, S.blv P j ''
      closure ((S.ar9 P 0).apv.exhaustion j) ⊆
        (S.ar9 P j).apv.exhaustion (σ j)) :
    ∀ x : (S.ar9 P 0).apv.f9.carrier,
      ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ᶠ j in atTop,
        Qd (𝓡 n) (𝓡 n) ∞ (S.dF4 P j (σ j)) V := by
  intro x
  obtain ⟨s, hs⟩ := (S.ar9 P 0).apv.aoZ
    (isCompact_singleton (x := x))
  refine ⟨(S.ar9 P 0).apv.exhaustion s,
    (S.ar9 P 0).apv.ae9 s, hs (mem_singleton x), ?_⟩
  filter_upwards [eventually_ge_atTop s] with j hj y hy
  exact (S.mdc P j (σ j)
    (kH j (mem_image_of_mem _ (subset_closure
      ((S.ar9 P 0).apv.auQ hj hy))))).contMDiffWithinAt
theorem yDo (S : afq K)
    (P : agf K) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ j, S.blv P j ''
        closure ((S.ar9 P 0).apv.exhaustion j) ⊆
          (S.ar9 P j).apv.exhaustion (σ j)) ∧
      ∀ q : (S.ar9 P 0).apv.f9.carrier, ∀ r : ℕ,
      ∀ A : Set (ℝ × Qa ℝ (Fin n)), Ql A →
      A ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) q).target →
        TendstoUniformlyOn
          (fun j => iteratedFDeriv ℝ r (S.eyG P q j (σ j)))
          (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
            ((S.drq P).metric z.1).c7
              (extChartAt (𝓡 n) q).symm z.2)) atTop A := by
  let T := (S.ar9 P 0).apv.f9.yDp
  obtain ⟨σ, hσ, kH, clt⟩ := S.yDq P T
  refine ⟨σ, hσ, kH, fun q r A hA hAU => ?_⟩
  have aOl (i r : ℕ) (A : Set (ℝ × Qa ℝ (Fin n)))
      (hA : Ql A) (hAU : A ⊆ Iio 1 ×ˢ (extChartAt (𝓡 n) (T.center i)).target) :
      TendstoUniformlyOn
        (fun j => iteratedFDeriv ℝ r (S.eyG P (T.center i) j (σ j)))
        (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.drq P).metric z.1).c7
            (extChartAt (𝓡 n) (T.center i)).symm z.2)) atTop A := by
    obtain ⟨m, hm⟩ := T.cofinal i A hA hAU
    exact (clt i m r).mono hm
  exact RiemannianMetric.yDr T.center T.covers
    isOpen_Iio
    (fun j => (S.yDs
      ((S.ar9 P j).apv.subsequence (σ j))).smooth)
    (S.drq P).smooth
    (S.p43 P kH) aOl
    (isOpen_extChartAt_target (I := 𝓡 n) q) (contMDiffOn_extChartAt_symm (n := ∞) q) r hA hAU
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qp M] [Qt M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
  {K : oz n M} {S : afq K}
theorem mc1
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hl : Qo l (univ ×ˢ Ioi (0 : ℝ)))
    (hlim : TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
      l atTop (univ ×ˢ Ioi (0 : ℝ))) :
    ∃ V : ℝ, 0 ≤ V ∧ V < bFY n ∧ ∀ τ : ℝ, 0 < τ →
      Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
        (m7 (G.limit.flow.metric (-τ))) ∧
      (∫ x, τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))
        ∂m7 (G.limit.flow.metric (-τ))) = V := by
  obtain ⟨V, hV0, hVE, al5⟩ := G.yBY P hlim
  refine ⟨V, hV0, hVE, fun τ hτ => ?_⟩
  have sO : Qk (fun x => l (x, τ)) :=
    hl.comp_continuous (continuous_id.prodMk continuous_const) (fun x => ⟨mem_univ x, hτ⟩)
  have hc : Qk (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ))) :=
    continuous_const.mul sO.neg.rexp
  have hnonneg (x : G.limit.carrier.carrier) :
      0 ≤ τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)) :=
    mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_nonneg _)
  have hi : Integrable (fun x => τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
      (m7 (G.limit.flow.metric (-τ))) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnonneg), al5 τ hτ]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  have h := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnonneg)
  rw [al5 τ hτ] at h
  have hh := congrArg ENNReal.toReal h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hnonneg),
    ENNReal.toReal_ofReal hV0] using hh
end PoincareMT.ahf
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
namespace aaE.aun
theorem yyW {M : Type*} [Qb M]
    {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (α β : ℝ → M)
    (hα : Qo α (Icc a c)) (hβ : Qo β (Icc c b))
    (hmatch : α c = β c) :
    ∃ γ : ℝ → M, Qk γ ∧ EqOn γ α (Icc a c) ∧ EqOn γ β (Icc c b) := by
  classical
  let left : ℝ → M := fun s => α (projIcc a c hac s)
  let right : ℝ → M := fun s => β (projIcc c b hcb s)
  have hl : Qk left :=
    (continuousOn_iff_continuous_domRestrict.mp hα).comp continuous_projIcc
  have hr : Qk right :=
    (continuousOn_iff_continuous_domRestrict.mp hβ).comp continuous_projIcc
  have hleft : EqOn left α (Icc a c) := by
    intro s hs
    dsimp only [left]
    rw [projIcc_of_mem _ hs]
  have hright : EqOn right β (Icc c b) := by
    intro s hs
    dsimp only [right]
    rw [projIcc_of_mem _ hs]
  let γ := (Iic c).piecewise left right
  refine ⟨γ, ?_, ?_, ?_⟩
  · apply Continuous.piecewise ?_ hl hr
    intro s hs
    have hs' : s = c := by simpa only [frontier_Iic, mem_singleton_iff] using hs
    subst s
    exact (hleft ⟨hac, le_rfl⟩).trans (hmatch.trans (hright ⟨le_rfl, hcb⟩).symm)
  · intro s hs
    exact (piecewise_eq_of_mem (Iic c) left right hs.2).trans (hleft hs)
  · intro s hs
    by_cases hsc : s ≤ c
    · have heq : s = c := le_antisymm hsc hs.1
      subst s
      exact (piecewise_eq_of_mem (Iic c) left right (show c ∈ Iic c by simp)).trans
        ((hleft ⟨hac, le_rfl⟩).trans hmatch)
    · exact (piecewise_eq_of_notMem (Iic c) left right hsc).trans (hright hs)
private theorem yyX {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : ∀ s ∈ Icc a b, f s ≤ C) :
    (∫ s in a..b, f s) ≤ (b - a) * C := by
  by_cases hi : IntervalIntegrable f volume a b
  · have h := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const hf
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (sub_nonneg.mpr hab) hC
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J}
theorem yyY
    (q : ℝ → M) {W : Set ℝ} (hW : IsOpen W) (hIW : Icc (1 : ℝ) 2 ⊆ W)
    (hq : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ q W)
    (hscalar : ∀ s ∈ Icc (1 : ℝ) 2, (F.connection (0 - s)).aF (q s) ≤ 2)
    (oM : ∀ s ∈ Icc (1 : ℝ) 2,
      (F.metric (0 - s)).inner (q s) (jV q s) (jV q s) ≤ Real.exp 4) :
    (∫ s in 1..Real.sqrt 2, axb F 0 (fun r => q (r ^ 2)) s) ≤
      8 + 4 * Real.exp 4 := by
  have yT : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hbound : ∀ s ∈ Icc 1 (Real.sqrt 2),
      axb F 0 (fun r => q (r ^ 2)) s ≤ 8 + 4 * Real.exp 4 := by
    intro s hs
    have hs2 : s ^ 2 ∈ Icc (1 : ℝ) 2 := by
      constructor
      · nlinarith [hs.1]
      · exact (Real.le_sqrt (by linarith [hs.1]) (by norm_num)).mp hs.2
    have abx := edJ
      (((hq _ (hIW hs2)).contMDiffAt (hW.mem_nhds (hIW hs2))).mdifferentiableAt (by simp))
    unfold axb
    rw [abx]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hR := hscalar _ hs2
    have hv := oM _ hs2
    have aQh := mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * s ^ 2)
    have aOh := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2 * s ^ 2)
    have hexp := Real.exp_pos (4 : ℝ)
    nlinarith [hs2.2]
  have h := yyX yT (by positivity) _ hbound
  have hlen : Real.sqrt 2 - 1 ≤ 1 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  exact h.trans (by nlinarith [Real.exp_pos (4 : ℝ)])
end aaE.aun
namespace an6
open aaE aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [T3Space M] [Qn M] {J : Set ℝ} {F : bY n M J}
  {iE : ℝ}
theorem yyP
    (L : an6 F 0 iE) (hmax : 2 ≤ iE)
    (hzero : 0 ∈ J) (wL : ∀ s ∈ Icc (0 : ℝ) 2, 0 - s ∈ J)
    (yyZ : Qo (fun z : ℝ × M =>
      (F.connection z.1).aF z.2) (J ×ˢ univ))
    (p z y : M) (aqD : aat F 0 p z 1 ≤ 3)
    (q : ℝ → M) {W : Set ℝ} (hW : IsOpen W) (hIW : Icc (1 : ℝ) 2 ⊆ W)
    (hq : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ q W)
    (ewG : q 1 = z) (mb6 : q 2 = y)
    (hscalar : ∀ s ∈ Icc (1 : ℝ) 2, (F.connection (0 - s)).aF (q s) ≤ 2)
    (oM : ∀ s ∈ Icc (1 : ℝ) 2,
      (F.metric (0 - s)).inner (q s) (jV q s) (jV q s) ≤ Real.exp 4) :
    aat F 0 p y 2 ≤ dFT := by
  let : MetricSpace M := byY (F.metric 0)
  have yT : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨path, hp0, hp1, hpmin, hvalue⟩ :=
    L.c0N 1 (by norm_num) (by linarith) p z
  have atM := L.d7X 0 1 (by norm_num) (by norm_num) (by linarith) path hpmin
  obtain ⟨S⟩ := L.fNH 0 1 (by norm_num) (by norm_num) (by linarith) path atM
  have hIS : Icc (0 : ℝ) 1 ⊆ S.path.domain := by
    simpa only [abF, Real.sqrt_zero, Real.sqrt_one] using S.path.adn
  have hS (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : S.path.curve s = path.curve (s ^ 2) :=
    S.path.agrees s (by simpa only [abF, Real.sqrt_zero, Real.sqrt_one] using hs)
  have yy0 (s : ℝ) (hs : s ∈ Icc 1 (Real.sqrt 2)) : s ^ 2 ∈ Icc (1 : ℝ) 2 := by
    constructor
    · nlinarith [hs.1]
    · exact (Real.le_sqrt (by linarith [hs.1]) (by norm_num)).mp hs.2
  let β : ℝ → M := fun s => q (s ^ 2)
  let V : Set ℝ := (fun s : ℝ => s ^ 2) ⁻¹' W
  have hV : IsOpen V := hW.preimage (continuous_id.pow 2)
  have hIV : Icc 1 (Real.sqrt 2) ⊆ V := fun s hs => hIW (yy0 s hs)
  have hβ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β V :=
    hq.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn) (fun _ hs => hs)
  have hmatch : S.path.curve 1 = β 1 := by
    have hs := hS 1 (by norm_num)
    simp only [one_pow] at hs
    simpa only [β, one_pow, ewG] using hs.trans hp1
  obtain ⟨γ, hγ, hleft, hright⟩ := yyW
    (by norm_num : (0 : ℝ) ≤ 1) yT S.path.curve β
    (S.path.smooth.continuousOn.mono hIS) (hβ.continuousOn.mono hIV) hmatch
  have hγ0 : γ 0 = p := by
    rw [hleft (by norm_num), hS 0 (by norm_num)]
    simpa only [zero_pow (by norm_num : 2 ≠ 0)] using hp0
  have cX7 : γ (Real.sqrt 2) = y := by
    rw [hright ⟨yT, le_rfl⟩]
    change q ((Real.sqrt 2) ^ 2) = y
    simpa only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] using mb6
  have aoS : Qo (fun a : ℝ × M =>
      2 * a.1 ^ 2 * (F.connection (0 - a.1 ^ 2)).aF a.2)
      (Icc 0 (Real.sqrt 2) ×ˢ univ) := by
    apply (continuousOn_const.mul (continuousOn_fst.pow 2)).mul
    apply yyZ.comp
      ((continuousOn_const.sub (continuousOn_fst.pow 2)).prodMk continuousOn_snd)
    intro a ha
    exact ⟨wL _ ⟨sq_nonneg _,
      (Real.le_sqrt ha.1.1 (by norm_num)).mp ha.1.2⟩, mem_univ _⟩
  have hbound := yyT L (by norm_num) hmax
    ⟨by norm_num, yT⟩ hzero wL aoS γ S.path.curve β hγ
    S.path.acq hV hIS hIV S.path.smooth hβ hleft hright
  rw [hγ0, cX7] at hbound
  have afT : (∫ s in 0..1, axb F 0 S.path.curve s) =
      ag4 F 0 0 1 path.curve := by
    calc
      _ = ∫ s in 0..1, axb F 0 (fun r => path.curve (r ^ 2)) s := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)
        intro s hs
        apply gKV
        exact eventually_of_mem (isOpen_Ioo.mem_nhds hs)
          (fun r hr => hS r (Ioo_subset_Icc_self hr))
      _ = _ := by simpa only [chR, Real.sqrt_one] using (fpj path).2
  rw [afT] at hbound
  have afnC : ag4 F 0 0 1 path.curve ≤ 6 := by
    rw [Real.sqrt_one] at hvalue
    norm_num at hvalue
    linarith
  have htail := yyY q hW hIW hq hscalar oM
  have ajC : 2 * Real.sqrt 2 * aat F 0 p y 2 ≤ 14 + 4 * Real.exp 4 := by
    change (∫ s in 1..Real.sqrt 2, axb F 0 β s) ≤ _ at htail
    linarith
  have hconst : 14 + 4 * Real.exp 4 ≤ 2 * dFT := by
    unfold dFT
    nlinarith [Real.exp_pos (4 : ℝ)]
  have jg : 2 * dFT ≤
      (2 * Real.sqrt 2) * dFT :=
    mul_le_mul_of_nonneg_right (by nlinarith) p22.le
  exact (mul_le_mul_iff_right₀ (show 0 < 2 * Real.sqrt 2 by positivity)).mp
    (ajC.trans (hconst.trans jg))
end an6
end PoincareMT
end
section
noncomputable section
open Set Metric
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M] [Qn M]
  [Qf (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
  {C : Type*} [Qb C] [CompactSpace C] [Nonempty C]
theorem o9T
    (e : (C × ℝ) ≃ₜ M) (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g) :
    ¬ D.bR0 := by
  let : Nonempty M := ⟨e (Classical.choice inferInstance, 0)⟩
  let : NoncompactSpace M := e.isClosedEmbedding.noncompactSpace
  intro hpos
  obtain ⟨P⟩ := g.jf9
    D hcomplete hpos
  exact Poincare.Topology.waC
    ⟨e.trans P.euclidean.symm.toHomeomorph⟩
theorem waD
    (e : (C × ℝ) ≃ₜ M) (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW) :
    ∃ (x : M) (v w : Qc (𝓡 3) x),
      g.inner x v v = 1 ∧ g.inner x w w = 1 ∧ g.inner x v w = 0 ∧
        D.jW x v w v w = 0 := by
  have hpos := g.o9T
    e D hcomplete
  dsimp only [aO.bR0] at hpos
  push Not at hpos
  obtain ⟨x, v, w, hv, hw, hvw, atw⟩ := hpos
  refine ⟨x, v, w, hv, hw, hvw, le_antisymm ?_ (hsec x v w)⟩
  simpa only [aO.oH, hv, hw, hvw, one_mul,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, div_one] using atw
theorem waE
    {N : Type*} [Qb N]
    [Qf (Qa ℝ (Fin 3)) N] [Qh (𝓡 3) ∞ N]
    (e : (C × ℝ) ≃ₜ M) (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g) (h : RiemannianMetric 3 N)
    (D' : aO h) {p : M → N} (hp : Qu (𝓡 3) (𝓡 3) ∞ p)
    (hinner : ∀ (x : M) (v w : Qc (𝓡 3) x),
      g.inner x v w = h.inner (p x) (mfderiv (𝓡 3) (𝓡 3) p x v)
        (mfderiv (𝓡 3) (𝓡 3) p x w))
    (hsec : D'.ahW) :
    ∃ (x : N) (v w : Qc (𝓡 3) x),
      h.inner x v v = 1 ∧ h.inner x w w = 1 ∧ h.inner x v w = 0 ∧
        D'.jW x v w v w = 0 := by
  have kq := fun (x : M) (u v w z : Qc (𝓡 3) x) =>
    D.bdj D' isOpen_univ hp.contMDiffOn
      (fun y _ => hinner y) (mem_univ x) u v w z
  have hsec' : D.ahW := by
    intro x v w
    rw [kq x v w v w]
    exact hsec (p x) _ _
  obtain ⟨x, v, w, hv, hw, hvw, hzero⟩ :=
    g.waD e D hcomplete hsec'
  refine ⟨p x, mfderiv (𝓡 3) (𝓡 3) p x v, mfderiv (𝓡 3) (𝓡 3) p x w,
    ?_, ?_, ?_, ?_⟩
  · exact (hinner x v v).symm.trans hv
  · exact (hinner x w w).symm.trans hw
  · exact (hinner x v w).symm.trans hvw
  · exact (kq x v w v w).symm.trans hzero
end PoincareMT.RiemannianMetric
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qp M] [Qt M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qn M]
theorem aFB.wb2
    (K : oz 3 M) {t epsilon C : ℝ} (ht : t ≤ 0)
    (A : aKh (K.flow.metric t))
    (hcap : A.cap.epsilon = epsilon) (ajU : A.iG.epsilon = epsilon)
    (hconstant : A.cap.aan ≤ C) (oL : A.carrier = univ)
    (hdisjoint : Disjoint A.cap.vQ A.iG.carrier)
    (awx : ∀ x : M, x ∉ A.cap.core →
      ∃ N : amh K t epsilon, N.center = x) :
    ∃ T : do6 K t epsilon C,
      T.cap.cap.core = A.cap.core ∧
        ∀ x : M, x ∈ T.cap.cap.core ∨
          ∃ N : amh K t epsilon, N.center = x := by
  classical
  let T := jJT K ht A hcap ajU hconstant
    (fun x hx => awx x (fun lP =>
      disjoint_left.mp hdisjoint (A.cap.aUF lP) hx)) oL
  refine ⟨T, rfl, ?_⟩
  intro x
  by_cases hx : x ∈ A.cap.core
  · exact Or.inl hx
  · exact Or.inr (awx x hx)
theorem v7E
    (K : oz 3 M)
    (amp : ¬ Ql (univ : Set M))
    (mo : bTx K 0)
    {epsilon C : ℝ} (A : aKh (K.flow.metric 0))
    (hcap : A.cap.epsilon = epsilon) (ajU : A.iG.epsilon = epsilon)
    (hconstant : A.cap.aan ≤ C) (oL : A.carrier = univ)
    (hdisjoint : Disjoint A.cap.vQ A.iG.carrier)
    (awx : ∀ x : M, x ∉ A.cap.core →
      ∃ N : amh K 0 epsilon, N.center = x) :
    cbz K epsilon C := by
  let : NoncompactSpace M := ⟨amp⟩
  obtain ⟨S⟩ := RiemannianMetric.jf9
    (K.flow.metric 0) (K.flow.connection 0) (K.complete 0 le_rfl) mo
  obtain ⟨T, _, aR7⟩ := aFB.wb2
    K le_rfl A hcap ajU hconstant oL hdisjoint awx
  exact .gCu T mo S.euclidean aR7
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem jo5 {g : RiemannianMetric n M}
    (D : aO g) {gamma : ℝ → M}
    {Y Z : (r : ℝ) → Qc (𝓡 n) (gamma r)} {x : ℝ}
    (hY : Qm 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun r => (⟨gamma r, Y r⟩ : Qq (𝓡 n) M)) x)
    (hZ : Qm 𝓘(ℝ, ℝ) (𝓡 n).tangent
      (fun r => (⟨gamma r, Z r⟩ : Qq (𝓡 n) M)) x) :
    adf D gamma (fun r => Y r + Z r) x =
      adf D gamma Y x +
        adf D gamma Z x := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) (gamma x)
  let y : ℝ → Qa ℝ (Fin n) := fun r => (e ⟨gamma r, Y r⟩).2
  let z : ℝ → Qa ℝ (Fin n) := fun r => (e ⟨gamma r, Z r⟩).2
  rw [mdifferentiableAt_totalSpace] at hY hZ
  have hy : Qz ℝ y x := hY.2.differentiableAt
  have hz : Qz ℝ z x := hZ.2.differentiableAt
  have iJ : ∀ᶠ r in 𝓝 x, gamma r ∈ e.baseSet :=
    hY.1.continuousAt (e.open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (gamma x)))
  have heq : (fun r => (e ⟨gamma r, Y r + Z r⟩).2) =ᶠ[𝓝 x] (fun r => y r + z r) := by
    filter_upwards [iJ] with r hr
    change (e ⟨gamma r, Y r + Z r⟩).2 = (e ⟨gamma r, Y r⟩).2 + (e ⟨gamma r, Z r⟩).2
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hr,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_add]
  let A := PoincareMT.aaE.Variation.Geometry.bsW D (gamma x)
    (jV gamma x)
  change e.symmL ℝ (gamma x) (deriv (fun r => (e ⟨gamma r, Y r + Z r⟩).2) x) +
      A (Y x + Z x) =
    (e.symmL ℝ (gamma x) (deriv y x) + A (Y x)) +
      (e.symmL ℝ (gamma x) (deriv z x) + A (Z x))
  rw [heq.deriv_eq, deriv_fun_add hy hz, map_add, map_add]
  abel
theorem ojK [T2Space M]
    (F : bY n M J) (c : ℝ → ℝ → M)
    (Y : (z : ℝ × ℝ) → Qc (𝓡 n) (c z.1 z.2))
    {Omega : Set (ℝ × ℝ)} (aoV : IsOpen Omega)
    (aLS : ∀ z ∈ Omega, z.2 ∈ interior J)
    (hc : Qd 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞
      (fun z : ℝ × ℝ => c z.1 z.2) Omega)
    (hY : Qd 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, Y z⟩ : Qq (𝓡 n) M)) Omega) :
    Qd 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ => (⟨c z.1 z.2,
        adf (F.connection z.2) (fun s => c s z.2)
          (fun s => Y (s, z.2)) z.1⟩ : Qq (𝓡 n) M)) Omega := by
  intro z0 hz0
  let E := Qa ℝ (Fin n)
  let : Qe (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : Qe (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qi ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let p := c z0.1 z0.2
  let e := chartAt E p
  let U := Omega ∩ (fun z : ℝ × ℝ => c z.1 z.2) ⁻¹' e.source
  have hU : IsOpen U := hc.continuousOn.isOpen_inter_preimage aoV e.open_source
  have hbase : p ∈ e.source := mem_chart_source E p
  have hzU : z0 ∈ U := ⟨hz0, hbase⟩
  have he : Qd (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  let q : ℝ × ℝ → E := fun z => e (c z.1 z.2)
  let W : ℝ × ℝ → E := fun z => mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2) (Y z)
  let Gamma : ℝ × E → E →L[ℝ] E →L[ℝ] E :=
    fun z => aaH.axl (F.connection z.1) e z.2
  let V : ℝ × ℝ → E := fun z => aaE.Variation.Geometry.aue W z +
    Gamma (z.2, q z) (aaE.Variation.Geometry.aue q z) (W z)
  let A := fun z : ℝ × ℝ => adf (F.connection z.2)
    (fun s => c s z.2) (fun s => Y (s, z.2)) z.1
  have hq : Qj ℝ ∞ q U :=
    (he.comp (hc.mono inter_subset_left) (fun z hz => hz.2)).contDiffOn
  have hW : Qj ℝ ∞ W U := by
    have h := (PoincareMT.aaE.Variation.Geometry.cP9 p).comp
      (hY.mono inter_subset_left) (fun z hz => hz.2)
    exact h.contDiffOn.snd
  have ahj : Qj ℝ ∞ Gamma (J ×ˢ e.target) := h6v F p
  have hcoeff : Qj ℝ ∞ (fun z : ℝ × ℝ => Gamma (z.2, q z)) U :=
    ahj.comp (contDiffOn_snd.prodMk hq)
      (fun z hz => ⟨interior_subset (aLS z hz.1), e.map_source hz.2⟩)
  have hV : Qj ℝ ∞ V U :=
    (aaE.Variation.Geometry.b48 hU W hW).add
      ((hcoeff.clm_apply (aaE.Variation.Geometry.b48 hU q hq)).clm_apply hW)
  have aae (z : ℝ × ℝ) (hz : z ∈ U) :
      mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2) (A z) = V z := by
    have sO : Qm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
        (fun s : ℝ => (s, z.2)) z.1 :=
      (differentiableAt_id.prodMk (differentiableAt_const z.2)).mdifferentiableAt
    have aak : Qm 𝓘(ℝ, ℝ) (𝓡 n) (fun s => c s z.2) z.1 := by
      simpa only [Function.comp_def] using
        ((hc.contMDiffAt (aoV.mem_nhds hz.1)).mdifferentiableAt (by simp)).comp z.1 sO
    let B := (fun s : ℝ => (s, z.2)) ⁻¹' U
    have hB : IsOpen B := hU.preimage (continuous_id.prodMk continuous_const)
    have hcongr := bsN (F.connection z.2) (γ := fun s => c s z.2)
      (Y := fun s => Y (s, z.2))
      (Z := fun s => PoincareMT.aaE.Variation.Geometry.aaf p (W (s, z.2)) (c s z.2))
      (x := z.1) (by
        filter_upwards [hB.mem_nhds hz] with s hs
        exact (PoincareMT.aaE.Variation.Geometry.bms p _ _ hs.2).symm)
    change mfderiv (𝓡 n) (𝓡 n) e (c z.1 z.2)
      (adf (F.connection z.2) (fun s => c s z.2)
        (fun s => Y (s, z.2)) z.1) = _
    rw [hcongr, fIH (F.connection z.2) p
      (gamma := fun s => c s z.2) (x := z.1) aak hz.2 hB hz
      (fun s => W (s, z.2))
      (hW.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs => hs))]
    rw [(aaE.Variation.Geometry.bkj W
      ((hW.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))).deriv]
    have aev := PoincareMT.xT.bOK p
      (fun s => c s z.2) z.1 (aaE.Variation.Geometry.aue q z) hz.2 aak
      (aaE.Variation.Geometry.bkj q
        ((hq.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)))
    rw [← aev]
    erw [aaH.cZC he hi hz.2]
    rfl
  have zW := (PoincareMT.aaE.Variation.Geometry.gsq p).comp
    (hq.prodMk hV).contMDiffOn (fun z hz => ⟨e.map_source hz.2, mem_univ _⟩)
  have adD : Qd 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z => (⟨c z.1 z.2, A z⟩ : Qq (𝓡 n) M)) U := by
    apply zW.congr
    intro z hz
    change (⟨c z.1 z.2, A z⟩ : TangentBundle (𝓡 n) M) =
      PoincareMT.aaE.Variation.Geometry.dO8 p (q z, V z)
    rw [← aae z hz]
    exact (PoincareMT.aaE.Variation.Geometry.eLQ p
      (⟨c z.1 z.2, A z⟩ : Qq (𝓡 n) M) hz.2).symm
  exact (adD.contMDiffAt (hU.mem_nhds hzU)).contMDiffWithinAt
end PoincareMT.oY
end
end
section
set_option autoImplicit true
namespace PoincareMT.M08
export PoincareMT.acL
  (ijb gAe o04 lwC ac9 a5H lwB btE fQk gAg iiT ay9 fQn cRW jFG iiS jFu lv6 aQC fQu fQt dbN oX dow jFf fQh jFe aGl dbL aPc dbM fQs eQV aVN doz jFt fQq aEa fQf d88 jFH lvp aSd eQW cgI jFx gAf lvc jFT eQU d3Z erq bcu a71 be2 iiR aue b48 apJ b5a bkj bCn gqW dSe jFK lvP lvY lvX eue lwa jFg ii2 fic gzP lvG dzE czC dzp bPA bdT gAr lwb cyC jFh lvR fim eug iiI jEO dkt scalarCurvature_abs_le_tensorNorm lvm aAB fip auF btF c1s dSc dCt iiY aYK dOY a2O b0C gAi eNe gzX jFU)
end PoincareMT.M08
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem k6M [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) (circumference : ℝ)
    (hp : 0 < circumference) : Nonempty (ac5 F circumference) := by
  classical
  obtain ⟨C⟩ := yK6 hp
  obtain ⟨P⟩ := yK7 (n := n) (M := M) C
  let := P.chartedSpace
  choose G hG using fun t : ℝ => yK8 (F.metric t) C P
  let D : (t : ℝ) → aO (G t) :=
    fun t => Classical.choice (c7v (G t))
  let H : bY (n + 1) P.Point (Set.Icc a b) := {
    metric := G
    connection := D
    interval := F.interval
    nontrivial := F.nontrivial
    smooth := yK9 F C P G hG
    equation := by
      intro t ht q V W
      have h := (F.equation t ht q.1 (P.split q V).1 (P.split q W).1).add_const
        (C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
      have hr := ep1 (F.metric t) (F.connection t) C P (G t) (D t) (hG t)
        q V W
      simpa only [hG, hr] using h
  }
  exact ⟨⟨C, P, H, hG⟩⟩
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem yLa
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qc (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (q : P.Point) (A V W : Qc (𝓡 (n + 1)) q) :
    DG.j7 DG.v9 q ![A, V, W] =
      D.j7 D.v9 q.1
        ![(P.split q A).1, (P.split q V).1, (P.split q W).1] := by
  let := P.chartedSpace
  let E := Qa ℝ (Fin n)
  let p := q.1
  let X := fun u : E => PoincareMT.aaE.Variation.Geometry.aaf p u
  let B := fun (u : E) (r : ℝ) => P.aHO p u r
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have hfst : Qu (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hopen : IsOpen {y : P.Point | y.1 ∈ (chartAt E p).source} :=
    (chartAt E p).open_source.preimage hfst.continuous
  have hX (u : E) : Qd (𝓡 n) (𝓡 n).tangent ∞ (T% (X u))
      (chartAt E p).source := PoincareMT.aaE.Variation.Geometry.biP p u
  have hB (u : E) (r : ℝ) : Qd (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
      (T% (B u r)) {y : P.Point | y.1 ∈ (chartAt E p).source} :=
    P.c9p p u r
  have hconn (u v : E) (r s : ℝ) :
      P.split q (DG.connection (B v s) q (B u r q)) =
        (D.connection (X v) p (X u p), 0) :=
    fHI g D C P G DG hG p u v r s q hp
  have hd (u v w : E) (r s l : ℝ) :
      mvfderiv (𝓡 (n + 1)) (fun y => DG.e4 y (B v s y) (B w l y)) q (B u r q) =
        mvfderiv (𝓡 n) (fun x => D.e4 x (X v x) (X w x)) p (X u p) := by
    let f : M → ℝ := fun x => D.e4 x (X v x) (X w x)
    have hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) f p :=
      ((aaH.iby D (chartAt E p).open_source (hX v) (hX w)).contMDiffAt
        ((chartAt E p).open_source.mem_nhds hp)).mdifferentiableAt (by simp)
    have heq : (fun y => DG.e4 y (B v s y) (B w l y)) =
        f ∘ (Prod.fst : P.Point → M) := by
      funext y
      rw [ep1 g D C P G DG hG]
      dsimp only [B]
      rw [P.bor, P.bor]
      rfl
    rw [heq]
    have hc := mvfderiv_comp_apply (f := (Prod.fst : P.Point → M)) (g := f) q hf
      (hfst.mdifferentiableAt (by simp)) (B u r q)
    rw [hc, ← P.bmo]
    change mvfderiv (𝓡 n) f p (P.split q (P.aHO p u r q)).1 = _
    rw [P.bor]
  have oA (u v w : E) (r s l : ℝ) :
      DG.j7 DG.v9 q ![B u r q, B v s q, B w l q] =
        D.j7 D.v9 p ![X u p, X v p, X w p] := by
    have h := aaH.bWh DG
      (aaH.isSmoothCovariantTensor_ricciEvaluation DG) hopen
      (X := ![B u r, B v s, B w l])
      (by
        intro i
        fin_cases i
        · exact hB u r
        · exact hB v s
        · exact hB w l) hp
    have hs := aaH.bWh D
      (aaH.isSmoothCovariantTensor_ricciEvaluation D) (chartAt E p).open_source
      (X := ![X u, X v, X w])
      (by
        intro i
        fin_cases i
        · exact hX u
        · exact hX v
        · exact hX w) hp
    simp only [aaH.aHm, Fin.sum_univ_succ] at h hs
    change mvfderiv (𝓡 (n + 1)) (fun y => DG.e4 y (B v s y) (B w l y)) q (B u r q) -
      (DG.e4 q (DG.connection (B v s) q (B u r q)) (B w l q) +
        (DG.e4 q (B v s q) (DG.connection (B w l) q (B u r q)) + 0)) =
          DG.j7 DG.v9 q ![B u r q, B v s q, B w l q] at h
    change mvfderiv (𝓡 n) (fun x => D.e4 x (X v x) (X w x)) p (X u p) -
      (D.e4 p (D.connection (X v) p (X u p)) (X w p) +
        (D.e4 p (X v p) (D.connection (X w) p (X u p)) + 0)) =
          D.j7 D.v9 p ![X u p, X v p, X w p] at hs
    rw [hd, ep1 g D C P G DG hG,
      ep1 g D C P G DG hG, hconn, hconn] at h
    dsimp only [B] at h
    rw [P.bor, P.bor] at h
    exact h.symm.trans hs
  obtain ⟨u, r, hA⟩ := P.dy7 p q hp A
  obtain ⟨v, s, hV⟩ := P.dy7 p q hp V
  obtain ⟨w, l, hW⟩ := P.dy7 p q hp W
  rw [← hA, ← hV, ← hW]
  rw [P.bor, P.bor, P.bor]
  exact oA u v w r s l
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1500000 in
theorem yYp {J : Set ℝ}
    [Qn M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (jo : kD.{u})
    (T iE c : ℝ) (hc : 0 < c) (hcm : c ^ 2 < iE)
    (ko : Icc (T - iE) T ⊆ J)
    (acn : azg F (Icc (T - iE) T)) :
    ∃ D : ℝ, 0 < D ∧ ∀ (a b : ℝ) (α : ℝ → M),
      0 ≤ a → a < c → c < b →
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α (Ioo a b) →
      (∀ r ∈ Ioo a b, T - r ^ 2 ∈ J) →
      ∀ E : agB (Ioo a b) α
          (acy (n := n) α (Ioo a b)),
      (∀ r ∈ Ioo a b, aTN F T α (Ioo a b) E r) →
      ∀ s ∈ Ioc a c, apu (F.metric T) α s ≤
        D * (fpV F T α (Ioo a b) c + 1) := by
  obtain ⟨K, hK, hRm⟩ := acn.2
  obtain ⟨B, hB, oR⟩ := mjw F jo T iE
    (c ^ 2) ((sq_nonneg c).trans_lt hcm) hcm ko acn
  let C := 4 * c ^ 2 * (n : ℝ) ^ 3 * B + 4 * c * (n : ℝ) ^ 3 * K
  let D := Real.exp (2 * (n : ℝ) * K * iE) * Real.exp (C * c)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro a b α ha hac hcb hα htime E heq s hs
  let U := Ioo a b
  let A := acy (n := n) α U
  let q := fpV F T α U
  let R := fun r ↦ cJL F (fun t ↦ T - t ^ 2) α r (A r)
  let Ric := fun r ↦ (F.connection (T - r ^ 2)).e4 (α r) (A r) (A r)
  let q' := fun r ↦ 4 * r ^ 2 * R r - 4 * r * Ric r
  have ckg (r : ℝ) : 0 ≤ q r := qct F T α U r
  have hsub : Icc s c ⊆ Ioo a b := by
    intro r hr
    exact ⟨hs.1.trans_le hr.1, hr.2.trans_lt hcb⟩
  have aVd : Qo q (Icc s c) :=
    (yYz F T α (uniqueDiffOn_Ioo a b) isOpen_Ioo
      subset_rfl hα htime).continuousOn.mono hsub
  have hqd (r : ℝ) (hr : r ∈ Ioo s c) : Qx q (q' r) r := by
    have hrU := hsub (Ioo_subset_Icc_self hr)
    have h := yYA F jo T α (uniqueDiffOn_Ioo a b)
      isOpen_Ioo subset_rfl hα htime E hrU (isOpen_Ioo.mem_nhds hrU)
    have he := heq r hrU (A r)
    unfold aUN at he
    convert h using 1 <;> dsimp only [q', R, Ric, A, U] at he ⊢ <;> linarith
  have hbound (r : ℝ) (hr : r ∈ Ioo s c) : -(C * (q r + 1)) ≤ q' r := by
    have hr0 : 0 ≤ r := ha.trans (hs.1.trans hr.1).le
    have bOk : r ^ 2 ≤ c ^ 2 := by nlinarith [hr.2]
    have jpC : T - r ^ 2 ∈ Icc (T - iE) T :=
      ⟨by linarith [bOk], sub_le_self T (sq_nonneg r)⟩
    have hR : |R r| ≤ (n : ℝ) ^ 3 * B * Real.sqrt (q r) := by
      have h := yXX jo
        (F.connection (T - r ^ 2)) (α r) (A r)
      change |R r| ≤ (n : ℝ) ^ 3 *
        (F.connection (T - r ^ 2)).aah 1 (α r) * Real.sqrt (q r) at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (oR (r ^ 2) ⟨sq_nonneg r, bOk⟩ (α r))
          (by positivity)) (Real.sqrt_nonneg _))
    have m5 : |Ric r| ≤ (n : ℝ) ^ 3 * K * q r := by
      have h := yXY jo (F.connection (T - r ^ 2)) (α r) (A r)
      change |Ric r| ≤ (n : ℝ) ^ 3 *
        (F.connection (T - r ^ 2)).iQ (α r) * q r at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hRm _ jpC (α r)))
          (by positivity)) (ckg r))
    have yT : Real.sqrt (q r) ≤ q r + 1 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · linarith [ckg r]
      · nlinarith [ckg r, sq_nonneg (q r)]
    have yYS : 4 * r ^ 2 * |R r| ≤
        (4 * c ^ 2 * (n : ℝ) ^ 3 * B) * (q r + 1) := by
      calc
        _ ≤ 4 * r ^ 2 * ((n : ℝ) ^ 3 * B * Real.sqrt (q r)) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
        _ = (4 * r ^ 2 * (n : ℝ) ^ 3 * B) * Real.sqrt (q r) := by ring
        _ ≤ _ := mul_le_mul (by gcongr) yT (Real.sqrt_nonneg _) (by positivity)
    have yYT : 4 * r * |Ric r| ≤
        (4 * c * (n : ℝ) ^ 3 * K) * (q r + 1) := by
      calc
        _ ≤ 4 * r * ((n : ℝ) ^ 3 * K * q r) :=
          mul_le_mul_of_nonneg_left m5 (by positivity)
        _ = (4 * r * (n : ℝ) ^ 3 * K) * q r := by ring
        _ ≤ _ := mul_le_mul (by gcongr; exact hr.2.le) (by linarith)
          (ckg r) (by positivity)
    calc
      -(C * (q r + 1)) = -((4 * c ^ 2 * (n : ℝ) ^ 3 * B) * (q r + 1) +
          (4 * c * (n : ℝ) ^ 3 * K) * (q r + 1)) := by dsimp only [C]; ring
      _ ≤ -(4 * r ^ 2 * |R r| + 4 * r * |Ric r|) :=
        neg_le_neg (add_le_add yYS yYT)
      _ ≤ q' r := by
        dsimp only [q']
        have h₁ := mul_le_mul_of_nonneg_left (neg_abs_le (R r))
          (by positivity : 0 ≤ 4 * r ^ 2)
        have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (Ric r))
          (by positivity : 0 ≤ 4 * r)
        linarith
  have bj8 : q s ≤ Real.exp (C * c) * (q c + 1) :=
    yYD (ha.trans hs.1.le) hC (ckg c)
      aVd hqd hbound ⟨le_rfl, hs.2⟩
  have hsU := hsub ⟨le_rfl, hs.2⟩
  have hA : A s = jV (n := n) α s := by
    simp only [A, U, acy, jV,
      mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hsU)]
  have gMo : s ^ 2 ≤ iE := by
    have hs0 := ha.trans hs.1.le
    nlinarith [hs.2]
  have hcomp := (qbc (τ₁ := 0) (τ₂ := s ^ 2)
    jo ko le_rfl (sq_nonneg s) gMo hK hRm (α s) (A s)).2
  simp only [sub_zero] at hcomp
  calc
    apu (F.metric T) α s = (F.metric T).inner (α s) (A s) (A s) := by
      rw [hA]
      rfl
    _ ≤ Real.exp (2 * (n : ℝ) * K * s ^ 2) * q s := hcomp
    _ ≤ Real.exp (2 * (n : ℝ) * K * iE) * q s := by
      apply mul_le_mul_of_nonneg_right _ (ckg s)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left gMo (by positivity)
    _ ≤ Real.exp (2 * (n : ℝ) * K * iE) *
        (Real.exp (C * c) * (q c + 1)) :=
      mul_le_mul_of_nonneg_left bj8 (Real.exp_pos _).le
    _ = D * (fpV F T α (Ioo a b) c + 1) := by
      dsimp only [D, q, U]
      ring
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afqW : Qe (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqX : Qi ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance indexContinuityBilinGroup :
    Qe (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqY :
    Qi ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem yZx {C : Set ℝ} (x : M) (α : ℝ → M)
    (Y : ∀ s, Qc (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) C)
    (hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source) :
    Qj ℝ ∞ (fun s ↦
      (trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
        (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s))).2) C := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  have h := e.contMDiffOn.comp hY (fun s hs ↦ e.mem_source.mpr (hsrc hs))
  exact ContMDiffOn.contDiffOn (fun s hs ↦ (h s hs).snd)
set_option maxHeartbeats 1600000 in
theorem qcS {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y P DP W : ∀ s, Qc (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) (Icc a b))
    (hP : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (P s)) (Icc a b))
    (hDP : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (DP s)) (Icc a b))
    (hW : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (W s)) (Icc a b)) :
    Qj ℝ ∞ (fun s ↦ cvF F T α (Icc a b) s
      (Y s) (P s) (DP s) (W s)) (Icc a b) := by
  intro s hs
  let x := α s
  let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  let C := Icc a b ∩ N
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let coord := fun (H : ∀ r, Qc (𝓡 n) (α r)) (r : ℝ) ↦
    (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r) (H r))).2
  have hN : IsOpen N := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hsN : s ∈ N := ⟨hCU hs, mem_chart_source _ _⟩
  have hsrc : MapsTo α C (chartAt (Qa ℝ (Fin n)) x).source := fun r hr ↦ hr.2.2
  have jU (H : ∀ r, Qc (𝓡 n) (α r))
      (hH : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun r ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α r) (H r)) (Icc a b)) :
      Qj ℝ ∞ (coord H) C :=
    yZx x α H (hH.mono inter_subset_left) hsrc
  have hq : Qj ℝ ∞ ((extChartAt (𝓡 n) x) ∘ α) C :=
    dGe x α (hα.mono (inter_subset_right.trans inter_subset_left)) hsrc
  have hmap : MapsTo (fun r ↦ (r, extChartAt (𝓡 n) x (α r))) C
      (Icc a b ×ˢ (extChartAt (𝓡 n) x).target) := by
    intro r hr
    exact ⟨hr.1, (extChartAt (𝓡 n) x).map_source
      (by simpa only [extChartAt_source] using hsrc hr)⟩
  have hG := (btE F T x htime).comp
    (f := fun r ↦ (r, extChartAt (𝓡 n) x (α r))) (contDiffOn_id.prodMk hq) hmap
  obtain ⟨_, _, hK, hH⟩ := mjz F jo T x α
    (uniqueDiffOn_Icc hab) htime (show C ⊆ Icc a b from inter_subset_left) hU
    (show C ⊆ U from inter_subset_right.trans inter_subset_left) hα hsrc
  have zF := (((hG.clm_apply (jU DP hDP)).clm_apply (jU W hW)).sub
    ((hK.clm_apply (jU Y hY)).clm_apply (jU W hW))).add
      ((hH.clm_apply (jU P hP)).clm_apply (jU W hW))
  have adD : Qj ℝ ∞ (fun r ↦ cvF F T α (Icc a b) r
      (Y r) (P r) (DP r) (W r)) C := by
    apply zF.congr
    intro r hr
    have hαr := ((hα r hr.2.1).contMDiffAt (hU.mem_nhds hr.2.1)).mdifferentiableAt (by simp)
    have hid := gMq F jo T hab htime x α hr.1 (hsrc hr) hαr
      (coord Y r) (coord P r) (coord DP r) (coord W r)
    simpa only [coord, e, Function.comp_apply, eXt (hsrc hr)] using hid
  exact (contDiffWithinAt_inter (hN.mem_nhds hsN)).mp (adD s ⟨hs, hsN⟩)
theorem yZy {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y W DY DW : ∀ s, Qc (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) (Icc a b))
    (hW : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (W s)) (Icc a b))
    (hDY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (DY s)) (Icc a b))
    (hDW : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (DW s)) (Icc a b)) :
    Qj ℝ ∞ (fun s ↦ cKz F T α (Icc a b) s
      (Y s) (W s) (DY s) (DW s)) (Icc a b) := by
  have hzero : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (0 : Qc (𝓡 n) (α s))) (Icc a b) :=
    (Bundle.contMDiff_zeroSection ℝ (Qc (𝓡 n))).comp_contMDiffOn (hα.mono hCU)
  have hres := qcS F jo T hab htime hU hCU α hα
    Y (fun _ ↦ 0) (fun _ ↦ 0) W hY hzero hzero hW
  have hpair := drA F (fun s ↦ T - s ^ 2) α DY DW
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn (hα.mono hCU) hDY hDW htime
  exact hpair.contDiffOn.sub hres
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1600000 in
theorem yZz {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (Y DY : TangentSpace (𝓡 n) (α s)) :
    cKz F T α (Icc a b) s Y Y DY DY =
      let A := acy (n := n) α (Icc a b) s
      let connection := F.connection (T - s ^ 2)
      (F.metric (T - s ^ 2)).inner (α s) DY DY +
        connection.jW (α s) Y A A Y +
        2 * s ^ 2 * connection.k8 connection.aF (α s) Y Y -
        4 * s * aOD connection (α s) Y A Y +
        2 * s * aOD connection (α s) A Y Y := by
  let x := α s
  let e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x
  let coord := e.continuousLinearMapAt ℝ (α s)
  have hx : α s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source := mem_chart_source _ _
  have hframe (v : TangentSpace (𝓡 n) (α s)) : oX x (coord v) (α s) = v :=
    e.symmL_continuousLinearMapAt hx v
  have hpair := j2p F jo T hab htime x α hs hx hα
    (coord Y) (coord Y) (coord DY) (coord DY)
  simp only [hframe] at hpair
  rw [hpair, a5H F T hx, hframe]
  change _ + cgI F T x (Icc a b)
    (s, extChartAt (𝓡 n) x (α s)) (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
      (coord Y) (coord Y) = _
  rw [gAf F jo T (uniqueDiffOn_Icc hab) htime hx hs
    (fim hab (isOpen_extChartAt_target (I := 𝓡 n) x) hs
      ((extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hx))),
    hframe, qcB hx (uniqueDiffOn_Icc hab s hs) hα]
  have hR := ((jo.acO n M (F.metric (T - s ^ 2))
    (F.connection (T - s ^ 2))).2.2.2.1 (α s) Y
      (acy (n := n) α (Icc a b) s) Y
      (acy (n := n) α (Icc a b) s)).1
  dsimp only
  rw [hR]
  unfold cuc
  ring
theorem euh {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (jo : kD.{u}) (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {s : ℝ} (hs : s ∈ abF τ₁ τ₂) :
    bDB V D s =
      cKz F T V.ac1 (abF τ₁ τ₂) s
        (atq V s) (atq V s)
        (ajM F (fun r ↦ T - r ^ 2) V.ac1
          (atq V) (abF τ₁ τ₂) D.aD9 s)
        (ajM F (fun r ↦ T - r ^ 2) V.ac1
          (atq V) (abF τ₁ τ₂) D.aD9 s) := by
  exact (yZz F jo T
    (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
    (fun r hr ↦ p.agF _ (deC p hr)) V.ac1 hs
    (eXg V hs) _ _).symm
set_option maxHeartbeats 1600000 in
theorem yWS {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hα : Qm (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (Y W DY DW : Qc (𝓡 n) (α s)) (c : ℝ) :
    cKz F T α (Icc a b) s (Y + c • W) (Y + c • W)
        (DY + c • DW) (DY + c • DW) =
      cKz F T α (Icc a b) s Y Y DY DY +
        2 * c * cKz F T α (Icc a b) s Y W DY DW +
        c ^ 2 * cKz F T α (Icc a b) s W W DW DW := by
  let x := α s
  let e := trivializationAt (Qa ℝ (Fin n)) (Qc (𝓡 n)) x
  let coord := e.continuousLinearMapAt ℝ (α s)
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have hframe (v : Qc (𝓡 n) (α s)) : oX x (coord v) (α s) = v :=
    e.symmL_continuousLinearMapAt hx v
  have lC (U V DU DV : Qc (𝓡 n) (α s)) :
      cKz F T α (Icc a b) s U V DU DV =
        ac9 F T x (s, extChartAt (𝓡 n) x (α s)) (coord DU) (coord DV) +
          dVU F T x (Icc a b) α s (coord U) (coord V) := by
    have h := j2p F jo T hab htime x α hs hx hα
      (coord U) (coord V) (coord DU) (coord DV)
    simpa only [hframe] using h
  have hsym := yZA F jo T hab htime α hs hα Y W DY DW
  simp only [lC] at hsym ⊢
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  linear_combination -c * hsym
theorem yZB {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (α : ℝ → M) (s : ℝ)
    (Y W DY DW DDY : Qc (𝓡 n) (α s)) :
    cKz F T α C s Y W DY DW +
        cvF F T α C s Y DY DDY W =
      (F.metric (T - s ^ 2)).inner (α s) DDY W +
        (F.metric (T - s ^ 2)).inner (α s) DY DW +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s) DY W := by
  have hzero : (F.connection (T - s ^ 2)).e4 (α s) 0 W = 0 := by
    have h := j11 jo (F.connection (T - s ^ 2))
      (α s) (0 : ℝ) (0 : Qc (𝓡 n) (α s)) W
    simpa only [zero_smul, zero_mul] using h
  unfold cKz cvF
  simp only [map_zero, zero_apply, hzero, mul_zero, add_zero]
  ring
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 2600000 in
theorem j1Y {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (jo : kD.{u})
    {p : adA F T τ₁ τ₂} (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) (R : bGh p) {s : ℝ}
    (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    a2O (abF τ₁ τ₂) V.afZ
        (a2O (abF τ₁ τ₂) V.afZ
          (aME V)) (s, 0) =
      derivWithin (bC0 V D) (abF τ₁ τ₂) s +
        bDB V D s := by
  let C := abF τ₁ τ₂
  let I := Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)
  let x := V.ac1 s
  let e := extChartAt (𝓡 n) x
  let U := e.target
  let O := I ×ˢ U
  let Ω := bUq V x ∩ Prod.fst ⁻¹' I
  let G := ac9 F T x
  let P := ay9 F T x
  let Γ := aEa F T x C
  let q := aDu V x
  have hC : Qw ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J :=
    p.agF _ (deC p hr)
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hO : IsOpen O := isOpen_Ioo.prod hU
  have hΩ : IsOpen Ω := (cn5 V x).inter
    (isOpen_Ioo.preimage continuous_fst)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source :=
    mem_chart_source _ _
  have hsΩ : (s, (0 : ℝ)) ∈ Ω := ⟨⟨V.aA2 ⟨hsC, hzero⟩, hx⟩, hs⟩
  have hsub : O ⊆ C ×ˢ U := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hG : Qj ℝ ∞ G O := (btE F T x htime).mono hsub
  have hP : Qj ℝ ∞ P O := (cRW F jo T x htime).mono hsub
  have hΓ : Qj ℝ ∞ Γ O := (d88 F T x hC htime).mono hsub
  have hq : Qj ℝ ∞ q Ω := (cCX V x).mono inter_subset_left
  have hmap : MapsTo (fun z ↦ (z.1, q z)) Ω O := by
    intro z hz
    refine ⟨hz.2, e.map_source ?_⟩
    have hsrc : V.wJ z.1 z.2 ∈
        (chartAt (Qa ℝ (Fin n)) x).source := hz.1.2
    simpa only [e, extChartAt_source] using hsrc
  have hsym (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin n)) : G z v w = G z w v := by
    obtain ⟨r, a⟩ := z
    have hy : e.symm a ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have he : extChartAt (𝓡 n) x (e.symm a) = a := e.right_inv hz.2
    simpa only [he] using fQk F T hy r v w
  have lV (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (y v w : Qa ℝ (Fin n)) :
      fderiv ℝ (fun a ↦ G (z.1, a)) z.2 y v w = G z (Γ z y v) w + G z v (Γ z y w) := by
    obtain ⟨r, a⟩ := z
    have hy : e.symm a ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have he : extChartAt (𝓡 n) x (e.symm a) = a := e.right_inv hz.2
    simpa only [he] using jFH F T htime hy
      (Ioo_subset_Icc_self hz.1) y v w
  have bl7 (z : ℝ × Qa ℝ (Fin n)) (hz : z ∈ O)
      (v w : Qa ℝ (Fin n)) : Γ z v w = Γ z w v := by
    obtain ⟨r, a⟩ := z
    have hy : e.symm a ∈ (chartAt (Qa ℝ (Fin n)) x).source := by
      simpa only [e, extChartAt_source] using e.map_target hz.2
    have he : extChartAt (𝓡 n) x (e.symm a) = a := e.right_inv hz.2
    change aVN F T x C (r, a) v w =
      aVN F T x C (r, a) w v
    simpa only [he] using fQq F T htime hy
      (Ioo_subset_Icc_self hz.1) v w
  have hid := iiY hΩ hO G P Γ q hG hP hΓ hq hmap
    hsym lV bl7 hsΩ
  dsimp only at hid
  rw [mh1 jo V D hs hx,
    mh3 jo V D hs hx,
    qbM V D R hsC, sub_zero] at hid
  have b0m : ∀ᶠ u in 𝓝 (0 : ℝ), (s, u) ∈ Ω :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have iiZ : (fun u ↦ aME V (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ dCt G P q (s, u)) := by
    filter_upwards [b0m] with u hu
    exact (mhZ V hu.1).symm
  have hL := b6e jo V
  have hL' := b0C hC isOpen_Ioo _ hL
  have fO : (fun u ↦ a2O C V.afZ
      (aME V) (s, u)) =ᶠ[𝓝 (0 : ℝ)]
      (fun u ↦ deriv (fun v ↦ aME V (s, v)) u) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with u hu
    exact (czC isOpen_Ioo _ hL hsC hu).deriv.symm
  have z8 := (czC isOpen_Ioo _ hL' hsC hzero).deriv.symm
  have dbQ := (z8.trans fO.deriv_eq).trans iiZ.deriv.deriv_eq
  have dCw : ∀ᶠ r in 𝓝 s, (r, (0 : ℝ)) ∈ Ω :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hΩ.mem_nhds hsΩ)
  have eJl : (fun r ↦ dSc G Γ q (r, 0)) =ᶠ[𝓝 s]
      bC0 V D := by
    filter_upwards [dCw] with r hr
    exact mh0 V D (Ioo_subset_Icc_self hr.2) hr.1.2
  rw [eJl.deriv_eq, ← derivWithin_of_mem_nhds hsN] at hid
  exact dbQ.trans hid
end PoincareMT.acL
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem y9b {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b K : ℝ)
    (hb : 0 ≤ b) (hK : 0 ≤ K) (ko : Set.Icc (T - b) T ⊆ J)
    (hbound : ∀ s ∈ Set.Icc (T - b) T, ∀ x : M,
      (F.connection s).iQ x ≤ K)
    (t : ℝ) (ht : t ∈ Set.Icc (T - b) T)
    (x : M) (v : Qc (𝓡 n) x) :
    (F.metric T).inner x v v ≤
      Real.exp (2 * (n : ℝ) * K * b) * (F.metric t).inner x v v := by
  have hlo := (y9c F jo T b K hb hK ko hbound t ht x v).1
  calc
    _ = Real.exp (2 * (n : ℝ) * K * b) *
        (Real.exp (-(2 * (n : ℝ) * K * b)) * (F.metric T).inner x v v) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg _)
theorem y7u {J : Set ℝ}
    [Qn M] [T3Space M] [SecondCountableTopology M]
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (b deM : ℝ) (hb : 0 < b) (hbmax : b < iE) (fqb : 0 ≤ deM) :
    ∃ C : ℝ, 0 < C ∧ ∀ (γ : ℝ → M) (U : Set ℝ) (h : ℝ),
      0 ≤ h → h < Real.sqrt b → IsOpen U → Set.Icc 0 h ⊆ U →
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U →
      ∀ E : agB (n := n) (Set.Icc 0 h) γ
        (acy (n := n) γ (Set.Icc 0 h)),
      (∀ s ∈ Set.Icc 0 h, aTN F T γ (Set.Icc 0 h) E s) →
      blb F T γ 0 ≤ deM →
      ∀ s ∈ Set.Icc 0 h,
        (F.metric T).cV (γ s) (jV γ s) ≤ C := by
  obtain ⟨A, hA, zQ⟩ := y9d
    F jo T iE aaJ ko acn b hb hbmax
  obtain ⟨K, hK, kq⟩ := acn.2
  let D : ℝ := 2 * (n : ℝ) * K * iE
  let Q : ℝ := Real.exp D * ((deM + 1) * Real.exp (A * Real.sqrt b))
  refine ⟨Real.sqrt Q + 1, by positivity, ?_⟩
  intro γ U h hh hhb hU hIU hγ E heq hE s hs
  have he := zQ γ U h hh hhb hU hIU hγ E heq s hs
  have yT : s ≤ Real.sqrt b := hs.2.trans hhb.le
  have hs2 : s ^ 2 ≤ b := by
    nlinarith [Real.sq_sqrt hb.le, Real.sqrt_nonneg b, hs.1]
  have ht : T - s ^ 2 ∈ Set.Icc (T - iE) T :=
    ⟨by linarith, sub_le_self _ (sq_nonneg s)⟩
  have he' : blb F T γ s ≤
      (deM + 1) * Real.exp (A * Real.sqrt b) := by
    have h1 := mul_le_mul_of_nonneg_right (add_le_add_right hE 1) (Real.exp_nonneg (A * s))
    have h2 := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left yT hA.le))
      (by linarith : 0 ≤ deM + 1)
    linarith [h1, h2]
  have d7 := y9b F jo T iE K aaJ.le hK ko
    (fun t ht x ↦ (le_abs_self _).trans (kq t ht x)) (T - s ^ 2) ht
    (γ s) (jV γ s)
  have baf : (F.metric T).inner (γ s) (jV γ s) (jV γ s) ≤ Q :=
    d7.trans (mul_le_mul_of_nonneg_left he' (Real.exp_nonneg D))
  exact (Real.sqrt_le_sqrt baf).trans (by linarith)
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem j3j {J : Set ℝ} (F : bY n M J)
    (T c : ℝ) (hc : 0 < c) (α : ℝ → M)
    (hα : ∀ s ∈ Set.Ioo 0 (Real.sqrt c), Qm (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    ag4 F T 0 c (fun τ ↦ α (Real.sqrt τ)) =
      ∫ s in 0..Real.sqrt c,
        (2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
          (1 / 2 : ℝ) * blb F T α s) := by
  have hsq : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt c)) (max 0 (Real.sqrt c)),
      Qx (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    intro s _
    simpa using hasDerivAt_pow 2 s
  have hpos : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt c)) (max 0 (Real.sqrt c)), 0 ≤ 2 * s := by
    intro s hs
    have hs' : 0 < s := by simpa only [min_eq_left (Real.sqrt_nonneg c)] using hs.1
    positivity
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s)
    (g := aBX F T (fun τ ↦ α (Real.sqrt τ)))
    (continuous_pow 2).continuousOn hsq hpos
  simp only [zero_pow two_ne_zero, Real.sq_sqrt hc.le] at h
  unfold ag4
  rw [← h]
  apply intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg c)
  intro s hs
  exact qgo F T α s hs.1 (hα s hs)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
theorem dc2.congr_of_eqOn {J : Set ℝ} {F : bY n M J}
    {T s : ℝ} {γ δ : ℝ → M} (K Uγ Uδ : Set ℝ)
    (hUγ : IsOpen Uγ) (hUδ : IsOpen Uδ) (hKγ : K ⊆ Uγ) (hKδ : K ⊆ Uδ)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ Uγ)
    (hδ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ δ Uδ)
    (hK : Qw ℝ K) (heq : Set.EqOn γ δ K) (hs : s ∈ K)
    (h : dc2 F T γ s) : dc2 F T δ s := by
  obtain ⟨p, hp, hd⟩ := h
  let Wγ := Uγ ∩ γ ⁻¹' (chartAt V p).source
  let Wδ := Uδ ∩ δ ⁻¹' (chartAt V p).source
  let W := Wγ ∩ Wδ
  have hWγ : IsOpen Wγ :=
    hγ.continuousOn.isOpen_inter_preimage hUγ (chartAt V p).open_source
  have hWδ : IsOpen Wδ :=
    hδ.continuousOn.isOpen_inter_preimage hUδ (chartAt V p).open_source
  have hW : IsOpen W := hWγ.inter hWδ
  have hδp : δ s ∈ (chartAt V p).source := by rwa [← heq hs]
  have hsW : s ∈ W := ⟨⟨hKγ hs, hp⟩, ⟨hKδ hs, hδp⟩⟩
  let L := K ∩ W
  have hL : Qw ℝ L := hK.inter hW
  have hsL : s ∈ L := ⟨hs, hsW⟩
  let a : ℝ → V := fun r ↦ (chartAt V p) (γ r)
  let c : ℝ → V := fun r ↦ (chartAt V p) (δ r)
  have ha : Qj ℝ ∞ a W :=
    (contMDiffOn_chart.comp (hγ.mono (fun _ hr ↦ hr.1.1))
      (fun _ hr ↦ hr.1.2)).contDiffOn
  have hc : Qj ℝ ∞ c W :=
    (contMDiffOn_chart.comp (hδ.mono (fun _ hr ↦ hr.2.1))
      (fun _ hr ↦ hr.2.2)).contDiffOn
  have had (r : ℝ) (hr : r ∈ L) : Qz ℝ a r :=
    (ha.contDiffAt (hW.mem_nhds hr.2)).differentiableAt (by simp)
  have hcd (r : ℝ) (hr : r ∈ L) : Qz ℝ c r :=
    (hc.contDiffAt (hW.mem_nhds hr.2)).differentiableAt (by simp)
  have hac : Set.EqOn a c L := fun r hr ↦ congrArg (chartAt V p) (heq hr.1)
  have hv : deriv a s = deriv c s := mlJ hac hsL (hL s hsL)
    (had s hsL) (hcd s hsL)
  have hdc : ContDiffOn ℝ ∞ (deriv c) W := hc.deriv_of_isOpen hW (by simp)
  have hd' := y8N hac hsL hL had hcd
    ((hdc.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)) hd
  refine ⟨p, hδp, ?_⟩
  change HasDerivAt (fun r ↦ (c r, deriv c r))
    (aWu (aqy F T p) (a3n F T p)
      (s, (c s, deriv c s))) s
  change HasDerivAt (fun r ↦ (c r, deriv c r))
    (aWu (aqy F T p) (a3n F T p)
      (s, (a s, deriv a s))) s at hd'
  rwa [hac hsL, hv] at hd'
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y9F
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (s : ℝ) (hs : s ∈ Set.Ioo 0 (Real.sqrt b)) :
    dc2 F T (A.wJ Z) s := by
  let R := A.cKE Z b hb hmax
  let K := abF 0 b
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have chz : Qw ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have hsK : s ∈ K := by rw [hK]; exact Set.Ioo_subset_Icc_self hs
  have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
    ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans hs.1,
      hs.2.trans (Real.sqrt_lt_sqrt hb.le hmax)⟩
  have hlocal := (f17 F jo T iE aaJ ko
    R.path.curve R.path.domain K R.path.acq R.path.adn chz
    R.path.smooth R.aNZ s hsK htime).mp (R.equation s hsK)
  have heq : Set.EqOn R.path.curve (A.wJ Z) K := by
    intro r hr
    have hr0 : 0 ≤ r := by simpa only [Real.sqrt_zero] using hr.1
    have ck0 : r < Real.sqrt iE :=
      hr.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact (R.path.agrees r hr).trans
      ((congrFun (A.aFA Z b hb hmax) (r ^ 2)).trans
        (A.azL Z r ⟨hr0, ck0⟩).symm)
  apply hlocal.congr
  apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
  intro r hr
  apply heq
  rw [hK]
  exact Set.Ioo_subset_Icc_self hr
set_option backward.isDefEq.respectTransparency false in
theorem qe1
    (jo : kD.{u}) (aaJ : 0 < iE)
    (ko : Set.Icc (T - iE) T ⊆ J) (A : apa F T iE p)
    (Z : Qc (𝓡 n) p) (b : ℝ) (hb : 0 < b) (hmax : b < iE)
    (V : aqx F T 0 b (A.path Z b hb hmax)) (D : aHY V) :
    dVN V D = 0 := by
  let K := abF 0 b
  let U : Set ℝ := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hzero : (0 : ℝ) ∈ Set.Ioo (-V.radius) V.radius :=
    ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩
  have hK : K = Set.Icc 0 (Real.sqrt b) := by simp [K, abF]
  have chz : Qw ℝ K := hK ▸ uniqueDiffOn_Icc (Real.sqrt_pos.mpr hb)
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hKU : K ⊆ U := fun s hs ↦ V.aA2 ⟨hs, hzero⟩
  have hβ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      (fun s (hs : s ∈ U) ↦ hs)
  have heq : Set.EqOn V.ac1 (A.wJ Z) K := by
    intro s hs
    have hs0 : 0 ≤ s := by simpa only [abF, Real.sqrt_zero] using hs.1
    have aJh : s < Real.sqrt iE :=
      hs.2.trans_lt (Real.sqrt_lt_sqrt hb.le hmax)
    exact (V.azL s hs 0 hzero).trans ((V.at_zero (s ^ 2)).trans
      ((congrFun (A.aFA Z b hb hmax) (s ^ 2)).trans
        (A.azL Z s ⟨hs0, aJh⟩).symm))
  have aVp : ∀ s ∈ Set.Ioo 0 (Real.sqrt b),
      -aUN F T V.ac1 K D.aNZ s
        (atq V s) = 0 := by
    intro s hs
    have hsK : s ∈ K := by rw [hK]; exact Set.Ioo_subset_Icc_self hs
    have htime : s ∈ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) :=
      ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans hs.1,
        hs.2.trans (Real.sqrt_lt_sqrt hb.le hmax)⟩
    have acP : V.ac1 =ᶠ[nhds s] A.wJ Z := by
      apply Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs)
      intro r hr
      apply heq
      rw [hK]
      exact Set.Ioo_subset_Icc_self hr
    have hlocal := (y9F jo aaJ ko
      A Z b hb hmax s hs).congr acP.symm
    have atM := (f17 F jo T iE aaJ ko
      V.ac1 U K hU hKU chz hβ D.aNZ s hsK htime).mpr hlocal
    exact neg_eq_zero.mpr (atM (atq V s))
  unfold dVN
  rw [Real.sqrt_zero]
  calc
    _ = ∫ _s in (0 : ℝ)..Real.sqrt b, (0 : ℝ) :=
      intervalIntegral.integral_congr_Ioo_of_le (Real.sqrt_nonneg b) aVp
    _ = 0 := by simp
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def b2F (x : M) (γ : ℝ → M)
    (P : ∀ s, Qc (𝓡 n) (γ s)) (s : ℝ) : E :=
  (trivializationAt E (Qc (𝓡 n)) x).continuousLinearMapAt ℝ (γ s) (P s)
theorem j3w (x : M) (γ : ℝ → M)
    (P : ∀ s, Qc (𝓡 n) (γ s)) (U : Set ℝ)
    (hP : Qd 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' E (γ s) (P s)) U)
    (lC : ∀ s ∈ U, γ s ∈ (chartAt E x).source) :
    Qj ℝ ∞ (b2F x γ P) U := by
  let e := trivializationAt E (Qc (𝓡 n)) x
  have hpair := e.contMDiffOn.comp hP (fun s hs ↦ e.mem_source.mpr (lC s hs))
  have jU : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞
      (fun s ↦ (e (Bundle.TotalSpace.mk' E (γ s) (P s))).2) U :=
    fun s hs ↦ (hpair s hs).snd
  apply jU.contDiffOn.congr
  intro s hs
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (R := ℝ) e (lC s hs) (P s)
theorem fqe (x : M) (γ : ℝ → M)
    (P : ∀ s, Qc (𝓡 n) (γ s)) {s : ℝ}
    (lC : γ s ∈ (chartAt E x).source) :
    oX x (b2F x γ P s) (γ s) = P s :=
  (trivializationAt E (Qc (𝓡 n)) x).symmL_continuousLinearMapAt lC (P s)
def deJ {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P : ∀ s, Qc (𝓡 n) (γ s)) (s : ℝ) : Prop :=
  ∀ x : M, γ s ∈ (chartAt E x).source →
    Qx (b2F x γ P)
      (dVZ (ac9 F T x)
        (s, extChartAt (𝓡 n) x (γ s)) (deriv ((extChartAt (𝓡 n) x) ∘ γ) s)
          (b2F x γ P s)) s
structure aL5 {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P : ∀ s, Qc (𝓡 n) (γ s)) (U : Set ℝ) : Prop where
  smooth : Qd 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
    (fun s ↦ Bundle.TotalSpace.mk' E (γ s) (P s)) U
  equation : ∀ s ∈ U, deJ F T γ P s
set_option maxHeartbeats 800000 in
theorem mkF {J C U : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (P : ∀ s, Qc (𝓡 n) (γ s))
    (H : agB C γ P) (hU : IsOpen U)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : Qd 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' E (γ s) (P s)) U)
    {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U) (hC : UniqueDiffWithinAt ℝ C s)
    (htime : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (heq : ∀ Z : Qc (𝓡 n) (γ s),
      (F.metric (T - s ^ 2)).inner (γ s)
          (ajM F (fun r ↦ T - r ^ 2) γ P C H s) Z =
        -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) Z) :
    deJ F T γ P s := by
  intro x hx
  let V := U ∩ γ ⁻¹' (chartAt E x).source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
  have hsV : s ∈ V := ⟨hsU, hx⟩
  let v := b2F x γ P
  have hv : Qj ℝ ∞ v V :=
    j3w x γ P V (hP.mono inter_subset_left) (fun _ ht ↦ ht.2)
  have hrep (r : ℝ) (hr : r ∈ V) : oX x (v r) (γ r) = P r :=
    fqe x γ P hr.2
  have hγs := ((hγ s hsU).contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp)
  have hpull := eXf F (fun r ↦ T - r ^ 2)
    hV x γ v hv (fun _ hr ↦ hr.2.2) P (fun r hr ↦ hrep r hr.2) H hs hsV hC hγs
  let B := dVZ (ac9 F T x)
    (s, extChartAt (𝓡 n) x (γ s)) (deriv ((extChartAt (𝓡 n) x) ∘ γ) s) (v s)
  have href (Z : Qc (𝓡 n) (γ s)) :=
    ml9 F T s x (γ s) hx htime
      (deriv ((extChartAt (𝓡 n) x) ∘ γ) s) (v s) Z
  have hz (Z : Qc (𝓡 n) (γ s)) :
      (F.metric (T - s ^ 2)).inner (γ s) (oX x (deriv v s - B) (γ s)) Z = 0 := by
    have h₁ := heq Z
    rw [hpull] at h₁
    have h₂ := href Z
    rw [hrep s hsV] at h₂
    change (F.metric (T - s ^ 2)).inner (γ s)
      (oX x B (γ s) + _) Z = _ at h₂
    simp only [map_add, add_apply] at h₁ h₂
    change (F.metric (T - s ^ 2)).inner (γ s)
      ((trivializationAt E (Qc (𝓡 n)) x).symmL ℝ (γ s) (deriv v s - B)) Z = 0
    simp only [map_sub, sub_apply]
    change (F.metric (T - s ^ 2)).inner (γ s) (oX x (deriv v s) (γ s)) Z -
      (F.metric (T - s ^ 2)).inner (γ s) (oX x B (γ s)) Z = 0
    linarith only [h₁, h₂]
  have hzero : oX x (deriv v s - B) (γ s) = 0 := by
    by_contra hne
    exact (ne_of_gt ((F.metric (T - s ^ 2)).pos (γ s) _ hne))
      (hz (oX x (deriv v s - B) (γ s)))
  have hd : deriv v s = B := by
    let e := trivializationAt E (Qc (𝓡 n)) x
    have h := congrArg (e.continuousLinearMapAt ℝ (γ s)) hzero
    change e.continuousLinearMapAt ℝ (γ s) (e.symmL ℝ (γ s) (deriv v s - B)) = _ at h
    rw [e.continuousLinearMapAt_symmL hx, map_zero] at h
    exact sub_eq_zero.mp h
  exact ((hv s hsV).contDiffAt (hV.mem_nhds hsV)).differentiableAt (by simp)
    |>.hasDerivAt.congr_deriv hd
theorem mkx {J C U : Set ℝ}
    (F : bY n M J) (T : ℝ) (γ : ℝ → M)
    (P : ∀ s, Qc (𝓡 n) (γ s))
    (H : agB C γ P) (hU : IsOpen U)
    (hγ : Qd 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U)
    (hP : Qd 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' E (γ s) (P s)) U)
    {s : ℝ} (hs : s ∈ C) (hsU : s ∈ U) (hC : UniqueDiffWithinAt ℝ C s)
    (htime : s ∈ interior ((fun r : ℝ ↦ T - r ^ 2) ⁻¹' J))
    (heq : deJ F T γ P s) (Z : Qc (𝓡 n) (γ s)) :
    (F.metric (T - s ^ 2)).inner (γ s)
        (ajM F (fun r ↦ T - r ^ 2) γ P C H s) Z =
      -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) Z := by
  let x := γ s
  let V := U ∩ γ ⁻¹' (chartAt E x).source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E x).open_source
  have hsV : s ∈ V := ⟨hsU, mem_chart_source E x⟩
  let v := b2F x γ P
  have hv : Qj ℝ ∞ v V :=
    j3w x γ P V (hP.mono inter_subset_left) (fun _ ht ↦ ht.2)
  have hrep (r : ℝ) (hr : r ∈ V) : oX x (v r) (γ r) = P r :=
    fqe x γ P hr.2
  have hγs := ((hγ s hsU).contMDiffAt (hU.mem_nhds hsU)).mdifferentiableAt (by simp)
  rw [eXf F (fun r ↦ T - r ^ 2)
    hV x γ v hv (fun _ hr ↦ hr.2.2) P (fun r hr ↦ hrep r hr.2) H hs hsV hC hγs,
    (heq x hsV.2).deriv]
  have h := ml9 F T s x (γ s)
    hsV.2 htime (deriv ((extChartAt (𝓡 n) x) ∘ γ) s) (v s) Z
  rwa [hrep s hsV] at h
theorem deJ.congr {J : Set ℝ} {F : bY n M J} {T s : ℝ}
    {γ : ℝ → M} {P Q : ∀ t, Qc (𝓡 n) (γ t)}
    (h : deJ F T γ P s) (heq : ∀ᶠ t in 𝓝 s, P t = Q t) :
    deJ F T γ Q s := by
  intro x hx
  have hv : b2F x γ P =ᶠ[𝓝 s] b2F x γ Q := by
    filter_upwards [heq] with t ht
    simp only [b2F, ht]
  have hd := (h x hx).congr_of_eventuallyEq hv.symm
  simpa only [hv.eq_of_nhds] using hd
theorem aL5.mono {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {γ : ℝ → M} {P : ∀ t, Qc (𝓡 n) (γ t)} {U V : Set ℝ}
    (h : aL5 F T γ P U) (hVU : V ⊆ U) :
    aL5 F T γ P V :=
  ⟨h.smooth.mono hVU, fun s hs ↦ h.equation s (hVU hs)⟩
theorem aL5.fp8 {J : Set ℝ} {F : bY n M J} {T : ℝ}
    {γ : ℝ → M} {P : ∀ t, Qc (𝓡 n) (γ t)} {U : Set ℝ}
    (h : ∀ s ∈ U, ∃ (Q : ∀ t, Qc (𝓡 n) (γ t)) (V : Set ℝ),
      IsOpen V ∧ s ∈ V ∧ aL5 F T γ Q V ∧
        ∀ᶠ t in 𝓝 s, P t = Q t) : aL5 F T γ P U := by
  have hp (s : ℝ) (hs : s ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 n).prod (𝓡 n)) ∞
          (fun t ↦ Bundle.TotalSpace.mk' E (γ t) (P t)) s ∧
        deJ F T γ P s := by
    obtain ⟨Q, V, hV, hsV, hQ, heq⟩ := h s hs
    have he : (fun t ↦ Bundle.TotalSpace.mk' E (γ t) (P t)) =ᶠ[𝓝 s]
        (fun t ↦ Bundle.TotalSpace.mk' E (γ t) (Q t)) := by
      filter_upwards [heq] with t ht
      rw [ht]
    exact ⟨((hQ.smooth s hsV).contMDiffAt (hV.mem_nhds hsV)).congr_of_eventuallyEq he,
      (hQ.equation s hsV).congr (heq.mono (fun _ ht ↦ ht.symm))⟩
  exact ⟨fun s hs ↦ (hp s hs).1.contMDiffWithinAt, fun s hs ↦ (hp s hs).2⟩
end PoincareMT.aaE.Variation.Frame
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.oz
open aaE aaE.aun
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [Qb M]
  [Qf (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  [Qp M] [Qt M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qn M]
set_option maxHeartbeats 1600000 in
theorem zad (K : oz 2 M)
    (p : M) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : adA K.flow 0 0 τ, ∃ S : a1F q,
      ∃ E : agB (Icc 0 (Real.sqrt τ)) S.curve
        (acy (n := 2) S.curve (Icc 0 (Real.sqrt τ))),
      q.curve 0 = p ∧
      ag4 K.flow 0 0 τ q.curve =
        2 * Real.sqrt τ * K.aZ9 p τ ∧
      (∀ r : adA K.flow 0 0 τ, r.curve 0 = p →
        ag4 K.flow 0 0 τ q.curve ≤ ag4 K.flow 0 0 τ r.curve) ∧
      (∀ s ∈ Ioo 0 (Real.sqrt τ),
        aTN K.flow 0 S.curve (Icc 0 (Real.sqrt τ)) E s) ∧
      acy (n := 2) S.curve (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0 := by
  let : MetricSpace M := byY (K.flow.metric 0)
  let : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  obtain ⟨paths, γ, _, hanti, afT, hγ, hγ0, hlim, _⟩ :=
    K.qgG p hτ
  have hreg := K.zae
    p hτ paths hanti afT γ hγ hγ0 hlim
  obtain ⟨α, U, hU, hIU, hα, hαγ⟩ := j1P hc γ hreg
  obtain ⟨m, t, x, Q, _, ht, hta, htb, hQ, _⟩ :=
    foY
      (fun x : M => (chartAt (Qa ℝ (Fin 2)) x).source)
      (fun x => (chartAt (Qa ℝ (Fin 2)) x).open_source)
      (fun y => ⟨y, mem_chart_source _ y⟩) hc.le γ hγ
      (fun k s => (paths k).curve (s ^ 2)) hlim
  obtain ⟨w, hw, hsum⟩ := K.j3u p hτ paths hanti
    afT γ hγ hlim t ht hta htb x Q hQ
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source :=
    fun s hs => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hs)))
  obtain ⟨q, hq, hact, aFM⟩ := K.zaf hτ
    t ht hta htb γ hγ.continuousOn
    ((hreg.mono Ioo_subset_Icc_self).of_le (by simp)) x hsrc w hw
    (by simpa only [a9q, hγ0] using hsum)
  have hq0 : q.curve 0 = γ 0 := by simpa only [Real.sqrt_zero] using hq 0
  have aFy (s : ℝ) (hs : s ∈ Icc 0 (Real.sqrt τ)) : α s = q.curve (s ^ 2) := by
    rw [hq, Real.sqrt_sq hs.1]
    exact hαγ hs
  let S : a1F q := {
    curve := α
    domain := U
    acq := hU
    adn := by simpa only [abF, Real.sqrt_zero] using hIU
    smooth := hα
    agrees := by simpa only [abF, Real.sqrt_zero] using aFy }
  obtain ⟨E⟩ := gMe hU hIU (uniqueDiffOn_Icc hc) α hα
  have zag (r : adA K.flow 0 0 τ) (hr : r.curve 0 = q.curve 0) :
      ag4 K.flow 0 0 τ q.curve ≤ ag4 K.flow 0 0 τ r.curve :=
    aFM r (hr.trans hq0)
  have yP := K.zah
    p hτ paths hanti afT γ hγ hγ0 hlim q zag α U hU hIU hα hαγ aFy
  refine ⟨q, S, E, hq0.trans hγ0, ?_, ?_, ?_, yP⟩
  · simpa only [hγ0] using hact
  · intro r hr
    exact aFM r (hr.trans hγ0.symm)
  · intro s hs W
    have hsC : s ∈ Icc 0 (Real.sqrt τ) := Ioo_subset_Icc_self hs
    let Eγ := dGh hαγ
      (fun r hr ↦ drx hαγ hr) E
    have atM := K.qgH
      p hτ paths hanti afT γ hγ hγ0 hlim Eγ hs W
    have hαs := ((hα s (hIU hsC)).contMDiffAt (hU.mem_nhds (hIU hsC))).mdifferentiableAt
      (by simp)
    have hcongr := iEq K.flow 0 hαγ.symm Eγ E hsC
      (uniqueDiffOn_Icc hc s hsC) hαs W
    rw [hcongr] at atM
    exact atM
end PoincareMT.oz
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 1800000 in
theorem f1r {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    cCU V D s hs =
      oX x
        (apJ (apJ (aDu V x)) (s, 0) +
          Frame.bly (ac9 F T x)
            (s, aDu V x (s, 0))
            (apJ (aDu V x) (s, 0))
            (apJ (aDu V x) (s, 0))) (V.ac1 s) := by
  let C := abF τ₁ τ₂
  let Ω := bUq V x
  let q := aDu V x
  let α := V.wJ s
  let U := (fun u : ℝ ↦ (s, u)) ⁻¹' Ω
  let c := fun u : ℝ ↦ apJ q (s, u)
  have hΩ : IsOpen Ω := cn5 V x
  have hq : Qj ℝ ∞ q Ω := cCX V x
  have hU : IsOpen U := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have aO7 : (0 : ℝ) ∈ U := ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  have hc : Qj ℝ ∞ c U :=
    (b5a hΩ q hq).comp
      (contDiffOn_const.prodMk contDiffOn_id) (fun u hu ↦ hu)
  have hα (u : ℝ) (hu : u ∈ U) : Qm (𝓘(ℝ, ℝ)) (𝓡 n) α u :=
    (((V.azM (s, u) hu.1).contMDiffAt
      (V.aKW.mem_nhds hu.1)).mdifferentiableAt (by simp)).comp u
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hsrc : MapsTo α (V.afZ ∩ U)
      (chartAt (Qa ℝ (Fin n)) x).source := fun u hu ↦ hu.2.2
  have aaL (u : ℝ) (hu : u ∈ V.afZ ∩ U) :
      oX x (c u) (α u) = acy (n := n) α V.afZ u := by
    have hd := (bCn q
      (((hq (s, u) hu.2).contDiffAt (hΩ.mem_nhds hu.2)).differentiableAt (by simp))).deriv
    change deriv ((extChartAt (𝓡 n) x) ∘ α) u = c u at hd
    rw [← hd, deD (hsrc hu) (hα u hu.2)]
    unfold acy jV
    change (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) α u) 1 =
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓡 n) α (Ioo (-V.radius) V.radius) u) 1
    rw [mfderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hu.1)]
  have hpb := eXf F (fun _ ↦ T - s ^ 2)
    hU x α c hc hsrc _ aaL (D.c1o s hs) hzero aO7
      (isOpen_Ioo.uniqueDiffWithinAt hzero) (hα 0 aO7)
  have hdc := (bCn (apJ q)
    ((((b5a hΩ q hq) (s, 0) aO7).contDiffAt
      (hΩ.mem_nhds aO7)).differentiableAt (by simp))).deriv
  have hdq := (bCn q
    (((hq (s, 0) aO7).contDiffAt (hΩ.mem_nhds aO7)).differentiableAt (by simp))).deriv
  change deriv c 0 = apJ (apJ q) (s, 0) at hdc
  change deriv ((extChartAt (𝓡 n) x) ∘ α) 0 = apJ q (s, 0) at hdq
  change cCU V D s hs = _ at hpb
  rw [hpb, hdc, hdq]
  change oX x (apJ (apJ q) (s, 0))
      (V.ac1 s) +
    (F.connection (T - s ^ 2)).connection
      (oX x (apJ q (s, 0))) (V.ac1 s)
      (oX x (apJ q (s, 0)) (V.ac1 s)) = _
  rw [Frame.qgQ F T s x _ hx ht]
  exact ((trivializationAt (Qa ℝ (Fin n))
    (Qc (𝓡 n)) x).symmL ℝ (V.ac1 s)).map_add _ _ |>.symm
end PoincareMT.aaE.Variation.Geometry
end
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem j3f {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ : ℝ → M)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U) (hK : Ql K)
    (hKd : Qw ℝ K) (htime : K ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (heq : ∀ s ∈ K, dc2 F T γ s) :
    ∃ E : agB (n := n) K γ (acy (n := n) γ K),
      ∀ s ∈ K, aTN F T γ K E s := by
  obtain ⟨E⟩ := mkk γ U K hU hKU hK hKd hγ
  exact ⟨E, fun s hs ↦ (f17 F jo T b hb ko γ
    U K hU hKU hKd hγ E s hs (htime hs)).mpr (heq s hs)⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y7L {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ δ : ℝ → M)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : Qw ℝ K) (hconn : Set.OrdConnected K)
    (htime : K ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hδ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ δ U)
    (Eγ : agB (n := n) K γ (acy (n := n) γ K))
    (Eδ : agB (n := n) K δ (acy (n := n) δ K))
    (heγ : ∀ s ∈ K, aTN F T γ K Eγ s)
    (heδ : ∀ s ∈ K, aTN F T δ K Eδ s)
    (s0 : ℝ) (hs0 : s0 ∈ K)
    (zW : aQr (n := n) γ s0 = aQr (n := n) δ s0) :
    aQr (n := n) γ =ᶠ[𝓝[K] s0] aQr (n := n) δ := by
  let p := γ s0
  let e := chartAt V p
  have hbase : γ s0 = δ s0 := congrArg Bundle.TotalSpace.proj zW
  have abx : (jV γ s0 : V) = (jV δ s0 : V) :=
    congrArg (fun z : Qq (𝓡 n) M ↦ (z.2 : V)) zW
  let W := (U ∩ γ ⁻¹' e.source) ∩ (U ∩ δ ⁻¹' e.source)
  have hW : IsOpen W := (hγ.continuousOn.isOpen_inter_preimage hU e.open_source).inter
    (hδ.continuousOn.isOpen_inter_preimage hU e.open_source)
  have hsW : s0 ∈ W := by
    refine ⟨⟨hKU hs0, mem_chart_source V p⟩, hKU hs0, ?_⟩
    change δ s0 ∈ e.source
    rw [← hbase]
    exact mem_chart_source V p
  have hWU : W ⊆ U := fun _ ht ↦ ht.1.1
  have hγd : ∀ t ∈ U, Qm (𝓘(ℝ, ℝ)) (𝓡 n) γ t :=
    fun t ht ↦ (hγ.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  have hδd : ∀ t ∈ U, Qm (𝓘(ℝ, ℝ)) (𝓡 n) δ t :=
    fun t ht ↦ (hδ.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  let a : ℝ → V := fun t ↦ e (γ t)
  let c : ℝ → V := fun t ↦ e (δ t)
  let f : ℝ → V × V := fun t ↦ (a t, deriv a t)
  let g : ℝ → V × V := fun t ↦ (c t, deriv c t)
  have ha : Qj ℝ ∞ a W :=
    (contMDiffOn_chart.comp (hγ.mono hWU) (fun _ ht ↦ ht.1.2)).contDiffOn
  have hc : Qj ℝ ∞ c W :=
    (contMDiffOn_chart.comp (hδ.mono hWU) (fun _ ht ↦ ht.2.2)).contDiffOn
  have buX : ContDiffOn ℝ ∞ f W := ha.prodMk (ha.deriv_of_isOpen hW (by simp))
  have bR6 : ContDiffOn ℝ ∞ g W := hc.prodMk (hc.deriv_of_isOpen hW (by simp))
  let S : Set (ℝ × (V × V)) :=
    {z | z.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧ z.2.1 ∈ e.target}
  let field := aWu (aqy F T p) (a3n F T p)
  have hS : IsOpen S := (isOpen_Ioo.prod e.open_target).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have aaL : Qj ℝ 1 field S :=
    (euj _ _
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target)
      (isOpen_Ioo.prod e.open_target)
      (bGy F T b hb ko p)
      (dGm F jo T b hb ko p)
      (fun z hz v hv ↦ bUs F T p z hz.2 v hv)).of_le (by simp)
  have hf : ∀ᶠ t in 𝓝[K] s0, (t, f t) ∈ S ∧ Qx f (field (t, f t)) t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hsW)] with t htK htW
    refine ⟨⟨htime htK, e.map_source htW.1.2⟩, ?_⟩
    exact (iFB F jo T b hb ko p γ U K
      hU hKU hK hγ Eγ t htK (htime htK) htW.1.2).mp (heγ t htK)
  have hg : ∀ᶠ t in 𝓝[K] s0, (t, g t) ∈ S ∧ Qx g (field (t, g t)) t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hsW)] with t htK htW
    refine ⟨⟨htime htK, e.map_source htW.2.2⟩, ?_⟩
    exact (iFB F jo T b hb ko p δ U K
      hU hKU hK hδ Eδ t htK (htime htK) htW.2.2).mp (heδ t htK)
  have h0 : f s0 = g s0 := by
    apply Prod.ext
    · exact congrArg e hbase
    · change deriv a s0 = deriv c s0
      rw [(bWa p γ s0 hsW.1.2 (hγd s0 (hKU hs0))).deriv,
        (bWa p δ s0 hsW.2.2 (hδd s0 (hKU hs0))).deriv]
      exact congrArg₂ (fun (q : M) (v : V) ↦ (mfderiv (𝓡 n) (𝓡 n) e q) v) hbase abx
  have hfg := qe2 S hS field aaL K hconn f g s0 hs0
    ⟨htime hs0, e.map_source hsW.1.2⟩ h0
    (buX.continuousOn.continuousAt (hW.mem_nhds hsW)).continuousWithinAt
    (bR6.continuousOn.continuousAt (hW.mem_nhds hsW)).continuousWithinAt hf hg
  filter_upwards [hfg, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hsW)] with t ht htW
  have hx : γ t = δ t := e.injOn htW.1.2 htW.2.2 (congrArg Prod.fst ht)
  have hva := bOK p γ t (deriv a t) htW.1.2
    (hγd t (hWU htW)) ((ha.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)).hasDerivAt
  have hvc := bOK p δ t (deriv c t) htW.2.2
    (hδd t (hWU htW)) ((hc.contDiffAt (hW.mem_nhds htW)).differentiableAt (by simp)).hasDerivAt
  have hv : (jV γ t : V) = (jV δ t : V) :=
    hva.symm.trans ((congrArg₂ (fun (q : M) (v : V) ↦ (aaf p v q : V))
      hx (congrArg Prod.snd ht)).trans hvc)
  exact Bundle.TotalSpace.ext hx (heq_of_eq hv)
theorem qfh {J : Set ℝ} [T2Space M]
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ δ : ℝ → M) (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : Qw ℝ K) (hconn : IsPreconnected K)
    (htime : K ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hδ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ δ U)
    (Eγ : agB (n := n) K γ (acy (n := n) γ K))
    (Eδ : agB (n := n) K δ (acy (n := n) δ K))
    (heγ : ∀ s ∈ K, aTN F T γ K Eγ s)
    (heδ : ∀ s ∈ K, aTN F T δ K Eδ s)
    (s0 : ℝ) (hs0 : s0 ∈ K)
    (zW : aQr (n := n) γ s0 = aQr (n := n) δ s0) :
    Set.EqOn (aQr (n := n) γ) (aQr (n := n) δ) K := by
  let : T2Space (Qq (𝓡 n) M) := h5a
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hconn
  let A : Set K := {s | aQr (n := n) γ s = aQr (n := n) δ s}
  have hclosed : IsClosed A := isClosed_eq
    ((f16 γ U hU hγ).continuousOn.mono hKU).domRestrict
    ((f16 δ U hU hδ).continuousOn.mono hKU).domRestrict
  have hopen : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have hlocal := y7L F jo T b hb ko
      γ δ U K hU hKU hK hconn.ordConnected htime hγ hδ Eγ Eδ heγ heδ t t.property ht
    exact (eventually_nhds_subtype_iff K t
      (fun r ↦ aQr (n := n) γ r = aQr (n := n) δ r)).mpr hlocal
  have bFk : A = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨s0, hs0⟩, zW⟩
  intro t ht
  have hm : (⟨t, ht⟩ : K) ∈ A := by rw [bFk]; trivial
  exact hm
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
theorem zcw
    {E : Type*} [Qe E] [Qi ℝ E]
    (C : E → E →L[ℝ] E →L[ℝ] E) (x : E) (hC : ContDiffAt ℝ ∞ C x)
    (u v w : E) : ContDiffAt ℝ ∞ (fun y ↦ ccr C y u v w) x := by
  have hD := hC.fderiv_right (m := ∞) (by simp)
  have fO := ((hD.clm_apply (contDiffAt_const (c := u))).clm_apply
    (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := w))
  have kJ := ((hD.clm_apply (contDiffAt_const (c := v))).clm_apply
    (contDiffAt_const (c := u))).clm_apply (contDiffAt_const (c := w))
  exact ((fO.sub kJ).add ((hC.clm_apply contDiffAt_const).clm_apply
    ((hC.clm_apply contDiffAt_const).clm_apply contDiffAt_const))).sub
      ((hC.clm_apply contDiffAt_const).clm_apply
        ((hC.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem zcx {g : RiemannianMetric n M}
    (D : aO g) (p : M) (a u v w z : Qc (𝓡 n) p) :
    D.j7 D.wX p ![a, u, v, w, z] =
      mvfderiv (𝓡 n) (fun q ↦ D.jW q (aaf p u q)
        (aaf p v q) (aaf p w q) (aaf p z q)) p a -
      D.jW p (D.connection (aaf p u) p a) v w z -
      D.jW p u (D.connection (aaf p v) p a) w z -
      D.jW p u v (D.connection (aaf p w) p a) z -
      D.jW p u v w (D.connection (aaf p z) p a) := by
  have h := qfD D D.wX p a ![u, v, w, z]
  simpa [aO.wX, Fin.sum_univ_succ, sub_add_eq_sub_sub] using h
theorem qhv {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) :
    ContDiffAt ℝ ∞ (fun z ↦ a36 (aqy F T p) (s, z)) y := by
  have h := dCx (aqy F T p)
    (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target)
    (isOpen_Ioo.prod (chartAt E p).open_target)
    (bGy F T b hb ko p)
    (fun z hz a ha ↦ bUs F T p z hz.2 a ha)
  exact (h.contDiffAt ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds
    ⟨hs, hy⟩)).comp y (contDiffAt_const.prodMk contDiffAt_id)
set_option backward.isDefEq.respectTransparency false in
theorem zcy {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (u v w : E) :
    ((F.connection (T - s ^ 2)).curvature p u v w : E) =
      ccr
        (fun z ↦ a36 (aqy F T p) (s, z))
        ((chartAt E p) p) u v w := by
  have h := mkh F jo T b hb ko p s hs
    ((chartAt E p) p) ((chartAt E p).map_source (mem_chart_source E p)) u v w
  dsimp only at h
  rw [(chartAt E p).left_inv (mem_chart_source E p)] at h
  simpa only [ccs] using h
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem mmf {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (a u v w z : E) :
    let D := F.connection (T - s ^ 2)
    let C : E → E →L[ℝ] E →L[ℝ] E := fun y ↦
      a36 (aqy F T p) (s, y)
    D.j7 D.wX p ![a, u, v, w, z] =
      (F.metric (T - s ^ 2)).inner p
        (f2d («E» := E) C ((chartAt E p) p) a u v z) w := by
  dsimp only
  let D := F.connection (T - s ^ 2)
  let g := F.metric (T - s ^ 2)
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := chartAt E p
  let y0 := e p
  let C : E → E →L[ℝ] E →L[ℝ] E := fun y ↦
    a36 (aqy F T p) (s, y)
  let φ : E → E := fun y ↦ ccr C y u v z
  let c : M → E := fun q ↦ φ (e q)
  let K : (q : M) → TangentSpace (𝓡 n) q := fun q ↦ aaf p (c q) q
  have hsrc : p ∈ e.source := mem_chart_source E p
  have zcz : y0 ∈ e.target := e.map_source hsrc
  have hC : ContDiffAt ℝ ∞ C y0 :=
    qhv F T b hb ko p s hs y0 zcz
  have hφ : DifferentiableAt ℝ φ y0 :=
    (zcw C y0 hC u v z).differentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c p := hφ.mdifferentiableAt.comp p
    ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hsrc)
  have hK := mlb p c hc
  have hw := ((biP p w).contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt
    (by simp)
  have hconn (A B : E) : (D.connection (aaf p B) p A : E) = C y0 A B :=
    (eXD F T b hb ko p s hs A B).symm
  have a89 := qfr D p c hc a
  dsimp only at a89
  rw [gLU, iFu,
    hconn, qfH p c φ hφ
      (Filter.Eventually.of_forall (fun _ ↦ rfl)) a] at a89
  have hKp : K p = φ y0 := ccs p (φ y0)
  have d7 := D.a7t.mvfderiv_inner_eq (FiberBundle.extend E (x := p) a) hK hw
  have aMg : mvfderiv (𝓡 n)
      (fun q ↦ g.inner q (K q) (aaf p w q)) p a =
      g.inner p (C y0 a (φ y0) + fderiv ℝ φ y0 a) w +
        g.inner p (φ y0) (C y0 a w) := by
    simpa only [FiberBundle.extend_apply_self, ccs, hKp, a89,
      hconn, K, c, y0, e] using! d7
  have heq : (fun q ↦ D.jW q (aaf p u q)
      (aaf p v q) (aaf p w q) (aaf p z q)) =ᶠ[𝓝 p]
      (fun q ↦ g.inner q (K q) (aaf p w q)) := by
    filter_upwards [e.open_source.mem_nhds hsrc] with q hq
    have hR := mkh F jo T b hb ko p s hs
      (e q) (e.map_source hq) u v z
    have hR' : D.curvature q (aaf p u q) (aaf p v q)
        (aaf p z q) = K q := by
      dsimp only at hR
      rw [e.left_inv hq] at hR
      exact hR
    change g.inner q (D.curvature q (aaf p u q)
      (aaf p v q) (aaf p z q)) (aaf p w q) = _
    rw [hR']
  have zcA : mvfderiv (𝓡 n)
      (fun q ↦ D.jW q (aaf p u q) (aaf p v q)
        (aaf p w q) (aaf p z q)) p a =
      g.inner p (C y0 a (φ y0) + fderiv ℝ φ y0 a) w +
        g.inner p (φ y0) (C y0 a w) := by
    rw [mvfderiv, heq.mfderiv_eq]
    exact aMg
  have hR (U V W Z : E) : D.jW p U V W Z =
      g.inner p (ccr C y0 U V Z) W :=
    congrArg (fun ξ : E ↦ g.inner p ξ W)
      (zcy F jo T b hb ko p s hs U V Z)
  have h := zcx D p a u v w z
  rw [zcA] at h
  simp only [hconn, hR] at h
  rw [h]
  change _ = g.inner p (f2d («E» := E) C y0 a u v z) w
  simp only [f2d, eXN,
    map_sub, map_add, sub_apply, add_apply, φ]
  let r0 := g.inner p (C y0 a (ccr C y0 u v z)) w
  let r1 := g.inner p (fderiv ℝ φ y0 a) w
  let r2 := g.inner p (ccr C y0 u v z) (C y0 a w)
  let r3 := g.inner p (ccr C y0 (C y0 a u) v z) w
  let r4 := g.inner p (ccr C y0 u (C y0 a v) z) w
  let r5 := g.inner p (ccr C y0 u v (C y0 a z)) w
  change r0 + r1 + r2 - r3 - r4 - r2 - r5 = r1 + r0 - r5 - r3 - r4
  ring
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem zcv {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (a u v w z : E) :
    let D := F.connection (T - s ^ 2)
    D.j7 D.wX p ![a, u, v, w, z] +
      D.j7 D.wX p ![u, v, a, w, z] +
      D.j7 D.wX p ![v, a, u, w, z] = 0 := by
  dsimp only
  let y0 := (chartAt E p) p
  let C : E → E →L[ℝ] E →L[ℝ] E := fun y ↦
    a36 (aqy F T p) (s, y)
  have hy : y0 ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hC := qhv F T b hb ko p s hs y0 hy
  have hG : DifferentiableAt ℝ (aqy F T p) (s, y0) :=
    ((bGy F T b hb ko p).contDiffAt
    ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds ⟨hs, hy⟩)).differentiableAt (by simp)
  have hsym (U V : E) : C y0 U V = C y0 V U :=
    fQv (aqy F T p) (s, y0) hG
      (Filter.Eventually.of_forall (fun q A B ↦ f1Z F T p q A B)) U V
  have h := zcB C y0 hC hsym a u v z
  have hp := congrArg (fun ξ : E ↦ (F.metric (T - s ^ 2)).inner p ξ w) h
  simp only [map_add, add_apply, map_zero, zero_apply] at hp
  rw [mmf F jo T b hb ko p s hs,
    mmf F jo T b hb ko p s hs,
    mmf F jo T b hb ko p s hs]
  exact hp
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem gMD
    {V : Type*} [Qe V] [Qi ℝ V]
    (p : M) (f : M → V) (y u : E) (hy : y ∈ (chartAt E p).target)
    (hf : Qm (𝓡 n) (𝓘(ℝ, V)) f ((chartAt E p).symm y)) :
    mvfderiv (𝓡 n) f ((chartAt E p).symm y)
        (aaf p u ((chartAt E p).symm y)) =
      fderiv ℝ (fun z ↦ f ((chartAt E p).symm z)) y u := by
  rw [aUn p u y hy]
  have h := mfderiv_comp y hf
    ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt_symm hy)
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L ↦ L u) h).symm
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y40 {g : RiemannianMetric n M} (D : aO g)
    (f : M → ℝ) (p q : M) (hq : q ∈ (chartAt E p).source)
    (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (chartAt E p).source)
    (u v : E) (A : E →L[ℝ] E)
    (hA : ∀ w : E, D.connection (aaf p w) q (aaf p u q) =
      aaf p (A w) q) :
    let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
    D.k8 f q (aaf p u q) (aaf p v q) =
      fderiv ℝ (fderiv ℝ φ) ((chartAt E p) q) u v -
        fderiv ℝ φ ((chartAt E p) q) (A v) := by
  dsimp only
  let e := chartAt E p
  let φ : E → ℝ := fun y ↦ f (e.symm y)
  let P : M → E →L[ℝ] ℝ := fun x ↦ fderiv ℝ φ (e x)
  let X := aaf p u q
  let V := aaf p v q
  let c := ey8 p q V
  have hφ : ContDiffOn ℝ ∞ φ e.target :=
    (hf.comp contMDiffOn_chart_symm (fun y hy ↦ e.map_target hy)).contDiffOn
  have hDφ := hφ.fderiv_of_isOpen e.open_target (m := ∞) (by simp)
  have hP : ContMDiffOn (𝓡 n) (𝓘(ℝ, E →L[ℝ] ℝ)) ∞ P e.source :=
    hDφ.contMDiffOn.comp contMDiffOn_chart (fun x hx ↦ e.map_source hx)
  have hPd := (hP.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcd := (iFv p q hq V).mdifferentiableAt (by simp)
  have hcv : c q = v := iFx p q hq v
  have fO (x : M) (hx : x ∈ e.source) (w : E) :
      mvfderiv (𝓡 n) f x (aaf p w x) = P x w := by
    have hfx : MDifferentiableAt (𝓡 n) (𝓘(ℝ, ℝ)) f (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact (hf.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have h := gMD p f (e x) w (e.map_source hx) hfx
    rwa [e.left_inv hx] at h
  have heq : (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E V x)) =ᶠ[𝓝 q]
      (fun x ↦ P x (c x)) := by
    filter_upwards [e.open_source.mem_nhds hq] with x hx
    rw [← iFw p q x V hx]
    exact fO x hx (c x)
  have hder : mvfderiv (𝓡 n)
      (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E V x)) q X =
        P q (mvfderiv (𝓡 n) c q X) + mvfderiv (𝓡 n) P q X v := by
    rw [mvfderiv, heq.mfderiv_eq]
    change mvfderiv (𝓡 n) (fun x ↦ P x (c x)) q X = _
    rw [j3z P c q hPd hcd X, hcv]
  have eL3 : mvfderiv (𝓡 n) P q X = fderiv ℝ (fderiv ℝ φ) (e q) u := by
    have h8o : MDifferentiableAt (𝓡 n) (𝓘(ℝ, E →L[ℝ] ℝ)) P (e.symm (e q)) := by
      rwa [e.left_inv hq]
    have h := gMD p P (e q) u (e.map_source hq) h8o
    rw [e.left_inv hq] at h
    have acP : (fun y ↦ P (e.symm y)) =ᶠ[𝓝 (e q)] fderiv ℝ φ := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hq)] with y hy
      exact congrArg (fderiv ℝ φ) (e.right_inv hy)
    exact h.trans (congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L u)
      (acP.fderiv_eq (𝕜 := ℝ)))
  change mvfderiv (𝓡 n)
      (fun x ↦ mvfderiv (𝓡 n) f x (FiberBundle.extend E V x)) q
      (FiberBundle.extend E X q) -
      mvfderiv (𝓡 n) f q (D.connection (FiberBundle.extend E V)
        q (FiberBundle.extend E X q)) = _
  rw [FiberBundle.extend_apply_self, hder,
    j3b D p q hq X A hA v, fO q hq, map_add, eL3]
  ring
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mly {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hpO : p ∈ O)
    (hf : Qd (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O) :
    ∃ H : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ U V : E, (F.connection (T - s ^ 2)).k8 f p U V = H U V := by
  let e := chartAt E p
  let φ : E → ℝ := fun y ↦ f (e.symm y)
  let y0 := e p
  let V := e.target ∩ e.symm ⁻¹' O
  have he : Qd (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage e.open_target hO
  have hy : y0 ∈ V := ⟨e.map_source (mem_chart_source E p), by
    change e.symm (e p) ∈ O
    rwa [e.left_inv (mem_chart_source E p)]⟩
  have hφ : Qj ℝ ∞ φ V :=
    (hf.comp (he.mono Set.inter_subset_left) (fun y hy ↦ hy.2)).contDiffOn
  have hD : Qz ℝ (fderiv ℝ φ) y0 :=
    (((hφ.contDiffAt (hV.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp))
  let C := a36 (aqy F T p) (s, y0)
  let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ) y0 -
    (ContinuousLinearMap.compL ℝ E E ℝ (fderiv ℝ φ y0)).comp C
  refine ⟨H, ?_⟩
  intro U W
  have hd : fderiv ℝ (fun y ↦ fderiv ℝ φ y W) y0 U =
      fderiv ℝ (fderiv ℝ φ) y0 U W := by
    have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const W y0)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L U) h.fderiv
  rw [gAk (F.connection (T - s ^ 2)) f p O hO hpO hf U W]
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y W) y0 U -
    fderiv ℝ φ y0 ((F.connection (T - s ^ 2)).connection (aaf p W) p U) = H U W
  rw [hd, ← eXD F T b hb ko p s hs U W]
  rfl
theorem mkg {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (f : M → ℝ) (O : Set M) (hO : IsOpen O) (hpO : p ∈ O)
    (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O) {ι : Type*} [Fintype ι] :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, (F.connection (T - s ^ 2)).k8 f p (e i) (e i)) =
        (F.connection (T - s ^ 2)).laplacian f p := by
  obtain ⟨H, hH⟩ := mly F T b hb ko p s hs f O hO hpO hf
  letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace (𝓡 n) : M → Type _) p
  let L : TangentSpace (𝓡 n) p →ₗ[ℝ] TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ := {
    toFun := fun v ↦ (H v).toLinearMap
    map_add' := by intro v w; ext z; exact congrArg (fun B : E →L[ℝ] ℝ ↦ B z) (H.map_add v w)
    map_smul' := by intro c v; ext z; exact congrArg (fun B : E →L[ℝ] ℝ ↦ B z) (H.map_smul c v)
  }
  let B : TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ :=
    ((LinearMap.toContinuousLinearMap : (TangentSpace (𝓡 n) p →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
      (TangentSpace (𝓡 n) p →L[ℝ] ℝ)).toLinearMap.comp L).toContinuousLinearMap
  intro e
  have h := fiu B e ((F.metric (T - s ^ 2)).orthonormalBasis p)
  change (∑ i, H (e i) (e i)) =
    ∑ j, H ((F.metric (T - s ^ 2)).orthonormalBasis p j)
      ((F.metric (T - s ^ 2)).orthonormalBasis p j) at h
  change (∑ i, (F.connection (T - s ^ 2)).k8 f p (e i) (e i)) =
    ∑ j, (F.connection (T - s ^ 2)).k8 f p
      ((F.metric (T - s ^ 2)).orthonormalBasis p j)
      ((F.metric (T - s ^ 2)).orthonormalBasis p j)
  exact (Finset.sum_congr rfl (fun i _ ↦ hH (e i) (e i))).trans
    (h.trans (Finset.sum_congr rfl (fun j _ ↦ hH _ _)).symm)
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
def deJ {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (γ : ℝ → M) (P : ∀ t, Qc (𝓡 n) (γ t)) (s : ℝ) : Prop :=
  ∀ p : M, γ s ∈ (chartAt E p).source →
    let y : ℝ → E := fun t ↦ (chartAt E p) (γ t)
    let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (P t)
    Qx v (c3C (aqy F T p)
      (s, y s) (deriv y s) (v s)) s
theorem mkF {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P : ∀ t, Qc (𝓡 n) (γ t))
    (K U : Set ℝ) (H : agB (n := n) K γ P)
    (hU : IsOpen U) (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : Qq (𝓡 n) M)) U)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (heq : ∀ w : Qc (𝓡 n) (γ s),
      (F.metric (T - s ^ 2)).inner (γ s)
        (ajM F (fun r ↦ T - r ^ 2) γ P K H s) w =
        -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) w) :
    deJ F T γ P s := by
  intro p hp
  let V := U ∩ γ ⁻¹' (chartAt E p).source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU (chartAt E p).open_source
  have hq : ∀ t ∈ V, γ t ∈ (chartAt E p).source := fun _ ht ↦ ht.2
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (P t)
  have hv := fpZ p γ P V (hP.mono Set.inter_subset_left) hq
  exact y55 F T b hb ko p γ P K V H
    hV (hγ.mono Set.inter_subset_left) hq v hv
    (fun t ht ↦ bms p (γ t) (P t) ht.2.2)
    s hs ⟨hsU, hp⟩ hKd htime heq
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem mkx {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (γ : ℝ → M) (P : ∀ t, Qc (𝓡 n) (γ t))
    (K U : Set ℝ) (H : agB (n := n) K γ P)
    (hU : IsOpen U) (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hP : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : Qq (𝓡 n) M)) U)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (heq : deJ F T γ P s) (w : Qc (𝓡 n) (γ s)) :
    (F.metric (T - s ^ 2)).inner (γ s)
      (ajM F (fun r ↦ T - r ^ 2) γ P K H s) w =
      -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) w := by
  let p := γ s
  let e := chartAt E p
  let V := U ∩ γ ⁻¹' e.source
  have hV : IsOpen V := hγ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hsV : s ∈ V := ⟨hsU, mem_chart_source E p⟩
  have hq : ∀ t ∈ V, γ t ∈ e.source := fun _ ht ↦ ht.2
  let y : ℝ → E := fun t ↦ e (γ t)
  let v : ℝ → E := fun t ↦ mfderiv (𝓡 n) (𝓡 n) e (γ t) (P t)
  have hv := fpZ p γ P V (hP.mono Set.inter_subset_left) hq
  have ck2 : ∀ t ∈ V, aaf p (v t) (γ t) = P t :=
    fun t ht ↦ bms p (γ t) (P t) ht.2
  have hpull := fp6 F T b hb ko p γ P K V H
    hV (hγ.mono Set.inter_subset_left) hq v hv (fun t ht ↦ ck2 t ht.2)
    s hs hsV hKd htime
  have hd : deriv v s = c3C (aqy F T p)
      (s, y s) (deriv y s) (v s) := (heq p hsV.2).deriv
  rw [hd] at hpull
  let wc : E := mfderiv (𝓡 n) (𝓡 n) e (γ s) w
  have hw : aaf p wc (γ s) = w :=
    bms p (γ s) w hsV.2
  have hpair := mkG F T b hb ko p s htime
    (y s) (e.map_source hsV.2) (deriv y s) (v s) wc
  have hconn := een F T b hb ko p s htime
    (y s) (e.map_source hsV.2) (deriv y s) (v s)
  dsimp only [y] at hpair hconn
  rw [e.left_inv hsV.2] at hpair hconn
  rw [← hconn, hw, ck2 s hsV] at hpair
  rw [hpull]
  change (F.metric (T - s ^ 2)).inner (γ s)
    ((mfderiv (𝓡 n) (𝓡 n) e (γ s)).inverse (_ + _)) w = _
  rw [map_add]
  exact hpair
theorem deJ.congr {J : Set ℝ} {F : bY n M J} {T s : ℝ}
    {γ : ℝ → M} {P Q : ∀ t, Qc (𝓡 n) (γ t)}
    (h : deJ F T γ P s) (heq : ∀ᶠ t in 𝓝 s, P t = Q t) :
    deJ F T γ Q s := by
  intro p hp
  have hv : (fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (P t)) =ᶠ[𝓝 s]
      (fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (Q t)) := by
    filter_upwards [heq] with t ht
    rw [ht]
  have hd := (h p hp).congr_of_eventuallyEq hv.symm
  simpa only [hv.eq_of_nhds] using hd
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5S {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (p : M) (s : ℝ) (v w : E) :
    aqy F T p (s, (chartAt E p) p) v w =
      (F.metric (T - s ^ 2)).inner p v w := by
  have hy := (chartAt E p).map_source (mem_chart_source E p)
  change (F.metric (T - s ^ 2)).inner ((chartAt E p).symm ((chartAt E p) p))
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm ((chartAt E p) p) v)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p).symm ((chartAt E p) p) w) = _
  rw [← aUn p v ((chartAt E p) p) hy,
    ← aUn p w ((chartAt E p) p) hy,
    (chartAt E p).left_inv (mem_chart_source E p), ccs, ccs]
set_option backward.isDefEq.respectTransparency false in
theorem y5T {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (v w : E) :
    let C := a36 (aqy F T p)
    let P : E → E →L[ℝ] ℝ := fun y ↦
      (fderiv ℝ (a3n F T p) (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let y0 := (chartAt E p) p
    fderiv ℝ P y0 v w - P y0 (C (s, y0) v w) =
      (F.connection (T - s ^ 2)).k8 (F.connection (T - s ^ 2)).aF p v w := by
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (chartAt E p).open_target
  have hz : (s, (chartAt E p) p) ∈ Ω :=
    ⟨hs, (chartAt E p).map_source (mem_chart_source E p)⟩
  have hR := dGm F jo T b hb ko p
  have hRa := (hR.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hi : ContMDiff (𝓡 n) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun q : M ↦ (T - s ^ 2, q)) := contMDiff_const.prodMk contMDiff_id
  have dEj := (jo.azp n M J F).comp
    (hi.contMDiffOn (s := (chartAt E p).source))
    (fun q _ ↦ ⟨ko (fp0 T hb hs), Set.mem_univ q⟩)
  have hscalar : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞
      (F.connection (T - s ^ 2)).aF (chartAt E p).source := by
    convert! dEj using 1
  dsimp only
  rw [y5U _ Ω hΩ hR s _ hz,
    qe7 _ _ p hscalar]
  rw [← b4S (a3n F T p) s ((chartAt E p) p) hRa,
    eQP, eXD F T b hb ko p s hs]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem y5V {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (u v w : E) :
    let C := a36 (aqy F T p)
    let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
      fderiv ℝ (aqy F T p) (s, y) (1, 0)
    let y0 := (chartAt E p) p
    fderiv ℝ H y0 u v w - H y0 (C (s, y0) u v) w - H y0 v (C (s, y0) u w) =
      4 * s * aOD (F.connection (T - s ^ 2)) p u v w := by
  dsimp only
  rw [j21 F jo T b hb ko p s hs,
    j22 F T b hb ko p s hs,
    j22 F T b hb ko p s hs,
    j23 jo]
  simp only [eQP,
    eXD F T b hb ko p s hs]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem y5W {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (u v w : E) :
    let C := a36 (aqy F T p)
    let z := (s, (chartAt E p) p)
    ((F.connection (T - s ^ 2)).curvature p u v w : E) =
      fderiv ℝ C z (0, u) v w - fderiv ℝ C z (0, v) u w +
        C z u (C z v w) - C z v (C z u w) := by
  let C := a36 (aqy F T p)
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (chartAt E p).open_target
  have hz : (s, (chartAt E p) p) ∈ Ω :=
    ⟨hs, (chartAt E p).map_source (mem_chart_source E p)⟩
  have hC : DifferentiableAt ℝ C (s, (chartAt E p) p) :=
    ((dCx (aqy F T p) Ω hΩ
      (bGy F T b hb ko p)
      (fun z hz a ha ↦ bUs F T p z hz.2 a ha)).contDiffAt
        (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have h := y5X F jo T b hb ko p s hs u v w
  change ((F.connection (T - s ^ 2)).curvature p u v w : E) =
    fderiv ℝ (fun y ↦ C (s, y) v w) ((chartAt E p) p) u -
      fderiv ℝ (fun y ↦ C (s, y) u w) ((chartAt E p) p) v +
      C (s, (chartAt E p) p) u (C (s, (chartAt E p) p) v w) -
      C (s, (chartAt E p) p) v (C (s, (chartAt E p) p) u w) at h
  rw [qe8 C s _ u v w hC,
    qe8 C s _ v u w hC] at h
  exact h
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b : ℝ} {p : adA F T a b}
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y4T (V : aqx F T a b p) (x0 : M) :
    let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
    let Ω := V.awH ∩ H ⁻¹' (chartAt E x0).source
    let U := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
    let v : ℝ → E := fun r ↦ deriv (fun u ↦ (chartAt E x0) (V.wJ r u)) 0
    IsOpen U ∧
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U ∧
      (∀ r ∈ U, V.ac1 r ∈ (chartAt E x0).source) ∧
      ContDiffOn ℝ ∞ v U ∧
      ∀ r ∈ U, aaf x0 (v r) (V.ac1 r) = atq V r := by
  let H : ℝ × ℝ → M := fun z ↦ V.wJ z.1 z.2
  let Ω := V.awH ∩ H ⁻¹' (chartAt E x0).source
  let U := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let f : ℝ × ℝ → E := fun z ↦ (chartAt E x0) (H z)
  let v : ℝ → E := fun r ↦ deriv (fun u ↦ f (r, u)) 0
  have hH : ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hΩ : IsOpen Ω := hH.continuousOn.isOpen_inter_preimage V.aKW
    (chartAt E x0).open_source
  have hf : ContDiffOn ℝ ∞ f Ω :=
    (contMDiffOn_chart.comp (hH.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have hi : ContDiff ℝ ∞ (fun r : ℝ ↦ (r, (0 : ℝ))) :=
    contDiff_id.prodMk contDiff_const
  have hbase : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    hH.comp hi.contMDiff.contMDiffOn (fun r hr ↦ hr.1)
  have hv : ContDiffOn ℝ ∞ v U :=
    (y4U f Ω hΩ hf).comp hi.contDiffOn (fun r hr ↦ hr)
  refine ⟨hΩ.preimage hi.continuous, hbase, fun r hr ↦ hr.2, hv, ?_⟩
  intro r hr
  have hsmooth : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (V.wJ r) 0 :=
    (hH.contMDiffAt (V.aKW.mem_nhds hr.1)).comp 0
      ((contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt)
  have hd : HasDerivAt (fun u ↦ (chartAt E x0) (V.wJ r u)) (v r) 0 :=
    (d4W f r 0
      ((hf.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp))).differentiableAt.hasDerivAt
  exact bOK x0 (V.wJ r) 0 (v r) hr.2
    (hsmooth.mdifferentiableAt (by simp)) hd
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y5l
    (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (A : apa F T iE p) (Z W : Qc (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    f1h (A.cKE Z b hb hmax)
      (aTj (bGx A Z W b hb hmax).toaqx)
      (((congrFun (A.aFA Z b hb hmax) 0).trans (A.bfQ Z)).symm ▸
        ((2 : ℝ) • W)) := by
  let V := (bGx A Z W b hb hmax).toaqx
  obtain ⟨E⟩ := qeC V
  obtain ⟨D, hD⟩ := qeB iE aaJ hmax ko
    (A.cKE Z b hb hmax).path V E
  have hzero : (0 : ℝ) ∈ abF 0 b := by
    simp only [abF, Real.sqrt_zero, Set.mem_Icc, le_refl, true_and]
    exact Real.sqrt_nonneg b
  have hv : (D.cCV 0 : Qa ℝ (Fin n)) = (2 : ℝ) • W :=
    (hD 0 hzero).trans (y5m A Z W b hb hmax E)
  refine ⟨D, ?_⟩
  have hcast (x y : M) (h : x = y) (v : Qc (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  dsimp only
  simp only [hcast]
  exact (congrArg (fun s : ℝ ↦ (D.cCV s : Qa ℝ (Fin n)))
    Real.sqrt_zero).trans hv
end PoincareMT.xT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.je
theorem xDB
    (P : aqZ.{u})
    {F : kW.{u}} (ab5 : ai7 F)
    {origin scale c : ℝ} {U : Set (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hc : 0 < c) (O : adG F)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (htH : origin + c / scale < O.H)
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    (ana : ∀ x ∈ U, ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).acu) :
    ∃ d : ℝ, c < d ∧ origin + d / scale < O.H ∧
      ∃ e' : rJ F (F.slice origin) origin scale (Ico 0 d) U,
        (∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
          e'.forward s hs' x = e.forward s hs x) ∧
        ∀ (hd : c ∈ Ico 0 d) x,
          e'.forward c hd x = (F.event (origin + c / scale) hT).abT.map
            (((F.event (origin + c / scale) hT).abr
              ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)) := by
  have htime := F.aiI hT
  obtain ⟨b, htb, hbH, hfree⟩ := rH.dpK F htime htH
  let d := (b - origin) * scale
  have lB : origin + d / scale = b := by
    dsimp only [d]
    rw [mul_div_cancel_right₀ _ e.iO.ne']
    ring
  have hcd : c < d := by
    have h := (div_lt_iff₀ e.iO).mp (show c / scale < b - origin by linarith)
    simpa only [d, mul_comm] using h
  have hpost : Ico (origin + c / scale) (origin + d / scale) ⊆ F.vO := by
    rw [lB]
    intro t ht
    exact O.adn ⟨(F.ao7 htime).trans ht.1, ht.2.trans hbH⟩
  have xFC : Disjoint F.lG (Ioo (origin + c / scale) (origin + d / scale)) := by
    rw [lB]
    exact hfree.mono_right Ioo_subset_Ioc_self
  obtain ⟨e', same, endpoint⟩ := rH.pob e hU hc hcd hT
    (rH.fk9 P F ab5 hT) hpost xFC r hr hr' ana
  refine ⟨d, hcd, by rwa [lB], e', same, ?_⟩
  intro hd x
  exact endpoint x
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
noncomputable def ddE {K : agd}
    (p : afC K) : ℝ :=
  aPZ p + 4 * wO (p.i + 1) *
    Real.sqrt (wO (p.i + 1))
theorem exv {K : agd}
    (p : afC K) : 0 < ddE p := by
  have hH : 0 < wO (p.i + 1) :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans_le (bro _)
  unfold ddE aPZ
  positivity
structure dqM (S : afB.{u})
    (p : afC S.constants) (rho : ℝ) where
  bXV : ℝ
  cvc : 0 < bXV
  l0S : bXV ≤ rho ^ 2 / 12
  jUU : bXV ≤ rho ^ 2 / 4
  ixi : ddE p < rho ^ 2 / (16 * Real.sqrt bXV)
  c : ℝ
  c_pos : 0 < c
  theta : ℝ
  fYa : 1 / 2 < theta
  theta_one : theta < 1
  fYh : ddE p / Real.sqrt bXV <
    -(c / 2) * (Real.log (1 - theta) + Real.log 2)
  mu : ℝ
  cJD : 0 < mu
  A : ℝ
  A_pos : 0 < A
  gIf : S.n5.s9.radius + 5 < A / 2
  fYg : ddE p / Real.sqrt bXV < mu * A ^ 2 / 4
  eta : ℝ
  aIP : 0 < eta
  yja : eta ≤ 1 / 2
  jUH : ∀ (F : kW.{u}) (_hinitial : F.n5 = S.n5)
      (model : anL F.n5),
    HEq model S.apM.agW.flow →
    ∀ (t : ℝ) (J : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (chart : cZ → (F.slice t).carrier),
    atT F model A eta e chart → ∀ hzero : (0 : ℝ) ∈ J,
    ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
    ∀ x ∈ F.n5.metric.ball 0 A, ∀ v : cZ,
      mu * a6Z e chart 0 hzero x v v ≤
        a6Z e chart s hs x v v
  gIg : ∀ (F : kW.{u}) (_hinitial : F.n5 = S.n5)
      (model : anL F.n5),
    HEq model S.apM.agW.flow →
    ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
      (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (initial : asT F t hT i A),
    atT F model A eta e initial.chart →
    0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
    ∀ x ∈ F.n5.metric.ball 0 A,
      c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
        (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
          (e.forward s hs (initial.chart x))
theorem jUT (S : afB.{u})
    (p : afC S.constants) {rho : ℝ} (jD : 0 < rho) :
    Nonempty (dqM S p rho) := by
  obtain ⟨a, ha, l0m, dOG, yjb⟩ :=
    yiF jD (exv p).le
  obtain ⟨c, hc, apU, htop⟩ := yjc S.apM
  obtain ⟨theta, kF, hone, avZ⟩ := htop (ddE p / Real.sqrt a)
  have lX : 0 ≤ theta := by linarith
  obtain ⟨mu, hmu, d7⟩ :=
    yjd S.apM lX hone
  obtain ⟨A, hA, adr, kH⟩ := yiG hmu
    (ddE p / Real.sqrt a) (S.n5.s9.radius + 5)
  obtain ⟨eta, jh, a5R, hscalar⟩ :=
    jUk S.apM hc hone hA apU
  refine ⟨{
    bXV := a
    cvc := ha
    l0S := l0m
    jUU := dOG
    ixi := yjb
    c := c
    c_pos := hc
    theta := theta
    fYa := kF
    theta_one := hone
    fYh := avZ
    mu := mu
    cJD := hmu
    A := A
    A_pos := hA
    gIf := adr
    fYg := kH
    eta := eta
    aIP := jh
    yja := a5R
    jUH := ?_
    gIg := hscalar
  }⟩
  intro F z5 model oq t J U e chart mK hzero s hs hst x hx v
  exact d7 F z5 model oq t A eta J U e chart mK jh a5R
    hzero s hs hst x hx v
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem fm5
    {F : kW.{u}} (O : adG F)
    {t c theta A eta : ℝ} (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    (lX : 0 < theta) (hA : F.n5.s9.radius + 5 < A)
    (htH : t < O.H)
    (hbound : ∀ (J : Set ℝ) (U : Set (F.slice t).carrier)
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (initial : asT F t hT i A),
      atT F O.anT A eta e initial.chart →
      ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)))
    (aSc : bJn F O t hT i A eta theta) :
    ∀ y ∈ ((F.event t hT).caps i).carrier,
      c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF y := by
  have agt : 0 < A := by linarith [F.n5.s9.radius_pos]
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  let U := (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)
  have hcap : ((F.event t hT).caps i).carrier ⊆ U := by
    intro y hy
    have o9 := ((F.event t hT).caps i).bTI hy
    change (F.metric t).edist ((F.event t hT).caps i).tip y <
      ENNReal.ofReal (A * F.parameters.h t)
    apply o9.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos agt hh)).mpr
    nlinarith
  have ahL {J : Set ℝ}
      (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
      (initial : asT F t hT i A)
      (comparison : atT F O.anT A eta e initial.chart)
      (hzero : (0 : ℝ) ∈ J)
      (aro : ∀ h y, y ∈ U → HEq (e.forward 0 h y) y) :
      ∀ y ∈ U, c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF y := by
    intro y hy
    have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
      comparison.choose_spec.2.2.2.1
    obtain ⟨z, hz, rfl⟩ := himage.symm ▸ hy
    have aar := hbound J U e initial comparison 0 hzero lX.le z hz
    have he : (⟨t + 0 / ((F.parameters.h t)⁻¹ ^ 2), e.forward 0 hzero (initial.chart z)⟩ :
        Σ s, (F.slice s).carrier) = ⟨t, initial.chart z⟩ :=
      Sigma.ext (by simp) (aro hzero (initial.chart z) hy)
    have hscalar := congrArg
      (fun q : Σ s, (F.slice s).carrier => (F.connection q.1).aF q.2) he
    change (F.connection (t + 0 / ((F.parameters.h t)⁻¹ ^ 2))).aF
      (e.forward 0 hzero (initial.chart z)) = (F.connection t).aF (initial.chart z)
      at hscalar
    rw [hscalar] at aar
    simpa only [sub_zero, mul_one] using aar
  intro y hy
  rcases aSc with ⟨e, initial, comparison, aro⟩ |
    ⟨aKV, fhI, _, _, e, initial, comparison, aro, _⟩
  · exact ahL e initial comparison
      ⟨le_rfl, lKO htH hh lX⟩ aro y (hcap hy)
  · exact ahL e initial comparison
      ⟨le_rfl, div_pos (sub_pos.mpr fhI) (sq_pos_of_pos hh)⟩ aro y (hcap hy)
theorem pMA {g0 : k5}
    (P : bTO.{u} g0) {c theta A : ℝ}
    (hc : 0 < c) (lX : 0 < theta) (chP : theta < 1)
    (hA : g0.s9.radius + 5 < A)
    (apU : ∀ s ∈ Ico 0 P.agW.flow.base.lifetime, ∀ x : cZ,
      c / (1 - s) ≤ (P.agW.flow.connection s).aF x) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / 2 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (O : adG F), HEq O.anT P.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6),
      t < O.H → bJn F O t hT i A eta theta →
      ∀ y ∈ ((F.event t hT).caps i).carrier,
        c / (2 * (F.parameters.h t) ^ 2) ≤ (F.connection t).aF y := by
  have agt : 0 < A := by linarith [g0.s9.radius_pos]
  obtain ⟨eta, jh, a5R, hbound⟩ :=
    jUk P hc chP agt apU
  refine ⟨eta, jh, a5R, ?_⟩
  intro F z5 O oq t hT hn i htH aSc
  have hh : 0 < F.parameters.h t :=
    F.parameters.h_pos t (F.ao7 (F.aiI hT))
  exact fm5 O hT i lX (z5.symm ▸ hA) htH
    (fun J U e initial comparison =>
      hbound F z5 O.anT oq t hT hn i J U e initial comparison hh) aSc
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.M45
theorem yoO :
    ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ 1 / 200 →
      ∃ beta : ℝ, 0 < beta ∧ beta < 1 / 2 ∧ fXQ.{u} epsilon beta := by
  intro epsilon hepsilon _hsmall
  by_contra hnot
  obtain ⟨S, d, hd, hlim⟩ := yqB hepsilon hnot
  have hsmooth (n : ℕ) : akJ epsilon
      ((S.input n).chO (S.input n).aG7.coordinate (S.time n)) :=
    p0V hepsilon (S.beta_pos n)
      (by linarith [S.iBz n]) (S.eWn n) (S.input n)
      (S.fnh n).le (S.time n) (S.agF n)
  have hzero := yp6
    (fun n => ⟨(S.agF n).1.le, (S.agF n).2⟩) hsmooth S.bTh
    (S.yqs hepsilon hd hlim) ⌊epsilon⁻¹⌋₊
  have atw : epsilon ^ 2 / 2 ≤ (0 : ℝ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero
      (Eventually.of_forall (fun n => (S.bad n).le))
  linarith [sq_pos_of_pos hepsilon]
end PoincareMT.M45
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
noncomputable def bAX.w0h
    {g0 : k5} {A : brj g0}
    (G : bAX A) (P : kD.{0}) :
    ao0 g0 where
  lifetime := A.time
  ayl := A.af7
  flow := G.cB0 P
  aPW := G.lQi P
  b6J := G.lQj P
  bf1 := by
    intro T0 _hT0 dpT
    refine ⟨A.apC 0, (A.bound_pos 0).le, ?_⟩
    intro t ht x
    exact G.jQw P ⟨ht.1, ht.2.trans_lt dpT⟩ x
theorem w0i (P : byI)
    (g0 : k5) :
    ∃ F : ao0 g0,
      (∀ t ∈ Ico 0 F.lifetime, mC (F.flow.metric t)) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ t ∈ Ico 0 F.lifetime, ∀ x : cZ,
        |(F.flow.connection t).iQ x| ≤ K := by
  obtain ⟨E0⟩ := jO0 g0
  obtain ⟨A⟩ := w0j P g0 E0
  obtain ⟨G⟩ := w0k A P.curvature
  refine ⟨G.w0h P.curvature, ?_, A.apC 0, A.bound_pos 0, ?_⟩
  · exact fun _ ht => G.lP8 P.curvature ht
  · exact fun _ ht x => G.jQw P.curvature ht x
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.byP
variable {g0 : k5} {F : ao0 g0} {S : ℝ}
  (L : byP F S) (P : byI)
  (E0 : aHV g0) {B : ℝ} (hS : 0 < S) (hSF : S ≤ F.lifetime) (hB : 0 < B)
  (kL : ∀ t ∈ Ico 0 S, ∀ x : cZ,
    (F.flow.connection t).iQ x ≤ B)
theorem wZH
    (D : aO (L.metric P.curvature E0 hS hSF hB kL)) :
    ∃ τ K : ℝ, 0 < τ ∧ 0 < K ∧
      ∃ H : bY 3 cZ (Ico 0 τ),
        H.metric 0 = L.metric P.curvature E0 hS hSF hB kL ∧
          HEq (H.connection 0) D ∧
          (∀ t ∈ Ico 0 τ, mC (H.metric t)) ∧
          ∀ t ∈ Ico 0 τ, ∀ x : cZ,
            |(H.connection t).iQ x| ≤ K := by
  obtain ⟨A⟩ := L.wZO P E0 hS hSF hB kL
  obtain ⟨H, oC, hD, hcomplete, kq⟩ := A.wZP D P.curvature
    (L.wZQ P.curvature E0 hS hSF hB kL)
  exact ⟨A.time, A.apC 0, A.af7, A.bound_pos 0,
    H, oC, hD, hcomplete, kq⟩
end PoincareMT.nD.byP
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
set_option maxHeartbeats 2400000 in
theorem wQF
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∃ lambda C : ℝ, 0 < lambda ∧ 0 ≤ C ∧
      ∀ {J J' : Set ℝ} (F : bY n U J) (F' : bY n U J')
        (R R' : ℝ → U → FS n),
        (∀ t x u v w, R t x u v w = (F.connection t).curvature x u v w) →
        (∀ t x u v w, R' t x u v w = (F'.connection t).curvature x u v w) →
        ∀ p : U,
          let r := (extChartAt (𝓡 n) p).symm
          let H : ℝ × V n → FH n := fun z =>
            (F.metric z.1).inner (r z.2) - (F'.metric z.1).inner (r z.2)
          let A : ℝ × V n → FA n := fun z => CovariantDerivative.difference
            (F.connection z.1).connection (F'.connection z.1).connection (r z.2)
          let S := fun z : ℝ × V n => R z.1 (r z.2) - R' z.1 (r z.2)
          ∀ t ∈ interior (J ∩ J'),
            let B0 := (F.metric t).c7 r
            let B1 := (F'.metric t).c7 r
            (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B0 x‖ ≤ M) →
            (∀ x ∈ tsupport φ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j B1 x‖ ≤ M) →
            (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B0 x v v) →
            (∀ x ∈ tsupport φ, ∀ v, a * ‖v‖ ^ 2 ≤ B1 x v v) →
            deriv (fun s => (∑ i, ∫ x, (φ x * qH (H (s, x)) i) ^ 2) +
              (∑ i, ∫ x, (φ x * qA (A (s, x)) i) ^ 2) +
              (∑ i, ∫ x, (φ x * qS (S (s, x)) i) ^ 2)) t ≤
              C * (∫ x in tsupport φ, (∑ i, qH (H (t, x)) i ^ 2) +
                (∑ i, qA (A (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2)) -
                (lambda / 2) * (∑ alpha : Fin dS, ∫ x, φ x ^ 2 *
                  ∑ j : Fin n, (fderiv ℝ (fun y => qS (S (t, y)) alpha) x
                    (EuclideanSpace.single j 1)) ^ 2) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  classical
  obtain ⟨lambda, CS, aaY, hCS, acn⟩ :=
    wQt U hU qH qA qS hφ hφc hφU ha M
  obtain ⟨CA, hCA, aeS⟩ := wQG
    U hU qH qA qS hφ.continuous hφc hφU ha M
  obtain ⟨CH, hCH, d7⟩ := wQH U hU qH qS
  obtain ⟨B, hB, aix⟩ := wQI
    (μ := volume) hU hφ.continuous hφc hφU
  let L := CA / (lambda / 8) + CA + 1 + CH
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let C := CS + B * L
  refine ⟨lambda, C, aaY, by dsimp [C]; positivity, ?_⟩
  intro J J' F F' R R' hR hR' p r H A S t ht B0 B1 hj0 hj1 he0 he1
  have hSr := acn F F' R R' hR hR' p t ht hj0 hj1 he0 he1
  have hAr := aeS F F' R R' hR hR' p t ht hj0 hj1 he0 he1
    (lambda / 8) (by positivity)
  have hHr := d7 p φ hφ.continuous hφc hφU F F' R R' hR hR' t ht
  let rho := fun x => (∑ i, qH (H (t, x)) i ^ 2) +
    (∑ i, qA (A (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2)
  let E := ∫ x, φ x ^ 2 * rho x
  let E0 := ∫ x in tsupport φ, rho x
  let D := ∑ alpha : Fin dS, ∫ x, φ x ^ 2 *
    ∑ j : Fin n, (fderiv ℝ (fun y => qS (S (t, y)) alpha) x (EuclideanSpace.single j 1)) ^ 2
  obtain ⟨hsH, hsA, hsS⟩ := fVj U hU
    qH qA qS F F' R R' hR hR' p
  have sO : ContinuousOn (fun x : V n => (t, x)) U :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hmap : MapsTo (fun x : V n => (t, x)) U ((J ∩ J') ×ˢ U) :=
    fun _ hx => ⟨interior_subset ht, hx⟩
  have hcH : ContinuousOn (fun x => qH (H (t, x))) U := hsH.continuousOn.comp sO hmap
  have hcA : ContinuousOn (fun x => qA (A (t, x))) U := hsA.continuousOn.comp sO hmap
  have hcS : ContinuousOn (fun x => qS (S (t, x))) U := hsS.continuousOn.comp sO hmap
  have hsq {d : ℕ} (f : V n → EuclideanSpace ℝ (Fin d)) (hf : ContinuousOn f U) :
      ContinuousOn (fun x => ∑ i, f x i ^ 2) U :=
    continuousOn_finsetSum _ (fun i _ =>
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
        hf).pow 2)
  have jD : ContinuousOn rho U := ((hsq _ hcH).add (hsq _ hcA)).add (hsq _ hcS)
  have hE : E ≤ B * E0 := aix rho jD (fun x _ => by dsimp [rho]; positivity)
  have hwc : HasCompactSupport (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwφ : tsupport (fun x => φ x ^ 2) ⊆ tsupport φ := by
    simpa only [pow_two] using tsupport_mul_subset_left (f := φ) (g := φ)
  have xO {d : ℕ} (f : V n → EuclideanSpace ℝ (Fin d))
      (hf : ContinuousOn f U) (hb : ∀ x ∈ tsupport φ, (∑ i, f x i ^ 2) ≤ rho x) :
      (∑ i, ∫ x, (φ x * f x i) ^ 2) ≤ E := by
    have hi := pta (μ := volume) (w := fun x => φ x ^ 2)
      (Finset.univ : Finset (Fin d))
      hU (hφ.continuous.pow 2).continuousOn hwc (hwφ.trans hφU)
      (fun x _ => sq_nonneg (φ x))
      (q := fun i x => f x i ^ 2) (g := rho)
      (fun i _ =>
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn
          hf).pow 2)
      jD (fun x hx => hb x (hwφ hx))
    simpa only [E, mul_pow] using hi
  have hHE : (∑ i, ∫ x, (φ x * qH (H (t, x)) i) ^ 2) ≤ E :=
    xO _ hcH (by
      intro x _
      have hA0 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (qA (A (t, x)) i))
      have hS0 := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg (qS (S (t, x)) i))
      dsimp only [rho]
      linarith)
  have hSE : (∑ i, ∫ x, (φ x * qS (S (t, x)) i) ^ 2) ≤ E :=
    xO _ hcS (by
      intro x _
      exact le_add_of_nonneg_left (add_nonneg
        (Finset.sum_nonneg (fun i _ => sq_nonneg (qH (H (t, x)) i)))
        (Finset.sum_nonneg (fun i _ => sq_nonneg (qA (A (t, x)) i)))))
  have wQJ := hHr.trans (add_le_add hHE (mul_le_mul_of_nonneg_left hSE hCH))
  have hd := ps7 U hU qH qA qS
    hφ.continuous hφc hφU F F' R R' hR hR' p t ht
  rw [hd.deriv]
  calc
    _ ≤ (E + CH * E) + (lambda / 8 * D + (CA / (lambda / 8) + CA) * E) +
        (CS * E0 - (5 * lambda / 8) * D) := add_le_add (add_le_add wQJ hAr) hSr
    _ = CS * E0 + L * E - lambda / 2 * D := by dsimp only [L]; ring
    _ ≤ CS * E0 + L * (B * E0) - lambda / 2 * D :=
      sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE hL)) _
    _ = C * E0 - lambda / 2 * D := by dsimp only [C]; ring
end PoincareMT.nD
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09.dc2
export PoincareMT.xT.dc2 (congr)
end PoincareMT.Proofs.M09.dc2
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT.nD
theorem wNI
    (P : c1V.{0}) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ c : ℝ, 0 < c ∧ ∀ {I : mO}
      (F : bY 3 (EuclideanSpace ℝ (Fin 3)) I.domain)
      (R : asF F.metric I),
      (∀ t ∈ I.domain, mC (F.metric t)) →
      let G := aza (I := I) (F := F) R
      ∀ (p : ℕ → G.point) (hp : ∀ k, 0 < G.scalar (p k))
        (hd : Tendsto (fun k => G.scalar (p k)) atTop atTop)
        (Conv : ab9
          (bo4 G p hp hd) (acV ⊤))
        {kappa : ℝ} (_K : cS4 Conv.limit kappa),
        ∀ᶠ k : ℕ in atTop, Nonempty (aRg (F := G)
          (p (Conv.subsequence k)).1 (p (Conv.subsequence k)).2 epsilon c) := by
  obtain ⟨aeY, aPB, wPq, hcap⟩ :=
    wO5.{0} hepsilon cQ
  obtain ⟨byB, ewf, alR⟩ := wPr P
  let delta := min (aeY / 2) (byB / 2)
  have hdelta : 0 < delta :=
    lt_min (div_pos aPB (by norm_num)) (div_pos ewf (by norm_num))
  have psG : delta < aeY :=
    (min_le_left _ _).trans_lt (by linarith)
  have wPs : delta ≤ byB :=
    (min_le_right _ _).trans (by linarith)
  have wPt : delta ≤ epsilon / 4 := psG.le.trans wPq
  obtain ⟨wPu, _hCraw, ae8⟩ := alR delta hdelta wPs
  let C := max 1 wPu
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let c := dEq C (dpZ C)
  have hc : 0 < c :=
    (psH hCpos.le (lNk hCpos)).1
  refine ⟨c, hc, ?_⟩
  intro I F R hcomplete
  dsimp only
  intro p hp hd Conv kappa K
  let : TopologicalSpace Conv.limit.carrier.carrier := Conv.limit.carrier.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Conv.limit.carrier.carrier :=
    Conv.limit.carrier.chartedSpace
  let : IsManifold (𝓡 3) ∞ Conv.limit.carrier.carrier := Conv.limit.carrier.isManifold
  let : MeasurableSpace Conv.limit.carrier.carrier := Conv.limit.carrier.measurableSpace
  let : BorelSpace Conv.limit.carrier.carrier := Conv.limit.carrier.borelSpace
  let : T2Space Conv.limit.carrier.carrier := Conv.limit.carrier.t2Space
  let : T3Space Conv.limit.carrier.carrier := Conv.limit.carrier.t3Space
  let : SecondCountableTopology Conv.limit.carrier.carrier := Conv.limit.carrier.abd
  let : ConnectedSpace Conv.limit.carrier.carrier := Conv.limit.connectedSpace
  rcases ae8 F R p hp hd Conv K.certificate with ach | wPv
  · obtain ⟨N, hcenter⟩ := ach
    have kF : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
    filter_upwards [wOL
      R p hp hd Conv K N hcenter hepsilon kF wPt] with k hk
    obtain ⟨Ns, hNs⟩ := hk
    exact ⟨aRg.b9 Ns hNs⟩
  · obtain ⟨N⟩ := wPv
    obtain ⟨H, d8G, hHC, hHD, bWF⟩ :=
      psk Conv.limit K N
    have fPf : H.epsilon < aeY := d8G.trans_lt psG
    have wPw : H.aan ≤ C := hHC.trans (le_max_right _ _)
    filter_upwards [hcap C hC1 (EuclideanSpace ℝ (Fin 3)) I F R hcomplete
      p hp hd Conv H fPf wPw hHD bWF] with k hk
    obtain ⟨Hs, wPx, wPy, wPz⟩ := hk
    exact ⟨wOI R
      (p (Conv.subsequence k)) (hp (Conv.subsequence k)) Hs wPx wPy.le wPz⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wJT
    (P : aqZ.{u}) (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : kW.{u}) (C : l5.{u})
      {origin scale B a T : ℝ} {U : Set C.carrier}
      (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → ∀ f : Qy (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → ∀ G : a6X e f, 0 ≤ a → a < T → T < B →
      ∀ {q M : ℝ}, 0 < M → q ≤ M →
      (∀ s ∈ Ico a T, ∀ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF x → ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs x)
            F.parameters.epsilon K ∧
          ¬ ∃ N : aBD (F.metric (origin + s / scale))
            (F.connection (origin + s / scale)) K, a4x e f s hs x ∈ N.carrier) →
      (∀ x, (G.flow.connection a).aF x ≤ M) →
      8 * L * M * (T - a) ≤ 1 →
      ∀ s ∈ Icc a T, ∀ x, (G.flow.connection s).aF x ≤ 2 * M := by
  obtain ⟨L, hL, hbound⟩ := ppo P K
  refine ⟨L, hL, ?_⟩
  intro F C origin scale B a T U e hU f hmap G ha haT hTB q M hM hq
    ae8 z5 tO s hs x
  let phi (t : ℝ) := (G.flow.connection t).aF x
  let d (t : ℝ) := (G.flow.connection t).laplacian (G.flow.connection t).aF x +
    2 * (G.flow.connection t).z6 x
  have hsub : Icc a T ⊆ Ico 0 B := fun _ ht => ⟨ha.trans ht.1, ht.2.trans_lt hTB⟩
  have hcont : Qo phi (Icc a T) := by
    intro t ht
    exact ((P.curvature.ay4 3
      (⟨f.target, f.open_target⟩ : Opens C.carrier) (Ico 0 B) G.flow t (hsub ht) x).mono
        hsub).continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ico a T) :
      HasDerivWithinAt phi (d t) (Ici t) t := by
    apply (P.curvature.ay4 3
      (⟨f.target, f.open_target⟩ : Opens C.carrier) (Ico 0 B) G.flow t
        ⟨ha.trans ht.1, ht.2.trans hTB⟩ x).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
      (fun y hy => ⟨ha.trans (ht.1.trans hy.1), hy.2.trans_lt hTB⟩)
  have apU (t : ℝ) (ht : t ∈ Ico a T) (tW : q ≤ phi t) :
      d t ≤ L * phi t ^ 2 := by
    have htI : t ∈ Ico 0 B := ⟨ha.trans ht.1, ht.2.trans hTB⟩
    obtain ⟨hc, hn⟩ := ae8 t ht x tW htI
    have aar := hbound F (origin + t / scale) (a4x e f t htI x) hc hn
    exact (le_abs_self (d t)).trans (G.pqB P hU hmap t htI x aar)
  exact iqD hL hM hq hcont hderiv
    (z5 x) apU tO s hs
theorem wJU
    (P : aqZ.{u}) (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : kW.{u}) (C : l5.{u})
      {origin scale B a T : ℝ} {U : Set C.carrier}
      (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → scale⁻¹ ≤ 1 →
      ∀ f : Qy (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → IsPreconnected f.target →
      ∀ G : a6X e f, 0 ≤ a → a < T → T < B →
      ∀ {q M : ℝ}, 0 < M → q ≤ M →
      (∀ s ∈ Ico a T, ∀ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF x → ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs x)
            F.parameters.epsilon K) →
      (∀ x, (G.flow.connection a).aF x ≤ M) →
      (∀ s ∈ Ico a T,
        ∃ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        ∃ u v : Qc (𝓡 3) x,
          aO.afl (G.flow.metric s) x u v ∧
          (G.flow.connection s).oH x u v <
            K⁻¹ * (G.flow.connection s).aF x) →
      8 * L * M * (T - a) ≤ 1 → ai7 F →
      ∀ s ∈ Icc a T, ∀ x,
        (G.flow.connection s).aF x ≤ 2 * M ∧
        (G.flow.connection s).iQ x ≤ 13 * max (2 * M) (Real.exp 4) := by
  obtain ⟨L, hL, aEM⟩ := wJT P K
  refine ⟨L, hL, ?_⟩
  intro F C origin scale B a T U e hU cQ f hmap hconnected G ha haT hTB q M hM hq
    ae8 z5 ad6 tO ab5
  have hscalar := aEM F C e hU f hmap G ha haT hTB hM hq
    (fun s hs x tW hsI => by
      obtain ⟨p, u, v, horth, aby⟩ := ad6 s hs
      exact ⟨ae8 s hs x tW hsI,
        G.pqC P hU hmap hconnected s hsI p K u v horth aby x⟩)
    z5 tO
  intro s hs x
  have hsI : s ∈ Ico 0 B := ⟨ha.trans hs.1, hs.2.trans_lt hTB⟩
  have htime : origin + s / scale ∈ F.vO :=
    e.afN (mem_image_of_mem _ hsI)
  have hR : scale⁻¹ * (F.connection (origin + s / scale)).aF
      (a4x e f s hsI x) ≤ 2 * M := by
    simpa only [G.scalar_eq hU hmap s hsI x, div_eq_mul_inv, mul_comm] using hscalar s hs x
  have hRm := (ab5 (origin + s / scale) htime).jOA P
    (mem_univ (a4x e f s hsI x)) (inv_pos.mpr e.iO).le cQ hR
  refine ⟨hscalar s hs x, ?_⟩
  simpa only [G.dyg hU hmap s hsI x, div_eq_mul_inv, mul_comm] using hRm
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afbh :
    Qe (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afbi :
    Qi ℝ (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance afbj :
    Qe (afh 3) := Prod.normedAddCommGroup
noncomputable local instance afbk :
    Qi ℝ (afh 3) := Prod.normedSpace
theorem wJ6 (P : aqZ.{u})
    (K : ℝ) (u v : E) {model : Set (afh 3)} (oq : Ql model)
    (aby : model ⊆ bk6 K u v)
    {M K0 H r alpha beta Z : ℝ} (hM : 0 < M) (hK0 : 0 < K0)
    (hH : 0 < H) (hr : 0 < r) (aal : 0 < alpha) (aam : 0 ≤ beta) (hZ : 1 ≤ Z) :
    ∃ delta tau : ℝ, 0 < delta ∧ 0 < tau ∧
      ∀ (F : kW.{u}) (C : l5.{u})
        {origin scale B T : ℝ} {U : Set C.carrier}
        (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → scale⁻¹ ≤ 1 →
      ∀ f : Qy (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → IsPreconnected f.target →
      ∀ G : a6X e f, 0 < T → T < B → T ≤ H → T ≤ tau →
      ∀ {q : ℝ}, q ≤ M →
      (∀ s ∈ Ico (0 : ℝ) T, ∀ y : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF y →
        ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs y)
            F.parameters.epsilon K) →
      (∀ y, (G.flow.connection 0).aF y ≤ M) → ai7 F →
      ∀ a : Qy (𝓡 3) (𝓡 3) E
        (⟨f.target, f.open_target⟩ : Opens C.carrier) ∞,
      (∀ j ≤ 2, ∀ y ∈ a.target, (G.flow.connection 0).aah j y ≤ K0) →
      ∀ {V : Set E}, IsOpen V → V ⊆ a.source →
      (∀ y ∈ V, Ql (closure ((G.flow.metric 0).ball (a y) r))) →
      (∀ y ∈ V, closure ((G.flow.metric 0).ball (a y) r) ⊆ a.target) →
      (∀ y ∈ V, ∀ w, alpha * ‖w‖ ^ 2 ≤ (G.flow.metric 0).c7 a y w w) →
      (∀ y ∈ V, ∀ w, (G.flow.metric 0).c7 a y w w ≤ beta * ‖w‖ ^ 2) →
      (∀ y ∈ V, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j ((G.flow.metric 0).c7 a) y‖ ≤ Z) →
      ∀ x ∈ V, ∀ J ∈ model,
      ‖aax ((G.flow.metric 0).c7 a) x - J‖ ≤ delta →
      (∀ s ∈ Icc (0 : ℝ) T,
        aax ((G.flow.metric s).c7 a) x ∈ bk6 K u v) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ y,
        (G.flow.connection s).aF y ≤ 2 * M ∧
        (G.flow.connection s).iQ y ≤ 13 * max (2 * M) (Real.exp 4)) := by
  obtain ⟨L, hL, hbound⟩ := wKb P K
  let K1 := max K0 (13 * max (2 * M) (Real.exp 4)) + 1
  have b9V : K0 ≤ K1 := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hBK : 13 * max (2 * M) (Real.exp 4) ≤ K1 :=
    (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨delta, tau, hdelta, kB, hstop⟩ := wJR P K u v oq aby
    (hK0.trans_le b9V) hH hr aal aam hZ
  have hden : 0 < 8 * L * M := by positivity
  refine ⟨delta, min tau (1 / (8 * L * M)), hdelta,
    lt_min kB (div_pos zero_lt_one hden), ?_⟩
  intro F C origin scale B T U e hU cQ f hmap hconnected G hT hTB hTH b2c
    q hq ae8 pqF ab5 a z5 V hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ
  have tO : 8 * L * M * T ≤ 1 := by
    have h := (le_div_iff₀ hden).mp (b2c.trans (min_le_right _ _))
    simpa only [mul_comm] using h
  let Gc := Poincare.Geometry.bY.ad8.asr G.flow
    (show Icc (0 : ℝ) T ⊆ Ico 0 B from fun _ hs => ⟨hs.1, hs.2.trans_lt hTB⟩)
    ordConnected_Icc (Icc_infinite hT).nontrivial
  have dcT (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) T)
      (bFZ : ∀ s ∈ Ico (0 : ℝ) c, ∃ p q : Qc (𝓡 3) (a x),
        aO.afl (Gc.metric s) (a x) p q ∧
        (Gc.connection s).oH (a x) p q <
          K⁻¹ * (Gc.connection s).aF (a x)) :
      ∀ s ∈ Icc (0 : ℝ) c, ∀ y ∈ a.target, (Gc.connection s).iQ y ≤ K1 := by
    have hb := hbound F C e hU cQ f hmap hconnected G hc.1 (hc.2.trans_lt hTB) hM hq
      (fun s hs y tW hsI => ae8 s ⟨hs.1, hs.2.trans_le hc.2⟩ y tW hsI)
      pqF (fun s hs => by
        obtain ⟨p, q, horth, adH⟩ := bFZ s hs
        exact ⟨a x, p, q, horth, adH⟩)
      ((mul_le_mul_of_nonneg_left hc.2 hden.le).trans tO) ab5
    exact fun s hs y _ => (hb s hs y).2.trans hBK
  obtain ⟨aas, _⟩ := hstop (⟨f.target, f.open_target⟩ : Opens C.carrier)
    hT hTH (b2c.trans (min_le_left _ _)) Gc a
    (fun j hj y hy => (z5 j hj y hy).trans b9V) hV hsub hcompact lU
    jG j4 qO x hx J hJ iJ dcT
  refine ⟨aas, ?_⟩
  apply hbound F C e hU cQ f hmap hconnected G hT hTB hM hq ae8 pqF
    _ tO ab5
  intro s hs
  refine ⟨a x, ?_⟩
  apply jOy (G.flow.metric s) (G.flow.connection s)
    a.open_source a.contMDiffOn _ (hsub hx) K u v (aas s ⟨hs.1, hs.2.le⟩)
  intro y hy
  exact ⟨(a.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩
end PoincareMT.rH
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT
theorem azy.isCompact_closure_image_ball
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
    (Q : azy g₀ S g tip scale eta)
    {r : ℝ} (hr : 0 < r) (boA : r < eta⁻¹) :
    Ql (closure (Q.map '' g₀.metric.ball 0 r)) := by
  rw [Q.cnm hr boA]
  apply (M36.byJ g₀ hr.le).image_of_continuousOn
  apply Q.agA.continuousOn.mono
  intro x hx
  exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr Q.aIP)).mpr boA)
theorem poM
    (F : kW.{u}) (t : ℝ) (hT : t ∈ F.lG)
    [Nonempty (F.slice t).carrier] (i : Fin (F.event t hT).w6)
    {r : ℝ} (hr : 0 < r)
    (hcompact : Ql (closure (((F.event t hT).ah7 i).metric.ball
      ((F.event t hT).ah7 i).tip r))) :
    (F.event t hT).atJ i '' ((F.event t hT).ah7 i).metric.ball
      ((F.event t hT).ah7 i).tip r =
        (F.metric t).ball ((F.event t hT).caps i).tip r := by
  let E := F.event t hT
  let : Nonempty (E.ah7 i).output.carrier := ⟨(E.ah7 i).tip⟩
  have h := (E.ah7 i).metric.pqn (F.metric t)
    (E.bJh i) (E.cJq i) (E.chj i)
    (E.ah7 i).tip hr hcompact
  simpa only [E.cSN i] using h
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
theorem wJI
    (g₀ : k5) {tolerance : ℝ} (bgT : 0 < tolerance) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ (S : l5.{u})
      (g : RiemannianMetric 3 S.carrier) (tip : S.carrier) (scale eta : ℝ),
      azy g₀ S g tip scale eta → eta ≤ delta →
        ∃ Q' : azy g₀ S g tip scale tolerance,
          ∀ r : ℝ, 0 < r → r ≤ tolerance⁻¹ →
            Q'.map '' g₀.metric.ball 0 r = g.ball tip (scale * r) := by
  classical
  by_contra! hbad
  let R : ℝ := 4 * tolerance⁻¹
  have hR : 0 < R := mul_pos (by norm_num) (inv_pos.mpr bgT)
  obtain ⟨delta, hdelta, hexp⟩ := wJJ.{u} R hR
  have hseq (n : ℕ) := hbad (min delta (1 / ((n : ℝ) + 1)))
    (lt_min hdelta (by positivity))
  choose S g tip scale eta Q jh aKA using hseq
  have he : Tendsto eta atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => (Q n).aIP.le)
      (fun n => (jh n).trans (min_le_right _ _))
  have hD (n : ℕ) : Nonempty (aZ3 (Q n) R) :=
    hexp g₀ (S n) (g n) (tip n) (scale n) (eta n) (Q n)
      ((jh n).trans (min_le_left _ _))
  let D (n : ℕ) : aZ3 (Q n) R := Classical.choice (hD n)
  obtain ⟨φ, hφ, L, hL, c1e⟩ := wJp
    g₀ S g tip scale eta (fun _ => R) Q D he
  have aSS : tolerance⁻¹ < R / 2 := by
    dsimp [R]
    linarith [inv_pos.mpr bgT]
  have ier := wJx g₀ (S ∘ φ)
    (fun n => g (φ n)) (fun n => tip (φ n)) (scale ∘ φ) (eta ∘ φ)
    (fun n => Q (φ n)) (fun n => D (φ n))
    (he.comp hφ.tendsto_atTop) L hL c1e bgT aSS
  obtain ⟨n, Q', _, ahJ⟩ := ier.exists
  obtain ⟨r, hr, hrt, hne⟩ := aKA (φ n) Q'
  exact hne (ahJ r hr hrt)
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal ContinuousMap
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => cZ
noncomputable local instance ae9H : Qe
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9I : Qi ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9J : Qe
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9K : Qi ℝ
    (afh 3) := Prod.normedSpace
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
variable (P : aqZ.{u}) (ab5 : ai7 F)
  (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
  (hT : origin + c / scale ∈ F.lG)
  [Nonempty (F.slice (origin + c / scale)).carrier]
  (r : ℝ) (hr : r ∈ Ico 0 c)
  (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
    (origin + c / scale))
  (f : Qy (𝓡 3) (𝓡 3) E C.carrier ∞)
  {g0 : k5} {R : ℝ} (hR : 0 < R)
  (hsource : f.source = g0.metric.ball 0 R) (htarget : f.target = U)
  (hscalar : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
    (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K)
  (G : a6X e f)
  (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
include P ab5 hR hsource htarget hscalar
theorem pp3
    {K H Z h : ℝ} (hK : 0 ≤ K) (hcH : c ≤ H) (hZ : 0 < Z) (hh : 0 < h)
    (jg : scale = h⁻¹ ^ 2)
    (kq : ∀ s ∈ Ico (0 : ℝ) c, ∀ y, (G.flow.connection s).iQ y ≤ K)
    (ahL : ∀ x ∈ f.source,
      ‖(G.flow.metric 0).c7 (atK f p) x‖ ≤ Z)
    (x y : g0.metric.ball 0 R) :
    (F.event (origin + c / scale) hT).ani.edist
      (flu P ab5 e hU hT r hr hr' f hsource htarget hscalar x)
      (flu P ab5 e hU hT r hr hr' f hsource htarget hscalar y) <
        ENNReal.ofReal (h * (2 * Real.sqrt (Real.exp (6 * K * H) * Z) *
          M36.auy g0 R)) := by
  let B := Real.exp (6 * K * H) * Z
  have hB : 0 < B := mul_pos (Real.exp_pos _) hZ
  apply wIq g0 _ hR hh (Real.sqrt_pos.mpr hB)
    (lLX P ab5 e hU hT r hr hr'
      f hsource htarget hscalar) _ x.property y.property
  intro z hz v
  have hzf : z ∈ f.source := hsource.symm ▸ hz
  have oC : (G.flow.metric 0).c7 (atK f p) z v v ≤
      Z * ‖v‖ ^ 2 := by
    calc
      _ ≤ |(G.flow.metric 0).c7 (atK f p) z v v| := le_abs_self _
      _ ≤ ‖(G.flow.metric 0).c7 (atK f p) z‖ * ‖v‖ * ‖v‖ :=
        ((G.flow.metric 0).c7 (atK f p) z).le_opNorm₂ v v
      _ ≤ Z * ‖v‖ ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (ahL z hzf) (sq_nonneg ‖v‖)]
  have hbound (s : ℝ) (hs : s ∈ Ico (0 : ℝ) c) :
      (G.flow.metric s).c7 (atK f p) z v v ≤ B * ‖v‖ ^ 2 := by
    calc
      _ ≤ Real.exp (6 * K * c) *
          (G.flow.metric 0).c7 (atK f p) z v v :=
        G.wIr P hK kq p hs z v
      _ ≤ Real.exp (6 * K * c) * (Z * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left oC (Real.exp_pos _).le
      _ ≤ Real.exp (6 * K * H) * (Z * ‖v‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hZ.le (sq_nonneg _))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcH (by positivity))
      _ = _ := by dsimp [B]; ring
  have yP := wIs P ab5 e hU hT r hr hr'
    f (le_of_eq htarget) G p hscalar hzf v hbound
  apply yP.trans_eq
  rw [jg, inv_pow, inv_inv, mul_pow, Real.sq_sqrt hB.le]
  ring
theorem pp4
    {length : ℝ} {center : E} (N : ah5 length center)
    (hball : ∀ z : aZ,
      ah5.azv N z ∈ g0.metric.ball 0 R)
    (J : aZ → afh 3) {d k s0 : ℝ} (hs0 : s0 < c)
    (aby : ∀ z J', ‖J' - J z‖ ≤ d →
      (z, J') ∈ dpQ (ah5.azv N) k)
    (iJ : ∀ s ∈ Ico (0 : ℝ) c, s0 ≤ s → ∀ z : aZ,
      ‖aax ((G.flow.metric s).c7 (atK f p))
        (ah5.azv N z) - J z‖ ≤ d)
    (z : aZ) (u v : TangentSpace (𝓡 2) z) :
    let transport := flu P ab5 e hU hT r hr hr'
      f hsource htarget hscalar
    let sphere := transport.comp (ah5.iqX N g0 R hball)
    let D := mfderiv (𝓡 2) (𝓡 3) sphere z
    0 < (F.event (origin + c / scale) hT).ani.inner (sphere z) (D u) (D u) *
      (F.event (origin + c / scale) hT).ani.inner (sphere z) (D v) (D v) -
        ((F.event (origin + c / scale) hT).ani.inner (sphere z) (D u) (D v)) ^ 2 →
      k * scale < (F.event (origin + c / scale) hT).aZZ.oH
        (sphere z) (D u) (D v) := by
  dsimp only
  intro acN
  have hopen : IsOpen (g0.metric.ball 0 R) := by
    rw [M36.bf2 g0 hR]
    exact Metric.isOpen_ball
  apply wHU
    (ah5.gEX N) _ _ hopen
    (lLX P ab5 e hU hT r hr hr'
      f hsource htarget hscalar)
    (fun x hx => pp5 P ab5 e hU hT r hr hr'
      f hsource htarget hscalar hx) e.iO (hball z) _ u v acN
  apply aby
  exact wIm P ab5 e hU hT r hr hr'
    f (le_of_eq htarget) G p hscalar (hsource.symm ▸ hball z) (J z) hs0
      (fun s hs htail => iJ s hs htail z)
end PoincareMT.rH
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (jQO gGi)
end PoincareMT.Proofs.M09
namespace PoincareMT.M04
export PoincareMT.aaH (fMI)
export PoincareMT.aaH (cf2 dMY)
export PoincareMT.aaH (bmF liM gwD ibX)
export PoincareMT.aaH (fdg tangentNorm_comparison_at_of_curvature_bound liC)
export PoincareMT.aaH (aOX c7B gwr eOj)
end PoincareMT.M04
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (jCN)
end PoincareMT.Proofs.M09
namespace PoincareMT.M10
export PoincareMT.abG (flT)
end PoincareMT.M10
namespace PoincareMT.M13
export PoincareMT.Homothety (cGF cPb fFH)
export PoincareMT.Homothety (eJL dNB b0d d4j n2q)
end PoincareMT.M13
namespace PoincareMT.Proofs.M13
export PoincareMT.Homothety (cGF cPb fFH)
export PoincareMT.Homothety (cyQ)
export PoincareMT.Homothety (dNE)
export PoincareMT.Homothety (hnY eoA)
export PoincareMT.Homothety (dkM dND)
end PoincareMT.Proofs.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (cyQ dNE)
export PoincareMT.Homothety (hnY eoA)
export PoincareMT.Homothety (dkM dND)
end PoincareMT.M13
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (ikC)
export PoincareMT.bY.Local (bLa)
export PoincareMT.bY.Local (fI5)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (b1D)
end PoincareMT.Proofs.M09
namespace PoincareMT.M04
export PoincareMT.aO (kKl)
end PoincareMT.M04
namespace PoincareMT
noncomputable abbrev a1I : abl := ada 0
end PoincareMT
end
section
open MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  [Qp M] [Qt M] [T3Space M]
namespace bke
variable {g : RiemannianMetric n M}
lemma fGv (H : bke g) (x : M) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun y ↦ H.kernel x y t) (e6 g) := by
  exact integrable_of_integral_eq_one (H.jmw x t ht)
lemma fGw
    (H : bke g) {f : M → ℝ} (hf : Qk f)
    {L : ℝ} (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    (x : M) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y ↦ f y * H.kernel x y t) (e6 g) := by
  have hk := H.fGv x ht
  have hd := H.kSk x t ht
  apply ((hk.const_mul |f x|).add (hd.const_mul L)).mono'
    (hf.aestronglyMeasurable.mul hk.aestronglyMeasurable)
  filter_upwards [] with y
  change |f y * H.kernel x y t| ≤
    |f x| * H.kernel x y t + L * ((g.edist x y).toReal * H.kernel x y t)
  rw [abs_mul, abs_of_pos (H.positive x y t ht)]
  calc
    |f y| * H.kernel x y t ≤
        (|f x| + L * (g.edist x y).toReal) * H.kernel x y t := by
      have hfy : |f y| ≤ |f x| + |f y - f x| := by
        calc
          |f y| = |f x + (f y - f x)| := by congr 1 <;> ring
          _ ≤ |f x| + |f y - f x| := abs_add_le _ _
      have hsum : |f y| ≤ |f x| + L * (g.edist x y).toReal := by
        linarith [zO x y]
      exact mul_le_mul_of_nonneg_right hsum (le_of_lt (H.positive x y t ht))
    _ = |f x| * H.kernel x y t +
        L * ((g.edist x y).toReal * H.kernel x y t) := by ring
lemma n7j
    (H : bke g) {f : M → ℝ} (hf : Qk f)
    {L : ℝ} (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    (x : M) {t : ℝ} (ht : 0 < t) :
    |(∫ y, f y * H.kernel x y t ∂e6 g) - f x| ≤
      L * ∫ y, (g.edist x y).toReal * H.kernel x y t ∂e6 g := by
  have hk := H.fGv x ht
  have hfw := H.fGw hf zO x ht
  have hdiff : Integrable (fun y ↦ (f y - f x) * H.kernel x y t)
      (e6 g) := by
    rw [show (fun y ↦ (f y - f x) * H.kernel x y t) =
        (fun y ↦ f y * H.kernel x y t) - (fun y ↦ f x * H.kernel x y t) by
      funext y; simp only [Pi.sub_apply]; ring]
    exact hfw.sub (hk.const_mul (f x))
  have hbound : ∀ᵐ y ∂e6 g,
      ‖(f y - f x) * H.kernel x y t‖ ≤
        L * ((g.edist x y).toReal * H.kernel x y t) := by
    filter_upwards [] with y
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (H.positive x y t ht)]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (zO x y)
        (le_of_lt (H.positive x y t ht))
  have havg := norm_integral_le_of_norm_le
    (H.kSk x t ht |>.const_mul L) hbound
  have hsub :
      (∫ y, (f y - f x) * H.kernel x y t ∂e6 g) =
        (∫ y, f y * H.kernel x y t ∂e6 g) - f x := by
    calc
      (∫ y, (f y - f x) * H.kernel x y t ∂e6 g) =
          ∫ y, (f y * H.kernel x y t - f x * H.kernel x y t) ∂e6 g := by
            congr 1
            funext y
            ring
      _ = (∫ y, f y * H.kernel x y t ∂e6 g) - f x := by
        rw [integral_sub hfw (hk.const_mul (f x)), integral_const_mul,
          H.jmw x t ht, mul_one]
  rw [hsub, integral_const_mul] at havg
  simpa [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using havg
theorem tgX
    (H : bke g) {f : M → ℝ} (hf : Qk f)
    {L C : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    (hC : ∀ x t, 0 < t → t ≤ 1 →
      ∫ y, (g.edist x y).toReal * H.kernel x y t ∂e6 g ≤ C)
    {x : M} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |(∫ y, f y * H.kernel x y t ∂e6 g) - f x| ≤ L * C := by
  exact (H.n7j hf zO x ht).trans
    (mul_le_mul_of_nonneg_left (hC x t ht ht1) hL)
theorem n7k
    (H : bke g) {f : M → ℝ} (hf : Qk f)
    {L : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal) :
    TendstoUniformly (fun t x ↦ ∫ y, f y * H.kernel x y t ∂e6 g)
      f (𝓝[>] 0) := by
  obtain ⟨C, _, hC⟩ := H.n7l
  have hlim : Tendsto (fun t ↦ L *
      ⨆ x, ∫ y, (g.edist x y).toReal * H.kernel x y t ∂e6 g)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using H.n7m.const_mul L
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 from
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds),
    hlim.eventually (gt_mem_nhds hε)] with t ht ht1 hεt
  intro x
  have hb : BddAbove (Set.range (fun z ↦
      ∫ y, (g.edist z y).toReal * H.kernel z y t ∂e6 g)) :=
    ⟨C, by rintro _ ⟨z, rfl⟩; exact hC z t ht ht1.le⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact ((H.n7j hf zO x ht).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hb x) hL)).trans_lt hεt
theorem tgY
    (H : bke g) {f : M → ℝ} (hf : Qk f)
    {L : ℝ} (hL : 0 ≤ L)
    (zO : ∀ x y, |f y - f x| ≤ L * (g.edist x y).toReal)
    {F : ℝ × M → ℝ}
    (hF : Qo F (Set.Ioi 0 ×ˢ Set.univ))
    (hrep : ∀ t, 0 < t → ∀ x,
      F (t, x) = ∫ y, f y * H.kernel x y t ∂e6 g)
    (hzero : ∀ x, F (0, x) = f x) :
    Qo F (Set.Ici 0 ×ˢ Set.univ) := by
  apply Poincare.acI.tgZ hF hf _ hzero
  intro u hu
  filter_upwards [H.n7k hf hL zO u hu,
    self_mem_nhdsWithin] with t ht ht0
  intro x
  simpa only [hrep t ht0 x] using ht x
end bke
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
open Set Poincare.Analysis.bkf
set_option backward.isDefEq.respectTransparency false in
theorem tg0
    {n : ℕ} {M : Type*} [Qb M]
    [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    [Qp M] [Qt M] [T3Space M] [PreconnectedSpace M]
    {g : RiemannianMetric n M} (D : aO g)
    (hcomplete : mC g) (O : M) {F : ℝ × M → ℝ} {k : ℝ}
    (hk : 0 ≤ k)
    (hF : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qx (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    (m5 : ∀ t ∈ Ioo 0 1, ∀ x,
      -k * g.inner x (D.gradient (fun y ↦ F (t, y)) x)
        (D.gradient (fun y ↦ F (t, y)) x) ≤
      D.e4 x (D.gradient (fun y ↦ F (t, y)) x)
        (D.gradient (fun y ↦ F (t, y)) x))
    (hqc : Qo (fun p : ℝ × M ↦ g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2)) (Icc 0 1 ×ˢ univ))
    {B : ℝ}
    (hzero : ∀ x, g.inner x (D.gradient (fun y ↦ F (0, y)) x)
      (D.gradient (fun y ↦ F (0, y)) x) ≤ B ^ 2)
    (hi : Integrable (fun p : ℝ × M ↦ Real.exp (-(1 / 32 : ℝ) * (g.edist O p.2).toReal ^ 2) *
      g.inner p.2 (D.gradient (fun y ↦ F (p.1, y)) p.2)
        (D.gradient (fun y ↦ F (p.1, y)) p.2))
      ((volume.restrict (Ioc 0 1)).prod g.e6)) :
    ∀ t ∈ Icc 0 1, ∀ x,
      g.cV x (D.gradient (fun y ↦ F (t, y)) x) ≤
        Real.sqrt (B ^ 2 + 1) * Real.exp k := by
  let q : ℝ × M → ℝ := fun p ↦ g.inner p.2
    (D.gradient (fun y ↦ F (p.1, y)) p.2) (D.gradient (fun y ↦ F (p.1, y)) p.2)
  let z : ℝ × M → ℝ := fun p ↦
    Real.exp (-k * p.1) * Real.sqrt (q p + 1) - Real.sqrt (B ^ 2 + 1)
  have hq0 (p : ℝ × M) : 0 ≤ q p := by
    by_cases h : D.gradient (fun y ↦ F (p.1, y)) p.2 = 0
    · simp [q, h]
    · exact (g.pos p.2 _ h).le
  have hFg (t : ℝ) (ht : 0 < t) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x) :=
    hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hzs : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ z (Ioo 0 1 ×ˢ univ) := by
    intro p hp
    have hq := D.jgR (hFg p.1 hp.1.1 p.2)
    have hs := (Real.contDiffAt_sqrt (by linarith [hq0 p] : q p + 1 ≠ 0)).contMDiffAt.comp p
      (hq.add contMDiffAt_const)
    exact ((((Real.contDiff_exp : ContDiff ℝ ∞ Real.exp).contMDiff.contMDiffAt.comp p
      (contMDiffAt_const.mul contMDiffAt_fst)).mul hs).sub contMDiffAt_const).contMDiffWithinAt
  have hzc : Qo z (Icc 0 1 ×ˢ univ) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      (Real.continuous_sqrt.comp_continuousOn (hqc.add continuousOn_const))).sub continuousOn_const
  have hzi : Integrable (fun p : ℝ × M ↦ Real.exp (-(1 / 32 : ℝ) * (g.edist O p.2).toReal ^ 2) *
      max (z p) 0 ^ 2) ((volume.restrict (Ioc 0 1)).prod g.e6) := by
    have hmc : Qo (fun p : ℝ × M ↦
        Real.exp (-(1 / 32 : ℝ) * (g.edist O p.2).toReal ^ 2) * max (z p) 0 ^ 2)
        (Icc 0 1 ×ˢ (Set.univ : Set M)) := by
      exact (((Real.continuous_exp.comp
        ((continuous_const (y := -(1 / 32 : ℝ))).mul
          (((g.aSv O).comp continuous_snd).pow 2))).continuousOn).mul
        ((hzc.sup (continuousOn_const (c := (0 : ℝ)))).pow 2))
    have hm := hmc.aemeasurable
        (μ := volume.prod g.e6) (measurableSet_Icc.prod MeasurableSet.univ)
    have hm' := hm.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
    rw [← Measure.prod_restrict, Measure.restrict_univ] at hm'
    apply hi.mono' hm'.aestronglyMeasurable
    have ht : ∀ᵐ p : ℝ × M ∂(volume.restrict (Ioc 0 1)).prod g.e6,
        p.1 ∈ Ioc 0 1 := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply tg1 (hq0 p)
    · exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hk hp.1.le])
    · exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg B])
  have hz := D.tg2 hcomplete O (by norm_num : (0 : ℝ) < 1 / 32)
    zero_lt_one (by norm_num) hzs hzc
    (fun t ht x ↦ D.tg3
      (hFg t ht.1) (alz t ht.1) hk x (m5 t ht x)) ?_ hzi
  · intro t ht x
    have hx := hz t ht x
    have he : Real.sqrt (q (t, x) + 1) ≤ Real.sqrt (B ^ 2 + 1) * Real.exp (k * t) := by
      have hx' : Real.exp (-k * t) * Real.sqrt (q (t, x) + 1) ≤ Real.sqrt (B ^ 2 + 1) := by
        change z (t, x) ≤ 0 at hx
        dsimp only [z] at hx
        linarith
      have hm := mul_le_mul_of_nonneg_left hx' (Real.exp_pos (k * t)).le
      rw [← mul_assoc, ← Real.exp_add] at hm
      simpa [mul_comm, mul_left_comm, mul_assoc] using hm
    change Real.sqrt (q (t, x)) ≤ _
    calc
      _ ≤ Real.sqrt (q (t, x) + 1) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ Real.sqrt (B ^ 2 + 1) * Real.exp (k * t) := he
      _ ≤ Real.sqrt (B ^ 2 + 1) * Real.exp k := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [ht.2])) (Real.sqrt_nonneg _)
  · intro x
    change Real.exp (-k * 0) * Real.sqrt (q (0, x) + 1) - Real.sqrt (B ^ 2 + 1) ≤ 0
    simp only [mul_zero, Real.exp_zero, one_mul, sub_nonpos]
    exact Real.sqrt_le_sqrt (by have := hzero x; change q (0, x) ≤ B ^ 2 at this; linarith)
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric.bke
open Set
end PoincareMT.RiemannianMetric.bke
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace Poincare.Analysis.bkf
theorem n7H
    {M : Type*} [Qb M] [T2Space M]
    [Qp M] [Qt M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {u v : M → ℝ} (hu : Qk u) (hv : Qk v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v)
    {H : M → M → ℝ} (hH : Qk (Function.uncurry H)) :
    (∫ x, u x * (∫ y, v y * H x y ∂μ) ∂μ) =
      ∫ y, v y * (∫ x, u x * H x y ∂μ) ∂μ := by
  have hcont : Qk (Function.uncurry (fun x y => u x * (v y * H x y))) :=
    (hu.comp continuous_fst).mul ((hv.comp continuous_snd).mul hH)
  have hcomp : HasCompactSupport
      (Function.uncurry (fun x y => u x * (v y * H x y))) := by
    apply HasCompactSupport.intro (huc.prod hvc)
    intro p hp
    by_cases hx : p.1 ∈ tsupport u
    · have hy : p.2 ∉ tsupport v := fun hy => hp ⟨hx, hy⟩
      simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hy]
    · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hx]
  calc
    _ = ∫ x, ∫ y, u x * (v y * H x y) ∂μ ∂μ := by
      simp only [integral_const_mul]
    _ = ∫ y, ∫ x, u x * (v y * H x y) ∂μ ∂μ :=
      integral_integral_swap_of_hasCompactSupport hcont hcomp
    _ = _ := by
      simp only [mul_left_comm (u _) (v _), integral_const_mul]
end Poincare.Analysis.bkf
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qt M]
  [Qf (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [PreconnectedSpace M]
  {g : RiemannianMetric n M}
theorem n7F
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    {u : M → ℝ} (hu : Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (huc : HasCompactSupport u) {t : ℝ} (ht : 0 < t) (x : M) :
    Qx
      (fun r => ∫ y, u y * aDy
        (fun q => aC1 D (S q)) r x y ∂g.e6)
      (D.laplacian (fun z => ∫ y, u y * aDy
        (fun q => aC1 D (S q)) t z y ∂g.e6) x) t := by
  let H := aDy (fun q => aC1 D (S q))
  let F : ℝ × M → ℝ := fun p => ∫ y, u y * H p.1 p.2 y ∂g.e6
  have hF := jmz
    D hc hk m5 S amW hcover hu huc
  have hHs := fbQ D hc hk m5 S amW hcover
  have hHc (r : ℝ) (hr : 0 < r) : Qk (fun p : M × M => H r p.1 p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hmap : ContinuousAt (fun q : M × M => ((r, q.1), q.2)) p :=
      (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
    have hlocal := (hHs.contMDiffAt (x := ((r, p.1), p.2))
      (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
        ⟨⟨hr, mem_univ p.1⟩, mem_univ p.2⟩)).continuousAt.comp
          (f := fun q : M × M => ((r, q.1), q.2)) hmap
    exact hlocal
  have hsymm (r : ℝ) (hr : 0 < r) (a b : M) : H r a b = H r b a :=
    b40.symmetric
      (fun q => crM D (S q)) hr a b
  apply D.kSw hF ht _ x
  intro φ hφ hφc
  let G : ℝ × M → ℝ := fun p => ∫ y, φ y * H p.1 y p.2 ∂g.e6
  have hG : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ G
      (Ioi 0 ×ˢ univ) := by
    apply (jmz
      D hc hk m5 S amW hcover hφ hφc).congr
    intro p hp
    apply integral_congr_ae
    exact ae_of_all _ (fun y => congrArg (φ y * ·) (hsymm p.1 hp.1 y p.2))
  have htime := kSx (g := g) hG hu.continuous huc ht
  have hderiv (y : M) : deriv (fun r => G (r, y)) t =
      ∫ z, H t z y * D.laplacian φ z ∂g.e6 :=
    (n7I
      D hc hk m5 S amW hcover y hφ hφc ht).deriv
  have hpair : (fun r => ∫ z, φ z * F (r, z) ∂g.e6) =ᶠ[𝓝 t]
      (fun r => ∫ y, u y * G (r, y) ∂g.e6) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    exact Poincare.Analysis.bkf.n7H
      hφ.continuous hu.continuous hφc huc (hHc r hr)
  have hvalue : (∫ y, u y * deriv (fun r => G (r, y)) t ∂g.e6) =
      ∫ z, F (t, z) * D.laplacian φ z ∂g.e6 := by
    simp_rw [hderiv]
    calc
      _ = ∫ y, u y * (∫ z, D.laplacian φ z * H t z y ∂g.e6)
          ∂g.e6 := by simp only [mul_comm (H t _ _)]
      _ = ∫ z, D.laplacian φ z * (∫ y, u y * H t z y ∂g.e6)
          ∂g.e6 :=
        (Poincare.Analysis.bkf.n7H
          (H := H t)
          (D.bir hφ) hu.continuous
          (D.cGg hφc) huc (hHc t ht)).symm
      _ = _ := by simp only [F, mul_comm]
  rw [hvalue] at htime
  exact htime.congr_of_eventuallyEq hpair
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric.ceD
open aO
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Qt M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [PreconnectedSpace M] {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem kSB
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ) (y : M) :
    Qj ℝ ∞ (fun p : E × ℝ => aDy
      (fun q => Dirichlet.aC1 D (S q)) p.2 (F.e p.1) y)
      (Metric.ball 0 (2 * r) ×ˢ Ioi 0) := by
  have hH := Dirichlet.fbQ
    D hc hk m5 S amW hcover
  have hs : Qd ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : E × ℝ => aDy
        (fun q => Dirichlet.aC1 D (S q)) p.2 (F.e p.1) y)
      (Metric.ball 0 (2 * r) ×ˢ Ioi 0) := by
    apply hH.comp
      ((contMDiffOn_snd.prodMk
        (F.he.comp contMDiffOn_fst (fun p hp => hp.1))).prodMk contMDiffOn_const)
    intro p hp
    exact ⟨⟨hp.2, mem_univ _⟩, mem_univ _⟩
  simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hs
  exact contMDiffOn_iff_contDiffOn.mp hs
theorem tiT
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (y : M) {x : E} (hx : x ∈ Metric.ball 0 (2 * r)) {t : ℝ} (ht : 0 < t) :
    Qx (fun s => aDy
      (fun q => Dirichlet.aC1 D (S q)) s (F.e x) y)
      (∑ i, ∑ j, F.h.aJA x i j *
        fderiv ℝ (fderiv ℝ (fun z => aDy
          (fun q => Dirichlet.aC1 D (S q)) t (F.e z) y)) x
          (EuclideanSpace.basisFun (Fin n) ℝ i)
          (EuclideanSpace.basisFun (Fin n) ℝ j)) t := by
  let H := aDy (fun q => Dirichlet.aC1 D (S q))
  have hH := Dirichlet.fbQ D hc hk m5 S amW hcover
  have sO : Qu (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => H t z y) := by
    intro z
    have hs := hH.contMDiffAt
      (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
        (show ((t, z), y) ∈ ((Ioi 0 ×ˢ univ) ×ˢ univ) from
          ⟨⟨ht, mem_univ z⟩, mem_univ y⟩))
    have hmap : ContMDiffAt (𝓡 n) ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) ∞
        (fun z : M => ((t, z), y)) z :=
      (contMDiffAt_const.prodMk contMDiffAt_id).prodMk contMDiffAt_const
    have hscomp := hs.comp z hmap
    exact hscomp
  have he := F.he.contMDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hinv : ∀ᶠ z in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) F.e z).IsInvertible := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    exact F.hlocal z hz
  have d7 : ∀ᶠ z in 𝓝 x, ∀ v w : Qc (𝓡 n) z,
      F.h.inner z v w = g.inner (F.e z)
        (mfderiv (𝓡 n) (𝓡 n) F.e z v) (mfderiv (𝓡 n) (𝓡 n) F.e z w) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz v w
    exact congrArg (fun L => L v w) (F.bEK z hz)
  have hpull := F.D'.b89 D he hinv d7 (sO (F.e x))
  have alz := Dirichlet.n7L
    D hc hk m5 S amW hcover (F.e x) y ht
  change HasDerivAt (fun s => H s (F.e x) y) (D.laplacian (fun z => H t z y) (F.e x)) t at alz
  rw [← hpull] at alz
  change HasDerivAt (fun s => H s (F.e x) y)
    (F.D'.laplacian (fun z => H t (F.e z) y) x) t at alz
  have jU : ContDiffAt ℝ ∞ (fun z => H t (F.e z) y) x :=
    contMDiffAt_iff_contDiffAt.mp ((sO (F.e x)).comp x he)
  rw [F.D'.kKp jU (F.c7H x hx)] at alz
  exact alz
theorem tiU
    {O : M} {r C A : ℝ} (F : ceD g O r C A)
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qc (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Icc a b, ∀ x ∈ Metric.ball (0 : E) (2 * r), ∀ y,
      |aDy (fun q => Dirichlet.aC1 D (S q))
        t (F.e x) y| ≤ B * aDy
          (fun q => Dirichlet.aC1 D (S q)) (b + 1) O y := by
  let R := max 1 (Real.sqrt C * (2 * r))
  have hmono := fun (t : ℝ) (ht : 0 < t) x y =>
    D.dlb S amW ht x y
  have hy5 := fun q => Dirichlet.crM D (S q)
  obtain ⟨B, hB, hb⟩ := D.n7V
    (NeZero.pos n) hc hk m5 (fun q => (S q).isOpen) amW hcover hy5 hmono
    O (R := R) (le_max_left _ _) ha hab
  refine ⟨B, hB, ?_⟩
  intro t ht x hx y
  have hdist : (g.edist O (F.e x)).toReal ≤ R := by
    calc
      _ ≤ Real.sqrt C * ‖x‖ := by
        simpa only [ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))]
          using ENNReal.toReal_mono ENNReal.ofReal_ne_top (F.hdist x hx)
      _ ≤ Real.sqrt C * (2 * r) := mul_le_mul_of_nonneg_left
        (mem_ball_zero_iff.mp hx).le (Real.sqrt_nonneg C)
      _ ≤ R := le_max_right _ _
  have ht0 : 0 < t := ha.trans_le ht.1
  have hn := b40.nonneg hy5
    (fun s hs z w => D.eKa
      (NeZero.pos n) hc hk m5 S amW hcover hs z w) ht0 (F.e x) y
  rw [abs_of_nonneg hn]
  exact hb t ht (F.e x) hdist y
end PoincareMT.RiemannianMetric.ceD
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
set_option maxHeartbeats 2400000 in
theorem sNx
    (g : RiemannianMetric n M) {d : ℕ} (e : M → EuclideanSpace ℝ (Fin d))
    (he : ContMDiff (𝓡 n) (𝓡 d) ∞ e) (yA : aKE (n := n) e)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (ha : Tendsto alpha atTop (𝓝 1)) (har : ∀ j, 1 ≤ alpha j ∧ alpha j ≤ 2)
    (heq : ∀ j, dxD g (alpha j) (f j))
    (center : ℕ → aZ) (scale : ℕ → ℝ)
    (hs : ∀ j, 0 < scale j ∧ scale j ≤ 1)
    (v0 : C(aW, M)) {C : ℝ} (hC : 0 ≤ C)
    (hlim : Tendsto (fun j => (⟨(fun z =>
        f j ((chartAt aW (center j)).symm (scale j • z))),
      ((hf j).comp ((aTh (center j)).comp
        (contDiff_id.const_smul (scale j)).contMDiff)).continuous⟩ : C(aW, M)))
      atTop (𝓝 v0))
    (oR : ∀ j z, ‖fderiv ℝ
      (fun y => e (f j ((chartAt aW (center j)).symm (scale j • y)))) z‖ ≤ C)
    (a : aW) :
    ∃ (p : M) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] E) (r t : ℝ) (N : ℕ) (A F : ℝ),
      0 < r ∧ 0 < t ∧ 0 ≤ A ∧ 0 ≤ F ∧
      Metric.closedBall ((extChartAt (𝓡 n) p) (v0 a)) r ⊆ (extChartAt (𝓡 n) p).target ∧
      let v := fun j z => f (j + N)
        ((chartAt aW (center (j + N))).symm (scale (j + N) • z))
      (∀ j x, x ∈ Metric.closedBall a (4 * t) →
        v j x ∈ (extChartAt (𝓡 n) p).source ∧
        (extChartAt (𝓡 n) p) (v j x) ∈
          Metric.closedBall ((extChartAt (𝓡 n) p) (v0 a)) r ∧
        (fun q => L (e q)) =ᶠ[𝓝 (v j x)] extChartAt (𝓡 n) p) ∧
      let U := fun j z => L (e (v j (a + t • z)))
      let lambda := fun j z => alG (scale (j + N) • (a + t • z))
      let rho := fun j => scale (j + N) * t
      let c := fun j => alpha (j + N) - 1
      (∀ j, ContDiff ℝ ∞ (U j)) ∧
      (∀ j z, z ∈ Metric.ball (0 : aW) 2 → ‖U j z‖ ≤ A ∧
        ∀ i : Fin 2, ‖fderiv ℝ (U j) z (b i)‖ ≤ A) ∧
      (∀ j z, z ∈ Metric.ball (0 : aW) 2 →
        ‖faj g p (U j) (lambda j) (rho j) (c j) z‖ ≤ F) ∧
      ∀ delta : ℝ, 0 < delta → ∀ᶠ j in atTop, ∀ z ∈ Metric.ball (0 : aW) 2,
        ‖(∑ i : Fin 2, c7L (U j) z i i) -
          faj g p (U j) (lambda j) (rho j) (c j) z‖ ≤
          delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2, ‖c7L (U j) z i k‖ ^ 2) := by
  let v := fun j z => f j ((chartAt aW (center j)).symm (scale j • z))
  have hv (j : ℕ) : ContMDiff (𝓡 2) (𝓡 n) ∞ (v j) :=
    (hf j).comp ((aTh (center j)).comp
      (contDiff_id.const_smul (scale j)).contMDiff)
  obtain ⟨p, L, r, R, hr, hR, hK, -, htail⟩ := nTF e yA
    (fun j => (⟨v j, (hv j).continuous⟩ : C(aW, M))) v0 hlim a
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let t := R / 4
  have ht : 0 < t := by dsimp [t]; positivity
  have hRt : 4 * t = R := by dsimp [t]; ring
  let K := Metric.closedBall ((extChartAt (𝓡 n) p) (v0 a)) r
  have adX (j : ℕ) (x : aW) (hx : x ∈ Metric.closedBall a (4 * t)) :
      v (j + N) x ∈ (extChartAt (𝓡 n) p).source ∧
      (extChartAt (𝓡 n) p) (v (j + N) x) ∈
        Metric.ball ((extChartAt (𝓡 n) p) (v0 a)) r ∧
      (fun q => L (e q)) =ᶠ[𝓝 (v (j + N) x)] extChartAt (𝓡 n) p :=
    hN (j + N) (Nat.le_add_left _ _) x (by rwa [hRt] at hx)
  have himage (z : aW) (hz : z ∈ Metric.closedBall (0 : aW) 2) :
      a + t • z ∈ Metric.closedBall a (4 * t) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.le]
    have hzn : ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    nlinarith [norm_nonneg z]
  let U := fun j z => L (e (v (j + N) (a + t • z)))
  let lambda := fun j z => alG (scale (j + N) • (a + t • z))
  let rho := fun j => scale (j + N) * t
  let c := fun j => alpha (j + N) - 1
  have hU (j : ℕ) : ContDiff ℝ ∞ (U j) := L.contDiff.comp
    ((contMDiff_iff_contDiff.mp (he.comp (hv (j + N)))).comp
      (contDiff_const.add (contDiff_id.const_smul t)))
  have aaY (j : ℕ) : ContDiff ℝ ∞ (lambda j) :=
    buW.1.comp
      ((contDiff_const.add (contDiff_id.const_smul t)).const_smul (scale (j + N)))
  have htarget (j : ℕ) : MapsTo (U j) (Metric.ball (0 : aW) 2) K := by
    intro z hz
    have h := adX j (a + t • z) (himage z (Metric.ball_subset_closedBall hz))
    change L (e (v (j + N) (a + t • z))) ∈ K
    have hvalue : L (e (v (j + N) (a + t • z))) =
        (extChartAt (𝓡 n) p) (v (j + N) (a + t • z)) := h.2.2.self_of_nhds
    rw [hvalue]
    exact Metric.ball_subset_closedBall h.2.1
  let D := ‖L‖ * t * C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hDU (j : ℕ) (z : aW) (i : Fin 2) : ‖fderiv ℝ (U j) z (b i)‖ ≤ D := by
    let W := fun y => e (v (j + N) (a + t • y))
    have hW : DifferentiableAt ℝ W z :=
      (((contMDiff_iff_contDiff.mp (he.comp (hv (j + N)))).comp
        (contDiff_const.add (contDiff_id.const_smul t))).differentiable (by simp)) z
    have hderiv : fderiv ℝ (U j) z = L.comp (fderiv ℝ W z) :=
      (L.hasFDerivAt.comp z hW.hasFDerivAt).fderiv
    rw [hderiv, ContinuousLinearMap.comp_apply]
    have hWd : fderiv ℝ W z = t • fderiv ℝ (e ∘ v (j + N)) (a + t • z) :=
      dxz (e ∘ v (j + N)) a t z
    rw [hWd, smul_apply]
    calc
      _ ≤ ‖L‖ * ‖t • (fderiv ℝ (e ∘ v (j + N)) (a + t • z)) (b i)‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (t * C) := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        gcongr
        calc
          _ ≤ ‖fderiv ℝ (e ∘ v (j + N)) (a + t • z)‖ * ‖b i‖ :=
            (fderiv ℝ (e ∘ v (j + N)) (a + t • z)).le_opNorm _
          _ ≤ C := by
            simpa only [v, Function.comp_def, OrthonormalBasis.norm_eq_one, mul_one]
              using oR (j + N) (a + t • z)
      _ = D := by dsimp [D]; ring
  obtain ⟨Ls, Ns, hLs, hNs, hsource⟩ := sNd a t 2
  have hl (j : ℕ) (z : aW) (hz : z ∈ Metric.ball (0 : aW) 2) :
      0 < lambda j z ∧ (lambda j z)⁻¹ ≤ Ls :=
    ⟨buW.2 _, (hsource (scale (j + N))
      ⟨(hs (j + N)).1.le, (hs (j + N)).2⟩ z (Metric.ball_subset_closedBall hz)).1⟩
  have hdl (j : ℕ) (z : aW) (hz : z ∈ Metric.ball (0 : aW) 2) (i : Fin 2) :
      ‖fderiv ℝ (lambda j) z (b i)‖ ≤ Ns := by
    calc
      _ ≤ ‖fderiv ℝ (lambda j) z‖ * ‖b i‖ := (fderiv ℝ (lambda j) z).le_opNorm _
      _ ≤ Ns := by
        simpa only [lambda, OrthonormalBasis.norm_eq_one, mul_one] using
          (hsource (scale (j + N)) ⟨(hs (j + N)).1.le, (hs (j + N)).2⟩
          z (Metric.ball_subset_closedBall hz)).2
  have hc : Tendsto c atTop (𝓝 0) := by
    have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop :=
      (strictMono_nat_of_lt_succ (fun j => by omega)).tendsto_atTop
    simpa only [c, Function.comp_apply, sub_self] using (ha.comp hshift).sub_const 1
  have bVO (j : ℕ) (z : aW) (hz : z ∈ Metric.ball (0 : aW) 2) :
      let G := g.c7 (extChartAt (𝓡 n) p).symm
      let Gamma := abq.aaZ G
      let w := fun y => ((rho j) ^ 2 + (∑ i : Fin 2,
        G (U j y) (fderiv ℝ (U j) y (b i)) (fderiv ℝ (U j) y (b i))) /
          lambda j y) ^ (c j)
      ∑ i : Fin 2, ah8.aco Gamma (U j)
        (fun y => w y • fderiv ℝ (U j) y (b i)) (b i) z = 0 := by
    let F := fun y => v (j + N) (a + t • y)
    have hF : ContMDiff (𝓡 2) (𝓡 n) ∞ F :=
      (hv (j + N)).comp (contDiff_const.add (contDiff_id.const_smul t)).contMDiff
    have h := adX j (a + t • z) (himage z (Metric.ball_subset_closedBall hz))
    apply nTG g e p L F (hF.of_le (by simp))
      (lambda j) (rho j) (c j) z h.1 h.2.2
    have hbase := nTH g (hf (j + N)) (heq (j + N))
      (center (j + N)) (scale (j + N) • a) (scale (j + N) * t) p z
      (by simpa only [v, smul_add, smul_smul] using h.1)
    simpa only [F, v, lambda, rho, c, smul_add, smul_smul] using hbase
  obtain ⟨A, F, hA, hF, nQ, boc, aVp⟩ := sNw
    g p (isCompact_closedBall _ _) hK U lambda rho c 0 hD hLs hNs
    (fun j => (hU j).contDiffOn) (fun j => (aaY j).contDiffOn) htarget
    (fun j z _ i => hDU j z i) hl hdl (fun j => mul_pos (hs (j + N)).1 ht) hc
    (fun j => sub_nonneg.mpr (har (j + N)).1) (fun j => by dsimp [c]; linarith [(har (j + N)).2])
    bVO
  refine ⟨p, L, r, t, N, A, F, hr, ht, hA, hF, hK, ?_, hU, nQ, boc, aVp⟩
  intro j x hx
  have h := adX j x hx
  exact ⟨h.1, Metric.ball_subset_closedBall h.2.1, h.2.2⟩
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
private theorem fak
    {F H : Type*} [Qe F] [Qi ℝ F]
    [Qe H] [Qi ℝ H]
    {L : ℕ → F →L[ℝ] H} {v : ℕ → F} {L0 : F →L[ℝ] H} {v0 : F}
    (hL : Tendsto L atTop (𝓝 L0)) (hv : Tendsto v atTop (𝓝 v0)) :
    Tendsto (fun j => L j (v j)) atTop (𝓝 (L0 v0)) :=
  isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hL.prodMk_nhds hv)
theorem sNe
    {a b c : ℕ → ℝ} {a0 b0 : ℝ}
    (ha : Tendsto a atTop (𝓝 a0)) (hb : Tendsto b atTop (𝓝 b0))
    (hc : Tendsto c atTop (𝓝 0)) (hap : ∀ j, 0 < a j) (hcn : ∀ j, 0 ≤ c j)
    (hzero : a0 = 0 → b0 = 0) :
    Tendsto (fun j => (a j) ^ (c j) * b j) atTop (𝓝 b0) := by
  by_cases ha0 : a0 = 0
  · have hb0 := hzero ha0
    rw [hb0] at hb ⊢
    apply squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hb.norm)
    have cQ : ∀ᶠ j in atTop, a j < 1 :=
      ha.eventually (gt_mem_nhds (by simpa only [ha0] using zero_lt_one))
    filter_upwards [cQ] with j hj
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hap j).le _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one (hap j).le hj.le (hcn j))
  · simpa only [Real.rpow_zero, one_mul] using (ha.rpow hc (Or.inl ha0)).mul hb
variable {n : ℕ} {M : Type u} [Qb M]
  [Qf (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXT : Qe (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXU : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXV :
    Qe (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXW :
    Qi ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private theorem sNf
    (g : RiemannianMetric n M) (b : M) (u phi : aW → E) (z : aW)
    {C D P : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (hG : ‖g.c7 (extChartAt (𝓡 n) b).symm (u z)‖ ≤ C)
    (hDG : ‖fderiv ℝ (g.c7 (extChartAt (𝓡 n) b).symm) (u z)‖ ≤ C)
    (hu : ∀ i : Fin 2, ‖fderiv ℝ u z (e i)‖ ≤ D)
    (jw : ‖phi z‖ ≤ P) (c7M : ∀ i : Fin 2, ‖fderiv ℝ phi z (e i)‖ ≤ P) :
    ‖enR g b u (fun _ => 1) phi z‖ ≤
      2 * C * P * D ^ 2 + 4 * C * D * P := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let V := fun i : Fin 2 => fderiv ℝ u z (e i)
  have fO (i : Fin 2) :
      ‖fderiv ℝ G (u z) (phi z) (V i) (V i)‖ ≤ C * P * D ^ 2 := by
    calc
      _ ≤ ‖fderiv ℝ G (u z) (phi z)‖ * ‖V i‖ * ‖V i‖ :=
        (fderiv ℝ G (u z) (phi z)).le_opNorm₂ _ _
      _ ≤ (‖fderiv ℝ G (u z)‖ * ‖phi z‖) * ‖V i‖ * ‖V i‖ := by
        gcongr
        exact (fderiv ℝ G (u z)).le_opNorm _
      _ ≤ (C * P) * D * D := by
        gcongr
        · exact hu i
        · exact hu i
      _ = _ := by ring
  have kJ (i : Fin 2) :
      ‖G (u z) (V i) (fderiv ℝ phi z (e i))‖ ≤ C * D * P := by
    calc
      _ ≤ ‖G (u z)‖ * ‖V i‖ * ‖fderiv ℝ phi z (e i)‖ := (G (u z)).le_opNorm₂ _ _
      _ ≤ C * D * P := by
        gcongr
        · exact hu i
        · exact c7M i
  change ‖1 * ((∑ i : Fin 2, _) + 2 * ∑ i : Fin 2, _)‖ ≤ _
  rw [one_mul]
  calc
    _ ≤ ‖∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i) (V i)‖ +
        2 * ‖∑ i : Fin 2, G (u z) (V i) (fderiv ℝ phi z (e i))‖ := by
      simpa only [norm_mul, Real.norm_ofNat] using norm_add_le
        (∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i) (V i))
        (2 * ∑ i : Fin 2, G (u z) (V i) (fderiv ℝ phi z (e i)))
    _ ≤ (∑ _i : Fin 2, C * P * D ^ 2) + 2 * ∑ _i : Fin 2, C * D * P := by
      gcongr
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => fO i)
      · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => kJ i)
    _ = _ := by simp only [Fin.sum_univ_two]; ring
theorem sNg
    (g : RiemannianMetric n M) (b : M)
    (u : ℕ → aW → E) (u0 phi : aW → E)
    (lambda : ℕ → aW → ℝ) (rho c : ℕ → ℝ) (z : aW)
    {enM aWb : ℝ}
    (htarget : u0 z ∈ (extChartAt (𝓡 n) b).target)
    (hu : Tendsto (fun j => u j z) atTop (𝓝 (u0 z)))
    (hdu : Tendsto (fun j => fderiv ℝ (u j) z) atTop (𝓝 (fderiv ℝ u0 z)))
    (aaY : Tendsto (fun j => lambda j z) atTop (𝓝 enM))
    (hl0 : 0 < enM) (hl : ∀ j, 0 < lambda j z)
    (jD : Tendsto rho atTop (𝓝 aWb)) (hr : ∀ j, 0 < rho j)
    (hc : Tendsto c atTop (𝓝 0)) (hc0 : ∀ j, 0 ≤ c j) :
    let G := g.c7 (extChartAt (𝓡 n) b).symm
    let w := fun j y => ((rho j) ^ 2 +
      (∑ i : Fin 2, G (u j y) (fderiv ℝ (u j) y (e i))
        (fderiv ℝ (u j) y (e i))) / lambda j y) ^ (c j)
    Tendsto (fun j => enR g b (u j) (w j) phi z) atTop
      (𝓝 (a6l g b 1 u0
        (fun i y => fderiv ℝ u0 y (e i)) phi z)) := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let V := fun j (i : Fin 2) => fderiv ℝ (u j) z (e i)
  let V0 := fun i : Fin 2 => fderiv ℝ u0 z (e i)
  let Q := fun j => ∑ i : Fin 2, G (u j z) (V j i) (V j i)
  let Q0 := ∑ i : Fin 2, G (u0 z) (V0 i) (V0 i)
  let T := fun j => (∑ i : Fin 2, fderiv ℝ G (u j z) (phi z) (V j i) (V j i)) +
    2 * ∑ i : Fin 2, G (u j z) (V j i) (fderiv ℝ phi z (e i))
  let T0 := (∑ i : Fin 2, fderiv ℝ G (u0 z) (phi z) (V0 i) (V0 i)) +
    2 * ∑ i : Fin 2, G (u0 z) (V0 i) (fderiv ℝ phi z (e i))
  have hG : ContDiffAt ℝ ∞ G (u0 z) := (g.apf b).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds htarget)
  have hGt : Tendsto (fun j => G (u j z)) atTop (𝓝 (G (u0 z))) :=
    hG.continuousAt.tendsto.comp hu
  have sNh : Tendsto (fun j => fderiv ℝ G (u j z)) atTop (𝓝 (fderiv ℝ G (u0 z))) :=
    (hG.fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hu
  have hV (i : Fin 2) : Tendsto (fun j => V j i) atTop (𝓝 (V0 i)) :=
    fak hdu tendsto_const_nhds
  have hQ : Tendsto Q atTop (𝓝 Q0) :=
    tendsto_finsetSum _ (fun i _ => fak (fak hGt (hV i)) (hV i))
  have hT : Tendsto T atTop (𝓝 T0) :=
    (tendsto_finsetSum _ (fun i _ =>
      fak (fak
        (fak sNh tendsto_const_nhds) (hV i)) (hV i))).add
        ((tendsto_finsetSum _ (fun i _ =>
          fak (fak hGt (hV i)) tendsto_const_nhds)).const_mul 2)
  have bbN (y v : E) : 0 ≤ G y v v := by
    change 0 ≤ g.inner ((extChartAt (𝓡 n) b).symm y)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v)
    by_cases hv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) b).symm y v = 0
    · rw [hv]
      simp
    · exact (g.pos _ _ hv).le
  have hQ0 : 0 ≤ Q0 := Finset.sum_nonneg fun i _ => bbN _ _
  have hapos (j : ℕ) : 0 < (rho j) ^ 2 + Q j / lambda j z := by
    have hQj : 0 ≤ Q j := Finset.sum_nonneg fun i _ => bbN _ _
    have := hr j
    have := div_nonneg hQj (hl j).le
    positivity
  have hzero : aWb ^ 2 + Q0 / enM = 0 → T0 = 0 := by
    intro hz
    have hQz : Q0 = 0 := by
      have hd : Q0 / enM = 0 := by nlinarith [sq_nonneg aWb, div_nonneg hQ0 hl0.le]
      exact (div_eq_zero_iff).mp hd |>.resolve_right hl0.ne'
    obtain ⟨a, _, ha, _, _, _, hac⟩ := cOI g b isCompact_singleton
      (show {u0 z} ⊆ (extChartAt (𝓡 n) b).target from singleton_subset_iff.mpr htarget)
    have hVz (i : Fin 2) : V0 i = 0 := by
      have hle : G (u0 z) (V0 i) (V0 i) ≤ Q0 :=
        Finset.single_le_sum (fun k _ => bbN _ _) (Finset.mem_univ i)
      have hnorm : ‖V0 i‖ ^ 2 = 0 := by
        have hh := hac (u0 z) (mem_singleton _) (V0 i)
        nlinarith [sq_nonneg ‖V0 i‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    simp only [T0, hVz, map_zero, zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
  have ht := sNe
    ((jD.pow 2).add (hQ.div aaY hl0.ne')) hT hc hapos hc0 hzero
  simpa only [enR, a6l, sub_self, Real.rpow_zero,
    one_mul, G, V, V0, Q, T, T0, EuclideanSpace.basisFun_apply, Pi.div_apply] using! ht
open abq ah8
set_option maxHeartbeats 1600000 in
theorem sK0
    (g : RiemannianMetric n M) (b : M)
    (u : ℕ → aW → E) (u0 : aW → E)
    (lambda : ℕ → aW → ℝ) (enM : aW → ℝ)
    (rho c : ℕ → ℝ) {aWb C D R : ℝ} (center : aW)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) (Metric.ball center R))
    (aaY : ∀ j, ContDiffOn ℝ ∞ (lambda j) (Metric.ball center R))
    (hrange : ∀ j, MapsTo (u j) (Metric.ball center R) (extChartAt (𝓡 n) b).target)
    (cYo : MapsTo u0 (Metric.ball center R) (extChartAt (𝓡 n) b).target)
    (hlim : ∀ z ∈ Metric.ball center R, Tendsto (fun j => u j z) atTop (𝓝 (u0 z)))
    (a6o : ∀ z ∈ Metric.ball center R,
      Tendsto (fun j => fderiv ℝ (u j) z) atTop (𝓝 (fderiv ℝ u0 z)))
    (sNi : ∀ z ∈ Metric.ball center R,
      Tendsto (fun j => lambda j z) atTop (𝓝 (enM z)))
    (hl0 : ∀ z ∈ Metric.ball center R, 0 < enM z)
    (hl : ∀ j z, z ∈ Metric.ball center R → 0 < lambda j z)
    (jD : Tendsto rho atTop (𝓝 aWb)) (hr : ∀ j, 0 < rho j)
    (hr1 : ∀ j, rho j ≤ 1) (hc : Tendsto c atTop (𝓝 0))
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    (hcoeff : ∀ j z, z ∈ Metric.ball center R →
      ‖g.c7 (extChartAt (𝓡 n) b).symm (u j z)‖ ≤ C ∧
      ‖fderiv ℝ (g.c7 (extChartAt (𝓡 n) b).symm) (u j z)‖ ≤ C)
    (oR : ∀ j z, z ∈ Metric.ball center R → ∀ i : Fin 2,
      ‖fderiv ℝ (u j) z (e i)‖ ≤ D)
    (hq : ∀ j z, z ∈ Metric.ball center R →
      let G := g.c7 (extChartAt (𝓡 n) b).symm
      (∑ i : Fin 2, G (u j z) (fderiv ℝ (u j) z (e i))
        (fderiv ℝ (u j) z (e i))) / lambda j z ∈ Icc 0 1)
    (heq : ∀ j z, z ∈ Metric.ball center R →
      let G := g.c7 (extChartAt (𝓡 n) b).symm
      let Gamma := aaZ G
      let w := fun y => ((rho j) ^ 2 + (∑ i : Fin 2,
        G (u j y) (fderiv ℝ (u j) y (e i)) (fderiv ℝ (u j) y (e i))) /
          lambda j y) ^ (c j)
      ∑ i : Fin 2, aco Gamma (u j)
        (fun y => w y • fderiv ℝ (u j) y (e i)) (e i) z = 0)
    (phi : aW → E) (jw : ContDiff ℝ ∞ phi) (bKZ : HasCompactSupport phi)
    (bK0 : tsupport phi ⊆ Metric.ball center R) :
    IntegrableOn (a6l g b 1 u0
      (fun i y => fderiv ℝ u0 y (e i)) phi) (Metric.ball center R) ∧
    (∫ z in Metric.ball center R, a6l g b 1 u0
      (fun i y => fderiv ℝ u0 y (e i)) phi z) = 0 := by
  let O := Metric.ball center R
  let mu := volume.restrict O
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let q := fun j y => (∑ i : Fin 2, G (u j y) (fderiv ℝ (u j) y (e i))
    (fderiv ℝ (u j) y (e i))) / lambda j y
  let w := fun j y => ((rho j) ^ 2 + q j y) ^ (c j)
  let F := fun j => enR g b (u j) (w j) phi
  let F0 := a6l g b 1 u0 (fun i y => fderiv ℝ u0 y (e i)) phi
  have hw (j : ℕ) : ContDiffOn ℝ ∞ (w j) O := by
    intro z hz
    have huz := (hu j).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hGz := (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (hrange j hz))
    have hV (i : Fin 2) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (u j) y (e i)) z :=
      (huz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    have hQ := ContDiffAt.sum (s := Finset.univ)
      (fun i _ => (((hGz.comp z huz).clm_apply (hV i)).clm_apply (hV i)))
    have hqz := hQ.div ((aaY j).contDiffAt (Metric.isOpen_ball.mem_nhds hz)) (hl j z hz).ne'
    have hpos : 0 < (rho j) ^ 2 + q j z := by
      have := hr j
      have := (hq j z hz).1
      positivity
    exact (((contDiffAt_const (c := (rho j) ^ 2)).add hqz).rpow_const_of_ne
      hpos.ne').contDiffWithinAt
  have hF (j : ℕ) : Integrable (F j) ∧ (∫ z, F j z) = 0 :=
    sNb g b Metric.isOpen_ball (hu j) (hw j) (hrange j)
      jw bKZ bK0 (heq j)
  obtain ⟨P0, hP0⟩ := bKZ.exists_bound_of_continuous jw.continuous
  obtain ⟨P1, hP1⟩ := (bKZ.fderiv ℝ).exists_bound_of_continuous
    (jw.continuous_fderiv (by simp))
  let P := max 0 (max P0 P1)
  have hP : 0 ≤ P := le_max_left _ _
  have hpb (z) : ‖phi z‖ ≤ P := (hP0 z).trans ((le_max_left _ _).trans (le_max_right _ _))
  have sNj (z) (i : Fin 2) : ‖fderiv ℝ phi z (e i)‖ ≤ P := by
    calc
      _ ≤ ‖fderiv ℝ phi z‖ * ‖e i‖ := (fderiv ℝ phi z).le_opNorm _
      _ = ‖fderiv ℝ phi z‖ := by simp
      _ ≤ P := (hP1 z).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B := 2 * (2 * C * P * D ^ 2 + 4 * C * D * P)
  have hbound (j : ℕ) : ∀ᵐ z ∂mu, ‖F j z‖ ≤ B := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    have ha : (rho j) ^ 2 + q j z ≤ 2 := by
      have hs := sq_le_sq₀ (hr j).le (by norm_num : (0 : ℝ) ≤ 1) |>.mpr (hr1 j)
      nlinarith [(hq j z hz).2]
    have ha0 : 0 ≤ (rho j) ^ 2 + q j z := add_nonneg (sq_nonneg _) (hq j z hz).1
    have hw2 : w j z ≤ 2 := by
      calc
        _ ≤ (2 : ℝ) ^ c j := Real.rpow_le_rpow ha0 ha (hc0 j)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hc1 j)
        _ = 2 := Real.rpow_one _
    have hb := sNf g b (u j) phi z hC hD hP
      (hcoeff j z hz).1 (hcoeff j z hz).2 (oR j z hz) (hpb z) (sNj z)
    change ‖w j z * _‖ ≤ B
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ha0 _)]
    simpa only [enR, one_mul, B] using
      mul_le_mul hw2 hb (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hpoint : ∀ᵐ z ∂mu, Tendsto (fun j => F j z) atTop (𝓝 (F0 z)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact sNg g b u u0 phi lambda rho c z (cYo hz)
      (hlim z hz) (a6o z hz) (sNi z hz) (hl0 z hz) (fun j => hl j z hz)
      jD hr hc hc0
  have hm (j : ℕ) : AEStronglyMeasurable (F j) mu := (hF j).1.restrict.aestronglyMeasurable
  have hBm : Integrable (fun _ : aW => B) mu := integrable_const _
  have sNk : AEStronglyMeasurable F0 mu := aestronglyMeasurable_of_tendsto_ae _ hm hpoint
  have aYE : ∀ᵐ z ∂mu, ‖F0 z‖ ≤ B := by
    have hb : ∀ᵐ z ∂mu, ∀ j, ‖F j z‖ ≤ B := ae_all_iff.mpr hbound
    filter_upwards [hpoint, hb] with z hz hzb
    exact le_of_tendsto hz.norm (Eventually.of_forall hzb)
  have hF0 : Integrable F0 mu := hBm.mono' sNk aYE
  have ht := tendsto_integral_of_dominated_convergence (fun _ => B) hm hBm hbound hpoint
  have hzero (j : ℕ) : (∫ z in O, F j z) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, (hF j).2]
    intro z hz
    have hnot : z ∉ tsupport phi := fun h => hz (bK0 h)
    simp only [F, enR, image_eq_zero_of_notMem_tsupport hnot,
      fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot, zero_apply, map_zero,
      Finset.sum_const_zero, mul_zero, add_zero]
  refine ⟨hF0, ?_⟩
  exact tendsto_nhds_unique ht (by simpa only [mu, hzero] using
    (tendsto_const_nhds             : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
def gmE {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (i j : Fin 2) (x : Plane) : E :=
  fderiv ℝ χ x (EuclideanSpace.single j 1) • p i x +
    (fderiv ℝ χ x (EuclideanSpace.single i 1) • p j x +
      fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1) • u x)
theorem sJ9 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (H : Fin 2 → Fin 2 → Plane → E) (i j : Fin 2) (x : Plane) :
    eIk χ u p H i j x = χ x • H i j x + gmE χ u p i j x := by
  simp only [eIk, gmE, add_assoc]
private theorem norm_add_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b,
    sq_nonneg (‖a‖ - ‖b‖)]
private theorem sL3 {E : Type*} [Qe E] (H : Fin 2 → Fin 2 → E) :
    ‖∑ i : Fin 2, H i i‖ ^ 2 ≤ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ 2) := by
  simp only [Fin.sum_univ_two]
  have h := norm_add_sq (H 0 0) (H 1 1)
  nlinarith [sq_nonneg ‖H 0 1‖, sq_nonneg ‖H 1 0‖]
theorem sKa {E : Type*} [Qe E] [Qi ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    {N : ℝ} (hN : 0 ≤ N) (x : Plane)
    (hd : ∀ i : Fin 2, ‖fderiv ℝ χ x (EuclideanSpace.single i 1)‖ ≤ N)
    (hdd : ∀ i j : Fin 2,
      ‖fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single j 1)‖ ≤ N) :
    (∑ i : Fin 2, ∑ j : Fin 2, ‖gmE χ u p i j x‖ ^ 2) ≤
      12 * N ^ 2 * ((∑ i : Fin 2, ‖p i x‖ ^ 2) + ‖u x‖ ^ 2) := by
  have hterm (i j : Fin 2) : ‖gmE χ u p i j x‖ ^ 2 ≤
      3 * N ^ 2 * (‖p i x‖ ^ 2 + ‖p j x‖ ^ 2 + ‖u x‖ ^ 2) := by
    have hn : ‖gmE χ u p i j x‖ ≤ N * (‖p i x‖ + ‖p j x‖ + ‖u x‖) := by
      calc
        _ ≤ ‖fderiv ℝ χ x (EuclideanSpace.single j 1) • p i x‖ +
            (‖fderiv ℝ χ x (EuclideanSpace.single i 1) • p j x‖ +
              ‖fderiv ℝ (fun y => fderiv ℝ χ y (EuclideanSpace.single i 1)) x
                (EuclideanSpace.single j 1) • u x‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ N * ‖p i x‖ + (N * ‖p j x‖ + N * ‖u x‖) := by
          simp only [norm_smul]
          gcongr
          · exact hd j
          · exact hd i
          · exact hdd i j
        _ = _ := by ring
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
    have aGy : (‖p i x‖ + ‖p j x‖ + ‖u x‖) ^ 2 ≤
        3 * (‖p i x‖ ^ 2 + ‖p j x‖ ^ 2 + ‖u x‖ ^ 2) := by
      nlinarith [sq_nonneg (‖p i x‖ - ‖p j x‖), sq_nonneg (‖p i x‖ - ‖u x‖),
        sq_nonneg (‖p j x‖ - ‖u x‖)]
    have aeXD := mul_le_mul_of_nonneg_left aGy (sq_nonneg N)
    nlinarith
  calc
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        3 * N ^ 2 * (‖p i x‖ ^ 2 + ‖p j x‖ ^ 2 + ‖u x‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp only [Fin.sum_univ_two]; ring
theorem sJ7 {E : Type*} [Qe E] [Qi ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    {N : ℝ} (hN : 0 ≤ N) (x : Plane) (hχ : ‖χ x‖ ≤ 1)
    (hd : ∀ i : Fin 2, ‖fderiv ℝ χ x (EuclideanSpace.single i 1)‖ ≤ N) :
    (∑ i : Fin 2, ‖fDV χ u p i x‖ ^ 2) ≤
      2 * (∑ i : Fin 2, ‖p i x‖ ^ 2) + 4 * N ^ 2 * ‖u x‖ ^ 2 := by
  have ht (i : Fin 2) : ‖fDV χ u p i x‖ ^ 2 ≤
      2 * ‖p i x‖ ^ 2 + 2 * N ^ 2 * ‖u x‖ ^ 2 := by
    have h := norm_add_sq (χ x • p i x)
      (fderiv ℝ χ x (EuclideanSpace.single i 1) • u x)
    simp only [norm_smul, mul_pow] at h
    have hc2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hχ
    have hd2 := (sq_le_sq₀ (norm_nonneg _) hN).mpr (hd i)
    have h1 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖p i x‖)
    have h2 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg ‖u x‖)
    exact h.trans (by nlinarith)
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i
  exact h.trans_eq (by simp only [Fin.sum_univ_two]; ring)
theorem sJ8 {E : Type*} [Qe E] [Qi ℝ E]
    (H A R : Fin 2 → Fin 2 → E) (f : E) {c δ : ℝ}
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hA : ∀ i j, A i j = c • H i j + R i j)
    (hres : ‖(∑ i : Fin 2, H i i) - f‖ ≤
      δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ 2)) :
    ‖∑ i : Fin 2, A i i‖ ^ 2 ≤
      8 * δ ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2) +
        12 * (∑ i : Fin 2, ∑ j : Fin 2, ‖R i j‖ ^ 2) + 4 * ‖f‖ ^ 2 := by
  let eH := ∑ i : Fin 2, ∑ j : Fin 2, ‖H i j‖ ^ 2
  let eA := ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2
  let eR := ∑ i : Fin 2, ∑ j : Fin 2, ‖R i j‖ ^ 2
  have hH0 : 0 ≤ eH := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA0 : 0 ≤ eA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hR0 : 0 ≤ eR := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have aeXE : ‖(∑ i : Fin 2, H i i) - f‖ ^ 2 ≤ δ ^ 2 * eH := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (Real.sqrt_nonneg _))).mpr hres
    change ‖(∑ i : Fin 2, H i i) - f‖ ^ 2 ≤ (δ * Real.sqrt eH) ^ 2 at h
    simpa only [mul_pow, Real.sq_sqrt hH0] using h
  have htrace : ‖∑ i : Fin 2, H i i‖ ^ 2 ≤ 2 * δ ^ 2 * eH + 2 * ‖f‖ ^ 2 := by
    have h := norm_add_sq ((∑ i : Fin 2, H i i) - f) f
    rw [sub_add_cancel] at h
    nlinarith
  have hentry (i j : Fin 2) : c ^ 2 * ‖H i j‖ ^ 2 ≤
      2 * ‖A i j‖ ^ 2 + 2 * ‖R i j‖ ^ 2 := by
    have he : c • H i j = A i j + -R i j := by rw [hA]; abel
    have h := norm_add_sq (A i j) (-R i j)
    rw [← he, norm_smul, Real.norm_of_nonneg hc, mul_pow, norm_neg] at h
    exact h
  have aqO : c ^ 2 * eH ≤ 2 * eA + 2 * eR := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Finset.sum_le_sum (s := Finset.univ) fun j _ => hentry i j
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, eH, eA, eR] using h
  have sL4 : (∑ i : Fin 2, A i i) = c • (∑ i : Fin 2, H i i) +
      (∑ i : Fin 2, R i i) := by simp only [hA, Finset.sum_add_distrib, Finset.smul_sum]
  have h := norm_add_sq (c • (∑ i : Fin 2, H i i)) (∑ i : Fin 2, R i i)
  rw [← sL4, norm_smul, Real.norm_of_nonneg hc, mul_pow] at h
  have sL5 := sL3 R
  have h1 := mul_le_mul_of_nonneg_left htrace (sq_nonneg c)
  have h2 := mul_le_mul_of_nonneg_left aqO (sq_nonneg δ)
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hd2 : δ ^ 2 ≤ 1 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖f‖)
  have h4 := mul_le_mul_of_nonneg_right hd2 hR0
  change ‖∑ i : Fin 2, A i i‖ ^ 2 ≤ 8 * δ ^ 2 * eA + 12 * eR + 4 * ‖f‖ ^ 2
  change ‖∑ i : Fin 2, R i i‖ ^ 2 ≤ 2 * eR at sL5
  nlinarith
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sNB :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (m : ℕ)
      {u : Plane → Qa ℝ (Fin m)}
      {p : Fin 2 → Plane → Qa ℝ (Fin m)}
      {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
      {f : Plane → Qa ℝ (Fin m)},
      MemLp u 2 (volume.restrict (Metric.ball 0 2)) →
      (∀ i, MemLp (p i) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i b, aaK i (fun x => p i x b) (fun x => u x b)
        (Metric.ball 0 2)) →
      (∀ i j, MemLp (H i j) 2 (volume.restrict (Metric.ball 0 2))) →
      (∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b)
        (Metric.ball 0 2)) →
      MemLp f 4 (volume.restrict (Metric.ball 0 2)) →
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 2),
        ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
          δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) →
      ∀ a ∈ Metric.closedBall (0 : Plane) 1, ∀ r ∈ Ioc (0 : ℝ) 1,
        aJ5 H (Metric.ball a r) ≤
          C * (aJ5 H (Metric.ball 0 2) +
            Real.sqrt (∫ x in Metric.ball 0 2, ‖f x‖ ^ 4)) * Real.sqrt r := by
  obtain ⟨A, B, hA, hB, acM⟩ := sJE
  obtain ⟨q, δ, hq, hq4, hδ, cQ⟩ :=
    sJr hA.le (show 0 ≤ 2 * B by positivity)
  let C := (1 + 4 * B * Real.sqrt Real.pi / q) / q
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro m u p H f hu hp hw hH hwH hf hres a ha r hr
  let I := Real.sqrt (∫ x in Metric.ball (0 : Plane) 2, ‖f x‖ ^ 4)
  let F := 2 * B * Real.sqrt Real.pi * I
  let E : ℝ → ℝ := fun t => aJ5 H (Metric.ball a t)
  have hI : 0 ≤ I := Real.sqrt_nonneg _
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hsub {t : ℝ} (ht : t ≤ 1) : Metric.ball a t ⊆ Metric.ball (0 : Plane) 2 := by
    intro x hx
    have hx' := Metric.mem_ball.mp hx
    have ha' := Metric.mem_closedBall.mp ha
    have hd := dist_triangle x a (0 : Plane)
    exact Metric.mem_ball.mpr (by linarith)
  have hnonneg (t : ℝ) : 0 ≤ E t := integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hmono : MonotoneOn E (Ioc (0 : ℝ) 1) := by
    intro s hs t ht hst
    exact g8S (Metric.ball_subset_ball hst)
      (fun i j => (hH i j).mono_measure (Measure.restrict_mono (hsub ht.2) le_rfl))
  have hstep (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      E (q ^ 2 * t) ≤ q / 2 * E t + F * t := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball a t)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using
        (measure_ball_lt_top : volume (Metric.ball a t) < ⊤)⟩
    have hμ := Measure.restrict_mono (hsub ht.2) (le_rfl (a := volume))
    have hu' := hu.mono_measure hμ
    have hp' (i) := (hp i).mono_measure hμ
    have hH' (i j) := (hH i j).mono_measure hμ
    have hf' := hf.mono_measure hμ
    have hf2 : MemLp f 2 (volume.restrict (Metric.ball a t)) :=
      hf'.mono_exponent (by norm_num)
    have htr := sKd hH' hf2 hδ.le
      (hres.filter_mono (ae_mono hμ))
    have ayH := sKc hf a ht.1 (hsub ht.2)
    have hqt : q ^ 2 * t ≤ t / 4 := by
      have hq2 : q ^ 2 ≤ 1 / 4 := by nlinarith
      calc
        _ ≤ 1 / 4 * t := mul_le_mul_of_nonneg_right hq2 ht.1.le
        _ = _ := by ring
    have hb := acM m a ht.1 hu' hp'
      (fun i b => (hw i b).restrict Metric.isOpen_ball (hsub ht.2)) hH'
      (fun i j b => (hwH i j b).restrict Metric.isOpen_ball (hsub ht.2))
      (q ^ 2 * t) (mul_pos (sq_pos_of_pos hq) ht.1) hqt
    rw [mul_div_cancel_right₀ _ ht.1.ne'] at hb
    have hcoeff := cQ δ hδ.le le_rfl
    calc
      E (q ^ 2 * t) ≤ A * (q ^ 2) ^ 2 * E t +
          B * ∫ x in Metric.ball a t, ‖∑ i : Fin 2, H i i x‖ ^ 2 := hb
      _ ≤ A * (q ^ 2) ^ 2 * E t +
          B * (2 * δ ^ 2 * E t + 2 * ∫ x in Metric.ball a t, ‖f x‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htr hB)
      _ ≤ A * (q ^ 2) ^ 2 * E t +
          B * (2 * δ ^ 2 * E t + 2 * (Real.sqrt Real.pi * t * I)) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ayH (by norm_num))) hB)
      _ = (A * (q ^ 2) ^ 2 + (2 * B) * δ ^ 2) * E t + F * t := by
        dsimp only [F]
        ring
      _ ≤ q / 2 * E t + F * t :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff (hnonneg t)) le_rfl
  have hdec := sJt hq (by linarith : q < 1) hF
    (hnonneg 1) hmono hstep r hr
  have hE1 : E 1 ≤ aJ5 H (Metric.ball 0 2) :=
    g8S (hsub le_rfl) hH
  have aeYb : 0 ≤ aJ5 H (Metric.ball (0 : Plane) 2) :=
    integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hconstant : (E 1 + 2 * F / q) / q ≤
      C * (aJ5 H (Metric.ball 0 2) + I) := by
    dsimp only [C, F]
    apply (div_le_iff₀ hq).mpr
    rw [mul_right_comm ((1 + 4 * B * Real.sqrt Real.pi / q) / q),
      div_mul_cancel₀ _ hq.ne']
    have mD : 0 ≤ (4 * B * Real.sqrt Real.pi / q) *
        aJ5 H (Metric.ball 0 2) := by positivity
    rw [show 2 * (2 * B * Real.sqrt Real.pi * I) / q =
      (4 * B * Real.sqrt Real.pi / q) * I by ring]
    nlinarith
  exact hdec.trans (mul_le_mul_of_nonneg_right hconstant (Real.sqrt_nonneg r))
end PoincareMT.q6
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qn M] [Nonempty M] [NoncompactSpace M]
  [Qf (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qp M] [Qt M]
  [T2Space M]
  {g : RiemannianMetric 3 M}
theorem sDn
    (P : aHG g) (N : d9 g) :
    ∃ A B : Set M,
      IsOpen A ∧ IsOpen B ∧ IsConnected A ∧ IsConnected B ∧
      Disjoint A B ∧ A ∪ B = N.lKᶜ ∧
      frontier A = N.lK ∧ frontier B = N.lK ∧
      N.region (-N.epsilon⁻¹) 0 ⊆ A ∧
      N.region 0 N.epsilon⁻¹ ⊆ B ∧
      ((Ql (closure A) ∧ ¬Bornology.IsBounded
          (P.euclidean.symm.toHomeomorph '' B)) ∨
        (Ql (closure B) ∧ ¬Bornology.IsBounded
          (P.euclidean.symm.toHomeomorph '' A))) ∧
      (∀ r : ℝ, 0 < r →
        IsConnected (g7X g P.center r) ∧
        Ql (g7X g P.center r)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b →
        IsConnected (jgb g P.center a b) ∧
        Ql (jgb g P.center a b)) := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hneg, hpos,
      hbounded⟩ := N.sDo
    P.euclidean.symm.toHomeomorph
  have kH :
      (Ql (closure A) ∧ ¬Bornology.IsBounded
          (P.euclidean.symm.toHomeomorph '' B)) ∨
        (Ql (closure B) ∧ ¬Bornology.IsBounded
          (P.euclidean.symm.toHomeomorph '' A)) := by
    rcases hbounded with ⟨hAb, hBu⟩ | ⟨hBb, hAu⟩
    · exact Or.inl ⟨d9.nQC
        P.euclidean.symm.toHomeomorph hAb, hBu⟩
    · exact Or.inr ⟨d9.nQC
        P.euclidean.symm.toHomeomorph hBb, hAu⟩
  refine ⟨A, B, hA, hB, hAc, hBc, hdisj, hcover, hfA, hfB, hneg, hpos,
    kH, ?_, ?_⟩
  · intro r hr
    exact ⟨P.radial.sDp hr,
      P.radial.sDq hr⟩
  · intro a b ha hab
    exact ⟨P.radial.sDh ha hab,
      P.radial.sDi ha⟩
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface
theorem kQo {d e : Plane}
    (hd : d ≠ 0) (he : e ≠ 0) (hpos : ∀ c : ℝ, 0 < c → e ≠ c • d) :
    LinearIndependent ℝ (![d, e] : Fin 2 → Plane) ∨ ∃ c : ℝ, c < 0 ∧ e = c • d := by
  by_cases hi : LinearIndependent ℝ (![d, e] : Fin 2 → Plane)
  · exact Or.inl hi
  right
  rw [linearIndependent_fin2] at hi
  change ¬ (e ≠ 0 ∧ ∀ c : ℝ, c • e ≠ d) at hi
  have hn : ¬ ∀ c : ℝ, c • e ≠ d := fun h => hi ⟨he, h⟩
  push Not at hn
  obtain ⟨c, hc⟩ := hn
  have hcne : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    exact hd hc.symm
  have heq : e = c⁻¹ • d := by
    rw [← hc, smul_smul, inv_mul_cancel₀ hcne, one_smul]
  refine ⟨c⁻¹, ?_, heq⟩
  have hn : ¬ 0 < c⁻¹ := fun hp => hpos _ hp heq
  exact lt_of_le_of_ne (le_of_not_gt hn) (inv_ne_zero hcne)
theorem s69 (a d : Plane) {c : ℝ} (hc : c < 0) :
    ((fun t : ℝ => a + t • d) '' Ici (0 : ℝ)) ∪
      ((fun t : ℝ => a + t • (c • d)) '' Ici (0 : ℝ)) =
        range (fun t : ℝ => a + t • d) := by
  ext z
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact ⟨t, rfl⟩
    · refine ⟨t * c, ?_⟩
      change a + (t * c) • d = a + t • (c • d)
      rw [smul_smul]
  · rintro ⟨t, rfl⟩
    by_cases ht : 0 ≤ t
    · exact Or.inl ⟨t, ht, rfl⟩
    · refine Or.inr ⟨t / c, div_nonneg_of_nonpos (le_of_not_ge ht) hc.le, ?_⟩
      change a + (t / c) • (c • d) = a + t • d
      rw [smul_smul, div_mul_cancel₀ _ hc.ne]
theorem s7a
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l) {a d : Plane}
    (ha : l a = 0) (hd : d ≠ 0) (hld : l.linear d = 0) :
    range (fun t : ℝ => a + t • d) = {z | l z = 0} := by
  obtain ⟨v, hv⟩ := hl 1
  have hlv : l.linear (v - a) = 1 := by
    change l.linear (v -ᵥ a) = 1
    rw [l.linearMap_vsub, vsub_eq_sub, hv, ha, sub_zero]
  have hind : LinearIndependent ℝ (![v - a, d] : Fin 2 → Plane) := by
    rw [linearIndependent_fin2]
    refine ⟨hd, ?_⟩
    intro c he
    change c • d = v - a at he
    have h := congrArg l.linear he
    simp only [map_smul, hld, smul_zero, hlv] at h
    exact zero_ne_one h
  let b := basisOfLinearIndependentOfCardEqFinrank hind (by simp)
  have hrep (z : Plane) : z - a = b.repr (z - a) 0 • (v - a) +
      b.repr (z - a) 1 • d := by
    have h := b.sum_repr (z - a)
    simpa only [Fin.sum_univ_two, b, coe_basisOfLinearIndependentOfCardEqFinrank,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h.symm
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change l (a + t • d) = 0
    have h := l.map_vadd a (t • d)
    simpa only [vadd_eq_add, map_smul, hld, smul_zero, ha, add_zero, add_comm] using h
  · intro hz
    change l z = 0 at hz
    have hlz : l.linear (z - a) = 0 := by
      change l.linear (z -ᵥ a) = 0
      rw [l.linearMap_vsub, vsub_eq_sub, hz, ha, sub_zero]
    have h0 := congrArg l.linear (hrep z)
    simp only [hlz, map_add, map_smul, hlv, hld, add_zero,
      smul_eq_mul, mul_one, mul_zero] at h0
    refine ⟨b.repr (z - a) 1, ?_⟩
    have hr := hrep z
    rw [← h0, zero_smul, zero_add] at hr
    change a + (b.repr (z - a) 1) • d = z
    rw [← hr]
    abel
theorem n40 {a b : Plane} (hab : b ≠ a) :
    affineSegment ℝ a b =ᶠ[𝓝 a]
      (fun t : ℝ => a + t • (b - a)) '' Ici (0 : ℝ) := by
  have hd : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  filter_upwards [Metric.ball_mem_nhds a hd] with z hz
  apply propext
  rw [affineSegment_eq_segment, segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht.1, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  · rintro ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    have hnorm : t * ‖b - a‖ < ‖b - a‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht] using hz
    refine ⟨t, ⟨ht, by nlinarith⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
theorem n41 {X : Type*} [Qb X]
    {A B : Set X} {q : X} (h : A =ᶠ[𝓝 q] B) :
    frontier A =ᶠ[𝓝 q] frontier B := by
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.mp h
  filter_upwards [hVo.mem_nhds hqV] with z hz
  apply propext
  have he : A =ᶠ[𝓝 z] B := Filter.mem_of_superset (hVo.mem_nhds hz) hV
  change z ∈ closure A ∧ z ∉ interior A ↔ z ∈ closure B ∧ z ∉ interior B
  have hcomp : Aᶜ =ᶠ[𝓝 z] Bᶜ := by
    filter_upwards [he] with w hw
    exact congrArg Not hw
  have hi := Filter.EventuallyEq.mem_interior_iff he
  have hic := Filter.EventuallyEq.mem_interior_iff hcomp
  rw [interior_compl, interior_compl] at hic
  simpa only [mem_compl_iff, not_not] using (not_congr hic).and (not_congr hi)
theorem tbn
    {X Y : Type*} [Qb X] [Qb Y]
    (F : Qg X Y) (A : Set Y)
    (hA : IsClosed A) (l7 : closure (interior A) = A)
    {q : X} (hq : q ∈ F.source) :
    frontier ((interior (F ⁻¹' A))ᶜ) =ᶠ[𝓝 q] frontier (F ⁻¹' A) := by
  have cW : frontier (interior A) = frontier A := by
    rw [frontier, interior_interior, l7, frontier, hA.closure_eq]
  have hi : interior (F ⁻¹' A) =ᶠ[𝓝 q] F ⁻¹' interior A := by
    filter_upwards [F.open_source.mem_nhds hq] with z hz
    have h := congrArg (fun K : Set X => z ∈ K) (F.preimage_interior A)
    change (z ∈ interior (F ⁻¹' A)) = (F z ∈ interior A)
    simpa only [mem_inter_iff, hz, true_and, mem_preimage] using h.symm
  have hf := n41 hi
  rw [frontier_compl]
  filter_upwards [hf, F.open_source.mem_nhds hq] with z hzf hz
  have h₁ := congrArg (fun K : Set X => z ∈ K) (F.preimage_frontier (interior A))
  have h₂ := congrArg (fun K : Set X => z ∈ K) (F.preimage_frontier A)
  simp only [mem_inter_iff, hz, true_and, mem_preimage, cW] at h₁ h₂
  exact hzf.trans (h₁.symm.trans h₂)
private theorem n42
    {X : Type*} (F : Plane → X) (a d e : Plane) (γ δ : ℝ → X)
    (hγ : ∀ t, γ t = F (a + t • d))
    (hδ : ∀ t, δ t = F (a + t • e))
    (hne : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, γ t ≠ δ u)
    {c : ℝ} (hc : 0 < c) : e ≠ c • d := by
  intro he
  let t : ℝ := 1 / (c + 1)
  let u : ℝ := c * t
  have htpos : 0 < t := one_div_pos.mpr (by linarith)
  have hupos : 0 < u := mul_pos hc htpos
  have htu : t + u = 1 := by
    dsimp [u, t]
    field_simp
    ring
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨htpos, by linarith⟩
  have hu : u ∈ Ioo (0 : ℝ) 1 := ⟨hupos, by linarith⟩
  apply hne u hu t ht
  rw [hγ, hδ, he, smul_smul]
  congr 2
  change (c * t) • d = (t * c) • d
  rw [mul_comm c t]
namespace aeO.aqm
variable {S : Type*} [Qb S] [T2Space S]
  [Qf Plane S] [Qh (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem n37 :
    closure (interior (⋃ s, (B.face s).carrier)) = ⋃ s, (B.face s).carrier := by
  apply Poincare.Topology.fF7
    (fun s => (B.face s).carrier) (fun s => (B.face s).aoL)
  intro s
  rw [B.aCZ]
  exact ckN _ _ (B.aVt s)
omit [T2Space S] in
theorem dyi (i j : Bool) :
    P.aBb (i, j) (B.scale, 0) = B.akN i := by
  have h := B.c8l (i, j) 1 (by simp)
  rw [B.amf] at h
  rw [← B.dNK i j]
  simpa [adz, Fin.succAbove, Fin.lt_def] using h.symm
omit [T2Space S] in
theorem dyj (i j : Bool) :
    P.aBb (j, i) (0, B.scale) = B.akO i := by
  have h := B.dkV (j, i) 1 (by simp)
  rw [B.amf] at h
  rw [← B.dNL i j]
  simpa [adz] using h.symm
theorem tbo (i : Bool) :
    frontier (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (B.akN i)]
      ⋃ j : Bool, ((B.face (i, j)).boundary 0).map '' Icc (0 : ℝ) 1 := by
  have kO : ∀ᶠ z in 𝓝 (B.akN i), ∀ s : Bool × Bool,
      s.1 ≠ i → z ∉ (B.face s).carrier := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hs : s.1 = i
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn hs))
    · have hn := (B.cPc i s).not.mpr hs
      filter_upwards [(B.face s).aoL.isOpen_compl.mem_nhds hn] with z hz
      exact fun _ => hz
  filter_upwards [kO] with z hz
  apply propext
  rw [B.n4A]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.mp h
    have he : s.1 = i := by
      by_contra hn
      exact hz s hn ((B.face s).aoL.frontier_subset
        ((B.face s).aPE 0 hs))
    exact mem_iUnion.mpr ⟨s.2, by simpa only [← he] using hs⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨(i, j), hj⟩
theorem tbp (i : Bool) :
    frontier (⋃ s, (B.face s).carrier) =ᶠ[𝓝 (B.akO i)]
      ⋃ j : Bool, ((B.face (j, i)).boundary 0).map '' Icc (0 : ℝ) 1 := by
  have kO : ∀ᶠ z in 𝓝 (B.akO i), ∀ s : Bool × Bool,
      s.2 ≠ i → z ∉ (B.face s).carrier := by
    apply Filter.eventually_all.mpr
    intro s
    by_cases hs : s.2 = i
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn hs))
    · have hn := (B.cPd i s).not.mpr hs
      filter_upwards [(B.face s).aoL.isOpen_compl.mem_nhds hn] with z hz
      exact fun _ => hz
  filter_upwards [kO] with z hz
  apply propext
  rw [B.n4A]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := mem_iUnion.mp h
    have he : s.2 = i := by
      by_contra hn
      exact hz s hn ((B.face s).aoL.frontier_subset
        ((B.face s).aPE 0 hs))
    exact mem_iUnion.mpr ⟨s.1, by simpa only [← he] using hs⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨(j, i), hj⟩
omit [T2Space S] in
theorem n43
    (v : S) (s : Bool → Bool × Bool) (q : S)
    (lC : ∀ j, x (s j) = v)
    (hq : q ∈ (chartAt Plane v).source)
    (cW : frontier (⋃ i, (B.face i).carrier) =ᶠ[𝓝 q]
      ⋃ j, ((B.face (s j)).boundary 0).map '' Icc (0 : ℝ) 1) :
    frontier ((chartAt Plane v).symm ⁻¹' (⋃ i, (B.face i).carrier)) =ᶠ[
      𝓝 (chartAt Plane v q)]
      ⋃ j, affineSegment ℝ
        (chartAt Plane v (P.aBb (s j) (B.scale, 0)))
        (chartAt Plane v (P.aBb (s j) (0, B.scale))) := by
  let F := chartAt Plane v
  have he : F.symm (F q) = q := F.left_inv hq
  have ht : F q ∈ F.target := F.map_source hq
  have hcont : Tendsto F.symm (𝓝 (F q)) (𝓝 q) := by
    simpa only [he] using (F.continuousAt_symm ht).tendsto
  have hg := cW.comp_tendsto hcont
  have ahd (j : Bool) : ((B.face (s j)).boundary 0).map '' Icc (0 : ℝ) 1 =
      F.symm '' affineSegment ℝ
        (F (P.aBb (s j) (B.scale, 0)))
        (F (P.aBb (s j) (0, B.scale))) := by
    simpa only [lC, F] using B.gpu (s j)
  have htarget (j : Bool) : affineSegment ℝ
        (F (P.aBb (s j) (B.scale, 0)))
        (F (P.aBb (s j) (0, B.scale))) ⊆ F.target := by
    simpa only [lC, F] using B.jlP (s j)
  filter_upwards [hg, F.open_target.mem_nhds ht] with z hz hzt
  apply propext
  have hf : z ∈ frontier (F.symm ⁻¹' (⋃ i, (B.face i).carrier)) ↔
      F.symm z ∈ frontier (⋃ i, (B.face i).carrier) := by
    have h := congrArg (fun K : Set Plane => z ∈ K) (F.symm.preimage_frontier
      (⋃ i, (B.face i).carrier))
    exact propext_iff.mp (by
      simpa only [mem_inter_iff, F.symm_source, hzt, true_and, mem_preimage] using h.symm)
  change frontier (⋃ i, (B.face i).carrier) (F.symm z) =
    (⋃ j, ((B.face (s j)).boundary 0).map '' Icc (0 : ℝ) 1) (F.symm z) at hz
  refine hf.trans ((propext_iff.mp hz).trans ?_)
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    rw [ahd j] at hj
    obtain ⟨w, hw, hew⟩ := hj
    exact mem_iUnion.mpr ⟨j, F.symm.injOn (htarget j hw) hzt hew ▸ hw⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j, (ahd j).symm ▸ ⟨z, hj, rfl⟩⟩
theorem tbq (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v) :
    let a := chartAt Plane v (B.akN i)
    frontier ((chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier)) =ᶠ[𝓝 a]
      ⋃ j : Bool, (fun t : ℝ => a + t •
        (chartAt Plane v (B.akO j) - a)) '' Ici (0 : ℝ) := by
  let F := chartAt Plane v
  have hq : B.akN i ∈ F.source := by
    have h := B.cGO (i, true)
      ((B.cPc i (i, true)).mpr rfl)
    simpa only [lC, F] using h
  have hs := B.n43 v
    (fun j => (i, j)) (B.akN i) lC hq
    (B.tbo i)
  simp only [B.dyi, B.dyj] at hs
  have hr : ∀ᶠ z in 𝓝 (F (B.akN i)), ∀ j : Bool,
      affineSegment ℝ (F (B.akN i)) (F (B.akO j)) z =
        ((fun t : ℝ => F (B.akN i) + t •
          (F (B.akO j) - F (B.akN i))) '' Ici (0 : ℝ)) z := by
    apply Filter.eventually_all.mpr
    intro j
    apply n40
    have h := B.jk0 (i, j)
    simp only [lC, B.dyi, B.dyj] at h
    exact Ne.symm h
  filter_upwards [hs, hr] with z hsz hrz
  rw [hsz]
  apply propext
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j, (propext_iff.mp (hrz j)).mp hj⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j, (propext_iff.mp (hrz j)).mpr hj⟩
theorem tbr (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v) :
    let a := chartAt Plane v (B.akO i)
    frontier ((chartAt Plane v).symm ⁻¹' (⋃ s, (B.face s).carrier)) =ᶠ[𝓝 a]
      ⋃ j : Bool, (fun t : ℝ => a + t •
        (chartAt Plane v (B.akN j) - a)) '' Ici (0 : ℝ) := by
  let F := chartAt Plane v
  have hq : B.akO i ∈ F.source := by
    have h := B.cGO (true, i)
      ((B.cPd i (true, i)).mpr rfl)
    simpa only [lC, F] using h
  have hs := B.n43 v
    (fun j => (j, i)) (B.akO i) lC hq
    (B.tbp i)
  simp only [B.dyi, B.dyj] at hs
  have hr : ∀ᶠ z in 𝓝 (F (B.akO i)), ∀ j : Bool,
      affineSegment ℝ (F (B.akN j)) (F (B.akO i)) z =
        ((fun t : ℝ => F (B.akO i) + t •
          (F (B.akN j) - F (B.akO i))) '' Ici (0 : ℝ)) z := by
    apply Filter.eventually_all.mpr
    intro j
    rw [affineSegment_comm]
    apply n40
    have h := B.jk0 (j, i)
    simp only [lC, B.dyi, B.dyj] at h
    exact h
  filter_upwards [hs, hr] with z hsz hrz
  rw [hsz]
  apply propext
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j, (propext_iff.mp (hrz j)).mp hj⟩
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨j, (propext_iff.mp (hrz j)).mpr hj⟩
theorem n2A (i : Bool) (v : S)
    (lC : ∀ j, x (i, j) = v) {c : ℝ} (hc : 0 < c) :
    chartAt Plane v (B.akO true) - chartAt Plane v (B.akN i) ≠
      c • (chartAt Plane v (B.akO false) -
        chartAt Plane v (B.akN i)) := by
  let F := chartAt Plane v
  let a := F (B.akN i)
  have hp (j : Bool) (t : ℝ) : ((B.face (i, j)).boundary 0).map t =
      F.symm (a + t • (F (B.akO j) - a)) := by
    rw [B.ckL]
    simp only [lC, B.dyi, B.dyj]
    congr 1
    dsimp [a, F]
    module
  apply n42 F.symm a
    (F (B.akO false) - a) (F (B.akO true) - a)
    (((B.face (i, false)).boundary 0).map) (((B.face (i, true)).boundary 0).map)
    (hp false) (hp true) _ hc
  intro t ht u hu he
  have hm : ((B.face (i, false)).boundary 0).map t ∈ (B.face (i, true)).carrier := by
    rw [he]
    exact (B.face (i, true)).aoL.frontier_subset
      ((B.face (i, true)).aPE 0 ⟨u, Ioo_subset_Icc_self hu, rfl⟩)
  have hi := (B.d4o (i, false) (i, true) ht).mp hm
  exact Bool.noConfusion (congrArg Prod.snd hi)
theorem n2B (i : Bool) (v : S)
    (lC : ∀ j, x (j, i) = v) {c : ℝ} (hc : 0 < c) :
    chartAt Plane v (B.akN true) - chartAt Plane v (B.akO i) ≠
      c • (chartAt Plane v (B.akN false) -
        chartAt Plane v (B.akO i)) := by
  let F := chartAt Plane v
  let a := F (B.akO i)
  have hp (j : Bool) (t : ℝ) : ((B.face (j, i)).boundary 0).map (1 - t) =
      F.symm (a + t • (F (B.akN j) - a)) := by
    rw [B.ckL]
    simp only [lC, B.dyi, B.dyj]
    congr 1
    dsimp [a, F]
    module
  apply n42 F.symm a
    (F (B.akN false) - a) (F (B.akN true) - a)
    (fun t => ((B.face (false, i)).boundary 0).map (1 - t))
    (fun t => ((B.face (true, i)).boundary 0).map (1 - t)) (hp false) (hp true) _ hc
  intro t ht u hu he
  have htr : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hur : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hm : ((B.face (false, i)).boundary 0).map (1 - t) ∈ (B.face (true, i)).carrier := by
    rw [he]
    exact (B.face (true, i)).aoL.frontier_subset
      ((B.face (true, i)).aPE 0 ⟨1 - u, hur, rfl⟩)
  have hi := (B.d4o (false, i) (true, i) htr).mp hm
  exact Bool.noConfusion (congrArg Prod.fst hi)
end aeO.aqm
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem kRo
    (M : vE) (t : M.Triangle) {a b : M.Vertex}
    (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) {q : Plane}
    (hq : q ∈ openSegment ℝ (M.position a) (M.position b))
    (aEo : q ∈ interior M.tobzA.support) :
    ∃ u : M.Triangle, u ≠ t ∧ a ∈ u.1 ∧ b ∈ u.1 := by
  by_contra hnone
  have kO : ∀ u : M.Triangle, u ≠ t →
      q ∉ convexHull ℝ (range (acE M u)) := by
    intro u hut hqu
    have rP := jl2 M t u ha hb hab hq hqu
    exact hnone ⟨u, hut, rP⟩
  let A : Set Plane := ⋃ u : M.Triangle, ⋃ (_ : u ≠ t),
    convexHull ℝ (range (acE M u))
  have hclosed : IsClosed A := isClosed_iUnion_of_finite fun u =>
    isClosed_iUnion_of_finite fun (_ : u ≠ t) => (finite_range _).isClosed_convexHull ℝ
  have hqA : q ∉ A := by
    simp only [A, mem_iUnion]
    rintro ⟨u, hut, hqu⟩
    exact kO u hut hqu
  have hnhds : M.tobzA.support ∩ Aᶜ ∈ 𝓝 q :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.mp aEo)
      (hclosed.isOpen_compl.mem_nhds hqA)
  have hsub : M.tobzA.support ∩ Aᶜ ⊆
      convexHull ℝ (range (acE M t)) := by
    rintro z ⟨hz, hzA⟩
    rw [← dNN] at hz
    obtain ⟨u, hzu⟩ := mem_iUnion.mp hz
    by_cases hut : u = t
    · exact hut ▸ hzu
    · exact False.elim (hzA (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hut, hzu⟩⟩))
  have hint : q ∈ interior (convexHull ℝ (range (acE M t))) :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub)
  obtain ⟨c, hc0, hc1, dyv⟩ := cYZ M t ha hb hab
  rw [← dyv, c.interior_convexHull] at hint
  rw [openSegment_eq_image_lineMap] at hq
  obtain ⟨r, _, rfl⟩ := hq
  have h := hint 2
  norm_num [← hc0, ← hc1, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring,
    AffineBasis.coord_apply, Fin.ext_iff] at h
theorem tcb
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    (t : (M.amV
      (fun s => M.azs s ⊆ {z | 0 ≤ l z})).Triangle)
    {a b : M.Vertex} (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) (hbl : 0 < l (M.position b)) :
    ∃ u : (M.amV
      (fun s => M.azs s ⊆ {z | 0 ≤ l z})).Triangle,
      u ≠ t ∧ a ∈ u.1 ∧ b ∈ u.1 := by
  let N := M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})
  let path : ℝ → Plane := AffineMap.lineMap (M.position a) (M.position b)
  have hp : Qk path := by
    simp only [path]
    fun_prop
  have hint : ∀ᶠ r in 𝓝 (0 : ℝ), path r ∈ interior M.tobzA.support :=
    hp.continuousAt.eventually (isOpen_interior.mem_nhds
      (by simpa only [path, AffineMap.lineMap_apply_zero] using aRV))
  have hlt : ∀ᶠ r in 𝓝 (0 : ℝ), r < 1 := Iio_mem_nhds (by norm_num)
  have iJ : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      0 < r ∧ r < 1 ∧ path r ∈ interior M.tobzA.support := by
    filter_upwards [hint.filter_mono nhdsWithin_le_nhds,
      hlt.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with r hr hlt hpos
    exact ⟨hpos, hlt, hr⟩
  obtain ⟨r, hrpos, hrlt, jl3⟩ := iJ.exists
  have hrl : 0 < l (path r) := by
    simp only [path, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hal,
      mul_zero, zero_add]
    exact mul_pos hrpos hbl
  have hN : path r ∈ interior N.tobzA.support := by
    apply (isOpen_interior.inter (isOpen_Ioi.preimage l.continuous_of_finiteDimensional)).subset_interior_iff.mpr
      (show interior M.tobzA.support ∩ l ⁻¹' Ioi (0 : ℝ) ⊆
        N.tobzA.support from fun z hz =>
          kRp M l hl hmono hz.1 hz.2.le)
    exact ⟨jl3, hrl⟩
  exact kRo N t ha hb hab
    (by rw [openSegment_eq_image_lineMap]; exact ⟨r, ⟨hrpos, hrlt⟩, rfl⟩) hN
theorem gpx (b : Qr (Fin 3) ℝ Plane) (z : Plane) :
    z - b 0 = b.coord 1 z • (b 1 - b 0) + b.coord 2 z • (b 2 - b 0) := by
  have hs := b.sum_coord_apply_eq_one z
  have hz := b.linear_combination_coord_eq_self z
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hs hz
  change b.coord 0 z + (b.coord 1 z + b.coord 2 z) = 1 at hs
  change b.coord 0 z • b 0 + (b.coord 1 z • b 1 + b.coord 2 z • b 2) = z at hz
  nth_rw 1 [← hz]
  have h0 : b.coord 0 z = 1 - b.coord 1 z - b.coord 2 z := by linarith
  rw [h0]
  module
section tcc
variable {V : Type*} [Qe V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
theorem n5B
    (o : Qs ℝ V (Fin 2)) {x y : V} (hx : x ≠ 0) (hy : y ≠ 0)
    (hangle : InnerProductGeometry.angle x y ∈ Ioo 0 Real.pi) :
    (InnerProductGeometry.angle x y : Real.Angle) =
      ((o.oangle x y).sign : ℤ) • o.oangle x y := by
  rcases SignType.trichotomy (o.oangle x y).sign with hs | hs | hs
  · rw [hs, SignType.coe_neg_one, neg_one_zsmul,
      o.oangle_eq_neg_angle_of_sign_eq_neg_one hs, neg_neg]
  · rcases o.eq_zero_or_angle_eq_zero_or_pi_of_sign_oangle_eq_zero hs with
      h | h | h | h
    · exact False.elim (hx h)
    · exact False.elim (hy h)
    · exact False.elim (hangle.1.ne' h)
    · exact False.elim (hangle.2.ne h)
  · rw [hs, SignType.coe_one, one_zsmul, o.oangle_eq_angle_of_sign_eq_one hs]
theorem tcd
    (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (b c : Qr (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (hdisjoint : Disjoint (interior (convexHull ℝ (range b)))
      (interior (convexHull ℝ (range c)))) :
    (o.oangle (L (c 1 - c 0)) (L (c 2 - c 0))).sign =
      -(o.oangle (L (b 1 - b 0)) (L (b 2 - b 0))).sign := by
  have hneg := fGc b c h0 h1 hdisjoint
  rw [← h0, ← h1, gpx b (c 2), map_add, map_smul, map_smul,
    o.oangle_sign_smul_add_smul_right]
  simp [hneg]
end tcc
def eJY (M : vE) (t : M.Triangle)
    (a b : M.Vertex) (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) :
    Qr (Fin 3) ℝ Plane :=
  Classical.choose (cYZ M t ha hb hab)
theorem fGd (M : vE) (t : M.Triangle)
    (a b : M.Vertex) (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) :
    eJY M t a b ha hb hab 0 = M.position a :=
  (Classical.choose_spec (cYZ M t ha hb hab)).1
theorem gpy (M : vE) (t : M.Triangle)
    (a b : M.Vertex) (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) :
    eJY M t a b ha hb hab 1 = M.position b :=
  (Classical.choose_spec (cYZ M t ha hb hab)).2.1
theorem gpz (M : vE) (t : M.Triangle)
    (a b : M.Vertex) (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b) :
    range (eJY M t a b ha hb hab) = range (acE M t) :=
  (Classical.choose_spec (cYZ M t ha hb hab)).2.2
private theorem tce
    (b c : Qr (Fin 3) ℝ Plane) (h0 : b 0 = c 0) (h1 : b 1 = c 1)
    (hr : range b = range c) : b 2 = c 2 := by
  have hm : b 2 ∈ range c := hr ▸ mem_range_self (2 : Fin 3)
  obtain ⟨i, hi⟩ := hm
  fin_cases i
  · have := b.ind.injective (h0.trans hi)
    exact False.elim ((by decide : (0 : Fin 3) ≠ 2) this)
  · have := b.ind.injective (h1.trans hi)
    exact False.elim ((by decide : (1 : Fin 3) ≠ 2) this)
  · exact hi.symm
theorem tcf
    (M : vE) (t : M.Triangle)
    (a b : M.Vertex) (ha : a ∈ t.1) (hb : b ∈ t.1) (hab : a ≠ b)
    (c : Qr (Fin 3) ℝ Plane) (hc0 : c 0 = M.position a)
    (hc1 : c 1 = M.position b) (hr : range c = range (acE M t)) :
    eJY M t a b ha hb hab 2 = c 2 :=
  tce _ _
    ((fGd M t a b ha hb hab).trans hc0.symm)
    ((gpy M t a b ha hb hab).trans hc1.symm)
    ((gpz M t a b ha hb hab).trans hr.symm)
def fGe (M : vE) (t : M.Triangle) (a : M.Vertex)
    (ha : a ∈ t.1) : Qr (Fin 3) ℝ Plane :=
  let h := Finset.exists_mem_ne (show 1 < t.1.card by rw [M.bkc t.1 t.2]; decide) a
  eJY M t a (Classical.choose h) ha (Classical.choose_spec h).1
    (Classical.choose_spec h).2.symm
theorem n5C (M : vE) (t : M.Triangle) (a : M.Vertex)
    (ha : a ∈ t.1) : fGe M t a ha 0 = M.position a := by
  unfold fGe
  exact fGd _ _ _ _ _ _ _
theorem n5D (M : vE) (t : M.Triangle) (a : M.Vertex)
    (ha : a ∈ t.1) : range (fGe M t a ha) = range (acE M t) := by
  unfold fGe
  exact gpz _ _ _ _ _ _ _
section tcg
variable {V : Type*} [Qe V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
private theorem tch (b : Qr (Fin 3) ℝ Plane)
    (e : Equiv.Perm (Fin 3)) : range (b.reindex e) = range b := by
  simp only [AffineBasis.coe_reindex, range_comp, Equiv.range_eq_univ, image_univ]
def crH (M : vE) (L : Plane →ₗ[ℝ] V)
    (a : M.Vertex) (t : M.Triangle) : ℝ :=
  if ha : a ∈ t.1 then
    let b := fGe M t a ha
    InnerProductGeometry.angle (L (b 1 - b 0)) (L (b 2 - b 0))
  else 0
omit [Fact (Module.finrank ℝ V = 2)] in
theorem kRq (L : Plane →ₗ[ℝ] V)
    (hL : Function.Injective L) (b : Qr (Fin 3) ℝ Plane) :
    InnerProductGeometry.angle (L (b 1 - b 0)) (L (b 2 - b 0)) ∈ Ioo 0 Real.pi := by
  have hnot (c : ℝ) : L (b 2 - b 0) ≠ c • L (b 1 - b 0) := by
    intro h
    have heq : b 2 - b 0 = c • (b 1 - b 0) := hL (h.trans (map_smul L c _).symm)
    have jU := congrArg (b.coord 2).linear heq
    have hval (i : Fin 3) : (b.coord 2).linear (b i - b 0) =
        b.coord 2 (b i) - b.coord 2 (b 0) := (b.coord 2).linearMap_vsub _ _
    rw [map_smul, hval 2, hval 1] at jU
    norm_num [AffineBasis.coord_apply, Fin.ext_iff] at jU
  constructor
  · apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _)
    intro h
    obtain ⟨_, c, _, hc⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h.symm
    exact hnot c hc
  · apply lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _)
    intro h
    obtain ⟨_, c, _, hc⟩ := InnerProductGeometry.angle_eq_pi_iff.mp h
    exact hnot c hc
def bOx (M : vE) (o : Qs ℝ V (Fin 2))
    (L : Plane →ₗ[ℝ] V) (a b : M.Vertex) (t : M.Triangle) : ℤ :=
  if h : a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b then
    ((o.oangle (L (M.position b - M.position a))
      (L (eJY M t a b h.1 h.2.1 h.2.2 2 - M.position a))).sign : ℤ)
  else 0
theorem tci
    (M : vE) (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (t u : M.Triangle) (htu : t ≠ u) {a b : M.Vertex} (hab : a ≠ b)
    (hat : a ∈ t.1) (hbt : b ∈ t.1) (hau : a ∈ u.1) (hbu : b ∈ u.1) :
    bOx M o L a b u = -bOx M o L a b t := by
  unfold bOx
  rw [dif_pos (show a ∈ u.1 ∧ b ∈ u.1 ∧ a ≠ b from ⟨hau, hbu, hab⟩),
    dif_pos (show a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b from ⟨hat, hbt, hab⟩)]
  have hs := tcd o L
    (eJY M t a b hat hbt hab) (eJY M u a b hau hbu hab)
    (by rw [fGd, fGd])
    (by rw [gpy, gpy]) (by
      rw [gpz, gpz]
      exact fGf M t u htu hab hat hbt hau hbu)
  rw [fGd, fGd, gpy, gpy] at hs
  simpa only [SignType.coe_neg] using congrArg (fun s : SignType => (s : ℤ)) hs
theorem kRr
    (M : vE) (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (t : M.Triangle) (a b : M.Vertex) (hat : a ∈ t.1) (hbt : b ∈ t.1) (hab : a ≠ b)
    (c : Qr (Fin 3) ℝ Plane) (hc0 : c 0 = M.position a)
    (hc1 : c 1 = M.position b) (hr : range c = range (acE M t)) :
    bOx M o L a b t =
      ((o.oangle (L (c 1 - c 0)) (L (c 2 - c 0))).sign : ℤ) := by
  unfold bOx
  rw [dif_pos (show a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b from ⟨hat, hbt, hab⟩),
    tcf M t a b hat hbt hab c hc0 hc1 hr, hc0, hc1]
theorem tcj
    {A : Type*} [AddCommGroup A]
    (M : vE) (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (t : M.Triangle) (a b c : M.Vertex)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (d : Qr (Fin 3) ℝ Plane)
    (hd0 : d 0 = M.position a) (hd1 : d 1 = M.position b) (hd2 : d 2 = M.position c)
    (hr : range d = range (acE M t)) (φ : M.Vertex → A) :
    (∑ v : M.Vertex, bOx M o L a v t • φ v) =
      ((o.oangle (L (d 1 - d 0)) (L (d 2 - d 0))).sign : ℤ) • (φ b - φ c) := by
  have ht : t.1 = {a, b, c} := by
    ext v
    have hv : v ∈ t.1 ↔ M.position v ∈ range d := by
      rw [hr, aJD]
      exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, hw, heq⟩ => M.be9 heq ▸ hw⟩
    rw [hv]
    simp only [Finset.mem_insert, Finset.mem_singleton, mem_range]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (M.be9 (hd0.symm.trans hi).symm)
      · exact Or.inr (Or.inl (M.be9 (hd1.symm.trans hi).symm))
      · exact Or.inr (Or.inr (M.be9 (hd2.symm.trans hi).symm))
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, hd0⟩
      · exact ⟨1, hd1⟩
      · exact ⟨2, hd2⟩
  have hat : a ∈ t.1 := by rw [ht]; simp
  have hbt : b ∈ t.1 := by rw [ht]; simp
  have hct : c ∈ t.1 := by rw [ht]; simp
  have ha : bOx M o L a a t = 0 := by simp [bOx]
  have hb := kRr M o L t a b hat hbt hab d hd0 hd1 hr
  let d' := d.reindex (Equiv.swap (1 : Fin 3) 2)
  have hc := kRr M o L t a c hat hct hac d'
    (by simpa [d', AffineBasis.reindex_apply, Equiv.swap_apply_def, Fin.ext_iff] using hd0)
    (by simpa [d', AffineBasis.reindex_apply] using hd2)
    ((tch d _).trans hr)
  have hd' : d' 2 = d 1 := by simp [d', AffineBasis.reindex_apply]
  have tck : d' 0 = d 0 := by
    simp [d', AffineBasis.reindex_apply, Equiv.swap_apply_def, Fin.ext_iff]
  have tcl : d' 1 = d 2 := by simp [d', AffineBasis.reindex_apply]
  rw [hd', tck, tcl, o.oangle_rev, Real.Angle.sign_neg, SignType.coe_neg] at hc
  have hsum : (∑ v : M.Vertex, bOx M o L a v t • φ v) =
      ∑ v ∈ ({a, b, c} : Finset M.Vertex), bOx M o L a v t • φ v := by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro v _ hv
    rw [bOx, dif_neg, zero_smul]
    exact fun h => hv (ht ▸ h.2.1)
  rw [hsum, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    ha, hb, hc, zero_smul, zero_add, neg_smul, smul_sub]
  exact (sub_eq_add_neg _ _).symm
theorem n5E
    (M : vE) (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    (hL : Function.Injective L) (a : M.Vertex) (t : M.Triangle) (r : V) (hr : r ≠ 0) :
    (crH M L a t : Real.Angle) =
      -∑ v : M.Vertex, bOx M o L a v t •
        o.oangle r (L (M.position v - M.position a)) := by
  by_cases hat : a ∈ t.1
  · let d := fGe M t a hat
    have hd0 : d 0 = M.position a := n5C M t a hat
    have hdR : range d = range (acE M t) := n5D M t a hat
    obtain ⟨b, hb, hbd⟩ : d 1 ∈ M.position '' (t.1 : Set M.Vertex) := by
      rw [← aJD, ← hdR]
      exact mem_range_self 1
    obtain ⟨c, hc, hcd⟩ : d 2 ∈ M.position '' (t.1 : Set M.Vertex) := by
      rw [← aJD, ← hdR]
      exact mem_range_self 2
    have hab : a ≠ b := by
      intro h
      have := d.ind.injective (hd0.trans ((congrArg M.position h).trans hbd))
      exact (by decide : (0 : Fin 3) ≠ 1) this
    have hac : a ≠ c := by
      intro h
      have := d.ind.injective (hd0.trans ((congrArg M.position h).trans hcd))
      exact (by decide : (0 : Fin 3) ≠ 2) this
    have hbc : b ≠ c := by
      intro h
      have := d.ind.injective (hbd.symm.trans ((congrArg M.position h).trans hcd))
      exact (by decide : (1 : Fin 3) ≠ 2) this
    have hx : L (d 1 - d 0) ≠ 0 := by
      intro h
      have heq : d 1 - d 0 = 0 := hL (h.trans (map_zero L).symm)
      exact (by decide : (1 : Fin 3) ≠ 0) (d.ind.injective (sub_eq_zero.mp heq))
    have hy : L (d 2 - d 0) ≠ 0 := by
      intro h
      have heq : d 2 - d 0 = 0 := hL (h.trans (map_zero L).symm)
      exact (by decide : (2 : Fin 3) ≠ 0) (d.ind.injective (sub_eq_zero.mp heq))
    rw [tcj M o L t a b c hab hac hbc
      d hd0 hbd.symm hcd.symm hdR]
    rw [← hd0, hbd, hcd, ← smul_neg, neg_sub,
      o.oangle_sub_left hr hx hy]
    rw [crH, dif_pos hat]
    exact n5B o hx hy (kRq L hL d)
  · rw [crH, dif_neg hat]
    simp [bOx, hat]
theorem n5F
    (M : vE) (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V)
    {a b : M.Vertex} (hab : a ≠ b)
    (t u : M.Triangle) (htu : t ≠ u)
    (hat : a ∈ t.1) (hbt : b ∈ t.1) (hau : a ∈ u.1) (hbu : b ∈ u.1) :
    ∑ s : M.Triangle, bOx M o L a b s = 0 := by
  have aXV : ∀ s : M.Triangle, a ∈ s.1 → b ∈ s.1 → s = t ∨ s = u := by
    intro s has hbs
    by_contra h
    push Not at h
    have hsub : ({t, u, s} : Finset M.Triangle) ⊆
        Finset.univ.filter (fun w : M.Triangle => a ∈ w.1 ∧ b ∈ w.1) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp [hat, hbt, hau, hbu, has, hbs]
    have hc := (Finset.card_le_card hsub).trans (kRs M hab)
    simp [htu, h.1.symm, h.2.symm] at hc
  have heq : (∑ s : M.Triangle, bOx M o L a b s) =
      ∑ s ∈ ({t, u} : Finset M.Triangle), bOx M o L a b s := by
    apply (Finset.sum_subset (Finset.subset_univ ({t, u} : Finset M.Triangle)) ?_).symm
    intro s _ hs
    simp only [bOx]
    split_ifs with h
    · exact False.elim (hs (by simpa using aXV s h.1 h.2.1))
    · rfl
  rw [heq, Finset.sum_pair htu,
    tci M o L t u htu hab hat hbt hau hbu,
    add_neg_cancel]
theorem tcm
    {A : Type*} [AddCommGroup A]
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V) (a : M.Vertex)
    (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) (φ : M.Vertex → A)
    (hφ : ∀ b, l (M.position b) = 0 → φ b = 0) :
    ∑ t : (M.amV
      (fun s => M.azs s ⊆ {z | 0 ≤ l z})).Triangle,
      ∑ b : M.Vertex, bOx
        (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z}))
        o L a b t • φ b = 0 := by
  let N := M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hbl : l (M.position b) = 0
  · simp only [hφ b hbl, smul_zero, Finset.sum_const_zero]
  · by_cases aXV : ∃ t : N.Triangle, a ∈ t.1 ∧ b ∈ t.1 ∧ a ≠ b
    · obtain ⟨t, hat, hbt, hab⟩ := aXV
      have hbpos : 0 < l (M.position b) := by
        apply lt_of_le_of_ne _ (Ne.symm hbl)
        exact ((M.bOy _).mp t.2).2
          (subset_convexHull ℝ _ ⟨b, hbt, rfl⟩)
      obtain ⟨u, hut, hau, hbu⟩ := tcb
        M l hl hmono t hat hbt hab aRV hal hbpos
      rw [← Finset.sum_smul, n5F
        N o L hab t u hut.symm hat hbt hau hbu, zero_smul]
    · apply Finset.sum_eq_zero
      intro t _
      rw [bOx, dif_neg (fun h => aXV ⟨t, h⟩), zero_smul]
end tcg
theorem tcn (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) :
    ∃ w : Plane, w ≠ 0 ∧ l.linear w = 0 ∧
      ∀ v : Plane, l.linear v = 0 → ∃ c : ℝ, v = c • w := by
  have hrange : LinearMap.range l.linear = ⊤ :=
    LinearMap.range_eq_top.mpr (l.linear_surjective_iff.mpr hl)
  have hdim := l.linear.finrank_range_add_finrank_ker
  rw [hrange, finrank_top] at hdim
  have hker : Module.finrank ℝ (LinearMap.ker l.linear) = 1 := by
    simp only [Plane, Module.finrank_self, finrank_euclideanSpace_fin] at hdim
    exact Nat.add_left_cancel (hdim.trans (by norm_num : 2 = 1 + 1))
  obtain ⟨w, hw, c8v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (by rw [hker] :
      1 ≤ Module.finrank ℝ (LinearMap.ker l.linear)))
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hker hw c8v
  refine ⟨w, c8v, hw, ?_⟩
  intro v hv
  have hmem : v ∈ Submodule.span ℝ {w} := by rw [← hspan]; exact hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hc.symm⟩
section tco
variable {V : Type*} [Qe V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]
private theorem tcp
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    (o : Qs ℝ V (Fin 2)) (L : Plane →ₗ[ℝ] V) (hL : Function.Injective L)
    (a : M.Vertex) (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) :
    (2 : ℤ) • ((∑ t : (M.amV
      (fun s => M.azs s ⊆ {z | 0 ≤ l z})).Triangle,
        crH (M.amV
          (fun s => M.azs s ⊆ {z | 0 ≤ l z})) L a t : ℝ) : Real.Angle) = 0 := by
  let N := M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})
  obtain ⟨w, hw, hwl, hspan⟩ := tcn l hl
  have hLw : L w ≠ 0 := fun h => hw (hL (h.trans (map_zero L).symm))
  let φ : M.Vertex → Real.Angle := fun v =>
    (2 : ℤ) • o.oangle (L w) (L (M.position v - M.position a))
  have hφ : ∀ v, l (M.position v) = 0 → φ v = 0 := by
    intro v hv
    have hdir : l.linear (M.position v - M.position a) = 0 := by
      change l.linear (M.position v -ᵥ M.position a) = 0
      rw [l.linearMap_vsub, hv, hal, vsub_self]
    obtain ⟨c, hc⟩ := hspan _ hdir
    have hs := (o.oangle_eq_zero_or_eq_pi_iff_right_eq_smul
      (x := L w) (y := L (M.position v - M.position a))).mpr
      (Or.inr ⟨c, by rw [hc, map_smul]⟩)
    rcases hs with hs | hs
    · simp only [φ, hs, smul_zero]
    · simp only [φ, hs, Real.Angle.two_zsmul_coe_pi]
  have hcancel := tcm
    M l hl hmono o L a aRV hal φ hφ
  change (2 : ℤ) • ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) = 0
  have hcoe : ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) =
      ∑ t : N.Triangle, (crH N L a t : Real.Angle) :=
    map_sum Real.Angle.coeHom _ _
  rw [hcoe]
  simp_rw [n5E N o L hL a _ (L w) hLw]
  rw [Finset.smul_sum]
  simp_rw [smul_neg, Finset.smul_sum, smul_comm (2 : ℤ)]
  rw [Finset.sum_neg_distrib]
  exact neg_eq_zero.mpr hcancel
end tco
section Metric
variable {S : Type*} [Qb S]
  [Qf (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
theorem jl4
    (g : RiemannianMetric 2 S) (p : S) (v w : TangentSpace (𝓡 2) p) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
    g.agT p v w = InnerProductGeometry.angle v w := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold RiemannianMetric.agT InnerProductGeometry.angle
  change Real.arccos (inner ℝ
    ((Real.sqrt (inner ℝ v v))⁻¹ • v) ((Real.sqrt (inner ℝ w w))⁻¹ • w)) = _
  simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
    real_inner_smul_left, inner_smul_right, mul_inv_rev, div_eq_mul_inv]
  congr 1
  ring
theorem n5G
    (g : RiemannianMetric 2 S) (F : OpenPartialHomeomorph Plane S)
    (M : vE) (a : M.Vertex)
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hM : M.tobzA.support ⊆ F.source) (ha : M.position a ∈ F.source) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
      ⟨g.toRiemannianMetric⟩
    afF g F M (F (M.position a)) =
      ∑ t : M.Triangle, crH M
        (mfderiv (𝓡 2) (𝓡 2) F (M.position a)).toLinearMap a t := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold afF
  apply Finset.sum_congr rfl
  intro t _
  by_cases hat : a ∈ t.1
  · let d := fGe M t a hat
    have hd0 : d 0 = M.position a := n5C M t a hat
    have hdR : range d = range (acE M t) := n5D M t a hat
    have hdS : convexHull ℝ (range d) ⊆ F.source := by
      rw [hdR]
      exact (aMZ M t).trans hM
    rw [d4v g F _ d hdR.symm]
    have heq (i : Fin 3) : F (d i) = F (M.position a) ↔ i = 0 := by
      constructor
      · intro h
        exact d.ind.injective ((F.injOn
          (hdS (subset_convexHull ℝ _ (mem_range_self i))) ha h).trans hd0.symm)
      · rintro rfl
        exact congrArg F hd0
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [crH, dif_pos hat]
    change g.agT (F (d 0)) (anp F d 0 1)
      (anp F d 0 2) = _
    rw [bzY F d hF hdS,
      bzY F d hF hdS]
    dsimp only [TangentSpace]
    rw [hd0]
    exact jl4 g _ _ _
  · rw [crH, dif_neg hat]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    have hpos := F.injOn (hM (aMZ M t
      (subset_convexHull ℝ _ (mem_range_self i)))) ha h
    change M.position (M.akA t i) = M.position a at hpos
    exact hat (M.be9 hpos ▸ M.bbU t i)
theorem tcq
    (g : RiemannianMetric 2 S) (F : Qg Plane S)
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    (hF : Qd (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source)
    (a : M.Vertex) (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) :
    ∃ n : ℤ, afF g F
      (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z}))
      (F (M.position a)) = n * Real.pi := by
  let : Bundle.RiemannianBundle (Qc (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let p := F (M.position a)
  let : Fact (Module.finrank ℝ (Qc (𝓡 2) p) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let o : Qs ℝ (Qc (𝓡 2) p) (Fin 2) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let L : Plane →ₗ[ℝ] Qc (𝓡 2) p :=
    (mfderiv (𝓡 2) (𝓡 2) F (M.position a)).toLinearMap
  have ha : M.position a ∈ F.source := hM (interior_subset aRV)
  have hL : Function.Injective L :=
    (show F.MDifferentiable (𝓡 2) (𝓡 2) from
      ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩).mfderiv_injective ha
  let N := M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})
  have heq := n5G g F N a hF
    ((fGg M _).trans hM) ha
  change afF g F N (F (M.position a)) =
    ∑ t : N.Triangle, crH N L a t at heq
  have bBU := tcp M l hl hmono o L hL a aRV hal
  change (2 : ℤ) • ((∑ t : N.Triangle, crH N L a t : ℝ) : Real.Angle) = 0 at bBU
  rw [← heq, ← Real.Angle.coe_zsmul, zsmul_eq_mul, Int.cast_two] at bBU
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp bBU
  simp only [zsmul_eq_mul] at hn
  exact ⟨n, by linarith⟩
theorem kRt
    (g : RiemannianMetric 2 S) (F : Qg Plane S)
    (M : vE) (a : M.Vertex) (u : M.Triangle) (hau : a ∈ u.1)
    (hF : Qd (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hM : M.tobzA.support ⊆ F.source) :
    0 < afF g F M (F (M.position a)) := by
  have hn (t : M.Triangle) (i : Fin 3) :
      0 ≤ if F (acE M t i) = F (M.position a) then
        au8 g F (acE M t) i else 0 := by
    split_ifs
    · exact Real.arccos_nonneg _
    · rfl
  unfold afF
  apply Finset.sum_pos' (fun t _ => Finset.sum_nonneg (fun i _ => hn t i))
  refine ⟨u, Finset.mem_univ _, ?_⟩
  obtain ⟨i, hi⟩ : a ∈ range (M.akA u) := by
    rw [M.b0h]
    exact hau
  apply Finset.sum_pos' (fun j _ => hn u j)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  have hpoint : acE M u i = M.position a := congrArg M.position hi
  rw [hpoint, if_pos rfl]
  exact (jlm g F _ hF hFi
    ((aMZ M u).trans hM) i).1
private theorem n5H
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    (a : M.Vertex) (t : M.Triangle) (hat : a ∈ t.1)
    (aRV : M.position a ∈ interior M.tobzA.support)
    (hal : l (M.position a) = 0) :
    ∃ u : (M.amV
      (fun s => M.azs s ⊆ {z | 0 ≤ l z})).Triangle, a ∈ u.1 := by
  have hmem := kRp M l hl hmono aRV hal.ge
  rw [vE.toPlaneComplex_support] at hmem
  obtain ⟨s, hs, has⟩ := mem_iUnion₂.mp hmem
  let u : M.Triangle := ⟨s, ((M.bOy _).mp hs).1⟩
  refine ⟨⟨s, hs⟩, gpA M u t hat ?_⟩
  rw [aJD]
  exact has
private theorem tcr
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l) (t : M.Triangle) :
    (M.azs t.1 ⊆ {z | 0 ≤ (-l) z}) ↔
      ¬M.azs t.1 ⊆ {z | 0 ≤ l z} := by
  have b0i : ¬((M.azs t.1 ⊆ {z | 0 ≤ (-l) z}) ∧
      (M.azs t.1 ⊆ {z | 0 ≤ l z})) := by
    rintro ⟨hn, hp⟩
    have hzero : l = 0 := by
      apply AffineMap.ext_on (acE M t).tot
      rintro z ⟨i, rfl⟩
      have hi : acE M t i ∈ M.azs t.1 := by
        rw [vE.azs, ← aJD]
        exact subset_convexHull ℝ _ (mem_range_self i)
      exact le_antisymm (by simpa using hn hi) (hp hi)
    obtain ⟨z, hz⟩ := hl 1
    rw [hzero] at hz
    norm_num at hz
  constructor
  · exact fun hn hp => b0i ⟨hn, hp⟩
  · intro hp
    rcases hmono.d4w M t with hpos | hneg
    · exact False.elim (hp hpos)
    · intro z hz
      simpa using hneg z hz
private theorem tct
    (g : RiemannianMetric 2 S) (F : Qg Plane S)
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l) (x : S) :
    afF g F
      (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})) x +
      afF g F
      (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ (-l) z})) x =
        afF g F M x := by
  have h := n5I g F M
    (fun s => M.azs s ⊆ {z | 0 ≤ l z}) x
  rw [fbB g F M
    (fun s => M.azs s ⊆ {z | 0 ≤ (-l) z})]
  simp_rw [tcr M l hl hmono]
  rw [fbB g F M
    (fun s => ¬M.azs s ⊆ {z | 0 ≤ l z})] at h
  exact h
theorem n5J
    (g : RiemannianMetric 2 S) (F : Qg Plane S)
    (b : Qr (Fin 3) ℝ Plane) (lines : List (Plane →ᵃ[ℝ] ℝ))
    (l : Plane →ᵃ[ℝ] ℝ) (hl : Function.Surjective l)
    (hmono : ((vE.single b b.ind).ac7 lines).aFJ l)
    (hF : Qd (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qd (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hb : convexHull ℝ (range b) ⊆ F.source)
    (u : ((vE.single b b.ind).ac7 lines).Triangle)
    (a : ((vE.single b b.ind).ac7 lines).Vertex)
    (hau : a ∈ u.1)
    (aRV : ((vE.single b b.ind).ac7 lines).position a ∈
      interior (convexHull ℝ (range b)))
    (hal : l (((vE.single b b.ind).ac7 lines).position a) = 0) :
    afF g F
      (((vE.single b b.ind).ac7 lines).amV
        (fun s => ((vE.single b b.ind).ac7 lines).azs s ⊆
          {z | 0 ≤ l z}))
      (F (((vE.single b b.ind).ac7 lines).position a)) = Real.pi := by
  let M := (vE.single b b.ind).ac7 lines
  have tcu : M.aFJ (-l) := by
    intro t ht
    rcases hmono t ht with h | h
    · exact Or.inr (fun v hv => by simpa using h v hv)
    · exact Or.inl (fun v hv => by simpa using h v hv)
  have tcv : Function.Surjective (-l) := by
    intro y
    obtain ⟨x, hx⟩ := hl (-y)
    exact ⟨x, by simp [hx]⟩
  have hM : M.tobzA.support ⊆ F.source := by
    simpa only [M, vE.bxH, vE.bH4] using hb
  have hai : M.position a ∈ interior M.tobzA.support := by
    simpa only [M, vE.bxH, vE.bH4] using aRV
  obtain ⟨up, hup⟩ := n5H M l hl hmono a u hau hai hal
  obtain ⟨un, hun⟩ := n5H M (-l) tcv tcu a u hau hai
    (by simpa using hal)
  have hp := kRt g F
    (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z})) a up hup hF hFi
    ((fGg M _).trans hM)
  have hn := kRt g F
    (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ (-l) z})) a un hun hF hFi
    ((fGg M _).trans hM)
  have hsum := tct g F M l hl hmono (F (M.position a))
  rw [gpv g F b lines hF hFi hb u a hau hai] at hsum
  obtain ⟨n, hnp⟩ := tcq
    g F M l hl hmono hF hFi hM a hai hal
  change 0 < afF g F
    (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ l z}))
    (F (M.position a)) at hp
  change 0 < afF g F
    (M.amV (fun s => M.azs s ⊆ {z | 0 ≤ (-l) z}))
    (F (M.position a)) at hn
  have hr7 : (0 : ℝ) < n := (mul_pos_iff_of_pos_right Real.pi_pos).mp (hnp ▸ hp)
  have tcw : (n : ℝ) < 2 := by
    apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp
    nlinarith [hnp]
  have hn1 : n = 1 := by
    have h0 : (0 : ℤ) < n := by exact_mod_cast hr7
    have h2 : n < (2 : ℤ) := by exact_mod_cast tcw
    omega
  simpa only [hn1, Int.cast_one, one_mul] using hnp
end Metric
end PoincareMT.Topology.Surface
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qf Plane S] [Qh (𝓡 2) ∞ S]
  (T : awe (M := S))
theorem kQu (g : RiemannianMetric 2 S)
    (p : T.decomposition.aoB) (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (right : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hpoint : ((T.bands p i).faces.ajE right).map t = q.1) :
    (∑ s : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI s)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))) q.1) = Real.pi := by
  have heq (s : Fin (T.bands p i).faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩)) =
        (vE.single ((T.bands p i).faces.aa5 s)
          ((T.bands p i).faces.aa5 s).ind).ac7
            (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).bxF
  have jU := bH0
    (chartAt Plane (T.chart p.1.1 : S)).symm ((T.graphs p).piece i).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞)) (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  have ayv := (T.bands p i).faces.s7G g jU.1 jU.2
    (fun s => (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).a9W) right ht
  have aTk (s : Fin (T.bands p i).faces.interface.count × Bool)
      (hs : ((T.bands p i).faces.ajE right).map t ∈ ((T.bands p i).faces.face s).carrier) :
      ∃ (u : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))).Triangle)
        (v : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))).Vertex),
        v ∈ u.1 ∧ (T.bands p i).faces.adI s
          ((T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))).position v) =
            ((T.bands p i).faces.ajE right).map t := by
    have hw := T.fFO q (.inr (.inl ⟨⟨p, i⟩, s⟩)) (by
      change q.1 ∈ (T.bands p i).faces.adI s ''
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))).tobzA.support
      rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, s⟩))).support]
      exact (T.bands p i).faces.aLP s ▸ (hpoint ▸ hs))
    obtain ⟨u, v, hv, he⟩ := hw
    exact ⟨u, v, hv, he.trans hpoint.symm⟩
  have akj := ayv (fun s hs => by
    have hw := aTk s hs
    rw [heq s] at hw
    exact hw)
  simpa only [← heq, hpoint] using akj
theorem s7H
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i j : Fin (T.graphs p).count) (hne : i ≠ j) {q : S}
    (hq : q ∈ interior ((T.bands p i).faces.carrier ∪ (T.bands p j).faces.carrier)) :
    avo g T.refinement.coordinates T.refinement.basis q =
      (∑ s : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI s)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, s⟩))) q) +
      (∑ s : Fin (T.bands p j).faces.interface.count × Bool,
        afF g ((T.bands p j).faces.adI s)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, j⟩, s⟩))) q) := by
  rw [T.cYO]
  apply fFN g T.refinement.mesh T.a7z
    T.refinement.face (T.refinement.dyk T.dyl) T.refinement.aCZ
    T.refinement.bmb
    (fun s : Fin (T.bands p i).faces.interface.count × Bool => (.inr (.inl ⟨⟨p, i⟩, s⟩) : T.Parent))
    (fun s : Fin (T.bands p j).faces.interface.count × Bool => (.inr (.inl ⟨⟨p, j⟩, s⟩) : T.Parent))
  · intro a b h
    simpa using h
  · intro a b h
    simpa using h
  · intro a b h
    have hs := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj h))
    have hij : i = j := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hs
    exact hne hij
  · rwa [T.fbm p i, T.fbm p j]
theorem s7I
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i j : Fin (T.graphs p).count) (hij : i.succ = j.castSucc)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ (T.chains p).b0e i.succ '' Ioo (0 : ℝ) T.length) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  have hne : i ≠ j := by
    intro he
    have hv := congrArg Fin.val hij
    rw [he] at hv
    simp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  have hint := (T.chains p).n2P
    (T.bands p) i j hij (T.n2Q p i j hij) hq
  rw [T.s7H g p i j hne hint]
  have hleft : q.1 ∈ ((T.bands p i).faces.ajE true).map '' Ioo (0 : ℝ) 1 := by
    apply (T.bands p i).jk4 ((T.graphs p).aAR i).le
    simpa only [afO.aGE.aPD.b0e,
      Prod.eta, ContinuousLinearEquiv.symm_apply_apply] using hq
  have hright : q.1 ∈ ((T.bands p j).faces.ajE false).map '' Ioo (0 : ℝ) 1 := by
    apply (T.bands p j).jk3 ((T.graphs p).aAR j).le
    simpa only [afO.aGE.aPD.b0e,
      Prod.eta, ContinuousLinearEquiv.symm_apply_apply, hij] using hq
  obtain ⟨s, hs, hsq⟩ := hleft
  obtain ⟨t, ht, htq⟩ := hright
  rw [T.kQu g p i q true hs hsq,
    T.kQu g p j q false ht htq]
  ring
end PoincareMT.Topology.Surface.awe
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qf Plane S] [Qh (𝓡 2) ∞ S]
  (T : awe (M := S))
abbrev aTl (e : T.decomposition.ajr) (side : Bool) :
    T.decomposition.aoB :=
  ⟨(if side then T.decomposition.biG e else T.decomposition.biH e, e),
    by cases side <;> simp⟩
theorem tal (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) :
    (∑ j : Bool, ∑ k : Bool,
      afF g ((T.caps (T.decomposition.afi e false)).coordinates (j, k))
        (T.refinement.mesh (.inl (T.decomposition.afi e false, (j, k))))
        (T.decomposition.ahk e false (T.cut e false))) +
      (∑ side : Bool,
        ∑ p : Fin (T.bands (T.aTl e side)
          (T.graphs (T.aTl e side)).asn).faces.interface.count × Bool,
        afF g
          ((T.bands (T.aTl e side)
            (T.graphs (T.aTl e side)).asn).faces.adI p)
          (T.refinement.mesh (.inr (.inl
            ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asn⟩, p⟩)))
          (T.decomposition.ahk e false (T.cut e false))) = 2 * Real.pi := by
  have hcap (s : Bool × Bool) :=
    (T.refinement.subdivision (.inl (T.decomposition.afi e false, s))).bxF
  have sW (side : Bool)
      (p : Fin (T.bands (T.aTl e side)
        (T.graphs (T.aTl e side)).asn).faces.interface.count × Bool) :=
    (T.refinement.subdivision (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asn⟩, p⟩))).bxF
  simp_rw [show ∀ s, T.refinement.mesh (.inl (T.decomposition.afi e false, s)) = _ from hcap,
    show ∀ side p, T.refinement.mesh (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asn⟩, p⟩)) = _ from sW]
  exact afO.s9t
    (D := T.decomposition) (P := T.patches) (region := T.region)
    (chart := fun R => (T.chart R : S)) (caps := T.caps) (e := e) (cut := T.cut)
    (fun side => T.graphs (T.aTl e side))
    (fun side => T.aRS (T.aTl e side))
    (fun side => T.aRT (T.aTl e side))
    (fun side => T.chains (T.aTl e side)) g
    (fun side => T.bands (T.aTl e side) (T.graphs (T.aTl e side)).asn)
    T.d4m
    (fun s => (T.refinement.subdivision (.inl (T.decomposition.afi e false, s))).a9W)
    (fun side p => (T.refinement.subdivision (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asn⟩, p⟩))).a9W)
theorem tam (g : RiemannianMetric 2 S)
    (e : T.decomposition.ajr) :
    (∑ j : Bool, ∑ k : Bool,
      afF g ((T.caps (T.decomposition.afi e true)).coordinates (j, k))
        (T.refinement.mesh (.inl (T.decomposition.afi e true, (j, k))))
        (T.decomposition.ahk e true (T.cut e true))) +
      (∑ side : Bool,
        ∑ p : Fin (T.bands (T.aTl e side)
          (T.graphs (T.aTl e side)).asR).faces.interface.count × Bool,
        afF g
          ((T.bands (T.aTl e side)
            (T.graphs (T.aTl e side)).asR).faces.adI p)
          (T.refinement.mesh (.inr (.inl
            ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asR⟩, p⟩)))
          (T.decomposition.ahk e true (T.cut e true))) = 2 * Real.pi := by
  have hcap (s : Bool × Bool) :=
    (T.refinement.subdivision (.inl (T.decomposition.afi e true, s))).bxF
  have sW (side : Bool)
      (p : Fin (T.bands (T.aTl e side)
        (T.graphs (T.aTl e side)).asR).faces.interface.count × Bool) :=
    (T.refinement.subdivision (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asR⟩, p⟩))).bxF
  simp_rw [show ∀ s, T.refinement.mesh (.inl (T.decomposition.afi e true, s)) = _ from hcap,
    show ∀ side p, T.refinement.mesh (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asR⟩, p⟩)) = _ from sW]
  exact afO.s9u
    (D := T.decomposition) (P := T.patches) (region := T.region)
    (chart := fun R => (T.chart R : S)) (caps := T.caps) (e := e) (cut := T.cut)
    (fun side => T.graphs (T.aTl e side))
    (fun side => T.aRS (T.aTl e side))
    (fun side => T.aRT (T.aTl e side))
    (fun side => T.chains (T.aTl e side)) g
    (fun side => T.bands (T.aTl e side) (T.graphs (T.aTl e side)).asR)
    T.d4m
    (fun s => (T.refinement.subdivision (.inl (T.decomposition.afi e true, s))).a9W)
    (fun side p => (T.refinement.subdivision (.inr (.inl
      ⟨⟨T.aTl e side, (T.graphs (T.aTl e side)).asR⟩, p⟩))).a9W)
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private instance : Fact (Module.finrank Real E3 = 2 + 1) := ⟨by simp⟩
theorem zPH
    {v : E3} (hv : ‖v‖ = 1) (b : Real)
    (A : Fin 2 → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (E M : Fin 2 → Set E3)
    (hEdis : Pairwise (fun i j => Disjoint (E i) (E j)))
    (efd : Pairwise (fun i j => Disjoint (M i) (M j)))
    (aRv : ∀ i, ∀ y ∈ E i, inner Real v y ≤ b)
    (eY8 : ∀ i, ∀ y ∈ M i, inner Real v y ≤ b)
    (a d s t : Fin 2 → Real) (ha : ∀ i, a i < b) (hd : ∀ i, d i < b)
    (hs : ∀ i, s i < 0) (ht : ∀ i, t i < 0)
    (N P : Fin 2 → Qv (𝓡 3) (𝓡 3) E3 E3 ∞)
    (Q : Qv (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    {η : Real} (hη : 0 < η)
    (hN : ∀ i, EqOn (N i) Q {y | b - η ≤ inner Real v y})
    (hP : ∀ i, EqOn (P i) Q {y | b - η ≤ inner Real v y})
    (hNc : ∀ i, ∃ K : Set E3, Ql K ∧ ∀ y ∉ K, N i y = y)
    (hPc : ∀ i, ∃ K : Set E3, Ql K ∧ ∀ y ∉ K, P i y = y)
    (hNE : ∀ i, N i '' E i =
      agE hv (a i) (s i) (hs i).ne (A i) '' ah3 v ∪
        aYk (A i '' sphere (0 : Hemisphere.Plane v) 1) (a i) b)
    (hPM : ∀ i, P i '' M i =
      agE hv (d i) (t i) (ht i).ne (A i) '' ah3 v ∪
        aYk (A i '' sphere (0 : Hemisphere.Plane v) 1) (d i) b)
    {C : Set E3} (hC : IsClosed C) (b0Q : ∀ y ∈ C, b ≤ inner Real v y)
    (kO : ∀ i, (∀ j, j ≠ i →
      Disjoint (A i '' closedBall (0 : Hemisphere.Plane v) 1) (A j '' closedBall 0 1) ∨
        A i '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1) →
      ∃ R : Real, 0 < R ∧ ∀ y ∈ C, inner Real v y ≤ b + 2 * R →
        (Hemisphere.Plane v).orthogonalProjectionOnto (Q y) ∉ A i '' ball 0 1) :
    ∃ K : Set E3, Ql K ∧
      ∃ G : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
        (∀ y ∉ K, G y = y) ∧ EqOn G id C ∧ ∀ i, G '' E i = M i := by
  classical
  let J : E2 ≃ₗᵢ[Real] Hemisphere.Plane v :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 2 (by intro hz; simp [hz] at hv)).repr.symm
  let γ (i : Fin 2) : S1 → Hemisphere.Plane v := fun q => A i (J q)
  have hγ (i : Fin 2) :
      _root_.Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(Real, Hemisphere.Plane v) ∞ (γ i) := by
    let D := J.toContinuousLinearEquiv.toDiffeomorph.trans (A i)
    have hc := contMDiff_coe_sphere (n := 1) (m := ∞) (E := E2)
    apply Poincare.Geometry.Manifold.bj0
      (D.contMDiff.comp hc) (D.injective.comp Subtype.val_injective)
    intro q
    change Injective (mfderiv (𝓡 1) 𝓘(Real, Hemisphere.Plane v)
      (D ∘ (fun q : S1 => (q : E2))) q)
    rw [mfderiv_comp q (D.contMDiff.mdifferentiable (by simp) _)
      (hc.mdifferentiable (by simp) q)]
    exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (by convert! injective_mvfderiv_subtypeVal_sphere q)
  have hA (i : Fin 2) : A i '' sphere (0 : Hemisphere.Plane v) 1 = range (γ i) := by
    change A i '' sphere (0 : Hemisphere.Plane v) 1 =
      range (A i ∘ J ∘ (fun q : S1 => (q : E2)))
    rw [range_comp, range_comp, Subtype.range_coe_subtype, ofPred_mem_eq,
      J.image_sphere, map_zero]
  have c26 (i : Fin 2) : EqOn (N i) Q {y | b ≤ inner Real v y} := by
    intro y hy
    exact hN i (by change b - η ≤ inner Real v y; change b ≤ inner Real v y at hy; linarith)
  have cK9 (i : Fin 2) : EqOn (P i) Q {y | b ≤ inner Real v y} := by
    intro y hy
    exact hP i (by change b - η ≤ inner Real v y; change b ≤ inner Real v y at hy; linarith)
  have lW (i : Fin 2) (z : Hemisphere.Plane v) (hz : z ∈ A i '' sphere 0 1) :
      Q.symm (b • v + (z : E3)) ∈ E i := by
    have hp : b • v + (z : E3) ∈ N i '' E i := by
      rw [hNE i]
      apply Or.inr
      rw [eAr]
      exact ⟨(b, z), ⟨⟨(ha i).le, le_rfl⟩, hz⟩, rfl⟩
    obtain ⟨x, hx, heq⟩ := hp
    have hh : inner Real v (Q.symm (b • v + (z : E3))) = b := by
      rw [← hQ (Q.symm _), Q.apply_symm_apply]
      exact cF8 hv (b, z)
    have hn : N i (Q.symm (b • v + (z : E3))) = b • v + (z : E3) := by
      rw [c26 i hh.ge, Q.apply_symm_apply]
    exact (N i).injective (heq.trans hn.symm) ▸ hx
  have a8Y : Pairwise (fun i j => Disjoint
      (A i '' sphere (0 : Hemisphere.Plane v) 1) (A j '' sphere 0 1)) := by
    intro i j hij
    exact disjoint_left.mpr (fun z hi hj => disjoint_left.mp (hEdis hij) (lW i z hi) (lW j z hj))
  obtain ⟨σ, horder⟩ := zPF hv A (a8Y (by decide : (0 : Fin 2) ≠ 1))
  have aFM : ∀ j, j ≠ σ 1 →
      Disjoint (A (σ 1) '' closedBall (0 : Hemisphere.Plane v) 1) (A j '' closedBall 0 1) ∨
        A (σ 1) '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A j '' ball 0 1 := by
    intro j hj
    obtain ⟨k, rfl⟩ := σ.surjective j
    fin_cases k
    · exact horder.elim Or.inr Or.inl
    · exact (hj rfl).elim
  obtain ⟨R, hR, qxZ⟩ := kO (σ 1) aFM
  obtain ⟨w, hw, hwR, jg, _⟩ := zPs hv b A a8Y hR
  have hσ : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (σ.injective h)
  obtain ⟨B, hB, zPI⟩ := qxY hv (A ∘ σ) b (w ∘ σ)
    (fun i => hw (σ i)) horder (jg (σ 1) (σ 0)) (E ∘ σ) (hEdis hσ)
    (fun i => aRv (σ i)) (a ∘ σ) (s ∘ σ) (fun i => ha (σ i)) (fun i => hs (σ i))
    (N ∘ σ) Q hQ hη (fun i => hN (σ i)) (fun i => hNE (σ i))
  obtain ⟨L, hL, zPJ⟩ := qxY hv (A ∘ σ) b (w ∘ σ)
    (fun i => hw (σ i)) horder (jg (σ 1) (σ 0)) (M ∘ σ) (efd hσ)
    (fun i => eY8 (σ i)) (d ∘ σ) (t ∘ σ) (fun i => hd (σ i)) (fun i => ht (σ i))
    (P ∘ σ) Q hQ hη (fun i => hP (σ i)) (fun i => hPM (σ i))
  have hex (i : Fin 2) := zOl
    hv (γ i) (hγ i) (A i) (A i) (hA i) (hA i) (ha i) (hd i) (hs i) (ht i)
    (N i) (P i) (hNc i) (hPc i) hη
    (fun y hy => (hN i hy).trans (hP i hy).symm)
    (fun y hy => by rw [hN i hy, hQ])
    (by simpa only [hA i] using hNE i) (by simpa only [hA i] using hPM i)
  choose K hK F bQx adr bxR using hex
  choose ε hε arE using adr
  let ε₀ := min (ε (σ 0)) (ε (σ 1))
  have hε₀ : 0 < ε₀ := lt_min (hε _) (hε _)
  have hεle (i : Fin 2) : ε₀ ≤ ε (σ i) := by
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have zPK (i : Fin 2) : EqOn (F (σ i)) id {y | b - ε₀ ≤ inner Real v y} := by
    intro y hy
    apply arE (σ i)
    change b - ε (σ i) ≤ inner Real v y
    change b - ε₀ ≤ inner Real v y at hy
    linarith [hεle i]
  have hBC : (B 1 '' closedBall (0 : E3) 1) ∩ C ⊆ Q.symm ''
      (agE hv b (w (σ 1)) (hw (σ 1)).ne' (A (σ 1)) '' ah3 v) := by
    apply qxP hv (A (σ 1)) (ha _) (hs _) (hw _)
      (B 1) (N (σ 1)) Q hQ (c26 _) (aRv _) (hNE _) (hB 1) b0Q
    intro y hy ju
    exact qxZ y hy (by linarith [hwR (σ 1)])
  have hLC : (L 1 '' closedBall (0 : E3) 1) ∩ C ⊆ Q.symm ''
      (agE hv b (w (σ 1)) (hw (σ 1)).ne' (A (σ 1)) '' ah3 v) := by
    apply qxP hv (A (σ 1)) (hd _) (ht _) (hw _)
      (L 1) (P (σ 1)) Q hQ (cK9 _) (eY8 _) (hPM _) (hL 1) b0Q
    intro y hy ju
    exact qxZ y hy (by linarith [hwR (σ 1)])
  obtain ⟨J, hJ, G, dfn, hGC, b0u⟩ :=
    zPL hv (A ∘ σ) b (w ∘ σ)
      (fun i => hw (σ i)) Q hQ (E ∘ σ) (M ∘ σ) B L (F ∘ σ) hB hL
      (fun i => bxR (σ i)) ⟨K (σ 0), hK _, bQx _⟩ hε₀ zPK zPI zPJ
      (aRv _) (eY8 _) ![a (σ 1), d (σ 1)] ![s (σ 1), t (σ 1)]
      (by intro j; fin_cases j; exact ha _; exact hd _)
      (by intro j; fin_cases j; exact hs _; exact ht _)
      ![N (σ 1), P (σ 1)] hη
      (by intro j; fin_cases j; exact hN _; exact hP _)
      (hNE _) (hPM _) hC b0Q hBC hLC
  refine ⟨J, hJ, G, dfn, hGC, fun i => ?_⟩
  simpa only [Function.comp_apply, σ.apply_symm_apply] using b0u (σ.symm i)
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric Filter Function
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Euclidean
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
theorem qAG
    {v : E3} {g : S2 → E3}
    (dsy : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {B : Set Real} (D : adw v g B) (hs : 0 < D.scale)
    (p : S2) (hp : p ∉ D.chart '' ball (0 : E2) 1)
    (aVM : inner Real v (g p) < D.center)
    (hunique : ∀ q ∉ D.chart '' ball (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (g y)) q = 0 → q = p)
    (χ : Qg E2 S2) (hχ0 : 0 ∈ χ.source) (hχp : χ 0 = p)
    (hχ : Qd (𝓡 2) (𝓡 2) ∞ χ χ.source)
    (hχi : Qd (𝓡 2) (𝓡 2) ∞ χ.symm χ.target)
    (f4f : χ.target ⊆ (D.chart '' ball (0 : E2) 1)ᶜ)
    (f4g : ∀ x ∈ χ.source,
      inner Real v (g (χ x)) = inner Real v (g p) + ‖x‖ ^ 2) :
    ∃ F : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  obtain ⟨ε, hε, hεa, hε1, J, T, hTs, hT, hTi, oA,
    d, e, hds, hes, hd, hdi, he, hei, hdc, hdo, cHu, e9A,
    cy7, bEB, bwA, _⟩ :=
    D.zXu dsy (a := 1/2) (by norm_num) (by norm_num)
  let b := D.center + D.scale*(1/2)
  let H : S2 → Real := fun q => (inner Real v (g q)-D.center)/D.scale
  have qAI : (D.chart '' ball (0 : E2) 1)ᶜ ⊆ e '' closedBall (0 : E2) 1 := by
    intro q hq
    rw [cHu, hdo]
    rintro ⟨hqD, a9a⟩
    have hqb : q ∈ D.chart '' sphere (0 : E2) 1 :=
      D.mw1 ▸ ⟨hqD, hq⟩
    change (1/2 : Real) < (inner Real v (g q)-D.center)/D.scale at a9a
    rw [D.cv4 q hqb, sub_self, zero_div] at a9a
    norm_num at a9a
  have j8N := qAI hp
  have fS7 : inner Real v (g p) < b := by dsimp [b]; linarith
  have ju (q : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) :
      inner Real v (g (T (q,t))) = D.center+D.scale*(1/2+t) := by
    rw [oA q t ht]
    simpa only [glm] using cF8 D.avY
      (D.center+D.scale*(1/2+t), D.aBK (J.symm (q : E2)))
  have hzero : (0 : Real) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have fq : ∀ x ∈ sphere (0 : E2) 1, inner Real v (g (e x)) = b := by
    intro x hx
    obtain ⟨q, hq⟩ := bEB.symm ▸ mem_image_of_mem e hx
    rw [← hq, ju q 0 hzero]
    simp only [b, add_zero]
  have huniq : ∀ q ∈ e '' closedBall (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (g y)) q = 0 → q = p := by
    intro q hq hc
    rw [cHu, hdo] at hq
    apply hunique q
    · exact D.zXs dsy (by norm_num : (1/2 : Real) < 1) hq hc
    · exact hc
  have hh : Qu (𝓡 2) 𝓘(Real, Real) ∞ (fun q => inner Real v (g q)) :=
    (innerSL Real v).contMDiff.comp dsy.contMDiff
  have hbounds := (eAs hh e hes j8N fS7
    fq huniq).2.1
  have jfZ : ∀ q ∈ e '' closedBall (0 : E2) 1, H q ≤ 1/2 := by
    intro q hq
    apply (div_le_iff₀ hs).mpr
    have := (hbounds q hq).2
    dsimp [b] at this
    linarith
  obtain ⟨F, hfix, aas, acP, dbD⟩ := D.zXp
    dsy.contMDiff.continuous (a := 1/2) (by norm_num) (by norm_num)
      (fun q hq => jfZ q (by rw [cHu, hdo]; exact hq))
  let G : S2 → E3 := fun q => F (g q)
  have hG : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ G := by
    apply Poincare.Geometry.Manifold.bj0
      (F.contMDiff.comp dsy.contMDiff) (F.injective.comp dsy.isEmbedding.injective)
    intro q
    rw [mfderiv_comp q (F.contMDiff.mdifferentiable (by simp) _)
      (dsy.contMDiff.mdifferentiable (by simp) q)]
    exact (F.mfderivToContinuousLinearEquiv (by simp) (g q)).injective.comp
      (ccE dsy q)
  have cDx (q : S2) (hq : q ∈ e '' closedBall (0 : E2) 1) : G q = g q :=
    aas q (by simpa only [cHu, hdo, mem_compl_iff] using hq)
  have zXD : ∀ q ∈ e '' closedBall (0 : E2) 1,
      mfderiv (𝓡 2) 𝓘(Real, Real) (fun y => inner Real v (G y)) q = 0 → q = p := by
    intro q hq hc
    apply huniq q hq
    have heq : (fun y => inner Real v (G y)) =ᶠ[𝓝 q] (fun y => inner Real v (g y)) := by
      filter_upwards [acP q (by simpa only [cHu, hdo, mem_compl_iff] using hq)] with y hy
      exact congrArg (inner Real v) hy
    exact heq.mfderiv_eq.symm.trans hc
  have d79 : ∀ x ∈ χ.source, inner Real v (G (χ x)) = inner Real v (G p) + ‖x‖ ^ 2 := by
    intro x hx
    rw [cDx _ (qAI (f4f (χ.map_source hx))),
      cDx p j8N]
    exact f4g x hx
  let η := D.scale*ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  have eIc : |(0 : Real)| + |D.scale⁻¹| * η < ε := by
    rw [abs_zero, zero_add, abs_inv, abs_of_pos hs]
    have heq : D.scale⁻¹*η = ε/2 := by dsimp [η]; field_simp
    rw [heq]
    linarith
  obtain ⟨U, hUs, _, _, zXE⟩ := iIA T hT hTi hTs
    0 D.scale⁻¹ (inv_ne_zero D.aIq) hη eIc
  have hUT (q : S1) (t : Real) : U (q,t) = T (q,t/D.scale) := by
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using zXE q t
  have htime {t : Real} (ht : t ∈ Ioo (-η) η) : t/D.scale ∈ Ioo (-ε) ε := by
    constructor
    · apply (lt_div_iff₀ hs).mpr
      dsimp [η] at ht
      nlinarith [ht.1, mul_pos hs hε]
    · apply (div_lt_iff₀ hs).mpr
      dsimp [η] at ht
      nlinarith [ht.2, mul_pos hs hε]
  let γ : S1 → Hemisphere.Plane v := fun q => D.aBK (J.symm (q : E2))
  have mwm (q : S1) (t : Real) (ht : t ∈ Ioo (-η) η) :
      G (U (q,t)) = (b+t) • v + (γ q : E3) := by
    change F (g (U (q,t))) = _
    rw [hUT, hfix]
    · rw [oA q _ (htime ht)]
      congr 2
      dsimp [b]
      field_simp
      ring
    · rw [ju q _ (htime ht), add_sub_cancel_left,
        mul_div_cancel_left₀ _ D.aIq]
      have eAK : t/D.scale < ε/2 := (div_lt_iff₀ hs).mpr
        (by simpa [η, mul_div_assoc, mul_comm] using ht.2)
      linarith
  have gt6 : range (fun q : S1 => U (q,0)) = e '' sphere (0 : E2) 1 := by
    have heq : (fun q : S1 => U (q,0)) = fun q : S1 => T (q,0) := by
      funext q
      rw [hUT, zero_div]
    rw [heq, bEB]
  have cox : ∀ q : S1, ∀ t ∈ Ioo (-η) 0, U (q,t) ∈ e '' ball 0 1 := by
    intro q t ht
    rw [hUT]
    exact bwA q _ ⟨(htime ⟨ht.1, ht.2.trans hη⟩).1, div_neg_of_neg_of_pos ht.2 hs⟩
  have hB : D.aBK '' sphere (0 : Hemisphere.Plane v) 1 = range γ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨J x, by simpa only [mem_sphere_zero_iff_norm, J.norm_map] using hx⟩, ?_⟩
      change D.aBK (J.symm (J x)) = _
      rw [J.symm_apply_apply]
    · rintro ⟨q, rfl⟩
      exact ⟨J.symm (q : E2), by simp only [mem_sphere_zero_iff_norm, J.symm.norm_map,
        norm_eq_of_mem_sphere], rfl⟩
  have dWN : range G = G '' (e '' closedBall (0 : E2) 1) ∪
      agE D.avY b D.scale hs.ne' D.aBK '' ah3 v := by
    rw [cHu, hdo]
    exact dbD
  obtain ⟨A, hA⟩ := zSk hG D.avY e hes j8N
    (by rw [cDx p j8N]; exact fS7)
    (fun x hx => by rw [cDx _ (mem_image_of_mem e (sphere_subset_closedBall hx))]; exact fq x hx)
    zXD χ hχ0 hχp hχ hχi d79 hη U hUs γ mwm gt6 cox hs D.aBK hB dWN
  refine ⟨A.trans F.symm, ?_⟩
  change (F.symm ∘ A) '' sphere (0 : E3) 1 = _
  rw [image_comp, hA]
  change F.symm '' range (F ∘ g) = _
  rw [range_comp, image_image]
  simp only [F.symm_apply_apply, image_id']
namespace ama
variable {f : S2 → E3} (M : ama f)
theorem zXz {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (D : adw (M.v : E3) g B)
    (lP : P.core = (D.chart '' ball (0 : E2) 1)ᶜ) (hs : 0 < D.scale) :
    ∃ F : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
      F '' sphere (0 : E3) 1 = range g := by
  obtain ⟨p, hp, aVM, _, hunique, χ, hχ0, hχp, hχ, hχi, f4f, f4g⟩ :=
    M.zXC hg P hP D lP hs
  apply qAG (M.tree.bhS hg) D hs
    p (by simpa only [lP, mem_compl_iff] using interior_subset hp) aVM
    (fun q hq hc => hunique q (by simpa only [lP, mem_compl_iff] using hq) hc)
    χ hχ0 hχp hχ hχi _ f4g
  intro q hq
  simpa only [lP] using interior_subset (f4f hq)
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.ama
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} (M : ama f)
theorem zWU
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    (adJ : P.a4M) {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0) :
    ∃ L : List (adw (M.v : E3) g
        ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
          {q | mfderiv (𝓡 2) 𝓘(Real, Real)
            (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0})),
      L.Pairwise (fun D E => Disjoint
        (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)) ∧
      P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ ∧
      ∃ (h : S2 → Real) (a b ε : Real),
        Qu (𝓡 2) 𝓘(Real, Real) ∞ h ∧ 0 < ε ∧
        a < inner Real (M.v : E3) (g p) - ε ∧
        inner Real (M.v : E3) (g p) + ε < b ∧
        (∀ q ∈ P.core, inner Real (M.v : E3) (g q) ∈ Ioo a b) ∧
        (∀ q ∈ P.core, h =ᶠ[𝓝 q] (fun y => inner Real (M.v : E3) (g y))) ∧
        {q | h q ∈ Icc a b ∧ mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0} = {p} ∧
        (∀ D ∈ L, ∀ x ∈ closedBall (0 : E2) 1,
          ε < |inner Real (M.v : E3) (D.parametrization x) - inner Real (M.v : E3) (g p)|) ∧
        (∀ D ∈ L, ε < |D.center - inner Real (M.v : E3) (g p)|) ∧
        ∀ D ∈ L, ∀ q ∈ D.chart '' ball 0 1,
          (inner Real (M.v : E3) (g q) - D.center) / D.scale < 1 / 4 →
            h =ᶠ[𝓝 q] (fun y => inner Real (M.v : E3) (g y)) := by
  have dsy := M.tree.bhS hg
  have ju : Qk (fun q => inner Real (M.v : E3) (g q)) :=
    (innerSL Real (M.v : E3)).continuous.comp dsy.contMDiff.continuous
  obtain ⟨cDw, _, hmin⟩ := P.dfq.isCompact.exists_isMinOn ⟨p, hp⟩ ju.continuousOn
  obtain ⟨dWM, _, hmax⟩ := P.dfq.isCompact.exists_isMaxOn ⟨p, hp⟩ ju.continuousOn
  let a := inner Real (M.v : E3) (g cDw) - 1
  let b := inner Real (M.v : E3) (g dWM) + 1
  let c := inner Real (M.v : E3) (g p)
  have hbounds (q : S2) (hq : q ∈ P.core) :
      inner Real (M.v : E3) (g q) ∈ Ioo a b := by
    have hl : inner Real (M.v : E3) (g cDw) ≤ inner Real (M.v : E3) (g q) := hmin hq
    have hu : inner Real (M.v : E3) (g q) ≤ inner Real (M.v : E3) (g dWM) := hmax hq
    constructor <;> dsimp [a, b] <;> linarith
  have hcp : c ∈ Ioo a b := hbounds p hp
  obtain ⟨L, hpair, lP⟩ := P.iJz adJ hP
  have zWZ : c ∈ ((fun q => inner Real (M.v : E3) (M.D (f q))) ''
      {q | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun y => inner Real (M.v : E3) (M.D (f y))) q = 0}) :=
    ⟨p, (P.gO3 p hp).symm.trans hc, (P.eZg hp).symm⟩
  obtain ⟨ε₀, hε₀, o8, akf⟩ :=
    adw.qAu L zWZ
  let ε := min ε₀ (min (c - a) (b - c)) / 2
  have hε : 0 < ε := half_pos (lt_min hε₀
    (lt_min (sub_pos.mpr hcp.1) (sub_pos.mpr hcp.2)))
  have j6f : ε ≤ ε₀ := by
    dsimp [ε]
    linarith [min_le_left ε₀ (min (c - a) (b - c))]
  have qAA : ε < min (c - a) (b - c) := by
    have hm := lt_min (sub_pos.mpr hcp.1) (sub_pos.mpr hcp.2)
    dsimp [ε]
    linarith [min_le_right ε₀ (min (c - a) (b - c))]
  obtain ⟨h, hh, acP, aFj, nW, _⟩ :=
    M.mxc hg P hP L hpair lP hp hc a b
      ⟨hcp.1.le, hcp.2.le⟩
  refine ⟨L, hpair, lP, h, a, b, ε, hh, hε, ?_, ?_, hbounds, acP, aFj,
    fun D hD x hx => j6f.trans_lt (o8 D hD x hx),
    fun D hD => j6f.trans_lt (akf D hD), nW⟩
  · have ht := qAA.trans_le (min_le_left (c - a) (b - c))
    change a < c - ε
    linarith
  · have ht := qAA.trans_le (min_le_right (c - a) (b - c))
    change c + ε < b
    linarith
end Poincare.Manifold.kG.ama
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Qn S1 :=
  isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by simp [← Module.finrank_eq_rank, E2]) (0 : E2) zero_le_one)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zWy
    (L : List (adw v g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    {C : Set S2} (lP : C = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    (hC : IsPreconnected C) (hclosed : IsClosed C)
    {h : S2 → Real} (hh : Qu (𝓡 2) 𝓘(Real, Real) ∞ h)
    (acP : ∀ p ∈ C, h =ᶠ[𝓝 p] (fun q => inner Real v (g q)))
    {a b : Real} (hab : a < b)
    (jG : ∀ p ∈ C, a ≤ h p)
    (dTR : ∃ p ∈ C, b < h p)
    (l7 : ∀ p, h p ∈ Icc a b → mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (D : adw v g B) (hD : D ∈ L) (hDb : D.center < b) :
    D.scale < 0 ∧
    ∃ δ : Real, 0 < δ ∧ ∃ F : Qg (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (a - δ) (b + δ) ∧
      Qd Iprod (𝓡 2) ∞ F F.source ∧
      Qd (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (a - δ) (b + δ) → h (F (q, t)) = t) ∧
      range (fun q : S1 => F (q, D.center)) = D.chart '' sphere (0 : E2) 1 ∧
      F '' (univ ×ˢ Icc D.center b) ⊆ C ∧
      F '' (univ ×ˢ Ioo D.center b) ⊆ interior C ∧
      (∀ q t, t ∈ Icc D.center b → inner Real v (g (F (q, t))) = t) ∧
      ∀ p ∈ D.chart '' sphere (0 : E2) 1,
        F '' (univ ×ˢ Icc a b) = connectedComponentIn (h ⁻¹' Icc a b) p := by
  have fq : D.chart '' sphere (0 : E2) 1 ⊆ C := fun p hp =>
    ((dr8 L hpair lP D hD).superset hp).1
  have axY : ∀ p ∈ D.chart '' sphere (0 : E2) 1, h p = D.center :=
    fun p hp => ((acP p (fq hp)).eq_of_nhds).trans (D.cv4 p hp)
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr zero_le_one
  let p := D.chart x
  have hp : p ∈ D.chart '' sphere (0 : E2) 1 := mem_image_of_mem _ hx
  have hDa : a ≤ D.center := by rw [← axY p hp]; exact jG p (fq hp)
  have csP : h p ∈ Icc a b := by rw [axY p hp]; exact ⟨hDa, hDb.le⟩
  obtain ⟨δ, hδ, F, hFs, hF, hFi, ju, sW, hpF⟩ :=
    qAi hh hab l7 p csP
  have hsub : univ ×ˢ Icc a b ⊆ F.source := by
    rintro ⟨q, t⟩ ⟨_, ht⟩
    exact hFs ▸ ⟨mem_univ _, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  have htarget : F '' (univ ×ˢ Icc a b) ⊆ F.target := by
    rintro y ⟨z, hz, rfl⟩
    exact F.map_source (hsub hz)
  obtain ⟨hs, ana, hinterior⟩ := zWz L hpair lP hC hclosed
    hh.continuous acP F (by linarith : a - δ < a) (by linarith : b < b + δ)
      hFs ju jG dTR D hD hDa hDb hp (htarget hpF)
  have hconn : IsPreconnected (D.chart '' sphere (0 : E2) 1) :=
    (isConnected_sphere (E := E2) (by simp [← Module.finrank_eq_rank, E2])
      0 zero_le_one).isPreconnected.image _
        (D.chart.continuousOn.mono (sphere_subset_closedBall.trans D.source))
  have zWA : D.chart '' sphere (0 : E2) 1 ⊆ h ⁻¹' Icc a b := by
    intro z hz
    change h z ∈ Icc a b
    rw [axY z hz]
    exact ⟨hDa, hDb.le⟩
  have f4c : D.chart '' sphere (0 : E2) 1 ⊆ F '' (univ ×ˢ Icc a b) := by
    rw [sW]
    exact hconn.subset_connectedComponentIn hp zWA
  have agL := D.iJC F hFs hF hFi ju
    (show D.center ∈ Ioo (a - δ) (b + δ) from ⟨by linarith, by linarith⟩)
    (f4c.trans htarget) axY
  refine ⟨hs, δ, hδ, F, hFs, hF, hFi, ju, agL.symm, ana, hinterior, ?_, ?_⟩
  · intro q t ht
    have hqC := ana (mem_image_of_mem F (show (q, t) ∈ univ ×ˢ Icc D.center b from
      ⟨mem_univ _, ht⟩))
    exact ((acP _ hqC).eq_of_nhds).symm.trans
      (ju q t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  · intro z hz
    exact sW.trans (connectedComponentIn_eq (sW ▸ f4c hz))
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.aAp
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
variable {f : S2 → E3} {v : E3} {c R : Real} (S : aAp f v c R)
theorem zT3
    (B : Qv (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ayM)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ay8)) :
    ∃ (u : Real) (hu : 0 < u), u < S.s ∧
      ∃ F : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
        F '' range (fun p => S.D (f p)) =
          (agE S.avY (c - S.a) (-u) (neg_ne_zero.mpr hu.ne') S.A ''
            ah3 v) ∪
          {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
            (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
          ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)) := by
  obtain ⟨g, r, η, hg, hgi, hgd, hr, hr', hrη, lP, hsub, ad6⟩ :=
    S.zUb
  obtain ⟨d, hd, L, exk, hsd, cID, _, dfp, hstrict, hbound, bMd⟩ :=
    Reverse.qzE S.avY (c - S.a) S.s S.s_pos.ne' S.A S.γ
      S.dGY g hgi (lP.trans S.frb) hr hr'.le hrη ad6
  have cmm : d < 0 := by
    rw [exk]
    exact mul_neg_of_pos_of_neg S.s_pos (Reverse.iJv hr)
  have aZL : -d < S.s := by
    rwa [abs_of_neg cmm, abs_of_pos S.s_pos] at cID
  have aWT : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1 ∧
      |inner Real v y - (c - S.a)| ≤ 2 * S.s := by
    simpa only [abs_of_pos S.s_pos] using hbound
  have nZ := Reverse.qzg (c - S.a) S.s S.A L g hr.le
    ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)) dfp
    (by rw [lP, ← S.ez2]; exact hsub) hstrict hbound (by
      rintro y ⟨p, _, rfl⟩ r8 hh
      apply S.j8A (mem_range_self p) r8
      rw [abs_of_pos S.s_pos] at hh
      obtain ⟨hl, hu⟩ := abs_le.mp hh
      exact abs_le.mpr ⟨by linarith [S.ccG, S.a_pos],
        by linarith [S.ccG, S.a_pos]⟩)
  rw [lP, ← S.ez2] at nZ
  have ake := S.zUn B L hB kO g hg hgi hgd hr lP hsub
    dfp nZ aWT
  obtain ⟨D, hDB, aUU⟩ := Reverse.mu2 B L g hg hgi hgd
    (zero_lt_one.trans hr) (hB.symm ▸ hsub) dfp ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
  obtain ⟨F, aGe, hcap, aYz, abZ⟩ := S.zUj B L D
    hB kO hDB ake g hg hgi hgd hr lP hsub aUU
  have kL := S.zUp F L aGe hcap aYz abZ
  have hopen := S.zT7 g hgi lP (by linarith : 0 < η) ad6
  rw [hopen] at bMd
  rw [bMd] at kL
  exact ⟨-d, neg_pos.mpr cmm, aZL, F, by simpa only [neg_neg] using kL⟩
theorem zT5
    (B : Qv (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hB : B '' sphere (0 : E3) 1 = range S.ay8)
    (kO : Disjoint (B '' closedBall (0 : E3) 1) (range S.ayM)) :
    ∃ (u : Real) (hu : 0 < u), u < S.s ∧
      ∃ F : Qv (𝓡 3) (𝓡 3) E3 E3 ∞,
        F '' range (fun p => S.D (f p)) =
          ((fun p => S.D (f p)) '' (S.ap9 '' closedBall 0 1)) ∪
          {y : E3 | inner Real v y ∈ Icc (c - S.a) (c + S.a) ∧
            (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' sphere 0 1} ∪
          (agE S.avY (c + S.a) u hu.ne' S.A ''
            ah3 v) := by
  obtain ⟨g, r, η, hg, hgi, hgd, hr, hr', hrη, lP, hsub, ad6⟩ :=
    S.zUc
  obtain ⟨d, hd, L, exk, hsd, cID, _, dfp, hstrict, hbound, bMd⟩ :=
    Reverse.qzE S.avY (c + S.a) (-S.s) (neg_ne_zero.mpr S.s_pos.ne')
      S.A S.γ S.dGY g hgi (lP.trans S.frc) hr hr'.le hrη ad6
  have akF : 0 < d := by
    rw [exk]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos S.s_pos) (Reverse.iJv hr)
  have aZL : d < S.s := by
    rwa [abs_of_pos akF, abs_neg, abs_of_pos S.s_pos] at cID
  have aWT : ∀ y ∈ L '' closedBall (0 : E3) 1,
      (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ S.A '' closedBall 0 1 ∧
      |inner Real v y - (c + S.a)| ≤ 2 * S.s := by
    simpa only [abs_neg, abs_of_pos S.s_pos] using hbound
  have nZ := Reverse.qzg (c + S.a) (-S.s) S.A L g hr.le
    ((fun p => S.D (f p)) '' (S.apw '' closedBall 0 1)) dfp
    (by rw [lP, ← S.ez3]; exact hsub) hstrict hbound (by
      rintro y ⟨p, _, rfl⟩ r8 hh
      apply S.j8A (mem_range_self p) r8
      rw [abs_neg, abs_of_pos S.s_pos] at hh
      obtain ⟨hl, hu⟩ := abs_le.mp hh
      exact abs_le.mpr ⟨by linarith [S.ccG, S.a_pos],
        by linarith [S.ccG, S.a_pos]⟩)
  rw [lP, ← S.ez3] at nZ
  have ake := S.zUo B L hB kO g hg hgi hgd hr lP hsub
    dfp nZ aWT
  obtain ⟨D, hDB, aUU⟩ := Reverse.mu2 B L g hg hgi hgd
    (zero_lt_one.trans hr) (hB.symm ▸ hsub) dfp ⟨v, mem_sphere_zero_iff_norm.mpr S.avY⟩
  obtain ⟨F, aGe, hcap, aYz, abZ⟩ := S.zUl B L D
    hB kO hDB ake g hg hgi hgd hr lP hsub aUU
  have kL := S.zUq F L aGe hcap aYz abZ
  have hopen := S.zT8 g hgi lP (by linarith : 0 < η) ad6
  rw [hopen] at bMd
  rw [bMd] at kL
  exact ⟨d, akF, aZL, F, kL⟩
end Poincare.Manifold.kG.aAp
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
theorem rfK
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qg X V3} {L U F anW : Set X} {j : V2 → X}
    (P : uY e L j) (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    {n m : ℕ} (S : Fin n → Set X) (T : Fin m → Set X)
    (hScompact : ∀ i, Ql (S i)) (b6w : ∀ i, IsConnected (S i))
    (cwA : (⋃ i, S i) = F)
    (gbC : ∀ i, ∀ x ∈ S i, connectedComponentIn F x = S i)
    (dZS : Pairwise fun i k => Disjoint (S i) (S k))
    (ctR : ∀ k, Ql (T k)) (cYL : ∀ k, IsConnected (T k))
    (bdn : (⋃ k, T k) = anW)
    (e37 : ∀ k, ∀ x ∈ T k, connectedComponentIn anW x = T k)
    (dWq : Pairwise fun k l => Disjoint (T k) (T l)) :
    ∃ (c : Fin n) (q : Bool → Fin m)
      (E : {i : Fin n // i ≠ c} ≃ {k : Fin m // k ≠ q false ∧ k ≠ q true}),
      (F ∩ P.wR).Nonempty ∧
      F ∩ P.wR ⊆ S c ∧
      (∀ i, F ∩ P.wR ⊆ S i ↔ c = i) ∧
      (∀ b, P.adB b ⊆ T (q b)) ∧
      (∀ b k, P.adB b ⊆ T k ↔ q b = k) ∧
      (∀ i, i ≠ c → Disjoint (S i) P.wR) ∧
      (∀ k, k ≠ q false → k ≠ q true → Disjoint (T k) P.wR) ∧
      ∀ i, S i.val = T (E i).val := by
  classical
  obtain ⟨c, _, _, aYz, hSc, aby6, m2d, _, _⟩ :=
    P.aby7 j8 cQ S cwA gbC dZS
  obtain ⟨q, hcap, eQB, _⟩ :=
    P.aby8 hnew T bdn e37 dWq
  have aby9 (b : Bool) : P.adB b ⊆ P.wR := by
    intro y hy
    apply P.b7y
    rw [P.aZb]
    cases b with
    | false => exact Or.inl hy
    | true => exact Or.inr hy
  have m2e (k : Fin m) (hk0 : k ≠ q false) (hk1 : k ≠ q true) :
      Disjoint (T k) P.agy ∧ Disjoint (T k) P.wR := by
    have adJ : Disjoint (T k) P.agy := by
      rw [P.aZb]
      exact disjoint_union_right.mpr
        ⟨(dWq hk0).mono_right (hcap false), (dWq hk1).mono_right (hcap true)⟩
    refine ⟨adJ, disjoint_left.mpr ?_⟩
    intro x hx aPN
    have kmF : x ∈ anW := bdn.subset (mem_iUnion.mpr ⟨k, hx⟩)
    exact disjoint_left.mp adJ hx
      ((P.rfL hnew).subset ⟨kmF, aPN⟩)
  have yI (i : {i : Fin n // i ≠ c}) :
      ∃ k : {k : Fin m // k ≠ q false ∧ k ≠ q true}, S i.val = T k.val := by
    obtain ⟨fxb, _, abza⟩ := P.abzb S hScompact b6w
      cwA gbC hnew i.val (m2d i.val i.property)
    obtain ⟨x, hx⟩ := (b6w i.val).nonempty
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (bdn.symm.subset (fxb hx))
    have heq : S i.val = T k := (abza x hx).symm.trans (e37 k x hxk)
    have hk (b : Bool) : k ≠ q b := by
      intro hkq
      obtain ⟨y, hy⟩ := (P.bYy b).nonempty
      have hyTk : y ∈ T k := hkq.symm ▸ hcap b hy
      exact disjoint_left.mp (m2d i.val i.property) (heq.symm ▸ hyTk) (aby9 b hy)
    exact ⟨⟨k, hk false, hk true⟩, heq⟩
  have aEm (k : {k : Fin m // k ≠ q false ∧ k ≠ q true}) :
      ∃ i : {i : Fin n // i ≠ c}, S i.val = T k.val := by
    obtain ⟨hTkF, _, abze⟩ := P.abzf T ctR cYL
      bdn e37 hnew k.val (m2e k.val k.property.1 k.property.2).1
    obtain ⟨x, hx⟩ := (cYL k.val).nonempty
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (cwA.symm.subset (hTkF hx))
    have heq : S i = T k.val := (gbC i x hxi).symm.trans (abze x hx)
    have hi : i ≠ c := by
      intro hic
      obtain ⟨y, hy⟩ := aYz
      have kf2 : y ∈ S i := hic.symm ▸ hSc hy
      exact disjoint_left.mp (m2e k.val k.property.1 k.property.2).2
        (heq ▸ kf2) hy.2
    exact ⟨⟨i, hi⟩, heq⟩
  choose f hf using yI
  have hfinj : Function.Injective f := by
    intro i l hil
    apply Subtype.ext
    by_contra hne
    obtain ⟨x, hx⟩ := (b6w i.val).nonempty
    have heq : S i.val = S l.val := (hf i).trans ((congrArg (fun k => T k.val) hil).trans (hf l).symm)
    exact disjoint_left.mp (dZS hne) hx (heq ▸ hx)
  have hfsurj : Function.Surjective f := by
    intro k
    obtain ⟨i, hi⟩ := aEm k
    refine ⟨i, Subtype.ext ?_⟩
    by_contra hne
    obtain ⟨x, hx⟩ := (b6w i.val).nonempty
    exact disjoint_left.mp (dWq hne) ((hf i) ▸ hx) (hi ▸ hx)
  let E := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  exact ⟨c, q, E, aYz, hSc, aby6, hcap, eQB, m2d,
    fun k hk0 hk1 => (m2e k hk0 hk1).2, hf⟩
end PoincareMT.aY.uY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem abAx
    {E aJl X ι : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qe aJl] [Qi ℝ aJl]
    [FiniteDimensional ℝ aJl] [Qb X] [T2Space X]
    {e : ι → Qg X V3} {L U F : Set X} {j : V2 → X}
    (P : uY e L j) (hF : Ql F)
    (j8 : U ∩ frontier L = F)
    (cQ : MapsTo P.map (D ×ˢ Icc (-1 : ℝ) 1) U)
    (ahi : IsOpen ((Subtype.val : frontier L → X) ⁻¹'
      (P.map '' (Q ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    (phi : X → E) (jw : Qk phi) (hinj : InjOn phi (F ∪ P.wR))
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hFK : phi '' F ⊆ K.space) (hBK : phi '' P.wR ⊆ K.space)
    {n : ℕ} (Old : Fin n → SimplicialComplex ℝ aJl) (g : aJl → X)
    (aFd : ∀ i, (Old i).faces.Finite)
    (hg : ∀ i, e5 e g (Old i).space)
    (iXP : (⋃ i, g '' (Old i).space) = F) :
    ∃ (R aEh a2m b2y Annulus cMP : SimplicialComplex ℝ E)
      (af4 Rims : Bool → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      aEh ≤ R ∧ a2m ≤ R ∧ b2y ≤ R ∧ Annulus ≤ R ∧ cMP ≤ R ∧
      aEh.space = phi '' F ∧
      a2m.space = phi '' ((F \ P.acw) ∪ P.agy) ∧
      b2y.space = phi '' (F \ P.acw) ∧
      Annulus.space = phi '' (F ∩ P.wR) ∧
      cMP.space = phi '' P.agy ∧
      aEh.faces = b2y.faces ∪ Annulus.faces ∧
      a2m.faces = b2y.faces ∪ cMP.faces ∧
      b2y ⊓ Annulus = b2y ⊓ cMP ∧
      cMP.faces = (af4 false).faces ∪ (af4 true).faces ∧
      (∀ b, af4 b ≤ R ∧ (af4 b).space = phi '' P.adB b) ∧
      (∀ b, Rims b ≤ R ∧ (Rims b).space = phi '' P.aw0 b) ∧
      ∀ b, b2y ⊓ af4 b = Rims b := by
  obtain ⟨R, A, Block, Ann, af4, Rims, hR, hRK, hAR, hAs, _, _, fxe, gWG,
    bnx, dJH⟩ :=
    P.abAn phi aDI K hK hFK hBK Old g aFd hg iXP
  have iXS : Ann.space = phi '' (F ∩ P.wR) := by
    rw [gWG, P.iXI j8 cQ]
  have abAH : Ann ≤ A := R.bYR Ann A fxe hAR (by
    rw [iXS, hAs]
    exact image_mono inter_subset_left)
  obtain ⟨b2y, abAI, _, abAJ, _⟩ :=
    A.mXG Ann (hR.subset hAR) abAH
  have cWD : b2y ≤ R := abAI.trans hAR
  have iXT : b2y.space = phi '' (F \ P.acw) := by
    rw [abAJ, hAs, iXS]
    exact P.abAC hF j8 cQ ahi
      phi jw (hinj.mono subset_union_left)
  let cMP := (af4 false).cEB (af4 true)
    (fun _ hs _ ht => R.inter_subset_convexHull ((bnx false).1 hs) ((bnx true).1 ht))
  have gWH : cMP ≤ R := by
    rintro s (hs | hs)
    · exact (bnx false).1 hs
    · exact (bnx true).1 hs
  have m2B : cMP.space = phi '' P.agy := by
    rw [show cMP.space = _ from (af4 false).dIM _ _,
      (bnx false).2, (bnx true).2, ← image_union, P.aZb]
  let a2m := b2y.cEB cMP
    (fun _ hs _ ht => R.inter_subset_convexHull (cWD hs) (gWH ht))
  have abAK : a2m ≤ R := by
    rintro s (hs | hs)
    · exact cWD hs
    · exact gWH hs
  have abAL : a2m.space = phi '' ((F \ P.acw) ∪ P.agy) := by
    rw [show a2m.space = _ from b2y.dIM _ _,
      iXT, m2B, image_union]
  let kmO := b2y.cEB Ann
    (fun _ hs _ ht => R.inter_subset_convexHull (cWD hs) (fxe ht))
  have rgj : kmO ≤ R := by
    rintro s (hs | hs)
    · exact cWD hs
    · exact fxe hs
  have rgk : kmO.space = A.space := by
    rw [show kmO.space = _ from b2y.dIM _ _,
      iXT, iXS, ← image_union, P.abAD, hAs]
  have abAM : kmO = A := le_antisymm
    (R.bYR _ _ rgj hAR rgk.subset)
    (R.bYR _ _ hAR rgj rgk.symm.subset)
  have m2C : F \ P.acw ⊆ F ∪ P.wR := sdiff_subset.trans subset_union_left
  have abAN : F ∩ P.wR ⊆ F ∪ P.wR :=
    inter_subset_left.trans subset_union_left
  have rgl : P.agy ⊆ F ∪ P.wR :=
    P.b7y.trans subset_union_right
  have rgm : (b2y ⊓ Ann).space = (b2y ⊓ cMP).space := by
    rw [R.c4R _ _ cWD fxe,
      R.c4R _ _ cWD gWH, iXT, iXS, m2B,
      ← hinj.image_inter m2C abAN, ← hinj.image_inter m2C rgl,
      P.abAE]
  have iyN : b2y ⊓ Ann = b2y ⊓ cMP := le_antisymm
    (R.bYR _ _ (inf_le_left.trans cWD)
      (inf_le_left.trans cWD) rgm.subset)
    (R.bYR _ _ (inf_le_left.trans cWD)
      (inf_le_left.trans cWD) rgm.symm.subset)
  refine ⟨R, A, a2m, b2y, Ann, cMP, af4, Rims,
    hR, hRK, hAR, abAK, cWD, fxe, gWH, hAs, abAL, iXT,
    iXS, m2B, ?_, rfl, iyN, rfl, bnx, dJH, ?_⟩
  · rw [← abAM]
    rfl
  · intro b
    have abAO : P.adB b ⊆ F ∪ P.wR := by
      apply Subset.trans ?_ rgl
      rw [P.aZb]
      cases b
      · exact subset_union_left
      · exact subset_union_right
    have heq : (b2y ⊓ af4 b).space = (Rims b).space := by
      rw [R.c4R _ _ cWD (bnx b).1,
        iXT, (bnx b).2, (dJH b).2,
        ← hinj.image_inter m2C abAO, P.abAF j8 cQ b]
    exact le_antisymm
      (R.bYR _ _ (inf_le_left.trans cWD)
        (dJH b).1 heq.subset)
      (R.bYR _ _ (dJH b).1
        (inf_le_left.trans cWD) heq.symm.subset)
end PoincareMT.aY.uY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V3" => (Fin 3 → ℝ)
variable {U V M ι : Type*} [Qe U] [Qi ℝ U]
  [Qe V] [Qi ℝ V] [FiniteDimensional ℝ V]
  [Qb M] {e : ι → Qg M V3}
  {S : SimplicialComplex ℝ U} {f : U → M} {r : M → ℝ} {C : Set M}
  {s t : Stage e S f r C} {step : Step s t}
  {K : SimplicialComplex ℝ V} {j : V → t.Carrier} {R : Set M} {boundary : Set V}
namespace a9E
variable (D : a9E step K j R boundary)
omit [FiniteDimensional ℝ V] in
theorem kj5 {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space)
    (hne : x ≠ y) (hxy : D.projected x = D.projected y) :
    D.projected x ∈ interior (s.projection ⁻¹' R) := by
  by_contra hn
  have cW : D.projected x ∈ frontier (s.projection ⁻¹' R) :=
    ⟨subset_closure (D.iTT hx), hn⟩
  have hxb := (D.e3c x hx).mp cW
  have hyb := (D.e3c y hy).mp (hxy ▸ cW)
  apply hne (D.mWd x (D.gVb hxb) y hy ?_)
  have h := hxy
  rw [D.mV1 hxb, D.mV1 hyb] at h
  exact h
theorem gVd
    (hcard : ∀ a ∈ K.faces, a.card ≤ 3)
    {x y : V} (hx : x ∈ K.space) (hy : y ∈ K.space) (hne : x ≠ y)
    (hxy : D.projected x = D.projected y) (hex : D.projected x ∉ D.cw7)
    (W : Set s.Carrier) (hW : IsOpen W) (hxW : D.projected x ∈ W) :
    ∃ (w : a3z (step.projection ∘ step.inclusion))
      (T : Qg s.Carrier V3),
      ((D.endpoint x ∈ w.left.source ∧ D.endpoint y ∈ w.right.source) ∨
        (D.endpoint x ∈ w.right.source ∧ D.endpoint y ∈ w.left.source)) ∧
      D.projected x ∈ T.source ∧
      T.source ⊆ W ∩ (interior (s.projection ⁻¹' R) ∩ w.target) ∧
      T (D.projected x) = 0 ∧
      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
      (∀ k, (t.charts k).symm.trans (w.left.trans T) ∈ jz V3 ∧
        (t.charts k).symm.trans (w.right.trans T) ∈ jz V3) ∧
      (step.projection ∘ step.inclusion) ⁻¹' T.source =
        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
      (∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ w.left.source) ↔ T z 0 = 0) ∧
      ∀ z ∈ T.source, z ∈ (step.projection ∘ step.inclusion) ''
        (D.endpoint '' K.space ∩ w.right.source) ↔ T z 1 = 0 := by
  classical
  obtain ⟨i, x', y', old, H, hswap, aGG, bzl, hi3, hk3, hxQ, hyB,
    agh, hpH, abfr, hH0, apQ, _hHiPL, iUj, iUk⟩ :=
    D.mWF hcard hx hy hne hxy hex
  let p := step.projection ∘ step.inclusion
  let B := (D.aP8 i).lower
  let a : D.source.faces := ⟨D.face i, (D.cMC.subset ⟨i, rfl⟩).1⟩
  let b : D.source.faces := ⟨old.val, D.fvU i.val old.property⟩
  have ax7 := D.source.convexHull_subset_space a.property (intrinsicInterior_subset aGG)
  have dRJ := D.source.convexHull_subset_space b.property (intrinsicInterior_subset bzl)
  have brx : D.projected x' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hxy.symm
  have bOe : D.projected y' = D.projected x := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy.symm
    · rfl
  have hneq : x' ≠ y' := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  have hinj : InjOn D.endpoint D.source.space := by
    intro z hz v hv hzv
    exact congrArg Subtype.val ((D.states D.length).embedding.injective
      (a₁ := ⟨z, hz⟩) (a₂ := ⟨v, hv⟩) hzv)
  obtain ⟨w, hxw, hyw⟩ := step.dt3.eCO
    (fun z ↦ (step.cc7 z).1)
    (fun z ↦ (step.cc7 z).2)
    (brx.trans bOe.symm) (fun h ↦ hneq (hinj ax7 dRJ h))
  have hmax {c : Finset V} (hc3 : c.card = 3) :
      ∀ d ∈ D.source.faces, c ⊆ d → d = c := by
    intro d hd hcd
    exact (Finset.eq_of_subset_of_card_le hcd (by
      have h := D.fvQ hcard hd
      omega)).symm
  obtain ⟨V₀, hV₀, hxV₀, mWK, hVL⟩ :=
    D.source.mWJ D.a9B
      (D.states D.length).embedding w.left w.aU2 a.property (hmax hi3) aGG hxw
  obtain ⟨V₁, hV₁, mWL, abfs, hVR⟩ :=
    D.source.mWJ D.a9B
      (D.states D.length).embedding w.right w.arF b.property (hmax hk3) bzl hyw
  have hxV : D.projected x ∈ V₀ := brx ▸ hxV₀
  have hyV : D.projected x ∈ V₁ := bOe ▸ mWL
  let N := W ∩ (interior (s.projection ⁻¹' R) ∩ (V₀ ∩ V₁))
  have hN : IsOpen N := hW.inter (isOpen_interior.inter (hV₀.inter hV₁))
  have hxN : D.projected x ∈ N := ⟨hxW, D.kj5 hx hy hne hxy, hxV, hyV⟩
  let coord := H.trans cVP.toHomeomorph.toOpenPartialHomeomorph
  let T := (B.trans coord).restrOpen N hN
  have hxB : D.projected x ∈ B.source := bOe ▸ hyB
  have beQ : B (D.projected x) = (D.aP8 i).upper (D.endpoint x') :=
    (congrArg B bOe).symm.trans agh.symm
  have hxT : D.projected x ∈ T.source :=
    ⟨⟨hxB, beQ.symm ▸ hpH, mem_univ _⟩, hxN⟩
  have hTw : T.source ⊆ w.target := by
    intro z hz
    exact w.dIL.subset (mWK hz.2.2.2.1)
  have aw1 (k : s.Index) : (s.charts k).symm.trans T ∈ jz V3 := by
    have jU := (adV
      cVP.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp apQ
    have hcomp := jU.comp ((D.aP8 i).gTI k).1
    apply (amL _).mpr
    exact hcomp.mono ((s.charts k).symm.trans T).open_source
      (fun z hz ↦ ⟨⟨hz.1, hz.2.1.1⟩, hz.2.1.2⟩)
  have aDj : a.val ≠ b.val := by
    intro hab
    have mWM : y' ∈ convexHull ℝ (a.val : Set V) :=
      hab.symm ▸ intrinsicInterior_subset bzl
    have gFh := (D.states D.length).retained a (intrinsicInterior_subset aGG)
    have abft := (D.states D.length).retained a mWM
    have iUl := (D.box a).q7o gFh abft (brx.trans bOe.symm)
    exact hneq (hinj ax7 dRJ iUl)
  have hno (c d : D.source.faces) (hc3 : c.val.card = 3) (hd3 : d.val.card = 3)
      (hcd : c.val ≠ d.val) {q : V}
      (hqc : q ∈ convexHull ℝ (c.val : Set V))
      (hqd : q ∈ intrinsicInterior ℝ (convexHull ℝ (d.val : Set V))) : False := by
    have hsub := D.source.aIr d.property c.property hqd hqc
    exact hcd ((Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hleft (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (D.endpoint '' K.space ∩ w.left.source) ↔
        z ∈ D.projected '' convexHull ℝ (a.val : Set V) := by
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqL⟩, hqz⟩
      exact ⟨q, intrinsicInterior_subset (hVL z hz.2.2.2.1 q
        (D.subdivision.aaN.symm.subset hq) hqL hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have aWh := D.source.convexHull_subset_space a.property aRd
      have hqK := D.subdivision.aaN.subset aWh
      have dzr : D.endpoint q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change D.projected q ∈ w.target
        exact hqz.symm ▸ hTw hz
      rcases dzr with hqL | hqR
      · exact ⟨D.endpoint q, ⟨mem_image_of_mem _ hqK, hqL⟩, hqz⟩
      · exact (hno a b hi3 hk3 aDj aRd
          (hVR z hz.2.2.2.2 q aWh hqR hqz)).elim
  have hright (z : s.Carrier) (hz : z ∈ T.source) :
      z ∈ p '' (D.endpoint '' K.space ∩ w.right.source) ↔
        z ∈ D.projected '' convexHull ℝ (b.val : Set V) := by
    constructor
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hqR⟩, hqz⟩
      exact ⟨q, intrinsicInterior_subset (hVR z hz.2.2.2.2 q
        (D.subdivision.aaN.symm.subset hq) hqR hqz), hqz⟩
    · rintro ⟨q, aRd, hqz⟩
      have aWh := D.source.convexHull_subset_space b.property aRd
      have hqK := D.subdivision.aaN.subset aWh
      have dzr : D.endpoint q ∈ w.left.source ∪ w.right.source := by
        apply w.aS1.subset
        change D.projected q ∈ w.target
        exact hqz.symm ▸ hTw hz
      rcases dzr with hqL | hqR
      · exact (hno b a hk3 hi3 aDj.symm aRd
          (hVL z hz.2.2.2.1 q aWh hqL hqz)).elim
      · exact ⟨D.endpoint q, ⟨mem_image_of_mem _ hqK, hqR⟩, hqz⟩
  have apV (c : Finset V) (z : s.Carrier) (hz : z ∈ B.source) :
      z ∈ D.projected '' convexHull ℝ (c : Set V) ↔
        B z ∈ B '' (D.projected '' convexHull ℝ (c : Set V) ∩ B.source) := by
    constructor
    · intro hzc
      exact mem_image_of_mem B ⟨hzc, hz⟩
    · rintro ⟨v, ⟨hvc, hvB⟩, hvz⟩
      exact B.injOn hvB hz hvz ▸ hvc
  refine ⟨w, T, ?_, hxT, fun z hz ↦ ⟨hz.2.1, hz.2.2.1, hTw hz⟩,
    ?_, aw1, ?_, ?_, ?_, ?_⟩
  · rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hxw, hyw⟩
    · exact Or.inr ⟨hyw, hxw⟩
  · change cVP (H (B (D.projected x))) = 0
    rw [beQ, hH0]
    exact map_zero _
  · intro k
    exact ⟨step.dhl w.left (fun z _ ↦ congrFun w.aU2 z) T aw1 k,
      step.dhl w.right (fun z _ ↦ congrFun w.arF z) T aw1 k⟩
  · ext z
    constructor
    · intro hz
      rcases w.aS1.subset (hTw hz) with hl | hr
      · exact Or.inl ⟨hl, hz⟩
      · exact Or.inr ⟨hr, hz⟩
    · exact fun hz ↦ hz.elim And.right And.right
  · intro z hz
    exact (hleft z hz).trans ((apV a.val z hz.1.1).trans
      (iUj (B z) hz.1.2.1))
  · intro z hz
    exact (hright z hz).trans ((apV b.val z hz.1.1).trans
      (iUk (B z) hz.1.2.1))
end a9E
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Geometry.SimplicialComplex
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
variable {E X ι : Type*} [Qb E] [Qb X] {S : Set E}
  {e : ι → Qg X V3} {f : E → X} {R : Set X} {x y : E}
theorem arZ.f9v
    (C : arZ e f S R x y) {A : Set E}
    (hA : IsPreconnected A) (hAD : A ⊆ S) (hAC : MapsTo f A C.chart.source) :
    A ⊆ C.left ∨ A ⊆ C.right := by
  have himage : (Subtype.val : S → E) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : S → E) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [himage]
  have hcover : (Subtype.val : S → E) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.aS1.subset ⟨z.property, hAC hz⟩
  rcases hconn.subset_or_subset C.bEg C.bEh
      (C.disjoint.preimage Subtype.val) hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)
theorem arZ.mUT
    (C : arZ e f S R x y) {A B : Set E}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAD : A ⊆ S) (hBD : B ⊆ S)
    (hAC : MapsTo f A C.chart.source) (hBC : MapsTo f B C.chart.source)
    (ha : ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ f a = f b) :
    ∃ swap : Bool,
      A ⊆ (if swap then C.right else C.left) ∧
      B ⊆ (if swap then C.left else C.right) := by
  obtain ⟨a, haA, b, hbB, hab, haf⟩ := ha
  have f6C (hAL : A ⊆ C.left) (hBL : B ⊆ C.left) : False :=
    hab (congrArg Subtype.val (C.brY.injective
      (a₁ := ⟨a, hAL haA⟩) (a₂ := ⟨b, hBL hbB⟩) haf))
  have mUU (hAR : A ⊆ C.right) (hBR : B ⊆ C.right) : False :=
    hab (congrArg Subtype.val (C.brZ.injective
      (a₁ := ⟨a, hAR haA⟩) (a₂ := ⟨b, hBR hbB⟩) haf))
  rcases C.f9v hA hAD hAC with hAL | hAR
  · exact ⟨false, hAL, (C.f9v hB hBD hBC).resolve_left (f6C hAL)⟩
  · exact ⟨true, hAR, (C.f9v hB hBD hBC).resolve_right (mUU hAR)⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {S : Set E} {e : ι → Qg X V3} {f : E → X} {R : Set X}
  {old : asJ f S} {i : old.Index}
theorem anD.q5Y
    (D : anD (e := e) (R := R) old i) :
    ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
      p.vH ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
      ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
        ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  classical
  have mUk : InjOn D.graph (f '' old.pieces i) := by
    intro x hx y _ hxy
    exact D.bgq x (interior_subset (D.bEi hx)) y hxy
  obtain ⟨n, P, hPi, hP, hPs⟩ := old.abc2 i D.graph D.f9k mUk
  have hconn : IsConnected D.axis.space := by
    rw [D.cw2]
    exact (old.cwY i).image (D.graph ∘ f) D.f9k.continuousOn
  exact D.axis.iMH
    (D.aJU.subset D.aKw) hconn P hP hPi (hPs.trans D.cw2.symm)
theorem asJ.q5Z [T2Space X]
    (Q : SimplicialComplex ℝ E) (hQ : Q.faces.Finite) (hQS : Q.space = S)
    (old : asJ f S) (hf : e5 e f S)
    (he : j3 e R)
    (mD : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y →
      Nonempty (arZ e f S R x y))
    (hinterior : MapsTo f (aac f S) (interior R))
    (i : old.Index) :
    ∃ D : anD (e := e) (R := R) old i,
      D.core ⊆ interior R ∧ (∀ y, (D.charts y).source ⊆ interior R) ∧
      ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
        p.vH ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
        (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
          ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
        ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
          ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  have lU : f '' old.pieces i ⊆ interior R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hinterior (old.aDw i hx)
  obtain ⟨D, hD, abp⟩ := old.kjx Q hQ hQS hf he mD i
    isOpen_interior lU
  exact ⟨D, hD, abp, D.q5Y⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem q6d
    {X E : Type*} (f : P2 → X) (inverse : E → X) (sigma : P2 × ℝ → E)
    {a b L d : ℝ} (hab : a < b) (hd : 0 < d) (oT : 4 * d < L)
    (phi : Fin 2 → P2 → P2)
    (hPL : ∀ j, fF (phi j) (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
    (hvalue : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      f (phi j z) = inverse (sigma (avw j z)))
    (abD : ∀ j k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      ∀ w, w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b →
      (phi j z = phi k w ↔ j = k ∧ z.1 = w.1 ∧
        (z.2 = w.2 ∨ (z.2 = a ∧ w.2 = b) ∨ (w.2 = a ∧ z.2 = b))))
    (A : Fin 2 → Set P2)
    (mJ : ∀ j z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b → (phi j z ∈ A j ↔ z.1 = 0))
    (hcover : ∀ j, (fun s ↦ phi j (0, s)) '' Icc a b = A j) :
    ∃ c : ∀ j, m9 L d ≃ₜ (phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)),
      (∀ j, (c j).f8 ∧ (c j).symm.f8) ∧
      Disjoint (phi 0 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b))
        (phi 1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∧
      (∀ j s, s ∈ Icc 0 (4 * L) → ∀ u : Icc (-d) d,
        f (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩) =
          inverse (sigma (b3z L d a b (a05 j u, s)))) ∧
      (∀ j (p : m9 L d), (c j p : P2) ∈ A j ↔ depth L p = 0) ∧
      ∀ j, (fun p : m9 L d ↦ (c j p : P2)) '' {p | depth L p = 0} = A j := by
  have hL : 0 < L := by linarith
  have abc7 (j : Fin 2) : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      ∀ w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi j z = phi j w ↔ z.1 = w.1 ∧
        (z.2 = w.2 ∨ (z.2 = a ∧ w.2 = b) ∨ (w.2 = a ∧ z.2 = b)) := by
    intro z hz w hw
    simpa only [true_and] using abD j j z hz w hw
  choose c hc hci dYD using fun j ↦
    kjC hd oT hab (phi j) (hPL j) (abc7 j)
  have azf (j : Fin 2) (p : m9 L d) (s : ℝ) (hs : s ∈ Icc 0 (4 * L))
      (hp : (p : P2) = aen L hL ((s : AddCircle (4 * L)), depth L p)) :
      (c j p : P2) = phi j (dJh L d a b (s, depth L p)) := by
    have hu : depth L p ∈ Icc (-d) d := arO.mp p.property
    have heq : p = ⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
        _root_.dO.ax1 hd oT _ ⟨depth L p, hu⟩⟩ := Subtype.ext hp
    calc
      (c j p : P2) = c j ⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
          _root_.dO.ax1 hd oT _ ⟨depth L p, hu⟩⟩ :=
        congrArg (fun q ↦ (c j q : P2)) heq
      _ = phi j (depth L p / d, a + ((b - a) / (4 * L)) * s) := dYD j s hs ⟨_, hu⟩
      _ = _ := congrArg (phi j)
        (dhd L d a b (s, depth L p)).symm
  have htrace (j : Fin 2) (p : m9 L d) :
      (c j p : P2) ∈ A j ↔ depth L p = 0 := by
    obtain ⟨s, hs, hp⟩ := a4R hd oT p
    have hu := arO.mp p.property
    rw [azf j p s hs hp, mJ j _
      (eh4 hL hd hab ⟨hs, hu⟩),
      dhd]
    simp [div_eq_zero_iff, hd.ne']
  refine ⟨c, fun j ↦ ⟨hc j, hci j⟩, ?_, ?_, htrace, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    exact (show (0 : Fin 2) ≠ 1 by decide) ((abD 0 1 z hz w hw).mp heq.symm).1
  · intro j s hs u
    rw [dYD j s hs u, mU1]
    have hx := eh4 hL hd hab (show
      (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
    simpa only [dhd] using hvalue j _ hx
  · intro j
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (htrace j p).mpr hp
    · intro hx
      obtain ⟨s, hs, hxs⟩ := (hcover j).symm.subset hx
      have hxA : x ∈ phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) :=
        ⟨(0, s), ⟨by norm_num, hs⟩, hxs⟩
      refine ⟨(c j).symm ⟨x, hxA⟩, ?_, ?_⟩
      · apply (htrace j _).mp
        simpa only [Homeomorph.apply_symm_apply] using hx
      · exact congrArg Subtype.val ((c j).apply_symm_apply _)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E] [Qb X] {S : Set E}
  {e : ι → Qg X V3} {f : E → X} {R : Set X}
theorem arZ.mVb
    {x y : E} (C : arZ e f S R x y)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (hpoint : f a ∈ C.chart.source) (hab : f a = f b)
    (hne : C.chart (f a) 0 ≠ 0 ∨ C.chart (f a) 1 ≠ 0) : a = b := by
  have hA := C.aS1.subset ⟨ha, hpoint⟩
  have hB := C.aS1.subset ⟨hb, show f b ∈ C.chart.source from hab ▸ hpoint⟩
  have bjP : InjOn f C.left := by
    intro u hu v hv huv
    exact congrArg Subtype.val (C.brY.injective
      (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  have a2j : InjOn f C.right := by
    intro u hu v hv huv
    exact congrArg Subtype.val (C.brZ.injective
      (a₁ := ⟨u, hu⟩) (a₂ := ⟨v, hv⟩) huv)
  rcases hne with hn | hn
  · have hAL : a ∉ C.left := fun h => hn ((C.blR _ hpoint).mp ⟨a, h, rfl⟩).1
    have hBL : b ∉ C.left := fun h => hn ((C.blR _ hpoint).mp ⟨b, h, hab.symm⟩).1
    exact a2j (hA.resolve_left hAL) (hB.resolve_left hBL) hab
  · have hAR : a ∉ C.right := fun h => hn ((C.blS _ hpoint).mp ⟨a, h, rfl⟩).1
    have hBR : b ∉ C.right := fun h => hn ((C.blS _ hpoint).mp ⟨b, h, hab.symm⟩).1
    exact bjP (hA.resolve_right hAR) (hB.resolve_right hBR) hab
theorem anD.mVc
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i) (lP : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : E} (C : arZ e f S R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source)
    {a b : ℝ} (hab : a < b)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : fF sigma (oN ×ˢ Icc a b))
    (himage : MapsTo sigma (oN ×ˢ Icc a b) L.space)
    (j k : Fin 2)
    (aer : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      C.chart (D.inverse (sigma (avw j z))) k.castSucc = 0) :
    ∃ phi : P2 → E,
      fF phi (Icc (-1 : ℝ) 1 ×ˢ Icc a b) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi z ∈ S ∧ phi z ∈ (if k = 0 then C.left else C.right) ∧
        f (phi z) = (D.inverse (sigma (avw j z)) : X) ∧
        D.graph (f (phi z)) = sigma (avw j z) ∧
        ∀ w ∈ (if k = 0 then C.left else C.right),
          f w = (D.inverse (sigma (avw j z)) : X) → w = phi z := by
  classical
  obtain ⟨P, u, _hP, hPs, cEn, hu, _huinv, _hcover⟩ :=
    D.iTb L hL hLK C hLC
  let q : Bool := decide (k = 1)
  have hq : (if q then (1 : Fin 3) else 0) = k.castSucc := by
    fin_cases k <;> rfl
  have ajQ : (if q then C.right else C.left) =
      (if k = 0 then C.left else C.right) := by
    fin_cases k <;> rfl
  obtain ⟨v, hv, bvh⟩ := (cEn q).1
  let phi := v ∘ sigma ∘ avw j
  have c4u (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      sigma (avw j z) ∈ L.space ∩
        {w | (D.inverse w : X) ∈ R ∧ C.chart (D.inverse w) (if q then 1 else 0) = 0} := by
    refine ⟨himage (aXB j hz), interior_subset (lP (D.inverse _).property), ?_⟩
    rw [hq]
    exact aer z hz
  have jw (z : P2) (hz : z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b) :
      phi z = (u q ⟨sigma (avw j z), c4u z hz⟩ : E) :=
    (bvh ⟨sigma (avw j z), c4u z hz⟩).symm
  refine ⟨phi, hv.comp (oO.comp (f5R hab j)
    (fun _ hz => aXB j hz)) c4u, ?_⟩
  intro z hz
  have hmem := (hPs q).subset (u q ⟨_, c4u z hz⟩).property
  dsimp only at hmem
  rw [← jw z hz, ajQ] at hmem
  have hvalue := hu q ⟨_, c4u z hz⟩
  rw [← jw z hz] at hvalue
  refine ⟨hmem.1.1, hmem.2, hvalue.1, hvalue.2, ?_⟩
  intro w hw hwf
  have heq : f w = f (phi z) := hwf.trans hvalue.1.symm
  fin_cases k
  · exact congrArg Subtype.val (C.brY.injective
      (a₁ := ⟨w, hw⟩) (a₂ := ⟨phi z, hmem.2⟩) heq)
  · exact congrArg Subtype.val (C.brZ.injective
      (a₁ := ⟨w, hw⟩) (a₂ := ⟨phi z, hmem.2⟩) heq)
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe u v w
open Set Geometry bnj
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type v} [Qe E] [Qi ℝ E]
  [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem q4T {K L : SimplicialComplex ℝ E} (hLK : L ≤ K)
    (t : Finset L.vertices) (ht : t ∈ L.lJ.faces) :
    t.map (K.cVR L hLK) ∈ K.lJ.faces := by
  change (t.map (K.cVR L hLK)).map (Function.Embedding.subtype _) ∈ K.faces
  rw [Finset.map_map]
  exact hLK ht
theorem abaG {K L : SimplicialComplex ℝ E}
    [Fintype K.vertices] (hLK : L ≤ K) (x : K.space) (hx : (x : E) ∈ L.space) :
    ∃ t ∈ L.lJ.faces,
      (K.buq.symm x).val ∈
        aSo (t.map (K.cVR L hLK)) := by
  classical
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
  obtain ⟨t, ht, hts⟩ := L.gUE ▸ hs
  let f := K.cVR L hLK
  have himage : Subtype.val '' (↑(t.map f) : Set K.vertices) = (s : Set E) := by
    rw [Finset.coe_map, image_image, hts]
    rfl
  rw [← himage, ← dY3 ((↑) : K.vertices → E) (t.map f)] at hxs
  obtain ⟨q, hq, hqx⟩ := hxs
  have hqc : q ∈ K.lJ.toPreAbstractSimplicialComplex.asf :=
    mem_iUnion₂.mpr ⟨t.map f, q4T hLK t ht, hq⟩
  have heq : (K.buq.symm x).val = q := by
    apply K.q4U
      (K.buq.symm x).property hqc
    exact (congrArg Subtype.val (K.buq.apply_symm_apply x)).trans hqx.symm
  exact ⟨t, ht, heq.symm ▸ hq⟩
variable {X : Type u} [Qb X] [T2Space X] [Qn X]
  {Z : Type w} [Qb Z]
theorem q4V
    (K L : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype L.vertices]
    (hL : L.faces.Finite) (hLK : L ≤ K)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPL : P.boundary ℝ = L.space)
    {N D : Set X} (hDN : D ⊆ N)
    {r : C(X, X)} (H : (ContinuousMap.id X).HomotopyRel r D)
    (hr : ∀ x, r x ∈ D) {s : C(N, N)}
    (F : (ContinuousMap.id N).HomotopyRel s (Subtype.val ⁻¹' D))
    (hs : ∀ y, (s y : X) ∈ D) (J : N ≃ₜ K.space)
    (γ : C(Z, X)) (hγ : ∀ z, γ z ∈ D)
    (hmark : ∀ z, (J ⟨γ z, hDN (hγ z)⟩ : E) ∈ L.space)
    (yP : ∀ (Y : Type (max u v)) [Qb Y]
      [T2Space Y] [Qn Y] (p : Y → X),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) →
      ∀ lift : C(Z, Y), (∀ z, p (lift z) = γ z) → False) :
    Module.finrank (ZMod 2)
        (LinearMap.ker (ak5 K.lJ.toPreAbstractSimplicialComplex)) ≤
      Module.finrank (ZMod 2) (LinearMap.range
        (apR K.lJ.toPreAbstractSimplicialComplex)) + 1 := by
  classical
  have hconn : IsConnected L.space := by
    rw [← hPL]
    exact Poincare.Manifold.kG.Plane.msi P (by omega)
  exact PreAbstractSimplicialComplex.aAa.abaC
    K.lJ L.lJ (K.cVR L hLK)
    (q4T hLK)
    (L.bns hL hconn)
    (L.mTB hL P hP hPi hPL)
    hDN H hr F hs (K.buq.trans J.symm) γ hγ
    (fun z => abaG hLK _ (hmark z)) yP
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace dO
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
def cWl (r₀ r₁ : Bool) : P2 ≃L[ℝ] P2 :=
  if r₀ then
    if r₁ then ContinuousLinearEquiv.neg ℝ else
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans (ContinuousLinearEquiv.neg ℝ)
  else if r₁ then ContinuousLinearEquiv.prodComm ℝ ℝ ℝ else ContinuousLinearEquiv.refl ℝ P2
theorem q9P (r₀ r₁ : Bool) (j : Fin 2) (u : ℝ) :
    cWl r₀ r₁ (PoincareMT.aY.dO.a05 j u) =
      PoincareMT.aY.dO.a05 j
        (if (if j = 0 then r₀ else r₁) then -u else u) := by
  fin_cases j <;> cases r₀ <;> cases r₁ <;>
    simp [cWl, PoincareMT.aY.dO.a05]
theorem abj5 (r₀ r₁ : Bool) :
    Function.Involutive (cWl r₀ r₁) := by
  intro p
  cases r₀ <;> cases r₁ <;> ext <;> simp [cWl]
theorem abj6 (r₀ r₁ : Bool) (d : ℝ) (p : P2) :
    cWl r₀ r₁ p ∈ Icc (-d) d ×ˢ Icc (-d) d ↔
      p ∈ Icc (-d) d ×ˢ Icc (-d) d := by
  cases r₀ <;> cases r₁ <;>
    simp only [cWl, Bool.false_eq_true, if_false, if_true,
      ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodComm_apply, ContinuousLinearEquiv.neg_apply,
      mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg, Prod.fst_swap, Prod.snd_swap] <;>
    constructor <;> intro h <;>
    constructor <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
def cWm (r₀ r₁ : Bool) : C3 ≃L[ℝ] C3 :=
  (cWl r₀ r₁).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
theorem kkR (r₀ r₁ : Bool) (L d : ℝ) (z : C3) :
    cWm r₀ r₁ z ∈ aeU L d ↔ z ∈ aeU L d := by
  change (cWl r₀ r₁ z.1 ∈ Icc (-d) d ×ˢ Icc (-d) d ∧
    z.2 ∈ Icc 0 (4 * L)) ↔ _
  rw [abj6]
  rfl
theorem abj7 (r₀ r₁ : Bool) (L d : ℝ) :
    cWm r₀ r₁ '' aeU L d = aeU L d := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact (kkR r₀ r₁ L d z).mpr hz
  · intro z hz
    refine ⟨cWm r₀ r₁ z, (kkR r₀ r₁ L d z).mpr hz, ?_⟩
    exact Prod.ext (abj5 r₀ r₁ z.1) rfl
theorem q9Q
    {F X ι : Type*} [Qe F] [Qi ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    (e : ι → Qg X F) {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    (r₀ r₁ : Bool)
    (τ : C3 → X) (hτ : e5 e τ (aeU L d))
    (abD : ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
      τ z = τ w ↔ z.1 = w.1 ∧
        (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L))) :
    e5 e (τ ∘ cWm r₀ r₁) (aeU L d) ∧
      (τ ∘ cWm r₀ r₁) '' aeU L d = τ '' aeU L d ∧
      ∀ z ∈ aeU L d, ∀ w ∈ aeU L d,
        (τ ∘ cWm r₀ r₁) z = (τ ∘ cWm r₀ r₁) w ↔
          z.1 = w.1 ∧ (z.2 : AddCircle (4 * L)) = (w.2 : AddCircle (4 * L)) := by
  have hmap : MapsTo (cWm r₀ r₁) (aeU L d) (aeU L d) :=
    fun z hz ↦ (kkR r₀ r₁ L d z).mpr hz
  have hPL : e5 e (τ ∘ cWm r₀ r₁) (aeU L d) := by
    have hI := aa2 (show -d < d by linarith)
    have agg := (hI.prod hI).prod (aa2 (show 0 < 4 * L by positivity))
    obtain ⟨_, _, _, _, _, c, hc, _⟩ := agg
    obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hc
    have hp : fF (cWm r₀ r₁) K.space :=
      ⟨K, hK, rfl, K.wY
        (cWm r₀ r₁).toContinuousLinearMap.toContinuousAffineMap⟩
    have hh := hτ.afH K hK hp
      (fun z hz ↦ hmap (hKs.subset hz))
    simpa only [aeU, hKs] using hh
  refine ⟨hPL, ?_, ?_⟩
  · rw [image_comp, abj7]
  · intro z hz w hw
    change τ (cWm r₀ r₁ z) = τ (cWm r₀ r₁ w) ↔ _
    rw [abD _ (hmap hz) _ (hmap hw)]
    change (cWl r₀ r₁ z.1 = cWl r₀ r₁ w.1 ∧ _) ↔ _
    rw [(cWl r₀ r₁).injective.eq_iff]
    rfl
end dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
theorem abjw {S : Set V3} (hS : Convex ℝ S)
    (mD : ∀ z ∈ S, z 0 = 0 ∨ z 1 = 0) :
    (∀ z ∈ S, z 0 = 0) ∨ ∀ z ∈ S, z 1 = 0 := by
  classical
  by_cases h : ∀ z ∈ S, z 0 = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨a, ha, ha0⟩ := h
  have ha1 := (mD a ha).resolve_left ha0
  right
  intro b hb
  by_contra hb1
  have hb0 := (mD b hb).resolve_right hb1
  have hm := mD _ (hS ha hb (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha1, hb0, mul_zero, add_zero,
    zero_add] at hm
  rcases hm with hm | hm
  · exact ha0 (by linarith)
  · exact hb1 (by linarith)
theorem q58
    {E : Type*} [Qe E] [Qi ℝ E]
    (K U A : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hUK : U ≤ K) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ U.vertices) → s ∈ U.faces)
    {c : E → V3} (hc : K.n9 c) (R : Set E)
    (hU : ∀ z ∈ K.space, z ∈ U.space ↔ z ∈ R ∧ (c z 0 = 0 ∨ c z 1 = 0))
    (hA : ∀ z ∈ K.space, z ∈ A.space ↔ z ∈ R ∧ c z 0 = 0 ∧ c z 1 = 0)
    (j : Fin 2) :
    (K.ayT {z | z ∈ R ∧ c z j.castSucc = 0}).space =
      K.space ∩ {z | z ∈ R ∧ c z j.castSucc = 0} := by
  classical
  let V := {z | z ∈ R ∧ c z j.castSucc = 0}
  have hvU : ∀ v ∈ K.vertices, v ∈ V → v ∈ U.vertices := by
    intro v hv hvV
    have hvK := K.vertices_subset_space hv
    have hvUs : v ∈ U.space := (hU v hvK).mpr ⟨hvV.1, by
      fin_cases j <;> simp_all [V]⟩
    obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.mp hvUs
    exact U.down_closed ht (Finset.singleton_subset_iff.mpr
      ((K.vertex_mem_convexHull_iff hv (hUK ht)).mp hvt)) (Finset.singleton_nonempty v)
  apply Subset.antisymm
  · intro z hz
    obtain ⟨s, hs, hzs⟩ := SimplicialComplex.mem_space_iff.mp hz
    have hsU := kL s hs.1 (fun v hv => hvU v (K.ala hs.1 hv) (hs.2 v hv))
    have hzK := K.convexHull_subset_space hs.1 hzs
    refine ⟨hzK, ((hU z hzK).mp (U.convexHull_subset_space hsU hzs)).1, ?_⟩
    obtain ⟨b, hb⟩ := hc s hs.1
    have hz0 := AffineMap.eqOn_affineSpan
      (f := (LinearMap.proj j.castSucc : V3 →ₗ[ℝ] ℝ).toAffineMap.comp b.toAffineMap)
      (g := AffineMap.const ℝ E 0)
      (fun v hv => (congrArg (fun q : V3 => q j.castSucc) (hb (subset_convexHull ℝ _ hv))).symm.trans
        (hs.2 v hv).2) (convexHull_subset_affineSpan _ hzs)
    exact (congrArg (fun q : V3 => q j.castSucc) (hb hzs)).trans hz0
  · rintro z ⟨hzK, hzR, hzj⟩
    obtain ⟨s, hs, hzs, hmin, _⟩ := K.gSk hK ⟨z, hzK⟩
    have n8 (B : SimplicialComplex ℝ E) (hBK : B ≤ K) (hzB : z ∈ B.space) : s ∈ B.faces := by
      obtain ⟨t, ht, hzt⟩ := SimplicialComplex.mem_space_iff.mp hzB
      exact B.down_closed ht (hmin t (hBK ht) hzt) (K.nonempty_of_mem_faces hs)
    have hzU : z ∈ U.space := (hU z hzK).mpr ⟨hzR, by fin_cases j <;> simp_all⟩
    have hsU := n8 U hUK hzU
    obtain ⟨b, hb⟩ := hc s hs
    have c15 := abjw
      ((convex_convexHull ℝ (s : Set E)).affine_image b) (by
        rintro q ⟨w, hw, rfl⟩
        change b w 0 = 0 ∨ b w 1 = 0
        rw [← hb hw]
        exact ((hU w (K.convexHull_subset_space hs hw)).mp (U.convexHull_subset_space hsU hw)).2)
    have hone : (∀ w ∈ convexHull ℝ (s : Set E), c w 0 = 0) ∨
        ∀ w ∈ convexHull ℝ (s : Set E), c w 1 = 0 := by
      rcases c15 with h | h
      · exact Or.inl (fun w hw => (congrArg (fun q : V3 => q 0) (hb hw)).trans (h _ ⟨w, hw, rfl⟩))
      · exact Or.inr (fun w hw => (congrArg (fun q : V3 => q 1) (hb hw)).trans (h _ ⟨w, hw, rfl⟩))
    have gS1 (abZ : c z j.rev.castSucc = 0) : s ∈ A.faces := by
      apply n8 A hAK
      apply (hA z hzK).mpr
      fin_cases j <;> simp_all
    refine SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨hs, ?_⟩, hzs⟩
    intro v hv
    have hvh := subset_convexHull ℝ (s : Set E) hv
    have hvK := K.convexHull_subset_space hs hvh
    refine ⟨((hU v hvK).mp (U.convexHull_subset_space hsU hvh)).1, ?_⟩
    rcases hone with h0 | h1
    · fin_cases j
      · exact h0 v hvh
      · exact ((hA v hvK).mp (A.convexHull_subset_space (gS1 (h0 z hzs)) hvh)).2.2
    · fin_cases j
      · exact ((hA v hvK).mp (A.convexHull_subset_space (gS1 (h1 z hzs)) hvh)).2.1
      · exact h1 v hvh
theorem anD.f9m
    {X ι : Type*} [Qb X]
    {e : ι → Qg X V3} {f : (Fin 2 → ℝ) → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : anD old i)
    (p : D.sample → ℝ × V3) (hp : p ∈ D.axis.vertices) :
    ∃ (x y : Fin 2 → ℝ) (C : aU6 e f R x y),
      MapsTo (fun z ↦ (D.inverse z : X)) (D.complex.jZ p).space C.chart.source ∧
      (D.complex.jZ p).n9 (fun z ↦ C.chart (D.inverse z)) ∧
      (∀ z ∈ (D.complex.jZ p).space,
        z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
          C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0) ∧
      ∀ j : Fin 2,
        ((D.complex.jZ p).ayT
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0}).space =
        (D.complex.jZ p).space ∩
          {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) j.castSucc = 0} := by
  classical
  obtain ⟨q, hmap, n8⟩ := D.dJc p hp
  obtain ⟨x, y, C, _, hB, hBC⟩ := D.iTe q
  let K := D.complex.jZ p
  have hKD : K ≤ D.complex := fun _ hs => hs.1
  have hKs := SimplicialComplex.zV hKD
  have hKC : MapsTo (fun z ↦ (D.inverse z : X)) K.space C.chart.source :=
    fun _ hz => hBC (hmap hz)
  have e0H : K.n9 (fun z ↦ C.chart (D.inverse z)) := by
    simpa only [hB] using n8
  have eDp := D.complex.c4R D.dZr K D.q9y hKD
  have iDS := D.complex.c4R D.axis K D.aKw hKD
  have kL : ∀ s ∈ K.faces,
      (∀ v ∈ s, v ∈ (D.dZr ⊓ K).vertices) → s ∈ (D.dZr ⊓ K).faces := by
    intro s hs hv
    exact ⟨D.q9z s (hKD hs) (fun v hvs => (hv v hvs).1), hs⟩
  have mJ (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ f '' old.pieces i := by
    rw [D.cw2]
    constructor
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      exact (D.bgq _ (D.inverse z).property _
        ((D.aTX z (hKs hz)).trans haz.symm)).symm
    · rintro ⟨a, ha, haz⟩
      refine ⟨a, ha, ?_⟩
      change D.graph (f a) = z
      rw [haz, D.aTX z (hKs hz)]
  have hCA (z : D.sample → ℝ × V3) (hz : z ∈ K.space) :
      z ∈ D.axis.space ↔ (D.inverse z : X) ∈ R ∧
        C.chart (D.inverse z) 0 = 0 ∧ C.chart (D.inverse z) 1 = 0 := by
    rw [mJ z hz]
    simpa only [hB] using D.dJb q (D.inverse z) (hmap hz)
  refine ⟨x, y, C, hKC, e0H, hCA, fun j => ?_⟩
  apply q58 K (D.dZr ⊓ K) (D.axis ⊓ K)
    (SimplicialComplex.bnr D.aJU p)
    inf_le_right inf_le_right kL e0H {z | (D.inverse z : X) ∈ R}
  · intro z hz
    rw [eDp, mem_inter_iff, and_iff_left hz, D.q9n z (hKs hz)]
    exact C.q9o _ (hKC hz)
  · intro z hz
    rw [iDS, mem_inter_iff, and_iff_left hz]
    exact hCA z hz
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace Geometry.SimplicialComplex
private theorem iVe {n : ℕ} (i : Fin (n + 3)) :
    (finRotate (n + 3) i).val = i.val + 1 ∨
      (i.val = n + 2 ∧ (finRotate (n + 3) i).val = 0) := by
  rw [coe_finRotate]
  split_ifs with h
  · right
    subst i
    exact ⟨rfl, rfl⟩
  · exact Or.inl rfl
private theorem q9G {n : ℕ} (i : Fin (n + 3)) :
    i ≠ finRotate (n + 3) i := by
  intro h
  have hv := congrArg Fin.val h
  have := iVe i
  omega
private theorem q9H
    {E : Type*} [DecidableEq E] {n : ℕ} (p : Fin (n + 3) → E)
    (hinj : Function.Injective p) {i j : Fin (n + 3)}
    (h : ({p i, p (finRotate (n + 3) i)} : Finset E) ⊆
      {p j, p (finRotate (n + 3) j)}) : i = j := by
  have h0 := h (Finset.mem_insert_self _ _)
  have h1 := h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at h0 h1
  rcases h0 with h0 | h0
  · exact h0
  rcases h1 with h1 | h1
  · have h0v := congrArg Fin.val h0
    have h1v := congrArg Fin.val h1
    have := iVe i
    have := iVe j
    omega
  · exact False.elim ((q9G i) (h0.trans h1.symm))
theorem iMF
    {E : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 3) → E) (hinj : Function.Injective p)
    (am4 : range p = A.vertices)
    (q7 : ∀ s : Finset E, s ∈ A.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    (∀ i, (K.m6 {p i}).space ∩
        (K.m6 {p (finRotate (n + 3) i)}).space =
      (K.m6 {p i, p (finRotate (n + 3) i)}).space) ∧
    (∀ i, (K.m6 {p i, p (finRotate (n + 3) i)}).space ⊆
        ((K.m6 {p i}).link (p i)).space ∧
      (K.m6 {p i, p (finRotate (n + 3) i)}).space ⊆
        ((K.m6 {p (finRotate (n + 3) i)}).link
          (p (finRotate (n + 3) i))).space) ∧
    (∀ i j, i ≠ j → j ≠ finRotate (n + 3) i → i ≠ finRotate (n + 3) j →
      Disjoint (K.m6 {p i}).space
        (K.m6 {p j}).space) ∧
    (∀ i j, i ≠ j →
      Disjoint (K.m6 {p i, p (finRotate (n + 3) i)}).space
        (K.m6 {p j, p (finRotate (n + 3) j)}).space) ∧
    (⋃ i, (K.m6 {p i}).space) =
      (K.ai9 A).space := by
  have hv (i) : p i ∈ A.vertices := am4 ▸ mem_range_self i
  have hstrict (a b : E) (hne : a ≠ b) : ({a} : Finset E) ⊂ {a, b} := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by simp, ?_⟩
    intro heq
    have hb : b ∈ ({a} : Finset E) := by rw [heq]; simp
    exact hne (Finset.mem_singleton.mp hb).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [K.bYL, Finset.singleton_union]
  · intro i
    have hne := hinj.ne (q9G i)
    constructor
    · simpa only [Finset.centroid_singleton, id_eq] using
        zV (K.eg9
          (hAK (hv i)) (hstrict _ _ hne))
    · simpa only [Finset.pair_comm (p (finRotate (n + 3) i)) (p i),
        Finset.centroid_singleton, id_eq] using
        zV (K.eg9
          (hAK (hv (finRotate (n + 3) i))) (hstrict _ _ hne.symm))
  · intro i j hij hji hij'
    have hnot : {p i, p j} ∉ K.faces := by
      intro hs
      have hsA := kL _ hs (by
        intro v hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl <;> exact hv _)
      obtain ⟨k, hk⟩ := ((q7 _).mp hsA).2
      have hi := hk (Finset.mem_insert_self _ _)
      have hj := hk (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      simp only [Finset.mem_insert, Finset.mem_singleton, hinj.eq_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact hij rfl
      · exact hji rfl
      · exact hij' rfl
      · exact hij rfl
    rw [disjoint_iff_inter_eq_empty, K.bYL,
      Finset.singleton_union]
    exact K.bh1
      (Finset.insert_nonempty _ _) hnot
  · intro i j hij
    have hnot : ({p i, p (finRotate (n + 3) i)} ∪
        {p j, p (finRotate (n + 3) j)} : Finset E) ∉ K.faces := by
      intro hs
      have hsA := kL _ hs (by
        intro v hv'
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with (rfl | rfl) | (rfl | rfl) <;> exact hv _)
      obtain ⟨k, hk⟩ := ((q7 _).mp hsA).2
      have hik := q9H p hinj (Finset.Subset.trans
        Finset.subset_union_left hk)
      have hjk := q9H p hinj (Finset.Subset.trans
        Finset.subset_union_right hk)
      exact hij (hik.trans hjk.symm)
    rw [disjoint_iff_inter_eq_empty, K.bYL]
    exact K.bh1
      (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))) hnot
  · rw [K.cVy, ← am4]
    ext x
    constructor
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨p i, mem_range_self i, hxi⟩
    · intro hx
      obtain ⟨v, ⟨i, rfl⟩, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨i, hxi⟩
theorem gQ2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K A : SimplicialComplex ℝ E) [Fintype K.faces] (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ A.vertices) → s ∈ A.faces)
    {n : ℕ} (p : Fin (n + 3) → E) (hinj : Function.Injective p)
    (am4 : range p = A.vertices)
    (q7 : ∀ s : Finset E, s ∈ A.faces ↔ s.Nonempty ∧
      ∃ j : Fin (n + 3), s ⊆ {p j, p (finRotate (n + 3) j)}) :
    let B := fun i ↦ (K.m6 {p i}).space
    let J := fun i : Fin (n + 2) ↦
      (K.m6 {p i.castSucc, p i.succ}).space
    let bJ5 := (K.m6 {p (Fin.last (n + 2)), p 0}).space
    (∀ i, B i.castSucc ∩ B i.succ = J i) ∧
    B 0 ∩ B (Fin.last (n + 2)) = bJ5 ∧
    (∀ i, J i ⊆ ((K.m6 {p i.castSucc}).link (p i.castSucc)).space ∧
      J i ⊆ ((K.m6 {p i.succ}).link (p i.succ)).space) ∧
    (bJ5 ⊆ ((K.m6 {p (Fin.last (n + 2))}).link
      (p (Fin.last (n + 2)))).space ∧
      bJ5 ⊆ ((K.m6 {p 0}).link (p 0)).space) ∧
    (∀ i j, i.val + 1 < j.val → ¬ (i = 0 ∧ j = Fin.last (n + 2)) →
      Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧
    (∀ i, Disjoint (J i) bJ5) ∧
    (⋃ i, B i) = (K.ai9 A).space := by
  obtain ⟨kS, ace, acH, eiD, hcover⟩ :=
    K.iMF A hAK kL p hinj am4 q7
  have hsucc (i : Fin (n + 2)) : finRotate (n + 3) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last]
    · rfl
    · intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
  have lZ : finRotate (n + 3) (Fin.last (n + 2)) = 0 := finRotate_last
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hcover⟩
  · intro i
    simpa only [hsucc] using kS i.castSucc
  · simpa only [lZ, inter_comm] using kS (Fin.last (n + 2))
  · intro i
    simpa only [hsucc] using ace i.castSucc
  · simpa only [lZ] using ace (Fin.last (n + 2))
  · intro i j hij bzc
    apply acH i j
    · intro h
      have := congrArg Fin.val h
      omega
    · intro h
      have hv := congrArg Fin.val h
      have := iVe i
      omega
    · intro h
      have hv := congrArg Fin.val h
      rcases iVe j with hs | ⟨hl, hz⟩
      · omega
      · apply bzc
        exact ⟨Fin.ext (by simpa only [Fin.val_zero] using hv.trans hz), Fin.ext hl⟩
  · intro i j hij
    have hij' : i.castSucc ≠ j.castSucc := by
      intro h
      exact hij (Fin.castSucc_injective _ h)
    simpa only [hsucc] using eiD i.castSucc j.castSucc hij'
  · intro i
    have hne : i.castSucc ≠ Fin.last (n + 2) := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_last] at this
      omega
    simpa only [hsucc, lZ] using eiD i.castSucc (Fin.last (n + 2)) hne
end Geometry.SimplicialComplex
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qg X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem anD.q9M
    (D : anD old i)
    (hf : e5 e f D2) (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) (hself : old.mate i = i) :
    ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
      p.vH ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
      ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
        ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  classical
  have mUk : InjOn D.graph (f '' old.pieces i) := by
    intro x hx y _ hxy
    exact D.bgq x (interior_subset (D.bEi hx)) y hxy
  obtain ⟨n, P, hPi, hP, hPs⟩ := old.mUl
    hf hin cW i hself D.graph D.f9k mUk
  have hconn : IsConnected D.axis.space := by
    rw [D.cw2]
    exact (old.connected i).image (D.graph ∘ f) D.f9k.continuousOn
  exact D.axis.iMH
    (D.aJU.subset D.aKw) hconn P hP hPi (hPs.trans D.cw2.symm)
theorem anM.abj3
    (old : anM e f R)
    (hf : e5 e f D2) (he : j3 e R) (hin : MapsTo f D2 R)
    (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (i : old.Index) (hself : old.mate i = i) (hiQ : Disjoint (old.pieces i) Q2) :
    ∃ D : anD old i, D.core ⊆ interior R ∧
      (∀ y, (D.charts y).source ⊆ interior R) ∧
      ∃ (m : ℕ) (p : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective p ∧
        p.vH ∧ range p = D.axis.vertices ∧ p.boundary ℝ = D.axis.space ∧
        (∀ s : Finset (D.sample → ℝ × V3), s ∈ D.axis.faces ↔ s.Nonempty ∧
          ∃ j : Fin (m + 3), s ⊆ {p j, p (finRotate (m + 3) j)}) ∧
        ∀ s : Finset (D.sample → ℝ × V3), (s ∈ D.axis.faces ∧ s.card = 2) ↔
          ∃ j : Fin (m + 3), s = {p j, p (finRotate (m + 3) j)} := by
  have lU : f '' old.pieces i ⊆ interior R := by
    rintro y ⟨x, hx, rfl⟩
    have hxD := (old.aDw i hx).1
    rw [← self_sdiff_frontier]
    exact ⟨hin hxD, fun h ↦ disjoint_left.mp hiQ hx ((cW x hxD).mp h)⟩
  obtain ⟨D, hD, abp⟩ :=
    old.kjx hf he i isOpen_interior lU
  exact ⟨D, hD, abp, D.q9M hf hin cW hself⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem mVd
    {E X : Type*} [Qe E] [Qi ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (f : E → X) (physical : P2 → X)
    {n : ℕ} (t : Fin (n + 3) → ℝ) (ht : StrictMono t)
    (bb7 : Fin (n + 2) → P2 → E)
    (hPL : ∀ k, fF (bb7 k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)))
    (hD : ∀ k, MapsTo (bb7 k)
      (Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)) U)
    (hvalue : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      f (bb7 k z) = physical z)
    (hunique : ∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
      z.1 ≠ 0 → ∀ w ∈ U, f w = physical z → w = bb7 k z) :
    ∃ phi : P2 → E,
      fF phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) ∧
      (∀ k z, z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ) →
        phi z = bb7 k z) ∧
      MapsTo phi (Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2)))) U ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))),
        f (phi z) = physical z := by
  classical
  let S (k : Fin (n + 2)) := Icc (-1 : ℝ) 1 ×ˢ Icc (t k.castSucc) (t k.succ)
  have hagree (k l : Fin (n + 2)) (z : P2) (hk : z ∈ S k) (hl : z ∈ S l) :
      bb7 k z = bb7 l z := by
    have hc (v : Fin (n + 2)) (hv : z.2 ∈ Icc (t v.castSucc) (t v.succ)) :
        Qo (fun u : ℝ => bb7 v (u, z.2)) (Icc (-1 : ℝ) 1) :=
      (hPL v).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => ⟨hu, hv⟩)
    have heq := kjJ (by norm_num : (0 : ℝ) < 1)
      (hc k hk.2) (hc l hl.2) (fun u hu hne =>
        hunique l (u, z.2) ⟨hu, hl.2⟩ hne (bb7 k (u, z.2))
          (hD k ⟨hu, hk.2⟩) (hvalue k _ ⟨hu, hk.2⟩))
    exact heq hk.1
  let phi : P2 → E := fun z => if hz : z ∈ ⋃ k, S k then
    bb7 (mem_iUnion.mp hz).choose z else 0
  have hval (k : Fin (n + 2)) (z : P2) (hz : z ∈ S k) : phi z = bb7 k z := by
    have hz' : z ∈ ⋃ k, S k := mem_iUnion.mpr ⟨k, hz⟩
    dsimp only [phi]
    rw [dif_pos hz']
    exact hagree _ k z (mem_iUnion.mp hz').choose_spec hz
  have hsource : (⋃ k, S k) = Icc (-1 : ℝ) 1 ×ˢ Icc (t 0) (t (Fin.last (n + 2))) := by
    ext z
    constructor
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact ⟨hk.1, (ht.monotone (Fin.zero_le _)).trans hk.2.1,
        hk.2.2.trans (ht.monotone (Fin.le_last _))⟩
    · intro hz
      obtain ⟨k, hk⟩ := ht.monotone.bpv hz.2
      exact mem_iUnion.mpr ⟨k, hz.1, hk⟩
  have aDI : fF phi (⋃ k, S k) :=
    fF.iUnion (fun k => (hPL k).congr
      (fun z hz => (hval k z hz).symm))
  refine ⟨phi, hsource ▸ aDI, hval, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hD k hk
  · intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hsource.symm.subset hz)
    rw [hval k z hk]
    exact hvalue k z hk
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
theorem kiJ
    {E : Type*} [Qe E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [DecidableEq E] {S : Set E}
    (gamma : sphere (0 : V2) 1 ≃ₜ S) (kN : gamma.f8)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) (hLs : L.space = S) :
    (∀ s ∈ L.faces, s.card ≤ 2) ∧
      ∃ (n : ℕ) (P : Polygon E (n + 3)), Function.Injective P ∧
        P.vH ∧ range P = L.vertices ∧ P.boundary ℝ = L.space ∧
        (∀ s : Finset E, s ∈ L.faces ↔ s.Nonempty ∧
          ∃ j : Fin (n + 3), s ⊆ {P j, P (finRotate (n + 3) j)}) ∧
        ∀ s : Finset E, (s ∈ L.faces ∧ s.card = 2) ↔
          ∃ j : Fin (n + 3), s = {P j, P (finRotate (n + 3) j)} := by
  classical
  have hball : c8 (ℝ × ℝ) (closedBall (0 : V2) 1) (sphere (0 : V2) 1) :=
    (arl (ι := Fin 2)).blH
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  obtain ⟨n, Q, hQi, hQ, hQs⟩ := hball.bIv
  obtain ⟨g, hg, hgv⟩ := kN
  have hgi : InjOn g (sphere (0 : V2) 1) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (gamma.injective (Subtype.ext
      ((hgv ⟨x, hx⟩).trans (hxy.trans (hgv ⟨y, hy⟩).symm))))
  have himage : g '' sphere (0 : V2) 1 = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hgv ⟨x, hx⟩) ▸ (gamma ⟨x, hx⟩).property
    · intro hy
      let x := gamma.symm ⟨y, hy⟩
      exact ⟨x, x.property, (hgv x).symm.trans
        (congrArg Subtype.val (gamma.apply_symm_apply ⟨y, hy⟩))⟩
  obtain ⟨m, P, hPi, hP, hPs⟩ := Q.brO
    hQ hQi hg hQs.subset (hgi.mono hQs.subset)
  have hPL : P.boundary ℝ = L.space := by rw [hPs, hQs, himage, hLs]
  have hconn : IsConnected L.space := by
    rw [hLs, ← himage]
    exact (isConnected_sphere (by simp) (0 : V2) zero_le_one).image g hg.continuousOn
  exact ⟨fun s hs => L.mST P hPL.symm.subset hs,
    L.iMH hL hconn P hP hPi hPL⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qg X V3} {f : V2 → X} {R : Set X}
theorem anM.q23
    (old : anM e f R)
    (hzero : aQS f D2 Q2 = 0) :
    Disjoint (aac f D2) Q2 := by
  have : Finite old.Index := old.finiteIndex
  have hempty : {i | (old.pieces i ∩ Q2).Nonempty} = ∅ := by
    apply (Set.ncard_eq_zero (Set.toFinite _)).mp
    rwa [← old.fvk.1]
  apply disjoint_left.mpr
  intro x hx hq
  obtain ⟨i, hi⟩ := mem_iUnion.mp (old.cover.symm ▸ hx)
  exact Set.notMem_empty i (hempty ▸ (show (old.pieces i ∩ Q2).Nonempty from ⟨x, hi, hq⟩))
theorem anM.q24 [T2Space X]
    (old : anM e f R) (hf : Qo f D2)
    (hzero : aQS f D2 Q2 = 0) :
    IsEmbedding (fun x : Q2 ↦ f x) := by
  have hd := old.q23 hzero
  apply ((hf.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  by_contra hne
  exact disjoint_left.mp hd
    ⟨sphere_subset_closedBall x.property, y, sphere_subset_closedBall y.property,
      hxy, fun h ↦ hne (Subtype.ext h)⟩ x.property
theorem anM.aa7m
    [T2Space X] {F : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (rim : C(Q2, F)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ J)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2) :
    ∃ (g : V2 → X) (aWJ : C(Q2, F)) (e2A : Path base (aWJ ajf)),
      e5 e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (aWJ x : X)) ∧
      (∀ x ∈ D2, g x ∈ F ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      e2A.auX (acZ.map aWJ.continuous) ∉ J ∧
      aQS g D2 Q2 = 0 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 ∧
      Nonempty (anM e g R) ∧ IsEmbedding (fun x : Q2 ↦ g x) := by
  generalize hn : aQS f D2 Q2 = n
  induction n using Nat.strong_induction_on generalizing f rim with
  | h n ih =>
    by_cases hzero : aQS f D2 Q2 = 0
    · have hfF (x : V2) (hx : x ∈ D2) : f x ∈ F ↔ x ∈ Q2 := by
        constructor
        · exact fun h ↦ (cW x hx).mp (hF h)
        · intro hq
          rw [fq ⟨x, hq⟩]
          exact (rim ⟨x, hq⟩).property
      exact ⟨f, rim, aFh, hf, hin, fq, hfF, cW, abY,
        hzero, le_rfl, ⟨old⟩, old.q24 hf.continuousOn hzero⟩
    · obtain ⟨g, aWJ, path', hg, hgR, hgr, hgF, blU, cpx, clG, agL, ⟨model⟩⟩ :=
        old.aa7n hf he hF aRc rim fq aFh abY
          hin cW (Nat.pos_of_ne_zero hzero)
      obtain ⟨g', aa7o, aa7p, hg', iR0, mSd, hg'F, iR1, mSe, hzero',
        h5t, iR2, hemb⟩ := ih (aQS g D2 Q2)
          (hn ▸ clG) model hg aWJ hgr path' cpx hgR blU rfl
      exact ⟨g', aa7o, aa7p, hg', iR0, mSd, hg'F, iR1, mSe, hzero',
        h5t.trans agL, iR2, hemb⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qg M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem bny.aa1D
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qg s.Carrier V3)
    (J C₀ B : SimplicialComplex ℝ V3) (q : V3 → V2) (ε : ℝ)
    (H : aCl J.space C₀.space ε)
    (history : gTE data.initial.map (w.right.trans Q) c J C₀ B q ε H)
    (hJQ : J.space ⊆ Q.target)
    (akn : ∀ k, (s.charts k).symm.trans Q ∈ jz V3)
    (hQzero : Q (step.projection (step.inclusion (data.initial.map a))) = 0)
    (adH : ∀ y ∈ Q.source,
      y ∈ (step.projection ∘ step.inclusion) '' (data.initial.map '' D ∩ w.left.source) ↔
        0 ≤ (c (Q y)).1.1 ∧ (c (Q y)).2 = 0)
    (hbad : ∀ y ∈ Q.source,
      y ∈ (fun z : V2 × V2 ↦
        step.projection (step.inclusion (data.initial.map z.1))) '' data.exceptional →
      y = step.projection (step.inclusion (data.initial.map a)))
    (p : V3) (hpB : p ∈ B.space) (hpJ : p ∈ interior J.space)
    (hpR : 0 < (c p).1.1) (hpzero : (c p).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qg V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ B.space ↔ (T x).2 = 0 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ci7.subset history.eCK
  have hHK : K.n9 (H.map 1) :=
    fun face n8 => history.fuP face (history.eCK n8)
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  let region : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap)
  have u7 (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) :
      history.parameter x ∈ interior (history.parameter '' K.space) := by
    have hn : history.parameter x ∉ sphere (0 : V2) 1 :=
      fun h => hxR.ne' ((history.fuO x hx).mpr h)
    have hball : history.parameter x ∈ ball (0 : V2) 1 :=
      mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.f8i hx))
        (fun heq => hn (mem_sphere.mpr heq)))
    exact (mPA data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.fuM
      history.f8i history.fuN history.f8j x hx hxJ).2 hball
  have bt7 (x : V3) (hx : x ∈ K.space) (hxJ : x ∈ interior J.space)
      (hxR : 0 < region x) (hx0 : ell x = 0) :
      x ∈ closure (K.space ∩ {y | 0 < ell y}) :=
    (data.q0u step a w c Q J K hJQ akn hQzero
      history.fuM adH hbad x hx hxJ hxR hx0).1
  have hcases := q02 J K B hK history.parameter
    history.bYV history.c49 ell region u7 H hHK
    (history.khk 1) history.ehi history.f8k bt7
    p hpB hpJ hpR hpzero
  rcases hcases with ⟨v, hvK, _hv0, rfl⟩ | ⟨edge, heK, he2, as4, ca4, hp⟩ | hfree
  · have hvB : H.map 1 v ∈ B.vertices := by
      have hBi : B = hHK.afc (H.map 1).injective.injOn := by
        ext1
        exact history.f8k.trans (hHK.aq0 _).symm
      rw [hBi, hHK.aTS]
      exact mem_image_of_mem (H.map 1) hvK
    exact data.aa1W step a w c Q J C₀ B q ε H history
      hJQ akn hQzero adH hbad (H.map 1 v) hvB hpJ hpR hpzero O hO hpO
  · obtain ⟨T, hpT, hTs, aGz, aw1, hTK, ju⟩ :=
      data.aa1L step a w c Q J C₀ B q ε H history
        hJQ akn hQzero adH hbad edge heK he2 as4 ca4 p hp hpJ hpR O hO hpO
    obtain ⟨T', hT's, f8u, f8v, f8w, f8x⟩ :=
      fuT B.space (fun x => (c x).2) T aw1 hTK ju
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, f8u p aGz,
      f8v, f8w, f8x⟩
  · obtain ⟨T, hpT, hTs, aGz, aw1, _hTinv, hTK, ju⟩ := hfree O hO hpO
    obtain ⟨T', hT's, f8u, f8v, f8w, f8x⟩ :=
      fuT B.space ell T aw1 hTK (fun x hx => (ju x hx).symm)
    exact ⟨T', hT's.symm ▸ hpT, hT's.subset.trans hTs, f8u p aGz,
      f8v, f8w, f8x⟩
end Geometry.aaU
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qg M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem bny.aa06
    {s t : Stage e S f r C} {step : Step s t} {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (he : PoincareMT.aY.j3 e R) (hF : wS ⊆ frontier R)
    (hopen : IsOpen ((Subtype.val : frontier R → M) ⁻¹' wS)) :
    ∀ a b : D, a ≠ b → (a : V2) ∉ Rim →
      step.projection (step.inclusion (data.initial.map a)) =
        step.projection (step.inclusion (data.initial.map b)) →
      ∀ U : Set s.Carrier, IsOpen U →
        step.projection (step.inclusion (data.initial.map a)) ∈ U →
        ∀ ε : ℝ, 0 < ε →
        ∃ (w : a3z (step.projection ∘ step.inclusion))
          (c : V3 ≃L[ℝ] C3) (Q : Qg s.Carrier V3)
          (J K K₀ : SimplicialComplex ℝ V3)
          (H : aCl J.space K₀.space ε)
          (G : I → t.Carrier ≃ₜ t.Carrier)
          (new : aSq t R wS base aEH) (ρ : ℝ),
          data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
          step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
          Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
          Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
          (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
          J.faces.Finite ∧ K.faces.Finite ∧ J.space ⊆ Q.target ∧
          (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧
          closedBall (0 : V3) ρ ⊆ interior J.space ∧
          K.space = (w.right.trans Q) ''
            (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
          K₀.space = K.space \ ball (0 : V3) ρ ∧
          Ql ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ∧
          (w.right.trans Q).symm '' closedBall (0 : V3) ρ ⊆
            (w.right.trans Q).symm '' interior J.space ∧
          Ql ((w.right.trans Q).symm '' closedBall (0 : V3) ρ ∪
            G 1 '' ((w.right.trans Q).symm '' closedBall (0 : V3) ρ)) ∧
          (w.right.trans Q).symm '' closedBall (0 : V3) ρ ∪
            G 1 '' ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ⊆
              (w.right.trans Q).symm '' interior J.space ∧
          step.projection (step.inclusion (data.initial.map a)) ∈
            (step.projection ∘ step.inclusion) ''
              ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) ∧
          (∀ u, EqOn (G u) id (data.initial.map '' D \
            (w.right.trans Q).symm '' closedBall (0 : V3) ρ)) ∧
          Qk (fun z : I × t.Carrier ↦ G z.1 z.2) ∧
          Qk (fun z : I × t.Carrier ↦ (G z.1).symm z.2) ∧
          (∀ x, G 0 x = x) ∧
          (∀ u, EqOn (G u)
            ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
              (w.right.trans Q).source) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
          (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' K₀.space)) ∧
          (∀ u, EqOn (G u) id w.left.source) ∧
          (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
          (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
          (∀ u k l, (t.charts k).symm.trans
            ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
          (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
          HEq new.aFh data.initial.aFh ∧
          (∀ x : Rim, new.map x = data.initial.map x) ∧
          (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
            H.map 1 '' K.space ∧
          (∀ y ∈ Q.source,
            y ∈ (step.projection ∘ step.inclusion) '' (new.map '' D ∩ w.left.source) ↔
              (c (Q y)).2 = 0) ∧
          (∀ z ∈ H.map 1 '' K.space, z ∈ interior J.space → (c z).2 = 0 →
            ∀ W : Set s.Carrier, IsOpen W → Q.symm z ∈ W →
              ∃ T : Qg s.Carrier V3,
                Q.symm z ∈ T.source ∧ T (Q.symm z) = 0 ∧
                T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                (step.projection ∘ step.inclusion) ⁻¹' T.source =
                  (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                    (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                (∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (T y)).2 = 0) ∧
                ∀ y ∈ T.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.right.source) ↔ (c (T y)).1.1 = 0) ∧
          ∃ (Z : SimplicialComplex ℝ (V2 × V2)) (E : SimplicialComplex ℝ V2)
            (first : Z.space ≃ₜ E.space),
            Z.faces.Finite ∧ E.faces.Finite ∧
            Z.space = {z | z.1 ∈ D ∧ z.2 ∈ D ∧
              step.projection (step.inclusion (new.map z.1)) =
                step.projection (step.inclusion (new.map z.2)) ∧ z.1 ≠ z.2} ∧
            E.space = {x | x ∈ D ∧ ∃ y ∈ D, x ≠ y ∧
              step.projection (step.inclusion (new.map x)) =
                step.projection (step.inclusion (new.map y))} ∧
            first.f8 ∧ first.symm.f8 ∧
            ∀ z : Z.space, (first z : V2) = z.val.1 := by
  classical
  intro a b hab aRV hpair U hU haU ε hε
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, _hbranches, hJ, hJQ, bQY,
    hρ, _hball, hclosed, hPs, a55, hK, hKs, _hR₀, _hR₀J, _hKR, hqK, hqi, _hK₀K,
    aw5, u7, _hwhole, _hL, _hLs, _hδ, _hmargin, _holdcharts,
    bt7, cpz⟩ :=
    data.aa07 he hF hopen
      a b hab aRV hpair U hU haU
  obtain ⟨H, hHK, _hsigns, _hzeroVertices, q7, _hposition,
    brX, aFk, _hKamb, _hKambs, _hKN, _hKnews, _hK₀N, _hqnew, _hqin,
    _hincidence, _hnewlinks, G, new, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bpx, bEa, anu, b3n,
    lW, iQD, mOJ, eCG, hleft, mOK, aa08, relation⟩ :=
    cpz ε hε
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  obtain ⟨A, _hA, hAs, hcases⟩ := mOL
    J K K₀ hK aw5 q hqK hqi u7 ell H hHK
      (fun face hf hz ↦ (q7 face hf).mp hz)
      (fun z hz hzJ hz0 ↦ (bt7 z hz hzJ hz0).1)
  let H₀ : aCl J.space K₀.space ε :=
    { H with a4Q := fun u x hx ↦ H.a4Q u x (aw5.subset hx) }
  have hH₀ (u : I) : H₀.map u = H.map u := rfl
  have cbP : K.space = (w.right.trans Q) ''
      (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space := hKs.trans hPs
  have ad6 : K₀.space = K.space \ ball (0 : V3) ρ := by
    rw [aw5, a55, hKs]
  have hJT : J.space ⊆ (w.right.trans Q).target := by
    intro z hz
    exact ⟨hJQ hz, w.bG6.symm ▸ hQw (Q.map_target (hJQ hz))⟩
  have auI : ∀ u, EqOn (G u) id ((w.right.trans Q).symm '' K₀.space) := by
    simpa only [aw5] using dgq
  obtain ⟨hcompact, in4, q0t, aa09⟩ :=
    iQE
    (w.right.trans Q) (data.initial.map '' D) J.space K.space K₀.space ρ
    hclosed hJT cbP ad6 H₀ G oA anQ auI
  have hsupport : (w.right.trans Q).symm '' closedBall (0 : V3) ρ ⊆
      (w.right.trans Q).symm '' interior J.space :=
    subset_union_left.trans q0t
  have hbT : data.initial.map b ∈ (w.right.trans Q).source := by
    refine ⟨hb, ?_⟩
    change w.right (data.initial.map b) ∈ Q.source
    rw [congrFun w.arF]
    change step.projection (step.inclusion (data.initial.map b)) ∈ Q.source
    exact hpair ▸ haQ
  have hTb : (w.right.trans Q) (data.initial.map b) = 0 := by
    change Q (w.right (data.initial.map b)) = 0
    rw [congrFun w.arF]
    change Q (step.projection (step.inclusion (data.initial.map b))) = 0
    rw [← hpair, hQzero]
  have aa1a : data.initial.map b ∈
      (w.right.trans Q).symm '' closedBall (0 : V3) ρ := by
    refine ⟨0, mem_closedBall_self hρ.le, ?_⟩
    rw [← hTb]
    exact (w.right.trans Q).left_inv hbT
  have hcenter : step.projection (step.inclusion (data.initial.map a)) ∈
      (step.projection ∘ step.inclusion) ''
        ((w.right.trans Q).symm '' closedBall (0 : V3) ρ) :=
    ⟨data.initial.map b, aa1a, hpair.symm⟩
  refine ⟨w, c, Q, J, K, K₀, H₀, G, new, ρ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, hJ, hK, hJQ, bQY,
    hρ, hclosed, cbP, ad6, hcompact, hsupport,
    in4, q0t, hcenter, aa09,
    hG, apS, aoQ, ?_, anQ, ?_, bU0, bpx, bEa,
    anu, b3n, lW, iQD, mOJ, ?_, hleft, ?_, relation⟩
  · simpa only [hH₀] using oA
  · simpa only [aw5] using dgq
  · rw [hH₀, hKs]
    exact eCG
  · intro z hz hzJ hz0 W hW hzW
    rw [hH₀] at hz
    rcases hcases z (hAs.symm.subset hz) hzJ hz0 with hv | he | hfree
    · obtain ⟨T, hzT, hTz, hTs, aw1, oL, hTL, hTR⟩ :=
        mOK z hv hzJ hz0 W hW hzW
      obtain ⟨B, hBs, aQp, aXD, ju, fO⟩ :=
        _root_.PoincareMT.aY.dO.mLy s.charts c T aw1
      refine ⟨B, hBs.symm ▸ hzT, aQp _ hTz, hBs.subset.trans hTs, aXD, ?_, ?_, ?_⟩
      · rwa [hBs]
      · intro y hy
        rw [ju]
        exact hTL y (hBs.subset hy)
      · intro y hy
        rw [fO]
        exact hTR y (hBs.subset hy)
    · obtain ⟨edge, u6, he2, as4, brH⟩ := he
      exact aa08 edge u6 he2 as4 z brH hzJ W hW hzW
    · let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
      have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
      obtain ⟨T, hzT, hTs, hTz, aw1, _hTinv, hTK, ju⟩ :=
        hfree O hO ⟨hzJ, hJQ (interior_subset hzJ), hzW⟩
      apply aa1b s.charts
        (step.projection ∘ step.inclusion) w (new.map '' D) Q c J.space A.space
        (interior (s.projection ⁻¹' R)) W (fun y hy ↦ (hQU hy).2) hQw akn hJQ hleft
        ?_ hzJ T hzT hTz hTs aw1 hTK ju
      rw [hAs, hKs]
      exact eCG
end Geometry.aaU
end
