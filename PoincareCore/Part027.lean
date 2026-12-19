/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md.
Copyright 2026 The DifferentialGeometry contributors -/
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Separation.Regular
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Tactic.Linarith
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Multilinear.Basic
import PoincareCore.Part022
import PoincareCore.Part023
import PoincareCore.Part024
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => MDifferentiableAt
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => NormedAddCommGroup
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => ContDiffOn
local notation:max "Ql" => MeasurableSpace
local notation:max "Qm" => NormedSpace
local notation:max "Qn" => IsContinuousRiemannianBundle
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => Continuous
local notation:max "Qq" => IsCompact
local notation:max "Qr" => ContMDiff
local notation:max "Qs" => IsLocalDiffeomorph
local notation:max "Qt" => BorelSpace
local notation:max "Qu" => InnerProductSpace
local notation:max "Qv" => ContMDiffAt
local notation:max "Qw" => CompleteSpace
local notation:max "Qx" => DifferentiableAt
local notation:max "Qy" => HasDerivWithinAt
local notation:max "Qz" => IntervalIntegrable
local notation:max "Ja" => ContDiff
local notation:max "Jb" => PartialDiffeomorph
local notation:max "Jc" => HasCompactSupport
local notation:max "Jd" => ContMDiffWithinAt
local notation:max "Je" => EMetricSpace
local notation:max "Jf" => OpenPartialHomeomorph
local notation:max "Jg" => TendstoUniformlyOn
local notation:max "Jh" => ContinuousAt
local notation:max "Ji" => LocallyCompactSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Filter
open scoped Topology ContDiff
namespace PoincareMT.M30
theorem yLy
    {X Y : Type*} [Qh X] [Qm ℝ X]
    [FiniteDimensional ℝ X] [Qh Y] [Qm ℝ Y]
    [FiniteDimensional ℝ Y]
    {Ω : Set X} (hclosed : IsClosed Ω) (hconvex : Convex ℝ Ω)
    (hne : (interior Ω).Nonempty) (f : ℕ → X → Y) (g : X → Y)
    (hf : ∀ᶠ k : ℕ in atTop, Qk ℝ ∞ (f k) Ω)
    (hbound : ∀ K : Set X, Qq K → K ⊆ Ω → ∀ m : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ m (f k) Ω x‖ ≤ B)
    (hpoint : ∀ x ∈ interior Ω,
      Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    ∃ F : X → Y, Qk ℝ ∞ F Ω ∧ EqOn F g (interior Ω) ∧
      ∀ m K, Qq K → K ⊆ Ω → Jg
        (fun k => iteratedFDerivWithin ℝ m (f k) Ω)
        (iteratedFDerivWithin ℝ m F Ω) atTop K := by
  classical
  have hzero (a : ℕ → ℕ) (H : X → Y)
      (qO : ∀ K, Qq K → K ⊆ Ω → Jg
        (fun k => iteratedFDerivWithin ℝ 0 (f (a k)) Ω)
        (iteratedFDerivWithin ℝ 0 H Ω) atTop K) :
      ∀ x ∈ Ω, Tendsto (fun k => f (a k) x) atTop (𝓝 (H x)) := by
    intro x hx
    have hz : Jg (fun k => f (a k)) H atTop {x} := by
      simpa only [Function.comp_def, iteratedFDerivWithin_zero_apply] using
        (ContinuousMultilinearMap.uniformContinuous_eval_const
          (0 : Fin 0 → X)).comp_tendstoUniformlyOn
          (qO {x} isCompact_singleton (singleton_subset_iff.mpr hx))
    exact hz.tendsto_at (mem_singleton x)
  have dEZ (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) (H : X → Y)
      (qO : ∀ K, Qq K → K ⊆ Ω → Jg
        (fun k => iteratedFDerivWithin ℝ 0 (f (a k)) Ω)
        (iteratedFDerivWithin ℝ 0 H Ω) atTop K) :
      EqOn H g (interior Ω) := by
    intro x hx
    exact tendsto_nhds_unique (hzero a H qO x (interior_subset hx))
      ((hpoint x hx).comp ha)
  obtain ⟨σ, hσ, F, hF, j0S⟩ :=
    p8g
      hclosed hconvex hne f hf hbound
  have hFg : EqOn F g (interior Ω) :=
    dEZ σ hσ.tendsto_atTop F (fun K hK hKΩ => j0S 0 K hK hKΩ)
  have hclosure : closure (interior Ω) = Ω :=
    (hconvex.closure_interior_eq_closure_of_nonempty_interior hne).trans hclosed.closure_eq
  refine ⟨F, hF, hFg, ?_⟩
  intro m K hK hKΩ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra yNn
  obtain ⟨ns, hns, hbad⟩ :=
    Filter.exists_seq_forall_of_frequently (Filter.not_eventually.mp yNn)
  obtain ⟨τ, hτ, G, hG, p8h⟩ :=
    p8g
      hclosed hconvex hne (fun k => f (ns k)) (hns.eventually hf) (by
        intro C hC hCΩ j
        obtain ⟨B, hB, ae3⟩ := hbound C hC hCΩ j
        exact ⟨B, hB, hns.eventually ae3⟩)
  have hGg : EqOn G g (interior Ω) :=
    dEZ (fun k => ns (τ k)) (hns.comp hτ.tendsto_atTop) G
      (fun C hC hCΩ => p8h 0 C hC hCΩ)
  have hGF : EqOn G F Ω :=
    (hGg.trans hFg.symm).of_subset_closure hG.continuousOn hF.continuousOn
      interior_subset hclosure.symm.subset
  have hconv := (p8h m K hK hKΩ).congr_right
    ((hGF.iteratedFDerivWithin (𝕜 := ℝ) m).mono hKΩ)
  obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv ε hε).exists
  exact hbad (τ j) hj
end PoincareMT.M30
end
section
set_option backward.isDefEq.respectTransparency false
open Set Manifold
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.M30
theorem yRW
    {n : ℕ} {S : Type u} {Q : Type v}
    [Qc S] [Qc Q]
    [Qd (Qa ℝ (Fin n)) S]
    [Qd (Qa ℝ (Fin (n + 1))) Q]
    [Qe (𝓡 n) ∞ S] [Qe (𝓡 (n + 1)) ∞ Q]
    {j : S → Q} {X : (x : Q) → Qb (𝓡 (n + 1)) x}
    {dQ : ℝ → Q → Q}
    (hj : Qr (𝓡 n) (𝓡 (n + 1)) ∞ j)
    (iDG : ∀ q, Function.Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) j q))
    (hs : Qr (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (Function.uncurry dQ))
    (aak : ∀ x, IsMIntegralCurve (I := 𝓡 (n + 1)) (fun t => dQ t x) X)
    (h0 : ∀ x, dQ 0 x = x)
    (hadd : ∀ s t x, dQ (s + t) x = dQ s (dQ t x))
    (adx : ∀ q, ¬ ∃ w : Qb (𝓡 n) q,
      mfderiv (𝓡 n) (𝓡 (n + 1)) j q w = X (j q)) :
    letI := RiemannianMetric.aAN (n := n) (M := S)
    letI := RiemannianMetric.aKB (n := n) (M := S)
    Qs (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (fun z : S × ℝ => dQ z.2 (j z.1)) := by
  let : Qd (Qa ℝ (Fin n) × ℝ) (S × ℝ) :=
    prodChartedSpace (Qa ℝ (Fin n)) S ℝ ℝ
  let := RiemannianMetric.aAN (n := n) (M := S)
  let := RiemannianMetric.aKB (n := n) (M := S)
  let Gamma : S × ℝ → Q := fun z => dQ z.2 (j z.1)
  have aaV (t : ℝ) : Qr (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (dQ t) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have ahj : Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ Gamma :=
    hs.comp (contMDiff_snd.prodMk (hj.comp contMDiff_fst))
  have hzero (q : S) (w : Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) (q, (0 : ℝ))) :
      mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma (q, 0) w =
        mfderiv (𝓡 n) (𝓡 (n + 1)) j q w.1 + w.2 • X (j q) := by
    rw [mfderiv_prod_eq_add_apply (ahj.mdifferentiable (by simp) (q, 0))]
    have oC : (fun y : S => Gamma (y, 0)) = j := funext (fun y => h0 (j y))
    rw [oC]
    have ht := (aak (j q) 0).mfderiv
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun t => dQ t (j q)) 0 =
      (1 : ℝ →L[ℝ] ℝ).smulRight (X (dQ 0 (j q))) at ht
    rw [h0] at ht
    change _ + mfderiv 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun t => dQ t (j q)) 0 w.2 = _
    rw [ht]
    rfl
  have dPl (q : S) : Function.Injective
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma (q, (0 : ℝ))) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    rw [hzero] at hw
    have ha : w.2 = 0 := by
      by_contra ha
      apply adx q
      refine ⟨-(w.2)⁻¹ • w.1, ?_⟩
      have hjw : mfderiv (𝓡 n) (𝓡 (n + 1)) j q w.1 = -(w.2 • X (j q)) := by
        simpa only [add_sub_cancel_right, zero_sub] using
          congrArg (fun y => y - w.2 • X (j q)) hw
      rw [map_smul, hjw, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ ha, one_smul]
    have hv : w.1 = 0 := by
      apply iDG q
      simpa only [ha, zero_smul, add_zero, map_zero] using hw
    exact Prod.ext hv ha
  let A (t : ℝ) : Q ≃ₘ⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ Q := {
    toEquiv := {
      toFun := dQ t
      invFun := dQ (-t)
      left_inv := fun x => by
        simpa only [neg_add_cancel, h0] using (hadd (-t) t x).symm
      right_inv := fun x => by
        simpa only [add_neg_cancel, h0] using (hadd t (-t) x).symm }
    contMDiff_toFun := aaV t
    contMDiff_invFun := aaV (-t) }
  let T (t : ℝ) : (S × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), (𝓡 n).prod 𝓘(ℝ, ℝ)⟯
      (S × ℝ) := {
    toEquiv := {
      toFun := fun z => (z.1, z.2 - t)
      invFun := fun z => (z.1, z.2 + t)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
    contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const)
    contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const) }
  have xg (t : ℝ) : Gamma = A t ∘ (Gamma ∘ T t) := by
    funext z
    change dQ z.2 (j z.1) = dQ t (dQ (z.2 - t) (j z.1))
    rw [← hadd, add_comm t (z.2 - t), sub_add_cancel]
  have z8 (z : S × ℝ) : Function.Injective
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma z) := by
    have hTz : T z.2 z = (z.1, (0 : ℝ)) := by
      change (z.1, z.2 - z.2) = (z.1, 0)
      rw [sub_self]
    have hmid : Function.Injective
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma (T z.2 z)) := by
      rw [hTz]
      exact dPl z.1
    have hderiv : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma z =
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (A z.2) (Gamma (T z.2 z))).comp
          ((mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma (T z.2 z)).comp
            (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (T z.2) z)) := by
      conv_lhs => rw [xg z.2]
      rw [mfderiv_comp z ((A z.2).mdifferentiable (by simp) _)
        ((ahj.comp (T z.2).contMDiff).mdifferentiable (by simp) z),
        mfderiv_comp z (ahj.mdifferentiable (by simp) _)
          ((T z.2).mdifferentiable (by simp) z)]
      rfl
    rw [hderiv]
    exact ((A z.2).mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      (hmid.comp ((T z.2).mfderivToContinuousLinearEquiv (by simp) z).injective)
  let e : (S × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ (S × ℝ) := by
    refine { toEquiv := Equiv.refl _
             contMDiff_toFun := ?_
             contMDiff_invFun := ?_ }
    · change Qr ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ (id : S × ℝ → _)
      rw [← modelWithCornersSelf_prod]
      exact Poincare.Manifold.jd1 (M := S × ℝ)
        (RiemannianMetric.alu n)
    · change Qr (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ (id : S × ℝ → _)
      rw [← modelWithCornersSelf_prod]
      exact Poincare.Manifold.jd2 (M := S × ℝ)
        (RiemannianMetric.alu n)
  have hflat : Qr (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ Gamma :=
    ahj.comp e.symm.contMDiff
  apply Poincare.cd8 hflat
  intro z
  have hderiv : mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Gamma z =
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) Gamma (e.symm z)).comp
        (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) e.symm z) :=
    mfderiv_comp z (ahj.mdifferentiable (by simp) _)
      (e.symm.mdifferentiable (by simp) z)
  have hinj : Function.Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Gamma z) := by
    rw [hderiv]
    exact (z8 (e.symm z)).comp
      (e.symm.mfderivToContinuousLinearEquiv (by simp) z).injective
  refine ⟨hinj, ?_⟩
  let : FiniteDimensional ℝ (Qb (𝓡 (n + 1)) z) := by
    unfold TangentSpace
    infer_instance
  let : FiniteDimensional ℝ (Qb (𝓡 (n + 1)) (Gamma z)) := by
    unfold TangentSpace
    infer_instance
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Gamma z).toLinearMap) rfl).mp hinj
end PoincareMT.M30
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Ql M] [Qt M]
  [T2Space M] [T3Space M]
noncomputable def aem (g : RiemannianMetric 3 M)
    (D : aO g) (X : Set M) : ℝ :=
  sSup (Set.range (fun z : {x : M // x ∈ X} => D.aF z.1))
noncomputable def aje (g : RiemannianMetric 3 M)
    (D : aO g) (x : M) : ℝ :=
  sSup (Set.range (fun v :
      {v : Qb (𝓡 3) x // g.inner x v v = 1} =>
    |mvfderiv (𝓡 3) D.aF x v.1|))
noncomputable def adk (g : RiemannianMetric 3 M)
    (X : Set M) (x y : M) : ℝ≥0∞ :=
  sInf {L | ∃ γ : ℝ → M,
    Qg 𝓘(ℝ, ℝ) (𝓡 3) 1 γ (Set.Icc (0 : ℝ) 1) ∧
      γ 0 = x ∧ γ 1 = y ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ X ∧
        L = g.pathELength γ 0 1}
noncomputable def aog (g : RiemannianMetric 3 M)
    (X : Set M) : ℝ≥0∞ :=
  sSup (Set.range (fun p : X × X => adk g X p.1 p.2))
abbrev axX (ε : ℝ) :=
  aZ × {s : ℝ // s ∈ Set.Ioo (-ε⁻¹) ε⁻¹}
structure es0
    (g : RiemannianMetric 3 M) (ε scale : ℝ)
    (coordinate : aZ × ℝ → M) where
  close : acF ε 0 (fun z v w ↦
    scale⁻¹ ^ 2 * oP g coordinate z v w)
structure d9 (g : RiemannianMetric 3 M) where
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  aiJ : epsilon < 1 / 2
  scale : ℝ
  iO : 0 < scale
  center : M
  connection : aO g
  aiy : 0 < connection.aF center
  aye : scale = (connection.aF center) ^ (-1 / 2 : ℝ)
  carrier : Set M
  rO : IsOpen carrier
  coordinate : axX epsilon ≃ₜ carrier
  cO : aZ × ℝ → M
  cO_eq : ∀ z : axX epsilon,
    coordinate z = cO (z.1, (z.2 : ℝ))
  acz :
    Qg ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cO
      (Set.univ ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹)
  dD : M → aZ × ℝ
  aa3 : ∀ x ∈ carrier,
    dD x ∈ Set.univ ×ˢ Set.Ioo (-epsilon⁻¹) epsilon⁻¹
  dD_left : ∀ z : axX epsilon,
    dD (coordinate z) = (z.1, (z.2 : ℝ))
  dD_right : ∀ x hx,
    coordinate ((dD x).1,
      ⟨(dD x).2, (aa3 x hx).2⟩) = ⟨x, hx⟩
  afX :
    Qg (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ dD carrier
  lK : Set M
  amF : lK =
    cO '' (Set.univ ×ˢ ({0} : Set ℝ))
  aay : center ∈ lK
  abQ : lK ⊆ carrier
  aj0 : es0 g epsilon scale cO
def d9.region {g : RiemannianMetric 3 M} (N : d9 g)
    (a b : ℝ) : Set M :=
  {x | x ∈ N.carrier ∧ a < (N.dD x).2 ∧
    (N.dD x).2 < b}
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle ENNReal NNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
  [T3Space M] [T3Space N] [Ql M] [Qt M]
  [SecondCountableTopology M] [Ql N] [Qt N]
theorem joa
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Jf M N)
    (he : Qg (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ z ∈ e.target, ∀ v : Qb (𝓡 n) z,
      g.cV (e.symm z) (mfderiv (𝓡 n) (𝓡 n) e.symm z v) ≤
        C * h.cV z v)
    {s : Set M} (hs : MeasurableSet s) (hse : s ⊆ e.source) :
    g.e6 s ≤ ENNReal.ofReal C ^ n * h.e6 (e '' s) := by
  let μ := (h.e6.restrict e.target).map e.symm
  have hμ : ∀ t : Set M, MeasurableSet t → t ⊆ e.source →
      μ t = h.e6 (e '' t) := by
    intro t ht hte
    have hm : AEMeasurable e.symm (h.e6.restrict e.target) :=
      e.symm.continuousOn.aemeasurable e.open_target.measurableSet
    have hset : e.symm ⁻¹' t ∩ e.target = e '' t := by
      ext y
      constructor
      · intro hy
        exact ⟨e.symm y, hy.1, e.right_inv hy.2⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by simpa only [mem_preimage, e.left_inv (hte hx)], e.map_source (hte hx)⟩
    dsimp only [μ]
    rw [Measure.map_apply_of_aemeasurable hm ht,
      Measure.restrict_apply' e.open_target.measurableSet, hset]
  rw [← hμ s hs hse]
  change g.e6 s ≤ (ENNReal.ofReal C ^ n • μ) s
  apply Poincare.dx2.jod hs
  intro p hp
  obtain ⟨W, hW, hpW, hWt, hdist⟩ :=
    h.jjn g
      (e.open_target.mem_nhds (e.map_source (hse hp)))
      (fun z hz ↦ he.contMDiffAt (e.open_target.mem_nhds hz)) hC hbound
  let U := e.source ∩ e ⁻¹' W
  have hU : IsOpen U := e.continuousOn.isOpen_inter_preimage e.open_source hW
  refine ⟨U, hU, ⟨hse hp, hpW⟩, fun t ht hts ↦ ?_⟩
  have hte : t ⊆ e.source := fun x hx ↦ (hts hx).1.1
  change g.e6 t ≤ ENNReal.ofReal C ^ n * μ t
  rw [hμ t ht hte]
  have him : e.symm '' (e '' t) = t := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [e.left_inv (hte hz)] using hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv (hte hx)⟩
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
    ⟨h.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let K : ℝ≥0 := ⟨C, hC.le⟩
  have hK : (K : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq K
  have zO : LipschitzOnWith K e.symm (e '' t) := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    change g.edist (e.symm (e a)) (e.symm (e b)) ≤
      (K : ℝ≥0∞) * h.edist (e a) (e b)
    rw [hK]
    exact hdist _ (hts ha).1.2 _ (hts hb).1.2
  have hh := Poincare.dx2.eJb zO n
  rw [him] at hh
  change Measure.euclideanHausdorffMeasure n t ≤
    ENNReal.ofReal C ^ n * Measure.euclideanHausdorffMeasure n (e '' t)
  simpa only [hK] using hh
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.b1A
def weight {r : ℕ} (a : Fin r → Fin 3) : ℝ := ∏ i, sign (a i)
@[simp] theorem wgt {r : ℕ} (a : Fin r → Fin 3) :
    weight a * weight a = 1 := by
  simp only [weight, ← Finset.prod_mul_distrib, sign_mul_self, Finset.prod_const_one]
@[simp] theorem wgu {r : ℕ} (a : Fin r → Fin 3) : weight a ^ 2 = 1 := by
  simpa only [pow_two] using wgt a
theorem wgv {r : ℕ} (a : Fin (r + 1) → Fin 3) :
    weight a = sign (a 0) * weight (fun i => a i.succ) := Fin.prod_univ_succ _
theorem wgw {r : ℕ} (a : Fin r → Fin 3) (i : Fin r) (j : Fin 3) :
    weight (Function.update a i j) = sign j * sign (a i) * weight a := by
  classical
  have hf : (fun k => sign (Function.update a i j k)) =
      Function.update (fun k => sign (a k)) i (sign j) := by
    funext k
    by_cases h : k = i <;> simp [h]
  unfold weight
  rw [hf, Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun k => sign (a k)) (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
  calc
    sign j * ∏ x ∈ Finset.univ.erase i, sign (a x) =
        sign j * (sign (a i) * sign (a i)) *
          ∏ x ∈ Finset.univ.erase i, sign (a x) := by rw [sign_mul_self, mul_one]
    _ = _ := by ring
noncomputable def tensor {r : ℕ} (T : n6 → (Fin r → Fin 3) → ℝ) :
    n6 → (Fin r → Fin 3) → ℝ :=
  fun p a => weight a * T (coordinates p) a
theorem wgx (u : ℝ)
    (c : Jf aZ (Qa ℝ (Fin 2)))
    {r : ℕ} (T : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (a : Fin (r + 1) → Fin 3) :
    awk u c (tensor T) p a =
      weight a * awk u c T (coordinates p) a := by
  unfold awk tensor
  rw [peX _ (fun q => T q (fun i => a i.succ)) p (a 0),
    wgv, mul_sub]
  congr 1
  · ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [wgy u c p j (a 0) (a i.succ), wgw]
    ring_nf
    simp only [peY, mul_one, one_mul]
theorem wgz (u : ℝ)
    (c : Jf aZ (Qa ℝ (Fin 2)))
    {r : ℕ} (T : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) :
    akP u c p (tensor T p) =
      akP u c (coordinates p) (T (coordinates p)) := by
  unfold akP tensor
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [peZ u c p]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  change (weight a * weight b * _) * (weight a * _) * (weight b * _) = _
  ring_nf
  simp only [wgu, one_mul]
end PoincareMT.b1A
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a : ℕ → ℝ} {T : ℝ}
namespace zlS
end zlS
theorem zlT
    (g : ℝ → RiemannianMetric n M)
    (hg : RiemannianMetric.ahF g (Iio T))
    (hlocal : ∀ t < T, ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ F : bY n M V, F.metric = g) :
    ∃ F : bY n M (Iio T), F.metric = g := by
  classical
  let time : ℝ → ℝ := fun t ↦ if t < T then t else T - 1
  have htime (t : ℝ) : time t < T := by
    dsimp [time]
    split_ifs with ht
    · exact ht
    · linarith
  choose V hV htV G hG using fun t ↦ hlocal (time t) (htime t)
  let g' : ℝ → RiemannianMetric n M := fun t ↦ (G t).metric t
  have hgg : g' = g := by
    funext t
    exact congrFun (hG t) t
  refine ⟨{
    metric := g'
    connection := fun t ↦ (G t).connection t
    interval := ordConnected_Iio
    nontrivial := ⟨T - 2, by simp, T - 1, by simp, by linarith⟩
    smooth := by simpa only [hgg] using hg
    equation := ?_ }, hgg⟩
  intro t ht x v w
  change t < T at ht
  have hmem : t ∈ V t := by
    simpa only [time, if_pos ht] using htV t
  have hd := ((G t).equation t hmem x v w).hasDerivAt ((hV t).mem_nhds hmem)
  apply HasDerivAt.hasDerivWithinAt
  apply hd.congr_of_eventuallyEq
  exact Eventually.of_forall fun s ↦ by
    change ((G s).metric s).inner x v w = ((G t).metric s).inner x v w
    rw [hG s, hG t]
end PoincareMT.bY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped ContDiff Topology BigOperators
namespace PoincareMT.aaI
variable {E : Type*} [Qh E] [Qu ℝ E]
  [FiniteDimensional ℝ E]
theorem qkl
    (q : ℕ) {a : ℝ} (ha : 0 < a) (b D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E), Qo ℝ ∞ B x →
        ‖B x‖ ≤ b → (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j B x‖ ≤ D ^ j) →
        ∀ j ≤ q, ‖iteratedFDeriv ℝ j (fun y => (B y).inverse) x‖ ≤ C := by
  classical
  choose A hA using fun j : Fin (q + 1) =>
    aF4.hhX (E := E) ha b q
      j.val (by omega)
  let K : ℝ := ∑ j : Fin (q + 1), max (A j) 0
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => le_max_right (A j) 0)
  let C : ℝ := ∑ j : Fin (q + 1), j.val.factorial * K * D ^ j.val
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => by positivity)
  refine ⟨C, hC, ?_⟩
  intro B x hB hnorm hell qO j hj
  have o9 : ∀ l ≤ j,
      ‖iteratedFDeriv ℝ l (ContinuousLinearMap.inverse :
        (E →L[ℝ] E →L[ℝ] ℝ) → ((E →L[ℝ] ℝ) →L[ℝ] E)) (B x)‖ ≤ K := by
    intro l hl
    let i : Fin (q + 1) := ⟨l, by omega⟩
    exact (hA i () (B x) ⟨hnorm, hell⟩).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun i _ => le_max_right (A i) 0) (Finset.mem_univ i)))
  have h := Poincare.Analysis.Calculus.cyN hB
    (aF4.bu6 ha hell).contDiffAt_map_inverse j
    o9 (fun l hl hlj => qO l hl (hlj.trans hj))
  apply h.trans
  exact Finset.single_le_sum (f := fun i : Fin (q + 1) => (i.val.factorial : ℝ) * K * D ^ i.val)
    (fun i _ => by positivity)
    (Finset.mem_univ (⟨j, by omega⟩ : Fin (q + 1)))
theorem zmC
    (q : ℕ) {a : ℝ} (ha : 0 < a) (b D : ℝ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E), Qo ℝ ∞ B x →
        ‖B x‖ ≤ b → (∀ v, a * ‖v‖ ^ 2 ≤ B x v v) →
        (∀ j, 1 ≤ j → j ≤ q → ‖iteratedFDeriv ℝ j B x‖ ≤ D ^ j) →
        ‖iteratedFDeriv ℝ (q + 1) (fun y => (B y).inverse) x‖ ≤
          C * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖) := by
  classical
  choose A hA using fun j : Fin (q + 2) =>
    aF4.hhX (E := E) ha b (q + 1)
      j.val (by omega)
  let K : ℝ := ∑ j : Fin (q + 2), max (A j) 0
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => le_max_right (A j) 0)
  have hD0 : 0 ≤ D := le_trans zero_le_one hD
  let Q : ℝ := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (i.factorial * K * D ^ i)
  have hQ : 0 ≤ Q := Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨Q * D ^ (q + 1), by positivity, ?_⟩
  intro B x hB hnorm hell qO
  have o9 : ∀ j ≤ q + 1,
      ‖iteratedFDeriv ℝ j (ContinuousLinearMap.inverse :
        (E →L[ℝ] E →L[ℝ] ℝ) → ((E →L[ℝ] ℝ) →L[ℝ] E)) (B x)‖ ≤ K := by
    intro j hj
    let k : Fin (q + 2) := ⟨j, by omega⟩
    exact (hA k () (B x) ⟨hnorm, hell⟩).trans ((le_max_left _ _).trans
      (Finset.single_le_sum (fun i _ => le_max_right (A i) 0) (Finset.mem_univ k)))
  have h := zms hB
    (aF4.bu6 ha hell).contDiffAt_map_inverse
    q hK hD o9 qO
  change ‖iteratedFDeriv ℝ (q + 1) (fun y => (B y).inverse) x‖ ≤
    Q * (‖iteratedFDeriv ℝ (q + 1) B x‖ + D ^ (q + 1)) at h
  apply h.trans
  have hp : 1 ≤ D ^ (q + 1) := one_le_pow₀ hD
  have htop := norm_nonneg (iteratedFDeriv ℝ (q + 1) B x)
  calc
    _ ≤ Q * (D ^ (q + 1) * (1 + ‖iteratedFDeriv ℝ (q + 1) B x‖)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hQ
    _ = _ := by ring
end PoincareMT.aaI
end
end
section
open Set Filter Metric
open scoped Topology NNReal
namespace PoincareMT.adN
variable {ι : Type*} {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, Ji (X i)] [∀ i, Nonempty (X i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    {e : ∀ k i, X i → M k} {D : ∀ i j, X i × X j → ℝ}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
include hD he hc jG hopen hconn in
theorem ivw {i j : ι} {x : X i}
    (hx : x ∈ overlap D i j) :
    ∃ U : Set (X i), IsOpen U ∧ x ∈ U ∧ ∃ K : Set (X j), Qq K ∧
      ∀ᶠ k in atTop, ∀ x' ∈ U,
        e k i x' ∈ e k j '' K ∧ Function.invFun (e k j) (e k i x') ∈ K := by
  classical
  obtain ⟨y, hxy⟩ := hx
  obtain ⟨r, hr, hK⟩ := exists_isCompact_closedBall y
  let δ : ℝ := (c j * r / 2) / ((L i : ℝ) + 1)
  have hδ : 0 < δ := div_pos (half_pos (mul_pos (hc j) hr)) (by positivity)
  refine ⟨ball x δ, isOpen_ball, mem_ball_self hδ, closedBall y r, hK, ?_⟩
  have iJ : ∀ᶠ k in atTop, dist (e k i x) (e k j y) < c j * r / 2 := by
    have hlim := hD i j x y
    rw [hxy] at hlim
    exact hlim.eventually (gt_mem_nhds (half_pos (mul_pos (hc j) hr)))
  filter_upwards [iJ] with k hk x' hx'
  have hdist : dist (e k i x') (e k j y) < c j * r := by
    have bpW : ((L i : ℝ) + 1) * dist x' x < c j * r / 2 := by
      have := (lt_div_iff₀ (by positivity : 0 < (L i : ℝ) + 1)).mp hx'
      simpa only [mul_comm] using this
    have htri := dist_triangle (e k i x') (e k i x) (e k j y)
    have j4 := (he k i).dist_le_mul x' x
    nlinarith [dist_nonneg (x := x') (y := x)]
  have himage : e k i x' ∈ e k j '' closedBall y r :=
    image_mono ball_subset_closedBall
      (j4r (hopen k j) hr hK
        (fun z => jG k j z y) (hconn k _ _) (hc j) hdist)
  refine ⟨himage, ?_⟩
  obtain ⟨z, hz, heq⟩ := himage
  rw [← heq, Function.leftInverse_invFun (hopen k j).injective]
  exact hz
include hD he hc jG hopen hconn in
theorem zne {i j : ι} {C : Set (X i)}
    (hC : Qq C) (mnv : C ⊆ overlap D i j) :
    ∃ K : Set (X j), Qq K ∧ ∀ᶠ k in atTop, ∀ x ∈ C,
      e k i x ∈ e k j '' K ∧ Function.invFun (e k j) (e k i x) ∈ K := by
  refine hC.induction_on (p := fun S => ∃ K : Set (X j), Qq K ∧
    ∀ᶠ k in atTop, ∀ x ∈ S,
      e k i x ∈ e k j '' K ∧ Function.invFun (e k j) (e k i x) ∈ K) ?_ ?_ ?_ ?_
  · exact ⟨∅, isCompact_empty, Eventually.of_forall (by simp)⟩
  · intro S T hST hT
    obtain ⟨K, hK, hrep⟩ := hT
    exact ⟨K, hK, hrep.mono fun k hk x hx => hk x (hST hx)⟩
  · intro S T hS hT
    obtain ⟨K, hK, jAe⟩ := hS
    obtain ⟨K', hK', zni⟩ := hT
    refine ⟨K ∪ K', hK.union hK', ?_⟩
    filter_upwards [jAe, zni] with k hk hk' x hx
    rcases hx with hx | hx
    · exact ⟨image_mono subset_union_left (hk x hx).1,
        Or.inl (hk x hx).2⟩
    · exact ⟨image_mono subset_union_right (hk' x hx).1,
        Or.inr (hk' x hx).2⟩
  · intro x hx
    obtain ⟨U, hU, hxU, K, hK, hrep⟩ :=
      ivw hD L he c hc jG hopen hconn (mnv hx)
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), K, hK, hrep⟩
include hD he hc jG hopen hconn in
theorem qkv {i j : ι} {x : X i}
    (hx : x ∈ overlap D i j) :
    Tendsto (fun k => Function.invFun (e k j) (e k i x)) atTop
      (𝓝 (transition D i j x)) := by
  obtain ⟨U, _, hxU, K, _, hK⟩ :=
    ivw hD L he c hc jG hopen hconn hx
  have hlim := hD i j x (transition D i j x)
  rw [eXV D hx] at hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (show Tendsto (fun k => dist (e k i x) (e k j (transition D i j x)) / c j)
      atTop (𝓝 0) from by simpa using hlim.div_const (c j))
  filter_upwards [hK] with k hk
  have himage : e k i x ∈ range (e k j) := image_subset_range _ _ (hk x hxU).1
  have h := jG k j (Function.invFun (e k j) (e k i x)) (transition D i j x)
  rw [Function.invFun_eq himage] at h
  exact (le_div_iff₀ (hc j)).2 (by simpa only [mul_comm] using h)
end PoincareMT.adN
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def bUm {α : Type*} [Qh α] [Qm ℝ α]
    (r : ℕ) (f : α → ℝ) (_s : Set α) (x : α) :=
  iteratedFDeriv ℝ r f x
abbrev d5.metric {n : ℕ} (C : d5 n) :=
  @RiemannianMetric n C.carrier C.topologicalSpace C.chartedSpace C.isManifold
structure anZ (n : ℕ) (T' T : ℝ) (C : d5 n) where
  base : C.carrier
  flow : @bY n C.carrier C.topologicalSpace C.chartedSpace C.isManifold
    (Set.Ioo T' T)
  e6 : @MeasureTheory.Measure C.carrier C.measurableSpace
  dDG : ∀ _t : ℝ, ∀ x : C.carrier, ℝ × C.tangent x
  eSJ :
    ∀ t x, (dDG t x).1 = 1
  dpn :
    ∀ t x, (dDG t x).2 = 0
namespace d5
noncomputable def ahT {n : ℕ} (C : d5 n) (q : C.carrier)
    (B : ∀ _t : ℝ, ∀ x : C.carrier, C.tangent x → C.tangent x → ℝ)
    (a b : Fin n) (p : ℝ × Qa ℝ (Fin n)) : ℝ :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  let A := mfderiv (𝓡 n) (𝓡 n) c.symm p.2
  B p.1 (c.symm p.2)
    (A (EuclideanSpace.basisFun (Fin n) ℝ a))
    (A (EuclideanSpace.basisFun (Fin n) ℝ b))
def bXB {n : ℕ} (C : d5 n) (g : C.metric) (x : C.carrier)
    (r : ℝ) : Set C.carrier :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  RiemannianMetric.ball g x r
noncomputable def aGK {n : ℕ} (C : d5 n) (g : C.metric) (x : C.carrier)
    (v w : C.tangent x) : ℝ :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  g.inner x v w
noncomputable def bJH {n : ℕ} (C : d5 n) (g : C.metric) (x : C.carrier)
    (v : C.tangent x) : ℝ :=
  Real.sqrt (C.aGK g x v v)
noncomputable def cg9 {n : ℕ} (C : d5 n) (g : C.metric) :
    @MeasureTheory.Measure C.carrier C.measurableSpace :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Ql C.carrier := C.measurableSpace
  letI : Qt C.carrier := C.borelSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Je C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
  MeasureTheory.Measure.hausdorffMeasure (n : ℝ)
noncomputable def bck {n : ℕ} (C : d5 n) (g : C.metric) :
    Je C.carrier :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
theorem gwi {n : ℕ} (C : d5 n) (g : C.metric) :
    @PreconnectedSpace C.carrier
      (C.bck g).toUniformSpace.toTopologicalSpace := by
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : Je C.carrier := C.bck g
  change @PreconnectedSpace C.carrier C.topologicalSpace
  exact ⟨C.connected.isPreconnected⟩
def aio {n : ℕ} (C : d5 n) (g : C.metric) : Prop :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : T3Space C.carrier := C.t3Space
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : C.carrier → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Je C.carrier := EMetricSpace.ofRiemannianMetric (𝓡 n) C.carrier
  Qw C.carrier
end d5
namespace anZ
def mdb {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) : Prop :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  F.e6 = C.cg9 (F.flow.metric 0)
def azx {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (r : ℝ) : Set C.carrier :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  C.bXB (F.flow.metric 0) F.base r
def awj {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (t r : ℝ) : Set C.carrier :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  C.bXB (F.flow.metric t) F.base r
noncomputable def c2e {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (r : ℝ) : ℝ≥0∞ :=
  F.e6 (F.azx r)
end anZ
structure aNa {n : ℕ} {T' T : ℝ}
    {C D : d5 n} (F : anZ n T' T C) (G : anZ n T' T D)
    (domain : Set (ℝ × C.carrier)) where
  toFun : ℝ × C.carrier → ℝ × D.carrier
  bv0 : ∀ t x, (toFun (t, x)).1 = t
  dDu : Set.InjOn toFun domain
  inverse : ℝ × D.carrier → ℝ × C.carrier
  tA : ∀ p ∈ domain, inverse (toFun p) = p
  z7 : ∀ q ∈ toFun '' domain, toFun (inverse q) = q
  cuy :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qe (𝓡 n) ∞ D.carrier := D.isManifold
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      toFun domain
  cBr :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    letI : Qe (𝓡 n) ∞ D.carrier := D.isManifold
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      inverse (toFun '' domain)
  mnp :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    letI : Qc D.carrier := D.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
    let ψ : ∀ _t : ℝ, C.carrier → D.carrier := fun t x ↦ (toFun (t, x)).2
    ∀ t x,
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s ↦ (toFun (s, x)).2) t 1 +
        mfderiv (𝓡 n) (𝓡 n) (ψ t) x (F.dDG t x).2) =
        (G.dDG t (ψ t x)).2
abbrev qj7 {n : ℕ} {T' T : ℝ}
    {C D : d5 n} (F : anZ n T' T C) (G : anZ n T' T D)
    (A : ℝ) (I : Set ℝ) :=
  aNa F G (I ×ˢ F.azx A)
noncomputable def anZ.w9 {n : ℕ} {T' T : ℝ} {C : d5 n}
    (F : anZ n T' T C) (t : ℝ) : C.metric :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  F.flow.metric t
def zlI {n : ℕ} {T' T : ℝ} {C : d5 n}
    {D : d5 n} (F : anZ n T' T C) (G : anZ n T' T D)
    (A : ℝ) (I : Set ℝ) (e : qj7 F G A I) (K : ℝ) : Prop :=
  letI : Qc C.carrier := C.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  letI : Qc D.carrier := D.topologicalSpace
  letI : Qd (Qa ℝ (Fin n)) D.carrier := D.chartedSpace
  letI : Qe (𝓡 n) ∞ D.carrier := D.isManifold
  0 ≤ K ∧ ∀ t ∈ I, ∀ x ∈ F.azx A,
    (G.flow.connection t).iQ ((e.toFun (t, x)).2) ≤ K
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jy0 (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) :
    Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (D.abO X Y Z)) U := by
  let A := fun y ↦ D.connection Z y (Y y)
  let B := fun y ↦ D.connection Z y (X y)
  have hA : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% A) U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g A
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      (hY.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hx')
  have hB : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% B) U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g B
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      (hX.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hx')
  have hbr : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% (VectorField.mlieBracket (𝓡 n) X Y)) U := by
    intro x hx
    have hX' := (hX x hx).contMDiffAt (hU.mem_nhds hx)
    have hY' := (hY x hx).contMDiffAt (hU.mem_nhds hx)
    let : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
      apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
      simpa [minSmoothness_eq_infty] using
        (minSmoothness_monotone (𝕜 := ℝ)
          (by
            exact WithTop.coe_le_coe.mpr
              (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
    let : Qe (𝓡 n) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
    exact (hX'.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY' (by simp)).contMDiffWithinAt
  intro x hx
  apply ContMDiffAt.contMDiffWithinAt
  apply cAo g (D.abO X Y Z)
  intro v
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  have hx' : x ∈ U ∩ t.baseSet := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
  have hW := (avC v).mono (Set.inter_subset_right (s := U))
  have h1 := b5J D (hU.inter t.open_baseSet)
    (hX.mono Set.inter_subset_left) (hA.mono Set.inter_subset_left) hW
  have h2 := b5J D (hU.inter t.open_baseSet)
    (hY.mono Set.inter_subset_left) (hB.mono Set.inter_subset_left) hW
  have h3 := b5J D (hU.inter t.open_baseSet)
    (hbr.mono Set.inter_subset_left) (hZ.mono Set.inter_subset_left) hW
  have hs := ((h1.sub h2).sub h3).contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hx')
  simpa only [aO.abO, A, B, map_sub,
    sub_apply] using hs
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Function Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem ibD {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    {X Y : (x : M) → Qb (𝓡 n) x}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f U)
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U) {x : M} (hx : x ∈ U) :
    mvfderiv (𝓡 n) f x (VectorField.mlieBracket (𝓡 n) X Y x) =
      mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (X x) -
        mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (X y)) x (Y x) := by
  let E := Qa ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let p := e x
  let F := f ∘ e.symm
  let P := VectorField.mpullbackWithin 𝓘(ℝ, E) (𝓡 n) e.symm X (Set.range (𝓡 n))
  let Q := VectorField.mpullbackWithin 𝓘(ℝ, E) (𝓡 n) e.symm Y (Set.range (𝓡 n))
  have he : e.symm p = x := extChartAt_to_inv x
  have hec {q : E} (hq : q ∈ e.target) :
      Qv 𝓘(ℝ, E) (𝓡 n) ∞ e.symm q := by
    simpa +instances only [ModelWithCorners.range_eq_univ, contMDiffWithinAt_univ] using
      (contMDiffWithinAt_extChartAt_symm_range (I := 𝓡 n) (n := ∞) x hq)
  have hp : p ∈ e.target := mem_extChartAt_target x
  have htwo : (2 : ℕ∞ω) ≤ ∞ := by
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)
  let : Qe (𝓡 n) 2 M := IsManifold.of_le (n := ∞) htwo
  have hfa := (hf x hx).contMDiffAt (hU.mem_nhds hx)
  have hXa := (hX x hx).contMDiffAt (hU.mem_nhds hx)
  have hYa := (hY x hx).contMDiffAt (hU.mem_nhds hx)
  have hP : Qx ℝ P p := by
    have h := (hXa.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := Set.univ)
    simpa +instances only [P, p, e, E, ModelWithCorners.range_eq_univ, Set.preimage_univ,
      Set.univ_inter, differentiableWithinAt_univ] using!
      h.differentiableWithinAt_mpullbackWithin_vectorField
  have hQ : Qx ℝ Q p := by
    have h := (hYa.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := Set.univ)
    simpa +instances only [Q, p, e, E, ModelWithCorners.range_eq_univ, Set.preimage_univ,
      Set.univ_inter, differentiableWithinAt_univ] using!
      h.differentiableWithinAt_mpullbackWithin_vectorField
  have hF : Qo ℝ ∞ F p := by
    have hfa' : Qv (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e.symm p) := by
      simpa +instances only [he] using hfa
    exact (hfa'.comp p (hec hp)).contDiffAt
  have hid : mfderiv 𝓘(ℝ, E) (𝓡 n) e.symm p = ContinuousLinearMap.id ℝ E := by
    simpa +instances only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using!
      (mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x))
  have hcomp (a : M → ℝ) (ha : Qf (𝓡 n) 𝓘(ℝ, ℝ) a x) :
      fderiv ℝ (a ∘ e.symm) p = mvfderiv (𝓡 n) a x := by
    have ha' : Qf (𝓡 n) 𝓘(ℝ, ℝ) a (e.symm p) := by
      simpa +instances only [he] using ha
    erw [← mfderiv_eq_fderiv, mfderiv_comp p ha' ((hec hp).mdifferentiableAt (by simp)),
      hid, ContinuousLinearMap.comp_id]
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) a (e.symm p) = mfderiv (𝓡 n) 𝓘(ℝ, ℝ) a x
    erw [he]
  have hpT : e.target ∈ 𝓝 p := by
    simpa +instances only [ModelWithCorners.range_eq_univ, nhdsWithin_univ] using
      (extChartAt_target_mem_nhdsWithin (I := 𝓡 n) x)
  have hpU : e.symm ⁻¹' U ∈ 𝓝 p := by
    apply (hec hp).continuousAt.preimage_mem_nhds
    simpa +instances only [he] using hU.mem_nhds hx
  have hD (W : (y : M) → Qb (𝓡 n) y) :
      (fun q ↦ fderiv ℝ F q
        (VectorField.mpullbackWithin 𝓘(ℝ, E) (𝓡 n) e.symm W (Set.range (𝓡 n)) q))
      =ᶠ[𝓝 p] (fun q ↦ mvfderiv (𝓡 n) f (e.symm q) (W (e.symm q))) := by
    filter_upwards [hpT, hpU] with q hqT hqU
    have hfq := ((hf (e.symm q) hqU).contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
    have hiq := (hec hqT).mdifferentiableAt (by simp)
    have hInv : (mfderiv 𝓘(ℝ, E) (𝓡 n) e.symm q).IsInvertible := by
      simpa +instances only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
        (isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hqT)
    erw [← mfderiv_eq_fderiv, mfderiv_comp q hfq hiq]
    simp +instances only [VectorField.mpullbackWithin_apply,
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    change mvfderiv (𝓡 n) f (e.symm q)
        ((mfderiv 𝓘(ℝ, E) (𝓡 n) e.symm q)
          ((mfderiv 𝓘(ℝ, E) (𝓡 n) e.symm q).inverse (W (e.symm q)))) =
      mvfderiv (𝓡 n) f (e.symm q) (W (e.symm q))
    exact congrArg (mvfderiv (𝓡 n) f (e.symm q)) (hInv.self_apply_inverse _)
  have hPx : P p = X x := by
    change (mfderivWithin 𝓘(ℝ, E) (𝓡 n) e.symm (Set.range (𝓡 n)) p).inverse
      (X (e.symm p)) = X x
    have hXe : (X (e.symm p) : E) = X x := congrArg (fun y : M ↦ (X y : E)) he
    erw [hXe]
    exact mfderivWithin_extChartAt_symm_inverse_apply (I := 𝓡 n) (x := x) (X x)
  have hQx : Q p = Y x := by
    change (mfderivWithin 𝓘(ℝ, E) (𝓡 n) e.symm (Set.range (𝓡 n)) p).inverse
      (Y (e.symm p)) = Y x
    have hYe : (Y (e.symm p) : E) = Y x := congrArg (fun y : M ↦ (Y y : E)) he
    erw [hYe]
    exact mfderivWithin_extChartAt_symm_inverse_apply (I := 𝓡 n) (x := x) (Y x)
  have hbr : VectorField.mlieBracket (𝓡 n) X Y x = VectorField.lieBracket ℝ P Q p := by
    simp +instances only [P, Q, p, e, E, VectorField.mlieBracket,
      VectorField.mlieBracketWithin_apply,
      Set.preimage_univ, Set.univ_inter, ModelWithCorners.range_eq_univ,
      VectorField.lieBracketWithin_univ, mfderiv_extChartAt_self,
      ContinuousLinearMap.inverse_id]
    rfl
  have hmin : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ := by
    simpa +instances only [minSmoothness_of_isRCLikeNormedField] using htwo
  have h := VectorField.fderiv_apply_lieBracket hF hmin hQ hP
  erw [(hD Y).fderiv_eq, (hD X).fderiv_eq] at h
  have hYf := (ffJ hU hf hY).contMDiffAt (hU.mem_nhds hx)
  have hXf := (ffJ hU hf hX).contMDiffAt (hU.mem_nhds hx)
  erw [hcomp f (hfa.mdifferentiableAt (by simp)),
    hcomp _ (hYf.mdifferentiableAt (by simp)), hcomp _ (hXf.mdifferentiableAt (by simp)),
    hPx, hQx, ← hbr] at h
  exact h
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def aOX (g : RiemannianMetric n M) (q : M → ℝ) (x : M) : ℝ :=
  ∑ i, (mvfderiv (𝓡 n) q x (g.orthonormalBasis x i)) ^ 2
set_option backward.isDefEq.respectTransparency false in
theorem uUq (g : RiemannianMetric n M) (q : M → ℝ) (x : M) :
    0 < aOX g q x ↔ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) q x ≠ 0 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have hnn : 0 ≤ aOX g q x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro hpos hz
    have he : aOX g q x = 0 := by
      simp [aOX, mvfderiv, hz]
    exact (ne_of_gt hpos) he
  · intro hne
    by_contra hpos
    have hz : aOX g q x = 0 := le_antisymm (le_of_not_gt hpos) hnn
    have hb (i) : mvfderiv (𝓡 n) q x (b i) = 0 := by
      have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        sq_nonneg (mvfderiv (𝓡 n) q x (b i)))).mp hz i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp he
    apply hne
    ext a
    change mvfderiv (𝓡 n) q x a = 0
    calc
      _ = mvfderiv (𝓡 n) q x (∑ i, inner ℝ (b i) a • b i) :=
        congrArg (mvfderiv (𝓡 n) q x) (b.sum_repr' a).symm
      _ = 0 := by simp only [map_sum, map_smul, hb, smul_zero, Finset.sum_const_zero]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem c7B {g : RiemannianMetric n M} (D : aO g)
    {U : Set M} {q : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hU : IsOpen U) (hq : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ q U)
    (hφ : Ja ℝ ∞ φ) (hx : x ∈ U) :
    D.laplacian (fun y ↦ φ (q y)) x =
      deriv φ (q x) * D.laplacian q x +
        deriv (deriv φ) (q x) * aOX g q x := by
  have hqd {y : M} (hy : y ∈ U) : Qf (𝓡 n) 𝓘(ℝ, ℝ) q y :=
    (hq.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hchain {f : ℝ → ℝ} (hf : Differentiable ℝ f) {y : M} (hy : y ∈ U)
      (a : Qb (𝓡 n) y) :
      mvfderiv (𝓡 n) (fun z ↦ f (q z)) y a =
        deriv f (q y) * mvfderiv (𝓡 n) q y a := by
    change mvfderiv (𝓡 n) (f ∘ q) y a = _
    rw [mvfderiv_comp_apply y (hf (q y)).mdifferentiableAt (hqd hy) a]
    simp only [mvfderiv, mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply]
    exact fderiv_eq_deriv_mul (𝕜 := ℝ)
  have hφd : Differentiable ℝ φ := (contDiff_infty_iff_deriv.mp hφ).1
  have hφ' : Ja ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have g9g : Differentiable ℝ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ').1
  have hH (a b : Qb (𝓡 n) x) :
      D.k8 (fun y ↦ φ (q y)) x a b =
        deriv φ (q x) * D.k8 q x a b +
          deriv (deriv φ) (q x) * mvfderiv (𝓡 n) q x a * mvfderiv (𝓡 n) q x b := by
    let X := FiberBundle.extend (Qa ℝ (Fin n)) a
    let Y := FiberBundle.extend (Qa ℝ (Fin n)) b
    let Q := fun y ↦ mvfderiv (𝓡 n) q y (Y y)
    have heq : (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ φ (q z)) y (Y y)) =ᶠ[𝓝 x]
        (fun y ↦ deriv φ (q y) * Q y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hchain hφd hy (Y y)
    have hQd : Qf (𝓡 n) 𝓘(ℝ, ℝ) Q x :=
      (cON (hq.contMDiffAt (hU.mem_nhds hx))
        (FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 n)
          (Qa ℝ (Fin n)) b)).mdifferentiableAt
          (by simp)
    have hpd : Qf (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ deriv φ (q y)) x :=
      (g9g (q x)).mdifferentiableAt.comp x (hqd hx)
    have hder : mvfderiv (𝓡 n)
        (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ φ (q z)) y (Y y)) x a =
        deriv φ (q x) * mvfderiv (𝓡 n) Q x a +
          deriv (deriv φ) (q x) * mvfderiv (𝓡 n) q x a * mvfderiv (𝓡 n) q x b := by
      have he : mvfderiv (𝓡 n)
          (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ φ (q z)) y (Y y)) x =
          mvfderiv (𝓡 n) (fun y ↦ deriv φ (q y) * Q y) x := heq.mfderiv_eq
      rw [he]
      erw [mvfderiv_fun_mul hpd hQd]
      simp only [add_apply, smul_apply, smul_eq_mul, hchain g9g hx,
        Q, Y, FiberBundle.extend_apply_self]
      ring
    change mvfderiv (𝓡 n)
        (fun y ↦ mvfderiv (𝓡 n) (fun z ↦ φ (q z)) y (Y y)) x (X x) -
        mvfderiv (𝓡 n) (fun z ↦ φ (q z)) x (D.connection Y x (X x)) =
      deriv φ (q x) * (mvfderiv (𝓡 n) Q x (X x) -
        mvfderiv (𝓡 n) q x (D.connection Y x (X x))) + _
    simp only [X, FiberBundle.extend_apply_self]
    rw [hder, hchain hφd hx]
    ring
  simp only [aO.laplacian, hH, Finset.sum_add_distrib, ← Finset.mul_sum,
    aOX, pow_two, mul_assoc]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem uUW (D : aO g)
    {U : Set M} (hU : IsOpen U) {X Y Z : (x : M) → Qb (𝓡 n) x}
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% X) U)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Y) U)
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      ∞ (T% Z) U) {x : M} (hx : x ∈ U) :
    D.abO X Y Z x + D.abO Y Z X x +
      D.abO Z X Y x = 0 := by
  let V : Fin 3 → (y : M) → Qb (𝓡 n) y := ![X, Y, Z]
  have hV (i : Fin 3) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (V i)) U := by
    fin_cases i
    · exact hX
    · exact hY
    · exact hZ
  let A (i j : Fin 3) := fun y ↦ D.connection (V j) y (V i y)
  have hA (i j : Fin 3) (_hij : i ≠ j) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% (A i j)) U := by
    intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    apply cAo g (A i j)
    intro v
    let t := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) y
    have hy' : y ∈ U ∩ t.baseSet := ⟨hy, FiberBundle.mem_baseSet_trivializationAt' y⟩
    have hs := b5J D (hU.inter t.open_baseSet)
      ((hV i).mono Set.inter_subset_left) ((hV j).mono Set.inter_subset_left)
      ((avC v).mono Set.inter_subset_right)
    exact hs.contMDiffAt ((hU.inter t.open_baseSet).mem_nhds hy')
  let : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (by
          exact WithTop.coe_le_coe.mpr
            (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  let : Qe (𝓡 n) (∞ + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
  let : Qe (𝓡 n) (minSmoothness ℝ 3) M := by
    apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (by
          exact WithTop.coe_le_coe.mpr
            (show (3 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  have dQK (i : Fin 3) := ((hV i) x hx).contMDiffAt (hU.mem_nhds hx)
  have hVD (i : Fin 3) := (dQK i).mdifferentiableAt (by simp)
  have hAD (i j : Fin 3) (hij : i ≠ j) :=
    (((hA i j hij) x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hBD (i j : Fin 3) :=
    ((dQK i).mlieBracket_vectorField (m := ⊤) (n := ⊤) (dQK j)
      (by simp)).mdifferentiableAt (by simp)
  have hT (i j : Fin 3) : ∀ y ∈ U,
      A i j y - A j i y = VectorField.mlieBracket (𝓡 n) (V i) (V j) y := by
    intro y hy
    exact c0x D
      (((hV i) y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
      (((hV j) y hy).contMDiffAt (hU.mem_nhds hy) |>.mdifferentiableAt (by simp))
  have hDA (i j k : Fin 3) (hij : i ≠ j) :
      D.connection (VectorField.mlieBracket (𝓡 n) (V i) (V j)) x (V k x) =
        D.connection (A i j) x (V k x) - D.connection (A j i) x (V k x) := by
    have heq := (D.connection.isCovariantDerivativeOn (s := U)).congr_of_eqOn
      (mdifferentiableAt_sub_section (hAD i j hij) (hAD j i (Ne.symm hij)))
      (hBD i j) (hU.mem_nhds hx) (hT i j)
    rw [← heq]
    have hn : D.connection (-(A j i)) x = -D.connection (A j i) x := by
      simpa only [neg_one_smul] using
        D.connection.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) (hAD j i (Ne.symm hij))
    have ha := D.connection.isCovariantDerivativeOnUniv.add
      (hAD i j hij) (mdifferentiableAt_neg_section (hAD j i (Ne.symm hij)))
    rw [hn] at ha
    simpa only [sub_eq_add_neg, add_apply, neg_apply] using
      congrArg (fun L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x ↦ L (V k x)) ha
  have h1 := c0x D (hVD 0) (hBD 1 2)
  have h2 := c0x D (hVD 1) (hBD 2 0)
  have h3 := c0x D (hVD 2) (hBD 0 1)
  rw [hDA 1 2 0 (by decide)] at h1
  rw [hDA 2 0 1 (by decide)] at h2
  rw [hDA 0 1 2 (by decide)] at h3
  have hsum :
      D.abO (V 0) (V 1) (V 2) x +
        D.abO (V 1) (V 2) (V 0) x +
        D.abO (V 2) (V 0) (V 1) x =
      VectorField.mlieBracket (𝓡 n) (V 0) (VectorField.mlieBracket (𝓡 n) (V 1) (V 2)) x +
        VectorField.mlieBracket (𝓡 n) (V 1) (VectorField.mlieBracket (𝓡 n) (V 2) (V 0)) x +
        VectorField.mlieBracket (𝓡 n) (V 2) (VectorField.mlieBracket (𝓡 n) (V 0) (V 1)) x := by
    rw [← h1, ← h2, ← h3]
    simp only [aO.abO, A]
    abel
  have hmin : (minSmoothness ℝ 2 : ℕ∞ω) ≤ ∞ := by
    simpa [minSmoothness_eq_infty] using
      (minSmoothness_monotone (𝕜 := ℝ)
        (by
          exact WithTop.coe_le_coe.mpr
            (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
  have hJ := VectorField.leibniz_identity_mlieBracket_apply
    ((dQK 0).of_le hmin) ((dQK 1).of_le hmin) ((dQK 2).of_le hmin)
  rw [VectorField.mlieBracket_swap_apply
    (V := VectorField.mlieBracket (𝓡 n) (V 0) (V 1)) (W := V 2)] at hJ
  rw [VectorField.mlieBracket_swap (V := V 0) (W := V 2)] at hJ
  have hn : VectorField.mlieBracket (𝓡 n) (V 1)
      (-VectorField.mlieBracket (𝓡 n) (V 2) (V 0)) x =
      -VectorField.mlieBracket (𝓡 n) (V 1)
        (VectorField.mlieBracket (𝓡 n) (V 2) (V 0)) x := by
    simpa only [neg_one_smul] using
      (VectorField.mlieBracket_const_smul_right (V := V 1) (c := (-1 : ℝ)) (hBD 2 0))
  rw [hn] at hJ
  change D.abO (V 0) (V 1) (V 2) x +
    D.abO (V 1) (V 2) (V 0) x + D.abO (V 2) (V 0) (V 1) x = 0
  rw [hsum, hJ]
  abel
theorem kVg (D : aO g) (x : M)
    (u v w : Qb (𝓡 n) x) :
    D.curvature x u v w + D.curvature x v w u + D.curvature x w u v = 0 := by
  let t := trivializationAt (Qa ℝ (Fin n))
    (Qb (𝓡 n) : M → Type _) x
  exact uUW D t.open_baseSet
    (avC u) (avC v)
    (avC w) (FiberBundle.mem_baseSet_trivializationAt' x)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M}
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem cf2
    {f : ℝ × M → ℝ} {X : (y : M) → Qb (𝓡 n) y}
    (hU : IsOpen U)
    (hf : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (J ×ˢ U))
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p ↦ mvfderiv (𝓡 n) (fun y ↦ f (p.1, y)) p.2 (X p.2)) (J ×ˢ U) := by
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  let S := J ×ˢ U
  have hXP : Qg I ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2)) S :=
    hX.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have uTu : Qg I 𝓘(ℝ, ℝ) ∞
      (fun p ↦ mvfderivWithin (𝓡 n) (fun y ↦ f (p.1, y)) U p.2 (X p.2)) S := by
    intro p hp
    have hmap : Qr (I.prod (𝓡 n)) I ∞
        (fun q : (ℝ × M) × M ↦ (q.1.1, q.2)) :=
      (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
    have hc : Jd (I.prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × M ↦ f (q.1.1, q.2)) (S ×ˢ U) (p, p.2) :=
      (hf p hp).comp (p, p.2) (hmap (p, p.2)).contMDiffWithinAt
        (show MapsTo (fun q : (ℝ × M) × M ↦ (q.1.1, q.2)) (S ×ˢ U) S from
          fun _ hq ↦ ⟨hq.1.1, hq.2⟩)
    have hd := ContMDiffWithinAt.mfderivWithin
      (f := fun (q : ℝ × M) (y : M) ↦ f (q.1, y)) (g := Prod.snd)
      hc contMDiffWithinAt_snd hp (fun _ hq ↦ hq.2) (m := ∞) (by simp)
      (hU.uniqueMDiffOn (I := 𝓡 n))
    have happ := ContMDiffWithinAt.clm_apply_of_inCoordinates
      (F₁ := Qa ℝ (Fin n)) (F₂ := ℝ)
      (B₁ := M) (B₂ := ℝ) (E₁ := fun y : M ↦ Qb (𝓡 n) y)
      (E₂ := fun y : ℝ ↦ Qb 𝓘(ℝ, ℝ) y)
      (b₁ := Prod.snd) (b₂ := f) (m₀ := p)
      (ϕ := fun q ↦ mfderivWithin (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ f (q.1, y)) U q.2)
      (v := fun q ↦ X q.2) hd (hXP p hp) (hf p hp)
    have hsnd := contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)
    exact (hsnd _).comp_contMDiffWithinAt p happ
  apply uTu.congr
  intro p hp
  simp only [mvfderivWithin, mvfderiv, mfderivWithin_of_isOpen hU hp.2]
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem fMo (F : bY n M J)
    {X Y Z : (y : M) → Qb (𝓡 n) y} (hU : IsOpen U)
    (hX : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U) :
    Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.metric p.1).inner p.2
        ((F.connection p.1).connection Y p.2 (X p.2)) (Z p.2)) (J ×ˢ U) := by
  have d7 {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U) :
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ (F.metric p.1).inner p.2 (P p.2) (Q p.2)) (J ×ˢ U) := by
    have hP' : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (P p.2))
        (J ×ˢ U) := hP.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
    have hQ' : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Q p.2))
        (J ×ˢ U) := hQ.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
    intro p hp
    have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
      (show J ×ˢ U ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
    have he : Jd (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
          ((F.metric q.1).inner q.2 (P q.2) (Q q.2))) (J ×ˢ U) p :=
      hm.clm_bundle_apply₂ (hP' p hp) (hQ' p hp)
    simp only [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  have hbr {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U) :
      Qg (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (T% (VectorField.mlieBracket (𝓡 n) P Q)) U := by
    intro x hx
    have hP' := (hP x hx).contMDiffAt (hU.mem_nhds hx)
    have hQ' := (hQ x hx).contMDiffAt (hU.mem_nhds hx)
    let : Qe (𝓡 n) (minSmoothness ℝ 2) M := by
      apply IsManifold.of_le (n := (↑(⊤ : ℕ∞) : ℕ∞ω))
      simpa [minSmoothness_eq_infty] using
        (minSmoothness_monotone (𝕜 := ℝ)
          (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) from le_top)))
    let : Qe (𝓡 n) (∞ + 1) M := by
      simpa using (inferInstance : IsManifold (𝓡 n) ∞ M)
    exact (hP'.mlieBracket_vectorField (m := ⊤) (n := ⊤) hQ' (by simp)).contMDiffWithinAt
  have h1 := cf2 hU (d7 hY hZ) hX
  have h2 := cf2 hU (d7 hZ hX) hY
  have h3 := cf2 hU (d7 hX hY) hZ
  have hb1 := d7 (hbr hX hY) hZ
  have hb2 := d7 (hbr hY hZ) hX
  have hb3 := d7 (hbr hZ hX) hY
  have hs := (((((h1.add h2).sub h3).add hb1).sub hb2).add hb3).div_const (2 : ℝ)
  apply hs.congr
  intro p hp
  have hk := ffI (F.connection p.1)
    ((hX.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (hU.mem_nhds hp.2)).mdifferentiableAt (by simp))
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).2
  simpa only [Pi.add_apply, Pi.sub_apply, mul_comm] using! hk
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uUg (F : bY n M J)
    (x : M) (u v : Qb (𝓡 n) x) :
    Qk ℝ ∞ (fun t ↦ (F.metric t).inner x u v) J := by
  let E := Qa ℝ (Fin n)
  have sO : Qr 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun t : ℝ ↦ (t, x)) := contMDiff_id.prodMk contMDiff_const
  have acg := F.smooth.comp sO.contMDiffOn
    (show MapsTo (fun t : ℝ ↦ (t, x)) J (J ×ˢ univ) from
      fun _ ht ↦ ⟨ht, mem_univ x⟩)
  have hm : Qg 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t ↦ (F.metric t).inner x u v) J := by
    intro t ht
    have he : Jd 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun s ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          x ((F.metric s).inner x u v)) J t :=
      (acg t ht).clm_bundle_apply₂
        (contMDiffWithinAt_const (c := Bundle.TotalSpace.mk' E x u))
        (contMDiffWithinAt_const (c := Bundle.TotalSpace.mk' E x v))
    simp only [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  exact hm.contDiffOn
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem oJP (F : bY n M J)
    (x : M) (u v : Qb (𝓡 n) x) :
    Qk ℝ ∞ (fun t ↦ (F.connection t).e4 x u v) J := by
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex F.interval.convex
    (F.interval.convex.nontrivial_iff_nonempty_interior.mp F.nontrivial)
  have hm := uUg F x u v
  have hd : Qk ℝ ∞
      (derivWithin (fun t ↦ (F.metric t).inner x u v) J) J :=
    hm.derivWithin hJ (by simp)
  have hs : Qk ℝ ∞
      (fun t ↦ (-1 / 2 : ℝ) * derivWithin (fun s ↦ (F.metric s).inner x u v) J t) J :=
    contDiffOn_const.mul hd
  apply hs.congr
  intro t ht
  have he := (F.equation t ht x u v).derivWithin (hJ t ht)
  linarith
theorem uUh (F : bY n M J)
    (x : M) (u v : Qb (𝓡 n) x) (w : ℝ → ℝ)
    (hw : Qi w J)
    (hi : ∀ t ∈ interior J,
      Qj (fun s ↦ (F.connection s).e4 x u v) (w t) t) :
    ∀ t ∈ J, Qy (fun s ↦ (F.connection s).e4 x u v) (w t) J t := by
  let f := fun t ↦ (F.connection t).e4 x u v
  have hf : Qk ℝ ∞ f J := oJP F x u v
  have hconv : Convex ℝ J := F.interval.convex
  have hne : (interior J).Nonempty := hconv.nontrivial_iff_nonempty_interior.mp F.nontrivial
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconv hne
  have hdense : J ⊆ closure (interior J) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  have lU : EqOn (derivWithin f J) w (interior J) := by
    intro t ht
    exact (hi t ht).hasDerivWithinAt.derivWithin (hJ t (interior_subset ht))
  have heq : EqOn (derivWithin f J) w J := lU.of_subset_closure
    (hf.continuousOn_derivWithin hJ (by simp)) hw interior_subset hdense
  intro t ht
  exact ((hf t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_deriv (heq ht)
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
noncomputable def aua (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  ∑ i, ∑ j, D.jW x u (b i) v (b j) *
    D.jW x w (b i) z (b j)
noncomputable def aMV (D : aO g) (x : M)
    (u v w z : Qb (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  2 * (D.aua x u v w z - D.aua x u v z w -
    D.aua x u z v w + D.aua x u w v z) -
    ∑ i, (D.e4 x u (b i) * D.jW x (b i) v w z +
      D.e4 x v (b i) * D.jW x u (b i) w z +
      D.e4 x w (b i) * D.jW x u v (b i) z +
      D.e4 x z (b i) * D.jW x u v w (b i))
noncomputable def bhf (D : aO g) (x : M)
    (u v : Qb (𝓡 n) x) : ℝ :=
  let b := g.orthonormalBasis x
  2 * (∑ i, ∑ j, D.jW x u (b i) v (b j) * D.e4 x (b i) (b j)) -
    2 * (∑ i, D.e4 x u (b i) * D.e4 x (b i) v)
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.aaE.Variation.Geometry
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def aO4 (p q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) q :=
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  (e.symmL ℝ q).comp (e.continuousLinearMapAt ℝ p)
theorem eXc (p q : M)
    (hq : q ∈ (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet)
    (v : Qb (𝓡 n) p) :
    aO4 p q v = FiberBundle.extend E v q := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  change e.symmL ℝ q (e.continuousLinearMapAt ℝ p v) = e.symm q (e ⟨p, v⟩).2
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp]
  exact e.symmL_apply hq _
theorem deu (p : M) (v : Qb (𝓡 n) p) :
    (fun q ↦ aO4 p q v) =ᶠ[𝓝 p]
      FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)]
    with q hq
  exact eXc p q hq v
theorem fII (p : M) :
    aO4 p p = ContinuousLinearMap.id ℝ (Qb (𝓡 n) p) := by
  ext v
  rw [eXc p p (FiberBundle.mem_baseSet_trivializationAt' p),
    FiberBundle.extend_apply_self]
  rfl
theorem mhe (p : M) (v w : Qb (𝓡 n) p) :
    FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E (v + w) =ᶠ[𝓝 p]
      FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v +
        FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E w := by
  filter_upwards [deu p (v + w), deu p v,
    deu p w] with q hvw hv hw
  simp only [Pi.add_apply, ← hvw, ← hv, ← hw, map_add]
  rfl
theorem mhf (p : M) (a : ℝ) (v : Qb (𝓡 n) p) :
    FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E (a • v) =ᶠ[𝓝 p]
      a • FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v := by
  filter_upwards [deu p (a • v), deu p v]
    with q hav hv
  simp only [Pi.smul_apply, ← hav, ← hv, map_smul]
  rfl
noncomputable def j1k (p q : M)
    (hq : q ∈ (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet) :
    Qb (𝓡 n) p ≃L[ℝ] Qb (𝓡 n) q :=
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  (e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)).trans
    (e.continuousLinearEquivAt ℝ q hq).symm
theorem eLR (p : M) (v : Qb (𝓡 n) p) :
    Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (fun q ↦ aO4 p q v))
      (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  suffices Qg (𝓡 n) (𝓡 n) ∞
      (fun q ↦ (e ⟨q, aO4 p q v⟩).2) e.baseSet by
    intro q hq
    rw [e.contMDiffWithinAt_section _ hq]
    exact this q hq
  have h : Qg (𝓡 n) (𝓡 n) ∞ (fun _ : M ↦ (e ⟨p, v⟩).2) e.baseSet :=
    contMDiffOn_const
  exact h.congr fun q hq ↦ by
    rw [eXc p q hq]
    simp only [FiberBundle.extend]
    change (e ⟨q, e.symm q (e ⟨p, v⟩).2⟩).2 = (e ⟨p, v⟩).2
    simp [hq]
noncomputable def bsW {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X : Qb (𝓡 n) p) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (Qb (𝓡 n) : M → Type _) p
  let L : Qb (𝓡 n) p →ₗ[ℝ] Qb (𝓡 n) p := {
    toFun := fun v ↦ D.connection (FiberBundle.extend E v) p X
    map_add' := by
      intro v w
      have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) E v
      have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) E w
      have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) E (v + w))
        (mdifferentiableAt_add_section hv hw) (by simp) (mhe p v w)
      rw [hc, D.connection.isCovariantDerivativeOnUniv.add hv hw]
      rfl
    map_smul' := by
      intro a v
      have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) E v
      have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) E (a • v))
        (hv.smul_const_section (a := a)) (by simp) (mhf p a v)
      rw [hc, D.connection.isCovariantDerivativeOnUniv.smul_const a hv]
      rfl }
  exact L.toContinuousLinearMap
theorem gLU {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v : Qb (𝓡 n) p) :
    bsW D p X v = D.connection (FiberBundle.extend E v) p X :=
  rfl
theorem mhg {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ g.inner q (aO4 p q v) (aO4 p q w)) p X =
      g.inner p (bsW D p X v) w +
        g.inner p v (bsW D p X w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq (FiberBundle.extend E X)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) E v)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) E w)
  have heq : (fun q ↦ g.inner q (aO4 p q v) (aO4 p q w)) =ᶠ[𝓝 p]
      (fun q ↦ g.inner q (FiberBundle.extend E v q) (FiberBundle.extend E w q)) := by
    filter_upwards [deu p v, deu p w]
      with q hv hw
    rw [hv, hw]
  rw [mvfderiv, heq.mfderiv_eq]
  simpa only [FiberBundle.extend_apply_self, gLU,
    mvfderiv] using! h
end PoincareMT.aaE.Variation.Geometry
end
section
open scoped Manifold ContDiff Bundle BigOperators
open MeasureTheory
universe u
namespace PoincareMT
noncomputable def aF6 : aZ :=
  ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one 0⟩
noncomputable def arU :
    Jf aZ aW :=
  letI : Fact (Module.finrank ℝ lQ = 2 + 1) := ⟨by simp [lQ]⟩
  stereographic' 2 aF6
noncomputable def aeJ : aW → aZ :=
  arU.symm
section Carrier
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def xZ (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : Matrix (Fin 2) (Fin 2) ℝ :=
  let d := mfderiv (𝓡 2) (𝓡 n) f z
  let e : Fin 2 → Qb (𝓡 n) (f z) :=
    fun i => d (EuclideanSpace.basisFun (Fin 2) ℝ i)
  fun i j => g.inner (f z) (e i) (e j)
noncomputable def abV (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : ℝ :=
  Real.sqrt (max 0 (Matrix.det (xZ g f z)))
noncomputable def agl (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (xZ g f z)
noncomputable def a3S (g : RiemannianMetric n M)
    (f : aZ → M) (z : aW) : ℝ :=
  abV g (f ∘ aeJ) z
noncomputable def bBX (g : RiemannianMetric n M)
    (f : aZ → M) (z : aW) : ℝ :=
  agl g (f ∘ aeJ) z
noncomputable def aGY (g : RiemannianMetric n M)
    (f : aZ → M) : ℝ :=
  ∫ z : aW, a3S g f z ∂volume
noncomputable def aOV (g : RiemannianMetric n M)
    (f : aZ → M) : ℝ :=
  ∫ z : aW, bBX g f z ∂volume
noncomputable def bKW {g : RiemannianMetric n M}
    (D : aO g) (f : aZ → M) (z : aW) : ℝ :=
  let F := f ∘ aeJ
  let d := mfderiv (𝓡 2) (𝓡 n) F z
  let e : Fin 2 → Qb (𝓡 n) (F z) :=
    fun i => d (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let G := xZ g F z
  if Matrix.det G = 0 then 0
  else (∑ i : Fin 2, ∑ j : Fin 2, (G⁻¹) i j * D.e4 (F z) (e j) (e i)) *
    abV g F z
noncomputable def jgD {g : RiemannianMetric n M}
    (D : aO g) : ℝ :=
  sInf (Set.range D.aF)
end Carrier
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology BigOperators
universe u
namespace PoincareMT
structure l5 where
  carrier : Type u
  topologicalSpace : Qc carrier
  measurableSpace : Ql carrier
  borelSpace : @BorelSpace carrier topologicalSpace measurableSpace
  chartedSpace : Qd (Qa ℝ (Fin 3)) carrier
  isManifold : Qe (𝓡 3) ∞ carrier
  t2Space : T2Space carrier
  t3Space : T3Space carrier
  abd : SecondCountableTopology carrier
attribute [instance] l5.topologicalSpace
  l5.measurableSpace l5.borelSpace
  l5.chartedSpace l5.isManifold
  l5.t2Space l5.t3Space
  l5.abd
structure c0H
    (S : ℝ → l5.{u})
    (g : ∀ t : ℝ, RiemannianMetric 3 (S t).carrier) (J : Set ℝ) where
  carrier : l5.{u}
  interval : Set ℝ
  bi9 : ∃ U : Set ℝ, IsOpen U ∧ interval = J ∩ U
  flow : bY 3 carrier.carrier interval
  forward : ∀ t : ℝ, t ∈ interval → carrier.carrier → (S t).carrier
  inverse : ∀ t : ℝ, t ∈ interval → (S t).carrier → carrier.carrier
  az5 : ∀ t ht, Topology.IsOpenEmbedding (forward t ht)
  aa6 : ∀ t ht, Qr (𝓡 3) (𝓡 3) ∞ (forward t ht)
  yF : ∀ t ht,
    Qg (𝓡 3) (𝓡 3) ∞ (inverse t ht) (Set.range (forward t ht))
  tA : ∀ t ht, Function.LeftInverse (inverse t ht) (forward t ht)
  z7 : ∀ t ht,
    Set.LeftInvOn (forward t ht) (inverse t ht) (Set.range (forward t ht))
  amg : ∀ t ht x u v,
    (g t).inner (forward t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x u)
      (mfderiv (𝓡 3) (𝓡 3) (forward t ht) x v) =
      (flow.metric t).inner x u v
structure uO where
  slice : ℝ → l5.{u}
  interval : Set ℝ
  aJd : interval.OrdConnected
  cAw : interval.Nontrivial
  aXf : ∀ t, Nonempty (slice t).carrier ↔ t ∈ interval
  metric : ∀ t : ℝ, RiemannianMetric 3 (slice t).carrier
  connection : ∀ t : ℝ, aO (metric t)
  esJ : Qc (Σ t : ℝ, (slice t).carrier)
  dni : @T2Space (Σ t : ℝ, (slice t).carrier) esJ
  gxd :
    @SecondCountableTopology (Σ t : ℝ, (slice t).carrier) esJ
  cf8 : @Continuous (Σ t : ℝ, (slice t).carrier) ℝ
    esJ inferInstance Sigma.fst
  dBs : ∀ t,
    letI := esJ
    Topology.IsEmbedding (fun x : (slice t).carrier ↦
      (⟨t, x⟩ : Σ s : ℝ, (slice s).carrier))
  alS : Type u
  box : alS → c0H slice metric interval
  ctu : ∀ b,
    letI := esJ
    Topology.IsOpenEmbedding (fun p : (box b).interval × (box b).carrier.carrier ↦
      (⟨p.1.1, (box b).forward p.1.1 p.1.2 p.2⟩ : Σ t : ℝ, (slice t).carrier))
  bIK : ∀ t (x : (slice t).carrier),
    ∃ b, ∃ ht : t ∈ (box b).interval, ∃ y, (box b).forward t ht y = x
  aAZ : ∀ b c t ht hc x y,
    (box b).forward t ht x = (box c).forward t hc y →
    ∀ s hs hs', (box b).forward s hs x = (box c).forward s hs' y
abbrev uO.point (F : uO) :=
  Σ t : ℝ, (F.slice t).carrier
instance uO.ae13 (F : uO) :
    Qc F.point := F.esJ
noncomputable def uO.scalar
    (F : uO) (p : F.point) : ℝ :=
  (F.connection p.1).aF p.2
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
universe v
namespace PoincareMT.Generalized.asS
theorem u6S
    {K : mO}
    {E : Type v} [Qh E] [Qm ℝ E]
    (D : ayA K)
    {U : Set D.Point} (hU : IsOpen U) {f : D.Point → E}
    (hf : Qg (𝓡∂ 1) 𝓘(ℝ, E) ∞ f U)
    (t : D.Point) (ht : t ∈ U) :
    Qy (fun s => f (D.aD4 s))
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t (D.apD t))
      K.domain t.val := by
  have hF : Qf (𝓡∂ 1) 𝓘(ℝ, E) f (D.aD4 t.val) := by
    simpa only [D.eOO] using
      ((hf t ht).contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by simp)
  have hR : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 1) D.aD4 K.domain t.val :=
    D.dBt.mdifferentiableOn (by simp) t.val t.property
  have h := (hF.hasMFDerivAt.comp_hasMFDerivWithinAt t.val
    hR.hasMFDerivWithinAt).hasFDerivWithinAt.hasDerivWithinAt
  change Qy (fun s => f (D.aD4 s))
    (mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f (D.aD4 t.val)
      (mfderivWithin 𝓘(ℝ) (𝓡∂ 1) D.aD4 K.domain t.val 1)) K.domain t.val at h
  rwa [D.oNZ, D.eOO] at h
theorem u6N
    {K : mO}
    {E : Type v} [Qh E] [Qm ℝ E]
    (D : ayA K)
    {U : Set D.Point} (hU : IsOpen U) {f : D.Point → E}
    (hf : Qg (𝓡∂ 1) 𝓘(ℝ, E) ∞ f U)
    (hz : ∀ t ∈ U, mfderiv (𝓡∂ 1) 𝓘(ℝ, E) f t
      (D.apD t) = 0)
    (a b : D.Point) (hab : a.val ≤ b.val)
    (acW : ∀ t : D.Point, a.val ≤ t.val → t.val ≤ b.val → t ∈ U) :
    f a = f b := by
  have hsubset : Icc a.val b.val ⊆ K.domain := K.ordConnected.out a.property b.property
  have hd (s : ℝ) (hs : s ∈ Icc a.val b.val) :
      HasFDerivWithinAt (fun s => f (D.aD4 s)) (0 : ℝ →L[ℝ] E)
        (Icc a.val b.val) s := by
    let t : D.Point := ⟨s, hsubset hs⟩
    have ht : t ∈ U := acW t hs.1 hs.2
    have h := u6S D hU hf t ht
    rw [hz t ht] at h
    simpa using (h.mono hsubset).hasFDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hd
    (fun _ _ => by simp) (convex_Icc a.val b.val) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have he : f (D.aD4 b.val) - f (D.aD4 a.val) = 0 :=
    norm_le_zero_iff.mp (by simpa only [zero_mul] using h)
  simpa only [D.eOO] using (sub_eq_zero.mp he).symm
end PoincareMT.Generalized.asS
end
section
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
def mC (g : RiemannianMetric n M) [T3Space M] : Prop :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  letI : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  Qw M
noncomputable def b1W {J : Set ℝ} (F : bY n M J)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ s in a..b,
    (F.metric s).inner (γ s)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ s 1)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ s 1)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
namespace Poincare.Geometry.bY.ad8
open PoincareMT
theorem fkA
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M]
    [Qe (𝓡 n) ∞ M] [T3Space M]
    (g : RiemannianMetric n M) (x y : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Qn (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    edist x y = g.edist x y := by
  rfl
end Poincare.Geometry.bY.ad8
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
variable {X : Type*} [MetricSpace X] {p : X}
theorem pkl (mK : ap7 p)
    (γ η : awm p) (r s : ℝ≥0) :
    Tendsto (fun L : ℝ => dist (ai6 γ (r * L)) (ai6 η (s * L)) / L)
      atTop (𝓝 (Real.sqrt (((r : ℝ) - s) ^ 2 + r * s * bMr γ η ^ 2))) := by
  by_cases hr : r = 0
  · subst r
    have heq : (fun L : ℝ =>
        dist (ai6 γ ((0 : ℝ≥0) * L)) (ai6 η (s * L)) / L) =ᶠ[atTop]
        fun _ => (s : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      simp only [NNReal.coe_zero, zero_mul, b6D]
      have hd := cm4 η le_rfl (mul_nonneg s.coe_nonneg hL.le)
      rw [b6D, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg s.coe_nonneg hL.le)] at hd
      rw [hd]
      exact mul_div_cancel_right₀ (s : ℝ) hL.ne'
    simpa only [NNReal.coe_zero, zero_sub, neg_sq, zero_mul, add_zero,
      Real.sqrt_sq s.coe_nonneg] using (tendsto_const_nhds.congr' heq.symm)
  by_cases hs : s = 0
  · subst s
    have heq : (fun L : ℝ =>
        dist (ai6 γ (r * L)) (ai6 η ((0 : ℝ≥0) * L)) / L) =ᶠ[atTop]
        fun _ => (r : ℝ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      simp only [NNReal.coe_zero, zero_mul, b6D]
      have hd := cm4 γ (mul_nonneg r.coe_nonneg hL.le) le_rfl
      rw [b6D, sub_zero, abs_of_nonneg (mul_nonneg r.coe_nonneg hL.le)] at hd
      rw [hd]
      exact mul_div_cancel_right₀ (r : ℝ) hL.ne'
    simpa only [NNReal.coe_zero, sub_zero, mul_zero, zero_mul, add_zero,
      Real.sqrt_sq r.coe_nonneg] using (tendsto_const_nhds.congr' heq.symm)
  obtain ⟨q, hq, hlim⟩ := lHV
    (ai6 γ) (ai6 η)
    ((b6D γ).trans (b6D η).symm)
    (fun a ha b hb => cm4 γ ha hb)
    (fun a ha b hb => cm4 η ha hb) (mK γ η)
  have hunit := (hlim 1 1 zero_lt_one zero_lt_one).2
  simp only [one_mul, mul_one, one_pow] at hunit
  have hD : bMr γ η = Real.sqrt (1 + 1 - 2 * q) :=
    tendsto_nhds_unique (evG mK γ η) hunit
  have d22 : bMr γ η ^ 2 = 2 - 2 * q := by
    rw [hD, Real.sq_sqrt (by linarith [hq.2])]
    ring
  have oA : ((r : ℝ) - s) ^ 2 + r * s * bMr γ η ^ 2 =
      (r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s * q := by rw [d22]; ring
  rw [oA]
  exact (hlim r s (by exact_mod_cast (pos_iff_ne_zero.mpr hr))
    (by exact_mod_cast (pos_iff_ne_zero.mpr hs))).2
def cBC (mK : ap7 p)
    (a b : ℝ≥0 × a3f p mK) : ℝ :=
  Real.sqrt (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2)
theorem wtG (mK : ap7 p)
    (a : ℝ≥0 × a3f p mK) : cBC mK a a = 0 := by
  simp [cBC]
theorem wtH (mK : ap7 p)
    (a b : ℝ≥0 × a3f p mK) :
    cBC mK a b = cBC mK b a := by
  unfold cBC
  rw [dist_comm a.2 b.2]
  congr 1
  ring
theorem lIC (mK : ap7 p)
    (γ η : awm p) (r s : ℝ≥0) :
    Tendsto (fun L : ℝ => dist (ai6 γ (r * L)) (ai6 η (s * L)) / L)
      atTop (𝓝 (cBC mK
        (r, byF mK γ) (s, byF mK η))) := by
  simpa only [cBC, gDV] using
    pkl mK γ η r s
theorem wtI (mK : ap7 p)
    (a b c : ℝ≥0 × a3f p mK) :
    cBC mK a c ≤
      cBC mK a b + cBC mK b c := by
  obtain ⟨γ, hγ⟩ := dTB mK a.2
  obtain ⟨η, hη⟩ := dTB mK b.2
  obtain ⟨ζ, hζ⟩ := dTB mK c.2
  have hab := lIC mK γ η a.1 b.1
  have hbc := lIC mK η ζ b.1 c.1
  have hac := lIC mK γ ζ a.1 c.1
  simp only [hγ, hη, hζ, Prod.mk.eta] at hab hbc hac
  apply le_of_tendsto_of_tendsto hac (hab.add hbc)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hL.le
theorem pkm (mK : ap7 p)
    (a b : ℝ≥0 × a3f p mK) :
    |(a.1 : ℝ) - b.1| ≤ cBC mK a b := by
  rw [cBC, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg a.1.coe_nonneg b.1.coe_nonneg)
    (sq_nonneg _))
@[instance_reducible] def eaE (mK : ap7 p) :
    PseudoMetricSpace (ℝ≥0 × a3f p mK) where
  dist := cBC mK
  dist_self := wtG mK
  dist_comm := wtH mK
  dist_triangle := wtI mK
def AsymptoticCone (p : X) (mK : ap7 p) :=
  @SeparationQuotient (ℝ≥0 × a3f p mK)
    (eaE mK).toUniformSpace.toTopologicalSpace
instance ae69 (mK : ap7 p) :
    MetricSpace (AsymptoticCone p mK) := by
  letI := eaE mK
  exact SeparationQuotient.instMetricSpace
def b6C (mK : ap7 p)
    (a : ℝ≥0 × a3f p mK) : AsymptoticCone p mK :=
  @SeparationQuotient.mk (ℝ≥0 × a3f p mK)
    (eaE mK).toUniformSpace.toTopologicalSpace a
theorem eSU (mK : ap7 p)
    (a b : ℝ≥0 × a3f p mK) :
    dist (b6C mK a) (b6C mK b) =
      Real.sqrt (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2) := by
  let := eaE mK
  exact SeparationQuotient.dist_mk a b
theorem cBB (mK : ap7 p) :
    Function.Surjective (b6C mK) := by
  exact @SeparationQuotient.surjective_mk (ℝ≥0 × a3f p mK)
    (eaE mK).toUniformSpace.toTopologicalSpace
def alk (mK : ap7 p) :
    AsymptoticCone p mK → ℝ≥0 := by
  exact @SeparationQuotient.lift (ℝ≥0 × a3f p mK) ℝ≥0
    (eaE mK).toUniformSpace.toTopologicalSpace Prod.fst (fun a b hab => by
    apply NNReal.coe_injective
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    exact (pkm mK a b).trans_eq
      (@Inseparable.dist_eq_zero _ (eaE mK) a b hab))
theorem fkK (mK : ap7 p)
    (a : ℝ≥0 × a3f p mK) :
    alk mK (b6C mK a) = a.1 := rfl
theorem fkJ (mK : ap7 p) :
    LipschitzWith 1 (alk mK) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  obtain ⟨a, rfl⟩ := cBB mK a
  obtain ⟨b, rfl⟩ := cBB mK b
  simpa only [fkK, NNReal.dist_eq, NNReal.coe_one, one_mul,
    eSU, cBC] using
    pkm mK a b
theorem pkn (mK : ap7 p) (c : ℝ≥0)
    (a b : ℝ≥0 × a3f p mK) :
    cBC mK (c * a.1, a.2) (c * b.1, b.2) =
      c * cBC mK a b := by
  unfold cBC
  calc
    _ = Real.sqrt ((c : ℝ) ^ 2 *
        (((a.1 : ℝ) - b.1) ^ 2 + a.1 * b.1 * dist a.2 b.2 ^ 2)) := by
      congr 1
      push_cast
      ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.coe_nonneg]
def aGL (mK : ap7 p) (c : ℝ≥0) :
    AsymptoticCone p mK → AsymptoticCone p mK := by
  exact @SeparationQuotient.lift (ℝ≥0 × a3f p mK)
    (AsymptoticCone p mK)
    (eaE mK).toUniformSpace.toTopologicalSpace
    (fun a => b6C mK (c * a.1, a.2)) (fun a b hab => by
      apply dist_eq_zero.mp
      change cBC mK (c * a.1, a.2) (c * b.1, b.2) = 0
      rw [pkn]
      rw [show cBC mK a b = 0 from
        @Inseparable.dist_eq_zero _ (eaE mK) a b hab, mul_zero])
theorem ipj (mK : ap7 p) (c : ℝ≥0)
    (a : ℝ≥0 × a3f p mK) :
    aGL mK c (b6C mK a) =
      b6C mK (c * a.1, a.2) := rfl
theorem pjC (mK : ap7 p) (c : ℝ≥0)
    (a b : AsymptoticCone p mK) :
    dist (aGL mK c a) (aGL mK c b) =
      c * dist a b := by
  obtain ⟨a, rfl⟩ := cBB mK a
  obtain ⟨b, rfl⟩ := cBB mK b
  exact pkn mK c a b
theorem eaC (mK : ap7 p) (c : ℝ≥0)
    (a : AsymptoticCone p mK) :
    alk mK (aGL mK c a) =
      c * alk mK a := by
  obtain ⟨a, rfl⟩ := cBB mK a
  rfl
theorem pkb (mK : ap7 p)
    (γ η : awm p) (r s : ℝ≥0) :
    Tendsto (fun L : ℝ => dist (ai6 γ (r * L)) (ai6 η (s * L)) / L)
      atTop (𝓝 (dist
        (b6C mK (r, byF mK γ))
        (b6C mK (s, byF mK η)))) := by
  rw [eSU, gDV]
  exact pkl mK γ η r s
theorem pjR (mK : ap7 p)
    (r : ℝ≥0) (l k : a3f p mK) :
    dist (b6C mK (r, l))
      (b6C mK (0, k)) = r := by
  rw [eSU]
  simp only [NNReal.coe_zero, sub_zero, mul_zero, zero_mul, add_zero,
    Real.sqrt_sq r.coe_nonneg]
theorem wtJ (mK : ap7 p)
    (r s : ℝ≥0) (l : a3f p mK) :
    dist (b6C mK (r, l))
      (b6C mK (s, l)) = dist r s := by
  rw [eSU]
  simp [Real.sqrt_sq_eq_abs, NNReal.dist_eq]
theorem wtK (mK : ap7 p) :
    Isometry (fun l : a3f p mK => b6C mK (1, l)) := by
  apply isometry_iff_dist_eq.mpr
  intro l k
  rw [eSU]
  simp [Real.sqrt_sq, dist_nonneg]
theorem pj8 (mK : ap7 p) :
    Qp (b6C mK) := by
  apply continuous_iff_continuous_dist.mpr
  simp only [eSU]
  fun_prop
theorem wtL [ProperSpace X]
    (mK : ap7 p) (R : ℝ≥0) :
    Qq (b6C mK ''
      (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (a3f p mK)))) :=
  (isCompact_Icc.prod isCompact_univ).image (pj8 mK)
theorem pko [ProperSpace X]
    (mK : ap7 p) (R : ℝ≥0) :
    Qq {a : AsymptoticCone p mK | alk mK a ≤ R} := by
  have heq : {a : AsymptoticCone p mK | alk mK a ≤ R} =
      b6C mK ''
        (Icc (0 : ℝ≥0) R ×ˢ (univ : Set (a3f p mK))) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, rfl⟩ := cBB mK a
      exact ⟨b, ⟨⟨zero_le, ha⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact hb.1.2
  rw [heq]
  exact wtL mK R
end Poincare.air.alU
end
end
section
noncomputable section
open Set Filter
open scoped Topology NNReal
namespace Poincare.air.alU
open Splitting (bMq)
variable {X : Type*} [MetricSpace X] {p : X}
theorem pks (mK : ap7 p)
    (γ η : awm p) :
    AntitoneOn (fun L : ℝ => dist (ai6 γ L) (ai6 η L) / L) (Ioi 0) := by
  intro r hr L hL hrL
  change 0 < r at hr
  change 0 < L at hL
  have h := mK γ η L L hL hL r ⟨hr.le, hrL⟩ r ⟨hr.le, hrL⟩
  have heq : r ^ 2 + r ^ 2 - 2 * r * r *
      bMq (ai6 γ) (ai6 η) L L =
      (r * (dist (ai6 γ L) (ai6 η L) / L)) ^ 2 := by
    unfold bMq
    field_simp [hL.ne']
    ring
  rw [heq] at h
  apply (le_div_iff₀ hr).mpr
  have hnonneg := mul_nonneg hr.le
    (div_nonneg (dist_nonneg (x := ai6 γ L) (y := ai6 η L)) hL.le)
  nlinarith [dist_nonneg (x := ai6 γ r) (y := ai6 η r)]
theorem pkr (mK : ap7 p)
    (γ η : awm p) {L : ℝ} (hL : 0 < L) :
    bMr γ η ≤ dist (ai6 γ L) (ai6 η L) / L := by
  apply le_of_tendsto (evG mK γ η)
  filter_upwards [eventually_ge_atTop L] with r hr
  exact pks mK γ η hL (hL.trans_le hr) hr
theorem wtU (mK : ap7 p) :
    Qp (fun q : awm p × awm p =>
      bMr q.1 q.2) := by
  have h : Qp (fun q : awm p × awm p =>
      byF mK q.1) :=
    (jMr mK).comp continuous_fst
  have h' : Qp (fun q : awm p × awm p =>
      byF mK q.2) :=
    (jMr mK).comp continuous_snd
  simpa only [gDV] using h.dist h'
theorem wtV [ProperSpace X]
    (mK : ap7 p) :
    TendstoUniformly
      (fun L : ℝ => fun q : awm p × awm p =>
        dist (ai6 q.1 L) (ai6 q.2 L) / L)
      (fun q => bMr q.1 q.2) atTop := by
  let F := fun L : ℝ => fun q : awm p × awm p =>
    dist (ai6 q.1 (max L 1)) (ai6 q.2 (max L 1)) / max L 1
  have hcont (L : ℝ) : Qp (F L) := by
    have h₁ : Qp (fun q : awm p × awm p =>
        q.1.1 (max L 1).toNNReal) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
    have h₂ : Qp (fun q : awm p × awm p =>
        q.2.1 (max L 1).toNNReal) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    exact (h₁.dist h₂).div_const _
  have hanti : Antitone F := by
    intro a b hab q
    dsimp only [F]
    exact pks mK q.1 q.2
      (zero_lt_one.trans_le (le_max_right a 1)) (zero_lt_one.trans_le (le_max_right b 1))
      (max_le_max_right 1 hab)
  have hpoint (q : awm p × awm p) :
      Tendsto (fun L => F L q) atTop (𝓝 (bMr q.1 q.2)) := by
    apply (evG mK q.1 q.2).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    simp only [F, max_eq_left hL]
  have huni := Antitone.tendstoUniformly_of_forall_tendsto hcont hanti
    (wtU mK) hpoint
  rw [Metric.tendstoUniformly_iff] at huni ⊢
  intro ε hε
  filter_upwards [huni ε hε, eventually_ge_atTop (1 : ℝ)] with L hL ie8 q
  simpa only [F, max_eq_left ie8] using hL q
theorem wtW [ProperSpace X]
    (mK : ap7 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ γ η : awm p,
      0 ≤ dist (ai6 γ L) (ai6 η L) / L - bMr γ η ∧
      dist (ai6 γ L) (ai6 η L) / L - bMr γ η < ε := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp (wtV mK)) ε hε)
  refine ⟨max L₀ 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro L hL γ η
  have alq : 0 < L := (lt_max_of_lt_right zero_lt_one).trans_le hL
  refine ⟨sub_nonneg.mpr (pkr
    mK γ η alq), ?_⟩
  have h := hL₀ L ((le_max_left L₀ 1).trans hL) (γ, η)
  rw [Real.dist_eq, abs_sub_comm] at h
  exact (le_abs_self _).trans_lt h
end Poincare.air.alU
end
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem jLQ
    (F : bY n M J) {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (x : M) (v : Qb (𝓡 n) x)
    (m5 : ∀ t ∈ Icc a b, 0 ≤ (F.connection t).e4 x v v) :
    AntitoneOn (fun t => (F.metric t).inner x v v) (Icc a b) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      Qj (fun s => (F.metric s).inner x v v)
        (-2 * (F.connection t).e4 x v v) t :=
    (F.equation t (interior_subset (hJ ht)) x v v).hasDerivAt
      (mem_interior_iff_mem_nhds.mp (hJ ht))
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (m5 t (interior_subset ht))
theorem ph2
    (F : bY n M J) {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (x : M) (v : Qb (𝓡 n) x)
    (m5 : ∀ τ ∈ Icc a b, 0 ≤ (F.connection τ).e4 x v v)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (F.metric t).cV x v ≤ (F.metric s).cV x v :=
  Real.sqrt_le_sqrt (F.jLQ hJ x v m5 hs ht hst)
theorem c2c
    (F : bY n M J) {a b : ℝ} (hJ : Icc a b ⊆ interior J)
    (p : M) (r : ℝ) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (m5 : ∀ τ ∈ Icc a b, ∀ x ∈ (F.metric s).ball p r,
      ∀ v : Qb (𝓡 n) x, 0 ≤ (F.connection τ).e4 x v v) :
    (F.metric s).ball p r ⊆ (F.metric t).ball p r := by
  simpa only [one_mul] using
    RiemannianMetric.dxi
      (F.metric s) (F.metric t) p r 1 zero_lt_one (by
        intro x hx v
        simpa only [one_mul] using F.ph2 hJ x v
          (fun τ hτ => m5 τ hτ x hx v) hs ht hst)
end PoincareMT.bY
end
section
set_option maxHeartbeats 1600000
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.bY.Local
theorem vTd {n : ℕ} {M : Type u}
    [Qc M] [T2Space M] [SecondCountableTopology M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Nonempty (aO g) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) : ℝ :=
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) +
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (Z y) (X y)) x (Y x) -
    mvfderiv (𝓡 n) (fun y ↦ g.inner y (X y) (Y y)) x (Z x) +
    g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) -
    g.inner x (Y x) (VectorField.mlieBracket (𝓡 n) X Z x) -
    g.inner x (X x) (VectorField.mlieBracket (𝓡 n) Y Z x)
  have hpair {Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      Qf (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ g.inner y (Y y) (Z y)) x :=
    hY.inner_bundle hZ
  have vTe {X Y Z Z' : (x : M) → Qb (𝓡 n) x} {x : M}
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x)
      (hZ' : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z') x) :
      K X Y (Z + Z') x = K X Y Z x + K X Y Z' x := by
    simp only [K, Pi.add_apply, map_add, add_apply,
      mvfderiv_fun_add (hpair hY hZ) (hpair hY hZ'),
      mvfderiv_fun_add (hpair hZ hX) (hpair hZ' hX),
      VectorField.mlieBracket_add_right hZ hZ']
    ring
  have vTf {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M} {f : M → ℝ}
      (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      K X Y (f • Z) x = f x * K X Y Z x := by
    simp only [K, Pi.smul_apply', map_smul, smul_apply, smul_eq_mul,
      VectorField.mlieBracket_smul_right hf hZ, map_add, add_apply,
      mvfderiv_fun_mul hf (hpair hY hZ), mvfderiv_fun_mul hf (hpair hZ hX)]
    simp only [g.symm x]
    ring
  have vTg {X X' Y Z : (x : M) → Qb (𝓡 n) x} {x : M}
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hX' : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X') x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      K (X + X') Y Z x = K X Y Z x + K X' Y Z x := by
    simp only [K, Pi.add_apply, map_add, add_apply,
      mvfderiv_fun_add (hpair hZ hX) (hpair hZ hX'),
      mvfderiv_fun_add (hpair hX hY) (hpair hX' hY),
      VectorField.mlieBracket_add_left hX hX']
    ring
  have vTh {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M} {f : M → ℝ}
      (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      K (f • X) Y Z x = f x * K X Y Z x := by
    simp only [K, Pi.smul_apply', map_smul, smul_apply, smul_eq_mul,
      VectorField.mlieBracket_smul_left hf hX, map_add, add_apply,
      mvfderiv_fun_mul hf (hpair hZ hX), mvfderiv_fun_mul hf (hpair hX hY)]
    simp only [g.symm x]
    ring
  have vTi {X Y Y' Z : (x : M) → Qb (𝓡 n) x} {x : M}
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hY' : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y') x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      K X (Y + Y') Z x = K X Y Z x + K X Y' Z x := by
    simp only [K, Pi.add_apply, map_add, add_apply,
      mvfderiv_fun_add (hpair hY hZ) (hpair hY' hZ),
      mvfderiv_fun_add (hpair hX hY) (hpair hX hY'),
      VectorField.mlieBracket_add_right hY hY', VectorField.mlieBracket_add_left hY hY']
    ring
  have vTj {X Y Z : (x : M) → Qb (𝓡 n) x} {x : M} {f : M → ℝ}
      (hf : Qf (𝓡 n) 𝓘(ℝ, ℝ) f x)
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      K X (f • Y) Z x = f x * K X Y Z x +
        2 * mvfderiv (𝓡 n) f x (X x) * g.inner x (Y x) (Z x) := by
    simp only [K, Pi.smul_apply', map_smul, smul_apply, smul_eq_mul,
      VectorField.mlieBracket_smul_left hf hY, VectorField.mlieBracket_smul_right hf hY,
      map_add, add_apply, mvfderiv_fun_mul hf (hpair hY hZ),
      mvfderiv_fun_mul hf (hpair hX hY)]
    simp only [g.symm x]
    ring
  have hswap (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) :
      K X Y Z x - K Y X Z x =
        2 * g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) (Z x) := by
    have h₁ : (fun y ↦ g.inner y (X y) (Z y)) =
        (fun y ↦ g.inner y (Z y) (X y)) := funext fun y ↦ g.symm y _ _
    have h₂ : (fun y ↦ g.inner y (Y y) (X y)) =
        (fun y ↦ g.inner y (X y) (Y y)) := funext fun y ↦ g.symm y _ _
    have h₃ : (fun y ↦ g.inner y (Z y) (Y y)) =
        (fun y ↦ g.inner y (Y y) (Z y)) := funext fun y ↦ g.symm y _ _
    simp only [K]
    rw [h₁, h₂, h₃, VectorField.mlieBracket_swap_apply]
    simp only [map_neg, neg_apply, g.symm x]
    ring
  have lV (X Y Z : (x : M) → Qb (𝓡 n) x) (x : M) :
      K X Y Z x + K X Z Y x =
        2 * mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) := by
    have h₁ : (fun y ↦ g.inner y (Z y) (X y)) =
        (fun y ↦ g.inner y (X y) (Z y)) := funext fun y ↦ g.symm y _ _
    have h₂ : (fun y ↦ g.inner y (X y) (Z y)) =
        (fun y ↦ g.inner y (Z y) (X y)) := funext fun y ↦ g.symm y _ _
    have h₃ : (fun y ↦ g.inner y (X y) (Y y)) =
        (fun y ↦ g.inner y (Y y) (X y)) := funext fun y ↦ g.symm y _ _
    have h₄ : (fun y ↦ g.inner y (Z y) (Y y)) =
        (fun y ↦ g.inner y (Y y) (Z y)) := funext fun y ↦ g.symm y _ _
    have hb₁ : VectorField.mlieBracket (𝓡 n) X Y x =
        -VectorField.mlieBracket (𝓡 n) Y X x := VectorField.mlieBracket_swap_apply
    have hb₂ : VectorField.mlieBracket (𝓡 n) X Z x =
        -VectorField.mlieBracket (𝓡 n) Z X x := VectorField.mlieBracket_swap_apply
    have hb₃ : VectorField.mlieBracket (𝓡 n) Z Y x =
        -VectorField.mlieBracket (𝓡 n) Y Z x := VectorField.mlieBracket_swap_apply
    simp only [K]
    rw [h₁, h₂, h₃, h₄, hb₁, hb₂, hb₃]
    simp only [map_neg, neg_apply, g.symm x]
    ring
  let B (Y : (x : M) → Qb (𝓡 n) x) (x : M)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ :=
    TensorialAt.mkHom₂ (fun X Z ↦ K X Y Z x) x
      (fun Z hZ ↦
        { smul := fun hf hX ↦ by simpa [smul_eq_mul] using vTh hf hX hY hZ
          add := fun hX hX' ↦ vTg hX hX' hY hZ })
      (fun X hX ↦
        { smul := fun hf hZ ↦ by simpa [smul_eq_mul] using vTf hf hX hY hZ
          add := fun hZ hZ' ↦ vTe hX hY hZ hZ' })
  have hginv (x : M) : (g.inner x).IsInvertible := by
    let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
      VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) x
    have hinj : Function.Injective (g.inner x).toLinearMap := by
      intro a b hab
      apply ext_inner_right ℝ
      intro c
      exact congrArg (fun L : Qb (𝓡 n) x →L[ℝ] ℝ ↦ L c) hab
    have hdim : Module.finrank ℝ (Qb (𝓡 n) x) =
        Module.finrank ℝ (Qb (𝓡 n) x →L[ℝ] ℝ) := by
      calc
        _ = Module.finrank ℝ (Module.Dual ℝ (Qb (𝓡 n) x)) :=
          Subspace.dual_finrank_eq.symm
        _ = _ := (LinearMap.toContinuousLinearMap :
          (Qb (𝓡 n) x →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
            (Qb (𝓡 n) x →L[ℝ] ℝ)).finrank_eq
    exact ⟨((g.inner x).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, rfl⟩
  let A (Y : (x : M) → Qb (𝓡 n) x) (x : M) :
      Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
    if hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x then
      (1 / 2 : ℝ) • (g.inner x).inverse.comp (B Y x hY)
    else 0
  have hA (X Y Z : (x : M) → Qb (𝓡 n) x) {x : M}
      (hX : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
      (hY : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x)
      (hZ : Qf (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Z) x) :
      g.inner x (A Y x (X x)) (Z x) = (1 / 2 : ℝ) * K X Y Z x := by
    simp only [A, dif_pos hY, smul_apply, map_smul, smul_eq_mul,
      ContinuousLinearMap.comp_apply]
    rw [(hginv x).self_apply_inverse]
    congr 1
    exact TensorialAt.mkHom₂_apply _ _ hX hZ
  let cov : CovariantDerivative (𝓡 n) (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    { toFun := A
      isCovariantDerivativeOnUniv := by
        constructor
        · intro Y Y' x hY hY' hx
          apply ContinuousLinearMap.ext
          intro u
          apply ext_inner_right ℝ
          intro v
          have hX := FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) u
          have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) v
          have hsum := hA (FiberBundle.extend _ u) (Y + Y')
            (FiberBundle.extend _ v) hX (mdifferentiableAt_add_section hY hY') hZ
          have hleft := hA (FiberBundle.extend _ u) Y (FiberBundle.extend _ v) hX hY hZ
          have hright := hA (FiberBundle.extend _ u) Y' (FiberBundle.extend _ v) hX hY' hZ
          simp only [FiberBundle.extend_apply_self] at hsum hleft hright
          change g.inner x (A (Y + Y') x u) v = g.inner x ((A Y x + A Y' x) u) v
          simp only [add_apply, map_add]
          rw [hsum, hleft, hright, vTi hX hY hY' hZ]
          ring
        · intro Y f x hY hf hx
          apply ContinuousLinearMap.ext
          intro u
          apply ext_inner_right ℝ
          intro v
          have hX := FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) u
          have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n)
            (Qa ℝ (Fin n)) v
          have hsf := hA (FiberBundle.extend _ u) (f • Y)
            (FiberBundle.extend _ v) hX (hf.smul_section hY) hZ
          have hinner := hA (FiberBundle.extend _ u) Y (FiberBundle.extend _ v) hX hY hZ
          simp only [FiberBundle.extend_apply_self] at hsf hinner
          change g.inner x (A (f • Y) x u) v =
            g.inner x ((f x • A Y x + (mvfderiv (𝓡 n) f x).smulRight (Y x)) u) v
          simp only [add_apply, map_add]
          rw [hsf, vTj hf hX hY hZ]
          simp only [ContinuousLinearMap.smulRight_apply, smul_apply, map_smul, smul_eq_mul]
          rw [hinner]
          simp only [FiberBundle.extend_apply_self]
          ring }
  refine ⟨{
    connection := cov
    smooth := ?_
    aTg := ?_
    a7t := ?_ }⟩
  · refine ⟨⟨?_⟩⟩
    intro Y hY
    have hY' : Qg (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) Set.univ := by
      intro x hx
      exact (hY x hx).of_le (by simp)
    exact bY.Local.g8a g A hA isOpen_univ Y hY'
  · apply cov.torsion_eq_zero_iff.mpr
    intro X Y x hX hY
    apply ext_inner_right ℝ
    intro v
    let Z := FiberBundle.extend (Qa ℝ (Fin n)) v
    have hZ := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
    have hZx : Z x = v := FiberBundle.extend_apply_self (Qa ℝ (Fin n)) v
    have e9C := hA X Y Z hX hY hZ
    have g8j := hA Y X Z hY hX hZ
    rw [hZx] at e9C g8j
    change g.inner x (A Y x (X x) - A X x (Y x)) v =
      g.inner x (VectorField.mlieBracket (𝓡 n) X Y x) v
    simp only [map_sub, sub_apply]
    rw [e9C, g8j]
    have hs := hswap X Y Z x
    rw [hZx] at hs
    linarith only [hs]
  · apply (CovariantDerivative.isMetricCompatible_iff cov).mpr
    intro x X Y Z hX hY hZ
    change mvfderiv (𝓡 n) (fun y ↦ g.inner y (Y y) (Z y)) x (X x) =
      g.inner x (A Y x (X x)) (Z x) + g.inner x (Y x) (A Z x (X x))
    rw [hA X Y Z hX hY hZ, g.symm x (Y x) (A Z x (X x)), hA X Z Y hX hZ hY]
    linarith only [lV X Y Z x]
end PoincareMT.bY.Local
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem o4d (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (Y : (x : M) → Qb (𝓡 n) x)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))) ∞
      (fun x ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n))
        x (D.connection Y x)) U := by
  apply bY.Local.g8a g (fun Y x ↦ D.connection Y x)
    ?_ hU Y hY
  intro X Y Z x hX hY hZ
  have hk := D.eRv X Y Z hX hY hZ
  linarith only [hk]
theorem baN (D : aO g)
    {U : Set M} (hU : IsOpen U)
    (X Y : (x : M) → Qb (𝓡 n) x)
    (hX : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (T% (fun x ↦ D.connection Y x (X x))) U := by
  exact (D.o4d hU Y hY).clm_bundle_apply hX
end PoincareMT.aO
end
section
namespace PoincareMT.anS
open Filter MeasureTheory Set
theorem vVh
    {E : Type*} [Qh E] [Qm ℝ E] [Qw E]
    {f : ℝ → E} {a b t : ℝ} (hf : Qi f (Ico a b))
    (ht : t ∈ Ico a b) :
    Qy (fun u => ∫ s in a..u, f s) (f t) (Ico a b) t := by
  obtain ⟨c, htc, hcb⟩ := exists_between ht.2
  have hsub : Icc a c ⊆ Ico a b := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_lt hcb⟩
  have hfc : Qi f (Icc a c) := hf.mono hsub
  have hft : Qi f (Icc a t) :=
    hfc.mono (Icc_subset_Icc le_rfl htc.le)
  have o5Z : t ∈ Icc a c := ⟨ht.1, htc.le⟩
  letI : Fact (t ∈ Icc a c) := ⟨o5Z⟩
  have hderiv :
      Qy (fun u => ∫ s in a..u, f s) (f t) (Icc a c) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (hft.intervalIntegrable_of_Icc ht.1)
      (hfc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hfc t o5Z)
  apply hderiv.mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htc)] with s hs hsc
  exact ⟨hs.1, hsc.le⟩
universe u
open scoped Manifold ContDiff
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
theorem vSH
    {g₀ : RiemannianMetric n M} {g : ℝ → RiemannianMetric n M}
    {h : ℝ → ∀ p : M, Qb (𝓡 n) p →
      Qb (𝓡 n) p → ℝ} {T : ℝ}
    (hcont : ∀ (p : M) (v w : Qb (𝓡 n) p),
      Qi (fun s ↦ h s p v w) (Ico 0 T))
    (hint : ∀ t ∈ Ico 0 T, ∀ (p : M)
      (v w : Qb (𝓡 n) p),
      (g t).inner p v w = g₀.inner p v w +
        ∫ s in (0 : ℝ)..t, h s p v w)
    {t : ℝ} (ht : t ∈ Ico 0 T) (p : M)
    (v w : Qb (𝓡 n) p) :
    Qy (fun s ↦ (g s).inner p v w)
      (h t p v w) (Ico 0 T) t := by
  have hd := (vVh (hcont p v w) ht).const_add
    (g₀.inner p v w)
  exact hd.congr_of_mem (fun s hs ↦ hint s hs p v w) ht
end PoincareMT.anS
end
section
open scoped BigOperators
namespace PoincareMT.bY.Local
theorem ika
    {X I B : Type*} [Qc X] [Fintype I] [Fintype B]
    {K : Set X} (hK : Qq K)
    (c : X → I → B → ℝ)
    (hc : ∀ i b, Qi (fun x => c x i b) K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, (∑ i, ∑ b, (c x i b) ^ 2) ≤ C := by
  let S : X → ℝ := fun x => ∑ i, ∑ b, (c x i b) ^ 2
  have hS : Qi S K := by
    unfold S
    apply continuousOn_finsetSum
    intro i hi
    apply continuousOn_finsetSum
    intro b hb
    exact (hc i b).pow 2
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hS
  refine ⟨max C₀ 0, le_max_right C₀ 0, ?_⟩
  intro x hx
  have hnorm : ‖S x‖ ≤ max C₀ 0 :=
    (hC₀ x hx).trans (le_max_left C₀ 0)
  exact (le_abs_self (S x)).trans hnorm
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle MeasureTheory Set
universe u v w
namespace PoincareMT.bY.Local
theorem lyx
    {n d : ℕ} {M : Type u} [Qc M] [T2Space M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {F : Type v} [Qh F] [Qm ℝ F]
    {E : M → Type w} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [Qc (TotalSpace F E)] [∀ x, Qc (E x)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E (𝓡 n)]
    (q : F ≃L[ℝ] Qa ℝ (Fin d))
    (s : Finset M) (φ : M → Qa ℝ (Fin n) → ℝ)
    (hφ : ∀ a ∈ s, Qp (φ a))
    (hφc : ∀ a ∈ s, Jc (φ a))
    (hφt : ∀ a ∈ s, tsupport (φ a) ⊆
      (chartAt (Qa ℝ (Fin n)) a).target)
    (hbase : ∀ a ∈ s, (chartAt (Qa ℝ (Fin n)) a).source ⊆
      (trivializationAt F E a).baseSet)
    (hcover : ∀ x : M, ∃ a ∈ s,
      x ∈ (chartAt (Qa ℝ (Fin n)) a).source ∧
      φ a (chartAt (Qa ℝ (Fin n)) a x) = 1) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
    let c := chartAt (Qa ℝ (Fin n))
    let e := trivializationAt F E
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Set ℝ), Qq J →
      ∀ v : (t : ℝ) → (x : M) → E x,
      Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, F)) ∞
        (fun p : ℝ × M => TotalSpace.mk' F p.2 (v p.1 p.2)) (J ×ˢ Set.univ) →
      let f : M → Fin d → ℝ × Qa ℝ (Fin n) → ℝ :=
        fun a i p => q ((e a) (TotalSpace.mk' F
          ((c a).symm p.2) (v p.1 ((c a).symm p.2)))).2 i
      let energy : ℝ → ℝ :=
        fun t => ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
      Qi energy J ∧
      (∀ t ∈ J, 0 ≤ energy t) ∧
      (∀ t ∈ J, energy t = 0 ↔ ∀ x : M, v t x = 0) ∧
      (∀ t ∈ interior J, Qj energy
        (∑ a ∈ s, ∑ i, ∫ z, 2 * φ a z ^ 2 * f a i (t, z) *
          fderiv ℝ (f a i) (t, z) (1, 0)) t) ∧
      (∀ t ∈ J, ∀ a ∈ s,
        (∫ z in tsupport (φ a), ∑ i, (f a i (t, z)) ^ 2) ≤ C * energy t) := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let c (a : M) := chartAt (Qa ℝ (Fin n)) a
  let e := trivializationAt F E
  let L (a : M) : Set (Qa ℝ (Fin n)) := {z | φ a z = 1}
  have hLs (a : M) : L a ⊆ tsupport (φ a) := by
    intro z hz
    apply subset_closure
    change φ a z ≠ 0
    rw [show φ a z = 1 from hz]
    exact one_ne_zero
  have hLc (a : M) (ha : a ∈ s) : Qq (L a) :=
    (hφc a ha).of_isClosed_subset (isClosed_eq (hφ a ha) continuous_const) (hLs a)
  obtain ⟨C, hC0, hC⟩ := vNr q s
    (fun a => tsupport (φ a)) L φ hφc hφt hLc
    (fun a ha => (hLs a).trans (hφt a ha)) hφ hφc hφt
    (fun _ _ _ hz => hz) hbase (fun _ _ x _ => by
      obtain ⟨b, hb, hx, hone⟩ := hcover x
      exact ⟨b, hb, c b x, hone, (c b).left_inv hx⟩)
  refine ⟨C, hC0, ?_⟩
  intro J hJ v hv
  let f : M → Fin d → ℝ × Qa ℝ (Fin n) → ℝ :=
    fun a i p => q ((e a) (TotalSpace.mk' F
      ((c a).symm p.2) (v p.1 ((c a).symm p.2)))).2 i
  let energy : ℝ → ℝ :=
    fun t => ∑ a ∈ s, ∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2
  have hf (a : M) (ha : a ∈ s) (i : Fin d) :
      Qk ℝ ∞ (f a i) (J ×ˢ (c a).target) :=
    by
      dsimp [f, c, e]
      convert (EuclideanSpace.proj i).contDiff.comp_contDiffOn
        (bvS q v hv a (hbase a ha)) using 1
      rfl
  have sO (a : M) (ha : a ∈ s) (i : Fin d) (t : ℝ) (ht : t ∈ J) :
      Qi (fun z => f a i (t, z)) (c a).target :=
    (hf a ha i).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun z hz => ⟨ht, hz⟩)
  have hnonneg (t : ℝ) (a : M) (i : Fin d) :
      0 ≤ ∫ z, (φ a z * f a i (t, z)) ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  have cN8 (a : M) (ha : a ∈ s) (i : Fin d) (t : ℝ) (ht : t ∈ J) :
      Integrable (fun z => (φ a z * f a i (t, z)) ^ 2) := by
    have aqO : Qp (fun z => φ a z * f a i (t, z)) :=
      ((hφ a ha).continuousOn.mul (sO a ha i t ht)).continuous_of_tsupport_subset
        (c a).open_target (tsupport_mul_subset_left.trans (hφt a ha))
    have hsupport : tsupport (fun z => (φ a z * f a i (t, z)) ^ 2) ⊆
        tsupport (φ a) := by
      apply closure_mono
      intro z hz
      by_contra hzφ
      apply hz
      change (φ a z * f a i (t, z)) ^ 2 = 0
      rw [Function.notMem_support.mp hzφ, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    have hcompact : Jc (fun z => (φ a z * f a i (t, z)) ^ 2) :=
      (hφc a ha).of_isClosed_subset (isClosed_tsupport _) hsupport
    apply (aqO.pow 2).integrable_of_hasCompactSupport
    exact hcompact
  change Qi energy J ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_finsetSum s (fun a ha => continuousOn_finsetSum Finset.univ
      (fun i _ => lyy hJ (c a).open_target
        (hf a ha i).continuousOn (hφ a ha) (hφc a ha) (hφt a ha)))
  · intro t _
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun i _ => hnonneg t a i))
  · intro t ht
    constructor
    · intro hzero x
      have hsum (a : M) (ha : a ∈ s) :
          (∑ i, ∫ z, (φ a z * f a i (t, z)) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun a _ => Finset.sum_nonneg (fun i _ => hnonneg t a i))).mp hzero a ha
      have xO (a : M) (ha : a ∈ s) (i : Fin d) :
          (∫ z, (φ a z * f a i (t, z)) ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnonneg t a i)).mp
          (hsum a ha) i (Finset.mem_univ i)
      obtain ⟨a, ha, hx, hone⟩ := hcover x
      have ajO : q ((e a) (TotalSpace.mk' F x (v t x))).2 = 0 := by
        ext i
        have hval := (jGP (c a).open_target
          (sO a ha i t ht) (hφ a ha) (hφc a ha) (hφt a ha)).mp
          (xO a ha i) (c a x)
        dsimp only [f] at hval
        rw [(c a).left_inv hx, hone, one_mul] at hval
        exact hval
      have vNv := q.injective (ajO.trans q.map_zero.symm)
      apply ((e a).linearEquivAt ℝ x (hbase a ha hx)).injective
      rw [map_zero]
      exact vNv
    · intro hzero
      have aqO (a : M) (ha : a ∈ s) (i : Fin d) (z : Qa ℝ (Fin n)) :
          φ a z * f a i (t, z) = 0 := by
        by_cases hz : z ∈ tsupport (φ a)
        · have hx := hbase a ha ((c a).map_target (hφt a ha hz))
          have as4 : ((e a) (TotalSpace.mk' F ((c a).symm z) (0 : E ((c a).symm z)))).2 = 0 :=
            ((e a).linearEquivAt ℝ ((c a).symm z) hx).map_zero
          dsimp only [f]
          rw [hzero, as4, q.map_zero]
          simp
        · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro i _
      have hfun : (fun z => (φ a z * f a i (t, z)) ^ 2) = fun _ => 0 := by
        funext z
        rw [aqO a ha i z, zero_pow (by decide : 2 ≠ 0)]
      rw [hfun, integral_zero]
  · intro t ht
    apply HasDerivAt.fun_sum
    intro a ha
    apply HasDerivAt.fun_sum
    intro i _
    exact lyA isOpen_interior (c a).open_target
      (((hf a ha i).mono (Set.prod_mono interior_subset subset_rfl)).of_le
        (show (1 : ℕ∞ω) ≤ ∞ by simp)) (hφ a ha) (hφc a ha) (hφt a ha) ht
  · intro t ht a ha
    have adi : Qp (fun x => TotalSpace.mk' F x (v t x)) :=
      hv.continuousOn.comp_continuous (.prodMk_right t) (fun x => ⟨ht, mem_univ x⟩)
    have hbound := hC (v t) adi a ha
    change (∫ z in tsupport (φ a), ∑ i, (f a i (t, z)) ^ 2) ≤
      C * (∑ b ∈ s, ∫ z, φ b z ^ 2 * ∑ i, (f b i (t, z)) ^ 2) at hbound
    have zQ : (∑ b ∈ s, ∫ z, φ b z ^ 2 * ∑ i, (f b i (t, z)) ^ 2) = energy t := by
      apply Finset.sum_congr rfl
      intro b hb
      calc
        (∫ z, φ b z ^ 2 * ∑ i, (f b i (t, z)) ^ 2) =
            ∫ z, ∑ i, (φ b z * f b i (t, z)) ^ 2 := by
          apply integral_congr_ae
          filter_upwards with z
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          exact (mul_pow _ _ _).symm
        _ = ∑ i, ∫ z, (φ b z * f b i (t, z)) ^ 2 :=
          integral_finsetSum _ (fun i _ => cN8 b hb i t ht)
    rw [zQ] at hbound
    exact hbound
end PoincareMT.bY.Local
end
section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "FiberBilin" =>
  fun x : M => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ
structure dDc (g₀ : RiemannianMetric n M) where
  tensor : ∀ x : M, FiberBilin x
  symm : ∀ (x : M) (v w : Qb (𝓡 n) x),
    tensor x v w = tensor x w v
  small : ∀ (x : M) (v : Qb (𝓡 n) x),
    |tensor x v v| ≤ (1 / 2 : ℝ) * g₀.inner x v v
  smooth : Qr (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x (tensor x))
namespace dDc
variable {g₀ : RiemannianMetric n M} (P : dDc g₀)
theorem joL (x : M) (v : Qb (𝓡 n) x) :
    (1 / 2 : ℝ) * g₀.inner x v v ≤ g₀.inner x v v + P.tensor x v v := by
  have h := neg_le_of_abs_le (P.small x v)
  linarith
theorem positive (x : M) (v : Qb (𝓡 n) x) (hv : v ≠ 0) :
    0 < g₀.inner x v v + P.tensor x v v := by
  exact (mul_pos (by norm_num) (g₀.pos x v hv)).trans_le (P.joL x v)
noncomputable def metric : RiemannianMetric n M where
  inner x := g₀.inner x + P.tensor x
  symm x v w := by
    simp only [add_apply]
    rw [g₀.symm]
    exact congrArg (fun z => g₀.inner x w v + z) (P.symm x v w)
  pos x v hv := P.positive x v hv
  isVonNBounded x := by
    let c : ℝ := 1 / 2
    let L : Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
      (Real.sqrt c)⁻¹ • ContinuousLinearMap.id ℝ (Qb (𝓡 n) x)
    refine ((g₀.isVonNBounded x).image L).subset ?_
    intro v hv
    refine ⟨Real.sqrt c • v, ?_, ?_⟩
    · change g₀.inner x (Real.sqrt c • v) (Real.sqrt c • v) < 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : 0 ≤ c)]
      exact (P.joL x v).trans_lt hv
    · change (Real.sqrt c)⁻¹ • (Real.sqrt c • v) = v
      rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < c)),
        one_smul]
  contMDiff := g₀.contMDiff.add_section P.smooth
@[simp] theorem do4 (x : M) (v w : TangentSpace (𝓡 n) x) :
    P.metric.inner x v w = g₀.inner x v w + P.tensor x v w := rfl
end dDc
noncomputable def dDc.zero (g₀ : RiemannianMetric n M) :
    dDc g₀ where
  tensor := fun _ => 0
  symm := by simp
  small := by
    intro x v
    simp only [zero_apply, abs_zero]
    by_cases hv : v = 0
    · simp [hv]
    · exact (mul_pos (by norm_num) (g₀.pos x v hv)).le
  smooth := by
    change Qr (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (Bundle.zeroSection (E →L[ℝ] E →L[ℝ] ℝ) (fun x : M => FiberBilin x))
    exact Bundle.contMDiff_zeroSection ℝ _
@[simp] theorem dDc.ae4t
    (g₀ : RiemannianMetric n M) :
    (dDc.zero g₀).metric = g₀ := by
  have hinner : ∀ (x : M) (v w : Qb (𝓡 n) x),
      (dDc.zero g₀).metric.inner x v w = g₀.inner x v w := by
    intro x v w
    change g₀.inner x v w + (0 : FiberBilin x) v w = g₀.inner x v w
    simp
  cases h₁ : (dDc.zero g₀).metric
  cases h₂ : g₀
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  simpa only [h₁, h₂] using hinner x v w
structure lB4 (g₀ : RiemannianMetric n M) (J : Set ℝ) where
  tensor : ℝ → ∀ x : M, FiberBilin x
  symm : ∀ (t : ℝ) (x : M) (v w : Qb (𝓡 n) x),
    tensor t x v w = tensor t x w v
  small : ∀ (t : ℝ) (x : M) (v : Qb (𝓡 n) x),
    |tensor t x v v| ≤ (1 / 2 : ℝ) * g₀.inner x v v
  cgU : ∀ t : ℝ,
    Qr (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x (tensor t x))
  aoa : RiemannianMetric.ahF
      (fun t => dDc.metric
        ({ tensor := tensor t
           symm := symm t
           small := small t
           smooth := cgU t } : dDc g₀)) J
  ae4u : ∀ (x : M) (v w : Qb (𝓡 n) x),
    tensor 0 x v w = 0
namespace lB4
variable {g₀ : RiemannianMetric n M} {J : Set ℝ}
  (P : lB4 g₀ J)
noncomputable def slice (t : ℝ) : dDc g₀ where
  tensor := P.tensor t
  symm := P.symm t
  small := P.small t
  smooth := P.cgU t
noncomputable def metric (t : ℝ) : RiemannianMetric n M := (P.slice t).metric
@[simp] theorem do4 (t : ℝ) (x : M)
    (v w : Qb (𝓡 n) x) :
    (P.metric t).inner x v w = g₀.inner x v w + P.tensor t x v w := rfl
end lB4
end PoincareMT
end
end
section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace PoincareMT.o4x
open lzo
variable {E : Type*} [Qh E] [Qm ℝ E] [Qw E]
theorem lzp {ε t r : ℝ} (ht : t ∈ Ioo (-ε) ε)
    (hr : r ∈ Icc (0 : ℝ) 1) : t * r ∈ Ioo (-ε) ε := by
  apply abs_lt.mp
  have hmul : |t * r| ≤ |t| := by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact mul_le_of_le_one_right (abs_nonneg t) hr.2
  exact hmul.trans_lt (abs_lt.mpr ht)
def fiU (α : E × ℝ → E) (q : ℝ × E) : Path E :=
  ContinuousMap.mkD (fun s : UnitInterval => α (q.2, q.1 * s)) 0
theorem jHE {α : E × ℝ → E} {q : ℝ × E}
    (hα : Qp (fun s : UnitInterval => α (q.2, q.1 * s)))
    (s : UnitInterval) : fiU α q s = α (q.2, q.1 * s) := by
  rw [fiU, ContinuousMap.mkD_of_continuous hα]
  rfl
theorem vRm {α : E × ℝ → E} {p : E} {r ε : ℝ}
    (hα : Qi α (ball p r ×ˢ Ioo (-ε) ε)) :
    Qi (fiU α) (Ioo (-ε) ε ×ˢ ball p r) := by
  apply ContinuousMap.continuousOn_mkD_of_uncurry
  apply hα.comp
    ((continuous_fst.snd.prodMk
      (continuous_fst.fst.mul continuous_snd.subtype_val)).continuousOn)
  intro q hq
  exact ⟨hq.1.2, lzp hq.1.1 q.2.property⟩
theorem lzq {α : E × ℝ → E} {p : E} {r ε : ℝ}
    (hα : Qi α (ball p r ×ˢ Ioo (-ε) ε))
    {q : ℝ × E} (hq : q ∈ Ioo (-ε) ε ×ˢ ball p r) :
    Qp (fun s : UnitInterval => α (q.2, q.1 * s)) := by
  apply hα.comp_continuous
    (continuous_const.prodMk (continuous_const.mul continuous_subtype_val))
  intro s
  exact ⟨hq.2, lzp hq.1 s.property⟩
def jHF (F : C(E, E)) : C(ℝ × E, E) :=
  ⟨fun q => F q.2, F.continuous.comp continuous_snd⟩
theorem vRn (F : C(E, E)) {α : E × ℝ → E}
    {p : E} {r ε : ℝ} (hα : Qi α (ball p r ×ˢ Ioo (-ε) ε))
    (hzero : ∀ x ∈ ball p r, α (x, 0) = x)
    (hder : ∀ x ∈ ball p r, ∀ t ∈ Ioo (-ε) ε,
      Qj (fun u => α (x, u)) (F (α (x, t))) t)
    {q : ℝ × E} (hq : q ∈ Ioo (-ε) ε ×ˢ ball p r) :
    residual (jHF F) ((0, (q.1, q.2)), fiU α q) = 0 := by
  let u := fiU α q
  have hu := lzq hα hq
  have jg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Qj (fun r => α (q.2, q.1 * r))
        (q.1 • F (α (q.2, q.1 * s))) s := by
    simpa only [Function.comp_def] using
      (hder q.2 hq.2 _ (lzp hq.1 hs)).scomp s
        (hasDerivAt_const_mul q.1)
  have hcont : Qi (fun s : ℝ => α (q.2, q.1 * s)) (Icc (0 : ℝ) 1) := by
    intro s hs
    exact (jg s hs).continuousAt.continuousWithinAt
  have hsource : Qi (fun s : ℝ => q.1 • F (α (q.2, q.1 * s)))
      (Icc (0 : ℝ) 1) := (F.continuous.comp_continuousOn hcont).const_smul q.1
  ext s
  have ahM : Icc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc le_rfl s.property.2
  have hint : Qz (fun r => q.1 • F (α (q.2, q.1 * r)))
      volume 0 s := (hsource.mono ahM).intervalIntegrable_of_Icc s.property.1
  have avp := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.property.1
    (hcont.mono ahM) (fun r hr => jg r (ahM (mem_Icc_of_Ioo hr))) hint
  have hpoint :
      (∫ r in (0 : ℝ)..(s : ℝ),
        d9A ((jHF F).comp
          (fiV ((0, (q.1, q.2)), u))) r) =
        ∫ r in (0 : ℝ)..(s : ℝ), F (α (q.2, q.1 * r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : r ∈ Icc (0 : ℝ) 1 := by
      apply ahM
      simpa only [uIcc_of_le s.property.1] using hr
    rw [show r = (⟨r, hr'⟩ : UnitInterval).val from rfl,
      o4y, ContinuousMap.comp_apply, vRo]
    change F (u ⟨r, hr'⟩) = F (α (q.2, q.1 * r))
    rw [jHE hu]
  change u s - q.2 - q.1 •
    (∫ r in (0 : ℝ)..(s : ℝ),
      d9A ((jHF F).comp
        (fiV ((0, (q.1, q.2)), u))) r) = 0
  rw [hpoint, ← intervalIntegral.integral_smul]
  rw [avp, mul_zero, hzero q.2 hq.2, jHE hu]
  exact sub_self _
theorem vRp {k : ℕ∞}
    (F : C(E, E)) (hF : Ja ℝ k (F : E → E)) (hk : k ≠ 0)
    {α : E × ℝ → E} {p : E} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hα : Qi α (ball p r ×ˢ Ioo (-ε) ε))
    (hzero : ∀ x ∈ ball p r, α (x, 0) = x)
    (hder : ∀ x ∈ ball p r, ∀ t ∈ Ioo (-ε) ε,
      Qj (fun u => α (x, u)) (F (α (x, t))) t) :
    ∃ S : Set (E × ℝ), IsOpen S ∧ (p, 0) ∈ S ∧ Qk ℝ k α S := by
  obtain ⟨U, S, hSo, hpS, hU, _, _, fcz⟩ :=
    vRq (jHF F) (hF.comp contDiff_snd) hk 0 p
  let embed : ℝ × E → Parameters E := fun q => (0, (q.1, q.2))
  have aQ8 : Ja ℝ k embed := contDiff_const.prodMk
    (contDiff_fst.prodMk contDiff_snd)
  have agg : Ioo (-ε) ε ×ˢ ball p r ∈ 𝓝 ((0 : ℝ), p) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) (ball_mem_nhds p hr)
  have hbase : fiU α (0, p) = ContinuousMap.const UnitInterval p := by
    ext s
    rw [jHE (lzq hα
      ⟨⟨neg_lt_zero.mpr hε, hε⟩, mem_ball_self hr⟩), zero_mul, hzero p (mem_ball_self hr)]
    rfl
  have arf : Jh (fiU α) (0, p) :=
    (vRm hα).continuousAt agg
  have r7 : Tendsto (fun q => (embed q, fiU α q))
      (𝓝 ((0 : ℝ), p))
      (𝓝 ((0, (0, p)), ContinuousMap.const UnitInterval p)) := by
    simpa only [embed, hbase, nhds_prod_eq] using
      aQ8.continuous.continuousAt.tendsto.prodMk arf
  have ayt : ∀ᶠ q : ℝ × E in 𝓝 (0, p),
      α (q.2, q.1) = U (embed q) gBa := by
    filter_upwards [r7.eventually fcz, agg] with q hq hqb
    have hq' := hq (vRn F hα hzero hder hqb)
    have hvalue := congrArg (fun u : Path E => u gBa) hq'
    simpa only [jHE (lzq hα hqb),
      gBa, mul_one] using hvalue.symm
  have hS : embed ⁻¹' S ∈ 𝓝 ((0 : ℝ), p) :=
    aQ8.continuous.continuousAt.preimage_mem_nhds (hSo.mem_nhds hpS)
  obtain ⟨A, hA, hAo, hpA⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem ayt hS)
  have dAX : Qk ℝ k (fun q => U (embed q) gBa) A :=
    (ContinuousMap.evalCLM ℝ gBa : Path E →L[ℝ] E).contDiff.comp_contDiffOn
      (hU.comp aQ8.contDiffOn (fun q hq => (hA hq).2))
  have hswap : Qk ℝ k (fun q : ℝ × E => α (q.2, q.1)) A :=
    dAX.congr (fun q hq => (hA hq).1)
  refine ⟨Prod.swap ⁻¹' A, hAo.preimage continuous_swap, hpA, ?_⟩
  exact hswap.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun q hq => hq)
theorem vRr {k : ℕ∞} (hk : k ≠ 0)
    (F : E → E) (hF : Ja ℝ k F)
    (p : E) {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ r > 0, ∃ ε > 0, ∃ α : E × ℝ → E,
      (∀ x ∈ ball p r, α (x, 0) = x) ∧
      (∀ x ∈ ball p r, ∀ t ∈ Ioo (-ε) ε,
        Qj (fun u => α (x, u)) (F (α (x, t))) t ∧ α (x, t) ∈ s) ∧
      Qk ℝ k α (ball p r ×ˢ Ioo (-ε) ε) := by
  obtain ⟨r, hr, ε, hε, α, hzero, hder, hcont⟩ :=
    o4z.vRs
      ((hF.of_le (by exact_mod_cast (Order.one_le_iff_ne_zero.mpr hk : (1 : ℕ∞) ≤ k))).contDiffAt) hs
  obtain ⟨A, hAo, hpA, hA⟩ :=
    vRp ⟨F, hF.continuous⟩ hF hk hr hε hcont hzero
      (fun x hx t ht => (hder x hx t ht).1)
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp (hAo.mem_nhds hpA)
  let r' := min r δ
  let ε' := min ε δ
  have hr' : 0 < r' := lt_min hr hδ
  have hε' : 0 < ε' := lt_min hε hδ
  have ajL {x : E} (hx : x ∈ ball p r') : x ∈ ball p r :=
    ball_subset_ball (min_le_left _ _) hx
  have aR4 {t : ℝ} (ht : t ∈ Ioo (-ε') ε') : t ∈ Ioo (-ε) ε :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ht
  refine ⟨r', hr', ε', hε', α, (fun x hx => hzero x (ajL hx)),
    (fun x hx t ht => hder x (ajL hx) t (aR4 ht)), hA.mono ?_⟩
  intro q hq
  apply hδA
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨(mem_ball.mp hq.1).trans_le (min_le_right _ _), ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (abs_lt.mpr hq.2).trans_le (min_le_right _ _)
theorem vRt [FiniteDimensional ℝ E]
    {k : ℕ∞} (hk : k ≠ 0)
    (F : E → E) {V : Set E} (hV : IsOpen V) (hF : Qk ℝ k F V)
    (p : E) (hp : p ∈ V) {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ r > 0, ∃ ε > 0, ∃ α : E × ℝ → E,
      (∀ x ∈ ball p r, α (x, 0) = x) ∧
      (∀ x ∈ ball p r, ∀ t ∈ Ioo (-ε) ε,
        Qj (fun u => α (x, u)) (F (α (x, t))) t ∧ α (x, t) ∈ s) ∧
      Qk ℝ k α (ball p r ×ˢ Ioo (-ε) ε) := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hp)
  let β : ContDiffBump p :=
    { rIn := δ / 4
      rOut := δ / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hβV : tsupport β ⊆ V := by
    rw [β.tsupport_eq]
    intro y hy
    apply hsub
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (by dsimp [β]; linarith)
  let G : E → E := fun y => β y • F y
  have hG : Ja ℝ k G := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ tsupport β
    · exact β.contDiffAt.smul (hF.contDiffAt (hV.mem_nhds (hβV hy)))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [G, hz, Pi.zero_apply, zero_smul]
  obtain ⟨r, hr, ε, hε, α, hzero, hder, hα⟩ :=
    vRr hk G hG p
      (Filter.inter_mem hs (ball_mem_nhds p β.rIn_pos))
  refine ⟨r, hr, ε, hε, α, hzero, ?_, hα⟩
  intro x hx t ht
  obtain ⟨hd, hs, hb⟩ := hder x hx t ht
  refine ⟨?_, hs⟩
  have hvalue : G (α (x, t)) = F (α (x, t)) := by
    change β (α (x, t)) • F (α (x, t)) = F (α (x, t))
    rw [β.one_of_mem_closedBall (ball_subset_closedBall hb), one_smul]
  exact hd.congr_deriv hvalue
end PoincareMT.o4x
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qc M] [T2Space M] [SecondCountableTopology M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [CompactSpace M]
namespace gBf
structure Certificate (g0 : RiemannianMetric n M) where
  T : ℝ
  hT : 0 < T
  metric : ℝ → RiemannianMetric n M
  connection : ∀ t : ℝ, aO (metric t)
  smooth : RiemannianMetric.ahF metric (Set.Ico 0 T)
  initial : metric 0 = g0
  source : ∀ (t : ℝ) (x : M),
    Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ
  dCW : ∀ (t : ℝ) (x : M),
    Qb (𝓡 n) x → Qb (𝓡 n) x → ℝ
  ikX : ∀ (t : ℝ), t ∈ Set.Ico 0 T →
    ∀ (x : M) (u v : Qb (𝓡 n) x),
      Qy (fun s ↦ (metric s).inner x u v)
        (source t x u v - dCW t x u v) (Set.Ico 0 T) t
  cancellation : ∀ (t : ℝ), t ∈ Set.Ico 0 T →
    ∀ (D : aO (metric t)) (x : M)
      (u v : Qb (𝓡 n) x),
      source t x u v - dCW t x u v = -2 * D.e4 x u v
end gBf
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "FiberBilin" =>
  fun x : M => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ
structure fRg (J : Set ℝ) (g₀ : RiemannianMetric n M) where
  c1G : ℝ → RiemannianMetric n M
  bPJ : ℝ → Diffeomorph (𝓡 n) (𝓡 n) M M ∞
  ikZ : ∀ t : ℝ,
    Qr (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => Bundle.TotalSpace.mk'
        (E →L[ℝ] E →L[ℝ] ℝ) x
        (cgQ (c1G t) (bPJ t) x))
  o40 : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, cgQ (c1G p.1) (bPJ p.1) p.2⟩ :
          Bundle.TotalSpace (E →L[ℝ] E →L[ℝ] ℝ) FiberBilin))
      (J ×ˢ Set.univ)
  lzH : c1G 0 = g₀
  lzI : bPJ 0 = Diffeomorph.refl (𝓡 n) M ∞
namespace fRg
variable {J : Set ℝ} {g₀ : RiemannianMetric n M}
  (P : fRg (n := n) (M := M) J g₀)
noncomputable def metric (t : ℝ) : RiemannianMetric n M :=
  aOU (P.c1G t) (P.bPJ t) (P.ikZ t)
theorem lzJ : P.metric 0 = g₀ := by
  let hs0 := P.ikZ 0
  have h := vSz g₀
    (by simpa [P.lzH, P.lzI] using hs0)
  simpa [metric, P.lzH, P.lzI] using h
theorem o41 :
    RiemannianMetric.ahF P.metric J := by
  exact P.o40
end fRg
end PoincareMT
end
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable (n : ℕ) (M : Type u) [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def o3f : Prop :=
  ∀ g0 : RiemannianMetric n M,
    ∃ T : ℝ, 0 < T ∧ ∃ F : bY n M (Set.Ico 0 T), F.metric 0 = g0
def cIT : Prop :=
  ∀ (J J' : Set ℝ) (F : bY n M J) (F' : bY n M J'),
    IsLeast J 0 → IsLeast J' 0 → F.metric 0 = F'.metric 0 →
      Set.EqOn F.metric F'.metric (J ∩ J')
def o3g : Prop :=
  ∀ T : ℝ, 0 < T → ∀ F : bY n M (Set.Ico 0 T),
    (∃ C : ℝ, ∀ t ∈ Set.Ico 0 T, ∀ x : M,
      (F.connection t).iQ x ≤ C) →
    ∃ T' : ℝ, T < T' ∧ ∃ F' : bY n M (Set.Ico 0 T'),
      Set.EqOn F.metric F'.metric (Set.Ico 0 T)
def a6O : Prop :=
  o3f n M ∧ cIT n M ∧
    o3g n M
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
theorem cHo
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J I : Set ℝ} (F : bY n M J)
    (hI : Convex ℝ I) (hIJ : I ⊆ J)
    (x : M) (v : Qb (𝓡 n) x) (K : ℝ)
    (m5 : ∀ t ∈ I,
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Real.exp (-(2 * K) * |b - a|) * (F.metric a).inner x v v ≤
        (F.metric b).inner x v v ∧
      (F.metric b).inner x v v ≤
        Real.exp ((2 * K) * |b - a|) * (F.metric a).inner x v v := by
  by_cases hv : v = 0
  · subst v
    simp
  apply Poincare.osX hI
    (fun t _ ↦ (F.metric t).pos x v hv)
    (fun t ht ↦ (F.equation t (hIJ ht) x v v).mono hIJ) ?_ ha hb
  intro t ht
  calc
    |-2 * (F.connection t).e4 x v v| =
        2 * |(F.connection t).e4 x v v| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (K * (F.metric t).inner x v v) :=
      mul_le_mul_of_nonneg_left (m5 t ht) (by norm_num)
    _ = (2 * K) * (F.metric t).inner x v v := by ring
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem cHS
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    (x : M) (v : Qb (𝓡 n) x) (K : ℝ)
    (m5 : ∀ t ∈ I,
      |(F.connection t).e4 x v v| ≤ K * (F.metric t).inner x v v)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (F.metric t).cV x v ≤
      Real.exp (K * |t - s|) * (F.metric s).cV x v := by
  have h := (F.cHo hI hIJ x v K m5 hs ht).2
  have hexp : Real.exp ((2 * K) * |t - s|) =
      Real.exp (K * |t - s|) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have yT := Real.sqrt_le_sqrt h
  rw [hexp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_nonneg _)] at yT
  exact yT
theorem d7o
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    (p : M) (r K : ℝ) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (m5 : ∀ τ ∈ I, ∀ x ∈ (F.metric s).ball p r,
      ∀ v : Qb (𝓡 n) x,
        |(F.connection τ).e4 x v v| ≤ K * (F.metric τ).inner x v v) :
    (F.metric s).ball p r ⊆
      (F.metric t).ball p (Real.exp (K * |t - s|) * r) := by
  apply RiemannianMetric.dxi
    _ _ _ _ _ (Real.exp_pos _)
  intro x hx v
  exact F.cHS hI hIJ x v K
    (fun τ hτ ↦ m5 τ hτ x hx v) hs ht
theorem er3
    (F : bY n M J) {I : Set ℝ} (hI : Convex ℝ I) (hIJ : I ⊆ J)
    (p : M) (r K : ℝ) (hr : 0 < r) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (m5 : ∀ τ ∈ I, ∀ z ∈ (F.metric s).ball p (3 * r),
      ∀ v : Qb (𝓡 n) z,
        |(F.connection τ).e4 z v v| ≤ K * (F.metric τ).inner z v v)
    {x y : M} (hx : x ∈ (F.metric s).ball p r)
    (hy : y ∈ (F.metric s).ball p r) :
    (F.metric t).edist x y ≤ ENNReal.ofReal (Real.exp (K * |t - s|)) *
      (F.metric s).edist x y := by
  apply RiemannianMetric.fDc
    _ _ p r _ hr (Real.exp_pos _) _ hx hy
  intro z hz v
  exact F.cHS hI hIJ z v K
    (fun τ hτ ↦ m5 τ hτ z hz v) hs ht
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
theorem evC
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (lC : ∀ x y : M,
      chartAt (Qa ℝ (Fin n)) x = chartAt (Qa ℝ (Fin n)) y)
    (g : ℝ → RiemannianMetric n M) {J : Set ℝ}
    (B : ℝ × M → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hg : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) ∞
      B (J ×ˢ univ))
    (hcoeff : ∀ t ∈ J, ∀ (x : M) v w, (g t).inner x v w = B (t, x) v w) :
    ahF g J := by
  have hs : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun x : M => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)
        p.2 (B p)) (J ×ˢ univ) := by
    intro p hp
    rw [contMDiffWithinAt_hom_bundle]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    simpa only [dNh lC] using hg p hp
  apply hs.congr
  intro p hp
  congr 1
  exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
    hcoeff p.1 hp.1 p.2 v w
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Bundle PoincareMT
open scoped Manifold ContDiff
noncomputable section
namespace Poincare.Gluing
variable {n : ℕ}
theorem dOx
    {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {g : ℝ → RiemannianMetric n N} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J)
    {f : M → N} {x₀ : M} (hf : Qv (𝓡 n) (𝓡 n) ∞ f x₀)
    {t : ℝ} (ht : t ∈ J) :
    Jd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, bZ0 (I := 𝓡 n) (J := 𝓡 n) (g p.1) f p.2⟩ :
        Bundle.TotalSpace
          (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
          (fun x => Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ)))
      (J ×ˢ univ) (t, x₀) := by
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let E := Qa ℝ (Fin n)
  set sT := trivializationAt E (Qb (𝓡 n) : M → Type _) x₀ with hsT
  set tT := trivializationAt E (Qb (𝓡 n) : N → Type _) (f x₀) with htT
  have hx₀ : x₀ ∈ sT.baseSet := mem_baseSet_trivializationAt E (Qb (𝓡 n)) x₀
  have eI3 : f x₀ ∈ tT.baseSet := mem_baseSet_trivializationAt E (Qb (𝓡 n)) (f x₀)
  set D : M → E →L[ℝ] E :=
    inTangentCoordinates (𝓡 n) (𝓡 n) id f
      (fun x => mfderiv (𝓡 n) (𝓡 n) f x) x₀ with hD
  have cYD : Qv (𝓡 n) 𝓘(ℝ, E →L[ℝ] E) ∞ D x₀ :=
    hf.mfderiv_const (by simp)
  have faS : Jd (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E) ∞ (fun p : ℝ × M => D p.2) (J ×ˢ univ) (t, x₀) :=
    (cYD.comp (t, x₀) contMDiffAt_snd).contMDiffWithinAt
  set B : ℝ × N → E →L[ℝ] E →L[ℝ] ℝ := fun p =>
    ContinuousLinearMap.inCoordinates E (Qb (𝓡 n)) (E →L[ℝ] ℝ)
      (fun y => Qb (𝓡 n) y →L[ℝ] ℝ)
      (f x₀) p.2 (f x₀) p.2 ((g p.1).inner p.2) with hB
  have aHj : Jd (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B (J ×ˢ univ) (t, f x₀) :=
    ((contMDiffWithinAt_hom_bundle _).mp (hg (t, f x₀) ⟨ht, mem_univ _⟩)).2
  have eJa : Jd (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun p : ℝ × M => B (p.1, f p.2)) (J ×ˢ univ) (t, x₀) := by
    have hmap : Qv (𝓘(ℝ, ℝ).prod (𝓡 n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M => (p.1, f p.2)) (t, x₀) :=
      contMDiffAt_fst.prodMk (hf.comp (t, x₀) contMDiffAt_snd)
    have hmaps : MapsTo (fun p : ℝ × M => (p.1, f p.2))
        (J ×ˢ univ) (J ×ˢ univ) := fun _ hp => ⟨hp.1, mem_univ _⟩
    exact aHj.comp (t, x₀) hmap.contMDiffWithinAt hmaps
  have hcomp : Jd (𝓘(ℝ, ℝ).prod (𝓡 n))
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
      mfderiv (𝓡 n) (𝓡 n) f p.2 (sT.symm p.2 u) := by
    intro u
    have hDu : D p.2 u = tT.continuousLinearEquivAt ℝ (f p.2) hfx
        (mfderiv (𝓡 n) (𝓡 n) f p.2
          ((sT.continuousLinearEquivAt ℝ p.2 hx).symm u)) := by
      rw [hD]
      simp only [inTangentCoordinates, id_eq]
      rw [ContinuousLinearMap.inCoordinates_eq hx hfx]
      rfl
    have d32 : (tT.symm (f p.2) : E → Qb (𝓡 n) (f p.2)) =
        ⇑(tT.continuousLinearEquivAt ℝ (f p.2) hfx).symm := by
      rw [Trivialization.symm_continuousLinearEquivAt_eq tT hfx]
      funext y
      exact (tT.symmL_apply hfx y).symm
    have d33 : (sT.symm p.2 : E → Qb (𝓡 n) p.2) =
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
    LinearMap.id_coe, id_eq, bZ0, ← htT, ← hsT, hkey]
  rfl
theorem gHz
    {A : Type*} {P : A → Type*} {N : Type*}
    [∀ i, Qc (P i)] [Qc N]
    [∀ i, Qd (Qa ℝ (Fin n)) (P i)]
    [Qd (Qa ℝ (Fin n)) N]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (g : ∀ i, ℝ → RiemannianMetric n (P i))
    (gN : ℝ → RiemannianMetric n N)
    (hg : ∀ i, RiemannianMetric.ahF (g i) J)
    (q : ∀ i, P i → N)
    (hq : ∀ i, Qs (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hpres : ∀ t ∈ J, ∀ i (x : P i) (a b : Qb (𝓡 n) x),
      (g i t).inner x a b = (gN t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) :
    RiemannianMetric.ahF gN J := by
  rintro ⟨t, y⟩ ⟨ht, _⟩
  obtain ⟨i, x, rfl⟩ := hcover y
  let s := (hq i x).localInverse
  have hs : Qv (𝓡 n) (𝓡 n) ∞ s (q i x) :=
    (hq i x).localInverse_contMDiffAt
  have hsec : ∀ᶠ z in 𝓝 (q i x), q i (s z) = z :=
    (hq i x).localInverse_eventuallyEq_right
  have kNW : ∀ᶠ z in 𝓝 (q i x), Qf (𝓡 n) (𝓡 n) s z := by
    filter_upwards [s.open_source.mem_nhds (hq i x).localInverse_mem_source] with z hz
    exact s.mdifferentiableAt (by simp) hz
  have hlocal := dOx (hg i) hs ht
  refine hlocal.congr_of_eventuallyEq_of_mem ?_ ⟨ht, mem_univ _⟩
  have ag1 : ∀ᶠ z in 𝓝 (q i x), ∀ τ ∈ J,
      (gN τ).inner z = bZ0 (I := 𝓡 n) (J := 𝓡 n) (g i τ) s z := by
    filter_upwards [hsec, kNW, hsec.eventually_nhds] with z hz hmd hz2
    intro τ hτ
    ext a b
    have ha := kNX hmd
      ((hq i).mdifferentiable (by simp) _) hz2 a
    have hb := kNX hmd
      ((hq i).mdifferentiable (by simp) _) hz2 b
    have h := hpres τ hτ i (s z)
      (mfderiv (𝓡 n) (𝓡 n) s z a) (mfderiv (𝓡 n) (𝓡 n) s z b)
    rw [ha, hb, hz] at h
    exact h.symm
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_snd ag1),
    self_mem_nhdsWithin] with p hp hpJ
  exact congrArg (fun B => Bundle.TotalSpace.mk' _ p.2 B) (hp p.1 hpJ.1)
end Poincare.Gluing
end
end
section
set_option autoImplicit true
namespace Poincare.aPh
open Set
open scoped BigOperators
noncomputable section
local instance : Qh cvs := Matrix.normedAddCommGroup
local instance : Qm ℝ cvs := Matrix.normedSpace
theorem yUn
    {E : Type*} [Qh E] [Qu ℝ E]
    [FiniteDimensional ℝ E] (hn : Module.finrank ℝ E = 3)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {A : ℝ → E →ₗ[ℝ] E}
    (hcont : ∀ v : E, Qi (fun t => A t v) (Set.Icc a b))
    (hsymm : ∀ t ∈ Set.Icc a b, (A t).IsSymmetric)
    (hderiv : ∀ t ∈ Set.Ioo a b, ∀ v : E,
      Qj (fun s => A s v) (bwo (A t) v) t)
    (oC : A a ∈ region hn a) :
    ∀ t ∈ Set.Icc a b, A t ∈ region hn t := by
  let hAa := hsymm a ⟨le_rfl, hab⟩
  let e := hAa.eigenvectorBasis hn
  let B : ℝ → cvs := fun t => LinearMap.toMatrix e.toBasis e.toBasis (A t)
  let d : ℝ → Fin 3 → ℝ := fun t i => B t i i
  have hBc : Qi B (Icc a b) := p3g e hcont
  have hBd : ∀ t ∈ Ioo a b, Qj B (deb (B t)) t := by
    intro t ht
    simpa only [B, toMatrix_endomorphismReaction] using
      p3h e (hderiv t ht)
  have hBa : B a = Matrix.diagonal (hAa.eigenvalues hn) := by
    simpa [B, e] using hAa.toMatrix_eigenvectorBasis hn
  have hoff := p3i hBc hBd (by
    intro i j hij
    simp [hBa, hij])
  have fH2 : ∀ t ∈ Icc a b, B t = Matrix.diagonal (d t) := by
    intro t ht
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · simp [hij, hoff t ht i j hij]
  have hdc (i : Fin 3) : Qi (fun t => d t i) (Icc a b) :=
    (continuousOn_pi.mp (continuousOn_pi.mp hBc i) i)
  have hdd : ∀ t ∈ Ioo a b, ∀ i,
      Qj (fun s => d s i)
        (![2 * (d t 0 ^ 2 + d t 1 * d t 2),
          2 * (d t 1 ^ 2 + d t 0 * d t 2),
          2 * (d t 2 ^ 2 + d t 0 * d t 1)] i) t := by
    intro t ht i
    have h := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hBd t ht) i) i
    rw [fH2 t (Ioo_subset_Icc_self ht), p3j] at h
    simpa only [Matrix.diagonal_apply_eq] using h
  have hda (i : Fin 3) : d a i = hAa.eigenvalues hn i := by
    simp [d, hBa]
  have horder : d a 1 ≤ d a 0 ∧ d a 2 ≤ d a 1 := by
    simp only [hda]
    exact ⟨hAa.eigenvalues_antitone hn (by decide), hAa.eigenvalues_antitone hn (by decide)⟩
  have bxu : ∀ t ∈ Icc a b, ∀ i, A t (e i) = d t i • e i := by
    intro t ht i
    apply e.toBasis.repr.injective
    ext j
    have h := congrFun (congrFun (fH2 t ht) j) i
    by_cases hij : i = j
    · subst j
      simpa [B, LinearMap.toMatrix_apply] using h
    · simpa [B, LinearMap.toMatrix_apply, hij, Ne.symm hij] using h
  have yUo : (d a 0 + d a 1 + d a 2, max (-d a 2) 0) ∈ b2C a := by
    have hi := (qaM hn hAa e (bxu a ⟨le_rfl, hab⟩)
      (fun i j hij => by simpa only [hda] using hAa.eigenvalues_antitone hn hij) a).mp oC
    simpa [Fin.sum_univ_succ, add_assoc] using hi
  have aSc := yUp ha hab (hdc 0) (hdc 1) (hdc 2)
    (fun t ht => hdd t ht 0) (fun t ht => hdd t ht 1) (fun t ht => hdd t ht 2)
    horder yUo
  have aj4 := jZL hab (hdc 0) (hdc 1) (hdc 2)
    (fun t ht => hdd t ht 0) (fun t ht => hdd t ht 1) (fun t ht => hdd t ht 2) horder
  intro t ht
  apply (qaM hn (hsymm t ht) e (bxu t ht) ?_ t).mpr
  · simpa [Fin.sum_univ_succ, add_assoc] using aSc t ht
  · intro i j hij
    have ho := aj4 t ht
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact ho.1 | exact ho.2 | exact ho.2.trans ho.1 |
        norm_num [Fin.le_def] at hij
end
end Poincare.aPh
end
section
set_option autoImplicit true
namespace PoincareMT.acL
export PoincareMT.aaE.aun
  (qcj qck jvU qcl eNe)
end PoincareMT.acL
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qh E] [Qu ℝ E]
  [FiniteDimensional ℝ E]
noncomputable def c3C
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E) (a : E) : E →L[ℝ] E :=
  -a36 G z a -
    (1 / 2 : ℝ) • ((G z).inverse.comp (fderiv ℝ G z (1, 0)))
theorem qfb
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set (ℝ × E)) (hU : IsOpen U) (hG : Qk ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v) :
    Qk ℝ ∞ (fun q : (ℝ × E) × E ↦ c3C G q.1 q.2)
      (U ×ˢ Set.univ) := by
  have hC : Qk ℝ ∞
      (fun q : (ℝ × E) × E ↦ a36 G q.1) (U ×ˢ Set.univ) :=
    (dCx G U hU hG hpos).comp
      contDiffOn_fst (fun q hq ↦ hq.1)
  have hInv : Qk ℝ ∞ (fun z ↦ (G z).inverse) U := by
    intro z hz
    exact (f14 (G z) (hpos z hz)).contDiffAt_map_inverse
      |>.comp_contDiffWithinAt z (hG z hz)
  have aLS : Qk ℝ ∞ (fun z ↦ fderiv ℝ G z (1, 0)) U :=
    (hG.fderiv_of_isOpen hU (by simp)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : E))))
  have f15 : Qk ℝ ∞
      (fun q : (ℝ × E) × E ↦ (G q.1).inverse.comp (fderiv ℝ G q.1 (1, 0)))
      (U ×ˢ Set.univ) :=
    (hInv.clm_comp aLS).comp contDiffOn_fst (fun q hq ↦ hq.1)
  exact (hC.clm_apply contDiffOn_snd).neg.sub
    ((contDiffOn_const (c := (1 / 2 : ℝ))).smul f15)
theorem mld
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (a v w : E) :
    G z (c3C G z a v) w =
      -G z (a9u G z a v) w - (1 / 2 : ℝ) * fderiv ℝ G z (1, 0) v w := by
  simp only [c3C, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.comp_apply, map_sub, map_neg, map_smul, smul_eq_mul,
    eQP]
  rw [(f14 (G z) hpos).self_apply_inverse]
theorem y6Y
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (hG : Qx ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (a v w : E) :
    fderiv ℝ G z (1, a) v w + G z (c3C G z a v) w +
      G z v (c3C G z a w) = 0 := by
  have hsplit : ((1 : ℝ), a) = (1, (0 : E)) + (0, a) := by simp
  have hpoint := hsym.self_of_nhds
  rw [hsplit, map_add, add_apply, add_apply,
    hpoint v (c3C G z a w),
    mld G z hpos a v w,
    mld G z hpos a w v,
    c1v G z hG hsym (1, 0) w v,
    qe4 G z hG hsym hpos a v w,
    hpoint v (a9u G z a w)]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem y58
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : ℝ → E) (t : ℝ) (a : E)
    (hG : Qx ℝ G (t, y t))
    (hsym : ∀ᶠ q in 𝓝 (t, y t), ∀ v w, G q v w = G q w v)
    (hpos : ∀ w : E, w ≠ 0 → 0 < G (t, y t) w w)
    (hy : Qj y a t)
    (hu : Qj u (c3C G (t, y t) a (u t)) t)
    (hv : Qj v (c3C G (t, y t) a (v t)) t) :
    Qj (fun r ↦ G (r, y r) (u r) (v r)) 0 t := by
  have hbase : Qj (fun r ↦ (r, y r)) (1, a) t := (hasDerivAt_id t).prodMk hy
  have d7 := hG.hasFDerivAt.comp_hasDerivAt t hbase
  have h := (d7.clm_apply hu).clm_apply hv
  apply h.congr_deriv
  simpa only [add_apply, Function.comp_apply] using
    y6Y G (t, y t) hG hsym hpos a (u t) (v t)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology
open scoped intervalIntegral ContDiff
namespace PoincareMT.aaE.aun
variable {E : Type*} [Qh E] [Qu ℝ E] [Qw E]
theorem erq {a b : ℝ} (hab : a < b)
    (u q : ℝ → E) (hq : Qi q (Icc a b))
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) :
    (∀ s ∈ Icc a b, Qy u (q s) (Icc a b) s) ∧
      Qk ℝ 1 u (Icc a b) := by
  have aEo : Qz q volume a b := hq.intervalIntegrable_of_Icc hab.le
  have hderiv (s : ℝ) (hs : s ∈ Icc a b) :
      Qy u (q s) (Icc a b) s := by
    haveI : Fact (s ∈ Icc a b) := ⟨hs⟩
    have hint : Qz q volume a s := aEo.mono_set (by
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
    (u : ℝ → E) (w : aKq E a b)
    (anz : ∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, w r)
    (A B : ℝ → E →L[ℝ] E)
    (hA : Qi A (Icc a b)) (hB : Qi B (Icc a b))
    (hinv : ∀ s ∈ Icc a b, ∀ v : E, B s (A s v) = v)
    (Q : ℝ → E) (hQ : Qz Q volume a b)
    (hP : Qz (fun s ↦ A s (w s)) volume a b)
    (aaj : ∀ φ : ℝ → ℝ, Ja ℝ ∞ φ → Jc φ →
      tsupport φ ⊆ Ioo a b → (∫ s in a..b, deriv φ s • A s (w s)) =
        -(∫ s in a..b, φ s • Q s)) :
    ∃ (c : E) (q : ℝ → E),
      (∀ s, q s = B s (c + ∫ r in a..s, Q r)) ∧
      Qi q (Icc a b) ∧
      (w : ℝ → E) =ᵐ[volume.restrict (Icc a b)] q ∧
      (∀ s ∈ Icc a b, A s (q s) = c + ∫ r in a..s, Q r) ∧
      (∀ s ∈ Icc a b, u s = u a + ∫ r in a..s, q r) ∧
      (∀ s ∈ Icc a b, Qy u (q s) (Icc a b) s) ∧
      Qk ℝ 1 u (Icc a b) := by
  obtain ⟨c, hc⟩ := eNe hab (fun s ↦ A s (w s)) Q hP hQ aaj
  let q : ℝ → E := fun s ↦ B s (c + ∫ r in a..s, Q r)
  have hH : Qi (fun s ↦ c + ∫ r in a..s, Q r) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hQ left_mem_uIcc
    rw [uIcc_of_le hab.le] at h
    exact continuousOn_const.add h
  have hq : Qi q (Icc a b) := hB.clm_apply hH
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
end PoincareMT.aaE.aun
end
section
open scoped ContDiff Topology
open Set Filter Metric
namespace PoincareMT.xT
variable {E F : Type*} [Qh E] [Qm ℝ E]
  [FiniteDimensional ℝ E] [Qh F] [Qm ℝ F]
theorem y7N (S : Set E) (hS : IsOpen S)
    (f : E → F) (hf : Qk ℝ ∞ f S) (x0 : E) (hx : x0 ∈ S) :
    ∃ (g : E → F) (V : Set E), Ja ℝ ∞ g ∧ IsOpen V ∧ x0 ∈ V ∧
      V ⊆ S ∧ Set.EqOn g f V := by
  obtain ⟨e, he, heS⟩ := Metric.isOpen_iff.mp hS x0 hx
  let b : ContDiffBump x0 := {
    rIn := e / 4
    rOut := e / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith
  }
  let g : E → F := fun y ↦ b y • f y
  have hbS : tsupport b ⊆ S := by
    rw [b.tsupport_eq]
    intro y hy
    apply heS
    have hd : dist y x0 ≤ e / 2 := hy
    change dist y x0 < e
    linarith
  have hg : Ja ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ S
    · exact b.contDiffAt.smul (hf.contDiffAt (hS.mem_nhds hy))
    · have hnot : y ∉ tsupport b := fun h ↦ hy (hbS h)
      have hzero : g =ᶠ[𝓝 y] fun _ ↦ (0 : F) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        change b z • f z = 0
        simp only [hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨g, ball x0 (e / 4), hg, isOpen_ball, mem_ball_self (by positivity), ?_, ?_⟩
  · intro y hy
    apply heS
    have hd : dist y x0 < e / 4 := hy
    change dist y x0 < e
    linarith
  · intro y hy
    change b y • f y = f y
    rw [b.one_of_mem_closedBall (show dist y x0 ≤ b.rIn from le_of_lt hy), one_smul]
theorem y7M (S : Set E) (hS : IsOpen S)
    (f : E → E) (hf : Qk ℝ ∞ f S) (x0 : E) (hx : x0 ∈ S) :
    ∃ (alpha : E × ℝ → E) (V : Set E) (d : ℝ),
      IsOpen V ∧ x0 ∈ V ∧ V ⊆ S ∧ 0 < d ∧
      Qk ℝ ∞ alpha (V ×ˢ Set.Ioo (-d) d) ∧
      (∀ x ∈ V, alpha (x, 0) = x) ∧
      ∀ x ∈ V, ∀ t ∈ Set.Ioo (-d) d,
        alpha (x, t) ∈ S ∧ Qj (fun a ↦ alpha (x, a)) (f (alpha (x, t))) t := by
  obtain ⟨g, Vg, hg, hVg, qfS, qfT, hgf⟩ := y7N S hS f hf x0 hx
  let gC : C(E, E) := ⟨g, hg.continuous⟩
  obtain ⟨alpha, V0, d0, hV0, f19, hd0, drG, iFC, iFD⟩ :=
    mlu gC hg x0
  let R : Set (E × ℝ) := V0 ×ˢ Set.Ioo (-d0) d0
  have hR : IsOpen R := hV0.prod isOpen_Ioo
  have hxR : (x0, (0 : ℝ)) ∈ R := ⟨f19, by constructor <;> linarith⟩
  have hac : Jh alpha (x0, (0 : ℝ)) :=
    (drG.contDiffAt (hR.mem_nhds hxR)).continuousAt
  have eN3 : ∀ᶠ p in 𝓝 (x0, (0 : ℝ)), alpha p ∈ Vg :=
    hac.preimage_mem_nhds (hVg.mem_nhds (by simpa only [iFC x0 f19] using qfS))
  have y7O : ∀ᶠ p : E × ℝ in 𝓝 (x0, (0 : ℝ)), p.1 ∈ Vg :=
    continuousAt_fst.preimage_mem_nhds (hVg.mem_nhds qfS)
  obtain ⟨r, hr, aQe⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hR.mem_nhds hxR) (y7O.and eN3))
  have cQ {x : E} {t : ℝ} (hx' : x ∈ ball x0 (r / 2))
      (ht : t ∈ Set.Ioo (-(r / 2)) (r / 2)) :
      (x, t) ∈ R ∧ x ∈ Vg ∧ alpha (x, t) ∈ Vg := by
    apply aQe
    change dist (x, t) (x0, (0 : ℝ)) < r
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    have hxd : dist x x0 < r / 2 := hx'
    have htd := abs_lt.mpr ht
    exact max_lt (by linarith) (by linarith)
  have hzero : (0 : ℝ) ∈ Set.Ioo (-(r / 2)) (r / 2) := by constructor <;> linarith
  refine ⟨alpha, ball x0 (r / 2), r / 2, isOpen_ball,
    mem_ball_self (by positivity), fun x hx' ↦ qfT (cQ hx' hzero).2.1,
    by positivity, ?_, ?_, ?_⟩
  · exact drG.mono fun z hz ↦ (cQ hz.1 hz.2).1
  · intro x hx'
    exact iFC x (cQ hx' hzero).1.1
  · intro x hx' t ht
    have hs := cQ hx' ht
    refine ⟨qfT hs.2.2, ?_⟩
    have hd := iFD x hs.1.1 t hs.1.2
    change Qj (fun a ↦ alpha (x, a)) (g (alpha (x, t))) t at hd
    rw [hgf hs.2.2] at hd
    exact hd
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
noncomputable def y7A {J : Set ℝ} (F : bY n M J)
    (a L : ℝ) (hL : 0 < L)
    (ko : ∀ t ∈ Set.Icc 0 L, a + t ∈ J) : bY n M (Set.Icc 0 L) where
  metric t := F.metric (a + t)
  connection t := F.connection (a + t)
  interval := Set.ordConnected_Icc
  nontrivial := ⟨0, ⟨le_rfl, hL.le⟩, L, ⟨hL.le, le_rfl⟩, ne_of_lt hL⟩
  smooth := by
    have ht : Qr ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
        (fun z : ℝ × M ↦ (a + z.1, z.2)) :=
      (((contDiff_const.add contDiff_id).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd
    exact F.smooth.comp ht.contMDiffOn (fun z hz ↦ ⟨ko z.1 hz.1, Set.mem_univ _⟩)
  equation t ht x v w := by
    have hshift : Qy (fun s : ℝ ↦ a + s) 1 (Set.Icc 0 L) t :=
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt
    simpa only [Function.comp_def, mul_one] using
      (F.equation (a + t) (ko t ht) x v w).comp t hshift ko
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped ContDiff
namespace PoincareMT.xT
variable {E V : Type*} [Qh E] [Qm ℝ E]
  [Qh V] [Qm ℝ V]
theorem qfq (L : E ≃L[ℝ] V) (ε s : ℝ)
    (hε : ‖(L.symm : V →L[ℝ] E)‖ * ε < 1) (hs : 0 < s) (v : E)
    (hv : ‖s • L v‖ ≤ ε * s * ‖v‖) : v = 0 := by
  have hLv : ‖L v‖ ≤ ε * ‖v‖ := by
    apply (mul_le_mul_iff_right₀ hs).mp
    calc
      s * ‖L v‖ = ‖s • L v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      _ ≤ ε * s * ‖v‖ := hv
      _ = s * (ε * ‖v‖) := by ring
  have hi : ‖v‖ ≤ ‖(L.symm : V →L[ℝ] E)‖ * ‖L v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
      (L.symm : V →L[ℝ] E).le_opNorm (L v)
  have hfinal : ‖v‖ ≤ (‖(L.symm : V →L[ℝ] E)‖ * ε) * ‖v‖ := by
    simpa only [mul_assoc] using hi.trans
      (mul_le_mul_of_nonneg_left hLv (norm_nonneg (L.symm : V →L[ℝ] E)))
  by_contra hv0
  have hp := mul_lt_mul_of_pos_right hε (norm_pos_iff.mpr hv0)
  rw [one_mul] at hp
  exact (not_lt_of_ge hfinal) hp
theorem y6H [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (f : E × ℝ → V) (U : Set (E × ℝ)) (hU : IsOpen U) (hf : Qk ℝ ∞ f U)
    (aO7 : ∀ x, (x, (0 : ℝ)) ∈ U) (q : V) (hzero : ∀ x, f (x, 0) = q)
    (L : E ≃L[ℝ] V) (nQ : ∀ x, Qj (fun t ↦ f (x, t)) (L x) 0)
    (K : Set E) (hK : Qq K) (hconv : Convex ℝ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ →
      Set.InjOn (fun x ↦ f (x, s)) K ∧ ∀ x ∈ K,
        (x, s) ∈ U ∧ Function.Bijective (fderiv ℝ (fun y ↦ f (y, s)) x) := by
  let a := ‖(L.symm : V →L[ℝ] E)‖
  let ε := 1 / (2 * (a + 1))
  have ha : 0 ≤ a := norm_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have au7 : a * ε < 1 := by
    have he : ε * (2 * (a + 1)) = 1 := div_mul_cancel₀ 1 (by positivity)
    nlinarith
  obtain ⟨δ, hδ, hbound⟩ := y6P f U hU hf
    aO7 q hzero (L : E →L[ℝ] V) nQ K hK ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s hs hsδ
  have hd (x : E) (hx : x ∈ K) :
      HasFDerivAt (fun y ↦ f (y, s)) (fderiv ℝ (fun y ↦ f (y, s)) x) x :=
    (((hf.contDiffAt (hU.mem_nhds (hbound x hx s hs.le hsδ).1)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
  have yJ (x : E) (hx : x ∈ K) :
      ‖fderiv ℝ (fun y ↦ f (y, s)) x - s • (L : E →L[ℝ] V)‖ ≤ ε * s :=
    (hbound x hx s hs.le hsδ).2
  constructor
  · intro x hx y hy heq
    have hm := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz ↦ (hd z hz).hasFDerivWithinAt) yJ hx hy
    have hz : y - x = 0 := qfq L ε s au7 hs (y - x) (by
      simpa only [heq, sub_self, zero_sub, norm_neg, smul_apply,
        ContinuousLinearEquiv.coe_coe] using hm)
    exact (sub_eq_zero.mp hz).symm
  · intro x hx
    refine ⟨(hbound x hx s hs.le hsδ).1, ?_⟩
    let D := fderiv ℝ (fun y ↦ f (y, s)) x
    have hinj : Function.Injective D := by
      intro v w hvw
      have c9z : D (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      have hnorm := ((D - s • (L : E →L[ℝ] V)).le_opNorm (v - w)).trans
        (mul_le_mul_of_nonneg_right (yJ x hx) (norm_nonneg (v - w)))
      have hz : v - w = 0 := qfq L ε s au7 hs (v - w) (by
        simpa only [sub_apply, c9z, zero_sub, norm_neg, smul_apply,
          ContinuousLinearEquiv.coe_coe] using hnorm)
      exact sub_eq_zero.mp hz
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) L.toLinearEquiv.finrank_eq).mp hinj⟩
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped ContDiff Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qh E] [Qu ℝ E]
  [FiniteDimensional ℝ E]
theorem jFv
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ)
    (s : ℝ) (y a W : E) (hpos : ∀ v : E, v ≠ 0 → 0 < G (s, y) v v) :
    G (s, y) ((aWu G R (s, (y, a))).2 +
      a36 G (s, y) a a) W -
      2 * s ^ 2 * fderiv ℝ R (s, y) (0, W) + fderiv ℝ G (s, y) (1, 0) a W = 0 := by
  rw [map_add, add_apply, mkr G R (s, y) hpos,
    eQP, fQg G (s, y) hpos]
  ring
theorem y5J
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : Qk ℝ ∞ G U) (hR : Qk ℝ ∞ R U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (s : ℝ) (y : E) (hz : (s, y) ∈ U) (a v w W : E) :
    let C := a36 G
    let B := aWu G R
    let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
    let P : E → E →L[ℝ] ℝ := fun x ↦
      (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let alpha := (B (s, (y, a))).2
    let beta := (fderiv ℝ B (s, (y, a)) (0, (v, w))).2
    fderiv ℝ G (s, y) (0, v) (alpha + C (s, y) a a) W +
      G (s, y) (beta + fderiv ℝ C (s, y) (0, v) a a + C (s, y) w a + C (s, y) a w) W -
      2 * s ^ 2 * fderiv ℝ P y v W + fderiv ℝ H y v a W + H y w W = 0 := by
  let C := a36 G
  let B := aWu G R
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
  let P : E → E →L[ℝ] ℝ := fun x ↦
    (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  let x : ℝ → E := fun u ↦ y + u • v
  let A : ℝ → E := fun u ↦ a + u • w
  have hx : Qj x v 0 := by
    simpa only [x, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have ha : Qj A w 0 := by
    simpa only [A, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hx0 : x 0 = y := by simp [x]
  have ha0 : A 0 = a := by simp [A]
  have hmap : Qj (fun u ↦ (s, x u)) ((0, v) : ℝ × E) 0 :=
    (hasDerivAt_const 0 s).prodMk hx
  have hGa := hG.contDiffAt (hU.mem_nhds hz)
  have hCa : Qo ℝ ∞ C (s, y) :=
    (dCx G U hU hG hpos).contDiffAt (hU.mem_nhds hz)
  have mks := (hGa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hmap
    (by rw [hx0])
  have y5K := (hCa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hmap
    (by rw [hx0])
  have hB : Qo ℝ ∞ B (s, (y, a)) :=
    (euj G R U hU hG hR hpos).contDiffAt
      ((hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mem_nhds hz)
  have y5L : Qj (fun u : ℝ ↦ B (s, (x u, A u)))
      ((fderiv ℝ B (s, (y, a))) (0, (v, w))) 0 := by
    simpa only [Function.comp_def] using
      (hB.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const 0 s).prodMk (hx.prodMk ha)) (by rw [hx0, ha0])
  have mkt : Qj (fun u : ℝ ↦ (B (s, (x u, A u))).2)
      (((fderiv ℝ B (s, (y, a))) (0, (v, w))).2) 0 := by
    convert (y5L.hasFDerivAt.snd).hasDerivAt using 1 <;>
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
  have y5M := (y5K.clm_apply ha).clm_apply ha
  have hleft := (mks.clm_apply (mkt.add y5M)).clm_apply (hasDerivAt_const 0 W)
  have sO : Qo ℝ ∞ (fun x : E ↦ (s, x)) y := contDiffAt_const.prodMk contDiffAt_id
  have hHa : Qo ℝ ∞ H y :=
    ((hGa.fderiv_right (m := ∞) (by simp)).comp y sO).clm_apply contDiffAt_const
  have hPa : Qo ℝ ∞ P y :=
    ((((hR.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).comp y sO)).clm_comp
      contDiffAt_const
  have y5N := (hHa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx0.symm
  have qe3 := (hPa.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx hx0.symm
  have ayH := (qe3.clm_apply (hasDerivAt_const 0 W)).const_mul (2 * s ^ 2)
  have htime := (y5N.clm_apply ha).clm_apply (hasDerivAt_const 0 W)
  have ajC := (hleft.sub ayH).add htime
  have heq : (fun u ↦ G (s, x u) ((B (s, (x u, A u))).2 + C (s, x u) (A u) (A u)) W -
      2 * s ^ 2 * P (x u) W + H (x u) (A u) W) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
    filter_upwards [hmap.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (s, x 0) by rw [hx0]; exact hU.mem_nhds hz)] with u hu
    exact jFv G R s (x u) (A u) W (hpos _ hu)
  have hzero := (ajC.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const 0 (0 : ℝ))
  have a35 : ((P ∘ x) 0) (0 : E) = 0 := by
    exact map_zero ((P ∘ x) 0)
  have a92 : ((H ∘ x) 0) (A 0) (0 : E) = 0 := by
    exact map_zero (((H ∘ x) 0) (A 0))
  rw [a35, a92, add_zero] at hzero
  dsimp only at ⊢
  simpa [Function.comp_def, B, C, H, P, x, A, hx0, ha0, add_assoc] using hzero
theorem lv5
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (R : ℝ × E → ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : Qk ℝ ∞ G U) (hR : Qk ℝ ∞ R U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (hsym : ∀ z ∈ U, ∀ v w : E, G z v w = G z w v)
    (s : ℝ) (y : E) (hz : (s, y) ∈ U) (a v w W : E) :
    let C := a36 G
    let B := aWu G R
    let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
    let P : E → E →L[ℝ] ℝ := fun x ↦
      (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
    let alpha := (B (s, (y, a))).2
    let beta := (fderiv ℝ B (s, (y, a)) (0, (v, w))).2
    G (s, y) (beta + fderiv ℝ C (s, y) (0, v) a a +
        (2 : ℝ) • C (s, y) a w + C (s, y) v (alpha + C (s, y) a a)) W -
      2 * s ^ 2 * (fderiv ℝ P y v W - P y (C (s, y) v W)) +
      (fderiv ℝ H y v a W - H y (C (s, y) v a) W - H y a (C (s, y) v W)) +
      H y (w + C (s, y) a v) W = 0 := by
  let C := a36 G
  let B := aWu G R
  let H : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ G (s, x) (1, 0)
  let P : E → E →L[ℝ] ℝ := fun x ↦
    (fderiv ℝ R (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hGa := (hG.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hGs : ∀ᶠ z in 𝓝 (s, y), ∀ v w, G z v w = G z w v := by
    filter_upwards [hU.mem_nhds hz] with z hz'
    exact hsym z hz'
  have hCs (u v : E) : C (s, y) u v = C (s, y) v u :=
    fQv G (s, y) hGa hGs u v
  have hlin := y5J G R U hU hG hR hpos
    s y hz a v w W
  have lV := qe4 G (s, y) hGa hGs (hpos _ hz)
    v ((B (s, (y, a))).2 + C (s, y) a a) W
  have atM := jFv G R s y a
    (C (s, y) v W) (hpos _ hz)
  change G (s, y) ((B (s, (y, a))).2 + C (s, y) a a) (C (s, y) v W) -
    2 * s ^ 2 * P y (C (s, y) v W) + H y a (C (s, y) v W) = 0 at atM
  change fderiv ℝ G (s, y) (0, v) ((B (s, (y, a))).2 + C (s, y) a a) W =
    G (s, y) (C (s, y) v ((B (s, (y, a))).2 + C (s, y) a a)) W +
      G (s, y) ((B (s, (y, a))).2 + C (s, y) a a) (C (s, y) v W) at lV
  change fderiv ℝ G (s, y) (0, v) ((B (s, (y, a))).2 + C (s, y) a a) W +
    G (s, y) ((fderiv ℝ B (s, (y, a)) (0, (v, w))).2 +
      fderiv ℝ C (s, y) (0, v) a a + C (s, y) w a + C (s, y) a w) W -
      2 * s ^ 2 * fderiv ℝ P y v W + fderiv ℝ H y v a W + H y w W = 0 at hlin
  rw [lV, hCs w a] at hlin
  change G (s, y) ((fderiv ℝ B (s, (y, a)) (0, (v, w))).2 +
      fderiv ℝ C (s, y) (0, v) a a + (2 : ℝ) • C (s, y) a w +
      C (s, y) v ((B (s, (y, a))).2 + C (s, y) a a)) W -
    2 * s ^ 2 * (fderiv ℝ P y v W - P y (C (s, y) v W)) +
    (fderiv ℝ H y v a W - H y (C (s, y) v a) W - H y a (C (s, y) v W)) +
    H y (w + C (s, y) a v) W = 0
  rw [hCs v a]
  simp only [two_smul, map_add, add_apply] at hlin atM ⊢
  linear_combination hlin - atM
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Topology
open Filter
namespace PoincareMT.xT
variable {E : Type*} [Qh E] [Qm ℝ E]
theorem y5P
    (C : ℝ × E → E →L[ℝ] E →L[ℝ] E) (x Y : ℝ → E) (s : ℝ)
    (a alpha w beta : E) (hC : Qx ℝ C (s, x s))
    (hx : Qj x a s) (hx2 : Qj (deriv x) alpha s)
    (hY : Qj Y w s) (hY2 : Qj (deriv Y) beta s) :
    Qj (fun r ↦ deriv Y r + C (r, x r) (deriv x r) (Y r))
      (beta + (fderiv ℝ C (s, x s) (1, a) a (Y s) +
        C (s, x s) alpha (Y s) + C (s, x s) a w)) s := by
  have hcomp : Qj (C ∘ fun r : ℝ ↦ (r, x r))
      ((fderiv ℝ C (s, x s)) (1, a)) s :=
    hC.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hx)
  have jwC : Qj
      (fun r ↦ (C (r, x r)) (deriv x r))
      (((fderiv ℝ C (s, x s)) (1, a)) a + (C (s, x s)) alpha) s := by
    have h := hcomp.clm_apply hx2
    simpa only [Function.comp_def, hx.deriv, map_zero, add_zero] using h
  have hpair : Qj
      (fun r ↦ (C (r, x r)) (deriv x r) (Y r))
      (((fderiv ℝ C (s, x s)) (1, a)) a (Y s) +
        (C (s, x s)) alpha (Y s) + (C (s, x s)) a w) s := by
    have h := jwC.clm_apply hY
    simpa only [hx.deriv, map_zero, add_zero, ContinuousLinearMap.add_apply] using h
  have hsum := hY2.add hpair
  convert! hsum using 1
theorem lv4
    (C : ℝ × E → E →L[ℝ] E →L[ℝ] E) (x Y : ℝ → E) (s : ℝ)
    (hC : Qx ℝ C (s, x s))
    (hsym : ∀ᶠ z in 𝓝 (s, x s), ∀ v w, C z v w = C z w v)
    (hx : Qx ℝ x s) (hx2 : Qx ℝ (deriv x) s)
    (hY : Qx ℝ Y s) (hY2 : Qx ℝ (deriv Y) s) :
    let z := (s, x s)
    let a := deriv x s
    let v := Y s
    let d : ℝ → E := fun r ↦ deriv Y r + C (r, x r) (deriv x r) (Y r)
    deriv d s + C z a (d s) +
      (fderiv ℝ C z (0, v) a a - fderiv ℝ C z (0, a) v a +
        C z v (C z a a) - C z a (C z v a)) - fderiv ℝ C z (1, 0) a v =
      deriv (deriv Y) s + fderiv ℝ C z (0, v) a a +
        (2 : ℝ) • C z a (deriv Y s) + C z v (deriv (deriv x) s + C z a a) := by
  dsimp only
  rw [(y5P C x Y s _ _ _ _ hC
    hx.hasDerivAt hx2.hasDerivAt hY.hasDerivAt hY2.hasDerivAt).deriv]
  have hp : ((1, deriv x s) : ℝ × E) = (1, 0) + (0, deriv x s) := by simp
  rw [hp]
  simp only [map_add, ContinuousLinearMap.add_apply, two_smul]
  rw [c1v C (s, x s) hC hsym (0, deriv x s) (deriv x s) (Y s),
    hsym.self_of_nhds (deriv x s) (Y s),
    hsym.self_of_nhds (deriv (deriv x) s) (Y s)]
  abel
end PoincareMT.xT
end
section
open scoped Manifold ContDiff Bundle BigOperators Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
noncomputable def aO4 (p q : M) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) q :=
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  (e.symmL ℝ q).comp (e.continuousLinearMapAt ℝ p)
theorem eXc (p q : M)
    (hq : q ∈ (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet)
    (v : Qb (𝓡 n) p) :
    aO4 p q v = FiberBundle.extend E v q := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  change e.symmL ℝ q (e.continuousLinearMapAt ℝ p v) = e.symm q (e ⟨p, v⟩).2
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hp]
  exact e.symmL_apply hq _
theorem deu (p : M) (v : Qb (𝓡 n) p) :
    (fun q ↦ aO4 p q v) =ᶠ[𝓝 p]
      FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)]
    with q hq
  exact eXc p q hq v
theorem fII (p : M) :
    aO4 p p = ContinuousLinearMap.id ℝ (Qb (𝓡 n) p) := by
  ext v
  rw [eXc p p (FiberBundle.mem_baseSet_trivializationAt' p),
    FiberBundle.extend_apply_self]
  rfl
theorem mhe (p : M) (v w : Qb (𝓡 n) p) :
    FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E (v + w) =ᶠ[𝓝 p]
      FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v +
        FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E w := by
  filter_upwards [deu p (v + w), deu p v,
    deu p w] with q hvw hv hw
  simp only [Pi.add_apply, ← hvw, ← hv, ← hw, map_add]
  rfl
theorem mhf (p : M) (a : ℝ) (v : Qb (𝓡 n) p) :
    FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E (a • v) =ᶠ[𝓝 p]
      a • FiberBundle.extend («E» := Qb (𝓡 n)) (x := p) E v := by
  filter_upwards [deu p (a • v), deu p v]
    with q hav hv
  simp only [Pi.smul_apply, ← hav, ← hv, map_smul]
  rfl
noncomputable def j1k (p q : M)
    (hq : q ∈ (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet) :
    Qb (𝓡 n) p ≃L[ℝ] Qb (𝓡 n) q :=
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  (e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt' p)).trans
    (e.continuousLinearEquivAt ℝ q hq).symm
theorem j2L (p q : M)
    (hq : q ∈ (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet) :
    (j1k p q hq : Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) q) =
      aO4 p q := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  ext v
  change (e.continuousLinearEquivAt ℝ q hq).symm
      (e.continuousLinearEquivAt ℝ p (FiberBundle.mem_baseSet_trivializationAt' p) v) = _
  rw [e.symm_continuousLinearEquivAt_eq hq,
    e.coe_continuousLinearEquivAt_eq (FiberBundle.mem_baseSet_trivializationAt' p)]
  rfl
theorem eLR (p : M) (v : Qb (𝓡 n) p) :
    Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞
      (T% (fun q ↦ aO4 p q v))
      (trivializationAt E (Qb (𝓡 n) : M → Type _) p).baseSet := by
  let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
  suffices Qg (𝓡 n) (𝓡 n) ∞
      (fun q ↦ (e ⟨q, aO4 p q v⟩).2) e.baseSet by
    intro q hq
    rw [e.contMDiffWithinAt_section _ hq]
    exact this q hq
  have h : Qg (𝓡 n) (𝓡 n) ∞ (fun _ : M ↦ (e ⟨p, v⟩).2) e.baseSet :=
    contMDiffOn_const
  exact h.congr fun q hq ↦ by
    rw [eXc p q hq]
    simp only [FiberBundle.extend]
    change (e ⟨q, e.symm q (e ⟨p, v⟩).2⟩).2 = (e ⟨p, v⟩).2
    simp [hq]
noncomputable def bsW {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X : Qb (𝓡 n) p) :
    Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) p) :=
    VectorBundle.finiteDimensional ℝ E (Qb (𝓡 n) : M → Type _) p
  let L : Qb (𝓡 n) p →ₗ[ℝ] Qb (𝓡 n) p := {
    toFun := fun v ↦ D.connection (FiberBundle.extend E v) p X
    map_add' := by
      intro v w
      have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) E v
      have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) E w
      have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) E (v + w))
        (mdifferentiableAt_add_section hv hw) (by simp) (mhe p v w)
      rw [hc, D.connection.isCovariantDerivativeOnUniv.add hv hw]
      rfl
    map_smul' := by
      intro a v
      have hv := FiberBundle.mdifferentiableAt_extend (𝓡 n) E v
      have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) E (a • v))
        (hv.smul_const_section (a := a)) (by simp) (mhf p a v)
      rw [hc, D.connection.isCovariantDerivativeOnUniv.smul_const a hv]
      rfl }
  exact L.toContinuousLinearMap
theorem gLU {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v : Qb (𝓡 n) p) :
    bsW D p X v = D.connection (FiberBundle.extend E v) p X :=
  rfl
theorem mhg {g : RiemannianMetric n M}
    (D : aO g) (p : M) (X v w : Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ g.inner q (aO4 p q v) (aO4 p q w)) p X =
      g.inner p (bsW D p X v) w +
        g.inner p v (bsW D p X w) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq (FiberBundle.extend E X)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) E v)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n) E w)
  have heq : (fun q ↦ g.inner q (aO4 p q v) (aO4 p q w)) =ᶠ[𝓝 p]
      (fun q ↦ g.inner q (FiberBundle.extend E v q) (FiberBundle.extend E w q)) := by
    filter_upwards [deu p v, deu p w]
      with q hv hw
    rw [hv, hw]
  rw [mvfderiv, heq.mfderiv_eq]
  simpa only [FiberBundle.extend_apply_self, gLU,
    mvfderiv] using! h
theorem jrb {g : RiemannianMetric n M}
    (D : aO g) {k : ℕ} (T : r6 n M k)
    (p : M) (X : Qb (𝓡 n) p) (v : Fin k → Qb (𝓡 n) p) :
    mvfderiv (𝓡 n) (fun q ↦ T q (fun i ↦ aO4 p q (v i))) p X =
      D.j7 T p (Fin.cons X v) +
        ∑ i, T p (Function.update v i (bsW D p X (v i))) := by
  classical
  have heq : (fun q ↦ T q (fun i ↦ aO4 p q (v i))) =ᶠ[𝓝 p]
      (fun q ↦ T q (fun i ↦ FiberBundle.extend E (v i) q)) := by
    let e := trivializationAt E (Qb (𝓡 n) : M → Type _) p
    filter_upwards [e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p)]
      with q hq
    simp only [eXc p q hq]
  have z8 : D.j7 T p (Fin.cons X v) =
      mvfderiv (𝓡 n) (fun q ↦ T q (fun i ↦ FiberBundle.extend E (v i) q)) p X -
        ∑ i, T p (Function.update v i (bsW D p X (v i))) := by
    rfl
  rw [z8, sub_add_cancel, mvfderiv, heq.mfderiv_eq]
  rfl
end PoincareMT.xT
end
section
open Set Filter Metric
open scoped ContDiff Topology NNReal
namespace PoincareMT.abG
variable {E : Type*} [Qh E] [Qu ℝ E]
noncomputable def cT7 (K : ℝ) (x : E) : ℝ := K * ‖x‖ ^ 2 / 2
theorem mjM (K : ℝ) : Ja ℝ ∞ (cT7 (E := E) K) :=
  (contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2
theorem y2h (K : ℝ) (x : E) :
    fderiv ℝ (cT7 K) x = K • innerSL ℝ x := by
  have heq : cT7 (E := E) K = fun y ↦ (K / 2) • ‖y‖ ^ 2 := by
    funext y
    simp only [cT7, smul_eq_mul]
    ring
  rw [heq]
  change fderiv ℝ ((K / 2) • fun y : E ↦ ‖y‖ ^ 2) x = _
  rw [((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (K / 2)).fderiv]
  ext v
  simp only [smul_apply, two_smul, add_apply,
    smul_eq_mul]
  ring
theorem qdE {f g : E → ℝ} {x : E}
    (hf : Qo ℝ 2 f x) (hg : Qo ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hy hy'
    exact fderiv_fun_add (hy.differentiableAt two_ne_zero) (hy'.differentiableAt two_ne_zero)
  rw [heq.fderiv_eq]
  exact fderiv_fun_add ((hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
theorem y2f {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hfd : Differentiable ℝ f) {K : ℝ} (hK : 0 ≤ K) {x x₀ : E} {r : ℝ}
    (hx : x ∈ ball x₀ r) :
    ‖fderiv ℝ (fun y ↦ f y + cT7 K y) x‖ ≤
      L + K * (‖x₀‖ + r) := by
  have hq := (mjM (E := E) K).differentiable (by simp)
  rw [fderiv_fun_add (hfd x) (hq x), y2h]
  have hnorm : ‖x‖ ≤ ‖x₀‖ + r := by
    calc
      ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_le_norm_sub_add _ _
      _ ≤ r + ‖x₀‖ := add_le_add (mem_ball_iff_norm.mp hx).le le_rfl
      _ = ‖x₀‖ + r := add_comm _ _
  calc
    _ ≤ ‖fderiv ℝ f x‖ + ‖K • innerSL ℝ x‖ := norm_add_le _ _
    _ = ‖fderiv ℝ f x‖ + K * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hK, innerSL_apply_norm]
    _ ≤ L + K * (‖x₀‖ + r) := add_le_add (norm_fderiv_le_of_lipschitz ℝ hf)
      (mul_le_mul_of_nonneg_left hnorm hK)
theorem y2g {f : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hf : Ja ℝ 2 f) (aUd : ConcaveOn ℝ U f)
    {x : E} (hx : x ∈ U) (K : ℝ) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ f y + cT7 K y)) x v v ≤ K * ‖v‖ ^ 2 := by
  have hq := (mjM (E := E) K).of_le
    (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hs := qdc (f := fun y ↦ f y + cT7 K y)
    x v (t := 0) (by simpa only [zero_smul, add_zero] using (hf.add hq).contDiffAt) K
  simp only [cT7, add_sub_cancel_right, zero_smul, add_zero] at hs
  rw [j2z hf.contDiffAt v] at hs
  have hn := y2i hU hf.contDiffOn aUd hx v
  simp only [cT7]
  linarith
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
theorem y1H
    (ko : Icc (T - iE) T ⊆ J)
    (z : M × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE) :
    Jh (fun w : M × ℝ ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ)
      w.1 ((F.metric (T - w.2)).inner w.1)) z := by
  have htime : T - z.2 ∈ Ioo (T - iE) T := by
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hnhds : J ×ˢ (univ : Set M) ∈ 𝓝 (T - z.2, z.1) :=
    Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime, mem_univ _⟩)
      (fun _ hw ↦ ⟨ko ⟨hw.1.1.le, hw.1.2.le⟩, hw.2⟩)
  have d7 : Jh (fun w : ℝ × M ↦ Bundle.TotalSpace.mk'
      (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ)
      w.2 ((F.metric w.1).inner w.2)) (T - z.2, z.1) :=
    F.smooth.continuousOn.continuousAt hnhds
  exact d7.comp (f := fun w : M × ℝ ↦ (T - w.2, w.1))
    ((continuous_const.sub continuous_snd).prodMk continuous_fst).continuousAt
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 400000 in
theorem y08
    (ko : Icc (T - iE) T ⊆ J)
    (z : M × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE) :
    ∃ U : Set (M × ℝ), IsOpen U ∧ z ∈ U ∧ U ⊆ univ ×ˢ Ioo 0 iE ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ w ∈ U, ∀ v : Qb (𝓡 n) w.1,
        (F.metric (T - w.2)).cV w.1 v ≤
          K * (F.metric T).cV w.1 v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨(F.metric T).inner, (F.metric T).toContinuousRiemannianMetric.continuous,
      fun _ _ _ ↦ rfl⟩⟩
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) z.1
  let B : M × ℝ → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ := fun w ↦
    inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
      (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun q ↦ Qb (𝓡 n) q →L[ℝ] ℝ)
      z.1 w.1 z.1 w.1 ((F.metric (T - w.2)).inner w.1)
  have hB : Jh B z := by
    have h := y1H (F := F) ko z hz
    rw [continuousAt_hom_bundle] at h
    exact h.2
  let A : ℝ := ‖B z‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hnorm : Qp (fun L : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ ↦ ‖L‖) :=
    continuous_norm (E := Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
  have a34 : ∀ᶠ w in 𝓝 z, ‖B w‖ < A :=
    (hnorm.continuousAt.comp hB) (eventually_lt_nhds (lt_add_one _))
  obtain ⟨L, hL, biT⟩ := eventually_norm_trivializationAt_lt
    (Qa ℝ (Fin n)) (Qb (𝓡 n)) z.1
  have aMX : ∀ᶠ q in 𝓝 z.1, q ∈ e.baseSet :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' z.1)
  have iJ : {w : M × ℝ | w ∈ univ ×ˢ Ioo 0 iE ∧ w.1 ∈ e.baseSet ∧
      ‖B w‖ < A ∧ ‖e.continuousLinearMapAt ℝ w.1‖ < L} ∈ 𝓝 z := by
    filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds hz,
      continuous_fst.continuousAt aMX, a34,
      continuous_fst.continuousAt biT] with w htime hsource hB' hL'
    exact ⟨htime, hsource, hB', hL'⟩
  obtain ⟨U, hU, hUopen, hzU⟩ := mem_nhds_iff.mp iJ
  refine ⟨U, hUopen, hzU, fun w hw ↦ (hU hw).1,
    Real.sqrt A * L, mul_nonneg (Real.sqrt_nonneg _) hL.le, ?_⟩
  intro w hw v
  obtain ⟨_, hsource, hBw, hLw⟩ := hU hw
  let v' := e.continuousLinearMapAt ℝ w.1 v
  have hv' : ‖v'‖ ≤ L * ‖v‖ :=
    (e.continuousLinearMapAt ℝ w.1).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right hLw.le (norm_nonneg _))
  have hvalue : (F.metric (T - w.2)).inner w.1 v v = B w v' v' := by
    dsimp only [B]
    rw [inCoordinates_apply_eq₂ hsource hsource (mem_univ _)]
    change _ = (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ w.1
      ((F.metric (T - w.2)).inner w.1 (e.symm w.1 v') (e.symm w.1 v'))
    simp only [v', Trivialization.continuousLinearMapAt_apply,
      Trivialization.symm_linearMapAt e hsource,
      Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
  have hsq : (F.metric (T - w.2)).inner w.1 v v ≤
      (Real.sqrt A * L * ‖v‖) ^ 2 := calc
    _ = B w v' v' := hvalue
    _ ≤ ‖B w v' v'‖ := le_abs_self _
    _ ≤ ‖B w‖ * ‖v'‖ * ‖v'‖ := (B w).le_opNorm₂ v' v'
    _ ≤ A * (L * ‖v‖) * (L * ‖v‖) := by gcongr
    _ = (Real.sqrt A * L * ‖v‖) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
      ring
  have aB7 : (F.metric T).cV w.1 v = ‖v‖ :=
    (norm_eq_sqrt_real_inner v).symm
  rw [aB7]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, hsq⟩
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
theorem y1I
    (ko : Icc (T - iE) T ⊆ J)
    (z : M × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE) :
    Qv ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod 𝓘(ℝ,
        Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun w : M × ℝ ↦ Bundle.TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun q : M ↦ Qb (𝓡 n) q →L[ℝ] Qb (𝓡 n) q →L[ℝ] ℝ)
        w.1 ((F.metric (T - w.2)).inner w.1)) z := by
  have htime : T - z.2 ∈ Ioo (T - iE) T := by
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hnhds : J ×ˢ (univ : Set M) ∈ 𝓝 (T - z.2, z.1) :=
    Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨htime, mem_univ _⟩)
      (fun _ hw ↦ ⟨ko ⟨hw.1.1.le, hw.1.2.le⟩, hw.2⟩)
  have d7 := F.smooth.contMDiffAt hnhds
  exact d7.comp z
    ((contMDiffAt_const.sub contMDiffAt_snd).prodMk contMDiffAt_fst)
noncomputable def cn6 (F : bY n M J) (T : ℝ) (q₀ : M)
    (w : M × ℝ) : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ :=
  inCoordinates (Qa ℝ (Fin n)) (Qb (𝓡 n))
    (Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun q ↦ Qb (𝓡 n) q →L[ℝ] ℝ)
    q₀ w.1 q₀ w.1 ((F.metric (T - w.2)).inner w.1)
set_option backward.isDefEq.respectTransparency false in
theorem y1J
    (ko : Icc (T - iE) T ⊆ J)
    (z : M × ℝ) (hz : z ∈ univ ×ˢ Ioo 0 iE) :
    Qv ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      ∞ (cn6 F T z.1) z := by
  have h := y1I (F := F) ko z hz
  rw [contMDiffAt_hom_bundle] at h
  exact h.2
set_option backward.isDefEq.respectTransparency false in
theorem eei (q₀ : M) (w : M × ℝ)
    (hw : w.1 ∈ (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q₀).baseSet)
    (v v' : Qb (𝓡 n) w.1) :
    cn6 F T q₀ w
      ((trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q₀).continuousLinearMapAt ℝ w.1 v)
      ((trivializationAt (Qa ℝ (Fin n))
        (Qb (𝓡 n)) q₀).continuousLinearMapAt ℝ w.1 v') =
      (F.metric (T - w.2)).inner w.1 v v' := by
  unfold cn6
  rw [inCoordinates_apply_eq₂ hw hw (mem_univ _)]
  simp only [Trivialization.continuousLinearMapAt_apply,
    Trivialization.symm_linearMapAt _ hw]
  change (Bundle.Trivial.trivialization M ℝ).linearMapAt ℝ w.1 _ = _
  simp only [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply]
noncomputable def bGw (F : bY n M J) (T : ℝ) (q₀ : M)
    (z : Qa ℝ (Fin n) × ℝ) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  cn6 F T q₀ ((extChartAt (𝓡 n) q₀).symm z.1, z.2)
set_option backward.isDefEq.respectTransparency false in
theorem f1M
    (ko : Icc (T - iE) T ⊆ J)
    (q₀ : M) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qo ℝ ∞ (bGw F T q₀)
      (extChartAt (𝓡 n) q₀ q₀, τ) := by
  have hi : Qv (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) q₀).symm
      (extChartAt (𝓡 n) q₀ q₀) :=
    (contMDiffOn_extChartAt_symm q₀).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 n) q₀)
  have h := y1J (F := F) ko
    (q₀, τ) ⟨mem_univ _, hτ, hmax⟩
  have hpre : Qv ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun w : Qa ℝ (Fin n) × ℝ ↦
        ((extChartAt (𝓡 n) q₀).symm w.1, w.2))
      (extChartAt (𝓡 n) q₀ q₀, τ) :=
    (hi.comp (f := fun w : Qa ℝ (Fin n) × ℝ ↦ w.1)
      (extChartAt (𝓡 n) q₀ q₀, τ) contMDiffAt_fst).prodMk contMDiffAt_snd
  have h' : Qv ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
      ∞ (cn6 F T q₀)
      ((extChartAt (𝓡 n) q₀).symm (extChartAt (𝓡 n) q₀ q₀), τ) := by
    simpa only [extChartAt_to_inv] using h
  have hcomp := h'.comp
    (f := fun w : Qa ℝ (Fin n) × ℝ ↦
      ((extChartAt (𝓡 n) q₀).symm w.1, w.2))
    (extChartAt (𝓡 n) q₀ q₀, τ) hpre
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
  exact hcomp.contDiffAt
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem f1N (q : M) (v : Qb (𝓡 n) q)
    {x : M} (hx : x ∈ (chartAt (Qa ℝ (Fin n)) q).source) :
    FiberBundle.extend (Qa ℝ (Fin n)) v x =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q x) v := by
  let tr := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) q
  have hself : (tr ⟨q, v⟩).2 = v := by
    rw [← tr.continuousLinearMapAt_apply_of_mem ℝ
      (FiberBundle.mem_baseSet_trivializationAt' q) v]
    change (trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n)) q).continuousLinearMapAt ℝ q v = v
    rw [TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ _),
      mfderiv_extChartAt_self]
    rfl
  change tr.symm x ((tr ⟨q, v⟩).2) = _
  rw [hself, ← tr.symmL_apply (R := ℝ) hx]
  have he := TangentBundle.symmL_trivializationAt (I := 𝓡 n) hx
  simpa only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, tr] using!
    congrArg (fun D ↦ D v) he
set_option backward.isDefEq.respectTransparency false in
theorem qdk (q : M) (v : Qb (𝓡 n) q)
    {y : Qa ℝ (Fin n)} (hy : y ∈ (extChartAt (𝓡 n) q).target) :
    VectorField.mpullbackWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm
      (FiberBundle.extend (Qa ℝ (Fin n)) v) univ y = v := by
  have hx : (extChartAt (𝓡 n) q).symm y ∈ (chartAt (Qa ℝ (Fin n)) q).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡 n) q).map_target hy
  rw [VectorField.mpullbackWithin_apply,
    f1N q v hx,
    (extChartAt (𝓡 n) q).right_inv hy]
  have hi := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) hy
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hi ⊢
  exact hi.inverse_apply_eq.mpr rfl
set_option backward.isDefEq.respectTransparency false in
theorem y1f (q : M) (v w : Qb (𝓡 n) q) :
    VectorField.mlieBracket (𝓡 n)
      (FiberBundle.extend (Qa ℝ (Fin n)) v)
      (FiberBundle.extend (Qa ℝ (Fin n)) w) q = 0 := by
  have hg (a : Qb (𝓡 n) q) :
      VectorField.mpullbackWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm
        (FiberBundle.extend (Qa ℝ (Fin n)) a) univ =ᶠ[𝓝 (extChartAt (𝓡 n) q q)]
          (fun _ ↦ a) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 n) q] with y hy
    exact qdk q a hy
  rw [VectorField.mlieBracket, VectorField.mlieBracketWithin_apply]
  simp only [modelWithCornersSelf_coe, range_id, preimage_univ, inter_univ,
    mfderiv_extChartAt_self, ContinuousLinearMap.inverse_id,
    VectorField.lieBracketWithin_univ]
  rw [(hg v).lieBracket_vectorField_eq (hg w)]
  simp [VectorField.lieBracket]
set_option backward.isDefEq.respectTransparency false in
theorem gMs {f : M → ℝ} (q : M)
    (v : Qb (𝓡 n) q) {x : M}
    (hx : x ∈ (chartAt (Qa ℝ (Fin n)) q).source)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) f x) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) q).symm) (extChartAt (𝓡 n) q x) v =
      mvfderiv (𝓡 n) f x (FiberBundle.extend (Qa ℝ (Fin n)) v x) := by
  have hx' : x ∈ (extChartAt (𝓡 n) q).source := by
    simpa only [extChartAt_source] using hx
  have he : Qf (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) q).symm
      (extChartAt (𝓡 n) q x) := by
    simpa only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n)
        ((extChartAt (𝓡 n) q).map_source hx'))
  have hc := mfderiv_comp_apply_of_eq (extChartAt (𝓡 n) q x) hf he
    ((extChartAt (𝓡 n) q).left_inv hx') v
  rw [mfderiv_eq_fderiv] at hc
  rw [f1N q v hx]
  exact hc
theorem qdn {f : M → ℝ} (q : M)
    (hf : Qf (𝓡 n) (𝓘(ℝ, ℝ)) f q) (v : Qb (𝓡 n) q) :
    fderiv ℝ (f ∘ (extChartAt (𝓡 n) q).symm) (extChartAt (𝓡 n) q q) v =
      mvfderiv (𝓡 n) f q v := by
  simpa only [FiberBundle.extend_apply_self] using
    gMs q v (mem_chart_source _ _) hf
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem f0S (g : RiemannianMetric n M) (q : M)
    (v w : Qa ℝ (Fin n)) :
    g.inner q (apY g q v) (apY g q w) = inner ℝ v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (apY g q).inner_map_map v w
theorem gLl (g : RiemannianMetric n M) (q : M) (i j : Fin n) :
    g.inner q (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        if i = j then 1 else 0 := by
  rw [f0S]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
set_option backward.isDefEq.respectTransparency false in
theorem j0z (g : RiemannianMetric n M) (q : M)
    (f : Qb (𝓡 n) q → ℝ) :
    (∑ i : Fin n, f (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))) =
      ∑ i, f (g.orthonormalBasis q i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  simp only [apY, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.repr_symm_single, OrthonormalBasis.reindex_apply]
  exact Equiv.sum_comp (finCongr hdim).symm (fun i ↦ f (g.orthonormalBasis q i))
theorem meB (g : RiemannianMetric n M) (D : aO g)
    (q : M) :
    (∑ i : Fin n, D.e4 q
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))) =
        D.aF q :=
  j0z g q (fun v ↦ D.e4 q v v)
theorem qdv (g : RiemannianMetric n M) (D : aO g)
    (f : M → ℝ) (q : M) :
    (∑ i : Fin n, D.k8 f q
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))) =
        D.laplacian f q :=
  j0z g q (fun v ↦ D.k8 f q v v)
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
def jSX : Prop :=
  ∀ (M : Type u) [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [CompactSpace M] [ConnectedSpace M] [T3Space M] [SecondCountableTopology M],
    ∀ T : ℝ, 0 < T → ∀ F : bY 3 M (Set.Ico 0 T),
      (∀ x : M, ∀ v w : Qb (𝓡 3) x,
        aO.afl (F.metric 0) x v w →
          0 < (F.connection 0).oH x v w) →
      (∀ L s : ℝ, s < T → ∃ t ∈ Set.Ioo (max 0 s) T, ∃ x : M,
        L < (F.connection t).iQ x) →
      ∀ L : ℝ, ∃ s : ℝ, 0 ≤ s ∧ s < T ∧
        ∀ t ∈ Set.Ioo s T, ∀ x : M, L ≤ (F.connection t).aF x
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem iu8
    {ι : Type u} {X : Type v} [Qc X] [Qd E X]
    [Qe (𝓡 3) ∞ X] [T3Space X]
    (c : ι → Jb (𝓡 3) (𝓡 3) X E ∞)
    {V : Set X} (hV : Qq V) (hVne : V.Nonempty)
    (hcover : ∀ x ∈ V, ∃ i, x ∈ (c i).source) :
    ∃ s : Finset V, s.Nonempty ∧
      ∃ index : s → ι, ∃ K : s → Set E,
        (∀ j, Qq (K j)) ∧ (∀ j, K j ⊆ (c (index j)).target) ∧
        ∀ x ∈ V, ∃ j, x ∈ (c (index j)).source ∧ c (index j) x ∈ K j := by
  classical
  let : Ji X := ChartedSpace.locallyCompactSpace E X
  choose index hindex using fun x : V => hcover x x.property
  have hlocal (x : V) : ∃ W : Set X, IsOpen W ∧ x.val ∈ W ∧
      closure W ⊆ (c (index x)).source ∧ Qq (closure W) := by
    obtain ⟨W, hW, hxW, cu3, biE⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton
        (c (index x)).open_source (singleton_subset_iff.mpr (hindex x))
    exact ⟨W, hW, hxW (mem_singleton x.val), cu3, biE⟩
  choose W hW hxW cu3 biE using hlocal
  obtain ⟨s, hs⟩ := hV.elim_finite_subcover W hW (by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  have hsne : s.Nonempty := by
    obtain ⟨x, hx⟩ := hVne
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hjs, _⟩ := mem_iUnion.mp hj
    exact ⟨j, hjs⟩
  refine ⟨s, hsne, fun j => index j.val,
    fun j => c (index j.val) '' closure (W j.val), ?_, ?_, ?_⟩
  · intro j
    exact (biE j.val).image_of_continuousOn
      ((c (index j.val)).contMDiffOn_toFun.continuousOn.mono (cu3 j.val))
  · intro j
    rintro _ ⟨x, hx, rfl⟩
    exact (c (index j.val)).map_source (cu3 j.val hx)
  · intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hjs, pFG⟩ := mem_iUnion.mp hj
    exact ⟨⟨j, hjs⟩, cu3 j (subset_closure pFG), ⟨x, subset_closure pFG, rfl⟩⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qc M] [Qd E M]
  [Qe (𝓡 3) ∞ M]
omit [Qe (𝓡 3) ∞ M] in
theorem pFv
    (c : Jb (𝓡 3) (𝓡 3) M E ∞)
    {phi : E → M} {x : E}
    (jw : Qf (𝓡 3) (𝓡 3) phi x)
    (hx : phi x ∈ c.source) :
    (mfderiv (𝓡 3) (𝓡 3) c.symm (c (phi x))).comp
        (fderiv ℝ ((c : M → E) ∘ phi) x) =
      mfderiv (𝓡 3) (𝓡 3) phi x := by
  have hc := (c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hci := (c.contMDiffOn_invFun.contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have heq : (c.symm : E → M) ∘ ((c : M → E) ∘ phi) =ᶠ[𝓝 x] phi := by
    filter_upwards [jw.continuousAt.tendsto.eventually (c.open_source.mem_nhds hx)]
      with y hy
    exact c.left_inv hy
  have hd := mfderiv_comp x hci (hc.comp x jw)
  rw [mfderiv_eq_fderiv] at hd
  exact hd.symm.trans heq.mfderiv_eq
theorem pFw
    (g : RiemannianMetric 3 M)
    (c : Jb (𝓡 3) (𝓡 3) M E ∞)
    {phi : E → M} {x : E}
    (jw : Qf (𝓡 3) (𝓡 3) phi x)
    (hx : phi x ∈ c.source) :
    (g.c7 c.symm (c (phi x))).bilinearComp
        (fderiv ℝ ((c : M → E) ∘ phi) x)
        (fderiv ℝ ((c : M → E) ∘ phi) x) = g.c7 phi x := by
  have hd := pFv c jw hx
  ext v w
  change g.inner _
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c (phi x))
        (fderiv ℝ ((c : M → E) ∘ phi) x v))
      (mfderiv (𝓡 3) (𝓡 3) c.symm (c (phi x))
        (fderiv ℝ ((c : M → E) ∘ phi) x w)) =
    g.inner (phi x) (mfderiv (𝓡 3) (𝓡 3) phi x v)
      (mfderiv (𝓡 3) (𝓡 3) phi x w)
  exact (congrArg₂ (fun V W : E => g.inner (c.symm (c (phi x))) V W)
    (congrArg (fun A => A v) hd) (congrArg (fun A => A w) hd)).trans
      (congrArg (fun y : M => g.inner y (mfderiv (𝓡 3) (𝓡 3) phi x v)
        (mfderiv (𝓡 3) (𝓡 3) phi x w)) (c.left_inv hx))
theorem pFD
    (g : RiemannianMetric 3 M)
    (c : Jb (𝓡 3) (𝓡 3) M E ∞) :
    Qk ℝ ∞ (g.c7 c.symm) c.target ∧
      ∀ y ∈ c.target, (g.c7 c.symm y).IsInvertible := by
  constructor
  · intro y hy
    exact (g.aii
      (c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hy))).contDiffWithinAt
  · intro y hy
    have hlocal := c.symm.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hy
    exact g.aVi
      (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem gHk
    {M : ℕ → Type u} [∀ k, Qc (M k)] [∀ k, Qd E (M k)]
    {X : Type v} [Qc X] [Qd E X]
    (U : ℕ → Set X) (hU : ∀ k, IsOpen (U k)) (hmono : Monotone U)
    (hcover : (⋃ k, U k) = univ)
    (phi : ∀ k, Jb (𝓡 3) (𝓡 3) X (M k) ∞)
    (hsource : ∀ k, (phi k).source = U k)
    (c : Jb (𝓡 3) (𝓡 3) X E ∞)
    {K : Set E} (hK : Qq K) (aWm : K ⊆ c.target) :
    (∀ k, (((phi k).symm.trans c).symm : E → M k) = phi k ∘ c.symm) ∧
      ∀ᶠ k in atTop, K ⊆ ((phi k).symm.trans c).target := by
  have hcompact : Qq (c.symm '' K) := hK.image_of_continuousOn
    (c.contMDiffOn_invFun.continuousOn.mono aWm)
  obtain ⟨j, hj⟩ := hcompact.elim_directed_cover U hU
    (by rw [hcover]; exact subset_univ _) hmono.directed_le
  refine ⟨fun _ => rfl, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk x hx
  change x ∈ c.target ∧ c.symm x ∈ (phi k).source
  rw [hsource k]
  exact ⟨aWm hx, hmono hk (hj (mem_image_of_mem c.symm hx))⟩
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xsl
    {n : ℕ} {ι : Type*} {P : ι → Type*}
    [∀ i, Qc (P i)]
    [∀ i, Qd (Qa ℝ (Fin n)) (P i)]
    [∀ i, Qe (𝓡 n) ∞ (P i)]
    (O : avO P)
    [Qd (Qa ℝ (Fin n)) (Quotient O.setoid)]
    [Qe (𝓡 n) ∞ (Quotient O.setoid)]
    (hq : ∀ i, Qs (𝓡 n) (𝓡 n) ∞ (O.include i))
    (i j : ι)
    (ht : Qg (𝓡 n) (𝓡 n) ∞ (O.transition i j) (O.transition i j).source)
    (gi : RiemannianMetric n (P i)) (gj : RiemannianMetric n (P j))
    (d7 : ∀ x ∈ (O.transition i j).source, ∀ a b,
      gi.inner x a b = gj.inner (O.transition i j x)
        (mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x a)
        (mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x b))
    (x : P i) (y : P j) (hxy : O.include i x = O.include j y)
    (a b : Qb (𝓡 n) x) (c d : Qb (𝓡 n) y)
    (ha : mfderiv (𝓡 n) (𝓡 n) (O.include i) x a =
      mfderiv (𝓡 n) (𝓡 n) (O.include j) y c)
    (hb : mfderiv (𝓡 n) (𝓡 n) (O.include i) x b =
      mfderiv (𝓡 n) (𝓡 n) (O.include j) y d) :
    gi.inner x a b = gj.inner y c d := by
  obtain ⟨hx, hxy⟩ := (O.bZv i j x y).mp hxy
  change O.transition i j x = y at hxy
  subst y
  have iJ : O.include j ∘ O.transition i j =ᶠ[𝓝 x] O.include i := by
    filter_upwards [(O.transition i j).open_source.mem_nhds hx] with z hz
    exact ((O.bZv i j z _).mpr ⟨hz, rfl⟩).symm
  have hdt := (ht.contMDiffAt ((O.transition i j).open_source.mem_nhds hx)).mdifferentiableAt
    (by simp)
  have hderiv : (mfderiv (𝓡 n) (𝓡 n) (O.include j) (O.transition i j x)).comp
      (mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x) =
        mfderiv (𝓡 n) (𝓡 n) (O.include i) x := by
    rw [← mfderiv_comp x ((hq j).mdifferentiable (by simp) _) hdt]
    exact iJ.mfderiv_eq
  let L := (hq j).mfderivToContinuousLinearEquiv (by simp) (O.transition i j x)
  have hac : mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x a = c := by
    apply L.injective
    exact (congrArg (fun A => A a) hderiv).trans ha
  have hbd : mfderiv (𝓡 n) (𝓡 n) (O.transition i j) x b = d := by
    apply L.injective
    exact (congrArg (fun A => A b) hderiv).trans hb
  simpa only [hac, hbd] using d7 x hx a b
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
variable {n : ℕ} {M P N : Type*}
  [Qc M] [Qc P] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) P]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ P] [Qe (𝓡 n) ∞ N]
omit [Qe (𝓡 n) ∞ N] in
theorem lWC
    (q : M → N) (r : P → N)
    (hq : Qs (𝓡 n) (𝓡 n) ∞ q)
    (hr : Qs (𝓡 n) (𝓡 n) ∞ r)
    (g : RiemannianMetric n M) (h : RiemannianMetric n P)
    (d7 : ∀ x y, q x = r y → ∀ a b c d,
      mfderiv (𝓡 n) (𝓡 n) q x a = mfderiv (𝓡 n) (𝓡 n) r y c →
      mfderiv (𝓡 n) (𝓡 n) q x b = mfderiv (𝓡 n) (𝓡 n) r y d →
      g.inner x a b = h.inner y c d)
    (V : Opens N)
    (x : bT3 q hq V)
    (y : bT3 r hr V)
    (hxy : bm8 q hq V x = bm8 r hr V y)
    (a b : Qb (𝓡 n) x) (c d : Qb (𝓡 n) y)
    (ha : mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x a =
      mfderiv (𝓡 n) (𝓡 n) (bm8 r hr V) y c)
    (hb : mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x b =
      mfderiv (𝓡 n) (𝓡 n) (bm8 r hr V) y d) :
    (g.atF Subtype.val
      (Poincare.auM (𝓡 n)
        (bT3 q hq V))).inner x a b =
    (h.atF Subtype.val
      (Poincare.auM (𝓡 n)
        (bT3 r hr V))).inner y c d := by
  have hqx := jTl q hq V x
  have hry := jTl r hr V y
  apply d7 x.val y.val (congrArg Subtype.val hxy) _ _ _ _
  · calc
      _ = mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N)
          (bm8 q hq V x)
          (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x a) :=
        (congrArg (fun A => A a) hqx).symm
      _ = mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N)
          (bm8 r hr V y)
          (mfderiv (𝓡 n) (𝓡 n) (bm8 r hr V) y c) :=
        congrArg₂ (fun (z : V) (v : Qa ℝ (Fin n)) =>
          mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N) z v) hxy ha
      _ = _ := congrArg (fun A => A c) hry
  · calc
      _ = mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N)
          (bm8 q hq V x)
          (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x b) :=
        (congrArg (fun A => A b) hqx).symm
      _ = mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N)
          (bm8 r hr V y)
          (mfderiv (𝓡 n) (𝓡 n) (bm8 r hr V) y d) :=
        congrArg₂ (fun (z : V) (v : Qa ℝ (Fin n)) =>
          mfderiv (𝓡 n) (𝓡 n) (Subtype.val : V → N) z v) hxy hb
      _ = _ := congrArg (fun A => A d) hry
omit [Qc P] [Qd (Qa ℝ (Fin n)) P]
  [Qe (𝓡 n) ∞ P] in
theorem pGe
    (q : M → N) (hq : Qs (𝓡 n) (𝓡 n) ∞ q)
    (g : RiemannianMetric n M) (g0 : RiemannianMetric n N)
    (yP : ∀ x a b, g.inner x a b = g0.inner (q x)
      (mfderiv (𝓡 n) (𝓡 n) q x a) (mfderiv (𝓡 n) (𝓡 n) q x b))
    (V : Opens N) (x : bT3 q hq V)
    (a b : Qb (𝓡 n) x) :
    (g.atF Subtype.val
      (Poincare.auM (𝓡 n)
        (bT3 q hq V))).inner x a b =
    (g0.atF Subtype.val
      (Poincare.auM (𝓡 n) V)).inner
      (bm8 q hq V x)
      (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x a)
      (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x b) := by
  have hq' := jTl q hq V x
  change g.inner x.val _ _ = g0.inner (q x.val) _ _
  rw [yP]
  exact congrArg₂ (fun v w : Qa ℝ (Fin n) => g0.inner (q x.val) v w)
    (congrArg (fun A => A a) hq').symm (congrArg (fun A => A b) hq').symm
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.je
variable {n : ℕ} {M N : Type*}
  [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
theorem lWy
    (q : M → N) (hq : Qs (𝓡 n) (𝓡 n) ∞ q)
    (V : Opens N) (x : bT3 q hq V) :
    mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x =
      mfderiv (𝓡 n) (𝓡 n) q x.val := by
  have h := jTl q hq V x
  rw [Poincare.Geometry.Manifold.ahV.a6g
      (I := 𝓡 n) V (bm8 q hq V x),
    Poincare.Geometry.Manifold.ahV.a6g
      (I := 𝓡 n) (bT3 q hq V) x] at h
  ext v
  exact congrArg (fun A => A v) h
variable [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
theorem pGf
    (q : M → N) (hq : Qs (𝓡 n) (𝓡 n) ∞ q)
    (V : Opens N) (g : RiemannianMetric n M) (gV : RiemannianMetric n V)
    (yA : ∀ (x : bT3 q hq V)
      (a b : Qb (𝓡 n) x),
      g.inner x.val
        (mfderiv (𝓡 n) (𝓡 n)
          (Subtype.val : bT3 q hq V → M) x a)
        (mfderiv (𝓡 n) (𝓡 n)
          (Subtype.val : bT3 q hq V → M) x b) =
      gV.inner (bm8 q hq V x)
        (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x a)
        (mfderiv (𝓡 n) (𝓡 n) (bm8 q hq V) x b))
    (x : M) (hx : q x ∈ V) (a b : Qb (𝓡 n) x) :
    g.inner x a b = gV.inner ⟨q x, hx⟩
      (mfderiv (𝓡 n) (𝓡 n) q x a) (mfderiv (𝓡 n) (𝓡 n) q x b) := by
  have h := yA ⟨x, hx⟩ a b
  have hs := Poincare.Geometry.Manifold.ahV.a6g
    (I := 𝓡 n) (bT3 q hq V) ⟨x, hx⟩
  rw [hs, lWy] at h
  exact h
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
def aYc (rho : ℝ) : Opens E :=
  ⟨Metric.ball 0 (rho / 2), Metric.isOpen_ball⟩
def bDq {rho : ℝ} (jD : 0 < rho) :
    aYc rho :=
  ⟨0, Metric.mem_ball_self (half_pos jD)⟩
noncomputable def cCl (aWb rho : ℝ) : ℝ :=
  min 1 (aWb / (2 * rho))
theorem ivq {aWb rho : ℝ}
    (h0 : 0 < aWb) (jD : 0 < rho) :
    0 < cCl aWb rho ∧
      cCl aWb rho ≤ 1 ∧
      cCl aWb rho * (rho / 2) ≤ aWb / 4 := by
  have hpos : 0 < cCl aWb rho :=
    lt_min (by norm_num) (div_pos h0 (mul_pos (by norm_num) jD))
  have hmul := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) jD)).mp
    (min_le_right (1 : ℝ) (aWb / (2 * rho)))
  exact ⟨hpos, min_le_left _ _, by
    change min 1 (aWb / (2 * rho)) * (rho / 2) ≤ aWb / 4
    nlinarith only [hmul]⟩
private theorem pGt {aWb rho : ℝ} (h0 : 0 < aWb) (jD : 0 < rho)
    (x : aYc rho) :
    ‖cCl aWb rho • (x : E)‖ < aWb / 4 := by
  obtain ⟨aaY, _, hbound⟩ := ivq h0 jD
  have xsD : (x : E) ∈ Metric.ball 0 (rho / 2) := x.property
  have hx : ‖(x : E)‖ < rho / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using xsD
  rw [norm_smul, Real.norm_of_nonneg aaY.le]
  exact (mul_lt_mul_of_pos_left hx aaY).trans_le hbound
noncomputable def dqz {aWb rho : ℝ}
    (h0 : 0 < aWb) (jD : 0 < rho) :
    aYc rho → aYc aWb :=
  fun x => ⟨cCl aWb rho • (x : E), by
    change ‖cCl aWb rho • (x : E) - 0‖ < aWb / 2
    rw [sub_zero]
    exact (pGt h0 jD x).trans (by linarith only [h0])⟩
theorem xsE {aWb rho : ℝ}
    (h0 : 0 < aWb) (jD : 0 < rho) (x : aYc rho) :
    ‖(dqz h0 jD x : E)‖ < aWb / 4 :=
  pGt h0 jD x
theorem xsF {aWb rho : ℝ}
    (h0 : 0 < aWb) (jD : 0 < rho) (x y : aYc rho) :
    dist (dqz h0 jD x)
        (dqz h0 jD y) =
      cCl aWb rho * dist x y := by
  change dist (cCl aWb rho • (x : E))
    (cCl aWb rho • (y : E)) = _
  rw [dist_smul₀, Real.norm_of_nonneg (ivq h0 jD).1.le]
  rfl
theorem xsG {aWb rho : ℝ}
    (h0 : 0 < aWb) (jD : 0 < rho) :
    Topology.IsOpenEmbedding (dqz h0 jD) ∧
      Qs (𝓡 3) (𝓡 3) ∞ (dqz h0 jD) := by
  let L := (LinearEquiv.smulOfNeZero ℝ E
    (cCl aWb rho)
    (ivq h0 jD).1.ne').toContinuousLinearEquiv
  have hsmooth : Qs (𝓡 3) (𝓡 3) ∞
      (Subtype.val ∘ dqz h0 jD) := by
    intro x
    exact (Poincare.auM (𝓡 3)
      (aYc rho) x).comp (𝓡 3) E
        (L.toDiffeomorph.isLocalDiffeomorph (x : E))
  refine ⟨?_, jTk
    (aYc aWb) hsmooth⟩
  apply Topology.IsOpenEmbedding.of_comp _
    (aYc aWb).isOpen.isOpenEmbedding_subtypeVal
  exact L.toHomeomorph.isOpenEmbedding.comp
    (aYc rho).isOpen.isOpenEmbedding_subtypeVal
end PoincareMT.je
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology Manifold IsManifold
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} {P : ι → Type v} [∀ i, Qc (P i)]
  [∀ i, Qd (Qa ℝ (Fin 3)) (P i)]
  [∀ i, Qe (𝓡 3) ∞ (P i)]
  (O : Poincare.Gluing.avO P)
  (hs : ∀ i j, Qg (𝓡 3) (𝓡 3) ∞
    (O.transition i j) (O.transition i j).source)
include hs
theorem isManifold :
    letI := chartedSpace O
    Qe (𝓡 3) ∞ (Quotient O.setoid) := by
  let := chartedSpace O
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  have hcomp : Qk ℝ ∞
      (fun x => chartAt (Qa ℝ (Fin 3)) b.2
        (O.transition a.1 b.1 ((chartAt (Qa ℝ (Fin 3)) a.2).symm x)))
      ((cn1 O a).symm.trans (cn1 O b)).source := by
    intro x hx
    obtain ⟨hxa, hxb, _⟩ := pXH O a b hx
    have hxt : x ∈ (chartAt (Qa ℝ (Fin 3)) a.2).target := hx.1
    have ha := (contMDiffOn_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) a.2)).contMDiffAt
        ((chartAt (Qa ℝ (Fin 3)) a.2).open_target.mem_nhds hxt)
    have ht := (hs a.1 b.1).contMDiffAt
      ((O.transition a.1 b.1).open_source.mem_nhds hxa)
    have hb := (contMDiffOn_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) b.2)).contMDiffAt
        ((chartAt (Qa ℝ (Fin 3)) b.2).open_source.mem_nhds hxb)
    exact ((hb.comp x (ht.comp x ha)).contDiffAt).contDiffWithinAt
  have hc : Qk ℝ ∞ ((cn1 O a).symm.trans (cn1 O b))
      ((cn1 O a).symm.trans (cn1 O b)).source :=
    hcomp.congr (fun x hx => (pXH O a b hx).2.2)
  simpa only [mfld_simps] using hc
theorem cxX (i : ι) :
    letI := chartedSpace O
    Qs (𝓡 3) (𝓡 3) ∞ (O.include i) := by
  let := chartedSpace O
  let := isManifold O hs
  intro x
  let e := chartAt (Qa ℝ (Fin 3)) x
  let c := cn1 O ⟨i, x⟩
  have he : e ∈ maximalAtlas (𝓡 3) ∞ (P i) := chart_mem_maximalAtlas x
  have hc : c ∈ maximalAtlas (𝓡 3) ∞ (Quotient O.setoid) :=
    subset_maximalAtlas ⟨⟨i, x⟩, rfl⟩
  let de : Jb (𝓡 3) (𝓡 3) (P i)
      (Qa ℝ (Fin 3)) ∞ :=
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  let dc : Jb (𝓡 3) (𝓡 3) (Quotient O.setoid)
      (Qa ℝ (Fin 3)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv
      open_source := c.open_source
      open_target := c.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hc
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hc }
  refine ⟨de.trans dc.symm, ?_, ?_⟩
  · exact ⟨mem_chart_source _ x, e.map_source (mem_chart_source _ x)⟩
  · intro y hy
    change O.include i y = O.include i (e.symm (e y))
    rw [e.left_inv hy.1]
end PoincareMT.alE.Terminal.Gluing
end
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dD2
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def iqb {J : Set ℝ} (F : bY n M J)
    (a : ℝ) (K : Set ℝ) (hK : K.OrdConnected) (hne : K.Nontrivial)
    (lB : MapsTo (fun v : ℝ => a + v) K J) : bY n M K where
  metric := fun v => F.metric (a + v)
  connection := fun v => F.connection (a + v)
  interval := hK
  nontrivial := hne
  smooth := by
    have hsm : Qg (𝓘(ℝ, ℝ).prod (𝓡 n))
        (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M => (a + p.1, p.2)) (K ×ˢ univ) :=
      (contMDiffOn_const.add contMDiffOn_fst).prodMk contMDiffOn_snd
    exact F.smooth.comp hsm (fun p hp => ⟨lB hp.1, hp.2⟩)
  equation := by
    intro t ht x v w
    have he := (F.equation (a + t) (lB ht) x v w).comp t
      ((hasDerivAt_id t).const_add a).hasDerivWithinAt lB
    simpa only [Function.comp_def, id_eq, mul_one] using he
@[simp] theorem ae8p {J : Set ℝ} (F : bY n M J)
    (a : ℝ) (K : Set ℝ) (hK : K.OrdConnected) (hne : K.Nontrivial)
    (lB : MapsTo (fun v : ℝ => a + v) K J) (t : ℝ) :
    (iqb F a K hK hne lB).metric t = F.metric (a + t) := rfl
@[simp] theorem ae8q {J : Set ℝ} (F : bY n M J)
    (a : ℝ) (K : Set ℝ) (hK : K.OrdConnected) (hne : K.Nontrivial)
    (lB : MapsTo (fun v : ℝ => a + v) K J) (t : ℝ) :
    (iqb F a K hK hne lB).connection t = F.connection (a + t) := rfl
@[simp] theorem ae8r {J : Set ℝ}
    (F : bY n M J) (a : ℝ) (K : Set ℝ)
    (hK : K.OrdConnected) (hne : K.Nontrivial)
    (lB : MapsTo (fun v : ℝ => a + v) K J) (t : ℝ) (x : M) :
    ((iqb F a K hK hne lB).connection t).iQ x =
      (F.connection (a + t)).iQ x := rfl
noncomputable def tail {T a : ℝ} (F : bY n M (Ico 0 T))
    (ha : 0 ≤ a) (haT : a < T) : bY n M (Ico 0 (T - a)) :=
  iqb F a (Ico 0 (T - a)) ordConnected_Ico
    (by
      refine ⟨0, ⟨le_rfl, sub_pos.mpr haT⟩,
        (T - a) / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
    (by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
@[simp] theorem wBm {T a : ℝ} (F : bY n M (Ico 0 T))
    (ha : 0 ≤ a) (haT : a < T) (t : ℝ) :
    (tail F ha haT).metric t = F.metric (a + t) := rfl
@[simp] theorem ae8s {T a : ℝ} (F : bY n M (Ico 0 T))
    (ha : 0 ≤ a) (haT : a < T) (t : ℝ) :
    (tail F ha haT).connection t = F.connection (a + t) := rfl
@[simp] theorem ae8t {T a : ℝ}
    (F : bY n M (Ico 0 T)) (ha : 0 ≤ a) (haT : a < T) (t : ℝ) (x : M) :
    ((tail F ha haT).connection t).iQ x =
      (F.connection (a + t)).iQ x := rfl
theorem wBl {T a L : ℝ} (F : bY n M (Ico 0 T))
    (ha : 0 ≤ a) (haT : a < T)
    (hbound : ∀ t ∈ Ico a T, ∀ x : M, (F.connection t).iQ x ≤ L) :
    ∀ t ∈ Ico 0 (T - a), ∀ x : M,
      ((tail F ha haT).connection t).iQ x ≤ L := by
  intro t ht x
  exact hbound (a + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ x
noncomputable def restart {δ : ℝ} (R : bY n M (Ico 0 δ))
    (hδ : 0 < δ) (a : ℝ) : bY n M (Ico a (a + δ)) :=
  iqb R (-a) (Ico a (a + δ)) ordConnected_Ico
    (by
      refine ⟨a, ⟨le_rfl, by linarith⟩,
        a + δ / 2, ⟨?_, ?_⟩, ?_⟩ <;> linarith)
    (by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
@[simp] theorem pmH {δ : ℝ} (R : bY n M (Ico 0 δ))
    (hδ : 0 < δ) (a t : ℝ) :
    (restart R hδ a).metric t = R.metric (t - a) := by
  change R.metric (-a + t) = R.metric (t - a)
  rw [show -a + t = t - a by linarith]
@[simp] theorem ae8u {δ : ℝ}
    (R : bY n M (Ico 0 δ)) (hδ : 0 < δ) (a t : ℝ) (x : M) :
    ((restart R hδ a).connection t).iQ x =
      (R.connection (t - a)).iQ x := by
  change (R.connection (-a + t)).iQ x =
    (R.connection (t - a)).iQ x
  rw [show -a + t = t - a by linarith]
@[simp] theorem ae8v {δ : ℝ} (R : bY n M (Ico 0 δ))
    (hδ : 0 < δ) (a t : ℝ) : (restart R hδ a).metric (a + t) = R.metric t := by
  rw [pmH, add_sub_cancel_left]
end PoincareMT.dD2
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.dD2
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a T B : ℝ}
noncomputable def fk4 (F : bY n M (Ico 0 T))
    (G : bY n M (Ico a B)) (c t : ℝ) :
    Σ g : RiemannianMetric n M, aO g :=
  if t < c then ⟨F.metric t, F.connection t⟩ else ⟨G.metric t, G.connection t⟩
noncomputable def ev0 (F : bY n M (Ico 0 T))
    (G : bY n M (Ico a B)) (c t : ℝ) : RiemannianMetric n M :=
  (fk4 F G c t).1
noncomputable def jNB (F : bY n M (Ico 0 T))
    (G : bY n M (Ico a B)) (c t : ℝ) :
    aO (ev0 F G c t) :=
  (fk4 F G c t).2
variable (F : bY n M (Ico 0 T)) (G : bY n M (Ico a B))
  (c : ℝ)
theorem lKC (hac : a < c)
    (d7 : EqOn F.metric G.metric (Ico a T)) :
    EqOn (ev0 F G c) F.metric (Ico 0 T) := by
  intro t ht
  by_cases htc : t < c
  · simp only [ev0, fk4, if_pos htc]
  · simpa only [ev0, fk4, if_neg htc] using
      (d7 ⟨hac.le.trans (le_of_not_gt htc), ht.2⟩).symm
theorem pn0 (hcT : c < T)
    (d7 : EqOn F.metric G.metric (Ico a T)) :
    EqOn (ev0 F G c) G.metric (Ico a B) := by
  intro t ht
  by_cases htc : t < c
  · simpa only [ev0, fk4, if_pos htc] using
      d7 ⟨ht.1, htc.trans hcT⟩
  · simp only [ev0, fk4, if_neg htc]
theorem wEB {t : ℝ} (htc : t < c)
    (x : M) (v w : Qb (𝓡 n) x) :
    (jNB F G c t).e4 x v w = (F.connection t).e4 x v w := by
  have hd : fk4 F G c t = ⟨F.metric t, F.connection t⟩ := if_pos htc
  exact congrArg (fun p : Σ g : RiemannianMetric n M, aO g =>
    p.2.e4 x v w) hd
theorem wEC {t : ℝ} (hct : c ≤ t)
    (x : M) (v w : Qb (𝓡 n) x) :
    (jNB F G c t).e4 x v w = (G.connection t).e4 x v w := by
  have hd : fk4 F G c t = ⟨G.metric t, G.connection t⟩ :=
    if_neg (not_lt.mpr hct)
  exact congrArg (fun p : Σ g : RiemannianMetric n M, aO g =>
    p.2.e4 x v w) hd
theorem wED (hc : c ∈ Ioo a T)
    (d7 : EqOn F.metric G.metric (Ico a T)) :
    RiemannianMetric.ahF (ev0 F G c) (Ico 0 B) := by
  unfold RiemannianMetric.ahF
  apply contMDiffOn_of_locally_contMDiffOn
  intro p hp
  by_cases hpc : p.1 < c
  · let U : Set (ℝ × M) := {q | q.1 < T}
    refine ⟨U, isOpen_Iio.preimage continuous_fst, hpc.trans hc.2, ?_⟩
    have hf := F.smooth
    unfold RiemannianMetric.ahF at hf
    refine (hf.mono (t := (Ico 0 B ×ˢ univ) ∩ U) ?_).congr ?_
    · intro q hq
      exact ⟨⟨hq.1.1.1, hq.2⟩, mem_univ _⟩
    · intro q hq
      rw [lKC F G c hc.1 d7 ⟨hq.1.1.1, hq.2⟩]
  · let U : Set (ℝ × M) := {q | a < q.1}
    refine ⟨U, isOpen_Ioi.preimage continuous_fst,
      hc.1.trans_le (le_of_not_gt hpc), ?_⟩
    have hg := G.smooth
    unfold RiemannianMetric.ahF at hg
    refine (hg.mono (t := (Ico 0 B ×ˢ univ) ∩ U) ?_).congr ?_
    · intro q hq
      exact ⟨⟨hq.2.le, hq.1.1.2⟩, mem_univ _⟩
    · intro q hq
      rw [pn0 F G c hc.2 d7 ⟨hq.2.le, hq.1.1.2⟩]
theorem wEE (hc : c ∈ Ioo a T)
    (d7 : EqOn F.metric G.metric (Ico a T))
    (t : ℝ) (ht : t ∈ Ico 0 B) (x : M) (v w : Qb (𝓡 n) x) :
    Qy (fun s => (ev0 F G c s).inner x v w)
      (-2 * (jNB F G c t).e4 x v w) (Ico 0 B) t := by
  by_cases htc : t < c
  · have hlocal : Ico 0 T ∈ 𝓝[Ico 0 B] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (htc.trans hc.2)))
        (fun _ hs => ⟨hs.1.1, hs.2⟩)
    rw [wEB F G c htc]
    have he := F.equation t ⟨ht.1, htc.trans hc.2⟩ x v w
    apply (he.mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [hlocal] with s hs
    rw [lKC F G c hc.1 d7 hs]
  · have hct : c ≤ t := le_of_not_gt htc
    have hlocal : Ico a B ∈ 𝓝[Ico 0 B] t :=
      mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds (hc.1.trans_le hct)))
        (fun _ hs => ⟨hs.2.le, hs.1.2⟩)
    rw [wEC F G c hct]
    have he := G.equation t ⟨hc.1.le.trans hct, ht.2⟩ x v w
    apply (he.mono_of_mem_nhdsWithin hlocal).congr_of_eventuallyEq_of_mem ?_ ht
    filter_upwards [hlocal] with s hs
    rw [pn0 F G c hc.2 d7 hs]
noncomputable def lJF (ha : 0 < a) (hc : c ∈ Ioo a T) (hTB : T < B)
    (d7 : EqOn F.metric G.metric (Ico a T)) : bY n M (Ico 0 B) where
  metric := ev0 F G c
  connection := jNB F G c
  interval := ordConnected_Ico
  nontrivial := ⟨0, ⟨le_rfl, ha.trans (hc.1.trans (hc.2.trans hTB))⟩,
    a, ⟨ha.le, hc.1.trans (hc.2.trans hTB)⟩, ha.ne⟩
  smooth := wED F G c hc d7
  equation := wEE F G c hc d7
theorem wEF (ha : 0 < a) (hc : c ∈ Ioo a T) (hTB : T < B)
    (d7 : EqOn F.metric G.metric (Ico a T)) :
    EqOn (lJF F G c ha hc hTB d7).metric F.metric (Ico 0 T) :=
  lKC F G c hc.1 d7
@[simp] theorem wBn (ha : 0 < a) (hc : c ∈ Ioo a T)
    (hTB : T < B) (d7 : EqOn F.metric G.metric (Ico a T)) :
    (lJF F G c ha hc hTB d7).metric 0 = F.metric 0 :=
  wEF F G c ha hc hTB d7 ⟨le_rfl, ha.trans (hc.1.trans hc.2)⟩
end PoincareMT.dD2
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.dD2
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J K : Set ℝ}
def restrict (F : bY n M J) (hKJ : K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) : bY n M K where
  metric := F.metric
  connection := F.connection
  interval := hK
  nontrivial := hne
  smooth := F.smooth.mono (Set.prod_mono hKJ (Subset.refl _))
  equation t ht x v w := (F.equation t (hKJ ht) x v w).mono hKJ
@[simp] theorem ae8w (F : bY n M J) (hKJ : K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) (t : ℝ) :
    (restrict F hKJ hK hne).metric t = F.metric t := rfl
@[simp] theorem vfl (F : bY n M J) (hKJ : K ⊆ J)
    (hK : K.OrdConnected) (hne : K.Nontrivial) (t : ℝ) :
    (restrict F hKJ hK hne).connection t = F.connection t := rfl
end PoincareMT.dD2
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.gDb
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jY9 {phi : M → ℝ} {x : M}
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x)
    (Y : (y : M) → Qb (𝓡 n) y)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    Qf (𝓡 n) 𝓘(ℝ)
      (fun y ↦ mvfderiv (𝓡 n) phi y (Y y)) x := by
  have hd := MDifferentiableAt.clm_apply_of_inCoordinates
    (b₁ := id) (b₂ := phi)
    ((jw.mfderiv_const (m := ∞) (n := ∞) (by simp)).mdifferentiableAt
      (by simp)) hY (jw.mdifferentiableAt (by simp))
  have hs := (mdifferentiableAt_totalSpace 𝓘(ℝ) _ |>.mp hd).2
  convert hs using 1
  funext y
  simp only [id_eq, trivializationAt_model_space_apply]
  rfl
theorem ysV (D : aO g) (phi : M → ℝ)
    (Y : (y : M) → Qb (𝓡 n) y) (x : M) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun X ↦ D.axg phi X Y x) x where
  smul _ _ := by
    simp only [aO.axg, Pi.smul_apply',
      map_smul, smul_eq_mul]
    ring
  add _ _ := by
    simp only [aO.axg, Pi.add_apply, map_add]
    ring
theorem ysW (D : aO g) (phi : M → ℝ)
    (X : (y : M) → Qb (𝓡 n) y) (x : M)
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Y ↦ D.axg phi X Y x) x where
  smul ha hY := by
    simp only [aO.axg, Pi.smul_apply', map_smul]
    rw [mvfderiv_fun_smul ha (jY9 jw _ hY)]
    rw [D.connection.isCovariantDerivativeOn.leibniz hY ha]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    ring
  add hY hZ := by
    simp only [aO.axg, Pi.add_apply, map_add]
    rw [mvfderiv_fun_add
      (jY9 jw _ hY)
      (jY9 jw _ hZ)]
    rw [D.connection.isCovariantDerivativeOn.add hY hZ]
    simp only [add_apply, map_add]
    ring
noncomputable def jK0 (D : aO g) (phi : M → ℝ) (x : M)
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x →L[ℝ] ℝ :=
  TensorialAt.mkHom₂ (fun X Y ↦ D.axg phi X Y x) x
    (fun Y _ ↦ ysV D phi Y x)
    (fun X _ ↦ ysW D phi X x jw)
theorem ysX (D : aO g) (phi : M → ℝ) (x : M)
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x)
    (X Y : (y : M) → Qb (𝓡 n) y)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    jK0 D phi x jw (X x) (Y x) = D.axg phi X Y x := by
  exact TensorialAt.mkHom₂_apply _ _ hX hY
theorem lEQ (D : aO g) (phi : M → ℝ) (x : M)
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x)
    (v w : Qb (𝓡 n) x) :
    jK0 D phi x jw v w = D.k8 phi x v w := by
  exact TensorialAt.mkHom₂_apply_eq_extend _ _ v w
theorem ysL (D : aO g) (phi : M → ℝ) (x : M)
    (jw : Qv (𝓡 n) 𝓘(ℝ) ∞ phi x)
    (X Y : (y : M) → Qb (𝓡 n) y)
    (hX : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% X) x)
    (hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) (T% Y) x) :
    D.k8 phi x (X x) (Y x) = D.axg phi X Y x := by
  rw [← lEQ D phi x jw]
  exact ysX D phi x jw X Y hX hY
end PoincareMT.gDb
end
section
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.adY
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qd (Qa ℝ (Fin 3)) Y]
  [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y]
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "TX" => TangentSpace (𝓡 3) (M := X)
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
noncomputable def pB3 (g : RiemannianMetric 3 Y)
    (h : RiemannianMetric 3 X) (f : X → Y) (a : X → ℝ) (U : Set X)
    (hU : IsOpen U) (ha : Qr (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hab : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (hsupport : tsupport a ⊆ U)
    (hf : ∀ x ∈ U, Qv (𝓡 3) (𝓡 3) ∞ f x)
    (hD : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x)) :
    RiemannianMetric 3 X where
  inner x := a x • aGB g f x + (1 - a x) • h.inner x
  symm x v w := by
    change a x * aGB g f x v w + (1 - a x) * h.inner x v w =
      a x * aGB g f x w v + (1 - a x) * h.inner x w v
    rw [bEG, bEG, g.symm, h.symm]
  pos x v hv := by
    change 0 < a x * aGB g f x v v + (1 - a x) * h.inner x v v
    by_cases hx : (1 / 2 : ℝ) ≤ a x
    · have ha' : 0 < a x := by linarith
      have hxU : x ∈ U := hsupport (subset_tsupport a ha'.ne')
      have hpos : 0 < aGB g f x v v := g.pos (f x) _ (by
        intro hz
        apply hv
        apply (hD x hxU).1
        change (mfderiv (𝓡 3) (𝓡 3) f x : E →L[ℝ] E) v =
          (mfderiv (𝓡 3) (𝓡 3) f x : E →L[ℝ] E) 0
        rw [map_zero]
        exact hz)
      exact add_pos_of_pos_of_nonneg (mul_pos ha' hpos)
        (mul_nonneg (sub_nonneg.mpr (hab x).2) (dMy h x v))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (hab x).1 (lU5 g f x v))
        (mul_pos (by linarith) (h.pos x v hv))
  isVonNBounded x := by
    by_cases hx : (1 / 2 : ℝ) ≤ a x
    · have ha' : 0 < a x := by linarith
      have hxU : x ∈ U := hsupport (subset_tsupport a ha'.ne')
      let D : E →L[ℝ] E := mfderiv (𝓡 3) (𝓡 3) f x
      let e : E ≃L[ℝ] E :=
        (LinearEquiv.ofBijective D.toLinearMap (hD x hxU)).toContinuousLinearEquiv
      let ref := aHK g (fun _ => 1 / 2) contMDiff_const (by
        intro _
        norm_num)
      refine ((ref.isVonNBounded (f x)).image e.symm.toContinuousLinearMap).subset ?_
      intro v hv
      refine ⟨e v, ?_, e.symm_apply_apply v⟩
      change (1 / 2 : ℝ) * aGB g f x v v < 1
      change a x * aGB g f x v v + (1 - a x) * h.inner x v v < 1 at hv
      have hp := mul_nonneg (sub_nonneg.mpr hx) (lU5 g f x v)
      have hh := mul_nonneg (sub_nonneg.mpr (hab x).2) (dMy h x v)
      nlinarith
    · let ref := aHK h (fun _ => 1 / 2) contMDiff_const (by
        intro _
        norm_num)
      refine (ref.isVonNBounded x).subset ?_
      intro v hv
      change (1 / 2 : ℝ) * h.inner x v v < 1
      change a x * aGB g f x v v + (1 - a x) * h.inner x v v < 1 at hv
      have hp := mul_nonneg (hab x).1 (lU5 g f x v)
      have hh := mul_nonneg (by linarith : 0 ≤ 1 / 2 - a x) (dMy h x v)
      nlinarith
  contMDiff := by
    have hP : Qg (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (aGB g f x)) U :=
      fun x hx => (eIA g (hf x hx)).contMDiffWithinAt
    exact (ha.contMDiffOn.smul_section_of_tsupport hU hsupport hP).add_section
      ((contMDiff_const.sub ha).smul_section h.contMDiff)
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.adY
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "C" => n6
noncomputable def bv8 (p : C) : ℝ := 32 / (‖p.1‖ ^ 2 + 4) ^ 2
noncomputable def ebi (i : Fin 3) : C →L[ℝ] ℝ :=
  (innerSL ℝ (oK i).1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)
noncomputable def byM (i j : Fin 3) : ℝ :=
  inner ℝ (oK i).1 (oK j).1
theorem jOa (p : C) :
    HasFDerivAt bv8
      ((-128 / (‖p.1‖ ^ 2 + 4) ^ 3) •
        (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)) p := by
  have hn := (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have hne : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  have hi := (hasFDerivAt_inv (pow_ne_zero 2 hne)).comp p ((hn.add_const 4).pow 2)
  have hd := hi.const_smul (32 : ℝ)
  have hfun : bv8 =
      (32 : ℝ) • ((fun x : ℝ => x⁻¹) ∘
        fun q : C => (‖q.1‖ ^ 2 + 4) ^ 2) := by
    funext q
    simp [bv8, div_eq_mul_inv]
  rw [hfun]
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp
  ring
theorem iqK : Ja ℝ ∞ bv8 := by
  apply contDiff_const.div
    ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const).pow 2)
  intro p
  exact pow_ne_zero 2 (ne_of_gt (show 0 < ‖p.1‖ ^ 2 + 4 by positivity))
theorem lTP (theta : aZ) (p : C) (i j : Fin 3) :
    ab6 0 (chartAt E₂ theta) p i j =
      bv8 p * byM i j +
        (oK i).2 * (oK j).2 := by
  rw [pBx]
  fin_cases i <;> fin_cases j <;>
    simp [bv8, byM, oK,
      Matrix.diagonal, EuclideanSpace.basisFun, EuclideanSpace.inner_single_left]
theorem xe9 (theta : aZ) (p v : C) (i j : Fin 3) :
    fderiv ℝ (fun q => ab6 0 (chartAt E₂ theta) q i j) p v =
      (-128 / (‖p.1‖ ^ 2 + 4) ^ 3) * inner ℝ p.1 v.1 * byM i j := by
  have heq : (fun q => ab6 0 (chartAt E₂ theta) q i j) =
      fun q => bv8 q * byM i j +
        (oK i).2 * (oK j).2 :=
    funext (fun q => lTP theta q i j)
  have hd := ((jOa p).mul_const
    (byM i j)).add_const
      ((oK i).2 * (oK j).2)
  rw [heq]
  simpa [mul_comm, mul_left_comm] using congrArg (fun L : C →L[ℝ] ℝ => L v) hd.fderiv
theorem xfa (theta : aZ) (i j : Fin 3) :
    Ja ℝ ∞ (fun p => ab6 0 (chartAt E₂ theta) p i j) := by
  simp only [lTP]
  exact (iqK.mul contDiff_const).add contDiff_const
theorem xfb (theta : aZ) (p : C) :
    (ab6 0 (chartAt E₂ theta) p)⁻¹ =
      Matrix.diagonal ![(bv8 p)⁻¹, (bv8 p)⁻¹, 1] := by
  apply Matrix.inv_eq_left_inv
  rw [pBx, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, bv8, ne_of_gt
      (show 0 < ‖p.1‖ ^ 2 + 4 by positivity)]
noncomputable def c2B (a b d : Fin 3) : C →L[ℝ] ℝ :=
  byM d a • ebi b +
    byM b a • ebi d -
    byM b d • ebi a
theorem fUM (theta : aZ) (p : C) (a b d : Fin 3) :
    akc 0 (chartAt E₂ theta) p a b d =
      (-2 / (‖p.1‖ ^ 2 + 4)) * c2B a b d p := by
  have hne : ‖p.1‖ ^ 2 + 4 ≠ 0 := ne_of_gt (by positivity)
  unfold akc
  simp only [xfb, xe9]
  fin_cases a <;> fin_cases b <;> fin_cases d <;>
    simp [Matrix.diagonal, bv8,
      c2B, ebi, byM,
      oK, EuclideanSpace.basisFun,
      real_inner_comm] <;>
    field_simp <;> ring
theorem dBL (theta : aZ) (s : ℝ) (a b d : Fin 3) :
    akc 0 (chartAt E₂ theta) (0, s) a b d = 0 := by
  rw [fUM]
  simp [c2B, ebi]
theorem xfc (theta : aZ) (a b d : Fin 3) :
    Ja ℝ ∞ (fun p => akc 0 (chartAt E₂ theta) p a b d) := by
  simp only [fUM]
  exact (contDiff_const.div
    (((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const)
    (fun p => ne_of_gt (show 0 < ‖p.1‖ ^ 2 + 4 by positivity))).mul
      (c2B a b d).contDiff
theorem xfd (theta : aZ) (s : ℝ)
    (a b d : Fin 3) (v : C) :
    fderiv ℝ (fun p => akc 0 (chartAt E₂ theta) p a b d) (0, s) v =
      (-1 / 2 : ℝ) * c2B a b d v := by
  let F : C → ℝ := fun p => -2 / (‖p.1‖ ^ 2 + 4)
  have hF : Qx ℝ F (0, s) := by
    have hden : Ja ℝ ∞ (fun p : C => ‖p.1‖ ^ 2 + 4) :=
      ((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_const
    have kL : Ja ℝ ∞ F := contDiff_const.div hden
      (fun p => ne_of_gt (show 0 < ‖p.1‖ ^ 2 + 4 by positivity))
    exact kL.differentiable (by simp) _
  have hzero : c2B a b d (0, s) = 0 := by
    simp [c2B, ebi]
  have hd := hF.hasFDerivAt.mul (c2B a b d).hasFDerivAt
  have heq : (fun p => akc 0 (chartAt E₂ theta) p a b d) =
      fun p => F p * c2B a b d p :=
    funext (fun p => fUM theta p a b d)
  rw [heq]
  simpa [Pi.mul_def, F, hzero, show (-2 / 4 : ℝ) = -1 / 2 by norm_num] using
    congrArg                                                  (fun L : C →L[ℝ] ℝ => L v) hd.fderiv
theorem xfe (theta : aZ) (s : ℝ)
    (a b d k : Fin 3) :
    |fderiv ℝ (fun p => akc 0 (chartAt E₂ theta) p a b d)
      (0, s) (oK k)| ≤ 1 / 2 := by
  rw [xfd]
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases k <;>
    norm_num [c2B, ebi, byM,
      oK, EuclideanSpace.basisFun,
      EuclideanSpace.inner_single_left]
end PoincareMT.adY
end
section
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.adY
theorem xgc {r : ℕ} (a : Fin r → Fin 3) :
    (1 / 2 : ℝ) ^ r ≤ ∏ i, a3j (a i) := by
  calc
    (1 / 2 : ℝ) ^ r = ∏ _i : Fin r, (1 / 2 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by norm_num)
      (fun i _ => (flr (a i)).1)
theorem xgd {r : ℕ}
    (theta : aZ) (s : ℝ) (T : (Fin r → Fin 3) → ℝ) (a : Fin r → Fin 3) :
    (T a) ^ 2 ≤ (2 : ℝ) ^ r * akP 0
      (chartAt (Qa ℝ (Fin 2)) theta)
      (chartAt (Qa ℝ (Fin 2)) theta theta, s) T := by
  have aiL : (1 / 2 : ℝ) ^ r * (T a) ^ 2 ≤
      akP 0 (chartAt (Qa ℝ (Fin 2)) theta)
        (chartAt (Qa ℝ (Fin 2)) theta theta, s) T := by
    rw [cuO]
    apply (mul_le_mul_of_nonneg_right (xgc a) (sq_nonneg _)).trans
    apply Finset.single_le_sum _ (Finset.mem_univ a)
    intro b _
    exact mul_nonneg
      (Finset.prod_nonneg fun i _ => (by linarith [(flr (b i)).1]))
      (sq_nonneg _)
  calc
    (T a) ^ 2 = (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r * (T a) ^ 2) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left aiL (by positivity)
theorem fWi (B : abl)
    {k order : ℕ} (hk : k ≤ order) (z : e8) :
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
        (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
          (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)) ≤
      ah1 0 B order z := by
  unfold ah1
  apply Finset.single_le_sum (f := fun j =>
    akP 0 (chartAt (Qa ℝ (Fin 2)) z.1)
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)
      (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B j
        (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2)))
  · intro j _
    exact cl6 z.1 z.2 _
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
theorem lT1 {epsilon : ℝ}
    {B : abl} (hB : acF epsilon 0 B)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin (2 + k) → Fin 3) :
    (abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a) ^ 2 ≤
        (2 : ℝ) ^ (2 + k) * epsilon ^ 2 := by
  obtain ⟨bound, hbound, nQ⟩ := hB.2
  exact (xgd z.1 z.2 _ a).trans
    (mul_le_mul_of_nonneg_left
      ((fWi B hk z).trans ((nQ z hz).trans hbound.le))
      (by positivity))
theorem pBM {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin (2 + k) → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B k
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤
        Real.sqrt ((2 : ℝ) ^ (2 + k)) * epsilon := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hepsilon)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact lT1 hB hk z hz a
theorem xge {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 1 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin 3 → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B 1
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ 3 * epsilon := by
  have hb := lT1 hB horder z hz a
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3 * epsilon)).mp
  rw [sq_abs]
  norm_num at hb
  nlinarith [sq_nonneg epsilon]
theorem xgf {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {B : abl} (hB : acF epsilon 0 B)
    (horder : 2 ≤ ⌊epsilon⁻¹⌋₊) (z : e8)
    (hz : z.2 ∈ Set.Ioo (-epsilon⁻¹) epsilon⁻¹) (a : Fin 4 → Fin 3) :
    |abt 0 (chartAt (Qa ℝ (Fin 2)) z.1) B 2
      (chartAt (Qa ℝ (Fin 2)) z.1 z.1, z.2) a| ≤ 4 * epsilon := by
  have hb := lT1 hB horder z hz a
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 4 * epsilon)).mp
  rw [sq_abs]
  norm_num at hb
  nlinarith
end PoincareMT.adY
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.aho
theorem pSE
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {n : ℕ} {V : Type*} [Qh V] [Qm ℝ V]
    [FiniteDimensional ℝ V]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f : ι → Qa ℝ (Fin n) → V}
    {g : Qa ℝ (Fin n) → V}
    (hpoint : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hsmooth : ∀ᶠ i in l, Qk ℝ ∞ (f i) U)
    (hbound : ∀ K : Set (Qa ℝ (Fin n)), Qq K → K ⊆ U →
      ∀ m : ℕ, ∃ B : ℝ, ∀ᶠ i in l, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B) :
    Qk ℝ ∞ g U ∧
      ∀ (m : ℕ) (K : Set (Qa ℝ (Fin n))), Qq K → K ⊆ U →
        Jg (fun i => iteratedFDeriv ℝ m (f i))
          (iteratedFDeriv ℝ m g) l K := by
  have hseq (σ : ℕ → ι) (hσ : Tendsto σ atTop l) :
      Poincare.Analysis.Calculus.ax4 U
        (fun k => f (σ k)) := by
    intro K hK hKU m
    obtain ⟨B, hB⟩ := hbound K hK hKU m
    exact ⟨B, hσ.eventually hB⟩
  constructor
  · obtain ⟨σ, hσ⟩ := l.exists_seq_tendsto
    exact Poincare.Analysis.Calculus.gp3
      (fun x hx => (hpoint x hx).comp hσ)
      (fun x hx => ⟨U, hU, hx, Subset.rfl, hσ.eventually hsmooth⟩) (hseq σ hσ)
  · intro m K hK hKU
    apply tendstoUniformlyOn_iff_seq_tendstoUniformlyOn.mpr
    intro σ hσ
    exact Poincare.Analysis.Calculus.fTP hU
      (fun x hx => (hpoint x hx).comp hσ) (hσ.eventually hsmooth) (hseq σ hσ) m hK hKU
end PoincareMT.aho
end
section
open Set Manifold
open scoped Manifold ContDiff Bundle ENNReal
namespace Poincare
variable {E : Type*} [Qh E] [Qm ℝ E]
  {F : Type*} [Qh F] [Qm ℝ F]
  {H : Type*} [Qc H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [Qc M] [Qd H M]
  [Bundle.RiemannianBundle (Qb I : M → Type _)]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
set_option backward.isDefEq.respectTransparency false in
theorem wXr {f : M → F}
    (hf : Qr I 𝓘(ℝ, F) 1 f)
    (hbound : ∀ z, ‖mfderiv I 𝓘(ℝ, F) f z‖ₑ ≤ 1) (x y : M) :
    edist (f x) (f y) ≤ riemannianEDist I x y := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  obtain ⟨γ, hγ0, hγ1, aFm, bxq⟩ := exists_lt_of_riemannianEDist_lt hb
  have h := eKT
    (s := univ) (K := 1) (fun z _ => hf.contMDiffAt)
    (fun z _ => hbound z) aFm (mapsTo_univ _ _)
  simp only [hγ0, hγ1, ENNReal.coe_one, one_mul] at h
  exact h.trans bxq.le
end Poincare
end
section
set_option maxSynthPendingDepth 12
open Filter
open scoped ContDiff Topology
open Poincare.Analysis.Calculus
section
variable {E F : Type*} [Qh E] [Qm ℝ E]
  [Qh F] [Qm ℝ F]
private theorem pwf (m : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (A : E → E →L[ℝ] E →L[ℝ] E)
      (B : F → F →L[ℝ] F →L[ℝ] F) (x : E),
      Qo ℝ ∞ f x → Qo ℝ ∞ A x → Qo ℝ ∞ B (f x) →
      (∀ᶠ y in 𝓝 x, ∀ v w,
        fderiv ℝ (fderiv ℝ f) y v w = fderiv ℝ f y (A y v w) -
          B (f y) (fderiv ℝ f y v) (fderiv ℝ f y w)) →
      (∀ j ≤ m + 1, ‖iteratedFDeriv ℝ j f x‖ ≤ K) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ K) →
      ‖iteratedFDeriv ℝ (m + 2) f x‖ ≤ C := by
  let op : (E →L[ℝ] F) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] F :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] F)).comp
      (ContinuousLinearMap.compL ℝ E E F)
  obtain ⟨D, hD, hDb⟩ :=
    dEs (E := E) (F := F) (G := F) m hK
  refine ⟨max 1 (‖op‖ * (2 : ℝ) ^ m * K * K + D * K), le_max_left _ _, ?_⟩
  intro f A B x hf hA hB hEq hfj hAj hBj
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  have hs : Qo ℝ ∞ (fun y => op (fderiv ℝ f y) (A y)) x :=
    op.isBoundedBilinearMap.contDiff.contDiffAt.comp x (hd.prodMk hA)
  have ht := hf.ewk hB
  have ca2 := fVJ op hd hA m
    (zero_le_one.trans hK)
    (fun j hj => by rw [norm_iteratedFDeriv_fderiv]; exact hfj _ (by omega)) hAj
  have a0p := hDb f B x hf hB hfj K (zero_le_one.trans hK) hBj
  have heq : (fderiv ℝ (fderiv ℝ f)) =ᶠ[𝓝 x]
      (fun y => op (fderiv ℝ f y) (A y) -
        (B (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) := by
    filter_upwards [hEq] with y hy
    ext v w
    exact hy v w
  calc
    _ = ‖iteratedFDeriv ℝ m (fderiv ℝ (fderiv ℝ f)) x‖ := by
      rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    _ = ‖iteratedFDeriv ℝ m (fun y => op (fderiv ℝ f y) (A y) -
        (B (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)) x‖ :=
      congrArg norm ((heq.iteratedFDeriv ℝ m).self_of_nhds)
    _ ≤ _ := (jPY m
      (hs.of_le (by exact_mod_cast le_top))
      (ht.of_le (by exact_mod_cast le_top))).trans
        ((add_le_add ca2 a0p).trans (le_max_right _ _))
theorem wOO (N : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (A : E → E →L[ℝ] E →L[ℝ] E)
      (B : F → F →L[ℝ] F →L[ℝ] F) (x : E),
      Qo ℝ ∞ f x → Qo ℝ ∞ A x → Qo ℝ ∞ B (f x) →
      (∀ᶠ y in 𝓝 x, ∀ v w,
        fderiv ℝ (fderiv ℝ f) y v w = fderiv ℝ f y (A y v w) -
          B (f y) (fderiv ℝ f y v) (fderiv ℝ f y w)) →
      ‖f x‖ ≤ K → ‖fderiv ℝ f x‖ ≤ K →
      (∀ j ≤ N, ‖iteratedFDeriv ℝ j A x‖ ≤ K) →
      (∀ j ≤ N, ‖iteratedFDeriv ℝ j B (f x)‖ ≤ K) →
      ∀ j ≤ N + 2, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  induction N with
  | zero =>
    obtain ⟨C, hC, hCb⟩ := pwf (E := E) (F := F) 0 hK
    refine ⟨max K C, hK.trans (le_max_left _ _), ?_⟩
    intro f A B x hf hA hB hEq hzero fO hAj hBj j hj
    have nW (l : ℕ) (hl : l ≤ 1) : ‖iteratedFDeriv ℝ l f x‖ ≤ K := by
      interval_cases l
      · simpa only [norm_iteratedFDeriv_zero] using hzero
      · simpa only [norm_iteratedFDeriv_one] using fO
    by_cases hle : j ≤ 1
    · exact (nW j hle).trans (le_max_left _ _)
    · have he : j = 2 := by omega
      subst j
      exact (hCb f A B x hf hA hB hEq nW hAj hBj).trans (le_max_right _ _)
  | succ N ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    let K' := max K C
    have hK' : 1 ≤ K' := hK.trans (le_max_left _ _)
    obtain ⟨D, hD, hDb⟩ := pwf
      (E := E) (F := F) (N + 1) hK'
    refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
    intro f A B x hf hA hB hEq hzero fO hAj hBj j hj
    have aeH : ∀ l ≤ N + 2, ‖iteratedFDeriv ℝ l f x‖ ≤ C :=
      hCb f A B x hf hA hB hEq hzero fO
        (fun l hl => hAj l (by omega)) (fun l hl => hBj l (by omega))
    by_cases hle : j ≤ N + 2
    · exact (aeH j hle).trans (le_max_left _ _)
    · have he : j = (N + 1) + 2 := by omega
      subst j
      apply (hDb f A B x hf hA hB hEq
        (fun l hl => (aeH l (by omega)).trans (le_max_right _ _))
        (fun l hl => (hAj l hl).trans (le_max_left _ _))
        (fun l hl => (hBj l hl).trans (le_max_left _ _))).trans (le_max_right _ _)
end
end
section
open Filter
open scoped ContDiff BigOperators Topology
open Poincare.Analysis.Calculus
variable {E ι : Type*} [Qh E] [Qm ℝ E]
  [Fintype ι]
theorem pse
    (e : ι → E) (r N : ℕ) (x : E)
    (Γ : E → ι → ι → ι → ℝ)
    (T : (k : ℕ) → E → (Fin (r + k) → ι) → ℝ)
    (hΓs : ∀ a b d, Qo ℝ ∞ (fun y => Γ y a b d) x)
    (hTs : ∀ k ≤ N, ∀ a, Qo ℝ ∞ (fun y => T k y a) x)
    (hrec : ∀ k < N, ∀ a : Fin (r + (k + 1)) → ι,
      (fun y => T (k + 1) y a) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (fun z => T k z (fun i => a i.succ)) y
          (e (a ⟨0, by omega⟩)) -
          ∑ i : Fin (r + k), ∑ d : ι,
            Γ y d (a ⟨0, by omega⟩) (a i.succ) *
              T k y (Function.update (fun l => a l.succ) i d)))
    {D L A : ℝ} (hD : 0 ≤ D) (hL₁ : 1 ≤ L) (hA : 0 ≤ A)
    (hL : (∑ i : ι, ‖ContinuousLinearMap.apply ℝ ℝ (e i)‖) +
      (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D ≤ L)
    (hΓ : ∀ j ≤ N, ∀ a b d, ‖iteratedFDeriv ℝ j
      (fun y => Γ y a b d) x‖ ≤ D)
    (hb : ∀ j ≤ N, ∀ a, ‖iteratedFDeriv ℝ j (fun y => T 0 y a) x‖ ≤ A)
    (k j : ℕ) (hkj : k + j ≤ N) (a : Fin (r + k) → ι) :
    ‖iteratedFDeriv ℝ j (fun y => T k y a) x‖ ≤ L ^ k * A := by
  classical
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  induction k generalizing j with
  | zero => simpa only [pow_zero, one_mul] using hb j (by simpa using hkj) a
  | succ k ih =>
    let V : ℝ := ∑ i : ι, ‖ContinuousLinearMap.apply ℝ ℝ (e i)‖
    have hV : 0 ≤ V := Finset.sum_nonneg fun i _ =>
      norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (e i))
    have hsmooth (b : Fin (r + k) → ι) :
        ContDiffAt ℝ ∞ (fun y => T k y b) x := hTs k (by omega) b
    have hbound (l : ℕ) (hl : k + l ≤ N) (b : Fin (r + k) → ι) :
        ‖iteratedFDeriv ℝ l (fun y => T k y b) x‖ ≤ L ^ k * A := ih l hl b
    let F := fun (i : Fin (r + k)) (d : ι) y =>
      Γ y d (a ⟨0, by omega⟩) (a i.succ) *
        T k y (Function.update (fun l => a l.succ) i d)
    have hFs (i : Fin (r + k)) (d : ι) : Qo ℝ ∞ (F i d) x :=
      (hΓs _ _ _).mul (hsmooth _)
    have hFb (i : Fin (r + k)) (d : ι) :
        ‖iteratedFDeriv ℝ j (F i d) x‖ ≤ (2 : ℝ) ^ N * D * (L ^ k * A) := by
      have hmul := fVJ
        (ContinuousLinearMap.mul ℝ ℝ) (hΓs d (a ⟨0, by omega⟩) (a i.succ))
        (hsmooth (Function.update (fun l => a l.succ) i d)) j hD
        (fun l hl => hΓ l (by omega) d (a ⟨0, by omega⟩) (a i.succ))
        (fun l hl => hbound l (by omega) _)
      simp only [ContinuousLinearMap.opNorm_mul, one_mul] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : j ≤ N)) hD)
        (mul_nonneg (pow_nonneg hL₀ _) hA))
    have hsum : ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ d, F i d y) x‖ ≤
        (r + N : ℕ) * (Fintype.card ι : ℝ) *
          ((2 : ℝ) ^ N * D * (L ^ k * A)) := by
      calc
        _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ d, F i d y) x‖ :=
          fl1 Finset.univ j
            (fun i _ => (ContDiffAt.sum fun d _ => hFs i d).of_le
              (by exact_mod_cast le_top))
        _ ≤ ∑ i, ∑ d, ‖iteratedFDeriv ℝ j (F i d) x‖ :=
          Finset.sum_le_sum fun i _ => fl1
            Finset.univ j (fun d _ => (hFs i d).of_le (by exact_mod_cast le_top))
        _ ≤ ∑ _i : Fin (r + k), ∑ _d : ι, (2 : ℝ) ^ N * D * (L ^ k * A) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hFb i d
        _ = (r + k : ℕ) * (Fintype.card ι : ℝ) *
            ((2 : ℝ) ^ N * D * (L ^ k * A)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast (by omega : r + k ≤ r + N)
    have hd : ‖iteratedFDeriv ℝ j (fun y =>
        fderiv ℝ (fun z => T k z (fun i => a i.succ)) y (e (a ⟨0, by omega⟩))) x‖ ≤
        V * (L ^ k * A) := by
      apply (pvh j
        ((hsmooth _).of_le (by exact_mod_cast le_top)) _).trans
      apply mul_le_mul
      · exact Finset.single_le_sum (fun i _ =>
          norm_nonneg (ContinuousLinearMap.apply ℝ ℝ (e i)))
          (Finset.mem_univ (a ⟨0, by omega⟩))
      · exact hbound (j + 1) (by omega) _
      · exact norm_nonneg _
      · exact hV
    have hds := ((hsmooth (fun i => a i.succ)).fderiv_right
      (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := e (a ⟨0, by omega⟩)))
    have hsub := jPY j
      (f := fun y => fderiv ℝ (fun z => T k z (fun i => a i.succ)) y
        (e (a ⟨0, by omega⟩)))
      (g := fun y => ∑ i, ∑ d, F i d y)
      (hds.of_le (by exact_mod_cast le_top))
      ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun d _ => hFs i d).of_le
        (by exact_mod_cast le_top))
    rw [((hrec k (by omega) a).iteratedFDeriv ℝ j).self_of_nhds]
    apply hsub.trans
    calc
      _ ≤ V * (L ^ k * A) + (r + N : ℕ) * (Fintype.card ι : ℝ) *
          ((2 : ℝ) ^ N * D * (L ^ k * A)) := add_le_add hd hsum
      _ = (V + (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D) *
          (L ^ k * A) := by ring
      _ ≤ L * (L ^ k * A) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = L ^ (k + 1) * A := by rw [pow_succ]; ring
end
section
open Filter
open scoped ContDiff BigOperators Topology
open Poincare.Analysis.Calculus
theorem wQd
    {E ι : Type*} [Qh E] [Qm ℝ E] [Fintype ι]
    (e : ι → E) (ell : ι → E →L[ℝ] ℝ)
    (hframe : ∀ v : E, ∑ i, ell i v • e i = v)
    (r N : ℕ) (x : E) (Γ : E → ι → ι → ι → ℝ)
    (T : (k : ℕ) → E → (Fin (r + k) → ι) → ℝ)
    (hΓs : ∀ a b d, Qo ℝ ∞ (fun y => Γ y a b d) x)
    (hTs : ∀ k ≤ N, ∀ a, Qo ℝ ∞ (fun y => T k y a) x)
    (hrec : ∀ k < N, ∀ a : Fin (r + (k + 1)) → ι,
      (fun y => T (k + 1) y a) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ (fun z => T k z (fun i => a i.succ)) y
          (e (a ⟨0, by omega⟩)) -
          ∑ i : Fin (r + k), ∑ d : ι,
            Γ y d (a ⟨0, by omega⟩) (a i.succ) *
              T k y (Function.update (fun l => a l.succ) i d)))
    {D L A : ℝ} (hD : 0 ≤ D) (hL₁ : 1 ≤ L) (hA : 0 ≤ A)
    (hL : (∑ i, ‖ContinuousLinearMap.smulRightL ℝ E ℝ (ell i)‖) *
      (1 + (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D) ≤ L)
    (hΓ : ∀ j ≤ N, ∀ a b d,
      ‖iteratedFDeriv ℝ j (fun y => Γ y a b d) x‖ ≤ D)
    (hb : ∀ k ≤ N, ∀ a, |T k x a| ≤ A)
    (k j : ℕ) (hkj : k + j ≤ N) (a : Fin (r + k) → ι) :
    ‖iteratedFDeriv ℝ j (fun y => T k y a) x‖ ≤ L ^ j * A := by
  classical
  have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul]
        using hb k (by simpa using hkj) a
    | succ j =>
      have hkN : k < N := by omega
      have aeH (l : ℕ) (hl : l ≤ j) (b : Fin (r + k) → ι) :
          ‖iteratedFDeriv ℝ l (fun y => T k y b) x‖ ≤ L ^ j * A := by
        exact (ih l (by omega) k (by omega) b).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hl) hA)
      let F := fun (v : ι) (i : Fin (r + k)) (d : ι) y =>
        Γ y d v (a i) * T k y (Function.update a i d)
      have hFs (v : ι) (i : Fin (r + k)) (d : ι) :
          Qo ℝ ∞ (F v i d) x :=
        (hΓs _ _ _).mul (hTs k (by omega) _)
      have hFb (v : ι) (i : Fin (r + k)) (d : ι) :
          ‖iteratedFDeriv ℝ j (F v i d) x‖ ≤ (2 : ℝ) ^ N * D * (L ^ j * A) := by
        have hm := fVJ
          (ContinuousLinearMap.mul ℝ ℝ) (hΓs d v (a i))
          (hTs k (by omega) (Function.update a i d)) j hD
          (fun l hl => hΓ l (by omega) d v (a i)) (fun l hl => aeH l hl _)
        simp only [ContinuousLinearMap.opNorm_mul, one_mul] at hm
        exact hm.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) (by omega : j ≤ N)) hD)
          (mul_nonneg (pow_nonneg hL₀ _) hA))
      have hsum (v : ι) :
          ‖iteratedFDeriv ℝ j (fun y => ∑ i, ∑ d, F v i d y) x‖ ≤
            (r + N : ℕ) * (Fintype.card ι : ℝ) *
              ((2 : ℝ) ^ N * D * (L ^ j * A)) := by
        calc
          _ ≤ ∑ i, ‖iteratedFDeriv ℝ j (fun y => ∑ d, F v i d y) x‖ :=
            fl1 Finset.univ j
              (fun i _ => (ContDiffAt.sum fun d _ => hFs v i d).of_le
                (by exact_mod_cast le_top))
          _ ≤ ∑ i, ∑ d, ‖iteratedFDeriv ℝ j (F v i d) x‖ :=
            Finset.sum_le_sum fun i _ => fl1
              Finset.univ j (fun d _ => (hFs v i d).of_le (by exact_mod_cast le_top))
          _ ≤ ∑ _i : Fin (r + k), ∑ _d : ι, (2 : ℝ) ^ N * D * (L ^ j * A) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun d _ => hFb v i d
          _ = (r + k : ℕ) * (Fintype.card ι : ℝ) *
              ((2 : ℝ) ^ N * D * (L ^ j * A)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            exact_mod_cast (by omega : r + k ≤ r + N)
      have hdir (v : ι) :
          ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (fun z => T k z a) y (e v)) x‖ ≤
            (1 + (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D) *
              (L ^ j * A) := by
        have heq : (fun y => fderiv ℝ (fun z => T k z a) y (e v)) =ᶠ[𝓝 x]
            (fun y => T (k + 1) y (Fin.cons v a) + ∑ i, ∑ d, F v i d y) := by
          filter_upwards [hrec k hkN (Fin.cons v a)] with y hy
          simp only [Fin.cons_succ] at hy
          exact (eq_sub_iff_add_eq.mp hy).symm
        rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
        change ‖iteratedFDeriv ℝ j
          ((fun y => T (k + 1) y (Fin.cons v a)) + (fun y => ∑ i, ∑ d, F v i d y)) x‖ ≤ _
        rw [iteratedFDeriv_add_apply (i := j)
          (f := fun y => T (k + 1) y (Fin.cons v a))
          (g := fun y => ∑ i, ∑ d, F v i d y)
          ((hTs (k + 1) (by omega) (Fin.cons v a)).of_le (by exact_mod_cast le_top))
          ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun d _ => hFs v i d).of_le
            (by exact_mod_cast le_top))]
        apply (norm_add_le _ _).trans
        calc
          _ ≤ L ^ j * A + (r + N : ℕ) * (Fintype.card ι : ℝ) *
              ((2 : ℝ) ^ N * D * (L ^ j * A)) :=
            add_le_add (ih j (by omega) (k + 1) (by omega) _) (hsum v)
          _ = _ := by ring
      apply (wYJ e ell hframe j
        ((hTs k (by omega) a).of_le (by exact_mod_cast le_top))).trans
      calc
        _ ≤ ∑ v, ‖ContinuousLinearMap.smulRightL ℝ E ℝ (ell v)‖ *
            ((1 + (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D) *
              (L ^ j * A)) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hdir v) (by positivity)
        _ = ((∑ v, ‖ContinuousLinearMap.smulRightL ℝ E ℝ (ell v)‖) *
            (1 + (r + N : ℕ) * (Fintype.card ι : ℝ) * (2 : ℝ) ^ N * D)) *
              (L ^ j * A) := by rw [← Finset.sum_mul]; ring
        _ ≤ L * (L ^ j * A) := mul_le_mul_of_nonneg_right hL (by positivity)
        _ = L ^ (j + 1) * A := by rw [pow_succ]; ring
end
section
open Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
section Local
variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [Qh E] [Qm 𝕜 E]
  [Qh F] [Qm 𝕜 F]
private theorem wYR {f : E → F} {x : E}
    (hf : Qo 𝕜 ∞ f x) (m : ℕ) :
    Qo 𝕜 ∞ (iteratedFDeriv 𝕜 m f) x := by
  induction m with
  | zero =>
    let e := (continuousMultilinearCurryFin0 𝕜 E F).symm.toContinuousLinearEquiv
    exact e.toContinuousLinearMap.contDiff.contDiffAt.comp x hf
  | succ m ih =>
    let e := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (m + 1) => E) F).symm
    convert! e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp x
      (ih.fderiv_right (m := ∞) (by simp)) using 1
theorem ContDiffAt.lNt {f : E → F} {x : E}
    (hf : Qo 𝕜 ∞ f x) (N : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, ∀ j ≤ N,
      ‖iteratedFDeriv 𝕜 j f y‖ ≤ C := by
  let B : Fin (N + 1) → ℝ := fun j => ‖iteratedFDeriv 𝕜 j f x‖ + 1
  have hB (j : Fin (N + 1)) : 0 ≤ B j := by dsimp [B]; positivity
  have hlocal (j : Fin (N + 1)) :
      ∀ᶠ y in 𝓝 x, ‖iteratedFDeriv 𝕜 j f y‖ ≤ B j := by
    have hc := (wYR hf j).continuousAt.norm
    filter_upwards [hc.tendsto.eventually
      (isOpen_Iio.mem_nhds (lt_add_one ‖iteratedFDeriv 𝕜 j f x‖))] with y hy
    exact hy.le
  refine ⟨1 + ∑ j : Fin (N + 1), B j, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hB j)
  · have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
        ‖iteratedFDeriv 𝕜 j f y‖ ≤ B j :=
      (Finset.univ : Finset (Fin (N + 1))).eventually_all.mpr (fun j _ => hlocal j)
    filter_upwards [hall] with y hy j hj
    let l : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hy l (Finset.mem_univ l)).trans ((Finset.single_le_sum
      (fun i _ => hB i) (Finset.mem_univ l)).trans (le_add_of_nonneg_left zero_le_one))
end Local
section Composition
variable {E F G : Type*}
  [Qh E] [Qm ℝ E]
  [Qh F] [Qm ℝ F]
  [Qh G] [Qm ℝ G]
theorem lNv (N : ℕ) {A B : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : E → F) (g : F → G) (x : E),
      Qo ℝ ∞ f x → Qo ℝ ∞ g (f x) →
      (∀ j ≤ N, ‖iteratedFDeriv ℝ j f x‖ ≤ B) →
      (∀ j ≤ N, ‖iteratedFDeriv ℝ j g (f x)‖ ≤ A) →
      ∀ j ≤ N, ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤ C := by
  refine ⟨max 1 (N.factorial * A * B ^ N), le_max_left _ _, ?_⟩
  intro f g x hf hg hfj hgj j hj
  have h := cyN hf hg j
    (fun l hl => hgj l (hl.trans hj))
    (fun l hl hlm => (hfj l (hlm.trans hj)).trans
      (le_self_pow₀ hB (Nat.ne_of_gt hl)))
  apply h.trans
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj)
      (zero_le_one.trans hA))
    (pow_le_pow_right₀ hB hj) (pow_nonneg (zero_le_one.trans hB) _) (by positivity)
end Composition
theorem wP5
    {E : Type*} [Qh E] [Qu ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]
    (q : Metric.sphere (0 : E) 1) :
    Ja ℝ ∞ (fun p : Qa ℝ (Fin n) × ℝ =>
      (((chartAt (Qa ℝ (Fin n)) q).symm p.1 : E), p.2)) := by
  have h : Qr (𝓡 n) 𝓘(ℝ, E) ∞
      (fun y => ((chartAt (Qa ℝ (Fin n)) q).symm y : E)) :=
    contMDiff_coe_sphere.comp (gFp q)
  exact ((contMDiff_iff_contDiff.mp h).comp contDiff_fst).prodMk contDiff_snd
end
section
open Set MeasureTheory
open scoped ContDiff Topology BigOperators
namespace PoincareMT.nD
theorem wQn
    {n : ℕ} {ι : Type*} [Fintype ι] {I : Set ℝ} (hI : IsOpen I)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {F : ℝ × Qa ℝ (Fin n) → Qa ℝ ι}
    (hF : Qk ℝ 1 F (I ×ˢ U))
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qp φ) (hφc : Jc φ) (hφU : tsupport φ ⊆ U)
    {t : ℝ} (ht : t ∈ I) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
    Qj (fun s => ∑ i, ∫ x, (φ x * F (s, x) i) ^ 2)
      (∑ i, ∫ x, 2 * φ x ^ 2 * F (t, x) i *
        fderiv ℝ (fun z => F z i) (t, x) (1, 0)) t := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
  apply HasDerivAt.fun_sum
  intro i _
  have hi : Qk ℝ 1 (fun z => F z i) (I ×ˢ U) :=
    (EuclideanSpace.proj i : Qa ℝ ι →L[ℝ] ℝ).contDiff.comp_contDiffOn hF
  exact Proofs.M03.lyA hI hU hi hφ hφc hφU ht
theorem wQp
    {n : ℕ} {ι : Type*} [Fintype ι] {K : Set ℝ} (hK : Qq K)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {F : ℝ × Qa ℝ (Fin n) → Qa ℝ ι}
    (hF : Qi F (K ×ˢ U))
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qp φ) (hφc : Jc φ) (hφU : tsupport φ ⊆ U) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
    Qi (fun s => ∑ i, ∫ x, (φ x * F (s, x) i) ^ 2) K := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
  apply continuousOn_finsetSum
  intro i _
  have hi : Qi (fun z => F z i) (K ×ˢ U) :=
    (EuclideanSpace.proj i : Qa ℝ ι →L[ℝ] ℝ).continuous.comp_continuousOn hF
  exact Proofs.M03.lyy hK hU hi hφ hφc hφU
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Topology BigOperators
namespace PoincareMT.nD
theorem ptg
    {n : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {F : Qa ℝ (Fin n) → Qa ℝ ι} (hF : Qi F U)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Qp φ) (hφc : Jc φ) (hφU : tsupport φ ⊆ U) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
    (∑ i, ∫ x, (φ x * F x i) ^ 2) = 0 ↔ ∀ x, φ x ≠ 0 → F x = 0 := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  have hc (i : ι) : Qi (fun x => F x i) U :=
    (EuclideanSpace.proj i : Qa ℝ ι →L[ℝ] ℝ).continuous.comp_continuousOn hF
  have hn (i : ι) : 0 ≤ ∫ x, (φ x * F x i) ^ 2 :=
    integral_nonneg (fun x => sq_nonneg (φ x * F x i))
  constructor
  · intro hzero x hx
    ext i
    have hi : (∫ y, (φ y * F y i) ^ 2) = 0 :=
      le_antisymm
        ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq hzero) (hn i)
    have hz := (Proofs.M03.jGP hU (hc i) hφ hφc hφU).mp hi x
    exact (mul_eq_zero.mp hz).resolve_left hx
  · intro hzero
    apply Finset.sum_eq_zero
    intro i _
    apply (Proofs.M03.jGP hU (hc i) hφ hφc hφU).mpr
    intro x
    by_cases hx : φ x = 0
    · simp only [hx, zero_mul]
    · simp [hzero x hx]
end PoincareMT.nD
end
section
open scoped ContDiff Topology BigOperators
open MeasureTheory Set PoincareMT.Proofs.M03
theorem wX3
    {n : ℕ} {V : Set (Qa ℝ (Fin n))} (hV : IsOpen V)
    {a : Qa ℝ (Fin n) → Fin n → Fin n → ℝ}
    (ha : ∀ i j, Qk ℝ 1 (fun x => a x i j) V)
    {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Ja ℝ 1 φ) (hφc : Jc φ)
    (hφV : tsupport φ ⊆ V) {lambda C0 : ℝ} (aaY : 0 < lambda)
    (eRe : ∀ x ∈ tsupport φ, ∀ z : Fin n → ℝ,
      lambda * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, a x i j * z i * z j)
    (hbound : ∀ x ∈ tsupport φ,
      (∑ j, (∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) * a x i j) ^ 2) ≤ C0)
    {f : Qa ℝ (Fin n) → ℝ} (hf : Qk ℝ 2 f V) :
    letI : Ql (Qa ℝ (Fin n)) := borel _
    letI : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
    (∫ x, φ x ^ 2 * f x *
      ∑ i, fderiv ℝ
        (fun y => ∑ j, a y i j * fderiv ℝ f y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single i 1)) ≤
      -(lambda / 2) * (∫ x, φ x ^ 2 *
        ∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) +
      ((2 / lambda) * C0) * (∫ x in tsupport φ, f x ^ 2) := by
  let : Ql (Qa ℝ (Fin n)) := borel _
  let : Qt (Qa ℝ (Fin n)) := ⟨rfl⟩
  classical
  let e (i : Fin n) : Qa ℝ (Fin n) := EuclideanSpace.single i 1
  let B (j : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
    ∑ i, fderiv ℝ φ x (e i) * a x i j
  let S (x : Qa ℝ (Fin n)) : ℝ := ∑ j, B j x ^ 2
  have hφd (i : Fin n) : Qp (fun x => fderiv ℝ φ x (e i)) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  let C : ℝ := (2 / lambda) * C0
  let p (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := fderiv ℝ f x (e i)
  let q (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ := ∑ j, a x i j * p j x
  have hp (i : Fin n) : Qk ℝ 1 (p i) V :=
    (hf.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
  have hq (i : Fin n) : Qk ℝ 1 (q i) V :=
    ContDiffOn.sum (fun j _ => (ha i j).mul (hp j))
  have hf1 : ContDiffOn ℝ 1 f V := hf.of_le (by norm_num)
  have amm : ∀ Q : Qa ℝ (Fin n) → ℝ, Qi Q V →
      (∀ x ∉ tsupport φ, Q x = 0) → Integrable Q := by
    intro Q hQ hzero
    have hQc : Jc Q := by
      apply hφc.mono'
      intro x hx
      by_contra hxφ
      exact hx (hzero x hxφ)
    have dSs : Qp Q := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : x ∈ V
      · exact hQ.continuousAt (hV.mem_nhds hx)
      · have hxφ : x ∈ (tsupport φ)ᶜ := fun h => hx (hφV h)
        apply (show ContinuousAt (fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℝ)) x from
          continuousAt_const).congr_of_eventuallyEq
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hxφ] with y hy
        exact hzero y hy
    exact dSs.integrable_of_hasCompactSupport hQc
  let L (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
    φ x ^ 2 * f x * fderiv ℝ (q i) x (e i)
  let R (i : Fin n) (x : Qa ℝ (Fin n)) : ℝ :=
    (φ x ^ 2 * p i x + 2 * φ x * fderiv ℝ φ x (e i) * f x) * q i x
  let G (x : Qa ℝ (Fin n)) : ℝ := φ x ^ 2 * ∑ i, p i x ^ 2
  have hLi (i : Fin n) : Integrable (L i) := amm _
    (((hφ.continuous.continuousOn.pow 2).mul hf.continuousOn).mul
      (((hq i).continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const))
    (fun x hx => by simp [L, image_eq_zero_of_notMem_tsupport hx])
  have hRi (i : Fin n) : Integrable (R i) := amm _
    ((((hφ.continuous.continuousOn.pow 2).mul (hp i).continuousOn).add
      (((continuousOn_const.mul hφ.continuous.continuousOn).mul
        (hφd i).continuousOn).mul hf.continuousOn)).mul (hq i).continuousOn)
    (fun x hx => by simp [R, image_eq_zero_of_notMem_tsupport hx])
  have hGi : Integrable G := amm _
    ((hφ.continuous.continuousOn.pow 2).mul
      (continuousOn_finsetSum _ (fun i _ => (hp i).continuousOn.pow 2)))
    (fun x hx => by simp [G, image_eq_zero_of_notMem_tsupport hx])
  have hKi : Integrable ((tsupport φ).indicator (fun x => f x ^ 2)) :=
    (ContinuousOn.integrableOn_compact hφc
      ((hf.continuousOn.pow 2).mono hφV)).integrable_indicator (isClosed_tsupport φ).measurableSet
  have b96 (i : Fin n) : (∫ x, L i x) = -(∫ x, R i x) :=
    jGR hV hf1 (hq i) hφ hφc hφV (e i)
  have hsum : (∫ x, ∑ i, L i x) = -(∫ x, ∑ i, R i x) := by
    rw [integral_finsetSum _ (fun i _ => hLi i), integral_finsetSum _ (fun i _ => hRi i)]
    simp only [b96, Finset.sum_neg_distrib]
  have fQY (x : Qa ℝ (Fin n)) : (∑ i, R i x) =
      φ x ^ 2 * (∑ i, ∑ j, a x i j * p i x * p j x) +
        2 * φ x * f x * (∑ j, B j x * p j x) := by
    have mD : (∑ i, ∑ j, fderiv ℝ φ x (e i) * a x i j * p j x) =
        ∑ j, B j x * p j x := by
      rw [Finset.sum_comm]
      simp only [B, Finset.sum_mul]
    calc
      (∑ i, R i x) = ∑ i, ∑ j,
          (φ x ^ 2 * (a x i j * p i x * p j x) +
            2 * φ x * f x * (fderiv ℝ φ x (e i) * a x i j * p j x)) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [R, q]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = φ x ^ 2 * (∑ i, ∑ j, a x i j * p i x * p j x) +
          2 * φ x * f x * (∑ i, ∑ j, fderiv ℝ φ x (e i) * a x i j * p j x) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [mD]
  have aRM (u v : ℝ) : -2 * u * v ≤ lambda / 2 * u ^ 2 + (2 / lambda) * v ^ 2 := by
    apply (mul_le_mul_iff_left₀ (show 0 < 2 * lambda by positivity)).mp
    field_simp
    nlinarith [sq_nonneg (lambda * u + 2 * v)]
  have hpoint : ∀ x, -(∑ i, R i x) ≤ -(lambda / 2) * G x +
      C * (tsupport φ).indicator (fun y => f y ^ 2) x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hell := mul_le_mul_of_nonneg_left (eRe x hx (fun i => p i x)) (sq_nonneg (φ x))
      have yJ : -2 * φ x * f x * (∑ j, B j x * p j x) ≤
          lambda / 2 * G x + (2 / lambda) * f x ^ 2 * S x := by
        calc
          -2 * φ x * f x * (∑ j, B j x * p j x) =
              ∑ j, -2 * (φ x * p j x) * (f x * B j x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ ≤ ∑ j, (lambda / 2 * (φ x * p j x) ^ 2 +
              (2 / lambda) * (f x * B j x) ^ 2) :=
            Finset.sum_le_sum (fun j _ => aRM (φ x * p j x) (f x * B j x))
          _ = _ := by
            dsimp only [G, S]
            simp only [mul_pow, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro j _
            ring
      have awd : (2 / lambda) * f x ^ 2 * S x ≤ C * f x ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (hbound x hx)
          (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) aaY.le) (sq_nonneg (f x)))
        change (2 / lambda) * f x ^ 2 * S x ≤ (2 / lambda) * C0 * f x ^ 2
        change (2 / lambda * f x ^ 2) * S x ≤ (2 / lambda * f x ^ 2) * C0 at h
        nlinarith only [h]
      rw [fQY, indicator_of_mem hx]
      dsimp only [G] at yJ ⊢
      nlinarith only [hell, yJ, awd]
    · simp [R, G, indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  change (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (q i) x (e i)) ≤
    -(lambda / 2) * (∫ x, G x) + C * (∫ x in tsupport φ, f x ^ 2)
  have hleft : (∫ x, φ x ^ 2 * f x * ∑ i, fderiv ℝ (q i) x (e i)) =
      ∫ x, ∑ i, L i x := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [L, Finset.mul_sum]
  rw [hleft, hsum, ← integral_neg]
  calc
    (∫ x, -(∑ i, R i x)) ≤ ∫ x, -(lambda / 2) * G x +
        C * (tsupport φ).indicator (fun y => f y ^ 2) x :=
      integral_mono (integrable_finsetSum _ (fun i _ => hRi i)).neg
        ((hGi.const_mul _).add (hKi.const_mul _)) hpoint
    _ = _ := by
      rw [integral_add (hGi.const_mul _) (hKi.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator (isClosed_tsupport φ).measurableSet]
theorem wX4
    {n : ℕ} {φ : Qa ℝ (Fin n) → ℝ}
    (hφ : Ja ℝ 1 φ) (hφc : Jc φ)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ a : Qa ℝ (Fin n) → Fin n → Fin n → ℝ,
        (∀ x ∈ tsupport φ, ∀ i j, |a x i j| ≤ M) → ∀ x ∈ tsupport φ,
          (∑ j, (∑ i, fderiv ℝ φ x (EuclideanSpace.single i 1) * a x i j) ^ 2) ≤ C0 := by
  classical
  let d (x : Qa ℝ (Fin n)) (i : Fin n) :=
    fderiv ℝ φ x (EuclideanSpace.single i 1)
  let S (x : Qa ℝ (Fin n)) := ∑ i, d x i ^ 2
  have hd (i : Fin n) : Qp (fun x => d x i) :=
    (hφ.continuous_fderiv (by decide)).clm_apply continuous_const
  have hS : Qp S := continuous_finsetSum _ (fun i _ => (hd i).pow 2)
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuousOn hS.continuousOn
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  have hSd (x : Qa ℝ (Fin n)) (hx : x ∈ tsupport φ) : S x ≤ D :=
    (le_abs_self (S x)).trans ((hB x hx).trans (le_max_left _ _))
  refine ⟨(n : ℝ) ^ 2 * D * M ^ 2, by positivity, ?_⟩
  intro a ha x hx
  have hcol (j : Fin n) : (∑ i, a x i j ^ 2) ≤ (n : ℝ) * M ^ 2 := by
    calc
      (∑ i, a x i j ^ 2) ≤ ∑ _i : Fin n, M ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hM] using ha x hx i j)
      _ = _ := by simp
  have hrow (j : Fin n) : (∑ i, d x i * a x i j) ^ 2 ≤ D * ((n : ℝ) * M ^ 2) := by
    apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (d x) (fun i => a x i j)).trans
    exact mul_le_mul (hSd x hx) (hcol j) (Finset.sum_nonneg (fun i _ => sq_nonneg _)) hD
  change (∑ j, (∑ i, d x i * a x i j) ^ 2) ≤ _
  calc
    _ ≤ ∑ _j : Fin n, D * ((n : ℝ) * M ^ 2) := Finset.sum_le_sum (fun j _ => hrow j)
    _ = _ := by simp; ring
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem wRX {I : mO}
    (D : ayA I) {A : Set ℝ} {c : ℝ → ℝ} {s v : ℝ}
    (hs : s ∈ A) (hA : UniqueDiffWithinAt ℝ A s)
    (hc : Qy c v A s) (hmap : MapsTo c A I.domain) :
    mfderivWithin (𝓘(ℝ, ℝ)) (𝓡∂ 1) (fun r => D.aD4 (c r)) A s 1 =
      v • D.apD (D.aD4 (c s)) := by
  have hd := mfderivWithin_comp s
    (D.dBt.mdifferentiableOn (by simp) _ (hmap hs))
    hc.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt
    hmap hA.uniqueMDiffWithinAt
  rw [D.lkZ (hmap hs), mfderivWithin_eq_fderivWithin,
    hc.hasFDerivWithinAt.fderivWithin hA] at hd
  have hv := congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 1) => L 1) hd
  change mfderivWithin (𝓘(ℝ, ℝ)) (𝓡∂ 1) (fun r => D.aD4 (c r)) A s 1 =
    v • (D.aWs (D.aD4 (c s))).symm 1
  calc
    _ = (D.aWs (D.aD4 (c s))).symm v := by
      convert! hv using 1
      change (D.aWs (D.aD4 (c s))).symm v =
        (D.aWs (D.aD4 (c s))).symm ((1 : ℝ) • v)
      rw [one_smul]
    _ = v • (D.aWs (D.aD4 (c s))).symm 1 := by
      simpa only [smul_eq_mul, mul_one] using
        (D.aWs (D.aD4 (c s))).symm.map_smul v (1 : ℝ)
theorem wRY {I : mO}
    (D : ayA I) (T : ℝ) {A : Set ℝ}
    (hmap : MapsTo (fun s => T - s) A I.domain) :
    Qg (𝓘(ℝ, ℝ)) (𝓡∂ 1) ∞ (fun s => D.aD4 (T - s)) A :=
  D.dBt.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hmap
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nD
theorem wN2
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} (D : aO g) (x : M)
    (h : ∀ v w : Qb (𝓡 3) x, 0 ≤ D.jW x v w v w) :
    D.agn x = 0 := by
  have asM : 0 ≤ D.a1j x := by
    apply Real.sInf_nonneg
    rintro _ ⟨v, w, _, rfl⟩
    exact h v w
  exact max_eq_right (neg_nonpos.mpr asM)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem ewj (u : ℝ) (q : aZ)
    (p : n6) :
    ab6 u (chartAt E₂ q) p = Matrix.diagonal
      ![2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2),
        2 * (1 - u) * (16 / (‖p.1‖ ^ 2 + 4) ^ 2), 1] := by
  let : Fact (Module.finrank ℝ E₃ = 2 + 1) := ⟨by simp⟩
  ext i j
  change 2 * (1 - u) * inner ℝ (E := E₃)
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => (z : E₃))
        ((chartAt E₂ q).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1
          (oK i).1))
      (mfderiv (𝓡 2) (𝓡 3) (fun z : aZ => (z : E₃))
        ((chartAt E₂ q).symm p.1)
        (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm p.1
          (oK j).1)) +
      (oK i).2 * (oK j).2 = _
  rw [jPZ]
  fin_cases i <;> fin_cases j <;>
    simp [oK, Matrix.diagonal,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
theorem wUG (q : aZ) :
    mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm (chartAt E₂ q q) =
      ContinuousLinearMap.id ℝ E₂ := by
  have h := mfderivWithin_range_extChartAt_symm (I := 𝓡 2) (x := q)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  convert! h using 1
theorem jPP
    (B : abl) (z : e8) (a b : Fin 3) :
    vh B (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2) a b =
      B z (oK a) (oK b) := by
  have hz := (chartAt E₂ z.1).left_inv (mem_chart_source E₂ z.1)
  simp only [vh, wUG]
  change B ((chartAt E₂ z.1).symm (chartAt E₂ z.1 z.1), z.2)
    (oK a) (oK b) = _
  rw [hz]
theorem wTw
    (B : abl) (z : e8) :
    ah1 0 B 0 z =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (![2, 2, 1] i : ℝ)⁻¹ * (![2, 2, 1] j : ℝ)⁻¹ *
          (B z (oK i) (oK j) -
            ada 0 z
              (oK i) (oK j)) ^ 2 := by
  simp only [ah1, Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  unfold akP
  rw [ebr (by norm_num : (0 : ℝ) ≠ 1)]
  have hvec : (![(2 * (1 - (0 : ℝ)))⁻¹, (2 * (1 - (0 : ℝ)))⁻¹, 1] : Fin 3 → ℝ) =
      fun i => (![2, 2, 1] i : ℝ)⁻¹ := by
    ext i
    fin_cases i <;> norm_num
  rw [hvec, flK (ι := Fin 2) (κ := Fin 3)]
  simp only [Fin.prod_univ_two, abt,
    ab6, jPP]
  exact ((finTwoArrowEquiv (Fin 3)).sum_comp (fun p : Fin 3 × Fin 3 =>
    (![2, 2, 1] p.1 : ℝ)⁻¹ * (![2, 2, 1] p.2 : ℝ)⁻¹ *
      (B z (oK p.1) (oK p.2) -
        ada 0 z
          (oK p.1) (oK p.2)) ^ 2)).trans
    (Fintype.sum_prod_type _)
theorem lNy (v : n6) :
    (∑ i : Fin 3, (![v.1 0, v.1 1, v.2] i : ℝ) • oK i) = v := by
  apply Prod.ext
  · apply PiLp.ext
    intro i
    fin_cases i <;> simp [Fin.sum_univ_succ, oK,
      EuclideanSpace.basisFun_apply]
  · simp [Fin.sum_univ_succ, oK]
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
theorem irG
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {J I : Set ℝ} (F : bY n M J) (hI : Convex ℝ I) (hIJ : I ⊆ J)
    (x : M) (v : Qb (𝓡 n) x)
    (m5 : ∀ t ∈ I, 0 ≤ (F.connection t).e4 x v v) :
    AntitoneOn (fun t => (F.metric t).inner x v v) I := by
  have hd (t : ℝ) (ht : t ∈ I) := (F.equation t (hIJ ht) x v v).mono hIJ
  apply antitoneOn_of_hasDerivWithinAt_nonpos hI
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).mono interior_subset)
  intro t ht
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (m5 t (interior_subset ht))
end PoincareMT.bY
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (awa)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (ikb)
end PoincareMT.Proofs.M03
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (ikc)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (lyC)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M13
export PoincareMT.Homothety (hm5)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (ado)
end PoincareMT.M13
namespace PoincareMT.M13
export PoincareMT.Homothety (bHZ)
end PoincareMT.M13
end
section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wOP (q : aZ) (s : ℝ) {r : ℕ}
    (T : (Fin r → Fin 3) → ℝ) (a : Fin r → Fin 3) :
    (1 / 2 : ℝ) ^ r * T a ^ 2 ≤
      akP 0 (chartAt E₂ q) (chartAt E₂ q q, s) T := by
  classical
  unfold akP
  rw [ebr (by norm_num : (0 : ℝ) ≠ 1),
    flK]
  let d : Fin 3 → ℝ := ![(2 * (1 - (0 : ℝ)))⁻¹, (2 * (1 - (0 : ℝ)))⁻¹, 1]
  have hd (i : Fin 3) : (1 / 2 : ℝ) ≤ d i := by fin_cases i <;> norm_num [d]
  have hd0 (i : Fin 3) : 0 ≤ d i := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hd i)
  have hp : (1 / 2 : ℝ) ^ r ≤ ∏ i, d (a i) := by
    have hp0 (i : Fin r) (_hi : i ∈ (Finset.univ : Finset (Fin r))) :
        (0 : ℝ) ≤ 1 / 2 := by norm_num
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod hp0 (fun i _ => hd (a i)))
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans
    (Finset.single_le_sum (fun b _ =>
      mul_nonneg (Finset.prod_nonneg fun i _ => hd0 (b i)) (sq_nonneg _))
      (Finset.mem_univ a))
theorem wOQ {delta : ℝ} {B : abl}
    (hB : acF delta 0 B) (N : ℕ) (hN : N ≤ Nat.floor delta⁻¹)
    (q : aZ) {s : ℝ} (hs : s ∈ Ioo (-delta⁻¹) delta⁻¹)
    (k : ℕ) (hk : k ≤ N) (a : Fin (2 + k) → Fin 3) :
    |abt 0 (chartAt E₂ q) B k (chartAt E₂ q q, s) a| ≤
      Real.sqrt (delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N)) := by
  obtain ⟨_, b, hb, hbound⟩ := hB
  have hterm : akP 0 (chartAt E₂ q) (chartAt E₂ q q, s)
      (abt 0 (chartAt E₂ q) B k (chartAt E₂ q q, s)) ≤
      delta ^ 2 := by
    apply le_trans (Finset.single_le_sum (fun j _ =>
      psh (by norm_num : (0 : ℝ) < 1)
        q s (abt 0 (chartAt E₂ q) B j (chartAt E₂ q q, s)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk.trans hN))))
    exact (hbound (q, s) hs).trans hb.le
  have hp : 0 < (1 / 2 : ℝ) ^ (2 + N) := pow_pos (by norm_num) _
  have hpow : (1 / 2 : ℝ) ^ (2 + N) ≤ (1 / 2 : ℝ) ^ (2 + k) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_left hk 2)
  have hsq : (abt 0 (chartAt E₂ q) B k
      (chartAt E₂ q q, s) a) ^ 2 ≤ delta ^ 2 / (1 / 2 : ℝ) ^ (2 + N) := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans
      ((wOP q s _ a).trans hterm)
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wPF
    {epsilon : ℝ} {B D : abl}
    (hBD : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w : aiK z, B z v w = D z v w)
    (u : ℝ) (q : aZ) (k : ℕ)
    {x : n6} (hx : x.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (a : Fin (2 + k) → Fin 3) :
    abt u (chartAt E₂ q) B k x a =
      abt u (chartAt E₂ q) D k x a := by
  induction k generalizing x with
  | zero =>
    dsimp only [abt, vh]
    rw [hBD ((chartAt E₂ q).symm x.1, x.2) hx]
  | succ k ih =>
    have heq : (fun y => abt u (chartAt E₂ q) B k y
        (fun i => a i.succ)) =ᶠ[𝓝 x]
        (fun y => abt u (chartAt E₂ q) D k y
          (fun i => a i.succ)) := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show x ∈ (univ : Set E₂) ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ from ⟨mem_univ _, hx⟩)]
        with y hy
      exact ih hy.2 _
    dsimp only [abt, awk]
    apply congrArg₂ (fun v w : ℝ => v - w)
    · exact congrArg (fun L : n6 →L[ℝ] ℝ =>
        L (oK (a 0))) (heq.fderiv_eq (𝕜 := ℝ))
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro d _
      exact congrArg (fun v : ℝ =>
        akc u (chartAt E₂ q) x d (a 0) (a i.succ) * v)
        (ih hx (Function.update (fun j => a j.succ) i d))
theorem lNm
    {epsilon : ℝ} {B D : abl}
    (hBD : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w : aiK z, B z v w = D z v w)
    (u : ℝ) (m : ℕ) {z : e8}
    (hz : z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹) :
    ah1 u B m z = ah1 u D m z := by
  unfold ah1
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  funext a
  exact wPF hBD u z.1 k hz a
end PoincareMT.nD
namespace PoincareMT.akJ
theorem congr_cylinder {epsilon : ℝ} {B D : abl}
    (hB : akJ epsilon B)
    (hBD : ∀ z : e8, z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w : aiK z, B z v w = D z v w) :
    akJ epsilon D := by
  intro q a b
  apply (hB q a b).congr
  intro x hx
  exact (hBD _ hx.2 _ _).symm
end PoincareMT.akJ
namespace PoincareMT.aiP
theorem congr_cylinder {epsilon : ℝ} {I : Set ℝ}
    {B D : ℝ → abl}
    (hB : aiP epsilon I B)
    (hBD : ∀ u ∈ I, ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ v w : aiK z, B u z v w = D u z v w) :
    aiP epsilon I D := by
  obtain ⟨hs, b, hb, hbound⟩ := hB
  refine ⟨fun u hu => (hs u hu).congr_cylinder (hBD u hu), b, hb, ?_⟩
  intro u hu z hz
  rw [← nD.lNm (hBD u hu) u _ hz]
  exact hbound u hu z hz
end PoincareMT.aiP
end
section
open Set Filter
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem psP {u : ℝ} (hu : u ≤ 0)
    (q : aZ) (s : ℝ) (a b : Fin 3) :
    |(ab6 u (chartAt E₂ q) (chartAt E₂ q q, s))⁻¹ a b| ≤ 1 := by
  have hu1 : u < 1 := hu.trans_lt zero_lt_one
  have hpos : 0 < 2 * (1 - u) := mul_pos two_pos (sub_pos.mpr hu1)
  have hinv : (2 * (1 - u))⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one (by linarith : 1 ≤ 2 * (1 - u))
  rw [ebr hu1.ne q s, Matrix.diagonal_apply]
  split_ifs with hab
  · subst b
    fin_cases a
    · exact (abs_of_pos (inv_pos.mpr hpos)).trans_le hinv
    · exact (abs_of_pos (inv_pos.mpr hpos)).trans_le hinv
    · norm_num
  · norm_num
theorem wPK
    {u : ℝ} (hu : u ≤ 0) (B D : abl) (m : ℕ)
    (z : e8) {eta : ℝ}
    (nQ : ∀ k ≤ m, ∀ a : Fin (2 + k) → Fin 3,
      |abt u (chartAt E₂ z.1) B k
          (chartAt E₂ z.1 z.1, z.2) a -
        abt u (chartAt E₂ z.1) D k
          (chartAt E₂ z.1 z.1, z.2) a| ≤ eta) :
    ah1 u B m z ≤
      2 * ah1 u D m z +
      2 * (∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2) * eta ^ 2 := by
  apply (wPL (hu.trans_lt zero_lt_one) B D m z).trans
  apply add_le_add_right
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  simpa only [one_pow, mul_one] using lNo
    (chartAt E₂ z.1) (chartAt E₂ z.1 z.1, z.2)
    (fun a => abt u (chartAt E₂ z.1) B k
        (chartAt E₂ z.1 z.1, z.2) a -
      abt u (chartAt E₂ z.1) D k
        (chartAt E₂ z.1 z.1, z.2) a)
    (M := 1) zero_le_one (psP hu z.1 z.2)
    (nQ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
theorem wOG
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ {delta : ℝ}, 0 < delta → delta ≤ epsilon / 4 →
      ∀ {I : Set ℝ}, (∀ u ∈ I, u ≤ 0) →
      ∀ (B D : ℝ → abl),
      aiP delta I D →
      (∀ u ∈ I, akJ epsilon (B u)) →
      (∀ u ∈ I, ∀ z : e8,
        z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ →
        ∀ k ≤ ⌊epsilon⁻¹⌋₊, ∀ a : Fin (2 + k) → Fin 3,
          |abt u (chartAt E₂ z.1) (B u) k
              (chartAt E₂ z.1 z.1, z.2) a -
            abt u (chartAt E₂ z.1) (D u) k
              (chartAt E₂ z.1 z.1, z.2) a| ≤ eta) →
      aiP epsilon I B := by
  let m : ℕ := ⌊epsilon⁻¹⌋₊
  let W : ℝ := ∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let eta : ℝ := epsilon / (4 * (W + 1))
  have jh : 0 < eta := div_pos hepsilon (by positivity)
  have abK : 4 * (W + 1) * eta = epsilon := by
    dsimp [eta]
    field_simp
  have aek : 16 * (W + 1) ^ 2 * eta ^ 2 = epsilon ^ 2 := by
    calc
      _ = (4 * (W + 1) * eta) ^ 2 := by ring
      _ = epsilon ^ 2 := by rw [abK]
  have cQ : 2 * W * eta ^ 2 ≤ epsilon ^ 2 / 2 := by
    have hw : 2 * W ≤ 8 * (W + 1) ^ 2 := by nlinarith [sq_nonneg W]
    have h := mul_le_mul_of_nonneg_right hw (sq_nonneg eta)
    nlinarith
  refine ⟨eta, jh, ?_⟩
  intro delta hdelta hde I hI B D hD hs hj
  obtain ⟨_, b, hb, hbound⟩ := hD
  have hdε : delta ≤ epsilon := by linarith
  have hinv := inv_anti₀ hdelta hdε
  have g7h : delta ^ 2 ≤ (epsilon / 4) ^ 2 := pow_le_pow_left₀ hdelta.le hde 2
  refine ⟨hs, 2 * b + 2 * W * eta ^ 2, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hepsilon]
  · intro u hu z hz
    apply (wPK (hI u hu)
      (B u) (D u) m z (hj u hu z hz)).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    exact (dbl ((hI u hu).trans_lt zero_lt_one)
      (D u) (Nat.floor_mono hinv) z).trans
      (hbound u hu z ⟨lt_of_le_of_lt (neg_le_neg hinv) hz.1, hz.2.trans_le hinv⟩)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.rH
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem fUP
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    {a b : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (heq : a =ᶠ[𝓝 x] b) : g.c7 a x = g.c7 b x := by
  ext v w
  change g.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v)
    (mfderiv (𝓡 n) (𝓡 n) a x w) = _
  rw [heq.mfderiv_eq, heq.self_of_nhds]
  rfl
theorem fUR
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M]
    [Qd (Qa ℝ (Fin n)) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {a : Qa ℝ (Fin n) → N} {f : M → N}
    {A : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hf : Qf (𝓡 n) (𝓡 n) f (A x))
    (hA : Qf (𝓡 n) (𝓡 n) A x)
    (heq : a =ᶠ[𝓝 x] f ∘ A)
    (d7 : ∀ v w : Qb (𝓡 n) (A x),
      h.inner (f (A x)) (mfderiv (𝓡 n) (𝓡 n) f (A x) v)
        (mfderiv (𝓡 n) (𝓡 n) f (A x) w) = g.inner (A x) v w) :
    h.c7 a x = g.c7 A x := by
  have hd := mfderiv_comp x hf hA
  ext v w
  change h.inner (a x) (mfderiv (𝓡 n) (𝓡 n) a x v)
    (mfderiv (𝓡 n) (𝓡 n) a x w) = _
  rw [heq.mfderiv_eq, hd]
  change h.inner (a x)
    (mfderiv (𝓡 n) (𝓡 n) f (A x) (mfderiv (𝓡 n) (𝓡 n) A x v))
    (mfderiv (𝓡 n) (𝓡 n) f (A x) (mfderiv (𝓡 n) (𝓡 n) A x w)) = _
  rw [heq.self_of_nhds]
  exact d7 _ _
end PoincareMT.rH
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.ahq.Measure
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem f0S (g : RiemannianMetric n M) (q : M)
    (v w : Qa ℝ (Fin n)) :
    g.inner q (apY g q v) (apY g q w) = inner ℝ v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (apY g q).inner_map_map v w
theorem gLl (g : RiemannianMetric n M) (q : M) (i j : Fin n) :
    g.inner q (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ j)) =
        if i = j then 1 else 0 := by
  rw [f0S]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite i j
set_option backward.isDefEq.respectTransparency false in
theorem j0z (g : RiemannianMetric n M) (q : M)
    (f : Qb (𝓡 n) q → ℝ) :
    (∑ i : Fin n, f (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))) =
      ∑ i, f (g.orthonormalBasis q i) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 n) q) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  simp only [apY, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.repr_symm_single, OrthonormalBasis.reindex_apply]
  exact Equiv.sum_comp (finCongr hdim).symm (fun i ↦ f (g.orthonormalBasis q i))
theorem meB (g : RiemannianMetric n M) (D : aO g)
    (q : M) :
    (∑ i : Fin n, D.e4 q
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))
      (apY g q (EuclideanSpace.basisFun (Fin n) ℝ i))) =
        D.aF q :=
  j0z g q (fun v ↦ D.e4 q v v)
end PoincareMT.ahq.Measure
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.ahq
theorem yKF (u : ℝ)
    (c : Jf aZ (Qa ℝ (Fin 2)))
    (p : n6) :
    ab6 u c p = ab6 u c (p.1, 0) := rfl
set_option backward.isDefEq.respectTransparency false in
theorem yKD (u : ℝ) (q : aZ)
    {p : n6}
    (hp : p.1 ∈ (chartAt (Qa ℝ (Fin 2)) q).target) :
    Jh (fun x => ab6 u
      (chartAt (Qa ℝ (Fin 2)) q) x) p := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  let F : Qa ℝ (Fin 2) → Qa ℝ (Fin 3) :=
    fun x => (c.symm x).1
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  have hs : Qr (𝓡 2) (𝓡 3) ∞ (fun x : aZ => x.1) :=
    contMDiff_coe_sphere
  have hc : Qg (𝓡 2) (𝓡 2) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hF : Qk ℝ ∞ F c.target :=
    (hs.comp_contMDiffOn hc).contDiffOn
  have hDF : Jh (fderiv ℝ F) p.1 :=
    ((hF p.1 hp).contDiffAt (c.open_target.mem_nhds hp)).continuousAt_fderiv
      (by simp)
  have hchain (x : Qa ℝ (Fin 2)) (hx : x ∈ c.target) :
      fderiv ℝ F x =
        (mfderiv (𝓡 2) (𝓡 3) (fun y : aZ => y.1) (c.symm x)).comp
          (mfderiv (𝓡 2) (𝓡 2) c.symm x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x (hs.mdifferentiable (by simp) (c.symm x))
      ((hc.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp))
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  have hlocal : ∀ᶠ x : n6 in 𝓝 p, x.1 ∈ c.target :=
    continuousAt_fst (c.open_target.mem_nhds hp)
  have hentry : (fun x : n6 => ab6 u c x i j) =ᶠ[𝓝 p]
      (fun x => 2 * (1 - u) * inner ℝ
        (fderiv ℝ F x.1 (oK i).1)
        (fderiv ℝ F x.1 (oK j).1) +
        (oK i).2 * (oK j).2) := by
    filter_upwards [hlocal] with x hx
    rw [hchain x.1 hx]
    rfl
  apply ContinuousAt.congr_of_eventuallyEq _ hentry
  exact (continuousAt_const.mul
    (((hDF.comp continuousAt_fst).clm_apply continuousAt_const).inner
      ((hDF.comp continuousAt_fst).clm_apply continuousAt_const))).add continuousAt_const
end PoincareMT.ahq
end
section
noncomputable section
open Set
namespace Poincare.ODE.Jacobi
variable {E : Type*} [Qh E] [Qu ℝ E]
theorem tsh {u z w : E} {t : ℝ} (ht : 0 ≤ t)
    (hu : ‖u - w‖ ≤ ‖w‖ / 8) (hz : ‖z - t • w‖ ≤ t * ‖w‖ / 8) :
    t * ‖w‖ ^ 2 / 2 ≤ inner ℝ u z := by
  have hnz : ‖z‖ ≤ 9 * t * ‖w‖ / 8 := by
    have h := norm_add_le (z - t • w) (t • w)
    rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at h
    linarith
  have h₁ := neg_le_of_abs_le (abs_real_inner_le_norm (u - w) z)
  have h₂ := neg_le_of_abs_le (abs_real_inner_le_norm w (z - t • w))
  have oaK : ‖u - w‖ * ‖z‖ ≤ (‖w‖ / 8) * (9 * t * ‖w‖ / 8) :=
    mul_le_mul hu hnz (norm_nonneg _) (by positivity)
  have oaL : ‖w‖ * ‖z - t • w‖ ≤ ‖w‖ * (t * ‖w‖ / 8) :=
    mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  rw [inner_sub_left] at h₁
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at h₂
  nlinarith [mul_nonneg ht (sq_nonneg ‖w‖)]
namespace aWV
variable [Qw E]
end aWV
theorem oaJ {K c t : ℝ} (hK : 0 ≤ K)
    (hc : 0 ≤ c) (hcr : c ≤ a5b K / 4)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (K * c ^ 2) * Real.exp (max 1 (K * c ^ 2)) * t ^ 2 ≤ 1 / 4 := by
  have aCV : 4 * c ≤ a5b K := by linarith
  have cQ := oaM hK (by positivity : 0 ≤ 4 * c) aCV ht
  have hcoeff : K * c ^ 2 ≤ K * (4 * c) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg c]) hK
  have hexp : Real.exp (max 1 (K * c ^ 2)) ≤
      Real.exp (max 1 (K * (4 * c) ^ 2)) :=
    Real.exp_le_exp.mpr (max_le_max le_rfl hcoeff)
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hK (sq_nonneg c))) (sq_nonneg t)
  nlinarith only [cQ, h]
namespace aWV
variable [Qw E]
end aWV
end Poincare.ODE.Jacobi
end
end
section
open Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Poincare.ODE.Jacobi
variable {F : Type*} [Qh F] [Qu ℝ F]
def bbV (L : ℝ) (q : F) (t : ℝ) : F :=
  (t * (L - t)) • q
def bmj (L : ℝ) (q : F) (t : ℝ) : F :=
  (L - 2 * t) • q
theorem ocg (L : ℝ) (q : F) (t : ℝ) :
    Qj (bbV L q) (bmj L q t) t := by
  have hscalar :
      Qj (fun s : ℝ => s * (L - s)) (L - 2 * t) t := by
    change Qj ((fun s : ℝ => s) * fun s => L - s) (L - 2 * t) t
    have hder : L - 2 * t = 1 * (L - t) + t * -1 := by ring
    rw [hder]
    exact (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub L)
  unfold bbV bmj
  exact hscalar.smul_const q
theorem fHc (L : ℝ) (q : F) :
    Qp (bbV L q) := by
  unfold bbV
  fun_prop
theorem fHd (L : ℝ) (q : F) :
    Qp (bmj L q) := by
  unfold bmj
  fun_prop
theorem txd (L : ℝ) (q : F) :
    Ja ℝ ∞ (bbV L q) := by
  unfold bbV
  fun_prop
abbrev crU (q : F) (t : ℝ) : F :=
  bbV 1 q t
abbrev cZa (q : F) (t : ℝ) : F :=
  bmj 1 q t
theorem oap (q : F) (t : ℝ) :
    Qj (crU q) (cZa q t) t := by
  simpa only [crU, cZa] using ocg 1 q t
theorem jns (q : F) : Qp (crU q) := by
  simpa only [crU] using fHc 1 q
theorem jnt (q : F) : Qp (cZa q) := by
  simpa only [cZa] using fHd 1 q
theorem kUq (q : F) :
    Ja ℝ ∞ (crU q) := by
  simpa only [crU] using txd 1 q
private theorem txe {κ Q : ℝ} (hκ : 0 < κ) :
    ∃ s : ℝ, 2 * s * κ + s ^ 2 * Q < 0 := by
  have hden : 0 < |Q| + 1 := by positivity
  let s : ℝ := -κ / (|Q| + 1)
  have bLj : s < 0 := by
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hκ) hden
  have hsQ : |s * Q| < κ := by
    simp only [s]
    rw [abs_mul, abs_div, abs_neg, abs_of_pos hκ, abs_of_pos hden,
      div_mul_eq_mul_div, div_lt_iff₀ hden]
    nlinarith [abs_nonneg Q]
  have hsum : 0 < 2 * κ + s * Q := by
    linarith [(abs_lt.mp hsQ).1]
  refine ⟨s, ?_⟩
  calc
    2 * s * κ + s ^ 2 * Q = s * (2 * κ + s * Q) := by ring
    _ < 0 := mul_neg_of_neg_of_pos bLj hsum
namespace aWV
theorem txf
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (adR : aWV R 0 c y v)
    (hc : 0 ≤ c)
    (hR : Qi R (Icc 0 c)) :
    aXM R 0 c y v
        (bbV L (v c)) (bmj L (v c))
      = c * (L - c) * ‖v c‖ ^ 2 := by
  rw [adR.d21 hc hR
    (fun t _ => (ocg L (v c) t).hasDerivWithinAt)
    (by
      unfold bmj
      fun_prop)]
  simp [bbV, real_inner_smul_right]
theorem txg
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (adR : aWV R 0 c y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : Qi R (Icc 0 c))
    (hvc : v c ≠ 0) :
    0 < aXM R 0 c y v
      (bbV L (v c)) (bmj L (v c)) := by
  rw [adR.txf hc.1.le hR]
  have hnorm : 0 < ‖v c‖ := norm_pos_iff.mpr hvc
  exact mul_pos (mul_pos hc.1 (sub_pos.mpr hc.2)) (sq_pos_of_pos hnorm)
theorem txh
    {R : ℝ → F →L[ℝ] F} {L c : ℝ} {y v : ℝ → F}
    (adR : aWV R 0 L y v)
    (hc : c ∈ Ioo (0 : ℝ) L)
    (hR : Qi R (Icc 0 L))
    (jn7 : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) L, y t ≠ 0) :
    ∃ s : ℝ,
      aXM R 0 c
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
        + aXM R c L
          (s • bbV L (v c))
          (s • bmj L (v c))
          (s • bbV L (v c))
          (s • bmj L (v c)) < 0 := by
  have fci : aWV R 0 c y v :=
    adR.mono le_rfl hc.2.le
  have hMM : Qi R (Icc 0 c) :=
    hR.mono (Icc_subset_Icc le_rfl hc.2.le)
  have kVe : Qi R (Icc c L) :=
    hR.mono (Icc_subset_Icc hc.1.le le_rfl)
  have hvc : v c ≠ 0 :=
    adR.txc hc hR hyc hne
  have mD : 0 < aXM R 0 c y v
      (bbV L (v c)) (bmj L (v c)) :=
    fci.txg hc hMM hvc
  have hself : aXM R 0 c y v y v = 0 :=
    fci.tw9 hc.1.le hMM hy0 hyc
  have hyy : Qz
      (a0m R y v y v) MeasureTheory.volume 0 c :=
    djS
      (by simpa only [uIcc_of_le hc.1.le] using hMM)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_snd)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_snd)
  have hyz : Qz
      (a0m R y v
        (bbV L (v c)) (bmj L (v c)))
      MeasureTheory.volume 0 c :=
    djS
      (by simpa only [uIcc_of_le hc.1.le] using hMM)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_fst)
      (by simpa only [uIcc_of_le hc.1.le] using fci.continuousOn_snd)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHd L (v c)).continuousOn)
  have txi : Qz
      (a0m R
        (bbV L (v c)) (bmj L (v c))
        (bbV L (v c)) (bmj L (v c)))
      MeasureTheory.volume 0 c :=
    djS
      (by simpa only [uIcc_of_le hc.1.le] using hMM)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHd L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.1.le] using
          (fHd L (v c)).continuousOn)
  have txj : Qz
      (a0m R
        (bbV L (v c)) (bmj L (v c))
        (bbV L (v c)) (bmj L (v c)))
      MeasureTheory.volume c L :=
    djS
      (by simpa only [uIcc_of_le hc.2.le] using kVe)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHd L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHd L (v c)).continuousOn)
  have gqy : Qp (fun _ : ℝ => (0 : F)) := continuous_const
  have h00 : Qz
      (a0m R (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0))
      MeasureTheory.volume c L :=
    djS
      (by simpa only [uIcc_of_le hc.2.le] using kVe)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
  have h0z : Qz
      (a0m R (fun _ => 0) (fun _ => 0)
        (bbV L (v c)) (bmj L (v c)))
      MeasureTheory.volume c L :=
    djS
      (by simpa only [uIcc_of_le hc.2.le] using kVe)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
      (by simpa only [uIcc_of_le hc.2.le] using gqy.continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHc L (v c)).continuousOn)
      (by
        simpa only [uIcc_of_le hc.2.le] using
          (fHd L (v c)).continuousOn)
  have hleft (s : ℝ) :
      aXM R 0 c
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
        = aXM R 0 c y v y v
          + 2 * s * aXM R 0 c y v
            (bbV L (v c)) (bmj L (v c))
          + s ^ 2 * aXM R 0 c
            (bbV L (v c)) (bmj L (v c))
            (bbV L (v c)) (bmj L (v c)) :=
    glt jn7 hyy hyz txi s
  have hright (s : ℝ) :
      aXM R c L
          (s • bbV L (v c))
          (s • bmj L (v c))
          (s • bbV L (v c))
          (s • bmj L (v c))
        = s ^ 2 * aXM R c L
            (bbV L (v c)) (bmj L (v c))
            (bbV L (v c)) (bmj L (v c)) := by
    have h := glt
      (R := R) (a := c) (b := L)
      (y := fun _ => (0 : F)) (v := fun _ => (0 : F))
      (z := bbV L (v c)) (w := bmj L (v c))
      jn7 h00 h0z txj s
    simpa [aXM, a0m] using h
  let κ : ℝ := aXM R 0 c y v
    (bbV L (v c)) (bmj L (v c))
  let Q : ℝ :=
    aXM R 0 c
        (bbV L (v c)) (bmj L (v c))
        (bbV L (v c)) (bmj L (v c))
      + aXM R c L
        (bbV L (v c)) (bmj L (v c))
        (bbV L (v c)) (bmj L (v c))
  have hκ : 0 < κ := by simpa only [κ] using mD
  obtain ⟨s, hs⟩ := txe hκ (Q := Q)
  refine ⟨s, ?_⟩
  calc
    aXM R 0 c
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
          (y + s • bbV L (v c))
          (v + s • bmj L (v c))
        + aXM R c L
          (s • bbV L (v c))
          (s • bmj L (v c))
          (s • bbV L (v c))
          (s • bmj L (v c))
        = 2 * s * κ + s ^ 2 * Q := by
          rw [hleft s, hright s, hself]
          simp only [zero_add]
          dsimp only [κ, Q]
          ring
    _ < 0 := hs
theorem txk
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (adR : aWV R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : Qi R (Icc 0 1))
    (jn7 : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy0 : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) :
    ∃ s : ℝ,
      aXM R 0 c
          (y + s • crU (v c))
          (v + s • cZa (v c))
          (y + s • crU (v c))
          (v + s • cZa (v c))
        + aXM R c 1
          (s • crU (v c))
          (s • cZa (v c))
          (s • crU (v c))
          (s • cZa (v c)) < 0 := by
  simpa only [crU, cZa] using
    adR.txh hc hR jn7 hy0 hyc hne
end aWV
end Poincare.ODE.Jacobi
end
end
section
noncomputable section
open Filter
open scoped Topology
namespace PoincareMT.RiemannianMetric
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [Qh E] [Qu ℝ E]
theorem toMatrix_operator_inverse (b : Module.Basis ι ℝ E)
    {A : E →L[ℝ] E} (hA : A.IsInvertible) :
    LinearMap.toMatrix b b A.inverse.toLinearMap =
      (LinearMap.toMatrix b b A.toLinearMap)⁻¹ := by
  apply (Matrix.inv_eq_left_inv ?_).symm
  rw [← LinearMap.toMatrix_comp b b b]
  have heq : A.inverse.toLinearMap.comp A.toLinearMap = LinearMap.id := by
    ext x
    exact hA.inverse_apply_self x
  rw [heq, LinearMap.toMatrix_id]
theorem jnP (b : OrthonormalBasis ι ℝ E)
    {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t : ℝ}
    (hA : Qj A A' t) (i j : ι) :
    Qj (fun s => LinearMap.toMatrix b.toBasis b.toBasis (A s).toLinearMap i j)
      (LinearMap.toMatrix b.toBasis b.toBasis A'.toLinearMap i j) t := by
  have hv : Qj (fun s => A s (b j)) (A' (b j)) t := by
    simpa using hA.clm_apply (hasDerivAt_const t (b j))
  simpa only [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, inner_zero_left, add_zero] using!
    (hasDerivAt_const t (b i)).inner ℝ hv
theorem tvc
    [Qw E]
    (b : OrthonormalBasis ι ℝ E)
    {J V : ℝ → E →L[ℝ] E} {K : E →L[ℝ] E} {t : ℝ}
    (hJ : Qj J (V t) t)
    (hV : Qj V (-(K.comp (J t))) t)
    (hinv : ∀ᶠ s in 𝓝 t, (J s).IsInvertible) :
    let j := fun s => LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap
    let v := fun s => LinearMap.toMatrix b.toBasis b.toBasis (V s).toLinearMap
    let k := LinearMap.toMatrix b.toBasis b.toBasis K.toLinearMap
    ∀ a c, Qj (fun s => (v s * (j s)⁻¹) a c)
      ((-((v t * (j t)⁻¹) * (v t * (j t)⁻¹)) - k) a c) t := by
  dsimp only
  intro a c
  have ht := Filter.Eventually.self_of_nhds hinv
  have h := jnP b
    (txq hJ hV hinv) a c
  have heq : (fun s => (LinearMap.toMatrix b.toBasis b.toBasis (V s).toLinearMap *
      (LinearMap.toMatrix b.toBasis b.toBasis (J s).toLinearMap)⁻¹) a c) =ᶠ[𝓝 t]
      (fun s => LinearMap.toMatrix b.toBasis b.toBasis
        ((V s).comp (J s).inverse).toLinearMap a c) := by
    filter_upwards [hinv] with s hs
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
      toMatrix_operator_inverse _ hs]
  convert! h.congr_of_eventuallyEq heq using 1
  simp only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_neg,
    map_sub, map_neg, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, toMatrix_operator_inverse _ ht]
theorem tvb
    [Qw E]
    (b : OrthonormalBasis ι ℝ E)
    {J V K : ℝ → E →L[ℝ] E} {a t : ℝ}
    (hJ : ∀ s ∈ Set.Icc 0 a, Qj J (V s) s)
    (hV : ∀ s ∈ Set.Icc 0 a, Qj V (-((K s).comp (J s))) s)
    (hK : ∀ s ∈ Set.Icc 0 a, LinearMap.IsSymmetric (K s).toLinearMap)
    (hzero : J 0 = 0) (ht : t ∈ Set.Icc 0 a) (hinv : (J t).IsInvertible) :
    (LinearMap.toMatrix b.toBasis b.toBasis (V t).toLinearMap *
      (LinearMap.toMatrix b.toBasis b.toBasis (J t).toLinearMap)⁻¹).IsSymm := by
  have h := txu hJ hV hK hzero ht hinv
  have hm := (LinearMap.isHermitian_toMatrix_iff b).mpr h
  rw [Matrix.isHermitian_iff_isSymm, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis,
    toMatrix_operator_inverse _ hinv] at hm
  exact hm
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Geometry.Riemannian.Convexity
private abbrev E (n : ℕ) := Qa ℝ (Fin n)
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tog
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (E n) M] [Qd (E n) N]
    [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N]
    {f : M → N} (hf : Qr (𝓡 n) (𝓡 n) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    Qs (𝓡 n) (𝓡 n) ∞ f := by
  have hinv : ∀ x, (mfderiv (𝓡 n) (𝓡 n) f x).IsInvertible := by
    intro x
    let A : E n →L[ℝ] E n := mfderiv (𝓡 n) (𝓡 n) f x
    have hbij : Function.Bijective A :=
      ⟨hinj x, LinearMap.injective_iff_surjective.mp (hinj x)⟩
    exact ⟨ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2), rfl⟩
  intro x
  let c := chartAt (E n) x
  let C : Jb (𝓡 n) (𝓡 n) M (E n) ∞ := {
    toPartialEquiv := c.toPartialEquiv
    open_source := c.open_source
    open_target := c.open_target
    contMDiffOn_toFun := contMDiffOn_extChartAt
    contMDiffOn_invFun := by
      simpa [extChartAt_coe_symm, extChartAt_target, c] using
        contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x }
  have hC : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c x :=
    C.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (mem_chart_source _ _)
  have hg : Qg (𝓡 n) (𝓡 n) ∞ (f ∘ c.symm) c.target :=
    hf.comp_contMDiffOn C.contMDiffOn_invFun
  have hgi : ∀ y ∈ c.target,
      (mfderiv (𝓡 n) (𝓡 n) (f ∘ c.symm) y).IsInvertible := by
    intro y hy
    have hcs : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c.symm y :=
      C.symm.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ hy
    rw [mfderiv_comp y ((hf (c.symm y)).mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))]
    exact (hinv _).comp ⟨hcs.mfderivToContinuousLinearEquiv (by simp),
      hcs.mfderivToContinuousLinearEquiv_coe (by simp)⟩
  have hlocal := PoincareMT.RiemannianMetric.nZa
    c.open_target hg hgi ⟨c x, c.map_source (mem_chart_source _ _)⟩
  apply (hC.comp (𝓡 n) N hlocal).congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds (mem_chart_source _ _)] with y hy
  simp only [Function.comp_apply, c.left_inv hy]
theorem n9f
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (E n) M] [Qe (𝓡 n) ∞ M]
    {f : M → Metric.sphere (0 : E (n + 1)) 1}
    (hf : Qr (𝓡 n) (𝓡 n) ∞ f)
    (hinj : ∀ x, Function.Injective
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (fun y => (f y : E (n + 1))) x)) :
    Qs (𝓡 n) (𝓡 n) ∞ f := by
  let : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  apply tog hf
  intro x
  have hcomp := mfderiv_comp x
    ((contMDiff_coe_sphere (n := n) (m := ∞) (f x)).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))
  apply Function.Injective.of_comp (g := mfderiv (𝓡 n) (𝓡 n) f x)
    (f := mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (f x))
  change Function.Injective ((mfderiv (𝓡 n) (𝓡 (n + 1)) Subtype.val (f x)).comp
    (mfderiv (𝓡 n) (𝓡 n) f x))
  rw [← hcomp]
  exact hinj x
end Poincare.Geometry.Riemannian.Convexity
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem dx3
    {n : ℕ} (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U] :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (g : RiemannianMetric n U) (p x : U),
      g.c7 (extChartAt (𝓡 n) p).symm (x : Qa ℝ (Fin n)) =
        g.inner x := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro g p x
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := x)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have hc : extChartAt (𝓡 n) p = extChartAt (𝓡 n) x := rfl
  rw [hc]
  ext v w
  change g.inner ((extChartAt (𝓡 n) x).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x v)
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm x w) = g.inner x v w
  have hx : (extChartAt (𝓡 n) x).symm (x : Qa ℝ (Fin n)) = x :=
    (extChartAt (𝓡 n) x).left_inv (mem_extChartAt_source x)
  change mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x).symm
    (x : Qa ℝ (Fin n)) = ContinuousLinearMap.id ℝ _ at hd
  rw [hd, hx]
  rfl
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal NNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem toReal_edist_le_of_pullback_upper (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hconv : Convex ℝ U) (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    {b : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ x ∈ U, ∀ v : Qa ℝ (Fin n),
      g.c7 e x v v ≤ b * ‖v‖ ^ 2)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    (g.edist (e x) (e y)).toReal ≤ Real.sqrt b * dist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let K : ℝ≥0 := ⟨Real.sqrt b, Real.sqrt_nonneg _⟩
  have hnorm (z : Qa ℝ (Fin n)) (hz : z ∈ U) :
      ‖mfderiv (𝓡 n) (𝓡 n) e z‖ ≤ Real.sqrt b := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro v
    have hh := Real.sqrt_le_sqrt (j4 z hz v)
    rw [norm_eq_sqrt_real_inner]
    simpa only [c7, ContinuousLinearMap.bilinearComp_apply,
      Real.sqrt_mul hb, Real.sqrt_sq (norm_nonneg v)] using! hh
  have hdist := Poincare.dNp hconv
    (fun z hz ↦ (he.contMDiffAt (hU.mem_nhds hz)).of_le (by simp))
    (K := K) (fun z hz ↦ by
      rw [enorm_eq_nnnorm]
      exact_mod_cast hnorm z hz) hx hy
  have hfinite : (K : ℝ≥0∞) * EDist.edist x y ≠ ⊤ := by finiteness
  have hreal := ENNReal.toReal_mono hfinite hdist
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg] at hreal
  convert! hreal using 1
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT
variable {E : Type*} [Qh E] [Qm ℝ E]
  [FiniteDimensional ℝ E]
theorem bVW
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} (hK : Qq K)
    (hB : Qi B K) (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ B x v v := by
  have hcompact := hK.prod (isCompact_sphere (0 : E) 1)
  have hcoeff : Qi (fun z : E × E => B z.1) (K ×ˢ Metric.sphere 0 1) :=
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
theorem sXK
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {K : Set E} (hK : Qq K)
    (hB : Qi B K) (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v)
    (R : ℝ) :
    Qq {z : E × E | z.1 ∈ K ∧ B z.1 z.2 z.2 ≤ R} := by
  obtain ⟨c, hc, hbound⟩ := bVW hK hB hpos
  let r := max (R / c) 0 + 1
  have hsub : {z : E × E | z.1 ∈ K ∧ B z.1 z.2 z.2 ≤ R} ⊆
      K ×ˢ Metric.closedBall 0 r := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    have aek : ‖z.2‖ ^ 2 ≤ R / c :=
      (le_div_iff₀ hc).mpr (by nlinarith [hbound z.1 hz.1 z.2, hz.2])
    have hmax := le_max_left (R / c) 0
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [r]
    nlinarith [sq_nonneg (‖z.2‖ - 1 / 2)]
  have hcoeff : Qi (fun z : E × E => B z.1) (K ×ˢ Metric.closedBall 0 r) :=
    hB.comp continuousOn_fst (fun z hz => hz.1)
  have zQ := (hcoeff.clm_apply continuousOn_snd).clm_apply continuousOn_snd
  have heq : {z : E × E | z.1 ∈ K ∧ B z.1 z.2 z.2 ≤ R} =
      (K ×ˢ Metric.closedBall 0 r) ∩ {z | B z.1 z.2 z.2 ≤ R} := by
    ext z
    exact ⟨fun hz => ⟨hsub hz, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [heq]
  have hcompact := hK.prod (isCompact_closedBall (0 : E) r)
  exact hcompact.of_isClosed_subset
    (zQ.preimage_isClosed_of_isClosed hcompact.isClosed isClosed_Iic) inter_subset_left
end PoincareMT
namespace PoincareMT.RiemannianMetric
open scoped Manifold ContDiff
theorem sXz
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M) {K : Set (Qa ℝ (Fin n))}
    (hK : Qq K) (hsub : K ⊆ (extChartAt (𝓡 n) p).target) (R : ℝ) :
    Qq {z : Qa ℝ (Fin n) × Qa ℝ (Fin n) |
      z.1 ∈ K ∧ g.c7 (extChartAt (𝓡 n) p).symm z.1 z.2 z.2 ≤ R} := by
  apply sXK hK
    ((g.apf p).continuousOn.mono hsub)
  intro x hx v hv
  have hAv : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x v ≠ 0 := by
    intro hzero
    obtain ⟨e, he⟩ := g.aDh p (hsub hx)
    apply hv
    apply e.injective
    change (e : Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ) v = e 0
    rw [map_zero, he]
    ext w
    change g.inner ((extChartAt (𝓡 n) p).symm x)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x v)
      (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x w) = 0
    rw [hzero]
    simp +instances only [map_zero, zero_apply]
  exact g.pos _ _ hAv
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem c7r
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    {p q : Qa ℝ (Fin n) → M}
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (hq : Qf (𝓡 n) (𝓡 n) q (f x))
    (hf : Qx ℝ f x) (heq : q ∘ f =ᶠ[𝓝 x] p)
    (v w : Qa ℝ (Fin n)) :
    g.c7 q (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
      g.c7 p x v w := by
  have hd := mfderiv_comp x hq hf.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hchain : (mfderiv (𝓡 n) (𝓡 n) q (f x)).comp (fderiv ℝ f x) =
      mfderiv (𝓡 n) (𝓡 n) p x := hd.symm.trans heq.mfderiv_eq
  have hv := congrArg (fun A ↦ A v) hchain
  have hw := congrArg (fun A ↦ A w) hchain
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  change g.inner (q (f x))
      (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x v))
      (mfderiv (𝓡 n) (𝓡 n) q (f x) (fderiv ℝ f x w)) =
    g.inner (p x) (mfderiv (𝓡 n) (𝓡 n) p x v) (mfderiv (𝓡 n) (𝓡 n) p x w)
  erw [hv, hw, show q (f x) = p x from heq.self_of_nhds]
  rfl
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal NNReal Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
lemma s0m (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    {C : ℝ} (hC : 0 ≤ C)
    (j4 : ∀ v, g.c7 e x v v ≤ C * ‖v‖ ^ 2)
    (v : Qa ℝ (Fin n)) :
    g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ Real.sqrt C * ‖v‖ := by
  change Real.sqrt (g.c7 e x v v) ≤ _
  calc
    _ ≤ Real.sqrt (C * ‖v‖ ^ 2) := Real.sqrt_le_sqrt (j4 v)
    _ = Real.sqrt C * ‖v‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg v)]
set_option maxHeartbeats 600000 in
lemma s0n (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hconv : Convex ℝ U)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e U)
    {C : ℝ} (hC : 0 ≤ C)
    (j4 : ∀ z ∈ U, ∀ v, g.c7 e z v v ≤ C * ‖v‖ ^ 2)
    {x y : Qa ℝ (Fin n)} (hx : x ∈ U) (hy : y ∈ U) :
    g.edist (e x) (e y) ≤ ENNReal.ofReal (Real.sqrt C * ‖x - y‖) := by
  let q : ℝ → Qa ℝ (Fin n) := fun t => (1 - t) • x + t • y
  have hqU : ∀ t ∈ Icc (0 : ℝ) 1, q t ∈ U := by
    intro t ht
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hq : Qr (𝓘(ℝ, ℝ)) (𝓡 n) ∞ q :=
    contMDiff_iff_contDiff.mpr (by dsimp [q]; fun_prop)
  have hqd (t : ℝ) : Qj q (y - x) t := by
    simpa [q, sub_eq_add_neg, add_comm] using!
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const x).add
        ((hasDerivAt_id t).smul_const y)
  have hsmooth : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1 (e ∘ q) (Icc 0 1) :=
    (he.comp hq.contMDiffOn hqU).of_le (by simp)
  have uj : g.pathELength (e ∘ q) 0 1 ≤
      ENNReal.ofReal (Real.sqrt C * ‖x - y‖) := by
    rw [aUb]
    calc
      _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt C * ‖x - y‖) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have hchain := mfderiv_comp t
          ((he.contMDiffAt (hU.mem_nhds (hqU t ht))).mdifferentiableAt (by simp))
          (hq.mdifferentiable (by simp) t)
        have abx : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) q t 1 = y - x := by
          rw [mfderiv_eq_fderiv]
          exact (hqd t).deriv
        have hd := congrArg (fun A => A (1 : ℝ)) hchain
        change mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (e ∘ q) t 1 =
          mfderiv (𝓡 n) (𝓡 n) e (q t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) q t 1) at hd
        rw [abx] at hd
        rw [hd]
        apply ENNReal.ofReal_le_ofReal
        simpa only [norm_sub_rev, Function.comp_def] using!
          g.s0m hC (j4 (q t) (hqU t ht)) (y - x)
      _ = _ := by simp
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (riemannianEDist_le_pathELength hsmooth
    (by simp [q]) (by simp [q]) zero_le_one).trans uj
lemma nZU (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M} {p : M} {R C : ℝ} (hR : 0 < R)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (hC : 0 ≤ C)
    (j4 : ∀ z ∈ Metric.ball 0 R, ∀ v,
      g.c7 e z v v ≤ C * ‖v‖ ^ 2)
    {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 R) :
    g.edist p (e x) ≤ ENNReal.ofReal (Real.sqrt C * ‖x‖) := by
  simpa only [he0, zero_sub, norm_neg] using
    g.s0n Metric.isOpen_ball (convex_ball (0 : Qa ℝ (Fin n)) R)
      he hC j4 (Metric.mem_ball_self hR) hx
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open MeasureTheory Real Set
open scoped NNReal RealInnerProductSpace
namespace Poincare.acI.Interior.Kernel
variable {V : Type*}
  [Qh V] [Qu ℝ V] [FiniteDimensional ℝ V]
  [Ql V] [Qt V] [Nontrivial V]
def fFs (x : V) : ℝ := Real.sqrt ‖x‖ * cyP x
omit [FiniteDimensional ℝ V] [Ql V] [Qt V] [Nontrivial V] in
theorem n0F (x : V) : 0 ≤ fFs x :=
  mul_nonneg (Real.sqrt_nonneg _) (n0G x)
private theorem s2E : Integrable (fun x : V => ‖x‖ * cyP x) := by
  have h4 := (cYM (V := V) 4
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((8 : ℝ)⁻¹ * (aQ3 V)⁻¹)
  have h2 := (cYM (V := V) 2
    (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹)).const_mul
      ((3 / 4 : ℝ) * (aQ3 V)⁻¹)
  have heq : (fun x : V => ‖x‖ * cyP x) = fun x : V =>
      ((8 : ℝ)⁻¹ * (aQ3 V)⁻¹) *
          (‖x‖ ^ 4 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) +
        ((3 / 4 : ℝ) * (aQ3 V)⁻¹) *
          (‖x‖ ^ 2 * Real.exp (-(4 : ℝ)⁻¹ * ‖x‖ ^ 2)) := by
    funext x
    unfold cyP auo
    ring
  rw [heq]
  exact h4.add h2
theorem s2F : Integrable (fFs : V → ℝ) := by
  have arJ : Integrable (fun x : V => (1 + ‖x‖) * cyP x) := by
    have heq : (fun x : V => (1 + ‖x‖) * cyP x) =
        (fun x : V => cyP x + ‖x‖ * cyP x) := by
      funext x
      ring
    rw [heq]
    exact (n0H (V := V)).add (s2E (V := V))
  refine arJ.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold fFs cyP auo aQ3
    fun_prop
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (n0F x)]
  have hroot : Real.sqrt ‖x‖ ≤ 1 + ‖x‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [norm_nonneg x]⟩
  exact mul_le_mul_of_nonneg_right hroot (n0G x)
def dNu (V : Type*) [Qh V] [Qu ℝ V]
    [FiniteDimensional ℝ V] [Ql V] [Qt V] : ℝ :=
  ∫ x : V, fFs x
omit [Nontrivial V] in
theorem jkh : 0 ≤ dNu V := integral_nonneg n0F
def d4e (t : ℝ) (x : V) : ℝ :=
  ((afG t) ^ Module.finrank ℝ V)⁻¹ * t⁻¹ * (afG t)⁻¹ *
    Real.sqrt (afG t) * fFs ((afG t)⁻¹ • x)
omit [FiniteDimensional ℝ V] [Ql V] [Qt V] [Nontrivial V] in
theorem s2G {t : ℝ} (ht : 0 < t) (x : V) :
    d4e t x = Real.sqrt ‖x‖ * goA t x := by
  have hr : 0 < afG t := a1q ht
  have hx : x = afG t • ((afG t)⁻¹ • x) := by simp [hr.ne']
  have hroot : Real.sqrt ‖x‖ =
      Real.sqrt (afG t) * Real.sqrt ‖(afG t)⁻¹ • x‖ := by
    calc
      Real.sqrt ‖x‖ = Real.sqrt ‖afG t • ((afG t)⁻¹ • x)‖ :=
        congrArg (fun z : V => Real.sqrt ‖z‖) hx
      _ = Real.sqrt (afG t * ‖(afG t)⁻¹ • x‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = _ := Real.sqrt_mul hr.le _
  have aek : afG t ^ 2 = t := by
    simpa [afG] using Real.sq_sqrt ht.le
  have jg : t⁻¹ = (afG t)⁻¹ * (afG t)⁻¹ := by
    field_simp [hr.ne', ht.ne']
    nlinarith [aek]
  unfold d4e goA fFs
  rw [hroot, jg]
  ring
theorem n0I {t : ℝ} (ht : 0 < t) : Integrable (d4e t : V → ℝ) := by
  unfold d4e
  exact (s2F (V := V)).comp_smul
    (inv_ne_zero (a1q ht).ne') |>.const_mul _
private theorem s2H {t : ℝ} (ht : 0 < t) :
    t⁻¹ * (afG t)⁻¹ * Real.sqrt (afG t) = t ^ (-(5 : ℝ) / 4) := by
  calc
    _ = t ^ (-1 : ℝ) * (t ^ (1 / 2 : ℝ)) ^ (-1 : ℝ) *
        (t ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
      simp only [Real.rpow_neg_one, Real.sqrt_eq_rpow, afG]
    _ = _ := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
        ← Real.rpow_add ht, ← Real.rpow_add ht]
      norm_num
omit [Nontrivial V] in
theorem s2I {t : ℝ} (ht : 0 < t) :
    ∫ x : V, d4e t x = t ^ (-(5 : ℝ) / 4) * dNu V := by
  have hr : 0 < afG t := a1q ht
  have abK : (∫ x : V, d4e t x) =
      (t⁻¹ * (afG t)⁻¹ * Real.sqrt (afG t)) * dNu V := by
    unfold d4e dNu
    rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) fFs hr.le]
    simp only [smul_eq_mul]
    field_simp [hr.ne']
  rw [abK, s2H ht]
omit [FiniteDimensional ℝ V] [Ql V] [Qt V] [Nontrivial V] in
theorem s2J {t : ℝ} (ht : 0 < t) (u v w x : V) :
    ‖bZ9 t u v w x‖ * Real.sqrt ‖x‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * d4e t x := by
  rw [s2G ht]
  exact (mul_le_mul_of_nonneg_right (n0J ht u v w x)
    (Real.sqrt_nonneg _)).trans_eq (by ring)
theorem n0K {t : ℝ} (ht : 0 < t) (u v w : V) : Integrable (bZ9 t u v w) := by
  refine ((s2K (V := V) ht).const_mul (‖u‖ * ‖v‖ * ‖w‖)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold bZ9 fbb auo aQ3 afG
    fun_prop
  · exact Filter.Eventually.of_forall (n0J ht u v w)
omit [FiniteDimensional ℝ V] [Ql V] [Qt V] [Nontrivial V] in
theorem s2L (t : ℝ) (u v w x : V) :
    bZ9 t u v w (-x) = -bZ9 t u v w x := by
  simp only [bZ9, smul_neg, fbb, inner_neg_left, auo, norm_neg]
  ring
omit [Nontrivial V] in
theorem s2M (t : ℝ) (u v w : V) : ∫ x : V, bZ9 t u v w x = 0 := by
  have h := integral_neg_eq_self (bZ9 t u v w) (volume : Measure V)
  simp_rw [s2L, integral_neg] at h
  linarith
section Source
variable {F : Type*} [Qh F] [Qm ℝ F] [Qw F]
omit [FiniteDimensional ℝ V] [Ql V] [Qt V]
  [Nontrivial V] [Qw F] in
theorem n0L
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) {f : V → F}
    (hf : ∀ y, ‖f y‖ ≤ K * Real.sqrt ‖y‖) (u v w y : V) :
    ‖bZ9 t u v w y • f y‖ ≤
      (‖u‖ * ‖v‖ * ‖w‖ * K) * d4e t y := by
  calc
    _ = ‖bZ9 t u v w y‖ * ‖f y‖ := norm_smul _ _
    _ ≤ ‖bZ9 t u v w y‖ * (K * Real.sqrt ‖y‖) :=
      mul_le_mul_of_nonneg_left (hf y) (norm_nonneg _)
    _ = K * (‖bZ9 t u v w y‖ * Real.sqrt ‖y‖) := by ring
    _ ≤ K * (‖u‖ * ‖v‖ * ‖w‖ * d4e t y) :=
      mul_le_mul_of_nonneg_left (s2J ht u v w y) hK
    _ = _ := by ring
omit [Qw F] in
theorem s2N
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) {f : V → F}
    (hm : AEStronglyMeasurable f) (hf : ∀ y, ‖f y‖ ≤ K * Real.sqrt ‖y‖)
    (u v w : V) : Integrable (fun y => bZ9 t u v w y • f y) := by
  refine ((n0I ht).const_mul (‖u‖ * ‖v‖ * ‖w‖ * K)).mono' ?_ ?_
  · exact (n0K ht u v w).aestronglyMeasurable.smul hm
  · exact Filter.Eventually.of_forall (n0L hK ht hf u v w)
omit [Qw F] in
theorem s2O
    {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) {f : V → F}
    (hf : ∀ y, ‖f y‖ ≤ K * Real.sqrt ‖y‖) (u v w : V) :
    ‖∫ y, bZ9 t u v w y • f y‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * K * t ^ (-(5 : ℝ) / 4) * dNu V := by
  calc
    _ ≤ ∫ y, (‖u‖ * ‖v‖ * ‖w‖ * K) * d4e t y :=
      norm_integral_le_of_norm_le ((n0I ht).const_mul _)
        (Filter.Eventually.of_forall (n0L hK ht hf u v w))
    _ = _ := by rw [integral_const_mul, s2I ht]; ring
omit [Qu ℝ V] [FiniteDimensional ℝ V] [Ql V]
  [Qt V] [Nontrivial V] [Qm ℝ F] [Qw F] in
private theorem n0M {K : ℝ≥0} {f : V → F}
    (hf : HolderWith K (1 / 2) f) (x y : V) :
    ‖f (x - y) - f x‖ ≤ (K : ℝ) * Real.sqrt ‖y‖ := by
  have hxy : dist (x - y) x = ‖y‖ := by
    rw [dist_eq_norm]
    have heq : (x - y) - x = -y := by abel
    rw [heq, norm_neg]
  have h := hf.dist_le (x - y) x
  rw [dist_eq_norm, hxy] at h
  simpa only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    Real.sqrt_eq_rpow] using h
def kPu (t : ℝ) (u v w : V) (f : V → F) (x : V) : F :=
  ∫ y, bZ9 t u v w y • (f (x - y) - f x)
def jkg (t : ℝ) (u v w : V) (f : V → F) (x : V) : F :=
  ∫ y, bZ9 t u v w y • f (x - y)
omit [Qw F] in
theorem s2P {K : ℝ≥0} {t : ℝ} (ht : 0 < t)
    {f : V → F} (hf : HolderWith K (1 / 2) f) (u v w x : V) :
    Integrable (fun y => bZ9 t u v w y • (f (x - y) - f x)) := by
  have hfcont := hf.continuous (by norm_num : (0 : ℝ≥0) < 1 / 2)
  exact s2N K.coe_nonneg ht
    ((hfcont.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable
    (n0M hf x) u v w
theorem s2A {K : ℝ≥0} {t : ℝ} (ht : 0 < t)
    {f : V → F} (hf : HolderWith K (1 / 2) f) (u v w x : V) :
    jkg t u v w f x = kPu t u v w f x := by
  have hc := s2P ht hf u v w x
  have hk := (n0K ht u v w).smul_const (f x)
  unfold jkg kPu
  calc
    _ = ∫ y, bZ9 t u v w y • (f (x - y) - f x) + bZ9 t u v w y • f x := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [smul_sub, sub_add_cancel]
    _ = (∫ y, bZ9 t u v w y • (f (x - y) - f x)) +
        ∫ y, bZ9 t u v w y • f x := integral_add hc hk
    _ = _ := by
      rw [integral_smul_const, s2M, zero_smul, add_zero]
omit [Qw F] in
theorem s2B {K : ℝ≥0} {t : ℝ} (ht : 0 < t)
    {f : V → F} (hf : HolderWith K (1 / 2) f) (u v w x : V) :
    ‖kPu t u v w f x‖ ≤
      ‖u‖ * ‖v‖ * ‖w‖ * (K : ℝ) * t ^ (-(5 : ℝ) / 4) * dNu V :=
  s2O K.coe_nonneg ht
    (n0M hf x) u v w
end Source
end Poincare.acI.Interior.Kernel
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem gn8
    (g : RiemannianMetric n M) (p : M)
    {q : ℝ → Qa ℝ (Fin n)} {v : Qa ℝ (Fin n)} {t : ℝ}
    (hq : Qj q v t) (ht : q t ∈ (extChartAt (𝓡 n) p).target) :
    g.cV ((extChartAt (𝓡 n) p).symm (q t))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s => (extChartAt (𝓡 n) p).symm (q s)) t 1) =
      Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm (q t) v v) := by
  have hc := ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds ht)).mdifferentiableAt (by simp)
  have hqm : Qf (𝓘(ℝ, ℝ)) (𝓡 n) q t :=
    mdifferentiableAt_iff_differentiableAt.mpr hq.differentiableAt
  have hchain := mfderiv_comp t hc hqm
  have abx : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n)
      (fun s => (extChartAt (𝓡 n) p).symm (q s)) t 1 =
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (q t) v := by
    have h := congrArg (fun L => L 1) hchain
    change _ = mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (q t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) q t 1) at h
    have hq1 : mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) q t 1 = v := by
      rw [mfderiv_eq_fderiv]
      exact hq.deriv
    rw [hq1] at h
    convert! h using 1
  rw [abx]
  rfl
theorem sXL
    (g : RiemannianMetric n M) (p : M)
    {q w : ℝ → Qa ℝ (Fin n)} {a b R : ℝ}
    (hU : ∀ t ∈ Icc a b, q t ∈ (extChartAt (𝓡 n) p).target)
    (hq : ∀ t ∈ Icc a b, Qj q (w t) t)
    (zQ : ∀ t ∈ Icc a b,
      g.c7 (extChartAt (𝓡 n) p).symm (q t) (w t) (w t) = R) :
    g.pathELength (fun t => (extChartAt (𝓡 n) p).symm (q t)) a b =
      ENNReal.ofReal (Real.sqrt R) * ENNReal.ofReal (b - a) := by
  rw [aUb]
  have hfn : (fun t => ENNReal.ofReal
      (g.cV ((extChartAt (𝓡 n) p).symm (q t))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) (fun s => (extChartAt (𝓡 n) p).symm (q s)) t 1))) =ᵐ[
      volume.restrict (Icc a b)] fun _ => ENNReal.ofReal (Real.sqrt R) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [g.gn8 p (hq t ht) (hU t ht), zQ t ht]
  rw [lintegral_congr_ae hfn, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
theorem sXy
    (g : RiemannianMetric n M) (p : M)
    {q w : ℝ → Qa ℝ (Fin n)} {a b R : ℝ} (hab : a ≤ b)
    (hU : ∀ t ∈ Icc a b, q t ∈ (extChartAt (𝓡 n) p).target)
    (hC : Qk ℝ 1 q (Icc a b))
    (hq : ∀ t ∈ Icc a b, Qj q (w t) t)
    (zQ : ∀ t ∈ Icc a b,
      g.c7 (extChartAt (𝓡 n) p).symm (q t) (w t) (w t) = R) :
    g.edist ((extChartAt (𝓡 n) p).symm (q a)) ((extChartAt (𝓡 n) p).symm (q b)) ≤
      ENNReal.ofReal (Real.sqrt R) * ENNReal.ofReal (b - a) := by
  have hγ : Qg (𝓘(ℝ, ℝ)) (𝓡 n) 1
      (fun t => (extChartAt (𝓡 n) p).symm (q t)) (Icc a b) := by
    exact (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := 1) p).comp
      (contMDiffOn_iff_contDiffOn.mpr hC) hU
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab).trans_eq
    (g.sXL p hU hq zQ)
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem eJe (g : RiemannianMetric n M) (p : M)
    (v w : Qa ℝ (Fin n)) :
    g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) v w = g.inner p v w := by
  unfold c7
  simp only [ContinuousLinearMap.bilinearComp_apply]
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := p)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  rw [hd]
  change g.inner ((extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p)) v w =
    g.inner p v w
  rw [extChartAt_to_inv]
open scoped Bundle in
theorem eJf (g : RiemannianMetric n M) (p : M) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ (Qb (𝓡 n) p) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  let b := (g.orthonormalBasis p).reindex (finCongr hdim)
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n) :=
    (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
      b.repr.symm.toLinearEquiv).toContinuousLinearEquiv
  refine ⟨L, fun v w => ?_⟩
  rw [g.eJe]
  change inner ℝ (b.repr.symm v) (b.repr.symm w) = inner ℝ v w
  exact b.repr.symm.inner_map_map v w
theorem bZM
    (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M}
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    (he : Qv (𝓡 n) (𝓡 n) ∞ e 0) (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w) :
    ∀ v w, g.c7 e 0 v w = inner ℝ v w := by
  have lC : Qf (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0) := by
    rw [he0]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hd := mfderiv_comp 0 lC (he.mdifferentiableAt (by simp))
  simp only [TangentSpace, mfderiv_eq_fderiv, Function.comp_def] at hd
  rw [hed.fderiv] at hd
  have hc : mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (e 0) =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    simp only [TangentSpace]
    rw [he0]
    exact mfderiv_extChartAt_self (I := 𝓡 n) (x := p)
  rw [hc, ContinuousLinearMap.id_comp] at hd
  intro v w
  unfold c7
  simp only [ContinuousLinearMap.bilinearComp_apply]
  rw [← hd]
  change g.inner (e 0) (L v) (L w) = inner ℝ v w
  rw [he0, ← g.eJe]
  exact hL v w
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {E : Type*} [Qh E] [Qm ℝ E]
noncomputable def aiY (g : RiemannianMetric n M)
    (f : E → M) (x : E) : E →L[ℝ] E →L[ℝ] ℝ := by
  let : Qh (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let : Qm ℝ (Qb (𝓡 n) (f x)) := by
    unfold TangentSpace
    infer_instance
  let A : E →L[ℝ] Qb (𝓡 n) (f x) := mfderiv 𝓘(ℝ, E) (𝓡 n) f x
  exact ContinuousLinearMap.bilinearComp
    (E := Qb (𝓡 n) (f x)) (F := Qb (𝓡 n) (f x)) (G := ℝ)
    (E' := E) (F' := E) (g.inner (f x)) A A
theorem cGz (g : RiemannianMetric n M)
    (f : E → M) (x v w : E) :
    g.aiY f x v w =
      g.inner (f x) (mfderiv 𝓘(ℝ, E) (𝓡 n) f x v)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) f x w) := rfl
theorem gn3 (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) :
    g.aiY f = g.c7 f := rfl
theorem jjq (g : RiemannianMetric n M)
    {f h : E → M} {x : E} (heq : f =ᶠ[𝓝 x] h) :
    g.aiY f x = g.aiY h x := by
  ext v w
  simp only [cGz]
  erw [heq.mfderiv_eq, heq.self_of_nhds]
theorem b4O [FiniteDimensional ℝ E]
    (g : RiemannianMetric n M) {f : E → M} {x : E}
    (hf : Qv 𝓘(ℝ, E) (𝓡 n) ∞ f x) :
    Qo ℝ ∞ (g.aiY f) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply e8z
  intro v
  apply e8z
  intro w
  have hg := (g.contMDiff (f x)).comp x hf
  have h := hg.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (ceO hf v)
    (ceO hf w)
  have hh := (Bundle.contMDiffAt_totalSpace.mp h).2
  simpa [cGz] using hh
theorem d37
    (g : RiemannianMetric n M) {p q : E → M} {f : E → E} {x : E}
    (hq : Qf 𝓘(ℝ, E) (𝓡 n) q (f x))
    (hf : Qx ℝ f x) (heq : q ∘ f =ᶠ[𝓝 x] p) :
    (g.aiY q (f x)).bilinearComp
      (fderiv ℝ f x) (fderiv ℝ f x) = g.aiY p x := by
  have hd := mfderiv_comp x hq hf.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hd
  have hchain : (mfderiv 𝓘(ℝ, E) (𝓡 n) q (f x)).comp (fderiv ℝ f x) =
      mfderiv 𝓘(ℝ, E) (𝓡 n) p x := hd.symm.trans heq.mfderiv_eq
  ext v w
  have hv := congrArg (fun A => A v) hchain
  have hw := congrArg (fun A => A w) hchain
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  change g.inner (q (f x))
    (mfderiv 𝓘(ℝ, E) (𝓡 n) q (f x) (fderiv ℝ f x v))
    (mfderiv 𝓘(ℝ, E) (𝓡 n) q (f x) (fderiv ℝ f x w)) =
      g.inner (p x) (mfderiv 𝓘(ℝ, E) (𝓡 n) p x v) (mfderiv 𝓘(ℝ, E) (𝓡 n) p x w)
  erw [hv, hw, show q (f x) = p x from heq.self_of_nhds]
  rfl
end PoincareMT.RiemannianMetric
end
section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem hG6
    (g : RiemannianMetric n M) {η : ℝ → M} {d : ℝ≥0∞} (hd : d ≠ ⊤)
    (hη : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * d) :
    Qi η (Icc (0 : ℝ) 1) := by
  let : Ji M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply LipschitzOnWith.continuousOn (K := d.toNNReal)
  intro s hs t ht
  change g.edist (η s) (η t) ≤ _
  rw [hη s hs t ht, ENNReal.coe_toNNReal hd, edist_dist, Real.dist_eq, mul_comm]
theorem tpq
    (g : RiemannianMetric n M) {η : ℝ → M} {p q : M}
    (h0 : η 0 = p) (h1 : η 1 = q)
    (hd0 : 0 < g.edist p q) (hd : g.edist p q ≠ ⊤)
    (hη : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist p q)
    {U : Set M} (hU : U ∈ 𝓝 p) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ U, 0 < g.edist p z ∧ g.edist p z < ENNReal.ofReal r ∧
      g.edist p q = g.edist p z + g.edist z q := by
  let : Ji M := ChartedSpace.locallyCompactSpace
    (Qa ℝ (Fin n)) M
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : Je M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hc := g.hG6 hd hη 0 (by simp)
  have iJ : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0,
      η t ∈ U ∧ g.edist p (η t) < ENNReal.ofReal r := by
    have hnb : U ∩ Metric.eball p (ENNReal.ofReal r) ∈ 𝓝 (η 0) := by
      rw [h0]
      exact inter_mem hU (Metric.eball_mem_nhds p (ENNReal.ofReal_pos.mpr hr))
    have bpW : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0,
        η t ∈ U ∩ Metric.eball p (ENNReal.ofReal r) := hc hnb
    filter_upwards [bpW] with t ht
    exact ⟨ht.1, by change EDist.edist p (η t) < _; rw [edist_comm]; exact ht.2⟩
  have hfilter : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) 1] 0 := by
    rw [nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 1)]
    exact nhdsWithin_mono 0 Ioi_subset_Ici_self
  have tpr : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, dyQ, htpos, ht1⟩ :=
    ((iJ.filter_mono hfilter).and (hpos.and tpr)).exists
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨htpos.le, ht1.le⟩
  have hpt : g.edist p (η t) = ENNReal.ofReal t * g.edist p q := by
    simpa only [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] using
      hη 0 (by simp) t ht
  have htq : g.edist (η t) q = ENNReal.ofReal (1 - t) * g.edist p q := by
    simpa only [h1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
      hη t ht 1 (by simp)
  refine ⟨η t, dyQ.1, ?_, dyQ.2, ?_⟩
  · rw [hpt]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr htpos)) (ne_of_gt hd0)
  · rw [hpt, htq, ← add_mul, ← ENNReal.ofReal_add ht.1 (sub_nonneg.mpr ht.2)]
    simp
theorem toR
    (g : RiemannianMetric n M) (p q : M) {R : ℝ} (hR : 0 < R)
    (hcompact : Qq (closure (g.ball p R)))
    (hq : q ∈ g.ball p R) (hd : 0 < g.edist p q)
    {U : Set M} (hU : U ∈ 𝓝 p) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ U, 0 < g.edist p z ∧ g.edist p z < ENNReal.ofReal r ∧
      g.edist p q = g.edist p z + g.edist z q := by
  obtain ⟨η, h0, h1, _, hη⟩ :=
    g.hF3 p q hR hcompact hq
  exact g.tpq h0 h1 hd
    (ne_top_of_lt (hq.trans_le le_top)) hη hU hr
omit [T2Space M] in
theorem tpb
    (g : RiemannianMetric n M) (p x q : M) {R : ℝ}
    (hcompact : Qq (closure (g.ball p R))) (hq : q ∈ g.ball p R)
    (hadd : g.edist p x + g.edist x q = g.edist p q) :
    ∃ r : ℝ, 0 < r ∧ Qq (closure (g.ball x r)) ∧ q ∈ g.ball x r := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hfinite : g.edist p q ≠ ⊤ := ne_top_of_lt (hq.trans_le le_top)
  have d4L : g.edist p x ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (hadd ▸ le_add_right le_rfl)
  have n9A : g.edist x q ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (hadd ▸ le_add_left le_rfl)
  have hreal : (g.edist p x).toReal + (g.edist x q).toReal =
      (g.edist p q).toReal := by
    rw [← ENNReal.toReal_add d4L n9A, hadd]
  have hG7 : (g.edist p q).toReal < R := ENNReal.toReal_lt_of_lt_ofReal hq
  let r := R - (g.edist p x).toReal
  have hr : 0 < r := by
    dsimp [r]
    linarith [ENNReal.toReal_nonneg (a := g.edist x q)]
  have hsum : g.edist p x + ENNReal.ofReal r = ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal d4L,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hr.le]
    congr 1
    dsimp [r]
    ring
  refine ⟨r, hr, ?_, ?_⟩
  · apply hcompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy
    exact (Manifold.riemannianEDist_triangle (I := 𝓡 n) (x := p) (y := x) (z := y)).trans_lt
      ((ENNReal.add_lt_add_left d4L hy).trans_eq hsum)
  · change g.edist x q < ENNReal.ofReal r
    rw [← ENNReal.ofReal_toReal n9A]
    apply (ENNReal.ofReal_lt_ofReal_iff hr).mpr
    dsimp [r]
    linarith
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
lemma fGy {F : M → ℝ → ℝ}
    (hF : Qg ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ ↦ F p.1 p.2) (Set.univ ×ˢ Set.Ioi 0))
    {t : ℝ} (ht : 0 < t) : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x ↦ F x t) := by
  exact contMDiffOn_univ.mp (hF.comp
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun x _ ↦ ⟨Set.mem_univ x, ht⟩))
omit [Qe (𝓡 n) ∞ M] in
lemma n9L {f : M → ℝ}
    (hf : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f) (c : ℝ) (x : M) :
    mvfderiv (𝓡 n) (fun y ↦ f y + c) x = mvfderiv (𝓡 n) f x := by
  simpa only [mvfderiv_const, add_zero] using
    mvfderiv_fun_add (hf x) (mdifferentiableAt_const (c := c))
lemma aO.n7r {g : RiemannianMetric n M}
    (D : aO g) {f : M → ℝ}
    (hf : MDifferentiable (𝓡 n) 𝓘(ℝ, ℝ) f) (c : ℝ) (x : M)
    (v w : Qb (𝓡 n) x) :
    D.k8 (fun y ↦ f y + c) x v w = D.k8 f x v w := by
  simp only [aO.k8, aO.axg,
    n9L hf]
lemma aO.ton
    {g : RiemannianMetric n M} (D : aO g)
    {f : M → ℝ} {C : ℝ}
    (h : ∀ x (v w : Qb (𝓡 n) x),
      |D.k8 f x v w| ≤ C * g.cV x v * g.cV x w)
    (x : M) (v : Qb (𝓡 n) x) :
    D.k8 f x v v ≤ C * g.inner x v v := by
  have hv : 0 ≤ g.inner x v v := by
    by_cases h : v = 0
    · simp [h]
    · exact le_of_lt (g.pos x v h)
  have hnorm : g.cV x v * g.cV x v = g.inner x v v := by
    exact Real.mul_self_sqrt hv
  simpa only [mul_assoc, hnorm] using (le_abs_self (D.k8 f x v v)).trans (h x v v)
lemma n7t [PreconnectedSpace M] [NoncompactSpace M] :
    0 < n := by
  by_contra hn
  have hn : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  let : Subsingleton M := Poincare.g5N M
  exact noncompact_univ M isCompact_univ
end PoincareMT
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
structure dOa (g : RiemannianMetric n M)
    (D : aO g) (O : M) where
  toFun : M → ℝ
  smooth : Qr (𝓡 n) (𝓘(ℝ, ℝ)) ∞ toFun
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  fGT : ∀ x, ENNReal.toReal (g.edist O x) + 1 ≤ toFun x
  hG8 : ∀ x, toFun x ≤ bound * (ENNReal.toReal (g.edist O x) + 1)
  aND : ∀ x v,
    |mvfderiv (𝓡 n) toFun x v| ≤ bound * g.cV x v
  k8_bound : ∀ x v,
    D.k8 toFun x v v ≤ bound * g.inner x v v
lemma tom (g : RiemannianMetric n M) (O : M)
    {u f : M → ℝ} {ε A : ℝ}
    (hu : ∀ x, |u x - (g.edist O x).toReal| ≤ ε)
    (hf : ∀ x, |f x - u x| ≤ A) (x : M) :
    |f x - (g.edist O x).toReal| ≤ A + ε :=
  (abs_sub_le (f x) (u x) (g.edist O x).toReal).trans (add_le_add (hf x) (hu x))
noncomputable def dOa.toj
    (g : RiemannianMetric n M) (D : aO g) (O : M)
    {f : M → ℝ} (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {A G H : ℝ} (hA : 0 ≤ A)
    (hvalue : ∀ x, |f x - (g.edist O x).toReal| ≤ A)
    (awQ : ∀ x v, |mvfderiv (𝓡 n) f x v| ≤ G * g.cV x v)
    (dxe : ∀ x v, D.k8 f x v v ≤ H * g.inner x v v) :
    dOa g D O where
  toFun x := f x + (A + 1)
  smooth := hf.add contMDiff_const
  bound := max (2 * A + 1) (max G H)
  bound_nonneg := le_trans (by linarith) (le_max_left _ _)
  fGT x := by
    have h := (abs_le.mp (hvalue x)).1
    linarith
  hG8 x := by
    have h := (abs_le.mp (hvalue x)).2
    have hd := ENNReal.toReal_nonneg (a := g.edist O x)
    calc
      f x + (A + 1) ≤ (g.edist O x).toReal + (2 * A + 1) := by linarith
      _ ≤ (2 * A + 1) * ((g.edist O x).toReal + 1) := by nlinarith
      _ ≤ max (2 * A + 1) (max G H) * ((g.edist O x).toReal + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  aND x v := by
    rw [n9L (hf.mdifferentiable (by simp))]
    exact (awQ x v).trans (mul_le_mul_of_nonneg_right
      ((le_max_left G H).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
  k8_bound x v := by
    rw [D.n7r (hf.mdifferentiable (by simp))]
    have hv : 0 ≤ g.inner x v v := by
      by_cases h : v = 0
      · simp [h]
      · exact le_of_lt (g.pos x v h)
    exact (dxe x v).trans (mul_le_mul_of_nonneg_right
      ((le_max_right G H).trans (le_max_right _ _)) hv)
end PoincareMT.RiemannianMetric
end
section
open MeasureTheory Filter Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type u} [Qc M]
  [Ql M] [Qt M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem n77 (g : RiemannianMetric n M)
    {F : ℕ → M → ℝ} {U : M → ℝ} {C : ℝ}
    (hF : ∀ j, Integrable (F j) g.e6)
    (hpos : ∀ j x, 0 ≤ F j x) (hmono : ∀ x, Monotone (fun j => F j x))
    (hlim : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (U x)))
    (hbound : ∀ j, ∫ x, F j x ∂g.e6 ≤ C) :
    Integrable U g.e6 ∧ (∫ x, U x ∂g.e6) ≤ C := by
  have dlc (x : M) : 0 ≤ U x := ge_of_tendsto' (hlim x) (fun j => hpos j x)
  have hUm : AEStronglyMeasurable U g.e6 :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hF j).aestronglyMeasurable)
      (ae_of_all _ hlim)
  have hl := lintegral_tendsto_of_tendsto_of_monotone
    (μ := g.e6) (fun j => (hF j).aemeasurable.ennreal_ofReal)
    (ae_of_all _ (fun x j k hjk => ENNReal.ofReal_le_ofReal (hmono x hjk)))
    (ae_of_all _ (fun x => (ENNReal.continuous_ofReal.tendsto _).comp (hlim x)))
  have hb : (∫⁻ x, ENNReal.ofReal (U x) ∂g.e6) ≤ ENNReal.ofReal C := by
    apply le_of_tendsto' hl
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (hF j) (ae_of_all _ (hpos j))]
    exact ENNReal.ofReal_le_ofReal (hbound j)
  have hUi : Integrable U g.e6 :=
    ⟨hUm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ dlc)).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hUi, ?_⟩
  have hC : 0 ≤ C := (integral_nonneg (hpos 0)).trans (hbound 0)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ dlc) hUm]
  simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
theorem n78 (g : RiemannianMetric n M)
    {F : ℕ → M → ℝ} {C : ℝ}
    (hF : ∀ j, Integrable (F j) g.e6)
    (hpos : ∀ j x, 0 ≤ F j x) (hmono : ∀ x, Monotone (fun j => F j x))
    (hbdd : ∀ x, BddAbove (range (fun j => F j x)))
    (hbound : ∀ j, ∫ x, F j x ∂g.e6 ≤ C) :
    Integrable (fun x => ⨆ j, F j x) g.e6 ∧
      (∫ x, ⨆ j, F j x ∂g.e6) ≤ C := by
  apply g.n77 hF hpos hmono ?_ hbound
  intro x
  exact tendsto_atTop_ciSup (hmono x) (hbdd x)
end PoincareMT.RiemannianMetric
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma s54
    (D : aO g) (f : M → ℝ)
    {X Y : (x : M) → Qb (𝓡 n) x} {x : M}
    (htors : D.connection Y x (X x) - D.connection X x (Y x) =
      VectorField.mlieBracket (𝓡 n) X Y x)
    (hcomm :
      mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (Y y)) x (X x) -
          mvfderiv (𝓡 n) (fun y ↦ mvfderiv (𝓡 n) f y (X y)) x (Y x) =
        mvfderiv (𝓡 n) f x (VectorField.mlieBracket (𝓡 n) X Y x)) :
    D.axg f X Y x = D.axg f Y X x := by
  unfold axg
  have hdf := congrArg (fun v ↦ mvfderiv (𝓡 n) f x v) htors
  have hdf' :
      mvfderiv (𝓡 n) f x (D.connection Y x (X x)) -
          mvfderiv (𝓡 n) f x (D.connection X x (Y x)) =
        mvfderiv (𝓡 n) f x (VectorField.mlieBracket (𝓡 n) X Y x) := by
    simpa only [map_sub] using hdf
  linarith
lemma dL0
    (D : aO g) {f : M → ℝ}
    (hf : Qr (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (u v : Qb (𝓡 n) x) :
    D.k8 f x u v = D.k8 f x v u := by
  let X := FiberBundle.extend (Qa ℝ (Fin n)) u
  let Y := FiberBundle.extend (Qa ℝ (Fin n)) v
  have htors := (CovariantDerivative.torsion_eq_zero_iff D.connection).mp D.aTg
    (FiberBundle.mdifferentiableAt_extend (𝓡 n)
      (Qa ℝ (Fin n)) u)
    (FiberBundle.mdifferentiableAt_extend (𝓡 n)
      (Qa ℝ (Fin n)) v)
  have hcomm := Poincare.Manifold.VectorField.sqc
    X Y hf x
      (FiberBundle.mdifferentiableAt_extend (𝓡 n)
        (Qa ℝ (Fin n)) u)
      (FiberBundle.mdifferentiableAt_extend (𝓡 n)
        (Qa ℝ (Fin n)) v)
  have h := s54 D f (X := X) (Y := Y) (x := x)
    (by simpa [X, Y] using htors) (by simpa [X, Y] using hcomm.symm)
  simpa [k8, X, Y] using h
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem n2o (g : RiemannianMetric n M)
    (Y Z : (x : M) → Qb (𝓡 n) x) (x : M)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) :
    Qf (𝓡 n) 𝓘(ℝ) (fun p ↦ g.inner p (Y p) (Z p)) x := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact hY.inner_bundle hZ
theorem n2p (g : RiemannianMetric n M) (Q : ℝ)
    (Y Z : (x : M) → Qb (𝓡 n) x) (x : M)
    (hY : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Y) x)
    (hZ : Qf (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% Z) x) (v : Qb (𝓡 n) x) :
    mvfderiv (𝓡 n) (fun p ↦ Q * g.inner p (Y p) (Z p)) x v =
      Q * mvfderiv (𝓡 n) (fun p ↦ g.inner p (Y p) (Z p)) x v := by
  rw [mvfderiv_fun_mul mdifferentiableAt_const (n2o g Y Z x hY hZ)]
  simp only [mvfderiv_const, smul_zero, add_zero, smul_apply, smul_eq_mul]
theorem s6A (D : aO g)
    (h : RiemannianMetric n M) (Q : ℝ)
    (jg : ∀ x (u v : Qb (𝓡 n) x),
      h.inner x u v = Q * g.inner x u v) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨h.toRiemannianMetric⟩
    D.connection.IsMetricCompatible := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨h.toRiemannianMetric⟩
  apply (CovariantDerivative.isMetricCompatible_iff D.connection).2
  intro x X Y Z _hX hY hZ
  change mvfderiv (𝓡 n) (fun p ↦ h.inner p (Y p) (Z p)) x (X x) =
    h.inner x (D.connection Y x (X x)) (Z x) +
      h.inner x (Y x) (D.connection Z x (X x))
  simp_rw [jg]
  rw [n2p g Q Y Z x hY hZ, D.cYa X Y Z hY hZ]
  ring
noncomputable def aol (D : aO g) (Q : ℝ) (hQ : 0 < Q) :
    aO (ado g Q hQ) where
  connection := D.connection
  smooth := D.smooth
  aTg := D.aTg
  a7t := s6A D _ Q (fun _ _ _ ↦ rfl)
theorem n2q (D : aO g) (Q : ℝ) (hQ : 0 < Q) :
    (aol D Q hQ).connection = D.connection := rfl
end PoincareMT.Homothety
end
section
open MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.Homothety
variable {n : ℕ} {M : Type*} {N : Type*}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
theorem aUb (g : RiemannianMetric n M)
    (γ : ℝ → M) (a b : ℝ) :
    g.pathELength γ a b =
      ∫⁻ t in Set.Ioo a b,
        ENNReal.ofReal (g.cV (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change Manifold.pathELength (𝓡 n) γ a b = _
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl
theorem dkN (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (γ : ℝ → M) (a b : ℝ)
    (hγ : Qg 𝓘(ℝ) (𝓡 n) 1 γ (Set.Icc a b)) :
    h.pathELength (f ∘ γ) a b = ENNReal.ofReal (Real.sqrt Q) * g.pathELength γ a b := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only
  have hγt : Qf 𝓘(ℝ) (𝓡 n) γ t :=
    ((hγ.mdifferentiableOn one_ne_zero) t ⟨ht.1.le, ht.2.le⟩).mdifferentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  rw [mfderiv_comp t (f.mdifferentiable (by simp) (γ t)) hγt]
  change ENNReal.ofReal (h.cV (f (γ t))
    (mfderiv (𝓡 n) (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ) (𝓡 n) γ t 1))) = _
  rw [hm5 g h f Q hQ hf, ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
theorem dNB (g : RiemannianMetric n M) {x y : M} {γ : ℝ → M}
    {a b : ℝ} (hγ : Qg 𝓘(ℝ) (𝓡 n) 1 γ (Set.Icc a b))
    (ha : γ a = x) (hb : γ b = y) (hab : a ≤ b) :
    g.edist x y ≤ g.pathELength γ a b := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.riemannianEDist_le_pathELength hγ ha hb hab
theorem eJL (g : RiemannianMetric n M) {x y : M} {r : ℝ≥0∞}
    (hr : g.edist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧
      Qg 𝓘(ℝ) (𝓡 n) 1 γ (Set.Icc 0 1) ∧ g.pathELength γ 0 1 < r := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  exact Manifold.exists_lt_of_riemannianEDist_lt hr
theorem b0d (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x y : M) :
    h.edist (f x) (f y) = ENNReal.ofReal (Real.sqrt Q) * g.edist x y := by
  let c := ENNReal.ofReal (Real.sqrt Q)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  have hct : c ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  change h.edist (f x) (f y) = c * g.edist x y
  apply le_antisymm
  · apply (ENNReal.inv_mul_le_iff hc0 hct).1
    apply le_of_forall_gt
    intro r hr
    rcases eJL g hr with ⟨γ, hγ0, hγ1, hγ, s6i⟩
    have hbound : h.edist (f x) (f y) ≤ c * g.pathELength γ 0 1 := by
      rw [← dkN g h f Q hQ hf γ 0 1 hγ]
      exact dNB h
        ((f.contMDiff.of_le (by simp)).comp_contMDiffOn hγ)
        (by simp [Function.comp_apply, hγ0]) (by simp [Function.comp_apply, hγ1])
        zero_le_one
    calc
      c⁻¹ * h.edist (f x) (f y) ≤ c⁻¹ * (c * g.pathELength γ 0 1) :=
        mul_le_mul_right hbound _
      _ = g.pathELength γ 0 1 := ENNReal.inv_mul_cancel_left hc0 hct
      _ < r := s6i
  · apply le_of_forall_gt
    intro r hr
    rcases eJL h hr with ⟨η, hη0, hη1, hη, s6j⟩
    have hη' : Qg 𝓘(ℝ) (𝓡 n) 1 (f.symm ∘ η) (Set.Icc 0 1) :=
      (f.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hη
    have heq : f ∘ (f.symm ∘ η) = η := by
      ext t
      exact f.apply_symm_apply (η t)
    have hlen := dkN g h f Q hQ hf (f.symm ∘ η) 0 1 hη'
    rw [heq] at hlen
    calc
      c * g.edist x y ≤ c * g.pathELength (f.symm ∘ η) 0 1 :=
        mul_le_mul_right (dNB g hη'
          (by simp [Function.comp_apply, hη0]) (by simp [Function.comp_apply, hη1])
          zero_le_one) c
      _ = h.pathELength η 0 1 := hlen.symm
      _ < r := s6j
theorem homothety_ball_image (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : Diffeomorph (𝓡 n) (𝓡 n) M N ∞) (Q : ℝ) (hQ : 0 < Q)
    (hf : ame g h f Q) (x : M) (r : ℝ) :
    f '' g.ball x r = h.ball (f x) (Real.sqrt Q * r) := by
  have hc0 : ENNReal.ofReal (Real.sqrt Q) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hQ)).ne'
  have hball (y : M) : y ∈ g.ball x r ↔ f y ∈ h.ball (f x) (Real.sqrt Q * r) := by
    change g.edist x y < ENNReal.ofReal r ↔
      h.edist (f x) (f y) < ENNReal.ofReal (Real.sqrt Q * r)
    rw [b0d g h f Q hQ hf, ENNReal.ofReal_mul (Real.sqrt_nonneg Q)]
    exact (ENNReal.mul_right_strictMono hc0 ENNReal.ofReal_ne_top).lt_iff_lt.symm
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hball z).1 hz
  · intro hy
    refine ⟨f.symm y, (hball (f.symm y)).2 ?_, f.apply_symm_apply y⟩
    simpa only [f.apply_symm_apply] using hy
end PoincareMT.Homothety
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sFS (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) :
    BddBelow (Set.range (fun D : aok g γ => D.area)) := by
  refine ⟨0, ?_⟩
  rintro a ⟨D, rfl⟩
  exact D.bKV
theorem sFT (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (D : aok g γ) :
    fDC g γ := {
  nonempty := ⟨D⟩
  sFU := ⟨D, D.area, le_rfl⟩
  bounded_below := sFS g γ }
theorem jgt (g : RiemannianMetric 3 M)
    (γ : yW (M := M)) (D : aok g γ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ E : aok g γ, E.area < als g γ + epsilon := by
  obtain ⟨a, ⟨E, rfl⟩, hE⟩ := exists_lt_of_csInf_lt
    (show (Set.range (fun E : aok g γ => E.area)).Nonempty
      from ⟨D.area, D, rfl⟩)
    (show als g γ < als g γ + epsilon from lt_add_of_pos_right _ hepsilon)
  exact ⟨E, hE⟩
end PoincareMT
end
section
open Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.LoopSpace
variable {M : Type u} [Qc M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sGX (g : RiemannianMetric 3 M)
    (F : aW → M) (z : aW) : 0 ≤ bxx g F z :=
  Real.sqrt_nonneg _
theorem jgy {F : aW → M}
    (hF : Qr (𝓡 2) (𝓡 3) 1 F) (i : Fin 2) :
    Qp (fun z : aW =>
      (⟨F z, mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ i)⟩ :
        TangentBundle (𝓡 3) M)) :=
  (hF.continuous_tangentMap le_rfl).comp
    ((tangentBundleModelSpaceHomeomorph (𝓡 2)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
theorem nRz (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Qr (𝓡 2) (𝓡 3) 1 F) :
    Qp (bxx g F) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn lQ (Qb (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have acN : Qp (fun z : aW => fun i j : Fin 2 =>
      g.inner (F z)
        (mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 3) F z (EuclideanSpace.basisFun (Fin 2) ℝ j))) :=
    continuous_pi fun i => continuous_pi fun j =>
      (jgy hF i).inner_bundle (jgy hF j)
  exact (continuous_const.max acN.matrix_det).sqrt
theorem sFY (g : RiemannianMetric 3 M)
    {F : aW → M} (hF : Qr (𝓡 2) (𝓡 3) 1 F) :
    IntegrableOn (bxx g F) n7 volume :=
  (nRz g hF).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)
theorem sFZ (g : RiemannianMetric 3 M)
    (F : aW → M) : 0 ≤ dxr g F :=
  integral_nonneg (sGX g F)
end PoincareMT.LoopSpace
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
def vX {k : ℕ} (T : r6 n M k) : Prop :=
  (∀ x : M, ∃ A : MultilinearMap ℝ (fun _ : Fin k ↦ Qb (𝓡 n) x) ℝ,
    ∀ v, T x v = A v) ∧
  ∀ U : Set M, IsOpen U →
    ∀ X : Fin k → (x : M) → Qb (𝓡 n) x,
      (∀ i, Qg (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, Qa ℝ (Fin n))))
        ∞ (T% (X i)) U) →
      Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ (fun x ↦ T x (fun i ↦ X i x)) U
end PoincareMT
end
