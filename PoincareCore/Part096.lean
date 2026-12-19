/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import PoincareCore.Part092
import PoincareCore.Part093
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => OpenPartialHomeomorph
local notation:max "Qg" => ContMDiff
local notation:max "Qh" => ContMDiffOn
local notation:max "Qi" => MeasurableSpace
local notation:max "Qj" => ContMDiffAt
local notation:max "Qk" => HasCompactSupport
local notation:max "Ql" => BorelSpace
local notation:max "Qm" => HasDerivAt
local notation:max "Qn" => NormedAddCommGroup
local notation:max "Qo" => ContDiffAt
local notation:max "Qp" => MDifferentiableAt
local notation:max "Qq" => Continuous
local notation:max "Qr" => DifferentiableAt
local notation:max "Qs" => IsCompact
local notation:max "Qt" => ContinuousOn
local notation:max "Qu" => ContDiffOn
local notation:max "Qv" => NormedSpace
local notation:max "Qw" => ContDiff
local notation:max "Qx" => PreconnectedSpace
local notation:max "Qy" => Diffeomorph
local notation:max "Qz" => IsContinuousRiemannianBundle
local notation:max "Ja" => LinearIndependent
local notation:max "Jb" => ConnectedSpace
local notation:max "Jc" => IsLocalDiffeomorph
local notation:max "Jd" => HasDerivWithinAt
local notation:max "Je" => MeasurableSet
local notation:max "Jf" => LipschitzOnWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem mjE (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qg (𝓡 n) (𝓡 n) ∞ (aym G τ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  have heq : (aym G τ : Qa ℝ (Fin n) → M) =
      (fun x ↦ G.gamma (β x) τ) := funext (drE G τ)
  rw [heq]
  intro x
  have hz : (β x, τ) ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hγ := G.bwt.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)
  exact hγ.comp x (β.toContinuousLinearMap.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
theorem yZ6 (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qq (deI G τ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact dbU _
    ((mjE G hτ hmax x).of_le (by simp))
set_option backward.isDefEq.respectTransparency false in
theorem yZ7 (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qq (fun x : Qa ℝ (Fin n) ↦
      G.toapa.action (apY (F.metric T) p x) τ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := apY (F.metric T) p
  apply continuous_iff_continuousAt.mpr
  intro x
  have hz : (β x, τ) ∈ univ ×ˢ Ioo 0 iE := ⟨mem_univ _, hτ, hmax⟩
  have hact := (G.cSo.contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hz)).continuousAt
  exact hact.comp (f := fun y : Qa ℝ (Fin n) ↦ (β y, τ))
    (β.continuous.continuousAt.prodMk continuousAt_const)
theorem mjF (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qq (bQo G τ) := by
  have ha := yZ7 G hτ hmax
  have hexp := Real.continuous_exp.comp (ha.div_const (2 * Real.sqrt τ)).neg
  change Qq (fun x : Qa ℝ (Fin n) ↦
    Real.rpow τ (-(n : ℝ) / 2) *
      Real.exp (-(G.toapa.action (apY (F.metric T) p x) τ /
        (2 * Real.sqrt τ))) * deI G τ x)
  exact (hexp.const_mul (Real.rpow τ (-(n : ℝ) / 2))).mul
    (yZ6 G hτ hmax)
end PoincareMT.abG
end
section
open Set Filter Metric
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Jb M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem y0Y
    (hL : an6 F T iE) (akk : aKl F T iE)
    (p q₀ : M) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    let e := extChartAt (𝓡 n) q₀
    ∃ r : ℝ, 0 < r ∧ ball (e q₀) r ⊆ e.target ∧ ∃ K : ℝ, 0 ≤ K ∧
      ConcaveOn ℝ (ball (e q₀) r)
        (fun y ↦ aat F T p (e.symm y) τ - K * ‖y‖ ^ 2 / 2) := by
  let e := extChartAt (𝓡 n) q₀
  let u := fun y ↦ aat F T p (e.symm y) τ
  obtain ⟨N, hN, hqN, _, C, hC, hbar⟩ :=
    akk.j2v p (q₀, τ) ⟨mem_univ _, hτ, hmax⟩
  obtain ⟨S, hS, hCS, d7⟩ := qde (F.metric (T - τ)) q₀ hC
  have hS0 : 0 ≤ S := zero_le_one.trans hS
  have hN' : ∀ᶠ y in 𝓝 (e q₀), (e.symm y, τ) ∈ N := by
    have ht := (continuousAt_extChartAt_symm (I := 𝓡 n) q₀).prodMk
      (continuousAt_const (y := τ))
    have hmem : (e.symm (e q₀), τ) ∈ N := by
      simpa only [e, extChartAt_to_inv] using hqN
    exact ht (hN.mem_nhds hmem)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem d7 hN')
  have htarget : ball (e q₀) r ⊆ e.target := fun y hy ↦ (hball hy).1.1
  let K := S ^ 2 + 2 * S ^ 3
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨r, hr, htarget, K, hK, ?_⟩
  apply y0V (convex_ball _ _)
  · apply (eXw hL akk p).comp
      (((continuousOn_extChartAt_symm q₀).mono htarget).prodMk continuousOn_const)
    intro y _
    exact ⟨mem_univ _, hτ, hmax⟩
  · intro y hy
    have hyT := htarget hy
    obtain ⟨_, hB, hDB, hI⟩ := (hball hy).1
    obtain ⟨β, _, oR, hH⟩ := hbar (e.symm y, τ) (hball hy).2
    let b := (fun q ↦ β.representative (q, τ)) ∘ e.symm
    have hb : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2
        (fun q ↦ β.representative (q, τ)) (e.symm y) :=
      β.dSj.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
    refine ⟨b, β.touches, ?_, iE5 q₀ hyT hb, ?_⟩
    · have hdom : ∀ᶠ z : M × ℝ in 𝓝 (e.symm y, τ),
          aat F T p z.1 z.2 ≤ β.representative z :=
        Filter.eventually_of_mem (β.a5x.mem_nhds β.aCc) β.dominates
      exact ((continuousAt_extChartAt_symm'' (I := 𝓡 n) hyT).prodMk continuousAt_const) hdom
    · intro v
      exact y0Z q₀ hyT hb hS0 hB hDB hI (oR.trans hCS)
        (fun w ↦ (hH w).trans (mul_le_mul_of_nonneg_right hCS (by
          by_cases hw : w = 0
          · simp [hw]
          · exact ((F.metric (T - τ)).pos _ _ hw).le))) v
end PoincareMT.abG
end
section
open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [T3Space M] [Qi M] [Ql M]
noncomputable local instance afrH : Qn
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afrI : Qv ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option backward.isDefEq.respectTransparency false in
theorem y3i (g : RiemannianMetric n M) (D : aO g)
    (q₀ : M) {u H φ : M → ℝ} (hu : Qq u) (hH : Measurable H)
    {r K S A : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hS : 0 ≤ S) (_hA : 0 ≤ A)
    (htarget : ball (extChartAt (𝓡 n) q₀ q₀) (4 * r) ⊆ (extChartAt (𝓡 n) q₀).target)
    (aUd : ConcaveOn ℝ (ball (extChartAt (𝓡 n) q₀ q₀) (4 * r))
      (fun y ↦ u ((extChartAt (𝓡 n) q₀).symm y) - K * ‖y‖ ^ 2 / 2))
    (hcoeff : ∀ y ∈ ball (extChartAt (𝓡 n) q₀ q₀) (4 * r),
      ‖fderiv ℝ (axQ g (extChartAt (𝓡 n) q₀).symm) y‖ ≤ S ∧
      ‖(axQ g (extChartAt (𝓡 n) q₀).symm y).inverse‖ ≤ S ∧
      asc g (extChartAt (𝓡 n) q₀).symm y ≤ S ∧
      ‖fderiv ℝ (asc g (extChartAt (𝓡 n) q₀).symm) y‖ ≤ S)
    (l7 : ∀ᵐ q ∂m7 g,
      Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 u q ∧ D.laplacian u q ≤ H q)
    (hbound : ∀ᵐ q ∂m7 g,
      q ∈ (extChartAt (𝓡 n) q₀).source →
      extChartAt (𝓡 n) q₀ q ∈ ball (extChartAt (𝓡 n) q₀ q₀) (4 * r) → |H q| ≤ A)
    (hφ : Qg (𝓡 n) (𝓘(ℝ, ℝ)) ∞ φ) (hc : Qk φ)
    (hs : tsupport φ ⊆ (extChartAt (𝓡 n) q₀).source ∩
      (extChartAt (𝓡 n) q₀) ⁻¹' ball (extChartAt (𝓡 n) q₀ q₀) r)
    (hpos : ∀ q, 0 ≤ φ q) :
    Integrable (fun q ↦ φ q * H q - u q * D.laplacian φ q) (m7 g) ∧
      0 ≤ ∫ q, φ q * H q - u q * D.laplacian φ q ∂m7 g := by
  let e := chartAt (Qa ℝ (Fin n)) q₀
  let B := axQ g e.symm
  let ρ := asc g e.symm
  let uc := u ∘ e.symm
  let ψ := ey6 e φ
  let v := fun y ↦ LinearMap.trace ℝ (Qa ℝ (Fin n))
    (fderiv ℝ (bko B ρ ψ) y).toLinearMap
  have heT : (extChartAt (𝓡 n) q₀).target = e.target := by
    simp only [extChartAt_target, modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe,
      preimage_id, range_id, inter_univ, e]
  have heS : (extChartAt (𝓡 n) q₀).source = e.source := extChartAt_source _ _
  have lZD : ⇑(extChartAt (𝓡 n) q₀) = e := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp, e]
  have bdi : ⇑(extChartAt (𝓡 n) q₀).symm = e.symm := by
    simp only [extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id, e]
  simp only [lZD, bdi, heS, heT] at htarget aUd hcoeff hbound hs
  have he (y : Qa ℝ (Fin n)) (hy : y ∈ e.target) :
      y ∈ (extChartAt (𝓡 n) q₀).target := heT.symm ▸ hy
  have hec : Qh (𝓡 n) (𝓡 n) 1 e.symm e.target := contMDiffOn_chart_symm
  have mjV : Qh (𝓡 n) (𝓡 n) 1 e e.source := contMDiffOn_chart
  have hB : Qu ℝ 1 B e.target := by
    simpa only [heT, bdi] using (euD g q₀).of_le
      (by decide : (1 : ℕ∞ω) ≤ ∞)
  have hρ : Qu ℝ 1 ρ e.target := by
    simpa only [heT, bdi] using (j2C g q₀).of_le
      (by decide : (1 : ℕ∞ω) ≤ ∞)
  have cQ : ball (e q₀) r ⊆ ball (e q₀) (4 * r) := ball_subset_ball (by linarith)
  have eej : ball (e q₀) (4 * r) ⊆ e.target := htarget
  have hscalar {f : M → ℝ} {y : Qa ℝ (Fin n)} (hy : y ∈ e.target)
      (hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 f (e.symm y)) :
      Qo ℝ 2 (f ∘ e.symm) y := by
    have hf' : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y) :=
      bdi.symm ▸ hf
    simpa only [bdi] using iE5 q₀ (he y hy) hf'
  have hdiv {f : M → ℝ} {y : Qa ℝ (Fin n)} (hy : y ∈ e.target)
      (hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 f (e.symm y)) :
      ρ y * D.laplacian f (e.symm y) = LinearMap.trace ℝ (Qa ℝ (Fin n))
        (fderiv ℝ (bko B ρ (f ∘ e.symm)) y).toLinearMap := by
    have hf' : Qj (𝓡 n) (𝓘(ℝ, ℝ)) 2 f ((extChartAt (𝓡 n) q₀).symm y) :=
      bdi.symm ▸ hf
    unfold bko
    simpa only [bdi] using qdr g D q₀ (he y hy) hf'
  have hsφ : tsupport φ ⊆ e.source := fun q hq ↦ (hs hq).1
  have hsψ := qd5 e hc hsφ
  have qd6 : tsupport ψ ⊆ ball (e q₀) r := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := hsψ.2.1 hy
    exact (hs hq).2
  have hφ2 := hφ.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)
  have hψ : Qw ℝ 2 ψ := y3m e hc hsφ
    (fun y hy ↦ (hscalar hy (hφ2 (e.symm y))).contDiffWithinAt)
  have dOz (y : Qa ℝ (Fin n)) : 0 ≤ ψ y := by
    by_cases hy : y ∈ e.target
    · simpa only [ψ, ey6, indicator_of_mem hy, Function.comp_apply] using
        hpos (e.symm y)
    · simp only [ψ, ey6, indicator_of_notMem hy, le_refl]
  have y3n := qd7 g e.symm hec mjV hρ.continuousOn l7
  have y3o := qd7 g e.symm hec mjV hρ.continuousOn hbound
  have gMx : Integrable (fun y ↦ ψ y * (ρ y * H (e.symm y))) volume := by
    apply y3p e (A := S * A)
      hψ.continuous hsψ.1 hsψ.2.2 hρ.continuousOn hH
    filter_upwards [y3o] with y hy hys
    have azk := cQ (qd6 hys)
    have hyT := eej azk
    have hHy : |H (e.symm y)| ≤ A :=
      hy hyT (e.map_target hyT) (by simpa only [e.right_inv hyT] using azk)
    rw [abs_mul, abs_of_nonneg (d9h g e.symm y)]
    exact mul_le_mul (hcoeff y azk).2.2.1 hHy (abs_nonneg _) hS
  have hi (y : Qa ℝ (Fin n)) (hy : y ∈ ball (e q₀) r) : (B y).IsInvertible := by
    apply f1O _
    intro v hv
    simpa only [bdi] using gMu g q₀ (he y (eej (cQ hy))) hv
  have hframe (y : Qa ℝ (Fin n)) (hy : y ∈ ball (e q₀) r) :
      ∃ C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
        ∀ v w, B y (C v) (C w) = inner ℝ v w := by
    have hD : (mfderiv (𝓡 n) (𝓡 n) e.symm y).IsInvertible := by
      exact (congrArg (fun f : Qa ℝ (Fin n) → M ↦
        (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible) bdi).mp
        (gMt q₀ (he y (eej (cQ hy))))
    obtain ⟨C, hC⟩ := j0x g hD
    refine ⟨C, fun v w ↦ ?_⟩
    change g.inner (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y (C v))
      (mfderiv (𝓡 n) (𝓡 n) e.symm y (C w)) = _
    rw [hC, hC, f0S]
  have aaj := y3q (μ := volume)
    (EuclideanSpace.basisFun (Fin n) ℝ) hr hK hS
    (hu.continuousOn.comp (e.symm.continuousOn.mono eej) (fun _ _ ↦ mem_univ _))
    aUd (hB.mono (cQ.trans eej)) (hρ.mono (cQ.trans eej)) hi
    (fun y _ v w ↦ g.symm _ _ _) hframe
    (fun y hy ↦ ⟨(hcoeff y (cQ hy)).1, (hcoeff y (cQ hy)).2.1,
      d9h g e.symm y, (hcoeff y (cQ hy)).2.2⟩)
    (show ∀ᵐ y ∂volume, y ∈ ball (e q₀) r → ContDiffAt ℝ 2 uc y ∧
      LinearMap.trace ℝ (Qa ℝ (Fin n))
        (fderiv ℝ (bko B ρ uc) y).toLinearMap ≤ ρ y * H (e.symm y) by
      filter_upwards [y3n] with y hy azk
      have hyT := eej (cQ azk)
      obtain ⟨huy, huH⟩ := hy hyT
      refine ⟨hscalar hyT huy, ?_⟩
      rw [← hdiv hyT huy]
      exact mul_le_mul_of_nonneg_left huH (d9h g e.symm y))
    hψ hsψ.1 qd6 dOz gMx
  have iFa : tsupport v ⊆ tsupport ψ :=
    (mjW _).trans (gMw B ρ ψ)
  let a := fun y ↦ ψ y * (ρ y * H (e.symm y)) - uc y * v y
  have aeF := y3r g e.symm hec mjV hρ.continuousOn
    (((hφ.continuous.measurable.mul hH).sub
      (hu.measurable.mul (bir D hφ2).measurable)).aestronglyMeasurable)
    (show ∀ q ∉ e.source, φ q * H q - u q * D.laplacian φ q = 0 by
      intro q hq
      have hqs : q ∉ tsupport φ := fun h ↦ hq (hsφ h)
      have hql : q ∉ tsupport (D.laplacian φ) := fun h ↦ hqs (cyq D φ h)
      simp only [image_eq_zero_of_notMem_tsupport hqs, image_eq_zero_of_notMem_tsupport hql,
        zero_mul, mul_zero, sub_self])
    (gMx.sub aaj.1)
    (show ∀ y ∉ e.target, a y = 0 by
      intro y hy
      have hys : y ∉ tsupport ψ := fun h ↦ hy (hsψ.2.2 h)
      have hyv : y ∉ tsupport v := fun h ↦ hys (iFa h)
      simp only [a, image_eq_zero_of_notMem_tsupport hys, image_eq_zero_of_notMem_tsupport hyv,
        zero_mul, mul_zero, sub_self])
    (show ∀ y ∈ e.target, ρ y * (φ (e.symm y) * H (e.symm y) -
        u (e.symm y) * D.laplacian φ (e.symm y)) = a y by
      intro y hy
      have hψeq := qd8 e φ hy
      have ays : bko B ρ ψ =ᶠ[𝓝 y] bko B ρ (φ ∘ e.symm) := by
        filter_upwards [hψeq.fderiv (𝕜 := ℝ)] with z hz
        simp only [bko, ψ, hz]
      have hv : v y = ρ y * D.laplacian φ (e.symm y) := by
        dsimp only [v]
        rw [ays.fderiv_eq]
        exact (hdiv hy (hφ2 (e.symm y))).symm
      dsimp only [a, uc, Function.comp_apply]
      rw [hv, show ψ y = φ (e.symm y) from hψeq.eq_of_nhds]
      ring)
  refine ⟨aeF.1, ?_⟩
  have hint : (∫ q, φ q * H q - u q * D.laplacian φ q ∂m7 g) = ∫ y, a y :=
    aeF.2
  rw [hint, integral_sub gMx aaj.1]
  exact sub_nonneg.mpr aaj.2
end PoincareMT.abG
end
section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
noncomputable def cAk (F : bY n M J) (U : Opens M) :
    bY n U J :=
  F.caM Subtype.val (Poincare.auM (𝓡 n) U)
    (fun t => ((F.metric t).atF Subtype.val
      (Poincare.auM (𝓡 n) U)).abj)
@[simp] theorem lhh (F : bY n M J) (U : Opens M)
    (t : ℝ) (x : U) (v w : Qb (𝓡 n) x) :
    ((F.cAk U).metric t).inner x v w = (F.metric t).inner x
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x v)
      (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : U → M) x w) := rfl
noncomputable def baq (F : bY n M J) (p : M) :
    bY n (Poincare.atD (Qa ℝ (Fin n)) p) J :=
  F.cAk (Poincare.atD (Qa ℝ (Fin n)) p)
@[simp] theorem uRl (F : bY n M J) (p : M)
    (t : ℝ) (x : Poincare.atD (Qa ℝ (Fin n)) p)
    (v w : Qb (𝓡 n) x) :
    ((F.baq p).metric t).inner x v w = (F.metric t).inner x
      (mfderiv (𝓡 n) (𝓡 n) Subtype.val x v)
      (mfderiv (𝓡 n) (𝓡 n) Subtype.val x w) := rfl
theorem oI2 (F : bY n M J) (p : M) (t : ℝ)
    (x y : Poincare.atD (Qa ℝ (Fin n)) p) :
    ((F.baq p).metric t).edist x y = (F.metric t).edist x y :=
  RiemannianMetric.dw7 isClosed_connectedComponent
    (F.metric t) ((F.baq p).metric t) (fun _ _ _ => rfl) x y
theorem ffz [T3Space M]
    (F : bY n M J) (p : M) (t : ℝ) (ht : mC (F.metric t)) :
    mC ((F.baq p).metric t) :=
  RiemannianMetric.jey isClosed_connectedComponent
    (F.metric t) ((F.baq p).metric t) (fun _ _ _ => rfl) ht
theorem ibi [T3Space M]
    [Qi M] [Ql M] (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p) (r : ℝ) :
    ((F.baq p).metric t).e6
        (((F.baq p).metric t).ball x r) =
      (F.metric t).e6 ((F.metric t).ball x r) :=
  RiemannianMetric.kHo isClosed_connectedComponent
    (F.metric t) ((F.baq p).metric t) (fun _ _ _ => rfl) x r
theorem c0u (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p) :
    ((F.baq p).connection t).aF x =
      (F.connection t).aF x := by
  apply ((F.baq p).connection t).av9
    (F.connection t) isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem ffA (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p) :
    ((F.baq p).connection t).iQ x =
      (F.connection t).iQ x := by
  apply ((F.baq p).connection t).bj7
    (F.connection t) isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
theorem er4
    (F : bY n M J) (p : M) (t : ℝ)
    (x : Poincare.atD (Qa ℝ (Fin n)) p) :
    ((F.baq p).connection t).aaO x ↔
      (F.connection t).aaO x := by
  apply ((F.baq p).connection t).bOd
    (F.connection t) isOpen_univ contMDiff_subtype_val.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
end PoincareMT.bY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Manifold
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {X : (x : M) → Qb (𝓡 n) x}
structure cKH (X : (x : M) → Qb (𝓡 n) x)
    (V : Set M) (I : Set ℝ) (Φ : ℝ × M → M) : Prop where
  smooth : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ Φ (I ×ˢ V)
  orbit : ∀ y ∈ V, IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ (t, y)) X I
omit [Qe (𝓡 n) ∞ M] in
theorem cKH.mono {V W : Set M} {I J : Set ℝ} {Φ : ℝ × M → M}
    (h : cKH X V I Φ) (hW : W ⊆ V) (hJ : J ⊆ I) :
    cKH X W J Φ :=
  ⟨h.smooth.mono (prod_mono hJ hW), fun y hy => (h.orbit y (hW hy)).mono hJ⟩
omit [Qe (𝓡 n) ∞ M] in
theorem cKH.kFF {V : Set M} {I : Set ℝ} {Φ : ℝ × M → M}
    (h : cKH X V I Φ) {y : M} (hy : y ∈ V) :
    Qh 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun t => Φ (t, y)) I :=
  h.smooth.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ ht => ⟨ht, hy⟩)
theorem zc6
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    {K : Set M} (hK : Qs K) :
    ∃ δ > 0, ∀ x ∈ K, ∃ (V : Set M) (Φ : ℝ × M → M),
      IsOpen V ∧ x ∈ V ∧ cKH X V (Ioo (-δ) δ) Φ ∧
        ∀ y ∈ V, Φ (0, y) = y := by
  let P : Set M → Prop := fun S =>
    ∃ δ > 0, ∀ x ∈ S, ∃ (V : Set M) (Φ : ℝ × M → M),
      IsOpen V ∧ x ∈ V ∧ cKH X V (Ioo (-δ) δ) Φ ∧
        ∀ y ∈ V, Φ (0, y) = y
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ hx => False.elim hx⟩
  · rintro S T hST ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun x hx => h x (hST hx)⟩
  · rintro S T ⟨δ, hδ, hS⟩ ⟨ε, hε, hT⟩
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨V, Φ, hV, hxV, hΦ, hi⟩ := hS x hx
      exact ⟨V, Φ, hV, hxV, hΦ.mono subset_rfl
        (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)), hi⟩
    · obtain ⟨V, Φ, hV, hxV, hΦ, hi⟩ := hT x hx
      exact ⟨V, Φ, hV, hxV, hΦ.mono subset_rfl
        (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)), hi⟩
  · intro x _
    obtain ⟨V, δ, Φ, hV, hxV, hδ, hs, hi, hd⟩ := dNi hX x
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), δ, hδ,
      fun y hy => ⟨V, Φ, hV, hy, ⟨hs, hd⟩, hi⟩⟩
variable [T2Space M]
theorem cKH.glue
    (hX : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) 1 (T% X))
    {V : Set M} (hV : IsOpen V) {a b c d s : ℝ} {Φ Ψ : ℝ × M → M}
    (hΦ : cKH X V (Ioo a b) Φ)
    (hΨ : cKH X V (Ioo c d) Ψ)
    (hs : s ∈ Ioo a b ∩ Ioo c d) (he : ∀ y ∈ V, Φ (s, y) = Ψ (s, y)) :
    ∃ Ξ : ℝ × M → M, cKH X V (Ioo a b ∪ Ioo c d) Ξ ∧
      EqOn Ξ Φ (Ioo a b ×ˢ V) ∧ EqOn Ξ Ψ (Ioo c d ×ˢ V) := by
  classical
  let Ξ : ℝ × M → M := fun p => if p.1 ∈ Ioo a b then Φ p else Ψ p
  have heΦ : EqOn Ξ Φ (Ioo a b ×ˢ V) := fun _ hp => if_pos hp.1
  have heΨ : EqOn Ξ Ψ (Ioo c d ×ˢ V) := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact eqOn_piecewise_of_isMIntegralCurveOn_Ioo hX (hΦ.orbit y hy)
      (hΨ.orbit y hy) hs (he y hy) ht
  refine ⟨Ξ, ⟨?_, ?_⟩, heΦ, heΨ⟩
  · rintro ⟨t, y⟩ ⟨ht | ht, hy⟩
    · have hev : Ξ =ᶠ[𝓝 (t, y)] Φ :=
        Filter.Eventually.mono ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)
          (fun _ hp => heΦ hp)
      exact ((hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)).congr_of_eventuallyEq
        hev).contMDiffWithinAt
    · have hev : Ξ =ᶠ[𝓝 (t, y)] Ψ :=
        Filter.Eventually.mono ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)
          (fun _ hp => heΨ hp)
      exact ((hΨ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨ht, hy⟩)).congr_of_eventuallyEq
        hev).contMDiffWithinAt
  · intro y hy
    exact isMIntegralCurveOn_piecewise hX (hΦ.orbit y hy) (hΨ.orbit y hy) hs (he y hy)
omit [Qe (𝓡 n) ∞ M] [T2Space M] in
theorem cKH.restart
    {V W : Set M} {a b δ s : ℝ} {Φ Ψ : ℝ × M → M}
    (hV : IsOpen V) (hW : IsOpen W) (hs : s ∈ Ioo a b)
    (hΦ : cKH X V (Ioo a b) Φ)
    (hΨ : cKH X W (Ioo (-δ) δ) Ψ) :
    IsOpen (V ∩ (fun y => Φ (s, y)) ⁻¹' W) ∧
      cKH X (V ∩ (fun y => Φ (s, y)) ⁻¹' W)
        (Ioo (s - δ) (s + δ)) (fun p => Ψ (p.1 - s, Φ (s, p.2))) := by
  have sO (y : M) (hy : y ∈ V) :
      Qj (𝓡 n) (𝓡 n) ∞ (fun z => Φ (s, z)) y :=
    (hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds ⟨hs, hy⟩)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)
  refine ⟨(show ContinuousOn (fun y => Φ (s, y)) V from
    fun y hy => (sO y hy).continuousAt.continuousWithinAt).isOpen_inter_preimage hV hW,
    ⟨?_, ?_⟩⟩
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    have kJ : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun p : ℝ × M => Φ (s, p.2)) (t, y) :=
      (hΦ.smooth.contMDiffAt ((isOpen_Ioo.prod hV).mem_nhds
        (show (s, y) ∈ Ioo a b ×ˢ V from ⟨hs, hy.1⟩))).comp
        (t, y) (contMDiffAt_const.prodMk contMDiffAt_snd)
    have hp : Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun p : ℝ × M => (p.1 - s, Φ (s, p.2))) (t, y) :=
      (contMDiffAt_fst.sub contMDiffAt_const).prodMk kJ
    exact ((hΨ.smooth.contMDiffAt ((isOpen_Ioo.prod hW).mem_nhds
      (show (t - s, Φ (s, y)) ∈ Ioo (-δ) δ ×ˢ W from
        ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy.2⟩))).comp (t, y) hp).contMDiffWithinAt
  · intro y hy
    have hd := (hΨ.orbit _ hy.2).comp_add (-s)
    apply hd.mono
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
end Poincare.Manifold
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT
namespace bDC
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g h : RiemannianMetric n M} {c : ℝ}
theorem aF (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h) (x : M) :
    D'.aF x = c⁻¹ * D.aF (E.map x) := by
  rw [← bnW g D c hc]
  exact D'.av9
    (asA g D c hc) isOpen_univ
    E.map.contMDiff.contMDiffOn (fun y _ u v => E.inner_eq y u v) (Set.mem_univ x)
theorem aio [T3Space M] (E : bDC g h c)
    (hc : 0 < c) (hg : mC g) : mC h := by
  apply (RiemannianMetric.g6m
    h (ac3 g c hc) E.map (fun y u v => E.inner_eq y u v)).mpr
  exact cj3 g c hc hg
end bDC
section Surface
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g h : RiemannianMetric 2 M}
theorem bXu
    (D : aO g) :
    aC7 g D ↔
      ∃ R : ℝ, 0 < R ∧ ∀ x : M, D.aF x = R := by
  constructor
  · rintro ⟨c, hc, hsec⟩
    refine ⟨2 * c, mul_pos (by norm_num) hc, fun x => ?_⟩
    let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
      rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
      simp
    let b : OrthonormalBasis (Fin 2) ℝ (Qb (𝓡 2) x) :=
      (g.orthonormalBasis x).reindex (finCongr hd)
    rw [D.nNS x b]
    congr 1
    apply hsec x (b 0) (b 1)
    · exact b.inner_eq_ite 0 0
    · exact b.inner_eq_ite 1 1
    · exact b.inner_eq_ite 0 1
  · rintro ⟨R, hR, hscalar⟩
    refine ⟨R / 2, div_pos hR (by norm_num), fun x u v hu hv huv => ?_⟩
    rw [D.e8Q x u v
      (by simp [hu, hv, huv]), hscalar]
theorem bDC.zcJ
    {c : ℝ} (E : bDC g h c) (hc : 0 < c)
    (D : aO g) (D' : aO h)
    (hg : aC7 g D) :
    aC7 h D' := by
  obtain ⟨R, hR, hscalar⟩ :=
    (bXu D).mp hg
  apply (bXu D').mpr
  refine ⟨c⁻¹ * R, mul_pos (inv_pos.mpr hc) hR, fun x => ?_⟩
  rw [E.aF hc D D', hscalar]
end Surface
section zcK
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Jb M]
theorem apL.gKY {S : akq 2 M}
    (G : apL S)
    (aeV : aC7 S.metric S.connection)
    (t : ℝ) (ht : t < 0) :
    aC7 (G.flow.metric t) (G.flow.connection t) := by
  obtain ⟨E⟩ := G.ccu t ht
  exact E.zcJ (abs_pos.mpr (ne_of_lt ht))
    S.connection (G.flow.connection t) aeV
end zcK
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
private noncomputable def gM5 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective ![2, 0, 3, 1] (by decide)
theorem eUM {g : RiemannianMetric n M}
    (D : aO g) (hD : D.adt) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ D.z6 := by
  let U : r6 n M 4 := fun y z =>
    tensorProduct D.v9 D.v9 y (z ∘ gM5)
  have hU : vX U :=
    (bHX hD.2.1 hD.2.1).perm gM5
  have h := ((hU.ak7 (g := g)).ak7 (g := g)).2 Set.univ isOpen_univ
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [contMDiffOn_univ] at h
  convert h using 1
  ext x
  change (∑ i, ∑ j, (D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j)) ^ 2) =
    ∑ i, ∑ j, D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j) *
      D.e4 x (g.orthonormalBasis x i) (g.orthonormalBasis x j)
  simp only [pow_two]
theorem iuX
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    Qm (fun s => (F.connection s).z6 x)
      (D.laplacian D.z6 x -
        2 * (∑ k, ∑ i, ∑ j,
          (D.j7 D.v9 x ![b k,b i,b j]) ^ 2) +
        4 * (∑ i, ∑ j, D.e4 x (b i) (b j) *
          (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) *
            D.e4 x (b a) (b c)))) t := by
  classical
  let D := F.connection t
  let b := (F.metric t).orthonormalBasis x
  let S : ℝ → r6 n M 2 := fun s => (F.connection s).v9
  let U : ℝ → r6 n M 4 := fun s y z =>
    tensorProduct (S s) (S s) y (z ∘ gM5)
  let V : ℝ → r6 n M 2 := fun s => (F.metric s).ak7 (U s)
  have hD (s : ℝ) := hC.acO n M (F.metric s) (F.connection s)
  have hS (y : M) (z : Fin 2 → Qb (𝓡 n) y) :
      Qr ℝ (fun s => S s y z) t :=
    ((hC.e4_evolution n M J F t (interior_subset ht) y (z 0) (z 1)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt
  have hU (s : ℝ) : vX (U s) :=
    (bHX (hD s).2.1 (hD s).2.1).perm gM5
  have hUt (y : M) (z : Fin 4 → Qb (𝓡 n) y) :
      Qm (fun s => U s y z) (deriv (fun s => U s y z) t) t :=
    ((hS y _).mul (hS y _)).hasDerivAt
  have hV (s : ℝ) : vX (V s) := (hU s).ak7
  have hVt (y : M) (z : Fin 2 → Qb (𝓡 n) y) :
      Qm (fun s => V s y z) (deriv (fun s => V s y z) t) t :=
    (F.dQH (W := fun s y z => deriv (fun r => U r y z) s)
      ht y hU (hUt y) z).differentiableAt.hasDerivAt
  have hnorm (s : ℝ) (y : M) :
      (∑ i, V s y ![(F.metric s).orthonormalBasis y i,
        (F.metric s).orthonormalBasis y i]) = (F.connection s).z6 y := by
    change (∑ i, ∑ j, (F.connection s).e4 y
      ((F.metric s).orthonormalBasis y i) ((F.metric s).orthonormalBasis y j) *
        (F.connection s).e4 y ((F.metric s).orthonormalBasis y i)
          ((F.metric s).orthonormalBasis y j)) = _
    simp only [aO.z6, pow_two]
  have htime := F.dQH (W := fun s y z => deriv (fun r => V r y z) s)
    ht x hV (hVt x) Fin.elim0
  have aI4 : Qr ℝ (fun s => (F.connection s).z6 x) t := by
    have hfn : (fun s => (F.metric s).ak7 (V s) x Fin.elim0) =
        (fun s => (F.connection s).z6 x) := funext fun s => hnorm s x
    rw [← hfn]
    exact htime.differentiableAt
  have heq := F.zjj hC ht hV
    (W := fun s y z => deriv (fun r => V r y z) s) hVt x
  simp only [hnorm] at heq
  have alz (i j : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      F.aIL U t x ![b j,b j,b i,b i] =
        4 * D.e4 x (b i) (b j) *
          (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) *
            D.e4 x (b a) (b c)) -
        2 * ∑ k, (D.j7 D.v9 x ![b k,b i,b j]) ^ 2 := by
    change F.aIL
      (fun s y z => tensorProduct (S s) (S s) y (z ∘ gM5)) t x _ = _
    rw [F.phg]
    have hv : ![b j,b j,b i,b i] ∘ gM5 = ![b i,b j,b i,b j] := by
      ext k; fin_cases k <;> rfl
    rw [hv, F.zji (hD t).2.1 (hD t).2.1
      ((hD t).2.2.1 _ _ (hD t).2.1) ((hD t).2.2.1 _ _ (hD t).2.1) hS hS]
    dsimp only [S]
    rw [F.lhL hC ht]
    simp only [aO.v9, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_two]
    dsimp only [D, b]
    ring
  have htrace (i : Fin (Module.finrank ℝ (Qb (𝓡 n) x))) :
      F.aIL V t x ![b i,b i] =
        ∑ j, F.aIL U t x ![b j,b j,b i,b i] :=
    F.lGM hC ht hU
      (W := fun s y z => deriv (fun r => U r y z) s) hUt x (b i) (b i)
  change _ = ∑ i, F.aIL V t x ![b i,b i] at heq
  simp_rw [htrace, alz] at heq
  have hsum : (∑ i, ∑ j, ∑ k,
      (D.j7 D.v9 x ![b k,b i,b j]) ^ 2) =
      ∑ k, ∑ i, ∑ j,
        (D.j7 D.v9 x ![b k,b i,b j]) ^ 2 := by
    calc
      _ = ∑ i, ∑ k, ∑ j,
          (D.j7 D.v9 x ![b k,b i,b j]) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hsum] at heq
  apply aI4.hasDerivAt.congr_deriv
  dsimp only [D, b] at heq
  linarith only [heq]
theorem zjc
    (hC : kD.{u}) (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J)
    (hR : ∀ y : M, 0 < (F.connection t).aF y) (x : M) :
    let D := F.connection t
    let b := (F.metric t).orthonormalBasis x
    let q := fun s y => (F.connection s).z6 y / (F.connection s).aF y ^ 2
    deriv (fun s => q s x) t = D.laplacian (q t) x +
      (2 / D.aF x ^ 2) *
        (F.metric t).inner x (D.gradient (q t) x)
          (D.gradient (fun y => D.aF y ^ 2) x) +
      (-2 * (∑ k, ∑ i, ∑ j,
        (D.j7 D.v9 x ![b k,b i,b j]) ^ 2) +
        4 * (∑ i, ∑ j, D.e4 x (b i) (b j) *
          (∑ a, ∑ c, D.jW x (b i) (b a) (b j) (b c) *
            D.e4 x (b a) (b c))) -
        4 * q t x * D.aF x * D.z6 x +
        2 * q t x * (F.metric t).inner x
          (D.gradient D.aF x) (D.gradient D.aF x)) /
        D.aF x ^ 2 := by
  let D := F.connection t
  let q := fun s y => (F.connection s).z6 y / (F.connection s).aF y ^ 2
  have hD := hC.acO n M (F.metric t) D
  have hRs := hD.atH
  have hSs := eUM D hD
  have hqs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (q t) :=
    hSs.div₀ (hRs.pow 2) (fun y => pow_ne_zero _ (hR y).ne')
  have hdR := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  have hdS := F.iuX hC ht x
  dsimp only at hdS
  have hdq := hdS.div (hdR.pow 2) (pow_ne_zero 2 (hR x).ne')
  change Qm (fun s => q s x) _ t at hdq
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one] at hdq
  have hprod : (fun y => q t y * D.aF y ^ 2) = D.z6 := by
    funext y
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (hR y).ne')
  have hL := D.eH4 hqs (hRs.pow 2) x
  rw [hprod, D.g8s hRs] at hL
  change deriv (fun s => q s x) t = _
  rw [hdq.deriv]
  dsimp only [D] at hL ⊢
  rw [hL]
  dsimp only [q]
  field_simp [(hR x).ne']
  ring
end PoincareMT.bY
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 (n + 1)) ∞ M] [Qe (𝓡 n) ∞ N]
theorem zfY
    {f : M → ℝ} (hf : Qg (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (U : Opens M) (hreg : ∀ x ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
    (c : ℝ) (g : RiemannianMetric (n + 1) M) (gN : RiemannianMetric n N)
    (DN : aO gN) (F : N → akZ f U c)
    (hF : Qg (𝓡 n) (𝓡 (n + 1)) ∞ (aai f U c ∘ F))
    (d7 : ∀ x (v w : Qb (𝓡 n) x), gN.inner x v w =
      g.inner (aai f U c (F x))
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c ∘ F) x v)
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aai f U c ∘ F) x w)) (x : N) :
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg n c
    letI := alx hf U hreg n c
    DN.aF x =
      (RiemannianMetric.arI hf U hreg c g).abj.aF (F x) := by
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n c
  let := alx hf U hreg n c
  have hFs : Qg (𝓡 n) (𝓡 n) ∞ F := fun y =>
    (cxU hf n c U hreg F y).mpr (hF y)
  apply DN.av9
    (RiemannianMetric.arI hf U hreg c g).abj
    isOpen_univ hFs.contMDiffOn (fun y _ v w => ?_) (mem_univ x)
  rw [RiemannianMetric.d2y, d7]
  have he := mfderiv_comp y
    ((aTb hf U hreg n c (F y)).mdifferentiableAt (by simp))
    ((hFs y).mdifferentiableAt (by simp))
  rw [he]
  rfl
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
theorem zkS
    (F : bY 2 M J) {t : ℝ} (ht : t ∈ interior J)
    {u : ℝ → M → ℝ}
    (hu : ∀ s ∈ interior J, ∀ y : M,
      Qj (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => u p.1 p.2) (s, y))
    (f : Qa ℝ (Fin 2) → M) {K L : Set (Qa ℝ (Fin 2))}
    (hK : Je K) (hL : Qs L) (hKL : K ⊆ L)
    (hf : ∀ x ∈ L, Qj (𝓡 2) (𝓡 2) ∞ f x)
    (hi : ∀ x ∈ L, Function.Injective (mfderiv (𝓡 2) (𝓡 2) f x)) :
    Qm (fun s => ∫ x in K, u s (f x) * (F.metric s).zR f x)
      (∫ x in K, (deriv (fun s => u s (f x)) t -
          (F.connection t).aF (f x) * u t (f x)) *
        (F.metric t).zR f x) t := by
  let ρ := fun p : ℝ × Qa ℝ (Fin 2) =>
    u p.1 (f p.2) * (F.metric p.1).zR f p.2
  let q := fun s x => fderiv ℝ ρ (s, x) (1, 0)
  have hus (s : ℝ) (hs : s ∈ interior J) (x : Qa ℝ (Fin 2))
      (hx : x ∈ L) :
      Qo ℝ ∞ (fun p : ℝ × Qa ℝ (Fin 2) => u p.1 (f p.2)) (s, x) := by
    have hp : Qj (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun p : ℝ × Qa ℝ (Fin 2) => (p.1, f p.2)) (s, x) :=
      contMDiffAt_fst.prodMk ((hf x hx).comp (s, x) contMDiffAt_snd)
    have h := (hu s hs (f x)).comp (s, x) hp
    simp +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt
  have hsmooth (s : ℝ) (hs : s ∈ interior J) (x : Qa ℝ (Fin 2))
      (hx : x ∈ L) : Qo ℝ ∞ ρ (s, x) :=
    (hus s hs x hx).mul (F.jLK hs (hf x hx) (hi x hx))
  have hρ (s : ℝ) (hs : s ∈ interior J) : Qt (fun x => ρ (s, x)) L := by
    intro x hx
    exact ((hsmooth s hs x hx).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hq : Qt (fun p : ℝ × Qa ℝ (Fin 2) => q p.1 p.2)
      (interior J ×ˢ L) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    exact (((hsmooth s hs x hx).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hqs (s : ℝ) (hs : s ∈ interior J) : Qt (q s) L :=
    hq.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs, hx⟩)
  have hd (s : ℝ) (hs : s ∈ interior J) (x : Qa ℝ (Fin 2))
      (hx : x ∈ L) : Qm (fun r => ρ (r, x)) (q s x) s := by
    exact ((hsmooth s hs x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t ht
  have hcl : Metric.closedBall t (r / 2) ⊆ interior J :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (r / 2)).prod hL).exists_bound_of_continuousOn
    (hq.mono (prod_mono hcl Subset.rfl))
  have hbound : Integrable (fun _ : Qa ℝ (Fin 2) => C)
      (volume.restrict K) := integrableOn_const
        (lt_of_le_of_lt (measure_mono hKL) hL.measure_lt_top).ne
  have hint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => ρ (s, x)) (F' := q) (μ := volume.restrict K)
    (bound := fun _ => C)
    (Metric.closedBall_mem_nhds t (by positivity : 0 < r / 2))
    (by
      filter_upwards [isOpen_interior.mem_nhds ht] with s hs
      exact ((hρ s hs).mono hKL).aestronglyMeasurable hK)
    (((hρ t ht).integrableOn_compact hL).mono_set hKL)
    (((hqs t ht).mono hKL).aestronglyMeasurable hK)
    (by
      filter_upwards [ae_restrict_mem hK] with x hx
      intro s hs
      exact hC (s, x) ⟨hs, hKL hx⟩)
    hbound
    (by
      filter_upwards [ae_restrict_mem hK] with x hx
      intro s hs
      exact hd s (hcl hs) x (hKL hx))).2
  apply hint.congr_deriv
  apply setIntegral_congr_fun hK
  intro x hx
  have hud : Qm (fun s => u s (f x)) (deriv (fun s => u s (f x)) t) t := by
    have sO : Qo ℝ ∞ (fun s => u s (f x)) t :=
      (hus t ht x (hKL hx)).comp t (contDiffAt_id.prodMk contDiffAt_const)
    exact (sO.differentiableAt (by simp)).hasDerivAt
  have hp := hud.mul (F.zkT ht f x (hi x (hKL hx)))
  have heq := (hd t ht x (hKL hx)).unique hp
  rw [heq]
  ring
end PoincareMT.bY
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oz
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qi M] [Ql M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Jb M]
theorem iCs (K : oz 2 M)
    (γ : ℝ → M) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ aBX K.flow 0 γ s := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨(K.flow.metric (0 - s)).toRiemannianMetric⟩
  apply mul_nonneg (Real.sqrt_nonneg s)
  exact add_nonneg ((K.flow.connection (0 - s)).ezb
    (γ s) (K.au2 (0 - s) (by linarith) (γ s)))
    (show 0 ≤ inner ℝ (jV (n := 2) γ s) (jV (n := 2) γ s)
      from real_inner_self_nonneg)
theorem j3s (K : oz 2 M)
    (γ : ℝ → M) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ ag4 K.flow 0 0 τ γ :=
  intervalIntegral.integral_nonneg hτ (fun _ hs => K.iCs γ hs.1)
theorem mnd (K : oz 2 M)
    (p q : M) (τ : ℝ) : 0 ≤ aat K.flow 0 p q τ := by
  unfold aat
  split_ifs with hτ
  · apply div_nonneg _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg τ))
    apply Real.sInf_nonneg
    rintro L ⟨path, _, _, rfl⟩
    exact K.j3s path.curve hτ.le
  · exact le_rfl
theorem cve (K : oz 2 M)
    {p q : M} {τ : ℝ} (path : adA K.flow 0 0 τ)
    (hp : path.curve 0 = p) (hq : path.curve τ = q) :
    aat K.flow 0 p q τ ≤ ag4 K.flow 0 0 τ path.curve /
      (2 * Real.sqrt τ) := by
  rw [aat, dif_pos path.ordered]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg τ))
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro L ⟨γ, _, _, rfl⟩
    exact K.j3s γ.curve path.ordered.le
  · exact ⟨path, hp, hq, rfl⟩
end PoincareMT.oz
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8
open scoped Manifold ContDiff Bundle Topology
open Bundle Set
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem j3B (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : Qo ℝ 2 f x) (v w : Qa ℝ (Fin n)) :
    D.k8 f x v w = fderiv ℝ (fderiv ℝ f) x v w -
      fderiv ℝ f x (D.ajw x v w) := by
  have hfm : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 f x := hf.contMDiffAt
  have hw : Qp (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y : Qa ℝ (Fin n) ↦ TotalSpace.mk'
        (Qa ℝ (Fin n)) y (E := Qb (𝓡 n)) w) x := by
    apply ContMDiffAt.mdifferentiableAt (n := 1) _ (by norm_num)
    rw [contMDiffAt_totalSpace]
    exact ⟨contMDiffAt_id, by simpa using (contMDiffAt_const
      (I := 𝓡 n) (I' := 𝓡 n) (c := w) (x := x) (n := 1))⟩
  let : Bundle.RiemannianBundle
      (Qb (𝓡 n) : Qa ℝ (Fin n) → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have h := D.a7t.mvfderiv_inner_eq (fun _ => v)
    ((D.iF8 hfm).mdifferentiableAt (by norm_num)) hw
  change mvfderiv (𝓡 n) (fun y => g.inner y (D.gradient f y) w) x v =
    g.inner x (D.connection (D.gradient f) x v) w +
      g.inner x (D.gradient f x) (D.connection (fun _ => w) x v) at h
  simp only [D.aha] at h
  have aze := D.j4h hfm v w
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt
  have heval := hd.clm_apply (hasFDerivAt_const w x)
  simp +instances only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at h
  change fderiv ℝ (fun y => fderiv ℝ f y w) x v =
    g.inner x (D.connection (D.gradient f) x v) w +
      fderiv ℝ f x (D.ajw x v w) at h
  rw [heval.fderiv] at h
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply] at h
  linarith
theorem zla (D : aO g)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {f a : Qa ℝ (Fin n) → ℝ}
    (hf : Qu ℝ 2 f U) (ha : Qu ℝ ∞ a U)
    (aze : ∀ x ∈ U, ∀ v w,
      D.k8 f x v w = a x * g.inner x v w) :
    Qu ℝ ∞ f U := by
  have hfd : Qu ℝ ∞ (fderiv ℝ f) U := by
    rw [contDiffOn_infty]
    intro k
    induction k with
    | zero =>
      exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).of_le (by norm_num)
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨?_, by simp, ?_⟩
      · exact (hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
          (by norm_num)
      · apply contDiffOn_clm_apply.mpr
        intro v
        apply contDiffOn_clm_apply.mpr
        intro w
        have ha' := ha.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hg' := (contDiff_iff_contDiffAt.mpr g.afL).of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hΓ' := D.bEz.of_le
          (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
        have hright : Qu ℝ (k : ℕ∞ω)
            (fun x => a x * g.jd x v w +
              fderiv ℝ f x (D.ajw x v w)) U :=
          (ha'.mul ((hg'.contDiffOn.clm_apply contDiffOn_const).clm_apply
          contDiffOn_const)).add (ih.clm_apply
            ((hΓ'.contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
        apply hright.congr
        intro x hx
        have h := D.j3B
          (hf.contDiffAt (hU.mem_nhds hx)) v w
        rw [aze x hx v w] at h
        change fderiv ℝ (fderiv ℝ f) x v w = _
        dsimp only [RiemannianMetric.jd]
        exact sub_eq_iff_eq_add.mp h.symm
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hU]
  exact ⟨hf.differentiableOn (by norm_num), hfd⟩
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Bundle Filter VectorField
namespace PoincareMT.aO
universe u v
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qc M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M]
  [Qc N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : M → N} {x : M} {u : N → ℝ}
theorem gMU
    (D : aO g) (D' : aO h)
    (hf : Qj (𝓡 n) (𝓡 n) ∞ f x)
    (hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible)
    (d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qb (𝓡 n) y,
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    (hu : Qj (𝓡 n) 𝓘(ℝ, ℝ) 2 u (f x))
    (v w : Qb (𝓡 n) x) :
    D.k8 (u ∘ f) x v w = D'.k8 u (f x)
      (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := by
  have hf1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have hu1 := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2))
  have oR : D.gradient (u ∘ f) =ᶠ[𝓝 x]
      mpullback (𝓡 n) (𝓡 n) f (D'.gradient u) := by
    filter_upwards [hf1, hf.continuousAt.eventually hu1, hinv, d7]
      with y hfy huy hiy hmy
    exact D.cX1 D' (hfy.mdifferentiableAt (by simp))
      (huy.mdifferentiableAt (by simp)) hiy hmy
  have hcomp := hu.comp x (hf.of_le (by norm_cast : (2 : ℕ∞ω) ≤ ∞))
  have hsource := (D.iF8 hcomp).mdifferentiableAt (by norm_num)
  have hpull : Qp (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
      (T% (mpullback (𝓡 n) (𝓡 n) f (D'.gradient u))) x := by
    apply hsource.congr_of_eventuallyEq
    filter_upwards [oR] with y hy
    simp only [← hy]
  have hc := D.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hsource hpull (by simp) oR
  rw [D.j4h hcomp,
    D'.j4h hu, congrArg (fun L ↦ L v) hc,
    D.bZP D' hf hinv d7
      ((D'.iF8 hu).mdifferentiableAt (by norm_num)),
    d7.self_of_nhds]
  simp only [hinv.self_of_nhds.self_apply_inverse]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem mnm (D : aO g)
    {f : M → ℝ} {lambda : ℝ}
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) : D.aF x + D.laplacian f x = 2 * lambda := by
  let : Bundle.RiemannianBundle (Qb (𝓡 2) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hd : Module.finrank ℝ (Qb (𝓡 2) x) = 2 := by
    rw [VectorBundle.finrank_eq ℝ (EuclideanSpace ℝ (Fin 2)), finrank_euclideanSpace]
    simp
  unfold aF laplacian
  rw [← Finset.sum_add_distrib]
  simp_rw [adR]
  have hnorm (i) : g.inner x (g.orthonormalBasis x i) (g.orthonormalBasis x i) = 1 :=
    (g.orthonormalBasis x).inner_eq_ite i i |>.trans (if_pos rfl)
  simp only [hnorm, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    hd, nsmul_eq_mul, Nat.cast_ofNat]
theorem qj2 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : IsLocalMin f p) : D.aF p ≤ 2 * lambda := by
  have htrace := D.mnm adR p
  have hsign := D.laplacian_nonneg_of_isLocalMin hf hp
  linarith
theorem qj3 (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ x, ∀ v w : Qb (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p : M} (hp : IsLocalMax f p) : 2 * lambda ≤ D.aF p := by
  have htrace := D.mnm adR p
  have hsign := D.laplacian_nonpos_of_isLocalMax hf hp
  linarith
theorem qj6 (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hp : IsLocalMax f p) : D.gradient f p = 0 := by
  apply (g.akx p).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [D.aha, e9w hf hp]
  simp
theorem qj5 (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    {p : M} (hp : IsLocalMin f p) : D.gradient f p = 0 := by
  have hz := e9w hf.neg hp.neg
  have hd : mvfderiv (𝓡 2) f p = 0 := by
    have heq : (fun x => -f x) = -f := rfl
    rw [heq, mvfderiv_neg] at hz
    exact neg_eq_zero.mp hz
  apply (g.akx p).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [D.aha, hd]
  simp
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem vLM
    (D : aO g) (hD : D.adt)
    (hsec : D.ahW)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, D.e4 y (V y) (V y) = 0)
    (hDV : ∀ a, D.e4 x (D.connection V x a) (D.connection V x a) = 0)
    (a u w z : Qb (𝓡 n) x) :
    D.j7 D.wX x ![a, V x, u, w, z] = 0 := by
  let W : Fin 4 → (y : M) → Qb (𝓡 n) y :=
    ![V, FiberBundle.extend (Qa ℝ (Fin n)) u,
      FiberBundle.extend (Qa ℝ (Fin n)) w,
      FiberBundle.extend (Qa ℝ (Fin n)) z]
  have hW (i : Fin 4) :
      Qp (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (W i)) x := by
    fin_cases i
    · exact hV.mdifferentiableAt (by simp)
    all_goals exact FiberBundle.mdifferentiableAt_extend (𝓡 n) _ _
  have h := D.ceT hD.1 W x hW a
  have heq : (fun y => D.wX y (fun i => W i y)) =ᶠ[𝓝 x]
      fun _ => 0 := by
    filter_upwards [aag] with y hy
    exact fiK D hD y (hsec y) hy _ _ _
  have hsum : (∑ i, D.wX x
      (Function.update (fun j => W j x) i (D.connection (W i) x a))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i
    · simpa [W, aO.wX] using
        fiK D hD x (hsec x) (hDV a) u w z
    all_goals
      simpa [W, aO.wX] using
        fiK D hD x (hsec x)
          aag.self_of_nhds _ _ _
  have ae5 : Fin.cons a (fun i => W i x) = ![a, V x, u, w, z] := by
    ext i
    fin_cases i <;> simp [W]
  rw [ae5, Poincare.aMc heq, mvfderiv_const, hsum] at h
  simpa only [zero_apply, sub_zero] using h
theorem vLN
    (D : aO g) (hD : D.adt)
    (hsec : D.ahW)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, D.e4 y (V y) (V y) = 0)
    (hDV : ∀ a, D.e4 x (D.connection V x a) (D.connection V x a) = 0)
    (a w : Qb (𝓡 n) x) :
    D.j7 D.v9 x ![a, V x, w] = 0 ∧
      D.j7 D.v9 x ![a, w, V x] = 0 ∧
      D.j7 D.v9 x ![V x, a, w] = 0 := by
  have m5 (y : M) (u : Qb (𝓡 n) y) : 0 ≤ D.e4 y u u :=
    Finset.sum_nonneg fun i _ => hsec y u (g.orthonormalBasis y i)
  have hn : ∀ᶠ y in 𝓝 x, ∀ z, D.e4 y (V y) z = 0 := by
    filter_upwards [aag] with y hy
    exact dSn D hD y (m5 y) hy
  have aFt (c d : Qb (𝓡 n) x) :
      D.j7 D.v9 x ![c, V x, d] = 0 := by
    rw [o2Q D hD V hV hn,
      dSn D hD x (m5 x) (hDV c), neg_zero]
  refine ⟨aFt a w, ?_, ?_⟩
  · rw [D.cPG hD]
    exact aFt a w
  · have hB := D.jou hD x a (V x) w
    have hzero (i) : D.j7 D.wX x
        ![g.orthonormalBasis x i, a, g.orthonormalBasis x i, w, V x] = 0 := by
      rw [D.em6 hD,
        D.dMu hD,
        vLM D hD hsec V hV aag hDV, neg_zero]
    simp only [hzero, Finset.sum_const_zero] at hB
    rw [D.cPG hD x w a (V x), aFt] at hB
    linarith
theorem o2O
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, (F.connection b).e4 y (V y) (V y) = 0)
    (u w : Qb (𝓡 n) x) :
    (F.connection b).j7 (F.connection b).v9
        x ![u, V x, w] = 0 ∧
      (F.connection b).j7 (F.connection b).v9
        x ![u, w, V x] = 0 ∧
      (F.connection b).j7 (F.connection b).v9
        x ![V x, u, w] = 0 := by
  apply vLN (F.connection b)
    (hC.acO n M (F.metric b) (F.connection b))
    (hsec b ⟨hab.le, le_rfl⟩) V hV aag
  intro c
  exact jBu hC hab F hsec V hV aag c _
theorem vLK
    (D : aO g) (hD : D.adt)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, D.e4 y (V y) (V y) = 0)
    (hDV : ∀ a, D.e4 x (D.connection V x a) (D.connection V x a) = 0)
    (fO : ∀ᶠ y in 𝓝 x, ∀ v : Qb (𝓡 n) y,
      D.e4 y v v = 0 → ∀ a w,
        D.j7 D.v9 y ![a, v, w] = 0)
    (a b w : Qb (𝓡 n) x) :
    D.j7 (D.j7 D.v9)
      x ![a, b, V x, w] = 0 := by
  let W : Fin 3 → (y : M) → Qb (𝓡 n) y :=
    ![FiberBundle.extend (Qa ℝ (Fin n)) b, V,
      FiberBundle.extend (Qa ℝ (Fin n)) w]
  have hW (i : Fin 3) :
      Qp (𝓡 n) ((𝓡 n).prod (𝓡 n)) (T% (W i)) x := by
    fin_cases i
    · exact FiberBundle.mdifferentiableAt_extend (𝓡 n) _ _
    · exact hV.mdifferentiableAt (by simp)
    · exact FiberBundle.mdifferentiableAt_extend (𝓡 n) _ _
  have h := D.ceT
    (hD.2.2.1 2 D.v9 hD.2.1) W x hW a
  have heq : (fun y => D.j7 D.v9 y
      (fun i => W i y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [aag, fO] with y hy hfy
    have aWX : (fun i => W i y) = ![W 0 y, V y, W 2 y] := by
      ext i
      fin_cases i <;> rfl
    rw [aWX]
    exact hfy (V y) hy _ _
  have hu₀ (z : Qb (𝓡 n) x) :
      Function.update (fun j => W j x) 0 z = ![z, V x, w] := by
    ext j
    fin_cases j <;> simp [W]
  have hu₁ (z : Qb (𝓡 n) x) :
      Function.update (fun j => W j x) 1 z = ![b, z, w] := by
    ext j
    fin_cases j <;> simp [W]
  have hu₂ (z : Qb (𝓡 n) x) :
      Function.update (fun j => W j x) 2 z = ![b, V x, z] := by
    ext j
    fin_cases j <;> simp [W]
  have hsum : (∑ i, D.j7 D.v9 x
      (Function.update (fun j => W j x) i (D.connection (W i) x a))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    fin_cases i
    · change D.j7 D.v9 x
        (Function.update (fun j => W j x) 0 (D.connection (W 0) x a)) = 0
      rw [hu₀]
      exact fO.self_of_nhds (V x) aag.self_of_nhds _ w
    · change D.j7 D.v9 x
        (Function.update (fun j => W j x) 1 (D.connection (W 1) x a)) = 0
      rw [hu₁]
      exact fO.self_of_nhds (D.connection V x a) (hDV a) b w
    · change D.j7 D.v9 x
        (Function.update (fun j => W j x) 2 (D.connection (W 2) x a)) = 0
      rw [hu₂]
      exact fO.self_of_nhds (V x) aag.self_of_nhds b _
  have ae5 : Fin.cons a (fun i => W i x) = ![a, b, V x, w] := by
    ext i
    fin_cases i <;> simp [W]
  rw [ae5, Poincare.aMc heq, mvfderiv_const, hsum] at h
  simpa only [zero_apply, sub_zero] using h
theorem vLO
    {J : Set ℝ} (F : bY n M J) {t : ℝ} (ht : t ∈ interior J)
    (V : (y : M) → Qb (𝓡 n) y) {x : M}
    (hV : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (hzero : ∀ u w : Qb (𝓡 n) x,
      (F.connection t).j7 (F.connection t).v9
          x ![u, V x, w] = 0 ∧
        (F.connection t).j7 (F.connection t).v9
          x ![u, w, V x] = 0 ∧
        (F.connection t).j7 (F.connection t).v9
          x ![V x, u, w] = 0) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric t).toRiemannianMetric⟩
    Qm (fun s => (F.connection s).connection V x) 0 t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let W := FiberBundle.extend (Qa ℝ (Fin n)) (V x)
  have hW := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) (V x)
  obtain ⟨A, hA, hpair⟩ := F.vLP ht x (V x)
  have a5e : A = 0 := by
    ext u
    apply ext_inner_right ℝ
    intro w
    change (F.metric t).inner x (A u) w = (F.metric t).inner x 0 w
    rw [hpair, (hzero u w).1, (hzero u w).2.2, (hzero w u).2.1]
    simp
  have heq (s : ℝ) : (F.connection s).connection V x =
      (F.connection s).connection W x +
        ((F.connection t).connection V x - (F.connection t).connection W x) := by
    have hd := (F.connection s).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp)
      (hV.mdifferentiableAt (by simp))
    have hw := (F.connection s).connection.isCovariantDerivativeOnUniv.difference_apply
      (F.connection t).connection.isCovariantDerivativeOnUniv (by simp) hW
    simp only [FiberBundle.extend_apply_self] at hw
    have hdiff := hd.symm.trans hw
    change (F.connection s).connection V x - (F.connection t).connection V x =
      (F.connection s).connection W x - (F.connection t).connection W x at hdiff
    rw [sub_eq_iff_eq_add] at hdiff
    rw [hdiff]
    abel
  rw [a5e] at hA
  exact (hA.add_const ((F.connection t).connection V x -
    (F.connection t).connection W x)).congr_of_eventuallyEq (Eventually.of_forall heq)
theorem o2R
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (V : (y : M) → Qb (𝓡 n) y)
    (hV : Qg (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (aag : ∀ t ∈ Ioc a b, ∀ x, (F.connection t).e4 x (V x) (V x) = 0) :
    ∀ t ∈ Icc a b, ∀ x, (F.connection t).connection V x =
      (F.connection b).connection V x := by
  intro t ht x
  ext u
  let v := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x
  let e := v.continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt _ _ x)
  let q : ℝ → Qa ℝ (Fin n) := fun s => e ((F.connection s).connection V x u)
  have hc : Qt q (Icc a b) := by
    intro s hs
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    exact e.continuous.continuousAt.comp_continuousWithinAt
      (((F.o2S hs (hV x)).clm_apply
        (contDiffWithinAt_const (c := u))).continuousWithinAt)
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : Qm q 0 s := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric s).toRiemannianMetric⟩
    have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc le_rfl hs.2.le
    let G := Poincare.Geometry.bY.ad8.asr F hsub
      ordConnected_Icc ⟨a, left_mem_Icc.mpr hs.1.le, s, right_mem_Icc.mpr hs.1.le, hs.1.ne⟩
    have hz := o2O hC hs.1 G
      (fun r hr => hsec r (hsub hr)) V (hV x)
      (Eventually.of_forall (aag s ⟨hs.1, hs.2.le⟩))
    have hh := vLO F
      (by simpa only [interior_Icc] using hs) V (hV x) hz
    have hv := hh.clm_apply (hasDerivAt_const s u)
    convert! e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hv using 1
    simp
  let c := (a + b) / 2
  have hc₀ : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have heq : EqOn q (fun _ => q c) (Ioo a b) := by
    intro s hs
    have hbound := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) (fun r hr => le_refl ‖(0 : Qa ℝ (Fin n))‖)
      hc₀ hs
    simpa only [norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] using hbound
  have hclosed : EqOn q (fun _ => q c) (Icc a b) :=
    heq.of_subset_closure hc continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hab.ne])
  apply e.injective
  exact (hclosed ht).trans (hclosed ⟨hab.le, le_rfl⟩).symm
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
private theorem vNi
    {P G : Type*} [Qn P] [Qv ℝ P] [FiniteDimensional ℝ P]
    [Qn G] [Qv ℝ G] [CompleteSpace G]
    (A : P → ℝ → G →L[ℝ] G) {a b : ℝ} (hab : a ≤ b)
    {U : Set P} (hU : IsOpen U)
    (hA : Qu ℝ ∞ (Function.uncurry A) (U ×ˢ Icc a b))
    (Φ : P → ℝ → G) (hterm : Qu ℝ ∞ (fun p => Φ p b) U)
    (adR : ∀ p ∈ U, ∀ t ∈ Icc a b,
      Jd (Φ p) (A p t (Φ p t)) (Icc a b) t) :
    Qu ℝ ∞ (Function.uncurry Φ) (U ×ˢ Icc a b) := by
  let A' : P → ℝ → G →L[ℝ] G := fun p t => -A p (-t)
  let Φ' : P → ℝ → G := fun p t => Φ p (-t)
  have hmap : MapsTo (fun q : P × ℝ => (q.1, -q.2))
      (U ×ˢ Icc (-b) (-a)) (U ×ˢ Icc a b) := by
    intro q hq
    exact ⟨hq.1, by constructor <;> linarith [hq.2.1, hq.2.2]⟩
  have hA' : Qu ℝ ∞ (Function.uncurry A') (U ×ˢ Icc (-b) (-a)) :=
    (hA.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn hmap).neg
  have er7 : Qu ℝ ∞ (fun p => Φ' p (-b)) U := by
    simpa only [Φ', neg_neg] using hterm
  have jkC : ∀ p ∈ U, ∀ t ∈ Icc (-b) (-a),
      Jd (Φ' p) (A' p t (Φ' p t)) (Icc (-b) (-a)) t := by
    intro p hp t ht
    have hnt : -t ∈ Icc a b := by constructor <;> linarith [ht.1, ht.2]
    have h := (adR p hp (-t) hnt).scomp t
      (hasDerivWithinAt_id t (Icc (-b) (-a))).neg
      (show MapsTo (fun s : ℝ => -s) (Icc (-b) (-a)) (Icc a b) from
        fun s hs => by constructor <;> linarith [hs.1, hs.2])
    simpa only [Φ', A', Function.comp_def, neg_smul, one_smul,
      neg_apply] using h
  have h := Frame.o3c A' (neg_le_neg hab) hU hA' Φ' er7 jkC
  have hmap' : MapsTo (fun q : P × ℝ => (q.1, -q.2))
      (U ×ˢ Icc a b) (U ×ˢ Icc (-b) (-a)) :=
    fun q hq => ⟨hq.1, neg_le_neg hq.2.2, neg_le_neg hq.2.1⟩
  simpa only [Function.comp_def, Function.uncurry_def, Φ', neg_neg] using
    h.comp (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn hmap'
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
theorem vNc
    (hab : a < b) (F : bY n M (Icc a b))
    (X : ℝ → (x : M) → Qb (𝓡 n) x)
    (hXb : Qg (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (X b)))
    (azn : letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨(F.metric b).toRiemannianMetric⟩
      ∀ x : M, ∀ t ∈ Icc a b, Jd (fun s => X s x)
        (bEC (F.connection t) x (X t x)) (Icc a b) t) :
    Qh (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M => TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.1 p.2))
      (Icc a b ×ˢ univ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩
  let E := Qa ℝ (Fin n)
  let e := extChartAt (𝓡 n) x
  let v := trivializationAt E (Qb (𝓡 n) : M → Type _) x
  let Φ : E → ℝ → E := fun z s =>
    (v (TotalSpace.mk' E (e.symm z) (X s (e.symm z)))).2
  have cbq (z : E) (hz : z ∈ e.target) : e.symm z ∈ v.baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa only [e, extChartAt_source] using e.map_target hz
  have hterm : Qu ℝ ∞ (fun z => Φ z b) e.target := by
    intro z hz
    have h := (v.contMDiffAt_iff (f := T% (X b)) (x₀ := e.symm z)
      (show TotalSpace.mk' E (e.symm z) (X b (e.symm z)) ∈ v.source from
        cbq z hz)).mp (hXb (e.symm z)) |>.2
    exact (h.comp_contMDiffWithinAt z (contMDiffOn_extChartAt_symm x z hz)).contDiffWithinAt
  have adR : ∀ z ∈ e.target, ∀ s ∈ Icc a b,
      Jd (Φ z)
        (fiN F x z s (Φ z s)) (Icc a b) s := by
    intro z hz s hs
    let y := e.symm z
    let : Qn (Qb (𝓡 n) y) := inferInstance
    let : Qv ℝ (Qb (𝓡 n) y) := inferInstance
    let c := v.continuousLinearEquivAt ℝ y (cbq z hz)
    have hc (r : ℝ) : Φ z r = c (X r y) := by
      simp only [c, Trivialization.continuousLinearEquivAt_apply, Φ, y]
    have hd := c.hasFDerivAt.comp_hasDerivWithinAt s (azn y s hs)
    have heq : fiN F x z s (Φ z s) =
        c (bEC (F.connection s) y (X s y)) := by
      dsimp only [fiN]
      rw [ContinuousLinearMap.inCoordinates_eq (cbq z hz) (cbq z hz), hc s]
      change c (bC2 F y s (c.symm (c (X s y)))) = _
      rw [c.symm_apply_apply, o2U hab F y hs]
    rw [heq]
    exact hd.congr (fun r _ => hc r) (hc s)
  have lC := vNi (fiN F x) hab.le
    (isOpen_extChartAt_target x) (lyq hab F x) Φ hterm adR
  rw [contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let S : Set (ℝ × M) := Icc a b ×ˢ e.source
  have harg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n))
      (𝓘(ℝ, Qa ℝ (Fin n)).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × M => (e p.2, p.1)) S (t, x) :=
    ((contMDiffAt_extChartAt (I := 𝓡 n) (x := x)).comp (t, x)
      contMDiffAt_snd).contMDiffWithinAt.prodMk contMDiffWithinAt_fst
  have hmap : MapsTo (fun p : ℝ × M => (e p.2, p.1)) S (e.target ×ˢ Icc a b) :=
    fun p hp => ⟨e.map_source hp.2, hp.1⟩
  have hc₀ : ContMDiffWithinAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞
      (Function.uncurry Φ) (e.target ×ˢ Icc a b) (e x, t) :=
    (lC (e x, t) ⟨mem_extChartAt_target x, ht⟩).contMDiffWithinAt
  have hc : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, E) ∞
      ((Function.uncurry Φ) ∘ (fun p : ℝ × M => (e p.2, p.1))) S (t, x) := by
    apply hc₀.comp (t, x) (f := fun p : ℝ × M => (e p.2, p.1)) _ hmap
    simpa +instances only [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] using harg
  have hS : S ∈ 𝓝[Icc a b ×ˢ univ] (t, x) := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨univ ×ˢ e.source,
      (isOpen_univ.prod (isOpen_extChartAt_source (I := 𝓡 n) x)).mem_nhds
        ⟨mem_univ _, mem_extChartAt_source x⟩, ?_⟩
    intro p hp
    exact ⟨hp.2.1, hp.1.2⟩
  apply (hc.mono_of_mem_nhdsWithin hS).congr_of_eventuallyEq
  · filter_upwards [hS] with p hp
    exact congrArg (fun y => (v (TotalSpace.mk' E y (X p.1 y))).2)
      (e.left_inv hp.2).symm
  · exact congrArg (fun y => (v (TotalSpace.mk' E y (X t y))).2)
      (e.left_inv (mem_extChartAt_source x)).symm
end PoincareMT.bY.Splitting
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aFb (F : kW.{u}) where
  topology : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    a8b
      (F.slice (F.event T hT).kQ) (F.slice T)
  effects : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    fZs (topology T hT hpost)
  children : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    l6h (topology T hT hpost) (effects T hT hpost)
  foq : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    ∀ i : Fin (topology T hT hpost).a4D,
      ∀ hi : (topology T hT hpost).kind i = .awG,
        ∀ x : ((topology T hT hpost).piece i).carrier,
          Subsingleton (FundamentalGroup
            (F.slice (F.event T hT).kQ).carrier
            ((effects T hT hpost).fZu i hi x))
structure aMw
    (F : kW.{u}) (T : ℝ)
    (W : aFb F) where
  bhj : T ∈ F.vO
  component : ∀ s : Set.Icc (0 : ℝ) T,
    aAY (F.slice s.1)
  afN : Set.Icc (0 : ℝ) T ⊆ F.vO
  lG : Finset ℝ
  esH : (↑lG : Set ℝ) =
    F.lG ∩ Set.Icc 0 T
  bhi : ∀ (a b : Set.Icc (0 : ℝ) T) (_hab : a.1 < b.1)
      (_hdisjoint : Disjoint F.lG (Set.Ioc a.1 b.1)),
      Qy (𝓡 3) (𝓡 3)
        (component a).carrier.carrier (component b).carrier.carrier ∞
  jAd : ∀ (a b : Set.Icc (0 : ℝ) T)
      (hab : a.1 < b.1)
      (hdisjoint : Disjoint F.lG (Set.Ioc a.1 b.1)),
      ∀ x,
        (component b).inclusion
            ((bhi a b hab hdisjoint) x) =
          (F.am3 a.1 b.1 hab
            (fun _u hu => afN ⟨a.2.1.trans hu.1, hu.2.trans b.2.2⟩)
            hdisjoint).transport
            ⟨a.1, ⟨le_rfl, hab.le⟩⟩
            ⟨b.1, ⟨hab.le, le_rfl⟩⟩
            ((component a).inclusion x)
  eV2 : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      Fin (W.topology s.1 hs hpost).a4D
  jW6 : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      (W.topology s.1 hs hpost).kind
          (eV2 s hs hpost) = .awG
  l6o : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      (Set.range (component s).inclusion =
        (W.topology s.1 hs hpost).bA8
          (eV2 s hs hpost)) ∧
      (W.topology s.1 hs hpost).bA8
          (eV2 s hs hpost) =
        connectedComponent
          ((W.children s.1 hs hpost).l6i
            (eV2 s hs hpost)
            (jW6 s hs hpost))
  x8b : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      (F.event s.1 hs).kQ ∈ F.vO
  x8c : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      ∃ e : Qy (𝓡 3) (𝓡 3)
          ((W.topology s.1 hs hpost).piece
            (eV2 s hs hpost)).carrier
          (component s).carrier.carrier ∞,
        (∀ y,
          (component s).inclusion (e y) =
            ((W.topology s.1 hs hpost).awG
              (eV2 s hs hpost)
              (jW6 s hs hpost)).map y)
  pUt : ∀ (s : Set.Icc (0 : ℝ) T)
      (hs : s.1 ∈ F.lG)
      (hpost : Nonempty (F.slice s.1).carrier),
      letI := hpost
      ∃ x : (component ⟨(F.event s.1 hs).kQ,
          ⟨(F.event s.1 hs).ayz,
            (F.event s.1 hs).ag9.le.trans s.2.2⟩⟩).carrier.carrier,
        (component ⟨(F.event s.1 hs).kQ,
          ⟨(F.event s.1 hs).ayz,
            (F.event s.1 hs).ag9.le.trans s.2.2⟩⟩).inclusion x ∈
            interior (F.event s.1 hs).acu ∧
        (F.event s.1 hs).abT.map
            ((component ⟨(F.event s.1 hs).kQ,
              ⟨(F.event s.1 hs).ayz,
                (F.event s.1 hs).ag9.le.trans s.2.2⟩⟩).inclusion x) ∈
          Set.range (component s).inclusion
  pUu :
    izY F T component
  x8d :
    Nonempty (l6n F T component pUu)
structure cRb (F : kW.{u})
    (W : aFb F) where
  dBm : aAY (F.slice 0)
  x8e : Set.range dBm.inclusion = Set.univ
  cAs : ∀ (T : ℝ) (_hT : T ∈ F.vO)
      (_x : (F.slice T).carrier),
      aMw F T W
  jzC : ∀ (T : ℝ) (hT : T ∈ F.vO)
      (x : (F.slice T).carrier),
      (cAs T hT x).component
          ⟨0, le_rfl, F.ao7 hT⟩ = dBm
  pUv : ∀ (T : ℝ) (hT : T ∈ F.vO)
      (x : (F.slice T).carrier),
      x ∈ Set.range
        ((cAs T hT x).component
          ⟨T, ⟨F.ao7 hT, le_rfl⟩⟩).inclusion
  pUw : ∀ (T : ℝ) (hT : T ∈ F.vO),
    ∃ n : ℕ, ∃ paths : Fin n → aMw F T W,
      ∀ x : (F.slice T).carrier,
        ∃ i : Fin n,
          x ∈ Set.range
            ((paths i).component
              ⟨T, ⟨F.ao7 hT, le_rfl⟩⟩).inclusion
  x8f : ∀ H : ℝ, 0 ≤ H →
    (F.lG ∩ Set.Icc 0 H).Finite
structure dBn (F : kW.{u})
    (L : bIG F) where
  witness : aFb F
  l6p : ∀ (T : ℝ) (hT : T ∈ F.lG)
      (hpost : Nonempty (F.slice T).carrier),
    letI := hpost
    witness.topology T hT hpost =
      (Classical.choice (L.fZt T hT)).conclusion
  aNP : cRb F witness
  jzE : ∀ (t : ℝ), t ∈ F.vO →
    ∀ C : aAY (F.slice t),
      SimplyConnectedSpace C.carrier.carrier
end PoincareMT
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem x8V
    {g₀ : k5} (D : ayb.{u} g₀)
    (T : ℝ) (hT : T ∈ D.flow.lG)
    [Nonempty (D.flow.slice T).carrier]
    (parent : aAY (D.flow.slice (D.flow.event T hT).kQ))
    (child : aAY (D.flow.slice T)) :
    IsOpen {x | parent.inclusion x ∈ interior (D.flow.event T hT).acu ∧
      (D.flow.event T hT).abT.map (parent.inclusion x) ∈
        Set.range child.inclusion} := by
  have hret := (D.flow.event T hT).abT.agA.continuousOn.mono
    (interior_subset (s := (D.flow.event T hT).acu))
  exact (hret.isOpen_inter_preimage isOpen_interior
    child.bSV.isOpen_range).preimage parent.aBh.continuous
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem ivJ {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    closure (N.awn b) = N.carrier \ N.j9.region b N.epsilon⁻¹ := by
  rw [closure_eq_self_union_frontier, N.iry hb hb']
  ext x
  constructor
  · rintro (hx | ⟨z, hz, rfl⟩)
    · refine ⟨N.dpX b hx, ?_⟩
      intro he
      rcases hx with hx | hx
      · rw [N.al8] at hx
        exact hx.2 he.1
      · exact (not_lt_of_ge hx.2.2.le) he.2.1
    · have hzB : z.2 = b := hz.2
      have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
        simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
      refine ⟨N.aoh (N.j9.a4z hzN), ?_⟩
      intro he
      have hlt := he.2.1
      rw [N.j9.cnq hzN, hzB] at hlt
      exact (lt_irrefl b) hlt
  · rintro ⟨hx, hnot⟩
    by_cases he : x ∈ N.j9.carrier
    · have hz := (N.j9.aa3 x he).2
      rw [N.afa] at hz
      have hle : (N.j9.dD x).2 ≤ b :=
        le_of_not_gt (fun h => hnot ⟨he, h, hz.2⟩)
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inl (Or.inr ⟨he, hz.1, hlt⟩)
      · exact Or.inr ⟨N.j9.dD x, ⟨mem_univ _, heq⟩,
          N.j9.aif he⟩
    · exact Or.inl (Or.inl (N.al8 ▸ ⟨hx, he⟩))
theorem pIB {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)) ⊆
      closure (N.j9.region b N.epsilon⁻¹) := by
  rintro x ⟨z, hz, rfl⟩
  have hzB : z.2 = b := hz.2
  have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
  have bxJ : z ∈ closure (univ ×ˢ Ioo b N.epsilon⁻¹) := by
    rw [closure_prod_eq, closure_univ, closure_Ioo hb'.ne]
    exact ⟨mem_univ _, by rw [hzB]; exact ⟨le_rfl, hb'.le⟩⟩
  have hcont := N.j9.acz.continuousOn.continuousAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hzN⟩)
  have hcl := hcont.continuousWithinAt.mem_closure_image bxJ
  rw [← N.j9.cnr
    (by simpa only [N.afa] using hb.le) (by rw [N.afa])] at hcl
  exact hcl
theorem jTx {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    interior (closure (N.awn b)) = N.awn b := by
  apply Subset.antisymm
  · intro x hx
    have an3 := interior_subset hx
    rw [closure_eq_self_union_frontier,
      N.iry hb hb'] at an3
    rcases an3 with hxV | hxS
    · exact hxV
    · have bL9 := pIB N hb hb' hxS
      obtain ⟨y, hy, eSv⟩ := mem_closure_iff.mp bL9 _ isOpen_interior hx
      have hyK := interior_subset hy
      rw [ivJ N hb hb'] at hyK
      exact (hyK.2 eSv).elim
  · exact interior_maximal subset_closure (N.cuR hb hb')
theorem lXd {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    frontier (closure (N.awn b)) =
      N.j9.cO '' (univ ×ˢ ({b} : Set ℝ)) := by
  rw [frontier, closure_closure, jTx N hb hb']
  have h := N.iry hb hb'
  rwa [frontier, (N.cuR hb hb').interior_eq] at h
theorem xuC {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    Qs (closure (N.awn b)) ∧
      closure (N.awn b) ⊆ N.carrier ∧
      N.core ⊆ interior (closure (N.awn b)) := by
  have hcompact := N.ewe hb hb'
  refine ⟨hcompact.1, hcompact.2, ?_⟩
  rw [jTx N hb hb']
  exact fun _ hx => Or.inl (interior_subset (N.ar6 ▸ hx))
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
theorem jTc
    {E : Type*} [Qn E] [Qv ℝ E]
    {f g : E → ℝ} {x : E} (hf : Qo ℝ ∞ f x)
    (hg : Qo ℝ ∞ g x) (lambda mu : ℝ) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => lambda * f y - mu * g y) x‖ ≤
      |lambda| * ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖ +
        |lambda - mu| * ‖iteratedFDeriv ℝ j g x‖ := by
  let L : ℝ →L[ℝ] ℝ := lambda • ContinuousLinearMap.id ℝ ℝ
  let K : ℝ →L[ℝ] ℝ := (lambda - mu) • ContinuousLinearMap.id ℝ ℝ
  have hL : Qo ℝ ∞ (L ∘ (fun y => f y - g y)) x :=
    L.contDiff.contDiffAt.comp x (hf.sub hg)
  have hK : Qo ℝ ∞ (K ∘ g) x := K.contDiff.contDiffAt.comp x hg
  have heq : (fun y => lambda * f y - mu * g y) =
      L ∘ (fun y => f y - g y) + K ∘ g := by
    funext y
    change lambda * f y - mu * g y = lambda * (f y - g y) + (lambda - mu) * g y
    ring
  rw [heq, iteratedFDeriv_add_apply
    (hL.of_le (by exact_mod_cast le_top)) (hK.of_le (by exact_mod_cast le_top))]
  apply (norm_add_le _ _).trans
  have hLn : ‖L‖ = |lambda| := by simp [L, norm_smul, Real.norm_eq_abs]
  have hKn : ‖K‖ = |lambda - mu| := by simp [K, norm_smul, Real.norm_eq_abs]
  simpa only [hLn, hKn] using add_le_add
    (L.norm_iteratedFDeriv_comp_left (hf.sub hg) (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞))
    (K.norm_iteratedFDeriv_comp_left hg (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞))
theorem xvF
    {M : Type u} [Qc M] [Qd E₃ M]
    [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
    (N : d9 g) (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP g N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ ≤ D := by
  obtain ⟨A, _, hA⟩ := irF m
  obtain ⟨B, _, hB⟩ := jPH 0 m
  let lambda := N.scale⁻¹ ^ 2
  let T : abl := fun z v w =>
    lambda * oP g N.cO z v w
  let C := A * Real.sqrt (N.epsilon ^ 2 / (1 / 2 : ℝ) ^ (2 + m)) + B
  refine ⟨max 1 (|lambda⁻¹| * C), le_max_left _ _, ?_⟩
  intro q z hz j hj i l
  have aaY : lambda ≠ 0 := pow_ne_zero _ (inv_ne_zero N.iO.ne')
  have hcenter : (0, z) ∈ (chartAt E₂ q).target ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    refine ⟨?_, hz⟩
    simpa only [aVm] using (chartAt E₂ q).map_source (mem_chart_source E₂ q)
  have hT : Qo ℝ ∞ (fun y =>
      vh T (chartAt E₂ q) y i l) (0, z) :=
    (N.aj0.close.1 q i l).contDiffAt
      (((chartAt E₂ q).open_target.prod isOpen_Ioo).mem_nhds hcenter)
  have hG : Qo ℝ ∞ (fun y => ab6 0 (chartAt E₂ q) y i l) (0, z) :=
    (dT4 0 q i l).contDiffAt
  have yJ := hA N.epsilon T N.aj0.close hm q z hz j hj i l
  have hsub : iteratedFDeriv ℝ j (fun y =>
      vh T (chartAt E₂ q) y i l -
        ab6 0 (chartAt E₂ q) y i l) (0, z) =
      iteratedFDeriv ℝ j (fun y =>
        vh T (chartAt E₂ q) y i l) (0, z) -
      iteratedFDeriv ℝ j (fun y => ab6 0 (chartAt E₂ q) y i l) (0, z) :=
    iteratedFDeriv_sub_apply (hT.of_le (by exact_mod_cast le_top))
      (hG.of_le (by exact_mod_cast le_top))
  rw [aVm, hsub] at yJ
  have hnorm : ‖iteratedFDeriv ℝ j (fun y =>
      vh T (chartAt E₂ q) y i l) (0, z)‖ ≤ C :=
    (norm_le_norm_sub_add _ _).trans (add_le_add yJ (hB q z j hj i l))
  let L : ℝ →L[ℝ] ℝ := lambda⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have heq : (fun y =>
      vh (oP g N.cO)
        (chartAt E₂ q) y i l) = L ∘ (fun y =>
          vh T (chartAt E₂ q) y i l) := by
    funext y
    change _ = lambda⁻¹ * (lambda * _)
    rw [← mul_assoc, inv_mul_cancel₀ aaY, one_mul]
    rfl
  rw [heq]
  have hLn : ‖L‖ = |lambda⁻¹| := by simp [L, norm_smul, Real.norm_eq_abs]
  have nQ := L.norm_iteratedFDeriv_comp_left hT (by exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)
  rw [hLn] at nQ
  exact (nQ.trans (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _))).trans (le_max_right _ _)
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t : ℝ} (ht : t ∈ H.generalized.interval)
noncomputable def xlG
    (U : Set (F.slice t).carrier) (hU : U ⊆ range (H.history.forward t ht)) :
    (H.history.forward t ht ⁻¹' U) ≃ₜ U := by
  classical
  exact {
  toFun x := ⟨H.history.forward t ht x.val, x.property⟩
  invFun y := ⟨H.history.inverse t ht y.val, by
    change H.history.forward t ht (H.history.inverse t ht y.val) ∈ U
    rw [H.history.z7 t ht (hU y.property)]
    exact y.property⟩
  left_inv x := Subtype.ext (H.history.tA t ht x.val)
  right_inv y := Subtype.ext (H.history.z7 t ht (hU y.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (H.history.aa6 t ht).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (H.history.yF t ht).continuousOn.comp_continuous
      continuous_subtype_val (fun y : U => hU y.property)
  }
theorem xlH
    {V : Set e8} (hV : IsOpen V)
    (c : e8 → (F.slice t).carrier)
    (hc : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c V)
    (himage : MapsTo c V (range (H.history.forward t ht)))
    (z : e8) (hz : z ∈ V)
    (v w : Qb ((𝓡 2).prod 𝓘(ℝ, ℝ)) z) :
    oP (H.generalized.metric t) (H.history.inverse t ht ∘ c) z v w =
      oP (F.metric t) c z v w := by
  let k := H.history.inverse t ht ∘ c
  have hk : Qh ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k V :=
    (H.history.yF t ht).comp hc himage
  have hfk : (H.history.forward t ht ∘ k) =ᶠ[𝓝 z] c := by
    filter_upwards [hV.mem_nhds hz] with q hq
    exact H.history.z7 t ht (himage hq)
  have hf := (H.history.aa6 t ht).mdifferentiable (by simp) (k z)
  have hkd := ((hk.mdifferentiableOn (by simp)) z hz).mdifferentiableAt (hV.mem_nhds hz)
  have hderiv : (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) (k z)).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) k z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) c z := by
    rw [← mfderiv_comp z hf hkd]
    exact hfk.mfderiv_eq
  unfold oP
  change (H.generalized.metric t).inner (k z) _ _ = _
  rw [← H.history.amg t ht (k z)]
  change (F.metric t).inner (H.history.forward t ht (k z))
    (((mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) (k z)).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) k z)) v)
    (((mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) (k z)).comp
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) k z)) w) = _
  rw [hderiv]
  have hpoint : H.history.forward t ht (k z) = c z := hfk.eq_of_nhds
  rw [hpoint]
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {W : al9 F}
  (H : apc W)
theorem lVu
    {C : l5.{u}} {t scale a : ℝ} {U : Set C.carrier}
    (ht : t ∈ H.generalized.interval)
    (e : rJ F C t scale (Ioc a 0) U)
    (s : ℝ) (hs : s ∈ Ioc a 0) : t + s / scale ∈ H.generalized.interval := by
  rw [H.aPg]
  apply W.aJd.out W.zero_mem (H.aPg ▸ ht)
  refine ⟨F.ao7 (e.afN (mem_image_of_mem _ hs)), ?_⟩
  exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 e.iO.le)
theorem xlC
    {C : l5.{u}} {t scale a : ℝ} {U : Set C.carrier}
    (ht : t ∈ H.generalized.interval) (hU : IsOpen U)
    (e : rJ F C t scale (Ioc a 0) U) :
    ∃ d : abI H.generalized C t scale (Ioc a 0) U,
      (∀ s hs x, x ∈ U → H.history.forward (t + s / scale)
        (lVu H ht e s hs) (d.forward s hs x) =
          e.forward s hs x) ∧
      (∀ s hs x, x ∈ U → ∀ v w : Qb (𝓡 3) x,
        d.abL s hs x v w = e.abL s hs x v w) :=
  H.cJP C t scale (Ioc a 0) U hU
    (lVu H ht e) e
    (fun _ hs => e.lVs hs)
variable {t origin scale : ℝ} (ht : t ∈ H.generalized.interval)
  {J : Set ℝ} (U : Set (F.slice t).carrier)
  (d : abI H.generalized (F.slice t) origin scale J U)
noncomputable def lVt :
    abI H.generalized (H.generalized.slice t) origin scale J
      (H.history.forward t ht ⁻¹' U) := by
  have hmaps : MapsTo (H.history.forward t ht) (H.history.forward t ht ⁻¹' U) U :=
    fun _ hx => hx
  have himage (s : ℝ) (hs : s ∈ J) :
      (d.forward s hs ∘ H.history.forward t ht) '' (H.history.forward t ht ⁻¹' U) ⊆
        d.forward s hs '' U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨H.history.forward t ht x, hx, rfl⟩
  refine {
    iO := d.iO
    forward := fun s hs => d.forward s hs ∘ H.history.forward t ht
    inverse := fun s hs => H.history.inverse t ht ∘ d.inverse s hs
    aa6 := fun s hs => (d.aa6 s hs).comp
      (H.history.aa6 t ht).contMDiffOn hmaps
    yF := ?_
    tA := ?_
    z7 := ?_
    embedding := ?_
    aAZ := fun s hs x hx => d.aAZ s hs _ hx
  }
  · intro s hs
    apply (H.history.yF t ht).comp
      ((d.yF s hs).mono (himage s hs))
    rintro _ ⟨x, hx, rfl⟩
    change d.inverse s hs (d.forward s hs (H.history.forward t ht x)) ∈
      range (H.history.forward t ht)
    rw [d.tA s hs hx]
    exact mem_range_self x
  · intro s hs x hx
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, H.history.tA t ht x]
  · rintro s hs _ ⟨x, hx, rfl⟩
    dsimp only [Function.comp_apply]
    rw [d.tA s hs hx, H.history.tA t ht x]
  · exact d.embedding.comp (Topology.IsEmbedding.id.prodMap
      ((H.history.az5 t ht).isEmbedding.restrict hmaps))
theorem pEg (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) (x : (H.generalized.slice t).carrier)
    (hx : H.history.forward t ht x ∈ U) (v w : Qb (𝓡 3) x) :
    (lVt H ht U d).abL s hs x v w =
      d.abL s hs (H.history.forward t ht x)
        (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) x v)
        (mfderiv (𝓡 3) (𝓡 3) (H.history.forward t ht) x w) := by
  have hd := ((d.aa6 s hs).mdifferentiableOn (by simp) _ hx).mdifferentiableAt
    (hU.mem_nhds hx)
  have hf := (H.history.aa6 t ht).mdifferentiable (by simp) x
  change scale * (H.generalized.metric (origin + s / scale)).inner _
    (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs ∘ H.history.forward t ht) x v)
    (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs ∘ H.history.forward t ht) x w) = _
  rw [mfderiv_comp x hd hf]
  rfl
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xOj
    {n : ℕ} {ι : Type*} [Nonempty ι] {P : ι → Type*} {N : Type*}
    [∀ i, Qc (P i)] [Qc N]
    [∀ i, Qd (Qa ℝ (Fin n)) (P i)]
    [Qd (Qa ℝ (Fin n)) N]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [Qe (𝓡 n) ∞ N]
    {J : Set ℝ} (F : ∀ i, bY n (P i) J) {t0 : ℝ} (ht0 : t0 ∈ J)
    (q : ∀ i, P i → N)
    (hq : ∀ i, Jc (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinv : ∀ t ∈ J, ∀ i j (x : P i) (y : P j), q i x = q j y →
      ∀ (a b : Qb (𝓡 n) x) (c d : Qb (𝓡 n) y),
        mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (q j) y c →
        mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (q j) y d →
        ((F i).metric t).inner x a b = ((F j).metric t).inner y c d) :
    ∃ G : bY n N J,
      ∀ t ∈ J, ∀ i (x : P i) (a b : Qb (𝓡 n) x),
        ((F i).metric t).inner x a b = (G.metric t).inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
  classical
  have hex : ∀ t : J, ∃! g : RiemannianMetric n N,
      ∀ i (x : P i) (a b : Qb (𝓡 n) x),
        ((F i).metric t).inner x a b = g.inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
    intro t
    exact eoe
      (fun i => (F i).metric t) q hq hcover (hinv t t.property)
  choose gs hgs _huniq using hex
  let g : ℝ → RiemannianMetric n N :=
    fun t => if ht : t ∈ J then gs ⟨t, ht⟩ else gs ⟨t0, ht0⟩
  have hpres : ∀ t ∈ J, ∀ i (x : P i) (a b : Qb (𝓡 n) x),
      ((F i).metric t).inner x a b = (g t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
    intro t ht i x a b
    simpa only [g, dif_pos ht] using hgs ⟨t, ht⟩ i x a b
  have hg : RiemannianMetric.ahF g J :=
    gHz (fun i => (F i).metric) g
      (fun i => (F i).smooth) q hq hcover hpres
  let D0 : aO (g t0) := (g t0).eJE
    (fun i => (F i).metric t0) (fun i => (F i).connection t0) q
    (fun i => (hq i).contMDiff)
    (fun i x => ⟨(hq i x).mfderivToContinuousLinearEquiv (by simp), rfl⟩)
    (hpres t0 ht0) hcover
  obtain ⟨G, hG⟩ := bY.gHA F g hg
    t0 D0 q hq hcover hpres
  refine ⟨G, ?_⟩
  rw [hG]
  exact hpres
end PoincareMT.je
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xML
    {α : Type*} {l : Filter α} [l.NeBot] {n : ℕ}
    {M : α → Type*} [∀ k, Qc (M k)]
    [∀ k, Qd (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qe (𝓡 n) ∞ (M k)]
    {g : ∀ k, RiemannianMetric n (M k)} (D : ∀ k, aO (g k))
    (φ : ∀ k, Qa ℝ (Fin n) → M k)
    {h : RiemannianMetric n (Qa ℝ (Fin n))}
    (Dh : aO h)
    (x : α → Qa ℝ (Fin n)) (y : Qa ℝ (Fin n))
    (hφ : ∀ᶠ k in l, ∀ᶠ z in 𝓝 (x k),
      Qj (𝓡 n) (𝓡 n) ∞ (φ k) z ∧
        Function.Injective (mfderiv (𝓡 n) (𝓡 n) (φ k) z))
    (qO : ∀ r : ℕ, r ≤ 2 → ∀ a b : Fin n,
      Tendsto (fun k ↦ iteratedFDeriv ℝ r (fun z ↦
        (g k).c7 (φ k) z
          (EuclideanSpace.basisFun (Fin n) ℝ a)
          (EuclideanSpace.basisFun (Fin n) ℝ b)) (x k)) l
        (𝓝 (iteratedFDeriv ℝ r (fun z ↦
          h.inner z (EuclideanSpace.basisFun (Fin n) ℝ a)
            (EuclideanSpace.basisFun (Fin n) ℝ b)) y))) :
    Tendsto (fun k ↦ (D k).iQ (φ k (x k))) l
      (𝓝 (Dh.iQ y)) := by
  exact aO.fYz
    D φ Dh x y hφ qO
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.je
theorem xLY
    {H : ENNReal} {t rho : ℝ} (ht : t ≤ 0) (_hrho : 0 < rho)
    (acR : t - rho ^ 2 ∈ acV H) :
    ∃ T : ℝ, 0 < T ∧ ENNReal.ofReal T < H ∧
      Icc (t - rho ^ 2) t ⊆ Ioc (-T) 0 := by
  obtain ⟨T, _, nW, tW⟩ := ENNReal.lt_iff_exists_real_btwn.mp acR.2
  have hT : 0 < T := ENNReal.ofReal_pos.mp (zero_le.trans_lt nW)
  have hlt : -(t - rho ^ 2) < T :=
    (ENNReal.ofReal_lt_ofReal_iff hT).mp nW
  refine ⟨T, hT, tW, ?_⟩
  intro s hs
  exact ⟨by linarith [hs.1], hs.2.trans ht⟩
theorem xLX
    {M : Type*} [Qc M] [T3Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (p : M) {R r : ℝ} (hr : 0 < r) (hRr : R < r) :
    closure (g.ball p R) ⊆ g.ball p r := by
  let : PseudoEMetricSpace M := g.btQ
  have hclosed : IsClosed {x : M | g.edist p x ≤ ENNReal.ofReal R} :=
    isClosed_le (continuous_const.edist continuous_id) continuous_const
  have hsubset : closure (g.ball p R) ⊆ {x : M | g.edist p x ≤ ENNReal.ofReal R} :=
    closure_minimal (fun x (hx : x ∈ g.ball p R) =>
      show g.edist p x ≤ ENNReal.ofReal R from
        (show g.edist p x < ENNReal.ofReal R from hx).le) hclosed
  intro x hx
  exact (hsubset hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hRr)
theorem xLZ
    {S : aew.{u}} {J : Set ℝ}
    (G : ab9 S J) (rho : ℝ) {r0 : ℝ} (hr0 : 0 < r0) :
    ∀ᶠ k : ℕ in atTop, rho / Real.sqrt (S.scale (G.subsequence k)) ≤ r0 := by
  have hQ : Tendsto (fun k => S.scale (G.subsequence k)) atTop atTop :=
    S.bts.comp G.ahP.tendsto_atTop
  have hzero : Tendsto (fun k => rho / Real.sqrt (S.scale (G.subsequence k)))
      atTop (𝓝 0) := (Real.tendsto_sqrt_atTop.comp hQ).const_div_atTop rho
  exact (hzero.eventually (Iio_mem_nhds hr0)).mono (fun _ hk => hk.le)
theorem xL3
    {Q lambda rho kappa : ℝ} (hQ : 0 < Q) (aaY : 0 < lambda)
    {W V : ENNReal}
    (nW : ENNReal.ofReal (kappa * (rho / Real.sqrt Q) ^ 3) ≤ W)
    (apz : W ≤ ENNReal.ofReal (1 / (lambda * Real.sqrt Q)) ^ 3 * V) :
    ENNReal.ofReal (kappa * lambda ^ 3 * rho ^ 3) ≤ V := by
  have hroot : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hprod : 0 < lambda * Real.sqrt Q := mul_pos aaY hroot
  have hcancel : ENNReal.ofReal (lambda * Real.sqrt Q) ^ 3 *
      ENNReal.ofReal (1 / (lambda * Real.sqrt Q)) ^ 3 = 1 := by
    rw [← mul_pow, ← ENNReal.ofReal_mul hprod.le]
    simp only [mul_one_div_cancel hprod.ne', ENNReal.ofReal_one, one_pow]
  have heq : ENNReal.ofReal (lambda * Real.sqrt Q) ^ 3 *
      ENNReal.ofReal (kappa * (rho / Real.sqrt Q) ^ 3) =
      ENNReal.ofReal (kappa * lambda ^ 3 * rho ^ 3) := by
    rw [← ENNReal.ofReal_pow hprod.le, ← ENNReal.ofReal_mul (pow_nonneg hprod.le 3)]
    congr 1
    field_simp
  have hb := mul_le_mul_right (nW.trans apz)
    (ENNReal.ofReal (lambda * Real.sqrt Q) ^ 3)
  rwa [heq, ← mul_assoc, hcancel, one_mul] at hb
end PoincareMT.je
end
section
open Set Filter
open scoped Topology
namespace PoincareMT.Proofs.je
theorem xJc {tau B : ℝ} (kB : 0 < tau) (hB : 0 ≤ B) :
    ∃ rho : ℝ, 0 < rho ∧ rho ^ 2 ≤ tau ∧ B ≤ rho⁻¹ ^ 2 := by
  let rho := min (Real.sqrt tau) (1 / Real.sqrt (B + 1))
  have hroot : 0 < Real.sqrt (B + 1) := Real.sqrt_pos.mpr (by linarith)
  have jD : 0 < rho := lt_min (Real.sqrt_pos.mpr kB) (div_pos zero_lt_one hroot)
  have htime : rho ^ 2 ≤ tau := by
    have hle : rho ≤ Real.sqrt tau := min_le_left _ _
    nlinarith [Real.sq_sqrt kB.le, Real.sqrt_nonneg tau]
  have cQ : rho ≤ 1 / Real.sqrt (B + 1) := min_le_right _ _
  have hinv : Real.sqrt (B + 1) ≤ rho⁻¹ := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr hroot) jD).mpr (by simpa only [one_div] using cQ)
  refine ⟨rho, jD, htime, ?_⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ B + 1 by linarith), sq_nonneg (rho⁻¹)]
theorem xLH {rho epsilon Q : ℝ}
    (jD : 0 < rho) (hepsilon : 0 < epsilon) (hQ : 0 < Q)
    (abo : (rho / epsilon) ^ 2 ≤ Q) :
    rho / Real.sqrt Q ≤ epsilon := by
  have yT : rho / epsilon ≤ Real.sqrt Q := by
    have h := Real.sqrt_le_sqrt abo
    simpa only [Real.sqrt_sq (div_pos jD hepsilon).le] using h
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hQ)).2
  have h := (div_le_iff₀ hepsilon).mp yT
  nlinarith
theorem xJf {rho epsilon : ℝ}
    (jD : 0 < rho) (hepsilon : 0 < epsilon) (Q : ℕ → ℝ)
    (hQ : Tendsto Q atTop atTop) :
    ∀ᶠ n in atTop, 0 < Q n ∧ rho / Real.sqrt (Q n) ≤ epsilon := by
  filter_upwards [hQ.eventually (eventually_ge_atTop ((rho / epsilon) ^ 2))] with n hn
  have hpos : 0 < Q n := (sq_pos_of_pos (div_pos jD hepsilon)).trans_le hn
  exact ⟨hpos, xLH jD hepsilon hpos hn⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.Proofs.je
theorem xJl
    (P : avd.{u} 3)
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T3Space M] [SecondCountableTopology M] [Qi M] [Ql M]
    {b T : ℝ} (hbt : b < T) (F : bY 3 M (Icc b T)) :
    ∃ G : bY 3 M (Icc 0 1), ∀ s : ℝ,
      (∀ x (v w : Qb (𝓡 3) x),
        (G.metric s).inner x v w =
          (T - b)⁻¹ * (F.metric (b + (T - b) * s)).inner x v w) ∧
      (∀ x, (G.connection s).aF x =
        (T - b) * (F.connection (b + (T - b) * s)).aF x) ∧
      (∀ x, (G.connection s).iQ x =
        (T - b) * (F.connection (b + (T - b) * s)).iQ x) ∧
      (∀ x r, (G.metric s).ball x (r / Real.sqrt (T - b)) =
        (F.metric (b + (T - b) * s)).ball x r) ∧
      ∀ E : Set M, m7 (G.metric s) E =
        ENNReal.ofReal ((Real.sqrt (T - b))⁻¹ ^ 3) *
          m7 (F.metric (b + (T - b) * s)) E := by
  have hd : 0 < T - b := sub_pos.mpr hbt
  let I : mO := ⟨Icc b T, ordConnected_Icc, F.nontrivial⟩
  obtain ⟨R⟩ := P.a4h M I F (T - b)⁻¹ (inv_pos.mpr hd) b
  have hsub : Icc (0 : ℝ) 1 ⊆
      (alD (T - b)⁻¹ (inv_pos.mpr hd) b I).domain := by
    intro s hs
    rw [a4i]
    change b + s / (T - b)⁻¹ ∈ Icc b T
    rw [div_inv_eq_mul]
    constructor <;> nlinarith [hs.1, hs.2]
  let G := Poincare.Geometry.bY.ad8.asr R.flow hsub
    ordConnected_Icc (show (Icc (0 : ℝ) 1).Nontrivial from
      ⟨0, by norm_num, 1, by norm_num, by norm_num⟩)
  have atI (s : ℝ) : aI5
      (F.metric (b + (T - b) * s)) (G.metric s)
      (Diffeomorph.refl (𝓡 3) M ∞) (T - b)⁻¹ := by
    simpa only [G, Poincare.Geometry.bY.ad8.asr,
      am6, div_inv_eq_mul, mul_comm] using R.ctA s
  have xg : Real.rpow (T - b)⁻¹ ((3 : ℝ) / 2) =
      (Real.sqrt (T - b))⁻¹ ^ 3 := by
    rw [Real.rpow_eq_pow, Real.rpow_div_two_eq_sqrt (3 : ℝ) (inv_pos.mpr hd).le]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by rfl, Real.rpow_natCast, Real.sqrt_inv]
  refine ⟨G, fun s => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x v w
    simpa only [G, Poincare.Geometry.bY.ad8.asr,
      am6, div_inv_eq_mul, mul_comm] using R.ahN s x v w
  · intro x
    simpa only [Diffeomorph.coe_refl, id_eq, div_inv_eq_mul, mul_comm] using
      (atI s).scalar_eq (F.connection (b + (T - b) * s)) (G.connection s) x
  · intro x
    simpa only [Diffeomorph.coe_refl, id_eq, div_inv_eq_mul, mul_comm] using
      (atI s).bEU (F.connection (b + (T - b) * s)) (G.connection s) x
  · intro x r
    have hb := (atI s).ceW x r
    simpa only [Diffeomorph.coe_refl, image_id, image_id', id_eq, Real.sqrt_inv,
      div_eq_mul_inv, mul_comm] using hb.symm
  · intro E
    have hv := (atI s).b4V E
    simpa only [Diffeomorph.coe_refl, image_id, Nat.cast_ofNat, xg] using hv
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Gluing
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
theorem xrJ
    {n : ℕ} {ι : Type*} [Finite ι] [Nonempty ι]
    {P : ι → Type*} {N : Type*}
    [∀ i, Qc (P i)] [Qc N]
    [∀ i, Qd (Qa ℝ (Fin n)) (P i)]
    [Qd (Qa ℝ (Fin n)) N]
    [∀ i, Qe (𝓡 n) ∞ (P i)] [Qe (𝓡 n) ∞ N]
    (tau : ι → ℝ) (kB : ∀ i, 0 < tau i)
    (F : ∀ i, bY n (P i) (Icc (-tau i) 0))
    (q : ∀ i, P i → N)
    (hq : ∀ i, Jc (𝓡 n) (𝓡 n) ∞ (q i))
    (hcover : ∀ y, ∃ i x, q i x = y)
    (hinv : ∀ i j t, t ∈ Icc (-tau i) 0 → t ∈ Icc (-tau j) 0 →
      ∀ (x : P i) (y : P j), q i x = q j y →
      ∀ (a b : Qb (𝓡 n) x) (c d : Qb (𝓡 n) y),
        mfderiv (𝓡 n) (𝓡 n) (q i) x a = mfderiv (𝓡 n) (𝓡 n) (q j) y c →
        mfderiv (𝓡 n) (𝓡 n) (q i) x b = mfderiv (𝓡 n) (𝓡 n) (q j) y d →
        ((F i).metric t).inner x a b = ((F j).metric t).inner y c d)
    (g0 : RiemannianMetric n N)
    (yP : ∀ i (x : P i) (a b : Qb (𝓡 n) x),
      ((F i).metric 0).inner x a b = g0.inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b)) :
    ∃ delta : ℝ, 0 < delta ∧ (∀ i, delta < tau i) ∧
      ∃ G : bY n N (Icc (-delta) 0), G.metric 0 = g0 ∧
        ∀ t ∈ Icc (-delta) 0, ∀ i (x : P i) (a b : TangentSpace (𝓡 n) x),
          ((F i).metric t).inner x a b = (G.metric t).inner (q i x)
            (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
            (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty tau
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun i _ => kB i)
  have hmi (i : ι) : m ≤ tau i := Finset.inf'_le tau (Finset.mem_univ i)
  let delta : ℝ := m / 2
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hdt (i : ι) : delta < tau i := by dsimp [delta]; linarith [hmi i]
  let J : Set ℝ := Icc (-delta) 0
  have hJ (i : ι) : J ⊆ Icc (-tau i) 0 := by
    intro t ht
    exact ⟨(neg_le_neg (hdt i).le).trans ht.1, ht.2⟩
  have hzero : 0 ∈ J := ⟨neg_nonpos.mpr hd.le, le_rfl⟩
  let d6b : ∀ i, bY n (P i) J := fun i => {
    metric := (F i).metric
    connection := (F i).connection
    interval := ordConnected_Icc
    nontrivial := ⟨-delta, ⟨le_rfl, neg_nonpos.mpr hd.le⟩,
      0, hzero, (neg_lt_zero.mpr hd).ne⟩
    smooth := (F i).smooth.mono (prod_mono (hJ i) subset_rfl)
    equation := fun t ht x a b => ((F i).equation t (hJ i ht) x a b).mono (hJ i) }
  have hex : ∀ t : J, ∃! gN : RiemannianMetric n N,
      ∀ i (x : P i) (a b : Qb (𝓡 n) x),
        ((F i).metric t).inner x a b = gN.inner (q i x)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
          (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
    intro t
    exact eoe
      (fun i => (F i).metric t) q hq hcover
      (fun i j => hinv i j t (hJ i t.property) (hJ j t.property))
  choose gs hgs huniq using hex
  let gN : ℝ → RiemannianMetric n N :=
    fun t => if ht : t ∈ J then gs ⟨t, ht⟩ else g0
  have hpres : ∀ t ∈ J, ∀ i (x : P i) (a b : Qb (𝓡 n) x),
      ((F i).metric t).inner x a b = (gN t).inner (q i x)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x a)
        (mfderiv (𝓡 n) (𝓡 n) (q i) x b) := by
    intro t ht i x a b
    simp only [gN, dif_pos ht]
    exact hgs ⟨t, ht⟩ i x a b
  have hgN : RiemannianMetric.ahF gN J :=
    gHz (fun i => (d6b i).metric) gN
      (fun i => (d6b i).smooth) q hq hcover hpres
  have aLD : gN 0 = g0 := by
    simp only [gN, dif_pos hzero]
    exact (huniq ⟨0, hzero⟩ g0 yP).symm
  let D0 : aO g0 := g0.eJE
    (fun i => (F i).metric 0) (fun i => (F i).connection 0) q
    (fun i => (hq i).contMDiff)
    (fun i x => ⟨(hq i x).mfderivToContinuousLinearEquiv (by simp), rfl⟩)
    yP hcover
  obtain ⟨G, hG⟩ := bY.gHA d6b gN hgN
    0 (D0.dkL (gN 0)) q hq hcover hpres
  refine ⟨delta, hd, hdt, G, ?_, ?_⟩
  · rw [hG]
    exact aLD
  · rw [hG]
    exact hpres
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ} (g : ℝ → RiemannianMetric n M) (D : ∀ t, aO (g t))
  (hg : RiemannianMetric.ahF g J)
  (ahM : J.OrdConnected) (hnontrivial : J.Nontrivial)
  (bVO : ∀ t ∈ interior J, ∀ (x : M) (v w : Qb (𝓡 n) x),
    Qm (fun s => (g s).inner x v w) (-2 * (D t).e4 x v w) t)
include hg ahM hnontrivial bVO
theorem xrF :
    ∀ t ∈ J, ∀ (x : M) (v w : Qb (𝓡 n) x),
      Jd (fun s => (g s).inner x v w) (-2 * (D t).e4 x v w) J t := by
  have hconvex : Convex ℝ J := ahM.convex
  have hne : (interior J).Nonempty :=
    hconvex.nontrivial_iff_nonempty_interior.mp hnontrivial
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hconvex hne
  have hdense : J ⊆ closure (interior J) := by
    rw [hconvex.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  intro t ht x v w
  have hm : Qu ℝ ∞ (fun s => (g s).inner x v w) J :=
    fun s hs => hg.dQ6 hs x v w
  have lU : EqOn (derivWithin (fun s => (g s).inner x v w) J)
      (fun s => -2 * (D s).e4 x v w) (interior J) := by
    intro s hs
    exact (bVO s hs x v w).hasDerivWithinAt.derivWithin (hJ s (interior_subset hs))
  have heq := lU.of_subset_closure
    (hm.continuousOn_derivWithin hJ (by simp))
    (continuousOn_const.mul (xrG hg D x v w))
    interior_subset hdense
  exact ((hm t ht).differentiableWithinAt (by simp)).hasDerivWithinAt.congr_deriv (heq ht)
theorem xrH :
    ∃ F : bY n M J, F.metric = g := by
  exact ⟨{
    metric := g
    connection := D
    interval := ahM
    nontrivial := hnontrivial
    smooth := hg
    equation := xrF g D hg ahM hnontrivial bVO }, rfl⟩
end PoincareMT.je
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T) (i : Fin E.w6)
  (C : aAY (slice T))
noncomputable def drj :
    (E.ah7 i).output.carrier → C.carrier.carrier :=
  C.inverse ∘ E.atJ i
theorem yw9
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion)
    (x : (E.ah7 i).output.carrier) :
    C.inclusion (drj E i C x) = E.atJ i x := by
  obtain ⟨y, hy⟩ := hC (Set.mem_range_self x)
  change C.inclusion (C.inverse (E.atJ i x)) = E.atJ i x
  rw [← hy, C.tA]
theorem p2M
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion) :
    Qg (𝓡 3) (𝓡 3) ∞ (drj E i C) := by
  apply contMDiffOn_univ.mp
  exact C.yF.comp (E.bJh i).contMDiffOn
    (fun x _ => hC (Set.mem_range_self x))
theorem yxa
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion)
    (gC : RiemannianMetric 3 C.carrier.carrier)
    (hpull : ∀ x v w, (metric T).inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = gC.inner x v w)
    (x : (E.ah7 i).output.carrier) (v w : Qb (𝓡 3) x) :
    gC.inner (drj E i C x)
      (mfderiv (𝓡 3) (𝓡 3) (drj E i C) x v)
      (mfderiv (𝓡 3) (𝓡 3) (drj E i C) x w) =
        (E.ah7 i).metric.inner x v w := by
  have heq : C.inclusion ∘ drj E i C = E.atJ i :=
    funext (yw9 E i C hC)
  calc
    _ = (metric T).inner ((C.inclusion ∘ drj E i C) x)
        (mfderiv (𝓡 3) (𝓡 3) (C.inclusion ∘ drj E i C) x v)
        (mfderiv (𝓡 3) (𝓡 3) (C.inclusion ∘ drj E i C) x w) := by
      rw [mfderiv_comp x (C.aBh.mdifferentiable (by simp) _)
        ((p2M E i C hC).mdifferentiable (by simp) x)]
      exact (hpull _ _ _).symm
    _ = _ := by
      rw [heq]
      exact E.chj i x v w
theorem yxb
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion)
    (gC : RiemannianMetric 3 C.carrier.carrier)
    (hpull : ∀ x v w, (metric T).inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = gC.inner x v w)
    (x y : (E.ah7 i).output.carrier) :
    gC.edist (drj E i C x) (drj E i C y) ≤
      (E.ah7 i).metric.edist x y := by
  have hb := p2I (E.ah7 i).metric gC
    (C := 1) zero_lt_one (p2M E i C hC)
    (fun z v => by
      rw [yxa E i C hC gC hpull]
      simp) x y
  simpa using hb
theorem ytU
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion)
    (gC : RiemannianMetric 3 C.carrier.carrier)
    (hpull : ∀ x v w, (metric T).inner (C.inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) C.inclusion x w) = gC.inner x v w)
    (x : E.terminal.carrier) (hx : x ∈ (E.vP i).b9.carrier)
    (y : E.terminal.carrier) (hy : y ∈ (E.vP i).b9.carrier) :
    gC.edist (drj E i C ((E.ah7 i).collapse x))
      (drj E i C ((E.ah7 i).collapse y)) ≤
        adk E.ani (E.vP i).b9.carrier x y :=
  (yxb E i C hC gC hpull _ _).trans
    ((E.ah7 i).pBo x hx y hy)
end PoincareMT.au6
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u v
namespace PoincareMT.au6.Transport
variable {X : Type u} {Y : Type v} [Qc X] [Qc Y]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qd (Qa ℝ (Fin 3)) Y]
  [Qe (𝓡 3) ∞ X] [Qe (𝓡 3) ∞ Y] [RegularSpace Y]
theorem yvn
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 Y)
    (f : X → Y) {C : ℝ} (hC : 0 < C)
    (hlocal : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      h.edist (f y) (f z) ≤ ENNReal.ofReal C * g.edist y z)
    (x y : X) : h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  have hopen : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U,
        h.edist (f y) (f z) ≤ ENNReal.ofReal C * g.edist y z := by
    intro x
    obtain ⟨U, hUx, hU⟩ := hlocal x
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hUx
    exact ⟨V, hVo, hxV, fun y hy z hz => hU y (hVU hy) z (hVU hz)⟩
  choose U hUo hxU hUb using hopen
  apply au6.mbg g h U hUo
    (fun z => ⟨z, hxU z⟩) f hC
  intro i γ a b hab hγ hγU
  exact (hUb i (γ a) (hγU ⟨le_rfl, hab⟩) (γ b) (hγU ⟨hab, le_rfl⟩)).trans
    (mul_le_mul' le_rfl (adY.fmL g hab hγ))
end PoincareMT.au6.Transport
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
local notation "E" => D.flow.event T hT
structure p10 where
  caps : Set (Fin (E).w6)
  root : Set I.parent.carrier.carrier
  p15 : IsClosed root
  c2l : I.retained = interior root
  outward : caps → Set I.parent.carrier.carrier
  p2a : ∀ i, IsOpen (outward i)
  iBX : ∀ i, Disjoint (outward i) root
  mbo : Pairwise (fun i j => Disjoint (outward i) (outward j))
  cover : root ∪ ⋃ i, outward i = Set.univ
  mbm : frontier root = ⋃ i : caps, ch7 E i.1 I.parent
  jZk : ∀ i : caps,
    cCM E i.1 I.parent (-((E).vP i.1).b9.epsilon⁻¹) 0 ⊆ root
  mbn : ∀ i : caps,
    cCM E i.1 I.parent 0 ((E).vP i.1).b9.epsilon⁻¹ ⊆ outward i
  iBY : ∀ i : caps,
    Set.range ((E).atJ i.1) ⊆ Set.range I.child.inclusion
end PoincareMT.au6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
def yur
    (f : I.parent.carrier.carrier → I.child.carrier.carrier)
    (K : Set (D.flow.slice (D.flow.event T hT).kQ).carrier)
    (U : Set I.parent.carrier.carrier) : Prop :=
  (∃ y, Set.EqOn f (fun _ => y) U) ∨
    (Set.MapsTo I.parent.inclusion U K ∧
      (U ⊆ I.retained ∨
        ∃ i : Fin (D.flow.event T hT).w6,
          Set.range ((D.flow.event T hT).atJ i) ⊆ Set.range I.child.inclusion ∧
          Set.MapsTo ((D.flow.event T hT).aaA.map ∘ I.parent.inclusion)
            U ((D.flow.event T hT).vP i).b9.carrier ∧
          Set.EqOn f (fun x => I.child.inverse
            ((D.flow.event T hT).atJ i
              (((D.flow.event T hT).ah7 i).collapse
                ((D.flow.event T hT).aaA.map (I.parent.inclusion x))))) U))
structure jZh where
  map : ContinuousMap I.parent.carrier.carrier I.child.carrier.carrier
  c3r : ∀ x ∈ I.retained,
    I.child.inclusion (map x) = (D.flow.event T hT).abT.map
      (I.parent.inclusion x)
  iBT : ∀ x ∉ I.retained,
    ∃ i : Fin (D.flow.event T hT).w6,
      I.child.inclusion (map x) ∈ ((D.flow.event T hT).caps i).carrier
  control : Set (D.flow.slice (D.flow.event T hT).kQ).carrier
  p1U : Qs control
  jZi : control ⊆ (D.flow.event T hT).aBF
  p1Q : ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ yur I map control U
end PoincareMT.au6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6
section b2y
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
noncomputable def aRt : I.parent.carrier.carrier → I.child.carrier.carrier :=
  fun x => I.child.inverse ((D.flow.event T hT).abT.map (I.parent.inclusion x))
theorem iBV {x : I.parent.carrier.carrier} (hx : x ∈ I.retained) :
    I.child.inclusion (aRt I x) =
      (D.flow.event T hT).abT.map (I.parent.inclusion x) := by
  obtain ⟨y, hy⟩ := I.iz0 x hx
  rw [aRt, ← hy, I.child.tA]
theorem iAT :
    Qh (𝓡 3) (𝓡 3) ∞ (aRt I) I.retained := by
  have hpre : I.retained ⊆
      interior (I.parent.inclusion ⁻¹' (D.flow.event T hT).acu) := by
    apply interior_maximal
    · intro x hx
      change I.parent.inclusion x ∈ (D.flow.event T hT).acu
      exact interior_subset (I.bUc x hx)
    · exact I.dFA
  have hs : Qh (𝓡 3) (𝓡 3) ∞
      ((D.flow.event T hT).abT.map ∘ I.parent.inclusion) I.retained :=
    (D.flow.event T hT).abT.agA.comp
      (I.parent.aBh.contMDiffOn (s := I.retained))
      (fun x hx => interior_subset (hpre hx))
  exact I.child.yF.comp hs (fun x hx => I.iz0 x hx)
theorem l8J (x : I.parent.carrier.carrier) (hx : x ∈ I.retained)
    (v w : Qb (𝓡 3) x) :
    I.bSW.inner (aRt I x)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I) x v)
      (mfderiv (𝓡 3) (𝓡 3) (aRt I) x w) =
      (D.flow.event T hT).ani.inner
        ((D.flow.event T hT).aaA.map (I.parent.inclusion x))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x w)) := by
  have hret := ((D.flow.event T hT).abT.agA
    (I.parent.inclusion x) (interior_subset (I.bUc x hx))).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (I.bUc x hx))
  have hmap := ((iAT I) x hx).contMDiffAt
    (I.dFA.mem_nhds hx)
  have heq : (I.child.inclusion ∘ aRt I) =ᶠ[𝓝 x]
      ((D.flow.event T hT).abT.map ∘ I.parent.inclusion) := by
    filter_upwards [I.dFA.mem_nhds hx] with y hy
    exact iBV I hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x (I.child.aBh.mdifferentiable (by simp) _)
      (hmap.mdifferentiableAt (by simp)),
    mfderiv_comp x (hret.mdifferentiableAt (by simp))
      (I.parent.aBh.mdifferentiable (by simp) _)] at hd
  have hv := congrArg (fun L => L v) hd
  have hw := congrArg (fun L => L w) hd
  simp only [ContinuousLinearMap.comp_apply] at hv hw
  erw [← I.jAf, iBV I hx, hv, hw]
  exact (D.flow.event T hT).bTJ (I.parent.inclusion x)
    (interior_subset (I.bUc x hx)) _ _
theorem mbh
    {f : I.parent.carrier.carrier → I.child.carrier.carrier}
    (hf : ∀ x ∈ I.retained, I.child.inclusion (f x) =
      (D.flow.event T hT).abT.map (I.parent.inclusion x)) :
    Set.EqOn f (aRt I) I.retained := by
  intro x hx
  exact I.child.bSV.injective
    ((hf x hx).trans (iBV I hx).symm)
theorem p1S
    {f : I.parent.carrier.carrier → I.child.carrier.carrier}
    (hf : ∀ x ∈ I.retained, I.child.inclusion (f x) =
      (D.flow.event T hT).abT.map (I.parent.inclusion x)) :
    Qh (𝓡 3) (𝓡 3) ∞ f I.retained := by
  exact (iAT I).congr (mbh I hf)
end b2y
section Local
variable {g₀ : k5} {K : agd}
  {P : aEX} {slice : ℝ → l5.{u}}
  {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
  (E : amG g₀ K P slice metric T)
theorem jZj {x : (slice E.kQ).carrier}
    (hx : x ∈ E.acu) : E.abT.map x ∈ E.at5 := by
  have h : E.abT.map x ∈ E.abT.map '' E.acu :=
    ⟨x, hx, rfl⟩
  rwa [E.abT.aoi] at h
theorem p1V {y : (slice T).carrier}
    (hy : y ∈ E.at5) : E.abT.inverse y ∈ E.acu := by
  have h : E.abT.inverse y ∈ E.abT.inverse '' E.at5 :=
    ⟨y, hy, rfl⟩
  rwa [E.abT.axZ] at h
noncomputable def afnt : E.acu ≃ₜ E.at5 where
  toFun x := ⟨E.abT.map x,
    jZj E x.property⟩
  invFun y := ⟨E.abT.inverse y,
    p1V E y.property⟩
  left_inv x := Subtype.ext (E.abT.tA x.property)
  right_inv y := Subtype.ext (E.abT.z7 y.property)
  continuous_toFun := E.abT.agA.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := E.abT.yF.continuousOn.domRestrict.subtype_mk _
theorem mbi (i : Fin E.w6) :
    E.aaA.inverse '' (E.vP i).b9.lK ⊆ E.acu := by
  intro x hx
  apply E.bq8.isClosed.frontier_subset
  rw [E.bm0]
  exact Set.mem_iUnion.mpr ⟨i, hx⟩
theorem ytZ (i : Fin E.w6) :
    IsConnected (E.vP i).b9.lK := by
  let N := (E.vP i).b9
  have hpos : 0 < N.epsilon⁻¹ := inv_pos.mpr N.epsilon_pos
  let mbj : Set.Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
    ⟨0, neg_lt_zero.mpr hpos, hpos⟩
  let f : aZ → E.terminal.carrier :=
    fun theta => (N.coordinate (theta, mbj)).val
  have hf : Qq f := continuous_subtype_val.comp
    (N.coordinate.continuous.comp (continuous_id.prodMk continuous_const))
  haveI : Jb aZ := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : Qa ℝ (Fin 3)) zero_le_one)
  have hset : Set.range f = N.lK := by
    rw [N.amF]
    ext x
    constructor
    · rintro ⟨theta, rfl⟩
      exact ⟨(theta, 0), ⟨Set.mem_univ _, rfl⟩,
        (N.cO_eq (theta, mbj)).symm⟩
    · rintro ⟨⟨theta, s⟩, hs, himage⟩
      have hs0 : s = 0 := hs.2
      subst s
      exact ⟨theta, (N.cO_eq (theta, mbj)).trans himage⟩
  rw [← hset]
  exact isConnected_range hf
theorem p1W (i : Fin E.w6) :
    IsConnected (E.aaA.inverse '' (E.vP i).b9.lK) := by
  exact (ytZ E i).image E.aaA.inverse
    (E.aaA.yF.continuousOn.mono (Set.subset_univ _))
theorem p1X (i : Fin E.w6) :
    IsConnected (frontier (E.caps i).carrier) := by
  rw [← E.cJp i]
  exact (p1W E i).image E.abT.map
    (E.abT.agA.continuousOn.mono (mbi E i))
theorem p1Y (i : Fin E.w6)
    {x : (slice E.kQ).carrier} (hx : x ∈ E.acu) :
    E.abT.map x ∈ (E.caps i).carrier ↔
      x ∈ E.aaA.inverse '' (E.vP i).b9.lK := by
  constructor
  · intro hcap
    have hpost : E.abT.map x ∈ E.at5 :=
      jZj E hx
    have fq : E.abT.map x ∈ frontier (E.caps i).carrier := by
      rw [← E.bTK i]
      exact ⟨hpost, hcap⟩
    rw [← E.cJp i] at fq
    obtain ⟨y, hy, hyx⟩ := fq
    have heq := congrArg E.abT.inverse hyx
    rw [E.abT.tA (mbi E i hy),
      E.abT.tA hx] at heq
    exact heq ▸ hy
  · intro aaW
    apply (E.caps i).cBG.isClosed.frontier_subset
    rw [← E.cJp i]
    exact ⟨x, aaW, rfl⟩
theorem yt1 {x : (slice E.kQ).carrier}
    (hx : x ∈ interior E.acu) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) E.abT.map x) := by
  have hmaps : Set.MapsTo E.abT.map (interior E.acu) E.at5 := by
    intro y hy
    exact jZj E (interior_subset hy)
  have hf := ((E.abT.agA x (interior_subset hx)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hx)).mdifferentiableAt (by simp)
  have hg := (E.abT.yF _ (hmaps hx)).mdifferentiableWithinAt (by simp)
  have hc := (hg.hasMFDerivWithinAt.comp x
    (hf.hasMFDerivAt.hasMFDerivWithinAt (s := interior E.acu)) hmaps).hasMFDerivAt
      (isOpen_interior.mem_nhds hx)
  have heq : E.abT.inverse ∘ E.abT.map =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact E.abT.tA (interior_subset hy)
  have hd := hc.mfderiv
  rw [heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3), mfderiv_id] at hd
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) E.abT.map x) := by
    intro v w hvw
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at hv hw
    exact hv.trans ((congrArg _ hvw).trans hw.symm)
  letI : FiniteDimensional ℝ (Qb (𝓡 3) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : (slice E.kQ).carrier → Type _) x
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡 3) (𝓡 3) E.abT.map x).toLinearMap) rfl).mp hinj⟩
theorem yt2 {U : Set (slice E.kQ).carrier}
    (hU : IsOpen U) (hsub : U ⊆ interior E.acu) :
    IsOpen (E.abT.map '' U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hs := (E.abT.agA x (interior_subset (hsub hx))).contMDiffAt
    (mem_interior_iff_mem_nhds.mp (hsub hx))
  rw [← Poincare.bVy hs
    (yt1 E (hsub hx))]
  exact Filter.image_mem_map (hU.mem_nhds hx)
noncomputable def ch6 (i : Fin E.w6) :
    (slice E.kQ).carrier → (slice T).carrier :=
  fun x => E.atJ i ((E.ah7 i).collapse (E.aaA.map x))
theorem yt3 (i : Fin E.w6) :
    Qt (ch6 E i)
      (E.aBF ∩ E.aaA.map ⁻¹' (E.vP i).b9.carrier) := by
  exact (E.bJh i).continuous.comp_continuousOn
    ((E.ah7 i).jRW.comp
      (E.aaA.agA.continuousOn.mono Set.inter_subset_left)
      (fun _ hx => hx.2))
theorem yt4 (i : Fin E.w6)
    {x : (slice E.kQ).carrier} (hx : x ∈ E.aBF)
    (hn : E.aaA.map x ∈
      (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0) :
    ch6 E i x = E.abT.map x := by
  exact (E.cJr i _ hn).trans
    (congrArg E.abT.map (E.aaA.tA hx))
theorem yt5 (i : Fin E.w6)
    {x : (slice E.kQ).carrier}
    (hx : E.aaA.map x ∈
      (E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹) :
    ch6 E i x ∈ (E.caps i).carrier := by
  rw [← E.b6F i]
  exact ⟨_, (E.ah7 i).pBr ⟨_, hx, rfl⟩, rfl⟩
theorem yt6 (i : Fin E.w6)
    {x : (slice E.kQ).carrier}
    (hx : E.aaA.map x ∈ (E.vP i).b9.lK) :
    ch6 E i x ∈ (E.caps i).carrier := by
  rw [← E.b6F i]
  refine ⟨_, frontier_subset_closure ?_, rfl⟩
  rw [← (E.ah7 i).bTK]
  exact ⟨_, hx, rfl⟩
theorem yt7 (i : Fin E.w6) :
    ∃ b : ℝ, 0 < b ∧ b < (E.vP i).b9.epsilon⁻¹ ∧
      ∀ x : (slice E.kQ).carrier,
        E.aaA.map x ∈ (E.vP i).b9.carrier →
        b ≤ ((E.vP i).b9.dD (E.aaA.map x)).2 →
        ch6 E i x = (E.caps i).tip := by
  obtain ⟨b, hb, fo7, htail⟩ := (E.ah7 i).pBs
  refine ⟨b, hb, fo7, fun x hx hs => ?_⟩
  dsimp only [ch6]
  rw [htail _ hx hs, E.cSN]
theorem p1Z (i : Fin E.w6)
    (C : aAY (slice T))
    (nZ : ∃ z, E.atJ i z ∈ Set.range C.inclusion) :
    Set.range (E.atJ i) ⊆ Set.range C.inclusion := by
  obtain ⟨e⟩ := (E.ah7 i).gGO
  haveI : Jb (ULift.{u} cZ) :=
    (Homeomorph.ulift : ULift.{u} cZ ≃ₜ cZ).connectedSpace_iff.mpr
      inferInstance
  haveI : Jb (E.ah7 i).output.carrier :=
    e.connectedSpace_iff.mpr inferInstance
  obtain ⟨z, hz⟩ := nZ
  have hsub := (isConnected_range (E.bJh i).continuous).subset_connectedComponent
    (Set.mem_range_self z)
  rw [C.cRh] at hz ⊢
  exact hsub.trans (by rw [connectedComponent_eq hz])
theorem yt8 (i : Fin E.w6)
    (C : aAY (slice T))
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion) :
    (E.caps i).carrier ⊆ Set.range C.inclusion := by
  rw [← E.b6F i]
  exact (Set.image_subset_range _ _).trans hC
theorem yt9 (i : Fin E.w6)
    (C : aAY (slice T))
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion) :
    (E.caps i).tip ∈ Set.range C.inclusion := by
  rw [← E.cSN i]
  exact hC (Set.mem_range_self _)
noncomputable def f0s (i : Fin E.w6)
    (C : aAY (slice T)) :
    (slice E.kQ).carrier → C.carrier.carrier :=
  C.inverse ∘ ch6 E i
theorem yua (i : Fin E.w6)
    (C : aAY (slice T))
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion)
    (x : (slice E.kQ).carrier) :
    C.inclusion (f0s E i C x) = ch6 E i x := by
  obtain ⟨y, hy⟩ := hC (Set.mem_range_self
    ((E.ah7 i).collapse (E.aaA.map x)))
  change C.inclusion (C.inverse (ch6 E i x)) = ch6 E i x
  change C.inclusion y = ch6 E i x at hy
  rw [← hy, C.tA]
theorem yub (i : Fin E.w6)
    (C : aAY (slice T))
    (hC : Set.range (E.atJ i) ⊆ Set.range C.inclusion) :
    Qt (f0s E i C)
      (E.aBF ∩ E.aaA.map ⁻¹' (E.vP i).b9.carrier) := by
  apply C.yF.continuousOn.comp (yt3 E i)
  intro x _
  exact hC (Set.mem_range_self _)
theorem yuc (i : Fin E.w6)
    (C : aAY (slice T))
    {x : (slice E.kQ).carrier} (hx : x ∈ E.aBF)
    (hn : E.aaA.map x ∈
      (E.vP i).b9.region (-(E.vP i).b9.epsilon⁻¹) 0) :
    f0s E i C x = C.inverse (E.abT.map x) :=
  congrArg C.inverse (yt4 E i hx hn)
end Local
section Extension
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  (I : dVw D T hT)
theorem yud :
    IsOpen (I.child.inclusion '' aRt I '' I.retained) := by
  rw [Set.image_image]
  have heq : Set.EqOn (I.child.inclusion ∘ aRt I)
      ((D.flow.event T hT).abT.map ∘ I.parent.inclusion) I.retained :=
    fun _ hx => iBV I hx
  change IsOpen ((I.child.inclusion ∘ aRt I) '' I.retained)
  rw [heq.image_eq, Set.image_comp]
  apply yt2 (D.flow.event T hT)
    (I.parent.bSV.isOpenMap _ I.dFA)
  rintro _ ⟨x, hx, rfl⟩
  exact I.bUc x hx
theorem ytY
    {f : I.parent.carrier.carrier → I.child.carrier.carrier}
    (hf : ∀ x ∈ I.retained, I.child.inclusion (f x) =
      (D.flow.event T hT).abT.map (I.parent.inclusion x)) :
    IsOpen (I.child.inclusion '' f '' I.retained) := by
  rw [(mbh I hf).image_eq]
  exact yud I
theorem p1T
    {f : I.parent.carrier.carrier → I.child.carrier.carrier}
    (hf : ∀ x ∈ I.retained, I.child.inclusion (f x) =
      (D.flow.event T hT).abT.map (I.parent.inclusion x))
    (x : I.parent.carrier.carrier) (hx : x ∈ I.retained)
    (v w : Qb (𝓡 3) x) :
    I.bSW.inner (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) =
      (D.flow.event T hT).ani.inner
        ((D.flow.event T hT).aaA.map (I.parent.inclusion x))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x v))
        (mfderiv (𝓡 3) (𝓡 3) (D.flow.event T hT).aaA.map
          (I.parent.inclusion x) (mfderiv (𝓡 3) (𝓡 3) I.parent.inclusion x w)) := by
  have heq : f =ᶠ[𝓝 x] aRt I := by
    filter_upwards [I.dFA.mem_nhds hx] with y hy
    exact mbh I hf hy
  rw [heq.eq_of_nhds, heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)]
  exact l8J I x hx v w
end Extension
end PoincareMT.au6
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure d7N
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (T : ℝ) (hT : T ∈ D.flow.lG)
    [Nonempty (D.flow.slice T).carrier]
    extends dVw D T hT where
  gxa : SimplyConnectedSpace parent.carrier.carrier
  fNj : SimplyConnectedSpace child.carrier.carrier
  fZw :
    dq6 parent.carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ
structure gw9
    {g₀ : k5} {D : ayb.{u} g₀}
    {T : ℝ} {hT : T ∈ D.flow.lG}
    [Nonempty (D.flow.slice T).carrier]
    (I : d7N D T hT) where
  comparison : fo6 I.todVw
  mbf :
    dq6 I.child.carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ
  degree_one : ∀ z : dq6 I.parent.carrier.carrier,
    mbf (dri comparison.map z) =
      I.fZw z
  lkk : ∃ e : ContinuousMap.HomotopyEquiv
    I.parent.carrier.carrier I.child.carrier.carrier,
    e.toFun = comparison.map
  lkl : Function.Bijective
    (aBg (n := 3) comparison.map comparison.based)
  oM9 : ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧
    ∀ t : ℝ, T - d < t → t < T →
      ∃ f : ContinuousMap I.parent.carrier.carrier I.child.carrier.carrier,
        Qg (𝓡 3) (𝓡 3) ∞ f ∧
        (∃ hbase : f I.parent.basepoint = comparison.da0,
          ∀ alpha, aBg (n := 3) f hbase alpha =
            aBg comparison.map comparison.based alpha) ∧
        ContinuousMap.Homotopic f comparison.map ∧
        (∀ x y, I.bSW.edist (f x) (f y) ≤
          ENNReal.ofReal (1 + eta) * (I.cAu t).edist x y) ∧
        (∀ z : dq6 I.parent.carrier.carrier,
          mbf (dri f z) =
            I.fZw z)
structure aRf
    {g₀ : k5}
    (D : ayb.{u} g₀)
    (K : aO9 D) where
  transport : ∀ (T : ℝ) (hT : T ∈ D.flow.lG)
      [Nonempty (D.flow.slice T).carrier],
      ∀ I : d7N D T hT,
        ∀ hdelta : D.flow.parameters.delta T < bST
          D.flow.aj5,
          ∀ hh : D.flow.parameters.h T < bSU
            D.flow.aj5,
          Nonempty {O : gw9 I //
            O.comparison = Classical.choice
              (K.comparison T hT I.todVw hdelta hh)}
end PoincareMT
end
section
open Function Set Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal unitInterval Bundle
namespace PoincareMT.au6.Transport
section ywn
variable {M E A : Type*} [Qc M] [T2Space M]
  [Qn E] [Qv ℝ E] [Qc A]
noncomputable def byz (e : Qf M E) (f : E → E) : M → M :=
  b9c e e.source id (fun x => f (e x) - e x)
theorem gKO (e : Qf M E) (f : E → E)
    {x : M} (hx : x ∈ e.source) : byz e f x = e.symm (f (e x)) := by
  rw [byz, c7K e e.source id _ hx]
  congr 1
  dsimp only [id_eq]
  abel
theorem p2E (e : Qf M E) (f : E → E)
    {x : M} (hx : x ∉ e.source) : byz e f x = x := by
  simp [byz, b9c, hx]
theorem p2F (e : Qf M E) {f : E → E} {K : Set E}
    (hfix : ∀ z ∉ K, f z = z) {x : M} (hx : x ∉ e.symm '' K) :
    byz e f x = x := by
  by_cases hxs : x ∈ e.source
  · have hex : e x ∉ K := fun h => hx ⟨e x, h, e.left_inv hxs⟩
    rw [gKO e f hxs, hfix _ hex, e.left_inv hxs]
  · exact p2E e f hxs
theorem p2G (e : Qf M E)
    {f : E → E} {K : Set E} (hK : Qs K) (hKe : K ⊆ e.target)
    (hfix : ∀ z ∉ K, f z = z) {x : M} (hx : x ∉ e.symm '' K) :
    byz e f =ᶠ[𝓝 x] id := by
  have hc : Qs (e.symm '' K) :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact p2F e hfix hy
theorem p2H (e : Qf M E)
    {F : A → E → E} (hF : Qq (uncurry F))
    {K : Set E} (hK : Qs K) (hKe : K ⊆ e.target)
    (hrange : ∀ a, MapsTo (F a) e.target e.target)
    (hfix : ∀ a z, z ∉ K → F a z = z) :
    Qq (fun p : A × M => byz e (F p.1) p.2) := by
  have hc : Qs (e.symm '' K) :=
    hK.image_of_continuousOn (e.continuousOn_symm.mono hKe)
  have himage : e.symm '' K ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hKe hz)
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, x⟩
  by_cases hx : x ∈ e.source
  · have jU : ContinuousAt (fun p : A × M => F p.1 (e p.2)) (a, x) :=
      hF.continuousAt.comp (f := fun p : A × M => (p.1, e p.2))
        (continuous_fst.continuousAt.prodMk
          ((e.continuousAt hx).comp continuous_snd.continuousAt))
    apply ((e.continuousAt_symm (hrange a (e.map_source hx))).comp
      (f := fun p : A × M => F p.1 (e p.2)) jU).congr_of_eventuallyEq
    filter_upwards [(e.open_source.preimage continuous_snd).mem_nhds hx] with p hp
    exact gKO e (F p.1) hp
  · have hxK : x ∉ e.symm '' K := fun h => hx (himage h)
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [(hc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hxK] with p hp
    exact p2F e (hfix p.1) hp
theorem ywo (e : Qf M E) {f : E → E}
    (hf : Qq f) {K : Set E} (hK : Qs K) (hKe : K ⊆ e.target)
    (hrange : MapsTo f e.target e.target) (hfix : ∀ z ∉ K, f z = z) :
    Qq (byz e f) := by
  have hc := p2H (A := Unit) e
    (F := fun _ => f) (hf.comp continuous_snd) hK hKe (fun _ => hrange) (fun _ => hfix)
  exact hc.comp
    ((continuous_const : Qq (fun _ : M => Unit.unit)).prodMk continuous_id)
noncomputable def ywp (e : Qf M E)
    {f : C(E, E)} (H : (ContinuousMap.id E).Homotopy f)
    {K : Set E} (hK : Qs K) (hKe : K ⊆ e.target)
    (hrange : ∀ t : unitInterval, MapsTo (fun z => H (t, z)) e.target e.target)
    (hfix : ∀ (t : unitInterval) z, z ∉ K → H (t, z) = z) :
    (ContinuousMap.id M).Homotopy
      ⟨byz e f, ywo e f.continuous hK hKe
        (by intro z hz; simpa only [H.apply_one] using (hrange 1 hz))
        (by intro z hz; simpa only [H.apply_one] using (hfix 1 z hz))⟩ where
  toFun p := byz e (fun z => H (p.1, z)) p.2
  continuous_toFun := p2H e (F := fun t z => H (t, z))
    H.continuous hK hKe hrange hfix
  map_zero_left x := by
    change byz e (fun z => H (0, z)) x = x
    by_cases hx : x ∈ e.source
    · rw [gKO e _ hx, H.apply_zero]
      exact e.left_inv hx
    · exact p2E e _ hx
  map_one_left x := by
    change byz e (fun z => H (1, z)) x = byz e f x
    congr 1
    funext z
    exact H.apply_one z
end ywn
section ywq
variable {M E H : Type*} [Qc M] [T2Space M]
  [Qn E] [Qv ℝ E] [Qc H] [Qd H M]
  {J : ModelWithCorners ℝ E H}
theorem ywr (e : Qf M E) {f : E → E}
    (hf : Qw ℝ ∞ f)
    (he : Qh J 𝓘(ℝ, E) ∞ e e.source)
    (hei : Qh 𝓘(ℝ, E) J ∞ e.symm e.target)
    {K : Set E} (hK : Qs K) (hKe : K ⊆ e.target)
    (hrange : MapsTo f e.target e.target) (hfix : ∀ z ∉ K, f z = z) :
    Qg J J ∞ (byz e f) := by
  intro x
  by_cases hx : x ∈ e.source
  · have yws := (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
    have jU : Qj J 𝓘(ℝ, E) ∞
        (fun y => e (id y) + (f (e y) - e y)) x := by
      convert hf.contMDiff.contMDiffAt.comp x yws using 1
      funext y
      dsimp only [id_eq]
      abel
    apply faz e e.open_source hx jU hei
    have hsum : e x + (f (e x) - e x) = f (e x) := by abel
    simpa only [id_eq, hsum] using hrange (e.map_source hx)
  · have hxK : x ∉ e.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.map_target (hKe hz))
    exact contMDiffAt_id.congr_of_eventuallyEq
      (p2G e hK hKe hfix hxK)
end ywq
section ywt
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
noncomputable def f0v (g : RiemannianMetric 3 M)
    (e : Qf M (Qa ℝ (Fin 3)))
    (p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3)) : ℝ :=
  g.cV (e.symm p.1) (mfderiv (𝓡 3) (𝓡 3) e.symm p.1 p.2)
theorem ywu (g : RiemannianMetric 3 M)
    (e : Qf M (Qa ℝ (Fin 3)))
    (hei : Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target) :
    Qt (f0v g e) (e.target ×ˢ univ) := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qz (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    { exists_continuous := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩ }
  let V : Qa ℝ (Fin 3) × Qa ℝ (Fin 3) → TangentBundle (𝓡 3) M :=
    fun p => ⟨e.symm p.1, mfderiv (𝓡 3) (𝓡 3) e.symm p.1 p.2⟩
  have hV : Qt V (e.target ×ˢ univ) := by
    have hT := hei.continuousOn_tangentMapWithin (by simp) e.open_target.uniqueMDiffOn
    have hc := hT.comp
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.continuousOn
      (s := e.target ×ˢ univ) (fun p hp => hp.1)
    apply hc.congr
    intro p hp
    change (⟨e.symm p.1, mfderiv (𝓡 3) (𝓡 3) e.symm p.1 p.2⟩ : TangentBundle (𝓡 3) M) =
      ⟨e.symm p.1, mfderivWithin (𝓡 3) (𝓡 3) e.symm e.target p.1 p.2⟩
    rw [mfderivWithin_of_isOpen e.open_target hp.1]
  have hi : Qt
      (fun p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3) =>
        g.inner (e.symm p.1) (mfderiv (𝓡 3) (𝓡 3) e.symm p.1 p.2)
          (mfderiv (𝓡 3) (𝓡 3) e.symm p.1 p.2)) (e.target ×ˢ univ) :=
    hV.inner_bundle hV
  exact hi.sqrt
theorem ywv (g : RiemannianMetric 3 M)
    (e : Qf M (Qa ℝ (Fin 3)))
    (he : e.MDifferentiable (𝓡 3) (𝓡 3))
    {z : Qa ℝ (Fin 3)} (hz : z ∈ e.target)
    {w : Qa ℝ (Fin 3)} (hw : w ≠ 0) :
    0 < f0v g e (z, w) := by
  apply Real.sqrt_pos.mpr
  apply g.pos
  intro hzero
  apply hw
  change (w : Qb (𝓡 3) z) = 0
  apply he.symm.mfderiv_injective hz
  exact hzero.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) e.symm z)).symm
theorem yww (g : RiemannianMetric 3 M)
    (e : Qf M (Qa ℝ (Fin 3)))
    (z w : Qa ℝ (Fin 3)) (c : ℝ) :
    f0v g e (z, c • w) = |c| * f0v g e (z, w) := by
  let D : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) e.symm z
  let B : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    g.inner (e.symm z)
  change Real.sqrt (B (D (c • w)) (D (c • w))) =
    |c| * Real.sqrt (B (D w) (D w))
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
end ywt
section ywx
variable {M : Type*} [Qc M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem ywy
    (e : Qf M (Qa ℝ (Fin 3)))
    {f : Qa ℝ (Fin 3) → Qa ℝ (Fin 3)}
    (hf : Qw ℝ ∞ f) (he : e.MDifferentiable (𝓡 3) (𝓡 3))
    (hrange : MapsTo f e.target e.target) {x : M} (hx : x ∈ e.source) :
    mfderiv (𝓡 3) (𝓡 3) (byz e f) x =
      (mfderiv (𝓡 3) (𝓡 3) e.symm (f (e x))).comp
        ((fderiv ℝ f (e x)).comp (mfderiv (𝓡 3) (𝓡 3) e x)) := by
  have heq : byz e f =ᶠ[𝓝 x] e.symm ∘ (f ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact gKO e f hy
  rw [heq.mfderiv_eq]
  have hfm : Qp (𝓡 3) (𝓡 3) f (e x) :=
    hf.contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_comp x (he.mdifferentiableAt_symm (hrange (e.map_source hx)))
      (hfm.comp x (he.mdifferentiableAt hx)),
    mfderiv_comp x hfm (he.mdifferentiableAt hx), mfderiv_eq_fderiv]
  rfl
theorem ywz (g : RiemannianMetric 3 M)
    (e : Qf M (Qa ℝ (Fin 3)))
    {f : Qa ℝ (Fin 3) → Qa ℝ (Fin 3)}
    (hf : Qw ℝ ∞ f) (he : e.MDifferentiable (𝓡 3) (𝓡 3))
    {K : Set (Qa ℝ (Fin 3))} (hK : Qs K) (hKe : K ⊆ e.target)
    (hrange : MapsTo f e.target e.target) (hfix : ∀ z ∉ K, f z = z)
    {C : ℝ} (hC : 1 ≤ C)
    (hbound : ∀ z ∈ e.target, ∀ w,
      f0v g e (f z, fderiv ℝ f z w) ≤ C * f0v g e (z, w)) :
    ∀ x : M, ∀ v : Qb (𝓡 3) x,
      g.inner (byz e f x) (mfderiv (𝓡 3) (𝓡 3) (byz e f) x v)
        (mfderiv (𝓡 3) (𝓡 3) (byz e f) x v) ≤ C ^ 2 * g.inner x v v := by
  let B : M → Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) →L[ℝ] ℝ :=
    fun y => g.inner y
  let D : M → Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
    fun y => mfderiv (𝓡 3) (𝓡 3) (byz e f) y
  have hg_nonneg (x : M) (v : Qa ℝ (Fin 3)) : 0 ≤ B x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  intro x v
  change B (byz e f x) (D x v) (D x v) ≤ C ^ 2 * B x v v
  by_cases hx : x ∈ e.source
  · have hpoint := gKO e f hx
    have hderiv := ywy e hf he hrange hx
    let gKP : Qa ℝ (Fin 3) →
        Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) :=
      fun z => mfderiv (𝓡 3) (𝓡 3) e.symm z
    let w : Qa ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) e x v
    have hinv : gKP (e x) w = v :=
      congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => L v)
        (he.symm_comp_deriv hx)
    have fOz : D x v = gKP (f (e x)) (fderiv ℝ f (e x) w) :=
      congrArg (fun L : Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3) => L v)
        hderiv
    have hb := hbound (e x) (e.map_source hx) w
    change Real.sqrt (B (e.symm (f (e x)))
        (gKP (f (e x)) (fderiv ℝ f (e x) w))
        (gKP (f (e x)) (fderiv ℝ f (e x) w))) ≤
      C * Real.sqrt (B (e.symm (e x)) (gKP (e x) w) (gKP (e x) w)) at hb
    rw [hinv, e.left_inv hx] at hb
    have hn : Real.sqrt (B (byz e f x) (D x v) (D x v)) ≤
        C * Real.sqrt (B x v v) := by
      rw [hpoint, fOz]
      exact hb
    have aek := mul_self_le_mul_self (Real.sqrt_nonneg _) hn
    simpa only [← pow_two, mul_pow,
      Real.sq_sqrt (hg_nonneg (byz e f x) (D x v)),
      Real.sq_sqrt (hg_nonneg x v)] using aek
  · have hxK : x ∉ e.symm '' K := by
      rintro ⟨z, hz, rfl⟩
      exact hx (e.map_target (hKe hz))
    have heq := p2G e hK hKe hfix hxK
    have hpoint : byz e f x = x := heq.eq_of_nhds
    have fD2 : D x =
        (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x :
          Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3)) := heq.mfderiv_eq
    have hid :
        (mfderiv (𝓡 3) (𝓡 3) (id : M → M) x :
          Qa ℝ (Fin 3) →L[ℝ] Qa ℝ (Fin 3)) =
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) := mfderiv_id
    have hderiv : D x = ContinuousLinearMap.id ℝ (Qa ℝ (Fin 3)) :=
      fD2.trans hid
    rw [hpoint, hderiv]
    change B x v v ≤ C ^ 2 * B x v v
    exact le_mul_of_one_le_left (hg_nonneg x v) (by nlinarith)
theorem ywA [RegularSpace M]
    (g : RiemannianMetric 3 M) (b : M) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : M, g.edist a b < ENNReal.ofReal r →
      ∃ p : C(M, M), Qg (𝓡 3) (𝓡 3) ∞ p ∧ p a = b ∧
        ContinuousMap.Homotopic p (ContinuousMap.id M) ∧
        ∀ x y : M, g.edist (p x) (p y) ≤ ENNReal.ofReal (1 + η) * g.edist x y := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  letI : Qz (Qa ℝ (Fin 3))
      (Qb (𝓡 3) : M → Type _) :=
    { exists_continuous := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩ }
  let e : Qf M (Qa ℝ (Fin 3)) :=
    chartAt (Qa ℝ (Fin 3)) b
  have hbe : b ∈ e.source := mem_chart_source _ _
  have he : Qh (𝓡 3) (𝓡 3) ∞ e e.source := contMDiffOn_chart
  have hei : Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target := contMDiffOn_chart_symm
  have heM : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  obtain ⟨ρ, hρ, dUj⟩ := ywm e.open_target
    (e.map_source hbe) (f0v g e) (ywu g e hei)
    (fun z hz w hw => ywv g e heM hz hw)
    (fun z _ c w => yww g e z w c) hη
  have hs : e.source ∩ e ⁻¹' Metric.ball (e b) ρ ∈ 𝓝 b :=
    inter_mem (e.open_source.mem_nhds hbe)
      ((e.continuousAt hbe).preimage_mem_nhds (Metric.ball_mem_nhds _ hρ))
  obtain ⟨r, hr, hrS⟩ := setOfPred_riemannianEDist_lt_subset_nhds (𝓡 3) hs
  refine ⟨(r : ℝ), by exact_mod_cast hr, fun a ha => ?_⟩
  have hba : Manifold.riemannianEDist (𝓡 3) b a < (r : ℝ≥0∞) := by
    change Manifold.riemannianEDist (𝓡 3) a b < ENNReal.ofReal (r : ℝ) at ha
    rw [Manifold.riemannianEDist_comm] at ha
    simpa only [ENNReal.ofReal_coe_nnreal] using ha
  have haS := hrS hba
  obtain ⟨f, hf, hfa, _, _, _, aDS, H, hH, K, hK, hKe, fpe⟩ := dUj (e a) haS.2
  have hrange : MapsTo f e.target e.target := by
    intro z hz
    have hh : H (1, z) ∈ e.target := hH 1 hz
    simpa only [H.apply_one] using hh
  have hfix : ∀ z ∉ K, f z = z := by
    intro z hz
    simpa only [H.apply_one] using (fpe 1 z hz)
  have hp : Qg (𝓡 3) (𝓡 3) ∞ (byz e f) :=
    ywr e hf he hei hK hKe hrange hfix
  let p : C(M, M) := ⟨byz e f, hp.continuous⟩
  have hhom : (ContinuousMap.id M).Homotopy p :=
    ywp e H hK hKe hH fpe
  refine ⟨p, hp, ?_, ⟨hhom.symm⟩, ?_⟩
  · change byz e f a = b
    rw [gKO e f haS.1, hfa, e.left_inv hbe]
  · intro x y
    exact au6.p2I g g (by linarith) hp
      (ywz g e hf heM hK hKe hrange hfix (by linarith) aDS) x y
theorem yvu [RegularSpace M]
    {X : Type*} [Qc X]
    [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
    (g : RiemannianMetric 3 X) (h : RiemannianMetric 3 M)
    (b : M) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : C(X, M)), Qg (𝓡 3) (𝓡 3) ∞ f →
      ∀ x₀ : X, h.edist (f x₀) b < ENNReal.ofReal r →
      ∀ C : ℝ, (∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y) →
      ∃ f' : C(X, M), Qg (𝓡 3) (𝓡 3) ∞ f' ∧ f' x₀ = b ∧
        ContinuousMap.Homotopic f' f ∧
        ∀ x y, h.edist (f' x) (f' y) ≤
          ENNReal.ofReal ((1 + η) * C) * g.edist x y := by
  obtain ⟨r, hr, dUj⟩ := ywA h b hη
  refine ⟨r, hr, fun f hf x₀ lZ C hbound => ?_⟩
  obtain ⟨p, hp, aVK, hhom, d3Y⟩ := dUj (f x₀) lZ
  refine ⟨p.comp f, hp.comp hf, aVK, ?_, ?_⟩
  · simpa only [ContinuousMap.id_comp] using
      hhom.comp (ContinuousMap.Homotopic.refl f)
  · intro x y
    calc
      h.edist (p (f x)) (p (f y)) ≤
          ENNReal.ofReal (1 + η) * h.edist (f x) (f y) := d3Y _ _
      _ ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal C * g.edist x y) :=
        mul_le_mul' le_rfl (hbound x y)
      _ = ENNReal.ofReal ((1 + η) * C) * g.edist x y := by
        rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + η), mul_assoc]
end ywx
end PoincareMT.au6.Transport
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.au6.Transport
variable {g₀ : k5} {D : ayb.{u} g₀}
  {T : ℝ} {hT : T ∈ D.flow.lG}
  [Nonempty (D.flow.slice T).carrier]
  {I : dVw D T hT}
  (Q : fo6 I)
local notation "E" => D.flow.event T hT
theorem ywN : Set.InjOn Q.map I.retained := by
  intro x hx y hy hxy
  apply I.parent.bSV.injective
  apply (E).abT.tA.injOn
    (interior_subset (I.bUc x hx))
    (interior_subset (I.bUc y hy))
  rw [← Q.c3r x hx, ← Q.c3r y hy, hxy]
theorem ywO {x : I.parent.carrier.carrier}
    (hx : x ∈ I.retained) (i : Fin (E).w6) :
    I.child.inclusion (Q.map x) ∉ ((E).caps i).carrier := by
  intro hcap
  have edH := I.bUc x hx
  have hpost : I.child.inclusion (Q.map x) ∈ (E).at5 := by
    rw [Q.c3r x hx]
    exact (E).abT.aoi.subset ⟨_, interior_subset edH, rfl⟩
  have cW : I.child.inclusion (Q.map x) ∈ frontier ((E).caps i).carrier := by
    rw [← (E).bTK i]
    exact ⟨hpost, hcap⟩
  rw [← (E).cJp i] at cW
  obtain ⟨z, hz, hzeq⟩ := cW
  have avH : z ∈ frontier (E).acu := by
    rw [(E).bm0]
    exact mem_iUnion.mpr ⟨i, hz⟩
  have ywP : z ∈ (E).acu :=
    (E).bq8.isClosed.closure_subset avH.1
  have hzx : z = I.parent.inclusion x :=
    (E).abT.tA.injOn ywP (interior_subset edH)
      (hzeq.trans (Q.c3r x hx))
  exact avH.2 (hzx.symm ▸ edH)
theorem ywQ {x : I.parent.carrier.carrier} (hx : x ∈ I.retained)
    {y : I.parent.carrier.carrier} (hy : Q.map y = Q.map x) : y = x := by
  have dT0 : y ∈ I.retained := by
    by_contra hnot
    obtain ⟨i, hi⟩ := Q.iBT y hnot
    rw [hy] at hi
    exact ywO Q hx i hi
  exact ywN Q dT0 hx hy
theorem ywR :
    ∃ x ∈ I.retained, ∀ y, Q.map y = Q.map x → y = x := by
  obtain ⟨x, hx⟩ := I.inherited
  exact ⟨x, hx, fun _ hy => ywQ Q hx hy⟩
theorem mbR {x : I.parent.carrier.carrier}
    (hx : x ∈ I.retained) :
    I.parent.inverse ((E).abT.inverse (I.child.inclusion (Q.map x))) = x := by
  rw [Q.c3r x hx,
    (E).abT.tA (interior_subset (I.bUc x hx)),
    I.parent.tA]
def ywS :
    Qf I.parent.carrier.carrier I.child.carrier.carrier where
  toFun := Q.map
  invFun := I.parent.inverse ∘ (E).abT.inverse ∘ I.child.inclusion
  source := I.retained
  target := Q.map '' I.retained
  map_source' := fun x hx => mem_image_of_mem Q.map hx
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Function.comp_apply, mbR Q hx] using hx
  left_inv' := fun _ hx => mbR Q hx
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    change Q.map (I.parent.inverse ((E).abT.inverse
      (I.child.inclusion (Q.map x)))) = Q.map x
    rw [mbR Q hx]
  open_source := I.dFA
  open_target := I.child.bSV.isOpen_iff_image_isOpen.mpr
    Q.p1O
  continuousOn_toFun := Q.map.continuous.continuousOn
  continuousOn_invFun := by
    apply I.parent.yF.continuousOn.comp
      ((E).abT.yF.continuousOn.comp
        I.child.aBh.continuous.continuousOn ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [Q.c3r x hx]
      exact (E).abT.aoi.subset
        ⟨_, interior_subset (I.bUc x hx), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change (E).abT.inverse (I.child.inclusion (Q.map x)) ∈ _
      rw [Q.c3r x hx,
        (E).abT.tA (interior_subset (I.bUc x hx))]
      exact mem_range_self x
end PoincareMT.au6.Transport
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
include I
theorem edm : ∃ s : ℝ, E.aRp ≤ s ∧ s < T ∧
    ∀ t : Ico E.kQ T, s ≤ t.1 → ∀ x : (ajG.slice F T C R E.kQ).carrier,
      x ∉ interior E.acu →
      ajR F t.1
        ((ajG.bel F T C R t.1 t.2.2).symm (E.abr t x))
        F.parameters.epsilon F.parameters.C := by
  have hrT : 0 < F.parameters.r T := F.parameters.r_pos T I.a6V.le
  have hinv : (F.parameters.r T)⁻¹ < I.rho⁻¹ :=
    (inv_lt_inv₀ hrT I.rho_pos).mpr I.iAa
  have oW : (F.parameters.r T)⁻¹ ^ 2 < (F.parameters.delta T * F.parameters.r T)⁻¹ ^ 2 := by
    rw [← I.fou]
    have := inv_pos.mpr hrT
    nlinarith
  obtain ⟨s, _hs, hsT, htail⟩ := E.cm8 _ oW
  refine ⟨max E.aRp s, le_max_left _ _,
    max_lt E.bF7.2 hsT, ?_⟩
  intro t ht x hx
  have aBR : 0 ≤ t.1 := E.ayz.trans t.2.1
  have htmem : t.1 ∈ F.vO := I.azJ.symm.subset ⟨aBR, t.2.2⟩
  have hr : F.parameters.r T ≤ F.parameters.r t.1 :=
    F.parameters.che aBR I.a6V.le t.2.2.le
  have fZ1 : (F.parameters.r t.1)⁻¹ ^ 2 ≤ (F.parameters.r T)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (F.parameters.r_pos t.1 aBR).le)
      ((inv_le_inv₀ (F.parameters.r_pos t.1 aBR) hrT).mpr hr) 2
  have hscalar := htail t.1 ⟨(le_max_right _ _).trans ht, t.2.2⟩ x hx
  have hpre : (E.aiO.connection t.1).aF x =
      (ajG.connection F T C R t.1).aF (E.abr t x) :=
    (E.aiO.connection t.1).av9
      (ajG.connection F T C R t.1) isOpen_univ (E.abr t).contMDiff.contMDiffOn
      (fun y _ v w => (E.bhk t y v w).symm) (mem_univ x)
  let e := ajG.bel F T C R t.1 t.2.2
  have hold := (F.connection t.1).av9
    (ajG.connection F T C R t.1) isOpen_univ e.contMDiff.contMDiffOn
    (fun y _ v w => (ajG.jXs F T C R t.1 t.2.2 y v w).symm)
    (mem_univ (e.symm (E.abr t x)))
  have hident : (E.aiO.connection t.1).aF x =
      (F.connection t.1).aF (e.symm (E.abr t x)) := by
    simp only [e.apply_symm_apply] at hold
    exact hpre.trans hold.symm
  rw [hident] at hscalar
  exact I.canonical t.1 htmem _ (fZ1.trans hscalar.le)
def dFI : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T :=
  { E with
    aRp := Classical.choose (edm I C R E)
    bF7 :=
      ⟨E.bF7.1.trans_le
        (Classical.choose_spec (edm I C R E)).1,
        (Classical.choose_spec (edm I C R E)).2.1⟩
    b14 := fun t ht => E.b14 t
      ⟨(Classical.choose_spec (edm I C R E)).1.trans ht.1, ht.2⟩ }
theorem ygZ (t : Ico E.kQ T)
    (ht : (dFI I C R E).aRp ≤ t.1)
    (x : (ajG.slice F T C R E.kQ).carrier) (hx : x ∉ interior E.acu) :
    ajR F t.1
      ((ajG.bel F T C R t.1 t.2.2).symm (E.abr t x))
      F.parameters.epsilon F.parameters.C :=
  (Classical.choose_spec (edm I C R E)).2.2 t ht x hx
def ygM (h : chc E) :
    chc (dFI I C R E) :=
  ⟨h.cuts, h.c2l⟩
end PoincareMT.alE.bpd
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Poincare.Analysis.Calculus
variable {M X : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
theorem yg0
    (g : RiemannianMetric 3 M) {i : X → M} (hi : Qg (𝓡 3) (𝓡 3) ∞ i)
    (q : X) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    ea7 (bax g i) q a b z =
      dVn a b
        (g.c7 (i ∘ (extChartAt (𝓡 3) q).symm) z) := by
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  change g.inner (i ((extChartAt (𝓡 3) q).symm z))
    (mfderiv (𝓡 3) (𝓡 3) i _
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ a)))
    (mfderiv (𝓡 3) (𝓡 3) i _
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) q).symm z
        (EuclideanSpace.basisFun (Fin 3) ℝ b))) =
      g.inner (i ((extChartAt (𝓡 3) q).symm z))
        (mfderiv (𝓡 3) (𝓡 3) (i ∘ (extChartAt (𝓡 3) q).symm) z
          (EuclideanSpace.basisFun (Fin 3) ℝ a))
        (mfderiv (𝓡 3) (𝓡 3) (i ∘ (extChartAt (𝓡 3) q).symm) z
          (EuclideanSpace.basisFun (Fin 3) ℝ b))
  rw [mfderiv_comp z (hi.mdifferentiable (by simp) _) hc]
  rfl
theorem ecP.yg1
    {G : uO.{u}} {T : ℝ}
    {R : a5T G T M} {gT : RiemannianMetric 3 X} {i : X → M}
    (h : ecP R gT i) (hi : Qg (𝓡 3) (𝓡 3) ∞ i)
    (q : X) (k : ℕ) (K : Set (Qa ℝ (Fin 3)))
    (hK : Qs K) (hKt : K ⊆ (extChartAt (𝓡 3) q).target) :
    TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k
        ((R.flow.metric t).c7 (i ∘ (extChartAt (𝓡 3) q).symm)))
      (iteratedFDeriv ℝ k (gT.c7 (extChartAt (𝓡 3) q).symm))
      (𝓝[<] T) K := by
  have lC (x : Qa ℝ (Fin 3)) (hx : x ∈ K) :=
    (contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
      ((isOpen_extChartAt_target q).mem_nhds (hKt hx))
  apply l8R
    (fun t x hx => (R.flow.metric t).aii
      ((hi _).comp x (lC x hx)))
    (fun x hx => gT.aii (lC x hx))
  intro a b
  have hconv := h.tendstoUniformlyOn q a b k K hK hKt
  apply hconv.congr
  refine Eventually.of_forall fun t x hx => ?_
  have heq :
      ea7 (bax (R.flow.metric t) i) q a b =ᶠ[𝓝 x]
        (fun z => dVn a b
          ((R.flow.metric t).c7 (i ∘ (extChartAt (𝓡 3) q).symm) z)) := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds (hKt hx)] with z hz
    exact yg0 (R.flow.metric t) hi q a b hz
  exact (heq.iteratedFDeriv ℝ k).self_of_nhds
end PoincareMT
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (V : aTG F.parameters F.slice F.metric T)
include I
theorem edm : ∃ s : ℝ, V.aRp ≤ s ∧ s < T ∧
    ∀ t : Ico V.kQ T, s ≤ t.1 → ∀ x : (F.slice V.kQ).carrier,
      ajR F t.1 (V.abr t x) F.parameters.epsilon F.parameters.C := by
  have hrT : 0 < F.parameters.r T := F.parameters.r_pos T I.a6V.le
  have hinv : (F.parameters.r T)⁻¹ < I.rho⁻¹ :=
    (inv_lt_inv₀ hrT I.rho_pos).mpr I.iAa
  have oW : (F.parameters.r T)⁻¹ ^ 2 < (F.parameters.delta T * F.parameters.r T)⁻¹ ^ 2 := by
    rw [← I.fou]
    have := inv_pos.mpr hrT
    nlinarith
  obtain ⟨s, _hs, hsT, htail⟩ := V.cm8 _ oW
  refine ⟨max V.aRp s, le_max_left _ _,
    max_lt V.bF7.2 hsT, ?_⟩
  intro t ht x
  have aBR : 0 ≤ t.1 := V.ayz.trans t.2.1
  have htmem : t.1 ∈ F.vO := I.azJ ▸ (show t.1 ∈ Ico 0 T from ⟨aBR, t.2.2⟩)
  have hr : F.parameters.r T ≤ F.parameters.r t.1 :=
    F.parameters.che aBR I.a6V.le t.2.2.le
  have fZ1 : (F.parameters.r t.1)⁻¹ ^ 2 ≤ (F.parameters.r T)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (F.parameters.r_pos t.1 aBR).le)
      ((inv_le_inv₀ (F.parameters.r_pos t.1 aBR) hrT).mpr hr) 2
  have hscalar := htail t.1 ⟨(le_max_right _ _).trans ht, t.2.2⟩ x
  have hident : (V.aiO.connection t.1).aF x =
      (F.connection t.1).aF (V.abr t x) :=
    (V.aiO.connection t.1).av9
      (F.connection t.1) isOpen_univ (V.abr t).contMDiff.contMDiffOn
      (fun y _ v w => (V.bhk t y v w).symm) (mem_univ x)
  rw [hident] at hscalar
  exact I.canonical t.1 htmem _ (fZ1.trans hscalar.le)
def fZZ : aTG F.parameters F.slice F.metric T :=
  { V with
    aRp := Classical.choose (edm I V)
    bF7 :=
      ⟨V.bF7.1.trans_le
        (Classical.choose_spec (edm I V)).1,
        (Classical.choose_spec (edm I V)).2.1⟩
    b14 := fun t ht => V.b14 t
      ⟨(Classical.choose_spec (edm I V)).1.trans ht.1, ht.2⟩ }
theorem yeB (t : Ico V.kQ T)
    (ht : (fZZ I V).aRp ≤ t.1)
    (x : (F.slice V.kQ).carrier) :
    ajR F t.1 (V.abr t x) F.parameters.epsilon F.parameters.C :=
  (Classical.choose_spec (edm I V)).2.2 t ht x
theorem yer (h : cSL V) :
    cSL (fZZ I V) := h
end PoincareMT.alE.cKj
end
end
section
universe u
namespace PoincareMT
theorem pUY : gwV.{u} := by
  refine ⟨?_⟩
  intro N V F T I branch
  cases I.pUZ with
  | nonempty lP =>
      rcases N.continuation I branch lP with ⟨continuation⟩
      exact ⟨⟨Sum.inl continuation⟩⟩
  | empty lP =>
      rcases V.continuation I branch lP with ⟨continuation⟩
      exact ⟨⟨Sum.inr continuation⟩⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
def cHZ
    {M : Type u} [Qc M] [Qi M] [Ql M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (G : b5S N) :
    ayb.{u} G.certificate.flow.n5 :=
  { flow := G.certificate.flow
    alW := rfl }
private theorem x9a (F : kW.{u})
    (s : ℝ) (hs : s ∈ F.vO) (hempty : IsEmpty (F.slice s).carrier)
    (t : ℝ) (ht : t ∈ F.vO) (hst : s < t) : t ∉ F.lG := by
  intro ae3
  let : IsEmpty (F.slice t).carrier := F.bMs s t hs ht hst.le hempty
  let E := F.aPe t ae3
  let a := max s E.kQ
  have hat : a < t := max_lt hst E.ag9
  have hsa : s ≤ a := le_max_left _ _
  have ha : a ∈ F.vO := F.aJc.out hs ht ⟨hsa, hat.le⟩
  let : IsEmpty (F.slice a).carrier := F.bMs s a hs ha hsa hempty
  obtain ⟨x⟩ := E.dTK
  exact isEmptyElim (E.abr ⟨a, le_max_right _ _, hat⟩ x)
theorem x9b
    {M : Type u} [Qc M] [Qi M] [Ql M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)} (G : gEn N) :
    ∃ R : b5S N, R.schedule = G := by
  let certificate : eOz N := {
    flow := G.flow
    schedule := G.schedule
    cH1 := G.cH1
    jNk := G.jNk
    jNl := G.jNl
    ipO := G.ipO
    jNm := G.jNm
    ae7A_eq := G.ae7A_eq
    ae7B_eq := G.ae7B_eq
    azJ := G.azJ
    cH0 := G.cH0
    aPW_pullback := G.aPW_pullback
    cJs := G.flow.cJs
    cRf := G.cRf
    gEh := by
      intro T _hT
      refine ⟨1, by norm_num, ?_⟩
      apply (G.cRf (Set.Icc (T - 1) (T + 1)) isCompact_Icc).subset
      intro t ht
      exact ⟨ht.1, ht.2.1.le, ht.2.2.le⟩
    canonical := G.canonical
    asd := G.asd
    amQ := G.amQ
    admissible := G.admissible
    cBH := G.cBH
    x86 := x9c G.fUh
    x87 := x9d G.fUh
    x88 := x9e G.fUh
    x89 := x9f G.fUh
    oL9 := x9a G.flow
    jzF := G.flow.bMs
  }
  exact ⟨⟨G, certificate, rfl, HEq.rfl, rfl⟩, rfl⟩
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
noncomputable def dQV {K : agd}
    (S : byd K) (t : ℝ) : ℝ :=
  min (S.Delta ⌈32 * t⌉₊ / 2) (min 1 (K.R₀ ^ (-1 / 2 : ℝ) / 2))
theorem u0n {K : agd}
    (S : byd K) (t : ℝ) : 0 < dQV S t := by
  exact lt_min (div_pos (S.cna _) (by norm_num))
    (lt_min zero_lt_one
      (div_pos (Real.rpow_pos_of_pos K.fWB _) (by norm_num)))
theorem u0m {K : agd}
    (S : byd K) : Antitone (dQV S) := by
  intro a b hab
  exact min_le_min
    (div_le_div_of_nonneg_right
      (S.dpB (Nat.ceil_mono (by linarith))) (by norm_num)) le_rfl
theorem u0o {K : agd}
    (S : byd K) (j : ℕ) {t : ℝ}
    (ht : t ∈ auk j) : dQV S t ≤ S.Delta j := by
  have hindex : j ≤ ⌈32 * t⌉₊ := by
    cases j with
    | zero => exact Nat.zero_le _
    | succ n =>
        have htime : (2 : ℝ) ^ n / 32 ≤ t := by
          simpa [auk, wO] using ht.1
        have aoK : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
          exact_mod_cast Nat.succ_le_of_lt (show n < 2 ^ n from Nat.lt_two_pow_self)
        have cOq := Nat.le_ceil (32 * t)
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ (⌈32 * t⌉₊ : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hcast
  exact (min_le_left _ _).trans
    ((div_le_self (S.cna _).le (by norm_num)).trans (S.dpB hindex))
theorem x9g {K : agd}
    (S : byd K) (t : ℝ) : dQV S t < S.Delta 0 := by
  have kF : dQV S t ≤ S.Delta 0 / 2 :=
    (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (S.dpB (Nat.zero_le _)) (by norm_num))
  linarith [S.cna 0]
theorem x9h {K : agd}
    (S : byd K) (t : ℝ) :
    dQV S t ≤ K.a2X / 2 ∧
      dQV S t ≤ 1 ∧
      dQV S t ≤ K.R₀ ^ (-1 / 2 : ℝ) / 2 := by
  exact ⟨(min_le_left _ _).trans
      (div_le_div_of_nonneg_right (S.lJK _) (by norm_num)),
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
theorem u0q
    {M : Type u} [Qc M] [Qi M] [Ql M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [T2Space M] [T3Space M]
    [SecondCountableTopology M]
    {N : aPs (M := M)}
    (G : b5S N) {K : agd}
    (S : byd K)
    (hK : G.schedule.flow.aj5 = K)
    (hdelta : G.schedule.cH1 = dQV S)
    (t : ℝ) (ht : 0 ≤ t) :
    G.certificate.flow.parameters.delta t < S.Delta 0 ∧
    G.certificate.flow.parameters.delta t ≤ G.certificate.flow.aj5.a2X / 2 ∧
    G.certificate.flow.parameters.h t ≤
      G.certificate.flow.aj5.R₀ ^ (-1 / 2 : ℝ) / 2 ∧
    G.certificate.flow.parameters.delta t < G.certificate.flow.aj5.a2X ∧
    G.certificate.flow.parameters.h t <
      G.certificate.flow.aj5.R₀ ^ (-1 / 2 : ℝ) := by
  rw [G.gwT]
  have hmem : t ∈ G.schedule.flow.vO := by
    rw [G.schedule.azJ]
    exact ht
  have heq : G.schedule.flow.parameters.delta t = dQV S t :=
    (G.schedule.ipO t hmem).trans (congrFun hdelta t)
  obtain ⟨hd, hd1, hdH⟩ := x9h S t
  rw [← heq] at hd hd1 hdH
  have hd0 := (G.schedule.flow.parameters.avI t ht).le
  have hr1 : G.schedule.flow.parameters.r t ≤ 1 :=
    (G.schedule.flow.parameters.bd5 t ht).trans
      (G.schedule.flow.parameters.a3g.trans (by norm_num))
  have hh : G.schedule.flow.parameters.h t ≤ G.schedule.flow.parameters.delta t := by
    calc
      _ ≤ G.schedule.flow.parameters.delta t ^ 2 * G.schedule.flow.parameters.r t :=
        G.schedule.flow.parameters.h_le t ht
      _ ≤ G.schedule.flow.parameters.delta t ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hr1 (sq_nonneg _)
      _ ≤ G.schedule.flow.parameters.delta t := by nlinarith
  have ju := hh.trans hdH
  rw [hK]
  exact ⟨by rw [heq]; exact x9g S t,
    hd, ju, by linarith [K.eb4],
    by linarith [Real.rpow_pos_of_pos K.fWB (-1 / 2 : ℝ)]⟩
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.bPT
variable (F : kW.{u}) (a : ℝ)
noncomputable def slice (t : ℝ) : l5.{u} :=
  F.slice (min t a)
noncomputable def metric (t : ℝ) : RiemannianMetric 3 (slice F a t).carrier :=
  F.metric (min t a)
noncomputable def connection (t : ℝ) : aO (metric F a t) :=
  F.connection (min t a)
theorem jM9 (ha : a ∈ F.vO) {t : ℝ} (ht : 0 ≤ t) :
    min t a ∈ F.vO :=
  F.aJc.out F.zero_mem ha
    ⟨le_min ht (F.ao7 ha), min_le_right _ _⟩
theorem jNa [IsEmpty (F.slice a).carrier] {t : ℝ} (ht : a ≤ t) :
    IsEmpty (slice F a t).carrier := by
  simpa only [slice, min_eq_right ht] using (inferInstance : IsEmpty (F.slice a).carrier)
theorem pm1 [IsEmpty (F.slice a).carrier] {t : ℝ}
    [Nonempty (slice F a t).carrier] : t < a := by
  by_contra h
  let := jNa F a (le_of_not_gt h)
  obtain ⟨x⟩ := (inferInstance : Nonempty (slice F a t).carrier)
  exact isEmptyElim x
theorem lJP (ha : a ∈ F.vO) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (he : IsEmpty (slice F a s).carrier) :
    IsEmpty (slice F a t).carrier :=
  F.bMs (min s a) (min t a)
    (jM9 F a ha hs) (jM9 F a ha (hs.trans hst))
    (min_le_min_right _ hst) he
theorem pmZ (ha : a ∈ F.vO) [IsEmpty (F.slice a).carrier]
    {p q : ℝ} (hp : 0 ≤ p) (haq : a < q)
    (hfree : Disjoint F.lG (Ioc p q)) :
    IsEmpty (slice F a p).carrier := by
  by_cases hpa : p < a
  · have hJ : Icc p a ⊆ F.vO := fun t ht =>
      F.aJc.out F.zero_mem ha ⟨hp.trans ht.1, ht.2⟩
    let S := F.am3 p a hpa hJ
      (hfree.mono_right (show Ioc p a ⊆ Ioc p q from
        fun _ ht => ⟨ht.1, ht.2.trans haq.le⟩))
    have he : IsEmpty (F.slice p).carrier :=
      ⟨fun x => isEmptyElim (S.identify ⟨a, hpa.le, le_rfl⟩ x)⟩
    simpa only [slice, min_eq_left hpa.le] using he
  · exact jNa F a (le_of_not_gt hpa)
noncomputable def bcB (A : l5.{u}) [IsEmpty A.carrier]
    (g : RiemannianMetric 3 A.carrier) (C : aO g)
    {p q : ℝ} (hpq : p < q) : bY 3 A.carrier (Icc p q) where
  metric := fun _ => g
  connection := fun _ => C
  interval := ordConnected_Icc
  nontrivial := ⟨p, ⟨le_rfl, hpq.le⟩, q, ⟨hpq.le, le_rfl⟩, hpq.ne⟩
  smooth := by
    intro x _
    exact isEmptyElim x.2
  equation := by
    intro t ht x
    exact isEmptyElim x
end PoincareMT.bPT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aTG
theorem wCj
    (m13 : avd.{u} 3)
    {P₀ P₁ : aEX} {byG bhD : ℝ → l5.{u}}
    {cBL : ∀ t, RiemannianMetric 3 (byG t).carrier}
    {chm : ∀ t, RiemannianMetric 3 (bhD t).carrier} {T : ℝ}
    (A : aTG P₀ byG cBL T)
    (B : aTG P₁ bhD chm T)
    (parameters : P₁ = P₀) (reference : B.kQ = A.kQ)
    (e : Qy (𝓡 3) (𝓡 3)
      (bhD B.kQ).carrier (byG A.kQ).carrier ∞)
    (d7 : ∀ t ∈ Set.Ico B.kQ T,
      ame (B.aiO.metric t) (A.aiO.metric t) e 1)
    (policy : cSL A) :
    cSL B := by
  intro x
  obtain ⟨L, hL, s, hs, hscalar⟩ := policy (e x)
  have hs' : s ∈ Set.Ico B.kQ T := by simpa only [reference] using hs
  refine ⟨L, ?_, s, hs', ?_⟩
  · simpa only [parameters] using hL
  · intro t ht
    have bJj : t ∈ Set.Ico B.kQ T := ⟨hs'.1.trans ht.1, ht.2⟩
    have geometry := m13.bkE _ _
      (B.aiO.metric t) (A.aiO.metric t) e 1 (by norm_num) (d7 t bJj)
    exact (hscalar t ht).trans_eq (by
      simpa only [div_one] using
        geometry.scalar_eq (B.aiO.connection t) (A.aiO.connection t) x)
end PoincareMT.aTG
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.kW
theorem wEa (F : kW.{u}) {H : ℝ}
    (hD : F.vO = Ico 0 H) (hfinite : F.lG.Finite) :
    ∃ a : ℝ, a ∈ F.vO ∧ (a = 0 ∨ a ∈ F.lG) ∧ a < H ∧
      Ico a H ⊆ F.vO ∧ Disjoint F.lG (Ioo a H) := by
  classical
  let s := insert 0 hfinite.toFinset
  have h0s : (0 : ℝ) ∈ s := Finset.mem_insert_self _ _
  let a := s.max' ⟨0, h0s⟩
  have ha : a ∈ s := Finset.max'_mem _ _
  have atG : a = 0 ∨ a ∈ F.lG := by
    simpa only [s, Finset.mem_insert, Set.Finite.mem_toFinset] using ha
  have cJu : a ∈ F.vO :=
    atG.elim (fun h => h ▸ F.zero_mem) (fun h => F.aiI h)
  have fgV : a ∈ Ico 0 H := hD ▸ cJu
  refine ⟨a, cJu, atG, fgV.2, ?_, ?_⟩
  · intro t ht
    rw [hD]
    exact ⟨fgV.1.trans ht.1, ht.2⟩
  · apply Set.disjoint_left.mpr
    intro t hts ht
    have hmem : t ∈ s := Finset.mem_insert_of_mem (hfinite.mem_toFinset.mpr hts)
    exact (Finset.le_max' _ _ hmem).not_gt ht.1
noncomputable def wEb (F : kW.{u})
    (H13 : avd.{u} 3) {a H : ℝ}
    (ha : a ∈ F.vO) (hstart : a = 0 ∨ a ∈ F.lG)
    (haH : a < H) (hI : Ico a H ⊆ F.vO)
    (hS : Disjoint F.lG (Ioo a H))
    (hH : H ∉ F.vO) [Nonempty (F.slice a).carrier] :
    aRq F H where
  start := a
  ea6 := ha
  start_lt := haH
  lKu := hstart
  afN := hI
  dD8 := hS
  flow := dpG.flow F haH hI hS
  identify := dpG.identify F haH hI hS
  bqI := dpG.bqI F haH hI hS
  amg := dpG.amg F haH hI hS
  ea3 := dpG.ea3 F haH hI hS
  ip2 := by
    intro L s hs
    obtain ⟨t, ht, x, hx⟩ := F.cSO a H ha hstart haH hI hS
      (Or.inr hH) L s hs
    have hta : t ∈ Ico a H := ⟨((le_max_left a s).trans_lt ht.1).le, ht.2⟩
    let e := dpG.identify F haH hI hS ⟨t, hta⟩
    have d7 : ame (dpG.metric F haH hI hS t) (F.metric t) e 1 := by
      intro y v w
      simpa only [one_mul] using dpG.amg F haH hI hS ⟨t, hta⟩ y v w
    have R := H13.bkE _ _ _ (F.metric t) e 1 (by norm_num) d7
    have hnorm := R.bEU (dpG.connection F haH hI hS t)
      (F.connection t) (e.symm x)
    rw [e.apply_symm_apply, div_one] at hnorm
    exact ⟨t, ht, e.symm x, hx.trans_eq hnorm⟩
theorem wCg (F : kW.{u})
    (H13 : avd.{u} 3) {H : ℝ}
    (hD : F.vO = Ico 0 H) (hfinite : F.lG.Finite) :
    ∃ a : ℝ, a ∈ F.vO ∧ (a = 0 ∨ a ∈ F.lG) ∧ a < H ∧
      Ico a H ⊆ F.vO ∧ Disjoint F.lG (Ioo a H) ∧
      ((∀ t ∈ Ico a H, IsEmpty (F.slice t).carrier) ∨
        ∃ S : aRq F H, S.start = a) := by
  classical
  obtain ⟨a, ha, hstart, haH, hI, hS⟩ := F.wEa hD hfinite
  refine ⟨a, ha, hstart, haH, hI, hS, ?_⟩
  cases isEmpty_or_nonempty (F.slice a).carrier with
  | inl hempty =>
    exact Or.inl (fun t ht => F.bMs a t ha (hI ht) ht.1 hempty)
  | inr hne =>
    let := hne
    have hH : H ∉ F.vO := by rw [hD]; exact fun h => h.2.false
    exact Or.inr ⟨F.wEb H13 ha hstart haH hI hS hH, rfl⟩
end PoincareMT.kW
end
section
open scoped Manifold ContDiff
universe u
namespace PoincareMT
namespace az4
variable {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier}
    {a b : ℝ}
    {S : az4 slice metric a b}
    {a0T : ℝ → l5.{u}}
    {bXH : ∀ t, RiemannianMetric 3 (a0T t).carrier}
    {initial : Qy (𝓡 3) (𝓡 3)
      (a0T a).carrier (slice a).carrier ∞}
structure bDg (S : az4 slice metric a b)
    (a0T : ℝ → l5.{u})
    (bXH : ∀ t, RiemannianMetric 3 (a0T t).carrier)
    (initial : Qy (𝓡 3) (𝓡 3)
      (a0T a).carrier (slice a).carrier ∞) where
  flow : bY 3 (a0T a).carrier (Set.Icc a b)
  aTH : ∀ t : Set.Icc a b,
    Qy (𝓡 3) (𝓡 3)
      (slice t.1).carrier (a0T t.1).carrier ∞
  fUd : ∀ x,
    aTH ⟨a, le_rfl, S.ordered.le⟩ (initial x) = x
  amg : ∀ (t : Set.Icc a b) (x : (a0T a).carrier)
      (v w : Qb (𝓡 3) x),
    (bXH t.1).inner (initial.trans ((S.identify t).trans (aTH t)) x)
        (mfderiv (𝓡 3) (𝓡 3)
          (initial.trans ((S.identify t).trans (aTH t))) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (initial.trans ((S.identify t).trans (aTH t))) x w) =
      (flow.metric t.1).inner x v w
noncomputable def bDg.wDH
    (S : az4 slice metric a b)
    (a0T : ℝ → l5.{u})
    (bXH : ∀ t, RiemannianMetric 3 (a0T t).carrier)
    (initial : Qy (𝓡 3) (𝓡 3)
      (a0T a).carrier (slice a).carrier ∞)
    (aTH : ∀ t : Set.Icc a b,
      Qy (𝓡 3) (𝓡 3)
        (slice t.1).carrier (a0T t.1).carrier ∞)
    (fUd : ∀ x,
      aTH ⟨a, le_rfl, S.ordered.le⟩ (initial x) = x)
    (ipL : ∀ (t : Set.Icc a b) (y : (slice t.1).carrier)
      (v w : Qb (𝓡 3) y),
      (bXH t.1).inner (aTH t y)
          (mfderiv (𝓡 3) (𝓡 3) (aTH t) y v)
          (mfderiv (𝓡 3) (𝓡 3) (aTH t) y w) =
        (metric t.1).inner y v w) :
    bDg S a0T bXH initial := by
  let e : (a0T a).carrier → (slice a).carrier := initial
  let he : Jc (𝓡 3) (𝓡 3) ∞ e := initial.isLocalDiffeomorph
  let F := S.flow.caM e he
      (fun t => ((S.flow.metric t).atF e he).abj)
  refine
    { flow := F
      aTH := aTH
      fUd := fUd
      amg := ?_ }
  intro t x v w
  let j := S.identify t
  let k := aTH t
  let c := initial.trans (j.trans k)
  have hc : (c : (a0T a).carrier → (a0T t.1).carrier) =
      k ∘ j ∘ e := by
    funext z
    rfl
  have he' : Qg (𝓡 3) (𝓡 3) ∞ e := initial.contMDiff
  change (bXH t.1).inner (c x)
      (mfderiv (𝓡 3) (𝓡 3) c x v)
      (mfderiv (𝓡 3) (𝓡 3) c x w) =
    (F.metric t.1).inner x v w
  rw [hc, mfderiv_comp x
    (k.contMDiff.mdifferentiable (by simp) (j (e x)))
    ((j.contMDiff.comp he').mdifferentiable (by simp) x),
    mfderiv_comp x (j.contMDiff.mdifferentiable (by simp) (e x))
      (he'.mdifferentiable (by simp) x)]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  change (bXH t.1).inner (aTH t (S.identify t (e x)))
      (mfderiv (𝓡 3) (𝓡 3) (aTH t) (S.identify t (e x))
        (mfderiv (𝓡 3) (𝓡 3) (S.identify t) (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x v)))
      (mfderiv (𝓡 3) (𝓡 3) (aTH t) (S.identify t (e x))
        (mfderiv (𝓡 3) (𝓡 3) (S.identify t) (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x w))) =
    (F.metric t.1).inner x v w
  rw [ipL t (j (e x)) _ _, S.amg t (e x) _ _]
  rfl
noncomputable def bDg.identify (D : bDg S a0T bXH initial)
    (t : Set.Icc a b) :
    Qy (𝓡 3) (𝓡 3) (a0T a).carrier (a0T t.1).carrier ∞ :=
  initial.trans ((S.identify t).trans (D.aTH t))
noncomputable def pullback (S : az4 slice metric a b)
    (D : bDg S a0T bXH initial) :
    az4 a0T bXH a b :=
  { ordered := S.ordered
    flow := D.flow
    identify := D.identify
    bqI := by
      intro x
      change D.aTH ⟨a, le_rfl, S.ordered.le⟩
        (S.identify ⟨a, le_rfl, S.ordered.le⟩ (initial x)) = x
      rw [S.bqI]
      exact D.fUd x
    amg := by
      intro t x v w
      change (bXH t.1).inner
        (initial.trans ((S.identify t).trans (D.aTH t)) x)
        (mfderiv (𝓡 3) (𝓡 3)
          (initial.trans ((S.identify t).trans (D.aTH t))) x v)
        (mfderiv (𝓡 3) (𝓡 3)
          (initial.trans ((S.identify t).trans (D.aTH t))) x w) =
        (D.flow.metric t.1).inner x v w
      exact D.amg t x v w }
@[simp] theorem ae7T
    (S : az4 slice metric a b)
    (D : bDg S a0T bXH initial) :
    (pullback S D).ordered = S.ordered := rfl
theorem wD6
    (S : az4 slice metric a b)
    (D : bDg S a0T bXH initial)
    (s t : Set.Icc a b) (x : (slice s.1).carrier) :
    (pullback S D).transport s t (D.aTH s x) =
      D.aTH t (S.transport s t x) := by
  change
    (initial.trans ((S.identify t).trans (D.aTH t)))
        ((initial.trans ((S.identify s).trans (D.aTH s))).symm
          (D.aTH s x)) =
      D.aTH t
        (S.identify t ((S.identify s).symm x))
  simp only [Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_trans',
    Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
theorem wDI
    (S : az4 slice metric a b)
    (D : bDg S a0T bXH initial)
    (s t : Set.Icc a b) (y : (a0T s.1).carrier) :
    (pullback S D).transport s t y =
      D.aTH t (S.transport s t ((D.aTH s).symm y)) := by
  simpa only [Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.symm_trans',
    Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply,
    az4.transport] using
    (wD6 S D s t ((D.aTH s).symm y))
end az4
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem wEr
    (B : afB.{u}) (V49 : fM6.{u}) :
    ∃ cng : ℝ, ∃ hpos : 0 < cng,
      cng ≤ B.constants.a2X ∧
      (B.bXE cng hpos).bd7 ≤ cng ∧
      (∀ (F : kW.{u}) (C : cBK F),
        F.n5 = (B.bXE cng hpos).n5 →
        F.aj5 = (B.bXE cng hpos).constants →
        (∀ T ∈ F.lG, F.parameters.delta T ≤ cng) →
        Nonempty (cbQ F C)) ∧
      (∀ (fUp : ℝ) (V₀ : ℝ≥0∞) (hMin : ℝ),
        0 < fUp → V₀ ≠ (⊤ : ℝ≥0∞) → 0 < hMin →
        ∃ n : ℕ, ∀ (F : kW.{u}) (O : adG F),
          F.n5 = B.n5 →
          F.aj5 = B.constants →
          O.H ≤ fUp →
          ea4 F O →
          m7 (F.metric 0) Set.univ ≤ V₀ →
          (∀ T ∈ F.lG ∩ abg O,
            F.parameters.delta T ≤ cng ∧ hMin ≤ F.parameters.h T) →
          ∀ S : Finset ℝ,
            (↑S : Set ℝ) ⊆ F.lG ∩ abg O →
              S.card ≤ n) := by
  obtain ⟨cng, hpos, hle, chk, count⟩ :=
    V49.wEs B.n5 B.constants
  refine ⟨cng, hpos, hle, min_le_right _ _, ?_, ?_⟩
  · intro F C hg₀ hK hdelta
    exact chk F C hg₀ hK hdelta
  · intro fUp V₀ hMin ep0 hV₀ eTt
    obtain ⟨n, hn⟩ := count fUp V₀ hMin ep0 hV₀ eTt
    refine ⟨n, ?_⟩
    intro F' O hg₀' hK' hH controls z9 aSb
    exact hn F' O hg₀' hK' hH controls z9 aSb
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure a0R
    (S : afB.{u})
    (N : aKm S) where
  induction : ∀ (p : afC S.constants) (hp : S.avL p),
    Nonempty (bMu.{u} p
      (Classical.choice (N.induction p hp)))
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem bhI.mono
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    {g : RiemannianMetric 3 M} {D : aO g} {x : M} {B B' : ℝ}
    (h : bhI g D x B) (hB : B ≤ B') :
    bhI g D x B' := by
  exact ⟨h.1,
    h.2.1.trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg h.1.le _)),
    h.2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩
namespace afB
variable (S : afB.{u})
noncomputable def ewV : ℝ :=
  max 1 (max S.aiz.dU1 (max S.aiz.ddy
    (max S.aiz.cnL.dER
      S.aiz.cnL.dUE)))
theorem p1v : 1 ≤ S.ewV := le_max_left _ _
theorem xmE : 0 < S.ewV :=
  zero_lt_one.trans_le S.p1v
theorem ysx : S.aiz.dU1 ≤ S.ewV :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem ysy :
    S.aiz.ddy ≤ S.ewV :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem ysz :
    S.aiz.cnL.dER ≤ S.ewV :=
  (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
theorem ysA :
    S.aiz.cnL.dUE ≤ S.ewV :=
  (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
section ysB
end ysB
section maU
end maU
end afB
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.wI
noncomputable def aPZ {K : agd}
    (p : afC K) : ℝ :=
  8 * Real.sqrt (wO (p.i + 1)) * (1 + wO (p.i + 1))
noncomputable def dFK {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V) : ℝ :=
  min (p.kappa (Fin.last p.i)) (min (p.kappa 0) (U.kappa / 8))
theorem l9u {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V) :
    0 < dFK p U :=
  lt_min (p.aqS _) (lt_min (p.aqS _) (div_pos U.aqS (by norm_num)))
theorem pZf {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V) :
    dFK p U ≤ p.kappa (Fin.last p.i) := min_le_left _ _
theorem pZc {K : agd}
    (p : afC K) {auO l0 V : ℝ}
    (U : bvJ.{u} 3 auO l0 V) :
    dFK p U ≤ U.kappa / 8 :=
  (min_le_right _ _).trans (min_le_right _ _)
end PoincareMT.Proofs.wI
end
section
namespace PoincareMT.Proofs.wI
theorem yiF {rho budget : ℝ} (jD : 0 < rho)
    (aed : 0 ≤ budget) :
    ∃ a : ℝ, 0 < a ∧ a ≤ rho ^ 2 / 12 ∧ a ≤ rho ^ 2 / 4 ∧
      budget < rho ^ 2 / (16 * Real.sqrt a) := by
  let q := rho ^ 2 / (32 * (budget + 1))
  have hq : 0 < q := by dsimp only [q]; positivity
  let a := min (rho ^ 2 / 24) (q ^ 2)
  have ha : 0 < a := lt_min (by positivity) (sq_pos_of_pos hq)
  have cQ : a ≤ rho ^ 2 / 24 := min_le_left _ _
  have hroot : Real.sqrt a ≤ q := Real.sqrt_le_iff.mpr ⟨hq.le, min_le_right _ _⟩
  have xg := mul_le_mul_of_nonneg_left hroot
    (by positivity : 0 ≤ 16 * (budget + 1))
  have hcancel : 16 * (budget + 1) * q = rho ^ 2 / 2 := by
    dsimp only [q]
    field_simp [show budget + 1 ≠ 0 by positivity]
    ring
  rw [hcancel] at xg
  refine ⟨a, ha, by nlinarith [sq_nonneg rho], by nlinarith [sq_nonneg rho], ?_⟩
  apply (lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr ha))).mpr
  nlinarith [Real.sqrt_pos.mpr ha, sq_pos_of_pos jD]
theorem yiG {mu : ℝ} (hmu : 0 < mu) (ell l9b : ℝ) :
    ∃ A : ℝ, 0 < A ∧ l9b < A / 2 ∧ ell < mu * A ^ 2 / 4 := by
  let q := (max ell 0 + 1) / mu
  have hq : 0 < q := by dsimp only [q]; positivity
  let A := max (2 * l9b + 2) (4 * Real.sqrt q)
  have hA : 0 < A :=
    (by positivity : 0 < 4 * Real.sqrt q).trans_le (le_max_right _ _)
  have abo : 4 * Real.sqrt q ≤ A := le_max_right _ _
  have aek : 16 * q ≤ A ^ 2 := by
    nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg q]
  have jg := mul_le_mul_of_nonneg_left aek hmu.le
  have hcancel : mu * q = max ell 0 + 1 := by
    dsimp only [q]
    exact mul_div_cancel₀ _ hmu.ne'
  have aed : ell < max ell 0 + 1 := (le_max_left ell 0).trans_lt (lt_add_one _)
  refine ⟨A, hA, by linarith [le_max_left (2 * l9b + 2) (4 * Real.sqrt q)], ?_⟩
  nlinarith [le_max_right ell 0]
end PoincareMT.Proofs.wI
end
section
open Set MeasureTheory
open scoped intervalIntegral
universe u
namespace PoincareMT.Proofs.wI
theorem yjB {c a theta : ℝ} (ha : a < 1) (lX : theta < 1) :
    (∫ t in a..theta, c / (2 * (1 - t))) =
      (c / 2) * (Real.log (1 - a) - Real.log (1 - theta)) := by
  have zF : (fun t : ℝ => c / (2 * (1 - t))) =
      fun t => (c / 2) * (1 - t)⁻¹ := by
    funext t
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [zF, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1,
    integral_inv_of_pos (sub_pos.mpr lX) (sub_pos.mpr ha),
    Real.log_div (sub_pos.mpr ha).ne' (sub_pos.mpr lX).ne']
theorem yjC {c a theta : ℝ} (hc : 0 ≤ c)
    (ha : a ≤ 1 / 2) (lX : theta < 1) :
    -(c / 2) * (Real.log (1 - theta) + Real.log 2) ≤
      ∫ t in a..theta, c / (2 * (1 - t)) := by
  have gH0 : a < 1 := by linarith
  rw [yjB gH0 lX]
  have hlog : -Real.log 2 ≤ Real.log (1 - a) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith : (1 / 2 : ℝ) ≤ 1 - a)
    simpa only [one_div, Real.log_inv] using h
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ c / 2)
  linarith
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
private theorem yi6 {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem l9e
    {F : kW.{u}} {W : al9 F}
    (H : apc W) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hNo : Disjoint F.lG (Ioc a b))
    (ko : Icc a b ⊆ H.generalized.interval)
    {K : Set (F.slice a).carrier} (hK : Qs K)
    (l7 : K ⊆ aUP F a) :
    ∃ N : Set H.generalized.point, Qs N ∧
      ∀ (t : ℝ) (ht : t ∈ Icc a b) (y : (H.generalized.slice t).carrier),
        ((F.am3 a b hab hJ hNo).identify ⟨t, ht⟩).symm
          (H.history.forward t (ko ht) y) ∈ K →
        (⟨t, y⟩ : H.generalized.point) ∈ N := by
  let S := F.am3 a b hab hJ hNo
  have htime : ∀ s ∈ Icc 0 (b - a), a + s / 1 ∈ Icc a b := by
    intro s hs
    constructor <;> simp only [div_one] <;> linarith [hs.1, hs.2]
  let e := F.lKS hab hJ hNo zero_lt_one ordConnected_Icc htime univ
  have hzero : (0 : ℝ) ∈ Icc 0 (b - a) := ⟨le_rfl, sub_nonneg.mpr hab.le⟩
  have hbase : ∀ h x, x ∈ (univ : Set (F.slice a).carrier) →
      HEq (e.forward 0 h x) x := by
    intro h x _
    exact F.poj hab hJ hNo zero_lt_one ordConnected_Icc htime univ h x
  have aI4 : ∀ s ∈ Icc 0 (b - a), a + s / 1 ∈ H.generalized.interval :=
    fun s hs => ko (htime s hs)
  obtain ⟨lift, forward, _metric⟩ := pYI H isOpen_univ e
    hzero (fun _ hs => hs.1) hbase aI4
  let f : Icc 0 (b - a) × K → H.generalized.point :=
    fun z => lift.aaF z.1.val z.1.property z.2.val
  have hf : Qq f := by
    exact lift.embedding.continuous.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk
        (fun z => ⟨mem_univ z.2.val, l7 z.2.property⟩)))
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  refine ⟨range f, isCompact_range hf, ?_⟩
  intro t ht y hy
  let x := (S.identify ⟨t, ht⟩).symm (H.history.forward t (ko ht) y)
  have hx : x ∈ K := hy
  have bpT : x ∈ univ ∩ aUP F a := ⟨mem_univ x, l7 hx⟩
  have hs : t - a ∈ Icc 0 (b - a) := by constructor <;> linarith [ht.1, ht.2]
  refine ⟨(⟨t - a, hs⟩, ⟨x, hx⟩), ?_⟩
  change lift.aaF (t - a) hs x = (⟨t, y⟩ : H.generalized.point)
  have lB : a + (t - a) / 1 = t := by simp
  have hid : (⟨a + (t - a) / 1, htime (t - a) hs⟩ : Icc a b) = ⟨t, ht⟩ :=
    Subtype.ext lB
  have aar : (⟨a + (t - a) / 1, e.forward (t - a) hs x⟩ :
      Σ t, (F.slice t).carrier) = ⟨t, H.history.forward t (ko ht) y⟩ := by
    have heq := congrArg (fun r : Icc a b =>
      (⟨r.val, (S.identify r) x⟩ : Σ t, (F.slice t).carrier)) hid
    exact heq.trans (congrArg (Sigma.mk t)
      ((S.identify ⟨t, ht⟩).apply_symm_apply (H.history.forward t (ko ht) y)))
  apply Sigma.ext lB
  apply yi6 H.history (aI4 (t - a) hs) (ko ht) lB
  exact (heq_of_eq (forward (t - a) hs x bpT)).trans (Sigma.mk.inj_iff.mp aar).2
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff ENNReal Topology
namespace PoincareMT.adY
theorem ewS (g₀ : k5)
    (z : amy) (hz : 0 ≤ z.2) :
    g₀.s9.coordinate z ≠ 0 := by
  intro hzero
  have hge := iuM g₀ z hz
  rw [hzero, norm_zero, aXq] at hge
  exact (not_le_of_gt g₀.s9.radius_pos) hge
theorem jSF (g₀ : k5)
    (theta : aZ) {s : ℝ} (hs : 0 ≤ s) :
    Qj 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun t : ℝ => g₀.s9.coordinate (theta, t)) s :=
  (fWJ g₀ (theta, s)
    (lt_of_lt_of_le (neg_lt_zero.mpr g₀.s9.bm3) hs)).comp s
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt
theorem pDA (g₀ : k5)
    (theta : aZ) {s : ℝ} (hs : 0 ≤ s) :
    dcQ g₀.metric
      (fun t : ℝ => g₀.s9.coordinate (theta, t)) s = 1 := by
  have hC := (fWJ g₀ (theta, s)
    (lt_of_lt_of_le (neg_lt_zero.mpr g₀.s9.bm3) hs)).mdifferentiableAt
      (by simp)
  have hm : mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t : ℝ => g₀.s9.coordinate (theta, t)) s 1 =
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g₀.s9.coordinate
        (theta, s) (0, 1) := by
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (g₀.s9.coordinate ∘ fun t : ℝ => (theta, t)) s 1 = _
    rw [mfderiv_comp s hC (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
      ContinuousLinearMap.comp_apply, mfderiv_prod_right]
    rfl
  unfold dcQ RiemannianMetric.cV
  rw [hm]
  calc
    _ = Real.sqrt (cST 0 (theta, s) (0, 1) (0, 1)) :=
      congrArg Real.sqrt (g₀.s9.amg (theta, s) hs (0, 1) (0, 1))
    _ = 1 := by
      let S : Qa ℝ (Fin 2) →L[ℝ] cZ :=
        mfderiv (𝓡 2) (𝓡 3) (fun theta : aZ => theta.1) theta
      change Real.sqrt (2 * (1 - 0) * inner ℝ (S 0) (S 0) + (1 : ℝ) * 1) = 1
      simp
theorem xjv (g₀ : k5)
    (theta : aZ) {t : ℝ} (ht : 0 ≤ t) :
    acJ g₀ ‖g₀.s9.coordinate (theta, t)‖ ≤
      g₀.s9.radius + t := by
  let gamma : ℝ → cZ := fun s => g₀.s9.coordinate (theta, s)
  have kN : Qh 𝓘(ℝ, ℝ) (𝓡 3) ∞ gamma (Set.Icc 0 t) :=
    fun s hs => (jSF g₀ theta hs.1).contMDiffWithinAt
  have hdiff : ∀ s, 0 ≤ s → Qr ℝ gamma s := fun s hs =>
    (jSF g₀ theta hs).contDiffAt.differentiableAt (by simp)
  have hbound := norm_sub_le_integral_of_norm_deriv_le_of_le ht
    ((bGb g₀).continuous.comp_continuousOn kN.continuousOn.norm)
    (show DifferentiableOn ℝ (fun s => acJ g₀ ‖gamma s‖)
        (Set.Ioo 0 t) from fun s hs =>
      (fUL g₀ (hdiff s hs.1.le).hasDerivAt
        (ewS g₀ (theta, s) hs.1.le)).differentiableAt
          |>.differentiableWithinAt)
    (Filter.Eventually.of_forall fun s hs => (pDv g₀
      (hdiff s hs.1.le) (ewS g₀ (theta, s) hs.1.le)).trans_eq
        (pDA g₀ theta hs.1.le))
    (intervalIntegrable_const (c := (1 : ℝ)))
  simp only [Function.comp_apply, gamma, jSG, Real.norm_eq_abs,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hbound
  linarith [le_abs_self (acJ g₀
    ‖g₀.s9.coordinate (theta, t)‖ - g₀.s9.radius)]
theorem jSH (g₀ : k5)
    {x : cZ}
    (hx : g₀.s9.radius < acJ g₀ ‖x‖) :
    Qj (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ g₀.s9.inverse x := by
  have hmem : x ∈ g₀.s9.carrier := by
    rw [ewT]
    exact hx.le
  exact (g₀.s9.yF x hmem).contMDiffAt
    (lU3 g₀ hx)
theorem pDG (g₀ : k5)
    {x : cZ}
    (hx : acJ g₀ ‖x‖ = g₀.s9.radius) :
    (g₀.s9.inverse x).2 = 0 := by
  have hmem : x ∈ g₀.s9.carrier := by
    rw [ewT]
    exact hx.ge
  apply (xjw g₀ _ (g₀.s9.inverse_domain x hmem)).mp
  rw [g₀.s9.aZ2 hmem]
  exact hx
theorem xjx (g₀ : k5)
    {x : cZ}
    (hx : g₀.s9.radius < acJ g₀ ‖x‖)
    (v : cZ) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) g₀.s9.coordinate
        (g₀.s9.inverse x)
        (mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) g₀.s9.inverse x v) = v := by
  have hmem : x ∈ g₀.s9.carrier := by
    rw [ewT]
    exact hx.le
  have hC := (fWJ g₀ (g₀.s9.inverse x)
    (lt_of_lt_of_le (neg_lt_zero.mpr g₀.s9.bm3)
      (g₀.s9.inverse_domain x hmem))).mdifferentiableAt (by simp)
  have hJ := (jSH g₀ hx).mdifferentiableAt (by simp)
  have heq : g₀.s9.coordinate ∘ g₀.s9.inverse =ᶠ[nhds x] id := by
    filter_upwards [lU3 g₀ hx] with y hy
    exact g₀.s9.aZ2 hy
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x hC hJ, mfderiv_id] at hd
  exact congrArg (fun L => L v) hd
set_option backward.isDefEq.respectTransparency false in
theorem xjy (g₀ : k5)
    {x : cZ}
    (hx : g₀.s9.radius < acJ g₀ ‖x‖)
    (v : cZ) :
    |fderiv ℝ (fun y : cZ => (g₀.s9.inverse y).2) x v| ≤
      g₀.metric.cV x v := by
  let z := g₀.s9.inverse x
  let w : ea8 :=
    mfderiv (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) g₀.s9.inverse x v
  let S : Qa ℝ (Fin 2) →L[ℝ] cZ :=
    mfderiv (𝓡 2) (𝓡 3) (fun theta : aZ => theta.1) z.1
  have hmem : x ∈ g₀.s9.carrier := by
    rw [ewT]
    exact hx.le
  have hm := g₀.s9.amg z
    (g₀.s9.inverse_domain x hmem) w w
  rw [xjx g₀ hx,
    g₀.s9.aZ2 hmem] at hm
  change g₀.metric.inner x v v =
    2 * (1 - 0) * inner ℝ (S w.1) (S w.1) + w.2 * w.2 at hm
  have hm' : g₀.metric.inner x v v = 2 * inner ℝ (S w.1) (S w.1) + w.2 * w.2 := by
    simpa only [sub_zero, mul_one] using hm
  have hsq : w.2 ^ 2 ≤ g₀.metric.inner x v v := by
    rw [real_inner_self_eq_norm_sq] at hm'
    nlinarith [sq_nonneg ‖S w.1‖]
  have hderiv : fderiv ℝ (fun y : cZ =>
      (g₀.s9.inverse y).2) x v = w.2 := by
    have hcomp := mfderiv_comp_apply x mdifferentiableAt_snd
      ((jSH g₀ hx).mdifferentiableAt (by simp)) v
    simpa only [mfderiv_eq_fderiv, mfderiv_snd, ContinuousLinearMap.coe_snd',
      TangentSpace, Function.comp_def, w] using hcomp
  rw [hderiv]
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  change |w.2| ^ 2 ≤ (Real.sqrt (g₀.metric.inner x v v)) ^ 2
  rw [sq_abs, Real.sq_sqrt (dMy g₀.metric x v)]
  exact hsq
end PoincareMT.adY
end
section
open scoped ContDiff Topology
namespace PoincareMT.adY
noncomputable def aGN (g₀ : k5)
    (x : cZ) : ℝ :=
  g₀.s9.radius + 4 - acJ g₀ ‖x‖
theorem fmF (g₀ : k5) :
    Qq (aGN g₀) :=
  continuous_const.sub ((bGb g₀).continuous.comp continuous_norm)
theorem eb6 (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) : Qo ℝ ∞ (aGN g₀) x :=
  contDiffAt_const.sub ((bGb g₀).contDiffAt.comp x (contDiffAt_norm ℝ hx))
@[simp]
theorem fWG (g₀ : k5) :
    aGN g₀ 0 = g₀.s9.radius + 4 := by
  simp [aGN, aXq]
noncomputable def cb0 (g₀ : k5) (x : cZ) : ℝ :=
  chG (aGN g₀ x)
noncomputable def ewR (g₀ : k5) (r : ℝ)
    (x : cZ) : ℝ :=
  ddk (g₀.s9.radius + 4) r (aGN g₀ x)
theorem pDm (g₀ : k5) :
    cb0 g₀ =ᶠ[nhds 0] fun _ => 0 := by
  have hopen : IsOpen {x | (7 / 4 : ℝ) < aGN g₀ x} :=
    isOpen_lt continuous_const (fmF g₀)
  have hzero : (7 / 4 : ℝ) < aGN g₀ 0 := by
    rw [fWG]
    linarith [g₀.s9.radius_pos]
  filter_upwards [hopen.mem_nhds hzero] with x hx
  exact lUs hx.le
theorem lUW (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    ewR g₀ r =ᶠ[nhds 0] fun _ => 0 := by
  have hopen : IsOpen {x | g₀.s9.radius + 4 - r / 2 <
      aGN g₀ x} :=
    isOpen_lt continuous_const (fmF g₀)
  have hzero : g₀.s9.radius + 4 - r / 2 < aGN g₀ 0 := by
    rw [fWG]
    linarith
  filter_upwards [hopen.mem_nhds hzero] with x hx
  exact pCo hr hx.le
theorem lUX (g₀ : k5) :
    Qw ℝ ∞ (cb0 g₀) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (pDm g₀)
  · exact iuw.contDiffAt.comp x (eb6 g₀ hx)
theorem lUY (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    Qw ℝ ∞ (ewR g₀ r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq (lUW g₀ hr)
  · exact (pCk _ r).contDiffAt.comp x (eb6 g₀ hx)
theorem jSe (g₀ : k5) (x : cZ) :
    0 ≤ cb0 g₀ x ∧ cb0 g₀ x ≤ 1 :=
  ⟨xhe _, xhf _⟩
theorem lUz (g₀ : k5) (r : ℝ) (x : cZ) :
    0 ≤ ewR g₀ r x ∧ ewR g₀ r x ≤ 1 :=
  ⟨pCl _ _ _, pCm _ _ _⟩
theorem pDn (g₀ : k5) :
    tsupport (cb0 g₀) ⊆
      {x | g₀.s9.radius + 4 - 7 / 4 ≤ acJ g₀ ‖x‖} := by
  apply closure_minimal _ (isClosed_le continuous_const
    ((bGb g₀).continuous.comp continuous_norm))
  intro x hx
  change cb0 g₀ x ≠ 0 at hx
  change g₀.s9.radius + 4 - 7 / 4 ≤ acJ g₀ ‖x‖
  apply le_of_not_gt
  intro hlt
  apply hx
  apply lUs
  dsimp [aGN]
  linarith
noncomputable def bcH (g₀ : k5)
    (C q epsilon r : ℝ) (x : cZ) : ℝ :=
  ewR g₀ r x * aAf C q epsilon (aGN g₀ x) +
    (1 - ewR g₀ r x) * aAf C q epsilon (g₀.s9.radius + 4)
theorem xiZ (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) :
    bcH g₀ C q epsilon r =ᶠ[nhds 0]
      fun _ => aAf C q epsilon (g₀.s9.radius + 4) := by
  filter_upwards [lUW g₀ hr] with x hx
  simp [bcH, hx]
theorem ddo (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) :
    Qw ℝ ∞ (bcH g₀ C q epsilon r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    exact contDiffAt_const.congr_of_eventuallyEq
      (xiZ g₀ C q epsilon hr)
  · exact ((lUY g₀ hr).contDiffAt.mul
      ((xhc C q epsilon).contDiffAt.comp x
        (eb6 g₀ hx))).add
      ((contDiffAt_const.sub (lUY g₀ hr).contDiffAt).mul contDiffAt_const)
theorem cCg (g₀ : k5)
    (C q epsilon r : ℝ) (x : cZ) :
    0 < bcH g₀ C q epsilon r x := by
  have hb := lUz g₀ r x
  have iJ := jSm C q epsilon (aGN g₀ x)
  have htip := jSm C q epsilon (g₀.s9.radius + 4)
  unfold bcH
  rcases hb.1.lt_or_eq with hbpos | aDA
  · exact add_pos_of_pos_of_nonneg (mul_pos hbpos iJ)
      (mul_nonneg (sub_nonneg.mpr hb.2) htip.le)
  · rw [← aDA]
    simpa using htip
theorem xi1 (g₀ : k5)
    {r : ℝ} (hr : 0 < r) (hrA : r ≤ g₀.s9.radius)
    {x : cZ} (hx : aGN g₀ x ≤ 2) :
    ewR g₀ r x = 1 := by
  apply pCn hr
  linarith [g₀.s9.radius_pos]
theorem pDb (g₀ : k5)
    (C q epsilon : ℝ) {r : ℝ} (hr : 0 < r) (hrA : r ≤ g₀.s9.radius)
    {x : cZ} (hx : aGN g₀ x ≤ 2) :
    bcH g₀ C q epsilon r x =
      aAf C q epsilon (aGN g₀ x) := by
  simp [bcH, xi1 g₀ hr hrA hx]
theorem xi2 (g₀ : k5)
    (C epsilon : ℝ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hrA : r ≤ g₀.s9.radius)
    {x : cZ} (hx : aGN g₀ x ≤ 0) :
    bcH g₀ C q epsilon r x = 1 := by
  rw [pDb g₀ C q epsilon hr hrA (by linarith)]
  exact xhd hq hx
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M32
open aaH
variable {X : Type u} [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 X}
private theorem iyt (D : aO g) (x : X)
    (u v : Qb (𝓡 3) x) (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    D.oH x (a • u + b • v) (c • u + d • v) =
      D.oH x u v := by
  have hnum : D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * D.jW x u v u v := by
    simp only [D.ceb, D.cki,
      D.cx2, D.b8Z,
      D.bnX, D.bxr,
      D.bN8, D.bst,
      D.cec, D.cGe]
    simp only [D.awa x v u,
      D.ayW x u v v u]
    ring
  have acN : aj1 g x (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * aj1 g x u v := by
    simp only [aj1, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      g.symm x v u]
    ring
  change _ / aj1 g x _ _ = _ / aj1 g x _ _
  rw [hnum, acN]
  field_simp [hdet]
private theorem l2L (x : X)
    (u v : Qb (𝓡 3) x) (huv : aO.afl g x u v) :
    Ja ℝ ![u, v] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have horth : Orthonormal ℝ (![u, v] : Fin 2 → Qb (𝓡 3) x) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact huv.1
    · exact huv.2.2
    · change inner ℝ v u = 0
      rw [real_inner_comm]
      exact huv.2.2
    · exact huv.2.1
  exact horth.linearIndependent
private theorem l2M (D : aO g) (x : X)
    (e : Qa ℝ (Fin 3) ≃ₗ[ℝ] Qb (𝓡 3) x) :
    {k : ℝ | ∃ u v : Qb (𝓡 3) x,
      aO.afl g x u v ∧ k = D.jW x u v u v} =
      (fun p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3) =>
        D.oH x (e p.1) (e p.2)) '' a7S 3 := by
  ext k
  constructor
  · rintro ⟨u, v, huv, hk⟩
    have hlin := (l2L x u v huv).map'
      e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    have dm7 : Ja ℝ ![e.symm u, e.symm v] := by
      convert! hlin using 1
      ext i
      fin_cases i <;> rfl
    obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
      aO.dxl (e.symm u) (e.symm v) dm7
    refine ⟨(a • e.symm u + b • e.symm v, c • e.symm u + d • e.symm v), ?_, ?_⟩
    · refine ⟨?_, ?_, hpq⟩
      · nlinarith [real_inner_self_eq_norm_sq (a • e.symm u + b • e.symm v),
          norm_nonneg (a • e.symm u + b • e.symm v)]
      · nlinarith [real_inner_self_eq_norm_sq (c • e.symm u + d • e.symm v),
          norm_nonneg (c • e.symm u + d • e.symm v)]
    · simp only [map_add, map_smul, e.apply_symm_apply]
      rw [iyt D x u v a b c d hdet]
      simp only [aO.oH, huv.1, huv.2.1, huv.2.2,
        one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one]
      exact hk.symm
  · rintro ⟨⟨p, q⟩, hpq, hk⟩
    have horth : Orthonormal ℝ (![p, q] : Fin 2 → Qa ℝ (Fin 3)) := by
      constructor
      · intro i
        fin_cases i
        · exact hpq.1
        · exact hpq.2.1
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hpq.2.2
        · change inner ℝ q p = 0
          rw [real_inner_comm]
          exact hpq.2.2
        · exact (hij rfl).elim
    have hlin := horth.linearIndependent.map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
    have dm7 : Ja ℝ ![e p, e q] := by
      convert! hlin using 1
      ext i
      fin_cases i <;> rfl
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨a, b, c, d, hdet, hu, hv, huv⟩ :=
      aO.dxl (e p) (e q) dm7
    refine ⟨a • e p + b • e q, c • e p + d • e q, ⟨hu, hv, huv⟩, ?_⟩
    change D.oH x (e p) (e q) = k at hk
    rw [← hk, ← iyt D x (e p) (e q) a b c d hdet]
    change _ / (inner ℝ (a • e p + b • e q) (a • e p + b • e q) *
      inner ℝ (c • e p + d • e q) (c • e p + d • e q) -
      (inner ℝ (a • e p + b • e q) (c • e p + d • e q)) ^ 2) = _
    rw [hu, hv, huv]
    norm_num
theorem l2N {J : Set ℝ}
    (G : bY 3 X J) (x : X) :
    Qt (fun t => (G.connection t).a1j x) J := by
  let V := Qa ℝ (Fin 3)
  let e := trivializationAt V (Qb (𝓡 3) : X → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let L : V ≃ₗ[ℝ] Qb (𝓡 3) x :=
    (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
  have hL (v : V) : L v = e.symmL ℝ x v := by
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) v
  let P := a7S 3
  let : CompactSpace P := isCompact_iff_compactSpace.mp (d7C 3)
  let f (t : J) (p : P) : ℝ :=
    (G.connection t).oH x (e.symmL ℝ x p.1.1) (e.symmL ℝ x p.1.2)
  have hf : Qq (Function.uncurry f) := by
    have h := (fMS G x).comp_continuous
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p : J × P => ⟨⟨p.1.property, hx⟩, p.2.property⟩)
    exact h
  have himage (t : J) : f t '' univ =
      (fun p : V × V => (G.connection t).oH x (L p.1) (L p.2)) '' P := by
    ext k
    constructor
    · rintro ⟨p, _, hp⟩
      exact ⟨p.1, p.2, by simpa only [f, hL] using hp⟩
    · rintro ⟨p, hp, hk⟩
      exact ⟨⟨p, hp⟩, mem_univ _, by simpa only [f, hL] using hk⟩
  have hmin := (isCompact_univ : Qs (univ : Set P)).continuous_sInf (f := f) hf
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hmin.congr
  intro t
  rw [himage]
  exact congrArg sInf (l2M (G.connection t) x L).symm
theorem l2O {J : Set ℝ}
    (G : bY 3 X J) (x : X) :
    Qt (fun t => (G.connection t).agn x) J :=
  (l2N G x).neg.sup continuousOn_const
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aEd
open aaH
section xRG
variable {X : Type u} [Qc X]
  [Qd (Qa ℝ (Fin 3)) X] [Qe (𝓡 3) ∞ X]
  {g : RiemannianMetric 3 X}
private theorem iyt (D : aO g) (x : X)
    (u v : Qb (𝓡 3) x) (a b c d : ℝ) (hdet : a * d - b * c ≠ 0) :
    D.oH x (a • u + b • v) (c • u + d • v) =
      D.oH x u v := by
  have hnum : D.jW x (a • u + b • v) (c • u + d • v)
      (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * D.jW x u v u v := by
    simp only [D.ceb, D.cki,
      D.cx2, D.b8Z,
      D.bnX, D.bxr,
      D.bN8, D.bst,
      D.cec, D.cGe]
    simp only [D.awa x v u,
      D.ayW x u v v u]
    ring
  have acN : aj1 g x (a • u + b • v) (c • u + d • v) =
      (a * d - b * c) ^ 2 * aj1 g x u v := by
    simp only [aj1, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      g.symm x v u]
    ring
  change _ / aj1 g x _ _ = _ / aj1 g x _ _
  rw [hnum, acN]
  field_simp [hdet]
private theorem l2L (x : X)
    (u v : Qb (𝓡 3) x) (huv : aO.afl g x u v) :
    Ja ℝ ![u, v] := by
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have xRH : ‖u‖ = 1 := by
    have hu : inner ℝ u u = 1 := huv.1
    nlinarith [real_inner_self_eq_norm_sq u, norm_nonneg u]
  have gFg : ‖v‖ = 1 := by
    have hv : inner ℝ v v = 1 := huv.2.1
    nlinarith [real_inner_self_eq_norm_sq v, norm_nonneg v]
  have horth : Orthonormal ℝ (![u, v] : Fin 2 → Qb (𝓡 3) x) := by
    constructor
    · intro i
      fin_cases i
      · exact xRH
      · exact gFg
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact huv.2.2
      · change inner ℝ v u = 0
        rw [real_inner_comm]
        exact huv.2.2
      · exact (hij rfl).elim
  exact horth.linearIndependent
private theorem l2M (D : aO g) (x : X)
    (e : Qa ℝ (Fin 3) ≃ₗ[ℝ] Qb (𝓡 3) x) :
    {k : ℝ | ∃ u v : Qb (𝓡 3) x,
      aO.afl g x u v ∧ k = D.jW x u v u v} =
      (fun p : Qa ℝ (Fin 3) × Qa ℝ (Fin 3) =>
        D.oH x (e p.1) (e p.2)) '' a7S 3 := by
  ext k
  constructor
  · rintro ⟨u, v, huv, hk⟩
    have hlin := (l2L x u v huv).map'
      e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    have dm7 : Ja ℝ ![e.symm u, e.symm v] := by
      convert! hlin using 1
      ext i
      fin_cases i <;> rfl
    obtain ⟨a, b, c, d, hdet, hp, hq, hpq⟩ :=
      aO.dxl (e.symm u) (e.symm v) dm7
    refine ⟨(a • e.symm u + b • e.symm v, c • e.symm u + d • e.symm v), ?_, ?_⟩
    · refine ⟨?_, ?_, hpq⟩
      · nlinarith [real_inner_self_eq_norm_sq (a • e.symm u + b • e.symm v),
          norm_nonneg (a • e.symm u + b • e.symm v)]
      · nlinarith [real_inner_self_eq_norm_sq (c • e.symm u + d • e.symm v),
          norm_nonneg (c • e.symm u + d • e.symm v)]
    · simp only [map_add, map_smul, e.apply_symm_apply]
      rw [iyt D x u v a b c d hdet]
      simp only [aO.oH, huv.1, huv.2.1, huv.2.2,
        one_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, div_one]
      exact hk.symm
  · rintro ⟨⟨p, q⟩, hpq, hk⟩
    have horth : Orthonormal ℝ (![p, q] : Fin 2 → Qa ℝ (Fin 3)) := by
      constructor
      · intro i
        fin_cases i
        · exact hpq.1
        · exact hpq.2.1
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact hpq.2.2
        · change inner ℝ q p = 0
          rw [real_inner_comm]
          exact hpq.2.2
        · exact (hij rfl).elim
    have hlin := horth.linearIndependent.map' e.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
    have dm7 : Ja ℝ ![e p, e q] := by
      convert! hlin using 1
      ext i
      fin_cases i <;> rfl
    let : Bundle.RiemannianBundle (Qb (𝓡 3) : X → Type _) :=
      ⟨g.toRiemannianMetric⟩
    obtain ⟨a, b, c, d, hdet, hu, hv, huv⟩ :=
      aO.dxl (e p) (e q) dm7
    refine ⟨a • e p + b • e q, c • e p + d • e q, ⟨hu, hv, huv⟩, ?_⟩
    change D.oH x (e p) (e q) = k at hk
    rw [← hk, ← iyt D x (e p) (e q) a b c d hdet]
    change _ / (inner ℝ (a • e p + b • e q) (a • e p + b • e q) *
      inner ℝ (c • e p + d • e q) (c • e p + d • e q) -
      (inner ℝ (a • e p + b • e q) (c • e p + d • e q)) ^ 2) = _
    rw [hu, hv, huv]
    norm_num
theorem l2N {J : Set ℝ}
    (G : bY 3 X J) (x : X) :
    Qt (fun t => (G.connection t).a1j x) J := by
  let V := Qa ℝ (Fin 3)
  let e := trivializationAt V (Qb (𝓡 3) : X → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let L : V ≃ₗ[ℝ] Qb (𝓡 3) x :=
    (e.continuousLinearEquivAt ℝ x hx).symm.toLinearEquiv
  have hL (v : V) : L v = e.symmL ℝ x v := by
    exact congrFun (e.symm_continuousLinearEquivAt_eq hx) v
  let P := a7S 3
  let : CompactSpace P := isCompact_iff_compactSpace.mp (d7C 3)
  let f (t : J) (p : P) : ℝ :=
    (G.connection t).oH x (e.symmL ℝ x p.1.1) (e.symmL ℝ x p.1.2)
  have hf : Qq (Function.uncurry f) := by
    have h := (fMS G x).comp_continuous
      (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p : J × P => ⟨⟨p.1.property, hx⟩, p.2.property⟩)
    exact h
  have himage (t : J) : f t '' univ =
      (fun p : V × V => (G.connection t).oH x (L p.1) (L p.2)) '' P := by
    ext k
    constructor
    · rintro ⟨p, _, hp⟩
      exact ⟨p.1, p.2, by simpa only [f, hL] using hp⟩
    · rintro ⟨p, hp, hk⟩
      exact ⟨⟨p, hp⟩, mem_univ _, by simpa only [f, hL] using hk⟩
  have hmin := (isCompact_univ : Qs (univ : Set P)).continuous_sInf (f := f) hf
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hmin.congr
  intro t
  rw [himage]
  exact congrArg sInf (l2M (G.connection t) x L).symm
theorem l2O {J : Set ℝ}
    (G : bY 3 X J) (x : X) :
    Qt (fun t => (G.connection t).agn x) J :=
  (l2N G x).neg.sup continuousOn_const
end xRG
variable {F : uO.{u}} {T : ℝ}
    {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M]
    [Qe (𝓡 3) ∞ M] [Qi M] [Ql M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
private theorem iyu
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval) :
    ∀ᶠ t in 𝓝[<] T, t ∈ F.interval ∧ t ∈ (E.extended.box b).interval := by
  have hpos : 0 < T := lt_of_le_of_lt
    (H.dU2 H.reference.fYL) H.reference.ag9
  obtain ⟨U, hU, heq⟩ := (E.extended.box b).bi9
  have hTU : T ∈ U := (heq ▸ hT).2
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds hpos),
    nhdsWithin_le_nhds (hU.mem_nhds hTU)] with t ht ht0 htU
  have htF : t ∈ F.interval := H.dFq ⟨ht0.le, ht⟩
  exact ⟨htF, heq ▸ ⟨E.bhC htF, htU⟩⟩
private theorem cTA (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier) :
    (G.connection t).aF ((G.box b).forward t ht x) =
      ((G.box b).flow.connection t).aF x := by
  exact (((G.box b).flow.connection t).av9
    (G.connection t) isOpen_univ ((G.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((G.box b).amg t ht y v w).symm) (mem_univ x)).symm
private theorem iyv (G : uO.{u})
    (b : G.alS) (t : ℝ) (ht : t ∈ (G.box b).interval)
    (x : (G.box b).carrier.carrier) :
    (G.connection t).agn ((G.box b).forward t ht x) =
      ((G.box b).flow.connection t).agn x := by
  exact (((G.box b).flow.connection t).ddj
    (G.connection t) isOpen_univ ((G.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((G.box b).amg t ht y v w).symm) (mem_univ x)).symm
theorem iyw
    (jo : ai0.{u})
    (H : zX F T M) (E : awo F T)
    (b : E.extended.alS) (hT : T ∈ (E.extended.box b).interval)
    (x : (E.extended.box b).carrier.carrier) :
    -6 / (1 + 4 * T) ≤ ((E.extended.box b).flow.connection T).aF x ∧
      (0 < ((E.extended.box b).flow.connection T).agn x →
        2 * ((E.extended.box b).flow.connection T).agn x *
          (Real.log (((E.extended.box b).flow.connection T).agn x) +
            Real.log (1 + T) - 3) ≤
          ((E.extended.box b).flow.connection T).aF x) := by
  have hpos : 0 < T := lt_of_le_of_lt
    (H.dU2 H.reference.fYL) H.reference.ag9
  have ae3 := iyu H E b hT
  have hfilter : 𝓝[<] T ≤ 𝓝[(E.extended.box b).interval] T :=
    nhdsWithin_le_iff.mpr (ae3.mono fun _ ht => ht.2)
  have hscalar := (Poincare.Geometry.bY.ad8.evs
    jo _ (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have abH := (l2O (E.extended.box b).flow x T hT).tendsto.mono_left hfilter
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · have avZ : Tendsto (fun t : ℝ => -6 / (1 + 4 * t)) (𝓝[<] T)
        (𝓝 (-6 / (1 + 4 * T))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (htime.const_mul 4)) (by linarith)
    apply le_of_tendsto_of_tendsto avZ hscalar
    filter_upwards [ae3] with t ht
    have h := (gIS H E t ht.1).2.2.1
      ((E.extended.box b).forward t ht.2 x)
    simpa only [uO.scalar, cTA] using h
  · intro hn
    have fnP : Tendsto (fun t : ℝ => Real.log (1 + t)) (𝓝[<] T)
        (𝓝 (Real.log (1 + T))) :=
      (tendsto_const_nhds.add htime).log (by linarith)
    have oq := (abH.const_mul 2).mul
      (((abH.log hn.ne').add fnP).sub (tendsto_const_nhds (x := (3 : ℝ))))
    apply le_of_tendsto_of_tendsto oq hscalar
    filter_upwards [ae3, abH.eventually (Ioi_mem_nhds hn)] with t ht hnt
    have h := (gIS H E t ht.1).2.2.2
      ((E.extended.box b).forward t ht.2 x)
    simp only [uO.scalar, cTA,
      iyv] at h
    exact h hnt
theorem l2P
    (jo : ai0.{u})
    (H : zX F T M) (E : awo F T)
    (hT : T ∈ E.extended.interval) : icZ E.extended T := by
  have hpos : 0 < T := lt_of_le_of_lt
    (H.dU2 H.reference.fYL) H.reference.ag9
  refine ⟨hT, hpos.le, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb, y, rfl⟩ := E.extended.bIK T x
    change -6 / (1 + 4 * T) ≤ (E.extended.connection T).aF _
    rw [cTA]
    exact (iyw jo H E b hb y).1
  · intro x
    obtain ⟨b, hb, y, rfl⟩ := E.extended.bIK T x
    change 0 < (E.extended.connection T).agn _ → _
    rw [iyv]
    change 0 < ((E.extended.box b).flow.connection T).agn y →
      _ ≤ (E.extended.connection T).aF _
    rw [cTA]
    exact (iyw jo H E b hb y).2
end PoincareMT.aEd
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
theorem uO.l4D (F : uO.{u})
    (b : F.alS) (t : ℝ) (ht : t ∈ (F.box b).interval)
    (x : (F.box b).carrier.carrier) :
    ((F.box b).flow.connection t).aF x =
      (F.connection t).aF ((F.box b).forward t ht x) := by
  exact ((F.box b).flow.connection t).av9
    (F.connection t) isOpen_univ ((F.box b).aa6 t ht).contMDiffOn
    (fun y _ v w => ((F.box b).amg t ht y v w).symm) (mem_univ x)
namespace zX
variable {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qi M] [Ql M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem pRO (H : zX F T M) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, t ∉ H.chU := by
  obtain ⟨delta, hdelta, hsep⟩ := H.jVw T H.pOM
  let s := (max H.reference.kQ (T - delta) + T) / 2
  have hmax : max H.reference.kQ (T - delta) < T :=
    max_lt H.reference.ag9 (sub_lt_self T hdelta)
  have bcL : H.reference.kQ < s := by
    dsimp [s]
    linarith [le_max_left H.reference.kQ (T - delta)]
  have jzM : T - delta < s := by
    dsimp [s]
    linarith [le_max_right H.reference.kQ (T - delta)]
  have hsT : s < T := by dsimp [s]; linarith
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht fVR
  have hdist := hsep t fVR ht.2.ne
  rw [abs_of_neg (sub_neg.mpr ht.2)] at hdist
  linarith [ht.1]
theorem pRM (H : zX F T M) : CompactSpace M := by
  obtain ⟨s, bcL, hsT, l7⟩ := H.pRO
  have hs : s ∈ Ico H.reference.kQ T := ⟨bcL.le, hsT⟩
  have hcompact := H.jVx s (H.reference.bwm hs)
    (l7 s ⟨le_rfl, hsT⟩)
  apply isCompact_univ_iff.mp
  have himage : H.reference.inverse s hs '' (univ : Set (F.slice s).carrier) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact ⟨H.reference.forward s hs x, mem_univ _, H.reference.tA s hs x⟩
  rw [← himage]
  exact hcompact.image (H.reference.yF s hs).continuous
theorem iy9 (H : zX F T M)
    (g9 : kD.{u}) (x : M) :
    Qt (fun t => H.reference.scalar t x) (Ico H.reference.kQ T) := by
  have hj : Qt (fun p : ℝ × M =>
      (H.reference.flow.connection p.1).aF p.2)
      (Ico H.reference.kQ T ×ˢ univ) :=
    (g9.azp 3 M _ H.reference.flow).continuousOn
  exact hj.comp (f := fun t : ℝ => (t, x))
    (continuous_id.prodMk continuous_const).continuousOn (fun t ht => ⟨ht, mem_univ x⟩)
theorem pRJ (H : zX F T M)
    (g9 : kD.{u}) (t : ℝ) (ht : t ∈ Ico H.reference.kQ T) :
    Qq (H.reference.scalar t) := by
  have hj : Qt (fun p : ℝ × M =>
      (H.reference.flow.connection p.1).aF p.2)
      (Ico H.reference.kQ T ×ˢ univ) :=
    (g9.azp 3 M _ H.reference.flow).continuousOn
  exact hj.comp_continuous (f := fun x : M => (t, x))
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
theorem izc (H : zX F T M)
    (x : M) (t : ℝ) (ht : t ∈ Ioo H.reference.kQ T)
    (hR : H.r₀⁻¹ ^ 2 ≤ H.reference.scalar t x) :
    ∃ d : ℝ, Qm (fun s => H.reference.scalar s x) d t ∧
      |d| ≤ H.awW * H.reference.scalar t x ^ 2 := by
  have ht' : t ∈ Ico H.reference.kQ T := ⟨ht.1.le, ht.2⟩
  obtain ⟨b, y, delta, hdelta, agg⟩ := H.reference.aAZ t ht' x
  have iJ : ∀ᶠ s in 𝓝 t, s ∈ Ioo H.reference.kQ T ∧ |s - t| < delta := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t hdelta] with s hs hdist
    exact ⟨hs, by simpa only [Metric.mem_ball, Real.dist_eq] using hdist⟩
  have hmem : (F.box b).interval ∈ 𝓝 t := by
    filter_upwards [iJ] with s hs
    exact (agg s ⟨hs.1.1.le, hs.1.2⟩ hs.2).choose
  have heq : (fun s => H.reference.scalar s x) =ᶠ[𝓝 t]
      (fun s => ((F.box b).flow.connection s).aF y) := by
    filter_upwards [iJ] with s hs
    obtain ⟨hb, yI⟩ := agg s ⟨hs.1.1.le, hs.1.2⟩ hs.2
    dsimp only [a5T.scalar]
    rw [← H.reference.aBH s ⟨hs.1.1.le, hs.1.2⟩ x,
      yI, ← F.l4D b s hb y]
  have c8h := heq.eq_of_nhds
  obtain ⟨d, hd, hbound⟩ := H.dp1 b t (mem_of_mem_nhds hmem) y
    (by simpa only [← c8h] using hR)
  refine ⟨d, (hd.hasDerivAt hmem).congr_of_eventuallyEq heq, ?_⟩
  simpa only [← c8h] using hbound
theorem pRK (H : zX F T M) :
    ∃ L : ℝ, ∀ t ∈ Ico H.reference.kQ T, ∀ x : M, L ≤ H.reference.scalar t x := by
  obtain ⟨L, hL⟩ := H.pON
  refine ⟨L, fun t ht x => ?_⟩
  dsimp only [a5T.scalar]
  rw [← H.reference.aBH t ht x]
  exact hL ⟨t, H.reference.forward t ht x⟩ (H.reference.bwm ht)
end zX
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nJ
variable {M X : Type*} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem puo (e : Qf M X)
    (hsource : N.vQ ⊆ e.source) :
    Qs (e '' N.vQ) ∧ e '' N.core = interior (e '' N.vQ) := by
  refine ⟨N.aCB.image_of_continuousOn (e.continuousOn.mono hsource), ?_⟩
  rw [N.ar6]
  exact e.wSL hsource
theorem pup [T2Space X] (e : Qf M X)
    (hsource : N.vQ ⊆ e.source) :
    frontier (e '' N.vQ) = e '' N.aa4 := by
  rw [← N.aFw]
  symm
  apply e.lOu
  · simpa only [N.aCB.isClosed.closure_eq] using N.aCB
  · simpa only [N.aCB.isClosed.closure_eq] using hsource
theorem wSM (e : Qf M X) {b : ℝ}
    (hsource : N.awn b ⊆ e.source) :
    e '' N.vQ = e '' N.awn b \
      e '' N.j9.region (-N.epsilon⁻¹) b := by
  have he : N.j9.region (-N.epsilon⁻¹) b ⊆ e.source :=
    fun _ hx => hsource (Or.inr hx)
  rw [← e.puq hsource he]
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨Or.inl hx, ?_⟩
    rw [N.al8] at hx
    exact fun h => hx.2 h.1
  · rintro ⟨hx, hnot⟩
    exact hx.resolve_right hnot
theorem wSN (e : Qf M X)
    {b : ℝ} (hb : -N.epsilon⁻¹ < b) (hsource : N.awn b ⊆ e.source) :
    e '' N.aa4 = e '' N.awn b ∩
      frontier (e '' N.j9.region (-N.epsilon⁻¹) b) := by
  rw [N.wPC hb]
  exact e.pur hsource (fun _ hx => hsource (Or.inr hx))
theorem wSO (e : Qf M X)
    {b c : ℝ} (hc : -N.epsilon⁻¹ < c) (hcb : c ≤ b)
    (hsource : N.awn b ⊆ e.source) :
    e '' N.aa4 ⊆ closure (e '' N.j9.region (-N.epsilon⁻¹) c) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxs : x ∈ e.source := hsource (Or.inl ((PoincareMT.nJ.brh.boX N) hx))
  have wD : N.j9.region (-N.epsilon⁻¹) c ⊆ e.source := by
    intro y hy
    exact hsource (Or.inr ⟨hy.1, hy.2.1, hy.2.2.trans_le hcb⟩)
  exact ((e.continuousOn x hxs).mono wD).mem_closure_image
    (N.jPa hc hx)
end PoincareMT.nJ
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
theorem wSW {b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) :
    aog g (N.awn b) ≤
      ENNReal.ofReal 2 * aog g N.carrier := by
  let c := (-N.epsilon⁻¹ + b) / 2
  have hc : -N.epsilon⁻¹ < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  obtain ⟨e, he, he', o9, hfix, hderiv⟩ :=
    Real.psO hcb hb'
  let d := N.psN hc hcb hb' e he he' o9 hfix
  have hinner : e (-N.epsilon⁻¹) = -N.epsilon⁻¹ := hfix _ hc.le
  have hvalid (x : M) (hx : x ∈ N.j9.carrier) :
      e (N.j9.dD x).2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    have ht : (N.j9.dD x).2 ∈
        Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      simpa only [N.afa] using (N.j9.aa3 x hx).2
    exact ⟨hinner ▸ e.strictMono ht.1, (o9 ▸ e.strictMono ht.2).trans hb'⟩
  have habs (s : ℝ) : |deriv (e : ℝ → ℝ) s| ≤ 1 := by
    rw [abs_of_pos (hderiv s).1]
    exact (hderiv s).2
  have hbound : ∀ x ∈ d.source, ∀ v : Qb (𝓡 3) x,
      g.cV (d x) (mfderiv (𝓡 3) (𝓡 3) d x v) ≤ 2 * g.cV x v := by
    intro x hx v
    exact N.wTK hc (hcb.trans hb') he hfix habs hvalid hx v
  have hdiam := g.gFR g d d.open_source
    (d.contMDiffOn_toFun.of_le (by exact_mod_cast le_top)) (by norm_num : (0 : ℝ) < 2) hbound
  rw [d.toPartialEquiv.image_source_eq_target] at hdiam
  exact hdiam
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.nD
variable {n : ℕ} {M X : Type*} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) X]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ X]
  (g : RiemannianMetric n M) (h : RiemannianMetric n X)
  (f : Qy (𝓡 n) (𝓡 n) M X ∞) (hf : ame g h f 1)
include hf
theorem wTJ (γ : ℝ → M) (a b : ℝ)
    (hγ : Qh 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b)) :
    h.pathELength (f ∘ γ) a b = g.pathELength γ a b := by
  simpa only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
    M13.dkN g h f 1 (by norm_num) hf γ a b hγ
theorem wTt (x : M) (r : ℝ) :
    f '' g.ball x r = h.ball (f x) r := by
  simpa only [Real.sqrt_one, one_mul] using
    M13.homothety_ball_image g h f 1 (by norm_num) hf x r
theorem wTu
    [Qi M] [Qi X] [Ql M] [Ql X]
    [T3Space M] [T3Space X] (U : Set M) :
    m7 h (f '' U) = m7 g U := by
  simpa only [Real.rpow_eq_pow, Real.one_rpow, ENNReal.ofReal_one, one_mul] using
    M13.homothety_volume_image g h f 1 (by norm_num) hf U
end PoincareMT.nD
namespace PoincareMT.nD
variable {M X : Type*} [Qc M] [Qc X]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qd (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
  (f : Qy (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
include hf
theorem puH (U : Set M) (x y : M) :
    adk h (f '' U) (f x) (f y) = adk g U x y := by
  apply le_antisymm
  · simpa only [ENNReal.ofReal_one, one_mul] using
      g.lOL h f U (fun z _ => f.contMDiffAt.of_le (by simp))
        (by norm_num : (0 : ℝ) < 1) (fun z _ v => by
          simpa only [Real.sqrt_one] using
            (M13.hm5 g h f 1 (by norm_num) hf z v).le) x y
  · apply le_sInf
    rintro L ⟨η, hη, hη0, hη1, hηU, rfl⟩
    have hη' : Qh 𝓘(ℝ) (𝓡 3) 1 (f.symm ∘ η) (Icc (0 : ℝ) 1) :=
      (f.symm.contMDiff.of_le (by simp)).comp_contMDiffOn hη
    have himage : (f.symm ∘ η) '' Icc (0 : ℝ) 1 ⊆ U := by
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨z, hz, heq⟩ := hηU ⟨s, hs, rfl⟩
      simpa only [Function.comp_apply, ← heq, f.symm_apply_apply] using hz
    have uj := wTJ g h f hf (f.symm ∘ η) 0 1 hη'
    have heq : f ∘ (f.symm ∘ η) = η := by
      funext s
      exact f.apply_symm_apply (η s)
    rw [heq] at uj
    rw [uj]
    exact sInf_le ⟨f.symm ∘ η, hη', by simp [Function.comp_apply, hη0],
      by simp [Function.comp_apply, hη1], himage, rfl⟩
theorem puB (U : Set M) :
    aog h (f '' U) = aog g U := by
  unfold aog
  congr 1
  ext L
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x, hx, hfx⟩ := p.1.property
    obtain ⟨y, hy, hfy⟩ := p.2.property
    refine ⟨(⟨x, hx⟩, ⟨y, hy⟩), ?_⟩
    change adk g U x y = adk h (f '' U) p.1.val p.2.val
    rw [← hfx, ← hfy, puH g h f hf]
  · rintro ⟨p, rfl⟩
    refine ⟨(⟨f p.1, ⟨p.1, p.1.property, rfl⟩⟩,
      ⟨f p.2, ⟨p.2, p.2.property, rfl⟩⟩), ?_⟩
    exact puH g h f hf U p.1 p.2
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.M13
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem puh (g : RiemannianMetric n M)
    (Q : ℝ) (hQ : 0 < Q) (γ : ℝ → M) (a b : ℝ)
    (hγ : Qh 𝓘(ℝ) (𝓡 n) 1 γ (Icc a b)) :
    RiemannianMetric.pathELength (ado g Q hQ) γ a b =
      ENNReal.ofReal (Real.sqrt Q) * g.pathELength γ a b := by
  simpa only [Diffeomorph.coe_refl, Function.id_comp] using
    dkN g (ado g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (aNS g Q hQ) γ a b hγ
theorem flW (g : RiemannianMetric n M)
    (Q : ℝ) (hQ : 0 < Q) (x : M) (r : ℝ) :
    RiemannianMetric.ball (ado g Q hQ) x (Real.sqrt Q * r) = g.ball x r := by
  simpa only [Diffeomorph.coe_refl, id_eq, image_id] using
    (homothety_ball_image g (ado g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (aNS g Q hQ) x r).symm
theorem lOp [T3Space M] [Qi M] [Ql M]
    (g : RiemannianMetric n M) (Q : ℝ) (hQ : 0 < Q) (X : Set M) :
    m7 (ado g Q hQ) X =
      ENNReal.ofReal (Real.rpow Q ((n : ℝ) / 2)) * m7 g X := by
  simpa only [Diffeomorph.coe_refl, image_id] using
    homothety_volume_image g (ado g Q hQ)
      (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (aNS g Q hQ) X
end PoincareMT.M13
namespace PoincareMT.M13
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem wSD (g : RiemannianMetric 3 M)
    (Q : ℝ) (hQ : 0 < Q) (X : Set M) (x y : M) :
    adk (ado g Q hQ) X x y =
      ENNReal.ofReal (Real.sqrt Q) * adk g X x y := by
  let c := ENNReal.ofReal (Real.sqrt Q)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr hQ)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  change adk (ado g Q hQ) X x y =
    c * adk g X x y
  apply le_antisymm
  · apply (ENNReal.inv_mul_le_iff hc0 hct).mp
    apply le_sInf
    rintro L ⟨γ, hγ, hγ0, hγ1, hγX, rfl⟩
    have hb : adk (ado g Q hQ) X x y ≤
        c * g.pathELength γ 0 1 := by
      rw [← puh g Q hQ γ 0 1 hγ]
      exact sInf_le ⟨γ, hγ, hγ0, hγ1, hγX, rfl⟩
    calc
      _ ≤ c⁻¹ * (c * g.pathELength γ 0 1) := mul_le_mul_right hb c⁻¹
      _ = _ := ENNReal.inv_mul_cancel_left hc0 hct
  · apply le_sInf
    rintro L ⟨γ, hγ, hγ0, hγ1, hγX, rfl⟩
    rw [puh g Q hQ γ 0 1 hγ]
    have hb : adk g X x y ≤ g.pathELength γ 0 1 :=
      sInf_le ⟨γ, hγ, hγ0, hγ1, hγX, rfl⟩
    exact mul_le_mul_right hb c
theorem lOr (g : RiemannianMetric 3 M)
    (Q : ℝ) (hQ : 0 < Q) (X : Set M) :
    aog (ado g Q hQ) X =
      ENNReal.ofReal (Real.sqrt Q) * aog g X := by
  change (⨆ p : X × X, adk (ado g Q hQ) X p.1 p.2) =
    ENNReal.ofReal (Real.sqrt Q) * ⨆ p : X × X, adk g X p.1 p.2
  simp_rw [wSD]
  exact (ENNReal.mul_iSup _ _).symm
end PoincareMT.M13
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.M13
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem dEp (D : aO g)
    [T2Space M] (Q : ℝ) (hQ : 0 < Q) (x : M) :
    (aol D Q hQ).aF x = D.aF x / Q :=
  bgV g (ado g Q hQ)
    (Diffeomorph.refl (𝓡 n) M ∞) Q hQ (aNS g Q hQ)
    D (aol D Q hQ) x
end PoincareMT.M13
namespace PoincareMT.d9
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem wTH (N : d9 g) (Q : ℝ) (hQ : 0 < Q) :
    (fun z v w => (Real.sqrt Q * N.scale)⁻¹ ^ 2 *
      oP (M13.ado g Q hQ) N.cO z v w) =
    (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w) := by
  funext z v w
  simp only [oP, M13.bHZ, mul_inv_rev, mul_pow]
  field_simp [hQ.ne']
  rw [Real.sq_sqrt hQ.le]
noncomputable def cJC [T2Space M] (N : d9 g) (Q : ℝ) (hQ : 0 < Q) :
    d9 (M13.ado g Q hQ) where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aiJ := N.aiJ
  scale := Real.sqrt Q * N.scale
  iO := mul_pos (Real.sqrt_pos.mpr hQ) N.iO
  center := N.center
  connection := M13.aol N.connection Q hQ
  aiy := by
    rw [M13.dEp]
    exact div_pos N.aiy hQ
  aye := by
    rw [M13.dEp, N.aye,
      Real.div_rpow N.aiy.le hQ.le]
    have hpow : Q ^ (-1 / 2 : ℝ) = (Real.sqrt Q)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hQ.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow, div_inv_eq_mul, mul_comm]
  carrier := N.carrier
  rO := N.rO
  coordinate := N.coordinate
  cO := N.cO
  cO_eq := N.cO_eq
  acz := N.acz
  dD := N.dD
  aa3 := N.aa3
  dD_left := N.dD_left
  dD_right := N.dD_right
  afX := N.afX
  lK := N.lK
  amF := N.amF
  aay := N.aay
  abQ := N.abQ
  aj0 := ⟨by
    rw [N.wTH Q hQ]
    exact N.aj0.close⟩
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wSG {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (bSG : epsilon < 1 / 2) :
    ∃ tau : ℝ, 0 < tau ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ d : ℝ, 0 < d → d ≤ epsilon →
      ∀ {M : Type u} {X : Type v} [Qc M] [Qc X]
        [Qd (Qa ℝ (Fin 3)) M]
        [Qd (Qa ℝ (Fin 3)) X]
        [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
        {g : RiemannianMetric 3 M} (h : RiemannianMetric 3 X) (N : d9 g),
        N.epsilon ≤ d → ∀ (D : aO h) (e : Qf M X),
        Qh (𝓡 3) (𝓡 3) ∞ e e.source →
        Qh (𝓡 3) (𝓡 3) ∞ e.symm e.target → N.carrier ⊆ e.source →
        ∀ q₀ : aZ,
        let B : abl := fun z v w =>
          N.scale⁻¹ ^ 2 * oP h (e ∘ N.cO) z v w
        let c := epsilon⁻¹ - d⁻¹
        let R := D.aF (e (N.cO (q₀, c)))
        akJ d B →
        (∀ (q : aZ) (s : ℝ), s ∈ Ioo (-d⁻¹) d⁻¹ →
          ∀ j ≤ Nat.floor epsilon⁻¹, ∀ a b : Fin 3,
            ‖iteratedFDeriv ℝ j (fun y =>
              vh B (chartAt E₂ q) y a b -
                ab6 0 (chartAt E₂ q) y a b) (0, s)‖ ≤ tau) →
        |N.scale ^ 2 * R - 1| ≤ eta →
        ∃ E : d9 h,
          E.epsilon = epsilon ∧ E.scale = R ^ (-1 / 2 : ℝ) ∧
          E.center = e (N.cO (q₀, c)) ∧ E.connection = D ∧
          E.carrier = e '' N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ∧
          E.lK = e '' (N.cO '' (univ ×ˢ ({c} : Set ℝ))) ∧
          ∀ a b : ℝ, -epsilon⁻¹ ≤ a → b ≤ epsilon⁻¹ →
            E.region a b = e '' N.region (a + c) (b + c) := by
  obtain ⟨tau, kB, eta, jh, aC5⟩ :=
    wSy hepsilon
  refine ⟨tau, kB, min eta (1 / 2), lt_min jh (by norm_num), ?_⟩
  intro d hd hde M X _ _ _ _ _ _ g h N hNd D e hf hi hsource q₀
  dsimp only
  intro hB yJ hscalar
  let B : abl := fun z v w =>
    N.scale⁻¹ ^ 2 * oP h (e ∘ N.cO) z v w
  let c : ℝ := epsilon⁻¹ - d⁻¹
  let R : ℝ := D.aF (e (N.cO (q₀, c)))
  have aam : |N.scale ^ 2 * R - 1| ≤ min eta (1 / 2) := hscalar
  have hR : 0 < R := by
    have hb := (abs_le.mp (aam.trans (min_le_right _ _))).1
    by_contra hnot
    have hmul := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.scale) (le_of_not_gt hnot)
    linarith
  have hdomain : Ioo (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆
      Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
    intro s hs
    have emR := inv_anti₀ N.epsilon_pos hNd
    have bzI := inv_anti₀ hd hde
    dsimp only [c] at hs
    constructor <;> linarith [hs.1, hs.2]
  have wD : N.region (-epsilon⁻¹ + c) (epsilon⁻¹ + c) ⊆ e.source :=
    fun _ hx => hsource hx.1
  have aiA : acF epsilon 0
      (fun z v w => (N.scale ^ 2 * R) * cS8 c B z v w) :=
    aC5 d hd hde B hB yJ (N.scale ^ 2 * R)
      (aam.trans (min_le_left _ _))
  have lZ : acF epsilon 0 (fun z v w =>
      (R ^ (-1 / 2 : ℝ))⁻¹ ^ 2 *
        oP h (fun z => e (N.cO (z.1, z.2 + c))) z v w) := by
    apply aiA.congr_cylinder
    intro z hz v w
    exact (N.wTa h e hf hsource hR c z
      (hdomain ⟨by linarith [hz.1], by linarith [hz.2]⟩) v w).symm
  let E := N.flX e hf hi hepsilon bSG hdomain wD D q₀
    (Real.rpow_pos_of_pos hR _) hR rfl lZ
  obtain ⟨he, hs, hc, hD, o7, aaW, _⟩ :=
    N.wTb e hf hi hepsilon bSG hdomain wD D q₀
      (Real.rpow_pos_of_pos hR _) hR rfl lZ
  refine ⟨E, he, hs, hc, hD, o7, aaW, ?_⟩
  intro a b ha hb
  exact N.jPJ e hf hi hepsilon bSG hdomain wD D q₀
    (Real.rpow_pos_of_pos hR _) hR rfl lZ a b ha hb
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nJ
variable {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qi M] [Ql M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : nJ g)
noncomputable def a9h (c : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ N.j9.carrier then max c (N.j9.dD x).2 else c
theorem jPQ (c : ℝ) {x : M} (hx : x ∈ N.j9.carrier) :
    N.a9h c x = max c (N.j9.dD x).2 := by
  simp only [a9h, if_pos hx]
theorem ir6 {c : ℝ} {x : M} (hx : x ∈ N.awn c) :
    N.a9h c x = c := by
  classical
  rcases hx with hxY | hxE
  · rw [N.al8] at hxY
    simp only [a9h, if_neg hxY.2]
  · rw [N.jPQ c hxE.1, max_eq_left hxE.2.2.le]
theorem jPL {c : ℝ}
    (hc : -N.epsilon⁻¹ < c) (hc' : c < N.epsilon⁻¹) :
    Qt (N.a9h c) N.carrier := by
  classical
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hxE : x ∈ N.j9.carrier
  · have hi := N.j9.afX.continuousOn.continuousAt
      (N.j9.rO.mem_nhds hxE)
    have heq : N.a9h c =ᶠ[𝓝 x]
        (fun y => max c (N.j9.dD y).2) := by
      filter_upwards [N.j9.rO.mem_nhds hxE] with y hy
      exact N.jPQ c hy
    have hf : ContinuousAt (fun y => max c (N.j9.dD y).2) x :=
      continuousAt_const.max hi.snd
    exact hf.congr_of_eventuallyEq heq
  · have hxY : x ∈ N.vQ := N.al8 ▸ ⟨hx, hxE⟩
    have heq : N.a9h c =ᶠ[𝓝 x] (fun _ => c) := by
      filter_upwards [(N.cuR hc hc').mem_nhds (Or.inl hxY)] with y hy
      exact N.ir6 hy
    exact continuousAt_const.congr_of_eventuallyEq heq
theorem dUe {c : ℝ} {x : M} (hx : c < N.a9h c x) :
    x ∈ N.j9.carrier ∧ N.a9h c x = (N.j9.dD x).2 := by
  classical
  by_cases hxE : x ∈ N.j9.carrier
  · rw [N.jPQ c hxE] at hx ⊢
    have hh : c < (N.j9.dD x).2 :=
      (lt_max_iff.mp hx).resolve_left (lt_irrefl c)
    exact ⟨hxE, max_eq_right hh.le⟩
  · simp only [a9h, if_neg hxE, lt_self_iff_false] at hx
theorem jPM {c b : ℝ}
    (hb : -N.epsilon⁻¹ < b) (hb' : b < N.epsilon⁻¹) (hcb : c ≤ b)
    {x : M} (hx : x ∈ frontier (N.awn b)) : N.a9h c x = b := by
  obtain ⟨z, hz, rfl⟩ := N.psL hb hb' hx
  have hzB : z.2 = b := hz.2
  have hzN : z.2 ∈ Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    simpa only [hzB, N.afa, mem_Ioo] using And.intro hb hb'
  rw [N.jPQ c (N.j9.a4z hzN),
    N.j9.cnq hzN, hzB, max_eq_right hcb]
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency false
open Set Bundle
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
variable {n : ℕ} {N : Type*} [Qc N]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (U : Set (Qa ℝ (Fin n))) (hU : IsOpen U) [Nonempty U]
    (e : Qa ℝ (Fin n) → N) (he : Qh (𝓡 n) (𝓡 n) ∞ e U)
    (hle : letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
      Jc (𝓡 n) (𝓡 n) ∞ (fun x : U => e x))
include he
theorem pu0 (g : RiemannianMetric n N) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ x : U, (g.atF (fun y : U => e y) hle).inner x =
      g.c7 e (x : Qa ℝ (Fin n)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro x
  have hed : Qp (𝓡 n) (𝓡 n) e (x : Qa ℝ (Fin n)) :=
    ((he x x.property).contMDiffAt (hU.mem_nhds x.property)).mdifferentiableAt (by simp)
  have hd := lOW hU (𝓡 n) hed
  ext v w
  change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) (fun y : U => e y) x v)
    (mfderiv (𝓡 n) (𝓡 n) (fun y : U => e y) x w) =
      g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w)
  rw [hd]
  rfl
theorem wUQ (g : RiemannianMetric n N) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ p x : U, (g.atF (fun y : U => e y) hle).c7
      (extChartAt (𝓡 n) p).symm (x : Qa ℝ (Fin n)) =
        g.c7 e (x : Qa ℝ (Fin n)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro p x
  rw [RiemannianMetric.dx3 U hU]
  exact pu0 U hU e he hle g x
theorem wUR {J : Set ℝ} (F : bY n N J) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    ∀ (t : ℝ) (x : U),
      ((F.cQ6 U hU (fun y : U => e y) hle).metric t).inner x =
        (F.metric t).c7 e (x : Qa ℝ (Fin n)) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  intro t x
  exact pu0 U hU e he hle (F.metric t) x
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d5
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem prX
    {n : ℕ} (C : d5 n) (gM : C.metric)
    (DM : @aO n C.carrier C.topologicalSpace C.chartedSpace C.isManifold gM)
    (q : C.carrier) (t : ℝ) (p : Qa ℝ (Fin n))
    (hp :
      letI : Qc C.carrier := C.topologicalSpace
      letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
      p ∈ (extChartAt (𝓡 n) q).target)
    (gE : RiemannianMetric n (Qa ℝ (Fin n))) (DE : aO gE)
    (h : ∀ᶠ x in 𝓝 p, ∀ a b : Fin n,
      gE.jd x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      C.ahT q (fun _ y v w => C.aGK gM y v w) a b (t, x)) :
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qe (𝓡 n) ∞ C.carrier := C.isManifold
    DE.aF p = DM.aF ((extChartAt (𝓡 n) q).symm p) := by
  let : Qc C.carrier := C.topologicalSpace
  let : Qd (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qe (𝓡 n) ∞ C.carrier := C.isManifold
  let c := extChartAt (𝓡 n) q
  obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp
    (inter_mem (extChartAt_target_mem_nhds' hp) h)
  apply DE.av9 DM hVo
    (fun x hx => (contMDiffWithinAt_extChartAt_symm_target (n := ∞) q
      (hV hx).1).contMDiffAt (extChartAt_target_mem_nhds' (hV hx).1)
        |>.contMDiffWithinAt) (x := p) (hx := hpV)
  intro x hx
  have hB : gE.jd x = gM.c7 c.symm x := by
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    intro a
    apply ContinuousLinearMap.coe_injective
    apply (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext
    exact (hV hx).2 a
  intro u v
  exact congrArg (fun B => B u v) hB
end PoincareMT.d5
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M N : Type*} [Qc M] [Qc N]
  [Qd (Qa ℝ (Fin n)) M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ M] [Qe (𝓡 n) ∞ N] [T2Space N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
theorem dEn
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.aF x = D'.aF (f x) / Q := by
  have hlocal := D.av9
    (M13.aol D' Q hQ) hU hf d7 hx
  exact hlocal.trans (M13.bgV h (M13.ado h Q hQ)
    (Diffeomorph.refl (𝓡 n) N ∞) Q hQ (M13.aNS h Q hQ)
    D' (M13.aol D' Q hQ) (f x))
theorem gFa
    (D : aO g) (D' : aO h) {Q : ℝ} (hQ : 0 < Q)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : Qh (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ u v : Qb (𝓡 n) y,
      g.inner y u v = Q * h.inner (f y) (mfderiv (𝓡 n) (𝓡 n) f y u)
        (mfderiv (𝓡 n) (𝓡 n) f y v))
    {x : M} (hx : x ∈ U) :
    D.iQ x = D'.iQ (f x) / Q := by
  have hlocal := D.bj7
    (M13.aol D' Q hQ) hU hf d7 hx
  exact hlocal.trans (M13.b4W h (M13.ado h Q hQ)
    (Diffeomorph.refl (𝓡 n) N ∞) Q hQ (M13.aNS h Q hQ)
    D' (M13.aol D' Q hQ) (f x))
end PoincareMT.aO
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (fMS)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (ib9)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (d7C)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (eso)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (aj1)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (cAr)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (b5P)
end PoincareMT.M04
namespace PoincareMT.M04
export PoincareMT.aaH (a7S)
end PoincareMT.M04
end
section
open Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem pxx (g₀ : k5)
    {x : cZ} (hx : x ≠ 0) (u v w : cZ) :
    let A := cJN g₀ ‖x‖
    let B := cuV g₀ ‖x‖
    let C := ebP g₀ ‖x‖
    g₀.connection.curvature x u v w =
      (B - A + A * B * ‖x‖ ^ 2) • (inner ℝ v w • u - inner ℝ u w • v) +
      ((C - deriv (cJN g₀) ‖x‖ / ‖x‖ + A ^ 2 + A * C * ‖x‖ ^ 2) *
        inner ℝ x w) • (inner ℝ x v • u - inner ℝ x u • v) +
      ((deriv (cuV g₀) ‖x‖ / ‖x‖ - C + B ^ 2 + B * C * ‖x‖ ^ 2) *
        (inner ℝ x u * inner ℝ v w - inner ℝ x v * inner ℝ u w)) • x := by
  dsimp only
  have he (p q : cZ) : g₀.connection.aeZ p q =ᶠ[𝓝 x]
      (fun y => Poincare.bXO (cJN g₀ ‖y‖)
        (cuV g₀ ‖y‖) (ebP g₀ ‖y‖) y p q) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact pxv g₀ hy p q
  have hp (p q : cZ) : g₀.connection.aeZ p q x =
      Poincare.bXO (cJN g₀ ‖x‖)
        (cuV g₀ ‖x‖) (ebP g₀ ‖x‖) x p q :=
    pxv g₀ hx p q
  rw [g₀.connection.bZJ,
    (he v w).fderiv_eq, (he u w).fderiv_eq]
  simp only [hp]
  obtain ⟨hA, hB, hC⟩ := w2t g₀ (norm_ne_zero_iff.mpr hx)
  exact Poincare.pv4 hx
    (hA.differentiableAt (by simp)).hasDerivAt
    (hB.differentiableAt (by simp)).hasDerivAt
    (hC.differentiableAt (by simp)).hasDerivAt u v w
set_option backward.isDefEq.respectTransparency false in
theorem w2x (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    g₀.connection.curvature (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
    ((1 - bMB g₀ r ^ 2) / r ^ 2) •
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  have hx : EuclideanSpace.single (0 : Fin 3) r ≠ (0 : cZ) := by
    simp [hr.ne']
  rw [pxx g₀ hx]
  simp only [EuclideanSpace.inner_single_right, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos hr]
  norm_num
  rw [w2k g₀ hr]
  simp
set_option backward.isDefEq.respectTransparency false in
theorem w2y (g₀ : k5) {r : ℝ} (hr : 0 < r) :
    g₀.connection.curvature (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
    (-bjt g₀ r * deriv (bMB g₀) r /
        (bDl g₀ r * r ^ 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hx : EuclideanSpace.single (0 : Fin 3) r ≠ (0 : cZ) := by
    simp [hr.ne']
  rw [pxx g₀ hx]
  simp only [EuclideanSpace.inner_single_right, PiLp.norm_single,
    Real.norm_eq_abs, abs_of_pos hr]
  norm_num
  have mJ : EuclideanSpace.single (0 : Fin 3) r =
      r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by ext i; simp
  rw [mJ, smul_smul, ← add_smul]
  congr 1
  convert! w2l g₀ hr using 1 <;> ring
set_option backward.isDefEq.respectTransparency false in
theorem pxm (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      bTY g₀ r * (1 - bMB g₀ r ^ 2) / r ^ 2 := by
  change g₀.metric.inner _ (g₀.connection.curvature _ _ _ _) _ = _
  rw [w2x g₀ hr]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change (1 - bMB g₀ r ^ 2) / r ^ 2 * bTY g₀ r = _
  ring
set_option backward.isDefEq.respectTransparency false in
theorem w11 (g₀ : k5)
    {r : ℝ} (hr : 0 < r) :
    g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      -(bDl g₀ r * bjt g₀ r / r ^ 2) *
        deriv (bMB g₀) r := by
  have ha := (dUi g₀ r).ne'
  change g₀.metric.inner _ (g₀.connection.curvature _ _ _ _) _ = _
  rw [w2y g₀ hr]
  simp only [map_smul, smul_apply, smul_eq_mul]
  change (-bjt g₀ r * deriv (bMB g₀) r /
    (bDl g₀ r * r ^ 2)) * cTd g₀ r = _
  rw [itr]
  field_simp
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
noncomputable def wXk {a : ℝ} (ha : 0 < a)
    (hapi : a ≤ Real.pi / 2) (hn : aSj a Real.pi = Real.sqrt 2) :
    ahQ (bDk a ha hapi) where
  radius := a + 3 / 2
  radius_pos := by linarith
  vQ := Metric.closedBall 0 (a + 3 / 2)
  dD9 := (wXl ha hapi (by linarith)).symm
  b6I := isCompact_closedBall _ _
  carrier := {x | a + 3 / 2 ≤ ‖x‖}
  aCZ := by
    rw [pvR ha hapi]
    ext x
    simp only [mem_ofPred_eq, mem_sdiff, mem_univ, Metric.mem_ball,
      dist_zero_right, true_and, not_lt]
  coordinate := dqa (a + 3 / 2)
  inverse := isH (a + 3 / 2)
  baW := wXe (by linarith)
  aZ1 := by
    intro z hz
    apply wXd
    have hz0 : 0 ≤ z.2 := hz.2
    linarith
  aZ2 := by
    intro x hx
    apply pv0
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < a + 3 / 2) hx)
  inverse_domain := by
    intro x hx
    exact sub_nonneg.mpr hx
  collar := 1 / 2
  bm3 := by norm_num
  av5 := (wXf (a + 3 / 2)).contMDiffOn
  yF := by
    intro x hx
    apply (wXh _ _).contMDiffWithinAt
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith : 0 < a + 3 / 2) hx)
  amg := by
    intro z hz v w
    exact wXm ha hapi hn _ z (by linarith) v w
end PoincareMT.nD
end
section
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
theorem wWV (a : ℝ) (x u v : cZ) :
    aXt a x u u * aXt a x v v - aXt a x u v ^ 2 =
      blc a ‖x‖ ^ 2 *
        (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2) +
      blc a ‖x‖ * bP2 a ‖x‖ *
        ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 := by
  exact Poincare.wWW _ _ x u v
set_option backward.isDefEq.respectTransparency false in
theorem pvQ {a : ℝ} (ha : 0 < a) (hapi : a ≤ Real.pi / 2)
    (D : aO (bDk a ha hapi))
    {x : cZ} (hx : x ≠ 0) (u v : cZ) :
    D.jW x u v u v =
      (-aSj a ‖x‖ * deriv (a5Q a) ‖x‖ / ‖x‖ ^ 4) *
        ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 +
      (aSj a ‖x‖ ^ 2 * (1 - a5Q a ‖x‖ ^ 2) / ‖x‖ ^ 4) *
        (inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 -
          ‖inner ℝ x u • v - inner ℝ x v • u‖ ^ 2 / ‖x‖ ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hf : aSj a ‖x‖ ≠ 0 :=
    (isF ha.le hapi (norm_pos_iff.mpr hx)).ne'
  change aXt a x (D.curvature x u v v) u = _
  rw [wWX ha hapi D hx, ebH,
    Poincare.lPx]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm u v]
  rw [bP2, if_neg hr, blc, if_neg hr]
  field_simp
  ring
set_option backward.isDefEq.respectTransparency false in
theorem wWY {a : ℝ}
    (ha : 0 < a) (hapi : a ≤ Real.pi / 2)
    (D : aO (bDk a ha hapi))
    {x : cZ} (hx : x ≠ 0)
    (hq : deriv (a5Q a) ‖x‖ = -aSj a ‖x‖ / 4)
    (hp : a5Q a ‖x‖ ^ 2 = 1 - aSj a ‖x‖ ^ 2 / 4)
    (u v : cZ) :
    D.jW x u v u v = (1 / 4 : ℝ) *
      (aXt a x u u * aXt a x v v - aXt a x u v ^ 2) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [pvQ ha hapi D hx, hq, hp, wWV,
    bP2, if_neg hr, blc, if_neg hr]
  field_simp
  ring
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.nD
theorem wPr (P : c1V.{0}) :
    ∃ byB : ℝ, 0 < byB ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ byB →
        ∃ C : ℝ, 0 < C ∧
          ∀ {I : mO}
            (F : bY 3 (Qa ℝ (Fin 3)) I.domain)
            (R : asF F.metric I),
            let G := aza (I := I) (F := F) R
            ∀ (p : ℕ → G.point) (mo : ∀ k, 0 < G.scalar (p k))
              (aG4 : Tendsto (fun k => G.scalar (p k)) atTop atTop)
              (Conv : ab9
                (bo4 G p mo aG4) (acV ⊤))
              {kappa : ℝ} (A : bPZ Conv.limit kappa),
              letI := Conv.limit.carrier.topologicalSpace
              letI := Conv.limit.carrier.measurableSpace
              letI := Conv.limit.carrier.borelSpace
              letI := Conv.limit.carrier.chartedSpace
              letI := Conv.limit.carrier.isManifold
              letI := Conv.limit.carrier.t2Space
              letI := Conv.limit.carrier.t3Space
              letI := Conv.limit.carrier.abd
              letI := Conv.limit.connectedSpace
              (∃ N : amh A.solution 0 epsilon, N.center = Conv.limit.base) ∨
                Nonempty (d93 A.solution 0 Conv.limit.base epsilon C) := by
  obtain ⟨byB, ewf, alR⟩ := P.lCo
  refine ⟨byB, ewf, ?_⟩
  intro epsilon hepsilon cQ
  obtain ⟨C, hC, ae8⟩ := alR epsilon hepsilon cQ
  refine ⟨C, hC, ?_⟩
  intro I F R
  dsimp only
  intro p mo aG4 Conv kappa A
  let : Qc Conv.limit.carrier.carrier := Conv.limit.carrier.topologicalSpace
  let : Qi Conv.limit.carrier.carrier := Conv.limit.carrier.measurableSpace
  let : Ql Conv.limit.carrier.carrier := Conv.limit.carrier.borelSpace
  let : Qd (Qa ℝ (Fin 3)) Conv.limit.carrier.carrier :=
    Conv.limit.carrier.chartedSpace
  let : Qe (𝓡 3) ∞ Conv.limit.carrier.carrier := Conv.limit.carrier.isManifold
  let : T2Space Conv.limit.carrier.carrier := Conv.limit.carrier.t2Space
  let : T3Space Conv.limit.carrier.carrier := Conv.limit.carrier.t3Space
  let : SecondCountableTopology Conv.limit.carrier.carrier := Conv.limit.carrier.abd
  let : Jb Conv.limit.carrier.carrier := Conv.limit.connectedSpace
  have hRP := wPD (I := I) (F := F) R
    p mo aG4 Conv A
  have hcompact := wPE (I := I) (F := F) R
    p mo aG4 Conv
  have h := ae8 A.solution hRP 0 le_rfl Conv.limit.base
  cases h with
  | b9 N hcenter => exact Or.inl ⟨N, hcenter⟩
  | cap N => exact Or.inr ⟨N⟩
  | component N => exact False.elim (hcompact N.compact)
  | round N => exact False.elim (hcompact N.compact)
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nD
theorem pr1 {g0 : k5}
    (F : ao0 g0) (P : kD.{0})
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime) :
    ∃ r0 kappa : ℝ, 0 < r0 ∧ 0 < kappa ∧ ∀ t ∈ Icc 0 T,
      ∀ q : cZ, ∀ r : ℝ, 0 < r → r ≤ r0 →
        ENNReal.ofReal (kappa * r ^ 3) ≤
          m7 (F.flow.metric t) ((F.flow.metric t).ball q r) := by
  obtain ⟨delta, b, v0, hdelta, hb, hv0, abp⟩ :=
    pxe g0.s9
  obtain ⟨c, hc, hnorm⟩ := pxf F P hT
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let d : ℝ := c * Real.sqrt b
  have hd : 0 < d := mul_pos hcpos (Real.sqrt_pos.mpr hb)
  let kappa : ℝ := v0 / (c ^ 3 * d ^ 3)
  have aaS : 0 < kappa := div_pos hv0 (mul_pos (pow_pos hcpos _) (pow_pos hd _))
  refine ⟨delta * d, kappa, mul_pos hdelta hd, aaS, ?_⟩
  intro t ht q r hr hr0
  let rho : ℝ := r / d
  have jD : 0 < rho := div_pos hr hd
  have pxg : rho ≤ delta := (div_le_iff₀ hd).mpr hr0
  obtain ⟨f, hf0, hsource, hcoeff, z9⟩ := abp q
  have hf : ContMDiffOn (𝓡 3) (𝓡 3) 1 f (Metric.ball 0 (2 * delta)) :=
    (f.contMDiffOn_toFun.of_le (by simp)).mono hsource
  have hdiff : ∀ z ∈ Metric.ball 0 (2 * delta), ∀ w : cZ,
      (F.flow.metric t).cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) ≤ d * ‖w‖ := by
    intro z hz w
    have h0 := puZ
      g0.metric f z hb.le (hcoeff z hz) w
    calc
      _ ≤ c * g0.metric.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) :=
        (hnorm t ht (f z) (mfderiv (𝓡 3) (𝓡 3) f z w)).2
      _ ≤ c * (Real.sqrt b * ‖w‖) := mul_le_mul_of_nonneg_left h0 hcpos.le
      _ = d * ‖w‖ := by dsimp [d]; ring
  have himage := wUF (F.flow.metric t) f
    hdelta hd jD pxg hf hdiff
  have feM : d * rho = r := by dsimp [rho]; field_simp
  rw [hf0, feM] at himage
  let A : Set cZ := f '' Metric.ball 0 rho
  have aE4 : ENNReal.ofReal (v0 * rho ^ 3) ≤
      ENNReal.ofReal c ^ 3 * m7 (F.flow.metric t) A :=
    (z9 rho ⟨jD, pxg⟩).trans
      (lOS (F.flow.metric t) g0.metric hcpos
        (fun x w => (hnorm t ht x w).1) A)
  have hc3 : 0 < c ^ 3 := pow_pos hcpos _
  have hdiv : ENNReal.ofReal (v0 * rho ^ 3) / ENNReal.ofReal (c ^ 3) ≤
      m7 (F.flow.metric t) A := by
    apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hc3).ne' ENNReal.ofReal_ne_top).mpr
    simpa only [ENNReal.ofReal_pow hcpos.le, mul_comm] using aE4
  calc
    ENNReal.ofReal (kappa * r ^ 3) = ENNReal.ofReal ((v0 * rho ^ 3) / c ^ 3) := by
      congr 1
      dsimp [kappa, rho]
      field_simp
    _ = ENNReal.ofReal (v0 * rho ^ 3) / ENNReal.ofReal (c ^ 3) :=
      ENNReal.ofReal_div_of_pos hc3
    _ ≤ m7 (F.flow.metric t) A := hdiv
    _ ≤ _ := measure_mono himage
end PoincareMT.nD
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace PoincareMT.nD
theorem w1M {g0 : k5}
    (F : ao0 g0) (P : kD.{0})
    {T : ℝ} (hT : T ∈ Ico 0 F.lifetime) :
    ∃ delta d V : ℝ, 0 < delta ∧ 0 < d ∧ 0 < V ∧ ∀ q : cZ,
      ∃ f : PartialDiffeomorph (𝓡 3) (𝓡 3) cZ cZ ∞,
        f 0 = q ∧ Metric.ball 0 delta ⊆ f.source ∧
        ∀ t ∈ Icc 0 T,
          (∀ z ∈ Metric.ball 0 delta, ∀ w : cZ,
            (F.flow.metric t).cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) ≤
              d * ‖w‖) ∧
          ENNReal.ofReal V ≤ m7 (F.flow.metric t)
            (f '' Metric.ball 0 delta) := by
  obtain ⟨delta, b, v0, hdelta, hb, hv0, abp⟩ :=
    pxe g0.s9
  obtain ⟨c, hc, hnorm⟩ := pxf F P hT
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let V := v0 * delta ^ 3 / c ^ 3
  have hV : 0 < V := div_pos (mul_pos hv0 (pow_pos hdelta _)) (pow_pos hcpos _)
  refine ⟨delta, c * Real.sqrt b, V, hdelta,
    mul_pos hcpos (Real.sqrt_pos.mpr hb), hV, ?_⟩
  intro q
  obtain ⟨f, hf0, hsource, hcoeff, z9⟩ := abp q
  have hsub : Metric.ball (0 : cZ) delta ⊆ Metric.ball 0 (2 * delta) :=
    Metric.ball_subset_ball (by linarith)
  refine ⟨f, hf0, hsub.trans hsource, fun t ht => ⟨?_, ?_⟩⟩
  · intro z hz w
    have h0 := puZ g0.metric f z
      hb.le (hcoeff z (hsub hz)) w
    calc
      _ ≤ c * g0.metric.cV (f z) (mfderiv (𝓡 3) (𝓡 3) f z w) :=
        (hnorm t ht (f z) (mfderiv (𝓡 3) (𝓡 3) f z w)).2
      _ ≤ c * (Real.sqrt b * ‖w‖) := mul_le_mul_of_nonneg_left h0 hcpos.le
      _ = _ := (mul_assoc _ _ _).symm
  · have aE4 := (z9 delta ⟨hdelta, le_rfl⟩).trans
      (lOS (F.flow.metric t) g0.metric hcpos
        (fun x w => (hnorm t ht x w).1) (f '' Metric.ball 0 delta))
    change ENNReal.ofReal (v0 * delta ^ 3 / c ^ 3) ≤ _
    rw [ENNReal.ofReal_div_of_pos (pow_pos hcpos 3)]
    apply (ENNReal.div_le_iff
      (ENNReal.ofReal_pos.mpr (pow_pos hcpos 3)).ne' ENNReal.ofReal_ne_top).mpr
    simpa only [ENNReal.ofReal_pow hcpos.le, mul_comm] using aE4
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
theorem wY6 (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Surjective (aav A) :=
  LinearMap.surjective_of_injective (f := (eT7 A).toLinearMap)
    (eT7 A).injective
noncomputable def wY7 (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    cZ ≃ₗᵢ[ℝ] cZ :=
  LinearIsometryEquiv.ofSurjective (eT7 A) (wY6 A)
theorem lPV
    (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Jc (𝓡 3) (𝓡 3) ∞ (aav A) :=
  (wY7 A).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
namespace ao0
variable {g0 : k5} (F : ao0 g0)
  (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
noncomputable def isO (t : ℝ) : RiemannianMetric 3 cZ :=
  (F.flow.metric t).atF (aav A)
    (lPV A)
theorem pws : isO F A 0 = g0.metric := by
  have hinner : ∀ x (u v : Qb (𝓡 3) x),
      (isO F A 0).inner x u v = g0.metric.inner x u v := by
    intro x u v
    change (F.flow.metric 0).inner (aav A x)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
      (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) = _
    rw [F.aPW]
    exact g0.apb A x u v
  cases h₁ : isO F A 0
  cases h₂ : g0.metric
  rw [h₁, h₂] at hinner
  simp only [Bundle.ContMDiffRiemannianMetric.mk.injEq]
  funext x
  ext u v
  exact hinner x u v
noncomputable def lPW (t : ℝ) : aO (isO F A t) :=
  if ht : t = 0 then
    (by rw [ht, pws F A]; exact g0.connection)
  else (isO F A t).a6k
theorem wY8 : HEq (lPW F A 0) g0.connection := by
  simp [lPW]
noncomputable def lPX : bY 3 cZ (Ico 0 F.lifetime) :=
  F.flow.caM (aav A)
    (lPV A) (lPW F A)
theorem wY9 (t : ℝ) (x : cZ) :
    ((lPX F A).connection t).iQ x =
      (F.flow.connection t).iQ (aav A x) := by
  apply aO.bj7
    ((lPX F A).connection t) (F.flow.connection t) isOpen_univ
    (lPV A).contMDiff.contMDiffOn
    (fun _ _ _ _ => rfl) (mem_univ x)
noncomputable def lPY : ao0 g0 where
  lifetime := F.lifetime
  ayl := F.ayl
  flow := lPX F A
  aPW := pws F A
  b6J := wY8 F A
  bf1 := by
    intro T hT hTF
    obtain ⟨K, hK, hb⟩ := F.bf1 T hT hTF
    refine ⟨K, hK, ?_⟩
    intro t ht x
    rw [wY9]
    exact hb t ht (aav A x)
theorem wZa (t : ℝ) (x : cZ)
    (u v : Qb (𝓡 3) x) :
    ((lPY F A).flow.metric t).inner x u v =
      (F.flow.metric t).inner (aav A x)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x u)
        (mfderiv (𝓡 3) (𝓡 3) (aav A) x v) := rfl
end ao0
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem az4.poc
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
    (S : az4 slice metric a b) (t : Icc a b)
    (x : (slice a).carrier) :
    S.transport ⟨a, ⟨le_rfl, S.ordered.le⟩⟩ t x = S.identify t x := by
  have hi : (S.identify ⟨a, ⟨le_rfl, S.ordered.le⟩⟩).symm x = x := by
    exact (S.bqI ((S.identify ⟨a, ⟨le_rfl, S.ordered.le⟩⟩).symm x)).symm.trans
      ((S.identify ⟨a, ⟨le_rfl, S.ordered.le⟩⟩).apply_symm_apply x)
  simp only [az4.transport, hi]
namespace kW
theorem wER (F : kW.{u}) {a b c t : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ F.vO)
    (hS : Disjoint F.lG (Ioc a b))
    (hac : a < c) (hK : Icc a c ⊆ F.vO)
    (hT : Disjoint F.lG (Ioc a c))
    (ht : t ∈ Icc a b) (ht' : t ∈ Icc a c) (x : (F.slice a).carrier) :
    (F.am3 a b hab hJ hS).identify ⟨t, ht⟩ x =
      (F.am3 a c hac hK hT).identify ⟨t, ht'⟩ x := by
  have h := F.clT a b a c hab hJ hS hac hK hT a t
    ⟨le_rfl, hab.le⟩ ht ⟨le_rfl, hac.le⟩ ht' x
  simpa only [az4.poc] using h
variable (F : kW.{u}) {a b : ℝ}
  (hJ : Ico a b ⊆ F.vO) (hS : Disjoint F.lG (Ioo a b))
noncomputable def c2v (t : Ico a b) :
    Qy (𝓡 3) (𝓡 3) (F.slice a).carrier (F.slice t.1).carrier ∞ := by
  have hac : a < (t.1 + b) / 2 := by linarith [t.2.1, t.2.2]
  have hcb : (t.1 + b) / 2 < b := by linarith [t.2.2]
  have hK : Icc a ((t.1 + b) / 2) ⊆ F.vO :=
    fun _ hs => hJ ⟨hs.1, hs.2.trans_lt hcb⟩
  have hT : Disjoint F.lG (Ioc a ((t.1 + b) / 2)) :=
    Set.disjoint_left.mpr fun _ hs ht =>
      Set.disjoint_left.mp hS hs ⟨ht.1, ht.2.trans_lt hcb⟩
  exact (F.am3 a ((t.1 + b) / 2) hac hK hT).identify
    ⟨t.1, t.2.1, by linarith [t.2.2]⟩
theorem lKM (t : Ico a b) {c : ℝ}
    (hac : a < c) (hK : Icc a c ⊆ F.vO)
    (hT : Disjoint F.lG (Ioc a c)) (ht : t.1 ∈ Icc a c)
    (x : (F.slice a).carrier) :
    F.c2v hJ hS t x =
      (F.am3 a c hac hK hT).identify ⟨t.1, ht⟩ x := by
  unfold c2v
  exact F.wER _ _ _ hac hK hT _ ht x
theorem jNG {c d : ℝ} (hcd : c < d)
    (hK : Icc c d ⊆ F.vO) (hT : Disjoint F.lG (Ioc c d))
    (s t : Ico a b) (hs : s.1 ∈ Icc c d) (ht : t.1 ∈ Icc c d)
    (x : (F.slice a).carrier) :
    (F.am3 c d hcd hK hT).transport ⟨s.1, hs⟩ ⟨t.1, ht⟩
      (F.c2v hJ hS s x) = F.c2v hJ hS t x := by
  let z := (max s.1 t.1 + b) / 2
  have hmax : max s.1 t.1 < b := max_lt s.2.2 t.2.2
  have hsz : s.1 ≤ z := by dsimp [z]; linarith [le_max_left s.1 t.1]
  have htz : t.1 ≤ z := by dsimp [z]; linarith [le_max_right s.1 t.1]
  have haz : a < z := by dsimp [z]; linarith [s.2.1, le_max_left s.1 t.1]
  have hzb : z < b := by dsimp [z]; linarith
  have hL : Icc a z ⊆ F.vO := fun _ hu => hJ ⟨hu.1, hu.2.trans_lt hzb⟩
  have hV : Disjoint F.lG (Ioc a z) :=
    Set.disjoint_left.mpr fun _ hs ht =>
      Set.disjoint_left.mp hS hs ⟨ht.1, ht.2.trans_lt hzb⟩
  rw [F.lKM hJ hS s haz hL hV ⟨s.2.1, hsz⟩,
    F.lKM hJ hS t haz hL hV ⟨t.2.1, htz⟩]
  rw [F.clT c d a z hcd hK hT haz hL hV
    s.1 t.1 hs ht ⟨s.2.1, hsz⟩ ⟨t.2.1, htz⟩]
  exact congrArg ((F.am3 a z haz hL hV).identify ⟨t.1, t.2.1, htz⟩)
    (((F.am3 a z haz hL hV).identify ⟨s.1, s.2.1, hsz⟩).symm_apply_apply x)
variable {q : ℝ} (hq : 0 < q) {I : Set ℝ} (hI : I.OrdConnected)
  (htime : ∀ s ∈ I, a + s / q ∈ Ico a b) (U : Set (F.slice a).carrier)
noncomputable def pod : rJ F (F.slice a) a q I U := by
  have fUz (s : ℝ) (hs : s ∈ I) (hT : a + s / q ∈ F.lG) :
      a + s / q = a := by
    apply le_antisymm _ (htime s hs).1
    by_contra h
    exact Set.disjoint_left.mp hS hT ⟨lt_of_not_ge h, (htime s hs).2⟩
  refine {
    iO := hq
    aJd := hI
    afN := ?_
    forward := fun s hs => F.c2v hJ hS ⟨a + s / q, htime s hs⟩
    inverse := fun s hs => (F.c2v hJ hS ⟨a + s / q, htime s hs⟩).symm
    aa6 := fun s hs =>
      (F.c2v hJ hS ⟨a + s / q, htime s hs⟩).contMDiff.contMDiffOn
    yF := fun s hs =>
      (F.c2v hJ hS ⟨a + s / q, htime s hs⟩).symm.contMDiff.contMDiffOn
    tA := fun s hs x _ =>
      (F.c2v hJ hS ⟨a + s / q, htime s hs⟩).symm_apply_apply x
    z7 := fun s hs x _ =>
      (F.c2v hJ hS ⟨a + s / q, htime s hs⟩).apply_symm_apply x
    aNd := ?_
    bcA := ?_
    aVR := ?_
    aY5 := ?_
  }
  · rintro _ ⟨s, hs, rfl⟩
    exact hJ (htime s hs)
  · intro c d hcd hK hT s hs t ht hs' ht' x _
    exact F.jNG hJ hS hcd hK hT
      ⟨a + s / q, htime s hs⟩ ⟨a + t / q, htime t ht⟩ hs' ht' x
  · intro s hs hT _ aXo
    obtain ⟨s', hs', hlt⟩ := aXo
    have lB : a + s' / q < a + s / q := by
      linarith [(div_lt_div_iff_of_pos_right hq).mpr hlt]
    rw [fUz s hs hT] at lB
    exact ((not_lt_of_ge (htime s' hs').1) lB).elim
  · intro s hs hT _ t ht ht' x _
    have aeP := ht'.2
    rw [fUz s hs hT] at aeP
    exact ((not_lt_of_ge (htime t ht).1) aeP).elim
  · intro s hs hT _ t ht ht' x _
    have aeP := ht'.2
    rw [fUz s hs hT] at aeP
    exact ((not_lt_of_ge (htime t ht).1) aeP).elim
theorem wES (hzero : (0 : ℝ) ∈ I) (x : (F.slice a).carrier) :
    HEq ((F.pod hJ hS hq hI htime U).forward 0 hzero x) x := by
  change HEq (F.c2v hJ hS ⟨a + 0 / q, htime 0 hzero⟩ x) x
  unfold c2v
  exact az4.poe _ _ (by simp) x
end kW
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure aqZ : Prop where
  curvature : kD.{u}
  a4h : ∀ (M : Type u) [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M]
    (I : mO) (F : bY 3 M I.domain)
    (Q : ℝ) (hQ : 0 < Q) (a : ℝ),
    Nonempty (bIN F Q hQ a)
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal BigOperators
universe u
namespace PoincareMT.ahq
theorem yKh
    {g₀ : k5} {K : agd} {P : aEX}
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {T : ℝ}
    (E : amG g₀ K P slice metric T) (loss : ℝ≥0∞)
    (bdl : ∀ i : Fin E.w6,
      m7 (metric T) (E.caps i).carrier + loss ≤
        m7 E.ani
          ((E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹)) :
    m7 (metric T) univ + (E.w6 : ℝ≥0∞) * loss ≤
      m7 E.ani univ := by
  classical
  let R := E.aaA.map '' E.acu
  let A := fun i : Fin E.w6 =>
    (E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹
  have hA (i : Fin E.w6) : Je (A i) := by
    let N := (E.vP i).b9
    have h0 : -N.epsilon⁻¹ ≤ (0 : ℝ) := neg_nonpos.mpr (inv_pos.mpr N.epsilon_pos).le
    rw [show A i = N.region 0 N.epsilon⁻¹ from rfl,
      ← meH N 0 N.epsilon⁻¹ h0 le_rfl]
    apply IsOpen.measurableSet
    apply (gLo N).isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
    intro z hz
    exact ⟨mem_univ _, h0.trans_lt hz.2.1, hz.2.2⟩
  have hdis : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hij
    exact (E.dD0 i j hij).mono
      (fun _ hx => hx.1) (fun _ hx => hx.1)
  have eWR : Disjoint R (⋃ i, A i) := by
    apply disjoint_iUnion_right.mpr
    intro i
    exact (E.dD1 i).symm
  have hpost : m7 (metric T) univ ≤
      m7 (metric T) E.at5 +
        ∑ i, m7 (metric T) (E.caps i).carrier := by
    rw [← E.b13]
    exact (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
  have yP : m7 E.ani R +
      ∑ i, m7 E.ani (A i) ≤
        m7 E.ani univ := by
    have yKi : m7 E.ani (⋃ i, A i) =
        ∑ i, m7 E.ani (A i) := by
      rw [measure_iUnion hdis hA, tsum_fintype]
    rw [← yKi, ← measure_union eWR (MeasurableSet.iUnion hA)]
    exact measure_mono (subset_univ _)
  calc
    _ ≤ (m7 (metric T) E.at5 +
        ∑ i, m7 (metric T) (E.caps i).carrier) +
          (E.w6 : ℝ≥0∞) * loss := add_le_add hpost le_rfl
    _ = m7 E.ani R +
        ∑ i, (m7 (metric T) (E.caps i).carrier + loss) := by
      rw [p7c E, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_assoc _ _ _
    _ ≤ m7 E.ani R +
        ∑ i, m7 E.ani (A i) :=
      add_le_add le_rfl (Finset.sum_le_sum (fun i _ => bdl i))
    _ ≤ _ := yP
theorem yJp (g₀ : k5) :
    ∃ c : ℝ, 0 < c ∧ ∀ K : agd,
      ∃ d : ℝ, 0 < d ∧ d ≤ K.a2X ∧
        ∀ (P : aEX) (slice : ℝ → l5.{u})
          (metric : ∀ t, RiemannianMetric 3 (slice t).carrier) (T : ℝ)
          (E : amG g₀ K P slice metric T),
          P.delta T ≤ d →
            (∀ i : Fin E.w6,
              m7 (metric T) (E.caps i).carrier +
                  ENNReal.ofReal (c * ((P.h T) ^ 3 / P.delta T)) ≤
                m7 E.ani
                  ((E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹)) ∧
            m7 (metric T) univ + (E.w6 : ℝ≥0∞) *
                ENNReal.ofReal (c * ((P.h T) ^ 3 / P.delta T)) ≤
              m7 E.ani univ := by
  obtain ⟨cn, dn, hcn, hdn, ach⟩ := yKj.{u}
  obtain ⟨bMJ, ddO, hcap⟩ := yKk.{u} g₀
  refine ⟨cn / 2, half_pos hcn, ?_⟩
  intro K
  obtain ⟨dc, hdc, yKl, iCU⟩ := hcap K
  let d := min dc (min dn (cn / (2 * bMJ)))
  have hd : 0 < d := lt_min hdc (lt_min hdn (div_pos hcn (mul_pos (by norm_num) ddO)))
  refine ⟨d, hd, (min_le_left _ _).trans yKl, ?_⟩
  intro P slice metric T E hdelta
  have hT : 0 ≤ T := E.ayz.trans E.ag9.le
  have hp : 0 < P.h T := P.h_pos T hT
  have hdp : 0 < P.delta T := P.avI T hT
  have hc := iCU P slice metric T E (hdelta.trans (min_le_left _ _))
  have cQ : P.delta T ≤ cn / (2 * bMJ) :=
    hdelta.trans ((min_le_right _ _).trans (min_le_right _ _))
  have b9n : bMJ * (P.h T) ^ 3 ≤ cn / 2 * ((P.h T) ^ 3 / P.delta T) := by
    have hm : P.delta T * (2 * bMJ) ≤ cn :=
      (le_div_iff₀ (mul_pos (by norm_num) ddO)).mp cQ
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hdp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hm (pow_nonneg hp.le 3)]
  have hper (i : Fin E.w6) :
      m7 (metric T) (E.caps i).carrier +
          ENNReal.ofReal (cn / 2 * ((P.h T) ^ 3 / P.delta T)) ≤
        m7 E.ani
          ((E.vP i).b9.region 0 (E.vP i).b9.epsilon⁻¹) := by
    have hn := ach E.terminal.carrier E.ani (E.vP i).b9 (by
      rw [E.bTL i]
      exact hdelta.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [E.chg i, E.bTL i] at hn
    calc
      _ ≤ ENNReal.ofReal (bMJ * (P.h T) ^ 3) +
          ENNReal.ofReal (cn / 2 * ((P.h T) ^ 3 / P.delta T)) := add_le_add (hc i) le_rfl
      _ ≤ ENNReal.ofReal (cn / 2 * ((P.h T) ^ 3 / P.delta T)) +
          ENNReal.ofReal (cn / 2 * ((P.h T) ^ 3 / P.delta T)) :=
        add_le_add (ENNReal.ofReal_le_ofReal b9n) le_rfl
      _ = ENNReal.ofReal (cn * (P.h T) ^ 3 / P.delta T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := by simpa only [E.bTL i] using hn
  exact ⟨hper, yKh E _ hper⟩
end PoincareMT.ahq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahq
theorem p64 {M : Type u} [Qc M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [Qi M] [Ql M]
    [SecondCountableTopology M] {g : RiemannianMetric 3 M}
    {D : aO g} {t : ℝ} (ht : aUJ D t) (x : M) :
    -6 ≤ D.aF x := by
  have hd : 0 < 1 + 4 * t := by linarith [ht.1]
  apply le_trans _ (ht.2.1 x (mem_univ x))
  apply (le_div_iff₀ hd).mpr
  nlinarith [ht.1]
end PoincareMT.ahq
end
section
open Set
universe u
namespace PoincareMT.gLi
theorem yJn
    (F : kW.{u}) (C : cBK F)
    (V : cbQ F C) (K : Set ℝ) (hK : Qs K) :
    (F.lG ∩ K).Finite := by
  obtain ⟨B, hB⟩ := hK.bddAbove
  apply (yJ7 F C V (max 0 B) (le_max_left _ _)).subset
  intro T hT
  exact ⟨hT.1, F.ao7 (F.aiI hT.1),
    (hB hT.2).trans (le_max_right _ _)⟩
end PoincareMT.gLi
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem nPs
    (D : aO g) (x : M) {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ u v : Qb (𝓡 n) x, -K ≤ D.oH x u v)
    (u v : Qb (𝓡 n) x) :
    -K * g.inner x u u * g.inner x v v ≤
      g.inner x (D.curvature x u v v) u := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have acN : 0 ≤ g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 := by
    have h := real_inner_mul_inner_self_le u v
    change g.inner x u v * g.inner x u v ≤ g.inner x u u * g.inner x v v at h
    nlinarith
  change _ ≤ D.jW x u v u v
  rw [D.g7z]
  have h := mul_le_mul_of_nonneg_right (hsec u v) acN
  nlinarith [mul_nonneg hK (sq_nonneg (g.inner x u v))]
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem d2Q (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) f x) (c : ℝ) :
    D.gradient (fun y => c + f y) x = D.gradient f x := by
  apply (g.akx x).injective
  ext v
  simp only [D.aha, mvfderiv_fun_add mdifferentiableAt_const hf,
    mvfderiv_const, zero_add]
theorem eob (D : aO g) {f : M → ℝ} {x : M}
    (hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (c : ℝ) :
    D.laplacian (fun y => c + f y) x = D.laplacian f x := by
  have iJ := (contMDiffAt_iff_contMDiffAt_nhds (by simp : (1 : ℕ∞ω) ≠ ∞)).mp
    (hf.of_le (by norm_cast : (1 : ℕ∞ω) ≤ ∞))
  have hd : ∀ᶠ y in 𝓝 x,
      mvfderiv (𝓡 n) (fun z => c + f z) y = mvfderiv (𝓡 n) f y := by
    filter_upwards [iJ] with y hy
    rw [mvfderiv_fun_add mdifferentiableAt_const (hy.mdifferentiableAt (by simp)),
      mvfderiv_const, zero_add]
  unfold laplacian k8 axg
  apply Finset.sum_congr rfl
  intro i _
  have heq : (fun y => mvfderiv (𝓡 n) (fun z => c + f z) y
      (FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x i) y)) =ᶠ[𝓝 x]
      (fun y => mvfderiv (𝓡 n) f y
        (FiberBundle.extend (Qa ℝ (Fin n)) (g.orthonormalBasis x i) y)) := by
    filter_upwards [hd] with y hy
    rw [hy]
  rw [Poincare.aMc heq, hd.self_of_nhds]
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
theorem oad {a r s k : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hrs : r / 2 ≤ s) :
    a / s + a * k ≤ 2 * a / r + a * k := by
  have hs : 0 < s := (half_pos hr).trans_le hrs
  have h : a / s ≤ a / (r / 2) := div_le_div_of_nonneg_left ha (half_pos hr) hrs
  have heq : a / (r / 2) = 2 * a / r := by ring
  rw [heq] at h
  linarith
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qc M] [T3Space M] [Qx M]
  [Qd (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem tqP
    (g : RiemannianMetric (m + 1) M) (D : aO g) (p q x : M)
    {e : Qa ℝ (Fin (m + 1)) → M} {R k : ℝ}
    (hbound : ∀ w ∈ Metric.ball 0 R, g.edist q (e w) ≤ ENNReal.ofReal ‖w‖)
    (B : Qf (Qa ℝ (Fin (m + 1))) M)
    (hsource : B.source ⊆ Metric.ball 0 R) (heB : EqOn e B B.source)
    (hB : Qh (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B B.source)
    (hBi : Qh (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ B.symm B.target)
    (hzero : ∀ y ∈ B.target, B.symm y ≠ 0)
    {v : Qa ℝ (Fin (m + 1))} (hv : v ∈ B.source) (hx : e v = x)
    (hsplit : (g.edist p q).toReal + ‖v‖ = (g.edist p x).toReal)
    (kF : (g.edist p x).toReal / 2 ≤ ‖v‖)
    (afr : ∀ w : Qa ℝ (Fin (m + 1)),
      g.inner (e v) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v v)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v w) = inner ℝ v w)
    (ab7 : D.laplacian (fun y => ‖B.symm y‖) x ≤ (m : ℝ) / ‖v‖ + (m : ℝ) * k) :
    ∃ (U : Set M) (rho : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qh (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ rho U ∧
      rho x = (g.edist p x).toReal ∧
      (∀ y ∈ U, (g.edist p y).toReal ≤ rho y) ∧
      g.inner x (D.gradient rho x) (D.gradient rho x) = 1 ∧
      D.laplacian rho x ≤ 2 * (m : ℝ) / (g.edist p x).toReal + (m : ℝ) * k := by
  subst x
  have hxB : B v = e v := (heB hv).symm
  have hxmem : e v ∈ B.target := hxB ▸ B.map_source hv
  have hrad : Qh (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => ‖B.symm y‖) B.target :=
    fun y hy => (g74 B hBi hy (hzero y hy)).contMDiffWithinAt
  have eHR := hrad.contMDiffAt (B.open_target.mem_nhds hxmem)
  have hv0 : v ≠ 0 := by
    simpa only [B.left_inv hv] using hzero (B v) (B.map_source hv)
  have hr : 0 < (g.edist p (e v)).toReal := by
    rw [← hsplit]
    exact add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (norm_pos_iff.mpr hv0)
  refine ⟨B.target, (fun y => (g.edist p q).toReal + ‖B.symm y‖),
    B.open_target, hxmem, contMDiffOn_const.add hrad,
    g.tqQ B heB hv rfl hsplit, ?_, ?_, ?_⟩
  · intro y hy
    exact g.kUa p q hbound B hsource heB rfl hy
  · rw [D.d2Q (eHR.mdifferentiableAt (by simp))]
    exact g.jgk D B heB hB hBi hv hv0 afr
  · rw [D.eob eHR]
    exact ab7.trans (oad (Nat.cast_nonneg m) hr kF)
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
theorem nYn
    {n : ℕ} {M : Type*} [Qc M]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (p : M)
    {K : Set (Qa ℝ (Fin n))} (hK : Qs K)
    (hKU : K ⊆ (extChartAt (𝓡 n) p).target)
    {a b : ℝ} (hab : a < b)
    {q w : ℝ → Qa ℝ (Fin n)}
    (hqK : ∀ t ∈ Ioo a b, q t ∈ K)
    (hq : ∀ t ∈ Ioo a b, Qm q (w t) t)
    (hw : ∀ t ∈ Ioo a b, Qm w
      (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
        (q t) (w t) (w t)) t) :
    ∃ δ > 0, ∃ q' w' : ℝ → Qa ℝ (Fin n),
      EqOn q' q (Ioo a b) ∧ EqOn w' w (Ioo a b) ∧ q' b ∈ K ∧
      ∀ t ∈ Ioo a (b + δ),
        q' t ∈ (extChartAt (𝓡 n) p).target ∧ Qm q' (w' t) t ∧
        Qm w'
          (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
            (q' t) (w' t) (w' t)) t := by
  let E := Qa ℝ (Fin n)
  let U := (extChartAt (𝓡 n) p).target
  let B := g.c7 (extChartAt (𝓡 n) p).symm
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) p
  have hB : Qu ℝ ∞ B U := g.apf p
  have zQ : ∀ t ∈ Ioo a b, Qm (fun s => B (q s) (w s) (w s)) 0 t := by
    intro t ht
    have htU := hKU (hqK t ht)
    exact gn1
      ((hB _ htU).contDiffAt (hU.mem_nhds htU) |>.differentiableAt (by simp))
      (g.aDh p htU) (fun u v => g.symm _ _ _)
      (hq t ht) (hw t ht)
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr hab
  let R := B (q t₀) (w t₀) (w t₀)
  let S : Set (E × E) := {z | z.1 ∈ K ∧ B z.1 z.2 z.2 ≤ R}
  have hS : Qs S := g.sXz p hK hKU R
  have hSU : S ⊆ U ×ˢ univ := fun z hz => ⟨hKU hz.1, mem_univ _⟩
  have hmem : ∀ t ∈ Ioo a b, (q t, w t) ∈ S := by
    intro t ht
    refine ⟨hqK t ht, le_of_eq ?_⟩
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
      (fun s hs => (zQ s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (zQ s hs).deriv) ht ht₀
  have aaL : Qu ℝ ∞ (aMY B) (U ×ˢ univ) := by
    intro z hz
    exact (eog
      ((hB z.1 hz.1).contDiffAt (hU.mem_nhds hz.1))
      (g.aDh p hz.1)).contDiffWithinAt
  obtain ⟨δ, hδ, η, heq, hηb, hηU, hη⟩ :=
    Poincare.ODE.sXA (hU.prod isOpen_univ)
      hS hSU aaL hab hmem (fun t ht => (hq t ht).prodMk (hw t ht))
  exact ⟨δ, hδ, fun t => (η t).1, fun t => (η t).2,
    fun t ht => congrArg Prod.fst (heq ht), fun t ht => congrArg Prod.snd (heq ht),
    hηb.1, fun t ht => ⟨(hηU t ht).1, (hη t ht).fst, (hη t ht).snd⟩⟩
end PoincareMT.RiemannianMetric
end
section
set_option autoImplicit true
noncomputable section
namespace PoincareMT.abq
open Set Metric
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qn E] [Qv ℝ E]
def b9k (c : ℝ) : E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.fst ℝ E E).prod (c • ContinuousLinearMap.snd ℝ E E)
@[simp] theorem jjv (c : ℝ) (z : E × E) :
    (b9k c z).1 = z.1 := rfl
@[simp] theorem sYc (c : ℝ) (z : E × E) :
    (b9k c z).2 = c • z.2 := rfl
theorem sYd
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (x u v : E) (c d : ℝ) :
    ajp B x (c • u) (d • v) =
      (c * d) • ajp B x u v := by
  unfold ajp
  have hK : asL (fderiv ℝ B x) (c • u) (d • v) =
      (c * d) • asL (fderiv ℝ B x) u v := by
    ext w
    simp [asL]
    ring
  rw [hK, map_smul]
theorem sYe
    (B : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) (c : ℝ) :
    aMY B (b9k c z) =
      c • b9k c (aMY B z) := by
  ext <;> simp [aMY, sYd, smul_smul]
theorem goa
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {γ : ℝ → E × E} {c t : ℝ}
    (hγ : Qm γ (aMY B (γ (c * t))) (c * t)) :
    Qm (fun s => b9k c (γ (c * s)))
      (aMY B (b9k c (γ (c * t)))) t := by
  have htime := hγ.scomp t ((hasDerivAt_id t).const_mul c)
  have jg := (b9k (E := E) c).hasFDerivAt.comp_hasDerivAt t htime
  simpa only [Function.comp_def, map_smul, mul_one,
    sYe] using jg
theorem sXZ
    {c R : ℝ} (hc : |c| ≤ 1) {x : E} {z : E × E}
    (hz : z ∈ ball (x, 0) R) : b9k c z ∈ ball (x, 0) R := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz ⊢
  refine ⟨hz.1, ?_⟩
  change ‖c • z.2‖ < R
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (by simpa using hz.2)
end PoincareMT.abq
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem og.aQV
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) (p : M)
    (hp : γ t ∈ (extChartAt (𝓡 n) p).source) :
    let q := fun u => extChartAt (𝓡 n) p (γ u)
    Qm q (deriv q t) t ∧
      Qm (deriv q)
        (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
          (q t) (deriv q t) (deriv q t)) t := by
  obtain ⟨U, hU, htU, ow⟩ := hγ.eJj ht
  have hmap := (hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source p).mem_nhds hp)
  obtain ⟨V, asj, hV, htV⟩ := mem_nhds_iff.mp hmap
  exact (show g.og γ (U ∩ V) from fun u hu => ow u hu.1)
    |>.c73 (hU.inter hV) p (fun u hu => asj hu.2) t ⟨htU, htV⟩
private theorem nYB (p r : M)
    {x : Qa ℝ (Fin n)}
    (hx : x ∈ (extChartAt (𝓡 n) p).target)
    (hr : (extChartAt (𝓡 n) p).symm x ∈ (extChartAt (𝓡 n) r).source) :
    Qo ℝ ∞
      (fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)) x := by
  apply contMDiffAt_iff_contDiffAt.mp
  exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hr)).comp x
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds hx))
theorem og.sYm
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) {t : ℝ} (ht : t ∈ s) (p r : M)
    (hp : γ t ∈ (extChartAt (𝓡 n) p).source)
    (hr : γ t ∈ (extChartAt (𝓡 n) r).source) :
    deriv (fun u => extChartAt (𝓡 n) r (γ u)) t =
      fderiv ℝ (fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y))
        (extChartAt (𝓡 n) p (γ t))
        (deriv (fun u => extChartAt (𝓡 n) p (γ u)) t) := by
  let f := fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)
  have hf : Qo ℝ ∞ f (extChartAt (𝓡 n) p (γ t)) :=
    nYB p r ((extChartAt (𝓡 n) p).map_source hp)
      (by simpa only [(extChartAt (𝓡 n) p).left_inv hp] using hr)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (hγ.aQV ht p hp).1
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hγ.contMDiffAt ht).continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source p).mem_nhds hp)] with u hu
  simp only [f, (extChartAt (𝓡 n) p).left_inv hu, Function.comp_apply]
theorem sYn
    (g : RiemannianMetric n M) (p : M)
    {Φ : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    {J : Set ℝ} (hJ : IsOpen J)
    (hΦ : ∀ t ∈ J,
      (Φ t).1 ∈ (extChartAt (𝓡 n) p).target ∧
      Qm Φ
        (aMY (g.c7 (extChartAt (𝓡 n) p).symm)
          (Φ t)) t) (a : ℝ) :
    g.og
      (fun t => (extChartAt (𝓡 n) p).symm (Φ (t - a)).1)
      ((fun t : ℝ => t - a) ⁻¹' J) := by
  intro t ht
  refine ⟨p, fun u => (Φ (u - a)).1, fun u => (Φ (u - a)).2, ?_⟩
  have htime : Qq (fun u : ℝ => u - a) := continuous_id.sub continuous_const
  filter_upwards [(hJ.preimage htime).mem_nhds ht] with u hu
  refine ⟨rfl, (hΦ (u - a) hu).1, ?_, ?_⟩
  · simpa [Function.comp_def, aMY] using
      (((hΦ (u - a) hu).2.hasFDerivAt.fst).hasDerivAt.scomp u
        ((hasDerivAt_id u).sub_const a))
  · simpa [Function.comp_def, aMY] using
      (((hΦ (u - a) hu).2.hasFDerivAt.snd).hasDerivAt.scomp u
        ((hasDerivAt_id u).sub_const a))
theorem nYC
    (g : RiemannianMetric n M) (p : M)
    {Φ : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    {J : Set ℝ} (hJ : IsOpen J)
    (hΦ : ∀ t ∈ J,
      (Φ t).1 ∈ (extChartAt (𝓡 n) p).target ∧
      Qm Φ
        (aMY (g.c7 (extChartAt (𝓡 n) p).symm)
          (Φ t)) t) {a t : ℝ} (ht : t - a ∈ J) :
    Qm
      (fun u => extChartAt (𝓡 n) p ((extChartAt (𝓡 n) p).symm (Φ (u - a)).1))
      (Φ (t - a)).2 t := by
  have hd : Qm (fun u => (Φ (u - a)).1) (Φ (t - a)).2 t := by
    simpa [Function.comp_def, aMY] using
      (((hΦ (t - a) ht).2.hasFDerivAt.fst).hasDerivAt.scomp t
        ((hasDerivAt_id t).sub_const a))
  apply hd.congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.sub continuousAt_const).preimage_mem_nhds
    (hJ.mem_nhds ht)] with u hu
  exact (extChartAt (𝓡 n) p).right_inv (hΦ (u - a) hu).1
variable {P : Type*} [Qn P] [Qv ℝ P]
theorem kOt
    {g : RiemannianMetric n M} {Γ : P → ℝ → M} {s : Set ℝ} {v : P} {t : ℝ}
    (ow : ∀ᶠ z in 𝓝 v, g.og (Γ z) s) (ht : t ∈ s)
    (hpnt : Qj (𝓘(ℝ, P)) (𝓡 n) ∞ (fun z => Γ z t) v)
    (p r : M) (hp : Γ v t ∈ (extChartAt (𝓡 n) p).source)
    (hr : Γ v t ∈ (extChartAt (𝓡 n) r).source)
    (abx : Qo ℝ ∞
      (fun z => deriv (fun u => extChartAt (𝓡 n) p (Γ z u)) t) v) :
    Qo ℝ ∞
      (fun z => deriv (fun u => extChartAt (𝓡 n) r (Γ z u)) t) v := by
  let f := fun y => extChartAt (𝓡 n) r ((extChartAt (𝓡 n) p).symm y)
  have hf : Qo ℝ ∞ f (extChartAt (𝓡 n) p (Γ v t)) :=
    nYB p r ((extChartAt (𝓡 n) p).map_source hp)
      (by simpa only [(extChartAt (𝓡 n) p).left_inv hp] using hr)
  have hq : Qo ℝ ∞ (fun z => extChartAt (𝓡 n) p (Γ z t)) v := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)).comp v hpnt
  have jjA := (hf.fderiv_right (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).comp v hq
  have hsmooth := jjA.clm_apply abx
  apply hsmooth.congr_of_eventuallyEq
  filter_upwards [ow,
    hpnt.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds hp),
    hpnt.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source r).mem_nhds hr)]
    with z hz hzp hzr
  exact hz.sYm ht p r hzp hzr
theorem og.jjB [T2Space M]
    {g : RiemannianMetric n M} {γ : ℝ → M} {s : Set ℝ}
    (hγ : g.og γ s) (hs : Convex ℝ s) (p : M)
    {δ : ℝ} (hδ : 0 < δ)
    {Φ : ℝ → Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hΦ : ∀ t ∈ Ioo (-δ) δ,
      (Φ t).1 ∈ (extChartAt (𝓡 n) p).target ∧
      Qm Φ
        (aMY (g.c7 (extChartAt (𝓡 n) p).symm)
          (Φ t)) t)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hp : γ a ∈ (extChartAt (𝓡 n) p).source)
    (oC : Φ 0 = (extChartAt (𝓡 n) p (γ a),
      deriv (fun t => extChartAt (𝓡 n) p (γ t)) a))
    (hab : b - a ∈ Ioo (-δ) δ) :
    γ =ᶠ[𝓝 b] (fun t => (extChartAt (𝓡 n) p).symm (Φ (t - a)).1) := by
  let J : Set ℝ := s ∩ Ioo (a - δ) (a + δ)
  have hJ : IsPreconnected J := (hs.inter (convex_Ioo _ _)).isPreconnected
  have haJ : a ∈ J := ⟨ha, by constructor <;> linarith⟩
  have hbJ : b ∈ J := ⟨hb, by constructor <;> linarith [hab.1, hab.2]⟩
  have hsub : J ⊆ (fun t : ℝ => t - a) ⁻¹' Ioo (-δ) δ := by
    intro t ht
    constructor <;> linarith [ht.2.1, ht.2.2]
  have hη := g.sYn p isOpen_Ioo hΦ a
  have hηJ : g.og
      (fun t => (extChartAt (𝓡 n) p).symm (Φ (t - a)).1) J :=
    fun t ht => hη t (hsub ht)
  have hγJ : g.og γ J := fun t ht => hγ t ht.1
  apply hγJ.b4f hηJ hJ haJ p hp _ _ b hbJ
  · simp only [sub_self, oC, (extChartAt (𝓡 n) p).left_inv hp]
  · have hd := g.nYC p isOpen_Ioo hΦ
      (a := a) (t := a) (by simpa using (show (0 : ℝ) ∈ Ioo (-δ) δ by
        constructor <;> linarith))
    simpa only [sub_self, oC] using hd.deriv.symm
def eJk (Γ : P → ℝ → M) (v : P) (t : ℝ) : Prop :=
  Qj (𝓘(ℝ, P)) (𝓡 n) ∞ (fun z => Γ z t) v ∧
    Qo ℝ ∞
      (fun z => deriv (fun u => extChartAt (𝓡 n) (Γ v t) (Γ z u)) t) v
theorem sYp [T2Space M]
    {g : RiemannianMetric n M} {Γ : P → ℝ → M} {s : Set ℝ} {v : P}
    (ow : ∀ᶠ z in 𝓝 v, g.og (Γ z) s) (hs : Convex ℝ s)
    (p : M) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hp : Γ v a ∈ (extChartAt (𝓡 n) p).source)
    {V : Set (Qa ℝ (Fin n) × Qa ℝ (Fin n))}
    {δ : ℝ} {Φ : (Qa ℝ (Fin n) × Qa ℝ (Fin n)) × ℝ →
      Qa ℝ (Fin n) × Qa ℝ (Fin n)}
    (hV : IsOpen V) (hδ : 0 < δ)
    (zW : (extChartAt (𝓡 n) p (Γ v a),
      deriv (fun t => extChartAt (𝓡 n) p (Γ v t)) a) ∈ V)
    (hsmooth : Qu ℝ ∞ Φ (V ×ˢ Ioo (-δ) δ))
    (oC : ∀ z ∈ V, Φ (z, 0) = z)
    (an1 : ∀ z ∈ V, ∀ t ∈ Ioo (-δ) δ,
      (Φ (z, t)).1 ∈ (extChartAt (𝓡 n) p).target ∧
      Qm (fun u => Φ (z, u))
        (aMY (g.c7 (extChartAt (𝓡 n) p).symm)
          (Φ (z, t))) t)
    (hab : b - a ∈ Ioo (-δ) δ)
    (faZ : eJk (n := n) Γ v a) :
    eJk (n := n) Γ v b := by
  let fa1 := fun z => (extChartAt (𝓡 n) p (Γ z a),
    deriv (fun t => extChartAt (𝓡 n) p (Γ z t)) a)
  have hq : Qo ℝ ∞ (fun z => extChartAt (𝓡 n) p (Γ z a)) v := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact (contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hp)).comp
      v faZ.1
  have hw := kOt ow ha faZ.1 (Γ v a) p
    (mem_extChartAt_source _) hp faZ.2
  have bn0 : Qo ℝ ∞ fa1 v := hq.prodMk hw
  have nYD : ∀ᶠ z in 𝓝 v, fa1 z ∈ V :=
    bn0.continuousAt.preimage_mem_nhds (hV.mem_nhds zW)
  have hsource : ∀ᶠ z in 𝓝 v, Γ z a ∈ (extChartAt (𝓡 n) p).source :=
    faZ.1.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hp)
  have heq : ∀ᶠ z in 𝓝 v,
      Γ z =ᶠ[𝓝 b] (fun t => (extChartAt (𝓡 n) p).symm (Φ (fa1 z, t - a)).1) := by
    filter_upwards [ow, nYD, hsource] with z hz hzV hzp
    exact hz.jjB hs p hδ (an1 (fa1 z) hzV) ha hb hzp
      (oC (fa1 z) hzV) hab
  have ao4 : Qo ℝ ∞ (fun z => Φ (fa1 z, b - a)) v :=
    (hsmooth.contDiffAt ((hV.prod isOpen_Ioo).mem_nhds ⟨zW, hab⟩)).comp v
      (bn0.prodMk contDiffAt_const)
  have nYE := (an1 (fa1 v) zW (b - a) hab).1
  have hpnt : Qj (𝓘(ℝ, P)) (𝓡 n) ∞ (fun z => Γ z b) v := by
    have hcomp := ((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds nYE)).comp v
      (contMDiffAt_iff_contDiffAt.mpr ao4.fst)
    apply hcomp.congr_of_eventuallyEq
    exact heq.mono fun z hz => hz.self_of_nhds
  have aev : Qo ℝ ∞
      (fun z => deriv (fun t => extChartAt (𝓡 n) p (Γ z t)) b) v := by
    apply ao4.snd.congr_of_eventuallyEq
    filter_upwards [heq, nYD] with z hz hzV
    have hd := g.nYC p isOpen_Ioo
      (an1 (fa1 z) hzV) hab
    exact ((hz.fun_comp (extChartAt (𝓡 n) p)).deriv_eq).trans hd.deriv
  have hpb : Γ v b ∈ (extChartAt (𝓡 n) p).source := by
    rw [heq.self_of_nhds.self_of_nhds]
    exact (extChartAt (𝓡 n) p).map_target nYE
  exact ⟨hpnt, kOt ow hb hpnt p (Γ v b)
    hpb (mem_extChartAt_source _) aev⟩
theorem nYF [T2Space M]
    {g : RiemannianMetric n M} {Γ : P → ℝ → M} {s : Set ℝ} {v : P}
    (ow : ∀ᶠ z in 𝓝 v, g.og (Γ z) s) (hs : Convex ℝ s)
    {t : ℝ} (ht : t ∈ s) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ a ∈ U ∩ s, ∀ b ∈ U ∩ s,
        eJk (n := n) Γ v a →
          eJk (n := n) Γ v b := by
  let p := Γ v t
  let q := fun u => extChartAt (𝓡 n) p (Γ v u)
  have hp : Γ v t ∈ (extChartAt (𝓡 n) p).source := mem_extChartAt_source p
  have hbase := ow.self_of_nhds
  have hderiv := hbase.aQV ht p hp
  obtain ⟨V, δ, Φ, hV, zW, -, hδ, hsmooth, oC, an1⟩ :=
    g.gn7 p (deriv q t)
  have hg5 : ∀ᶠ a in 𝓝 t, (q a, deriv q a) ∈ V :=
    (hderiv.1.continuousAt.prodMk hderiv.2.continuousAt).preimage_mem_nhds
      (hV.mem_nhds zW)
  have hsource : ∀ᶠ a in 𝓝 t, Γ v a ∈ (extChartAt (𝓡 n) p).source :=
    (hbase.contMDiffAt ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds hp)
  have htime : Ioo (t - δ / 3) (t + δ / 3) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨U, hUsub, hU, htU⟩ := mem_nhds_iff.mp
    (hg5.and (hsource.and htime))
  refine ⟨U, hU, htU, ?_⟩
  intro a ha b hb hsa
  have hab : b - a ∈ Ioo (-δ) δ := by
    have ha' := (hUsub ha.1).2.2
    have hb' := (hUsub hb.1).2.2
    constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]
  exact sYp ow hs p ha.2 hb.2 (hUsub ha.1).2.1 hV hδ
    (hUsub ha.1).1 hsmooth oC
    (fun z hz u hu => ⟨(an1 z hz u hu).1, (an1 z hz u hu).2.1⟩) hab hsa
theorem eJk.propagate [T2Space M]
    {g : RiemannianMetric n M} {Γ : P → ℝ → M} {s : Set ℝ} {v : P}
    (ow : ∀ᶠ z in 𝓝 v, g.og (Γ z) s) (hs : Convex ℝ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (oC : eJk (n := n) Γ v a) :
    eJk (n := n) Γ v b := by
  let S : Set s := {t | eJk (n := n) Γ v t}
  let : Qx s := isPreconnected_iff_preconnectedSpace.mp hs.isPreconnected
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU, htU, hstep⟩ := nYF ow hs t.property
    apply Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds htU)
    intro u hu
    exact hstep t ⟨htU, t.property⟩ u ⟨hu, u.property⟩ ht
  have sYq : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U, hU, htU, hstep⟩ := nYF ow hs t.property
    apply Filter.mem_of_superset
      ((hU.preimage continuous_subtype_val).mem_nhds htU)
    intro u hu hus
    exact ht (hstep u ⟨hu, u.property⟩ t ⟨htU, t.property⟩ hus)
  have hall : S = univ :=
    (show IsClopen S from ⟨isOpen_compl_iff.mp sYq, hopen⟩).eq_univ
      ⟨⟨a, ha⟩, oC⟩
  have hbS : (⟨b, hb⟩ : s) ∈ S := hall ▸ mem_univ _
  exact hbS
theorem gnS [T2Space M]
    {g : RiemannianMetric n M} {Γ : P → ℝ → M} {s : Set ℝ} {v : P}
    (ow : ∀ᶠ z in 𝓝 v, g.og (Γ z) s) (hs : Convex ℝ s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hpnt : Qj (𝓘(ℝ, P)) (𝓡 n) ∞ (fun z => Γ z a) v)
    (abx : Qo ℝ ∞
      (fun z => deriv (fun t => extChartAt (𝓡 n) (Γ v a) (Γ z t)) a) v) :
    Qj (𝓘(ℝ, P)) (𝓡 n) ∞ (fun z => Γ z b) v :=
  (eJk.propagate ow hs ha hb ⟨hpnt, abx⟩).1
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Manifold ContDiff Bundle BigOperators Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def b9p (D : aO g) {k : ℕ}
    (T : r6 n M (k + 1)) : r6 n M k :=
  g.ak7 (D.j7 T)
private def jks : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![1, 0, 2] (by decide)
def d4f (D : aO g)
    (T : r6 n M 2) : r6 n M 3 :=
  fun x v => D.j7 T x v -
    D.j7 T x (v ∘ jks)
def c8g (D : aO g)
    (T : r6 n M 2) : r6 n M 2 :=
  fun x v => -(∑ k, (
    T x ![D.curvature x (g.orthonormalBasis x k) (v 0)
      (g.orthonormalBasis x k), v 1] +
    T x ![g.orthonormalBasis x k,
      D.curvature x (g.orthonormalBasis x k) (v 0) (v 1)]))
def eou (D : aO g)
    (T : r6 n M 2) : r6 n M 3 :=
  fun x v => g.inner x (v 0) (v 1) * D.b9p T x ![v 2] +
    D.d4f T x v
def b9o (D : aO g) (f : M → ℝ) :
    r6 n M 3 :=
  fun x v => g.inner x (v 0) (v 1) * D.e4 x (D.gradient f x) (v 2) -
    mvfderiv (𝓡 n) f x (D.curvature x (v 0) (v 1) (v 2))
private lemma s3S (D : aO g)
    {T : r6 n M 2} (hT : vX T) :
    vX (D.d4f T) := by
  have hS := D.a3P hT
  exact hS.sub (hS.perm jks)
private lemma s3T
    (D : aO g) {T : r6 n M 2}
    (hT : vX T) (x : M)
    (d a b c : Qb (𝓡 n) x) :
    D.j7 (D.d4f T) x ![d, a, b, c] =
      D.j7 (D.j7 T) x ![d, a, b, c] -
        D.j7 (D.j7 T) x ![d, b, a, c] := by
  have hS := D.a3P hT
  unfold d4f
  rw [D.cYN hS (hS.perm jks)]
  dsimp only
  rw [D.bpY]
  congr 2
  ext i
  fin_cases i <;> rfl
theorem s3U (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (a b : Qb (𝓡 n) x) :
    D.agS T x ![a, b] =
      D.j7 (D.b9p T) x ![a, b] +
        D.b9p (D.d4f T) x ![a, b] +
        D.c8g T x ![a, b] := by
  have hS := D.a3P hT
  have htrace := D.cq1 hS x a ![b]
  change D.j7 (D.b9p T) x ![a, b] =
    ∑ i, D.j7 (D.j7 T) x
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i, b] at htrace
  rw [htrace]
  change (∑ i, D.j7 (D.j7 T) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, a, b]) =
    (∑ i, D.j7 (D.j7 T) x
      ![a, g.orthonormalBasis x i, g.orthonormalBasis x i, b]) +
    (∑ i, D.j7 (D.d4f T) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, a, b]) -
    (∑ i, (T x ![D.curvature x (g.orthonormalBasis x i) a
      (g.orthonormalBasis x i), b] +
      T x ![g.orthonormalBasis x i, D.curvature x (g.orthonormalBasis x i) a b]))
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [D.s3T hT]
  have hc := D.kPF hT x
    (g.orthonormalBasis x i) a (g.orthonormalBasis x i) b
  linarith
private lemma bES :
    vX (fun x (v : Fin 2 → Qb (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) := by
  constructor
  · intro x
    let A : MultilinearMap ℝ (fun _ : Fin 2 => Qb (𝓡 n) x) ℝ :=
      { toFun := fun v => g.inner x (v 0) (v 1)
        map_update_add' := by
          intro _ v i a b
          fin_cases i <;> simp [map_add]
        map_update_smul' := by
          intro _ v i c a
          fin_cases i <;> simp }
    exact ⟨A, fun _ => rfl⟩
  · intro U hU X hX
    have hi := (g.contMDiff.contMDiffOn.clm_bundle_apply (hX 0)).clm_bundle_apply (hX 1)
    intro x hx
    have hs := (Bundle.contMDiffAt_totalSpace.mp
      ((hi x hx).contMDiffAt (hU.mem_nhds hx))).2
    exact hs.contMDiffWithinAt
private lemma n1s
    (β : r6 n M 1) :
    tensorProduct (fun x (v : Fin 2 → Qb (𝓡 n) x) =>
      g.inner x (v 0) (v 1)) β =
      (fun x v => g.inner x (v 0) (v 1) * β x ![v 2]) := by
  funext x v
  unfold tensorProduct
  congr 1
  congr 1
  ext i
  fin_cases i
  rfl
private lemma s3V (D : aO g)
    {β : r6 n M 1} (hβ : vX β)
    (x : M) (a b : Qb (𝓡 n) x) :
    D.b9p (fun y v => g.inner y (v 0) (v 1) * β y ![v 2]) x ![a, b] =
      D.j7 β x ![a, b] := by
  have hprod (u c d z : Qb (𝓡 n) x) :
      D.j7
          (fun y v => g.inner y (v 0) (v 1) * β y ![v 2]) x ![u, c, d, z] =
        g.inner x c d * D.j7 β x ![u, z] := by
    rw [← n1s β]
    have hp := D.cO7
      (bES (g := g)) hβ x u ![c, d, z]
    have hc : (fun i : Fin 2 => ![c, d, z] (Fin.castAdd 1 i)) = ![c, d] := by
      ext i
      fin_cases i <;> rfl
    have hz : (fun i : Fin 1 => ![c, d, z] (Fin.natAdd 2 i)) = ![z] := by
      ext i
      fin_cases i
      rfl
    rw [hc, hz] at hp
    simpa only [Matrix.Fin.cons_vecCons, D.hk9,
      zero_mul, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one] using hp
  change (∑ i, D.j7
      (fun y v => g.inner y (v 0) (v 1) * β y ![v 2]) x
      ![g.orthonormalBasis x i, g.orthonormalBasis x i, a, b]) = _
  simp_rw [hprod]
  have hlin := (D.a3P hβ).dkJ g x ![a, b] 0 a
  have hup (z : Qb (𝓡 n) x) : Function.update ![a, b] 0 z = ![z, b] := by
    ext i
    fin_cases i <;> simp
  simp only [hup] at hlin
  simpa only [g.symm x a] using hlin.symm
theorem n1k (D : aO g)
    {T : r6 n M 2} (hT : vX T)
    (x : M) (a b : Qb (𝓡 n) x) :
    D.agS T x ![a, b] =
      D.b9p (D.eou T) x ![a, b] +
        D.c8g T x ![a, b] := by
  have hβ : vX (D.b9p T) :=
    (D.a3P hT).ak7
  have hprod : vX (k := 3)
      (fun y v => g.inner y (v 0) (v 1) * D.b9p T y ![v 2]) := by
    rw [← n1s]
    exact bHX bES hβ
  have hsplit : D.b9p (D.eou T) x ![a, b] =
      D.b9p
        (fun y v => g.inner y (v 0) (v 1) * D.b9p T y ![v 2]) x ![a, b] +
        D.b9p (D.d4f T) x ![a, b] := by
    unfold b9p eou
    rw [D.crw hprod (D.s3S hT)]
    simp only [RiemannianMetric.ak7, Finset.sum_add_distrib]
    rfl
  rw [hsplit, D.s3V hβ]
  exact D.s3U hT x a b
private lemma s3W
    (D : aO g) {k : ℕ} {S T : r6 n M k}
    {x : M} (h : ∀ᶠ y in 𝓝 x, ∀ v, S y v = T y v)
    (v : Fin (k + 1) → Qb (𝓡 n) x) :
    D.j7 S x v = D.j7 T x v := by
  have hx := h.self_of_nhds
  have he : (fun y => S y (fun i =>
      FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) =ᶠ[𝓝 x]
      (fun y => T y (fun i =>
        FiberBundle.extend (Qa ℝ (Fin n)) (v i.succ) y)) :=
    h.mono fun y hy => hy _
  simp only [j7, Poincare.aMc he, hx]
theorem s3X (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (ai3 : D.laplacian f =ᶠ[𝓝 x] fun _ => 0) :
    ∀ᶠ y in 𝓝 x, ∀ v,
      D.eou (fun z w => D.k8 f z (w 0) (w 1)) y v =
        D.b9o f y v := by
  filter_upwards [ai3.eventuallyEq_nhds] with y hy
  intro v
  have hdiv := D.kPl hf y (v 2)
  rw [Poincare.aMc hy, mvfderiv_const, zero_apply,
    zero_add] at hdiv
  change D.b9p (fun z w => D.k8 f z (w 0) (w 1)) y ![v 2] =
    D.e4 y (D.gradient f y) (v 2) at hdiv
  have hc := D.gmd hf y (v 0) (v 1) (v 2)
  have hv : v = ![v 0, v 1, v 2] := by
    ext i
    fin_cases i <;> rfl
  have hperm : v ∘ jks = ![v 1, v 0, v 2] := by
    ext i
    fin_cases i <;> rfl
  unfold eou d4f b9o
  rw [hdiv, hperm]
  have hc' : D.j7 (fun z w => D.k8 f z (w 0) (w 1)) y v -
      D.j7 (fun z w => D.k8 f z (w 0) (w 1)) y
        ![v 1, v 0, v 2] =
      -mvfderiv (𝓡 n) f y (D.curvature y (v 0) (v 1) (v 2)) := by
    conv_lhs => lhs; rw [hv]
    exact hc
  rw [hc']
  ring
theorem s3L (D : aO g)
    {f : M → ℝ} (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) (ai3 : D.laplacian f =ᶠ[𝓝 x] fun _ => 0)
    (a b : Qb (𝓡 n) x) :
    D.agS (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b] =
      D.b9p (D.b9o f) x ![a, b] +
        D.c8g (fun y v => D.k8 f y (v 0) (v 1)) x ![a, b] := by
  rw [D.n1k (D.dMK hf)]
  congr 1
  unfold b9p RiemannianMetric.ak7
  apply Finset.sum_congr rfl
  intro i _
  exact D.s3W
    (D.s3X hf x ai3) _
end PoincareMT.aO
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
private theorem s19 (D : aO g)
    {V : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hV : Qw ℝ ∞ V) (hc : Qk V) :
    Integrable (fun x => LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.connection V x).toLinearMap) g.e6 := by
  have heq (x : Qa ℝ (Fin n)) :
      LinearMap.trace ℝ (Qa ℝ (Fin n)) (D.connection V x).toLinearMap =
        ∑ i, WithLp.ofLp (show EuclideanSpace ℝ (Fin n) from
          D.connection V x (EuclideanSpace.basisFun (Fin n) ℝ i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    rfl
  have hcont : Qq (fun x => LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.connection V x).toLinearMap) := by
    simp_rw [heq]
    apply continuous_finsetSum
    intro i _
    have hVs := contMDiff_vectorSpace_iff_contDiff.mpr hV
    have hi : ContDiff ℝ ∞ (fun x => (show EuclideanSpace ℝ (Fin n) from
        D.connection V x (EuclideanSpace.basisFun (Fin n) ℝ i))) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      apply contMDiffAt_vectorSpace_iff_contDiffAt.mp
      exact D.aPr
        (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const) (hVs x)
    exact (EuclideanSpace.proj i).continuous.comp hi.continuous
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hx'
  have hVs := contMDiff_vectorSpace_iff_contDiff.mpr hV
  exact hx (by simp [D.n0u
    ((hVs x).mdifferentiableAt (by simp)) hx'])
private theorem n0v (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ}
    {Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hf : Qw ℝ ∞ f) (hZ : Qw ℝ ∞ Z)
    (ai3 : ∀ x ∈ tsupport Z, D.laplacian f =ᶠ[𝓝 x] fun _ => 0)
    (x : Qa ℝ (Fin n)) :
    LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.connection (D.cO3 (D.gradient f) Z) x).toLinearMap =
      D.e4 x (D.gradient f x) (Z x) +
        ∑ i, g.inner x (D.connection (D.gradient f) x (g.orthonormalBasis x i))
          (D.connection Z x (g.orthonormalBasis x i)) := by
  have hfs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have oR : Qw ℝ ∞ (D.gradient f) :=
    contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)
  rw [D.s1J oR hZ, Finset.sum_add_distrib,
    D.s1Q hfs]
  have hz : g.inner x (D.gradient (D.laplacian f) x) (Z x) = 0 := by
    by_cases hx : x ∈ tsupport Z
    · rw [D.aha, Poincare.aMc (ai3 x hx),
        mvfderiv_const, zero_apply]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [hz, zero_add]
theorem n0k (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ}
    {Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hf : Qw ℝ ∞ f) (hZ : Qw ℝ ∞ Z) (hc : Qk Z)
    (ai3 : ∀ x ∈ tsupport Z, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) :
    Integrable (fun x => D.e4 x (D.gradient f x) (Z x)) g.e6 := by
  have hfs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have oR : Qw ℝ ∞ (D.gradient f) :=
    contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)
  have hF := D.kPj oR hZ
  have hFc := D.n0n (D.gradient f) hc
  have hpair := D.goz (D.bp1 hfs)
    (contMDiff_vectorSpace_iff_contDiff.mpr hZ) hc
  have htrace := s19 D hF hFc
  apply (htrace.sub hpair).congr
  exact Eventually.of_forall fun x => by
    change LinearMap.trace ℝ (Qa ℝ (Fin n))
      (D.connection (D.cO3 (D.gradient f) Z) x).toLinearMap -
      (∑ i, g.inner x (D.connection (D.gradient f) x (g.orthonormalBasis x i))
        (D.connection Z x (g.orthonormalBasis x i))) = _
    rw [n0v D hf hZ ai3]
    ring
theorem s2a (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ}
    {Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hf : Qw ℝ ∞ f) (hZ : Qw ℝ ∞ Z) (hc : Qk Z)
    (ai3 : ∀ x ∈ tsupport Z, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) :
    (∫ x, ∑ i, g.inner x (D.connection (D.gradient f) x (g.orthonormalBasis x i))
      (D.connection Z x (g.orthonormalBasis x i)) ∂g.e6) =
      -(∫ x, D.e4 x (D.gradient f x) (Z x) ∂g.e6) := by
  have hfs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have oR : Qw ℝ ∞ (D.gradient f) :=
    contMDiff_vectorSpace_iff_contDiff.mp (D.bp1 hfs)
  have hF := D.kPj oR hZ
  have hFc := D.n0n (D.gradient f) hc
  have hpair := D.goz (D.bp1 hfs)
    (contMDiff_vectorSpace_iff_contDiff.mpr hZ) hc
  have hzero := D.n0q (hF.of_le (by simp)) hFc
  simp_rw [n0v D hf hZ ai3] at hzero
  rw [integral_add (D.n0k hf hZ hc ai3) hpair] at hzero
  linarith
theorem s1H (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ}
    {X Z : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hf : Qw ℝ ∞ f) (hX : Qw ℝ ∞ X) (hZ : Qw ℝ ∞ Z)
    (hc : Qk Z)
    (ai3 : ∀ x ∈ tsupport Z, D.laplacian f =ᶠ[𝓝 x] fun _ => 0) :
    (∫ x, ∑ i, g.inner x
      (D.connection (fun y => (show EuclideanSpace ℝ (Fin n) from D.gradient f y) - X y)
        x (g.orthonormalBasis x i))
      (D.connection Z x (g.orthonormalBasis x i)) ∂g.e6) =
      -(∫ x, D.e4 x (D.gradient f x) (Z x) ∂g.e6) -
        ∫ x, ∑ i, g.inner x (D.connection X x (g.orthonormalBasis x i))
          (D.connection Z x (g.orthonormalBasis x i)) ∂g.e6 := by
  have hfs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_iff_contDiff.mpr hf
  have oR := D.bp1 hfs
  have hXf := contMDiff_vectorSpace_iff_contDiff.mpr hX
  have hZf := contMDiff_vectorSpace_iff_contDiff.mpr hZ
  have hsub : Qw ℝ ∞ (fun y =>
      (show EuclideanSpace ℝ (Fin n) from D.gradient f y) - X y) :=
    (contMDiff_vectorSpace_iff_contDiff.mp oR).sub hX
  have kPo := contMDiff_vectorSpace_iff_contDiff.mpr hsub
  have heq (x v : Qa ℝ (Fin n)) :
      D.connection (fun y => (show EuclideanSpace ℝ (Fin n) from D.gradient f y) - X y) x v =
        D.connection (D.gradient f) x v - D.connection X x v := by
    have h := D.connection.isCovariantDerivativeOnUniv.add
      ((kPo x).mdifferentiableAt (by simp)) ((hXf x).mdifferentiableAt (by simp))
    have hfun : (fun y => (show EuclideanSpace ℝ (Fin n) from D.gradient f y) - X y) + X =
        (show EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) from D.gradient f) := by
      funext y
      exact sub_add_cancel _ _
    rw [hfun] at h
    have hv := congrArg (fun L => L v) h
    simp only [add_apply] at hv
    convert! (eq_sub_iff_add_eq.mpr hv.symm) using 1
  simp_rw [heq, map_sub, sub_apply, Finset.sum_sub_distrib]
  rw [integral_sub (D.goz oR hZf hc)
    (D.goz hXf hZf hc),
    D.s2a hf hZ hc ai3]
end PoincareMT.aO
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def bSk (Ω : Set M) : Submodule ℝ (M → ℝ) where
  carrier := {f | Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
    Qk f ∧ tsupport f ⊆ Ω}
  zero_mem' := ⟨contMDiff_const, by simp [HasCompactSupport], by simp⟩
  add_mem' := by
    intro f h hf hh
    refine ⟨hf.1.add hh.1, hf.2.1.add hh.2.1, ?_⟩
    exact (tsupport_add (f := f) (g := h)).trans (union_subset hf.2.2 hh.2.2)
  smul_mem' := by
    intro c f hf
    refine ⟨contMDiff_const.mul hf.1, hf.2.1.smul_left, ?_⟩
    exact (closure_mono (Function.support_const_smul_subset c f)).trans hf.2.2
def aep (_D : aO g) (Ω : Set M) := ↥(bSk (n := n) Ω)
variable (D : aO g) (Ω : Set M)
instance : AddCommGroup (aep D Ω) := inferInstanceAs (AddCommGroup ↥(bSk Ω))
instance : Module ℝ (aep D Ω) := inferInstanceAs (Module ℝ ↥(bSk Ω))
instance : CoeFun (aep D Ω) (fun _ => M → ℝ) := ⟨fun f => f.1⟩
variable {D Ω}
theorem aep.smooth (f : aep D Ω) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (f : M → ℝ) := by exact f.2.1
theorem aep.hasCompactSupport (f : aep D Ω) :
    Qk (f : M → ℝ) := by exact f.2.2.1
theorem aep.support_subset (f : aep D Ω) :
    tsupport (f : M → ℝ) ⊆ Ω := by exact f.2.2.2
@[simp] theorem aep.coe_add (f h : aep D Ω) :
    ⇑(f + h) = fun x => f x + h x := rfl
@[simp] theorem aep.coe_smul (c : ℝ) (f : aep D Ω) :
    ⇑(c • f) = fun x => c * f x := rfl
variable [Qi M] [Ql M] [T3Space M]
theorem aep.integrable_mul (f h : aep D Ω) :
    Integrable (fun x => f x * h x) g.e6 :=
  (f.smooth.continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right
theorem aep.e9W (f h : aep D Ω) :
    Integrable (fun x => g.inner x (D.gradient f x) (D.gradient h x)) g.e6 :=
  D.c66 f.smooth h.smooth f.hasCompactSupport
def bHM (f h : aep D Ω) : ℝ :=
  (∫ x, f x * h x ∂g.e6) +
    ∫ x, g.inner x (D.gradient f x) (D.gradient h x) ∂g.e6
theorem nSO (f h : aep D Ω) : bHM f h = bHM h f := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  unfold bHM
  congr 1
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change inner ℝ (D.gradient f x) (D.gradient h x) =
        inner ℝ (D.gradient h x) (D.gradient f x)
      exact real_inner_comm _ _
theorem kS6 (f : aep D Ω) :
    0 ≤ ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply integral_nonneg
  intro x
  change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
  exact real_inner_self_nonneg
theorem tlP (f : aep D Ω) : 0 ≤ bHM f f :=
  add_nonneg (integral_nonneg fun x => mul_self_nonneg (f x)) (kS6 f)
theorem tlQ (f h k : aep D Ω) :
    bHM (f + h) k = bHM f k + bHM h k := by
  have oR (x : M) : D.gradient (fun y => f y + h y) x = D.gradient f x + D.gradient h x :=
    D.e8U ((f.smooth x).mdifferentiableAt (by simp))
      ((h.smooth x).mdifferentiableAt (by simp))
  simp only [bHM, aep.coe_add, add_mul, oR, map_add, add_apply,
    integral_add (f.integrable_mul k) (h.integrable_mul k),
    integral_add (f.e9W k) (h.e9W k)]
  ring
theorem tlR (c : ℝ) (f h : aep D Ω) :
    bHM (c • f) h = c * bHM f h := by
  have oR (x : M) : D.gradient (fun y => c * f y) x = c • D.gradient f x := by
    apply (g.akx x).injective
    ext v
    simp only [D.aha, bsq,
      map_smul, smul_apply, smul_eq_mul]
  simp only [bHM, aep.coe_smul, oR, map_smul, smul_apply,
    smul_eq_mul, mul_assoc, integral_const_mul]
  ring
instance : PreInnerProductSpace.Core ℝ (aep D Ω) where
  inner := bHM
  conj_inner_symm f h := nSO h f
  re_inner_nonneg := tlP
  add_left := tlQ
  smul_left f h c := tlR c f h
instance : SeminormedAddCommGroup (aep D Ω) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
instance : InnerProductSpace ℝ (aep D Ω) := InnerProductSpace.ofCore _
@[simp] theorem aep.inner_eq (f h : aep D Ω) :
    ⟪f, h⟫_ℝ = bHM f h := rfl
abbrev aeI (D : aO g) (Ω : Set M) := UniformSpace.Completion (aep D Ω)
theorem aep.norm_sq (f : aep D Ω) : ‖f‖ ^ 2 = bHM f f :=
  (real_inner_self_eq_norm_sq f).symm
theorem tlS [Qx M]
    (f h : aep D Ω) :
    bHM f h = ∫ x, (f x - D.laplacian f x) * h x ∂g.e6 := by
  have alh := D.dkE h.smooth f.smooth h.hasCompactSupport
  have hsymm : (∫ x, g.inner x (D.gradient f x) (D.gradient h x) ∂g.e6) =
      ∫ x, g.inner x (D.gradient h x) (D.gradient f x) ∂g.e6 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change inner ℝ (D.gradient f x) (D.gradient h x) =
        inner ℝ (D.gradient h x) (D.gradient f x)
      exact real_inner_comm _ _
  have heq : (fun x => (f x - D.laplacian f x) * h x) =
      fun x => f x * h x - h x * D.laplacian f x := by funext x; ring
  rw [heq, integral_sub (f.integrable_mul h)
    (D.c67 h.smooth f.smooth h.hasCompactSupport)]
  unfold bHM
  rw [hsymm, alh]
  ring
end PoincareMT.aO.Dirichlet
end
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qi M] [Ql M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [Qx M]
  {g : RiemannianMetric n M}
private lemma n7h
    {F : ℝ × M → ℝ} {t : ℝ}
    (hF : ∀ x, Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x)) :
    Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) := by
  intro y
  exact (hF y).comp y (contMDiffAt_const.prodMk contMDiffAt_id)
theorem tgN
    (D : aO g)
    {F : ℝ × M → ℝ} {t : ℝ}
    (hF : ∀ x, Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qm (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t)
    {φ : M → ℝ} (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Qk φ) :
    (∫ x, φ x * deriv (fun s => F (s, x) ^ 2) t ∂g.e6) =
      -(∫ x, g.inner x (D.gradient φ x)
        (D.gradient (fun y => F (t, y) ^ 2) x) ∂g.e6) -
        2 * ∫ x, φ x * g.inner x
          (D.gradient (fun y => F (t, y)) x)
          (D.gradient (fun y => F (t, y)) x) ∂g.e6 := by
  let H : M → ℝ := fun x => F (t, x) ^ 2
  have sO : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) :=
    n7h hF
  have hHs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ H := by
    exact sO.pow 2
  have hq : Integrable (fun x => φ x *
      g.inner x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x)) g.e6 :=
    (hφ.continuous.mul (D.bsj sO sO)).integrable_of_hasCompactSupport
      hφc.mul_right
  have alh := D.dkE hφ hHs hφc
  have ab7 : Integrable (fun x => φ x * D.laplacian H x) g.e6 :=
    D.c67 hφ hHs hφc
  have oR : Integrable (fun x => g.inner x (D.gradient φ x) (D.gradient H x))
      g.e6 := D.c66 hφ hHs hφc
  have hsq : ∀ x, deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x =
      -2 * g.inner x (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) := by
    intro x
    simpa [H] using D.tgO hF alz x
  have hres : Integrable (fun x => φ x *
      (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x)) g.e6 := by
    apply (hq.const_mul (-2)).congr
    filter_upwards [] with x
    rw [hsq]
    ring
  have hsplit : ∀ x, φ x * deriv (fun s => F (s, x) ^ 2) t =
      φ x * D.laplacian H x + φ x *
        (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x) := by
    intro x
    ring
  have tgP : (∫ x, φ x * D.laplacian H x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient φ x)
        (D.gradient (fun y => F (t, y) ^ 2) x) ∂g.e6) := by
    simpa [H] using alh
  have tgQ : (∫ x, φ x *
      (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x) ∂g.e6) =
      -2 * ∫ x, φ x * g.inner x
        (D.gradient (fun y => F (t, y)) x)
        (D.gradient (fun y => F (t, y)) x) ∂g.e6 := by
    calc
      _ = ∫ x, (-2) * (φ x * g.inner x
          (D.gradient (fun y => F (t, y)) x)
          (D.gradient (fun y => F (t, y)) x)) ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hsq]
        ring
      _ = _ := by simp only [integral_const_mul]
  calc
    _ = ∫ x, (φ x * D.laplacian H x) + φ x *
        (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x) ∂g.e6 :=
      integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = (∫ x, φ x * D.laplacian H x ∂g.e6) +
        ∫ x, φ x * (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x)
          ∂g.e6 := integral_add ab7 hres
    _ = -(∫ x, g.inner x (D.gradient φ x)
        (D.gradient (fun y => F (t, y) ^ 2) x) ∂g.e6) +
        ∫ x, φ x * (deriv (fun s => F (s, x) ^ 2) t - D.laplacian H x)
          ∂g.e6 := by rw [tgP]
    _ = _ := by rw [tgQ]; ring
private lemma tgR (D : aO g)
    {η f : M → ℝ} (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    g.inner x (D.gradient (fun y => η y ^ 2) x)
      (D.gradient (fun y => f y ^ 2) x) =
      4 * η x * f x * g.inner x (D.gradient η x) (D.gradient f x) := by
  simp only [pow_two, D.biq ((hη x).mdifferentiableAt (by simp))
    ((hη x).mdifferentiableAt (by simp)),
    D.biq ((hf x).mdifferentiableAt (by simp))
      ((hf x).mdifferentiableAt (by simp)),
    map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring
theorem tgS (D : aO g)
    {F : ℝ × M → ℝ} {t : ℝ}
    (hF : ∀ x, Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x))
    (alz : ∀ x, Qm (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t)
    {η : M → ℝ} (hη : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Qk η) :
    (∫ x, η x ^ 2 * deriv (fun s => F (s, x) ^ 2) t ∂g.e6) +
        (∫ x, η x ^ 2 * g.inner x (D.gradient (fun y => F (t, y)) x)
          (D.gradient (fun y => F (t, y)) x) ∂g.e6) ≤
      4 * ∫ x, F (t, x) ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)
        ∂g.e6 := by
  let f : M → ℝ := fun x => F (t, x)
  have hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f := n7h hF
  have boi : Qk (fun x => η x ^ 2) := by
    rw [show (fun x => η x ^ 2) = η * η by funext x; simp [pow_two]]
    exact hηc.mul_right (f := η)
  have hq : Integrable (fun x => η x ^ 2 *
      g.inner x (D.gradient f x) (D.gradient f x)) g.e6 :=
    ((hη.pow 2).continuous.mul (D.bsj hf hf)).integrable_of_hasCompactSupport
      boi.mul_right
  have he : Integrable (fun x => f x ^ 2 *
      g.inner x (D.gradient η x) (D.gradient η x)) g.e6 :=
    ((hf.pow 2).continuous.mul (D.bsj hη hη)).integrable_of_hasCompactSupport
      (D.cXZ hηc η).mul_left
  have hc := D.c66 (hη.pow 2) (hf.pow 2) boi
  have hpoint (x : M) :
      -g.inner x (D.gradient (fun y => η y ^ 2) x)
        (D.gradient (fun y => f y ^ 2) x) ≤
      η x ^ 2 * g.inner x (D.gradient f x) (D.gradient f x) +
        4 * (f x ^ 2 * g.inner x (D.gradient η x) (D.gradient η x)) := by
    let v := η x • D.gradient f x + (2 * f x) • D.gradient η x
    have hv : 0 ≤ g.inner x v v := by
      by_cases h : v = 0
      · simp [h]
      · exact (g.pos x v h).le
    dsimp only [v] at hv
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul] at hv
    rw [g.symm x (D.gradient f x) (D.gradient η x)] at hv
    rw [D.tgR hη hf x]
    nlinarith
  have hi := integral_mono hc.neg (hq.add (he.const_mul 4)) hpoint
  simp only [Pi.neg_apply, Pi.add_apply] at hi
  rw [integral_neg, integral_add hq (he.const_mul 4), integral_const_mul] at hi
  have hid := D.tgN hF alz (hη.pow 2) boi
  change (∫ x, η x ^ 2 * deriv (fun s => F (s, x) ^ 2) t ∂g.e6) +
      (∫ x, η x ^ 2 * g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6) ≤
      4 * ∫ x, f x ^ 2 * g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  rw [hid]
  dsimp only [f] at hi ⊢
  linarith
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qc M]
  [Qi M] [Ql M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [Qi M] [Ql M] [T3Space M] [Qe (𝓡 n) ∞ M] in
private lemma c8E {F : ℝ × M → ℝ}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    Qj (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x) :=
  hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
theorem kSx
    {F : ℝ × M → ℝ}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {φ : M → ℝ} (hφ : Qq φ) (hφc : Qk φ)
    {t : ℝ} (ht : 0 < t) :
    Qm (fun s => ∫ x, φ x * F (s, x) ∂g.e6)
      (∫ x, φ x * deriv (fun s => F (s, x)) t ∂g.e6) t := by
  have hFc (s : ℝ) (hs : 0 < s) : Qq (fun x => F (s, x)) :=
    continuous_iff_continuousAt.mpr (fun x =>
      (c8E hF hs x).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
  have hdc : Qt
      (fun p : ℝ × M => φ p.2 * deriv (fun s => F (s, p.2)) p.1)
      (Ioi 0 ×ˢ univ) := by
    intro p hp
    exact ((hφ.continuousAt.comp continuousAt_snd).mul
      (Poincare.Manifold.cNZ
        (c8E hF hp.1 p.2)).continuousAt).continuousWithinAt
  have hball : Metric.closedBall t (t / 2) ⊆ Ioi (0 : ℝ) := by
    intro s hs
    have h := (abs_le.mp (show |s - t| ≤ t / 2 from by simpa [Real.dist_eq] using hs)).1
    change 0 < s
    linarith
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (t / 2)).prod hφc.isCompact).exists_bound_of_continuousOn
    (hdc.mono (prod_mono hball (subset_univ _)))
  have hb : Integrable ((tsupport φ).indicator (fun _ : M => C)) g.e6 :=
    (integrableOn_const hφc.isCompact.measure_ne_top).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have hdt : Qq (fun x => φ x * deriv (fun s => F (s, x)) t) := by
    rw [← continuousOn_univ]
    exact hdc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x _ => ⟨ht, mem_univ x⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := g.e6)
    (F := fun s x => φ x * F (s, x))
    (F' := fun s x => φ x * deriv (fun r => F (r, x)) s)
    (Metric.closedBall_mem_nhds t (by positivity : 0 < t / 2))
    ?_ ?_ hdt.aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact (hφ.mul (hFc s hs)).aestronglyMeasurable
  · exact (hφ.mul (hFc t ht)).integrable_of_hasCompactSupport hφc.mul_right
  · filter_upwards [] with x
    intro s hs
    by_cases hx : x ∈ tsupport φ
    · simpa only [indicator_of_mem hx] using hC (s, x) ⟨hs, hx⟩
    · simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  · filter_upwards [] with x
    intro s hs
    have hd := ((c8E hF (hball hs) x).comp s
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
    exact hd.hasDerivAt.const_mul (φ x)
theorem tjH [Qx M]
    (D : aO g) {F : ℝ × M → ℝ}
    (hF : Qh (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {φ : M → ℝ} (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hφc : Qk φ)
    {t : ℝ} (ht : 0 < t)
    (alz : ∀ x ∈ tsupport φ, Qm (fun s => F (s, x))
      (D.laplacian (fun y => F (t, y)) x) t) :
    Qm (fun s => ∫ x, φ x * F (s, x) ∂g.e6)
      (∫ x, F (t, x) * D.laplacian φ x ∂g.e6) t := by
  have h := kSx (g := g) hF hφ.continuous hφc ht
  have heq : (∫ x, φ x * deriv (fun s => F (s, x)) t ∂g.e6) =
      ∫ x, φ x * D.laplacian (fun y => F (t, y)) x ∂g.e6 := by
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ tsupport φ
    · rw [(alz x hx).deriv]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [heq] at h
  have hs : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => F (t, y)) :=
    fun x => (c8E hF ht x).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  rw [D.g7U hφ hs hφc] at h
  exact h
end PoincareMT.aO
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
universe u v
variable {n : ℕ} {M : Type u} [Qc M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tze {f : M → ℝ}
    (hf : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : Qk f)
    {α : Type v} (U : α → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : tsupport f ⊆ ⋃ i, U i) :
    ∃ (s : Finset (tsupport f)) (c : s → α) (w : s → M → ℝ),
      (∀ i, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i)) ∧
      (∀ i, Qk (w i)) ∧
      (∀ i, tsupport (w i) ⊆ U (c i)) ∧
      ∀ x, ∑ i, w i x = f x := by
  classical
  obtain ⟨s, c, V, -, hV, ρ, -, hρ⟩ :=
    nLZ (n := n) hfc.isCompact U hU hcover
  refine ⟨s, c, fun i x => ρ i x * f x, fun i => (ρ i).contMDiff.mul hf,
    fun _ => hfc.mul_left, fun i => tsupport_mul_subset_left.trans (hρ i), ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · rw [← Finset.sum_mul]
    have hs := ρ.sum_eq_one (hV hx)
    rw [finsum_eq_sum_of_fintype] at hs
    rw [hs, one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]
namespace aO
variable [Qi M] [Ql M] {g : RiemannianMetric n M}
theorem kGp
    (D : aO g) {u v : M → ℝ}
    (hu : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ v)
    (hc : Qk u) :
    (∫ x, u x * D.laplacian v x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient u x) (D.gradient v x) ∂g.e6) := by
  classical
  obtain ⟨s, c, w, hw, hwc, hws, hsum⟩ :=
    tze hu hc
      (fun i : M => (chartAt (Qa ℝ (Fin n)) i).source)
      (fun _ => (chartAt _ _).open_source)
      (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  have hlocal (i : s) :
      (∫ x, w i x * D.laplacian v x ∂g.e6) =
        -(∫ x, g.inner x (D.gradient (w i) x) (D.gradient v x) ∂g.e6) :=
    D.kKR
      (chartAt (Qa ℝ (Fin n)) (c i)).symm
      contMDiffOn_chart_symm contMDiffOn_chart (hw i) hv (hwc i) (hws i)
  have oR (x : M) : D.gradient u x = ∑ i, D.gradient (w i) x := by
    calc
      D.gradient u x = D.gradient (fun y => ∑ i, w i y) x :=
        congrArg (fun a : M → ℝ => D.gradient a x) (funext hsum).symm
      _ = _ := ?_
    exact D.jg2 Finset.univ w x
      (fun i _ => (hw i x).mdifferentiableAt (by simp))
  calc
    _ = ∫ x, ∑ i, w i x * D.laplacian v x ∂g.e6 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [← Finset.sum_mul, hsum]
    _ = ∑ i, ∫ x, w i x * D.laplacian v x ∂g.e6 :=
      integral_finsetSum _ (fun i _ => D.c67 (hw i) hv (hwc i))
    _ = -(∑ i, ∫ x, g.inner x (D.gradient (w i) x) (D.gradient v x)
        ∂g.e6) := by simp only [hlocal, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i, g.inner x (D.gradient (w i) x) (D.gradient v x)
        ∂g.e6) := by
      rw [integral_finsetSum _ (fun i _ => D.c66 (hw i) hv (hwc i))]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [oR, map_sum, sum_apply]
end aO
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory VectorField
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qi M] [Ql M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ocz
    (g : RiemannianMetric n M)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {F : M → ℝ} (hs : Function.support F ⊆ e.target)
    (jU : IntegrableOn (fun x => F (e x) * g.zR e x) e.source) :
    Integrable F g.e6 ∧
      (∫ x, F x ∂g.e6) =
        ∫ x in e.source, F (e x) * g.zR e x := by
  let μ := g.e6.restrict e.target
  let ν := (volume.restrict e.source).withDensity
    (fun x => ENNReal.ofReal (g.zR e x))
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qt (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  have hd : AEMeasurable (fun x => ENNReal.ofReal (g.zR e x))
      (volume.restrict e.source) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable e.open_source.measurableSet
  have hν : ν.restrict e.source = ν := by
    dsimp [ν]
    rw [restrict_withDensity e.open_source.measurableSet,
      Measure.restrict_restrict e.open_source.measurableSet, inter_self]
  have hM5 : μ.map e.symm = ν := by
    dsimp [μ, ν]
    rw [g.dxu e he hei,
      restrict_withDensity e.open_source.measurableSet]
  have hmeas : AEMeasurable e ν :=
    (e.continuousOn.aemeasurable e.open_source.measurableSet).mono'
      (withDensity_absolutelyContinuous _ _)
  have hmap : ν.map e = μ := by
    rw [← hM5]
    rw [AEMeasurable.map_map_of_aemeasurable]
    · calc
        μ.map (e ∘ e.symm) = μ.map id := Measure.map_congr (by
          filter_upwards [ae_restrict_mem e.open_target.measurableSet] with y hy
          exact e.right_inv hy)
        _ = μ := Measure.map_id
    · rw [hM5]
      exact hmeas
    · exact e.symm.continuousOn.aemeasurable e.open_target.measurableSet
  have hemb : MeasurableEmbedding (e.source.domRestrict e) :=
    e.isOpenEmbedding_restrict.measurableEmbedding
  have ocA : (ν.comap (Subtype.val : e.source → Qa ℝ (Fin n))).map
      (e.source.domRestrict e) = μ := by
    change (ν.comap (Subtype.val : e.source → Qa ℝ (Fin n))).map
      (e ∘ Subtype.val) = μ
    rw [← AEMeasurable.map_map_of_aemeasurable]
    · rw [map_comap_subtype_coe e.open_source.measurableSet, hν, hmap]
    · rw [map_comap_subtype_coe e.open_source.measurableSet, hν]
      exact hmeas
    · exact measurable_subtype_coe.aemeasurable
  have aqO : Integrable (fun x => F (e x)) ν := by
    apply (integrable_withDensity_iff_integrable_smul₀' hd (by simp)).2
    have hnonneg (x) : 0 ≤ g.zR e x := Real.sqrt_nonneg _
    simpa only [IntegrableOn, ENNReal.toReal_ofReal (hnonneg _),
      smul_eq_mul, mul_comm] using jU
  have hFμ : Integrable F μ := by
    rw [← ocA, hemb.integrable_map_iff]
    change Integrable ((fun x => F (e x)) ∘ Subtype.val)
      (ν.comap (Subtype.val : e.source → Qa ℝ (Fin n)))
    rw [← integrableOn_iff_comap_subtypeVal e.open_source.measurableSet]
    exact aqO.integrableOn
  constructor
  · exact (integrableOn_iff_integrable_of_support_subset hs).mp hFμ
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by by_contra hne; exact hx (hs hne))]
    change (∫ x, F x ∂μ) = _
    rw [← ocA, hemb.integral_map]
    change (∫ x : e.source, F (e x) ∂(ν.comap Subtype.val)) = _
    rw [integral_subtype_comap e.open_source.measurableSet (fun x => F (e x))]
    change (∫ x, F (e x) ∂ν.restrict e.source) = _
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hd (by simp)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [ENNReal.toReal_ofReal (show 0 ≤ g.zR e x from
        Real.sqrt_nonneg _), smul_eq_mul, mul_comm]
theorem kVm
    (g : RiemannianMetric n M)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {P : M → Prop} (hP : ∀ᵐ x ∂volume.restrict e.source, P (e x)) :
    ∀ᵐ x ∂g.e6.restrict e.target, P x := by
  classical
  let F : M → ℝ := fun x => if x ∈ e.target ∧ ¬P x then 1 else 0
  have hs : Function.support F ⊆ e.target := by
    intro x hx
    by_contra hnot
    exact hx (by simp [F, hnot])
  have hz : (fun x => F (e x) * g.zR e x) =ᵐ[
      volume.restrict e.source] 0 := by
    filter_upwards [hP] with x hx
    simp [F, hx]
  have hi := g.ocz e he hei hs
    (integrable_zero _ _ _ |>.congr hz.symm)
  have hzero : (∫ x, F x ∂g.e6) = 0 := by
    rw [hi.2, integral_congr_ae hz]
    simp
  have hF := (integral_eq_zero_iff_of_nonneg
    (show 0 ≤ F from fun x => by dsimp [F]; split_ifs <;> norm_num) hi.1).mp hzero
  rw [ae_restrict_iff' e.open_target.measurableSet]
  filter_upwards [hF] with x hx hxt
  by_contra hnot
  simp [F, hxt, hnot] at hx
omit [T3Space M] [Qi M] [Ql M] in
theorem ocB
    (g : RiemannianMetric n M) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal) (a : M) :
    ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ U ∧
      U ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, Jf C
        (f ∘ (chartAt (Qa ℝ (Fin n)) a).symm) U := by
  obtain ⟨C, r, hr, hball, hdist⟩ := g.kVn a
  refine ⟨Metric.ball (extChartAt (𝓡 n) a a) r, Metric.isOpen_ball,
    Metric.mem_ball_self hr, ?_, C, ?_⟩
  · have ht : (extChartAt (𝓡 n) a).target =
        (chartAt (Qa ℝ (Fin n)) a).target := by
      simp only [extChartAt_target, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ]
    exact hball.trans (le_of_eq ht)
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hreal := ENNReal.toReal_mono (by finiteness) (hdist x hx y hy)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hreal
    exact (zO _ _).trans hreal
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qi M] [Ql M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
omit [T3Space M] [Qi M] [Ql M] [Qe (𝓡 n) ∞ M] in
private theorem tyx
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (hf : Qr ℝ (f ∘ e) x)
    (V : (y : M) → Qb (𝓡 n) y) :
    fderiv ℝ (f ∘ e) x (mpullback (𝓡 n) (𝓡 n) e V x) =
      mvfderiv (𝓡 n) f (e x) (V (e x)) := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible := ⟨hD.mfderiv hx, rfl⟩
  have hf' : Qp (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ e) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hf.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hfeq : f =ᶠ[𝓝 (e x)] (f ∘ e) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    simp only [Function.comp_apply, e.right_inv hy]
  have hfM : Qp (𝓡 n) 𝓘(ℝ, ℝ) f (e x) :=
    (hf'.comp (e x) (hD.symm.mdifferentiableAt (e.map_source hx))).congr_of_eventuallyEq hfeq
  have h := congrArg (fun L => L (mpullback (𝓡 n) (𝓡 n) e V x))
    (mvfderiv_comp x hfM (hD.mdifferentiableAt hx))
  simp only [ContinuousLinearMap.comp_apply, mpullback, hinv.self_apply_inverse] at h
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace,
    ContinuousLinearMap.comp_apply] at h
  convert! h using 1
private theorem joe
    (L : Qa ℝ (Fin n) →L[ℝ] ℝ) (v : Qa ℝ (Fin n)) :
    L v = ∑ i, L (EuclideanSpace.basisFun (Fin n) ℝ i) * v i := by
  have h := congrArg L ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    mul_comm] using h.symm
theorem tyy
    (D : aO g)
    (e : Qf (Qa ℝ (Fin n)) M)
    (he : Qh (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U) (hUs : U ⊆ e.source)
    {f φ : M → ℝ} (hf : Qq f) {C : ℝ≥0}
    (zO : Jf C (f ∘ e) U)
    (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hc : Qk φ) (hs : tsupport φ ⊆ e.target)
    (himage : e.symm '' tsupport φ ⊆ U) :
    Integrable (fun x => mvfderiv (𝓡 n) f x (D.gradient φ x)) g.e6 ∧
      (∫ x, f x * D.laplacian φ x ∂g.e6) =
        -∫ x, mvfderiv (𝓡 n) f x (D.gradient φ x) ∂g.e6 := by
  classical
  let K := e.symm '' tsupport φ
  let V : Fin n → Qa ℝ (Fin n) → ℝ := fun i x =>
    g.zR e x *
      WithLp.ofLp (mpullback (𝓡 n) (𝓡 n) e (D.gradient φ) x) i
  let W : Fin n → Qa ℝ (Fin n) → ℝ :=
    fun i => e.source.indicator (V i)
  have hK : Qs K := hc.image_of_continuousOn (e.symm.continuousOn.mono hs)
  have hKs : K ⊆ e.source := himage.trans hUs
  have hM7 (i) (x) (hx : x ∈ e.source) : W i =ᶠ[𝓝 x] V i := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hWs (i : Fin n) : tsupport (W i) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_cases hxs : x ∈ e.source
    · have hxφ : e x ∈ tsupport φ := by
        by_contra hnot
        apply hx
        simp [W, indicator_of_mem hxs, V, mpullback,
          D.bVB hnot]
      exact ⟨e x, hxφ, e.left_inv hxs⟩
    · exact False.elim (hx (indicator_of_notMem hxs _))
  have hW (i : Fin n) : Qw ℝ ∞ (W i) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ e.source
    · exact (D.nSH e he hei hx (hφ (e x)) i).congr_of_eventuallyEq
        (hM7 i x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (hKs (hWs i ht))))
  have hWc (i : Fin n) : Qk (W i) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hWs i)
  have hp := Poincare.Analysis.crZ.kVt
    volume hU zO (EuclideanSpace.basisFun (Fin n) ℝ) W hW hWc
    (fun i => (hWs i).trans himage)
  let H (x : Qa ℝ (Fin n)) :=
    ∑ i, fderiv ℝ (f ∘ e) x (EuclideanSpace.basisFun (Fin n) ℝ i) * W i x
  let P (x : M) := mvfderiv (𝓡 n) f x (D.gradient φ x)
  have a92 (x) (hx : x ∉ U) : H x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (himage (hWs i ht))), mul_zero]
  have a35 (x) (hx : x ∉ tsupport φ) : P x = 0 := by
    simp [P, D.bVB hx]
  have d4Z : H =ᵐ[volume.restrict e.source]
      (fun x => P (e x) * g.zR e x) := by
    filter_upwards [ae_restrict_of_ae
      (Poincare.Analysis.crZ.fHg volume hU zO),
      ae_restrict_mem e.open_source.measurableSet] with x hdiff hx
    by_cases hxU : x ∈ U
    · change (∑ i, fderiv ℝ (f ∘ e) x (EuclideanSpace.basisFun (Fin n) ℝ i) * W i x) = _
      simp only [W, indicator_of_mem hx, P]
      rw [← tyx e he hei hx (hdiff hxU) (D.gradient φ),
        joe, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [V]
      ring
    · have hxφ : e x ∉ tsupport φ := by
        intro h
        exact hxU (himage ⟨e x, h, e.left_inv hx⟩)
      rw [a92 x hxU, a35 _ hxφ, zero_mul]
  have hPs : Function.support P ⊆ e.target := by
    intro x hx
    by_contra hnot
    exact hx (a35 x (fun ht => hnot (hs ht)))
  obtain ⟨bLk, tyz⟩ := g.ocz e he hei hPs
    (hp.1.restrict.congr d4Z)
  refine ⟨bLk, ?_⟩
  have hleft : (∫ x, (f ∘ e) x * ∑ i, fderiv ℝ (W i) x
      (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ∫ x, f x * D.laplacian φ x ∂g.e6 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source)
      (fun x hx => ?_)]
    · calc
        _ = ∫ x in e.source, (f (e x) * D.laplacian φ (e x)) *
            g.zR e x := by
          apply setIntegral_congr_fun e.open_source.measurableSet
          intro x hx
          dsimp only
          have heq (i : Fin n) : fderiv ℝ (W i) x = fderiv ℝ (V i) x :=
            (hM7 i x hx).fderiv_eq
          simp_rw [heq]
          rw [← D.e9Q e he hei hx (hφ (e x))]
          dsimp only [Function.comp_apply]
          ring
        _ = ∫ x in e.target, f x * D.laplacian φ x ∂g.e6 :=
          (g.dki e he hei
            (hf.mul (D.bir hφ)).continuousOn).symm
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [D.dML (fun ht => hx (hs ht)), mul_zero])
    · have hz (i) : fderiv ℝ (W i) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht => hx (hKs (hWs i (tsupport_fderiv_subset ℝ ht))))
      simp [hz]
  rw [← hleft, hp.2.2, tyz, ← integral_congr_ae d4Z]
  congr 1
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => a92 x (fun h => hx (hUs h)))).symm
omit [T3Space M] [Qi M] [Ql M] in
private theorem tyA (D : aO g) {ι : Type*}
    (s : Finset ι) (φ : ι → M → ℝ)
    (hφ : ∀ i ∈ s, Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (φ i)) (x : M) :
    D.laplacian (fun y => ∑ i ∈ s, φ i y) x = ∑ i ∈ s, D.laplacian (φ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact D.dML (by simp)
  | @insert i s hi ih =>
      have hiφ := hφ i (Finset.mem_insert_self _ _)
      have hsφ := fun j hj => hφ j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      rw [D.laplacian_add hiφ (ContMDiff.sum hsφ), ih hsφ]
theorem kVs [SigmaCompactSpace M]
    (D : aO g) {f φ : M → ℝ} (hf : Qq f)
    (hlocal : ∀ a : M, ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ U ∧
      U ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, Jf C
        (f ∘ (chartAt (Qa ℝ (Fin n)) a).symm) U)
    (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hc : Qk φ) :
    Integrable (fun x => mvfderiv (𝓡 n) f x (D.gradient φ x)) g.e6 ∧
      (∫ x, f x * D.laplacian φ x ∂g.e6) =
        -∫ x, mvfderiv (𝓡 n) f x (D.gradient φ x) ∂g.e6 := by
  classical
  choose O hO haO hOs C zO using hlocal
  let U : M → Set M := fun a =>
    (chartAt (Qa ℝ (Fin n)) a).source ∩
      (chartAt (Qa ℝ (Fin n)) a) ⁻¹' O a
  have hU (a) : IsOpen (U a) :=
    (chartAt (Qa ℝ (Fin n)) a).continuousOn.isOpen_inter_preimage
      (chartAt (Qa ℝ (Fin n)) a).open_source (hO a)
  have hcover : (univ : Set M) ⊆ ⋃ a, U a := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source _ x, haO x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n)
    isClosed_univ U hU hcover
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact hc.isCompact
  let s := hfinite.toFinset
  let ψ : M → M → ℝ := fun i x => ρ i x * φ x
  have hψ (i) : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ (ψ i) := (ρ i).contMDiff.mul hφ
  have hψc (i) : Qk (ψ i) := hc.mul_left
  have hψU (i) : tsupport (ψ i) ⊆ U i := tsupport_mul_subset_left.trans (hρ i)
  have hsum : φ = fun x => ∑ i ∈ s, ψ i x := by
    funext x
    have hs : Function.support (fun i => ρ i x * φ x) ⊆ s := by
      intro i hi
      apply hfinite.mem_toFinset.mpr
      refine ⟨x, (mul_ne_zero_iff.mp hi).1, subset_tsupport φ (mul_ne_zero_iff.mp hi).2⟩
    simp only [ψ]
    rw [← finsum_eq_sum_of_support_subset _ hs, ← finsum_mul,
      ρ.sum_eq_one (mem_univ x), one_mul]
  have alh (i : M) := D.tyy
    (chartAt (Qa ℝ (Fin n)) i).symm
    contMDiffOn_chart_symm contMDiffOn_chart (hO i) (hOs i) hf (zO i)
    (hψ i) (hψc i) (fun x hx => (hψU i hx).1)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hψU i hx).2)
  have hpair : (fun x => mvfderiv (𝓡 n) f x (D.gradient φ x)) =
      fun x => ∑ i ∈ s, mvfderiv (𝓡 n) f x (D.gradient (ψ i) x) := by
    funext x
    rw [hsum, D.jg2 s ψ x
      (fun i _ => (hψ i x).mdifferentiableAt (by simp)), map_sum]
  have ab7 : (fun x => f x * D.laplacian φ x) =
      fun x => ∑ i ∈ s, f x * D.laplacian (ψ i) x := by
    funext x
    rw [hsum, tyA D s ψ (fun i _ => hψ i) x, Finset.mul_sum]
  have hli (i : M) : Integrable (fun x => f x * D.laplacian (ψ i) x) g.e6 :=
    D.glM hf (hψ i) (hψc i)
  constructor
  · rw [hpair]
    exact integrable_finsetSum s (fun i _ => (alh i).1)
  · rw [hpair, ab7, integral_finsetSum s (fun i _ => hli i),
      integral_finsetSum s (fun i _ => (alh i).1), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => (alh i).2)
theorem nQs [Qx M]
    (D : aO g) {f φ : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal)
    (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hc : Qk φ) :
    Integrable (fun x => mvfderiv (𝓡 n) f x (D.gradient φ x)) g.e6 ∧
      (∫ x, f x * D.laplacian φ x ∂g.e6) =
        -∫ x, mvfderiv (𝓡 n) f x (D.gradient φ x) ∂g.e6 := by
  have hlocal : ∀ a : M, ∃ U : Set (Qa ℝ (Fin n)),
      IsOpen U ∧ (chartAt (Qa ℝ (Fin n)) a) a ∈ U ∧
      U ⊆ (chartAt (Qa ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, Jf C
        (f ∘ (chartAt (Qa ℝ (Fin n)) a).symm) U :=
    g.ocB zO
  have hf : Qq f := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨U, hU, ha, _, C, hC⟩ := hlocal a
    have hcomp := (hC.continuousOn.continuousAt (hU.mem_nhds ha)).comp
      ((chartAt (Qa ℝ (Fin n)) a).continuousOn.continuousAt
        ((chartAt (Qa ℝ (Fin n)) a).open_source.mem_nhds (mem_chart_source _ a)))
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [(chartAt (Qa ℝ (Fin n)) a).open_source.mem_nhds
      (mem_chart_source _ a)] with y hy
    simp only [Function.comp_apply, (chartAt (EuclideanSpace ℝ (Fin n)) a).left_inv hy]
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  exact D.kVs hf hlocal hφ hc
theorem tqX [Qx M]
    (D : aO g) (p : M) {φ : M → ℝ}
    (hφ : Qg (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hc : Qk φ) :
    Integrable (fun x => mvfderiv (𝓡 n) (fun y => (g.edist p y).toReal) x
      (D.gradient φ x)) g.e6 ∧
      (∫ x, (g.edist p x).toReal * D.laplacian φ x ∂g.e6) =
        -∫ x, mvfderiv (𝓡 n) (fun y => (g.edist p y).toReal) x
          (D.gradient φ x) ∂g.e6 :=
  D.nQs (g.cYB p) hφ hc
end PoincareMT.aO
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qc M] [T3Space M]
  [Qi M] [Ql M] [Qx M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kVu
    (g : RiemannianMetric n M) {f : M → ℝ}
    (zO : ∀ x y, |f x - f y| ≤ (g.edist x y).toReal) :
    ∀ᵐ x ∂g.e6, Qp (𝓡 n) 𝓘(ℝ, ℝ) f x := by
  classical
  obtain ⟨K⟩ := g.fbY
  let : SigmaCompactSpace M :=
    SigmaCompactSpace_iff_exists_compact_covering.mpr ⟨K, K.isCompact, K.iUnion_eq⟩
  choose O hO haO hOs C hC using g.ocB zO
  let U : M → Set M := fun a =>
    (chartAt (Qa ℝ (Fin n)) a).source ∩
      (chartAt (Qa ℝ (Fin n)) a) ⁻¹' O a
  have hU (a) : IsOpen (U a) :=
    (chartAt (Qa ℝ (Fin n)) a).continuousOn.isOpen_inter_preimage
      (chartAt (Qa ℝ (Fin n)) a).open_source (hO a)
  have hcover : (univ : Set M) ⊆ ⋃ a, U a := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_chart_source _ x, haO x⟩
  have hae (a : M) : ∀ᵐ y ∂g.e6,
      y ∈ U a → Qp (𝓡 n) 𝓘(ℝ, ℝ) f y := by
    let e := (chartAt (Qa ℝ (Fin n)) a).symm
    have he : Qh (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart_symm
    have hei : Qh (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart
    have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
    have jU : ∀ᵐ z ∂volume.restrict e.source,
        e z ∈ U a → Qp (𝓡 n) 𝓘(ℝ, ℝ) f (e z) := by
      filter_upwards [ae_restrict_of_ae
        (Poincare.Analysis.crZ.fHg volume (hO a) (hC a)),
        ae_restrict_mem e.open_source.measurableSet] with z hz hzs hza
      have hzO : z ∈ O a := by
        have hh := hza.2
        change e.symm (e z) ∈ O a at hh
        rwa [e.left_inv hzs] at hh
      have hf' : Qp (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ e) (e.symm (e z)) := by
        rw [e.left_inv hzs]
        exact (hz hzO).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
      apply (hf'.comp (e z) (hD.symm.mdifferentiableAt (e.map_source hzs))).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds (e.map_source hzs)] with y hy
      simp only [Function.comp_apply, e.right_inv hy]
    have h := (ae_restrict_iff' e.open_target.measurableSet).mp
      (g.kVm e he hei
        (P := fun y => y ∈ U a → Qp (𝓡 n) 𝓘(ℝ, ℝ) f y) jU)
    filter_upwards [h] with y hy hyU
    exact hy hyU.1 hyU
  obtain ⟨s, hs, hsc⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  let : Countable s := hs.to_subtype
  have hall : ∀ᵐ x ∂g.e6, ∀ i : s,
      x ∈ U i → Qp (𝓡 n) 𝓘(ℝ, ℝ) f x :=
    ae_all_iff.mpr (fun i => hae i)
  filter_upwards [hall] with x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsc (mem_univ x))
  exact hx ⟨i, hi⟩ hxi
theorem tq1 (g : RiemannianMetric n M) (p : M) :
    ∀ᵐ x ∂g.e6,
      Qp (𝓡 n) 𝓘(ℝ, ℝ) (fun y => (g.edist p y).toReal) x :=
  g.kVu (g.cYB p)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace MeasureTheory
open Poincare.Geometry.Manifold.aEk
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
private theorem nYb
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [T3Space M] [T3Space N] [Qi M] [Ql M]
    [Qi N] [Ql N]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (g : PoincareMT.RiemannianMetric n M) (h : PoincareMT.RiemannianMetric n N)
    {f : M → N} {U s t : Set M} (hU : IsOpen U)
    (hs : Je s) (ht : Qs t) (hst : s ⊆ t) (htU : t ⊆ U)
    (hf : Qh (𝓡 n) (𝓡 n) 1 f U)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ U, ∀ v : Qb (𝓡 n) x,
      h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ C * g.cV x v) :
    h.e6 (f '' s) ≤ ENNReal.ofReal C ^ n * g.e6 s := by
  classical
  rcases t.eq_empty_or_nonempty with rfl | hne
  · have hs0 : s = ∅ := subset_empty_iff.mp hst
    simp [hs0]
  let : Nonempty t := hne.to_subtype
  have hlocal (p : t) : ∃ V : Set M, IsOpen V ∧ (p : M) ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y :=
    g.jjn h (hU.mem_nhds (htU p.2))
      (fun z hz => hf.contMDiffAt (hU.mem_nhds hz)) hC hbound
  choose V hVo hpV hVU hdist using hlocal
  obtain ⟨a, ha⟩ := ht.isLindelof.indexed_countable_subcover V hVo
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hpV ⟨x,hx⟩⟩)
  let W : ℕ → Set M := fun i => V (a i) ∩ s
  have hWm (i : ℕ) : Je (W i) := (hVo _).measurableSet.inter hs
  have hcover : (⋃ i, W i) = s := by
    apply Subset.antisymm (iUnion_subset fun i => inter_subset_right)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ha (hst hx))
    exact mem_iUnion.mpr ⟨i, hi, hx⟩
  have hDm (i : ℕ) : Je (disjointed W i) := MeasurableSet.disjointed hWm i
  have hD (i : ℕ) : h.e6 (f '' disjointed W i) ≤
      ENNReal.ofReal C ^ n * g.e6 (disjointed W i) := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : Qz (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
      ⟨h.toRiemannianMetric⟩
    let : Qz (Qa ℝ (Fin n))
        (Qb (𝓡 n) : N → Type _) :=
      ⟨⟨h.inner, h.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
    let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
    let K : ℝ≥0 := ⟨C,hC.le⟩
    have hK : (K : ℝ≥0∞) = ENNReal.ofReal C := ENNReal.coe_nnreal_eq K
    have zO : Jf K f (disjointed W i) := by
      intro x hx y hy
      change h.edist (f x) (f y) ≤ (K : ℝ≥0∞) * g.edist x y
      rw [hK]
      exact hdist (a i) x ((disjointed_le W i hx).1)
        y ((disjointed_le W i hy).1)
    change Measure.euclideanHausdorffMeasure n (f '' disjointed W i) ≤
      ENNReal.ofReal C ^ n * Measure.euclideanHausdorffMeasure n (disjointed W i)
    simpa only [hK] using
      Poincare.dx2.eJb zO n
  have asY : (⋃ i, disjointed W i) = s := (iUnion_disjointed).trans hcover
  calc
    h.e6 (f '' s) = h.e6 (⋃ i, f '' disjointed W i) := by
      rw [← image_iUnion, asY]
    _ ≤ ∑' i, h.e6 (f '' disjointed W i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal C ^ n * g.e6 (disjointed W i) :=
      ENNReal.tsum_le_tsum hD
    _ = ENNReal.ofReal C ^ n * g.e6 s := by
      rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed W) hDm, asY]
private theorem sXb
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [T3Space M] [T3Space N] [Qi M] [Ql M]
    [Qi N] [Ql N]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qf M N) (he : MeasurableEmbedding e)
    (hf : Qh (𝓡 n) (𝓡 n) 1 e e.source)
    (hi : Qh (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (hnorm : ∀ x ∈ e.source, ∀ v : Qb (𝓡 n) x,
      h.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) = g.cV x v)
    (kOa : ∀ y ∈ e.target, ∀ v : Qb (𝓡 n) y,
      g.cV (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) = h.cV y v)
    {s : Set M} (hs : Qs s) (hse : s ⊆ e.source) :
    MeasurePreserving e (g.e6.restrict s)
      (h.e6.restrict (e '' s)) := by
  have hes : Qs (e '' s) := hs.image_of_continuousOn (e.continuousOn.mono hse)
  have himage {A : Set M} (hA : Je A) (hAs : A ⊆ s) :
      h.e6 (e '' A) = g.e6 A := by
    have hAe : A ⊆ e.source := hAs.trans hse
    have yI := nYb
      g h e.open_source hA hs hAs hse hf (show (0 : ℝ) < 1 by norm_num)
      (fun x hx v => by simpa only [one_mul] using (hnorm x hx v).le)
    have aEm := nYb
      h g e.open_target (he.measurableSet_image' hA) hes
      (image_mono hAs) (image_subset_iff.mpr (fun x hx => e.map_source (hse hx)))
      hi (show (0 : ℝ) < 1 by norm_num)
      (fun y hy v => by simpa only [one_mul] using (kOa y hy v).le)
    have hset : e.symm '' (e '' A) = A := by
      ext x
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        simpa only [e.left_inv (hAe hz)] using hz
      · intro hx
        exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv (hAe hx)⟩
    rw [hset] at aEm
    simp only [ENNReal.ofReal_one, one_pow, one_mul] at yI aEm
    exact le_antisymm yI aEm
  refine ⟨he.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply he.measurable hB, Measure.restrict_apply (hB.preimage he.measurable),
    Measure.restrict_apply hB]
  rw [← himage ((hB.preimage he.measurable).inter hs.measurableSet) inter_subset_right]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxB, hxs⟩, rfl⟩
    exact ⟨hxB, ⟨x, hxs, rfl⟩⟩
  · rintro ⟨hyB, x, hxs, rfl⟩
    exact ⟨x, ⟨hyB, hxs⟩, rfl⟩
private theorem sXc
    {n : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (e : Qf M N)
    (hf : Qh (𝓡 n) (𝓡 n) 1 e e.source)
    (hi : Qh (𝓡 n) (𝓡 n) 1 e.symm e.target)
    (d7 : ∀ x ∈ e.source, ∀ v w : Qb (𝓡 n) x,
      g.inner x v w = h.inner (e x)
        (mfderiv (𝓡 n) (𝓡 n) e x v) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (y : N) (hy : y ∈ e.target) (v : Qb (𝓡 n) y) :
    g.cV (e.symm y) (mfderiv (𝓡 n) (𝓡 n) e.symm y v) =
      h.cV y v := by
  have heq : (e ∘ e.symm) =ᶠ[𝓝 y] id := by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact e.right_inv hz
  have hcomp := mfderiv_comp y
    (((hf _ (e.map_target hy)).contMDiffAt
      (e.open_source.mem_nhds (e.map_target hy))).mdifferentiableAt (by simp))
    (((hi y hy).contMDiffAt (e.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_id] at hcomp
  have hv : mfderiv (𝓡 n) (𝓡 n) e (e.symm y)
      (mfderiv (𝓡 n) (𝓡 n) e.symm y v) = v := by
    exact (congrArg (fun A => A v) hcomp).symm
  unfold cV
  rw [d7 _ (e.map_target hy), hv, e.right_inv hy]
theorem nOF
    {m k : ℕ} {M : Type*} [Qc M] [T3Space M]
    [Qi M] [Ql M]
    [Qd (Qa ℝ (Fin (m+k))) M]
    [Qe (𝓡 (m+k)) ∞ M]
    (g : RiemannianMetric (m+k) M) {f : M → Fin k → ℝ}
    (hf : Qg (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) ∞ f)
    (U V : Opens M) (hVU : (V : Set M) ⊆ U)
    (hreg : ∀ x ∈ U, Surjective
      (mfderiv (𝓡 (m+k)) 𝓘(ℝ, Fin k → ℝ) f x)) (c : Fin k → ℝ) :
    let a2w := fun x hx => hreg x (hVU hx)
    letI : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ajb (m := m) hf U hreg c
    letI := akU (m := m) hf U hreg c
    letI := ajb (m := m) hf V a2w c
    letI := akU (m := m) hf V a2w c
    let gU := g.aoz hf U hreg c
    let gV := g.aoz hf V a2w c
    let j : afj f V c → afj f U c := fun x =>
      ⟨⟨abe f V c x, hVU x.1.2⟩, x.2⟩
    Qg (𝓡 m) (𝓡 m) ∞ j ∧ Topology.IsOpenEmbedding j ∧
      (∀ (x : afj f V c) (v w : Qb (𝓡 m) x),
        gV.inner x v w = gU.inner (j x)
          (mfderiv (𝓡 m) (𝓡 m) j x v) (mfderiv (𝓡 m) (𝓡 m) j x w)) ∧
      (∀ x, gV.abj.aF x =
        gU.abj.aF (j x)) ∧
      ∀ s : Set (afj f V c), Qs s →
        MeasurePreserving j (gV.e6.restrict s)
          (gU.e6.restrict (j '' s)) ∧
        (∀ F : afj f U c → ℝ,
          (∫ x in s, F (j x) ∂gV.e6) =
            ∫ y in j '' s, F y ∂gU.e6) ∧
        ∀ Ψ : ℝ → ℝ,
          (∫ x in s, Ψ (gV.abj.aF x) ∂gV.e6) =
            ∫ y in j '' s, Ψ (gU.abj.aF y) ∂gU.e6 := by
  classical
  dsimp only
  let a2w := fun x hx => hreg x (hVU hx)
  let : Fact (Module.finrank ℝ (Qa ℝ (Fin (m+k))) = m+k) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ajb (m := m) hf U hreg c
  let := akU (m := m) hf U hreg c
  let := ajb (m := m) hf V a2w c
  let := akU (m := m) hf V a2w c
  let gU := g.aoz hf U hreg c
  let gV := g.aoz hf V a2w c
  let j : afj f V c → afj f U c := fun x =>
    ⟨⟨abe f V c x, hVU x.1.2⟩, x.2⟩
  have hj : Qg (𝓡 m) (𝓡 m) ∞ j := by
    intro x
    apply (dwY (m := m) hf c U hreg j x).mpr
    exact aF1 (m := m) hf V a2w c x
  have hrange : Set.range j = abe f U c ⁻¹' (V : Set M) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.1.2
    · intro hx
      exact ⟨⟨⟨abe f U c x, hx⟩, x.2⟩, rfl⟩
  have hemb : Topology.IsOpenEmbedding j := by
    refine ⟨(b8O f U c).of_comp_iff.mp
      (b8O f V c), ?_⟩
    rw [hrange]
    exact V.isOpen.preimage (aF1 (m := m) hf U hreg c).continuous
  have d7 (x : afj f V c) (v w : Qb (𝓡 m) x) :
      gV.inner x v w = gU.inner (j x)
        (mfderiv (𝓡 m) (𝓡 m) j x v) (mfderiv (𝓡 m) (𝓡 m) j x w) := by
    have hcomp := mfderiv_comp x
      ((aF1 (m := m) hf U hreg c (j x)).mdifferentiableAt (by simp))
      (hj.mdifferentiable (by simp) x)
    have heq : abe f U c ∘ j = abe f V c := rfl
    rw [heq] at hcomp
    change (g.aoz hf V a2w c).inner x v w =
      (g.aoz hf U hreg c).inner (j x)
        (mfderiv (𝓡 m) (𝓡 m) j x v) (mfderiv (𝓡 m) (𝓡 m) j x w)
    simp only [dMc]
    rw [hcomp]
    rfl
  have hscalar (x : afj f V c) :
      gV.abj.aF x = gU.abj.aF (j x) :=
    gV.abj.av9
      gU.abj isOpen_univ hj.contMDiffOn (fun x _ => d7 x) (mem_univ x)
  refine ⟨hj, hemb, d7, hscalar, ?_⟩
  intro s hs
  have aE4 : MeasurePreserving j (gV.e6.restrict s)
      (gU.e6.restrict (j '' s)) := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨hemb.measurableEmbedding.measurable, by simp⟩
    let : Nonempty (afj f V c) := ⟨hne.some⟩
    let e := hemb.toOpenPartialHomeomorph j
    have kOb : (e : afj f V c → afj f U c) = j := by simp [e]
    have aMX : e.source = univ := by simp [e]
    have dkA : Qh (𝓡 m) (𝓡 m) 1 e e.source := by
      simpa only [kOb] using (hj.of_le (by simp)).contMDiffOn
    have cGy : Qh (𝓡 m) (𝓡 m) 1 e.symm e.target := by
      intro x hx
      have hlocal : Qj (𝓡 m) (𝓡 m) ∞ e.symm x := by
        apply (dwY (m := m) hf c V a2w e.symm x).mpr
        apply (aF1 (m := m) hf U hreg c x).congr_of_eventuallyEq
        filter_upwards [e.open_target.mem_nhds hx] with y hy
        exact congrArg (abe f U c) (e.right_inv hy)
      exact (hlocal.of_le (by simp)).contMDiffWithinAt
    have cOm : ∀ x ∈ e.source, ∀ v w : Qb (𝓡 m) x,
        gV.inner x v w = gU.inner (e x)
          (mfderiv (𝓡 m) (𝓡 m) e x v) (mfderiv (𝓡 m) (𝓡 m) e x w) := by
      intro x hx v w
      change gV.inner x v w = gU.inner (j x)
        (mfderiv (𝓡 m) (𝓡 m) j x v) (mfderiv (𝓡 m) (𝓡 m) j x w)
      exact d7 x v w
    have hme := sXb
      gV gU e (by simpa only [kOb] using hemb.measurableEmbedding)
      dkA cGy
      (fun x hx v => congrArg Real.sqrt (cOm x hx v v).symm)
      (sXc gV gU e dkA cGy cOm)
      hs (by rw [aMX]; exact subset_univ _)
    simpa only [kOb] using hme
  refine ⟨aE4, fun F => aE4.integral_comp hemb.measurableEmbedding F, ?_⟩
  intro Ψ
  calc
    _ = ∫ x in s, Ψ (gU.abj.aF (j x)) ∂gV.e6 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => congrArg Ψ (hscalar x)
    _ = _ := aE4.integral_comp hemb.measurableEmbedding
      (fun x => Ψ (gU.abj.aF x))
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open Poincare.Riemannian.aVo
variable {P E : Type*}
  [Qn P] [Qv ℝ P]
  [Qn E] [Qv ℝ E]
theorem sOA
    {Γ : P → P →L[ℝ] E →L[ℝ] E} {G : P → E →L[ℝ] E →L[ℝ] ℝ}
    {Y Z : P → E} {a : P → ℝ} {p : P} (d e : P)
    (hG : Qr ℝ G p) (hY : Qr ℝ Y p)
    (hZ : Qr ℝ Z p)
    (lV : ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun q => G q b c) p v =
        G p (Γ p v b) c + G p b (Γ p v c))
    (hsymm : ∀ b c : E, G p b c = G p c b)
    (hYY : (fun q => G q (Y q) (Y q)) =ᶠ[𝓝 p] a)
    (hZZ : (fun q => G q (Z q) (Z q)) =ᶠ[𝓝 p] a)
    (hYZ : (fun q => G q (Y q) (Z q)) =ᶠ[𝓝 p] (fun _ => 0))
    (bl7 : awb Γ Z p d = awb Γ Y p e) :
    G p (awb Γ Y p d) (Y p) = fderiv ℝ a p d / 2 ∧
    G p (awb Γ Y p d) (Z p) = -fderiv ℝ a p e / 2 ∧
    G p (awb Γ Y p e) (Y p) = fderiv ℝ a p e / 2 ∧
    G p (awb Γ Y p e) (Z p) = fderiv ℝ a p d / 2 := by
  have h1 := d3M hG hY hY lV d
  have h2 := d3M hG hY hY lV e
  have h3 := d3M hG hZ hZ lV d
  have h4 := d3M hG hY hZ lV d
  rw [hYY.fderiv_eq, hsymm (Y p)] at h1 h2
  rw [hZZ.fderiv_eq, bl7, hsymm (Z p)] at h3
  rw [hYZ.fderiv_eq, fderiv_const_apply, zero_apply,
    bl7, hsymm (Y p)] at h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
theorem sOB
    {Γ : P → P →L[ℝ] E →L[ℝ] E} {G : P → E →L[ℝ] E →L[ℝ] ℝ}
    {Y Z : P → E} {a : P → ℝ} {p : P} (d e : P)
    (hG : Qr ℝ G p) (hY : Qr ℝ Y p)
    (hZ : Qr ℝ Z p)
    (lV : ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun q => G q b c) p v =
        G p (Γ p v b) c + G p b (Γ p v c))
    (hsymm : ∀ b c : E, G p b c = G p c b) (hnonneg : ∀ w, 0 ≤ G p w w)
    (hYY : (fun q => G q (Y q) (Y q)) =ᶠ[𝓝 p] a)
    (hZZ : (fun q => G q (Z q) (Z q)) =ᶠ[𝓝 p] a)
    (hYZ : (fun q => G q (Y q) (Z q)) =ᶠ[𝓝 p] (fun _ => 0))
    (bl7 : awb Γ Z p d = awb Γ Y p e)
    (ha : 0 < a p) :
    ((fderiv ℝ a p d) ^ 2 + (fderiv ℝ a p e) ^ 2) / a p ≤
      2 * (G p (awb Γ Y p d) (awb Γ Y p d) +
        G p (awb Γ Y p e) (awb Γ Y p e)) := by
  obtain ⟨hAu, hAv, hBu, hBv⟩ :=
    sOA d e hG hY hZ lV hsymm hYY hZZ hYZ bl7
  exact sOC (G p) hsymm hnonneg
    (Y p) (Z p) _ _ ha hYY.eq_of_nhds hZZ.eq_of_nhds hYZ.eq_of_nhds hAu hAv hBu hBv
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open Poincare.Riemannian.aVo
variable {P E : Type*}
  [Qn P] [Qv ℝ P]
  [Qn E] [Qv ℝ E]
theorem kMq
    {Γ : P → P →L[ℝ] E →L[ℝ] E} {G : P → E →L[ℝ] E →L[ℝ] ℝ}
    {Y Z : P → E} {p : P} (d e : P)
    (hG : Qr ℝ G p) (hY : Qr ℝ Y p)
    (hZ : Qr ℝ Z p)
    (lV : ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun q => G q b c) p v =
        G p (Γ p v b) c + G p b (Γ p v c))
    (hsymm : ∀ b c : E, G p b c = G p c b)
    (bl7 : awb Γ Z p d = awb Γ Y p e)
    (ai3 : awb Γ Y p d + awb Γ Z p e = 0) :
    fderiv ℝ (fun q => G q (Y q) (Y q) - G q (Z q) (Z q)) p d =
        fderiv ℝ (fun q => -2 * G q (Y q) (Z q)) p e ∧
      fderiv ℝ (fun q => G q (Y q) (Y q) - G q (Z q) (Z q)) p e =
        -fderiv ℝ (fun q => -2 * G q (Y q) (Z q)) p d := by
  have hYY := (hG.clm_apply hY).clm_apply hY
  have hZZ := (hG.clm_apply hZ).clm_apply hZ
  have hYZ := (hG.clm_apply hY).clm_apply hZ
  have hneg : awb Γ Z p e = -awb Γ Y p d :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using ai3)
  have hpair (U V : P → E) (hU : Qr ℝ U p)
      (hV : Qr ℝ V p) (v : P) :=
    d3M hG hU hV lV v
  rw [fderiv_fun_sub hYY hZZ, fderiv_const_mul hYZ]
  simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hpair Y Y hY hY d, hpair Z Z hZ hZ d,
    hpair Y Z hY hZ e, hpair Y Y hY hY e,
    hpair Z Z hZ hZ e, hpair Y Z hY hZ d, bl7, hneg]
  simp only [map_neg, neg_apply]
  rw [hsymm (Y p), hsymm (Z p), hsymm (Y p), hsymm (Z p)]
  constructor <;> ring
end PoincareMT.q6
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.q6
open ah8 Poincare.Riemannian.aVo
variable {P E : Type*}
  [Qn P] [Qv ℝ P]
  [Qn E] [Qv ℝ E]
def dkg (Γ : E → E →L[ℝ] E →L[ℝ] E) (u : P → E)
    (p : P) : P →L[ℝ] E →L[ℝ] E :=
  (Γ (u p)).comp (fderiv ℝ u p)
theorem kMe
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (u Y : P → E) (p d : P) :
    awb (dkg Γ u) Y p d =
      aco Γ u Y d p := rfl
theorem jhM
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E} {p : P}
    (hΓ : Qo ℝ ∞ Γ (u p)) (hu : Qo ℝ ∞ u p) :
    Qo ℝ ∞ (dkg Γ u) p :=
  (hΓ.comp p hu).clm_comp (hu.fderiv_right (by simp))
theorem sOZ
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {u : P → E}
    {G : P → E →L[ℝ] E →L[ℝ] ℝ} {a : P → ℝ} {O : Set P} {p : P}
    (hO : IsOpen O) (hp : p ∈ O) (d e : P)
    (hu : Qu ℝ ∞ u O) (hG : Qu ℝ ∞ G O)
    (hΓ : ∀ q ∈ O, Qo ℝ ∞ Γ (u q))
    (lV : ∀ q ∈ O, ∀ v : P, ∀ b c : E,
      fderiv ℝ (fun r => G r b c) q v =
        G q (Γ (u q) (fderiv ℝ u q v) b) c +
          G q b (Γ (u q) (fderiv ℝ u q v) c))
    (bK2 : ∀ b c : E, G p b c = G p c b)
    (bHS : ∀ q ∈ O, ∀ b c, Γ (u q) b c = Γ (u q) c b)
    (ai3 : ∀ q ∈ O,
      aco Γ u (fun r => fderiv ℝ u r d) d q +
        aco Γ u (fun r => fderiv ℝ u r e) e q = 0)
    (hnorm : ∀ q ∈ O, G q (fderiv ℝ u q d) (fderiv ℝ u q d) = a q) :
    fderiv ℝ (fun q => fderiv ℝ a q d) p d +
      fderiv ℝ (fun q => fderiv ℝ a q e) p e =
      2 * (G p (aco Γ u (fun r => fderiv ℝ u r d) d p)
          (aco Γ u (fun r => fderiv ℝ u r d) d p) +
        G p (aco Γ u (fun r => fderiv ℝ u r d) e p)
          (aco Γ u (fun r => fderiv ℝ u r d) e p)) +
      2 * G p (aWd Γ (u p) (fderiv ℝ u p e)
        (fderiv ℝ u p d) (fderiv ℝ u p e)) (fderiv ℝ u p d) := by
  have hA : Qu ℝ ∞ (dkg Γ u) O := by
    intro q hq
    exact (jhM (hΓ q hq)
      (hu.contDiffAt (hO.mem_nhds hq))).contDiffWithinAt
  have hY : Qu ℝ ∞ (fun q => fderiv ℝ u q d) O :=
    (hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have a3U : (fun q => G q (fderiv ℝ u q d) (fderiv ℝ u q d)) =ᶠ[𝓝 p] a :=
    Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => hnorm q hq
  have kJ (v : P) :
      fderiv ℝ (fun q => fderiv ℝ a q v) p v =
        2 * G p (aco Γ u
          (aco Γ u (fun r => fderiv ℝ u r d) v) v p) (fderiv ℝ u p d) +
        2 * G p (aco Γ u (fun r => fderiv ℝ u r d) v p)
          (aco Γ u (fun r => fderiv ℝ u r d) v p) := by
    have heq' : fderiv ℝ (fun q => G q (fderiv ℝ u q d) (fderiv ℝ u q d)) =ᶠ[𝓝 p]
        fderiv ℝ a := a3U.fderiv
    have heq : (fun q => fderiv ℝ (fun r => G r (fderiv ℝ u r d)
        (fderiv ℝ u r d)) q v) =ᶠ[𝓝 p] (fun q => fderiv ℝ a q v) :=
      heq'.mono fun q hq => congrArg (fun L => L v) hq
    rw [← heq.fderiv_eq]
    exact nU1 hO hp hA hG hY lV bK2 v
  have ht := sOG d e (hu.contDiffAt (hO.mem_nhds hp))
    (hΓ p hp) (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => bHS q hq)
    (Filter.Eventually.mono (hO.mem_nhds hp) fun q hq => ai3 q hq)
  have hpair := congrArg (fun v => G p v (fderiv ℝ u p d)) ht
  simp only [map_add, add_apply] at hpair
  rw [kJ d, kJ e]
  linarith
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter
open scoped Manifold ContDiff Topology
universe u
noncomputable section
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
local notation "T" => TangentSpace (𝓡 2) (M := aZ)
local instance aeYl (p : aZ) :
    Qn (T p) := inferInstanceAs (Qn aW)
local instance aeYm (p : aZ) :
    Qv ℝ (T p) := inferInstanceAs (Qv ℝ aW)
private theorem nVm (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (z : aW) (i j : Fin 2) :
    xZ g (f ∘ aeJ) z i j =
      q6.aGB (n := 2) g f (aeJ z)
        (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ i))
        (mfderiv (𝓡 2) (𝓡 2) aeJ z (EuclideanSpace.basisFun (Fin 2) ℝ j)) := by
  unfold xZ
  rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
    (bds.mdifferentiable (by simp) _)]
  rfl
theorem sQu (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (q : ℕ → RiemannianMetric 2 aZ)
    (hbound : ∀ k (p : aZ) (v : T p),
      q6.aGB (n := 2) g f p v v ≤ (q k).inner p v v ∧
      (q k).inner p v v ≤ q6.aGB (n := 2) g f p v v +
        (2 * ((k : ℝ) + 1)⁻¹) * auC.inner p v v) :
    Tendsto (fun k => aGY (q k) id) atTop (𝓝 (aGY g f)) := by
  have hd : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    have hd₀ : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hd₀.const_mul 2
  have hcoef (z : aW) (i j : Fin 2) :
      Tendsto (fun k => xZ (q k) aeJ z i j) atTop
        (𝓝 (xZ g (f ∘ aeJ) z i j)) := by
    rw [nVm g f hf z i j]
    exact q6.nU7
      (E := T (aeJ z))
      (q6.aGB (n := 2) g f (aeJ z))
      (auC.inner (aeJ z))
      (fun k => (q k).inner (aeJ z))
      (fun v w => g.symm _ _ _) (fun k => (q k).symm _) hd
      (fun k => hbound k (aeJ z)) _ _
  have hpoint (z : aW) :
      Tendsto (fun k => a3S (q k) id z) atTop
        (𝓝 (a3S g f z)) := by
    have hdet := ((hcoef z 0 0).mul (hcoef z 1 1)).sub
      ((hcoef z 0 1).mul (hcoef z 1 0))
    simpa only [a3S, abV, Function.id_comp,
      Matrix.det_fin_two] using
      ((show Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) from
        tendsto_const_nhds).max hdet).sqrt
  have hdom (k : ℕ) (z : aW) :
      a3S (q k) id z ≤
        bBX g f z + 2 * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
    have hdiag (i : Fin 2) : xZ (q k) aeJ z i i ≤
        xZ g (f ∘ aeJ) z i i +
          (2 * ((k : ℝ) + 1)⁻¹) * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
      have h := (hbound k (aeJ z)
        (mfderiv (𝓡 2) (𝓡 2) aeJ z
          (EuclideanSpace.basisFun (Fin 2) ℝ i))).2
      rw [d3L, d3w,
        real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one,
        one_pow, mul_one, ← nVm g f hf z i i] at h
      exact h
    have zQ : bBX (q k) id z ≤
        bBX g f z +
          (2 * ((k : ℝ) + 1)⁻¹) * (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
      simp only [bBX, Function.id_comp, agl,
        Matrix.trace_fin_two]
      linarith [hdiag 0, hdiag 1]
    have hk : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by have h := Nat.cast_nonneg (α := ℝ) k; linarith)
    calc
      _ ≤ bBX (q k) id z := fDD _ _ _
      _ ≤ _ := zQ.trans (by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_right
          (by linarith : 2 * ((k : ℝ) + 1)⁻¹ ≤ 2) (by positivity))
  change Tendsto (fun k => ∫ z : aW, a3S (q k) id z) atTop
    (𝓝 (∫ z : aW, a3S g f z))
  refine tendsto_integral_of_dominated_convergence
    (fun z => bBX g f z + 2 * (16 / (‖z‖ ^ 2 + 4) ^ 2)) ?_ ?_ ?_ ?_
  · intro k
    exact (fDS (q k) id contMDiff_id).aestronglyMeasurable
  · exact (eIi g f hf).add
      (kK3.const_mul 2)
  · intro k
    filter_upwards [] with z
    rw [Real.norm_of_nonneg (show 0 ≤ a3S (q k) id z from
      ckn (q k) (id ∘ aeJ) z)]
    exact hdom k z
  · exact Filter.Eventually.of_forall hpoint
theorem sQv (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qg (𝓡 2) (𝓡 n) 1 f)
    (eta : ℝ) (jh : 0 < eta) :
    ∃ q : RiemannianMetric 2 aZ,
      (∀ (p : aZ) (v : T p),
        g.inner (f p) (mfderiv (𝓡 2) (𝓡 n) f p v) (mfderiv (𝓡 2) (𝓡 n) f p v) ≤
          q.inner p v v) ∧ aGY q id < aGY g f + eta := by
  choose q hq using fun k : ℕ => sQn g f hf
    ((k : ℝ) + 1)⁻¹ (by positivity)
  have hbound (k : ℕ) (p : aZ) (v : T p) :
      q6.aGB (n := 2) g f p v v ≤ (q k).inner p v v ∧
      (q k).inner p v v ≤ q6.aGB (n := 2) g f p v v +
        (2 * ((k : ℝ) + 1)⁻¹) * auC.inner p v v := by
    refine ⟨?_, (hq k p v).2⟩
    have hr : 0 ≤ auC.inner p v v := by
      by_cases hv : v = 0
      · simp [hv]
      · exact (auC.pos p v hv).le
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) hr)).trans (hq k p v).1
  have ae3 := (sQu g f hf q hbound).eventually
    (gt_mem_nhds (show aGY g f < aGY g f + eta by linarith))
  obtain ⟨k, hk⟩ := ae3.exists
  exact ⟨q k, fun p v => (hbound k p v).1, hk⟩
theorem sQp
    (huniform : ∀ q : RiemannianMetric 2 aZ,
      ∃ phi : aZ ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ, bEF q phi)
    (g : RiemannianMetric n M) (f : aZ → M)
    (hf : Qg (𝓡 2) (𝓡 n) 1 f) (eta : ℝ) (jh : 0 < eta) :
    ∃ h : aZ → M, Qg (𝓡 2) (𝓡 n) 1 h ∧
      aOV g h < aGY g f + eta ∧
      (aFp h → aFp f) := by
  obtain ⟨q, hbound, aeW⟩ := sQv g f hf eta jh
  obtain ⟨phi, jw⟩ := huniform q
  refine ⟨f ∘ phi, hf.comp (phi.contMDiff.of_le (by simp)), ?_, ?_⟩
  · calc
      _ ≤ aOV q phi := sQs g f hf q phi
        (phi.contMDiff.of_le (by simp)) hbound
      _ = aGY q phi :=
        (kKX q phi
          (phi.contMDiff.of_le (by simp)) jw).symm
      _ = aGY q id := sQl q phi
      _ < _ := aeW
  · exact (sQt f phi.toHomeomorph).mp
end PoincareMT
end
end
section
open Set
noncomputable section
namespace PoincareMT.q6
theorem sJr {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ q δ : ℝ, 0 < q ∧ q ≤ 1 / 4 ∧ 0 < δ ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ δ → A * (q ^ 2) ^ 2 + B * d ^ 2 ≤ q / 2 := by
  let q := min (1 / 4 : ℝ) (1 / (4 * (A + 1)))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have hq1 : q ≤ 1 / 4 := min_le_left _ _
  have hqA : 4 * (A + 1) * q ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (A + 1))).mp
      (min_le_right (1 / 4 : ℝ) (1 / (4 * (A + 1))))
    nlinarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hq3 : q ^ 3 ≤ q := by
    have h := mul_le_mul_of_nonneg_left hq2 hq.le
    nlinarith
  have sJs : A * q ^ 3 ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_left hq3 hA
    nlinarith
  have hAq4 : A * (q ^ 2) ^ 2 ≤ q / 4 := by
    have h := mul_le_mul_of_nonneg_left sJs hq.le
    nlinarith
  let δ := Real.sqrt (q / (4 * (B + 1)))
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have g7h : δ ^ 2 = q / (4 * (B + 1)) := Real.sq_sqrt (by positivity)
  have hBδ : B * δ ^ 2 ≤ q / 4 := by
    rw [g7h, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (B + 1))).mpr
    nlinarith
  refine ⟨q, δ, hq, hq1, hδ, ?_⟩
  intro d hd hdδ
  have c7G := (sq_le_sq₀ hd hδ.le).mpr hdδ
  have h := mul_le_mul_of_nonneg_left c7G hB
  linarith
theorem sJt {q F : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hF : 0 ≤ F) {E : ℝ → ℝ} (hE : 0 ≤ E 1)
    (hmono : MonotoneOn E (Ioc 0 1))
    (hstep : ∀ r ∈ Ioc (0 : ℝ) 1, E (q ^ 2 * r) ≤ q / 2 * E r + F * r) :
    ∀ r ∈ Ioc (0 : ℝ) 1,
      E r ≤ ((E 1 + 2 * F / q) / q) * Real.sqrt r := by
  let K := E 1 + 2 * F / q
  have hK : 0 ≤ K := add_nonneg hE (div_nonneg (mul_nonneg (by norm_num) hF) hq.le)
  have hFK : F ≤ q / 2 * K := by
    dsimp only [K]
    have hcancel : q / 2 * (2 * F / q) = F := by field_simp
    rw [mul_add, hcancel]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) hE)
  have hq2 : q ^ 2 ≤ q := by nlinarith
  have hpow (k : ℕ) : E ((q ^ 2) ^ k) ≤ K * q ^ k := by
    induction k with
    | zero =>
      simpa only [pow_zero, mul_one] using le_add_of_nonneg_right
        (div_nonneg (mul_nonneg (by norm_num) hF) hq.le : 0 ≤ 2 * F / q)
    | succ k ih =>
      have hr : (q ^ 2) ^ k ∈ Ioc (0 : ℝ) 1 :=
        ⟨pow_pos (sq_pos_of_pos hq) _, pow_le_one₀ (sq_nonneg q) (by nlinarith)⟩
      have hqp : (q ^ 2) ^ k ≤ q ^ k := pow_le_pow_left₀ (sq_nonneg q) hq2 k
      calc
        E ((q ^ 2) ^ (k + 1)) = E (q ^ 2 * (q ^ 2) ^ k) :=
          congrArg E (pow_succ' _ _)
        _ ≤ q / 2 * E ((q ^ 2) ^ k) + F * (q ^ 2) ^ k := hstep _ hr
        _ ≤ q / 2 * (K * q ^ k) + F * q ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by positivity))
            (mul_le_mul_of_nonneg_left hqp hF)
        _ ≤ q / 2 * (K * q ^ k) + (q / 2 * K) * q ^ k :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hFK (pow_nonneg hq.le _))
        _ = K * q ^ (k + 1) := by rw [pow_succ]; ring
  intro r hr
  obtain ⟨k, gmz, kK7⟩ := exists_nat_pow_near_of_lt_one hr.1 hr.2
    (sq_pos_of_pos hq) (by nlinarith : q ^ 2 < 1)
  have aOh : (q ^ 2) ^ k ∈ Ioc (0 : ℝ) 1 :=
    ⟨pow_pos (sq_pos_of_pos hq) _, pow_le_one₀ (sq_nonneg q) (by nlinarith)⟩
  have hs : q ^ (k + 1) < Real.sqrt r := by
    have he : (q ^ (k + 1)) ^ 2 = (q ^ 2) ^ (k + 1) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    have h := Real.sqrt_lt_sqrt (sq_nonneg (q ^ (k + 1))) (he.trans_lt gmz)
    rwa [Real.sqrt_sq (pow_nonneg hq.le _)] at h
  have hqp : q ^ k ≤ Real.sqrt r / q := by
    apply (le_div_iff₀ hq).mpr
    simpa only [pow_succ, mul_comm] using hs.le
  calc
    E r ≤ E ((q ^ 2) ^ k) := hmono hr aOh kK7
    _ ≤ K * q ^ k := hpow k
    _ ≤ K * (Real.sqrt r / q) := mul_le_mul_of_nonneg_left hqp hK
    _ = _ := by dsimp only [K]; ring
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
lemma g7y (D : aO g)
    (x : M) (K : ℝ)
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = K)
    (u v : Qb (𝓡 n) x) :
    D.jW x u v u v =
      K * (g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2) := by
  rw [D.g7z]
  by_cases acN : g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 = 0
  · simp only [acN, mul_zero]
  · rw [hsec u v acN]
lemma nPA (D : aO g)
    (x : M) (K : ℝ)
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = K)
    (u v w : Qb (𝓡 n) x) :
    D.jW x u v w v =
      K * (g.inner x u w * g.inner x v v - g.inner x u v * g.inner x w v) := by
  have h := D.g7y x K hsec (u + w) v
  have hu := D.g7y x K hsec u v
  have hw := D.g7y x K hsec w v
  have hsym := D.kIc x v u w
  rw [g.symm x u] at hsym
  change D.jW x u v w v = D.jW x w v u v at hsym
  simp only [D.ceb, D.cx2,
    map_add, add_apply, g.symm x w u] at h
  nlinarith [hu, hw, hsym]
theorem kId (D : aO g)
    (x : M) (K : ℝ)
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = K)
    (u v w z : Qb (𝓡 n) x) :
    D.jW x u v w z =
      K * (g.inner x u w * g.inner x v z - g.inner x v w * g.inner x u z) := by
  have h := D.nPB x u v z w
  simp only [D.nPA x K hsec,
    map_add, add_apply, g.symm x z v, g.symm x z u, g.symm x v u,
    g.symm x w u, g.symm x w v] at h
  nlinarith
theorem sBe (D : aO g)
    (x : M) (K : ℝ)
    (hsec : ∀ u v : Qb (𝓡 n) x,
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = K)
    (v u : Qb (𝓡 n) x) :
    D.emY x v u =
      K • (g.inner x v v • u - g.inner x u v • v) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change D.jW x u v w v = g.inner x
    (K • (g.inner x v v • u - g.inner x u v • v)) w
  rw [D.nPA x K hsec]
  simp only [map_smul, smul_apply, map_sub, sub_apply, smul_eq_mul, g.symm x v w]
  ring
end PoincareMT.aO
end
