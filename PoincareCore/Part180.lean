/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousMap.Sigma
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Perfect
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Lifting
import PoincareCore.Part176
import PoincareCore.Part177
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => OpenPartialHomeomorph
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => NormedSpace
local notation:max "Qg" => TangentBundle
local notation:max "Qh" => IsManifold
local notation:max "Qi" => TangentSpace
local notation:max "Qj" => ContMDiffOn
local notation:max "Qk" => ContMDiff
local notation:max "Ql" => ChartedSpace
local notation:max "Qm" => Continuous
local notation:max "Qn" => HasCompactSupport
local notation:max "Qo" => LocallyPathConnectedSpace
local notation:max "Qp" => ConnectedSpace
local notation:max "Qq" => ContMDiffAt
local notation:max "Qr" => ContinuousAt
local notation:max "Qs" => LocallyConnectedSpace
local notation:max "Qt" => SimplyConnectedSpace
local notation:max "Qu" => DecidableEq
local notation:max "Qv" => ContDiff
local notation:max "Qw" => ContinuousOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qb M] [T2Space M] [SecondCountableTopology M]
  [Ql lQ M] [Qh (𝓡 3) ∞ M]
theorem sGq (g : RiemannianMetric 3 M)
    (hcompact : Qe (univ : Set M)) (γ₀ : yW (M := M))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ U : Set (yW (M := M)), IsOpen U ∧ γ₀ ∈ U ∧
      ∀ γ ∈ U,
        (∀ D : aok g γ₀, (∀ z : q9, D.map z = γ₀ z) →
          ∃ E : aok g γ,
            (∀ z : q9, E.map z = γ z) ∧ E.area < D.area + epsilon) ∧
        (∀ D : aok g γ, (∀ z : q9, D.map z = γ z) →
          ∃ E : aok g γ₀,
            (∀ z : q9, E.map z = γ₀ z) ∧ E.area < D.area + epsilon) := by
  obtain ⟨V, L, hV, hγ₀, hL, uj⟩ := sGr g γ₀
  obtain ⟨delta, hdelta, ad6⟩ :=
    nRl g hcompact (add_nonneg hL hL) hepsilon
  obtain ⟨W, hW, sGs, lZ⟩ := nRB g γ₀ hdelta
  refine ⟨V ∩ W, hV.inter hW, ⟨hγ₀, sGs⟩, ?_⟩
  intro γ hγ
  constructor
  · exact ad6 γ₀ γ (lZ γ hγ.2) (add_le_add (uj γ hγ.1) (uj γ₀ hγ₀))
  · apply ad6 γ γ₀ _ (add_le_add (uj γ₀ hγ₀) (uj γ hγ.1))
    intro z
    have hsymm : g.edist (γ₀ z) (γ z) = g.edist (γ z) (γ₀ z) := by
      let : Bundle.RiemannianBundle (Qi (𝓡 3) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_comm
    rw [hsymm]
    exact lZ γ hγ.2 z
theorem sGn
    (g : RiemannianMetric 3 M) (hcompact : Qe (univ : Set M))
    (iJ : ∀ γ : yW (M := M), a9Q γ →
      ∀ epsilon : ℝ, 0 < epsilon → ∃ D : aok g γ,
        (∀ z : q9, D.map z = γ z) ∧ D.area < als g γ + epsilon) :
    Qw (fun γ : yW (M := M) => als g γ)
      {γ | a9Q γ} := by
  intro γ₀ hγ₀
  apply Metric.continuousWithinAt_iff'.mpr
  intro epsilon hepsilon
  have hh : 0 < epsilon / 2 := half_pos hepsilon
  obtain ⟨U, hU, sGt, ad6⟩ := sGq
    g hcompact γ₀ hh
  obtain ⟨D₀, hD₀, aeXi⟩ := iJ γ₀ hγ₀ (epsilon / 2) hh
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds sGt), self_mem_nhdsWithin]
    with γ hγU hγ
  obtain ⟨D, hD, gma⟩ := iJ γ hγ (epsilon / 2) hh
  obtain ⟨E, _, hE⟩ := (ad6 γ hγU).1 D₀ hD₀
  obtain ⟨E₀, _, hE₀⟩ := (ad6 γ hγU).2 D hD
  have j4 := dMF g γ E
  have jG := dMF g γ₀ E₀
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal Manifold
open Poincare.Analysis.Sobolev Poincare.Analysis.Sobolev.Weak
noncomputable section
namespace PoincareMT.q6
theorem nWo
    {center : aW} {R : ℝ} (hR : 0 < R) {phi : aW → ℝ}
    (jw : Qv ℝ ∞ phi) (hc : Qn phi)
    (hs : tsupport phi ⊆ Metric.ball center R) :
    (∫ x, phi x ^ 2) ≤ 4 * R ^ 2 *
      ∫ x, ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  let X (x : aW) := x 0 - center 0
  let L : aW →L[ℝ] ℝ := EuclideanSpace.proj 0
  let D (i : Fin 2) (x : aW) := fderiv ℝ phi x (EuclideanSpace.single i 1)
  let J (x : aW) := ∑ i : Fin 2, D i x ^ 2
  have hX : Qv ℝ ∞ X := by
    exact L.contDiff.sub contDiff_const
  have hDX (x : aW) : fderiv ℝ X x (EuclideanSpace.single 0 1) = 1 := by
    have hd : HasFDerivAt X L x := L.hasFDerivAt.sub_const (center 0)
    rw [hd.fderiv]
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1
    simp
  have hD2 (x : aW) :
      fderiv ℝ (fun y => phi y ^ 2) x (EuclideanSpace.single 0 1) = 2 * phi x * D 0 x := by
    rw [((jw.differentiable (by simp) x).hasFDerivAt.pow 2).fderiv]
    simp [D, smul_apply]
  have hc2 : Qn (fun x => phi x ^ 2) := hc.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) phi)
  have hDI (i : Fin 2) : Integrable (fun x => D i x ^ 2) := by
    have hd : Continuous (D i) := (jw.continuous_fderiv (by simp)).clm_apply
      (continuous_const : Qm (fun _ : aW => EuclideanSpace.single i (1 : ℝ)))
    have hdc : Qn (D i) := hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hsq : Qm (fun x => D i x ^ 2) := hd.pow 2
    have g9T : Qn (fun x => D i x ^ 2) :=
      hdc.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) (D i))
    exact hsq.integrable_of_hasCompactSupport g9T
  have hJI : Integrable J := integrable_finsetSum _ fun i _ => hDI i
  have hI : Integrable (fun x => phi x ^ 2) :=
    (jw.continuous.pow 2).integrable_of_hasCompactSupport hc2
  have mD : Integrable (fun x => X x * (2 * phi x * D 0 x)) :=
    ((hX.continuous.mul ((continuous_const.mul jw.continuous).mul
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const))
      )).integrable_of_hasCompactSupport ((hc.mul_left.mul_right).mul_left)
  have aqU : (∫ x, X x * (2 * phi x * D 0 x)) = -(∫ x, phi x ^ 2) := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := X) (g := fun x => phi x ^ 2) (v := EuclideanSpace.single 0 1)
      (by simpa only [hDX, one_mul] using hI)
      (by simpa only [hD2] using mD)
      ((hX.continuous.mul (jw.continuous.pow 2)).integrable_of_hasCompactSupport hc2.mul_left)
      (fun x _ => hX.differentiable (by simp) x)
      (fun x _ => (jw.pow 2).differentiable (by simp) x)
    simpa only [hDX, hD2, one_mul] using h
  have hpoint (x : aW) :
      -(X x * (2 * phi x * D 0 x)) ≤ (1 / 2 : ℝ) * phi x ^ 2 + 2 * R ^ 2 * J x := by
    have hj0 : 0 ≤ J x := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hj : D 0 x ^ 2 ≤ J x :=
      Finset.single_le_sum (fun i _ => sq_nonneg (D i x)) (Finset.mem_univ 0)
    by_cases hp : phi x = 0
    · simp only [hp, mul_zero, zero_mul, neg_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
      positivity
    have hx : x ∈ Metric.ball center R := hs (subset_tsupport phi hp)
    have hdist : ‖x - center‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have jU : |X x| ≤ ‖x - center‖ := by
      change |(x - center) 0| ≤ ‖x - center‖
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - center) (0 : Fin 2)
    have hX2 : X x ^ 2 ≤ R ^ 2 := by nlinarith [sq_abs (X x), abs_nonneg (X x)]
    have hbound : (-(X x * phi x * D 0 x)) ^ 2 ≤
        ((1 / 2 : ℝ) * phi x ^ 2) * (2 * R ^ 2 * J x) := by
      have ha := mul_le_mul_of_nonneg_left hX2
        (by positivity : 0 ≤ phi x ^ 2 * D 0 x ^ 2)
      have hb := mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ R ^ 2 * phi x ^ 2)
      nlinarith
    have hy := two_mul_le_add_of_sq_le_mul (by positivity : 0 ≤ (1 / 2 : ℝ) * phi x ^ 2)
      (by positivity : 0 ≤ 2 * R ^ 2 * J x) hbound
    nlinarith
  have hbound := integral_mono mD.neg
    ((hI.const_mul (1 / 2 : ℝ)).add (hJI.const_mul (2 * R ^ 2))) hpoint
  simp only [Pi.neg_apply, Pi.add_apply] at hbound
  rw [integral_neg, aqU, neg_neg, integral_add (hI.const_mul (1 / 2 : ℝ))
    (hJI.const_mul (2 * R ^ 2)), integral_const_mul, integral_const_mul] at hbound
  change (∫ x, phi x ^ 2) ≤ 4 * R ^ 2 * ∫ x, J x
  linarith
theorem sT8
    {center : aW} {R : ℝ} (hR : 0 < R) {phi W : aW → ℝ}
    (jw : Qv ℝ ∞ phi) (hc : Qn phi)
    (hs : tsupport phi ⊆ Metric.ball center R)
    (hW : ∀ x ∈ tsupport phi, 1 ≤ W x)
    (hI : Integrable (fun x => W x *
      ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2)) :
    (∫ x, phi x ^ 2) ≤ 4 * R ^ 2 *
      ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  let D (i : Fin 2) (x : aW) := fderiv ℝ phi x (EuclideanSpace.single i 1)
  have hd (i : Fin 2) : Qm (D i) :=
    (jw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc (i : Fin 2) : Qn (D i) :=
    hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
  have hdi (i : Fin 2) : Integrable (fun x => D i x ^ 2) := by
    have hsq : Qm (fun x => D i x ^ 2) := (hd i).pow 2
    exact hsq.integrable_of_hasCompactSupport ((hdc i).of_isClosed_subset
      (isClosed_tsupport _)
      (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) (D i)))
  apply (nWo hR jw hc hs).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono (integrable_finsetSum _ fun i _ => hdi i) hI
  intro x
  change (∑ i : Fin 2, D i x ^ 2) ≤ W x * ∑ i : Fin 2, D i x ^ 2
  by_cases hx : x ∈ tsupport phi
  · exact le_mul_of_one_le_left (Finset.sum_nonneg fun i _ => sq_nonneg _) (hW x hx)
  · have hzero (i : Fin 2) : D i x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h))
    simp only [hzero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, le_refl]
theorem sT9
    {center : aW} {R nu C0 A : ℝ} (hR : 0 < R) (hnu : 0 < nu)
    (hC0 : 0 ≤ C0) {phi H W : aW → ℝ}
    (jw : Qv ℝ ∞ phi) (hc : Qn phi)
    (hs : tsupport phi ⊆ Metric.ball center R)
    (hW : ∀ x ∈ tsupport phi, 1 ≤ W x)
    (hI : Integrable (fun x => W x *
      ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2))
    (aoS : nu / 2 * (∫ x, H x * phi x ^ 2) ≤ C0 * (∫ x, phi x ^ 2) +
      A * ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) :
    (∫ x, H x * phi x ^ 2) ≤ ((8 * C0 * R ^ 2 + 2 * A) / nu) *
      ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  have h := mul_le_mul_of_nonneg_left
    (sT8 hR jw hc hs hW hI) hC0
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hnu).mpr
  nlinarith
set_option maxHeartbeats 600000 in
theorem sUa
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (b : M) {alpha : ℝ} (ha : 1 ≤ alpha)
    (center : aW) {R : ℝ} (hR : 0 ≤ R)
    (u0 : EuclideanSpace ℝ (Fin n)) (radius : ℝ)
    (hrange : closedBall u0 radius ⊆ (extChartAt (𝓡 n) b).target) :
    ∃ nu C C0 : ℝ, 0 < nu ∧ 0 < C ∧ 0 ≤ C0 ∧
      ∀ x ∈ closedBall center R ×ˢ closedBall u0 radius,
      ∀ q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        let H := (1 + ‖q‖ ^ 2) ^ alpha
        let W := (1 + ‖q‖ ^ 2) ^ (alpha - 1)
        nu * H - C0 ≤ aZp g b alpha x q q ∧
          ‖aZp g b alpha x q‖ ^ 2 ≤ C ^ 2 * H * W ∧
          ‖bsB g b alpha x q‖ ≤ C * H := by
  obtain ⟨nu, C, hnu, hC, hb⟩ := nWh g b ha center hR u0 radius hrange
  refine ⟨nu / 2, 2 * C, nu * (2 : ℝ) ^ alpha, by positivity, by positivity,
    by positivity, fun x hx q => ?_⟩
  let Q := 1 + ‖q‖ ^ 2
  let W := Q ^ (alpha - 1)
  let H := Q ^ alpha
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQ1 : 1 ≤ Q := by dsimp [Q]; nlinarith [sq_nonneg ‖q‖]
  have hW : 1 ≤ W := Real.one_le_rpow hQ1 (by linarith)
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hH0 : 0 ≤ H := Real.rpow_nonneg hQ.le _
  have aoK : H = W * Q := by
    dsimp only [H, W]
    calc
      Q ^ alpha = Q ^ (alpha - 1 + 1) := by congr 1; ring
      _ = Q ^ (alpha - 1) * Q ^ (1 : ℝ) := Real.rpow_add hQ _ _
      _ = _ := by rw [Real.rpow_one]
  have hF0 : aZp g b alpha x 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    simp [aZp, bVX]
  have hS0 : bsB g b alpha x 0 = 0 := by
    ext w
    simp [bsB, dM5]
  have hmono : nu * (W + 1) * ‖q‖ ^ 2 ≤ aZp g b alpha x q q := by
    simpa only [hF0, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.one_rpow] using (hb x hx).1 q 0
  have hF : ‖aZp g b alpha x q‖ ≤ C * (W + 1) * ‖q‖ := by
    simpa only [hF0, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.one_rpow] using (hb x hx).2.1 q 0
  have hFn : ‖aZp g b alpha x q‖ ≤ 2 * C * W * ‖q‖ :=
    hF.trans (by
      nlinarith [mul_nonneg (mul_nonneg hC.le (norm_nonneg q)) (sub_nonneg.mpr hW)])
  have hS : ‖bsB g b alpha x q‖ ≤
      C * (Q ^ (alpha - 1 / 2) + 1) * ‖q‖ := by
    simpa only [hS0, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
      Real.one_rpow] using (hb x hx).2.2.1 q 0
  refine ⟨?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ aZp g b alpha x q q :=
      (show 0 ≤ nu * (W + 1) * ‖q‖ ^ 2 by positivity).trans hmono
    by_cases hq : ‖q‖ ^ 2 ≤ 1
    · have hH : H ≤ (2 : ℝ) ^ alpha := Real.rpow_le_rpow hQ.le
        (by dsimp [Q]; linarith) (by linarith)
      have hm := mul_le_mul_of_nonneg_left hH hnu.le
      change nu / 2 * H - nu * (2 : ℝ) ^ alpha ≤ _
      nlinarith [mul_nonneg hnu.le hH0]
    · have hq' : Q ≤ 2 * ‖q‖ ^ 2 := by dsimp [Q]; linarith
      have ht : H ≤ 2 * W * ‖q‖ ^ 2 := by
        rw [aoK]
        exact (mul_le_mul_of_nonneg_left hq' hW0).trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left ht hnu.le
      have hpow : 0 ≤ nu * (2 : ℝ) ^ alpha := by positivity
      change nu / 2 * H - nu * (2 : ℝ) ^ alpha ≤ _
      nlinarith [show 0 ≤ nu * ‖q‖ ^ 2 by positivity]
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hFn 2
    have aiL : W ^ 2 * ‖q‖ ^ 2 ≤ H * W := by
      rw [aoK]
      dsimp only [Q]
      nlinarith [sq_nonneg W]
    have hm := mul_le_mul_of_nonneg_left aiL (sq_nonneg (2 * C))
    change _ ≤ (2 * C) ^ 2 * H * W
    nlinarith
  · have hp : 1 ≤ Q ^ (alpha - 1 / 2) := Real.one_le_rpow hQ1 (by linarith)
    have yT : ‖q‖ ≤ Real.sqrt Q := by
      have hs := Real.sq_sqrt hQ.le
      have hz := Real.sqrt_nonneg Q
      dsimp only [Q] at hs
      nlinarith [norm_nonneg q]
    have he : Q ^ (alpha - 1 / 2) * Real.sqrt Q = H := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hQ]
      congr 1
      ring
    have hm := mul_le_mul_of_nonneg_left yT (Real.rpow_nonneg hQ.le (alpha - 1 / 2))
    rw [he] at hm
    have hS' := hS.trans (show C * (Q ^ (alpha - 1 / 2) + 1) * ‖q‖ ≤
        2 * C * (Q ^ (alpha - 1 / 2) * ‖q‖) by
      nlinarith [mul_nonneg (mul_nonneg hC.le (norm_nonneg q)) (sub_nonneg.mpr hp)])
    exact hS'.trans (mul_le_mul_of_nonneg_left hm (by positivity))
set_option maxHeartbeats 1200000 in
private theorem sUb
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → EuclideanSpace ℝ (Fin n)}
    {V : Fin 2 → aW → EuclideanSpace ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha)
    {r nu C C0 delta : ℝ} (hrR : r < R) (hnu : 0 < nu) (hC : 0 ≤ C) (hC0 : 0 ≤ C0)
    (_hdelta : 0 ≤ delta) (cQ : C * delta ≤ nu / 4)
    (aE5 : ∀ x ∈ ball center r, ‖u x - u center‖ ≤ delta)
    (hcoeff : ∀ x ∈ ball center r,
      let q := (V 0 x, V 1 x)
      let H := (1 + ‖q‖ ^ 2) ^ alpha
      let W := (1 + ‖q‖ ^ 2) ^ (alpha - 1)
      nu * H - C0 ≤ aZp g b alpha (x, u x) q q ∧
        ‖aZp g b alpha (x, u x) q‖ ^ 2 ≤ C ^ 2 * H * W ∧
        ‖bsB g b alpha (x, u x) q‖ ≤ C * H)
    {phi : aW → ℝ} (hp : ContDiff ℝ ∞ phi) (hpc : HasCompactSupport phi)
    (hps : tsupport phi ⊆ ball center r) :
    let H := (ball center r).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha)
    let W := (ball center r).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1))
    Integrable (fun x => W x * ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) ∧
      nu / 2 * (∫ x, H x * phi x ^ 2) ≤ C0 * (∫ x, phi x ^ 2) +
        (4 * C ^ 2 * delta ^ 2 / nu) *
          ∫ x, W x * ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  let O := ball center r
  let pp := ENNReal.ofReal (2 * alpha)
  let qq := ENNReal.ofReal (2 * alpha / (2 * alpha - 1))
  have hp0 : 0 < 2 * alpha := by linarith
  have hd0 : 0 < 2 * alpha - 1 := by linarith
  have hpp : 1 ≤ pp := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (by linarith : 1 ≤ 2 * alpha)
  have hqq : 1 ≤ qq := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      ((le_div_iff₀ hd0).mpr (by linarith : 1 * (2 * alpha - 1) ≤ 2 * alpha))
  let : ENNReal.HolderConjugate qq pp := ENNReal.HolderTriple.of_toReal (by
    simp only [qq, pp, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (div_pos hp0 hd0).le]
    exact ⟨by field_simp; ring, div_pos hp0 hd0, hp0⟩)
  let q (x : aW) := (V 0 x, V 1 x)
  let H := O.indicator (fun x => (1 + ‖q x‖ ^ 2) ^ alpha)
  let W := O.indicator (fun x => (1 + ‖q x‖ ^ 2) ^ (alpha - 1))
  let F (a : Fin n) (i : Fin 2) := O.indicator (S.asX a i)
  let source (a : Fin n) := O.indicator (S.bHV a)
  obtain ⟨oF, _, _, _, alb, j8⟩ := jiE (by linarith : 1 < 2 * alpha)
    hrR S.a8N S.bHT S.bgN S.aUg
  let U (a : Fin n) (x : aW) := oF x * (u x a - u center a)
  let DU (a : Fin n) (i : Fin 2) (x : aW) := oF x * V i x a +
    fderiv ℝ oF x (EuclideanSpace.single i 1) * (u x a - u center a)
  have hU (a : Fin n) (x : aW) (hx : x ∈ O) : U a x = (u x - u center) a := by
    simp only [U, (alb x hx).1, one_mul, PiLp.sub_apply]
  have hDU (a : Fin n) (i : Fin 2) (x : aW) (hx : x ∈ O) : DU a i x = V i x a := by
    simp only [DU, (alb x hx).1, (alb x hx).2, zero_apply, one_mul, zero_mul, add_zero]
  obtain ⟨fEI, axH⟩ := S.jiD ha
  have hF (a : Fin n) (i : Fin 2) : MemLp (F a i) qq volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr
      ((fEI a i).mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl))
  have hsource (a : Fin n) : Integrable (source a) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((axH a).mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl))
  obtain ⟨g9U, kNo⟩ := S.nWm ha
  have hHI : Integrable H := (integrable_indicator_iff measurableSet_ball).mpr
    (kNo.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl))
  have dkp : MemLp W (ENNReal.ofReal alpha / ENNReal.ofReal (alpha - 1)) volume :=
    (memLp_indicator_iff_restrict measurableSet_ball).mpr
      (g9U.mono_measure (Measure.restrict_mono (ball_subset_ball hrR.le) le_rfl))
  have hWI : Integrable W := hHI.mono' dkp.1 (MeasureTheory.ae_of_all volume fun x => by
    by_cases hx : x ∈ O
    · simp only [W, H, indicator_of_mem hx, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + ‖q x‖ ^ 2) _)]
      exact Real.rpow_le_rpow_of_exponent_le
        (by nlinarith [sq_nonneg ‖q x‖]) (by linarith)
    · simp only [W, H, indicator_of_notMem hx, norm_zero, le_refl])
  have mD (x : aW) : (∑ a, ∑ i, F a i x * U a x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 ≤ C ^ 2 * delta ^ 2 * H x * W x *
        ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    by_cases hx : x ∈ O
    · let d (i : Fin 2) := fderiv ℝ phi x (EuclideanSpace.single i 1)
      let w := u x - u center
      let v := (d 0 • w, d 1 • w)
      let A := aZp g b alpha (x, u x) (q x)
      have hpair : (∑ a, ∑ i, F a i x * U a x * d i) = A v := by
        rw [S.jiB]
        apply Finset.sum_congr rfl
        intro a _
        simp only [F, indicator_of_mem hx, hU a x hx, Fin.sum_univ_two, v,
          PiLp.smul_apply, smul_eq_mul, w]
        ring
      have hv : ‖v‖ ^ 2 ≤ delta ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
        rw [Prod.norm_def]
        have hnorm (i : Fin 2) : ‖d i • w‖ ^ 2 ≤ delta ^ 2 * (d 0 ^ 2 + d 1 ^ 2) := by
          have ho := pow_le_pow_left₀ (norm_nonneg w) (aE5 x hx) 2
          have hi : d i ^ 2 ≤ d 0 ^ 2 + d 1 ^ 2 := by
            fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1)]
          simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          nlinarith [mul_le_mul_of_nonneg_left ho (sq_nonneg (d i)),
            mul_le_mul_of_nonneg_left hi (sq_nonneg delta)]
        rcases le_total ‖d 0 • w‖ ‖d 1 • w‖ with hle | hle
        · rw [max_eq_right hle]; exact hnorm 1
        · rw [max_eq_left hle]; exact hnorm 0
      have ha' := pow_le_pow_left₀ (norm_nonneg (A v)) (A.le_opNorm v) 2
      have hm := mul_le_mul (hcoeff x hx).2.1 hv (sq_nonneg _) (by positivity)
      rw [hpair]
      simp only [H, W, indicator_of_mem hx, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow] at ha'
      dsimp only [d, q, A] at hm ha'
      nlinarith
    · simp only [F, H, W, indicator_of_notMem hx, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0), le_refl]
  have atg (x : aW) : nu * H x - C0 ≤ ∑ a, ∑ i, F a i x * DU a i x := by
    by_cases hx : x ∈ O
    · simp only [H, F, indicator_of_mem hx, hDU _ _ x hx]
      exact (hcoeff x hx).1.trans_eq (by
        rw [S.jiB]
        simp only [Fin.sum_univ_two])
    · simp only [H, F, indicator_of_notMem hx, zero_mul, mul_zero,
        Finset.sum_const_zero, zero_sub]
      exact neg_nonpos.mpr hC0
  have fEJ (x : aW) : (∑ a, source a x * U a x) ≤ C * delta * H x := by
    by_cases hx : x ∈ O
    · simp only [source, H, indicator_of_mem hx, hU _ x hx]
      rw [← S.kM6]
      have hn := (bsB g b alpha (x, u x) (q x)).le_opNorm (u x - u center)
      have hm := mul_le_mul (hcoeff x hx).2.2 (aE5 x hx) (norm_nonneg _) (by positivity)
      change _ ≤ _ at hm
      exact (le_abs_self _).trans (hn.trans hm) |>.trans_eq (by ring)
    · simp only [source, H, indicator_of_notMem hx, zero_mul, Finset.sum_const_zero,
        mul_zero, le_refl]
  have kM9 : HasCompactSupport (fun x => phi x ^ 2) := hpc.of_isClosed_subset
    (isClosed_tsupport _) (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) phi)
  have cYv : MemLp (fun x => phi x ^ 2) ⊤ volume :=
    (hp.continuous.pow 2).memLp_of_hasCompactSupport kM9
  have hJ : MemLp (fun x => ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) ⊤ volume := by
    apply memLp_finsetSum
    intro i _
    have hd := (hp.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    exact (hd.pow 2).memLp_of_hasCompactSupport
      ((hpc.fderiv_apply (𝕜 := ℝ) _).of_isClosed_subset (isClosed_tsupport _)
        (tsupport_comp_subset (g := fun t : ℝ => t ^ 2) (by simp) _))
  have gnB := memLp_one_iff_integrable.mp (hJ.mul' (memLp_one_iff_integrable.mpr hWI))
  refine ⟨gnB, ?_⟩
  exact nWn hpp ENNReal.ofReal_ne_top hqq isOpen_ball hnu cQ
    (fun x => indicator_nonneg (fun y _ => by positivity) x)
    (fun x => indicator_nonneg (fun y _ => by positivity) x)
    hF hsource (fun a => (j8 a).1) (fun a i => ((j8 a).2.2.2 i).1)
    (fun a i => ((j8 a).2.2.2 i).2) hp hpc hps
    (fun a phi jw hc hs => S.gnq ha hrR.le a jw hc hs)
    atg fEJ mD
    (memLp_one_iff_integrable.mp (cYv.mul' (memLp_one_iff_integrable.mpr hHI))) gnB
set_option maxHeartbeats 800000 in
theorem aRJ.kNa
    {n : ℕ} {M : Type*} [Qb M]
    [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
    {u : aW → Qa ℝ (Fin n)}
    {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
    (S : aRJ g b alpha u V center R) (ha : 1 ≤ alpha)
    {kappa : ℝ} (aaS : 0 < kappa) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ phi : aW → ℝ,
      Qv ℝ ∞ phi → Qn phi → tsupport phi ⊆ ball center r →
      (∫ x in ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha * phi x ^ 2) ≤
        kappa * ∫ x in ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1) *
          ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
  classical
  obtain ⟨radius, _, _, hrad, _, _, hrange, _, cri⟩ := S.nWj
  obtain ⟨nu, C, C0, hnu, hC, hC0, hvalue⟩ :=
    sUa g b ha center S.radius_pos.le (u center) radius hrange
  let T := (8 * C0 + 8 * C ^ 2 / nu) / nu
  have ht : Tendsto (fun t : ℝ => T * t ^ 2) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => T * t ^ 2) by fun_prop
      ).continuousAt (x := 0)
  have ht' : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun t : ℝ => C * t) by fun_prop
      ).continuousAt (x := 0)
  obtain ⟨eps, oQ, he⟩ := Metric.eventually_nhds_iff.mp
    ((ht.eventually (eventually_lt_nhds aaS)).and
      (ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < nu / 4 by positivity))))
  let delta := eps / 2
  have hdelta : 0 < delta := half_pos oQ
  have hd : dist delta 0 < eps := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hdelta]
    exact half_lt_self oQ
  have hds := he hd
  obtain ⟨rho, jD, atx, gnu⟩ := cri delta hdelta
  let r := min rho delta
  have hr : 0 < r := lt_min jD hdelta
  have hrR : r < R := (min_le_left _ _).trans_lt atx
  have aE5 (x : aW) (hx : x ∈ ball center r) : ‖u x - u center‖ ≤ delta := by
    have hu := gnu (closedBall_subset_closedBall (min_le_left rho delta)
      (ball_subset_closedBall hx))
    exact (show ‖u x - u center‖ < min delta (radius / 2) by
      simpa only [mem_ball, dist_eq_norm] using hu).le.trans (min_le_left _ _)
  have hbase (x : aW) (hx : x ∈ ball center r) :
      (x, u x) ∈ closedBall center R ×ˢ closedBall (u center) radius := by
    refine ⟨closedBall_subset_closedBall hrR.le (ball_subset_closedBall hx), ?_⟩
    have hu := gnu (closedBall_subset_closedBall (min_le_left rho delta)
      (ball_subset_closedBall hx))
    exact ball_subset_closedBall (ball_subset_ball
      ((min_le_right delta (radius / 2)).trans (half_le_self hrad.le)) hu)
  refine ⟨r, hr, hrR, fun phi hp hpc hps => ?_⟩
  let H := (ball center r).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha)
  let W := (ball center r).indicator (fun x => (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1))
  obtain ⟨hWI, aQh⟩ := sUb S ha hrR hnu hC.le hC0 hdelta.le hds.2.le
    aE5 (fun x hx => hvalue (x, u x) (hbase x hx) (V 0 x, V 1 x)) hp hpc hps
  have hW (x : aW) (hx : x ∈ tsupport phi) : 1 ≤ W x := by
    rw [show W x = (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1) from
      indicator_of_mem (hps hx) _]
    exact Real.one_le_rpow (by nlinarith [sq_nonneg ‖(V 0 x, V 1 x)‖]) (by linarith)
  have d3Y := sT9 hr hnu hC0 hp hpc hps hW hWI aQh
  have hcoef : (8 * C0 * r ^ 2 + 2 * (4 * C ^ 2 * delta ^ 2 / nu)) / nu ≤ kappa := by
    apply le_trans _ hds.1.le
    apply (div_le_iff₀ hnu).mpr
    have heq : T * delta ^ 2 * nu = (8 * C0 + 8 * C ^ 2 / nu) * delta ^ 2 := by
      dsimp only [T]
      field_simp
    rw [heq]
    have hm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le (min_le_right rho delta) 2) (by positivity : 0 ≤ 8 * C0)
    calc
      _ ≤ 8 * C0 * delta ^ 2 + 2 * (4 * C ^ 2 * delta ^ 2 / nu) :=
        by linarith only [hm]
      _ = _ := by ring
  have hG : 0 ≤ ∫ x, W x * ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := integral_nonneg fun x =>
    mul_nonneg (indicator_nonneg (fun y _ => by positivity) x)
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hfinal := d3Y.trans (mul_le_mul_of_nonneg_right hcoef hG)
  have hHI : (∫ x, H x * phi x ^ 2) =
      ∫ x in ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ alpha * phi x ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ ball center r
    · simp only [H, indicator_of_mem hx]
    · simp only [H, indicator_of_notMem hx, zero_mul]
  have hGI : (∫ x, W x * ∑ i : Fin 2,
      (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2) =
      ∫ x in ball center r, (1 + ‖(V 0 x, V 1 x)‖ ^ 2) ^ (alpha - 1) *
        ∑ i : Fin 2, (fderiv ℝ phi x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ ball center r
    · simp only [W, indicator_of_mem hx]
    · simp only [W, indicator_of_notMem hx, zero_mul]
  rwa [hHI, hGI] at hfinal
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ} {M : Type u} [Qb M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem sSa
    (g : RiemannianMetric n M) {alpha R a C : ℝ} (ha : 1 ≤ alpha) (ha0 : 0 < a)
    (hC : 0 ≤ C) (p : aZ) (b : M)
    (e : M → Qa ℝ (Fin n)) (he : Qk (𝓡 n) (𝓡 n) ∞ e)
    (f : ℕ → aZ → M) (hf : ∀ j, Qk (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (u0 : aW → Qa ℝ (Fin n))
    (hlim : TendstoUniformly (fun j => e ∘ f j ∘ (chartAt aW p).symm) u0 atTop)
    (rho : aZ → ℝ) (jD : Qk (𝓡 2) 𝓘(ℝ) ∞ rho)
    (hrange : ∀ x, rho x ∈ Icc 0 (1 / 2))
    (hsupp : tsupport rho ⊆ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R)
    {K : Set (Qa ℝ (Fin n))} (hK : Convex ℝ K)
    (hKt : K ⊆ (chartAt (Qa ℝ (Fin n)) b).target)
    (jU : ∀ᶠ j in atTop, ∀ x ∈ (chartAt aW p).source ∩
      (chartAt aW p) ⁻¹' Metric.ball ((chartAt aW p) p) R,
      f j x ∈ (chartAt (Qa ℝ (Fin n)) b).source ∧
        e (f j x) = (chartAt (Qa ℝ (Fin n)) b) (f j x) ∧ e (f j x) ∈ K)
    (d7 : ∀ y ∈ K, ∀ v, a * ‖v‖ ^ 2 ≤
      g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y v v)
    (hnorm : ∀ y ∈ K,
      ‖g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y‖ ≤ C)
    (sSc : UniformContinuousOn
      (g.c7 (chartAt (Qa ℝ (Fin n)) b).symm) K) :
    ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (∫ z in Metric.ball ((chartAt aW p) p) R,
        rho ((chartAt aW p).symm z) *
          ‖aWe (e ∘ f j ∘ (chartAt aW p).symm) z -
            aWe (e ∘ f k ∘ (chartAt aW p).symm) z‖ ^
              (2 * alpha)) ≤ eps := by
  let cs := chartAt aW p
  let O := Metric.ball (cs p) R
  let eta := rho ∘ cs.symm
  let m := sInf (bZV g alpha)
  let c0 := (a / 4) ^ alpha
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos (by positivity) _
  have jh : Qv ℝ ∞ eta := contMDiff_iff_contDiff.mp (jD.comp (aTh p))
  have hder : Qm (fun z => ‖fderiv ℝ eta z‖) :=
    (jh.continuous_fderiv (by simp)).norm
  obtain ⟨D0, hD0⟩ := (isCompact_closedBall (cs p) R).bddAbove_image hder.continuousOn
  let D := max D0 0
  have hD : 0 ≤ D := le_max_right _ _
  have j8 (z : aW) (hz : z ∈ O) : ‖fderiv ℝ eta z‖ ≤ D :=
    (hD0 ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).trans (le_max_left _ _)
  have hbase : Qm (fun z : aW => (16 : ℝ) / (‖z‖ ^ 2 + 4) ^ 2) :=
    continuous_const.div₀ (((continuous_norm.pow 2).add continuous_const).pow 2)
      (fun _ => by positivity)
  have sSd : Qm (fun z : aW =>
      (16 / (‖z‖ ^ 2 + 4) ^ 2) ^ (1 - alpha)) :=
    hbase.rpow_const (fun _ => Or.inl (by positivity))
  obtain ⟨L, hL⟩ := (isCompact_closedBall (cs p) R).bddAbove_image sSd.continuousOn
  have aiL (z : aW) (hz : z ∈ O) :
      (16 / (‖z‖ ^ 2 + 4) ^ 2) ^ (1 - alpha) ≤ L :=
    hL ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  let T := fun s : ℝ => (1 + s / a) ^ alpha
  let S := fun s : ℝ => (1 + s) ^ (2 * alpha)
  let Q := fun s : ℝ => T s ^ 2 * S s
  let err := fun s : ℝ => 2 * T s * S s * s * (1 + 2 * C * D ^ 2) ^ alpha * L *
    (volume O).toReal
  have hT : Qm T := (Real.continuous_rpow_const (by linarith : 0 ≤ alpha)).comp
    (continuous_const.add (continuous_id.div_const a))
  have hS : Qm S := (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * alpha)).comp
    (continuous_const.add continuous_id)
  have hQ : Qm Q := (hT.pow 2).mul hS
  have zL : Qm err := (((((continuous_const.mul hT).mul hS).mul continuous_id).mul
    continuous_const).mul continuous_const).mul continuous_const
  have hQ0 : Q 0 = 1 := by simp [Q, T, S]
  have kMR : err 0 = 0 := by simp [err]
  intro eps oQ
  have cQ : ∀ᶠ s in 𝓝 (0 : ℝ), Q s * (2 * m) - 2 * m + err s < c0 * eps / 2 := by
    have h : Qr (fun s => Q s * (2 * m) - 2 * m + err s) 0 :=
      (((hQ.mul continuous_const).sub continuous_const).add zL).continuousAt
    have hval : Q 0 * (2 * m) - 2 * m + err 0 = 0 := by rw [hQ0, kMR]; ring
    exact h (gt_mem_nhds (by
      change Q 0 * (2 * m) - 2 * m + err 0 < c0 * eps / 2
      rw [hval]
      positivity))
  obtain ⟨s, hsmem, cQ⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioi 0).and
    (cQ.filter_mono nhdsWithin_le_nhds)).exists
  have hs : 0 < s := hsmem
  obtain ⟨aeY, aPB, sSe⟩ := (Metric.uniformContinuousOn_iff
    (α := Qa ℝ (Fin n))
    (β := Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)).mp sSc
    (s / 2) (by positivity)
  let delta := aeY / 2
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  have aE5 (y : Qa ℝ (Fin n)) (hy : y ∈ K) (w : Qa ℝ (Fin n))
      (hw : w ∈ K) (hdist : ‖y - w‖ ≤ delta) :
      ‖g.c7 (chartAt (Qa ℝ (Fin n)) b).symm y -
        g.c7 (chartAt (Qa ℝ (Fin n)) b).symm w‖ ≤ s / 2 := by
    have hh : dist y w < aeY := by rw [dist_eq_norm]; dsimp [delta] at hdist; linarith
    exact (dist_eq_norm (g.c7
      (chartAt (Qa ℝ (Fin n)) b).symm y)
      (g.c7 (chartAt (Qa ℝ (Fin n)) b).symm w)) ▸
        (sSe y hy w hw hh).le
  have sSf := Metric.tendstoUniformly_iff.mp hlim (min s delta / 2) (by positivity)
  have sSg : ∀ᶠ j in atTop,
      Q s * aMi g alpha (f j) < Q s * m + c0 * eps / 4 :=
    (zQ.const_mul (Q s)) (gt_mem_nhds (by
      have : 0 < c0 * eps / 4 := by positivity
      linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (jU.and (sSf.and sSg))
  refine ⟨N, fun j hj k hk => ?_⟩
  have lZ (z : aW) (_ : z ∈ O) :
      ‖e (f j (cs.symm z)) - e (f k (cs.symm z))‖ ≤ min s delta := by
    have hdist := dist_triangle (e (f j (cs.symm z))) (u0 z) (e (f k (cs.symm z)))
    have hjz := (hN j hj).2.1 z
    have hkz := (hN k hk).2.1 z
    simp only [Function.comp_apply] at hjz hkz
    rw [dist_comm (e (f j (cs.symm z))) (u0 z)] at hdist
    rw [dist_eq_norm] at hdist
    exact hdist.trans (by linarith)
  have hi := sSh g ha ha0 hC hD hs.le hs p b rho jD hrange hsupp
    e he (f j) (f k) (hf j) (hf k) (hn j) (hn k) hK hKt (hN j hj).1 (hN k hk).1
      d7 hnorm aE5 lZ j8 aiL
  change c0 * _ ≤ Q s * (_ + _) - 2 * m + err s at hi
  have j4 : Q s * (aMi g alpha (f j) +
      aMi g alpha (f k)) - 2 * m + err s < c0 * eps := by
    have hjE := (hN j hj).2.2
    have hkE := (hN k hk).2.2
    nlinarith only [hjE, hkE, cQ]
  exact (mul_le_mul_iff_right₀ hc0).mp (hi.trans j4.le)
set_option maxHeartbeats 1000000 in
theorem sSi [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) (p : aZ) :
    let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
    let cs := chartAt aW p
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (r r0 : ℝ),
      ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ 0 < r ∧ 0 < r0 ∧
      Metric.closedBall (c (f0 p)) r0 ⊆ c.target ∧
      (∀ z ∈ Metric.closedBall (cs p) r,
        f0 (cs.symm z) ∈ c.source ∧ e (f0 (cs.symm z)) = c (f0 (cs.symm z)) ∧
          e (f0 (cs.symm z)) ∈ Metric.ball (c (f0 p)) r0) ∧
      (∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (cs p) r,
        f j (cs.symm z) ∈ c.source ∧ e =ᶠ[𝓝 (f j (cs.symm z))] c ∧
          e (f j (cs.symm z)) ∈ Metric.ball (c (f0 p)) r0) ∧
      ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
        (∫ z in Metric.ball (cs p) r,
          ‖aWe (e ∘ f j ∘ cs.symm) z -
            aWe (e ∘ f k ∘ cs.symm) z‖ ^ (2 * alpha)) ≤ eps := by
  let : UniformSpace M := uniformSpaceOfCompactR1
  let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
  let cs := chartAt aW p
  obtain ⟨e, r0, R, he, hr0, hR, hKt, hlocal, htail⟩ :=
    sSj (n := n) (fun j => ⟨f j, (hf j).continuous⟩) f0 hlim p
  let K := Metric.closedBall (c (f0 p)) r0
  obtain ⟨a, C, ha0, hC, bka, bHU, hB⟩ := cOI g (f0 p)
    (K := K) (isCompact_closedBall _ _) (by
      intro y hy
      rw [extChartAt_target]
      exact ⟨hKt hy, ⟨y, rfl⟩⟩)
  let U : Set aZ := cs.source ∩ cs ⁻¹' Metric.ball (cs p) R
  have hU : IsOpen U := cs.isOpen_inter_preimage Metric.isOpen_ball
  have hpU : p ∈ U := by
    change p ∈ cs.source ∧ cs p ∈ Metric.ball (cs p) R
    exact ⟨mem_chart_source aW p, Metric.mem_ball_self hR⟩
  obtain ⟨b, _, sSk⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) p).mem_iff.mp
    (hU.mem_nhds hpU)
  let rho := fun x : aZ => b x / 2
  have jD : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ rho := b.contMDiff.div_const 2
  have hrange (x : aZ) : rho x ∈ Icc 0 (1 / 2) := by
    dsimp only [rho]
    exact ⟨div_nonneg b.nonneg (by norm_num), div_le_div_of_nonneg_right b.le_one (by norm_num)⟩
  have hsupp : tsupport rho ⊆ U := by
    have hsub : tsupport rho ⊆ tsupport (fun x => b x) :=
      tsupport_mul_subset_left (f := fun x => b x) (g := fun _ => (2 : ℝ)⁻¹)
    exact hsub.trans sSk
  have hcs : Continuous cs.symm := (aTh p).continuous
  have hone : ∀ᶠ z in 𝓝 (cs p), rho (cs.symm z) = 1 / 2 := by
    have ht : Tendsto cs.symm (𝓝 (cs p)) (𝓝 p) := by
      have ht := hcs.tendsto (cs p)
      rw [cs.left_inv (mem_chart_source aW p)] at ht
      exact ht
    have hb := b.eventuallyEq_one.comp_tendsto
      ht
    filter_upwards [hb] with z hz
    change b (cs.symm z) = 1 at hz
    dsimp only [rho]
    rw [hz]
  obtain ⟨r1, hr1, sSl⟩ := Metric.mem_nhds_iff.mp hone
  let r := min R r1 / 2
  have hr : 0 < r := half_pos (lt_min hR hr1)
  have hrR : r < R := by have := min_le_left R r1; dsimp [r]; linarith [lt_min hR hr1]
  have hrr1 : r < r1 := by have := min_le_right R r1; dsimp [r]; linarith [lt_min hR hr1]
  have hinc : Metric.closedBall (cs p) r ⊆ Metric.closedBall (cs p) R :=
    Metric.closedBall_subset_closedBall hrR.le
  have jU : ∀ᶠ j in atTop, ∀ x ∈ U,
      f j x ∈ c.source ∧ e (f j x) = c (f j x) ∧ e (f j x) ∈ K := by
    filter_upwards [htail] with j hj x hx
    have h := hj (cs x) (Metric.ball_subset_closedBall hx.2)
    rw [cs.left_inv hx.1] at h
    exact ⟨h.1, h.2.2.self_of_nhds,
      h.2.2.self_of_nhds.symm ▸ Metric.ball_subset_closedBall h.2.1⟩
  have hfU : TendstoUniformly f f0 atTop := tendstoUniformlyOn_univ.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hlim univ isCompact_univ)
  have heU := (CompactSpace.uniformContinuous_of_continuous he.continuous).comp_tendstoUniformly hfU
  have aqO := sSa g ha ha0 hC p (f0 p) e he f hf hn
    zQ (e ∘ f0 ∘ cs.symm) (heU.comp cs.symm) rho jD hrange hsupp
      (convex_closedBall _ _) hKt jU hB bHU bka
  refine ⟨e, r, r0, he, hr, hr0, hKt, ?_, ?_, ?_⟩
  · intro z hz
    have hh := hlocal z (hinc hz)
    exact ⟨hh.1, hh.2.2.self_of_nhds, hh.2.2.self_of_nhds.symm ▸ hh.2.1⟩
  · filter_upwards [htail] with j hj z hz
    have hh := hj z (hinc hz)
    exact ⟨hh.1, hh.2.2, hh.2.2.self_of_nhds.symm ▸ hh.2.1⟩
  intro eps oQ
  obtain ⟨N, hN⟩ := aqO (eps / 2) (half_pos oQ)
  refine ⟨N, fun j hj k hk => ?_⟩
  let gap := fun z => ‖aWe (e ∘ f j ∘ cs.symm) z -
    aWe (e ∘ f k ∘ cs.symm) z‖ ^ (2 * alpha)
  have hu (l : ℕ) : ContDiff ℝ ∞ (e ∘ f l ∘ cs.symm) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf l).comp (aTh p)))
  have bK4 : Continuous gap := by
    apply (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * alpha)).comp
    apply Continuous.norm
    apply Continuous.sub
    all_goals
      apply Continuous.prodMk
      all_goals
        exact ((hu _).continuous_fderiv (by simp)).clm_apply continuous_const
  have hg : IntegrableOn gap (Metric.ball (cs p) r) :=
    (bK4.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have b4L : Continuous (fun z => rho (cs.symm z) * gap z) :=
    (jD.continuous.comp hcs).mul bK4
  have hw : IntegrableOn (fun z => rho (cs.symm z) * gap z) (Metric.ball (cs p) R) :=
    (b4L.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      Metric.ball_subset_closedBall
  have heq : (1 / 2 : ℝ) * (∫ z in Metric.ball (cs p) r, gap z) =
      ∫ z in Metric.ball (cs p) r, rho (cs.symm z) * gap z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [sSl ((Metric.mem_ball.mp hz).trans hrr1)]
  have hi := setIntegral_mono_set (s := Metric.ball (cs p) r) hw
    (Eventually.of_forall fun z => mul_nonneg (hrange _).1 (Real.rpow_nonneg (norm_nonneg _) _))
    (Eventually.of_forall (Metric.ball_subset_ball hrR.le))
  rw [← heq] at hi
  have hb := hN j hj k hk
  change (∫ z in Metric.ball (cs p) R, rho (cs.symm z) * gap z) ≤ eps / 2 at hb
  change (∫ z in Metric.ball (cs p) r, gap z) ≤ eps
  linarith
theorem nVK [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) {alpha C : ℝ} (ha : 1 ≤ alpha)
    (f : ℕ → aZ → M) (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hbound : ∀ j, aMi g alpha (f j) ≤ C)
    (zQ : Tendsto (fun j => aMi g alpha (f j)) atTop
      (𝓝 (sInf (bZV g alpha))))
    (f0 : C(aZ, M))
    (hlim : Tendsto (fun j => (⟨f j, (hf j).continuous⟩ : C(aZ, M)))
      atTop (𝓝 f0)) (p : aZ) :
    let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
    let cs := chartAt aW p
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (r r0 : ℝ) (k : ℕ → ℕ),
      ContMDiff (𝓡 n) (𝓡 n) ∞ e ∧ 0 < r ∧ 0 < r0 ∧ StrictMono k ∧
      Metric.closedBall (c (f0 p)) r0 ⊆ c.target ∧
      (∀ z ∈ Metric.closedBall (cs p) r,
        f0 (cs.symm z) ∈ c.source ∧ e (f0 (cs.symm z)) = c (f0 (cs.symm z)) ∧
          e (f0 (cs.symm z)) ∈ Metric.ball (c (f0 p)) r0) ∧
      (∀ᶠ j in atTop, ∀ z ∈ Metric.closedBall (cs p) r,
        f j (cs.symm z) ∈ c.source ∧ e =ᶠ[𝓝 (f j (cs.symm z))] c ∧
          e (f j (cs.symm z)) ∈ Metric.ball (c (f0 p)) r0) ∧
      ∃ V : Fin 2 → Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Metric.ball (cs p) r)),
        (∀ i, MemLp (fun z => V i z) (ENNReal.ofReal (2 * alpha))
          (volume.restrict (Metric.ball (cs p) r))) ∧
        (∀ i (phi : aW → ℝ), ContDiff ℝ ∞ phi → HasCompactSupport phi →
          tsupport phi ⊆ Metric.ball (cs p) r →
          (∫ z in Metric.ball (cs p) r, phi z • V i z) =
            -(∫ z in Metric.ball (cs p) r,
              fderiv ℝ phi z (EuclideanSpace.basisFun (Fin 2) ℝ i) • c (f0 (cs.symm z)))) ∧
        ∀ i, Tendsto (fun j => eLpNorm (fun z =>
            fderiv ℝ (e ∘ f j ∘ cs.symm) z (EuclideanSpace.basisFun (Fin 2) ℝ i) - V i z)
          (ENNReal.ofReal (2 * alpha)) (volume.restrict (Metric.ball (cs p) r))) atTop (𝓝 0) := by
  let c := chartAt (EuclideanSpace ℝ (Fin n)) (f0 p)
  let cs := chartAt aW p
  obtain ⟨e, r, r0, he, hr, hr0, hKt, hlocal, htail, dM2⟩ :=
    sSi g ha f hf hn zQ f0 hlim p
  obtain ⟨V, k, hd, hk, aaj, hVp, af3⟩ :=
    sSm g ha f hf hbound f0 hlim e he p r
  let mu := volume.restrict (Metric.ball (cs p) r)
  let u := fun j => e ∘ f j ∘ cs.symm
  have hu (j : ℕ) : ContDiff ℝ ∞ (u j) :=
    contMDiff_iff_contDiff.mp (he.comp ((hf j).comp (aTh p)))
  let W := fun j i => (hd j i).toLp (fun z =>
    fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
  refine ⟨e, r, r0, k, he, hr, hr0, hk, hKt, hlocal, htail, V, hVp, ?_, ?_⟩
  · intro i phi jw hc hsub
    rw [af3 i phi jw hc hsub]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    change _ • e (f0 (cs.symm z)) = _
    rw [(hlocal z (Metric.ball_subset_closedBall hz)).2.1]
  · intro i
    have hp : 1 ≤ 2 * alpha := by linarith
    have sSn : ∀ eps : ℝ, 0 < eps → ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N,
        (∫⁻ z, ENNReal.ofReal (‖(W j i - W l i) z‖ ^ (2 * alpha)) ∂mu) ≤
          ENNReal.ofReal eps := by
      intro eps oQ
      obtain ⟨N, hN⟩ := dM2 eps oQ
      refine ⟨N, fun j hj l hl => ?_⟩
      let gap := fun z => ‖aWe (u j) z -
        aWe (u l) z‖ ^ (2 * alpha)
      have sSo : Continuous gap := by
        apply (Real.continuous_rpow_const (by linarith : 0 ≤ 2 * alpha)).comp
        apply Continuous.norm
        apply Continuous.sub
        all_goals
          apply Continuous.prodMk
          all_goals exact ((hu _).continuous_fderiv (by simp)).clm_apply continuous_const
      have hg : Integrable gap mu :=
        (sSo.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          Metric.ball_subset_closedBall
      have hcol (z : aW) :
          ‖fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) -
            fderiv ℝ (u l) z (EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ≤
          ‖aWe (u j) z - aWe (u l) z‖ := by
        fin_cases i
        · exact norm_fst_le (aWe (u j) z - aWe (u l) z)
        · exact norm_snd_le (aWe (u j) z - aWe (u l) z)
      calc
        _ ≤ ∫⁻ z, ENNReal.ofReal (gap z) ∂mu := by
          apply lintegral_mono_ae
          filter_upwards [Lp.coeFn_sub (W j i) (W l i),
            (hd j i).coeFn_toLp, (hd l i).coeFn_toLp] with z hsub hjz hlz
          rw [hsub]
          change ENNReal.ofReal (‖W j i z - W l i z‖ ^ (2 * alpha)) ≤ _
          rw [hjz, hlz]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg _) (hcol z) (by linarith))
        _ = ENNReal.ofReal (∫ z, gap z ∂mu) :=
          (ofReal_integral_eq_lintegral_ofReal hg
            (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) _)).symm
        _ ≤ ENNReal.ofReal eps := ENNReal.ofReal_le_ofReal
          (hN j hj l hl)
    have awx := sR9
      (u := fun j => W j i) (v := V i) hp hk (aaj i) sSn
    have heq (j : ℕ) : eLpNorm (fun z =>
        fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) - V i z)
        (ENNReal.ofReal (2 * alpha)) mu =
        eLpNorm (fun z => (W j i - V i) z) (ENNReal.ofReal (2 * alpha)) mu := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_sub (W j i) (V i), (hd j i).coeFn_toLp] with z hsub hj
      rw [hsub]
      change _ = W j i z - V i z
      rw [hj]
    change Tendsto (fun j => eLpNorm (fun z =>
      fderiv ℝ (u j) z (EuclideanSpace.basisFun (Fin 2) ℝ i) - V i z)
      (ENNReal.ofReal (2 * alpha)) mu) atTop (𝓝 0)
    simp_rw [heq]
    exact awx
end PoincareMT.q6
namespace PoincareMT.q6
section sSp
variable {X E : Type*} [MeasurableSpace X] [Qd E]
  {mu : Measure X} {p : ℝ}
theorem kLI {f : ℕ → X → E} (hp : 0 < p)
    (hf : UnifIntegrable f (ENNReal.ofReal p) mu) :
    UnifIntegrable (fun j x => ‖f j x‖ ^ p) 1 mu := by
  intro eps oQ
  obtain ⟨d, hd, cQ⟩ := hf (Real.rpow_pos_of_pos oQ p⁻¹)
  refine ⟨d, hd, fun j s hs hmu => ?_⟩
  have heq : s.indicator (fun x => ‖f j x‖ ^ p) =
      fun x => ‖s.indicator (f j) x‖ ^ p := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx, Real.zero_rpow hp.ne']
  rw [heq, eLpNorm_norm_rpow _ hp, one_mul]
  have hb := ENNReal.rpow_le_rpow (cQ j s hs hmu) hp.le
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos oQ _),
    Real.rpow_inv_rpow oQ.le hp.ne'] at hb
  exact hb
theorem nUi {f g : ℕ → X → ℝ}
    {C : ℝ} (hC : 0 < C) (hg : UnifIntegrable g 1 mu)
    (hfg : ∀ j, ∀ᵐ x ∂mu, ‖f j x‖ ≤ C * ‖g j x‖) : UnifIntegrable f 1 mu := by
  intro eps oQ
  obtain ⟨d, hd, cQ⟩ := hg (div_pos oQ hC)
  refine ⟨d, hd, fun j s hs hmu => ?_⟩
  have hb : eLpNorm (s.indicator (f j)) 1 mu ≤
      ENNReal.ofReal C * eLpNorm (s.indicator (g j)) 1 mu := by
    calc
      _ ≤ eLpNorm (fun x => C * s.indicator (g j) x) 1 mu := eLpNorm_mono_ae (by
        filter_upwards [hfg j] with x hx
        by_cases hxs : x ∈ s
        · simpa [hxs, norm_mul, Real.norm_of_nonneg hC.le] using hx
        · simp [hxs])
      _ = _ := by
        change eLpNorm (C • s.indicator (g j)) 1 mu = _
        rw [eLpNorm_const_smul, Real.enorm_of_nonneg hC.le]
  refine hb.trans ?_
  calc
    ENNReal.ofReal C * eLpNorm (s.indicator (g j)) 1 mu ≤
        ENNReal.ofReal C * ENNReal.ofReal (eps / C) := by
          gcongr
          exact cQ j s hs hmu
    _ = ENNReal.ofReal eps := by rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']
theorem sSq [IsFiniteMeasure mu]
    {f : ℕ → X → E} {f0 : X → E} (hp : 1 ≤ p)
    (hf : ∀ j, MemLp (f j) (ENNReal.ofReal p) mu)
    (hf0 : MemLp f0 (ENNReal.ofReal p) mu)
    (awx : Tendsto (fun j => eLpNorm (f j - f0) (ENNReal.ofReal p) mu) atTop (𝓝 0))
    (F : X → E → ℝ)
    (hcont : ∀ᵐ x ∂mu, Qr (F x) (f0 x))
    (hF : ∀ j, AEStronglyMeasurable (fun x => F x (f j x)) mu)
    (hF0 : AEStronglyMeasurable (fun x => F x (f0 x)) mu)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ j, ∀ᵐ x ∂mu, ‖F x (f j x)‖ ≤ C * (1 + ‖f j x‖ ^ p))
    (aYE : ∀ᵐ x ∂mu, ‖F x (f0 x)‖ ≤ C * (1 + ‖f0 x‖ ^ p)) :
    Integrable (fun x => F x (f0 x)) mu ∧
      Tendsto (fun j => ∫ x, F x (f j x) ∂mu) atTop (𝓝 (∫ x, F x (f0 x) ∂mu)) ∧
      Tendsto (fun j => eLpNorm (fun x => F x (f j x) - F x (f0 x)) 1 mu)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have aoK (j : ℕ) : MemLp (fun x => ‖f j x‖ ^ p) 1 mu := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (hf j).norm_rpow hpne ENNReal.ofReal_ne_top
  have sSr : MemLp (fun x => ‖f0 x‖ ^ p) 1 mu := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf0.norm_rpow hpne ENNReal.ofReal_ne_top
  have hbase : UnifIntegrable (fun j x => 1 + ‖f j x‖ ^ p) 1 mu :=
    (unifIntegrable_const (by rfl) ENNReal.one_ne_top (memLp_const (1 : ℝ))).add
      (kLI hp0
        (unifIntegrable_of_tendsto_Lp hp' ENNReal.ofReal_ne_top hf hf0 awx))
      (by rfl) (fun _ => aestronglyMeasurable_const) (fun j => (aoK j).1)
  have hUI : UnifIntegrable (fun j x => F x (f j x)) 1 mu :=
    nUi hC hbase (fun j => by
      filter_upwards [hbound j] with x hx
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖f j x‖ ^ p)] using hx)
  have g83 : MemLp (fun x => F x (f0 x)) 1 mu :=
    ((memLp_const (1 : ℝ)).add sSr).const_mul C |>.of_le hF0 (by
      filter_upwards [aYE] with x hx
      simpa only [Pi.add_apply, Real.norm_of_nonneg
        (by positivity : 0 ≤ C * (1 + ‖f0 x‖ ^ p))] using hx)
  have hL1 : Tendsto (fun j => eLpNorm (fun x => F x (f j x) - F x (f0 x)) 1 mu)
      atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    have aE4 := tendstoInMeasure_of_tendsto_eLpNorm hpne
      (fun j => (hf (ns j)).1) hf0.1 (awx.comp hns)
    obtain ⟨ms, _, hpoint⟩ := aE4.exists_seq_tendsto_ae
    have gnm : ∀ᵐ x ∂mu, Tendsto (fun j => F x (f (ns (ms j)) x)) atTop
        (𝓝 (F x (f0 x))) := by
      filter_upwards [hpoint, hcont] with x hx hc
      exact hc.tendsto.comp hx
    have kLJ : UnifIntegrable (fun j x => F x (f (ns (ms j)) x)) 1 mu := by
      intro eps oQ
      obtain ⟨d, hd, hh⟩ := hUI oQ
      exact ⟨d, hd, fun j => hh (ns (ms j))⟩
    exact ⟨ms, tendsto_Lp_finite_of_tendsto_ae (by rfl) ENNReal.one_ne_top
      (fun j => hF (ns (ms j))) g83 kLJ gnm⟩
  refine ⟨memLp_one_iff_integrable.mp g83,
    tendsto_integral_of_L1' _ hF0 (Eventually.of_forall fun j => ?_) hL1, hL1⟩
  exact memLp_one_iff_integrable.mp
    (((memLp_const (1 : ℝ)).add (aoK j)).const_mul C |>.of_le (hF j) (by
      filter_upwards [hbound j] with x hx
      simpa only [Pi.add_apply, Real.norm_of_nonneg
        (by positivity : 0 ≤ C * (1 + ‖f j x‖ ^ p))] using hx))
end sSp
theorem sSs {E : Type*} [Qd E] [Qf ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {alpha c C L : ℝ} (ha : 0 ≤ alpha)
    (hc : c ∈ Icc 0 1) (hC : 0 ≤ C) (hn : ‖B‖ ≤ C)
    (hpos : ∀ v, 0 ≤ B v v) (_hL : 0 ≤ L) (aiL : c ^ (1 - alpha) ≤ L) (v : E) :
    ‖c ^ (1 - alpha) * a8K B c alpha v‖ ≤
      L * (1 + C) ^ alpha * (1 + ‖v‖ ^ (2 * alpha)) := by
  have afR : B v v ≤ C * ‖v‖ ^ 2 := by
    have hb := B.le_opNorm₂ v v
    rw [Real.norm_of_nonneg (hpos v)] at hb
    have hnorm := mul_le_mul_of_nonneg_right hn (sq_nonneg ‖v‖)
    nlinarith
  have hbase : 0 ≤ c + B v v := add_nonneg hc.1 (hpos v)
  have hpow : (c + B v v) ^ alpha ≤
      (1 + C) ^ alpha * (1 + ‖v‖ ^ (2 * alpha)) := by
    by_cases hv : ‖v‖ ≤ 1
    · have hq : c + B v v ≤ 1 + C := by
        have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
        nlinarith [mul_le_mul_of_nonneg_left hsq hC, hc.2]
      have hb := Real.rpow_le_rpow hbase hq ha
      have hr : 0 ≤ ‖v‖ ^ (2 * alpha) := Real.rpow_nonneg (norm_nonneg _) _
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + C) alpha]
    · have hv1 : 1 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
      have hq : c + B v v ≤ (1 + C) * ‖v‖ ^ 2 := by nlinarith [hc.2]
      have hb := Real.rpow_le_rpow hbase hq ha
      rw [Real.mul_rpow (by linarith) (sq_nonneg _),
        ← Real.rpow_two ‖v‖, ← Real.rpow_mul (norm_nonneg _)] at hb
      nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ 1 + C) alpha]
  dsimp only [a8K]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hc.1 _)
    (Real.rpow_nonneg hbase _))]
  calc
    _ ≤ c ^ (1 - alpha) * ((1 + C) ^ alpha * (1 + ‖v‖ ^ (2 * alpha))) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc.1 _)
    _ ≤ L * ((1 + C) ^ alpha * (1 + ‖v‖ ^ (2 * alpha))) :=
      mul_le_mul_of_nonneg_right aiL (by positivity)
    _ = _ := by ring
variable {n : ℕ} {M : Type u} [Qb M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem nVM
    (g : RiemannianMetric n M) {alpha R : ℝ} (ha : 1 ≤ alpha)
    (p : aZ) (b : M)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt (𝓡 n) b).target)
    (W : ℕ → aW → EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (W0 : aW → EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (hW : ∀ j, MemLp (W j) (ENNReal.ofReal (2 * alpha))
      (volume.restrict (Metric.ball ((chartAt aW p) p) R)))
    (hW0 : MemLp W0 (ENNReal.ofReal (2 * alpha))
      (volume.restrict (Metric.ball ((chartAt aW p) p) R)))
    (awx : Tendsto (fun j => eLpNorm (W j - W0) (ENNReal.ofReal (2 * alpha))
      (volume.restrict (Metric.ball ((chartAt aW p) p) R))) atTop (𝓝 0))
    (ae5 : ∀ j, ∀ᵐ z ∂volume.restrict (Metric.ball ((chartAt aW p) p) R),
      (W j z).1 ∈ K)
    (kMS : ∀ᵐ z ∂volume.restrict (Metric.ball ((chartAt aW p) p) R),
      (W0 z).1 ∈ K) :
    let lambda := fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2
    let B := fun y => bu3 (g.c7 (extChartAt (𝓡 n) b).symm y)
    let F := fun z (w : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =>
      lambda z ^ (1 - alpha) * a8K (B w.1) (lambda z) alpha w.2
    (∀ j, IntegrableOn (fun z => F z (W j z)) (Metric.ball ((chartAt aW p) p) R)) ∧
    IntegrableOn (fun z => F z (W0 z)) (Metric.ball ((chartAt aW p) p) R) ∧
      Tendsto (fun j => ∫ z in Metric.ball ((chartAt aW p) p) R, F z (W j z)) atTop
        (𝓝 (∫ z in Metric.ball ((chartAt aW p) p) R, F z (W0 z))) ∧
      Tendsto (fun j => eLpNorm (fun z => F z (W j z) - F z (W0 z)) 1
        (volume.restrict (Metric.ball ((chartAt aW p) p) R))) atTop (𝓝 0) := by
  classical
  let mu := volume.restrict (Metric.ball ((chartAt aW p) p) R)
  let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let lambda := fun z : aW => 16 / (‖z‖ ^ 2 + 4) ^ 2
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let B := fun y => bu3 (G y)
  let F := fun z (w : EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =>
    lambda z ^ (1 - alpha) * a8K (B w.1) (lambda z) alpha w.2
  have aq3 : Continuous lambda := continuous_const.div₀
    (((continuous_norm.pow 2).add continuous_const).pow 2) (fun _ => by positivity)
  have dM3 (z : aW) : 0 < lambda z := by dsimp [lambda]; positivity
  have kMT (z : aW) : lambda z ≤ 1 := by
    dsimp only [lambda]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg ‖z‖]
  have b4L : Continuous (fun z => lambda z ^ (1 - alpha)) :=
    aq3.rpow_const (fun z => Or.inl (dM3 z).ne')
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall ((chartAt aW p) p) R).bddAbove_image
    b4L.continuousOn
  let L := max L0 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have aiL (z : aW) (hz : z ∈ Metric.ball ((chartAt aW p) p) R) :
      lambda z ^ (1 - alpha) ≤ L :=
    (hL0 ⟨z, Metric.ball_subset_closedBall hz, rfl⟩).trans (le_max_left _ _)
  obtain ⟨a, C, ha0, hC, _, hGn, hGa⟩ := cOI g b hK hKt
  have hBn (y) (hy : y ∈ K) : ‖B y‖ ≤ 2 * C :=
    (nVQ _).trans (by nlinarith [hGn y hy])
  have hBp (y) (hy : y ∈ K) (v) : 0 ≤ B y v v :=
    (mul_nonneg ha0.le (sq_nonneg _)).trans (gnl _ ha0.le (hGa y hy) v)
  have hBc : ContinuousOn B K :=
    nVP.comp_continuousOn
      ((g.apf b).continuousOn.mono hKt)
  let : MeasurableSpace
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := borel _
  let : BorelSpace
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) := ⟨rfl⟩
  let jir := K.piecewise B (fun _ => 0)
  have kMU : Measurable jir := hBc.measurable_piecewise continuous_const.continuousOn
    hK.measurableSet
  have hmeas (w : aW → EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (hw : AEStronglyMeasurable w mu) (hval : ∀ᵐ z ∂mu, (w z).1 ∈ K) :
      AEStronglyMeasurable (fun z => F z (w z)) mu := by
    have hBm : AEStronglyMeasurable (fun z => jir (w z).1) mu :=
      (kMU.comp_aemeasurable hw.fst.aemeasurable).aestronglyMeasurable
    have afR : AEStronglyMeasurable (fun z => jir (w z).1 (w z).2 (w z).2) mu :=
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hBm.prodMk hw.snd)).prodMk hw.snd))
    have hh := b4L.aestronglyMeasurable.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ alpha)).comp_aestronglyMeasurable
        (aq3.aestronglyMeasurable.add afR))
    apply hh.congr
    filter_upwards [hval] with z hz
    simp only [Pi.mul_apply, Pi.add_apply, F, a8K, jir,
      piecewise_eq_of_mem K B _ hz]
  have hcont : ∀ᵐ z ∂mu, ContinuousAt (F z) (W0 z) := by
    filter_upwards [kMS] with z hz
    have hG : ContinuousAt G (W0 z).1 :=
      ((g.apf b).contDiffAt
        ((isOpen_extChartAt_target b).mem_nhds (hKt hz))).continuousAt
    have hB : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) => B w.1) (W0 z) :=
      nVP.continuousAt.comp
        (hG.comp continuous_fst.continuousAt)
    exact continuousAt_const.mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ alpha)).continuousAt.comp
        (continuousAt_const.add ((hB.clm_apply continuous_snd.continuousAt).clm_apply
          continuous_snd.continuousAt)))
  have hgrowth (w : aW → EuclideanSpace ℝ (Fin n) ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (hval : ∀ᵐ z ∂mu, (w z).1 ∈ K) :
      ∀ᵐ z ∂mu, ‖F z (w z)‖ ≤ L * (1 + 2 * C) ^ alpha *
        (1 + ‖w z‖ ^ (2 * alpha)) := by
    filter_upwards [hval, ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzO
    exact (sSs (B (w z).1) (by linarith)
      ⟨(dM3 z).le, kMT z⟩ (by positivity) (hBn _ hz) (hBp _ hz) hL.le
        (aiL z hzO) (w z).2).trans (by
          gcongr
          exact norm_snd_le (w z))
  refine ⟨?_, sSq (by linarith : 1 ≤ 2 * alpha)
    hW hW0 awx F hcont (fun j => hmeas _ (hW j).1 (ae5 j))
      (hmeas _ hW0.1 kMS) (by positivity : 0 < L * (1 + 2 * C) ^ alpha)
        (fun j => hgrowth _ (ae5 j)) (hgrowth _ kMS)⟩
  intro j
  have aoK : Integrable (fun z => ‖W j z‖ ^ (2 * alpha)) mu := by
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * alpha)] using
      (hW                                  j).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  exact ((integrable_const (1 : ℝ)).add aoK).const_mul
    (L * (1 + 2 * C) ^ alpha) |>.mono' (hmeas _ (hW j).1 (ae5 j))
      (hgrowth _ (ae5 j))
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Real
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
private def fD3 (R d r : ℝ) : ℝ :=
  smoothTransition ((r - (R - d)) / (2 * d))
private theorem sLN (R d : ℝ) : Qv ℝ ∞ (fD3 R d) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
private theorem sLO (R d r : ℝ) : fD3 R d r ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
private theorem sLP {R d r : ℝ} (hd : 0 < d) (hr : r ≤ R - d) :
    fD3 R d r = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hr) (by positivity))
private theorem sLQ {R d r : ℝ} (hd : 0 < d) (hr : R + d ≤ r) :
    fD3 R d r = 1 := by
  apply smoothTransition.one_of_one_le
  exact (le_div_iff₀ (by positivity : 0 < 2 * d)).mpr (by linarith only [hr])
variable {M : Type*}
def bVP (C : ℝ × (M × M) → M) (f a : aW → M)
    (R d : ℝ) (z : aW) : M :=
  if R + d ≤ ‖z‖ then f z else if ‖z‖ ≤ R - d then a z
    else C (fD3 R d ‖z‖, f z, a z)
theorem gmO (C : ℝ × (M × M) → M) (f a : aW → M)
    {R d : ℝ} {z : aW} (hz : R + d ≤ ‖z‖) :
    bVP C f a R d z = f z := by simp only [bVP, if_pos hz]
theorem jhz (C : ℝ × (M × M) → M) (f a : aW → M)
    {R d : ℝ} (hd : 0 < d) {z : aW} (hz : ‖z‖ ≤ R - d) :
    bVP C f a R d z = a z := by
  rw [bVP, if_neg (by linarith only [hz, hd]), if_pos hz]
private theorem sLR
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h0 : ∀ p q, C (0, p, q) = q) (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (f a : aW → M) {R d : ℝ} (hd : 0 < d) {z : aW}
    (hz : (f z, a z) ∈ U) :
    bVP C f a R d z = C (fD3 R d ‖z‖, f z, a z) := by
  dsimp only [bVP]
  split_ifs with hout hin
  · rw [sLQ hd hout, h1 _ hz]
  · rw [sLP hd hin, h0]
  · rfl
variable {n : ℕ} [Qb M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
omit [Qh (𝓡 n) ∞ M] in
theorem sLA
    (C : ℝ × (M × M) → M) {U : Set (M × M)}
    (h0 : ∀ p q, C (0, p, q) = q) (h1 : ∀ v ∈ U, C (1, v) = v.1)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v ∈ U,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 C (t, v))
    {f a : aW → M} (hf : Qk (𝓡 2) (𝓡 n) 1 f)
    (ha : Qk (𝓡 2) (𝓡 n) 1 a) {R d : ℝ} (hd : 0 < d) (hRd : 2 * d < R)
    (aqI : ∀ z : aW, R - 2 * d < ‖z‖ → ‖z‖ < R + 2 * d → (f z, a z) ∈ U) :
    Qk (𝓡 2) (𝓡 n) 1 (bVP C f a R d) := by
  intro z
  by_cases hout : R + d < ‖z‖
  · apply (hf z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hout] with w hw
    exact gmO C f a hw.le
  by_cases hin : ‖z‖ < R - d
  · apply (ha z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hin] with w hw
    exact jhz C f a hd hw.le
  have hlo : R - d ≤ ‖z‖ := le_of_not_gt hin
  have hhi : ‖z‖ ≤ R + d := le_of_not_gt hout
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith only [hlo, hRd, hd])
  have htime : Qq (𝓡 2) 𝓘(ℝ, ℝ) 1 (fun w : aW => fD3 R d ‖w‖) z :=
    (((sLN R d).contDiffAt.comp z (contDiffAt_norm ℝ hz0)).of_le
      (by simp)).contMDiffAt
  have hpair := aqI z (by linarith only [hlo, hd]) (by linarith only [hhi, hd])
  apply ((hC _ (sLO R d ‖z‖) _ hpair).comp z
    (htime.prodMk ((hf z).prodMk (ha z)))).congr_of_eventuallyEq
  have hlo' : R - 2 * d < ‖z‖ := by linarith only [hlo, hd]
  have bZX : ‖z‖ < R + 2 * d := by linarith only [hhi, hd]
  have iJ : ∀ᶠ w in 𝓝 z, R - 2 * d < ‖w‖ ∧ ‖w‖ < R + 2 * d :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo', bZX⟩
  filter_upwards [iJ] with w hw
  exact sLR C h0 h1 f a hd (aqI w hw.1 hw.2)
def dMQ (f : aZ → M) (c : aZ)
    (F : aW → M) (p : aZ) : M := by
  classical
  exact if p ∈ (chartAt aW c).source then F (chartAt aW c p) else f p
omit [Qb M] in
theorem sLC (f : aZ → M) (c : aZ)
    (F : aW → M) (z : aW) :
    dMQ f c F ((chartAt aW c).symm z) = F z := by
  classical
  have ht : z ∈ (chartAt aW c).target := by rw [d3D]; trivial
  rw [dMQ, if_pos ((chartAt aW c).map_target ht),
    (chartAt aW c).right_inv ht]
omit [Qb M] in
theorem nT1 (f : aZ → M) (c : aZ)
    {F : aW → M} {R : ℝ}
    (hF : ∀ z : aW, R < ‖z‖ → F z = f ((chartAt aW c).symm z))
    {p : aZ} (hp : p ∉ (chartAt aW c).symm '' closedBall (0 : aW) R) :
    dMQ f c F p = f p := by
  classical
  dsimp only [dMQ]
  split_ifs with hx
  · have hz : R < ‖chartAt aW c p‖ := by
      by_contra h
      exact hp ⟨chartAt aW c p, mem_closedBall_zero_iff.mpr (le_of_not_gt h),
        (chartAt aW c).left_inv hx⟩
    rw [hF _ hz, (chartAt aW c).left_inv hx]
  · rfl
omit [Qh (𝓡 n) ∞ M] in
theorem sLB
    {f : aZ → M} (hf : Qk (𝓡 2) (𝓡 n) 1 f) (c : aZ)
    {F : aW → M} (hF : Qk (𝓡 2) (𝓡 n) 1 F) {R : ℝ}
    (hout : ∀ z : aW, R < ‖z‖ → F z = f ((chartAt aW c).symm z)) :
    Qk (𝓡 2) (𝓡 n) 1 (dMQ f c F) := by
  classical
  let e := chartAt aW c
  let K := e.symm '' closedBall (0 : aW) R
  have hK : Qe K := (isCompact_closedBall (0 : aW) R).image
    (aTh c).continuous
  have bn8 : K ⊆ e.source := by
    rintro _ ⟨z, _, rfl⟩
    apply e.map_target
    rw [d3D]
    trivial
  intro p
  by_cases hp : p ∈ e.source
  · have kLv : Qj (𝓡 2) (𝓡 2) 1 e e.source := contMDiffOn_chart
    have he : Qq (𝓡 2) (𝓡 2) 1 e p :=
      kLv.contMDiffAt (e.open_source.mem_nhds hp)
    apply ((hF (e p)).comp p he).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact if_pos hq
  · have hpK : p ∉ K := fun h => hp (bn8 h)
    apply (hf p).congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
    exact nT1 f c hout hq
section Contraction
open Bundle
private theorem sLS :
    Qm (fun v : ℝ × (M × M) =>
      (⟨v, (1, 0, 0)⟩ :
        Qg (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (ℝ × (M × M)))) := by
  have ht : Qm (fun v : ℝ × (M × M) =>
      (⟨v.1, 1⟩ : Qg 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hp : Qm (fun v : ℝ × (M × M) =>
      (⟨v.2, 0⟩ : Qg ((𝓡 n).prod (𝓡 n)) (M × M))) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ).comp continuous_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 n).prod (𝓡 n)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hp)
private theorem sLT :
    Qm (fun v : ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M) =>
      (⟨(v.1, v.2.1.proj, v.2.2.proj), (0, v.2.1.2, v.2.2.2)⟩ :
        Qg (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (ℝ × (M × M)))) := by
  have ht : Qm
      (fun v : ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M) =>
        (⟨v.1, 0⟩ : Qg 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hp : Qm
      (fun v : ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M) =>
        (⟨(v.2.1.proj, v.2.2.proj), (v.2.1.2, v.2.2.2)⟩ :
          Qg ((𝓡 n).prod (𝓡 n)) (M × M))) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓡 n) (I' := 𝓡 n)
      (M := M) (M' := M) (n := 0)).continuous.comp continuous_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ))
    (I' := (𝓡 n).prod (𝓡 n)) (M := ℝ) (M' := M × M) (n := 0)).continuous.comp
      (ht.prodMk hp)
private theorem sLU [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) (C : ℝ × (M × M) → M)
    {L : Set (M × M)} (hL : Qe L)
    (hC : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 C x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      ∀ v : Qi (𝓡 n) x.2.1, ∀ w : Qi (𝓡 n) x.2.2,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (0, v, w)) ≤
            B * (g.cV x.2.1 v + g.cV x.2.2 w) := by
  let : Bundle.RiemannianBundle (Qi (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qi (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C
  let Q : Set (Qg (𝓡 n) M) := {v | v.proj ∈ (univ : Set M) ∧ ‖v.2‖ ≤ 1}
  have hQ : Qe Q := Proofs.lT.kJ4 isCompact_univ 1
  let S : Set (ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M)) :=
    (Icc (0 : ℝ) 1 ×ˢ (Q ×ˢ Q)) ∩ {v | (v.2.1.proj, v.2.2.proj) ∈ L}
  have r8 : Qm
      (fun v : ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M) =>
        (v.2.1.proj, v.2.2.proj)) :=
    ((FiberBundle.continuous_proj (Qa ℝ (Fin n)) (Qi (𝓡 n))).comp
      continuous_snd.fst).prodMk
        ((FiberBundle.continuous_proj (Qa ℝ (Fin n)) (Qi (𝓡 n))).comp
          continuous_snd.snd)
  have hS : Qe S := (isCompact_Icc.prod (hQ.prod hQ)).inter_right
    (hL.isClosed.preimage r8)
  have hc : Qw
      (fun v : ℝ × (Qg (𝓡 n) M × Qg (𝓡 n) M) =>
        ‖D (v.1, v.2.1.proj, v.2.2.proj) (0, v.2.1.2, v.2.2.2)‖) S := by
    intro v hv
    have hbase : (v.1, v.2.1.proj, v.2.2.proj) ∈ Icc (0 : ℝ) 1 ×ˢ L :=
      ⟨hv.1.1, hv.2⟩
    exact (Proofs.lT.eH1.continuousAt.comp
      ((Proofs.lT.c7z
        (hC _ hbase)).comp sLT.continuousAt)).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x hx v w
  change ‖D x (0, v, w)‖ ≤ max B 0 * (‖v‖ + ‖w‖)
  let N := ‖v‖ + ‖w‖
  by_cases hN : N = 0
  · have hv : v = 0 := norm_eq_zero.mp (by
      dsimp only [N] at hN
      linarith [norm_nonneg v, norm_nonneg w])
    have hw : w = 0 := norm_eq_zero.mp (by
      dsimp only [N] at hN
      linarith [norm_nonneg v, norm_nonneg w])
    subst v
    subst w
    change ‖D x 0‖ ≤ _
    rw [map_zero, norm_zero]
    positivity
  have aF8 : 0 < N := lt_of_le_of_ne (add_nonneg (norm_nonneg v) (norm_nonneg w))
    (Ne.symm hN)
  let v' := N⁻¹ • v
  let w' := N⁻¹ • w
  have hv' : ‖v'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr aF8.le), ← div_eq_inv_mul]
    exact (div_le_one aF8).mpr (le_add_of_nonneg_right (norm_nonneg w))
  have hw' : ‖w'‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr aF8.le), ← div_eq_inv_mul]
    exact (div_le_one aF8).mpr (le_add_of_nonneg_left (norm_nonneg v))
  have hmem : (x.1, (⟨x.2.1, v'⟩ : Qg (𝓡 n) M),
      (⟨x.2.2, w'⟩ : Qg (𝓡 n) M)) ∈ S :=
    ⟨⟨hx.1, ⟨mem_univ _, hv'⟩, ⟨mem_univ _, hw'⟩⟩, hx.2⟩
  have hb : ‖D x (0, v', w')‖ ≤ max B 0 :=
    (le_abs_self _).trans ((hB _ hmem).trans (le_max_left _ _))
  have heq : (0, v', w') = N⁻¹ •
      ((0, v, w) : Qi (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) x) := by
    simp only [Prod.smul_mk, smul_zero, v', w']
  erw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr aF8.le)] at hb
  exact (div_le_iff₀ aF8).mp (by simpa only [div_eq_mul_inv, mul_comm] using hb)
set_option maxHeartbeats 400000 in
theorem sLt [CompactSpace M] [T2Space M]
    (g : RiemannianMetric n M) :
    ∃ (C : ℝ × (M × M) → M) (U : Set (M × M)) (B : ℝ),
      IsOpen U ∧ diagonal M ⊆ U ∧ 0 ≤ B ∧
      (∀ p q, C (0, p, q) = q) ∧ (∀ v ∈ U, C (1, v) = v.1) ∧
      (∀ t p, C (t, p, p) = p) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 C x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        ∀ v : Qi (𝓡 n) x.2.1, ∀ w : Qi (𝓡 n) x.2.2,
          g.cV (C x)
            (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (0, v, w)) ≤
              B * (g.cV x.2.1 v + g.cV x.2.2 w)) ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ V : Set (M × M),
        IsOpen V ∧ diagonal M ⊆ V ∧ V ⊆ U ∧
        ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ V, g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (1, 0, 0)) < epsilon := by
  obtain ⟨C, U, hU, hdiag, h0, h1, hfix, hC⟩ :=
    Proofs.lT.eHW (𝓡 n) (isCompact_univ : Qe (univ : Set M)) 1
  obtain ⟨L, hL, fDE, hLU⟩ :=
    exists_compact_between (isCompact_diagonal (X := M)) hU hdiag
  have hCL : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Qq (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) 1 C x :=
    fun x hx => hC x ⟨hx.1, hLU hx.2⟩
  obtain ⟨B, hB, hb⟩ := sLU g C hL hCL
  refine ⟨C, interior L, B, isOpen_interior, fDE, hB, h0,
    (fun v hv => h1 v (hLU (interior_subset hv))), hfix,
    (fun x hx => hCL x ⟨hx.1, interior_subset hx.2⟩),
    (fun x hx => hb x ⟨hx.1, interior_subset hx.2⟩), ?_⟩
  intro epsilon hepsilon
  let : Bundle.RiemannianBundle (Qi (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qi (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let A := fun x => g.cV (C x)
    (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C x (1, 0, 0))
  let W := interior {x | A x < epsilon}
  have hW : Icc (0 : ℝ) 1 ×ˢ diagonal M ⊆ W := by
    rintro ⟨t, p, q⟩ ⟨ht, hpq⟩
    have hpq' : p = q := hpq
    subst q
    have hc := hC (t, p, p) ⟨ht, hdiag rfl⟩
    have hi : MDifferentiableAt 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (fun s : ℝ => (s, p, p)) t :=
      mdifferentiableAt_id.prodMk (mdifferentiableAt_const.prodMk mdifferentiableAt_const)
    have hd := mfderiv_comp_apply t (hc.mdifferentiableAt one_ne_zero) hi (1 : ℝ)
    have heq : C ∘ (fun s : ℝ => (s, p, p)) = fun _ : ℝ => p := funext (fun s => hfix s p)
    rw [heq, mfderiv_const] at hd
    erw [mfderiv_prodMk mdifferentiableAt_id
      (mdifferentiableAt_const.prodMk mdifferentiableAt_const),
      mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_const] at hd
    simp only [mfderiv_id, mfderiv_const] at hd
    have hdz : mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C
        (t, p, p) (1, 0, 0) = 0 := by
      change (0 : EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 n).prod (𝓡 n))) (𝓡 n) C
          (t, p, p) (1, 0, 0) at hd
      exact hd.symm
    have hzero : A (t, p, p) = 0 := by
      dsimp only [A]
      rw [hdz]
      change ‖(0 : TangentSpace (𝓡 n) (C (t, p, p)))‖ = 0
      exact norm_zero
    have hcont : Qr A (t, p, p) :=
      Proofs.lT.eH1.continuousAt.comp
        ((Proofs.lT.c7z hc).comp
          sLS.continuousAt)
    apply mem_interior_iff_mem_nhds.mpr
    exact hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds
      (by change A (t, p, p) < epsilon; rwa [hzero]))
  obtain ⟨T, V, _, hV, hT, kKe, hTV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_diagonal isOpen_interior hW
  refine ⟨V ∩ interior L, hV.inter isOpen_interior, subset_inter kKe fDE,
    inter_subset_right, ?_⟩
  intro x hx
  have hh : x ∈ {x | A x < epsilon} := interior_subset (hTV ⟨hT hx.1, hx.2.1⟩)
  exact hh
end Contraction
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff InnerProductSpace
noncomputable section
namespace PoincareMT.q6
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
def bj9 : aW → aW := EuclideanGeometry.inversion 0 2
theorem fD0 {z : aW} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ bj9 z ∧
      Function.Surjective (fderiv ℝ bj9 z) ∧
      (∀ i j : Fin 2,
        inner ℝ (fderiv ℝ bj9 z (b i))
          (fderiv ℝ bj9 z (b j)) =
            (2 / ‖z‖) ^ 4 * (if i = j then 1 else 0)) ∧
      |(fderiv ℝ bj9 z).det| = (2 / ‖z‖) ^ 4 := by
  let L := (ℝ ∙ z)ᗮ.reflection
  let c := (2 / ‖z‖) ^ 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hd : fderiv ℝ bj9 z = c • (L : aW →L[ℝ] aW) := by
    simpa only [bj9, dist_zero_right, sub_zero, c, L] using
      (EuclideanGeometry.hasFDerivAt_inversion (R := (2 : ℝ)) hz).fderiv
  have hs : ContDiffAt ℝ ∞ bj9 z :=
    ContDiffAt.inversion contDiffAt_const contDiffAt_const contDiffAt_id hz
  refine ⟨hs, ?_, ?_, ?_⟩
  · intro w
    refine ⟨L.symm (c⁻¹ • w), ?_⟩
    rw [hd, smul_apply]
    change c • L (L.symm (c⁻¹ • w)) = w
    rw [L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  · intro i j
    rw [hd]
    change inner ℝ (c • L (b i)) (c • L (b j)) = _
    rw [real_inner_smul_left, real_inner_smul_right, L.inner_map_map,
      OrthonormalBasis.inner_eq_ite]
    dsimp only [c]
    ring
  · rw [hd]
    change |LinearMap.det (c • L.toLinearMap)| = _
    rw [LinearMap.det_smul, Submodule.det_reflection]
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_of_pos hc]
    simp only [aW, finrank_euclideanSpace, Fintype.card_fin]
    dsimp only [c]
    ring
theorem sK4 {z : aW} (hz : z ≠ 0) :
    fderiv ℝ (fderiv ℝ bj9) z (b 0) (b 0) +
      fderiv ℝ (fderiv ℝ bj9) z (b 1) (b 1) = 0 := by
  have h := fD0 hz
  apply jhf
    (h.1.of_le (WithTop.coe_le_coe.mpr le_top)) h.2.1
  · filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    have hg := (fD0 hy).2.2.1
    simp only [hg, ite_true, mul_one]
  · filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    have hg := (fD0 hy).2.2.1
    simp only [hg, Fin.zero_ne_one, ite_false, mul_zero]
variable {n : ℕ} {M : Type*} [Qb M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem sLa (g : RiemannianMetric n M) (f : aW → M)
    {z : aW} (hz : z ≠ 0)
    (hf : MDifferentiableAt (𝓡 2) (𝓡 n) f (bj9 z)) :
    agl g (f ∘ bj9) z =
      |(fderiv ℝ bj9 z).det| * agl g f (bj9 z) := by
  let A := mfderiv (𝓡 2) (𝓡 n) f (bj9 z)
  let B : LinearMap.BilinForm ℝ aW :=
    (g.inner (f (bj9 z))).toBilinForm.compl₁₂ A.toLinearMap A.toLinearMap
  have ad5 := fD0 hz
  have ha : 0 < (2 / ‖z‖) ^ 4 := by positivity
  have hh := e9Y B b
    (fun i => fderiv ℝ bj9 z (b i)) (by simp) ha ad5.2.2.1
  rw [ad5.2.2.2]
  simp only [agl, Matrix.trace_fin_two, xZ]
  rw [mfderiv_comp z hf
    (ad5.1.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt,
    mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, Function.comp_def]
  simp only [B, A, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.compl₁₂_apply, Fin.sum_univ_two, ContinuousLinearMap.coe_coe] at hh
  erw [hh]
  ring_nf
  rfl
theorem sK7 (g : RiemannianMetric n M) (f : aW → M)
    (hf : Qk (𝓡 2) (𝓡 n) 1 f) (hfinite : Integrable (agl g f)) :
    IntegrableOn (agl g (f ∘ bj9))
      (Metric.ball (0 : aW) 1 \ {0}) := by
  let S := Metric.ball (0 : aW) 1 \ {0}
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)
  have hk (z : aW) (hz : z ∈ S) :
      HasFDerivWithinAt bj9 (fderiv ℝ bj9 z) S z :=
    ((fD0 hz.2).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hk
    (EuclideanGeometry.inversion_injective (0 : aW) (by norm_num : (2 : ℝ) ≠ 0)).injOn
    (agl g f)).mp hfinite.integrableOn
  exact hi.congr_fun (fun z hz =>
    (sLa g f hz.2 (hf.mdifferentiable (by simp) _)).symm) hS
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace
noncomputable section
namespace PoincareMT.q6
open aO.Dirichlet
open Poincare.Analysis.Sobolev.Weak
open Poincare.Analysis.Sobolev.aOi
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "gEucl" => RiemannianMetric.aFI 2
def gmJ : apg 2 (univ : Set Plane) where
  a := fun _ => 1
  c := fun _ => 0
  symm := by intro x i j; simp [Matrix.one_apply, eq_comm]
  bxB := by intro i j; exact contDiff_const
  d3A := contDiff_const
  lam := 1
  jht := 1
  cOD := by norm_num
  kLh := le_rfl
  coercive := by
    intro x _ v
    simp [bEH]
theorem nTx (x : Plane) :
    (gEucl).zR (OpenPartialHomeomorph.refl Plane) x = 1 := by
  have h := (gEucl).fDX x
    (show (0 : ℝ) < 1 by norm_num) (b := 1) (by
      intro v
      change 1 * ‖v‖ ^ 2 ≤ (gEucl).inner x v v ∧
        (gEucl).inner x v v ≤ 1 * ‖v‖ ^ 2
      simp)
  have he : (gEucl).zR id x = 1 :=
    le_antisymm (by simpa using h.2) (by simpa using h.1)
  exact he
theorem sKC (x : Plane) (i j : Fin 2) :
    as3 gEucl (OpenPartialHomeomorph.refl Plane) x i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  have hb : (gEucl).c7 (OpenPartialHomeomorph.refl Plane) x =
      innerSL ℝ := by
    ext v w
    simp [RiemannianMetric.c7]
    rfl
  have hp : EuclideanSpace.proj j = (innerSL ℝ) (EuclideanSpace.single j 1) := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  have hi : (innerSL ℝ : Plane →L[ℝ] Plane →L[ℝ] ℝ).IsInvertible :=
    (gEucl).akx x
  rw [as3, nTx, one_mul, hb, hp,
    hi.inverse_apply_self]
  simp [Matrix.one_apply]
theorem sKD
    (D : _root_.PoincareMT.aO gEucl) {Ω K O : Set Plane} (hK : Qe K)
    (hOK : O ⊆ K) (hOΩ : O ⊆ Ω) (w : aeI D Ω)
    (F : Lp ℝ 2 (gEucl).e6)
    (hw : ∀ v, aIA D Ω w v = inner ℝ F (toL2 D Ω v))
    {φ : Plane → ℝ} (hφ : Qv ℝ ∞ φ) (hφc : Qn φ)
    (hφO : tsupport φ ⊆ O) :
    (∫ x in O, ∑ j : Fin 2,
      bl6 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _)
        (EuclideanSpace.single j 1) w x *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in O, F x * φ x := by
  have h := nTy (OpenPartialHomeomorph.refl Plane)
    contMDiffOn_id contMDiffOn_id hK (subset_univ _) hOK (by simpa using hOΩ)
    w F hw hφ hφc hφO
  have hd (x : Plane) : (gEucl).zR id x = 1 := nTx x
  have h' : (∫ x in O, ∑ j : Fin 2,
      bR4 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _) hOK
        (EuclideanSpace.single j 1) w x *
          fderiv ℝ φ x (EuclideanSpace.single j 1)) = ∫ x in O, F x * φ x := by
    simpa [sKC, hd, Matrix.one_apply] using h
  have hae : ∀ᵐ x ∂volume.restrict O, ∀ j : Fin 2,
      bR4 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _) hOK
        (EuclideanSpace.single j 1) w x =
      bl6 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _)
        (EuclideanSpace.single j 1) w x := by
    apply ae_all_iff.mpr
    intro j
    exact Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono hOK (le_refl volume)) _
  refine Eq.trans ?_ h'
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  simp only [hx]
theorem sKE
    (D : _root_.PoincareMT.aO gEucl) {Ω K O : Set Plane} (hK : Qe K)
    (hO : IsOpen O) (hOK : O ⊆ K) (w : aeI D Ω) (i : Fin 2) :
    aaK i
      (bl6 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _)
        (EuclideanSpace.single i 1) w) (toL2 D Ω w) O := by
  intro φ hφ hφc hφO
  have h := gmp (OpenPartialHomeomorph.refl Plane)
    contMDiffOn_id contMDiffOn_id hK (subset_univ _) hOK hO w i hφ hφc hφO
  have hae : (bR4 (OpenPartialHomeomorph.refl Plane)
      contMDiffOn_id contMDiffOn_id hK (subset_univ _) hOK
      (EuclideanSpace.single i 1) w : Plane → ℝ) =ᵐ[volume.restrict O]
      bl6 (OpenPartialHomeomorph.refl Plane)
        contMDiffOn_id contMDiffOn_id hK (subset_univ _)
        (EuclideanSpace.single i 1) w :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
      (by simpa only [one_smul] using Measure.restrict_mono hOK (le_refl volume)) _
  exact h.trans (congrArg Neg.neg (integral_congr_ae (hae.mul EventuallyEq.rfl)))
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter ContinuousLinearMap
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
variable {n : ℕ}
def fD9 (rho : aW → ℝ) (u : aW → Qa ℝ (Fin n))
    (z : aW) (a : Qa ℝ (Fin n))
    (L : aW →L[ℝ] Qa ℝ (Fin n)) :
    aW →L[ℝ] Qa ℝ (Fin n) :=
  (1 - rho z) • fderiv ℝ u z + rho z • L +
    (fderiv ℝ rho z).smulRight (a - u z)
theorem sMP
    {rho : aW → ℝ} {u v : aW → Qa ℝ (Fin n)}
    {z : aW} (jD : DifferentiableAt ℝ rho z)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (M40.aVn rho u v) z =
      fD9 rho u z (v z) (fderiv ℝ v z) := by
  have hd := ((jD.hasFDerivAt.const_sub 1).smul hu.hasFDerivAt).add
    (jD.hasFDerivAt.smul hv.hasFDerivAt)
  have heq : M40.aVn rho u v = fun y => (1 - rho y) • u y + rho y • v y := by
    funext y
    dsimp [M40.aVn]
    module
  rw [heq]
  change fderiv ℝ ((fun x => 1 - rho x) • u + rho • v) z = _
  rw [hd.fderiv]
  ext w j
  simp only [fD9, add_apply, smul_apply, smulRight_apply, neg_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
  ring
variable {M : Type u} [Qb M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
def fag (g : RiemannianMetric n M) (b : M)
    (rho : aW → ℝ) (u : aW → Qa ℝ (Fin n))
    (q : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n)))) : ℝ :=
  ((1 / 2 : ℝ) * ∑ i : Fin 2,
    g.c7 (extChartAt (𝓡 n) b).symm
      ((1 - rho q.1) • u q.1 + rho q.1 • q.2.1)
      (fD9 rho u q.1 q.2.1 q.2.2 (EuclideanSpace.basisFun (Fin 2) ℝ i))
      (fD9 rho u q.1 q.2.1 q.2.2 (EuclideanSpace.basisFun (Fin 2) ℝ i))) /
        (16 / (‖q.1‖ ^ 2 + 4) ^ 2)
theorem sMS (g : RiemannianMetric n M) (b : M)
    (rho : aW → ℝ) (u : aW → Qa ℝ (Fin n)) (z : aW) :
    fag g b rho u (z, u z, fderiv ℝ u z) =
      ((1 / 2 : ℝ) * ∑ i : Fin 2,
        g.c7 (extChartAt (𝓡 n) b).symm (u z)
          (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))
          (fderiv ℝ u z (EuclideanSpace.basisFun (Fin 2) ℝ i))) /
            (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  have hv : (1 - rho z) • u z + rho z • u z = u z := by module
  have hd : fD9 rho u z (u z) (fderiv ℝ u z) = fderiv ℝ u z := by
    unfold fD9
    simp only [sub_self, smulRight_zero, add_zero]
    module
  simp only [fag, hv, hd]
theorem sMN
    (g : RiemannianMetric n M) (b : M)
    {rho : aW → ℝ} {u : aW → Qa ℝ (Fin n)}
    {z : aW} (jD : ContDiffAt ℝ 1 rho z) (hu : ContDiffAt ℝ 1 u z)
    (hz : u z ∈ (extChartAt (𝓡 n) b).target) :
    Qr (fag g b rho u) (z, u z, fderiv ℝ u z) := by
  let q := (z, u z, fderiv ℝ u z)
  have hr : Qr (fun q : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n))) => rho q.1) q :=
    jD.continuousAt.comp continuousAt_fst
  have hu0 := hu.continuousAt.comp (continuousAt_fst (p := q))
  have hu1 := (hu.continuousAt_fderiv one_ne_zero).comp (continuousAt_fst (p := q))
  have hr1 := (jD.continuousAt_fderiv one_ne_zero).comp (continuousAt_fst (p := q))
  have hv := ((continuousAt_const (y := (1 : ℝ))).sub hr).smul hu0 |>.add
    (hr.smul continuousAt_snd.fst)
  have hB := ((g.apf b).contDiffAt
    ((isOpen_extChartAt_target b).mem_nhds hz)).continuousAt
  have hvalue : (1 - rho z) • u z + rho z • u z = u z := by module
  have sMX : Qr (g.c7 (extChartAt (𝓡 n) b).symm)
      ((1 - rho z) • u z + rho z • u z) := by
    rw [hvalue]
    exact hB
  have hB' : Qr (fun q : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n))) =>
      g.c7 (extChartAt (𝓡 n) b).symm
        ((1 - rho q.1) • u q.1 + rho q.1 • q.2.1)) q := by
    exact sMX.comp (f := fun q : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n))) =>
        (1 - rho q.1) • u q.1 + rho q.1 • q.2.1) hv
  have hd : Qr (fun q => fD9 rho u q.1 q.2.1 q.2.2) q := by
    apply (((continuousAt_const (y := (1 : ℝ))).sub hr).smul hu1).add
      (hr.smul continuousAt_snd.snd) |>.add
    exact ((smulRightL ℝ aW (Qa ℝ (Fin n))).continuous₂.continuousAt).comp
      (hr1.prodMk (continuousAt_snd.fst.sub hu0))
  have hcol (i : Fin 2) := hd.clm_apply
    (continuousAt_const (y := EuclideanSpace.basisFun (Fin 2) ℝ i))
  have hsum := (continuousAt_const (y := (1 / 2 : ℝ))).mul
    (((hB'.clm_apply (hcol 0)).clm_apply (hcol 0)).add
      ((hB'.clm_apply (hcol 1)).clm_apply (hcol 1)))
  have xg : Qr (fun q : aW × (Qa ℝ (Fin n) ×
      (aW →L[ℝ] Qa ℝ (Fin n))) => 16 / (‖q.1‖ ^ 2 + 4) ^ 2) q :=
    continuousAt_const.div
      (((continuousAt_fst.norm.pow 2).add continuousAt_const).pow 2) (by positivity)
  unfold fag
  have hh := hsum.div xg
    (show (16 : ℝ) / (‖q.1‖ ^ 2 + 4) ^ 2 ≠ 0 by positivity)
  convert hh using 1
  ext y
  simp only [Fin.sum_univ_two, Pi.mul_apply, Pi.add_apply, Pi.div_apply]
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
noncomputable section
namespace PoincareMT.q6
universe u
private abbrev Plane := Qa ℝ (Fin 2)
variable {M : Type u} [Qb M] [T3Space M] [CompactSpace M]
  [Ql Plane M] [Qh (𝓡 2) ∞ M]
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem kL1
    (g : RiemannianMetric 2 M) (D : _root_.PoincareMT.aO g) (p : M) :
    ∃ (e : Qc Plane M) (a : Plane) (lambda : Plane → ℝ),
      a ∈ e.source ∧ e a = p ∧
      Qj (𝓡 2) (𝓡 2) ∞ e e.source ∧
      Qj (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ lambda e.source ∧
      (∀ x ∈ e.source, 0 < lambda x) ∧
      ∀ x ∈ e.source, ∀ v w : Plane,
        g.c7 e x v w = lambda x * inner ℝ v w := by
  obtain ⟨r, C, H, hr, -, -, ⟨F⟩⟩ := sN4 g D p
  have hzero : (0 : Plane) ∈ Metric.ball 0 (2 * r) := Metric.mem_ball_self (by positivity)
  obtain ⟨c, hc0, dMU, bK1, hcs, fao⟩ :=
    nUO F.e Metric.isOpen_ball F.he F.hlocal hzero
  obtain ⟨d, hd0, enW, hds, hdis, g7e⟩ :=
    nUP F.h F.D' Metric.isOpen_ball
      ((convex_ball (0 : Plane) (2 * r)).starConvex hzero) hzero
      (fun x hx => F.c7H x hx 0)
  let e : Qc Plane M := d.symm.trans c
  let P : Plane → ℝ := fun x => dkl F.h F.D' x 0
  let lambda : Plane → ℝ := fun x => (P (d.symm x))⁻¹
  have he0 : d 0 ∈ e.source := by
    refine ⟨d.map_source hd0, ?_⟩
    change d.symm (d 0) ∈ c.source
    rwa [d.left_inv hd0]
  have hP : Qv ℝ ∞ P := by
    apply (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.comp
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact F.D'.fDI
      (show Plane →L[ℝ] ℝ from EuclideanSpace.proj 0).contDiff.contDiffAt
  have hPpos (x : Plane) : 0 < P x := jh0 F.h F.D' x
  refine ⟨e, d 0, lambda, he0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change c (d.symm (d 0)) = p
    rw [d.left_inv hd0, bK1 hc0, F.he0]
  · change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (c ∘ d.symm) e.source
    exact hcs.comp ((contMDiffOn_iff_contDiffOn.mpr hdis).mono (fun _ hx => hx.1))
      (fun _ hx => hx.2)
  · change ContMDiffOn (𝓡 2) (𝓡 2) ∞ (d ∘ c.symm) e.target
    exact (contMDiff_iff_contDiff.mpr hds).comp_contMDiffOn
      (fao.mono (fun _ hx => hx.1))
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    exact (hP.contDiffAt.comp x (hdis.contDiffAt (d.open_target.mem_nhds hx.1))).inv
      (hPpos (d.symm x)).ne'
  · intro x _
    exact inv_pos.mpr (hPpos (d.symm x))
  · intro x hx v w
    have hz := enW (d.map_target hx.1)
    have hFi := (F.he.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)
    have hdi := (hdis.contDiffAt (d.open_target.mem_nhds hx.1)).differentiableAt (by simp)
    have heq : F.e ∘ d.symm =ᶠ[𝓝 x] (e : Plane → M) := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact (bK1 hy.2).symm
    rw [← g.c7r hFi hdi heq v w,
      ← F.bEK (d.symm x) hz]
    change F.h.inner (d.symm x) (fderiv ℝ d.symm x v) (fderiv ℝ d.symm x w) = _
    obtain ⟨hInv, d7⟩ := g7e (d.symm x) (d.map_target hx.1)
    rw [d7]
    obtain ⟨L, hL⟩ := hInv
    have hdL : HasFDerivAt d (L : Plane →L[ℝ] Plane) (d.symm x) := by
      rw [hL]
      exact (hds.differentiable (by simp) _).hasFDerivAt
    rw [(d.hasFDerivAt_symm hx.1 hdL).fderiv, ← hL]
    simp only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply]
    rfl
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.q6
open aO.Dirichlet
variable {M : Type*} [Qb M] [MeasurableSpace M] [BorelSpace M]
  [T3Space M] [PreconnectedSpace M] [CompactSpace M]
  [Ql (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem sOl (D : _root_.PoincareMT.aO g)
    (f : M → ℝ) (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (aJx : (∫ x, f x ∂g.e6) = 0) :
    ∃ U : M → ℝ, Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ U ∧
      ∀ x, -D.laplacian U x = f x := by
  let s : aep D univ :=
    ⟨f, hf, HasCompactSupport.of_compactSpace _, subset_univ _⟩
  let F := toDomainL2 D univ (s : aeI D univ)
  have bBY : (F : M → ℝ) =ᵐ[g.e6] f := by
    have h := toDomainL2_ae (s : aeI D univ)
    simp only [Measure.restrict_univ, toL2_coe] at h
    exact h.trans s.memLp.coeFn_toLp
  have sOm : (∫ x, F x ∂g.e6) = 0 :=
    (integral_congr_ae bBY).trans aJx
  obtain ⟨u, hu⟩ := sOn D F sOm
  have ayH (v : aeI D univ) :
      ⟪u, v⟫_ℝ - ⟪toL2 D univ u, toL2 D univ v⟫_ℝ =
        ⟪aEN D univ s, toL2 D univ v⟫_ℝ := by
    have h := hu v
    change ⟪u, v⟫_ℝ - ⟪toDomainL2 D univ u, toDomainL2 D univ v⟫_ℝ =
      ⟪toDomainL2 D univ (s : aeI D univ), toDomainL2 D univ v⟫_ℝ at h
    rw [enV MeasurableSet.univ, enV MeasurableSet.univ,
      toL2_coe] at h
    exact h
  obtain ⟨U, hUs, bKY⟩ := nUL (D := D)
    (by norm_num) isOpen_univ u (aEN D univ s) f hf s.memLp.coeFn_toLp ayH
  have nUM := contMDiffOn_univ.mp hUs
  have g9b : U =ᵐ[g.e6] (toL2 D univ u : M → ℝ) := by
    simpa only [Measure.restrict_univ] using bKY
  exact ⟨U, nUM, sOo u (aEN D univ s) f hf
    s.memLp.coeFn_toLp ayH nUM g9b⟩
theorem sNJ (D : _root_.PoincareMT.aO g)
    (f : M → ℝ) (hf : Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (aJx : (∫ x, f x ∂g.e6) = 0) :
    ∃ U : M → ℝ, Qk (𝓡 2) 𝓘(ℝ, ℝ) ∞ U ∧
      ∀ x, D.laplacian U x = f x := by
  obtain ⟨U, hU, hEq⟩ := sOl D
    (fun x => -f x) hf.neg (by rw [integral_neg, aJx, neg_zero])
  refine ⟨U, hU, fun x => ?_⟩
  have h := hEq x
  linarith
end PoincareMT.q6
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qp M] [Ql (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem sC0
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    {curve : ℝ → M} {a b : ℝ} (hab : a < b)
    (aak : g.og curve (Icc a b)) :
    ∃ C : ℝ≥0, ∀ p : M, ConcaveOn ℝ (Icc a b)
      (fun t => (g.edist p (curve t)).toReal ^ 2 - (C : ℝ) ^ 2 * t ^ 2) := by
  let : Bundle.RiemannianBundle (Qi (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have eHN : g.og curve (Ioo a b) := fun t ht =>
    aak t ⟨ht.1.le, ht.2.le⟩
  obtain ⟨C, hC⟩ := eHN.bxo hab
  refine ⟨C, fun p => ?_⟩
  have afe : Qw curve (Icc a b) := fun t ht =>
    (Conjugate.Realization.aVh aak ht).continuousAt.continuousWithinAt
  apply Poincare.Analysis.g7S
    (((g.aSv p).comp_continuousOn afe).pow 2)
  intro t ht ε hε
  have aTf : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  by_cases hpx : p = curve t
  · refine ⟨fun s => (C : ℝ) ^ 2 * (s - t) ^ 2, by fun_prop, ?_, ?_, ?_⟩
    · have hself : g.edist (curve t) (curve t) = 0 := by
        apply le_antisymm
        · simpa only [edist_dist, dist_self, ENNReal.ofReal_zero, mul_zero] using
            eHN.glJ hC ht ht
        · exact bot_le
      change (C : ℝ) ^ 2 * (t - t) ^ 2 = (g.edist p (curve t)).toReal ^ 2
      simp [hpx, hself]
    · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hd := eHN.glJ hC ht hs
      have hd' := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (_root_.edist_ne_top t s)) hd
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, edist_dist,
        Real.dist_eq, abs_sub_comm t s, ENNReal.toReal_ofReal (abs_nonneg _)] at hd'
      rw [hpx]
      calc
        (g.edist (curve t) (curve s)).toReal ^ 2 ≤ ((C : ℝ) * |s - t|) ^ 2 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hd' 2
        _ = (C : ℝ) ^ 2 * (s - t) ^ 2 := by rw [mul_pow, sq_abs]
    · have fO : deriv (fun s : ℝ => (C : ℝ) ^ 2 * (s - t) ^ 2) =
          fun s => (C : ℝ) ^ 2 * (2 * (s - t)) := by
        funext s
        convert! ((((hasDerivAt_id s).sub_const t).pow 2).const_mul ((C : ℝ) ^ 2)).deriv using 1
        simp
      have kJ := ((((hasDerivAt_id t).sub_const t).const_mul 2).const_mul
        ((C : ℝ) ^ 2)).deriv
      simp only [id_eq] at kJ
      rw [fO, kJ]
      linarith
  · obtain ⟨u, hu, ayF, arJ, hbound⟩ :=
      g.nQm D hcomplete hsec p aak aTf hpx hε
    have hnonneg : 0 ≤ g.inner (curve t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1) := by
      by_cases hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) curve t 1 = 0
      · simp [hv]
      · exact (g.pos _ _ hv).le
    have g7T := congrArg (fun x : ℝ => x ^ 2) (hC t ht)
    rw [cV, Real.sq_sqrt hnonneg] at g7T
    exact ⟨u, hu, ayF, arJ, by simpa only [g7T] using hbound⟩
end PoincareMT.RiemannianMetric
namespace Poincare.Riemannian.ayY
variable {M : Type*} [MetricSpace M]
theorem kI3 {ray : ℝ → M} (acX : a3Q ray)
    (x : M) (A : ℝ) :
    Tendsto (fun T : ℝ => (dist (ray T) x ^ 2 - A - T ^ 2) / (2 * T)) atTop
      (𝓝 (aiH ray x)) := by
  have hb := ckk acX x
  have hzero : Tendsto (fun T : ℝ =>
      ((aQY ray T x) ^ 2 - A) * T⁻¹ / 2) atTop (𝓝 0) := by
    simpa using (((hb.pow 2).sub (tendsto_const_nhds (x := A))).mul
      tendsto_inv_atTop_zero).div_const 2
  have hsum := hb.add hzero
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  dsimp [aQY]
  field_simp [hT.ne']
  ring
end Poincare.Riemannian.ayY
namespace PoincareMT.RiemannianMetric
open Poincare.Riemannian.ayY
variable {n : ℕ} {M : Type*} [MetricSpace M] [T3Space M]
  [Qp M] [Ql (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
theorem e9q
    (g : RiemannianMetric n M) (D : aO g)
    (hcomplete : mC g) (hsec : D.ahW)
    (hdist : ∀ x y : M, dist x y = (g.edist x y).toReal)
    {ray curve : ℝ → M} (acX : a3Q ray) {a b : ℝ}
    (aak : g.og curve (Icc a b)) :
    ConcaveOn ℝ (Icc a b) (Poincare.Riemannian.ayY.aiH ray ∘ curve) := by
  refine ⟨convex_Icc a b, ?_⟩
  intro x hx y hy α β hα hβ hsum
  simp only [Function.comp_apply, smul_eq_mul]
  by_cases hab : a < b
  · obtain ⟨C, hC⟩ := g.sC0 D hcomplete hsec hab aak
    have hleft :=
      ((kI3 acX (curve x) ((C : ℝ) ^ 2 * x ^ 2)).const_mul α).add
        ((kI3 acX (curve y) ((C : ℝ) ^ 2 * y ^ 2)).const_mul β)
    have hright := kI3 acX (curve (α * x + β * y))
      ((C : ℝ) ^ 2 * (α * x + β * y) ^ 2)
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h := (hC (ray T)).2 hx hy hα hβ hsum
    simp only [smul_eq_mul] at h
    simp only [hdist]
    apply (le_div_iff₀ (by positivity : 0 < 2 * T)).2
    field_simp [hT.ne']
    nlinarith
  · have hxa : x = a := by linarith [hx.1, hx.2]
    have hya : y = a := by linarith [hy.1, hy.2]
    have djW : α * x + β * y = a := by rw [hxa, hya, ← add_mul, hsum, one_mul]
    rw [djW, hxa, hya, ← add_mul, hsum, one_mul]
end PoincareMT.RiemannianMetric
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.akh
universe u
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem g7E
    {M : Type u} [Qb M]
    [Ql (Qa ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
    [T2Space M] [T3Space M] [SecondCountableTopology M]
    [Qp M] [CompactSpace M]
    (g : RiemannianMetric 3 M)
    (hsec : ∀ (x : M) (u v : Qi (𝓡 3) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1) :
    ∃ q : ajl 3 → M,
      Qk (𝓡 3) (𝓡 3) ∞ q ∧ Function.Surjective q ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q ∧
      ∀ x (u v : Qi (𝓡 3) x),
        g.inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x u)
          (mfderiv (𝓡 3) (𝓡 3) q x v) = (ady 3).inner x u v := by
  classical
  let : Small.{0} M := Poincare.Topology.SecondCountable.small M
  let : Ql (Qa ℝ (Fin 3)) (Shrink.{0} M) :=
    Poincare.Manifold.emu _ M
  let : Qh (𝓡 3) ∞ (Shrink.{0} M) :=
    Poincare.Manifold.gkr (𝓡 3) M
  let : T2Space (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).t2Space
  let : CompactSpace (Shrink.{0} M) :=
    (Poincare.Topology.SecondCountable.bBI M).compactSpace
  let e := (Poincare.Manifold.buK (𝓡 3) M).symm
  let h := g.atF e e.isLocalDiffeomorph
  have hm (x : Shrink.{0} M) (u v : Qi (𝓡 3) x) :
      h.inner x u v = g.inner (e x)
        (mfderiv (𝓡 3) (𝓡 3) e x u) (mfderiv (𝓡 3) (𝓡 3) e x v) := rfl
  have hs : ∀ (x : Shrink.{0} M) (u v : Qi (𝓡 3) x),
      h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≠ 0 →
        h.abj.oH x u v = 1 := by
    intro x u v huv
    have kq := h.abj.bdj
      g.abj isOpen_univ e.contMDiff.contMDiffOn
      (fun y _ a b => hm y a b) (mem_univ x)
    have heq : h.abj.oH x u v =
        g.abj.oH (e x)
          (mfderiv (𝓡 3) (𝓡 3) e x u) (mfderiv (𝓡 3) (𝓡 3) e x v) := by
      unfold aO.oH
      rw [kq]
      rfl
    rw [heq]
    exact hsec (e x) _ _ huv
  let p : M := Classical.choice inferInstance
  obtain ⟨f, hf, hfm⟩ := sBD h hs (e.symm p)
  let q : ajl 3 → M := e ∘ f
  have hq : Qk (𝓡 3) (𝓡 3) ∞ q := e.contMDiff.comp hf
  have hqm (x : ajl 3) (u v : Qi (𝓡 3) x) :
      g.inner (q x) (mfderiv (𝓡 3) (𝓡 3) q x u)
        (mfderiv (𝓡 3) (𝓡 3) q x v) = (ady 3).inner x u v := by
    change g.inner (e (f x)) (mfderiv (𝓡 3) (𝓡 3) (e ∘ f) x u)
      (mfderiv (𝓡 3) (𝓡 3) (e ∘ f) x v) = _
    rw [mfderiv_comp x (e.contMDiffAt.mdifferentiableAt (by simp))
      (hf.contMDiffAt.mdifferentiableAt (by simp))]
    exact (hfm x u v).symm
  have hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q :=
    Poincare.cd8 hq fun x =>
      (ady 3).aXJ g x (hqm x)
  have hrange : IsClopen (Set.range q) :=
    ⟨(isCompact_range hq.continuous).isClosed, hlocal.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let : Nonempty (ajl 3) :=
    ⟨⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp⟩⟩
  exact ⟨q, hq, Set.range_eq_univ.mp (hrange.eq_univ (Set.range_nonempty q)), hlocal, hqm⟩
end Poincare.Geometry.Riemannian.akh
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qb M] [T3Space M] [Qp M]
  [Ql (Qa ℝ (Fin (m + 1))) M]
  [Qh (𝓡 (m + 1)) ∞ M]
omit [T3Space M] [Qp M] in
private theorem g94 (g : RiemannianMetric (m + 1) M)
    (D : aO g) (c : ℝ) (f : M → ℝ) (x : M) :
    D.gradient (fun y => c * f y) x = c • D.gradient f x := by
  apply (g.akx x).injective
  ext v
  simp only [D.aha, bsq, map_smul, smul_apply,
    smul_eq_mul]
theorem sVz
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qi (𝓡 (m + 1)) y,
      0 ≤ D.e4 y v v)
    (γ : ℝ → M) (t : ℝ) (x : M) (hpx : γ t ≠ x) :
    ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
      Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ σ U ∧
      σ x = t - (g.edist (γ t) x).toReal ∧
      (∀ y ∈ U, σ y ≤ t - (g.edist (γ t) y).toReal) ∧
      g.inner x (D.gradient σ x) (D.gradient σ x) = 1 ∧
      -(2 * (m : ℝ) / (g.edist (γ t) x).toReal) ≤ D.laplacian σ x := by
  obtain ⟨U, ρ, hU, hx, hρ, heq, hle, oR, ab7⟩ :=
    g.kNF D hm hcomplete (k := 0)
      le_rfl (by simpa using m5) (γ t) x hpx
  have hρx := hρ.contMDiffAt (hU.mem_nhds hx)
  have hneg : Qq (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞
      (fun y => (-1 : ℝ) * ρ y) x := contMDiffAt_const.mul hρx
  refine ⟨U, (fun y => t + (-1) * ρ y), hU, hx, ?_, ?_, ?_, ?_, ?_⟩
  · exact contMDiffOn_const.add (contMDiffOn_const.mul hρ)
  · change t + (-1) * ρ x = t - (g.edist (γ t) x).toReal
    rw [heq]
    ring
  · intro y hy
    have := hle y hy
    linarith
  · rw [D.d2Q (hneg.mdifferentiableAt (by simp)) t,
      g94 g D (-1) ρ x]
    simpa only [map_smul, smul_apply, smul_eq_mul, neg_one_mul, neg_neg] using oR
  · rw [D.eob hneg t,
      D.beZ]
    simp only [mul_zero, add_zero] at ab7
    linarith
theorem nXt
    (g : RiemannianMetric (m + 1) M) (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {K : Set M} (hK : Qe K) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K, A ≤ (g.edist (γ t) x).toReal := by
  obtain ⟨R, hR⟩ := hK.bddAbove_image (g.aSv (γ 0)).continuousOn
  filter_upwards [eventually_ge_atTop (max 0 (A + R))] with t ht x hx
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have w8 : (g.edist (γ t) (γ 0)).toReal = t := by
    rw [hγ, sub_zero, abs_of_nonneg ht0, ENNReal.toReal_ofReal ht0]
  have hcomm : g.edist x (γ 0) = g.edist (γ 0) x := by
    let : Bundle.RiemannianBundle (Qi (𝓡 (m + 1)) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    exact Manifold.riemannianEDist_comm
  have adp := g.toReal_edist_triangle (γ t) x (γ 0)
  rw [w8, hcomm] at adp
  have hxR := hR (mem_image_of_mem _ hx)
  have hAR : A + R ≤ t := (le_max_right _ _).trans ht
  linarith
theorem nXu
    (g : RiemannianMetric (m + 1) M) (D : aO g)
    (hm : 0 < m) (hcomplete : mC g)
    (m5 : ∀ y : M, ∀ v : Qi (𝓡 (m + 1)) y,
      0 ≤ D.e4 y v v)
    (γ : ℝ → M)
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|)
    {K : Set M} (hK : Qe K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ K,
      ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
        Qj (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ σ U ∧
        σ x = t - (g.edist (γ t) x).toReal ∧
        (∀ y ∈ U, σ y ≤ t - (g.edist (γ t) y).toReal) ∧
        g.inner x (D.gradient σ x) (D.gradient σ x) = 1 ∧
        -ε ≤ D.laplacian σ x := by
  filter_upwards [g.nXt γ hγ hK
    (2 * (m : ℝ) / ε + 1)] with t ht x hx
  have hdist := ht x hx
  have hnonneg : 0 ≤ 2 * (m : ℝ) / ε := by positivity
  have hpos : 0 < (g.edist (γ t) x).toReal := by linarith
  have hpx : γ t ≠ x := by
    intro heq
    have hself := hγ t t
    rw [heq, sub_self, abs_zero, ENNReal.ofReal_zero] at hself
    rw [heq, hself, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨U, σ, hU, hxU, hσ, heq, hle, oR, ab7⟩ :=
    g.sVz D hm hcomplete m5 γ t x hpx
  refine ⟨U, σ, hU, hxU, hσ, heq, hle, oR, ?_⟩
  have hquot : 2 * (m : ℝ) / (g.edist (γ t) x).toReal ≤ ε := by
    apply (div_le_iff₀ hpos).2
    have h := (div_le_iff₀ hε).mp (show 2 * (m : ℝ) / ε ≤
      (g.edist (γ t) x).toReal by linarith)
    nlinarith
  linarith
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Ql (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem sVA (D : aO g)
    {u φ σ : M → ℝ} {U V : Set M} {x : M} {a : ℝ}
    (hU : IsOpen U) (hxU : x ∈ U)
    (hσ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U)
    (heq : σ x = u x) (hle : ∀ y ∈ U, σ y ≤ u y)
    (ab7 : a ≤ D.laplacian σ x)
    (hV : IsOpen V) (hxV : x ∈ V)
    (hφ : Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ V)
    (hmax : IsLocalMax (fun y => u y - φ y) x) :
    a ≤ D.laplacian φ x := by
  have hlocal : IsLocalMax (fun y => σ y - φ y) x := by
    filter_upwards [hU.mem_nhds hxU, hmax] with y hy hm
    change σ y - φ y ≤ σ x - φ x
    rw [heq]
    exact (sub_le_sub_right (hle y hy) _).trans hm
  have hsub := Dirichlet.kNG D (hU.inter hV)
    ((hσ.mono inter_subset_left).sub (hφ.mono inter_subset_right))
    ⟨hxU, hxV⟩ hlocal
  rw [Dirichlet.fES D (hU.inter hV)
    (hσ.mono inter_subset_left) (hφ.mono inter_subset_right) ⟨hxU, hxV⟩] at hsub
  linarith
theorem sVB (D : aO g)
    {K : Set M} (hK : Qe K) {u φ : M → ℝ} {a : ℝ}
    (hu : Qw u K)
    (hφ : Qk (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hsupport : ∀ x ∈ interior K,
      ∃ (U : Set M) (σ : M → ℝ), IsOpen U ∧ x ∈ U ∧
        Qj (𝓡 n) 𝓘(ℝ, ℝ) ∞ σ U ∧
        σ x = u x ∧ (∀ y ∈ U, σ y ≤ u y) ∧ a ≤ D.laplacian σ x)
    (ab7 : ∀ x ∈ interior K, D.laplacian φ x < a)
    (fq : ∀ x ∈ K, x ∉ interior K → u x ≤ φ x) :
    ∀ x ∈ K, u x ≤ φ x := by
  intro x hx
  by_contra aKA
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
    (hu.sub hφ.continuous.continuousOn)
  have hpos : 0 < u q - φ q :=
    (sub_pos.mpr (lt_of_not_ge aKA)).trans_le (hmax hx)
  have aEo : q ∈ interior K := by
    by_contra hnot
    exact (not_le_of_gt hpos) (sub_nonpos.mpr (fq q hq hnot))
  have hlocal : IsLocalMax (fun y => u y - φ y) q := by
    filter_upwards [isOpen_interior.mem_nhds aEo] with y hy
    exact hmax (interior_subset hy)
  obtain ⟨U, σ, hU, hqU, hσ, heq, hle, kNH⟩ := hsupport q aEo
  have af3 := D.sVA hU hqU hσ heq hle kNH
    isOpen_univ (mem_univ q) hφ.contMDiffOn hlocal
  exact (not_le_of_gt (ab7 q aEo)) af3
end PoincareMT.aO
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Ql (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
omit [Qh (𝓡 2) ∞ S] in
theorem kSh
    (e : Qc S (ℝ × ℝ))
    (he : Qj (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qj 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    {t : ℝ} (ht : (0, t) ∈ e.target) :
    Qq 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s : ℝ => e.symm (0, s)) t ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s : ℝ => e.symm (0, s)) t 1 =
        mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) (e.symm (0, t)) := by
  have h := aO.gpd e he hei (0, 0) (0, 1)
    (t := t) (by simpa using ht)
  have aak : (fun s : ℝ => e.symm ((0, 0) + s • (0, 1))) =
      fun s : ℝ => e.symm (0, s) := by
    funext s
    simp
  have hpoint := congrFun aak t
  dsimp only [TangentSpace] at h ⊢
  rw [aak, hpoint] at h
  exact h
theorem taN
    {g : RiemannianMetric 2 S} (D : aO g)
    (e f : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f f.source)
    (hfi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    (Q : RiemannianMetric.a5j g e) (R : RiemannianMetric.a5j g f)
    (het : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ e.target)
    (hft : ∀ s ∈ Icc (0 : ℝ) 1, (0, s) ∈ f.target)
    (himage : (fun s : ℝ => f.symm (0, s)) '' Icc (0 : ℝ) 1 =
      (fun s : ℝ => e.symm (0, s)) '' Icc (0 : ℝ) 1)
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})) :
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let Z := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f (fun _ => (0, 1))
    let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
    let W := fun x => (Real.sqrt (g.inner x (Z x) (Z x)))⁻¹ • Z x
    (∫ t in (0 : ℝ)..1, D.aLc R.first R.second W Z (f.symm (0, t))) +
      (∫ t in (0 : ℝ)..1, D.aLc Q.first Q.second T Y (e.symm (0, t))) = 0 := by
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
  let Z := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f (fun _ => (0, 1))
  let T := fun x => (Real.sqrt (g.inner x (Y x) (Y x)))⁻¹ • Y x
  let W := fun x => (Real.sqrt (g.inner x (Z x) (Z x)))⁻¹ • Z x
  let γ := fun t : ℝ => e.symm (0, t)
  let η := fun t : ℝ => f.symm (0, t)
  let φ := fun t : ℝ => (e (f.symm (0, t))).2
  obtain ⟨hsmooth, hbij, _, hpoint⟩ := n7d e f he hfi het hft himage
  obtain ⟨δ, _, hsign, rP⟩ :=
    tgi g e f he hei hf hfi Q R het hft himage hdisjoint
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ (φ t) = η t := hpoint t ht
  have hT : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) e.source :=
    (aO.jls g e he hei
      (v := (0, 1)) (by norm_num)).1
  have hW : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% W) f.source :=
    (aO.jls g f hf hfi
      (v := (0, 1)) (by norm_num)).1
  have hY : ContMDiffOn (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% Y) e.source :=
    fun x hx => (aO.eJ8 e he hei hx (0, 1)).contMDiffWithinAt
  have himg : φ '' uIcc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact hbij.image_eq
  have hφ (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt φ (deriv φ t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    exact ((hsmooth t ht).differentiableAt (by simp)).hasDerivAt
  have hφ' : ContinuousOn (deriv φ) (uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact ((hsmooth t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hγ (s : ℝ) (hs : s ∈ φ '' uIcc (0 : ℝ) 1) :
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ s := by
    rw [himg] at hs
    exact (kSh e he hei (het s hs)).1.mdifferentiableAt (by simp)
  have hγU : MapsTo γ (φ '' uIcc (0 : ℝ) 1) e.source := by
    intro s hs
    rw [himg] at hs
    exact e.map_target (het s hs)
  have hW' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ (φ t)) := by
    rw [hp t (Ioo_subset_Icc_self ht)]
    exact (hW.contMDiffAt (f.open_source.mem_nhds
      (f.map_target (hft t (Ioo_subset_Icc_self ht))))).mdifferentiableAt (by simp)
  have hv (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Y (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) 1 :=
    (kSh e he hei
      (het _ (hbij.mapsTo (Ioo_subset_Icc_self ht)))).2.symm
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      Z (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) t 1 := by
    have hlocal : γ ∘ φ =ᶠ[𝓝 t] η :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
        (fun s hs => hp s (Ioo_subset_Icc_self hs))
    dsimp only [TangentSpace] at hlocal ⊢
    rw [hlocal.mfderiv_eq, hp t (Ioo_subset_Icc_self ht)]
    exact (kSh f hf hfi (hft t (Ioo_subset_Icc_self ht))).2.symm
  have l7 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : Z (γ (φ t)) ≠ 0 := by
    dsimp only [TangentSpace]
    rw [hp t (Ioo_subset_Icc_self ht)]
    exact aO.fbz f hf hfi (v := (0, 1)) (by norm_num)
      (f.map_target (hft t (Ioo_subset_Icc_self ht)))
  have hdet (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      g.bV2 (γ (φ t)) (Q.first (γ (φ t))) (Q.second (γ (φ t)))
        (R.first (γ (φ t))) (R.second (γ (φ t))) = δ := by
    rw [hp t (Ioo_subset_Icc_self ht)]
    exact hsign t (Ioo_subset_Icc_self ht)
  have hcancel := D.tgj
    e.open_source Q.fbk Q.fF1 hT hY Q.dNH Q.dNI Q.orthogonal
    zero_le_one hφ hφ' hγ hγU hW' hv hz hdet l7
    (fun _ _ => rfl) (fun _ _ => rfl) rP
  have heq : (∫ t in (0 : ℝ)..1, D.aLc R.first R.second W Z (γ (φ t))) =
      ∫ t in (0 : ℝ)..1, D.aLc R.first R.second W Z (η t) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [hp t (Ioo_subset_Icc_self ht)]
  rw [heq] at hcancel
  exact hcancel
end PoincareMT.Topology.Surface
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {S : Type*} [Qb S]
  [Ql (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
omit [Qh (𝓡 2) ∞ S] in
private theorem n7f
    {eta gamma : ℝ → S} (c : ℝ)
    (kN : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) gamma 0)
    (heq : EqOn eta (fun t => gamma (c * t)) (Icc (0 : ℝ) 1)) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) eta (Icc (0 : ℝ) 1) 0 1 =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) gamma 0 1 := by
  have jw : HasDerivAt (fun t : ℝ => c * t) c 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
  have dk8 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) gamma (c * 0) := by
    simpa using kN
  calc
    _ = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => gamma (c * t))
        (Icc (0 : ℝ) 1) 0 1 :=
      congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) => L 1)
        (mfderivWithin_congr_of_mem heq (by simp))
    _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (gamma ∘ (fun t => c * t)) 0 1 :=
      congrArg (fun L : ℝ →L[ℝ] Qa ℝ (Fin 2) => L 1)
        (mfderivWithin_eq_mfderiv
          ((uniqueDiffOn_Icc zero_lt_one 0 (by simp)).uniqueMDiffWithinAt)
          (dk8.comp 0 jw.differentiableAt.mdifferentiableAt))
    _ = _ := by
      have h := aO.dym dk8 jw
      dsimp only [TangentSpace] at h ⊢
      convert h using 1
      exact congrArg (fun t : ℝ => c •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) gamma t 1 : Qa ℝ (Fin 2)))
        (mul_zero c).symm
namespace Topology.Surface.aeO
variable {r : S → ℝ} {p : S}
  {P : aeO r p} {x : Bool × Bool → S}
namespace aqm
variable (B : aqm P x)
theorem tgE (i : Bool × Bool) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face i).boundary 2).map
        (Icc (0 : ℝ) 1) 0 1 =
      (if i.1 then B.scale else -B.scale) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (fun t : ℝ => P.aBb (true, true) (t, 0)) 0 1 := by
  apply n7f
  · have hsource : (0 : ℝ × ℝ) ∈ (P.aBb (true, true)).source :=
      P.dNZ _ ⟨⟨le_rfl, P.anr.le⟩, ⟨le_rfl, P.anr.le⟩⟩
    have jU := (P.kSj (true, true)).contMDiffAt
      ((P.aBb (true, true)).open_source.mem_nhds hsource)
    have w8 : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    exact (jU.comp 0 (f := fun t : ℝ => (t, (0 : ℝ)))
      w8.contMDiffAt).mdifferentiableAt (by simp)
  · intro t ht
    rw [B.c8l i t ht]
    change P.bxL (aey P.center i (t * B.scale, 0)) =
      P.bxL (aey P.center (true, true)
        ((if i.1 then B.scale else -B.scale) * t, 0))
    congr 1
    rcases i with ⟨i, j⟩
    cases i <;> cases j <;> simp [awP, mul_comm]
theorem tgF (i : Bool × Bool) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face i).boundary 1).map
        (Icc (0 : ℝ) 1) 0 1 =
      (if i.2 then B.scale else -B.scale) •
        mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
          (fun t : ℝ => P.aBb (true, true) (0, t)) 0 1 := by
  apply n7f
  · have hsource : (0 : ℝ × ℝ) ∈ (P.aBb (true, true)).source :=
      P.dNZ _ ⟨⟨le_rfl, P.anr.le⟩, ⟨le_rfl, P.anr.le⟩⟩
    have jU := (P.kSj (true, true)).contMDiffAt
      ((P.aBb (true, true)).open_source.mem_nhds hsource)
    have w8 : Qk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (jU.comp 0 (f := fun t : ℝ => ((0 : ℝ), t))
      w8.contMDiffAt).mdifferentiableAt (by simp)
  · intro t ht
    rw [B.dkV i t ht]
    change P.bxL (aey P.center i (0, t * B.scale)) =
      P.bxL (aey P.center (true, true)
        (0, (if i.2 then B.scale else -B.scale) * t))
    congr 1
    rcases i with ⟨i, j⟩
    cases i <;> cases j <;> simp [awP, mul_comm]
theorem s7r (g : RiemannianMetric 2 S) :
    (∑ i : Bool, ∑ j : Bool,
      g.agT p
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face (i, j)).boundary 2).map
          (Icc (0 : ℝ) 1) 0 1)
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) ((B.face (i, j)).boundary 1).map
          (Icc (0 : ℝ) 1) 0 1)) = 2 * Real.pi := by
  simp_rw [B.tgE, B.tgF]
  simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true, neg_smul,
    g.cPh, g.eJQ,
    g.b9u p _ _ B.iO,
    g.cPf p _ _ B.iO]
  ring
end aqm
end Topology.Surface.aeO
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Set VectorField
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Ql (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
noncomputable def anp
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2))) (i j : Fin 3) :
    Qi (𝓡 2) (F (b i)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) 0 1
noncomputable def au8 (g : RiemannianMetric 2 S)
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2))) (i : Fin 3) : ℝ :=
  g.agT (F (b i))
    (anp F b i (i.succAbove 0))
    (anp F b i (i.succAbove 1))
omit [Qh (𝓡 2) ∞ S] in
theorem bzY
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i j : Fin 3) :
    anp F b i j =
      mfderiv (𝓡 2) (𝓡 2) F (b i) (b j - b i) := by
  have hi : b i ∈ F.source := hsource (subset_convexHull ℝ (range b) (mem_range_self i))
  have hFi := (hF.contMDiffAt (F.open_source.mem_nhds hi)).mdifferentiableAt (by simp)
  have hd : HasDerivAt (fun t : ℝ => AffineMap.lineMap (b i) (b j) t) (b j - b i) 0 := by
    simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, one_smul, id_eq]
      using ((hasDerivAt_id (0 : ℝ)).smul_const (b j - b i)).add_const (b i)
  have h := congrArg (fun L => L 1) (mfderiv_comp (0 : ℝ)
    (by simpa using hFi) hd.differentiableAt.mdifferentiableAt)
  dsimp only [TangentSpace] at h ⊢
  simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h
  rw [AffineMap.lineMap_apply_zero] at h
  exact h
omit [Qh (𝓡 2) ∞ S] in
theorem kQr
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i j : Fin 3) :
    anp F b i j =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2)
        (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) (Icc (0 : ℝ) 1) 0 1 := by
  have hi : AffineMap.lineMap (b i) (b j) (0 : ℝ) ∈ F.source := by
    simpa using hsource (subset_convexHull ℝ (range b) (mem_range_self i))
  have aak := (hF.contMDiffAt (F.open_source.mem_nhds hi)).comp 0
    (AffineMap.contDiff_lineMap (b i) (b j)).contMDiff.contMDiffAt
  change ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞
    (fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t)) 0 at aak
  dsimp only [TangentSpace]
  rw [mfderivWithin_eq_mfderiv
    ((uniqueDiffOn_Icc zero_lt_one 0 (by simp)).uniqueMDiffWithinAt)
    (aak.mdifferentiableAt (by simp))]
  rfl
omit [Qh (𝓡 2) ∞ S] in
theorem gpi
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (i j : Fin 3) :
    anp F b i j =
      mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b)
        (fun _ => aAu j - aAu i) (F (b i)) := by
  let e := awf F b
  have hi : aAu i ∈ e.target := by
    apply fby F b hsource
    fin_cases i <;> norm_num [aAu]
  have h := (aO.gpd e
    (ce0 F b hFi)
    (cyV F b hF)
    (aAu i) (aAu j - aAu i)
    (t := 0) (by simpa using hi)).2
  have aak : (fun t : ℝ => e.symm (aAu i +
      t • (aAu j - aAu i))) =
      fun t : ℝ => F (AffineMap.lineMap (b i) (b j) t) := by
    funext t
    rw [show aAu i + t •
        (aAu j - aAu i) =
        AffineMap.lineMap (aAu i) (aAu j) t by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      abel]
    exact fbq F b i j t
  dsimp only [TangentSpace] at h ⊢
  rw [aak] at h
  have hz : aAu i +
      (0 : ℝ) • (aAu j - aAu i) =
      aAu i := by simp
  rw [hz] at h
  change anp F b i j =
    mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b)
      (fun _ => aAu j - aAu i)
      ((awf F b).symm (aAu i)) at h
  rw [kRa] at h
  exact h
omit [Qh (𝓡 2) ∞ S] in
theorem cPg
    (F : Qc (Qa ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (Qa ℝ (Fin 2)))
    (hF : Qj (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qj (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) {i j : Fin 3} (hij : i ≠ j) :
    anp F b i j ≠ 0 := by
  rw [gpi F b hF hFi hsource]
  apply aO.fbz (awf F b)
    (ce0 F b hFi)
    (cyV F b hF)
  · intro hzero
    have hv := sub_eq_zero.mp hzero
    have hbij := congrArg (bEV b) hv
    rw [cGJ, cGJ] at hbij
    exact hij (b.ind.injective hbij).symm
  · rw [← kRa F b i]
    apply (awf F b).map_target
    apply fby F b hsource
    fin_cases i <;> norm_num [aAu]
theorem tbB (g : RiemannianMetric 2 S)
    (F : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S)
    (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)))
    (hF : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : ContMDiffOn (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) :
    let e := awf F b
    let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0))
    let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1))
    let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (-1, 1))
    (∑ i : Fin 3, au8 g F b i) =
      g.agT (F (b 0)) (X (F (b 0))) (Y (F (b 0))) +
      g.agT (F (b 1)) (-X (F (b 1))) (V (F (b 1))) +
      g.agT (F (b 2)) (-Y (F (b 2))) (-V (F (b 2))) := by
  dsimp only
  simp only [au8, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g.agT (F (b 0)) (anp F b 0 1)
      (anp F b 0 2) +
    (g.agT (F (b 1)) (anp F b 1 0)
      (anp F b 1 2) +
    g.agT (F (b 2)) (anp F b 2 0)
      (anp F b 2 1)) = _
  simp only [gpi F b hF hFi hsource]
  change g.agT (F (b 0))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 0))).inverse
        ((1, 0) - (0, 0)))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 0))).inverse
        ((0, 1) - (0, 0))) +
    (g.agT (F (b 1))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 1))).inverse
        ((0, 0) - (1, 0)))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 1))).inverse
        ((0, 1) - (1, 0))) +
    g.agT (F (b 2))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 2))).inverse
        ((0, 0) - (0, 1)))
      ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (awf F b) (F (b 2))).inverse
        ((1, 0) - (0, 1)))) = _
  rw [show ((0, 1) : ℝ × ℝ) - (1, 0) = (-1, 1) by ext <;> norm_num,
    show ((1, 0) : ℝ × ℝ) - (0, 1) = -(-1, 1) by ext <;> norm_num]
  simp only [show ((0, 0) : ℝ × ℝ) = 0 from rfl, sub_zero, zero_sub, map_neg,
    mpullback, add_assoc]
end PoincareMT.Topology.Surface
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
open Poincare.Geometry.Manifold.ahV
open Poincare.Geometry.Riemannian.akh
private abbrev E1 := Qa Real (Fin 1)
private abbrev E2 := Qa Real (Fin 2)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : Qa Real (Fin 3)) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
private instance : Fact (Module.finrank Real E2 = 1 + 1) := ⟨by simp⟩
private instance : Ql (E1 × Real) (S1 × Real) :=
  prodChartedSpace E1 S1 Real Real
private instance : Qh 𝓘(Real, E1 × Real) ∞ (S1 × Real) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓡 1) (I' := 𝓘(Real, Real)) S1 Real
private instance : Nonempty S1 := by
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E2))).mpr
    (by norm_num : (0 : Real) ≤ 1)
  exact ⟨⟨x, hx⟩⟩
theorem mtv
    {F : S1 × Real -> S2} {s : Set (S1 × Real)} (hs : IsOpen s)
    (hF : Qj Iprod (𝓡 2) ∞ F s) (hinj : InjOn F s)
    (hbij : ∀ z ∈ s, Function.Bijective (mfderiv Iprod (𝓡 2) F z)) :
    ∃ e : Qc (S1 × Real) S2,
      e.source = s ∧ (e : S1 × Real -> S2) = F ∧
      Qj Iprod (𝓡 2) ∞ e e.source ∧
      Qj (𝓡 2) Iprod ∞ e.symm e.target := by
  let U : Opens (S1 × Real) := ⟨s, hs⟩
  have hFu : Qk Iprod (𝓡 2) ∞ (fun z : U => F z) := by
    intro z
    exact (hF.contMDiffAt (hs.mem_nhds z.property)).comp z (contMDiff_subtype_val z)
  have hbu (z : U) : Function.Bijective
      (mfderiv Iprod (𝓡 2) (fun w : U => F w) z) := by
    rw [djr U F
      ((hF.contMDiffAt (hs.mem_nhds z.property)).mdifferentiableAt (by simp))]
    exact hbij z z.property
  have hopen : IsOpenMap (fun z : U => F z) := by
    apply IsOpenMap.of_nhds_le
    intro z
    have hsm : Qq 𝓘(Real, E1 × Real) (𝓡 2) ∞ (fun z : U => F z) z := by
      simpa only [modelWithCornersSelf_prod] using hFu z
    have hbm : Function.Bijective
        (mfderiv 𝓘(Real, E1 × Real) (𝓡 2) (fun z : U => F z) z) := by
      rw [modelWithCornersSelf_prod]
      exact hbu z
    exact (Poincare.Geometry.Manifold.fCp
      hsm hbm).ge
  let p := hinj.toPartialEquiv F s
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict p hF.continuousOn hopen hs
  refine ⟨e, rfl, rfl, hF, ?_⟩
  intro y hy
  have hx : e.symm y ∈ s := e.map_target hy
  have hleft : ∀ᶠ z in 𝓝 (e.symm y), e.symm (F z) = z := by
    filter_upwards [hs.mem_nhds hx] with z hz
    exact e.left_inv hz
  have hsm : Qq 𝓘(Real, E1 × Real) (𝓡 2) ∞ F (e.symm y) := by
    simpa only [modelWithCornersSelf_prod] using hF.contMDiffAt (hs.mem_nhds hx)
  have hbm : Function.Bijective (mfderiv 𝓘(Real, E1 × Real) (𝓡 2) F (e.symm y)) := by
    rw [modelWithCornersSelf_prod]
    exact hbij _ hx
  have yQ := Poincare.Geometry.Manifold.gkx
    hsm hbm hleft
  have hright : F (e.symm y) = y := e.right_inv hy
  rw [hright] at yQ
  simpa only [modelWithCornersSelf_prod] using yQ.contMDiffWithinAt
theorem mtw
    {h : S2 -> Real} (hh : Qk (𝓡 2) 𝓘(Real, Real) ∞ h)
    {F : S1 × Real -> S2} {s : Set (S1 × Real)} (hs : IsOpen s)
    (hF : Qj Iprod (𝓡 2) ∞ F s) (c : Real)
    (ju : ∀ z ∈ s, h (F z) = c + z.2)
    (sO : ∀ z ∈ s,
      Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun q => F (q, z.2)) z.1)) :
    ∀ z ∈ s, Function.Bijective (mfderiv Iprod (𝓡 2) F z) := by
  intro z hz
  have hFd := (hF.contMDiffAt (hs.mem_nhds hz)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z ((hh (F z)).mdifferentiableAt (by simp)) hFd
  have heq : h ∘ F =ᶠ[𝓝 z] (fun w : S1 × Real => c + w.2) :=
    eventuallyEq_of_mem (hs.mem_nhds hz) ju
  have zID : mfderiv Iprod 𝓘(Real, Real) (fun w : S1 × Real => c + w.2) z =
      ContinuousLinearMap.snd Real E1 Real := by
    change mfderiv Iprod 𝓘(Real, Real) ((fun _ : S1 × Real => c) + Prod.snd) z = _
    rw [mfderiv_add mdifferentiableAt_const mdifferentiableAt_snd,
      mfderiv_const, zero_add, mfderiv_snd]
    rfl
  rw [heq.mfderiv_eq, zID] at hchain
  have hinj : Function.Injective (mfderiv Iprod (𝓡 2) F z : E1 × Real →L[Real] E2) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change mfderiv Iprod (𝓡 2) F z w = 0 at hw
    have ht : w.2 = 0 := by
      have he := congrArg (fun L : E1 × Real →L[Real] Real => L w) hchain
      change w.2 = mfderiv (𝓡 2) 𝓘(Real, Real) h (F z)
        (mfderiv Iprod (𝓡 2) F z w) at he
      simpa only [hw, map_zero] using he
    have hq : w.1 = 0 := by
      apply sO z hz
      rw [map_zero]
      rw [mfderiv_prod_eq_add_apply hFd, ht, map_zero, add_zero] at hw
      exact hw
    exact Prod.ext hq ht
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V := E1 × Real) (V₂ := E2)
    (by simp [Module.finrank_prod, E1, E2])).mp hinj⟩
private theorem zIE
    {h : S2 -> Real} (hh : Qk (𝓡 2) 𝓘(Real, Real) ∞ h)
    (c : Real) (hc : ∀ p, h p = c -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0) :
    ∃ ε : Real, 0 < ε ∧ ∀ p, h p ∈ Icc (c - ε) (c + ε) ->
      mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0 := by
  have hclosed := Poincare.Geometry.Manifold.nMa (hh.of_le (by simp))
  have hnot : c ∈ (h '' {p : S2 | mfderiv (𝓡 2) 𝓘(Real, Real) h p = 0})ᶜ := by
    rintro ⟨p, hp, hpc⟩
    exact hc p hpc hp
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hnot)
  refine ⟨r / 2, by positivity, ?_⟩
  intro p hp aqb
  have hd : h p ∈ ball c r := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hp.1, hp.2]
  exact hball hd ⟨p, aqb, rfl⟩
theorem zIF
    {h : S2 -> Real} (U : Opens S2) (c : Real)
    (hcompact : Qe ((U : Set S2) ∩ h ⁻¹' {c}))
    (p : akZ h U c) :
    aai h U c '' connectedComponent p =
      connectedComponentIn (h ⁻¹' {c}) (aai h U c p) := by
  let L := (U : Set S2) ∩ h ⁻¹' {c}
  let e : akZ h U c ≃ₜ L :=
    { toFun := fun x => ⟨aai h U c x, x.val.property, x.property⟩
      invFun := fun x => ⟨⟨x, x.property.1⟩, x.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((bHy h U c).continuous).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have he := e.image_connectedComponentIn (mem_univ p)
  simp only [Set.image_univ, e.surjective.range_eq, connectedComponentIn_univ] at he
  have hpL : aai h U c p ∈ L := ⟨p.val.property, p.property⟩
  have eOa : aai h U c p ∈ h ⁻¹' {c} := p.property
  have himage : aai h U c '' connectedComponent p =
      connectedComponentIn L (aai h U c p) := by
    rw [connectedComponentIn_eq_image hpL]
    change aai h U c '' connectedComponent p = Subtype.val '' connectedComponent (e p)
    rw [← he, image_image]
    rfl
  rw [himage]
  apply Subset.antisymm (connectedComponentIn_mono _ inter_subset_right)
  apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn eOa)
  have hclopen : IsClopen ((Subtype.val : (h ⁻¹' {c}) -> S2) ⁻¹' L) := by
    refine ⟨hcompact.isClosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : (h ⁻¹' {c}) -> S2) ⁻¹' L =
        Subtype.val ⁻¹' (U : Set S2) := by
      ext x
      exact and_iff_left x.property
    rw [heq]
    exact U.isOpen.preimage continuous_subtype_val
  rw [connectedComponentIn_eq_image eOa]
  rintro y ⟨x, hx, rfl⟩
  exact hclopen.connectedComponent_subset hpL hx
theorem qtQ
    {h : S2 -> Real} (U : Opens S2) (c : Real)
    (kL : h ⁻¹' {c} ⊆ (U : Set S2)) (p : akZ h U c) :
    aai h U c '' connectedComponent p =
      connectedComponentIn (h ⁻¹' {c}) (aai h U c p) := by
  let e : akZ h U c ≃ₜ (h ⁻¹' {c}) :=
    { toFun := fun x => ⟨aai h U c x, x.property⟩
      invFun := fun x => ⟨⟨x, kL x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((bHy h U c).continuous).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have he := e.image_connectedComponentIn (mem_univ p)
  simp only [Set.image_univ, e.surjective.range_eq, connectedComponentIn_univ] at he
  have hp : aai h U c p ∈ h ⁻¹' {c} := p.property
  rw [connectedComponentIn_eq_image hp]
  change aai h U c '' connectedComponent p = Subtype.val '' connectedComponent (e p)
  rw [← he, image_image]
  rfl
theorem qtT
    {h : S2 -> Real} (hh : Qk (𝓡 2) 𝓘(Real, Real) ∞ h)
    (c : Real) (hc : ∀ p, h p = c -> mfderiv (𝓡 2) 𝓘(Real, Real) h p ≠ 0)
    (p : S2) (hp : h p = c) :
    ∃ ε : Real, 0 < ε ∧ ∃ F : Qc (S1 × Real) S2,
      F.source = univ ×ˢ Ioo (-ε) ε ∧
      Qj Iprod (𝓡 2) ∞ F F.source ∧
      Qj (𝓡 2) Iprod ∞ F.symm F.target ∧
      (∀ q t, t ∈ Ioo (-ε) ε -> h (F (q, t)) = c + t) ∧
      range (fun q : S1 => F (q, 0)) = connectedComponentIn (h ⁻¹' {c}) p := by
  obtain ⟨ε, hε, l7⟩ := zIE hh c hc
  let a := c - ε
  let b := c + ε
  have hab : a ≤ b := by dsimp [a, b]; linarith
  obtain ⟨U, _, _, _, kL, hreg, V, δ, Φ, hV, acR, hVU, hδ,
    hΦ, eYj, qtW, ao2⟩ :=
    f2X hh hab l7
  have qtX : c ∈ Icc a b := by dsimp [a, b]; constructor <;> linarith
  have mtx : h ⁻¹' {c} ⊆ (U : Set S2) :=
    inter_eq_right.mp (kL c qtX)
  let := ahu hh U hreg 1 a
  let := alx hh U hreg 1 a
  let := ahu hh U hreg 1 c
  let := alx hh U hreg 1 c
  let pc : akZ h U c := ⟨⟨p, mtx hp⟩, hp⟩
  obtain ⟨ec, hec⟩ := ao2 c qtX
  obtain ⟨d⟩ := qtP hh U hreg c mtx pc
  let C := Poincare.atD E1 pc
  let k : S1 -> akZ h U c := fun q => (d q : akZ h U c)
  have hk : Qk (𝓡 1) (𝓡 1) ∞ k := contMDiff_subtype_val.comp d.contMDiff
  have bB0 : Function.Injective k := Subtype.val_injective.comp d.injective
  have czG (q : S1) : Function.Injective (mfderiv (𝓡 1) (𝓡 1) k q) := by
    change Function.Injective (mfderiv (𝓡 1) (𝓡 1) (Subtype.val ∘ d) q)
    rw [mfderiv_comp q ((contMDiff_subtype_val (n := ∞) (d q)).mdifferentiableAt (by simp))
      (d.contMDiff.mdifferentiable (by simp) q), a6g]
    exact (d.mfderivToContinuousLinearEquiv (by simp) q).injective
  let L : S1 -> akZ h U a := ec.symm ∘ k
  have hL : Qk (𝓡 1) (𝓡 1) ∞ L := ec.symm.contMDiff.comp hk
  have c3W : Function.Injective L := ec.symm.injective.comp bB0
  have d5S (q : S1) : Function.Injective (mfderiv (𝓡 1) (𝓡 1) L q) := by
    rw [show L = ec.symm ∘ k from rfl,
      mfderiv_comp q (ec.symm.contMDiff.mdifferentiable (by simp) (k q))
        (hk.mdifferentiable (by simp) q)]
    exact (ec.symm.mfderivToContinuousLinearEquiv (by simp) (k q)).injective.comp (czG q)
  let j : S1 -> S2 := aai h U a ∘ L
  have hj : Qk (𝓡 1) (𝓡 2) ∞ j :=
    (aTb hh U hreg 1 a).comp hL
  have hjV (q : S1) : j q ∈ V := acR ⟨(L q).val.property, (L q).property⟩
  let G : S1 × Real -> S2 := fun z => Φ (c + z.2 - a, j z.1)
  let s : Set (S1 × Real) := univ ×ˢ Ioo (-ε) ε
  have hs : IsOpen s := isOpen_univ.prod isOpen_Ioo
  have htime {t : Real} (ht : t ∈ Ioo (-ε) ε) : c + t ∈ Icc a b := by
    dsimp [a, b]
    constructor <;> linarith [ht.1, ht.2]
  have hG : Qj Iprod (𝓡 2) ∞ G s := by
    apply hΦ.comp
      (((contMDiff_const.add contMDiff_snd).sub contMDiff_const).prodMk
        (hj.comp contMDiff_fst)).contMDiffOn
    intro z hz
    exact ⟨⟨by dsimp [a]; linarith [hz.2.1],
      by dsimp [a, b]; linarith [hz.2.2]⟩, hjV z.1⟩
  have ju (z : S1 × Real) (hz : z ∈ s) : h (G z) = c + z.2 := by
    obtain ⟨et, het⟩ := ao2 (c + z.2) (htime hz.2)
    rw [show G z = aai h U (c + z.2) (et (L z.1)) from (het _).symm]
    exact (et (L z.1)).property
  have bqU : InjOn G s := by
    intro z hz w hw heq
    have ht : z.2 = w.2 := by
      have := congrArg h heq
      rw [ju z hz, ju w hw] at this
      linarith
    obtain ⟨et, het⟩ := ao2 (c + z.2) (htime hz.2)
    have hq : z.1 = w.1 := by
      apply c3W
      apply et.injective
      apply (bHy h U (c + z.2)).injective
      change aai h U (c + z.2) (et (L z.1)) =
        aai h U (c + z.2) (et (L w.1))
      rw [het, het]
      simpa only [G, j, Function.comp_apply, ht] using heq
    exact Prod.ext hq ht
  have sO (z : S1 × Real) (hz : z ∈ s) :
      Function.Injective (mfderiv (𝓡 1) (𝓡 2) (fun q => G (q, z.2)) z.1) := by
    let := ahu hh U hreg 1 (c + z.2)
    let := alx hh U hreg 1 (c + z.2)
    obtain ⟨et, het⟩ := ao2 (c + z.2) (htime hz.2)
    have heq : (fun q => G (q, z.2)) = aai h U (c + z.2) ∘ et ∘ L := by
      funext q
      exact (het (L q)).symm
    rw [heq, mfderiv_comp z.1
      ((aTb hh U hreg 1 (c + z.2)).mdifferentiable (by simp) _)
      ((et.contMDiff.comp hL).mdifferentiable (by simp) _),
      mfderiv_comp z.1 (et.contMDiff.mdifferentiable (by simp) _)
        (hL.mdifferentiable (by simp) _)]
    exact (eGW hh U hreg 1 (c + z.2) _).comp
      ((et.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (d5S _))
  obtain ⟨F, hFs, hFG, hF, auc⟩ :=
    mtv hs hG bqU
      (mtw hh hs hG c ju sO)
  refine ⟨ε, hε, F, hFs, hF, auc, ?_, ?_⟩
  · intro q t ht
    rw [hFG]
    exact ju (q, t) ⟨mem_univ _, ht⟩
  · have agO (q : S1) : F (q, 0) = aai h U c (k q) := by
      rw [hFG]
      change Φ (c + 0 - a, aai h U a (ec.symm (k q))) = _
      rw [add_zero, ← hec, ec.apply_symm_apply]
    simp_rw [agO]
    change range (fun q => aai h U c (k q)) =
      connectedComponentIn (h ⁻¹' {c}) (aai h U c pc)
    rw [← qtQ U c mtx pc]
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨k q, (d q).property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨q, hq⟩ := d.surjective ⟨y, hy⟩
      exact ⟨q, congrArg (fun z : C => aai h U c z.val) hq⟩
end Poincare.Manifold.kG
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Nested
open ahp
private abbrev E2 := Qa Real (Fin 2)
private def mqf (a : Real) (ha : a ≠ 0) :
    Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞ where
  toFun x := WithLp.toLp 2 ![a * x 0, x 1]
  invFun x := WithLp.toLp 2 ![x 0 / a, x 1]
  left_inv x := by ext i; fin_cases i <;> simp [ha]
  right_inv x := by
    ext i
    fin_cases i
    · change a * (x 0 / a) = x 0
      field_simp
    · rfl
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    apply (contDiff_piLp 2).mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := Real) (0 : Fin 2)).contDiff.div_const a
    · exact (EuclideanSpace.proj (𝕜 := Real) (1 : Fin 2)).contDiff
theorem zy1
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : A 1 '' closedBall 0 1 ⊆ A 0 '' ball 0 1)
    (hB : B 1 '' closedBall 0 1 ⊆ B 0 '' ball 0 1)
    {r t a w : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (ha : 0 < a) (haw : a < w) (hwr : w ≤ aFW r t)
    (u6 : ∀ i : Fin 2, ∀ s ∈ Ioo (-w) w,
      bcQ t (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1))
    (eYn : ∀ x ∈ aiU r,
      x ∈ (A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (d2z : ∀ x ∈ aiU r,
      x ∈ (B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    let P := (fun z : Real × Real =>
      bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
        (Icc (-a) a ×ˢ Icc 0 1)
    ∃ K : Set E2, IsCompact K ∧ Disjoint K P ∧
      ∃ dQ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, dQ 0 x = x) ∧
        ContDiff Real ∞ (fun z : Real × E2 => dQ z.1 z.2) ∧
        ContDiff Real ∞ (fun z : Real × E2 => (dQ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → dQ u x = x) ∧
        (∀ i, dQ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        (∀ i, dQ 1 '' (A i '' sphere 0 1) = B i '' sphere 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧ P ⊆ U ∧ ∀ u, EqOn (dQ u) id U := by
  let R := (mqf a ha.ne').trans (iHf ht)
  have hR (s u : Real) : R (WithLp.toLp 2 ![s, u]) =
      bcQ t (WithLp.toLp 2 ![a * s, u]) := rfl
  have ahM (s : Real) (hs : s ∈ Ioo (-(w / a)) (w / a)) :
      a * s ∈ Ioo (-w) w := by
    constructor
    · have h := (div_lt_iff₀ ha).mp (show -w / a < s by simpa only [neg_div] using hs.1)
      nlinarith
    · have h := (lt_div_iff₀ ha).mp hs.2
      nlinarith
  have zy2 (i : Fin 2) (s : Real) (hs : s ∈ Ioo (-(w / a)) (w / a)) :
      R (WithLp.toLp 2 ![s, (i : Real)]) ∈
        (A i '' sphere (0 : E2) 1) ∩ (B i '' sphere (0 : E2) 1) := by
    rw [hR]
    exact u6 i _ (ahM s hs)
  have kO (s : Real) (hs : s ∈ Ioo (-(w / a)) (w / a)) :
      Disjoint ((fun u : Real => R (WithLp.toLp 2 ![s, u])) '' Ioo 0 1)
        (((A 0 '' sphere (0 : E2) 1) ∪ (A 1 '' sphere (0 : E2) 1)) ∪
          ((B 0 '' sphere (0 : E2) 1) ∪ (B 1 '' sphere (0 : E2) 1))) := by
    apply disjoint_left.mpr
    rintro x ⟨u, hu, rfl⟩ hx
    dsimp only at hx
    rw [hR] at hx
    have hs' := ahM s hs
    have zy3 : a * s ∈ Ioo (-aFW r t) (aFW r t) :=
      ⟨(neg_le_neg hwr).trans_lt hs'.1, hs'.2.trans_le hwr⟩
    have hsq := qpK hr ht htr
      (z := WithLp.toLp 2 ![a * s, u]) (by simpa using zy3)
      (by simpa using Ioo_subset_Icc_self hu)
    have ju := qpL ht
      (z := WithLp.toLp 2 ![a * s, u]) (by simpa using hu)
    have heq : -(bcQ t (WithLp.toLp 2 ![a * s, u]) 0)^2 +
        (bcQ t (WithLp.toLp 2 ![a * s, u]) 1)^2 = -t := by
      rcases hx with hx | hx
      · exact eYn _ hsq hx
      · exact d2z _ hsq hx
    exact (ne_of_gt ju) heq
  have himage : (fun z : Real × Real => R (WithLp.toLp 2 ![z.1, z.2])) ''
      (Icc (-1) 1 ×ˢ Icc 0 1) =
      (fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
        (Icc (-a) a ×ˢ Icc 0 1) := by
    ext y
    constructor
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      exact ⟨(a * s, u), ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, hu⟩,
        (hR s u).symm⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      refine ⟨(s / a, u), ⟨⟨?_, ?_⟩, hu⟩, ?_⟩
      · apply (le_div_iff₀ ha).mpr
        linarith [hs.1]
      · apply (div_le_iff₀ ha).mpr
        linarith [hs.2]
      · change R (WithLp.toLp 2 ![s / a, u]) =
          bcQ t (WithLp.toLp 2 ![s, u])
        rw [hR]
        congr 2
        field_simp
  obtain ⟨K, hK, hKP, dQ, bi2, cDb, f20, b7n, hmatch, U, hU, hPU, eYo⟩ :=
    zyT A B hA hB R
      ((one_lt_div ha).mpr haw) zy2 kO
  refine ⟨K, hK, himage ▸ hKP, dQ, bi2, cDb, f20, b7n, hmatch, ?_,
    U, hU, himage ▸ hPU, eYo⟩
  intro i
  have hf (D : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞) :
      frontier (D '' closedBall 0 1) = D '' sphere 0 1 := by
    have h := D.toHomeomorph.image_frontier (closedBall (0 : E2) 1)
    rw [frontier_closedBall _ one_ne_zero] at h
    exact h.symm
  rw [← hf, ← hf, ← hmatch i]
  exact (dQ 1).toHomeomorph.image_frontier _
end Poincare.Manifold.kG.akl.Nested
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.akl.Terminal
open ahp
private abbrev E2 := Qa Real (Fin 2)
private theorem zDp
    (D H : Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hfix : ∀ x ∈ D '' sphere (0 : E2) 1, H x = x) :
    H '' (D '' closedBall 0 1) = D '' closedBall 0 1 := by
  have ciq : (D.trans H).toHomeomorph '' sphere (0 : E2) 1 =
      D.toHomeomorph '' sphere (0 : E2) 1 := by
    change (H ∘ D) '' sphere (0 : E2) 1 = D '' sphere 0 1
    rw [image_comp]
    exact (image_congr hfix).trans (image_id _)
  have hdim : 1 < Module.rank Real E2 := by
    rw [← Module.finrank_eq_rank]
    norm_num
  have h := (D.trans H).toHomeomorph.eX9
    D.toHomeomorph hdim ciq
  change (H ∘ D) '' closedBall (0 : E2) 1 = D '' closedBall 0 1 at h
  simpa only [image_comp] using h
theorem zzq
    (A B : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
    (hA : Disjoint (A 0 '' closedBall 0 1) (A 1 '' closedBall 0 1))
    (hB : Disjoint (B 0 '' closedBall 0 1) (B 1 '' closedBall 0 1))
    {r t w a ρ : Real} (hr : 0 < r) (ht : 0 < t) (htr : t < r ^ 2)
    (hw : 0 < w) (hwr : w ≤ aFW r t)
    (hρ : 0 < ρ) (hρa : ρ < a) (haw : a < w)
    (hstart : ∀ s ∈ Ioo (-w) w, aUW t 1 s ∈
      (A 0 '' sphere (0 : E2) 1) ∩ (B 0 '' sphere (0 : E2) 1))
    (ax8 : ∀ s ∈ Ioo (-w) w, aUW t 0 s ∈
      (A 1 '' sphere (0 : E2) 1) ∩ (B 1 '' sphere (0 : E2) 1))
    (eYn : ∀ x ∈ aiU r,
      x ∈ frontier (A 0 '' closedBall 0 1) ∪ frontier (A 1 '' closedBall 0 1) →
      -(x 0)^2 + (x 1)^2 = -t)
    (d2z : ∀ x ∈ aiU r,
      x ∈ frontier (B 0 '' closedBall 0 1) ∪ frontier (B 1 '' closedBall 0 1) →
      -(x 0)^2 + (x 1)^2 = -t) :
    ρ < r ∧ ∃ K : Set E2, Qe K ∧
      Disjoint K ((fun z : Real × Real =>
        bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
          (Icc (-a) a ×ˢ Icc 0 1)) ∧
      Disjoint K (agC ρ) ∧
      ∃ Φ : Real → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞,
        (∀ x, Φ 0 x = x) ∧
        Qv Real ∞ (fun z : Real × E2 => Φ z.1 z.2) ∧
        Qv Real ∞ (fun z : Real × E2 => (Φ z.1).symm z.2) ∧
        (∀ u x, x ∉ K → Φ u x = x) ∧
        (∀ i, Φ 1 '' (A i '' closedBall 0 1) = B i '' closedBall 0 1) ∧
        ∃ U : Set E2, IsOpen U ∧
          ((fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
            (Icc (-a) a ×ˢ Icc 0 1)) ⊆ U ∧
          agC ρ ⊆ U ∧ ∀ u, EqOn (Φ u) id U := by
  have ha : 0 < a := hρ.trans hρa
  let σ := min a (Real.sqrt t)
  have hσ : 0 < σ := lt_min ha (Real.sqrt_pos.mpr ht)
  obtain ⟨_, K, hK, hKP, _, Φ, hΦ0, hΦs, hΦi, bJO, f28,
      V, hV, hPV, _, hΦV⟩ :=
    zzZ
      A B hA hB hr ht htr hw hwr ha haw hσ (min_le_left _ _) (min_le_right _ _)
      hstart ax8 eYn d2z
  let P := (fun z : Real × Real => bcQ t (WithLp.toLp 2 ![z.1, z.2])) ''
    (Icc (-a) a ×ˢ Icc 0 1)
  let W := V ∩ Kᶜ
  have hW : IsOpen W := hV.inter hK.isClosed.isOpen_compl
  have hPW : P ⊆ W := fun x hx => ⟨hPV hx, fun hk => disjoint_left.mp hKP hk hx⟩
  have har : t + a ^ 2 < r ^ 2 := by
    have hlt := haw.trans_le hwr
    have hs := f3l htr.le
    have hp := bUy htr
    nlinarith
  obtain ⟨J, _, h4O, mrJ, H, auH, iHO, f3m⟩ :=
    qrw hr ht hρ hρa har W hW hPW
  have hHP (x : E2) (hx : x ∈ P) : H x = x := by
    obtain ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ := hx
    apply iHO
    change |(2 * u - 1) * Real.sqrt (t + s ^ 2)| ≤ Real.sqrt (t + s ^ 2)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hu' : |2 * u - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
    simpa using mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg _)
  have bs7 (D : Fin 2 → Diffeomorph (𝓡 2) (𝓡 2) E2 E2 ∞)
      (oW : ∀ x ∈ aiU r,
        x ∈ frontier (D 0 '' closedBall 0 1) ∪ frontier (D 1 '' closedBall 0 1) →
        -(x 0)^2 + (x 1)^2 = -t) (i : Fin 2) :
      H '' (D i '' closedBall 0 1) = D i '' closedBall 0 1 := by
    apply zDp
    intro x hx
    apply auH
    intro hxJ
    apply disjoint_left.mp mrJ hxJ
    apply oW x (h4O hxJ)
    have cW : x ∈ frontier (D i '' closedBall 0 1) := by
      have he := (D i).toHomeomorph.image_frontier (closedBall (0 : E2) 1)
      rw [frontier_closedBall (0 : E2) one_ne_zero] at he
      exact he ▸ hx
    fin_cases i
    · exact Or.inl cW
    · exact Or.inr cW
  have hHA := bs7 A eYn
  have hHB := bs7 B d2z
  have f3n (i : Fin 2) : H.symm '' (B i '' closedBall 0 1) = B i '' closedBall 0 1 := by
    calc
      H.symm '' (B i '' closedBall 0 1) = H.symm '' (H '' (B i '' closedBall 0 1)) :=
        congrArg (image H.symm) (hHB i).symm
      _ = B i '' closedBall 0 1 := H.toEquiv.symm_image_image _
  let Ψ (u : Real) := (H.trans (Φ u)).trans H.symm
  let L := H.symm '' K
  have hL : Qe L := hK.image H.symm.continuous
  have cvR (u : Real) (x : E2) (hx : x ∉ L) : Ψ u x = x := by
    have hHx : H x ∉ K := fun hh => hx ⟨H x, hh, H.symm_apply_apply x⟩
    change H.symm (Φ u (H x)) = x
    rw [bJO u _ hHx, H.symm_apply_apply]
  have hLP : Disjoint L P := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have he : y = H.symm y := (H.apply_symm_apply y).symm.trans (hHP _ hx)
    exact disjoint_left.mp hKP hy (he.symm ▸ hx)
  have bOR : Disjoint L (agC ρ) := by
    apply disjoint_left.mpr
    rintro x ⟨y, hy, rfl⟩ hx
    have hh := (f3m (mem_image_of_mem H hx)).2
    rw [H.apply_symm_apply] at hh
    exact hh hy
  have hρr : ρ < r := hρa.trans ((haw.trans_le hwr).trans (gNW hr ht htr))
  refine ⟨hρr, L, hL, hLP, bOR, Ψ, ?_, ?_, ?_, cvR, ?_,
    H ⁻¹' W, hW.preimage H.continuous, ?_, ?_, ?_⟩
  · intro x
    change H.symm (Φ 0 (H x)) = x
    rw [hΦ0, H.symm_apply_apply]
  · exact H.symm.contDiff.comp (hΦs.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · exact H.symm.contDiff.comp (hΦi.comp (contDiff_fst.prodMk (H.contDiff.comp contDiff_snd)))
  · intro i
    change (H.symm ∘ Φ 1 ∘ H) '' (A i '' closedBall 0 1) = _
    rw [image_comp, image_comp, hHA i, f28 i, f3n i]
  · intro x hx
    change H x ∈ W
    rw [hHP x hx]
    exact hPW hx
  · intro x hx
    exact f3m (mem_image_of_mem H hx)
  · intro u x hx
    change H.symm (Φ u (H x)) = x
    rw [hΦV u hx.1, id_eq, H.symm_apply_apply]
end Poincare.Manifold.kG.akl.Terminal
end
end
section
open Set Geometry
namespace Geometry.SimplicialComplex.azB
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qu E] (T : azB E)
open Classical in
theorem iWC (p : (T.marked 2).vertices)
    (ah0 : (p : E) ∈ (T.marked 1).space) :
    ∃ a : Bool → (E), a false ≠ a true ∧
      c8 ℝ
        (T.aCI {(p : E)} ∩ (T.marked 1).space)
        {a false, a true} ∧
      Qw (T.height p) ((T.aiQ p).space ∩ (T.marked 1).space) ∧
      ((T.aiQ p).space ∩ (T.marked 1).space) ∩ {x | T.height p x = 0} =
        T.aCI {(p : E)} ∩ (T.marked 1).space ∧
      (((T.aiQ p).space ∩ (T.marked 1).space) ∩
        ((T.aiQ p).link p).space) ∩ {x | T.height p x = 0} =
          {a false, a true} := by
  classical
  obtain ⟨u, v, huv, hA, _, hinter⟩ := T.iWD p ah0
  let a : Bool → (E) := fun k => if k then v else u
  let F := (T.aiQ p).space ∩ (T.marked 1).space
  let Q := F ∩ ((T.aiQ p).link p).space
  let A := T.aCI {(p : E)} ∩ (T.marked 1).space
  have hFU : F ⊆ T.ad3 {(p : E)} :=
    fun _ hx => ⟨hx.1, T.aoY_region hx.2⟩
  have hzero (x : E) (hx : x ∈ F) :
      T.height p x = 0 ↔ x ∈ (T.marked 2).space :=
    T.cpQ p (Finset.mem_singleton_self _) (hFU hx)
  have a5e : F ∩ {x | T.height p x = 0} = A := by
    ext x
    constructor
    · intro hx
      exact ⟨(T.cpR p).symm.subset
        ⟨hx.1.1, (hzero x hx.1).mp hx.2⟩, hx.1.2⟩
    · intro hx
      have hxB := (T.cpR p).subset hx.1
      exact ⟨⟨hxB.1, hx.2⟩, (hzero x ⟨hxB.1, hx.2⟩).mpr hxB.2⟩
  have hAF : A ⊆ F :=
    fun _ hx => ⟨((T.cpR p).subset hx.1).1, hx.2⟩
  have hAQ : A ∩ Q = {u, v} := by
    rw [← hinter]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.1.1, hx.2.2⟩,
      fun hx => ⟨hx.1, hAF hx.1, hx.2.2⟩⟩
  have hQzero : Q ∩ {x | T.height p x = 0} = {u, v} := by
    rw [← hAQ]
    ext x
    exact ⟨fun hx => ⟨a5e.subset ⟨hx.1.1, hx.2⟩, hx.1⟩,
      fun hx => ⟨hx.2, (a5e.symm.subset hx.1).2⟩⟩
  exact ⟨a, huv, hA,
    (T.dZP p (Finset.mem_singleton_self _)).mono hFU,
    a5e, hQzero⟩
end Geometry.SimplicialComplex.azB
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I" => Icc (-1 : ℝ) 1
local notation "I+" => Icc (0 : ℝ) 1
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qu E]
  {T : azB E} {P : dZQ T} {p : (T.marked 2).vertices}
open Classical in
theorem kmn.iW0 (F : kmn P p) :
    ∃ H : (T.aCI {(p : E)} ×ˢ I :
        Set ((E) × ℝ)) ≃ₜ T.ad3 {(p : E)},
      H.f8 ∧
      (∀ (x : E) (hx : x ∈ T.aCI {(p : E)}),
        (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x) ∧
      (∀ (x : (E) × ℝ)
        (hx : x ∈ (T.ak6 {(p : E)} ∩ (T.marked 2).space) ×ˢ I),
        (H ⟨x, ⟨(T.duV p).1 hx.1, hx.2⟩⟩ : E) = F.map x) ∧
      (∀ x : (T.aCI {(p : E)} ×ˢ I :
          Set ((E) × ℝ)),
        (H x : E) ∈ (T.marked 1).space ↔
          (x : (E) × ℝ).1 ∈ (T.marked 1).space) ∧
      (∀ x : (T.aCI {(p : E)} ×ˢ I : Set (E × ℝ)),
        0 ≤ T.height p (H x) ↔ 0 ≤ (x : E × ℝ).2) ∧
      ∀ x : (T.aCI {(p : E)} ×ˢ I : Set (E × ℝ)),
        T.height p (H x) ≤ 0 ↔ (x : E × ℝ).2 ≤ 0 := by
  classical
  let B := T.aCI {(p : E)}
  let N := T.ad3 {(p : E)}
  let Q := T.ak6 {(p : E)}
  let q := Q ∩ (T.marked 2).space
  let h := T.height p
  let Np := N ∩ {x | 0 ≤ h x}
  let Nm := N ∩ {x | h x ≤ 0}
  let Sp := (Q ∩ {x | 0 ≤ h x}) ∪ B
  let Sm := (Q ∩ {x | h x ≤ 0}) ∪ B
  have hB : c8 (ℝ × ℝ) B q := T.duV p
  have hQN : Q ⊆ N := T.abwK _
  have hbase : B = N ∩ (T.marked 2).space := rfl
  have dhD (x : E) (hx : x ∈ N) : x ∈ B ↔ h x = 0 := by
    have he := T.cpQ p (Finset.mem_singleton_self _) hx
    rw [hbase]
    exact (and_iff_right hx).trans he.symm
  have kS (x : E × ℝ) (hx : x ∈ q ×ˢ I) : F.map x ∈ B ↔ x.2 = 0 := by
    rw [dhD _ (hQN (F.inside hx))]
    constructor
    · intro he
      exact le_antisymm ((F.negative x hx).mp he.le) ((F.positive x hx).mp he.ge)
    · intro ht
      exact le_antisymm ((F.negative x hx).mpr ht.le) ((F.positive x hx).mpr ht.ge)
  have iW4 := T.fwZ p 1 one_ne_zero
  have abwL : c8 C3 Np Sp ∧ (Sp \ B).Nonempty := by
    simpa only [Np, Sp, h, B, N, Q, azB.height, one_mul] using iW4
  obtain ⟨a5s, aKQ⟩ := abwL
  have fvC := T.fwZ p (-1) (by norm_num)
  have iW5 : c8 C3 Nm Sm ∧ (Sm \ B).Nonempty := by
    simpa only [Nm, Sm, h, B, N, Q, azB.height,
      neg_mul, one_mul, neg_nonneg] using fvC
  obtain ⟨iW6, dfj⟩ := iW5
  have aeB : q ×ˢ I+ ⊆ q ×ˢ I := fun _ hx =>
    ⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩
  obtain ⟨K, hK, hKs, _⟩ := F.afd
  let a : (E × ℝ) →ᵃ[ℝ] ℝ :=
    -(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap.toAffineMap
  obtain ⟨L, hL, hLs⟩ := K.bKa hK {a}
  have bQL : L.space = q ×ˢ I+ := by
    rw [hLs, hKs]
    ext x
    simp only [Finset.mem_singleton, forall_eq, mem_inter_iff, mem_prod, mem_Icc]
    change (((x.1 ∈ q ∧ -1 ≤ x.2 ∧ x.2 ≤ 1) ∧ -x.2 ≤ 0) ↔
      (x.1 ∈ q ∧ 0 ≤ x.2 ∧ x.2 ≤ 1))
    constructor
    · exact fun hx => ⟨hx.1.1, neg_nonpos.mp hx.2, hx.1.2.2⟩
    · exact fun hx => ⟨⟨hx.1, (by linarith [hx.2.1]), hx.2.2⟩,
        neg_nonpos.mpr hx.2.1⟩
  have hFp : fF F.map (q ×ˢ I+) := by
    rw [← bQL]
    exact F.afd.restrict L hL (bQL.subset.trans aeB)
  let r : E × ℝ →ᴬ[ℝ] E × ℝ :=
    (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
      (-(ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap)
  have hr : fF r (q ×ˢ I+) :=
    ⟨L, hL, bQL, L.wY r⟩
  have aLk : MapsTo r (q ×ˢ I+) (q ×ˢ I) := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change -x.2 ∈ I
    constructor <;> linarith [hx.2.1, hx.2.2]
  let Fm := F.map ∘ r
  have hFm : fF Fm (q ×ˢ I+) := F.afd.comp hr aLk
  have him : InjOn Fm (q ×ˢ I+) := by
    intro x hx y hy he
    have he' := F.injective (aLk hx) (aLk hy) he
    change (x.1, -x.2) = (y.1, -y.2) at he'
    have fO := congrArg (fun z : E × ℝ => z.1) he'
    have kJ := congrArg (fun z : E × ℝ => z.2) he'
    exact Prod.ext fO (neg_injective kJ)
  have iW7 : MapsTo F.map (q ×ˢ I+) Sp := by
    intro x hx
    exact Or.inl ⟨F.inside (aeB hx), (F.positive x (aeB hx)).mpr hx.2.1⟩
  have dSu : MapsTo Fm (q ×ˢ I+) Sm := by
    intro x hx
    exact Or.inl ⟨F.inside (aLk hx),
      (F.negative (r x) (aLk hx)).mpr (neg_nonpos.mpr hx.2.1)⟩
  have iW8 (x : E) (hx : x ∈ q) : Fm (x, 0) = x := by
    change F.map (x, -(0 : ℝ)) = x
    rw [neg_zero]
    exact F.central x hx
  have iW9 (x : E × ℝ) (hx : x ∈ q ×ˢ I+) : Fm x ∈ B ↔ x.2 = 0 := by
    change F.map (r x) ∈ B ↔ x.2 = 0
    rw [kS _ (aLk hx)]
    change -x.2 = 0 ↔ x.2 = 0
    exact neg_eq_zero
  obtain ⟨HP, hHP, fw0, iXa, _, _⟩ := a5s.fuq hB
    subset_union_right aKQ F.map hFp (F.injective.mono aeB) iW7 F.central
    (fun x hx => kS x (aeB hx))
  obtain ⟨HM, hHM, iXb, iXc, _, _⟩ := iW6.fuq hB
    subset_union_right dfj Fm hFm him dSu iW8 iW9
  have nZ : Nm ∩ Np = B := by
    ext x
    constructor
    · intro hx
      exact (dhD x hx.1.1).mpr (le_antisymm hx.1.2 hx.2.2)
    · intro hx
      have hxN := (hbase.subset hx).1
      have hz := (dhD x hxN).mp hx
      exact ⟨⟨hxN, hz.le⟩, hxN, hz.ge⟩
  have hcover : Nm ∪ Np = N := by
    ext x
    constructor
    · exact fun hx => hx.elim And.left And.left
    · intro hx
      exact (le_total (h x) 0).elim (fun hz => Or.inl ⟨hx, hz⟩)
        (fun hz => Or.inr ⟨hx, hz⟩)
  obtain ⟨H, hH, cWw, cV0, _, mo, abH⟩ :=
    hB.abwJ HM HP hHM hHP iXb fw0 nZ hcover
  have hcenter (x : E) (hx : x ∈ B) :
      (H ⟨(x, 0), ⟨hx, by norm_num, zero_le_one⟩⟩ : E) = x :=
    (cWw                   (x, 0) ⟨hx, le_rfl, zero_le_one⟩).trans (fw0 x hx)
  have kH (x : E × ℝ) (hx : x ∈ q ×ˢ I) :
      (H ⟨x, ⟨hB.1 hx.1, hx.2⟩⟩ : E) = F.map x := by
    by_cases ht : 0 ≤ x.2
    · exact (cWw x ⟨hB.1 hx.1, ht, hx.2.2⟩).trans
        (iXa x ⟨hx.1, ht, hx.2.2⟩)
    · have ht' : x.2 ≤ 0 := (lt_of_not_ge ht).le
      have hy : (x.1, -x.2) ∈ q ×ˢ I+ :=
        ⟨hx.1, neg_nonneg.mpr ht', by linarith [hx.2.1]⟩
      have hval := (cV0 x ⟨hB.1 hx.1, hx.2.1, ht'⟩).trans
        (iXc (x.1, -x.2) hy)
      have hvalue : Fm (x.1, -x.2) = F.map x := by
        change F.map (x.1, - -x.2) = F.map x
        simp only [neg_neg, Prod.mk.eta]
      exact hval.trans hvalue
  refine ⟨H, hH, hcenter, kH, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hxF
      obtain ⟨y, hy, hyx⟩ := F.fwY ⟨(H x).property.1, hxF⟩
      have he : H ⟨y, ⟨hB.1 hy.1, hy.2⟩⟩ = H x :=
        Subtype.ext ((kH y hy).trans hyx)
      have hey : y = (x : E × ℝ) := congrArg Subtype.val (H.injective he)
      have hyF : y.1 ∈ (T.marked 1).space := (F.proper y hy).mp (hyx.symm ▸ hxF)
      exact congrArg Prod.fst hey ▸ hyF
    · intro hxF
      have hxq : (x : E × ℝ).1 ∈ q := by
        rw [show q = T.ak6 {(p : E)} ∩ (T.marked 2).space from rfl,
          T.cWy]
        exact Or.inr ⟨x.property.1, hxF⟩
      rw [kH (x : E × ℝ) ⟨hxq, x.property.2⟩]
      exact (F.proper x ⟨hxq, x.property.2⟩).mpr hxF
  · intro x
    simpa only [Np, mem_inter_iff, mem_ofPred_eq, (H x).property, true_and] using mo x
  · intro x
    simpa only [Nm, mem_inter_iff, mem_ofPred_eq, (H x).property, true_and] using abH x
end Geometry.SimplicialComplex
end
section
open Set Geometry Geometry.SimplicialComplex unitInterval
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abBt
    {E X ι κ : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qu E] [Qb X] [Nonempty X] [Finite κ]
    {e : ι → Qc X V3} {N Y F : Set X}
    (hN : j3 e N) (hY : IsOpen Y) (j8 : Y ∩ frontier N = F)
    (K : SimplicialComplex ℝ E) (f : E → X) (hfY : MapsTo f K.space Y)
    (a b : κ → K.vertices) (hab : ∀ k, (a k : E) ≠ b k)
    (alO : ∀ k, {(a k : E), (b k : E)} ∈ K.faces)
    (hinj : Function.Injective (fun k => ({(a k : E), (b k : E)} : Finset E)))
    (B : κ → Qc X V3)
    (lV : ∀ k i, (e i).symm.trans (B k) ∈ jz V3)
    (hsource : ∀ k, MapsTo f (K.jZ (a k)).space (B k).source)
    (jU : ∀ k, (K.jZ (a k)).n9 (B k ∘ f))
    (U : κ → Set X) (hU : ∀ k, IsOpen (U k)) (hUY : ∀ k, U k ⊆ Y)
    (hfU : ∀ k, MapsTo f (segment ℝ (a k : E) (b k : E)) (U k)) :
    ∃ (T : SimplicialComplex ℝ E) (G : C(I × T.space, X))
      (g : E → X) (p : K.vertices → C(I, X)),
      T.faces.Finite ∧ T ≤ K ∧ T.space = ⋃ k, segment ℝ (a k : E) (b k : E) ∧
      (∀ v, p v 0 = f v) ∧ (∀ v t, p v t ∈ Y) ∧
      (∀ v : K.vertices, f v ∉ F → ∀ t, p v t = f v) ∧
      (∀ v (t : I), 0 < (t : ℝ) → p v t ∉ F) ∧
      (∀ z, G z ∈ Y) ∧
      (∀ k (t s : I) (hx : AffineMap.lineMap (a k : E) (b k : E) (s : ℝ) ∈ T.space),
        G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (s : ℝ), hx⟩) ∈ U k ∧
        B k (G (t, ⟨AffineMap.lineMap (a k : E) (b k : E) (s : ℝ), hx⟩)) =
          AffineMap.lineMap (B k (p (a k) t)) (B k (p (b k) t)) (s : ℝ)) ∧
      (∀ k (t : I) (ha : (a k : E) ∈ T.space) (hb : (b k : E) ∈ T.space),
        G (t, ⟨a k, ha⟩) = p (a k) t ∧ G (t, ⟨b k, hb⟩) = p (b k) t) ∧
      (∀ x : T.space, G (0, x) = f x) ∧
      (∀ x : T.space, G (1, x) = g x) ∧ e5 e g T.space := by
  obtain ⟨p, H, q, hp0, hpY, bM6, c5L, hHU, j6, hstart, hfinal, hPL, aae⟩ :=
    hN.abBh hY j8 K f hfY a b alO B lV
      hsource jU U hU hfU
  obtain ⟨T, G, g, hT, hTK, hTS, hG, hG0, hG1, abw⟩ :=
    abBC e hN.cover hN.compatible K a b hab alO hinj f p H
      j6 hstart q hfinal hPL
  refine ⟨T, G, g, p, hT, hTK, hTS, hp0, hpY, bM6, c5L, ?_, ?_, ?_, hG0, hG1, abw⟩
  · rintro ⟨t, x⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hTS.subset x.property)
    rw [segment_eq_image_lineMap] at hk
    obtain ⟨s, hs, heq⟩ := hk
    have u7 : G (t, x) = H k (t, ⟨s, hs⟩) := by
      have hh := hG k t ⟨s, hs⟩ (heq.symm ▸ x.property)
      simpa only [heq] using hh
    rw [u7]
    exact hUY k (hHU k (t, ⟨s, hs⟩))
  · intro k t s hx
    rw [hG k t s hx]
    exact ⟨hHU k (t, s), aae k t s⟩
  · intro k t ha hb
    have hga := hG k t 0 (by simpa using ha)
    have hgb := hG k t 1 (by simpa using hb)
    exact ⟨(by simpa using hga.trans (j6 k t).1),
      (by simpa using hgb.trans (j6 k t).2)⟩
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
open AbstractSimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {E X ι : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qu E] [Qb X]
theorem fvq
    (e : ι → OpenPartialHomeomorph X V3)
    (K J : SimplicialComplex ℝ E) (hJK : J ≤ K) (hJ : J.faces.Finite)
    (g : E → X) (N : Set X)
    (hgi : InjOn g K.space) (cW : MapsTo g J.space (frontier N))
    (ac6 : ∀ p ∈ K.vertices, ∃ C : OpenPartialHomeomorph X V3,
      (∀ k, (e k).symm.trans C ∈ jz V3) ∧
      MapsTo g (K.jZ p).space C.source ∧
      (K.jZ p).n9 (C ∘ g) ∧
      (C.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (n : V3),
        ell.contLinear n = 1 ∧ ∀ y ∈ C.source, y ∈ N ↔ 0 ≤ ell (C y))) :
    let charts := {H : OpenPartialHomeomorph X V3 |
      ∀ k, (e k).symm.trans H ∈ jz V3}
    let q : charts → OpenPartialHomeomorph X V3 := Subtype.val
    ∀ (hq : ∀ H D, (q H).symm.trans (q D) ∈ jz V3)
      (label : ∀ H, LocallyConstant {z : J.space | g z ∈ (q H).source} buv),
      (∀ H D (z : J.space) (hH : g z ∈ (q H).source) (hD : g z ∈ (q D).source),
        (label D ⟨z, hD⟩).val =
          a8o q hq H D ⟨g z, hH, hD⟩ * (label H ⟨z, hH⟩).val) →
      ∃ (number : J.vertices ↪ ℕ)
        (sigma : Triangle J.lJ.toPreAbstractSimplicialComplex → ZMod 2),
        ∀ (t u : Triangle J.lJ.toPreAbstractSimplicialComplex), t ≠ u →
          ∀ s : Edge J.lJ.toPreAbstractSimplicialComplex,
            s.val ⊆ t.val → s.val ⊆ u.val →
            (sigma t + aqM number t.val s.val) +
              (sigma u + aqM number u.val s.val) = 1 := by
  classical
  intro charts q hq label apo
  let := (J.asy hJ).fintype
  let V := J.vertices
  let Q := J.lJ.toPreAbstractSimplicialComplex
  let number : V ↪ ℕ :=
    ⟨fun v => (Fintype.equivFin V v).val, by
      intro v w h
      exact (Fintype.equivFin V).injective (Fin.ext h)⟩
  have abCB (t : Triangle Q) := km1 number t.val t.property.2
  choose p bMK aSN gmK using abCB
  let v : V ↪ E := Function.Embedding.subtype _
  let face (t : Triangle Q) := t.val.map v
  let point (t : Triangle Q) : Fin 3 → E := v ∘ p t
  have n8 (t : Triangle Q) : face t ∈ J.faces := t.property.1
  have m24 (t : Triangle Q) : Finset.univ.image (point t) = face t := by
    dsimp only [point, face]
    rw [Finset.image_comp, aSN]
    exact (Finset.map_eq_image _ _).symm
  have m26 (t : Triangle Q) (k : Fin 3) : point t k ∈ face t := by
    rw [← m24]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have rg1 (t : Triangle Q) : AffineIndependent ℝ (point t) := by
    let f : Fin 3 ↪ face t := ⟨fun k => ⟨point t k, m26 t k⟩, by
      intro k l he
      exact bMK t (v.injective (congrArg (fun z : face t => (z : E)) he))⟩
    exact (J.indep (n8 t)).comp_embedding f
  let b : Module.Basis (Fin 3) ℝ V3 := Pi.basisFun ℝ (Fin 3)
  have hsign (t : Triangle Q) := abCA e K J hJK g N hgi cW
    ac6 b (face t) (n8 t) (point t) (rg1 t) (m26 t) hq label apo
  choose sign hnonzero acM using hsign
  refine ⟨number, fun t => aS3 (sign t), ?_⟩
  intro t u htu s hst hsu
  obtain ⟨i, hi⟩ := m2X (p t) (bMK t) s.val t.val
    (aSN t) hst s.property.2
  obtain ⟨j, hj⟩ := m2X (p u) (bMK u) s.val u.val
    (aSN u) hsu s.property.2
  have abCC := rgT number (p t) (p u)
    (gmK t) (gmK u) i j (hi.trans hj.symm)
  have abCD : (Finset.univ.erase i).image (point t) = s.val.map v := by
    dsimp only [point]
    rw [Finset.image_comp, hi]
    exact (Finset.map_eq_image _ _).symm
  have abCE : (Finset.univ.erase j).image (point u) = s.val.map v := by
    dsimp only [point]
    rw [Finset.image_comp, hj]
    exact (Finset.map_eq_image _ _).symm
  have rg2 : point t ∘ i.succAbove = point u ∘ j.succAbove := by
    funext k
    exact congrArg v (congrFun abCC k)
  have abCF : s.val.map v ∈ J.faces := s.property.1
  have fuS (a : Triangle Q) : (face a).card = 3 := by
    dsimp only [face]
    rw [Finset.card_map]
    exact a.property.2
  have abCG : face t ≠ face u := by
    intro he
    apply htu
    exact Subtype.ext (Finset.map_injective v he)
  obtain ⟨C, ell, n, A, D, hC, hCp, hCr, hA, hD, hn, kH, hdet⟩ :=
    abCw e K J hJK g N hgi cW ac6 b
      abCF (n8 t) (n8 u) (by simpa using s.property.2)
      (fuS t) (fuS u) (Finset.map_subset_map.mpr hst)
      (Finset.map_subset_map.mpr hsu) abCG (point t) (point u) (rg1 t)
      (m24 t) (m24 u) i j abCD abCE rg2
  let H : charts := ⟨C, hC⟩
  let z : convexHull ℝ (range (point t)) :=
    ⟨point t (i.succAbove 0), subset_convexHull ℝ _ (mem_range_self _)⟩
  have hw : point t (i.succAbove 0) ∈ convexHull ℝ (range (point u)) := by
    have he : point t (i.succAbove 0) = point u (j.succAbove 0) := congrFun rg2 0
    rw [he]
    exact subset_convexHull ℝ _ (mem_range_self _)
  let w : convexHull ℝ (range (point u)) := ⟨point t (i.succAbove 0), hw⟩
  have rg3 := acM t H ell n hn hCp kH A hA z
  have rg4 := acM u H ell n hn hCr kH D hD w
  let zJ : J.space := ⟨z, J.convexHull_subset_space (n8 t)
    (convexHull_mono (by rintro _ ⟨k, rfl⟩; exact m26 t k) z.property)⟩
  let c : buv := label H ⟨zJ, hCp z.property⟩
  change sign t = c.val * SignType.sign
    (b.det ![C (g (point t 1)) - C (g (point t 0)),
      C (g (point t 2)) - C (g (point t 0)), n]) at rg3
  change sign u = c.val * SignType.sign
    (b.det ![C (g (point u 1)) - C (g (point u 0)),
      C (g (point u 2)) - C (g (point u 0)), n]) at rg4
  have rg5 := gWM number (p t) (bMK t) (gmK t) i
  have rg6 := gWM number (p u) (bMK u) (gmK u) j
  rw [aSN t, hi] at rg5
  rw [aSN u, hj] at rg6
  dsimp only
  rw [rg5, rg6, rg3, rg4]
  exact abCj _ _ c.val c.property i j hdet
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "D" => closedBall (0 : V2) 1
theorem j3.abvx
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {N B F R C : Set X}
    (he : j3 e N) (hN : Qe N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty)
    (hFU : F ⊆ R \ C)
    (hloops : ∀ (x : R) (p : Path x x),
      (∀ t, p t ∈ (Subtype.val : R → X) ⁻¹' F) →
      ∃ H : p.Homotopy (Path.refl x),
        ∀ z, H z ∉ (Subtype.val : R → X) ⁻¹' C) :
    ∃ (n : ℕ) (S : Fin n → Set X), 0 < n ∧ (⋃ i, S i) = F ∧
      (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qe (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        ∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
      ∀ i, Nonempty (oG e (S i)) ∨
        ∃ (b : V2 → X) (gamma : C(Q, F)) (f : C(D, (R \ C : Set X))),
          (∀ x : Q, (gamma x : X) = b x) ∧
          (∀ x : Q, (gamma x : X) ∈ S i) ∧
          Topology.IsEmbedding gamma ∧ e5 e b Q ∧
          FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (dO.acZ.map gamma.continuous)) ≠ 1 ∧
          (∀ x : Q, (f ⟨x, sphere_subset_closedBall x.property⟩ : X) = (gamma x : X)) := by
  classical
  obtain ⟨s, phi, K, A, H, g, HB, n, pick, S, _, _, hK, hAK, _, _, _, _, _,
    _, hg, abw, _, _, _, _, hpure, k9, abz, hn, _, hunion, hdisjoint,
    aqt, _⟩ := he.gbK hN bg0 hB hF hBF
      cW hFne
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hinv : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hinv)
  refine ⟨n, S, hn, hunion, hdisjoint, ?_, ?_⟩
  · intro i
    obtain ⟨hc, hn, hs, heq, _⟩ := aqt i
    exact ⟨hc, hn, hs, heq⟩
  · intro i
    obtain ⟨_, _, hSF, xO, _, HC, hHC⟩ := aqt i
    rcases re5 e K A hK hAK
        (pick i) hpure k9 abz hSF xO HC (fun z => (g z : X))
        hHC abw hgi with aaW | lW
    · exact Or.inl aaW
    · obtain ⟨m, P, a, d, gamma, _, _, _, _, _, _, _, _, kN, lbT,
        hemb, hPL, hnontrivial⟩ := lW
      obtain ⟨f, hf⟩ := abDn
        hFU hloops gamma
      exact Or.inr ⟨(fun z => (g z : X)) ∘ d, gamma, f, kN, lbT,
        hemb, hPL, hnontrivial, hf⟩
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
open Classical in
theorem abzB
    {X E ι : Type*} [Qb X] [T2Space X]
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qu E]
    {e : ι → Qc X (Fin 3 → ℝ)}
    (K A : SimplicialComplex ℝ E) (g : E → X)
    {L F : Set X} (x : X) (hFL : F ⊆ L)
    {n : ℕ} (beH : Fin n ↪ A.lJ.pZ.ConnectedComponent)
    (S : Fin n → Set X) (aAI : Fin n → ℕ)
    (hK : K.faces.Finite) (hAK : A ≤ K) (hA : A.faces.Finite)
    (abw : e5 e g K.space) (hgi : InjOn g K.space)
    (hpure : ∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3)
    (k9 : ∀ t ∈ A.faces, t.card = 2 →
      {u : Finset E | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2)
    (abz : ∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space)
    (hS : ∀ i, S i = g '' (A.abX (beH i)).space)
    (hcover : (⋃ i, S i) = F)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j))
    (aqt : ∀ i, Qe (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
      (∀ y ∈ S i, connectedComponentIn F y = S i) ∧
      ∃ HC : (A.abX (beH i)).space ≃ₜ S i,
        ∀ z, (HC z : X) = g z)
    (hcount : ∀ i, Nat.card (A.abX (beH i)).vertices +
      Nat.card (Triangle
        (A.abX (beH i)).lJ.toPreAbstractSimplicialComplex) +
      2 * aAI i = Nat.card (Edge
        (A.abX (beH i)).lJ.toPreAbstractSimplicialComplex) + 2)
    (aaW : ∀ i, aAI i = 0 → Nonempty (oG e (S i)))
    (hne : (F ∩ connectedComponentIn L x).Nonempty) :
    ∃ (kept : List (Fin n)) (pick : Fin kept.length ↪ Fin n)
      (cjh : Fin kept.length ↪ A.lJ.pZ.ConnectedComponent),
      kept.Sublist (List.finRange n) ∧ kept.Nodup ∧ 0 < kept.length ∧
      (∀ i, pick i = kept.get i) ∧
      (∀ i, i ∈ kept ↔ S i ⊆ connectedComponentIn L x) ∧
      (∀ i, cjh i = beH (pick i)) ∧
      K.faces.Finite ∧ A ≤ K ∧ A.faces.Finite ∧
      e5 e g K.space ∧ InjOn g K.space ∧
      (∀ t ∈ A.faces, ∃ u ∈ A.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ A.faces, t.card = 2 →
        {u : Finset E | u ∈ A.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ A.vertices, IsConnected (A.aaQ {p}).space) ∧
      (∀ i, S (pick i) = g '' (A.abX (cjh i)).space) ∧
      (⋃ i, S (pick i)) = F ∩ connectedComponentIn L x ∧
      (Pairwise fun i j => Disjoint (S (pick i)) (S (pick j))) ∧
      (∀ i, Qe (S (pick i)) ∧ IsConnected (S (pick i)) ∧
        S (pick i) ⊆ F ∩ connectedComponentIn L x ∧
        (∀ y ∈ S (pick i),
          connectedComponentIn (F ∩ connectedComponentIn L x) y = S (pick i)) ∧
        ∃ HC : (A.abX (cjh i)).space ≃ₜ S (pick i),
          ∀ z, (HC z : X) = g z) ∧
      (∀ i, Nat.card (A.abX (cjh i)).vertices +
        Nat.card (Triangle
          (A.abX (cjh i)).lJ.toPreAbstractSimplicialComplex) +
        2 * aAI (pick i) = Nat.card (Edge
          (A.abX (cjh i)).lJ.toPreAbstractSimplicialComplex) + 2) ∧
      (∀ i, aAI (pick i) = 0 → Nonempty (oG e (S (pick i)))) ∧
      (List.finRange kept.length).map (aAI ∘ pick) = kept.map aAI ∧
      ((List.finRange kept.length).map (aAI ∘ pick)).Sublist
        ((List.finRange n).map aAI) ∧
      Wall.bwV ((List.finRange kept.length).map (aAI ∘ pick)) ≤
        Wall.bwV ((List.finRange n).map aAI) := by
  obtain ⟨kept, pick, hsub, hnd, hpos, bmn, hmem, hunion, hdisj, hcomp, abDl⟩ :=
    Set.abDm S x hFL
      (fun i => (aqt i).2.1) hdisjoint hcover
      (fun i => (aqt i).2.2.2.1) hne
  let cjh := pick.trans beH
  obtain ⟨_, _, heq, gvq, hle⟩ := abDl aAI
  refine ⟨kept, pick, cjh, hsub, hnd, hpos, bmn, hmem, fun _ => rfl,
    hK, hAK, hA, abw, hgi, hpure, k9, abz, fun i => hS (pick i),
    hunion, hdisj, ?_, fun i => hcount (pick i), fun i => aaW (pick i), heq, gvq, hle⟩
  intro i
  obtain ⟨hc, hconn, _, _, HC, hHC⟩ := aqt (pick i)
  refine ⟨hc, hconn, ?_, hcomp i, HC, hHC⟩
  intro y hy
  exact hunion.subset (mem_iUnion.mpr ⟨i, hy⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "Rim" => Set.prod (sphere (0 : V1) 1) (sphere (0 : V2) 1)
theorem gVf {S : Set (V1 × V2)} (hS : S = source) :
    ∃ (j : Circle ≃ₜ sphere (0 : V2) 1) (H : Ann ≃ₜ S),
      fF
        (fun s : ℝ ↦ (j ((32 * s : ℝ) : Circle) : V2)) (Icc 0 1) ∧
      H.f8 ∧ H.symm.f8 ∧
      (∀ b z, (H (ab3 b z) : V1 × V2) = (endpoint b, (j z : V2))) ∧
      ∀ x : Ann, (H x : V1 × V2) ∈ Rim ↔ depth 8 x = -1 ∨ depth 8 x = 1 := by
  classical
  obtain ⟨j, G, hj, hG, hGi, _, hvalue⟩ := kiV
  let H := G.symm.trans (Homeomorph.setCongr hS.symm)
  have cCZ (b : Bool) (z : Circle) :
      (H (ab3 b z) : V1 × V2) = (endpoint b, (j z : V2)) := hvalue b z
  refine ⟨j, H, hj, hGi.setCongr rfl hS.symm, (hGi.setCongr rfl hS.symm).symm,
    cCZ, ?_⟩
  intro x
  have lW (b : Bool) (z : Circle) : (H (ab3 b z) : V1 × V2) ∈ Rim := by
    rw [cCZ]
    exact ⟨aOb b, (j z).property⟩
  constructor
  · intro hx
    have hconst : (H x).val.1 = fun _ ↦ (H x).val.1 0 := by
      funext k
      exact congrArg (H x).val.1 (Subsingleton.elim k 0)
    have habs : |(H x).val.1 0| = 1 := by
      have hh := mem_sphere_zero_iff_norm.mp hx.1
      rw [hconst, pi_norm_const, Real.norm_eq_abs] at hh
      exact hh
    have ao4 : ∃ b, (H x).val.1 = endpoint b := by
      rcases abs_eq (show (0 : ℝ) ≤ 1 by norm_num) |>.mp habs with hp | hn
      · refine ⟨true, hconst.trans ?_⟩
        funext k
        exact hp
      · refine ⟨false, hconst.trans ?_⟩
        funext k
        exact hn
    obtain ⟨b, hb⟩ := ao4
    let z := j.symm ⟨(H x).val.2, hx.2⟩
    have heq : x = ab3 b z := by
      apply H.injective
      apply Subtype.ext
      rw [cCZ]
      exact Prod.ext hb (congrArg Subtype.val (j.apply_symm_apply
        ⟨(H x).val.2, hx.2⟩)).symm
    rw [heq, bcZ]
    cases b <;> simp
  · intro hx
    rcases hx with hx | hx
    · have hm : x ∈ range (ab3 false) := by
        rw [beC]
        exact hx
      obtain ⟨z, rfl⟩ := hm
      exact lW false z
    · have hm : x ∈ range (ab3 true) := by
        rw [beC]
        exact hx
      obtain ⟨z, rfl⟩ := hm
      exact lW true z
end PoincareMT.aY.dO.afx
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "I" => Icc (0 : ℝ) 1
local notation "P2" => (ℝ × ℝ)
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem aa94
    {E : Type*} [Qb E] {T : Set E} (H : Ann ≃ₜ T)
    (B : Bool → Set E) (gamma : ∀ b, Circle ≃ₜ B b)
    (hv : ∀ (b : Bool) (z : Circle),
      (H (ab3 b z) : E) = (gamma b z : E)) :
    ∀ (b : Bool) (x : Ann),
      depth 8 (x : P2) = (if b then 1 else -1) ↔ (H x : E) ∈ B b := by
  intro b x
  constructor
  · intro hx
    obtain ⟨z, rfl⟩ := (beC b).symm.subset hx
    rw [hv]
    exact (gamma b z).property
  · intro hx
    obtain ⟨z, hz⟩ := (gamma b).surjective ⟨H x, hx⟩
    have hh : H (ab3 b z) = H x :=
      Subtype.ext ((hv b z).trans (congrArg Subtype.val hz))
    rw [← H.injective hh]
    exact bcZ b z
theorem mTo
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (B : Bool → Set E) (hB : ∀ b, B b ⊆ T) (gamma : ∀ b, Circle ≃ₜ B b)
    (kN : ∀ b, fF
      (fun s : ℝ ↦ (gamma b ((32 * s : ℝ) : Circle) : E)) I)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : P2) = (if b then 1 else -1) ↔ (c x : E) ∈ B b)
    (radial : C(T, Circle))
    (ads : ∀ (b : Bool) (z : Circle),
      radial ⟨gamma b z, hB b (gamma b z).property⟩ = z) :
    ∃ H : Ann ≃ₜ T, H.f8 ∧
      ∀ (b : Bool) (z : Circle), (H (ab3 b z) : E) = (gamma b z : E) := by
  obtain ⟨q, hq, akv⟩ := mTk
    c hc B hB gamma kN lW
  have hrv (b : Bool) (z : Circle) :
      radial (c (ab3 b z)) = (q b).symm z := by
    have hh := hq b ((q b).symm z)
    rw [(q b).apply_symm_apply] at hh
    have he : c (ab3 b z) =
        ⟨gamma b ((q b).symm z), hB b (gamma b _).property⟩ := Subtype.ext hh
    rw [he, ads]
  let hom := mTp ⟨c, c.continuous⟩ radial
    (fun b ↦ ⟨(q b).symm, (q b).symm.continuous⟩) hrv
  obtain ⟨A, hA, hAv⟩ := kiW q
    (q4D q hom) akv
  refine ⟨A.trans c, hA.trans hc, ?_⟩
  intro b z
  change (c (A (ab3 b z)) : E) = _
  rw [hAv]
  exact hq b z
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem abdy
    {E F : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qf ℝ F] [FiniteDimensional ℝ F]
    {S : Set E} {C : Set F} (e : S ≃ₜ frontier C) (he : e.f8)
    (hC : Qe C) (hcv : Convex ℝ C) (hne : (interior C).Nonempty)
    (hdim : Module.finrank ℝ F = 3)
    {d₀ q₀ d₁ q₁ : Set E} (h₀ : c8 P2 d₀ q₀)
    (h₁ : c8 P2 d₁ q₁) (h₀S : d₀ ⊆ S) (h₁S : d₁ ⊆ S)
    (hdis : Disjoint d₀ d₁) :
    ∃ H : Ann ≃ₜ (S \ ((d₀ \ q₀) ∪ (d₁ \ q₁)) : Set E), H.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (H z : E) ∈ q₀) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (H z : E) ∈ q₁) := by
  have hout : (S \ d₀).Nonempty := by
    obtain ⟨x, hx, _⟩ := h₁.sdiff_nonempty
    exact ⟨x, h₁S hx, fun hx₀ ↦ disjoint_left.mp hdis hx₀ hx⟩
  have hD := he.iTE hC hcv hne hdim h₀ h₀S hout
  have hinner : d₁ ⊆ (S \ (d₀ \ q₀)) \ q₀ := by
    intro x hx
    have hx₀ : x ∉ d₀ := fun h ↦ disjoint_left.mp hdis h hx
    exact ⟨⟨h₁S hx, fun h ↦ hx₀ h.1⟩, fun h ↦ hx₀ (h₀.1 h)⟩
  obtain ⟨A, hA, hout, hin⟩ := qVA h₁ hD hinner
  have o7 : (S \ (d₀ \ q₀)) \ (d₁ \ q₁) =
      S \ ((d₀ \ q₀) ∪ (d₁ \ q₁)) := by ext x; simp only [mem_sdiff, mem_union, not_or, and_assoc]
  let H := A.trans (Homeomorph.setCongr o7)
  exact ⟨H, hA.setCongr rfl o7, hout, hin⟩
end PoincareMT.aY.dO
end
section
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "Ann" => m9 8 1
theorem iSG {n : ℕ}
    (P : Polygon P2 (n + 3)) (hP : P.vH) (hi : Function.Injective P)
    {L d : ℝ} (hd : 0 < d) (oT : 2 * d < L)
    (fq : ∀ p ∈ P.boundary ℝ, -d < depth L p ∧ depth L p < d)
    (aZe : aeD L d ⊆ P.inside) :
    ∃ (outer : Ann ≃ₜ (aeD L (-d) \ P.inside : Set P2))
      (inner : Ann ≃ₜ (closure P.inside \ interior (aeD L d) : Set P2)),
      outer.f8 ∧ inner.f8 ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ depth L (outer z : P2) = -d) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ (outer z : P2) ∈ P.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = -1 ↔ (inner z : P2) ∈ P.boundary ℝ) ∧
      (∀ z : Ann, depth 8 (z : P2) = 1 ↔ depth L (inner z : P2) = d) ∧
      (aeD L (-d) \ P.inside) ∪
        (closure P.inside \ interior (aeD L d)) = m9 L d ∧
      (aeD L (-d) \ P.inside) ∩
        (closure P.inside \ interior (aeD L d)) = P.boundary ℝ := by
  have o9 := (dX3 P hP hi fq).2.1
  have hp : c8 P2 (closure P.inside) (frontier (closure P.inside)) := by
    rw [P.bJb hP hi]
    exact P.aK1 hP hi
  have hinner : aeD L d ⊆ interior (closure P.inside) := by
    rwa [P.bF3 hP hi]
  have hout := dYu hp
    (brN (L := L) (u := -d) (by linarith))
    o9 (L := 8) (d := 1) (by norm_num) (by norm_num)
  rw [P.bF3 hP hi] at hout
  obtain ⟨outer, aba7, hoo, hoi⟩ := hout
  obtain ⟨inner, aba8, hio, hii⟩ := dYu
    (brN oT) hp hinner
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  refine ⟨outer, inner, aba7, aba8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact (hoo z).trans (bey L (-d) _)
  · intro z
    simpa only [P.bJb hP hi] using hoi z
  · intro z
    simpa only [P.bJb hP hi] using hio z
  · intro z
    exact (hii z).trans (bey L d _)
  · ext p
    constructor
    · rintro (hp | hp)
      · apply arO.mpr
        refine ⟨(a0d L (-d) p).mp hp.1, ?_⟩
        exact (lt_of_not_ge (fun h ↦ hp.2 (aZe
          ((a0d L d p).mpr h)))).le
      · apply arO.mpr
        refine ⟨((bgn L (-d) p).mp (o9 hp.1)).le, ?_⟩
        exact le_of_not_gt (fun h ↦ hp.2 ((bgn L d p).mpr h))
    · intro hp
      have hh := arO.mp hp
      by_cases hin : p ∈ P.inside
      · exact Or.inr ⟨subset_closure hin, fun h ↦ (not_lt_of_ge hh.2)
          ((bgn L d p).mp h)⟩
      · exact Or.inl ⟨(a0d L (-d) p).mpr hh.1, hin⟩
  · ext p
    constructor
    · rintro ⟨hp, hq⟩
      rw [← P.aDc hP hi, frontier, (P.aP6 hP hi).interior_eq]
      exact ⟨hq.1, hp.2⟩
    · intro hp
      have a4g : p ∈ closure P.inside := by
        rw [← P.aDc hP hi] at hp
        exact frontier_subset_closure hp
      have aSL : p ∉ P.inside := by
        have hh := hp
        rw [← P.aDc hP hi, frontier,
          (P.aP6 hP hi).interior_eq] at hh
        exact hh.2
      refine ⟨⟨interior_subset (o9 a4g), aSL⟩, a4g, ?_⟩
      intro hin
      exact aSL (aZe (interior_subset hin))
end PoincareMT.aY.dO.Annuli
end
section
open Set Metric Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem mVr
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {f : P2 → X} {R : Set X}
    (J : SimplicialComplex ℝ P2) (hJ : J.faces.Finite)
    (hf : e5 e f J.space) (he : j3 e R)
    (hin : MapsTo f J.space R)
    (cW : ∀ x ∈ J.space, f x ∈ frontier R ↔ x ∈ frontier J.space)
    {L d b : ℝ} (hd : 0 < d) (oT : 4 * d < L) (hb : 0 < b) (hbd : b < d)
    (τ : (P2 × ℝ) → X) (hτ : e5 e τ (aSs L d))
    (abD : ∀ z ∈ aSs L d, ∀ w ∈ aSs L d,
      τ z = τ w ↔ z = w ∨
        (z.1 = (w.1.1, -w.1.2) ∧
          ((z.2 = 0 ∧ w.2 = 2 * L) ∨ (z.2 = 2 * L ∧ w.2 = 0))))
    (hτR : τ '' aSs L d ⊆ interior R)
    {T : Set P2} (hT : T ⊆ interior J.space)
    (c : m9 L d ≃ₜ T) (hc : c.f8)
    (hsource : ∀ s ∈ Icc 0 (4 * L), ∀ u : Icc (-d) d,
      f (c ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
        ax1 hd oT _ u⟩) =
        if s ≤ 2 * L then τ ((u, u), s) else τ ((u, -u), s - 2 * L))
    (aHl : J.space ∩ f ⁻¹' (τ '' aSs L d) = T) :
    ∃ (K : SimplicialComplex ℝ P2) (g : P2 → X),
      K.faces.Finite ∧ K.space = J.space \ interior T ∧
      K.space ∪ T = J.space ∧ K.space ∩ T = frontier T ∧
      e5 e g J.space ∧ EqOn g f K.space ∧
      MapsTo g J.space R ∧ EqOn g f (frontier J.space) ∧
      (∀ x ∈ J.space, g x ∈ frontier R ↔ x ∈ frontier J.space) ∧
      g '' T ⊆ τ '' aSs L d ∧
      (∀ z ∈ T, ∀ w ∈ J.space, g w = g z → w = z) ∧
      {v : P2 × P2 | v.1 ∈ J.space ∧ v.2 ∈ J.space ∧ g v.1 = g v.2 ∧ v.1 ≠ v.2} =
        {v : P2 × P2 | v.1 ∈ K.space ∧ v.2 ∈ K.space ∧ f v.1 = f v.2 ∧ v.1 ≠ v.2} ∧
      aac g J.space = aac f K.space ∧
      Disjoint K.space ((fun p : m9 L d ↦ (c p : P2)) '' {p | depth L p = 0}) := by
  have hL : 0 < L := by linarith
  obtain ⟨a, ha, b3x, aM5, q6B, _⟩ :=
    q6C e he.compatible hd oT hb hbd τ hτ abD
  obtain ⟨q, hq, abR⟩ := hc.symm
  have aMB : MapsTo q T (m9 L d) := by
    intro x hx
    rw [← abR ⟨x, hx⟩]
    exact (c.symm ⟨x, hx⟩).property
  obtain ⟨A, hA, hAs, bG5⟩ := hq
  have a3w : e5 e (a ∘ q) A.space :=
    ha.afH A hA ⟨A, hA, rfl, bG5⟩ (hAs.symm ▸ aMB)
  have hai : InjOn (a ∘ q) A.space := by
    intro x hx y hy hxy
    have heq : q x = q y := congrArg Subtype.val
      (b3x.injective (a₁ := ⟨q x, aMB (hAs.subset hx)⟩)
        (a₂ := ⟨q y, aMB (hAs.subset hy)⟩) hxy)
    rw [← abR ⟨x, hAs.subset hx⟩, ← abR ⟨y, hAs.subset hy⟩] at heq
    exact congrArg Subtype.val (c.symm.injective (Subtype.ext heq))
  have cw0 : (a ∘ q) '' A.space ⊆ τ '' aSs L d := by
    rintro _ ⟨x, hx, rfl⟩
    exact aM5 ⟨q x, aMB (hAs.subset hx), rfl⟩
  obtain ⟨K, hK, hKs, hcover, ajN⟩ := iSS
    J A hJ hA (by rw [hAs]; exact hT)
  have hKJ : K.space ⊆ J.space := fun x hx ↦ hcover.subset (Or.inl hx)
  have hAJ : A.space ⊆ J.space := fun x hx ↦ hcover.subset (Or.inr hx)
  have hAQ : Disjoint A.space (frontier J.space) :=
    disjoint_interior_frontier.mono_left (hAs.subset.trans hT)
  have hagree : ∀ x ∈ K.space, x ∈ A.space → f x = (a ∘ q) x := by
    intro x hxK hxA
    have ag8 : x ∈ frontier T := hAs ▸ ajN.subset ⟨hxK, hxA⟩
    let p := c.symm ⟨x, hAs.subset hxA⟩
    have hcp : (c p : P2) = x := congrArg Subtype.val (c.apply_symm_apply _)
    have ah0 : (p : P2) ∈ frontier (m9 L d) :=
      (hc.mVs rfl p).mp (hcp.symm ▸ ag8)
    have iTD := (dhg hd (by linarith) p.property).mp ah0
    obtain ⟨s, hs, hsp⟩ := a4R hd oT p
    have mVt : f x = if s ≤ 2 * L then τ ((depth L p, depth L p), s)
        else τ ((depth L p, -depth L p), s - 2 * L) := by
      have hh := hsource s hs ⟨depth L p, arO.mp p.property⟩
      have hpp : (⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
          ax1 hd oT _
            ⟨depth L p, arO.mp p.property⟩⟩ : m9 L d) = p :=
        Subtype.ext hsp.symm
      simpa only [hpp, hcp] using hh
    change f x = a (q x)
    rw [← abR ⟨x, hAs.subset hxA⟩]
    change f x = a p
    rw [hsp, mVt]
    rcases (abs_eq hd.le).mp iTD with hp | hp
    · rw [hp]
      exact (q6B s hs).2.symm
    · rw [hp]
      simpa only [neg_neg] using (q6B s hs).1.symm
  have mD : ∀ x ∈ A.space, ∀ y ∈ K.space, (a ∘ q) x = f y → x = y := by
    intro x hx y hy hxy
    have mVu : f y ∈ τ '' aSs L d := hxy ▸ cw0 ⟨x, hx, rfl⟩
    have hyT : y ∈ T := aHl.subset ⟨hKJ hy, mVu⟩
    exact hai hx (hAs.symm.subset hyT) (hxy.trans (hagree y hy (hAs.symm.subset hyT)))
  obtain ⟨g, hg, hgK, hgA⟩ := bJ8 he.compatible K A hK hA
    (hf.restrict_finite K hK hKJ) a3w hagree
  have af9 : ∀ z ∈ A.space, ∀ w ∈ J.space, g w = g z → w = z := by
    intro z hz w hw hwz
    rcases hcover.symm.subset hw with hwK | hwA
    · rw [hgK hwK, hgA hz] at hwz
      exact (mD z hz w hwK hwz.symm).symm
    · rw [hgA hwA, hgA hz] at hwz
      exact hai hwA hz hwz
  have hrel : ∀ x ∈ J.space, ∀ y ∈ J.space, x ≠ y →
      (g x = g y ↔ x ∈ K.space ∧ y ∈ K.space ∧ f x = f y) := by
    intro x hx y hy hne
    constructor
    · intro hxy
      have hxn : x ∉ A.space := fun h ↦ hne (af9 x h y hy hxy.symm).symm
      have hyn : y ∉ A.space := fun h ↦ hne (af9 y h x hx hxy)
      have hxK := (hcover.symm.subset hx).resolve_right hxn
      have hyK := (hcover.symm.subset hy).resolve_right hyn
      exact ⟨hxK, hyK, (hgK hxK).symm.trans (hxy.trans (hgK hyK))⟩
    · rintro ⟨hxK, hyK, hxy⟩
      rw [hgK hxK, hgK hyK]
      exact hxy
  refine ⟨K, g, hK, by simpa only [hAs] using hKs,
    by simpa only [hAs] using hcover, by simpa only [hAs] using ajN,
    hcover ▸ hg, hgK, ?_, ?_, ?_, ?_, hAs ▸ af9, ?_, ?_, ?_⟩
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact hin hx
    · rw [hgA hxA]
      exact interior_subset (hτR (cw0 ⟨x, hxA, rfl⟩))
  · intro x hx
    have hxJ := (J.adC hJ).isClosed.frontier_subset hx
    exact hgK ((hcover.symm.subset hxJ).resolve_right
      (fun hxA ↦ disjoint_left.mp hAQ hxA hx))
  · intro x hx
    rcases hcover.symm.subset hx with hxK | hxA
    · rw [hgK hxK]
      exact cW x hx
    · rw [hgA hxA]
      exact iff_of_false
        (fun h ↦ disjoint_left.mp disjoint_interior_frontier (hτR (cw0 ⟨x, hxA, rfl⟩)) h)
        (fun h ↦ disjoint_left.mp hAQ hxA h)
  · rintro y ⟨x, hx, rfl⟩
    rw [hgA (hAs.symm.subset hx)]
    exact cw0 ⟨x, hAs.symm.subset hx, rfl⟩
  · ext v
    constructor
    · rintro ⟨hx, hy, hxy, hne⟩
      obtain ⟨hxK, hyK, mVv⟩ := (hrel _ hx _ hy hne).mp hxy
      exact ⟨hxK, hyK, mVv, hne⟩
    · rintro ⟨hx, hy, hxy, hne⟩
      exact ⟨hKJ hx, hKJ hy, (hrel _ (hKJ hx) _ (hKJ hy) hne).mpr ⟨hx, hy, hxy⟩, hne⟩
  · ext x
    constructor
    · rintro ⟨hx, y, hy, hxy, hne⟩
      obtain ⟨hxK, hyK, mVv⟩ := (hrel _ hx _ hy hne).mp hxy
      exact ⟨hxK, y, hyK, mVv, hne⟩
    · rintro ⟨hx, y, hy, hxy, hne⟩
      exact ⟨hKJ hx, y, hKJ hy,
        (hrel _ (hKJ hx) _ (hKJ hy) hne).mpr ⟨hx, hy, hxy⟩, hne⟩
  · apply disjoint_left.mpr
    rintro x hxK ⟨p, hp, rfl⟩
    have aMk : (p : P2) ∈ interior (m9 L d) := by
      rw [dYt (by linarith)]
      change -d < depth L p ∧ depth L p < d
      rw [hp]
      exact ⟨by linarith, hd⟩
    have aga : (c p : P2) ∈ interior T :=
      (hc.mVw rfl p).mpr aMk
    exact (hKs.subset hxK).2 (hAs.symm ▸ aga)
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry wZ
namespace dO
local notation "P2" => (ℝ × ℝ)
theorem q9V
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (a : E ≃L[ℝ] P2) {T : Set E} {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (c : m9 L d ≃ₜ T) (hc : c.f8) :
    ∃ (m n : ℕ) (P : Polygon E (m + 3)) (I : Polygon E (n + 3)) (reverse : Bool),
      P.vH ∧ Function.Injective P ∧
      I.vH ∧ Function.Injective I ∧
      closure I.inside ⊆ P.inside ∧ T = closure P.inside \ I.inside ∧
      ∃ (r : m9 L d ≃ₜ m9 L d)
        (b : m9 L d ≃ₜ ↥(closure P.inside \ I.inside)),
        r.f8 ∧ b.f8 ∧ b.symm.f8 ∧
        (∀ p, (b p : E) = c (r p)) ∧
        (∀ p, depth L (r p) = if reverse then -depth L p else depth L p) ∧
        (∀ p, (b p : E) ∈ P.boundary ℝ ↔ depth L p = -d) ∧
        (∀ p, (b p : E) ∈ I.boundary ℝ ↔ depth L p = d) ∧
        ∀ (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
          (r ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
            ax1 hd oT _ u⟩ : P2) =
            aen L (by linarith)
              ((s : AddCircle (4 * L)), if reverse then -(u : ℝ) else u) := by
  obtain ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, ake, wD,
    hout, hin, b, hb, _, hbc⟩ :=
    abiQ a hd oT c hc
  refine ⟨m, n, P, I, reverse, hP, hPi, hI, hIi, ake, wD, ?_⟩
  cases reverse
  · obtain ⟨K, hK, hKs⟩ := c4T hd oT
    have hr : (Homeomorph.refl (m9 L d)).f8 :=
      ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ P2)⟩,
        fun _ ↦ rfl⟩
    exact ⟨Homeomorph.refl _, b, hr, hb, hb.symm, hbc, fun _ ↦ rfl,
      fun p ↦ by rw [hbc]; exact hout p,
      fun p ↦ by rw [hbc]; exact hin p, fun _ _ _ ↦ rfl⟩
  · obtain ⟨r, hr, eDF, abkF⟩ := gUj hd oT
    refine ⟨r, r.trans b, hr, hr.trans hb, (hr.trans hb).symm,
      fun p ↦ hbc (r p), eDF, ?_, ?_, abkF⟩
    · intro p
      change (b (r p) : E) ∈ P.boundary ℝ ↔ _
      rw [hbc, hout, eDF]
      exact neg_eq_iff_eq_neg
    · intro p
      change (b (r p) : E) ∈ I.boundary ℝ ↔ _
      rw [hbc, hin, eDF]
      exact neg_inj
end dO
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
open _root_.dO
local notation "P2" => (ℝ × ℝ)
theorem kiC
    {E : Type*} [Qd E] {A B : Set E}
    (a : m9 8 1 ≃ₜ A) (u : ℝ) (hB : B ⊆ A)
    (oW : ∀ p : m9 8 1, depth 8 (p : P2) = u ↔ (a p : E) ∈ B) :
    bNA a u = B := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (oW p).mp hp
  · intro hx
    let p := a.symm ⟨x, hB hx⟩
    have hp : (a p : E) = x := congrArg Subtype.val (a.apply_symm_apply ⟨x, hB hx⟩)
    exact ⟨p, (oW p).mpr (hp.symm ▸ hx), hp⟩
theorem q1z
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    {L d : ℝ} (hd : 0 < d) (oT : 4 * d < L)
    (hinner : aeD L d ⊆ P.inside)
    (o9 : closure P.inside ⊆ interior (aeD L (-d))) :
    ∃ (a₀ : m9 8 1 ≃ₜ (aeD L (-d) \ P.inside : Set P2))
      (a₁ : m9 8 1 ≃ₜ
        (aeD L (-d) \ interior (aeD L 0) : Set P2)),
      a₀.f8 ∧ a₁.f8 ∧
      aeD L (-d) \ P.inside ⊆ m9 L d ∧
      aeD L (-d) \ interior (aeD L 0) ⊆ m9 L d ∧
      bNA a₀ 1 = P.boundary ℝ ∧
      bNA a₁ 1 = frontier (aeD L 0) ∧
      bNA a₀ (-1) = frontier (aeD L (-d)) ∧
      bNA a₁ (-1) = frontier (aeD L (-d)) := by
  have aa7Y : c8 P2 (closure P.inside)
      (frontier (closure P.inside)) := by
    rw [P.bJb hP hi]
    exact P.aK1 hP hi
  have q3m := brN (L := L) (u := -d)
    (show 2 * (-d) < L by linarith)
  have aa7Z := brN (L := L) (u := 0)
    (show 2 * 0 < L by linarith)
  have hMO : aeD L 0 ⊆ interior (aeD L (-d)) := by
    intro x hx
    rw [bgn]
    have hh := (a0d L 0 x).mp hx
    linarith
  obtain ⟨b₀, hb₀, ho₀, hi₀⟩ := dYu aa7Y q3m o9
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  obtain ⟨a₁, ha₁, ho₁, hi₁⟩ := dYu aa7Z q3m hMO
    (L := 8) (d := 1) (by norm_num) (by norm_num)
  have o7 : aeD L (-d) \ interior (closure P.inside) =
      aeD L (-d) \ P.inside := by rw [P.bF3 hP hi]
  let a₀ := b₀.trans (Homeomorph.setCongr o7)
  have ha₀ : a₀.f8 := by
    obtain ⟨f, hf, hval⟩ := hb₀
    exact ⟨f, hf, hval⟩
  have c8f : P.boundary ℝ ⊆ aeD L (-d) \ P.inside := by
    intro x hx
    have hc : x ∈ closure P.inside := by
      rw [← P.aDc hP hi] at hx
      exact frontier_subset_closure hx
    refine ⟨interior_subset (o9 hc), ?_⟩
    have hf : x ∈ frontier P.inside := (P.aDc hP hi).symm ▸ hx
    rw [frontier, (P.aP6 hP hi).interior_eq] at hf
    exact hf.2
  have aa70 : frontier (aeD L (-d)) ⊆
      aeD L (-d) \ P.inside := by
    intro x hx
    have he := (bey L (-d) x).mp hx
    refine ⟨(a0d L (-d) x).mpr he.ge, ?_⟩
    intro hp
    have hh := (bgn L (-d) x).mp
      (o9 (subset_closure hp))
    linarith
  have fY3 : frontier (aeD L 0) ⊆
      aeD L (-d) \ interior (aeD L 0) := by
    intro x hx
    have he := (bey L 0 x).mp hx
    refine ⟨(a0d L (-d) x).mpr (by linarith), ?_⟩
    rw [bgn, he]
    exact lt_irrefl _
  have aa71 : frontier (aeD L (-d)) ⊆
      aeD L (-d) \ interior (aeD L 0) := by
    intro x hx
    have he := (bey L (-d) x).mp hx
    refine ⟨(a0d L (-d) x).mpr he.ge, ?_⟩
    rw [bgn, he]
    linarith
  refine ⟨a₀, a₁, ha₀, ha₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply arO.mpr
    refine ⟨(a0d L (-d) x).mp hx.1, ?_⟩
    exact (lt_of_not_ge (fun hh ↦ hx.2 (hinner
      ((a0d L d x).mpr hh)))).le
  · intro x hx
    apply arO.mpr
    refine ⟨(a0d L (-d) x).mp hx.1, ?_⟩
    have hh : depth L x ≤ 0 := le_of_not_gt (fun hh ↦ hx.2
      ((bgn L 0 x).mpr hh))
    linarith
  · apply kiC a₀ 1 c8f
    intro p
    change depth 8 (p : P2) = 1 ↔ (b₀ p : P2) ∈ P.boundary ℝ
    simpa only [P.bJb hP hi] using hi₀ p
  · exact kiC a₁ 1 fY3 hi₁
  · exact kiC a₀ (-1) aa70 ho₀
  · exact kiC a₁ (-1) aa71 ho₁
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aa8g
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (V Z : Set E) (F U : Bool → Set E) (D : Bool → Bool → Set E)
    (m : Bool → E) (c : Bool → Bool → E)
    (hF : ∀ b, c8 P2 (F b) (Z ∪ U b))
    (hZ : c8 ℝ Z {m false, m true})
    (hU : ∀ b, c8 ℝ (U b) {m false, m true})
    (hZU : ∀ b, Z ∩ U b = {m false, m true})
    (hD : ∀ j b, c8 ℝ (D j b) {m j, c j b})
    (hDU : ∀ j b, D j b ⊆ U b)
    (hm : m false ≠ m true) (hmc : ∀ j b, m j ≠ c j b)
    (bc2 : ∀ b, Disjoint (D false b) (D true b))
    (hFU : F false ∪ F true = V) (hFI : F false ∩ F true = Z)
    (z : Icc (0 : ℝ) 1 ≃ₜ Z) (hz : z.f8)
    (hz0 : (z ⟨0, le_rfl, zero_le_one⟩ : E) = m false)
    (hz1 : (z ⟨1, zero_le_one, le_rfl⟩ : E) = m true)
    (r : ∀ j b, afy 0 b ≃ₜ D j b)
    (hr : ∀ j b, (r j b).f8)
    (hrm : ∀ j b, (r j b ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = m j)
    (hrc : ∀ j b, (r j b ⟨aoj 0 b, right_mem_segment ℝ _ _⟩ : E) = c j b) :
    ∃ G : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ V, G.f8 ∧
      (∀ t : Icc (0 : ℝ) 1,
        (G ⟨((0, 0), t), Or.inl (left_mem_segment ℝ _ _), t.property⟩ : E) = z t) ∧
      (∀ j b (x : afy 0 b),
        (G ⟨(x, if j then 1 else 0),
          by cases b; exact Or.inl x.property; exact Or.inr x.property,
          by cases j <;> simp⟩ : E) = r j b x) ∧
      (∀ x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1),
        (G x : E) ∈ Z ↔ x.val.1 = (0, 0)) ∧
      ∀ b (x : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1)),
        (G x : E) ∈ F b ↔ x.val.1 ∈ afy 0 b := by
  classical
  have hex (b : Bool) := iSl 0 b 0 1 zero_lt_one
    (fun j => D j b) m (fun j => c j b) (hF b) hZ (hU b) (hZU b)
    (fun j => hD j b) (fun j => hDU j b) hm (fun j => hmc j b) (bc2 b)
    z hz hz0 hz1 (fun j => r j b) (fun j => hr j b) (fun j => hrm j b) (fun j => hrc j b)
  choose H hH hHz hHe hHA hHO hHD using hex
  let P : Bool → Set (P2 × ℝ) := fun b => afy 0 b ×ˢ Icc (0 : ℝ) 1
  have q3F : P false ∩ P true = cpF 0 1 := by
    rw [show P false ∩ P true =
      (afy 0 false ∩ afy 0 true) ×ˢ Icc (0 : ℝ) 1 by
        ext x; simp only [P, mem_inter_iff, mem_prod]; tauto]
    exact congrArg (fun s : Set P2 => s ×ˢ Icc (0 : ℝ) 1) (q3A 0 false)
  have adq (x : P false) : (x : P2 × ℝ) ∈ P true ↔ (H false x : E) ∈ F true := by
    have hx : (x : P2 × ℝ) ∈ P true ↔ (x : P2 × ℝ) ∈ cpF 0 1 := by
      rw [← q3F]
      simp only [mem_inter_iff, x.property, true_and]
    have hy : (H false x : E) ∈ F true ↔ (H false x : E) ∈ Z := by
      rw [← hFI]
      simp only [mem_inter_iff, (H false x).property, true_and]
    rw [hx, hy]
    exact hHA false x
  have hagree (x : P2 × ℝ) (hx : x ∈ P false) (hy : x ∈ P true) :
      (H false ⟨x, hx⟩ : E) = H true ⟨x, hy⟩ := by
    have hzero : x.1 = (0, 0) := (q3F.subset ⟨hx, hy⟩).1
    rcases x with ⟨x, t⟩
    change x = (0, 0) at hzero
    subst x
    exact (hHz false ⟨_, hx.2⟩).trans (hHz true ⟨_, hy.2⟩).symm
  have hSU : P false ∪ P true = alP 0 ×ˢ Icc (0 : ℝ) 1 := by
    ext x
    simp only [P, alP, mem_union, mem_prod]
    tauto
  obtain ⟨G₀, hG₀, hGf, hGt⟩ := Homeomorph.a8h (H false) (H true)
    (hH false) (hH true) adq hagree
  let G : ↥(alP 0 ×ˢ Icc (0 : ℝ) 1) ≃ₜ V :=
    (Homeomorph.setCongr hSU.symm).trans (G₀.trans (Homeomorph.setCongr hFU))
  have hG : G.f8 := hG₀.setCongr hSU hFU
  have aas (b : Bool) (x : P b) :
      (G ⟨x, by
        exact ⟨by cases b; exact Or.inl x.property.1; exact Or.inr x.property.1,
          x.property.2⟩⟩ : E) = H b x := by
    cases b
    · exact hGf x
    · exact hGt x
  have gUo (t : Icc (0 : ℝ) 1) :
      (G ⟨((0, 0), t), Or.inl (left_mem_segment ℝ _ _), t.property⟩ : E) = z t :=
    (aas false ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩).trans (hHz false t)
  refine ⟨G, hG, gUo, ?_, ?_, ?_⟩
  · intro j b x
    exact (aas b ⟨(x, if j then 1 else 0), x.property, by cases j <;> simp⟩).trans
      (hHe b j x)
  · intro x
    rcases x.property.1 with hx | hx
    · rw [aas false ⟨x, hx, x.property.2⟩, ← hHA]
      exact and_iff_left x.property.2
    · rw [aas true ⟨x, hx, x.property.2⟩, ← hHA]
      exact and_iff_left x.property.2
  · intro b x
    have hs (y : P2 × ℝ) (hy : y ∈ P b) : y ∈ alP 0 ×ˢ Icc (0 : ℝ) 1 := by
      exact ⟨by cases b; exact Or.inl hy.1; exact Or.inr hy.1, hy.2⟩
    have ht (y : E) (hy : y ∈ F b) : y ∈ V := by
      rw [← hFU]
      cases b
      · exact Or.inl hy
      · exact Or.inr hy
    have h := G.aH0 (H b) hs ht (fun y => Subtype.ext (aas b y)) x
    exact h.symm.trans (and_iff_left x.property.2)
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
open AbstractSimplicialComplex PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem aa8y
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    [Qu E] (A : SimplicialComplex ℝ E) [Fintype A.faces]
    (hbound : ∀ t ∈ A.faces, t.card ≤ 3)
    (k9 : ∀ s ∈ A.faces, s.card = 2 →
      {t : Finset E | t ∈ A.faces ∧ t.card = 3 ∧ s ⊆ t}.ncard = 2)
    (number : E → ℕ) (sign : Finset E → ZMod 2)
    (hcancel : ∀ t ∈ A.faces, t.card = 3 → ∀ u ∈ A.faces, u.card = 3 → t ≠ u →
      ∀ s : Finset E, s.card = 2 → s ⊆ t → s ⊆ u →
        (sign t + aqM number t s) +
          (sign u + aqM number u s) = 1)
    {a b : E} (hab : a ≠ b) (hs : ({a, b} : Finset E) ∈ A.faces) :
    ∃ (t : Bool → Finset E)
      (G : alP 0 ≃ₜ (A.m6 {a, b}).space)
      (r : ∀ side, afy 0 side ≃ₜ
        segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t side).centroid ℝ id)),
      (∀ side, t side ∈ A.faces ∧ (t side).card = 3 ∧ ({a, b} : Finset E) ⊆ t side) ∧
      t false ≠ t true ∧
      (∀ u ∈ A.faces, u.card = 3 → ({a, b} : Finset E) ⊆ u → u = t false ∨ u = t true) ∧
      (∀ side, sign (t side) + aSr number (t side) a b = if side then 1 else 0) ∧
      G.f8 ∧ (∀ side, (r side).f8) ∧
      (∀ side (x : afy 0 side),
        (G ⟨x, by cases side; exact Or.inl x.property; exact Or.inr x.property⟩ : E) = r side x) ∧
      (∀ side (x : alP 0),
        (x : P2) ∈ afy 0 side ↔ (G x : E) ∈
          segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t side).centroid ℝ id)) ∧
      (∀ side (x : afy 0 side),
        (r side x : E) = ({a, b} : Finset E).centroid ℝ id ↔ (x : P2) = (0, 0)) ∧
      (∀ side (x : afy 0 side),
        (r side x : E) = (t side).centroid ℝ id ↔ (x : P2) = aoj 0 side) ∧
      (G ⟨(0, 0), Or.inl (left_mem_segment ℝ _ _)⟩ : E) = ({a, b} : Finset E).centroid ℝ id := by
  classical
  obtain ⟨t, ht, htn, eDa, _, hne, hd, hU, hI⟩ :=
    mSU A hbound k9 hs (Finset.card_pair hab)
  let q := fun side => sign (t side) + aSr number (t side) a b
  have hsum : q false + q true = 1 := iSm
    number (t false) (t true) a b (sign (t false)) (sign (t true))
      (hcancel _ (ht false).1 (ht false).2.1 _ (ht true).1 (ht true).2.1 htn
        {a, b} (Finset.card_pair hab) (ht false).2.2 (ht true).2.2)
  have hq : q false = 0 ∨ q false = 1 := by
    generalize q false = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  let t' := fun side => if q false = 0 then t side else t (!side)
  have ht' (side : Bool) : t' side ∈ A.faces ∧ (t' side).card = 3 ∧
      ({a, b} : Finset E) ⊆ t' side := by
    dsimp only [t']
    split_ifs <;> exact ht _
  have htn' : t' false ≠ t' true := by
    by_cases hq0 : q false = 0
    · simpa only [t', if_pos hq0] using htn
    · simpa only [t', if_neg hq0, Bool.not_false, Bool.not_true] using htn.symm
  have aa8F (u : Finset E) (hu : u ∈ A.faces) (huc : u.card = 3)
      (hsu : ({a, b} : Finset E) ⊆ u) : u = t' false ∨ u = t' true := by
    by_cases hq0 : q false = 0
    · simpa only [t', if_pos hq0] using eDa u hu huc hsu
    · simpa only [t', if_neg hq0, Bool.not_false, Bool.not_true] using (eDa u hu huc hsu).symm
  have ae0 (side : Bool) :
      sign (t' side) + aSr number (t' side) a b = if side then 1 else 0 := by
    rcases hq with hq0 | hq1
    · have hqt : q true = 1 := by simpa only [hq0, zero_add] using hsum
      cases side
      · simpa only [t', if_pos hq0, Bool.false_eq_true, ↓reduceIte] using hq0
      · simpa only [t', if_pos hq0, ↓reduceIte] using hqt
    · have hq0 : q false ≠ 0 := by rw [hq1]; exact one_ne_zero
      have hqt : q true = 0 := by
        have h : (1 : ZMod 2) + q true = 1 + 0 := by simpa only [hq1, add_zero] using hsum
        exact add_left_cancel h
      cases side
      · simpa only [t', if_neg hq0, Bool.not_false, Bool.false_eq_true, ↓reduceIte] using hqt
      · simpa only [t', if_neg hq0, Bool.not_true, ↓reduceIte] using hq1
  have hne' (side : Bool) : ({a, b} : Finset E).centroid ℝ id ≠ (t' side).centroid ℝ id := by
    dsimp only [t']
    split_ifs <;> exact hne _
  have hd' (side : Bool) : c8 ℝ
      (segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t' side).centroid ℝ id))
      {({a, b} : Finset E).centroid ℝ id, (t' side).centroid ℝ id} := by
    dsimp only [t']
    split_ifs <;> exact hd _
  have hU' : segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t' false).centroid ℝ id) ∪
      segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t' true).centroid ℝ id) =
      (A.m6 {a, b}).space := by
    by_cases hq0 : q false = 0
    · simpa only [t', if_pos hq0] using hU.symm
    · simpa only [t', if_neg hq0, Bool.not_false, Bool.not_true, union_comm] using hU.symm
  have hI' : segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t' false).centroid ℝ id) ∩
      segment ℝ (({a, b} : Finset E).centroid ℝ id) ((t' true).centroid ℝ id) =
      {({a, b} : Finset E).centroid ℝ id} := by
    by_cases hq0 : q false = 0
    · simpa only [t', if_pos hq0] using hI
    · simpa only [t', if_neg hq0, Bool.not_false, Bool.not_true, inter_comm] using hI
  obtain ⟨G, r, hG, hr, hGr, a7G, hrm, hrc, hGm⟩ := aa8m
    (A.m6 {a, b}).space (({a, b} : Finset E).centroid ℝ id)
    (fun side => (t' side).centroid ℝ id) hne' hd' hU' hI'
  exact ⟨t', G, r, ht', htn', aa8F, ae0, hG, hr, hGr, a7G, hrm, hrc, hGm⟩
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Stage.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
universe v w z
open Set Metric Geometry
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {G : Type v} {M : Type w} {ι : Type z}
  [Qd G] [Qf ℝ G] [FiniteDimensional ℝ G]
  [Qu G] [Qb M]
  {e : ι → Qc M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
theorem Stage.aa3t (st : Stage e S f r C)
    (hSD : S.space = D) {R : Set M} {N : Set st.Carrier} (hN : IsClosed N)
    (hDN : st.af8 '' S.space ⊆ N) (hNR : N ⊆ st.projection ⁻¹' R)
    (wS : Set M) (bUO : wS ⊆ frontier R) (gamma : C(Q, wS))
    (hpair : ∀ x : Q, f x.val = (gamma x : M))
    (a : C(N, N))
    (H : (ContinuousMap.id N).HomotopyRel a (Subtype.val ⁻¹' (st.af8 '' S.space)))
    (ha : range a = Subtype.val ⁻¹' (st.af8 '' S.space))
    (F : st.Carrier → G)
    (akw : ∀ i, k7 (F ∘ (st.charts i).symm) (st.charts i).target)
    (K A : SimplicialComplex ℝ G) (hK : K.faces.Finite) (hAK : A ≤ K)
    (kL : ∀ s ∈ K.faces, (∀ p ∈ s, p ∈ A.vertices) → s ∈ A.faces)
    (dgY : N ≃ₜ K.space) (g : G → N)
    (hJF : ∀ x : N, (dgY x : G) = F x)
    (hg : ∀ z : K.space, (g z : st.Carrier) = (dgY.symm z : st.Carrier))
    (abw : e5 st.charts (fun z => (g z : st.Carrier)) K.space)
    (hAs : A.space = F '' frontier N)
    (ac6 : ∀ p ∈ K.vertices, ∃ B : Qc st.Carrier V3,
      MapsTo (fun z => (g z : st.Carrier)) (K.jZ p).space B.source ∧
      (K.jZ p).n9 (fun z => B (g z)) ∧
      (B.source ⊆ N ∨ ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
        ell.contLinear v = 1 ∧ ∀ y ∈ B.source, y ∈ N ↔ 0 ≤ ell (B y)))
    (yP : ∀ (Y : Type (max w v)) [Qb Y]
      [T2Space Y] [Qp Y] (p : Y → st.Carrier),
      IsCoveringMap p → (∀ x, (p ⁻¹' {x}).ncard = 2) → False)
    {base : wS} (p : Path base (gamma ajf))
    (J : Subgroup (FundamentalGroup wS base))
    (abY : p.auX (acZ.map gamma.continuous) ∉ J) :
    ∃ (j : V2 → st.Carrier) (rim : C(Q, wS)) (q : Path base (rim ajf)),
      e5 st.charts j D ∧
      Topology.IsEmbedding (fun x : D => j x) ∧ MapsTo j D (frontier N) ∧
      (∀ x : Q, st.projection (j x) = (rim x : M)) ∧
      (∀ x : D, j x ∈ j '' Q ↔ (x : V2) ∈ Q) ∧
      q.auX (acZ.map rim.continuous) ∉ J := by
  classical
  obtain ⟨L, hLA, mark, _, hmark, _, _, B, hLB, v, c, q, hc, hout⟩ :=
    st.aa3u hSD hN hDN hNR wS bUO gamma hpair
      F akw K A hK hAK dgY hJF hAs p J abY
  obtain ⟨n, P, hlen, aeu, hbase, hinj, hP, _, hPL⟩ :=
    L.kfv c hc
  have hu : (ajf : V2) ∈ S.space :=
    hSD.symm.subset (sphere_subset_closedBall ajf.property)
  have hfu : f ajf ∈ frontier R := by
    rw [hpair ajf]
    exact bUO (gamma ajf).property
  obtain ⟨b, b', hb, _, hbb', _⟩ := st.aa3v
    hN hDN hNR hu hfu a H ha K hK A hAK kL dgY F g hJF hg hAs ac6
    yP B P hP hinj (hPL.trans hLB)
  obtain ⟨eb, d, rim, q', _, hd, hemb, himage, lW, _, aa3w, _, bOA⟩ :=
    aa3x L c P hlen aeu hbase hP hinj hPL
      hb mark q J hout
  have hbA : b ⊆ A.space := (subset_union_left.trans hbb'.subset).trans
    (SimplicialComplex.zV (A.aqj B))
  have hdA : MapsTo d D A.space :=
    fun x hx => hbA (himage.subset (mem_image_of_mem d hx))
  have hdK : MapsTo d D K.space :=
    fun x hx => SimplicialComplex.zV hAK (hdA hx)
  let j : V2 → st.Carrier := fun x => g (d x)
  have bJ1 : e5 st.charts j D := by
    obtain ⟨T, hT, hTs, hTf⟩ := hd
    have hdT : fF d T.space := ⟨T, hT, rfl, hTf⟩
    have h := abw.afH T hT hdT
      (fun x hx => hdK (hTs.subset hx))
    exact hTs ▸ h
  have hginj : InjOn (fun z => (g z : st.Carrier)) K.space := by
    intro x hx y hy heq
    have wL : dgY.symm ⟨x, hx⟩ = dgY.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (heq.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (dgY.symm.injective wL)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : V2) 1)
  have bQV : Topology.IsEmbedding (fun x : D => j x) :=
    (bJ1.continuousOn.domRestrict.isClosedEmbedding (fun x y hxy =>
      hemb.injective (hginj (hdK x.property) (hdK y.property) hxy))).isEmbedding
  have cW (z : G) (hz : z ∈ K.space) :
      (g z : st.Carrier) ∈ frontier N ↔ z ∈ A.space := by
    rw [hAs]
    exact PoincareMT.aY.bUK dgY F g hJF hg
      hN.frontier_subset ⟨z, hz⟩
  refine ⟨j, rim, q', bJ1, bQV, fun x hx => (cW _ (hdK hx)).mpr (hdA hx),
    ?_, ?_, bOA⟩
  · intro x
    rw [aa3w x, hmark]
    change st.projection (g (d x)) = st.projection (dgY.symm _)
    rw [lW x]
    exact congrArg st.projection (hg ⟨eb x,
      SimplicialComplex.zV hAK (hLA (hPL (eb x).property))⟩)
  · intro x
    constructor
    · rintro ⟨y, hy, heq⟩
      have hxy : (⟨y, sphere_subset_closedBall hy⟩ : D) = x := bQV.injective heq
      exact (congrArg Subtype.val hxy) ▸ hy
    · intro hx
      exact mem_image_of_mem j hx
end Geometry.aaU
end
section
open Set Metric Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem ablK
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (S : Fin 2 → Set X)
    (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K) (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space →
      (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (p : (M arc).vertices) (B : OpenPartialHomeomorph X V3)
    (hsource : MapsTo (fun z => (g z : X)) (K.jZ p).space B.source)
    (n8 : (K.jZ p).n9 (fun z => B (g z)))
    (mJ : ∀ y ∈ B.source, y ∈ A ↔ y ∈ R ∧ B y 0 = 0 ∧ B y 1 = 0)
    (blK : ∀ i y, y ∈ B.source →
      (y ∈ S i ↔ y ∈ R ∧ B y i.castSucc = 0))
    (wD : B.source ⊆ interior R ∨
      (∀ y ∈ B.source, y ∈ R ↔ 0 ≤ B y 2) ∧
      ∀ y ∈ B.source, y ∈ frontier R ↔ B y 2 = 0)
    (dZz : (g p : X) ∈ frontier R) :
    let V := K.m6 {(p : E)}
    let D := (M reg).m6 {(p : E)}
    let Lp := (V.link p).space
    let Z := V.space ∩ (M arc).space
    let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let F := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let O := fun i sign => {z | z ∈ F i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
    let rad := fun (i : Fin 2) (sign : Bool) =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
        if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
    let foot := fun signs : Fin 2 → Bool =>
      {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
    let eDM := fun signs : Fin 2 → Bool =>
      {z | z ∈ D.space ∧
        (∀ i : Fin 2, if signs i then 0 ≤ B (g z) i.castSucc
          else B (g z) i.castSucc ≤ 0) ∧
        (z ∈ Lp ∨ z ∈ (M fr).space ∨ ∃ i, z ∈ (M (sheet i)).space)}
    ∃ (C0 : Set V3) (theta : V.space ≃ₜ C0) (a : Fin 2 → Bool → E)
      (G : oN ≃ₜ ↥(V.space ∩ (M fr).space)),
      IsCompact C0 ∧ Convex ℝ C0 ∧ (0 : V3) ∈ interior C0 ∧
      theta.f8 ∧ theta.symm.f8 ∧
      (∀ z : V.space, (z : E) ∈ Lp ↔ (theta z : V3) ∈ frontier C0) ∧
      (∀ j (z : V.space),
        ((theta z : V3) j = 0 ↔ B (g z) j = 0) ∧
        (0 ≤ (theta z : V3) j ↔ 0 ≤ B (g z) j)) ∧
      c8 ℝ Z bZ ∧
      (∀ i sign, c8 P2 (F i sign) (Z ∪ O i sign) ∧
        c8 ℝ (O i sign) bZ) ∧
      (∀ i sign, a i sign ≠ (p : E) ∧
        c8 ℝ (rad i sign) {(p : E), a i sign} ∧
        rad i sign ∩ Lp = {a i sign}) ∧
      (∀ i sign, rad i sign ⊆ D.space) ∧
      G.f8 ∧
      (∀ eps delta (x : oN),
        (x : P2) ∈ ahI eps delta ↔ (G x : E) ∈ foot ![eps, delta]) ∧
      (∀ i sign (x : oN),
        (x : P2) ∈ afy i sign ↔ (G x : E) ∈ rad i sign) ∧
      (∀ i sign (x : afy i sign),
        ((G ⟨x, axu i sign x.property⟩ : E) = (p : E) ↔
          (x : P2) = (0, 0)) ∧
        ((G ⟨x, axu i sign x.property⟩ : E) = a i sign ↔
          (x : P2) = aoj i sign)) ∧
      (∀ eps delta (x : ahI eps delta),
        (x : P2) ∈ bU5 eps delta ↔
          (G ⟨x, mem_iUnion.mpr ⟨eps, mem_iUnion.mpr ⟨delta, x.property⟩⟩⟩ : E) ∈
            foot ![eps, delta] ∩ Lp) ∧
      ∀ signs : Fin 2 → Bool,
      let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
      let T := (F 0 (signs 1) ∪ F 1 (signs 0)) ∪ foot signs
      let rim := ((O 0 (signs 1) ∪ O 1 (signs 0)) ∪ ((foot signs ∩ Lp) ∪ U)) \
        (U \ {a 0 (signs 1), a 1 (signs 0)})
      c8 P2 T rim ∧
      T ⊆ eDM signs ∧ (eDM signs \ T).Nonempty ∧
      F 0 (signs 1) ∩ F 1 (signs 0) = Z ∧
      ∀ i, foot signs ∩ F i (signs i.rev) = rad i (signs i.rev) := by
  classical
  dsimp only
  let V := K.m6 {(p : E)}
  let D := (M reg).m6 {(p : E)}
  let Lp := (V.link p).space
  let Z := V.space ∩ (M arc).space
  let bZ := {z | z ∈ Z ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let F := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ D.space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let O := fun i sign => {z | z ∈ F i sign ∧ (z ∈ Lp ∨ z ∈ (M fr).space)}
  let rad := fun (i : Fin 2) (sign : Bool) =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ z ∈ (M (sheet i)).space ∧
      if sign then 0 ≤ B (g z) i.rev.castSucc else B (g z) i.rev.castSucc ≤ 0}
  let foot := fun signs : Fin 2 → Bool =>
    {z | z ∈ V.space ∧ z ∈ (M fr).space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0}
  obtain ⟨C0, L, theta, a, hC, hcv, h0, hL, hrep, lX, eiH,
    ace, hmarks, hZ, q7, gVP, atY, mD, bnG, hcover, ablL⟩ :=
    ablM hAC hAR S K H g hg abw M hMK reg fr arc
      sheet hreg hfr afn aer p B hsource n8 mJ blK wD dZz
  obtain ⟨G, hG, quarter, radius, aiw, aao, ablN, ehI,
    ablO, mYz, hcenter, aij, o9⟩ := ablL
  have hpK : (p : E) ∈ K.vertices := hMK arc p.property
  have aJo : (p : E) ∈ (K.jZ p).space := by
    apply (K.jZ p).vertices_subset_space
    change {(p : E)} ∈ K.faces ∧ insert (p : E) {(p : E)} ∈ K.faces
    simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self (p : E)), and_self]
      using (show {(p : E)} ∈ K.faces from hpK)
  have hVK : V.space ⊆ K.space :=
    (zV (K.bbp {(p : E)})).trans
      K.azA.aaN.subset
  have hVB : MapsTo (fun z => (g z : X)) V.space B.source := by
    intro z hz
    obtain ⟨v, hv, hzv⟩ := mem_space_iff.mp hz
    obtain ⟨t, ht, hvt⟩ := K.bHa hpK hv
    exact hsource ((K.jZ p).convexHull_subset_space ht (hvt hzv))
  have hD : D.space = V.space ∩ (M reg).space :=
    (K.aQO (M reg) (hMK reg) {(p : E)}).symm
  have hDV : D.space ⊆ V.space := by rw [hD]; exact inter_subset_left
  have hDR {z : E} (hz : z ∈ D.space) : (g z : X) ∈ R :=
    (hreg z (hVK (hDV hz))).mp ((hD.subset hz).2)
  have jU (i : Fin 2) {z : E} (hz : z ∈ D.space)
      (hs : z ∈ (M (sheet i)).space) : B (g z) i.castSucc = 0 :=
    ((blK i (g z) (hVB (hDV hz))).mp
      ((aer i z (hVK (hDV hz))).mp hs)).2
  obtain ⟨kF, cW⟩ := wD.resolve_left
    (fun h => disjoint_left.mp disjoint_interior_frontier (h (hsource aJo)) dZz)
  have hpA : (g p : X) ∈ A :=
    (afn p (K.vertices_subset_space hpK)).mp ((M arc).vertices_subset_space p.property)
  have aQp : B (g p) = (0 : V3) := by
    have hz := ((mJ (g p) (hsource aJo)).mp hpA).2
    ext j
    fin_cases j
    · exact hz.1
    · exact hz.2
    · exact (cW (g p) (hsource aJo)).mp dZz
  have e3x (signs : Fin 2 → Bool) : foot signs ⊆ D.space := by
    intro z hz
    apply hD.superset
    refine ⟨hz.1, (hreg z (hVK hz.1)).mpr ?_⟩
    apply (kF (g z) (hVB hz.1)).mpr
    rw [(cW (g z) (hVB hz.1)).mp ((hfr z (hVK hz.1)).mp hz.2.1)]
  have hZF (i : Fin 2) (sign : Bool) : Z ⊆ F i sign :=
    fun _ hz => (q7 i sign).1.1 (Or.inl hz)
  have hOZ (i : Fin 2) (sign : Bool) : O i sign ∩ Z = bZ := by
    ext z
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hZF i sign h.1, h.2⟩, h.1⟩⟩
  have kk0 (i : Fin 2) (sign : Bool) : rad i sign ⊆ D.space := by
    fin_cases i
    · exact (((bnG ![false, sign]).2.2.2.2 0).symm.subset.trans inter_subset_left).trans
        (e3x ![false, sign])
    · exact (((bnG ![sign, false]).2.2.2.2 1).symm.subset.trans inter_subset_left).trans
        (e3x ![sign, false])
  refine ⟨C0, theta, a, G, hC, hcv, h0, lX, eiH, ace,
    (fun j z => by simpa only [aQp, sub_zero] using hmarks j z), hZ, q7,
    (fun i sign => ⟨(gVP i sign).1, (gVP i sign).2.1, (gVP i sign).2.2.1⟩), kk0, hG,
    ablO, mYz, ?_, ?_, ?_⟩
  · intro i sign x
    rw [ehI]
    exact ⟨hcenter i sign x, aij i sign x⟩
  · intro eps delta x
    rw [ablN]
    exact o9 eps delta x
  intro signs
  let U := rad 0 (signs 1) ∪ rad 1 (signs 0)
  have hFF : F 0 (signs 1) ∩ F 1 (signs 0) = Z := by
    ext z
    constructor
    · intro hz
      refine ⟨hDV hz.1.1, (afn z (hVK (hDV hz.1.1))).mpr ?_⟩
      exact (mJ (g z) (hVB (hDV hz.1.1))).mpr
        ⟨hDR hz.1.1, jU 0 hz.1.1 hz.1.2.1, jU 1 hz.2.1 hz.2.2.1⟩
    · intro hz
      exact ⟨hZF 0 (signs 1) hz, hZF 1 (signs 0) hz⟩
  have f9s : c8 P2 (F 0 (signs 1) ∪ F 1 (signs 0))
      (O 0 (signs 1) ∪ O 1 (signs 0)) := by
    apply c8.iRt
      (d := Z) (q := bZ)
    · simpa only [union_comm] using (q7 0 (signs 1)).1
    · simpa only [union_comm] using (q7 1 (signs 0)).1
    · exact (q7 0 (signs 1)).2
    · exact (q7 1 (signs 0)).2
    · exact hZ
    · exact hOZ 0 (signs 1)
    · exact hOZ 1 (signs 0)
    · exact hFF
  have mYA (i : Fin 2) : rad i (signs i.rev) ⊆ F i (signs i.rev) := by
    intro z hz
    have hf : z ∈ foot signs := ((bnG signs).2.2.2.2 i).superset hz |>.1
    exact ⟨e3x signs hf, hz.2.2.1, hz.2.2.2⟩
  have kS (i : Fin 2) : foot signs ∩ F i (signs i.rev) = rad i (signs i.rev) := by
    ext z
    exact ⟨fun h => ((bnG signs).2.2.2.2 i).subset ⟨h.1, h.2.2.1⟩,
      fun h => ⟨(((bnG signs).2.2.2.2 i).superset h).1, mYA i h⟩⟩
  have cQX : foot signs ∩ F 0 (signs 1) = rad 0 (signs 1) := kS 0
  have cQY : foot signs ∩ F 1 (signs 0) = rad 1 (signs 0) := kS 1
  have nZ : (F 0 (signs 1) ∪ F 1 (signs 0)) ∩ foot signs = U := by
    rw [inter_comm, inter_union_distrib_left, cQX, cQY]
  have hUO : U ⊆ O 0 (signs 1) ∪ O 1 (signs 0) := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl ⟨mYA 0 hz, Or.inr hz.2.1⟩
    · exact Or.inr ⟨mYA 1 hz, Or.inr hz.2.1⟩
  have rP : a 0 (signs 1) ≠ a 1 (signs 0) := by
    intro heq
    have ablP : a 0 (signs 1) ∈ rad 0 (signs 1) :=
      (gVP 0 (signs 1)).2.1.1 (by simp)
    have ablQ : a 0 (signs 1) ∈ rad 1 (signs 0) := by
      rw [heq]
      exact (gVP 1 (signs 0)).2.1.1 (by simp)
    exact (gVP 0 (signs 1)).1 ((mD (signs 1) (signs 0)).subset ⟨ablP, ablQ⟩)
  refine ⟨?_, ?_, ?_, hFF, kS⟩
  · exact f9s.fum (bnG signs).1
      (bnG signs).2.1 hUO (fun _ h => Or.inr h) rP nZ
  · intro z hz
    rcases hz with (hz | hz) | hz
    · refine ⟨hz.1, ?_, Or.inr (Or.inr ⟨0, hz.2.1⟩)⟩
      intro i
      fin_cases i
      · have hc := jU 0 hz.1 hz.2.1
        change B (g z) 0 = 0 at hc
        change if signs 0 then 0 ≤ B (g z) 0 else B (g z) 0 ≤ 0
        simp only [hc, le_refl, ite_self]
      · exact hz.2.2
    · refine ⟨hz.1, ?_, Or.inr (Or.inr ⟨1, hz.2.1⟩)⟩
      intro i
      fin_cases i
      · exact hz.2.2
      · have hc := jU 1 hz.1 hz.2.1
        change B (g z) 1 = 0 at hc
        change if signs 1 then 0 ≤ B (g z) 1 else B (g z) 1 ≤ 0
        simp only [hc, le_refl, ite_self]
    · exact ⟨e3x signs hz, hz.2.2, Or.inr (Or.inl hz.2.1)⟩
  · let w : V3 := ![if signs 0 then 1 else -1, if signs 1 then 1 else -1, 1]
    have hw : w ≠ 0 := by
      intro h
      have h2 := congrFun h 2
      change (1 : ℝ) = 0 at h2
      exact one_ne_zero h2
    let r := (gauge C0 w)⁻¹
    obtain ⟨hr, bx9⟩ := hC.c5G hcv h0 hw
    change 0 < r at hr
    let y := r • w
    have hyC : y ∈ C0 := hC.isClosed.closure_eq ▸ frontier_subset_closure bx9
    let z : V.space := theta.symm ⟨y, hyC⟩
    have raj : (theta z : V3) = y := by simp only [z, Homeomorph.apply_symm_apply]
    have hmark (j : Fin 3) :
        (y j = 0 ↔ B (g z) j = 0) ∧ (0 ≤ y j ↔ 0 ≤ B (g z) j) := by
      simpa only [raj, aQp, sub_zero] using hmarks j z
    have hpos (j : Fin 3) (hy : 0 < y j) : 0 < B (g z) j := by
      refine lt_of_le_of_ne ((hmark j).2.mp hy.le) ?_
      intro h
      exact hy.ne' ((hmark j).1.mpr h.symm)
    have hneg (j : Fin 3) (hy : y j < 0) : B (g z) j < 0 :=
      lt_of_not_ge (fun h => not_le_of_gt hy ((hmark j).2.mpr h))
    have hwi (i : Fin 2) : w i.castSucc = if signs i then 1 else -1 := by
      fin_cases i <;> rfl
    have hstrict (i : Fin 2) :
        if signs i then 0 < B (g z) i.castSucc else B (g z) i.castSucc < 0 := by
      cases hs : signs i
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        apply hneg
        have hn : -r < 0 := by linarith
        simpa only [y, Pi.smul_apply, smul_eq_mul, hwi, hs, Bool.false_eq_true,
          ↓reduceIte, mul_neg, mul_one] using hn
      · simp only [hs, ↓reduceIte]
        apply hpos
        simpa only [y, Pi.smul_apply, smul_eq_mul, hwi, hs, ↓reduceIte, mul_one] using hr
    have ju : 0 < B (g z) 2 := by
      apply hpos
      change 0 < r * 1
      simpa only [mul_one] using hr
    have hzD : (z : E) ∈ D.space := by
      apply hD.superset
      exact ⟨z.property, (hreg z (hVK z.property)).mpr
        ((kF (g z) (hVB z.property)).mpr ju.le)⟩
    have aaj (i : Fin 2) :
        if signs i then 0 ≤ B (g z) i.castSucc else B (g z) i.castSucc ≤ 0 := by
      have h := hstrict i
      cases hs : signs i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
        exact h.le
    have bps : (z : E) ∈ Lp := (ace z).mpr (raj.symm ▸ bx9)
    have rak (i : Fin 2) : (z : E) ∉ (M (sheet i)).space := by
      intro hs
      have hc := jU i hzD hs
      have h := hstrict i
      cases hi : signs i <;> simp only [hi, Bool.false_eq_true, ↓reduceIte, hc] at h <;>
        exact (lt_irrefl 0 h)
    have hnFr : (z : E) ∉ (M fr).space := by
      intro hf
      exact ju.ne' ((cW (g z) (hVB z.property)).mp
        ((hfr z (hVK z.property)).mp hf))
    refine ⟨z, ⟨hzD, aaj, Or.inl bps⟩, ?_⟩
    rintro ((hz | hz) | hz)
    · exact rak 0 hz.2.1
    · exact rak 1 hz.2.1
    · exact hnFr hz.2.1
end PoincareMT.aY.dO
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
open Classical in
theorem abmO
    {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X]
    {e : ι → OpenPartialHomeomorph X V3} {R C A : Set X}
    (hAC : A ⊆ interior C) (hAR : A ⊆ R) (hAF : (A ∩ frontier R).Finite)
    (S : Fin 2 → Set X) (K : SimplicialComplex ℝ E) [Fintype K.faces]
    (F : X → E) (hF : Continuous F) (H : C ≃ₜ K.space)
    (hH : ∀ x : C, (H x : E) = F x) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (abw : e5 e (fun z => (g z : X)) K.space)
    (M : κ → SimplicialComplex ℝ E) [∀ i, Fintype (M i).faces]
    (hMK : ∀ i, M i ≤ K)
    (kL : ∀ i t, t ∈ K.faces → (∀ v ∈ t, v ∈ (M i).vertices) → t ∈ (M i).faces)
    (reg fr arc : κ) (sheet : Fin 2 → κ)
    (hreg : ∀ z ∈ K.space, z ∈ (M reg).space ↔ (g z : X) ∈ R)
    (hfr : ∀ z ∈ K.space, z ∈ (M fr).space ↔ (g z : X) ∈ frontier R)
    (afn : ∀ z ∈ K.space, z ∈ (M arc).space ↔ (g z : X) ∈ A)
    (aer : ∀ i z, z ∈ K.space → (z ∈ (M (sheet i)).space ↔ (g z : X) ∈ S i))
    (B : (M arc).vertices → OpenPartialHomeomorph X V3)
    (hB : ∀ p : (M arc).vertices,
      MapsTo (fun z => (g z : X)) (K.jZ p).space (B p).source ∧
      (K.jZ p).n9 (fun z => B p (g z)) ∧
      (∀ y ∈ (B p).source, y ∈ A ↔ y ∈ R ∧ B p y 0 = 0 ∧ B p y 1 = 0) ∧
      ∀ i y, y ∈ (B p).source → (y ∈ S i ↔ y ∈ R ∧ B p y i.castSucc = 0))
    (s : Finset E) (hs : s ∈ (M arc).faces) (hcard : s.card = 2)
    (v : (M arc).vertices) (hvs : (v : E) ∈ s) (signs : Fin 2 → Bool) :
    let J := K.m6 s
    let Q := {z | z ∈ J.space ∧ ∀ i : Fin 2,
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
    let U := (Q ∩ (M (sheet 0)).space) ∪ (Q ∩ (M (sheet 1)).space)
    let O := Q ∩ (J.link (s.centroid ℝ id)).space
    ∃ a b : E, a ≠ b ∧ c8 P2 Q (O ∪ U) ∧
      c8 ℝ U {a, b} ∧
      Q ⊆ ((M reg).m6 {(v : E)}).space ∧
      Q ⊆ ((K.m6 {(v : E)}).link v).space := by
  classical
  obtain ⟨p, T, G, hG, hps, aiw, aao, ra3, hcenter, aCa,
    ra4, ra5, iVp, aso, ra6, abz, hne, apj, apo⟩ :=
    klc hAC hAR hAF S K F hF H hH g hg abw
      M hMK kL reg fr arc sheet hreg hfr afn aer B hB s hs hcard
  obtain ⟨eta, jh, aeF⟩ := apo v hvs
  let cMJ : Fin 2 → Bool := fun i => aCH (eta i) (signs i)
  let gVQ := {z | z ∈ (K.m6 s).space ∧
    (if cMJ 0 then 0 ≤ B p (g z) 0 else B p (g z) 0 ≤ 0) ∧
    if cMJ 1 then 0 ≤ B p (g z) 1 else B p (g z) 1 ≤ 0}
  let Q := {z | z ∈ (K.m6 s).space ∧ ∀ i : Fin 2,
    if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0}
  have hsign (i : Fin 2) (z : E) (hz : z ∈ (K.m6 s).space) :
      (if cMJ i then 0 ≤ B p (g z) i.castSucc else B p (g z) i.castSucc ≤ 0) ↔
      if signs i then 0 ≤ B v (g z) i.castSucc else B v (g z) i.castSucc ≤ 0 := by
    have ht := aeF i (cMJ i) z hz
    cases he : eta i <;> cases hs : signs i <;>
      simpa only [cMJ, aCH, he, hs, Bool.false_eq_true,
        ↓reduceIte, Bool.not_false, Bool.not_true] using ht
  have hQ : Q = gVQ := by
    ext z
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨hz, (hsign 0 z hz).mpr (h 0), (hsign 1 z hz).mpr (h 1)⟩
    · rintro ⟨hz, h₀, h₁⟩
      refine ⟨hz, ?_⟩
      intro i
      fin_cases i
      · exact (hsign 0 z hz).mp h₀
      · exact (hsign 1 z hz).mp h₁
  let a : Fin 2 → Bool → E := fun i sign => (T i sign).centroid ℝ id
  let rad : Fin 2 → Bool → Set E := fun i sign => segment ℝ (s.centroid ℝ id) (a i sign)
  have ad5 := apj (cMJ 0) (cMJ 1)
  have rbw : Q ∩ (M (sheet 0)).space = rad 0 (cMJ 1) := by
    rw [hQ]
    exact ad5.2.2.2.2.1
  have rby : Q ∩ (M (sheet 1)).space = rad 1 (cMJ 0) := by
    rw [hQ]
    exact ad5.2.2.2.2.2.1
  have rP : a 0 (cMJ 1) ≠ a 1 (cMJ 0) := by
    intro heq
    have h₀ : a 0 (cMJ 1) ∈ rad 0 (cMJ 1) := right_mem_segment ℝ _ _
    have h₁ : a 0 (cMJ 1) ∈ rad 1 (cMJ 0) := heq ▸ right_mem_segment ℝ _ _
    exact hne 0 (cMJ 1) (ad5.2.2.2.2.2.2.subset ⟨h₀, h₁⟩)
  refine ⟨a 0 (cMJ 1), a 1 (cMJ 0), rP, ?_, ?_, ?_, ?_⟩
  · change c8 P2 Q ((Q ∩ _) ∪ ((Q ∩ _) ∪ (Q ∩ _)))
    rw [rbw, rby, hQ]
    exact ad5.1
  · change c8 ℝ ((Q ∩ _) ∪ (Q ∩ _)) _
    rw [rbw, rby]
    exact ad5.2.1
  · intro z hz
    apply zV ((M reg).a04
      (Finset.singleton_subset_iff.mpr hvs))
    exact iVp.subset hz.1
  · exact fun z hz => abz v hvs hz.1
end PoincareMT.aY.dO
end
section
open Set
namespace PoincareMT.aY.dO
def bU7 (sign : Bool) (x : ℝ) : Prop := if sign then 0 ≤ x else x ≤ 0
def a8p {E : Type*} (D : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (eps delta : Bool) : Set E :=
  {z | z ∈ D ∧ bU7 (aCH (eta 0) eps) (c 0 z) ∧
    bU7 (aCH (eta 1) delta) (c 1 z)}
def cw3 {E : Type*} (D : Set E) (c : Fin 2 → E → ℝ)
    (eta : Fin 2 → Bool) (i : Fin 2) (sign : Bool) : Set E :=
  {z | z ∈ D ∧ c i z = 0 ∧ bU7 (aCH (eta i.rev) sign) (c i.rev z)}
theorem kll (keep sign : Bool) (x : ℝ) :
    bU7 (aCH keep sign) x ∧
      bU7 (aCH keep (!sign)) x ↔ x = 0 := by
  cases keep <;> cases sign <;>
    simp only [aCH, bU7, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] <;>
    constructor
  all_goals intro h
  all_goals first
    | exact le_antisymm h.1 h.2
    | exact le_antisymm h.2 h.1
    | exact h ▸ ⟨le_rfl, le_rfl⟩
theorem dJf {E : Type*} (D : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool) (eps delta : Bool) :
    a8p D c eta eps delta ∩ a8p D c eta eps (!delta) =
      cw3 D c eta 1 eps ∧
    a8p D c eta eps delta ∩ a8p D c eta (!eps) delta =
      cw3 D c eta 0 delta ∧
    a8p D c eta eps delta ∩ a8p D c eta (!eps) (!delta) =
      {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} ∧
    cw3 D c eta 0 delta ∩ cw3 D c eta 1 eps =
      {z | z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0} := by
  have hz (sign : Bool) : bU7 sign 0 := by cases sign <;> exact le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    have ho := kll (eta 1) delta (c 1 z)
    change (z ∈ D ∧ bU7 (aCH (eta 0) eps) (c 0 z) ∧
        bU7 (aCH (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ bU7 (aCH (eta 0) eps) (c 0 z) ∧
        bU7 (aCH (eta 1) (!delta)) (c 1 z)) ↔
      z ∈ D ∧ c 1 z = 0 ∧ bU7 (aCH (eta 0) eps) (c 0 z)
    tauto
  · ext z
    have ho := kll (eta 0) eps (c 0 z)
    change (z ∈ D ∧ bU7 (aCH (eta 0) eps) (c 0 z) ∧
        bU7 (aCH (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ bU7 (aCH (eta 0) (!eps)) (c 0 z) ∧
        bU7 (aCH (eta 1) delta) (c 1 z)) ↔
      z ∈ D ∧ c 0 z = 0 ∧ bU7 (aCH (eta 1) delta) (c 1 z)
    tauto
  · ext z
    have h0 := kll (eta 0) eps (c 0 z)
    have h1 := kll (eta 1) delta (c 1 z)
    simp only [a8p, mem_inter_iff, mem_setOf_eq]
    tauto
  · ext z
    change ((z ∈ D ∧ c 0 z = 0 ∧ bU7 (aCH (eta 1) delta) (c 1 z)) ∧
      (z ∈ D ∧ c 1 z = 0 ∧ bU7 (aCH (eta 0) eps) (c 0 z))) ↔
      z ∈ D ∧ c 0 z = 0 ∧ c 1 z = 0
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, h.2.2.1⟩
    · rintro ⟨hd, h0, h1⟩
      exact ⟨⟨hd, h0, h1 ▸ hz _⟩, hd, h1, h0 ▸ hz _⟩
theorem kjz {E : Type*} (D : Set E)
    (c : Fin 2 → E → ℝ) (eta : Fin 2 → Bool) :
    (⋃ eps, ⋃ delta, a8p D c eta eps delta) = D := by
  classical
  ext z
  constructor
  · rintro ⟨_, ⟨eps, rfl⟩, _, ⟨delta, rfl⟩, hz⟩
    exact hz.1
  · intro hz
    have hsign (i : Fin 2) : ∃ sign : Bool, bU7 sign (c i z) := by
      by_cases h : 0 ≤ c i z
      · exact ⟨true, h⟩
      · exact ⟨false, (lt_of_not_ge h).le⟩
    obtain ⟨eps, oQ⟩ := hsign 0
    obtain ⟨delta, hdelta⟩ := hsign 1
    refine mem_iUnion.mpr ⟨aCH (eta 0) eps,
      mem_iUnion.mpr ⟨aCH (eta 1) delta, hz, ?_, ?_⟩⟩
    · simpa only [gVL] using oQ
    · simpa only [gVL] using hdelta
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem gVB (eps delta : Bool) (x : P2) :
    x ∈ ahI eps delta ↔
      0 ≤ (if eps then x.1 else -x.1) ∧ 0 ≤ (if delta then x.2 else -x.2) ∧
        (if eps then x.1 else -x.1) + (if delta then x.2 else -x.2) ≤ 1 := by
  have mo (y : P2) : y ∈ ahI true true ↔
      0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 1 := by
    simpa [ahI, aoj, aDv.atV] using
      aDv.b7C y
  have h := mYu ![eps, delta] eps delta x
  cases eps <;> cases delta <;>
    simp only [aCH, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    rw [← h, mo] <;> simp [egb]
theorem bQK (x : P2) :
    x ∈ oN ↔ |x.1| + |x.2| ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨eps, oQ⟩ := mem_iUnion.mp hx
    obtain ⟨delta, hx⟩ := mem_iUnion.mp oQ
    have h := (gVB eps delta x).mp hx
    cases eps <;> cases delta <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonpos (by linarith [h.2.1])]
      exact h.2.2
    · rw [abs_of_nonpos (by linarith [h.1]), abs_of_nonneg h.2.1]
      exact h.2.2
    · rw [abs_of_nonneg h.1, abs_of_nonpos (by linarith [h.2.1])]
      exact h.2.2
    · rw [abs_of_nonneg h.1, abs_of_nonneg h.2.1]
      exact h.2.2
  · intro hx
    by_cases hx0 : 0 ≤ x.1
    · by_cases hx1 : 0 ≤ x.2
      · refine mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨true,
          (gVB true true x).mpr ?_⟩⟩
        simp only [↓reduceIte]
        exact ⟨hx0, hx1, by simpa only [abs_of_nonneg hx0, abs_of_nonneg hx1] using hx⟩
      · have hn := (lt_of_not_ge hx1).le
        refine mem_iUnion.mpr ⟨true, mem_iUnion.mpr ⟨false,
          (gVB true false x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hx0, by linarith, by simpa only [abs_of_nonneg hx0, abs_of_nonpos hn] using hx⟩
    · have hn0 := (lt_of_not_ge hx0).le
      by_cases hx1 : 0 ≤ x.2
      · refine mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨true,
          (gVB false true x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith, hx1, by simpa only [abs_of_nonpos hn0, abs_of_nonneg hx1] using hx⟩
      · have hn1 := (lt_of_not_ge hx1).le
        refine mem_iUnion.mpr ⟨false, mem_iUnion.mpr ⟨false,
          (gVB false false x).mpr ?_⟩⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by linarith, by linarith, by simpa only [abs_of_nonpos hn0, abs_of_nonpos hn1] using hx⟩
noncomputable def cLG : P2 ≃L[ℝ] P2 :=
  ({ toFun := fun x => ((x.1 - x.2) / 2, (x.1 + x.2) / 2)
     invFun := fun y => (y.2 + y.1, y.2 - y.1)
     left_inv := by intro x; ext <;> dsimp <;> ring
     right_inv := by intro x; ext <;> dsimp <;> ring
     map_add' := by intro x y; ext <;> dsimp <;> ring
     map_smul' := by intro r x; ext <;> dsimp <;> ring } : P2 ≃ₗ[ℝ] P2).toContinuousLinearEquiv
theorem gVz (x : P2) :
    cLG x = ((x.1 - x.2) / 2, (x.1 + x.2) / 2) := rfl
theorem gQ4 (x : P2) :
    cLG x ∈ oN ↔ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  rw [bQK, gVz]
  change |(x.1 - x.2) / 2| + |(x.1 + x.2) / 2| ≤ 1 ↔
    (-1 ≤ x.1 ∧ x.1 ≤ 1) ∧ (-1 ≤ x.2 ∧ x.2 ≤ 1)
  rw [abs_div, abs_div]
  norm_num
  constructor
  · intro hx
    have h0 := neg_abs_le (x.1 - x.2)
    have h1 := le_abs_self (x.1 - x.2)
    have h2 := neg_abs_le (x.1 + x.2)
    have h3 := le_abs_self (x.1 + x.2)
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    by_cases ha : 0 ≤ x.1 - x.2 <;> by_cases hb : 0 ≤ x.1 + x.2
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]
      linarith
    · rw [abs_of_nonneg ha, abs_of_nonpos (lt_of_not_ge hb).le]
      linarith
    · rw [abs_of_nonpos (lt_of_not_ge ha).le, abs_of_nonneg hb]
      linarith
    · rw [abs_of_nonpos (lt_of_not_ge ha).le, abs_of_nonpos (lt_of_not_ge hb).le]
      linarith
theorem bBn (x : P2) (hx : x ∈ oN) (i : Fin 2) :
    x ∈ alP i ↔ (if i = 0 then x.1 else x.2) = 0 := by
  have hbound := (bQK x).mp hx
  fin_cases i
  · change (x ∈ afy 0 false ∨ x ∈ afy 0 true) ↔ x.1 = 0
    constructor
    · rintro (hx | hx)
      all_goals
        obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
        have hh := congrArg Prod.fst hval
        simpa [aoj] using hh.symm
    · intro hz
      have hr : |x.2| ≤ 1 := by simpa only [hz, abs_zero, zero_add] using hbound
      by_cases hn : 0 ≤ x.2
      · refine Or.inr ⟨1 - x.2, x.2, by linarith [(abs_le.mp hr).2], hn, by ring, ?_⟩
        ext <;> simp [aoj, hz]
      · refine Or.inl ⟨1 + x.2, -x.2, by linarith [(abs_le.mp hr).1], by linarith, by ring, ?_⟩
        ext <;> simp [aoj, hz]
  · change (x ∈ afy 1 false ∨ x ∈ afy 1 true) ↔ x.2 = 0
    constructor
    · rintro (hx | hx)
      all_goals
        obtain ⟨a, b, ha, hb, hab, hval⟩ := hx
        have hh := congrArg Prod.snd hval
        simpa [aoj] using hh.symm
    · intro hz
      have hr : |x.1| ≤ 1 := by simpa only [hz, abs_zero, add_zero] using hbound
      by_cases hn : 0 ≤ x.1
      · refine Or.inr ⟨1 - x.1, x.1, by linarith [(abs_le.mp hr).2], hn, by ring, ?_⟩
        ext <;> simp [aoj, hz]
      · refine Or.inl ⟨1 + x.1, -x.1, by linarith [(abs_le.mp hr).1], by linarith, by ring, ?_⟩
        ext <;> simp [aoj, hz]
theorem ablx (x : P2)
    (hx : x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (i : Fin 2) :
    cLG x ∈ alP i ↔
      x.2 = if i = 0 then x.1 else -x.1 := by
  rw [bBn _ ((gQ4 x).mpr hx)]
  fin_cases i <;> norm_num [gVz] <;>
    constructor <;> intro h <;> linarith
local notation "C3" => (P2 × ℝ)
noncomputable def kkY : C3 ≃L[ℝ] C3 :=
  cLG.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
theorem ably (x : C3) :
    x ∈ aef.iG ↔
      kkY x ∈ oN ×ˢ Icc (0 : ℝ) 1 := by
  exact ((gQ4 x.1).symm).and Iff.rfl
noncomputable def gVO :
    aef.iG ≃ₜ ↥(oN ×ˢ Icc (0 : ℝ) 1) :=
  kkY.toHomeomorph.subtype ably
theorem ablz : gVO.f8 := by
  have hunit := aa2 (show (-1 : ℝ) < 1 by norm_num)
  have htime := aa2 (show (0 : ℝ) < 1 by norm_num)
  have hball := (hunit.prod hunit).prod htime
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hball
  exact ⟨kkY, ⟨K, hK, hKs,
    K.wY kkY.toContinuousLinearMap.toContinuousAffineMap⟩,
    fun _ => rfl⟩
theorem ablA (t : Icc (0 : ℝ) 1) :
    (gVO ⟨((0, 0), t), by
      exact ⟨⟨by norm_num, by norm_num⟩, t.property⟩⟩ : C3) = ((0, 0), (t : ℝ)) := by
  change (((0 - 0) / 2, (0 + 0) / 2), (t : ℝ)) = _
  norm_num
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
theorem raq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A Z : Set E} (center : Bool → E) (corner : Bool → Fin 2 → Bool → E)
    (target : Bool → Set E) (rad : Bool → Fin 2 → Bool → Set E)
    (face outer : Fin 2 → Bool → Set E)
    (b : Icc (0 : ℝ) 1 ≃ₜ A) (hb : b.f8)
    (hZ : c8 ℝ Z {center false, center true})
    (hZA : Z ⊆ A) (hne : center false ≠ center true)
    (n8 : ∀ i sign, c8 (ℝ × ℝ) (face i sign) (Z ∪ outer i sign))
    (o9 : ∀ i sign, c8 ℝ (outer i sign) {center false, center true})
    (kS : ∀ i sign, Z ∩ outer i sign = {center false, center true})
    (hrad : ∀ j i sign, c8 ℝ (rad j i sign) {center j, corner j i sign})
    (e21 : ∀ j i sign, rad j i sign ⊆ outer i sign)
    (cMy : ∀ j i sign, rad j i sign ⊆ target j)
    (aij : ∀ j i sign, center j ≠ corner j i sign)
    (hdis : ∀ i sign, Disjoint (rad false i sign) (rad true i sign))
    (G : ∀ j, oN ≃ₜ target j) (hG : ∀ j, (G j).f8)
    (mYz : ∀ j i sign (x : oN),
      (x : ℝ × ℝ) ∈ afy i sign ↔ (G j x : E) ∈ rad j i sign)
    (gaK : ∀ j, (G j ⟨(0, 0),
      axu 0 false (left_mem_segment ℝ _ _)⟩ : E) = center j)
    (kgn : ∀ j i sign, (G j ⟨aoj i sign,
      axu i sign (right_mem_segment ℝ _ _)⟩ : E) = corner j i sign) :
    ∃ (α β : Icc (0 : ℝ) 1) (hlt : α < β)
      (hsub : Icc (α : ℝ) (β : ℝ) ⊆ Icc (0 : ℝ) 1)
      (axis : Icc (α : ℝ) (β : ℝ) ≃ₜ Z) (a06 : Bool),
      let index := fun j : Bool => if a06 then !j else j
      axis.f8 ∧
      (∀ t, (axis t : E) = (b ⟨t, hsub t.property⟩ : E)) ∧
      (∀ j, (axis ⟨if j then (β : ℝ) else (α : ℝ),
        by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) = center (index j)) ∧
      ∀ i sign, ∃ H : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)) ≃ₜ face i sign,
        H.f8 ∧
        (∀ t : Icc (α : ℝ) (β : ℝ),
          (H ⟨((0, 0), t), left_mem_segment ℝ _ _, t.property⟩ : E) =
            b ⟨t, hsub t.property⟩) ∧
        (∀ j (x : afy i sign),
          (H ⟨(x, if j then (β : ℝ) else (α : ℝ)), x.property,
            by cases j <;> simp [show (α : ℝ) ≤ β from hlt.le]⟩ : E) =
              G (index j) ⟨x, axu i sign x.property⟩) ∧
        (∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : (ℝ × ℝ) × ℝ) ∈ cpF α β ↔ (H x : E) ∈ Z) ∧
        (∀ x : ↥(afy i sign ×ˢ Icc (α : ℝ) (β : ℝ)),
          (x : (ℝ × ℝ) × ℝ) ∈ dJe i sign α β ↔ (H x : E) ∈ outer i sign) := by
  classical
  obtain ⟨α, β, hsub, axis, hlt, rP, mJ, eDL⟩ :=
    ablp b hb hZ hZA hne
  have abor : ({(axis ⟨α, le_rfl, hlt.le⟩ : E),
      (axis ⟨β, hlt.le, le_rfl⟩ : E)} : Set E) = {center false, center true} := by
    rw [eDL, eDL]
    exact rP
  choose er her aas using fun j i sign =>
    mUM (G j) (hG j) i sign
      (cMy j i sign) (mYz j i sign)
  have eiz (j : Bool) (i : Fin 2) (sign : Bool) :
      (er j i sign ⟨(0, 0), left_mem_segment ℝ _ _⟩ : E) = center j :=
    (aas j i sign _).trans (gaK j)
  have abos (j : Bool) (i : Fin 2) (sign : Bool) :
      (er j i sign ⟨aoj i sign, right_mem_segment ℝ _ _⟩ : E) = corner j i sign :=
    (aas j i sign _).trans (kgn j i sign)
  have rbT (i : Fin 2) (sign : Bool) :=
    abnU i sign α β hlt
      (fun j => rad j i sign) center (fun j => corner j i sign)
      (n8 i sign) hZ (o9 i sign) (kS i sign)
      (fun j => hrad j i sign) (fun j => e21 j i sign) hne
      (fun j => aij j i sign) (hdis i sign) axis mJ abor
      (fun j => er j i sign) (fun j => her j i sign)
      (fun j => eiz j i sign) (fun j => abos j i sign)
  obtain ⟨a06, H0, hH0, rbU, _⟩ := rbT 0 false
  refine ⟨α, β, hlt, hsub, axis, a06, mJ, eDL, rbU, ?_⟩
  intro i sign
  obtain ⟨rev, H, hH, horder, gaL, gaM, cV8, dJd, _⟩ := rbT i sign
  have heq : rev = a06 := by
    have h := (horder false).symm.trans (rbU false)
    cases rev <;> cases a06
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl
  subst rev
  exact ⟨H, hH,
    fun t => (gaL t).trans (eDL t),
    fun j x => (gaM j x).trans (aas _ i sign x), cV8, dJd⟩
end PoincareMT.aY.dO
end
section
namespace PoincareMT.aY.dO
theorem ablr (a b : Fin 2 → Bool) (x : ℝ × ℝ) :
    bcX a (bcX b x) =
      bcX (fun i => aCH (a i) (b i)) x := by
  ext
  · cases ha : a 0 <;> cases hb : b 0 <;>
      simp [egb, aCH, ha, hb]
  · cases ha : a 1 <;> cases hb : b 1 <;>
      simp [egb, aCH, ha, hb]
theorem mXM (a b : Fin 2 → Bool) (x : oN) :
    azU a (azU b x) =
      azU (fun i => aCH (a i) (b i)) x :=
  Subtype.ext (ablr a b x)
theorem q9O
    {E : Type*} [Qb E] {J : Set E}
    (G : oN ≃ₜ J) (left right raf rag : Fin 2 → Bool)
    (h : ∀ i, aCH (left i) (raf i) =
      aCH (right i) (rag i)) (x : oN) :
    G (azU left (azU raf x)) =
      G (azU right (azU rag x)) := by
  rw [mXM, mXM]
  rw [funext h]
theorem q9m (n : ℕ)
    (left right : Fin (n + 1) → Fin 2 → Bool) (initial : Fin 2 → Bool) :
    ∃ frame : Fin (n + 2) → Fin 2 → Bool,
      frame 0 = initial ∧ ∀ (e : Fin (n + 1)) (i : Fin 2),
        aCH (left e i) (frame e.castSucc i) =
          aCH (right e i) (frame e.succ i) := by
  let f : ℕ → Fin 2 → Bool := Nat.rec initial (fun k prev =>
    if hk : k < n + 1 then fun i =>
      aCH (right ⟨k, hk⟩ i) (aCH (left ⟨k, hk⟩ i) (prev i))
    else prev)
  let frame : Fin (n + 2) → Fin 2 → Bool := fun v => f v.val
  refine ⟨frame, rfl, ?_⟩
  intro e i
  have he : e.val < n + 1 := e.isLt
  change aCH (left e i) (f e.val i) =
    aCH (right e i) (f (e.val + 1) i)
  simp only [f, Nat.rec_add_one, dif_pos he]
  exact (gVL (right e i) _).symm
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
noncomputable def dJz
    (d : oN ≃ₜ oN) (α β : ℝ) :
    ↥(oN ×ˢ Icc α β) ≃ₜ ↥(oN ×ˢ Icc α β) :=
  (Homeomorph.Set.prod oN (Icc α β)).trans
    ((d.prodCongr (Homeomorph.refl _)).trans
      (Homeomorph.Set.prod oN (Icc α β)).symm)
theorem gUT
    {d : oN ≃ₜ oN} (hd : d.f8)
    {α β : ℝ} (hαβ : α < β) :
    (dJz d α β).f8 := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := aa2 hαβ
  have hid : (Homeomorph.refl (Icc α β)).f8 :=
    ⟨id, ⟨K, hK, hKs, K.wY (ContinuousAffineMap.id ℝ ℝ)⟩, fun _ => rfl⟩
  exact hd.prod hid
theorem raJ
    (d : oN ≃ₜ oN) (α β : ℝ)
    (hzero : d ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩ =
      ⟨(0, 0), axu 0 false (left_mem_segment ℝ _ _)⟩)
    (t : Icc α β) :
    dJz d α β
      ⟨((0, 0), t), axu 0 false (left_mem_segment ℝ _ _), t.property⟩ =
      ⟨((0, 0), t), axu 0 false (left_mem_segment ℝ _ _), t.property⟩ := by
  apply Subtype.ext
  exact Prod.ext (congrArg Subtype.val hzero) rfl
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
theorem ablV
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (α β : ℝ) (hαβ : α < β) {Q0 Q1 : Set E}
    (e0 : ahI eps delta ≃ₜ Q0) (e1 : ahI eps delta ≃ₜ Q1)
    (he0 : e0.f8) (he1 : e1.f8) (hdisj : Disjoint Q0 Q1) :
    ∃ e : ↥(ahI eps delta ×ˢ ({α, β} : Set ℝ)) ≃ₜ ↥(Q0 ∪ Q1),
      e.f8 ∧
      (∀ x : ahI eps delta,
        (e ⟨(x, α), x.property, Or.inl rfl⟩ : E) = e0 x) ∧
      ∀ x : ahI eps delta,
        (e ⟨(x, β), x.property, Or.inr rfl⟩ : E) = e1 x := by
  let f0 := (mYO eps delta α).trans e0
  let f1 := (mYO eps delta β).trans e1
  have hf0 : f0.f8 := (rbb eps delta α).trans he0
  have hf1 : f1.f8 := (rbb eps delta β).trans he1
  have adq (x : ↥(ahI eps delta ×ˢ {α})) :
      (x : P2 × ℝ) ∈ ahI eps delta ×ˢ {β} ↔ (f0 x : E) ∈ Q1 := by
    constructor
    · intro hx
      exact (hαβ.ne (x.property.2.symm.trans hx.2)).elim
    · intro hx
      exact (disjoint_left.mp hdisj (f0 x).property hx).elim
  have hagree (x : P2 × ℝ) (h0 : x ∈ ahI eps delta ×ˢ {α})
      (h1 : x ∈ ahI eps delta ×ˢ {β}) :
      (f0 ⟨x, h0⟩ : E) = f1 ⟨x, h1⟩ :=
    (hαβ.ne (h0.2.symm.trans h1.2)).elim
  obtain ⟨f, hf, aYq, aWN⟩ :=
    Homeomorph.a8h f0 f1 hf0 hf1 adq hagree
  have hsource : (ahI eps delta ×ˢ {α}) ∪
      (ahI eps delta ×ˢ {β}) =
        ahI eps delta ×ˢ ({α, β} : Set ℝ) := by
    ext x
    simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
    tauto
  let e := (Homeomorph.setCongr hsource.symm).trans f
  refine ⟨e, hf.setCongr hsource rfl, ?_, ?_⟩
  · intro x
    exact aYq ⟨(x, α), x.property, rfl⟩
  · intro x
    exact aWN ⟨(x, β), x.property, rfl⟩
theorem ablU
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (eps delta : Bool) (i : Fin 2) (sign : Bool) (α β t : ℝ) (ht : t ∈ Icc α β)
    {F Q : Set E} (hRQ : afy i sign ⊆ ahI eps delta)
    (f : ↥(afy i sign ×ˢ Icc α β) ≃ₜ F)
    (e : ahI eps delta ≃ₜ Q)
    (kS : ∀ x : ahI eps delta,
      (e x : E) ∈ F ↔ (x : P2) ∈ afy i sign)
    (aas : ∀ x : afy i sign,
      (f ⟨(x, t), x.property, ht⟩ : E) = e ⟨x, hRQ x.property⟩)
    (x : ↥(afy i sign ×ˢ Icc α β)) :
    (x : P2 × ℝ).2 = t ↔ (f x : E) ∈ Q := by
  constructor
  · intro htime
    have heq : x = ⟨((x : P2 × ℝ).1, t), x.property.1, ht⟩ :=
      Subtype.ext (Prod.ext rfl htime)
    rw [heq]
    exact (aas ⟨(x : P2 × ℝ).1, x.property.1⟩).symm ▸ (e _).property
  · intro hQ
    let y := e.symm ⟨f x, hQ⟩
    have bx2 : (e y : E) = f x := congrArg Subtype.val (e.apply_symm_apply _)
    have hyR : (y : P2) ∈ afy i sign :=
      (kS y).mp (bx2.symm ▸ (f x).property)
    have hfy : f ⟨(y, t), hyR, ht⟩ = f x :=
      Subtype.ext ((aas ⟨y, hyR⟩).trans bx2)
    exact (congrArg (fun z : ↥(afy i sign ×ˢ Icc α β) =>
      (z : P2 × ℝ).2) (f.injective hfy)).symm
end PoincareMT.aY.dO
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO.aef
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
def cV2.eDd
    {E X : Type*} [Qd E] [Qf ℝ E] [Qb X]
    {F : Set X} {f : E → X} {W : Set E} {a b : E}
    (p : cV2 F f W a b) : Path a b where
  toFun t := p.chart t
  continuous_toFun := continuous_subtype_val.comp p.chart.continuous
  source' := p.cvM
  target' := p.ehP
theorem q33
    {E X : Type*} [Qb E] [Qb X] {F : Set X}
    (f : E → X) {x y z : E} {u v w : F}
    (p : Path x y) (q : Path y z) (a : Path u v) (b : Path v w)
    (ha : ∀ t, (a t : X) = f (p t)) (hb : ∀ t, (b t : X) = f (q t)) :
    ∀ t, (a.trans b t : X) = f (p.trans q t) := by
  intro t
  simp only [Path.trans_apply]
  split_ifs
  · exact ha _
  · exact hb _
theorem q34
    {X : Type*} [Qb X] {F : Set X}
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (f : V2 → X) (rim : C(Q2, F))
    (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (hout : aFh.auX (acZ.map rim.continuous) ∉ J)
    (H : Q2 ≃ₜ Q2)
    {x : F} (rho : Path x x)
    (jD : ∀ t, (rho t : X) = f (H (acZ t)))
    (p : Path base x) : p.auX rho ∉ J := by
  have hx : rim (H ajf) = x := by
    apply Subtype.ext
    exact (fq _).symm.trans (by simpa using (jD 0).symm)
  have he : ((acZ.map H.continuous).map rim.continuous) =
      rho.cast hx hx := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact (fq _).symm.trans (jD t).symm
  have hnew := aa9z H rim J aFh (p.cast rfl hx) hout
  rw [he] at hnew
  exact hnew
theorem aa88
    {X : Type*} [Qb X] {F : Set X} {base : F}
    (f : V2 → X) (rim : C(Q2, F))
    (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf)) (H : Q2 ≃ₜ Q2)
    {x : F} (rho : Path x x)
    (jD : ∀ t, (rho t : X) = f (H (acZ t))) :
    Nonempty (Path base x) := by
  let : PathConnectedSpace auS :=
    eSq.pathConnectedSpace cvV.continuous
  let : PathConnectedSpace Q2 :=
    mS9.symm.surjective.pathConnectedSpace mS9.symm.continuous
  have hx : x = rim (H ajf) := by
    apply Subtype.ext
    have hr : (x : X) = f (H ajf) := by simpa using jD 0
    exact hr.trans (fq _)
  exact ⟨(aFh.trans
    ((PathConnectedSpace.somePath ajf (H ajf)).map rim.continuous)).cast
      rfl hx⟩
end PoincareMT.aY.dO.aef
end
section
open Set
namespace OpenPartialHomeomorph
theorem rGW {E X : Type*}
    [Qb E] [Qb X] [T2Space X]
    (Q : Qc E X) (H : Qc E E)
    {c : E} {K : Set E} {U : Set X}
    (hK : Qe K) (hKS : K ⊆ Q.source) (hcK : c ∈ K)
    (hHS : H.source = Q.source \ {c}) (hHT : H.target ⊆ Q.source)
    (hfix : EqOn H id (Q.source \ K))
    (himage : Q '' H.target ⊆ U) (abY : (Q '' K)ᶜ ⊆ U) :
    ∃ f : X → X,
      IsLocalHomeomorphOn f {Q c}ᶜ ∧ MapsTo f {Q c}ᶜ U ∧
      EqOn f (Q.symm.trans (H.trans Q)) (Q.symm.trans (H.trans Q)).source ∧
      EqOn f id (Q '' K)ᶜ := by
  have hcS : c ∈ Q.source := hKS hcK
  let e := Q.symm.trans (H.trans Q)
  have hES : e.source = Q.target \ {Q c} := by
    ext z
    change (z ∈ Q.target ∧ Q.symm z ∈ H.source ∧ H (Q.symm z) ∈ Q.source) ↔
      (z ∈ Q.target ∧ z ∉ {Q c})
    constructor
    · rintro ⟨hzQ, hzH, _⟩
      refine ⟨hzQ, ?_⟩
      have hne : Q.symm z ∉ ({c} : Set E) := (hHS ▸ hzH).2
      intro he
      have hz : z = Q c := mem_singleton_iff.mp he
      apply hne
      rw [hz, Q.left_inv hcS]
      exact mem_singleton c
    · rintro ⟨hzQ, hzne⟩
      have hzH : Q.symm z ∈ H.source := by
        rw [hHS]
        refine ⟨Q.map_target hzQ, ?_⟩
        intro he
        apply hzne
        have he' : Q.symm z = c := mem_singleton_iff.mp he
        exact mem_singleton_iff.mpr ((Q.right_inv hzQ).symm.trans (congrArg Q he'))
      exact ⟨hzQ, hzH, hHT (H.map_source hzH)⟩
  have hQK : Qe (Q '' K) :=
    hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)
  let d : Qc X X := ofSet (Q '' K)ᶜ hQK.isClosed.isOpen_compl
  have hdS : d.source = (Q '' K)ᶜ := rfl
  have hcover : e.source ∪ d.source = {Q c}ᶜ := by
    rw [hES, hdS]
    ext z
    constructor
    · rintro (hz | hz)
      · exact hz.2
      · intro he
        have he' : z = Q c := mem_singleton_iff.mp he
        apply hz
        rw [he']
        exact mem_image_of_mem Q hcK
    · intro hz
      by_cases hzQ : z ∈ Q.target
      · exact Or.inl ⟨hzQ, hz⟩
      · refine Or.inr ?_
        rintro ⟨x, hxK, rfl⟩
        exact hzQ (Q.map_source (hKS hxK))
  have heq : EqOn e d (e.source ∩ d.source) := by
    intro z hz
    have hzQ : z ∈ Q.target := (hES ▸ hz.1).1
    have hxS : Q.symm z ∈ Q.source := Q.map_target hzQ
    have hxK : Q.symm z ∉ K := by
      intro hx
      exact hz.2 ⟨Q.symm z, hx, Q.right_inv hzQ⟩
    change Q (H (Q.symm z)) = z
    rw [hfix ⟨hxS, hxK⟩]
    exact Q.right_inv hzQ
  obtain ⟨f, hf, hfe, hfd⟩ := e.iV0 d heq
  refine ⟨f, hcover ▸ hf, ?_, hfe, hfd⟩
  intro z hz
  have fTT : z ∈ e.source ∪ d.source := hcover.symm ▸ hz
  rcases fTT with hze | hzd
  · rw [hfe hze]
    have hzH : Q.symm z ∈ H.source := hze.2.1
    exact himage ⟨H (Q.symm z), H.map_source hzH, rfl⟩
  · rw [hfd hzd]
    exact abY hzd
end OpenPartialHomeomorph
end
section
open Set
namespace OpenPartialHomeomorph
theorem efT {E X : Type*}
    [Qb E] [Qb X] [T2Space X]
    (Q : Qc E X) (H : E ≃ₜ E)
    {K : Set E} (hK : Qe K) (hKS : K ⊆ Q.source)
    (hfix : EqOn H id Kᶜ) :
    ∃ F : X ≃ₜ X,
      EqOn F (Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)) Q.target ∧
      EqOn F id (Q '' K)ᶜ := by
  have hpres (G : E ≃ₜ E) (hG : EqOn G id Kᶜ) : MapsTo G Q.source Q.source := by
    intro x hx
    by_contra hn
    have cdc : G x ∉ K := fun h => hn (hKS h)
    have he : G x = x := G.injective (hG cdc)
    exact hn (he.symm ▸ hx)
  have dZm : EqOn H.symm id Kᶜ := by
    intro x hx
    change H.symm x = x
    apply H.injective
    rw [H.apply_symm_apply, show H x = x from hfix hx]
  let e := Q.symm.trans (H.toOpenPartialHomeomorph.trans Q)
  have heS : e.source = Q.target := by
    ext z
    change (z ∈ Q.target ∧ Q.symm z ∈ univ ∧ H (Q.symm z) ∈ Q.source) ↔ z ∈ Q.target
    exact ⟨And.left, fun hz => ⟨hz, mem_univ _, hpres H hfix (Q.map_target hz)⟩⟩
  have heT : e.target = Q.target := by
    ext z
    change ((z ∈ Q.target ∧ Q.symm z ∈ univ) ∧ H.symm (Q.symm z) ∈ Q.source) ↔
      z ∈ Q.target
    exact ⟨fun hz => hz.1.1,
      fun hz => ⟨⟨hz, mem_univ _⟩, hpres H.symm dZm (Q.map_target hz)⟩⟩
  have hQK : Qe (Q '' K) :=
    hK.image_of_continuousOn (Q.continuousOn_toFun.mono hKS)
  let O := (Q '' K)ᶜ
  let d := OpenPartialHomeomorph.ofSet O hQK.isClosed.isOpen_compl
  have hdS : d.source = O := rfl
  have hcover : e.source ∪ d.source = univ := by
    rw [heS, hdS]
    apply eq_univ_of_forall
    intro z
    by_cases hzQ : z ∈ Q.target
    · exact Or.inl hzQ
    · refine Or.inr ?_
      rintro ⟨x, hx, rfl⟩
      exact hzQ (Q.map_source (hKS hx))
  have heq : EqOn e d (e.source ∩ d.source) := by
    intro z hz
    have hzQ : z ∈ Q.target := heS ▸ hz.1
    have hxK : Q.symm z ∉ K := by
      intro hx
      exact hz.2 ⟨Q.symm z, hx, Q.right_inv hzQ⟩
    change Q (H (Q.symm z)) = z
    rw [hfix hxK]
    exact Q.right_inv hzQ
  obtain ⟨f, hf, hfe, hfd⟩ := e.iV0 d heq
  have ac0q : IsLocalHomeomorph f :=
    isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr (hcover ▸ hf)
  have bpa : EqOn f id Q.targetᶜ := by
    intro z hz
    apply hfd
    rintro ⟨x, hx, rfl⟩
    exact hz (Q.map_source (hKS hx))
  have hfin : MapsTo f Q.target Q.target := by
    intro z hz
    have hze : z ∈ e.source := heS.symm ▸ hz
    rw [hfe hze]
    exact heT ▸ e.map_source hze
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ Q.target
      · by_cases hy : y ∈ Q.target
        · have hxe : x ∈ e.source := heS.symm ▸ hx
          have hye : y ∈ e.source := heS.symm ▸ hy
          exact e.injOn hxe hye (by simpa only [hfe hxe, hfe hye] using hxy)
        · have hfy : f y = y := bpa hy
          exact (hy (hfy ▸ hxy ▸ hfin hx)).elim
      · by_cases hy : y ∈ Q.target
        · have hfx : f x = x := bpa hx
          exact (hx (hfx ▸ hxy.symm ▸ hfin hy)).elim
        · simpa only [bpa hx, bpa hy, id_eq] using hxy
    · intro y
      by_cases hy : y ∈ Q.target
      · have hyt : y ∈ e.target := heT.symm ▸ hy
        refine ⟨e.symm y, ?_⟩
        rw [hfe (e.map_target hyt)]
        exact e.right_inv hyt
      · exact ⟨y, bpa hy⟩
  refine ⟨ac0q.toHomeomorphOfBijective hbij, ?_, ?_⟩
  · intro z hz
    exact hfe (heS.symm ▸ hz)
  · exact hfd
end OpenPartialHomeomorph
end
section
open Set
namespace Geometry.aIv
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem abRp (W : aIv E)
    {q : E} {β γ : ℝ}
    (M : aml W.carrier W.height q β)
    (bby : aml W.carrier (-W.height) q γ)
    (l7 : ∀ c ∈ Ioo (0 : ℝ) β,
      asa (W.carrier ∩ {x | W.height x = c}))
    (eEj : ∀ c ∈ Ioo (0 : ℝ) γ,
      asa (W.carrier ∩ {x | (-W.height) x = c}))
    (hsource : ∀ x ∈ W.carrier, W.height x ∈ Ioo (-γ) β → W.height x ≠ 0 →
      x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
        x ∈ closure (W.carrier ∩ {y | W.height x < W.height y}))
    {m : ℕ} (n : Fin m → ℕ) (P : ∀ i, Polygon E (n i + 3))
    (hP : ∀ i, Function.Injective (P i) ∧ (P i).vH)
    (hpair : Pairwise (fun i k => (P i).boundary ℝ ∩ (P k).boundary ℝ ⊆ {q}))
    (ajQ : ¬ Pairwise (fun i k => Disjoint ((P i).boundary ℝ) ((P k).boundary ℝ)))
    (kL : W.carrier ∩ {x | W.height x = 0} = ⋃ i, (P i).boundary ℝ)
    (hcount : aJW (fun i => (P i).boundary ℝ) = W.aDx 0)
    (j : Fin m) (hqP : q ∉ (P j).boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d ((P j).boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ ((P j).boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ ((P j).boundary ℝ))
    (hunion : s₀ ∪ s₁ = W.carrier) (hinter : s₀ ∩ s₁ = (P j).boundary ℝ)
    (aiW : d ⊆ {x | W.height x = 0}) (hcap : d ∩ W.carrier = (P j).boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : W.carrier ∩ {x | W.height x = 0} = (P j).boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s ((P j).boundary ℝ) ∧
      c8 (ℝ × ℝ) s' ((P j).boundary ℝ) ∧
      s ∪ s' = W.carrier ∧ s ∩ s' = (P j).boundary ℝ ∧
      ∃ H G : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (G : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        fF (G : E → E) (s' ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' (P j).boundary ℝ) ∧
        c8 (ℝ × ℝ) (G '' d) (G '' (P j).boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧ (∀ x ∈ bby.residual, G x = x) ∧
        (∀ x, x ∉ U → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |W.height x| → H x = x ∧ G x = x) ∧
        (∀ x, W.height x ≤ W.height (H x) ∧ W.height (G x) ≤ W.height x) ∧
        ((H '' (s ∪ d)) ∩ {x | W.height x = 0} =
          (((s ∪ d) ∩ {x | W.height x = 0}) \ d)) ∧
        ((G '' (s' ∪ d)) ∩ {x | W.height x = 0} =
          (((s' ∪ d) ∩ {x | W.height x = 0}) \ d)) ∧
        (q ∈ s →
          Nonempty (aml (H '' (s ∪ d)) W.height q β) ∧
          Nonempty (aml (H '' (s ∪ d)) (-W.height) q γ)) ∧
        (q ∈ s' →
          Nonempty (aml (G '' (s' ∪ d)) W.height q β) ∧
          Nonempty (aml (G '' (s' ∪ d)) (-W.height) q γ)) ∧
        (∃ t : ℝ, t ∈ Ioo 0 β ∧ ∃ p : E, p ∈ d \ (P j).boundary ℝ ∧
          (H '' d) ∩ {x | W.height x = t * (2 / 3)} = {H p} ∧
          (∀ c : ℝ, c < t * (2 / 3) ∨ t < c →
            (H '' d) ∩ {x | W.height x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((H '' d) ∩ {x | W.height x ≤ t * a})
              ((H '' d) ∩ {x | W.height x = t * a})) ∧
          (∀ c ∈ Ioo (0 : ℝ) t, c ≠ t * (2 / 3) →
            asa ((H '' (s ∪ d)) ∩ {x | W.height x = c})) ∧
          (∀ x ∈ H '' (s ∪ d), W.height x ∈ Ioo (-γ) β →
            W.height x ≠ 0 → x ≠ H p →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height x < W.height y})) ∧
          ∀ C : Set ℝ, C.Finite →
            (∀ x ∈ W.carrier, W.height x ∉ C →
              x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
                x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) →
            (insert 0 (insert (W.height (H p)) C)).Finite ∧
              ∀ x ∈ H '' (s ∪ d), W.height x ∉ insert 0 (insert (W.height (H p)) C) →
                x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height y < W.height x}) ∧
                  x ∈ closure ((H '' (s ∪ d)) ∩ {y | W.height x < W.height y})) ∧
        (∃ u : ℝ, u ∈ Ioo 0 γ ∧ ∃ p : E, p ∈ d \ (P j).boundary ℝ ∧
          (G '' d) ∩ {x | (-W.height) x = u * (2 / 3)} = {G p} ∧
          (∀ c : ℝ, c < u * (2 / 3) ∨ u < c →
            (G '' d) ∩ {x | (-W.height) x = c} = ∅) ∧
          (∀ a : ℝ, a ∈ Ioc (2 / 3) 1 →
            c8 (ℝ × ℝ) ((G '' d) ∩ {x | (-W.height) x ≤ u * a})
              ((G '' d) ∩ {x | (-W.height) x = u * a})) ∧
          (∀ c ∈ Ioo (0 : ℝ) u, c ≠ u * (2 / 3) →
            asa ((G '' (s' ∪ d)) ∩ {x | (-W.height) x = c})) ∧
          (∀ x ∈ G '' (s' ∪ d), W.height x ∈ Ioo (-γ) β →
            W.height x ≠ 0 → x ≠ G p →
            x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height y < W.height x}) ∧
              x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height x < W.height y})) ∧
          ∀ C : Set ℝ, C.Finite →
            (∀ x ∈ W.carrier, W.height x ∉ C →
              x ∈ closure (W.carrier ∩ {y | W.height y < W.height x}) ∧
                x ∈ closure (W.carrier ∩ {y | W.height x < W.height y})) →
            (insert 0 (insert (W.height (G p)) C)).Finite ∧
              ∀ x ∈ G '' (s' ∪ d), W.height x ∉ insert 0 (insert (W.height (G p)) C) →
                x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height y < W.height x}) ∧
                  x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height x < W.height y})) ∧
        (∀ c : ℝ, c ≠ 0 →
          (aP9 ((H '' (s ∪ d)) ∩ {x | W.height x = c}) 0 ∧
            aP9 ((G '' (s' ∪ d)) ∩ {x | W.height x = c}) 0) ∨
          ((∃ F : (s ∩ {x | W.height x = c} : Set E) ≃ₜ
            ((H '' (s ∪ d)) ∩ {x | W.height x = c} : Set E), F.f8) ∧
           (∃ F : (s' ∩ {x | W.height x = c} : Set E) ≃ₜ
            ((G '' (s' ∪ d)) ∩ {x | W.height x = c} : Set E), F.f8))) ∧
        (∃ e : (H '' (s ∪ d) : Set E) ≃ₜ frontier (aoI.aqr 1),
          e.f8) ∧
        (∃ e : (G '' (s' ∪ d) : Set E) ≃ₜ frontier (aoI.aqr 1),
          e.f8) ∧
        ∃ L R : aIv E,
          L.carrier = H '' (s ∪ d) ∧ R.carrier = G '' (s' ∪ d) ∧
          L.height = W.height ∧ R.height = W.height ∧
          L.complexity + R.complexity < W.complexity ∧
          L.complexity < W.complexity ∧ R.complexity < W.complexity ∧
          (∀ c, L.aDx c + R.aDx c ≤ W.aDx c) ∧
          Function.support L.aDx ⊆ Function.support W.aDx ∧
          Function.support R.aDx ⊆ Function.support W.aDx ∧
          L.aDx 0 + R.aDx 0 < W.aDx 0 ∧
          (q ∉ s → L.aDx 0 = 0) ∧ (q ∉ s' → R.aDx 0 = 0) ∧
          (W.bwY →
            L.bwY ∧ R.bwY) ∧
          (W.bRc →
            (∀ c, W.aDx c ≠ 0 → c ≠ 0 → δ < |c|) →
            L.bRc ∧ R.bRc) := by
  let ε := min δ (min β γ) / 2
  have cQ : 0 < min δ (min β γ) := lt_min hδ (lt_min M.anr bby.anr)
  have hε : 0 < ε := half_pos cQ
  have hεδ : ε ≤ δ := (half_lt_self cQ).le.trans (min_le_left _ _)
  have hεβ : ε < β :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεγ : ε < γ :=
    (half_lt_self cQ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
      cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
      hfix, abC, gfl, ge9, aD3, a6S, cCB, g0b, g0c,
      m63, m65, ao2⟩ :=
    M.acLD bby
      l7 eEj hsource (P j) (hP j).2 (hP j).1 hqP
      hd hs₀ hs₁ hunion hinter aiW hcap N hN adi hdN hU hdU hε
  have hdP (i : Fin m) (hij : i ≠ j) : Disjoint d ((P i).boundary ℝ) := by
    apply disjoint_left.mpr
    intro x hxd hxi
    have hxS : x ∈ W.carrier :=
      (kL.symm.subset (mem_iUnion.mpr ⟨i, hxi⟩)).1
    have hxb : x ∈ (P j).boundary ℝ := hcap.subset ⟨hxd, hxS⟩
    have hxq : x = q := hpair hij.symm ⟨hxb, hxi⟩
    exact hqP (hxq ▸ hxb)
  obtain ⟨a₀, a₁, cAQ, bIb, hstrict, acOV, acOW⟩ :=
    Polygon.acNO
      (Z := {x | W.height x = 0}) n P hP
      (subsingleton_singleton (a := q)) hpair ajQ j
      hs.isCompact.isClosed hs'.isCompact.isClosed bnH hd.1
      (by simpa only [hss] using kL) hdP
  rw [← a6S] at cAQ
  rw [← cCB] at bIb
  have j8 : s ∩ s' ⊆ {x | W.height x = 0} :=
    bnH.subset.trans (hd.1.trans aiW)
  obtain ⟨L, R, hL, hR, hLA, hRA, hlt, bZW, aFu, hpoint, i4k, i4l⟩ :=
    W.rG5 hs.isCompact.isClosed hs'.isCompact.isClosed
      hss j8 ao2 cAQ bIb (hstrict.trans_eq hcount)
  have nki : L.aDx 0 + R.aDx 0 < W.aDx 0 := by
    rw [bZW, aFu]
    exact hstrict.trans_eq hcount
  have hsd : s ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => hcap.subset ⟨hx.2, hss.subset (Or.inl hx.1)⟩
    · exact fun x hx => ⟨hs.1 hx, hd.1 hx⟩
  have fxX : s' ∩ d = (P j).boundary ℝ := by
    apply Subset.antisymm
    · exact fun x hx => hcap.subset ⟨hx.2, hss.subset (Or.inr hx.1)⟩
    · exact fun x hx => ⟨hs'.1 hx, hd.1 hx⟩
  have eSS := hs.kuJ hd hsd H cWL
  have gct := hs'.kuJ hd fxX G cWM
  obtain ⟨t, ht, p, hp, rIG, njA, faN, acOX, ekr⟩ := m63
  obtain ⟨u, hu, r, hr, rIH, njD, eIW, acOY, eks⟩ := m65
  have rII : (H '' (s ∪ d)) ∩ {x | W.height x = 0} ⊆
      (s ∩ {x | W.height x = 0}) \ d := by
    intro x hx
    have h := a6S.subset hx
    exact ⟨⟨h.1.1.resolve_right h.2, h.1.2⟩, h.2⟩
  have rIJ : (G '' (s' ∪ d)) ∩ {x | (-W.height) x = 0} ⊆
      (s' ∩ {x | (-W.height) x = 0}) \ d := by
    simp only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero]
    intro x hx
    have h := cCB.subset hx
    exact ⟨⟨h.1.1.resolve_right h.2, h.1.2⟩, h.2⟩
  have acOZ := H.rGe W.height
    hs.isCompact.isClosed (by simpa only [inter_comm] using hsd.subset) hp rIG
  have acO0 := G.rGe (-W.height)
    hs'.isCompact.isClosed (by simpa only [inter_comm] using fxX.subset) hr rIH
  have dJV (hW : W.bRc)
      (o8 : ∀ c, W.aDx c ≠ 0 → c ≠ 0 → δ < |c|) :
      L.bRc ∧ R.bRc := by
    have dit := hs
    have nkj := hs'
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks, hKs, blV, _⟩, _⟩, _⟩ := dit
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨Ks', ej9, nkl, _⟩, _⟩, _⟩ := nkj
    have nkm : (G '' (s' ∪ d)) ∩ {x | W.height x = 0} ⊆
        s' ∩ {x | W.height x = 0} := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using
        rIJ.trans sdiff_subset
    exact ⟨hW.kuK L H hL hLA i4k hs.isCompact.isClosed
      hs'.isCompact.isClosed hss Ks hKs blV j8 aiW hδ o8
      (fun x hx => (abC x (hεδ.trans hx)).1) n P hP kL hpair
      (rII.trans sdiff_subset) g0b,
      hW.kuK R G hR hRA i4l hs'.isCompact.isClosed
        hs.isCompact.isClosed (by simpa only [union_comm] using hss) Ks' ej9 nkl
        (by simpa only [inter_comm] using j8) aiW hδ o8
        (fun x hx => (abC x (hεδ.trans hx)).2) n P hP kL hpair nkm g0c⟩
  have gcu (hW : W.bwY) :
      L.bwY ∧ R.bwY := by
    have acO1 := H.rGf W.height
      hs'.isCompact.isClosed hss (bnH.subset.trans hd.1)
      (fun x => (aD3 x).1) gfl rII hW
    have g0a : ∀ x ∈ W.carrier,
        x ∈ closure ((W.carrier ∩ {y | (-W.height) y = (-W.height) x}) \ {x}) →
        x ∈ closure (W.carrier ∩ {y | (-W.height) y < (-W.height) x}) ∧
          x ∈ closure (W.carrier ∩ {y | (-W.height) x < (-W.height) y}) := by
      intro x hx hacc
      have guX : x ∈ closure ((W.carrier ∩ {y | W.height y = W.height x}) \ {x}) := by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_inj] using hacc
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using (hW x hx guX).symm
    have acO2 := G.rGf (-W.height)
      hs.isCompact.isClosed (by simpa only [union_comm] using hss)
      (by simpa only [inter_comm] using bnH.subset.trans hd.1)
      (fun x => by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using
        (aD3        x).2)
      (fun x hx hxA => ge9 x hx (by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using hxA))
      rIJ g0a
    have acO3 : ∀ x ∈ G '' (s' ∪ d), W.height x = 0 →
        x ∈ closure (((G '' (s' ∪ d)) ∩ {y | W.height y = 0}) \ {x}) →
        x ∈ closure ((G '' (s' ∪ d)) ∩ {y | W.height y < 0}) ∧
          x ∈ closure ((G '' (s' ∪ d)) ∩ {y | 0 < W.height y}) := by
      intro x hx amE hacc
      have e5P : (-W.height) x = 0 := by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using amE
      have guX : x ∈ closure (((G '' (s' ∪ d)) ∩ {y | (-W.height) y = 0}) \ {x}) := by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hacc
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos, neg_lt_zero] using
        (acO2 x hx e5P guX).symm
    have hH := H.kuL
      (F := {H p}) W.height W.height.continuous_of_finiteDimensional
      hs'.isCompact.isClosed hss j8 aiW hε hεβ hεγ
      (fun x hx => (abC x hx).1) hW acO1 ekr
      (fun x hx => (mem_singleton_iff.mp hx).symm ▸ acOZ)
    have hG := G.kuL
      (F := {G r}) W.height W.height.continuous_of_finiteDimensional
      hs.isCompact.isClosed (by simpa only [union_comm] using hss)
      (by simpa only [inter_comm] using j8) aiW hε hεβ hεγ
      (fun x hx => (abC x hx).2) hW acO3 eks
      (fun x hx => (mem_singleton_iff.mp hx).symm ▸ (by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_inj] using acO0))
    exact ⟨by simpa only [bwY, hL, hLA] using hH,
      by simpa only [bwY, hR, hRA] using hG⟩
  refine ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
    cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
    hfix, (fun x hx => abC x (hεδ.trans hx)), aD3, a6S, cCB,
    g0b, g0c,
    ⟨t, ht, p, hp, rIG, njA, faN, acOX, ekr, ?_⟩,
    ⟨u, hu, r, hr, rIH, njD, eIW, acOY, eks, ?_⟩,
    ao2, eSS, gct,
    L, R, hL, hR, hLA, hRA, hlt, by omega, by omega,
    hpoint, i4k, i4l, nki,
    (fun hq => bZW.trans (acOV (disjoint_singleton_left.mpr hq))),
    (fun hq => aFu.trans (acOW (disjoint_singleton_left.mpr hq))),
    gcu, dJV⟩
  · intro C hC ahv
    have hH := H.kuM
      (F := {H p}) W.height W.height.continuous_of_finiteDimensional
      hs'.isCompact.isClosed hss j8 aiW hε hεβ hεγ
      (fun x hx => (abC x hx).1) hC (finite_singleton _) ahv
      (fun x hx hxA amE hxp => ekr x hx hxA amE hxp)
    simpa only [image_singleton, union_singleton] using hH
  · intro C hC ahv
    have hG := G.kuM
      (F := {G r}) W.height W.height.continuous_of_finiteDimensional
      hs.isCompact.isClosed (by simpa only [union_comm] using hss)
      (by simpa only [inter_comm] using j8) aiW hε hεβ hεγ
      (fun x hx => (abC x hx).2) hC (finite_singleton _) ahv
      (fun x hx hxA amE hxr => eks x hx hxA amE hxr)
    simpa only [image_singleton, union_singleton] using hG
end Geometry.aIv
end
section
open Set
namespace Geometry
variable {E : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acNX
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    {n : ℕ} (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    (hqP : q ∈ P.boundary ℝ) {d s₀ s₁ U : Set E}
    (hd : c8 (ℝ × ℝ) d (P.boundary ℝ))
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hunion : s₀ ∪ s₁ = S) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aiW : d ⊆ {x | A x = 0}) (hcap : d ∩ S = P.boundary ℝ)
    (N : SimplicialComplex ℝ E) (hN : N.faces.Finite)
    (adi : S ∩ {x | A x = 0} = P.boundary ℝ ∪ N.space)
    (hdN : d ∩ N.space ⊆ {q}) (hU : IsOpen U) (hdU : d ⊆ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s s' : Set E, ((s = s₀ ∧ s' = s₁) ∨ (s = s₁ ∧ s' = s₀)) ∧
      c8 (ℝ × ℝ) s (P.boundary ℝ) ∧
      c8 (ℝ × ℝ) s' (P.boundary ℝ) ∧
      s ∪ s' = S ∧ s ∩ s' = P.boundary ℝ ∧
      ∃ H G : E ≃ₜ E,
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (H : E → E) L.space) ∧
        (∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
          fF (G : E → E) L.space) ∧
        fF (H : E → E) (s ∪ d) ∧
        fF (G : E → E) (s' ∪ d) ∧
        c8 (ℝ × ℝ) (H '' d) (H '' P.boundary ℝ) ∧
        c8 (ℝ × ℝ) (G '' d) (G '' P.boundary ℝ) ∧
        (∀ x ∈ M.residual, H x = x) ∧ (∀ x ∈ bby.residual, G x = x) ∧
        (∀ x, x ∉ U → H x = x ∧ G x = x) ∧
        (∀ x, δ ≤ |A x| → H x = x ∧ G x = x) ∧
        (∀ x, A x ≤ A (H x) ∧ A (G x) ≤ A x) ∧
        ((H '' (s ∪ d)) ∩ {x | A x = 0} =
          (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) ∧
        ((G '' (s' ∪ d)) ∩ {x | A x = 0} =
          (((s' ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q})) ∧
        Nonempty (aml (H '' (s ∪ d)) A q β) ∧
        Nonempty (aml (H '' (s ∪ d)) (-A) q γ) ∧
        Nonempty (aml (G '' (s' ∪ d)) A q β) ∧
        Nonempty (aml (G '' (s' ∪ d)) (-A) q γ) ∧
        ((∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
            x ∈ closure (S ∩ {y | A y < A x}) ∧
              x ∈ closure (S ∩ {y | A x < A y})) →
          (∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
            x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
          (∀ x ∈ G '' (s' ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
            x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A y < A x}) ∧
              x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A x < A y}))) ∧
        ∀ c : ℝ, c ≠ 0 →
          (∃ F : (s ∩ {x | A x = c} : Set E) ≃ₜ
            ((H '' (s ∪ d)) ∩ {x | A x = c} : Set E), F.f8) ∧
          (∃ F : (s' ∩ {x | A x = c} : Set E) ≃ₜ
            ((G '' (s' ∪ d)) ∩ {x | A x = c} : Set E), F.f8) := by
  obtain ⟨s, s', ae0, hs, hs', hss, bnH, _, bt7,
      H, cWL, eCs, ge4, ge5, _, fpe, njz, _,
      kum, a6S, g0b, gfl, ekr, acNY⟩ :=
    M.rIi bby
      P hPe hPi hqP hd hs₀ hs₁ hunion hinter aiW hcap N hN adi hdN hU hdU hδ
  have njB : aml S (-(-A)) q β := by simpa only [neg_neg] using M
  have kun : d ⊆ {x | (-A) x = 0} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using aiW
  have ekl : S ∩ {x | (-A) x = 0} = P.boundary ℝ ∪ N.space := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using adi
  obtain ⟨r, _, i31, _, _, _, _, cQQ, _,
      G, cWM, ge6, ge7, ge8, _, c3T, njC, _,
      kuo, cCB, g0c, i4i, eks, acNZ⟩ :=
    bby.rIi njB
      P hPe hPi hqP hd hs₀ hs₁ hunion hinter kun hcap N hN ekl hdN hU hdU hδ
  have ipf : d ∩ closure ((r ∪ d) ∩ {x | 0 < A x}) ⊆ {q} := by
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_zero] using cQQ
  have hsr : s ≠ r := by
    intro heq
    obtain ⟨ec⟩ := P.blL hPe hPi
    obtain ⟨x, hxb, hxq⟩ :=
      (dZ1 (P.boundary ℝ) ec q).nonempty
    have an3 := bt7 ⟨hxb, hxq⟩
    rw [heq] at an3
    exact hxq (ipf ⟨hd.1 hxb, an3⟩)
  have mVH : r = s' := by
    rcases ae0 with ⟨hs, hs'⟩ | ⟨hs, hs'⟩
    · rcases i31 with ⟨hr, _⟩ | ⟨hr, _⟩
      · exact (hsr (hs.trans hr.symm)).elim
      · exact hr.trans hs'.symm
    · rcases i31 with ⟨hr, _⟩ | ⟨hr, _⟩
      · exact hr.trans hs'.symm
      · exact (hsr (hs.trans hr.symm)).elim
  subst r
  have ajv (hsource : ∀ x ∈ S, A x ∈ Ioo (-γ) β → A x ≠ 0 →
      x ∈ closure (S ∩ {y | A y < A x}) ∧ x ∈ closure (S ∩ {y | A x < A y})) :
      (∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
          x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) ∧
      (∀ x ∈ G '' (s' ∪ d), A x ∈ Ioo (-γ) β → A x ≠ 0 →
        x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A y < A x}) ∧
          x ∈ closure ((G '' (s' ∪ d)) ∩ {y | A x < A y})) := by
    refine ⟨ekr hsource, ?_⟩
    have g0a : ∀ x ∈ S, (-A) x ∈ Ioo (-β) γ → (-A) x ≠ 0 →
        x ∈ closure (S ∩ {y | (-A) y < (-A) x}) ∧
          x ∈ closure (S ∩ {y | (-A) x < (-A) y}) := by
      intro x hx hxA amE
      have ekq : A x ∈ Ioo (-γ) β := by
        change -β < -A x ∧ -A x < γ at hxA
        constructor <;> linarith [hxA.1, hxA.2]
      have e5P : A x ≠ 0 := by
        simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_ne_zero] using amE
      obtain ⟨hlo, hhi⟩ := hsource x hx ekq e5P
      exact ⟨by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hhi,
        by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hlo⟩
    intro x hx hxA amE
    have ekq : (-A) x ∈ Ioo (-β) γ := by
      change -β < -A x ∧ -A x < γ
      constructor <;> linarith [hxA.1, hxA.2]
    have e5P : (-A) x ≠ 0 := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_ne_zero] using amE
    obtain ⟨hlo, hhi⟩ := eks g0a x hx ekq e5P
    exact ⟨by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hhi,
      by simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_lt_neg_iff] using hlo⟩
  refine ⟨s, s', ae0, hs, hs', hss, bnH, H, G,
    cWL, cWM, eCs, ge6, ge4, ge7, ge5, ge8,
    (fun x hx => ⟨fpe x hx, c3T x hx⟩), ?_, ?_, a6S, ?_,
    g0b, gfl, ?_, g0c, ajv, fun c hc => ?_⟩
  · intro x hx
    exact ⟨njz x hx, njC x
      (by simpa only [AffineMap.coe_neg, Pi.neg_apply, abs_neg] using hx)⟩
  · intro x
    exact ⟨kum x, by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_le_neg_iff] using kuo x⟩
  · simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using cCB
  · simpa only [neg_neg] using i4i
  · obtain ⟨F, hF, _⟩ := acNY c hc
    refine ⟨⟨F, hF⟩, ?_⟩
    obtain ⟨F', hF', _⟩ := acNZ (-c) (neg_ne_zero.mpr hc)
    have oW : {x : E | (-A) x = -c} = {x | A x = c} := by
      ext x
      change (-A x = -c) ↔ A x = c
      exact neg_inj
    have hsource := congrArg (s' ∩ ·) oW
    have htarget := congrArg ((G '' (s' ∪ d)) ∩ ·) oW
    exact ⟨(Homeomorph.setCongr hsource.symm).trans (F'.trans (Homeomorph.setCongr htarget)),
      hF'.setCongr hsource htarget⟩
end Geometry
end
section
open Set Geometry
namespace kt3
theorem acKf :
    letI : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
    ∃ f : (AddCircle (4 * (16 : ℝ)) × ℝ) → ℝ × ℝ,
      IsLocalHomeomorphOn f (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo f (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo f (univ ×ˢ Ioo (-1 / 2) (1 / 2)) (univ ×ˢ Ioo (-1 / 2) (1 / 2)) ∧
      (∀ z ∈ univ ×ˢ Ioo (-1) 1, |(f z).1| ≤ 9) ∧
      (∀ s : ℝ, |s| ≤ 1 → ∀ t ∈ Ioo (-1) 1,
        f ((s : AddCircle (4 * (16 : ℝ))), t) = (s, t)) ∧
      ∀ a : ℝ,
        let Q := (AddCircle.openPartialHomeomorphCoe (4 * (16 : ℝ)) a).prod
          (OpenPartialHomeomorph.refl ℝ)
        k7 (f ∘ Q)
          (Q.source ∩ Q ⁻¹' (univ ×ˢ Ioo (-1) 1)) := by
  let : Fact (0 < 4 * (16 : ℝ)) := ⟨by norm_num⟩
  let p : ℝ := 4 * 16
  let U : Set (AddCircle p × ℝ) := univ ×ˢ Ioo (-1) 1
  let A : Set (AddCircle p) := ((↑) : ℝ → AddCircle p) '' Ioo (-6) 6
  let C : Set (AddCircle p) := ((↑) : ℝ → AddCircle p) '' Icc (-5) 5
  have hA : IsOpen A := by
    rw [show A = (AddCircle.br6 p 6).target from
      (AddCircle.eEt p (by norm_num [p])).symm]
    exact (AddCircle.br6 p 6).open_target
  have hC : IsClosed C :=
    (isCompact_Icc.image (AddCircle.continuous_mk' p)).isClosed
  have hCA : C ⊆ A := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  obtain ⟨e, heS, heval, cdb⟩ :=
    wZ.rGr
      (L := (16 : ℝ)) (d := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  let b := e.trans squash.toOpenPartialHomeomorph
  let m := b.trans expand.toOpenPartialHomeomorph
  let E := m.restr (A ×ˢ univ)
  let B := b.restr (Cᶜ ×ˢ univ)
  have hbS : b.source = U := by
    ext z
    change (z ∈ e.source ∧ e z ∈ univ) ↔ z ∈ U
    rw [heS]
    exact and_iff_left (mem_univ _)
  have hmS : m.source = U := by
    ext z
    change (z ∈ b.source ∧ b z ∈ univ) ↔ z ∈ U
    rw [hbS]
    exact and_iff_left (mem_univ _)
  have hES : E.source = A ×ˢ Ioo (-1) 1 := by
    rw [OpenPartialHomeomorph.restr_source, (hA.prod isOpen_univ).interior_eq, hmS]
    ext z
    simp only [U, mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    exact and_comm
  have hBS : B.source = Cᶜ ×ˢ Ioo (-1) 1 := by
    rw [OpenPartialHomeomorph.restr_source, (hC.isOpen_compl.prod isOpen_univ).interior_eq, hbS]
    ext z
    simp only [U, mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    exact and_comm
  have hcover : E.source ∪ B.source = U := by
    rw [hES, hBS]
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨mem_univ _, hz.2⟩
      · exact ⟨mem_univ _, hz.2⟩
    · intro hz
      by_cases hzC : z.1 ∈ C
      · exact Or.inl ⟨hCA hzC, hz.2⟩
      · exact Or.inr ⟨hzC, hz.2⟩
  have agG (s : ℝ) (hs : s ∈ Ioo (-6) 6) (t : ℝ) (ht : t ∈ Ioo (-1) 1) :
      e ((s : AddCircle p), t) = (s, t) := by
    rw [heval]
    have ht' : |t| < 1 := abs_lt.mpr ht
    apply wZ.acIF (by norm_num)
    · linarith
    · norm_num
      linarith [hs.1]
    · norm_num
      linarith [hs.2]
  have hEB : EqOn E B (E.source ∩ B.source) := by
    intro z hz
    have hzE : z ∈ A ×ˢ Ioo (-1) 1 := hES ▸ hz.1
    have hzB : z ∈ Cᶜ ×ˢ Ioo (-1) 1 := hBS ▸ hz.2
    obtain ⟨s, hs, b56⟩ := hzE.1
    have hs5 : 5 < |s| := by
      by_contra hn
      have hsC : s ∈ Icc (-5) 5 := abs_le.mp (le_of_not_gt hn)
      exact hzB.1 ⟨s, hsC, b56⟩
    have aB0 : z = ((s : AddCircle p), z.2) := Prod.ext b56.symm rfl
    change expand (squash (e z)) = squash (e z)
    rw [aB0, agG s hs z.2 hzE.2]
    exact acIK hs5 (abs_lt.mpr hzE.2)
  obtain ⟨f, hf, hfE, hfB⟩ := E.iV0 B hEB
  refine ⟨f, (show IsLocalHomeomorphOn f U from hcover ▸ hf), ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have eN6 : z ∈ E.source ∪ B.source := hcover.symm ▸ hz
    rcases eN6 with hzE | hzB
    · rw [hfE hzE]
      have e5L : z ∈ A ×ˢ Ioo (-1) 1 := hES ▸ hzE
      obtain ⟨s, hs, b56⟩ := e5L.1
      have aB0 : z = ((s : AddCircle p), z.2) := Prod.ext b56.symm rfl
      refine ⟨mem_univ _, ?_⟩
      change (expand (squash (e z))).2 ∈ Ioo (-1) 1
      rw [aB0, agG s hs z.2 e5L.2]
      exact acIL s (abs_lt.mpr e5L.2)
    · rw [hfB hzB]
      have i3M : z ∈ Cᶜ ×ˢ Ioo (-1) 1 := hBS ▸ hzB
      have ju := wZ.niK
        (L := (16 : ℝ)) (d := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
          z.1 ⟨i3M.2.1.le, i3M.2.2.le⟩
      refine ⟨mem_univ _, ?_⟩
      change (e z).2 / 64 ∈ Ioo (-1) 1
      rw [heval]
      constructor <;> norm_num at ju ⊢ <;> linarith [ju.1, ju.2]
  · intro z hz
    have hzU : z ∈ U := ⟨mem_univ _, by
      constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have eN6 : z ∈ E.source ∪ B.source := hcover.symm ▸ hzU
    rcases eN6 with hzE | hzB
    · rw [hfE hzE]
      have e5L : z ∈ A ×ˢ Ioo (-1) 1 := hES ▸ hzE
      obtain ⟨s, hs, b56⟩ := e5L.1
      have aB0 : z = ((s : AddCircle p), z.2) := Prod.ext b56.symm rfl
      refine ⟨mem_univ _, ?_⟩
      change (expand (squash (e z))).2 ∈ Ioo (-1 / 2) (1 / 2)
      rw [aB0, agG s hs z.2 e5L.2]
      have hb := aPj.rFJ
        (delta := (64 : ℝ)) (w := width s) (t := z.2 / 64)
          (by norm_num) (le_max_left _ _)
      have hb' : 64 * |z.2 / 64| = |z.2| := by rw [abs_div]; norm_num; ring
      have fIO : |z.2| < (1 / 2 : ℝ) :=
        abs_lt.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
      change aPj.value 64 (width s) (z.2 / 64) ∈ Ioo (-1 / 2) (1 / 2)
      simpa only [mem_Ioo, neg_div] using abs_lt.mp (lt_of_le_of_lt (hb.trans_eq hb') fIO)
    · rw [hfB hzB]
      have ju := wZ.niK
        (L := (16 : ℝ)) (d := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
          z.1 ⟨hzU.2.1.le, hzU.2.2.le⟩
      refine ⟨mem_univ _, ?_⟩
      change (e z).2 / 64 ∈ Ioo (-1 / 2) (1 / 2)
      rw [heval]
      constructor <;> norm_num at ju ⊢ <;> linarith [ju.1, ju.2]
  · intro z hz
    have eN6 : z ∈ E.source ∪ B.source := hcover.symm ▸ hz
    rcases eN6 with hzE | hzB
    · rw [hfE hzE]
      have e5L : z ∈ A ×ˢ Ioo (-1) 1 := hES ▸ hzE
      obtain ⟨s, hs, b56⟩ := e5L.1
      have aB0 : z = ((s : AddCircle p), z.2) := Prod.ext b56.symm rfl
      change |(e z).1| ≤ 9
      rw [aB0, agG s hs z.2 e5L.2]
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [hfB hzB]
      have i3M : z ∈ Cᶜ ×ˢ Ioo (-1) 1 := hBS ▸ hzB
      let q : AddCircle p := ((16 / 2 : ℝ) : AddCircle p) + z.1
      have hq : wZ.aen 16 (by norm_num) (q, z.2) ∈
          wZ.m9 16 1 := by
        rw [← wZ.gXs (L := (16 : ℝ)) (d := (1 : ℝ))
          (by norm_num) (by norm_num) (by norm_num)]
        exact ⟨(q, ⟨z.2, ⟨i3M.2.1.le, i3M.2.2.le⟩⟩), rfl⟩
      change |(e z).1| ≤ 9
      rw [heval]
      change |(wZ.aen 16 (by norm_num) (q, z.2)).1 - 16 / 2| ≤ 9
      have hb := hq.1.1
      apply abs_le.mpr
      constructor <;> norm_num at hb ⊢ <;> linarith [hb.1, hb.2]
  · intro s hs t ht
    have hs6 : s ∈ Ioo (-6) 6 := by
      have hs' := abs_le.mp hs
      constructor <;> linarith [hs'.1, hs'.2]
    have hzE : ((s : AddCircle p), t) ∈ E.source := by
      rw [hES]
      exact ⟨⟨s, hs6, rfl⟩, ht⟩
    rw [hfE hzE]
    change expand (squash (e ((s : AddCircle p), t))) = (s, t)
    rw [agG s hs6 t ht]
    exact acIJ hs t
  · intro a
    let Q := (AddCircle.openPartialHomeomorphCoe p a).prod (OpenPartialHomeomorph.refl ℝ)
    let V := Q.source ∩ Q ⁻¹' U
    have hV : IsOpen V :=
      Q.continuousOn_toFun.isOpen_inter_preimage Q.open_source (isOpen_univ.prod isOpen_Ioo)
    have coX : k7 (Q.trans b) (Q.trans b).source := by
      apply (amL (Q.trans b)).mp
      change Q.trans (e.trans squash.toOpenPartialHomeomorph) ∈ jz (ℝ × ℝ)
      rw [← OpenPartialHomeomorph.trans_assoc]
      exact (jz (ℝ × ℝ)).trans (cdb a) acIG
    have gXj : k7 (Q.trans m) (Q.trans m).source := by
      apply (amL (Q.trans m)).mp
      change Q.trans (b.trans expand.toOpenPartialHomeomorph) ∈ jz (ℝ × ℝ)
      rw [← OpenPartialHomeomorph.trans_assoc]
      exact (jz (ℝ × ℝ)).trans
        ((amL (Q.trans b)).mpr coX)
        acII
    apply k7.locality
    intro x hx
    have cRE : Q x ∈ E.source ∪ B.source := hcover.symm ▸ hx.2
    rcases cRE with hxE | hxB
    · let W := (Q.trans E).source
      refine ⟨W, ⟨hx.1, hxE⟩, ?_⟩
      have hsub : V ∩ W ⊆ (Q.trans m).source :=
        fun _ hy => ⟨hy.2.1, hy.2.2.1⟩
      apply (gXj.mono (hV.inter (Q.trans E).open_source) hsub).congr
      intro y hy
      exact (hfE hy.2.2).symm
    · let W := (Q.trans B).source
      refine ⟨W, ⟨hx.1, hxB⟩, ?_⟩
      have hsub : V ∩ W ⊆ (Q.trans b).source :=
        fun _ hy => ⟨hy.2.1, hy.2.2.1⟩
      apply (coX.mono (hV.inter (Q.trans B).open_source) hsub).congr
      intro y hy
      exact (hfB hy.2.2).symm
end kt3
end
section
open Set Geometry
namespace wZ
theorem koi {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (a8Z : d < (4 * L) / 2) {x : ℝ × ℝ}
    (hx : ‖x‖ < (4 * L) / 2) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    AddCircle.b75 (4 * L) x ∈ cdn L d ↔
      (4 * L) / 2 - d < ‖x‖ := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  have hxy : |x.1| < (4 * L) / 2 ∧ |x.2| < (4 * L) / 2 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff] using hx
  have hxI : x.1 ∈ Ioo (-(4 * L) / 2) ((4 * L) / 2) := by
    have h := abs_lt.mp hxy.1
    constructor <;> linarith [h.1, h.2]
  have hyI : x.2 ∈ Ioo (-(4 * L) / 2) ((4 * L) / 2) := by
    have h := abs_lt.mp hxy.2
    constructor <;> linarith [h.1, h.2]
  rw [AddCircle.gXi]
  simp only [cdn, mem_union, mem_prod, mem_univ, true_and, and_true]
  change ((((4 * L / 2 + x.2 : ℝ) : AddCircle (4 * L)) ∈
      ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d) ∨
    (((4 * L / 2 + x.1 : ℝ) : AddCircle (4 * L)) ∈
      ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d)) ↔ _
  rw [AddCircle.i4X (4 * L) hd a8Z hyI,
    AddCircle.i4X (4 * L) hd a8Z hxI,
    Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff]
  exact or_comm
theorem acW5 {L d : ℝ}
    (hL : 0 < L) (hd : 0 < d) (z : AddCircle (4 * L) × AddCircle (4 * L)) :
    letI : Fact (0 < 4 * L) := ⟨by linarith⟩
    z ∉ (AddCircle.b75 (4 * L)).target → z ∈ cdn L d := by
  let : Fact (0 < 4 * L) := ⟨by linarith⟩
  intro hz
  rw [AddCircle.acZQ] at hz
  have hzero : (0 : AddCircle (4 * L)) ∈
      ((↑) : ℝ → AddCircle (4 * L)) '' Ioo (-d) d :=
    ⟨0, ⟨by linarith, hd⟩, by simp⟩
  by_cases h₁ : z.1 = 0
  · exact Or.inr ⟨by rw [h₁]; exact hzero, mem_univ _⟩
  · have h₂ : z.2 = 0 := by
      by_contra hn
      exact hz ⟨h₁, hn⟩
    exact Or.inl ⟨mem_univ _, by rw [h₂]; exact hzero⟩
end wZ
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "J" => Icc (-1 : ℝ) 1
variable {X E ι : Type*} [Qb X] [T2Space X]
  [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
  {e : ι → Qc X V3} {S : Set X}
theorem oG.gQG
    (s : oG e S) (F : X → E)
    (hF : ∀ i, k7 (F ∘ (e i).symm) (e i).target)
    (hFi : InjOn F S) {N : Set E} (hN : N = F '' S)
    (c : E × ℝ → X) (hc : e5 e c (N ×ˢ J))
    (hci : Topology.IsEmbedding (fun z : (N ×ˢ J : Set (E × ℝ)) => c z))
    {t : ℝ} (ht : t ∈ J) :
    ∃ q : oG e (c '' (N ×ˢ ({t} : Set ℝ))),
      ∀ x : V3, q.map x = c (F (s.map x), t) := by
  classical
  have bSy : s.map '' sphere (0 : V3) 1 = S := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [s.map_eq ⟨x, hx⟩]
      exact (s.parametrization ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := s.parametrization.surjective ⟨y, hy⟩
      refine ⟨x, x.property, ?_⟩
      rw [s.map_eq x, hx]
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (arl : c8 V3
      (closedBall (0 : V3) 1) (sphere (0 : V3) 1))
  let A := K.aVZ (closedBall (0 : V3) 1)
  have hA : A.faces.Finite := K.a8i _ hK
  have hAs : A.space = sphere (0 : V3) 1 := by
    rw [K.a8j isClosed_closedBall (convex_closedBall _ _)
      ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩ hKs,
      frontier_closedBall _ one_ne_zero]
  have hsA : e5 e s.map A.space := hAs.symm ▸ s.afd
  have hFs : fF (F ∘ s.map) A.space :=
    hsA.aQN A hA hF
  let qNm : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)
  have kcx (x : V3) (hx : x ∈ A.space) : F (s.map x) ∈ N :=
    hN.symm.subset (mem_image_of_mem F (bSy.subset (mem_image_of_mem s.map (hAs.subset hx))))
  have hmap : MapsTo (qNm ∘ (F ∘ s.map)) A.space (N ×ˢ J) :=
    fun x hx => ⟨kcx x hx, ht⟩
  let k : V3 → X := fun x => c (F (s.map x), t)
  have hk : e5 e k (sphere (0 : V3) 1) := by
    have h := hc.afH A hA (hFs.postcomp qNm) hmap
    exact hAs ▸ h
  have hki : InjOn k (sphere (0 : V3) 1) := by
    intro x hx y hy hxy
    have hxN := kcx x (hAs.symm.subset hx)
    have hyN := kcx y (hAs.symm.subset hy)
    have hpair := congrArg Subtype.val (hci.injective
      (a₁ := ⟨(F (s.map x), t), hxN, ht⟩)
      (a₂ := ⟨(F (s.map y), t), hyN, ht⟩) hxy)
    have hsxy := hFi (bSy.subset (mem_image_of_mem s.map hx))
      (bSy.subset (mem_image_of_mem s.map hy)) (congrArg Prod.fst hpair)
    have he : s.parametrization ⟨x, hx⟩ = s.parametrization ⟨y, hy⟩ :=
      Subtype.ext (by rw [← s.map_eq ⟨x, hx⟩, ← s.map_eq ⟨y, hy⟩]; exact hsxy)
    exact congrArg Subtype.val (s.parametrization.injective he)
  have aMM : k '' sphere (0 : V3) 1 = c '' (N ×ˢ ({t} : Set ℝ)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(F (s.map x), t), ⟨kcx x (hAs.symm.subset hx), rfl⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hxS, hxF⟩ := hN.subset hz.1
      obtain ⟨w, hw, hws⟩ := bSy.symm.subset hxS
      refine ⟨w, hw, ?_⟩
      change c (F (s.map w), t) = c z
      rw [hws, hxF, ← show z.2 = t from hz.2]
  let f : sphere (0 : V3) 1 → X := fun x => k x
  have hfc : Qm f := hk.continuousOn.domRestrict
  have hfi : Function.Injective f := fun x y h => Subtype.ext (hki x.property y.property h)
  let : CompactSpace (sphere (0 : V3) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let d := hfc.isClosedEmbedding hfi |>.isEmbedding.toHomeomorph
  have hrange : range f = c '' (N ×ˢ ({t} : Set ℝ)) :=
    (image_eq_range k (sphere (0 : V3) 1)).symm.trans aMM
  exact ⟨{
    parametrization := d.trans (Homeomorph.setCongr hrange)
    map := k
    map_eq := fun _ => rfl
    afd := hk }, fun _ => rfl⟩
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
variable {E : Type*} [Qd E] [Qf ℝ E]
theorem qZ2 {S C U K : Set E}
    (hUf : frontier U = S)
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) (S ×ˢ {1}))
    (hK : IsClosed K) (hKf : frontier K ⊆ S) (hKC : K ⊆ interior C) :
    K ⊆ closure U := by
  intro x hx
  by_contra hxU
  have hxS : x ∉ S := fun h => hxU (frontier_subset_closure (hUf.symm ▸ h))
  have hxi : x ∈ interior K := by
    by_contra hn
    exact hxS (hKf ⟨hK.closure_eq.symm ▸ hx, hn⟩)
  let Z := frontier (C ×ˢ Icc (-1 : ℝ) 1)
  let Q : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹'
    ((Z \ U ×ˢ {1}) \ S ×ˢ {1})
  let W : Set Z := (Subtype.val : Z → E × ℝ) ⁻¹' (interior K ×ˢ {1})
  have hQ : IsPreconnected Q := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have hsubset : ((Z \ U ×ˢ {(1 : ℝ)}) \ S ×ˢ {1}) ⊆ Z :=
      sdiff_subset.trans sdiff_subset
    rw [image_preimage_eq_of_subset (by simpa using hsubset)]
    exact hUE.bnp.isPreconnected
  have hW : IsOpen W :=
    gTs isOpen_interior (interior_subset.trans hKC)
  have hWf : frontier W ⊆ (Subtype.val : Z → E × ℝ) ⁻¹' (S ×ˢ {1}) := by
    rw [mN8 isOpen_interior (interior_subset.trans hKC)]
    exact preimage_mono (prod_mono (frontier_interior_subset.trans hKf) subset_rfl)
  have hdis : Disjoint (frontier W) Q :=
    disjoint_left.mpr fun _ hz hq => hq.2 (hWf hz)
  have hxC : x ∈ C := interior_subset (hKC hx)
  have ci3 : (x, (1 : ℝ)) ∈ Z :=
    dgS (Subset.rfl : C ⊆ C) ⟨hxC, rfl⟩
  have hQW : (Q ∩ W).Nonempty := by
    refine ⟨⟨(x, 1), ci3⟩, ⟨⟨ci3, ?_⟩, ?_⟩, hxi, rfl⟩
    · exact fun h => hxU (subset_closure h.1)
    · exact fun h => hxS h.1
  have a1B : Q ⊆ W := hQ.aTT hW hdis hQW
  have fuB : (x, (-1 : ℝ)) ∈ Z := by
    dsimp [Z]
    rw [frontier_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Or.inl ⟨subset_closure hxC, by simp⟩
  have iQr : (⟨(x, -1), fuB⟩ : Z) ∈ Q := by
    refine ⟨⟨fuB, ?_⟩, ?_⟩ <;> intro h <;> norm_num at h
  have hbad := (a1B iQr).2
  norm_num at hbad
end PoincareMT.aY
namespace OpenPartialHomeomorph
open PoincareMT.aY
theorem aaZt
    {X E : Type*} [Qb X] [T2Space X]
    [Qd E] [Qf ℝ E]
    (e : Qc X E) {A R : Set X} {C U : Set E}
    (hAc : IsConnected A) (hAf : frontier A ⊆ R) (hRA : R ⊆ Aᶜ)
    (hcompact : Qe Aᶜ) (hsource : Aᶜ ⊆ e.source)
    (htarget : e.target = interior C) (p : X) (hp : p ∈ A) (hps : p ∉ e.source)
    (hU : IsOpen U) (hUf : frontier U = e '' R)
    (hUC : closure U ⊆ e.target) (hUc : Qe (closure U))
    (hUE : c8 ((ℝ × ℝ) × ℝ)
      (frontier (C ×ˢ Icc (-1 : ℝ) 1) \ U ×ˢ {1}) ((e '' R) ×ˢ {1})) :
    e '' Aᶜ = closure U := by
  have hK : Qe (e '' Aᶜ) :=
    hcompact.image_of_continuousOn (e.continuousOn.mono hsource)
  have hKt : e '' Aᶜ ⊆ e.target := image_subset_iff.mpr fun _ hx =>
    e.map_source (hsource hx)
  have hKf : frontier (e '' Aᶜ) ⊆ e '' R := by
    have hh := e.gRr
      (D := Aᶜ) (by rwa [hcompact.isClosed.closure_eq])
    rw [inter_eq_right.mpr (hK.isClosed.frontier_subset.trans hKt)] at hh
    rw [← hh, frontier_compl]
    exact image_mono hAf
  have hKU : e '' Aᶜ ⊆ closure U := qZ2
    hUf hUE hK.isClosed hKf (hKt.trans htarget.subset)
  obtain ⟨hW, _, _, hWf⟩ := e.symm.fqD hU hUc hUC
  have hRW : frontier (e.symm '' U) = R := by
    rw [hWf, hUf]
    exact e.toPartialEquiv.symm_image_image_of_subset_source (hRA.trans hsource)
  have hWsub : e.symm '' U ⊆ Aᶜ := by
    intro x hx hxA
    have bj6 : A ⊆ e.symm '' U := hAc.isPreconnected.aTT
      hW (by
        rw [hRW]
        exact disjoint_left.mpr fun _ hr ha => hRA hr ha)
      ⟨x, hxA, hx⟩
    obtain ⟨y, hy, hyp⟩ := bj6 hp
    exact hps (hyp ▸ e.map_target (hUC (subset_closure hy)))
  have hUK : U ⊆ e '' Aᶜ := by
    intro y hy
    exact ⟨e.symm y, hWsub ⟨y, hy, rfl⟩, e.right_inv (hUC (subset_closure hy))⟩
  exact Subset.antisymm hKU (closure_minimal hUK hK.isClosed)
end OpenPartialHomeomorph
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
open Poincare.Topology
open scoped Simplicial BigOperators
universe u v
namespace PoincareMT.aY.gQE
theorem aaAU
    {I : Type u} (Y : I → Type u) [∀ i, Qb (Y i)]
    [∀ i, Qt (Y i)]
    {G : Type v} [AddCommGroup G]
    (f : (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))) _⦋1⦌ → G)
    (hf : ∀ s : (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))) _⦋2⦌,
      (∑ j : Fin 3, ((-1 : ℤ) ^ j.val) •
        f ((TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).δ j s)) = 0) :
    ∃ g : (TopCat.toSSet.obj (TopCat.of (Σ i, Y i))) _⦋0⦌ → G,
      ∀ s, f s = g ((TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).δ 0 s) -
        g ((TopCat.toSSet.obj (TopCat.of (Σ i, Y i))).δ 1 s) := by
  classical
  let S := TopCat.toSSet.obj (TopCat.of (Σ i, Y i))
  let Si (i : I) := TopCat.toSSet.obj (TopCat.of (Y i))
  let j (i : I) : Si i ⟶ S := TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk i))
  have hi (i : I) : ∃ g : Si i _⦋0⦌ → G, ∀ s : Si i _⦋1⦌,
      f ((j i).app _ s) = g ((Si i).δ 0 s) - g ((Si i).δ 1 s) := by
    apply qQ8 (TopCat.of (Y i))
    intro s
    have hj (k : Fin 3) : (j i).app _ ((Si i).δ k s) = S.δ k ((j i).app _ s) :=
      congrArg (fun h => h s) ((j i).naturality (SimplexCategory.δ k).op)
    calc
      _ = ∑ k : Fin 3, ((-1 : ℤ) ^ k.val) • f (S.δ k ((j i).app _ s)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun z => ((-1 : ℤ) ^ k.val) • f z) (hj k)
      _ = 0 := hf ((j i).app _ s)
  choose g hg using hi
  let E := ContinuousMap.sigmaCodHomeomorph (anC 0) Y
  let g' (s : S _⦋0⦌) : G :=
    let z := E ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _ s)
    g z.1 (((TopCat.of (Y z.1)).toSSetObjEquiv _).symm z.2)
  have hg' (i : I) (s : Si i _⦋0⦌) : g' ((j i).app _ s) = g i s := by
    have he : ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _ ((j i).app _ s)) =
        E.symm ⟨i, (TopCat.of (Y i)).toSSetObjEquiv _ s⟩ := rfl
    let v (z : Σ i, C(anC 0, Y i)) :=
      g z.1 (((TopCat.of (Y z.1)).toSSetObjEquiv _).symm z.2)
    change v (E _) = _
    rw [he, E.apply_symm_apply]
    exact congrArg (g i) (((TopCat.of (Y i)).toSSetObjEquiv _).symm_apply_apply s)
  refine ⟨g', ?_⟩
  intro s
  obtain ⟨i, t, ht⟩ := ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _ s).exists_lift_sigma
  let si : Si i _⦋1⦌ := ((TopCat.of (Y i)).toSSetObjEquiv _).symm t
  have hs : s = (j i).app _ si := by
    apply ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _).injective
    exact ht
  rw [hs]
  have hj (k : Fin 2) : S.δ k ((j i).app _ si) = (j i).app _ ((Si i).δ k si) :=
    (congrArg (fun h => h si) ((j i).naturality (SimplexCategory.δ k).op)).symm
  rw [hj, hj, hg', hg']
  exact hg i si
theorem aaAQ {I : Type u} (Y : I → Type u)
    [∀ i, Qb (Y i)] [∀ i, Qt (Y i)] :
    IsZero (a3x.homology (Σ i, Y i) 1) := by
  classical
  let S := TopCat.toSSet.obj (TopCat.of (Σ i, Y i))
  let R := a3x.coefficient.{u}
  let C := S.chainComplex R
  let B := LinearMap.range (C.d 2 1).hom
  let Q := ModuleCat.of (ZMod 2) ((C.X 1) ⧸ B)
  let q : C.X 1 ⟶ Q := ModuleCat.ofHom B.mkQ
  have hq : C.d 2 1 ≫ q = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (Submodule.Quotient.mk_eq_zero B).mpr ⟨x, rfl⟩
  let f (s : S _⦋1⦌) : Q := q (S.ιChainComplex (R := R) s (ULift.up 1))
  have hf (s : S _⦋2⦌) :
      (∑ k : Fin 3, ((-1 : ℤ) ^ k.val) • f (S.δ k s)) = 0 := by
    let ev : (R ⟶ C.X 1) →+ Q :=
      { toFun := fun p => q (p (ULift.up 1))
        map_zero' := q.hom.map_zero
        map_add' := fun p r => q.hom.map_add _ _ }
    have h := congrArg ev (SSet.ιChainComplex_d S R s)
    have hz : ev (S.ιChainComplex s ≫ C.d 2 1) = 0 :=
      congrArg (fun p : C.X 2 ⟶ Q => p (S.ιChainComplex (R := R) s (ULift.up 1))) hq
    rw [hz, map_sum] at h
    have hh := h.symm
    simp only [map_zsmul] at hh
    exact hh
  obtain ⟨g, hg⟩ := aaAU Y f hf
  let value (x : Q) : R ⟶ Q := ModuleCat.ofHom
    ((ULift.moduleEquiv : ULift.{u} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toLinearMap.smulRight x)
  let psi : C.X 0 ⟶ Q := Sigma.desc (fun s : S _⦋0⦌ => value (g s))
  have aad (s : S _⦋0⦌) : psi (S.ιChainComplex (R := R) s (ULift.up 1)) = g s := by
    have h : S.ιChainComplex (R := R) s ≫ psi = value (g s) :=
      Sigma.ι_desc _ _
    have he := congrArg (fun p => p (ULift.up 1)) h
    change psi (S.ιChainComplex (R := R) s (ULift.up 1)) = (1 : ZMod 2) • g s at he
    simpa only [one_smul] using he
  have u6 (s : S _⦋1⦌) :
      (C.d 1 0 ≫ psi) (S.ιChainComplex (R := R) s (ULift.up 1)) = f s := by
    let ev : (R ⟶ C.X 0) →+ Q :=
      { toFun := fun p => psi (p (ULift.up 1))
        map_zero' := psi.hom.map_zero
        map_add' := fun p r => psi.hom.map_add _ _ }
    have h := congrArg ev (SSet.ιChainComplex_d S R s)
    rw [map_sum] at h
    change ev (S.ιChainComplex s ≫ C.d 1 0) = f s
    rw [h]
    simp only [map_zsmul]
    change (∑ k : Fin 2, ((-1 : ℤ) ^ k.val) • ev (S.ιChainComplex (S.δ k s))) = f s
    rw [Fin.sum_univ_two]
    norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
    rw [← sub_eq_add_neg]
    change psi (S.ιChainComplex (R := R) (S.δ 0 s) (ULift.up 1)) -
      psi (S.ιChainComplex (R := R) (S.δ 1 s) (ULift.up 1)) = f s
    rw [aad, aad]
    exact (hg s).symm
  have xg : C.d 1 0 ≫ psi = q := by
    apply SSet.chainComplex_hom_ext
    intro s
    apply ConcreteCategory.hom_ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} (ZMod 2)) := by
      apply ULift.ext
      simp
    have he := u6 s
    change ((S.ιChainComplex s ≫ C.d 1 0 ≫ psi).hom) a =
      ((S.ιChainComplex s ≫ q).hom) a
    rw [ha, map_smul, map_smul]
    exact congrArg (a.down • ·) he
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff]
  apply ShortComplex.exact_of_iso (C.isoSc' 2 1 0 (by simp) (by simp)).symm
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  change C.d 1 0 z = 0 at hz
  have hzero : q z = 0 := by
    rw [← xg]
    change psi (C.d 1 0 z) = 0
    rw [hz, map_zero]
  exact (Submodule.Quotient.mk_eq_zero B).mp hzero
end PoincareMT.aY.gQE
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits HomologicalComplex
open scoped Simplicial
universe u
namespace PoincareMT.aY.kdU
variable {I : Type u} (Y : I → Type u) [∀ i, Qb (Y i)]
def qQV : Cofan (fun i => TopCat.toSSet.obj (TopCat.of (Y i))) :=
  Cofan.mk (TopCat.toSSet.obj (TopCat.of (Σ i, Y i)))
    (fun i => TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk i)))
def aazT : IsColimit (qQV Y) := by
  apply evaluationJointlyReflectsColimits
  rintro ⟨⟨n⟩⟩
  refine (Cofan.isColimitMapCoconeEquiv
    ((evaluation _ (Type u)).obj (Opposite.op ⦋n⦌)) _ (qQV Y)).symm ?_
  change IsColimit (Cofan.mk ((TopCat.toSSet.obj (TopCat.of (Σ i, Y i))) _⦋n⦌)
    (fun i => (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.sigmaMk i))).app _))
  apply Classical.choice
  apply (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mpr
  constructor
  · intro x y h
    have hh := congrArg ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _) h
    have hxy : (⟨x.1, (TopCat.of (Y x.1)).toSSetObjEquiv _ x.2⟩ :
        Σ i, C(Poincare.Topology.anC n, Y i)) =
        ⟨y.1, (TopCat.of (Y y.1)).toSSetObjEquiv _ y.2⟩ :=
      ContinuousMap.isEmbedding_sigmaMk_comp.injective hh
    exact (Equiv.sigmaCongrRight (fun i =>
      (TopCat.of (Y i)).toSSetObjEquiv (Opposite.op ⦋n⦌))).injective hxy
  · intro s
    obtain ⟨i, t, ht⟩ := ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _ s).exists_lift_sigma
    refine ⟨⟨i, ((TopCat.of (Y i)).toSSetObjEquiv _).symm t⟩, ?_⟩
    apply ((TopCat.of (Σ i, Y i)).toSSetObjEquiv _).injective
    exact ht.symm
theorem aazU :
    PreservesColimitsOfShape (Discrete I)
      ((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
        a3x.coefficient : SSet.{u} ⥤ _) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape (Discrete I)
    ((evaluation _ (Type u)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj a3x.coefficient)
  infer_instance
def aazV : Cofan (fun i => a3x.chains (Y i)) :=
  Cofan.mk (a3x.chains (Σ i, Y i))
    (fun i => a3x.f6N (ContinuousMap.sigmaMk i))
def aazW : IsColimit (aazV Y) := by
  let := aazU (I := I)
  exact isColimitCofanMkObjOfIsColimit
    ((SSet.chainComplexFunctor (ModuleCat.{u} (ZMod 2))).obj
      a3x.coefficient) _ _ (aazT Y)
variable [Finite I]
def aazX (n : ℕ) : Cofan (fun i => a3x.homology (Y i) n) :=
  Cofan.mk (a3x.homology (Σ i, Y i) n)
    (fun i => a3x.a9A (ContinuousMap.sigmaMk i) n)
def aazY (n : ℕ) : IsColimit (aazX Y n) :=
  isColimitCofanMkObjOfIsColimit (homologyFunctor (ModuleCat.{u} (ZMod 2)) (.down ℕ) n)
    _ _ (aazW Y)
def aazZ (n : ℕ) :
    (∐ fun i => a3x.homology (Y i) n) ≅
      a3x.homology (Σ i, Y i) n :=
  (coproductIsCoproduct _).coconePointUniqueUpToIso (aazY Y n)
end PoincareMT.aY.kdU
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Q3" => sphere (0 : V3) 1
theorem oG.mEr
    {X α : Type*} [Qb X] [T2Space X]
    {e : α → Qc X V3} {S : Set X}
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (e i).source)
    {p : V3 → X} (hp : IsLocalHomeomorph p)
    (l : C(Q3, V3)) (hli : Function.Injective l)
    (hl : ∀ x, p (l x) = (s.parametrization x : X)) :
    Nonempty (bh0 (range l)) := by
  let : CompactSpace Q3 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let b : Q3 ≃ₜ range l := (l.continuous.isClosedEmbedding hli).isEmbedding.toHomeomorph
  have hcompact : Qe (range l) := isCompact_range l.continuous
  have hpS : ∀ z ∈ range l, p z ∈ S := by
    rintro z ⟨x, rfl⟩
    rw [hl]
    exact (s.parametrization x).property
  have bMK : InjOn p (range l) := by
    rintro z ⟨x, rfl⟩ w ⟨y, rfl⟩ heq
    rw [hl, hl] at heq
    exact congrArg l (s.parametrization.injective (Subtype.ext heq))
  refine ⟨⟨b, ?_⟩⟩
  intro z hz
  obtain ⟨B, hzB, hBp⟩ := hp z
  have aUp : (B : V3 → X) = p := hBp.symm
  let T := p '' (range l \ B.source)
  have hT : IsClosed T :=
    ((hcompact.diff B.open_source).image hp.continuous).isClosed
  have hpzT : p z ∉ T := by
    rintro ⟨w, hw, heq⟩
    have hwz := bMK hw.1 hz heq
    exact hw.2 (hwz.symm ▸ hzB)
  obtain ⟨C, hpzC, _, _, adH⟩ := s.gQH lV hcover (hpS z hz)
  let D := (B.restr (p ⁻¹' Tᶜ)).trans C
  have hsource : D.source = B.source ∩ p ⁻¹' Tᶜ ∩ B ⁻¹' C.source := by
    change B.source ∩ interior (p ⁻¹' Tᶜ) ∩ B ⁻¹' C.source = _
    rw [(hT.isOpen_compl.preimage hp.continuous).interior_eq]
  refine ⟨D, ?_, ?_⟩
  · rw [hsource]
    exact ⟨⟨hzB, hpzT⟩, aUp.symm ▸ hpzC⟩
  · intro y hy
    rw [hsource] at hy
    have hmem : y ∈ range l ↔ p y ∈ S := by
      refine ⟨hpS y, ?_⟩
      intro hyp
      obtain ⟨x, hx⟩ := s.parametrization.surjective ⟨p y, hyp⟩
      have hpx : p (l x) = p y := (hl x).trans (congrArg Subtype.val hx)
      have hlxB : l x ∈ B.source := by
        by_contra hn
        exact hy.1.2 ⟨l x, ⟨mem_range_self x, hn⟩, hpx⟩
      have heq : l x = y := B.injOn hlxB hy.1.1 (by simpa only [aUp] using hpx)
      exact ⟨x, heq⟩
    change y ∈ range l ↔ C (B y) 0 = 0
    exact hmem.trans (by simpa only [aUp] using adH (B y) hy.2)
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
theorem aaMV
    {ι : Type*} [Finite ι] (n : ι → ℕ) (P : ∀ i, Polygon P2 (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    (U : Set P2) (hex : ∃ i, closure (P i).inside ⊆ U) :
    ∃ i, c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ⊆ U ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) ∧
      ∀ j, i ≠ j → Disjoint (closure (P i).inside) ((P j).boundary ℝ) := by
  classical
  let I := {i : ι // closure (P i).inside ⊆ U}
  let : Nonempty I := ⟨⟨hex.choose, hex.choose_spec⟩⟩
  obtain ⟨i, hmin⟩ := Polygon.qU7
    (fun i : I => n i) (fun i : I => P i) (fun i => hP i) (fun i => hi i)
    (fun i j hij => hdis (fun h => hij (Subtype.ext h)))
  have kO (j : ι) (hij : i.val ≠ j) :
      Disjoint (closure (P i).inside) ((P j).boundary ℝ) := by
    rcases (P i).iPa (P j)
      (hP i) (hi i) (hP j) (hi j) (hdis hij) with lU | abY
    · have hsub := (P i).ef8 (P j)
        (hP i) (hi i) (hP j) (hi j) lU
      let k : I := ⟨j, hsub.trans (subset_closure.trans i.property)⟩
      exact hmin k (fun h => hij (congrArg Subtype.val h))
    · apply disjoint_left.mpr
      intro x hx hxj
      rw [(P i).dgE (hP i) (hi i)] at hx
      exact hx (abY hxj)
  have heq : closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) =
      (P i).boundary ℝ := by
    apply Subset.antisymm
    · rintro x ⟨hx, df3⟩
      obtain ⟨j,hxj⟩ := mem_iUnion.mp df3
      by_cases hij : i.val = j
      · exact hij.symm ▸ hxj
      · exact (disjoint_left.mp (kO j hij) hx hxj).elim
    · intro x hx
      exact ⟨((P i).aK1 (hP i) (hi i)).1 hx,
        mem_iUnion.mpr ⟨i, hx⟩⟩
  refine ⟨i, (P i).aK1 (hP i) (hi i), i.property,
    heq, ?_, kO⟩
  apply disjoint_left.mpr
  intro x hx df3
  exact hx.1 (heq.subset ⟨subset_closure hx, df3⟩)
theorem aaMW
    {ι : Type*} [Finite ι] (n : ι → ℕ) (P : ∀ i, Polygon P2 (n i + 3))
    (hP : ∀ i, (P i).vH) (hi : ∀ i, Function.Injective (P i))
    (hdis : Pairwise fun i j => Disjoint ((P i).boundary ℝ) ((P j).boundary ℝ))
    {L d : ℝ} (oT : 2 * d < L)
    (fq : ∀ i x, x ∈ (P i).boundary ℝ → -d < depth L x ∧ depth L x < d) :
    (∃ i, c8 P2 (closure (P i).inside) ((P i).boundary ℝ) ∧
      closure (P i).inside ⊆ {x | -d < depth L x ∧ depth L x < d} ∧
      closure (P i).inside ∩ (⋃ j, (P j).boundary ℝ) = (P i).boundary ℝ ∧
      Disjoint (P i).inside (⋃ j, (P j).boundary ℝ) ∧
      ∀ j, i ≠ j → Disjoint (closure (P i).inside) ((P j).boundary ℝ)) ∨
    ((∀ i, dO.aeD L d ⊆ (P i).inside) ∧
      ∀ i j, i ≠ j → closure (P i).inside ⊆ (P j).inside ∨
        closure (P j).inside ⊆ (P i).inside) := by
  classical
  by_cases hex : ∃ i, closure (P i).inside ⊆ {x | -d < depth L x ∧ depth L x < d}
  · exact Or.inl (aaMV n P hP hi hdis _ hex)
  · have beB (i : ι) : dO.aeD L d ⊆ (P i).inside := by
      exact (dO.Annuli.dX3 (P i) (hP i) (hi i)
        (fq i)).2.2.resolve_right (fun h => hex ⟨i,h⟩)
    exact Or.inr ⟨beB, fun i j hij =>
      dO.Annuli.qSP (P i) (P j)
        (hP i) (hi i) (hP j) (hi j) (hdis hij) oT (beB i) (beB j)⟩
end PoincareMT.aY
end
section
open Set Filter Geometry
open scoped Topology
namespace PoincareMT.aY
theorem aaPy
    {X Y : Type*} [Qb X] [Qb Y]
    {s : Set X} {t : Set Y} (hs : IsPreconnected s) (ht : IsPreconnected t)
    (p : X × Y) {a : X} {b : Y}
    (ha : a ∈ s) (hap : a ≠ p.1) (hb : b ∈ t) (hbp : b ≠ p.2) :
    IsConnected ((s ×ˢ t) \ {p}) := by
  refine ⟨⟨(a, b), ⟨ha, hb⟩, fun h => hap (congrArg Prod.fst h)⟩,
    isPreconnected_of_forall (a, b) ?_⟩
  intro z hz
  by_cases hzp : z.1 = p.1
  · have hzq : z.2 ≠ p.2 := by
      intro h
      exact hz.2 (Prod.ext hzp h)
    refine ⟨(s ×ˢ {z.2}) ∪ ({a} ×ˢ t), ?_, Or.inr ⟨rfl, hb⟩,
      Or.inl ⟨hz.1.1, rfl⟩, ?_⟩
    · rintro w (hw | hw)
      · refine ⟨⟨hw.1, mem_singleton_iff.mp hw.2 ▸ hz.1.2⟩, ?_⟩
        intro h
        exact hzq ((mem_singleton_iff.mp hw.2).symm.trans (congrArg Prod.snd h))
      · refine ⟨⟨mem_singleton_iff.mp hw.1 ▸ ha, hw.2⟩, ?_⟩
        intro h
        exact hap ((mem_singleton_iff.mp hw.1).symm.trans (congrArg Prod.fst h))
    · exact (hs.prod isPreconnected_singleton).union (a, z.2) ⟨ha, rfl⟩
        ⟨rfl, hz.1.2⟩ (isPreconnected_singleton.prod ht)
  · refine ⟨({z.1} ×ˢ t) ∪ (s ×ˢ {b}), ?_, Or.inr ⟨ha, rfl⟩,
      Or.inl ⟨rfl, hz.1.2⟩, ?_⟩
    · rintro w (hw | hw)
      · refine ⟨⟨mem_singleton_iff.mp hw.1 ▸ hz.1.1, hw.2⟩, ?_⟩
        intro h
        exact hzp ((mem_singleton_iff.mp hw.1).symm.trans (congrArg Prod.fst h))
      · refine ⟨⟨hw.1, mem_singleton_iff.mp hw.2 ▸ hb⟩, ?_⟩
        intro h
        exact hbp ((mem_singleton_iff.mp hw.2).symm.trans (congrArg Prod.snd h))
    · exact (isPreconnected_singleton.prod ht).union (z.1, b) ⟨rfl, hb⟩
        ⟨hz.1.1, rfl⟩ (hs.prod isPreconnected_singleton)
theorem aaPz
    {X Y : Type*} [Qb X] [Qb Y]
    [Qs X] [Qs Y]
    [PerfectSpace X] [PerfectSpace Y]
    (p : X × Y) {W : Set (X × Y)} (hW : W ∈ 𝓝 p) :
    ∃ U : Set (X × Y), IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsConnected (U \ {p}) := by
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨s', hs's, kfK, kew, hs'⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance p.1 s hs
  obtain ⟨t', ht't, gSR, eB2, ht'⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance p.2 t ht
  have hsa : s' ∈ 𝓝[≠] p.1 := mem_nhdsWithin_of_mem_nhds (kfK.mem_nhds kew)
  have htb : t' ∈ 𝓝[≠] p.2 := mem_nhdsWithin_of_mem_nhds (gSR.mem_nhds eB2)
  obtain ⟨a, ha, hap⟩ := Filter.Eventually.exists (Filter.Eventually.and hsa
    (self_mem_nhdsWithin : {p.1}ᶜ ∈ 𝓝[≠] p.1))
  obtain ⟨b, hb, hbp⟩ := Filter.Eventually.exists (Filter.Eventually.and htb
    (self_mem_nhdsWithin : {p.2}ᶜ ∈ 𝓝[≠] p.2))
  exact ⟨s' ×ˢ t', kfK.prod gSR, ⟨kew, eB2⟩,
    (prod_mono hs's ht't).trans hst,
    aaPy hs'.isPreconnected ht'.isPreconnected p ha hap hb hbp⟩
end PoincareMT.aY
namespace Geometry.SimplicialComplex
open Classical in
theorem qV6
    {E X Y : Type*} [Qd E] [Qf ℝ E]
    [FiniteDimensional ℝ E] [Qb X] [Qb Y]
    [Qs X] [Qs Y]
    [PerfectSpace X] [PerfectSpace Y]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (H : (X × Y) ≃ₜ K.space)
    {p : E} (hp : p ∈ K.vertices) : IsConnected (K.link p).space := by
  classical
  have hpK := K.vertices_subset_space hp
  let z := H.symm ⟨p, hpK⟩
  have hHz : H z = ⟨p, hpK⟩ := H.apply_symm_apply _
  have ab8 : (Subtype.val : K.space → E) ⁻¹' (K.ags {p}).space ∈
      𝓝 (⟨p, hpK⟩ : K.space) := by
    apply K.dto hK hp
    simp
  have hW : H ⁻¹' ((Subtype.val : K.space → E) ⁻¹' (K.ags {p}).space) ∈
      𝓝 z := H.continuous.continuousAt.preimage_mem_nhds (hHz.symm ▸ ab8)
  obtain ⟨U, hU, hzU, hUW, bHC⟩ :=
    PoincareMT.aY.aaPz z hW
  let B := (fun x => (H x : E)) '' (U \ {z})
  have hB : IsConnected B := bHC.image (fun x => (H x : E))
    (continuous_subtype_val.comp H.continuous).continuousOn
  have egr : B ⊆ (K.ags {p}).space \ {p} := by
    rintro x ⟨y, hy, rfl⟩
    refine ⟨hUW hy.1, ?_⟩
    intro h
    have hHy : H y = H z := Subtype.ext (by
      rw [hHz]
      exact h)
    exact hy.2 (H.injective hHy)
  have iJ : insert p B ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val (⟨p, hpK⟩ : K.space)]
    have b7a : H '' U ∈ 𝓝 (⟨p, hpK⟩ : K.space) :=
      (H.isOpenMap _ hU).mem_nhds ⟨z, hzU, hHz⟩
    apply mem_of_superset b7a
    rintro x ⟨y, hy, rfl⟩
    by_cases hyz : y = z
    · left
      rw [hyz, hHz]
    · exact Or.inr ⟨y, ⟨hy, hyz⟩, rfl⟩
  exact K.mGY hK hB egr iJ
end Geometry.SimplicialComplex
namespace PoincareMT.aY
open Metric
open Classical in
theorem aaNj
    {ι κ E : Type*} [Fintype ι] [Fintype κ] [Unique κ]
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hi : Fintype.card ι = 2)
    (P : (sphere (0 : ι → ℝ) 1 ×ˢ closedBall (0 : κ → ℝ) (3 / 2)) ≃ₜ K.space) :
    ∀ p ∈ K.vertices, IsConnected (K.link p).space := by
  classical
  have : Qs Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).isCoinducing.locallyConnectedSpace
  have : Nontrivial Circle := ⟨1, -1, by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this⟩
  have : Qo (Icc (0 : ℝ) 1) := (convex_Icc _ _).locallyPathConnectedSpace
  have : Qp (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
  have : Nontrivial (Icc (0 : ℝ) 1) :=
    ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  obtain ⟨g⟩ := iPs hi
  let H : (Circle × Icc (0 : ℝ) 1) ≃ₜ K.space :=
    (g.symm.prodCongr (Homeomorph.refl _)).trans (gSL P)
  exact fun _ hp => K.qV6 hK H hp
theorem aaPA
    {κ : Type*} [Fintype κ] (hk : Fintype.card κ = 2)
    {r : ℝ} (hr : 0 < r) :
    Nonempty (closedBall (0 : κ → ℝ) r ≃ₜ (Icc (-r) r × Icc (-r) r)) := by
  classical
  let tau : κ ≃ Fin 2 := Fintype.equivFinOfCardEq hk
  let E : (κ → ℝ) ≃ᵢ (Fin 2 → ℝ) := IsometryEquiv.piCongrLeft' tau
  have hnorm (x : κ → ℝ) : ‖E x‖ = ‖x‖ := by
    simpa only [show E 0 = 0 from rfl, dist_zero_right] using E.isometry.dist_eq x 0
  let A : closedBall (0 : κ → ℝ) r ≃ₜ closedBall (0 : Fin 2 → ℝ) r :=
    E.toHomeomorph.subtype (fun x => by
      change x ∈ closedBall 0 r ↔ E x ∈ closedBall 0 r
      simp only [mem_closedBall_zero_iff, hnorm])
  let B := Homeomorph.piFinTwo (fun _ : Fin 2 => ℝ)
  have hB (x : Fin 2 → ℝ) : x ∈ closedBall 0 r ↔ B x ∈ Icc (-r) r ×ˢ Icc (-r) r := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
    change (∀ i, ‖x i‖ ≤ r) ↔ x 0 ∈ Icc (-r) r ∧ x 1 ∈ Icc (-r) r
    constructor
    · intro h
      exact ⟨abs_le.mp (h 0), abs_le.mp (h 1)⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact abs_le.mpr h0
      · exact abs_le.mpr h1
  exact ⟨(A.trans (B.subtype hB)).trans (Homeomorph.Set.prod _ _)⟩
open Classical in
theorem aaOx
    {κ E : Type*} [Fintype κ]
    [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hk : Fintype.card κ = 2) {r : ℝ} (hr : 0 < r)
    (P : closedBall (0 : κ → ℝ) r ≃ₜ K.space) :
    ∀ p ∈ K.vertices, IsConnected (K.link p).space := by
  classical
  have hrr : -r < r := by linarith
  have : Qo (Icc (-r) r) := (convex_Icc _ _).locallyPathConnectedSpace
  have : Qp (Icc (-r) r) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc hrr.le)
  have : Nontrivial (Icc (-r) r) :=
    ⟨⟨-r, le_rfl, hrr.le⟩, ⟨r, hrr.le, le_rfl⟩,
      fun h => hrr.ne (congrArg Subtype.val h)⟩
  obtain ⟨g⟩ := aaPA hk hr
  exact fun _ hp => K.qV6 hK (g.symm.trans P) hp
end PoincareMT.aY
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qd E] [Qf ℝ E]
  {K L : SimplicialComplex ℝ E}
  [Fintype K.faces] [Fintype L.faces] {T : cwo K L}
  {P : cLH T}
local notation "I" => Icc (0 : ℝ) 1
theorem ege.agrees (F : ege P)
    (p q : L.vertices) (x : E × ℝ)
    (hx : x ∈ (L.m6 {(p : E)}).space ×ˢ I)
    (hy : x ∈ (L.m6 {(q : E)}).space ×ˢ I) :
    (F.chart p ⟨x, hx⟩ : E) = F.chart q ⟨x, hy⟩ := by
  classical
  by_cases hpq : p = q
  · subst q
    rfl
  have hpq' : (p : E) ≠ (q : E) := fun h => hpq (Subtype.ext h)
  let s : Finset E := {(p : E), (q : E)}
  have nZ : (L.m6 {(p : E)}).space ∩
      (L.m6 {(q : E)}).space = (L.m6 s).space := by
    rw [L.bYL]
    simp only [Finset.singleton_union, s]
  have hxS : x.1 ∈ (L.m6 s).space := nZ.subset ⟨hx.1, hy.1⟩
  have hs : s ∈ L.faces := by
    by_contra hn
    rw [L.bh1
      ⟨p, Finset.mem_insert_self _ _⟩ hn] at hxS
    exact hxS
  have hc : s.card = 2 := by simp only [s, Finset.card_pair hpq']
  have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
  have hqs : (q : E) ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (F.dYB p s hs hc hps x ⟨hxS, hx.2⟩).trans
    (F.dYB q s hs hc hqs x ⟨hxS, hx.2⟩).symm
theorem ege.aaXe (F : ege P)
    (kL : ∀ u ∈ K.faces, (∀ p ∈ u, p ∈ L.vertices) → u ∈ L.faces)
    (p q : L.vertices)
    (x : ((L.m6 {(p : E)}).space ×ˢ I : Set (E × ℝ))) :
    (x : E × ℝ) ∈ (L.m6 {(q : E)}).space ×ˢ I ↔
      (F.chart p x : E) ∈ (K.m6 {(q : E)}).space := by
  classical
  by_cases hpq : p = q
  · subst q
    exact iff_of_true x.property (F.chart p x).property
  have hpq' : (p : E) ≠ (q : E) := fun h => hpq (Subtype.ext h)
  let s : Finset E := {(p : E), (q : E)}
  have hc : s.card = 2 := by simp only [s, Finset.card_pair hpq']
  have hps : (p : E) ∈ s := Finset.mem_insert_self _ _
  have hqs : (q : E) ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have nZ : (K.m6 {(p : E)}).space ∩
      (K.m6 {(q : E)}).space = (K.m6 s).space := by
    rw [K.bYL]
    simp only [Finset.singleton_union, s]
  constructor
  · intro hxq
    rw [F.agrees p q x x.property hxq]
    exact (F.chart q ⟨x, hxq⟩).property
  · intro hyq
    have hyS : (F.chart p x : E) ∈ (K.m6 s).space :=
      nZ.subset ⟨(F.chart p x).property, hyq⟩
    have hsK : s ∈ K.faces := by
      by_contra hn
      rw [K.bh1 ⟨p, hps⟩ hn] at hyS
      exact hyS
    have hsL : s ∈ L.faces := kL s hsK (by
      intro r hr
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact p.property
      · exact q.property)
    obtain ⟨y, hy, a0u⟩ := (P.image_eq s hsL hc).symm.subset hyS
    have hyp : y.1 ∈ (L.m6 {(p : E)}).space :=
      zV (L.a04
        (Finset.singleton_subset_iff.mpr hps)) hy.1
    have he : F.chart p ⟨y, ⟨hyp, hy.2⟩⟩ = F.chart p x :=
      Subtype.ext ((F.dYB p s hsL hc hps y hy).trans a0u)
    have hyx : y = (x : E × ℝ) := congrArg Subtype.val ((F.chart p).injective he)
    exact hyx ▸ ⟨zV (L.a04
      (Finset.singleton_subset_iff.mpr hqs)) hy.1, hy.2⟩
end Geometry.SimplicialComplex
end
section
set_option maxHeartbeats 800000
open Set Metric Geometry SignType
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
private noncomputable def iMX : V3 ≃ᴬ[ℝ] C3 :=
  let L : V3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x 1, x 2), x 0)
      invFun := fun z => ![z.2, z.1.1, z.1.2]
      left_inv := by intro x; funext i; fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  L.toContinuousLinearEquiv.toContinuousAffineEquiv
variable {X ι : Type*} [Qb X] [T2Space X]
  {e : ι → Qc X V3} {S : Set X}
omit [T2Space X] in
theorem oG.dHU (s : oG e S) :
    Qt S ∧ Qo S := by
  let c : V3 ≃L[ℝ] Qa ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let H := s.parametrization.symm.trans
    (PoincareMT.Proofs.M02.Topology.b8J c)
  let : Qt (sphere (0 : Qa ℝ (Fin 3)) 1) :=
    PoincareMT.Proofs.M02.c2N (by simp)
  let : Qo (sphere (0 : Qa ℝ (Fin 3)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (H := Qa ℝ (Fin 2))
      (M := sphere (0 : Qa ℝ (Fin 3)) 1)
  exact ⟨H.toHomotopyEquiv.simplyConnectedSpace,
    H.isOpenEmbedding.locallyPathConnectedSpace⟩
theorem oG.aarx
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (e i).source) :
    ∃ A : amA.bBp (ℝ × ℝ) S S,
      A.indexAt = id ∧
      (∀ x : S, A.chart x x = 0) ∧
      ∀ i x, k7 ((e i).symm.trans (A.chart x))
        ((e i).symm.trans (A.chart x)).source := by
  classical
  choose B hxB hBx hB hBS using fun x : S =>
    s.gQH lV hcover x.property
  let A : amA.bBp (ℝ × ℝ) S S :=
    { chart := fun x => (B x).transHomeomorph iMX.toHomeomorph
      pair := fun x y hy => hBS x y hy
      indexAt := id
      mem_source_at := hxB }
  refine ⟨A, rfl, ?_, ?_⟩
  · intro x
    change iMX (B x x) = 0
    rw [hBx]
    rfl
  · intro i x
    have h := (adV
      iMX.toContinuousAffineMap isOpen_univ).comp (hB x i).1
    exact h.mono ((e i).symm.trans (A.chart x)).open_source
      (fun z hz => ⟨hz, mem_univ _⟩)
omit [T2Space X] in
private theorem aary
    (A : amA.bBp (ℝ × ℝ) S S)
    (a : S → S → SignTypeˣ)
    (ha : ∀ i, Qw (a i) (A.baseSet i)) (x : S) :
    ∃ O : Set X, IsOpen O ∧ (x : X) ∈ O ∧
      O ⊆ (A.chart (A.indexAt x)).source ∧
      ∀ b : S, (b : X) ∈ O → a (A.indexAt x) b = a (A.indexAt x) x := by
  let i := A.indexAt x
  let V := A.baseSet i ∩ a i ⁻¹' {a i x}
  have hV : IsOpen V := (ha i).isOpen_inter_preimage
    (A.isOpen_baseSet i) (isOpen_discrete _)
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.mp hV
  have xQ : (x : X) ∈ O := by
    change x ∈ (Subtype.val : S → X) ⁻¹' O
    rw [hOV]
    exact ⟨A.mem_source_at x, rfl⟩
  refine ⟨O ∩ (A.chart i).source, hO.inter (A.chart i).open_source,
    ⟨xQ, A.mem_source_at x⟩, inter_subset_right, ?_⟩
  intro b hb
  have hbV : b ∈ V := by rw [← hOV]; exact hb.1
  exact hbV.2
omit [T2Space X] in
private theorem aarz
    (A : amA.bBp (ℝ × ℝ) S S)
    (hA : ∀ i x, k7 ((e i).symm.trans (A.chart x))
      ((e i).symm.trans (A.chart x)).source)
    (a : S → S → SignTypeˣ)
    (ha : ∀ i, Qw (a i) (A.baseSet i))
    (lV : ∀ i j x, x ∈ A.baseSet i ∩ A.baseSet j →
      a j x = A.dtc i j x * a i x) :
    ∃ E : S → Qc X C3,
      (∀ x : S, (x : X) ∈ (E x).source) ∧
      (∀ i y, y ∈ (E i).source → (y ∈ S ↔ (E i y).2 = 0)) ∧
      (∀ i x, k7 ((e i).symm.trans (E x))
        ((e i).symm.trans (E x)).source) ∧
      ∀ i j (x : S), (x : X) ∈ (E i).source ∩ (E j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          V ⊆ (E i).source ∩ (E j).source ∧
          EqOn (fun y => sign (E i y).2) (fun y => sign (E j y).2) V := by
  classical
  let I := A.indexAt
  let u : S → SignTypeˣ := fun x => a (I x) x
  choose O hO xQ hOA hconst using aary A a ha
  let E : S → Qc X C3 := fun x =>
    amA.qN6 ((A.chart (I x)).restr (O x)) (u x)
  have hsource (i : S) : (E i).source = O i := by
    change ((A.chart (I i)).restr (O i)).source = O i
    rw [OpenPartialHomeomorph.restr_source' _ _ (hO i)]
    exact inter_eq_right.mpr (hOA i)
  have hnormal (i : S) (y : X) :
      (E i y).2 = amA.dHV (u i) * (A.chart (I i) y).2 := rfl
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hsource]
    exact xQ x
  · intro i y hy
    rw [hsource] at hy
    rw [hnormal, mul_eq_zero, or_iff_right (amA.kcH (u i))]
    exact A.pair (I i) y (hOA i hy)
  · intro j x
    let C := (e j).symm.trans ((A.chart (I x)).restr (O x))
    have hC : k7 C C.source :=
      (hA j (I x)).mono C.open_source (fun z hz => ⟨hz.1, hz.2.1⟩)
    let R : C3 →ᴬ[ℝ] C3 :=
      ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).prodMap
        (amA.dHV (u x) • ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
    have hR := (adV R isOpen_univ).comp hC
    exact hR.mono ((e j).symm.trans (E x)).open_source
      (fun z hz => ⟨hz, mem_univ _⟩)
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
    refine ⟨V ∩ ((E i).source ∩ (E j).source),
      ((A.chart (I i)).isOpen_inter_preimage hT).inter
        ((E i).open_source.inter (E j).open_source),
      ⟨⟨hxA.1, mEy⟩, hx⟩, inter_subset_right, ?_⟩
    intro y hy
    have f58 := hsign (A.chart (I i) y) hy.1.2
    change sign (A.chart (I j) ((A.chart (I i)).symm (A.chart (I i) y))).2 =
      A.b3c (I i) (I j) x * sign (A.chart (I i) y).2 at f58
    rw [(A.chart (I i)).left_inv hy.1.1] at f58
    change sign (E i y).2 = sign (E j y).2
    rw [hnormal, hnormal, amA.gQ9,
      amA.gQ9, f58, huc]
    have hsq : A.b3c (I i) (I j) x * A.b3c (I i) (I j) x = 1 :=
      mul_inv_cancel₀ (A.mEz (I i) (I j) x)
    calc
      _ = (A.b3c (I i) (I j) x * A.b3c (I i) (I j) x) *
          ((u i : SignType) * sign (A.chart (I i) y).2) := by rw [hsq, one_mul]
      _ = _ := by ac_rfl
theorem oG.aarv
    (s : oG e S)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (hcover : ∀ x ∈ S, ∃ i, x ∈ (e i).source) :
    ∃ B : S → Qc X V3,
      (∀ x : S, (x : X) ∈ (B x).source) ∧
      (∀ i y, y ∈ (B i).source → (y ∈ S ↔ (B i y) 0 = 0)) ∧
      (∀ i x, (e i).symm.trans (B x) ∈ jz V3) ∧
      ∀ i j (x : S), (x : X) ∈ (B i).source ∩ (B j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          V ⊆ (B i).source ∩ (B j).source ∧
          EqOn (fun y => sign ((B i y) 0)) (fun y => sign ((B j y) 0)) V := by
  let : Qt S := s.dHU.1
  let : Qo S := s.dHU.2
  obtain ⟨x0, hx0⟩ :=
    (show (sphere (0 : V3) 1).Nonempty from NormedSpace.sphere_nonempty.mpr zero_le_one)
  let : Nonempty S := ⟨s.parametrization ⟨x0, hx0⟩⟩
  obtain ⟨A, _, _, hA⟩ := s.aarx lV hcover
  obtain ⟨a, ha, hac⟩ := A.kcI
  obtain ⟨E, hxE, hES, hE, hagree⟩ := aarz A hA a ha hac
  let B := fun x => (E x).transHomeomorph iMX.symm.toHomeomorph
  refine ⟨B, hxE, hES, ?_, hagree⟩
  intro i x
  apply (amL _).mpr
  have h := (adV
    iMX.symm.toContinuousAffineMap isOpen_univ).comp (hE i x)
  exact h.mono ((e i).symm.trans (B x)).open_source
    (fun z hz => ⟨hz, mem_univ _⟩)
end PoincareMT.aY
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
theorem m9H
    {X ι : Type*} [Qb X]
    {e : ι → Qc X V3}
    (K : SimplicialComplex ℝ V2) (hK : K.faces.Finite)
    {f : V2 → X} (hf : e5 e f K.space)
    (hemb : Topology.IsEmbedding (fun z : K.space => f z))
    (G : Qc X V3)
    (lV : ∀ i, (e i).symm.trans G ∈ jz V3)
    (z : K.space) (hzint : (z : V2) ∈ interior K.space)
    (hzG : f z ∈ G.source) {U : Set X} (hU : IsOpen U) (f9W : f z ∈ U) :
    ∃ H : Qc X C3,
      f z ∈ H.source ∧ H.source ⊆ U ∩ G.source ∧
      H.target = interior (alF.box 1) ∧ H (f z) = 0 ∧
      (∀ x ∈ H.source, x ∈ f '' K.space ↔ (H x).2 = 0) ∧
      ∀ i,
        k7 ((e i).symm.trans H) ((e i).symm.trans H).source ∧
        k7 (H.symm.trans (e i)) (H.symm.trans (e i)).source := by
  obtain ⟨N, W, hN, hNK, hW, hzW, hWN, hNG, aae⟩ :=
    hf.eBY K hK G lV z hzG
  have jpT : (z : V2) ∈ interior N.space := by
    obtain ⟨A, hA, hAW⟩ := isOpen_induced_iff.mp hW
    have hzA : (z : V2) ∈ A := by
      change z ∈ (Subtype.val : K.space → V2) ⁻¹' A
      rwa [hAW]
    have hAN : A ∩ interior K.space ⊆ N.space := by
      intro x hx
      have hxW : (⟨x, interior_subset hx.2⟩ : K.space) ∈ W := by
        rw [← hAW]
        exact hx.1
      exact hWN ⟨⟨x, interior_subset hx.2⟩, hxW, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.mem_of_superset ((hA.inter isOpen_interior).mem_nhds ⟨hzA, hzint⟩) hAN)
  have hinj : InjOn (G ∘ f) N.space := by
    intro x hx y hy hxy
    have hfxy : f x = f y := G.injOn (hNG hx) (hNG hy) hxy
    have hxy' : (⟨x, hNK hx⟩ : K.space) = ⟨y, hNK hy⟩ := hemb.injective hfxy
    exact congrArg Subtype.val hxy'
  obtain ⟨O, hO, hzO, hOt, kL⟩ :=
    hemb.kke G hNK hNG z W hW hzW hWN
  let V := O ∩ G '' (U ∩ G.source)
  let S := G '' (f '' K.space ∩ G.source)
  have hV : IsOpen V := hO.inter
    (G.isOpen_image_of_subset_source (hU.inter G.open_source) inter_subset_right)
  have hzV : G (f z) ∈ V := ⟨hzO, ⟨f z, ⟨f9W, hzG⟩, rfl⟩⟩
  have hVt : V ⊆ G.target := fun x hx => hOt hx.1
  have mWY : S ∩ V = ((G ∘ f) '' N.space) ∩ V := by
    ext x
    exact ⟨fun hx => ⟨(kL.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩,
      fun hx => ⟨(kL.symm.subset ⟨hx.1, hx.2.1⟩).1, hx.2⟩⟩
  obtain ⟨C, hzC, hCV, hCt, hC, hCi, hCz, hCS⟩ :=
    afP.q7D (by simp)
      aae hinj jpT hV hzV mWY
  let H := G.trans C
  have hHt : H.target = C.target := by
    apply inter_eq_left.mpr
    intro x hx
    exact hVt (hCV (C.map_target hx))
  have hHU : H.source ⊆ U ∩ G.source := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hCV hx.2).2
    exact ⟨G.injOn hy.2 hx.1 hyx ▸ hy.1, hx.1⟩
  refine ⟨H, ⟨hzG, hzC⟩, hHU, hHt.trans hCt, hCz, ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ f '' K.space ↔ G x ∈ S := by
      constructor
      · intro hxS
        exact ⟨x, ⟨hxS, hx.1⟩, rfl⟩
      · rintro ⟨y, ⟨hyS, hyG⟩, hyx⟩
        exact G.injOn hyG hx.1 hyx ▸ hyS
    exact hmem.trans (hCS (G x) hx.2)
  · intro i
    have hc := (aTW V3 _).mp (lV i)
    have yI : k7 (((e i).symm.trans G).trans C)
        (((e i).symm.trans G).trans C).source := hC.comp hc.1
    have yQ : k7 (C.symm.trans (G.symm.trans (e i)))
        (C.symm.trans (G.symm.trans (e i))).source := hc.2.comp hCi
    constructor
    · simpa only [H, OpenPartialHomeomorph.trans_assoc] using yI
    · simpa only [H, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.trans_assoc] using yQ
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
local notation "I" => unitInterval
private instance : Fact (0 < 4 * (8 : ℝ)) := ⟨by norm_num⟩
noncomputable def e4N (n : ℤ) : (I × Circle) ≃ₜ (I × Circle) where
  toFun x := (x.1, x.2 + ((32 * (n : ℝ) * (x.1 : ℝ) : ℝ) : Circle))
  invFun x := (x.1, x.2 - ((32 * (n : ℝ) * (x.1 : ℝ) : ℝ) : Circle))
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem roI (n : ℤ) (x : I × Circle)
    (hx : x.1 = 0 ∨ x.1 = 1) : e4N n x = x := by
  have hn : ((32 * (n : ℝ) : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mpr ⟨n, by simp [zsmul_eq_mul]; ring⟩
  apply Prod.ext
  · rfl
  · rcases hx with hx | hx <;> simp [e4N, hx, hn]
theorem abXk (f : C(I × Circle, I × Circle))
    (hzero : ∀ z, f (0, z) = (0, z)) (hone : ∀ z, f (1, z) = (1, z)) :
    ∃ n : ℤ, Nonempty ((f.comp
      ⟨e4N n, (e4N n).continuous⟩).HomotopyRel
        (ContinuousMap.id (I × Circle)) {x | x.1 = 0 ∨ x.1 = 1}) := by
  let error : C(I × Circle, Circle) := ⟨fun x => (f x).2 - x.2, by fun_prop⟩
  let e4L : C(Circle, ℝ) := ContinuousMap.const Circle 0
  have he0 (z : Circle) : error (0, z) = (e4L z : Circle) := by
    change (f (0, z)).2 - z = (0 : Circle)
    rw [hzero]
    simp
  let cov := AddCircle.isCoveringMap_coe (4 * (8 : ℝ))
  let lift := cov.liftHomotopy error e4L he0
  have hlift (x : I × Circle) : (lift x : Circle) = (f x).2 - x.2 :=
    congrFun (cov.liftHomotopy_lifts error e4L he0) x
  have gcV (z : Circle) : lift (0, z) = 0 :=
    cov.liftHomotopy_zero error e4L he0 z
  have iZL (z : Circle) : lift (1, z) = lift (1, 0) := by
    apply cov.const_of_comp (g := fun z : Circle => lift (1, z)) (by fun_prop) _ z 0
    intro z w
    rw [hlift, hlift, hone, hone]
    simp
  have htop : (lift (1, 0) : Circle) = 0 := by rw [hlift, hone]; simp
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (4 * (8 : ℝ))).mp htop
  have hn' (z : Circle) : lift (1, z) = 32 * (n : ℝ) := by
    rw [iZL, ← hn]
    simp [zsmul_eq_mul]
    ring
  let shift : C(I × Circle, I × Circle) :=
    ⟨e4N (-n), (e4N (-n)).continuous⟩
  let g := f.comp shift
  let remaining : C(I × Circle, ℝ) :=
    ⟨fun x => lift (shift x) + 32 * ((-n : ℤ) : ℝ) * (x.1 : ℝ), by fun_prop⟩
  have b0R (x : I × Circle) : (remaining x : Circle) = (g x).2 - x.2 := by
    change ((lift (shift x) + 32 * ((-n : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : Circle) = _
    rw [AddCircle.coe_add, hlift]
    change (f (shift x)).2 -
      (x.2 + ((32 * ((-n : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : Circle)) +
      ((32 * ((-n : ℤ) : ℝ) * (x.1 : ℝ) : ℝ) : Circle) = (f (shift x)).2 - x.2
    abel
  have abXl (x : I × Circle) (hx : x.1 = 0 ∨ x.1 = 1) : remaining x = 0 := by
    change lift (shift x) + 32 * ((-n : ℤ) : ℝ) * (x.1 : ℝ) = 0
    rw [show shift x = x from roI (-n) x hx]
    rcases hx with hx | hx
    · rcases x with ⟨t, z⟩
      dsimp at hx ⊢
      subst t
      simp [gcV]
    · rcases x with ⟨t, z⟩
      dsimp at hx ⊢
      subst t
      rw [hn']
      simp
  have f81 (x : I × Circle) (hx : x.1 = 0 ∨ x.1 = 1) : g x = x := by
    change f (shift x) = x
    rw [show shift x = x from roI (-n) x hx]
    rcases x with ⟨t, z⟩
    rcases hx with hx | hx
    · change t = 0 at hx
      subst t
      exact hzero z
    · change t = 1 at hx
      subst t
      exact hone z
  refine ⟨-n, ⟨{
    toFun := fun z => (Icc.convexComb (g z.2).1 z.2.1 z.1,
      z.2.2 + (((1 - (z.1 : ℝ)) * remaining z.2 : ℝ) : Circle))
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      apply Prod.ext
      · change Icc.convexComb (g x).1 x.1 0 = (g x).1
        simp
      · change x.2 + (((1 - (0 : ℝ)) * remaining x : ℝ) : Circle) = (g x).2
        simp only [sub_zero, one_mul, b0R]
        abel
    map_one_left := by intro x; simp
    prop' := by
      intro t x hx
      change (Icc.convexComb (g x).1 x.1 t,
        x.2 + (((1 - (t : ℝ)) * remaining x : ℝ) : Circle)) = g x
      rw [f81 x hx, abXl x hx]
      simp }⟩⟩
theorem roF (f : C(Ann, I × Circle))
    (apy : ∀ side z, f (ab3 side z) = (if side then 1 else 0, z)) :
    ∃ T : Ann ≃ₜ Ann, T.f8 ∧
      (∀ side z, T (ab3 side z) = ab3 side z) ∧
      Nonempty ((f.comp ⟨T, T.continuous⟩).HomotopyRel
        ⟨axd.symm, axd.symm.continuous⟩
        bpH) := by
  let C : C(I × Circle, Ann) :=
    ⟨axd, axd.continuous⟩
  obtain ⟨n, ⟨H⟩⟩ := abXk (f.comp C)
    (by
      intro z
      change f (axd (0, z)) = (0, z)
      rw [dtM, apy]
      rfl)
    (by
      intro z
      change f (axd (1, z)) = (1, z)
      rw [dJ6, apy]
      rfl)
  obtain ⟨T, hT, hTv, fxG⟩ := iZN n
  have hTC (x : Ann) : T x =
      axd (e4N n (axd.symm x)) := by
    obtain ⟨y, rfl⟩ := axd.surjective x
    rw [axd.symm_apply_apply]
    simp only [cWT]
    change T (bYZ y) =
      bYZ (y.1, y.2 + ((32 * (n : ℝ) * (y.1 : ℝ) : ℝ) : Circle))
    exact hTv y.1 y.2
  refine ⟨T, hT, fxG, ⟨{
    toFun := fun z => H (z.1, axd.symm z.2)
    continuous_toFun := by fun_prop
    map_zero_left := by
      intro x
      rw [H.apply_zero]
      change f (axd (e4N n
        (axd.symm x))) = f (T x)
      rw [hTC]
    map_one_left := by intro x; exact H.apply_one _
    prop' := by
      intro t x hx
      have hr : (axd.symm x).1 = 0 ∨
          (axd.symm x).1 = 1 := by
        apply (roG _).mp
        rwa [axd.apply_symm_apply]
      change H (t, axd.symm x) = f (T x)
      rw [H.eq_fst t hr]
      change f (axd (e4N n
        (axd.symm x))) = f (T x)
      rw [hTC] }⟩⟩
end PoincareMT.aY.dO
end
section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.afx
local notation "V1" => (Fin 1 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "Q2" => sphere (0 : V2) 1
local notation "Circle" => AddCircle (4 * (8 : ℝ))
local notation "Ann" => m9 8 1
theorem acBi
    {E : Type*} [Qd E] [Qf ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (c : Ann ≃ₜ T) (hc : c.f8)
    (B : Bool → Set E) (hB : ∀ b, B b ⊆ T)
    (gamma : ∀ b, Q2 ≃ₜ B b)
    (lW : ∀ (b : Bool) (x : Ann),
      depth 8 (x : ℝ × ℝ) = (if b then 1 else -1) ↔ (c x : E) ∈ B b) :
    ∃ (H : source ≃ₜ T) (q : Bool → Q2 ≃ₜ Q2),
      H.f8 ∧ ∀ (b : Bool) (u : Q2),
        (H ⟨(endpoint b, u), sphere_subset_closedBall (aOb b), u.property⟩ : E) =
          (gamma b (q b u) : E) := by
  obtain ⟨j, A, _, hA, _, hAv, _⟩ := kiV
  obtain ⟨p, hp⟩ := kiT c B hB
    (fun b ↦ j.trans (gamma b)) lW
  let q := fun b ↦ (j.symm.trans (p b).symm).trans j
  refine ⟨A.trans c, q, hA.trans hc, ?_⟩
  intro b u
  have hv := hAv b (j.symm u)
  rw [j.apply_symm_apply] at hv
  change (c (A _) : E) = _
  rw [hv]
  have hcq := hp b ((p b).symm (j.symm u))
  rw [(p b).apply_symm_apply] at hcq
  exact hcq
end PoincareMT.aY.dO.afx
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "TR" => convexHull ℝ (range atV)
local notation "TL" => convexHull ℝ (range aON)
local notation "T" => (TR ∪ TL : Set P2)
local notation "Strip" => aef.source
local notation "Piece" => cXb
structure bVn {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
    (s : bBA SA SM SC pA pL pR pC) (D : Set P2) where
  carrier : Set P2
  chart : D ≃ₜ carrier
  bwT : chart.f8
  ball : c8 P2 carrier (frontier carrier)
  inside : carrier ⊆ interior T
  piece : Piece
  ngo : D ⊆ interior (s.aUK piece)
  acAm : ∀ i, i ≠ piece → Disjoint (s.aUK i) D
  afBx : ∀ x : D, (chart x : P2) =
    s.bRs piece ⟨x, interior_subset (ngo x.property)⟩
  acAn : ∀ i (x : s.aUK i),
    (s.bRs i x : P2) ∈ carrier ↔ (x : P2) ∈ D
  ngq : ∀ i (x : s.aUK i),
    (s.bRs i x : P2) ∈ interior carrier ↔ (x : P2) ∈ interior D
  rCg : ∀ b (x : Strip), (s.d0L b x : P2) ∉ carrier
namespace bBA
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
theorem acAj {D : Set P2} (hD : c8 P2 D (frontier D))
    (k : Piece) (lU : D ⊆ interior (s.aUK k))
    (abZ : ∀ i, i ≠ k → Disjoint (s.aUK i) D)
    (hA : ∀ t, pA t ∈ frontier SA) (hL : ∀ t, pL t ∈ frontier SM)
    (hR : ∀ t, pR t ∈ frontier SM) (hC : ∀ t, pC t ∈ frontier SC) :
    Nonempty (bVn s D) := by
  obtain ⟨P, q, hq, hP, hPT, hqv, hmem, hint, _, himage⟩ :=
    acAo (s.bRs k) (s.ngr k).injective
      (s.rCh k) hD lU
  have hnot (i : Piece) (hik : i ≠ k) (x : s.aUK i) :
      (s.bRs i x : P2) ∉ P := by
    rw [himage]
    rintro ⟨y, _, heq⟩
    exact s.ngs hik x y (Subtype.ext heq.symm)
  refine ⟨⟨P, q, hq, hP, hPT, k, lU, abZ, hqv, ?_, ?_, ?_⟩⟩
  · intro i x
    by_cases hik : i = k
    · subst i
      exact hmem x
    · constructor
      · exact fun hx => (hnot i hik x hx).elim
      · intro hx
        exact (disjoint_left.mp (abZ i hik) x.property hx).elim
  · intro i x
    by_cases hik : i = k
    · subst i
      exact hint x
    · constructor
      · exact fun hx => (hnot i hik x (interior_subset hx)).elim
      · intro hx
        exact (disjoint_left.mp (abZ i hik) x.property (interior_subset hx)).elim
  · intro b x hx
    obtain ⟨y, hy, heq⟩ := himage.subset hx
    have cW := s.acAp hA hL hR hC k b y x (Subtype.ext heq)
    exact cW.2 (lU hy)
end bBA
end PoincareMT.aY.dO
end
section
open Set Geometry aDv
namespace PoincareMT.aY.dO.bBA
local notation "P2" => (ℝ × ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "I01" => Icc (0 : ℝ) 1
local notation "Strip" => aef.source
local notation "Piece" => cXb
open aef
variable {SA SM SC : Set P2} {pA pL pR pC : I01 → P2}
  (s : bBA SA SM SC pA pL pR pC)
theorem rCn {X : Type*} (f : P2 → X) (τ : C3 → X)
    (hA : ∀ t : I01, f (pA t) = τ ((-1, 1), t))
    (hL : ∀ t : I01, f (pL t) = τ ((-1, -1), t))
    (hR : ∀ t : I01, f (pR t) = τ ((1, -1), t))
    (hC : ∀ t : I01, f (pC t) = τ ((1, 1), t))
    (i : Piece) (b : Bool) (x : s.aUK i) (y : Strip)
    (hxy : s.bRs i x = s.d0L b y) :
    f x = τ (alternate (1 / 4) b y) := by
  have hb : (1 / 4 : ℝ) < 1 := by norm_num
  cases i <;> cases b
  · obtain ⟨t, hx, hy⟩ := (s.iRK x y).mp hxy
    rw [hx, hy, (b7W hb (t : ℝ)).2.2.2.2.2.2.2]
    exact hA t
  · exact (s.rCj x y hxy).elim
  · obtain ⟨t, hy, hx⟩ := (s.f8T y x).mp hxy.symm
    rw [hx, hy, (b7W hb (t : ℝ)).2.2.2.2.2.2.1]
    exact hL t
  · obtain ⟨t, hx, hy⟩ := (s.f8U x y).mp hxy
    rw [hx, hy, (b7W hb (t : ℝ)).2.2.2.2.1]
    exact hR t
  · exact (s.rCk y x hxy.symm).elim
  · obtain ⟨t, hy, hx⟩ := (s.iRL y x).mp hxy.symm
    rw [hx, hy, (b7W hb (t : ℝ)).2.2.2.2.2.1]
    exact hC t
theorem acAz {X : Type*} (τ : C3 → X)
    (hdisj : Disjoint (range pL) (range pR)) (b d : Bool) (x y : Strip)
    (hxy : s.d0L b x = s.d0L d y) :
    τ (alternate (1 / 4) b x) = τ (alternate (1 / 4) d y) := by
  by_cases hbd : b = d
  · subst d
    rw [(s.rCm b).injective hxy]
  · cases b <;> cases d
    · exact (hbd rfl).elim
    · exact (s.left_ne_right hdisj x y hxy).elim
    · exact (s.left_ne_right hdisj y x hxy.symm).elim
    · exact (hbd rfl).elim
end PoincareMT.aY.dO.bBA
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO.aef
local notation "P2" => (ℝ × ℝ)
theorem aczS
    {S T : Set P2} (hT : c8 P2 T (frontier T)) (c : Bool → P2 → P2)
    (apZ : ∀ i, fF (c i) source)
    (hci : ∀ i, InjOn (c i) source) (hcS : ∀ i, MapsTo (c i) source T)
    (hcQ : ∀ i x, x ∈ source → (c i x ∈ (frontier T) ↔ x.1 = 0 ∨ x.1 = 1))
    (hdisj : Disjoint (c false '' source) (c true '' source))
    (hS : c8 P2 S (frontier S)) (hST : S ⊆ interior T)
    (kO : Disjoint ((c false '' source) ∪ (c true '' source)) S) :
    ∃ (A M C : Set P2) (s0 s1 : Bool),
      c8 P2 A ((A ∩ (frontier T)) ∪ c false '' arm (adl (!s0))) ∧
      c8 P2 M
        (((M ∩ (frontier T)) ∪ c false '' arm (adl s0)) ∪
          c true '' arm (adl s1)) ∧
      c8 P2 C ((C ∩ (frontier T)) ∪ c true '' arm (adl (!s1))) ∧
      Disjoint A M ∧ Disjoint M C ∧ Disjoint A C ∧
      ((A ∪ M) ∪ C) ∪ ((c false '' source) ∪ (c true '' source)) = T ∧
      (c false '' source) ∩ A = c false '' arm (adl (!s0)) ∧
      (c false '' source) ∩ M = c false '' arm (adl s0) ∧
      (c true '' source) ∩ M = c true '' arm (adl s1) ∧
      (c true '' source) ∩ C = c true '' arm (adl (!s1)) ∧
      Disjoint A (c true '' source) ∧ Disjoint C (c false '' source) ∧
      ∃ D : Set P2, (D = A ∨ D = M ∨ D = C) ∧ S ⊆ interior D ∧
        (∀ E ∈ ({A, M, C} : Set (Set P2)), E ≠ D → Disjoint E S) ∧
        ∃ H : m9 8 1 ≃ₜ (D \ interior S : Set P2), H.f8 ∧
          (∀ z : m9 8 1,
            depth 8 (z : P2) = -1 ↔ (H z : P2) ∈ frontier D) ∧
          ∀ z : m9 8 1,
            depth 8 (z : P2) = 1 ↔ (H z : P2) ∈ frontier S := by
  obtain ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0⟩ :=
    q2n hT c apZ hci hcS hcQ hdisj
  let X := (c false '' source) ∪ (c true '' source)
  have acH (i s : Bool) : c i '' arm (adl s) ⊆ X := by
    intro x hx
    have h := image_mono (b7L s) hx
    cases i with
    | false => exact Or.inl h
    | true => exact Or.inr h
  have hQA : (A ∩ frontier T) ∪ c false '' arm (adl (!s0)) ⊆
      frontier T ∪ X := by
    rintro x (hx | hx)
    · exact Or.inl hx.2
    · exact Or.inr (acH false (!s0) hx)
  have hQM : ((M ∩ frontier T) ∪ c false '' arm (adl s0)) ∪
      c true '' arm (adl s1) ⊆ frontier T ∪ X := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl hx.2
    · exact Or.inr (acH false s0 hx)
    · exact Or.inr (acH true s1 hx)
  have hQC : (C ∩ frontier T) ∪ c true '' arm (adl (!s1)) ⊆
      frontier T ∪ X := by
    rintro x (hx | hx)
    · exact Or.inl hx.2
    · exact Or.inr (acH true (!s1) hx)
  exact ⟨A, M, C, s0, s1, hA, hM, hC, hAM, hMC, hAC, hcover,
    h0A, h0M, h1M, h1C, hA1, hC0,
    aczP hS hST hA hM hC
      hAM hMC hAC hcover kO hQA hQM hQC⟩
end PoincareMT.aY.dO.aef
end
section
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
structure bjV {X : Type*} (f : Fin 2 → P2 → X) (g : P2 → X) where
  piece : Fin 2 → Set P2
  chart : ∀ j, Sq ≃ₜ piece j
  bno : ∀ j, (chart j).f8
  cover : piece 0 ∪ piece 1 = m9 8 1
  val : ∀ j (z : Sq), g (chart j z) = f j z
  cross : ∀ u v : Sq, (chart 0 u : P2) = chart 1 v ↔
    u = v ∧ ((u : P2).1 = 0 ∨ (u : P2).1 = 1)
  outer : ∀ j (z : Sq), depth 8 (chart j z : P2) = -1 ↔ (z : P2).2 = 0
  inner : ∀ j (z : Sq), depth 8 (chart j z : P2) = 1 ↔ (z : P2).2 = 1
namespace bjV
variable {X : Type*} {f : Fin 2 → P2 → X} {g : P2 → X} (C : bjV f g)
theorem fk5 (j : Fin 2) (z : Sq) : (C.chart j z : P2) ∈ m9 8 1 := by
  apply C.cover.subset
  fin_cases j
  · exact Or.inl (C.chart 0 z).property
  · exact Or.inr (C.chart 1 z).property
theorem gZs {x : P2} (hx : x ∈ m9 8 1) :
    ∃ (j : Fin 2) (z : Sq), (C.chart j z : P2) = x := by
  rcases C.cover.symm.subset hx with hx | hx
  · exact ⟨0, (C.chart 0).symm ⟨x, hx⟩,
      congrArg Subtype.val ((C.chart 0).apply_symm_apply ⟨x, hx⟩)⟩
  · exact ⟨1, (C.chart 1).symm ⟨x, hx⟩,
      congrArg Subtype.val ((C.chart 1).apply_symm_apply ⟨x, hx⟩)⟩
end bjV
theorem aczn
    {F X ι : Type*} [Qd F] [Qf ℝ F]
    [FiniteDimensional ℝ F] [Qb X]
    {e : ι → Qc X F}
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz F)
    (f : Fin 2 → P2 → X) (hf : ∀ j, e5 e (f j) Sq)
    (hleft : ∀ t : I, f 0 (0, t) = f 1 (0, t))
    (hright : ∀ t : I, f 0 (1, t) = f 1 (1, t)) :
    ∃ g : P2 → X, e5 e g (m9 8 1) ∧
      Nonempty (bjV f g) := by
  let S : Set P2 := dO.aeD 8 1
  let T : Set P2 := dO.aeD 8 (-1)
  have hS : c8 P2 S (frontier S) := dO.brN (by norm_num)
  have hT : c8 P2 T (frontier T) := dO.brN (by norm_num)
  have hST : S ⊆ interior T := by
    intro z hz
    have hh := (dO.a0d 8 1 z).mp hz
    apply (dO.bgn 8 (-1) z).mpr
    linarith
  have aq5 : T \ interior S = m9 8 1 := by
    ext z
    rw [mem_sdiff, dO.a0d, dO.bgn,
      arO, mem_Icc]
    exact and_congr_right (fun _ ↦ not_lt)
  obtain ⟨D⟩ := mSx hS hT hST
  obtain ⟨C⟩ := D.mSD
  obtain ⟨g, hg, hval, _⟩ := C.aczq lV f hf hleft hright
  refine ⟨g, aq5 ▸ hg, ⟨⟨D.disk, C.chart, C.bno, D.cMr.trans aq5,
    hval, ?_, ?_, ?_⟩⟩⟩
  · intro u v
    constructor
    · intro huv
      have kH := (C.gUk u).mp (huv ▸ (C.chart 1 v).property)
      have he : u = v := (C.chart 1).injective (Subtype.ext ((C.kiD u kH).symm.trans huv))
      exact ⟨he, kH⟩
    · rintro ⟨rfl, kH⟩
      exact C.kiD u kH
  · intro j z
    exact (dO.bey 8 (-1) (C.chart j z)).symm.trans
      ((D.iSb j (C.chart j z)).trans (C.mSB j z))
  · intro j z
    exact (dO.bey 8 1 (C.chart j z)).symm.trans
      ((D.iSc j (C.chart j z)).trans (C.mSC j z))
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY.dO
open aef
local notation "P2" => (ℝ × ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "Sq" => (I ×ˢ I : Set P2)
theorem aczz
    {L Q : Set P2} (c : Bool → P2 → P2)
    (hc : ∀ i, ContinuousOn (c i) source) (sign : Bool → Bool)
    (H : Sq ≃ₜ L)
    (hHQ : ∀ z : Sq, (H z : P2) ∈ Q ↔ (z : P2).2 = 0)
    (hleft : ∀ t : I, (H ⟨(0, t), by norm_num, t.property⟩ : P2) =
      c false (t, adl (!(sign false))))
    (hright : ∀ t : I, (H ⟨(1, t), by norm_num, t.property⟩ : P2) =
      c true (t, adl (!(sign true)))) :
    let a := c false (0, adl (sign false))
    let b := c true (0, adl (sign true))
    let a' := c false (0, adl (!(sign false)))
    let b' := c true (0, adl (!(sign true)))
    let V := (L ∩ Q) ∪ (c false '' dIZ 0 ∪ c true '' dIZ 0)
    ∃ (D₀ : Path a a') (B : Path a' b') (D₁ : Path b b'),
      (∀ t : I, D₀ t = c false (0, bYX (!(sign false)) t)) ∧
      (∀ t : I, B t = H ⟨(t, 0), t.property, by norm_num⟩) ∧
      (∀ t : I, D₁ t = c true (0, bYX (!(sign true)) t)) ∧
      (∀ t, D₀ t ∈ c false '' dIZ 0) ∧
      (∀ t, B t ∈ L ∩ Q) ∧ (∀ t, D₁ t ∈ c true '' dIZ 0) ∧
      ∀ t, (D₀.trans (B.trans D₁.symm)) t ∈ V := by
  let a := c false (0, adl (sign false))
  let b := c true (0, adl (sign true))
  let a' := c false (0, adl (!(sign false)))
  let b' := c true (0, adl (!(sign true)))
  let D₀ : Path a a' := (bU4 (c false) (hc false) 0 (!(sign false))).cast
    (by simp [a]) rfl
  let D₁ : Path b b' := (bU4 (c true) (hc true) 0 (!(sign true))).cast
    (by simp [b]) rfl
  let B : Path a' b' :=
    { toFun t := H ⟨(t, 0), t.property, by norm_num⟩
      continuous_toFun := continuous_subtype_val.comp (H.continuous.comp (by fun_prop))
      source' := hleft 0
      target' := hright 0 }
  have hD₀ (t : I) : D₀ t ∈ c false '' dIZ 0 :=
    q4d (c false) (hc false) 0 (!(sign false)) t
  have hD₁ (t : I) : D₁ t ∈ c true '' dIZ 0 :=
    q4d (c true) (hc true) 0 (!(sign true)) t
  have hB (t : I) : B t ∈ L ∩ Q :=
    ⟨(H ⟨(t, 0), t.property, by norm_num⟩).property, (hHQ _).mpr rfl⟩
  refine ⟨D₀, B, D₁, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hD₀, hB, hD₁, ?_⟩
  intro t
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact Or.inr (Or.inl (hD₀ _))
  · exact Or.inl (hB _)
  · exact Or.inr (Or.inr (hD₁ _))
end PoincareMT.aY.dO
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli
variable {E X ι : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qb X]
  {e : ι → Qc X (Fin 3 → ℝ)} {f : E → X}
  {S Q : Set E} {R : Set X}
open Classical in
abbrev aH5.Index (M : aH5 e f S Q R) :=
  M.graph.lJ.pZ.ConnectedComponent
theorem aH5.gZp (M : aH5 e f S Q R) :
    ⋃ i, M.pieces i = aac f S := M.cover.symm.trans M.space
theorem aH5.compact (M : aH5 e f S Q R) (i : M.Index) :
    Qe (M.pieces i) := (M.topology i).1
theorem aH5.connected (M : aH5 e f S Q R) (i : M.Index) :
    IsConnected (M.pieces i) := (M.topology i).2.1
theorem aH5.c6a (M : aH5 e f S Q R)
    (i : M.Index) : M.pieces i ⊆ M.graph.space :=
  fun _ hx => M.cover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
theorem aH5.fvk (M : aH5 e f S Q R) :
    aQS f S Q = {i | (M.pieces i ∩ Q).Nonempty}.ncard ∧
    aTY f S Q = {i | Disjoint (M.pieces i) Q}.ncard := by
  have : Finite M.Index := M.dsM
  exact fvD M.pieces
    (fun i ↦ (M.compact i).isClosed) M.disjoint M.gZp M.connected Q
theorem aH5.fwn
    (M : aH5 e f S Q R) (i : M.Index) :
    c8 ℝ (M.pieces i) (M.pieces i ∩ Q) ↔
      (M.pieces i ∩ Q).Nonempty := by
  constructor
  · intro h
    obtain ⟨a, b, _, hab⟩ := h.brT
    rw [hab]
    exact ⟨a, Or.inl rfl⟩
  · intro h
    rcases M.models i with hi | ⟨_, _, _, _, _, hd⟩
    · exact hi
    · exact (Set.not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) h).elim
theorem aH5.mSg
    (M : aH5 e f S Q R)
    (h : 0 < aQS f S Q) :
    ∃ i : M.Index, c8 ℝ (M.pieces i) (M.pieces i ∩ Q) := by
  have : Finite M.Index := M.dsM
  rw [M.fvk.1] at h
  obtain ⟨i, hi⟩ := (Set.ncard_pos (Set.toFinite _)).mp h
  exact ⟨i, (M.fwn i).mpr hi⟩
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.dO.Annuli.aH2
theorem i2w
    {E X : Type*} {f : E → X} {S T : Set E}
    (ged : InjOn f S) (gee : InjOn f T)
    {x y : E} (hx : x ∈ S ∪ T) (hy : y ∈ S ∪ T)
    (hne : x ≠ y) (hxy : f x = f y) :
    (x ∈ S ∧ y ∈ T) ∨ (x ∈ T ∧ y ∈ S) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (ged hx hy hxy)).elim
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr ⟨hx,hy⟩
  · exact (hne (gee hx hy hxy)).elim
theorem rzA
    {E X : Type*} {f : E → X} {S T : Set E}
    (hdis : Disjoint S T) (ged : InjOn f S) (gee : InjOn f T)
    {x y z : E} (hx : x ∈ S ∪ T) (hy : y ∈ S ∪ T) (hz : z ∈ S ∪ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hfxy : f x = f y) (gd8 : f x = f z) : y = z := by
  rcases i2w ged gee hx hy hxy hfxy with h | h <;>
    rcases i2w ged gee hx hz hxz gd8 with k | k
  · exact gee h.2 k.2 (hfxy.symm.trans gd8)
  · exact (disjoint_left.mp hdis h.1 k.1).elim
  · exact (disjoint_left.mp hdis k.1 h.1).elim
  · exact ged h.2 k.2 (hfxy.symm.trans gd8)
theorem acqz
    {E X : Type*} {f : E → X} {S T : Set E}
    (hdis : Disjoint S T) (ged : InjOn f S) (gee : InjOn f T) :
    aac f (S ∪ T) =
      {x | x ∈ S ∧ f x ∈ f '' T} ∪ {y | y ∈ T ∧ f y ∈ f '' S} := by
  ext x
  constructor
  · rintro ⟨hx,y,hy,hxy,hne⟩
    rcases i2w ged gee hx hy hne hxy with h | h
    · exact Or.inl ⟨h.1,⟨y,h.2,hxy.symm⟩⟩
    · exact Or.inr ⟨h.1,⟨y,h.2,hxy.symm⟩⟩
  · rintro (⟨hx,y,hy,hyx⟩ | ⟨hx,y,hy,hyx⟩)
    · exact ⟨Or.inl hx,y,Or.inr hy,hyx.symm,
        fun h => disjoint_left.mp hdis hx (h.symm ▸ hy)⟩
    · exact ⟨Or.inr hx,y,Or.inl hy,hyx.symm,
        fun h => disjoint_left.mp hdis (h.symm ▸ hy) hx⟩
end PoincareMT.aY.dO.Annuli.aH2
end
section
open Set Geometry wZ
open _root_.dO
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
theorem rzD
    {n : ℕ} (P : Polygon P2 (n + 3))
    (hP : P.vH) (hi : Function.Injective P)
    {L d : ℝ}
    (fq : ∀ x ∈ P.boundary ℝ, -d < depth L x ∧ depth L x < d)
    {A : Set P2} (hA : IsPreconnected A)
    (hdis : Disjoint A (P.boundary ℝ))
    (o9 : ∃ x ∈ A, depth L x = -d)
    (hinner : ∃ x ∈ A, depth L x = d) :
    c8 P2 (closure P.inside) (P.boundary ℝ) ∧
      closure P.inside ⊆ {x : P2 | -d < depth L x ∧ depth L x < d} := by
  obtain ⟨hball, hout, aZe | lU⟩ := dX3 P hP hi fq
  · have ao6 : A ⊆ P.inside ∨ A ⊆ P.outside := by
      apply hA.subset_or_subset (P.aP6 hP hi) (P.c4H hP hi)
        P.bjK
      rw [← P.cwy]
      exact fun x hx hp => Set.disjoint_left.mp hdis hx hp
    rcases ao6 with lU | abY
    · obtain ⟨x, hx, hd⟩ := o9
      have hh := (bgn L (-d) x).mp
        (hout (subset_closure (lU hx)))
      exact (lt_irrefl (-d) (hd ▸ hh)).elim
    · obtain ⟨x, hx, hd⟩ := hinner
      exact (Set.disjoint_left.mp P.bjK
        (aZe ((a0d L d x).mpr hd.ge)) (abY hx)).elim
  · exact ⟨hball, lU⟩
end PoincareMT.aY.dO.Annuli
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.acus
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {R S : Set X}
    (he : j3 e R) (hR : Qe R) (hS : S ⊆ frontier R) (x : S)
    (xO : _root_.connectedComponentIn (frontier R) (x : X) = S) :
    ∃ (s : Finset R) (phi : X → (s → ℝ × V3))
      (J : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X)
      (H : J.space ≃ₜ S),
      Qm phi ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      J.faces.Finite ∧ IsConnected J.space ∧
      (∀ t ∈ J.faces, ∃ u ∈ J.faces, t ⊆ u ∧ u.card = 3) ∧
      (∀ t ∈ J.faces, t.card = 2 →
        {u : Finset (s → ℝ × V3) | u ∈ J.faces ∧ u.card = 3 ∧ t ⊆ u}.ncard = 2) ∧
      (∀ p ∈ J.vertices, IsConnected (J.aaQ {p}).space) ∧
      e5 e g J.space ∧
      (∀ z : J.space, g z = (H z : X)) ∧
      ∀ z ∈ J.space, phi (g z) = z := by
  classical
  have hx : (x : X) ∈ frontier R := hS x.property
  obtain ⟨s, phi, K, A, HK, g, HB, n, pick, T,
      jw, aDI, hK, hAK, hA, _, _, _, hHK, _, hg, _, _, _, _,
      _, hpure, k9, abz, _, _, oL, _, aqt, _⟩ :=
    he.gbK hR
      ⟨x, he.closed.frontier_subset hx⟩ isClosed_empty isClosed_frontier
      (by simp) (empty_union _).symm ⟨x, hx⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (oL.symm ▸ hx)
  have hTi : T i = S := ((aqt i).2.2.2.1 x hi).symm.trans xO
  let J := A.abX (pick i)
  have hJA : J ≤ A := A.aqj (pick i)
  have hJK : J ≤ K := hJA.trans hAK
  have hJS : J.space ⊆ K.space := SimplicialComplex.zV hJK
  obtain ⟨HC, hHC⟩ := (aqt i).2.2.2.2.2
  refine ⟨s, phi, J, fun z => g z, HC.trans (Homeomorph.setCongr hTi),
    jw, aDI, hA.subset hJA,
    (A.bD4 (pick i)).isConnected,
    A.ehs (pick i) hpure, ?_, ?_,
    (aqt i).2.2.2.2.1, (fun z => (hHC z).symm), ?_⟩
  · intro t ht htc
    rw [A.cEA (pick i) ht 3]
    exact k9 t (hJA ht) htc
  · intro p hp
    rw [A.cVQ (pick i) hp]
    exact abz p (hJA hp)
  · intro z hz
    change phi (g z) = z
    rw [hg ⟨z, hJS hz⟩, ← hHK (HK.symm ⟨z, hJS hz⟩), HK.apply_symm_apply]
end PoincareMT.aY
end
section
open Set Geometry wZ
namespace PoincareMT.aY
local notation "V2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem acsn
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3}
    (he : ∀ i j, (e i).symm.trans (e j) ∈ jz V3)
    (Source K : SimplicialComplex ℝ V2) (axH : Source.faces.Finite) (hK : K.faces.Finite)
    (hKs : K.space = m9 8 1)
    {f g : V2 → X} (hf : e5 e f Source.space)
    (hg : e5 e g K.space) (hfi : InjOn f Source.space) (hgi : InjOn g K.space)
    (fq : ∀ x ∈ frontier (m9 8 1), g x ∈ f '' Source.space →
      Nonempty (aes e (f '' Source.space) (g '' K.space) (g x) true))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c : ℝ) (R M P : SimplicialComplex ℝ V2),
      0 < c ∧ c < δ ∧ R.faces.Finite ∧ R.aqi K ∧
      R.space = m9 8 1 ∧ M ≤ R ∧ M.faces.Finite ∧
      M.space = m9 8 1 ∩ {x | bVk x ≤ c} ∧
      frontier (m9 8 1) ⊆ M.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, v ∈ M.vertices) → s ∈ M.faces) ∧
      P.faces.Finite ∧ (∀ s ∈ P.faces, s.card ≤ 2) ∧
      P.n9 bVk ∧
      (∀ v ∈ P.vertices, bVk v ≠ c) ∧
      {x | x ∈ m9 8 1 ∧ g x ∈ f '' Source.space ∧ bVk x = c}.Finite ∧
      ({x | x ∈ m9 8 1 ∧ g x ∈ f '' Source.space ∧ bVk x = c} =
        P.space ∩ {x | bVk x = c}) ∧
      ∀ x ∈ m9 8 1, g x ∈ f '' Source.space → bVk x = c →
        ∃ s ∈ P.faces, s.card = 2 ∧ x ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set V2)) := by
  obtain ⟨_, G, _, _, hG, _, hGs, _⟩ :=
    hf.rzY he Source K axH hK hg hfi hgi
  have hcompact : Qe (m9 8 1) := hKs ▸ K.adC hK
  have bw5 : frontier (m9 8 1) ⊆ K.space :=
    frontier_subset_closure.trans (hcompact.isClosed.closure_eq.subset.trans hKs.symm.subset)
  have lW : Qe (frontier (m9 8 1)) :=
    hcompact.of_isClosed_subset isClosed_frontier (bw5.trans hKs.subset)
  obtain ⟨c, R, M, P, hc, hcδ, hR, hRK, hRs, hMR, hM, hMs, fx5, kL,
      hP, hPc, hPz, hreg, hfinite, oW, aAW⟩ :=
    acsA K G hK hG hg hgi
      (f '' Source.space) (frontier (m9 8 1)) lW bw5 hGs
      (fun x hx => fq x hx.2 (hGs.subset hx.1).2)
      (acsz K hK)
      (fun x hx => rAf (hKs.subset hx))
      (fun x hx => gei (hKs.subset hx)) hδ
  have heq : {x | x ∈ m9 8 1 ∧ g x ∈ f '' Source.space ∧ bVk x = c} =
      G.space ∩ {x | bVk x = c} := by
    rw [hGs, hKs]
    ext x
    exact and_assoc.symm
  refine ⟨c, R, M, P, hc, hcδ, hR, hRK, hRs.trans hKs, hMR, hM,
    by simpa only [hKs] using hMs, fx5, kL, hP, hPc, hPz, hreg,
    heq.symm ▸ hfinite, heq.trans oW, ?_⟩
  intro x hx hxf hxc
  exact aAW x (heq.subset ⟨hx, hxf, hxc⟩)
end PoincareMT.aY
end
section
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "Cube" => closedBall (0 : V3) 1
local notation "Sphere" => sphere (0 : V3) 1
local notation "atlas" => (fun _ : Unit => OpenPartialHomeomorph.refl V3)
private theorem acoB : j3 atlas Cube := by
  have hb : c8 V3 Cube (frontier Cube) := by
    rw [frontier_closedBall _ one_ne_zero]
    exact arl
  obtain ⟨K, _, hK, hKs, _, _⟩ := hb.aN8
  have hp : (1 : V3) ∈ frontier Cube := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  have hm : (-1 : V3) ∈ frontier Cube := by
    rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm]
    simp
  exact K.iPk hK (isCompact_closedBall _ _)
    (convex_closedBall _ _) ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
    hKs hp hm (by intro h; have hh := congrFun h 0; norm_num at hh)
theorem oG.qVo
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {Q S : Set X}
    (sph : oG e S) (he : j3 e Q) (hSQ : S ⊆ frontier Q) :
    IsClopen ((Subtype.val : frontier Q → X) ⁻¹' S) := by
  let H : Sphere ≃ₜ frontier Cube := Homeomorph.setCongr (frontier_closedBall _ one_ne_zero).symm
  have hid : e5 atlas (id : V3 → V3) Sphere := by
    obtain ⟨_, K, _, _, hK, hKs⟩ :=
      (arl (ι := Fin 3)).aN8
    refine ⟨continuous_id.continuousOn, ?_⟩
    intro x
    refine ⟨(), K, univ, hK, hKs.subset, isOpen_univ, mem_univ _, ?_, ?_, ?_⟩
    · rintro _ ⟨z, _, rfl⟩
      exact hKs.symm ▸ z.property
    · exact fun _ _ ↦ mem_univ _
    · exact ⟨K, hK, rfl, K.wY (ContinuousAffineMap.id ℝ V3)⟩
  let b : C(frontier Cube, frontier Q) := {
    toFun := fun z ↦ ⟨sph.parametrization (H.symm z), hSQ (sph.parametrization (H.symm z)).property⟩
    continuous_toFun := (continuous_subtype_val.comp
      (sph.parametrization.continuous.comp H.symm.continuous)).subtype_mk _ }
  have atC (z : Sphere) : sph.map z = (b (H z) : X) := by
    change sph.map z = (sph.parametrization (H.symm (H z)) : X)
    rw [H.symm_apply_apply]
    exact sph.map_eq z
  have f4v : IsLocallyInjective b := by
    intro x
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    intro y _ z _ hyz
    apply H.symm.injective
    apply sph.parametrization.injective
    exact Subtype.ext (congrArg (fun w : frontier Q ↦ (w : X)) hyz)
  have hlocal := rsP acoB he H
    id hid (fun _ ↦ rfl) sph.map sph.afd b atC f4v
  have hrange : range b = (Subtype.val : frontier Q → X) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact (sph.parametrization (H.symm y)).property
    · intro hz
      refine ⟨H (sph.parametrization.symm ⟨z, hz⟩), ?_⟩
      apply Subtype.ext
      change (sph.parametrization (H.symm (H (sph.parametrization.symm ⟨z, hz⟩))) : X) = z
      rw [H.symm_apply_apply, sph.parametrization.apply_symm_apply]
  exact ⟨sph.isCompact.isClosed.preimage continuous_subtype_val,
    hrange ▸ hlocal.isOpenMap.isOpen_range⟩
end PoincareMT.aY
end
section
noncomputable section
open Set Metric Geometry wZ
namespace PoincareMT.aY.dO.Annuli.b8i
local notation "V2" => (Fin 2 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-(1/8 : ℝ)) (1/8)
local notation "Ann" => m9 (2 : ℝ) (1/8)
def acmG : J ≃ₜ I where
  toFun := fun t => ⟨4*(t : ℝ)+1/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  invFun := fun t => ⟨((t : ℝ)-1/2)/4,by constructor <;> linarith [t.property.1,t.property.2]⟩
  left_inv := by intro t; apply Subtype.ext; dsimp; ring
  right_inv := by intro t; apply Subtype.ext; dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem ryq :
    ∃ C : Ann ≃ₜ (Rim ×ˢ I), C.f8 ∧
      ∀ p : AddCircle (4*(2 : ℝ)) × J,
        ∀ x : Ann, (x : P2) = aen 2 (by norm_num) (p.1,p.2) →
          (C x : V2 × ℝ) = ((afP.av8 p.1 : V2),4*(p.2 : ℝ)+1/2) := by
  classical
  obtain ⟨a,ha⟩ := cEp
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) ≤ 1/8)
    (by norm_num : 4*(1/8 : ℝ) < 2)
  let C : Ann ≃ₜ (Rim ×ˢ I) :=
    (a.symm.trans (afP.av8.prodCongr acmG)).trans
      (Homeomorph.Set.prod Rim I).symm
  have hC (p : AddCircle (4*(2 : ℝ)) × J) :
      (C (a p) : V2 × ℝ) = ((afP.av8 p.1 : V2),4*(p.2 : ℝ)+1/2) := by
    simp only [C,Homeomorph.trans_apply,a.symm_apply_apply]
    rfl
  let f : P2 → V2 × ℝ := fun p => if h : p ∈ Ann then C ⟨p,h⟩ else 0
  have hf (p : Ann) : f p = (C p : V2 × ℝ) := dif_pos p.property
  have hcover : (⋃ i : Fin 4,bnF 2 (1/8) i) = Ann := by
    rw [← gaj (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : 2*(1/8 : ℝ) < 2)]
    ext p
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl hi))
      · exact Or.inl (Or.inl (Or.inr hi))
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro (((hp|hp)|hp)|hp)
      · exact ⟨0,hp⟩
      · exact ⟨1,hp⟩
      · exact ⟨2,hp⟩
      · exact ⟨3,hp⟩
  have hfi (i : Fin 4) : fF f (bnF 2 (1/8) i) := by
    obtain ⟨b,hb,atC⟩ := gai
      (by norm_num : (0 : ℝ) < 1/8) (by norm_num : 4*(1/8 : ℝ) < 2) i
    have eiV := hb
    obtain ⟨_,⟨K,hK,hKs,_⟩,_⟩ := eiV
    let angle : P2 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ P2 ((i.val : ℝ)*2) +
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap
    let height : P2 →ᴬ[ℝ] ℝ :=
      (4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ P2 (1/2)
    have hang : fF angle (rectangle 2 (1/8)) :=
      hKs ▸ (K.wY angle).afb hK
    have ju : fF height (rectangle 2 (1/8)) :=
      hKs ▸ (K.wY height).afb hK
    let g : P2 → V2 × ℝ := fun p =>
      ((afP.av8 ((angle p : ℝ) : AddCircle (4*(2 : ℝ))) : V2),height p)
    have hg : fF g (rectangle 2 (1/8)) :=
      (afP.iYQ hang).prod_mk ju
    have hfb (p : rectangle 2 (1/8)) : f (b p) = g p := by
      let q : AddCircle (4*(2 : ℝ)) × J :=
        (((i.val : ℝ)*2+(p : P2).1 : ℝ),⟨(p : P2).2,p.property.2⟩)
      have haq : (a q : P2) = (b p : P2) := by
        rw [ha,atC]
        have ht : 4*|(p : P2).2| < (2 : ℝ) := by
          have h := abs_le.mpr p.property.2
          linarith
        rw [bBr (by norm_num : (0 : ℝ) < 2) ht (by
          fin_cases i <;> constructor <;> norm_num <;>
            linarith [p.property.1.1,p.property.1.2])]
        simpa only [add_comm,Prod.mk.eta] using dZo ht p.property.1 i
      rw [← haq,hf,hC]
      rfl
    obtain ⟨v,hv,atL⟩ := hb.symm
    have aBr : MapsTo v (bnF 2 (1/8) i) (rectangle 2 (1/8)) := by
      intro x hx
      rw [← atL ⟨x,hx⟩]
      exact (b.symm ⟨x,hx⟩).property
    apply (hg.comp hv aBr).congr
    intro x hx
    rw [Function.comp_apply,← atL ⟨x,hx⟩,← hfb,b.apply_symm_apply]
  have asx : fF f Ann := by
    rw [← hcover]
    exact fF.iUnion hfi
  refine ⟨C,⟨f,asx,fun p => (hf p).symm⟩,?_⟩
  intro p x hx
  have hx' : x = a p := Subtype.ext (hx.trans (ha p).symm)
  rw [hx',hC]
end PoincareMT.aY.dO.Annuli.b8i
end
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
noncomputable def ndm : E ≃ᴬ[ℝ] V3 :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) :
    E ≃L[ℝ] V3).toContinuousAffineEquiv
theorem ach1 :
    c8 E (D ×ˢ I)
      ((Q ×ˢ I) ∪ (D ×ˢ ({(-1 : ℝ), 1} : Set ℝ))) :=
  (arl (ι := Fin 2)).prod (aa2 (by norm_num))
theorem gYT :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = D ×ˢ I := by
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKS, _⟩, _⟩, _⟩ :=
    ach1
  exact ⟨K, hK, hKS⟩
theorem gdQ :
    frontier (D ×ˢ I) = (Q ×ˢ I) ∪ (D ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) := by
  rw [frontier_prod_eq, isClosed_closedBall.closure_eq, isClosed_Icc.closure_eq,
    frontier_closedBall _ one_ne_zero, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1),
    union_comm]
theorem ach2 :
    j3 (fun _ : Unit => (Homeomorph.refl V3).toOpenPartialHomeomorph)
      (ndm '' (D ×ˢ I)) := by
  classical
  let c := ndm
  obtain ⟨K, hK, hKS⟩ := gYT
  have hcK : K.n9 c := K.wY c.toContinuousAffineMap
  let J := hcK.afc c.injective.injOn
  have hJ : J.faces.Finite := hcK.apx _ hK
  have hJS : J.space = c '' (D ×ˢ I) := by rw [hcK.akX, hKS]
  have hcompact : Qe (c '' (D ×ˢ I)) :=
    ((isCompact_closedBall (0 : V2) 1).prod isCompact_Icc).image c.continuous
  have hcv : Convex ℝ (c '' (D ×ˢ I)) :=
    ((convex_closedBall (0 : V2) 1).prod (convex_Icc (-1 : ℝ) 1)).affine_image
      c.toAffineEquiv.toAffineMap
  have hzero : ((0 : V2), (0 : ℝ)) ∈ interior (D ×ˢ I) := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    exact ⟨mem_ball_self zero_lt_one, by norm_num⟩
  have hne : (interior (c '' (D ×ˢ I))).Nonempty := by
    change (interior (c.toHomeomorph '' (D ×ˢ I))).Nonempty
    rw [← c.toHomeomorph.image_interior]
    exact ⟨c (0, 0), mem_image_of_mem c hzero⟩
  have cW (t : ℝ) (ht : t = -1 ∨ t = 1) :
      c ((0 : V2), t) ∈ frontier (c '' (D ×ˢ I)) := by
    change c.toHomeomorph ((0 : V2), t) ∈ frontier (c.toHomeomorph '' (D ×ˢ I))
    rw [← c.toHomeomorph.image_frontier, gdQ]
    apply mem_image_of_mem
    exact Or.inr ⟨mem_closedBall_self zero_le_one, ht⟩
  apply J.iPk hJ hcompact hcv hne hJS
    (cW (-1) (Or.inl rfl)) (cW 1 (Or.inr rfl))
  intro heq
  have h := congrArg (fun x : E => x.2) (c.injective heq)
  norm_num at h
end PoincareMT.aY
end
section
open Set Geometry PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
open Classical in
structure arQ {X ι : Type*} [Qb X]
    (e : ι → Qc X V3) (N F : Set X) where
  vertices : Finset N
  coordinates : X → (vertices → ℝ × V3)
  complex : SimplicialComplex ℝ (vertices → ℝ × V3)
  map : (vertices → ℝ × V3) → X
  count : ℕ
  pick : Fin count ↪ complex.lJ.pZ.ConnectedComponent
  components : Fin count → Set X
  residual : Fin count → ℕ
  i0v : Qm coordinates
  cwB : InjOn coordinates N
  c4K : ∀ i,
    k7 (coordinates ∘ (e i).symm) (e i).target
  finite : complex.faces.Finite
  dimension : ∀ t ∈ complex.faces, t.card ≤ 3
  pl : e5 e map complex.space
  injective : InjOn map complex.space
  inverse : ∀ z ∈ complex.space, coordinates (map z) = z
  positive : 0 < count
  images : ∀ i, components i = map '' (complex.abX (pick i)).space
  cover : (⋃ i, components i) = F
  disjoint : Pairwise fun i j => Disjoint (components i) (components j)
  component : ∀ i, Qe (components i) ∧ IsConnected (components i) ∧
    components i ⊆ F ∧ ∀ x ∈ components i, connectedComponentIn F x = components i
  euler : ∀ i, (complex.abX (pick i)).aiu =
    2 - (residual i : ℤ)
  kpL : ∀ i, residual i = 0 → Nonempty (oG e (components i))
def arQ.complexity {X ι : Type*} [Qb X]
    {e : ι → Qc X V3} {N F : Set X}
    (M : arQ e N F) : ℕ :=
  ∑ i : Fin M.count, (M.residual i - 1)
open Classical in
theorem j3.acGn
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {N B F : Set X}
    (he : j3 e N) (hN : Qe N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty) :
    ∃ (s : Finset N) (phi : X → (s → ℝ × V3))
      (A : SimplicialComplex ℝ (s → ℝ × V3)) (g : (s → ℝ × V3) → X)
      (n : ℕ) (pick : Fin n ↪ A.lJ.pZ.ConnectedComponent)
      (S : Fin n → Set X) (residual : Fin n → ℕ),
      Qm phi ∧ InjOn phi N ∧
      (∀ i, k7 (phi ∘ (e i).symm) (e i).target) ∧
      A.faces.Finite ∧ (∀ t ∈ A.faces, t.card ≤ 3) ∧
      e5 e g A.space ∧ InjOn g A.space ∧
      (∀ z ∈ A.space, phi (g z) = z) ∧ 0 < n ∧
      (∀ i, S i = g '' (A.abX (pick i)).space) ∧
      (⋃ i, S i) = F ∧ (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      (∀ i, Qe (S i) ∧ IsConnected (S i) ∧ S i ⊆ F ∧
        ∀ x ∈ S i, _root_.connectedComponentIn F x = S i) ∧
      (∀ i, (A.abX (pick i)).aiu = 2 - (residual i : ℤ)) ∧
      ∀ i, residual i = 0 → Nonempty (oG e (S i)) := by
  obtain ⟨s, phi, K, A, H, g, HB, n, pick, S,
    jw, aDI, hK, hAK, hA, _, _, _, hH, _, hg, abw, _, _, _, _,
    hpure, k9, abz, hn, hS, hunion, hdisjoint, aqt, aaW⟩ :=
    he.gbK hN bg0 hB hF hBF cW hFne
  have hAS : A.space ⊆ K.space := SimplicialComplex.zV hAK
  have bfy : InjOn phi N := by
    intro x hx y hy hxy
    have hh : H ⟨x, hx⟩ = H ⟨y, hy⟩ :=
      Subtype.ext ((hH ⟨x, hx⟩).trans (hxy.trans (hH ⟨y, hy⟩).symm))
    exact congrArg Subtype.val (H.injective hh)
  have hgi : InjOn (fun z => (g z : X)) K.space := by
    intro x hx y hy hxy
    have hh : H.symm ⟨x, hx⟩ = H.symm ⟨y, hy⟩ :=
      Subtype.ext ((hg ⟨x, hx⟩).symm.trans (hxy.trans (hg ⟨y, hy⟩)))
    exact congrArg Subtype.val (H.symm.injective hh)
  have yQ (z) (hz : z ∈ A.space) : phi (g z) = z := by
    rw [hg ⟨z, hAS hz⟩, ← hH (H.symm ⟨z, hAS hz⟩), H.apply_symm_apply]
  have hdim (t) (ht : t ∈ A.faces) : t.card ≤ 3 := by
    obtain ⟨u, _, htu, hu⟩ := hpure t ht
    exact (Finset.card_le_card htu).trans_eq hu
  have hr (i : Fin n) : ∃ r : ℕ,
      Nat.card (A.abX (pick i)).vertices +
        Nat.card (Triangle
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + r =
        Nat.card (Edge
          (A.abX (pick i)).lJ.toPreAbstractSimplicialComplex) + 2 := by
    obtain ⟨_, _, _, _, _, _, L, _, _, hcount⟩ :=
      A.klW hA (pick i) hpure k9 abz
    exact ⟨L.card, hcount⟩
  choose residual hr using hr
  refine ⟨s, phi, A, fun z => g z, n, pick, S, residual, jw, bfy, aDI,
    hA, hdim, abw.restrict_finite A hA hAS, hgi.mono hAS, yQ, hn,
    hS, hunion, hdisjoint, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(aqt i).1, (aqt i).2.1,
      (aqt i).2.2.1, (aqt i).2.2.2.1⟩
  · intro i
    exact (A.abX (pick i)).kmI (hr i)
  · intro i hz
    apply aaW i
    simpa only [hz, Nat.add_zero] using hr i
theorem j3.gXZ
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qc X V3} {N B F : Set X}
    (he : j3 e N) (hN : Qe N) (bg0 : N.Nonempty)
    (hB : IsClosed B) (hF : IsClosed F) (hBF : Disjoint B F)
    (cW : frontier N = B ∪ F) (hFne : F.Nonempty) :
    Nonempty (arQ e N F) := by
  classical
  obtain ⟨s, phi, A, g, n, pick, S, residual, hc, hi, hpl, hA, hdim,
    hg, hgi, hinv, hn, hS, hcover, hdis, hcomp, hcount, aaW⟩ :=
    he.acGn hN bg0 hB hF hBF cW hFne
  exact ⟨⟨s, phi, A, g, n, pick, S, residual, hc, hi, hpl, hA, hdim,
    hg, hgi, hinv, hn, hS, hcover, hdis, hcomp, hcount, aaW⟩⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency false
open Set Geometry AbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace PoincareMT.aY.ash
variable {E F : Type*} [Qd E] [Qf ℝ E]
  [FiniteDimensional ℝ E] [Qu E]
  [Qd F] [Qf ℝ F] [FiniteDimensional ℝ F]
theorem acE0
    {V : Type*} [Qu V] (A : PreAbstractSimplicialComplex V)
    (number : V → ℕ) (hconn : (bNt A).Connected)
    (sigma tau : PreAbstractSimplicialComplex.afK.Triangle A → ZMod 2)
    (oO : ∀ t u, t ≠ u → ∀ s : Edge A,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (sigma t + aqM number t.val s.val) +
        (sigma u + aqM number u.val s.val) = 1)
    (kB : ∀ t u, t ≠ u → ∀ s : Edge A,
      s.val ⊆ t.val → s.val ⊆ u.val →
      (tau t + aqM number t.val s.val) +
        (tau u + aqM number u.val s.val) = 1) :
    ∃ c : ZMod 2, ∀ t, sigma t + tau t = c := by
  have u6 {t u} (htu : (bNt A).Adj t u) :
      sigma t + tau t = sigma u + tau u := by
    obtain ⟨hne, s, hst, hsu⟩ := htu
    have hs := oO t u hne s hst hsu
    have ht := kB t u hne s hst hsu
    linear_combination (norm := ring_nf) hs + ht
    simp only [show (2 : ZMod 2) = 0 from rfl, mul_zero, sub_zero]
  have coW {t u} (w : (bNt A).Walk t u) :
      sigma t + tau t = sigma u + tau u := by
    induction w with
    | nil => rfl
    | cons hadj w ih => exact (u6 hadj).trans ih
  obtain ⟨root⟩ := hconn.nonempty
  refine ⟨sigma root + tau root, fun t ↦ ?_⟩
  obtain ⟨w⟩ := hconn.preconnected t root
  exact coW w
end PoincareMT.aY.ash
end
