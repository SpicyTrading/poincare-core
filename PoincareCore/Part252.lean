/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.QuadraticForm.Real
import PoincareCore.Part245
import PoincareCore.Part247
import PoincareCore.Part248
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ContMDiffOn
local notation:max "Qd" => OpenPartialHomeomorph
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => TangentSpace
local notation:max "Qg" => NormedAddCommGroup
local notation:max "Qh" => IsManifold
local notation:max "Qi" => MDifferentiableAt
local notation:max "Qj" => NormedSpace
local notation:max "Qk" => HasDerivAt
local notation:max "Ql" => ContDiffOn
local notation:max "Qm" => ContinuousOn
local notation:max "Qn" => Continuous
local notation:max "Qo" => ConnectedSpace
local notation:max "Qp" => ContMDiff
local notation:max "Qq" => IntervalIntegrable
local notation:max "Qr" => PartialDiffeomorph
local notation:max "Qs" => MeasurableSpace
local notation:max "Qt" => UniqueDiffOn
local notation:max "Qu" => TangentBundle
local notation:max "Qv" => DifferentiableAt
local notation:max "Qw" => ContMDiffAt
local notation:max "Qx" => BorelSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
set_option warningAsError true
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
theorem ueX {n m : ℕ} {M : Type*}
    [Qb M] [Qe (Qa ℝ (Fin n)) M]
    [Qh (𝓡 n) ∞ M] {e : M → Qa ℝ (Fin m)}
    (yA : q6.aKE (n := n) e) (p : M) :
    ∃ (T : Qa ℝ (Fin m) →L[ℝ] Qa ℝ (Fin n))
      (P : Qa ℝ (Fin n) → M),
      P 0 = p ∧ Qw (𝓡 n) (𝓡 n) ∞ P 0 ∧
        (∀ᶠ q in 𝓝 p, P (T (e q - e p)) = q) ∧
        ∀ᶠ y in 𝓝 0, T (e (P y) - e p) = y := by
  obtain ⟨b, hb, T, hT⟩ := yA p
  let c := extChartAt (𝓡 n) b
  have hTp : T (e p) = c p := hT.self_of_nhds
  have hp : p ∈ c.source := hb
  have hcp : c p ∈ c.target := c.map_source hp
  let P : Qa ℝ (Fin n) → M := fun y => c.symm (y + T (e p))
  have hP0 : P 0 = p := by
    simp only [P, zero_add, hTp, c.left_inv hp]
  have hi : Qw (𝓡 n) (𝓡 n) ∞ c.symm (c p) :=
    (contMDiffOn_extChartAt_symm (n := ∞) b).contMDiffAt
      ((isOpen_extChartAt_target b).mem_nhds hcp)
  have hP : Qw (𝓡 n) (𝓡 n) ∞ P 0 := by
    have hi' : Qw (𝓡 n) (𝓡 n) ∞ c.symm (0 + T (e p)) := by
      simpa only [zero_add, hTp] using hi
    exact hi'.comp 0 (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  refine ⟨T, P, hP0, hP, ?_, ?_⟩
  · filter_upwards [hT, (isOpen_extChartAt_source b).mem_nhds hp] with q hq hqs
    change c.symm (T (e q - e p) + T (e p)) = q
    rw [map_sub, sub_add_cancel, hq, c.left_inv hqs]
  · have hlim : Tendsto P (𝓝 0) (𝓝 p) := hP0 ▸ hP.continuousAt
    have htarget : ∀ᶠ y in 𝓝 (0 : Qa ℝ (Fin n)), y + T (e p) ∈ c.target := by
      have hz : 0 + T (e p) ∈ c.target := by simpa only [zero_add, hTp] using hcp
      exact ((continuous_id.add continuous_const).tendsto 0).eventually
        ((isOpen_extChartAt_target b).mem_nhds hz)
    filter_upwards [hlim.eventually hT, htarget] with y hy hyt
    rw [map_sub, hy]
    change c (c.symm (y + T (e p))) - T (e p) = y
    rw [c.right_inv hyt, add_sub_cancel_right]
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n m : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin m)
theorem ov1
    (e : M → E) (he : Qp (𝓡 n) (𝓡 m) 1 e)
    (yA : q6.aKE (n := n) e) :
    ∃ (P : M → E →L[ℝ] E) (K : ℝ), Qn P ∧ 0 ≤ K ∧ (∀ q, ‖P q‖ ≤ K) ∧
      (∀ q w, P q (mfderiv (𝓡 n) (𝓡 m) e q w) = mfderiv (𝓡 n) (𝓡 m) e q w) ∧
      ∀ q w, P q w ∈ range (mfderiv (𝓡 n) (𝓡 m) e q) := by
  classical
  choose U H hU hp hH hfix hrange using umM e he yA
  obtain ⟨rho, jD⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU
    (fun q _ => mem_iUnion.mpr ⟨q, hp q⟩)
  let P : M → E →L[ℝ] E := fun q => ∑ᶠ p, rho p q • H p q
  have hP : Qn P := jD.continuous_finsum_smul hU hH
  have hbounded : Bornology.IsBounded (range P) := (isCompact_range hP).isBounded
  obtain ⟨A, hA⟩ := hbounded.exists_norm_le
  have heval (q : M) (w : E) :
      P q w = ∑ p ∈ rho.finsupport q, rho p q • H p q w := by
    change (∑ᶠ p, rho p q • H p q) w = _
    rw [← rho.sum_finsupport_smul_eq_finsum H]
    simp only [sum_apply, smul_apply]
  have hmem (q p : M) (hp : p ∈ rho.finsupport q) : q ∈ U p :=
    jD p (subset_tsupport _ ((rho.mem_finsupport q).mp hp))
  refine ⟨P, max A 0, hP, le_max_right _ _, ?_, ?_, ?_⟩
  · intro q
    exact (hA _ (mem_range_self q)).trans (le_max_left _ _)
  · intro q w
    erw [heval]
    calc
      _ = ∑ p ∈ rho.finsupport q, rho p q • mfderiv (𝓡 n) (𝓡 m) e q w := by
        apply Finset.sum_congr rfl
        intro p hp
        erw [hfix p q (hmem q p hp) w]
        rfl
      _ = _ := by rw [← Finset.sum_smul, rho.sum_finsupport (mem_univ q), one_smul]
  · intro q w
    rw [heval]
    change (∑ p ∈ rho.finsupport q, rho p q • H p q w) ∈
      (mfderiv (𝓡 n) (𝓡 m) e q).toLinearMap.range
    apply Submodule.sum_mem
    intro p hp
    exact Submodule.smul_mem _ _ (hrange p q (hmem q p hp) w)
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem umN (q : M) (w : Qf (𝓡 n) q) :
    ∃ f : aW → M, Qp (𝓡 2) (𝓡 n) 1 f ∧ f 0 = q ∧
      mfderiv (𝓡 2) (𝓡 n) f 0 (EuclideanSpace.basisFun (Fin 2) ℝ 0) = w := by
  let c := chartAt (Qa ℝ (Fin n)) q
  have hq : q ∈ c.source := mem_chart_source _ q
  have hc : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_chart q
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hq))
  let a : Qa ℝ (Fin n) := mfderiv (𝓡 n) (𝓡 n) c q w
  let delta := r / (2 * (‖a‖ + 1))
  have hdelta : 0 < delta := div_pos hr (by positivity)
  have cQ : delta * ‖a‖ < r := by
    dsimp only [delta]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖a‖ + 1))]
    nlinarith [norm_nonneg a]
  let F : aW → Qa ℝ (Fin n) :=
    fun z => c q + (delta * Real.sin (z 0 / delta)) • a
  have hF0 : F 0 = c q := by simp [F]
  have hF : ContDiff ℝ 1 F := by
    dsimp only [F]
    fun_prop
  have hFt (z : aW) : F z ∈ c.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    calc
      ‖F z - c q‖ = delta * |Real.sin (z 0 / delta)| * ‖a‖ := by
        simp only [F, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_pos hdelta]
      _ ≤ delta * ‖a‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hdelta.le (Real.abs_sin_le_one _)) (norm_nonneg _)
      _ < r := cQ
  have hs : HasFDerivAt (fun z : aW => delta * Real.sin (z 0 / delta))
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have hlin := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := (0 : aW))
    have h := (hlin.mul_const delta⁻¹).sin.const_mul delta
    simpa [div_eq_mul_inv, hdelta.ne'] using h
  have hDF : HasFDerivAt F ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight a) 0 :=
    (hs.smul_const a).const_add (c q)
  let f := c.symm ∘ F
  have hf : Qp (𝓡 2) (𝓡 n) 1 f :=
    (contMDiffOn_chart_symm : Qc (𝓡 n) (𝓡 n) 1 c.symm c.target).comp_contMDiff
      (contMDiff_iff_contDiff.mpr hF) hFt
  refine ⟨f, hf, ?_, ?_⟩
  · change c.symm (F 0) = q
    rw [hF0, c.left_inv hq]
  · have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 n) (I'' := 𝓡 n) 0
      (hc.mdifferentiableAt_symm (hFt 0)) hDF.differentiableAt.mdifferentiableAt
    change mfderiv (𝓡 2) (𝓡 n) (c.symm ∘ F) 0 _ = w
    rw [hcomp, mfderiv_eq_fderiv, hDF.fderiv, hF0]
    have hid := congrArg (fun T => T w) (hc.symm_comp_deriv hq)
    erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    have hb : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) = 1 := by simp
    erw [hb, one_smul]
    change mfderiv (𝓡 n) (𝓡 n) c.symm (c q) a = w at hid
    exact hid
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Cover" => ℝ × ℝ
theorem h7p {z : Cover} (hz : z.1 ≠ 0) :
    (fderiv ℝ afM z).IsInvertible := by
  let A := fderiv ℝ afM z
  let a : Plane := A (1, 0)
  let b : Plane := A (0, 1)
  have hdet : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    have h := k79 z.1 z.2
    change a 0 * b 1 - a 1 * b 0 = 2 * Real.pi * z.1 at h
    rw [h]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hz
  have hinj : Function.Injective A := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change A v = 0 at hv
    have hsplit : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    have h0 : a 0 * v.1 + b 0 * v.2 = 0 := by
      have h := congrArg (fun p : Plane => p 0) hv
      rw [hsplit, map_add, map_smul, map_smul] at h
      simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply, mul_comm] using h
    have h1 : a 1 * v.1 + b 1 * v.2 = 0 := by
      have h := congrArg (fun p : Plane => p 1) hv
      rw [hsplit, map_add, map_smul, map_smul] at h
      simpa only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.zero_apply, mul_comm] using h
    have hv0 : v.1 = 0 := by
      have hmul : (a 0 * b 1 - a 1 * b 0) * v.1 = 0 := by
        linear_combination b 1 * h0 - b 0 * h1
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    have hv1 : v.2 = 0 := by
      have hmul : (a 0 * b 1 - a 1 * b 0) * v.2 = 0 := by
        linear_combination a 0 * h1 - a 1 * h0
      exact (mul_eq_zero.mp hmul).resolve_left hdet
    exact Prod.ext hv0 hv1
  have hdim : Module.finrank ℝ Cover = Module.finrank ℝ Plane := by simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    rfl⟩
theorem oxr {z : Cover} (hz : z.1 ≠ 0) :
    map afM (𝓝 z) = 𝓝 (afM z) := by
  obtain ⟨A, hA⟩ := h7p hz
  have hstrict := (bfx.contDiffAt (x := z)).hasStrictFDerivAt (by simp)
  rw [← hA] at hstrict
  exact hstrict.map_nhds_eq_of_equiv
theorem ulY {z : Cover} (hz : z.1 ≠ 0) :
    Tendsto afM (𝓝[≠] z) (𝓝[≠] afM z) := by
  obtain ⟨A, hA⟩ := h7p hz
  have hD : HasFDerivAt afM (A : Cover →L[ℝ] Plane) z := by
    rw [hA]
    exact (bfx.differentiable (by simp) z).hasFDerivAt
  exact hD.tendsto_nhdsNE ⟨_, A.antilipschitz⟩
end PoincareMT.agK
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem ulW {d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : MemLp d 2 (volume.restrict (Ioc a b))) :
    (∫ t in a..b, d t) ^ 2 ≤ (b - a) * ∫ t in a..b, (d t) ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hdi : IntegrableOn d (Ioc a b) := hd.integrable (by norm_num)
  have hd2 : IntegrableOn (fun t => (d t) ^ 2) (Ioc a b) := hd.integrable_sq
  let L := b - a
  let J := ∫ t in Ioc a b, d t
  have hL : 0 < L := sub_pos.mpr hab
  have hconst : IntegrableOn (fun _ : ℝ => J ^ 2) (Ioc a b) := integrable_const _
  have hnon : 0 ≤ ∫ t in Ioc a b, (L * d t - J) ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hfun : (fun t : ℝ => (L * d t - J) ^ 2) =
      (fun t => L ^ 2 * (d t) ^ 2 - (2 * L * J) * d t + J ^ 2) := by
    funext t
    ring
  rw [hfun] at hnon
  erw [integral_add ((hd2.const_mul (L ^ 2)).sub (hdi.const_mul (2 * L * J))) hconst,
    integral_sub (hd2.const_mul (L ^ 2)) (hdi.const_mul (2 * L * J)), integral_const_mul,
    integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hab.le,
    smul_eq_mul] at hnon
  have ad7 : 0 ≤ L * (L * (∫ t in Ioc a b, (d t) ^ 2) - J ^ 2) := by
    dsimp only [J, L] at hnon ⊢
    nlinarith
  have hbound := nonneg_of_mul_nonneg_right ad7 hL
  rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le]
  exact sub_nonneg.mp hbound
theorem oxq {f d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : Qm f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, Qk f (d t) t)
    (hLp : MemLp d 2 (volume.restrict (Ioc a b))) :
    (f b - f a) ^ 2 ≤ (b - a) * ∫ t in a..b, (d t) ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  have hi : Qq d volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr (hLp.integrable (by norm_num))
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc hd hi]
  exact ulW hab hLp
theorem ujt {H : Plane → ℝ} (hHc : Qn H)
    (hHs : Qc (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (t : ℝ) {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2)
    (hLp : MemLp (fun s => fderiv ℝ (H ∘ afM) (s, t) (1, 0)) 2
      (volume.restrict (Ioc 1 r))) :
    H (afM (r, t)) ^ 2 ≤ (r - 1) *
      ∫ s in (1 : ℝ)..r, (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) ^ 2 := by
  have hs := eq9 hHs
  have hd (s : ℝ) (hsr : s ∈ Ioo (1 : ℝ) r) :
      Qk (fun a : ℝ => H (afM (a, t)))
        (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) s := by
    have hz : (s, t) ∈ ajY := ⟨hsr.1, hsr.2.trans hr.2⟩
    have h := ((hs.contDiffAt (bO2.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    simpa only [Function.comp_def, id_eq] using! h
  have hc : Qn (fun a : ℝ => H (afM (a, t))) :=
    hHc.comp (bfx.continuous.comp (continuous_id.prodMk continuous_const))
  have h := oxq hr.1 hc.continuousOn hd hLp
  have hzero : H (afM (1, t)) = 0 := hinner _ (by
    change ‖bvw 1 t‖ = 1
    rw [csN, abs_one])
  simpa only [hzero, sub_zero] using h
theorem uju {H : Plane → ℝ} (hHc : Qn H)
    (hHs : Qc (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (t : ℝ) {r : ℝ} (hr : r ∈ Ioo (1 : ℝ) 2)
    (hLp : MemLp (fun s => fderiv ℝ (H ∘ afM) (s, t) (1, 0)) 2
      (volume.restrict (Ioc r 2))) :
    (1 - H (afM (r, t))) ^ 2 ≤ (2 - r) *
      ∫ s in r..(2 : ℝ), (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) ^ 2 := by
  have hs := eq9 hHs
  have hd (s : ℝ) (hsr : s ∈ Ioo r (2 : ℝ)) :
      Qk (fun a : ℝ => H (afM (a, t)))
        (fderiv ℝ (H ∘ afM) (s, t) (1, 0)) s := by
    have hz : (s, t) ∈ ajY := ⟨hr.1.trans hsr.1, hsr.2⟩
    have h := ((hs.contDiffAt (bO2.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    simpa only [Function.comp_def, id_eq] using! h
  have hc : Qn (fun a : ℝ => H (afM (a, t))) :=
    hHc.comp (bfx.continuous.comp (continuous_id.prodMk continuous_const))
  have h := oxq hr.2 hc.continuousOn hd hLp
  have hone : H (afM (2, t)) = 1 := o9 _ (by
    change ‖bvw 2 t‖ = 2
    rw [csN]
    norm_num)
  simpa only [hone] using h
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
noncomputable def b91 {g : RiemannianMetric n M}
    (D : aO g) (f : aW → M) (z : aW) :
    Qf (𝓡 n) (f z) :=
  ∑ i : Fin 2, adf D
    (fun r => f (z + r • EuclideanSpace.basisFun (Fin 2) ℝ i))
    (fun r => mfderiv (𝓡 2) (𝓡 n) f (z + r • EuclideanSpace.basisFun (Fin 2) ℝ i)
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) 0
noncomputable def d5V (g : RiemannianMetric n M)
    (u : ℝ → aW → M) (t : ℝ) (i : Fin 2) (z : aW) : ℝ :=
  g.inner (u t z) (jV (fun s => u s z) t)
    (mfderiv (𝓡 2) (𝓡 n) (u t) z (EuclideanSpace.basisFun (Fin 2) ℝ i))
variable {a b : ℝ} (F : bY n M (Icc a b))
set_option maxHeartbeats 1500000 in
theorem tRg
    (u : ℝ → aW → M) {U : Set (ℝ × aW)} (hU : IsOpen U)
    (hu : Qc ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ (Function.uncurry u) U)
    {t : ℝ} {z : aW} (htz : (t, z) ∈ U) (c : ℝ)
    (abP : xZ (F.metric t) (u t) z = c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    fdC F u t z =
      (∑ i : Fin 2, deriv (fun r : ℝ => d5V (F.metric t) u t i
        (z + r • EuclideanSpace.basisFun (Fin 2) ℝ i)) 0) -
      (F.metric t).inner (u t z) (jV (fun s => u s z) t)
        (b91 (F.connection t) (u t) z) := by
  let v : Fin 2 → aW := EuclideanSpace.basisFun (Fin 2) ℝ
  let V : (w : aW) → Qf (𝓡 n) (u t w) :=
    fun w => jV (fun s => u s w) t
  let e : (w : aW) → Fin 2 → Qf (𝓡 n) (u t w) :=
    fun w i => mfderiv (𝓡 2) (𝓡 n) (u t) w (v i)
  let A : Fin 2 → Qf (𝓡 n) (u t z) := fun i =>
    adf (F.connection t) (fun s => u s z)
      (fun s => mfderiv (𝓡 2) (𝓡 n) (u s) z (v i)) t
  let L : Fin 2 → Qf (𝓡 n) (u t z) := fun i =>
    adf (F.connection t) (fun r => u t (z + r • v i))
      (fun r => e (z + r • v i) i) 0
  have aox := (hu (t, z) htz).contMDiffAt (hU.mem_nhds htz)
  have hf : Qw (𝓡 2) (𝓡 n) ∞ (u t) z :=
    aox.comp z (contMDiffAt_const.prodMk contMDiffAt_id)
  have hV : Qi (𝓡 2) ((𝓡 n).prod (𝓡 n))
      (fun w => (⟨u t w, V w⟩ : Qu (𝓡 n) M)) z :=
    (olu u (aox.of_le (by decide))).mdifferentiableAt
      (by decide)
  have he (i : Fin 2) : Qi (𝓡 2) ((𝓡 n).prod (𝓡 n))
      (fun w => (⟨u t w, e w i⟩ : Qu (𝓡 n) M)) z :=
    (RiemannianMetric.ceO hf (v i)).mdifferentiableAt (by simp)
  have hpair (i : Fin 2) :
      deriv (fun r : ℝ => d5V (F.metric t) u t i (z + r • v i)) 0 =
        (F.metric t).inner (u t z) (A i) (e z i) +
          (F.metric t).inner (u t z) (V z) (L i) := by
    have w8 : Qi (𝓘(ℝ, ℝ)) (𝓡 2)
        (fun r : ℝ => z + r • v i) 0 :=
      ((differentiableAt_const z).add (differentiableAt_id.smul_const (v i))).mdifferentiableAt
    have hf' : Qi (𝓡 2) (𝓡 n) (u t) (z + (0 : ℝ) • v i) := by
      simpa only [zero_smul, add_zero] using hf.mdifferentiableAt (by simp)
    have hV' : Qi (𝓡 2) ((𝓡 n).prod (𝓡 n))
        (fun w => (⟨u t w, V w⟩ : Qu (𝓡 n) M)) (z + (0 : ℝ) • v i) := by
      simpa only [zero_smul, add_zero] using hV
    have he' : Qi (𝓡 2) ((𝓡 n).prod (𝓡 n))
        (fun w => (⟨u t w, e w i⟩ : Qu (𝓡 n) M)) (z + (0 : ℝ) • v i) := by
      simpa only [zero_smul, add_zero] using he i
    have h := oY.bSs (F.connection t)
      (hf'.comp 0 w8) (hV'.comp 0 w8) (he'.comp 0 w8)
    have hcomm := ok6 (F.connection t) u hU hu htz (v i)
    have hpoint : z + (0 : ℝ) • v i = z := by simp
    have hd := h.deriv
    dsimp only [Function.comp_def] at hd
    rw [hpoint] at hd
    simpa only [← hcomm, d5V, V, e, A, L, v] using hd
  rw [k2E F u t z c abP]
  change (∑ i, (F.metric t).inner (u t z) (A i) (e z i)) =
    (∑ i, deriv (fun r : ℝ => d5V (F.metric t) u t i (z + r • v i)) 0) -
      (F.metric t).inner (u t z) (V z) (∑ i, L i)
  simp only [hpair, Finset.sum_add_distrib, map_sum]
  ring
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option synthInstance.maxHeartbeats 400000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qs M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M] {K : oz n M}
theorem yDQ (S : afq K)
    (P : agf K) (j k : ℕ) :
    (S.ar9 P j).apv.subsequence k ≤
      (S.ar9 P (j + 1)).apv.subsequence k := by
  change (S.ar9 P j).apv.subsequence k ≤
    (S.f0L P j (S.ar9 P j)).next.apv.subsequence k
  rw [(S.f0L P j (S.ar9 P j)).p49]
  exact (S.ar9 P j).apv.ahP.monotone
    ((S.f0L P j (S.ar9 P j)).p5a.id_le k)
theorem yDF (S : afq K)
    (P : agf K) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    StrictMono (fun j => (S.ar9 P j).apv.subsequence (σ j)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  exact ((S.ar9 P j).apv.ahP
    (hσ (Nat.lt_succ_self j))).trans_le (S.yDQ P j (σ (j + 1)))
theorem yDq (S : afq K)
    (P : agf K)
    (T : (S.ar9 P 0).apv.f9.mdh) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ j, S.blv P j ''
        closure ((S.ar9 P 0).apv.exhaustion j) ⊆
          (S.ar9 P j).apv.exhaustion (σ j)) ∧
      ∀ i m r, TendstoUniformlyOn
        (fun j => iteratedFDeriv ℝ r (S.eyG P (T.center i) j (σ j)))
        (iteratedFDeriv ℝ r (fun z : ℝ × Qa ℝ (Fin n) =>
          ((S.drq P).metric z.1).c7
            (extChartAt (𝓡 n) (T.center i)).symm z.2)) atTop (T.compact i m) := by
  classical
  let A (i j : ℕ) : Set (ℝ × Qa ℝ (Fin n)) :=
    if T.compact i.unpair.1 i.unpair.2.unpair.1 ⊆ cia j ×ˢ
        (extChartAt (𝓡 n) (T.center i.unpair.1)).target
      then T.compact i.unpair.1 i.unpair.2.unpair.1 else ∅
  have f0M (i : ℕ) : Monotone (A i) := by
    intro j k hjk
    dsimp only [A]
    split_ifs with hj hk hk
    · exact Subset.rfl
    · exact False.elim (hk (hj.trans (prod_mono (jZ6 hjk) Subset.rfl)))
    · exact empty_subset _
    · exact Subset.rfl
  have hAcompact (i j : ℕ) : IsCompact (A i j) := by
    dsimp only [A]
    split_ifs
    · exact T.isCompact _ _
    · exact isCompact_empty
  have yDR (i j : ℕ) : A i j ⊆ cia j ×ˢ
      (extChartAt (𝓡 n) (T.center i.unpair.1)).target := by
    dsimp only [A]
    split_ifs with h
    · exact h
    · exact empty_subset _
  let side (j k : ℕ) := S.blv P j ''
    closure ((S.ar9 P 0).apv.exhaustion j) ⊆
      (S.ar9 P j).apv.exhaustion k
  have kH (j : ℕ) : ∀ᶠ k in atTop, side j k := by
    obtain ⟨s, hs⟩ := (S.ar9 P j).apv.aoZ
      (((S.ar9 P 0).apv.aWt j).image
        (S.blv P j).continuous)
    filter_upwards [eventually_ge_atTop s] with k hk
    exact hs.trans ((S.ar9 P j).apv.auQ hk)
  obtain ⟨σ, hσ, yDS, yDT⟩ := Poincare.p5b
    (fun i j k => iteratedFDeriv ℝ i.unpair.2.unpair.2
      (S.eyG P (T.center i.unpair.1) j k))
    (fun i => iteratedFDeriv ℝ i.unpair.2.unpair.2
      (fun z : ℝ × Qa ℝ (Fin n) =>
        ((S.drq P).metric z.1).c7
          (extChartAt (𝓡 n) (T.center i.unpair.1)).symm z.2))
    A f0M (fun j i _ => S.yDC P j
      (T.center i.unpair.1) i.unpair.2.unpair.2 (hAcompact i j) (yDR i j)) kH
  refine ⟨σ, hσ, yDS, fun i m r => ?_⟩
  obtain ⟨l, hl⟩ := yDU
    ((T.isCompact i m).image continuous_fst)
    (by rintro t ⟨z, hz, rfl⟩; exact (T.subset i m hz).1)
  have hdom : T.compact i m ⊆ cia l ×ˢ
      (extChartAt (𝓡 n) (T.center i)).target :=
    fun z hz => ⟨hl (mem_image_of_mem _ hz), (T.subset i m hz).2⟩
  have hh := yDT (Nat.pair i (Nat.pair m r)) l
  have hr : (Nat.unpair (Nat.unpair (Nat.pair i (Nat.pair m r))).2).2 = r := by simp
  rw [hr] at hh
  simpa only [A, Nat.unpair_pair, if_pos hdom] using hh
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.afq
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space bY.aK7 bY.aK8
  bY.aK9 bY.bsl
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qs M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M] {K : oz n M}
noncomputable def yDs (S : afq K) (k : ℕ) :
    bY n (a4G (n := n) (M := M)).carrier (Iio 1) :=
  (S.rescaling k).flow.shrink.translate (-1)
    (by rintro t ⟨s, hs, rfl⟩; change s + -1 < 0; change s < 1 at hs; linarith)
    ordConnected_Iio ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩
noncomputable def mdd (S : afq K)
    (P : agf K) (j k : ℕ) :
    (a4G (n := n) (M := M)).carrier →
      (S.ar9 P 0).apv.f9.carrier :=
  fun y => (S.blv P j).symm
    ((((S.ar9 P j).apv.embedding k).inverse (0, y)).2)
theorem mdc (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    Qw (𝓡 n) (𝓡 n) ∞ (S.dF4 P j k) x := by
  exact (((S.ar9 P j).apv.embedding k).aVQ
    ((S.ar9 P j).apv.ae9 k)
    (S.fps P j).aTF hx).comp x
      (S.blv P j).contMDiff.contMDiffAt
theorem yDy (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    S.mdd P j k (S.dF4 P j k x) = x := by
  let G := (S.ar9 P j).apv
  let e := S.blv P j
  have hpair : (G.embedding k).toFun (0, e x) = (0, S.dF4 P j k x) :=
    Prod.ext ((G.embedding k).bv0 0 (e x)) rfl
  have hleft := congrArg Prod.snd
    ((G.embedding k).tA (0, e x) ⟨(S.fps P j).aTF, hx⟩)
  rw [hpair] at hleft
  change e.symm (((G.embedding k).inverse (0, S.dF4 P j k x)).2) = x
  rw [hleft, e.symm_apply_apply]
theorem yDz (S : afq K)
    (P : agf K) (j k : ℕ)
    {x : (S.ar9 P 0).apv.f9.carrier}
    (hx : S.blv P j x ∈
      (S.ar9 P j).apv.exhaustion k) :
    Qw (𝓡 n) (𝓡 n) ∞ (S.mdd P j k)
      (S.dF4 P j k x) := by
  exact (S.blv P j).symm.contMDiff.contMDiffAt.comp _
    (((S.ar9 P j).apv.embedding k).cBx
      ((S.ar9 P j).apv.ae9 k)
      (S.fps P j).aTF hx)
theorem yDA (S : afq K)
    (P : agf K) (j k : ℕ) :
    S.dF4 P j k (S.ar9 P 0).apv.m4.base =
      equivShrink M (S.base ((S.ar9 P j).apv.subsequence k)) := by
  dsimp only [dF4]
  rw [S.yDu P j]
  exact congrArg Prod.snd ((S.ar9 P j).apv.ay7 k)
end PoincareMT.afq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.ahf
attribute [local instance] d5.topologicalSpace d5.chartedSpace
  d5.isManifold d5.t3Space d5.measurableSpace d5.borelSpace
  d5.abd
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qs M] [Qx M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qo M]
  {K : oz n M} {S : afq K}
theorem yBY
    (G : ahf S) (P : agf K)
    {l : G.limit.carrier.carrier × ℝ → ℝ}
    (hlim : TendstoLocallyUniformlyOn (fun k z => G.aA5 k z.1 z.2)
      l atTop (univ ×ˢ Ioi (0 : ℝ))) :
    ∃ V : ℝ, 0 ≤ V ∧ V < bFY n ∧ ∀ τ : ℝ, 0 < τ →
      (∫⁻ x, ENNReal.ofReal (τ ^ (-(n : ℝ) / 2) * Real.exp (-l (x, τ)))
        ∂m7 (G.limit.flow.metric (-τ))) = ENNReal.ofReal V := by
  obtain ⟨V, hV0, hVE, bE9⟩ := yz5 S P
  refine ⟨V, hV0, hVE, fun τ hτ => ?_⟩
  rw [auP]
  have p4I := (bE9 τ hτ).comp G.ahP.tendsto_atTop
  exact le_antisymm (G.yBV P hlim hτ p4I)
    (G.yBX P hlim hτ p4I)
end PoincareMT.ahf
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
namespace an6
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qo M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem cve (L : an6 F T iE)
    {τ : ℝ} (hτ : 0 < τ) (aaJ : τ ≤ iE) (p q : M)
    (path : adA F T 0 τ) (hp : path.curve 0 = p) (hq : path.curve τ = q) :
    aat F T p q τ ≤ ag4 F T 0 τ path.curve / (2 * Real.sqrt τ) := by
  obtain ⟨minimal, hm0, hmτ, hm, hvalue⟩ := L.c0N τ hτ aaJ p q
  rw [hvalue]
  exact div_le_div_of_nonneg_right (hm path (hp.trans hm0.symm) (hq.trans hmτ.symm))
    (by positivity)
end an6
namespace aaE.aun
variable {n : ℕ} {M : Type u} [MetricSpace M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [Qo M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ}
theorem yyS
    (L : an6 F T iE) {τ : ℝ} (hτ : 0 < τ) (aaJ : τ ≤ iE)
    (hT : T ∈ J) (wL : ∀ r ∈ Icc 0 τ, T - r ∈ J)
    {m : ℕ} (t : Fin (m + 1) → ℝ) (ht : Monotone t)
    (hta : t 0 = 0) (htb : t (Fin.last m) = Real.sqrt τ)
    (aoS : Qm (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc 0 (Real.sqrt τ) ×ˢ univ))
    (γ : ℝ → M) (β : Fin m → ℝ → M)
    (hβ : ∀ i, Qm (β i) (Icc (t i.castSucc) (t i.succ)))
    (hβa : ∀ i, β i (t i.castSucc) = γ (t i.castSucc))
    (hβb : ∀ i, β i (t i.succ) = γ (t i.succ))
    (x : Fin m → M)
    (hsrc : ∀ i, MapsTo (β i) (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin n)) (x i)).source)
    (w : ∀ i : Fin m, aKq (Qa ℝ (Fin n)) (t i.castSucc) (t i.succ))
    (anz : ∀ i s, s ∈ Icc (t i.castSucc) (t i.succ) →
      extChartAt (𝓡 n) (x i) (β i s) = extChartAt (𝓡 n) (x i) (β i (t i.castSucc)) +
        ∫ r in t i.castSucc..s, w i r) :
    2 * Real.sqrt τ * aat F T (γ 0) (γ (Real.sqrt τ)) τ ≤
      ∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) (β i) (w i) := by
  have htime (s : ℝ) (hs : s ∈ Icc (t 0) (t (Fin.last m))) : T - s ^ 2 ∈ J := by
    rw [hta, htb] at hs
    exact wL _ ⟨sq_nonneg _, (Real.le_sqrt hs.1 hτ.le).mp hs.2⟩
  have fEF : Qm (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc (t 0) (t (Fin.last m)) ×ˢ univ) := by
    simpa only [hta, htb] using aoS
  obtain ⟨α, hα, _, hlim⟩ := jZJ F T t ht htime
    fEF γ β hβ hβa hβb x hsrc w anz
  have hcont (k : ℕ) : Qm (α k) (Icc (Real.sqrt 0) (Real.sqrt τ)) :=
    (hα k).1.continuous.continuousOn
  have hreg (k : ℕ) : Qc (𝓘(ℝ, ℝ)) (𝓡 n) 1 (α k)
      (Ioo (Real.sqrt 0) (Real.sqrt τ)) := ((hα k).1.of_le (by simp)).contMDiffOn
  have hint (k : ℕ) : Qq (axb F T (α k)) volume
      (Real.sqrt 0) (Real.sqrt τ) := by
    simpa only [hta, htb, Real.sqrt_zero] using (hα k).2.2.2
  let paths : ℕ → adA F T 0 τ := fun k =>
    dFj F T 0 τ le_rfl hτ hT wL (α k) (hcont k) (hreg k) (hint k)
  have hstart (k : ℕ) : (paths k).curve 0 = γ 0 := by
    change α k (Real.sqrt 0) = γ 0
    simpa only [Real.sqrt_zero, hta] using (hα k).2.1
  have j6 (k : ℕ) : (paths k).curve τ = γ (Real.sqrt τ) := by
    change α k (Real.sqrt τ) = γ (Real.sqrt τ)
    simpa only [htb] using (hα k).2.2.1
  have afT (k : ℕ) : ag4 F T 0 τ (paths k).curve =
      ∫ s in t 0..t (Fin.last m), axb F T (α k) s := by
    rw [fnH]
    simp only [hta, htb, Real.sqrt_zero]
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  have h := (le_div_iff₀ (show 0 < 2 * Real.sqrt τ by positivity)).mp
    (L.cve hτ aaJ _ _ (paths k) (hstart k) (j6 k))
  simpa only [afT, mul_comm] using h
theorem yyT
    (L : an6 F T iE) {τ c : ℝ}
    (hτ : 0 < τ) (aaJ : τ ≤ iE) (hc : c ∈ Icc 0 (Real.sqrt τ))
    (hT : T ∈ J) (wL : ∀ r ∈ Icc 0 τ, T - r ∈ J)
    (aoS : Qm (fun z : ℝ × M =>
      2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2)
      (Icc 0 (Real.sqrt τ) ×ˢ univ))
    (γ α β : ℝ → M) (hγ : Qn γ)
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hIU : Icc 0 c ⊆ U) (hIV : Icc c (Real.sqrt τ) ⊆ V)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hβ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ β V)
    (hleft : EqOn γ α (Icc 0 c)) (hright : EqOn γ β (Icc c (Real.sqrt τ))) :
    2 * Real.sqrt τ * aat F T (γ 0) (γ (Real.sqrt τ)) τ ≤
      (∫ s in 0..c, axb F T α s) +
        ∫ s in c..Real.sqrt τ, axb F T β s := by
  classical
  let R : Set (ℝ × ℝ) := {ab | ab.1 ≤ ab.2 ∧
    ∃ x : M, ∃ w : aKq (Qa ℝ (Fin n)) ab.1 ab.2,
      MapsTo γ (Icc ab.1 ab.2) (chartAt (Qa ℝ (Fin n)) x).source ∧
      (∀ s ∈ Icc ab.1 ab.2,
        extChartAt (𝓡 n) x (γ s) = extChartAt (𝓡 n) x (γ ab.1) +
          ∫ r in ab.1..s, w r) ∧
      Qc (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Ioo ab.1 ab.2)}
  have partition {a b : ℝ} (hab : a ≤ b) (δ : ℝ → M) {W : Set ℝ}
      (hW : IsOpen W) (hIW : Icc a b ⊆ W)
      (hδ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ δ W)
      (heq : EqOn γ δ (Icc a b)) :
      ∃ p : RelSeries R, p.head = a ∧ p.last = b := by
    obtain ⟨m, t, x, w, ht, hta, htb, hsrc, hw⟩ :=
      p3d hab δ γ hγ hW hIW hδ heq
    refine ⟨⟨m, t, ?_⟩, hta, htb⟩
    intro i
    refine ⟨ht (Fin.castSucc_le_succ i), x i, w i, hsrc i, hw i, ?_⟩
    have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Icc a b := by
      rw [← hta, ← htb]
      exact Ioo_subset_Icc_self.trans
        (Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _)))
    exact ((hδ.of_le (by simp)).mono (hsub.trans hIW)).congr
      (fun s hs => heq (hsub hs))
  obtain ⟨p, hp0, hpc⟩ := partition hc.1 α hU hIU hα hleft
  obtain ⟨q, hqc, hqb⟩ := partition hc.2 β hV hIV hβ hright
  have hpq : p.last = q.head := hpc.trans hqc.symm
  let r := p.smash q hpq
  let t : Fin (r.length + 1) → ℝ := r
  have ht : Monotone t := Fin.monotone_iff_le_succ.mpr (fun i => (r.step i).1)
  have hta : t 0 = 0 := by
    change r.head = 0
    simpa only [r, RelSeries.head_smash] using hp0
  have htb : t (Fin.last r.length) = Real.sqrt τ := by
    change r.last = Real.sqrt τ
    simpa only [r, RelSeries.last_smash] using hqb
  choose x w hsrc hw hreg using fun i : Fin r.length => (r.step i).2
  have acW (i : Fin r.length) : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  have hsub (i : Fin r.length) : Icc (t i.castSucc) (t i.succ) ⊆ Icc 0 (Real.sqrt τ) := by
    rw [← hta, ← htb]
    exact Icc_subset_Icc (ht (Fin.zero_le _)) (ht (Fin.le_last _))
  have htime (i : Fin r.length) (s : ℝ) (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      T - s ^ 2 ∈ J :=
    wL _ ⟨sq_nonneg _, (Real.le_sqrt (hsub i hs).1 hτ.le).mp (hsub i hs).2⟩
  have abx (i : Fin r.length) :
      (w i : ℝ → Qa ℝ (Fin n)) =ᵐ[volume.restrict (Icc (t i.castSucc) (t i.succ))]
        deriv ((extChartAt (𝓡 n) (x i)) ∘ γ) := by
    filter_upwards [mb7 (acW i)
      ((extChartAt (𝓡 n) (x i)) ∘ γ) (w i) (hw i)] with s hs
    exact hs.deriv.symm
  have aQh (i : Fin r.length) : Qm
      (fun s => 2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (γ s))
      (Icc (t i.castSucc) (t i.succ)) :=
    aoS.comp (continuousOn_id.prodMk hγ.continuousOn)
      (fun s hs => ⟨hsub i hs, mem_univ _⟩)
  have hint (i : Fin r.length) :
      Qq (axb F T γ) volume (t i.castSucc) (t i.succ) :=
    gKU F T (acW i) (x i) γ hγ.continuousOn (hreg i)
      (hsrc i) (htime i) (aQh i) (w i) (abx i)
  obtain ⟨ahv, hsum⟩ := dd7 t (axb F T γ) hint
  have hsum' : (∑ i, a9q F T (x i) (t i.castSucc) (t i.succ) γ (w i)) =
      ∫ s in 0..Real.sqrt τ, axb F T γ s := by
    calc
      _ = ∑ i : Fin r.length,
          ∫ s in t i.castSucc..t i.succ, axb F T γ s := by
        apply Finset.sum_congr rfl
        intro i _
        exact eWB F T (acW i) (x i) γ (hreg i) (hsrc i)
          (aQh i) (hint i) (w i) (abx i)
      _ = _ := by simpa only [hta, htb] using hsum
  have hbound := yyS L hτ aaJ hT wL t ht hta htb
    aoS γ (fun _ => γ) (fun _ => hγ.continuousOn) (fun _ => rfl) (fun _ => rfl)
    x hsrc w hw
  rw [hsum'] at hbound
  have hint' : Qq (axb F T γ) volume 0 (Real.sqrt τ) := by
    simpa only [hta, htb] using ahv
  have yyU : Qq (axb F T γ) volume 0 c := by
    apply hint'.mono_set
    rw [uIcc_of_le hc.1, uIcc_of_le (Real.sqrt_nonneg τ)]
    exact Icc_subset_Icc le_rfl hc.2
  have yyV : Qq (axb F T γ) volume c (Real.sqrt τ) := by
    apply hint'.mono_set
    rw [uIcc_of_le hc.2, uIcc_of_le (Real.sqrt_nonneg τ)]
    exact Icc_subset_Icc hc.1 le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals yyU yyV] at hbound
  convert hbound using 1
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le hc.1
    intro s hs
    apply gKV
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun v hv => (hleft (Ioo_subset_Icc_self hv)).symm)
  · apply intervalIntegral.integral_congr_Ioo_of_le hc.2
    intro s hs
    apply gKV
    exact eventually_of_mem (isOpen_Ioo.mem_nhds hs)
      (fun v hv => (hright (Ioo_subset_Icc_self hv)).symm)
end aaE.aun
end PoincareMT
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology Filter
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem h6v [T2Space M]
    (F : bY n M J) (p : M) :
    Ql ℝ ∞
      (fun z : ℝ × Qa ℝ (Fin n) =>
        aaH.axl (F.connection z.1)
          (chartAt (Qa ℝ (Fin n)) p) z.2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) p).target) := by
  let E := Qa ℝ (Fin n)
  let : Qg (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qj ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let : Qg (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
  let : Qj ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
  let e := chartAt E p
  have he : Qc (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  rw [contDiffOn_clm_apply]
  intro u
  rw [contDiffOn_clm_apply]
  intro v
  apply (contDiffOn_piLp 2).mpr
  intro i
  let L : (z : ℝ × M) → Qf (𝓡 n) z.2 →L[ℝ] ℝ := fun z =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i).comp
      (mfderiv (𝓡 n) (𝓡 n) e z.2)
  have hL : ∀ (V : Set M), IsOpen V → V ⊆ e.source →
      ∀ (Z : (y : M) → Qf (𝓡 n) y),
        Qc (𝓡 n) (𝓡 n).tangent ∞ (T% Z) V →
        Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
          (fun z : ℝ × M => L z (Z z.2)) (J ×ˢ V) := by
    intro V hV hVU Z hZ
    have hs : Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => aaH.bWS e i z.2) (J ×ˢ V) :=
      ((aaH.fML he i).mono hVU).comp contMDiffOn_snd
        (fun z hz => hz.2)
    apply (aaH.cf2 hV hs hZ).congr
    intro z hz
    change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
      (mfderiv (𝓡 n) (𝓡 n) e z.2 (Z z.2)) =
      mvfderiv (𝓡 n) (aaH.bWS e i) z.2 (Z z.2)
    exact (aaH.ffS he (hVU hz.2) i (Z z.2)).symm
  have hconn := aaH.lhT F e.open_source L hL
    (aaH.caj he hi u) (aaH.caj he hi v)
  have u7 : Qc 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun z : ℝ × E => (z.1, e.symm z.2)) (J ×ˢ e.target) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hi.comp contDiff_snd.contMDiff.contMDiffOn (fun z hz => hz.2))
  have hcomp := hconn.comp u7 (fun z hz => ⟨hz.1, e.map_target hz.2⟩)
  apply hcomp.contDiffOn.congr
  intro z hz
  change (aaH.axl (F.connection z.1) e z.2 u v) i =
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i)
      (mfderiv (𝓡 n) (𝓡 n) e (e.symm z.2)
      ((F.connection z.1).connection (aaH.ayx e v) (e.symm z.2)
        (aaH.ayx e u (e.symm z.2))))
  rw [aaH.eOm (F.connection z.1) he hi hz.2,
    ← aaH.bvt he hi hz.2]
  rfl
theorem yTC [T2Space M]
    (F : bY n M J) (p : M) {t : ℝ} {y : M}
    (ht : t ∈ interior J)
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) p).source)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt
      (fun r => (F.metric t).inner y
        (PoincareMT.aaE.Variation.Geometry.aaf p
          (aaH.axl (F.connection r)
            (chartAt (EuclideanSpace ℝ (Fin n)) p)
            ((chartAt (EuclideanSpace ℝ (Fin n)) p) y) u v) y)
        (PoincareMT.aaE.Variation.Geometry.aaf p w y))
      (let X := PoincareMT.aaE.Variation.Geometry.aaf p u y;
       let Y := PoincareMT.aaE.Variation.Geometry.aaf p v y;
       let Z := PoincareMT.aaE.Variation.Geometry.aaf p w y;
       let D := F.connection t;
       -D.j7 D.v9 y ![X, Y, Z] -
         D.j7 D.v9 y ![Y, X, Z] +
         D.j7 D.v9 y ![Z, X, Y]) t := by
  let E := EuclideanSpace ℝ (Fin n)
  let e := chartAt E p
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := contMDiffOn_chart
  have hi : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hconn (r : ℝ) :
      PoincareMT.aaE.Variation.Geometry.aaf p
        (aaH.axl (F.connection r) e (e y) u v) y =
      (F.connection r).connection (PoincareMT.aaE.Variation.Geometry.aaf p v) y
        (PoincareMT.aaE.Variation.Geometry.aaf p u y) := by
    apply ((mdifferentiable_chart (I := 𝓡 n) p).mfderiv hy).injective
    change mfderiv (𝓡 n) (𝓡 n) e y _ = mfderiv (𝓡 n) (𝓡 n) e y _
    erw [aaH.cZC he hi hy]
    have h := aaH.eOm (F.connection r) he hi
      (e.map_source hy) u v
    rw [← aaH.bvt he hi (e.map_source hy), e.left_inv hy] at h
    exact h
  have h := aaH.jyS F e.open_source
    (PoincareMT.aaE.Variation.Geometry.biP p u)
    (PoincareMT.aaE.Variation.Geometry.biP p v)
    (PoincareMT.aaE.Variation.Geometry.biP p w) ht hy
  apply h.congr_of_eventuallyEq
  filter_upwards [] with r
  rw [hconn]
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem yTR (hc : aeE F c)
    (f : ℝ × ℝ → ℝ)
    (hf : Ql ℝ 2 f (Set.univ ×ˢ Set.Ioo a b))
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : ℝ) :
    deriv (fun s ↦ ab4 F c s (fun y ↦ f (y, s)) x) t -
      ab4 F c t (fun y ↦ deriv (fun s ↦ f (y, s)) t) x =
        (abB F c t x + ajm F c t x) *
          ab4 F c t (fun y ↦ f (y, t)) x := by
  have hmem : (x, t) ∈ (Set.univ ×ˢ Set.Ioo a b : Set (ℝ × ℝ)) := ⟨Set.mem_univ _, ht⟩
  have hfat := (hf (x, t) hmem).contDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)
  obtain ⟨k, htime, oD⟩ := hfat.yTS
  have hv := (aDl F c hc (Set.Ioo_subset_Icc_self ht) x).ne'
  have hinv := (czh F c hc ht x).fun_inv hv
  have hprod := hinv.fun_mul htime
  change deriv (fun s ↦ (oc F c s x)⁻¹ * deriv (fun y ↦ f (y, s)) x) t -
    (oc F c t x)⁻¹ * deriv (fun y ↦ deriv (fun s ↦ f (y, s)) t) x = _
  rw [hprod.deriv, oD.deriv]
  unfold ab4
  field_simp
  ring
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY.aRX
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem gsE {F : bY n M (Set.Icc a b)}
    (G : aRX F) (c : ℝ → ℝ → M) (hc : aeE F c)
    (t : aQq a b) (x : ℝ) :
    G.metric.inner (G.aSI c (x, t)) (eLX G c t x)
      (eLX G c t x) =
      (F.metric t).inner (c x t) (bxT F c t x)
        (bxT F c t x) +
        ((F.connection t).e4 (c x t) (afv F c t x)
          (adK F c t x)) ^ 2 := by
  let := G.charts.chartedSpace
  let C := G.charts
  let p := c x t
  let q := G.aSI c (x, t)
  let D := F.connection t
  let g := F.metric t
  let v := oc F c t x
  let X := jV (n := n) (fun y => c y t) x
  let S := afv F c t x
  let H := adK F c t x
  let A := arh F c t (adK F c t) x
  let j1r := v⁻¹ • G.jrx
    (fun y => G.aSI c (y, t)) (fdz G c t) x
  let a9t := gsD G c t x
  have hmem : (x, (t : ℝ)) ∈ (univ ×ˢ Ioo a b : Set (ℝ × ℝ)) :=
    ⟨mem_univ _, t.property⟩
  have oD : Qi 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun y : ℝ => (y, (t : ℝ))) x :=
    (differentiableAt_id.prodMk (differentiableAt_const (t : ℝ))).mdifferentiableAt
  have hH := ((((dlO F c hc) (x, (t : ℝ)) hmem).contMDiffAt
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds hmem)).mdifferentiableAt (by simp)).comp x oD
  have kN := (hc.wA_regular t (Ioo_subset_Icc_self t.property) x).mdifferentiableAt
    (by norm_num)
  have hbase := G.yTU t kN hH
  obtain ⟨R, hR⟩ := (aaH.isSmoothCovariantTensor_ricciEvaluation D).1 p
  have m5 : v⁻¹ * D.e4 p X H = D.e4 p S H := by
    have h := R.cons_smul ![H] v⁻¹ X
    change R ![v⁻¹ • X, H] = v⁻¹ * R ![X, H] at h
    rw [← hR, ← hR] at h
    exact h.symm
  have hA : C.split q j1r = (A, D.e4 p S H) := by
    change C.split q (v⁻¹ • G.jrx
      (fun y => G.aSI c (y, t)) (fdz G c t) x) = _
    rw [map_smul]
    erw [hbase]
    apply Prod.ext
    · rfl
    · exact m5
  have hS : C.split q a9t = (S, 0) :=
    (C.split q).apply_symm_apply (S, 0)
  have aFr : G.metric.inner q j1r a9t = g.inner p A S := by
    rw [G.ahN, hA, hS]
    simp [q, g, p, aRX.aSI]
  have hP : C.split q (eLX G c t x) =
      (bxT F c t x, D.e4 p S H) := by
    change C.split q (j1r - G.metric.inner q j1r a9t • a9t) = _
    rw [map_sub, hA, map_smul, hS, aFr]
    ext <;> simp [bxT, A, S, g, p]
  rw [G.ahN, hP, pow_two]
  rfl
theorem iDN {F : bY n M (Set.Icc a b)}
    (G : aRX F) (c : ℝ → ℝ → M) (hc : aeE F c)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (t : aQq a b) (x : ℝ) :
    (ab4 F c t (ati F c epsilon t) x) ^ 2 ≤
      G.metric.inner (G.aSI c (x, t)) (eLX G c t x)
        (eLX G c t x) := by
  rw [G.gsE c hc t x]
  exact (PoincareMT.oY.iDN F c hc hepsilon t.property x).trans
    (le_add_of_nonneg_right (sq_nonneg _))
theorem yTV {F : bY n M (Set.Icc a b)}
    (G : aRX F) (c : ℝ → ℝ → M) (hc : aeE F c)
    (t : aQq a b) (x : ℝ) :
    k1Z G c t x = d5M F c t x := by
  let := G.charts.chartedSpace
  let q := G.aSI c (x, t)
  let p := c x t
  let D := F.connection t
  let H := adK F c t x
  let S := afv F c t x
  let bb0 := G.charts.horizontal q H
  let a9t := G.charts.horizontal q S
  let T := G.charts.ajt q
  obtain ⟨R, hR⟩ := (aaH.isSmoothCovariantTensor_riemannEvaluation G.connection).1 q
  have hadd : G.connection.jW q (bb0 + T) a9t bb0 a9t =
      G.connection.jW q bb0 a9t bb0 a9t +
        G.connection.jW q T a9t bb0 a9t := by
    have h := R.cons_add ![a9t, bb0, a9t] bb0 T
    change R ![bb0 + T, a9t, bb0, a9t] =
      R ![bb0, a9t, bb0, a9t] + R ![T, a9t, bb0, a9t] at h
    rw [← hR, ← hR, ← hR] at h
    exact h
  have kq : G.connection.jW q (G.jry c (x, t))
      (gsD G c t x) (fdz G c t x)
      (gsD G c t x) =
      D.jW p H S H S - D.e4 p S S * D.e4 p H H +
        (D.e4 p S H) ^ 2 +
        D.j7 D.v9 p ![H, S, S] -
        D.j7 D.v9 p ![S, S, H] := by
    rw [G.jrH c hc t x]
    change G.connection.jW q (bb0 + T) a9t bb0 a9t = _
    rw [hadd, G.gauss, G.jrD]
    change D.jW p H S H S - D.e4 p S S * D.e4 p H H +
      D.e4 p H S * D.e4 p S H +
      (D.j7 D.v9 p ![H, S, S] -
        D.j7 D.v9 p ![S, S, H]) = _
    rw [aaH.ricci_symm D p H S]
    ring
  unfold k1Z d5M
  dsimp only
  rw [G.gsE c hc t x, kq]
  ring
end PoincareMT.oY.aRX
end
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem k1J (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Qn (fun x ↦
      (abB F c t x + ajm F c t x) *
        oc F c t x) := by
  let V := fun z : ℝ × ℝ ↦ oc F c z.2 z.1
  have hV := bqj F c hc
  have hpartial := aaE.Variation.Geometry.b0C
    (uniqueDiffOn_univ : Qt ℝ (Set.univ : Set ℝ)) isOpen_Ioo V hV
  have sO : Qn (fun x ↦
      aaE.Variation.Geometry.a2O Set.univ (Set.Ioo a b) V (x, t)) :=
    hpartial.continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, ht⟩)
  have heq (x : ℝ) := (aaE.Variation.Geometry.czC isOpen_Ioo V hV
    (Set.mem_univ x) ht).unique (czh F c hc ht x)
  convert sO.neg using 1
  funext x
  change (abB F c t x + ajm F c t x) *
    oc F c t x = -aaE.Variation.Geometry.a2O Set.univ (Set.Ioo a b) V (x, t)
  rw [heq x]
  ring
theorem qas (hc : aeE F c)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    Qk (aik F c)
      (-(∫ x in (0 : ℝ)..c9,
        (abB F c t x + ajm F c t x) *
          oc F c t x)) t := by
  have p8 : 0 < c9 := by
    unfold c9
    positivity
  let V := fun z : ℝ × ℝ ↦ oc F c z.2 z.1
  have hV : Ql ℝ ∞ V (Set.Icc 0 c9 ×ˢ Set.Ioo a b) :=
    (bqj F c hc).mono
      (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)
  have hd := aaE.Variation.Geometry.dzE p8 isOpen_Ioo V hV ht
  apply hd.congr_deriv
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Set.Icc 0 c9 := by
    simpa only [Set.uIcc_of_le p8.le] using hx
  have heq := (aaE.Variation.Geometry.czC isOpen_Ioo V hV hx' ht).unique
    (czh F c hc ht x)
  dsimp only
  rw [heq]
  ring
theorem qat (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (aik F c) t ≤ ∫ x in (0 : ℝ)..c9,
      (K2 - abB F c t x) * oc F c t x := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have p8 : 0 ≤ c9 := by
    unfold c9
    positivity
  have hV : Qn (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, hclosed⟩)
  have hK : Qn (abB F c t) :=
    (c8X F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, hclosed⟩)
  rw [(qas F c hc ht).deriv, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_mono p8
    ((k1J F c hc ht).neg.intervalIntegrable _ _)
    (((continuous_const.sub hK).mul hV).intervalIntegrable _ _)
  intro x
  have hunit := (bxQ F c hc hclosed x).le
  have m5 : -K2 ≤ ajm F c t x :=
    (abs_le.mp (af6.e4 t hclosed (c x t)
      (afv F c t x) (afv F c t x) hunit hunit)).1
  calc
    -((abB F c t x + ajm F c t x) *
        oc F c t x) =
      (-abB F c t x - ajm F c t x) *
        oc F c t x := by ring
    _ ≤ (K2 - abB F c t x) * oc F c t x :=
      mul_le_mul_of_nonneg_right (by linarith) (aPJ F c t x)
theorem yTs (hc : aeE F c)
    {K0 K1 K2 : ℝ} (af6 : awg F K0 K1 K2)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    deriv (aik F c) t ≤ K2 * aik F c t := by
  have hclosed := Set.Ioo_subset_Icc_self ht
  have p8 : 0 ≤ c9 := by
    unfold c9
    positivity
  have hV : Qn (oc F c t) :=
    (bdE F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, hclosed⟩)
  have hK : Qn (abB F c t) :=
    (c8X F c hc).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨Set.mem_univ _, hclosed⟩)
  calc
    deriv (aik F c) t ≤ ∫ x in (0 : ℝ)..c9,
        (K2 - abB F c t x) * oc F c t x :=
      qat F c hc af6 ht
    _ ≤ ∫ x in (0 : ℝ)..c9, K2 * oc F c t x := by
      apply intervalIntegral.integral_mono p8
        (((continuous_const.sub hK).mul hV).intervalIntegrable _ _)
        ((hV.const_mul K2).intervalIntegrable _ _)
      intro x
      exact mul_le_mul_of_nonneg_right
        (sub_le_self _ (bOJ F c t x)) (aPJ F c t x)
    _ = K2 * aik F c t := intervalIntegral.integral_const_mul _ _
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Bundle Manifold
open scoped Manifold ContDiff Bundle BigOperators
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
set_option maxHeartbeats 800000 in
theorem ep1
    (g : RiemannianMetric n M) (D : aO g)
    {circumference : ℝ} (C : a37 circumference)
    (P : bqh C n M)
    (G : RiemannianMetric (n + 1) P.Point) (DG : aO G)
    (hG : ∀ (q : P.Point) (V W : Qf (𝓡 (n + 1)) q),
      G.inner q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2)
    (q : P.Point) (V W : Qf (𝓡 (n + 1)) q) :
    DG.e4 q V W = D.e4 q.1 (P.split q V).1 (P.split q W).1 := by
  classical
  let := P.chartedSpace
  let : RiemannianBundle (Qf (𝓡 n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qf (𝓡 1) : C.Point → Type _) :=
    ⟨C.abN.toRiemannianMetric⟩
  let : RiemannianBundle (Qf (𝓡 (n + 1)) : P.Point → Type _) :=
    ⟨G.toRiemannianMetric⟩
  let E := Qf (𝓡 n) q.1
  let H := Qf (𝓡 1) q.2
  let L : Qf (𝓡 (n + 1)) q ≃ₗ[ℝ] WithLp 2 (E × H) :=
    (P.split q).toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (E × H)).symm
  have hL (U V : Qf (𝓡 (n + 1)) q) :
      inner ℝ (L U) (L V) = inner ℝ U V := by
    change inner ℝ (WithLp.toLp 2 (P.split q U)) (WithLp.toLp 2 (P.split q V)) = _
    rw [WithLp.prod_inner_apply]
    change g.inner q.1 (P.split q U).1 (P.split q V).1 +
      C.abN.inner q.2 (P.split q U).2 (P.split q V).2 = G.inner q U V
    exact (hG q U V).symm
  let I := L.isometryOfInner hL
  let b := g.orthonormalBasis q.1
  let c := C.abN.orthonormalBasis q.2
  let B := (b.prod c).map I.symm
  have hb (i : Fin (Module.finrank ℝ E)) : P.split q (B (Sum.inl i)) = (b i, 0) := by
    change P.split q (I.symm ((b.prod c) (Sum.inl i))) = _
    rw [OrthonormalBasis.prod_apply]
    change P.split q ((P.split q).symm (b i, 0)) = _
    exact (P.split q).apply_symm_apply _
  have hc (i : Fin (Module.finrank ℝ H)) : P.split q (B (Sum.inr i)) = (0, c i) := by
    change P.split q (I.symm ((b.prod c) (Sum.inr i))) = _
    rw [OrthonormalBasis.prod_apply]
    change P.split q ((P.split q).symm (0, c i)) = _
    exact (P.split q).apply_symm_apply _
  have hswap (Y Z : Qf (𝓡 (n + 1)) q) :
      DG.jW q V Y W Z = DG.jW q Y V Z W := by
    rw [aaH.awa DG q Y V W Z,
      aaH.ayW DG q Y V W Z, neg_neg]
  have htrace : DG.e4 q V W = ∑ i, DG.jW q V (B i) W (B i) := by
    change (∑ i, DG.jW q V (G.orthonormalBasis q i)
      W (G.orthonormalBasis q i)) = _
    simp_rw [hswap]
    exact bRM
      (DG.a3N q V W) (G.orthonormalBasis q) B
  rw [htrace, Fintype.sum_sum_type]
  have hbase : (∑ i, DG.jW q V (B (Sum.inl i)) W (B (Sum.inl i))) =
      D.e4 q.1 (P.split q V).1 (P.split q W).1 := by
    unfold aO.e4
    apply Finset.sum_congr rfl
    intro i _
    rw [h3P g D C P G DG hG, hb]
  have agL : (∑ i, DG.jW q V (B (Sum.inr i)) W (B (Sum.inr i))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [h3P g D C P G DG hG, hc]
    change D.jW q.1 (P.split q V).1 0 (P.split q W).1 0 = 0
    rw [aaH.awa D q.1 0 (P.split q V).1 (P.split q W).1 0,
      aaH.ayW D q.1 0 (P.split q V).1 (P.split q W).1 0, neg_neg]
    change D.a3N q.1 (P.split q V).1 (P.split q W).1 0 0 = 0
    simp
  rw [hbase, agL, add_zero]
end PoincareMT.oY
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afqk : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afql : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afqm :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afqn :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def fpV {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (C : Set ℝ) (s : ℝ) : ℝ :=
  (F.metric (T - s ^ 2)).inner (α s)
    (acy (n := n) α C s) (acy (n := n) α C s)
theorem qct {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (C : Set ℝ) (s : ℝ) : 0 ≤ fpV F T α C s := by
  by_cases h : acy (n := n) α C s = 0
  · simp only [fpV, h, map_zero, le_refl]
  · exact ((F.metric (T - s ^ 2)).pos (α s) _ h).le
theorem yYz {J C U : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (hC : Qt ℝ C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J) :
    Ql ℝ ∞ (fpV F T α C) C := by
  have hA : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (acy (n := n) α C s)) C := by
    apply ((drB hU α hα (1 : ℝ)).mono hCU).congr
    intro s hs
    apply congrArg (fun w : Qf (𝓡 n) (α s) ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) w)
    unfold acy
    rw [mfderivWithin_eq_mfderiv (hC.uniqueMDiffOn s hs)
      (((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).mdifferentiableAt (by simp))]
  exact (drA F (fun s : ℝ ↦ T - s ^ 2) α
    (acy (n := n) α C) (acy (n := n) α C)
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn
    (hα.mono hCU) hA hA (fun s hs ↦ htime s hs)).contDiffOn
set_option maxHeartbeats 2200000 in
theorem yYA {J C U : Set ℝ}
    (F : bY n M J) (jo : kD.{u}) (T : ℝ)
    (α : ℝ → M) (hC : Qt ℝ C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    (E : agB C α (acy (n := n) α C))
    {s : ℝ} (hs : s ∈ C) (hsN : C ∈ 𝓝 s) :
    Qk (fpV F T α C)
      (2 * (F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α
            (acy (n := n) α C) C E s)
          (acy (n := n) α C s) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s)
          (acy (n := n) α C s) (acy (n := n) α C s)) s := by
  let x := α s
  let e := extChartAt (𝓡 n) x
  let N := U ∩ α ⁻¹' (chartAt (Qa ℝ (Fin n)) x).source
  let q := e ∘ α
  let A := deriv q
  let G := ac9 F T x
  have hN : IsOpen N := hα.continuousOn.isOpen_inter_preimage hU
    (chartAt (Qa ℝ (Fin n)) x).open_source
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have ey3 : s ∈ N := ⟨hCU hs, hx⟩
  have hq : Ql ℝ ∞ q N := dGe x α
    (hα.mono inter_subset_left) (fun r hr ↦ hr.2)
  have hA : ContDiffOn ℝ ∞ A N := hq.deriv_of_isOpen hN (by simp)
  have hαd (r : ℝ) (hr : r ∈ N) : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α r :=
    ((hα r hr.1).contMDiffAt (hU.mem_nhds hr.1)).mdifferentiableAt (by simp)
  have aaL (r : ℝ) (hr : r ∈ C ∩ N) :
      oX x (A r) (α r) = acy (n := n) α C r := by
    rw [deD hr.2.2 (hαd r hr.2)]
    unfold acy jV
    rw [mfderivWithin_eq_mfderiv (hC r hr.1).uniqueMDiffWithinAt (hαd r hr.2)]
  have htarget : q s ∈ e.target := e.map_source
    (by simpa only [e, extChartAt_source] using hx)
  have hprod : C ×ˢ e.target ∈ 𝓝 (s, q s) :=
    prod_mem_nhds hsN ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds htarget)
  have hGd : Qv ℝ G (s, q s) :=
    (((btE F T x htime) (s, q s) ⟨hs, htarget⟩).contDiffAt
      hprod).differentiableAt (by simp)
  have hqd : Qv ℝ q s :=
    ((hq s ey3).contDiffAt (hN.mem_nhds ey3)).differentiableAt (by simp)
  have hAd : Qk A (deriv A s) s :=
    (((hA s ey3).contDiffAt (hN.mem_nhds ey3)).differentiableAt (by simp)).hasDerivAt
  have hGc : Qk (fun r ↦ G (r, q r)) (fderiv ℝ G (s, q s) (1, A s)) s := by
    simpa only [Function.comp_def, id_eq] using
      hGd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hqd.hasDerivAt)
  have hp := (hGc.clm_apply hAd).clm_apply hAd
  have hpb := eXf F (fun r ↦ T - r ^ 2)
    hN x α A hA (fun r hr ↦ hr.2.2) _ aaL E hs ey3 (hC s hs) (hαd s ey3)
  have hDA : ajM F (fun r ↦ T - r ^ 2) α
      (acy (n := n) α C) C E s =
    oX x (deriv A s + aVN F T x C (s, q s) (A s) (A s)) (α s) := by
    rw [hpb, doz F T htime hx hs]
    exact ((trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x).symmL ℝ
      (α s)).map_add _ _ |>.symm
  have oD := qbL F T htime hx hs (A s) (A s) (A s)
  change auF C e.target G (s, q s) (A s) (A s) (A s) = _ at oD
  rw [mio G hprod (A s)] at oD
  have hsplit : fderiv ℝ G (s, q s) (1, A s) (A s) (A s) =
      fderiv ℝ G (s, q s) (1, 0) (A s) (A s) +
      G (s, q s) (aVN F T x C (s, q s) (A s) (A s)) (A s) +
      G (s, q s) (A s) (aVN F T x C (s, q s) (A s) (A s)) := by
    rw [show ((1 : ℝ), A s) = (1, (0 : EuclideanSpace ℝ (Fin n))) + (0, A s) by simp,
      map_add, add_apply, add_apply, oD]
    dsimp only [G, q, e, Function.comp_def]
    ring
  have yYB := iiT F jo T hC htime hx hs hsN (A s) (A s)
  have hpair : (fderiv ℝ G (s, q s) (1, A s) (A s) +
        G (s, q s) (deriv A s)) (A s) + G (s, q s) (A s) (deriv A s) =
      2 * (F.metric (T - s ^ 2)).inner (α s)
        (ajM F (fun r ↦ T - r ^ 2) α
          (acy (n := n) α C) C E s) (acy (n := n) α C s) +
      4 * s * (F.connection (T - s ^ 2)).e4 (α s)
        (acy (n := n) α C s) (acy (n := n) α C s) := by
    rw [hDA, ← aaL s ⟨hs, ey3⟩, ← a5H F T hx,
      ← yYB, add_apply, hsplit]
    simp only [map_add, add_apply]
    dsimp only [G, q, e, Function.comp_def]
    rw [fQk F T hx s (deriv A s) (A s),
      fQk F T hx s
        (aVN F T x C (s, extChartAt (𝓡 n) x (α s)) (A s) (A s)) (A s)]
    ring
  rw [hpair] at hp
  apply hp.congr_of_eventuallyEq
  filter_upwards [hsN, hN.mem_nhds ey3] with r hrC hrN
  dsimp only [G, q, e, Function.comp_def]
  rw [a5H F T hrN.2, aaL r ⟨hrC, hrN⟩]
  rfl
theorem yYC {q q' : ℝ → ℝ} {a c C : ℝ}
    (hq : Qm q (Icc a c))
    (hqd : ∀ s ∈ Ioo a c, Qk q (q' s) s)
    (hbound : ∀ s ∈ Ioo a c, -(C * (q s + 1)) ≤ q' s)
    {s : ℝ} (hs : s ∈ Icc a c) :
    q s + 1 ≤ Real.exp (C * (c - s)) * (q c + 1) := by
  let f := fun r ↦ Real.exp (C * r) * (q r + 1)
  have hf : Qm f (Icc a c) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hq.add continuousOn_const)
  have hfd (r : ℝ) (hr : r ∈ Ioo a c) :
      Qk f (Real.exp (C * r) * (q' r + C * (q r + 1))) r := by
    convert (((hasDerivAt_id r).const_mul C).exp).mul ((hqd r hr).add_const 1) using 1 <;>
      first | rfl | (simp only [id_eq, mul_one]; ring)
  have hmono : MonotoneOn f (Icc a c) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a c) hf
      (f' := fun r ↦ Real.exp (C * r) * (q' r + C * (q r + 1)))
    · intro r hr
      rw [interior_Icc] at hr
      exact (hfd r hr).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      exact mul_nonneg (Real.exp_pos _).le (by linarith [hbound r hr])
  have hsc := hmono hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2
  change Real.exp (C * s) * (q s + 1) ≤ Real.exp (C * c) * (q c + 1) at hsc
  calc
    q s + 1 = (Real.exp (C * s) * (q s + 1)) / Real.exp (C * s) := by
      field_simp
    _ ≤ (Real.exp (C * c) * (q c + 1)) / Real.exp (C * s) :=
      div_le_div_of_nonneg_right hsc (Real.exp_pos _).le
    _ = Real.exp (C * (c - s)) * (q c + 1) := by
      rw [mul_div_right_comm, ← Real.exp_sub, mul_sub]
theorem yYD {q q' : ℝ → ℝ} {a c C : ℝ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hqc : 0 ≤ q c)
    (hq : Qm q (Icc a c))
    (hqd : ∀ s ∈ Ioo a c, Qk q (q' s) s)
    (hbound : ∀ s ∈ Ioo a c, -(C * (q s + 1)) ≤ q' s)
    {s : ℝ} (hs : s ∈ Icc a c) :
    q s ≤ Real.exp (C * c) * (q c + 1) := by
  have h := yYC hq hqd hbound hs
  have hexp : Real.exp (C * (c - s)) ≤ Real.exp (C * c) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self c (ha.trans hs.1)) hC
  nlinarith [mul_le_mul_of_nonneg_right hexp (by linarith : 0 ≤ q c + 1)]
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local instance afrk : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrl : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afrm :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afrn :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
set_option maxHeartbeats 1200000 in
theorem yZE {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    (x : M) (α : ℝ → M) {s : ℝ} (hs : s ∈ Ioo a b)
    (hx : α s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (hα : MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (c d : ℝ → EuclideanSpace ℝ (Fin n)) (dc dd : EuclideanSpace ℝ (Fin n))
    (hc : HasDerivAt c dc s) (hd : HasDerivAt d dd s) :
    HasDerivAt
      (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x (α r)) (c r) (d r))
      (let z := (s, extChartAt (𝓡 n) x (α s))
       let v := deriv ((extChartAt (𝓡 n) x) ∘ α) s
       let Γ := aEa F T x (Icc a b) z
       ac9 F T x z (dc + Γ v (c s)) (d s) +
         ac9 F T x z (c s) (dd + Γ v (d s)) +
         4 * s * (F.connection (T - s ^ 2)).e4 (α s)
           (oX x (c s) (α s)) (oX x (d s) (α s))) s := by
  let C := Icc a b
  let U := (extChartAt (𝓡 n) x).target
  let G := ac9 F T x
  let q := (extChartAt (𝓡 n) x) ∘ α
  let v := deriv q s
  let Γ := aEa F T x C (s, q s)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hqmem : q s ∈ U := (extChartAt (𝓡 n) x).map_source
    (by simpa only [extChartAt_source] using hx)
  have hU : IsOpen U := isOpen_extChartAt_target (I := 𝓡 n) x
  have hG : ContDiffOn ℝ ∞ G (C ×ˢ U) := btE F T x htime
  have hGd : DifferentiableAt ℝ G (s, q s) := ((hG (s, q s) ⟨hsC, hqmem⟩).contDiffAt
    (prod_mem_nhds hsN (hU.mem_nhds hqmem))).differentiableAt (by simp)
  have hqd : DifferentiableAt ℝ q s :=
    (((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hx).mdifferentiableAt
      (by simp)).comp s hα).differentiableAt
  have r7 : HasDerivAt (fun r : ℝ ↦ (r, q r)) (1, v) s :=
    (hasDerivAt_id s).prodMk hqd.hasDerivAt
  have hGc : HasDerivAt (fun r : ℝ ↦ G (r, q r)) (fderiv ℝ G (s, q s) (1, v)) s := by
    simpa only [Function.comp_def] using
      (hGd.hasFDerivAt.comp_hasDerivAt (l := G)
        (l' := fderiv ℝ G (s, q s)) s r7)
  have lV := jFH F T htime hx hsC v (c s) (d s)
  change fderiv ℝ (fun y ↦ G (s, y)) (q s) v (c s) (d s) =
    G (s, q s) (Γ v (c s)) (d s) + G (s, q s) (c s) (Γ v (d s)) at lV
  rw [(bdT hU G hG hsC hqmem).fderiv,
    c1s hU G hsN hqmem] at lV
  change fderiv ℝ G (s, q s) (0, v) (c s) (d s) =
    G (s, q s) (Γ v (c s)) (d s) + G (s, q s) (c s) (Γ v (d s)) at lV
  have fEb : fderiv ℝ G (s, q s) (1, v) (c s) (d s) =
      G (s, q s) (Γ v (c s)) (d s) + G (s, q s) (c s) (Γ v (d s)) +
        fderiv ℝ G (s, q s) (1, 0) (c s) (d s) := by
    rw [show ((1 : ℝ), v) = (1, (0 : EuclideanSpace ℝ (Fin n))) + (0, v) by simp,
      map_add, add_apply, add_apply, lV]
    ring
  have h := miw (fun r ↦ G (r, q r)) Γ
    (fderiv ℝ G (s, q s) (1, 0)) (fderiv ℝ G (s, q s) (1, v)) hGc hc hd fEb
  have yZF : fderiv ℝ G (s, q s) (1, 0) (c s) (d s) =
      4 * s * (F.connection (T - s ^ 2)).e4 (α s)
        (oX x (c s) (α s)) (oX x (d s) (α s)) :=
    iiT F jo T (uniqueDiffOn_Icc hab) htime hx hsC hsN
      (c s) (d s)
  rw [yZF] at h
  exact h
set_option maxHeartbeats 1600000 in
theorem yZG {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ r ∈ Icc a b, T - r ^ 2 ∈ J)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y Z : ∀ r, Qf (𝓡 n) (α r))
    (EY : agB (Icc a b) α Y)
    (EZ : agB (Icc a b) α Z)
    {s : ℝ} (hs : s ∈ Ioo a b) :
    Qk (fun r ↦ (F.metric (T - r ^ 2)).inner (α r) (Y r) (Z r))
      ((F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY s) (Z s) +
        (F.metric (T - s ^ 2)).inner (α s) (Y s)
          (ajM F (fun r ↦ T - r ^ 2) α Z (Icc a b) EZ s) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s) (Y s) (Z s)) s := by
  let x := α s
  let c := dVT EY x
  let d := dVT EZ x
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have hsC : s ∈ Icc a b := Ioo_subset_Icc_self hs
  obtain ⟨N, hN, hsN, hNU, hsrc, hc, hY⟩ :=
    miK hU hCU α hα Y EY hsC hx
  obtain ⟨O, hO, hsO, hOU, yZH, hd, hZ⟩ :=
    miK hU hCU α hα Z EZ hsC hx
  have hαs := ((hα s (hCU hsC)).contMDiffAt (hU.mem_nhds (hCU hsC))).mdifferentiableAt
    (by simp)
  have hdc : Qk c (deriv c s) s :=
    (((hc s hsN).contDiffAt (hN.mem_nhds hsN)).differentiableAt (by simp)).hasDerivAt
  have hdd : Qk d (deriv d s) s :=
    (((hd s hsO).contDiffAt (hO.mem_nhds hsO)).differentiableAt (by simp)).hasDerivAt
  have hpair := yZE F jo T hab htime x α hs hx hαs c d
    (deriv c s) (deriv d s) hdc hdd
  have hDY := miL F T hab htime hN x α
    (hα.mono hNU) Y EY hsrc hc hY ⟨hsC, hsN⟩
  have hDZ := miL F T hab htime hO x α
    (hα.mono hOU) Z EZ yZH hd hZ ⟨hsC, hsO⟩
  have iJ : ∀ᶠ r in 𝓝 s, r ∈ Icc a b ∩ N ∩ O :=
    inter_mem (inter_mem (Icc_mem_nhds hs.1 hs.2) (hN.mem_nhds hsN)) (hO.mem_nhds hsO)
  have heq : (fun r ↦ (F.metric (T - r ^ 2)).inner (α r) (Y r) (Z r)) =ᶠ[𝓝 s]
      (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x (α r)) (c r) (d r)) := by
    filter_upwards [iJ] with r hr
    rw [a5H F T (hsrc hr.1.2), hY r hr.1, hZ r ⟨hr.1.1, hr.2⟩]
  have hvalue :
      (let z := (s, extChartAt (𝓡 n) x (α s))
       let v := deriv ((extChartAt (𝓡 n) x) ∘ α) s
       let Γ := aEa F T x (Icc a b) z
       ac9 F T x z (deriv c s + Γ v (c s)) (d s) +
         ac9 F T x z (c s) (deriv d s + Γ v (d s)) +
         4 * s * (F.connection (T - s ^ 2)).e4 (α s)
           (oX x (c s) (α s)) (oX x (d s) (α s))) =
      (F.metric (T - s ^ 2)).inner (α s)
          (ajM F (fun r ↦ T - r ^ 2) α Y (Icc a b) EY s) (Z s) +
        (F.metric (T - s ^ 2)).inner (α s) (Y s)
          (ajM F (fun r ↦ T - r ^ 2) α Z (Icc a b) EZ s) +
        4 * s * (F.connection (T - s ^ 2)).e4 (α s) (Y s) (Z s) := by
    dsimp only
    rw [a5H F T hx, a5H F T hx,
      hY s ⟨hsC, hsN⟩, hZ s ⟨hsC, hsO⟩, hDY, hDZ]
    rfl
  rw [hvalue] at hpair
  exact hpair.congr_of_eventuallyEq heq
theorem yZI {J C : Set ℝ} (F : bY n M J)
    (T : ℝ) (htime : ∀ r ∈ C, T - r ^ 2 ∈ J)
    (α : ℝ → M) (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α C)
    (Y Z : ∀ r, Qf (𝓡 n) (α r))
    (EY : agB C α Y)
    (EZ : agB C α Z) :
    Ql ℝ ∞ (fun r ↦ (F.metric (T - r ^ 2)).inner (α r) (Y r) (Z r)) C := by
  exact (drA F (fun r ↦ T - r ^ 2) α Y Z
    (contDiff_const.sub (contDiff_id.pow 2)).contMDiff.contMDiffOn hα
    (eXu EY hα)
    (eXu EZ hα) htime).contDiffOn
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem yZK {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C) (v w : Qa ℝ (Fin n)) :
    (F.connection (T - s ^ 2)).k8 (F.connection (T - s ^ 2)).aF y
        (oX x v y) (oX x w y) =
      (F.connection (T - s ^ 2)).k8 (F.connection (T - s ^ 2)).aF y
        (oX x w y) (oX x v y) := by
  let f := (F.connection (T - s ^ 2)).aF
  let e := extChartAt (𝓡 n) x
  have hf : Qp (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f :=
    fun p ↦ mhQ F jo (htime s hs) p
  have hq : e y ∈ e.target := e.map_source
    (by simpa only [e, extChartAt_source] using hy)
  have hf₀ : ContDiffAt ℝ ∞ (f ∘ e.symm) (e y) :=
    (hf.contMDiffAt.comp (e y)
      (((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) x) _ hq).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds hq))).contDiffAt
  have htwo : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  change (F.connection (T - s ^ 2)).k8 f y (oX x v y) (oX x w y) = _
  rw [miO F T htime hy hs f hf v w,
    miO F T htime hy hs f hf w v,
    fQq F T htime hy hs v w]
  exact congrArg (fun q : ℝ ↦ q -
    fderiv ℝ (f ∘ e.symm) (e y) (aVN F T x C (s, e y) w v))
      ((hf₀.isSymmSndFDerivAt htwo) v w)
set_option maxHeartbeats 1200000 in
theorem lvc {J C : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) (hC : Qt ℝ C)
    (htime : ∀ s ∈ C, T - s ^ 2 ∈ J)
    {x y : M} (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    {s : ℝ} (hs : s ∈ C)
    (hcl : (s, extChartAt (𝓡 n) x y) ∈
      closure (interior (C ×ˢ (extChartAt (𝓡 n) x).target)))
    (A v w : Qa ℝ (Fin n)) :
    cgI F T x C (s, extChartAt (𝓡 n) x y) A v w =
      cgI F T x C (s, extChartAt (𝓡 n) x y) A w v := by
  rw [gAf F jo T hC htime hy hs hcl,
    gAf F jo T hC htime hy hs hcl]
  have hR := ((jo.acO n M (F.metric (T - s ^ 2))
    (F.connection (T - s ^ 2))).2.2.2.1 y
      (oX x v y) (oX x A y) (oX x w y) (oX x A y)).2.1
  have hH := yZK F jo T htime hy hs v w
  have hN₁ := j1R F jo T htime hy hs A v w
  unfold cuc
  rw [hR, hH, hN₁]
  ring
def cKz {J : Set ℝ} (F : bY n M J) (T : ℝ)
    (α : ℝ → M) (C : Set ℝ) (s : ℝ)
    (Y W DY DW : Qf (𝓡 n) (α s)) : ℝ :=
  (F.metric (T - s ^ 2)).inner (α s) DY DW -
    cvF F T α C s Y 0 0 W
theorem j2p {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) (x : M) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (y w dy dw : Qa ℝ (Fin n)) :
    cKz F T α (Icc a b) s (oX x y (α s))
        (oX x w (α s)) (oX x dy (α s)) (oX x dw (α s)) =
      ac9 F T x (s, extChartAt (𝓡 n) x (α s)) dy dw +
        dVU F T x (Icc a b) α s y w := by
  have hres := gMq F jo T hab htime x α hs hx hα y 0 0 w
  have hzero : oX (n := n) x 0 (α s) = 0 := (by simp only [oX, map_zero])
  rw [hzero] at hres
  unfold cKz
  rw [hres, ← a5H F T hx s dy dw]
  simp only [map_zero, zero_apply, zero_sub, zero_add, add_zero, sub_neg_eq_add]
theorem yZA {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} (hab : a < b)
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) (α : ℝ → M)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (Y W DY DW : Qf (𝓡 n) (α s)) :
    cKz F T α (Icc a b) s Y W DY DW =
      cKz F T α (Icc a b) s W Y DW DY := by
  let x := α s
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  let coord := e.continuousLinearMapAt ℝ (α s)
  have hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source := mem_chart_source _ _
  have hframe (v : Qf (𝓡 n) (α s)) : oX x (coord v) (α s) = v :=
    e.symmL_continuousLinearMapAt hx v
  have h₁ := j2p F jo T hab htime x α hs hx hα
    (coord Y) (coord W) (coord DY) (coord DW)
  have h₂ := j2p F jo T hab htime x α hs hx hα
    (coord W) (coord Y) (coord DW) (coord DY)
  simp only [hframe] at h₁ h₂
  rw [h₁, h₂, fQk F T hx s (coord DY) (coord DW)]
  congr 1
  exact lvc F jo T (uniqueDiffOn_Icc hab) htime hx hs
    (fim hab (isOpen_extChartAt_target (I := 𝓡 n) x) hs
      ((extChartAt (𝓡 n) x).map_source (by simpa only [extChartAt_source] using hx)))
    (deriv ((extChartAt (𝓡 n) x) ∘ α) s) (coord Y) (coord W)
end PoincareMT.acL
end
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
theorem mhZ (V : aqx F T τ₁ τ₂ p)
    {x : M} {z : ℝ × ℝ} (hz : z ∈ bUq V x) :
    dCt (ac9 F T x) (ay9 F T x)
      (aDu V x) z = aME V z := by
  unfold dCt
  change ac9 F T x (z.1, extChartAt (𝓡 n) x (V.wJ z.1 z.2))
      (aue (aDu V x) z) (aue (aDu V x) z) / 2 +
    ay9 F T x (z.1, extChartAt (𝓡 n) x (V.wJ z.1 z.2)) = _
  rw [a5H F T hz.2, fQn F T hz.2,
    iEd V hz]
  unfold aME axb
  ring
theorem mh0 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source) :
    dSc (ac9 F T x)
        (aEa F T x (abF τ₁ τ₂))
        (aDu V x) (s, 0) = bC0 V D s := by
  unfold dSc a71
  change ac9 F T x (s, extChartAt (𝓡 n) x (V.ac1 s))
    (aue (aDu V x) (s, 0))
    (apJ (apJ (aDu V x)) (s, 0) +
      aVN F T x (abF τ₁ τ₂)
        (s, aDu V x (s, 0))
        (apJ (aDu V x) (s, 0))
        (apJ (aDu V x) (s, 0))) = _
  rw [a5H F T hx, eXe V hs hx,
    ← f1r V D hs hx]
  unfold bC0
  rw [c1q V D hs]
set_option maxHeartbeats 1800000 in
theorem mh1 (jo : kD.{u})
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hx : V.ac1 s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    let C := abF τ₁ τ₂
    let G := ac9 F T x
    let Γ := aEa F T x C
    let q := aDu V x
    let z := (s, q (s, 0))
    let A := aue q (s, 0)
    let Y := apJ q (s, 0)
    let DY := bcu Γ q (apJ q) (s, 0)
    let P₀ := fun r ↦ ay9 F T x (s, r)
    G z DY DY + G z (be2 Γ z Y A Y) A -
        G z (fderiv ℝ Γ z (1, 0) Y Y) A +
        (fderiv ℝ (fderiv ℝ P₀) (q (s, 0)) Y Y -
          fderiv ℝ P₀ (q (s, 0)) (Γ z Y Y)) = bDB V D s := by
  let C := abF τ₁ τ₂
  let q := aDu V x
  let A := aue q (s, 0)
  let Y := apJ q (s, 0)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J :=
    p.agF _ (deC p hr)
  have hDY := mh2 V D hsC hx
  have hY := gMd V hsC hx
  have hA := eXe V hsC hx
  dsimp only
  change ac9 F T x (s, extChartAt (𝓡 n) x (V.ac1 s))
      (bcu (aEa F T x C) q (apJ q) (s, 0))
      (bcu (aEa F T x C) q (apJ q) (s, 0)) +
    ac9 F T x (s, extChartAt (𝓡 n) x (V.ac1 s))
      (be2 (aEa F T x C)
        (s, extChartAt (𝓡 n) x (V.ac1 s)) Y A Y) A -
    ac9 F T x (s, extChartAt (𝓡 n) x (V.ac1 s))
      (fderiv ℝ (aEa F T x C)
        (s, extChartAt (𝓡 n) x (V.ac1 s)) (1, 0) Y Y) A +
    (fderiv ℝ (fderiv ℝ (fun r ↦ ay9 F T x (s, r)))
        (extChartAt (𝓡 n) x (V.ac1 s)) Y Y -
      fderiv ℝ (fun r ↦ ay9 F T x (s, r))
        (extChartAt (𝓡 n) x (V.ac1 s))
        (aEa F T x C (s, extChartAt (𝓡 n) x (V.ac1 s)) Y Y)) = _
  rw [iiR F jo T hC htime hx hsC hsN,
    lvp F jo T hC htime hx hsC hsN,
    iiS F jo T hC htime hx hsC,
    a5H F T hx]
  unfold cuc
  rw [j1R F jo T htime hx hsC Y Y A]
  change ajM F (fun r ↦ T - r ^ 2) V.ac1
      (atq V) C D.aD9 s =
    oX x (bcu (aEa F T x C) q
      (apJ q) (s, 0)) (V.ac1 s) at hDY
  rw [← hDY]
  dsimp only [A, Y, q]
  rw [hA, hY]
  unfold bDB
  ring
set_option maxHeartbeats 1800000 in
theorem mh3 (jo : kD.{u})
    (V : aqx F T τ₁ τ₂ p) (D : aHY V)
    {x : M} {s : ℝ} (hs : s ∈ Ioo (Real.sqrt τ₁) (Real.sqrt τ₂))
    (hx : V.ac1 s ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
    let C := abF τ₁ τ₂
    let G := ac9 F T x
    let Γ := aEa F T x C
    let q := aDu V x
    let z := (s, q (s, 0))
    let A := aue q (s, 0)
    let Z := a71 Γ q (apJ q) (s, 0)
    let DA := bcu Γ q (aue q) (s, 0)
    let P₀ := fun r ↦ ay9 F T x (s, r)
    G z DA Z - fderiv ℝ P₀ (q (s, 0)) Z + fderiv ℝ G z (1, 0) A Z =
      aUN F T V.ac1 C D.aNZ s
        (b6f V D s) := by
  let C := abF τ₁ τ₂
  let q := aDu V x
  let Γ := aEa F T x C
  let Z := a71 Γ q (apJ q) (s, 0)
  have hsC : s ∈ C := Ioo_subset_Icc_self hs
  have hsN : C ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have htime (r : ℝ) (hr : r ∈ C) : T - r ^ 2 ∈ J :=
    p.agF _ (deC p hr)
  have hq := (extChartAt (𝓡 n) x).map_source
    (show V.ac1 s ∈ (extChartAt (𝓡 n) x).source by
      simpa only [extChartAt_source] using hx)
  have aQh := (bdT (isOpen_extChartAt_target (I := 𝓡 n) x) _
    (cRW F jo T x htime) hsC hq).fderiv
  have hDA := mh4 V D hsC hx
  have hZ : oX x Z (V.ac1 s) = b6f V D s := by
    rw [c1q V D hsC]
    exact (f1r V D hsC hx).symm
  dsimp only
  change ac9 F T x (s, extChartAt (𝓡 n) x (V.ac1 s))
      (bcu Γ q (aue q) (s, 0)) Z -
    fderiv ℝ (fun r ↦ ay9 F T x (s, r))
      (extChartAt (𝓡 n) x (V.ac1 s)) Z +
    fderiv ℝ (ac9 F T x) (s, extChartAt (𝓡 n) x (V.ac1 s))
      (1, 0) (aue q (s, 0)) Z = _
  rw [iiT F jo T hC htime hx hsC hsN,
    aQh, jFG F jo T htime hx hsC,
    a5H F T hx]
  change ajM F (fun r ↦ T - r ^ 2) V.ac1
      (acy (n := n) V.ac1 C) C D.aNZ s =
    oX x (bcu Γ q (aue q) (s, 0))
      (V.ac1 s) at hDA
  rw [← hDA, hZ, eXe V hsC hx]
  rfl
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle
universe u v
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {E : Type v} [Qg E] [Qj ℝ E]
noncomputable def iFr {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (f : E × ℝ → M) (z : E × ℝ) : ℝ :=
  2 * z.2 ^ 2 * (F.connection (T - z.2 ^ 2)).aF (f z) +
    (1 / 2 : ℝ) * blb F T (fun s ↦ f (z.1, s)) z.2
set_option backward.isDefEq.respectTransparency false in
theorem mk8 {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (f : E × ℝ → M) (U : Set (E × ℝ)) (hU : IsOpen U)
    (hf : Qc (𝓘(ℝ, E × ℝ)) (𝓡 n) ∞ f U)
    (htime : ∀ z ∈ U, z.2 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    Ql ℝ ∞ (iFr F T f) U := by
  have hbase : Qc (𝓘(ℝ, E × ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ∞
      (fun z : E × ℝ ↦ (z.2, f z)) U :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk hf
  have hg := (j2P F T b hb ko).comp hbase
    (fun z hz ↦ ⟨htime z hz, Set.mem_univ _⟩)
  have zW := fd6 f U hU hf
  have heval : Qc (𝓘(ℝ, E × ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun z : E × ℝ ↦
        (⟨f z, blb F T (fun s ↦ f (z.1, s)) z.2⟩ :
          Bundle.TotalSpace ℝ (Bundle.Trivial M ℝ))) U :=
    hg.clm_bundle_apply₂ zW zW
  have zQ : Qc (𝓘(ℝ, E × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z : E × ℝ ↦ blb F T (fun s ↦ f (z.1, s)) z.2) U := by
    intro z hz
    exact (Bundle.contMDiffWithinAt_totalSpace.mp (heval z hz)).2
  have hscalar := ((eXA F jo T b hb ko).comp hbase
    (fun z hz ↦ ⟨htime z hz, Set.mem_univ _⟩)).contDiffOn
  exact ((contDiffOn_const.mul (contDiff_snd.contDiffOn.pow 2)).mul hscalar).add
    (contDiffOn_const.mul zQ.contDiffOn)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qo M] [T3Space M] [SecondCountableTopology M]
theorem y9d {J : Set ℝ}
    (F : bY n M J) (jo : kD.{u})
    (T iE : ℝ) (aaJ : 0 < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (acn : azg F (Set.Icc (T - iE) T))
    (b : ℝ) (hb : 0 < b) (hbmax : b < iE) :
    ∃ A : ℝ, 0 < A ∧ ∀ (γ : ℝ → M) (U : Set ℝ) (h : ℝ),
      0 ≤ h → h < Real.sqrt b → IsOpen U → Set.Icc 0 h ⊆ U →
      Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U →
      ∀ E : agB (n := n) (Set.Icc 0 h) γ
        (acy (n := n) γ (Set.Icc 0 h)),
      (∀ s ∈ Set.Icc 0 h, aTN F T γ (Set.Icc 0 h) E s) →
      ∀ s ∈ Set.Icc 0 h, blb F T γ s + 1 ≤
        (blb F T γ 0 + 1) * Real.exp (A * s) := by
  obtain ⟨A, hA, hbound⟩ := qgn F jo T iE
    aaJ ko acn b hb.le hbmax
  refine ⟨A, hA, ?_⟩
  intro γ U h hh hhb hU hIU hγ E heq
  rcases eq_or_lt_of_le hh with hzero | hpos
  · intro s hs
    have hs0 : s = 0 := by linarith [hs.1, hs.2]
    simp only [hs0, mul_zero, Real.exp_zero, mul_one, le_refl]
  have hI : Qt ℝ (Set.Icc 0 h) := uniqueDiffOn_Icc hpos
  have hw : Set.Icc (T - b) T ⊆ J := by
    intro t ht
    exact ko ⟨by linarith [ht.1], ht.2⟩
  let e := blb F T γ
  let e' : ℝ → ℝ := fun s ↦
    4 * s ^ 2 * mvfderiv (𝓡 n) (F.connection (T - s ^ 2)).aF
      (γ s) (jV γ s) -
      4 * s * (F.connection (T - s ^ 2)).e4 (γ s)
        (jV γ s) (jV γ s)
  have hd : ∀ s ∈ Set.Icc 0 h, Qk e (e' s) s := by
    intro s hs
    apply j3p F jo T b hb hw γ U (Set.Icc 0 h)
      hU hIU hI hγ E s hs
    · exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (Real.sqrt_pos.mpr hb)) hs.1,
        hs.2.trans_lt hhb⟩
    · exact heq s hs
  apply qgm e e' h A hh hA.le
  · exact fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt
  · intro s hs
    rcases eq_or_ne (jV (n := n) γ s) 0 with hv | hv
    · simp [e, blb, hv]
    · exact ((F.metric (T - s ^ 2)).pos (γ s) (jV γ s) hv).le
  · exact fun s hs ↦ hd s ⟨hs.1, hs.2.le⟩
  · intro s hs
    exact hbound s ⟨hs.1, hs.2.le.trans hhb.le⟩ (γ s) (jV γ s)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y9m (α : ℝ → M) (t : ℝ) (ht : 0 < t)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α (Real.sqrt t)) :
    jV (n := n) (fun r ↦ α (Real.sqrt r)) t =
      (1 / (2 * Real.sqrt t)) • jV (n := n) α (Real.sqrt t) := by
  have yT := (Real.hasDerivAt_sqrt ht.ne').hasFDerivAt.hasMFDerivAt
  have y9n : (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) Real.sqrt t) 1 =
      1 / (2 * Real.sqrt t) := by
    exact (congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1)
      (mfderiv_eq_fderiv (f := Real.sqrt) (x := t))).trans
      ((congrArg (fun A : ℝ →L[ℝ] ℝ ↦ A 1)
        (Real.hasDerivAt_sqrt ht.ne').hasFDerivAt.fderiv).trans
        (ContinuousLinearMap.toSpanSingleton_apply_one ℝ (1 / (2 * Real.sqrt t))))
  let L : ℝ →L[ℝ] Qf (𝓡 n) (α (Real.sqrt t)) :=
    mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) α (Real.sqrt t)
  have hcomp := congrArg
    (fun A : ℝ →L[ℝ] Qf (𝓡 n) (α (Real.sqrt t)) ↦ A 1)
    (mfderiv_comp t hα yT.mdifferentiableAt)
  have hlin : L (1 / (2 * Real.sqrt t)) = (1 / (2 * Real.sqrt t)) • L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul (1 / (2 * Real.sqrt t)) (1 : ℝ)
  exact hcomp.trans ((congrArg L y9n).trans hlin)
set_option backward.isDefEq.respectTransparency false in
theorem qgo {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (α : ℝ → M) (s : ℝ) (hs : 0 < s)
    (hα : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    aBX F T (fun r ↦ α (Real.sqrt r)) (s ^ 2) * (2 * s) =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
        (1 / 2 : ℝ) * blb F T α s := by
  have hd : Qi (𝓘(ℝ, ℝ)) (𝓡 n) α (Real.sqrt (s ^ 2)) := by
    simpa only [Real.sqrt_sq hs.le] using hα
  have zQ := congrArg (fun r : ℝ ↦ (F.metric (T - s ^ 2)).inner (α r)
    (jV (n := n) α r) (jV (n := n) α r)) (Real.sqrt_sq hs.le)
  unfold aBX blb
  rw [y9m α (s ^ 2) (sq_pos_of_pos hs) hd]
  simp only [Real.sqrt_sq hs.le, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp [hs.ne']
  <;> nlinarith [zQ]
theorem qgc {J : Set ℝ}
    (F : bY n M J) (T b : ℝ) (hb : 0 < b) (α : ℝ → M)
    (hα : ∀ s ∈ Set.Ioo 0 (Real.sqrt b), Qi (𝓘(ℝ, ℝ)) (𝓡 n) α s)
    (hR : Qm (fun s ↦ (F.connection (T - s ^ 2)).aF (α s))
      (Set.Icc 0 (Real.sqrt b)))
    (hE : Qm (blb F T α) (Set.Icc 0 (Real.sqrt b))) :
    Qq (aBX F T (fun r ↦ α (Real.sqrt r)))
      MeasureTheory.volume 0 b := by
  let H : ℝ → ℝ := fun s ↦
    2 * s ^ 2 * (F.connection (T - s ^ 2)).aF (α s) +
      (1 / 2 : ℝ) * blb F T α s
  have hH : Qm H (Set.Icc 0 (Real.sqrt b)) :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hR).add (continuousOn_const.mul hE)
  have hi : Qq
      (fun s ↦ aBX F T (fun r ↦ α (Real.sqrt r)) (s ^ 2) * (2 * s))
      MeasureTheory.volume 0 (Real.sqrt b) := by
    apply (hH.intervalIntegrable_of_Icc (Real.sqrt_nonneg b)).congr_uIoo
    intro s hs
    have hs' : s ∈ Set.Ioo 0 (Real.sqrt b) := by
      simpa only [Set.uIoo_of_le (Real.sqrt_nonneg b)] using hs
    exact (qgo F T α s hs'.1 (hα s hs')).symm
  have hsq : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt b)) (max 0 (Real.sqrt b)),
      Qk (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    intro s _
    simpa using hasDerivAt_pow 2 s
  have hpos : ∀ s ∈ Set.Ioo (min 0 (Real.sqrt b)) (max 0 (Real.sqrt b)), 0 ≤ 2 * s := by
    intro s hs
    have hs' : 0 < s := by simpa only [min_eq_left (Real.sqrt_nonneg b)] using hs.1
    positivity
  have h := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s)
    (g := aBX F T (fun r ↦ α (Real.sqrt r)))
    (continuous_pow 2).continuousOn hsq hpos).mp hi
  simpa only [zero_pow two_ne_zero, Real.sq_sqrt hb.le] using h
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y5Y {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) (U V W : E) :
    aqy F T p (s, (chartAt E p) p)
      (fderiv ℝ (a36 (aqy F T p))
        (s, (chartAt E p) p) (1, 0) U V) W =
      2 * s * cuc (F.connection (T - s ^ 2)) p U V W := by
  let Ω := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (chartAt E p).open_target
  have hz : (s, (chartAt E p) p) ∈ Ω :=
    ⟨hs, (chartAt E p).map_source (mem_chart_source E p)⟩
  have hG := bGy F T b hb ko p
  have h := jFW (aqy F T p) Ω hΩ hG
    (fun z hz a ha ↦ bUs F T p z hz.2 a ha)
    s ((chartAt E p) p) hz U V W
  dsimp only at h
  rw [j21 F jo T b hb ko p s hs U V W,
    j21 F jo T b hb ko p s hs V U W,
    j21 F jo T b hb ko p s hs W U V,
    j22 F T b hb ko p s hs,
    eQP] at h
  have hsym (a c : E) :
      a9u (aqy F T p) (s, (chartAt E p) p) a c =
        a9u (aqy F T p) (s, (chartAt E p) p) c a :=
    fQv (aqy F T p) (s, (chartAt E p) p)
      ((hG.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
      (Filter.Eventually.of_forall (fun z a c ↦ f1Z F T p z a c)) a c
  have y64 (a c : E) :
      (F.connection (T - s ^ 2)).e4 p a c =
        (F.connection (T - s ^ 2)).e4 p c a :=
    ((jo.acO n M (F.metric (T - s ^ 2)) (F.connection (T - s ^ 2))).2.2.2.1
      p a c 0 0).2.2.2
  rw [h, cuc,
    j23 jo (F.connection (T - s ^ 2)) p U V W,
    j23 jo (F.connection (T - s ^ 2)) p V U W,
    j23 jo (F.connection (T - s ^ 2)) p W U V]
  simp only [← eXD F T b hb ko p s hs]
  rw [hsym V U, hsym W U, hsym W V,
    y64 (a9u (aqy F T p) (s, (chartAt E p) p) U W) V]
  ring
end PoincareMT.xT
end
section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Bundle intervalIntegral
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
noncomputable local instance : Qg (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance : Qj ℝ (Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
noncomputable local instance :
    Qg (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance :
    Qj ℝ (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem zai {J I : Set ℝ}
    (F : bY n M J) (T : ℝ)
    (aoS : Qp (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => 2 * z.1 ^ 2 *
        (F.connection (T - z.1 ^ 2)).aF z.2))
    (hI : IsOpen I) (α : ℝ → M)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α I)
    (E : agB I α (acy (n := n) α I))
    {s : ℝ} (hs : s ∈ I) (x : M)
    (hx : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J)
    (boN : Qk
      (fun r ↦ aPc
        (ac9 F T x (r, extChartAt (𝓡 n) x (α r)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r))
      (aQC
        (aAB (ac9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (aAB (ay9 F T x) (s, extChartAt (𝓡 n) x (α s)))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) s)) s) :
    aTN F T α I E s := by
  have hαs := ((hα s hs).contMDiffAt (hI.mem_nhds hs)).mdifferentiableAt (by simp)
  have iJ : ∀ᶠ r in 𝓝 s,
      α r ∈ (chartAt (Qa ℝ (Fin n)) x).source :=
    hαs.continuousAt ((chartAt (Qa ℝ (Fin n)) x).open_source.mem_nhds hx)
  intro W
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) x
  let w := e.continuousLinearMapAt ℝ (α s) W
  have hw : oX x w (α s) = W := e.symmL_continuousLinearMapAt hx W
  rw [← hw]
  have hscalar := (hasDerivAt_const s w).inner ℝ boN
  simp only [dbM, dbN, inner_zero_left, add_zero]
    at hscalar
  have d7 := iD6 F T hI E hs hx hαs ht w
  have aMg := d7.congr_of_eventuallyEq (show
      (fun r ↦ ac9 F T x (r, extChartAt (𝓡 n) x (α r))
        (deriv ((extChartAt (𝓡 n) x) ∘ α) r) w) =ᶠ[𝓝 s] _ from by
    filter_upwards [hI.mem_nhds hs, iJ] with r hr hrx
    rw [a5H F T hrx,
      deD hrx
        (((hα r hr).contMDiffAt (hI.mem_nhds hr)).mdifferentiableAt (by simp)),
      E.agrees r hr]
    simp only [acy, jV,
      mfderivWithin_of_mem_nhds (hI.mem_nhds hr)])
  have hvalue := hscalar.unique aMg
  have aQh := f1l F T aoS hx ht w
  unfold aUN cJL
  rw [← aQh]
  linarith only [hvalue]
private theorem zaj (α : ℝ → M)
    (Y : ∀ s, Qf (𝓡 n) (α s)) {U : Set ℝ} (hU : IsOpen U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (hY : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, Y s⟩ : Qu (𝓡 n) M)) U) :
    Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ (⟨α s, s • Y s⟩ : Qu (𝓡 n) M)) U := by
  intro s hs
  let e := trivializationAt (Qa ℝ (Fin n)) (Qf (𝓡 n)) (α s)
  have hαs := (hα s hs).contMDiffAt (hU.mem_nhds hs)
  have hYs := (hY s hs).contMDiffAt (hU.mem_nhds hs)
  apply ContMDiffAt.contMDiffWithinAt
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hαs, ?_⟩
  have jU := (Bundle.contMDiffAt_totalSpace.mp hYs).2
  have hid : Qw (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) ∞ (fun r : ℝ ↦ r) s := contMDiffAt_id
  apply (hid.smul jU).congr_of_eventuallyEq
  have iJ : ∀ᶠ r in 𝓝 s, α r ∈ e.baseSet :=
    hαs.continuousAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt _ _ _))
  filter_upwards [iJ] with r hr
  change (e ⟨α r, r • Y r⟩).2 = r • (e ⟨α r, Y r⟩).2
  simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_smul]
end PoincareMT.aaE.Variation.Geometry
namespace PoincareMT.oz
open aaE aaE.aun
open aaE.Variation aaE.Variation.Geometry
variable {M : Type*} [MetricSpace M]
  [Qe (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  [Qs M] [Qx M] [SecondCountableTopology M] [Qo M]
set_option maxHeartbeats 1200000 in
theorem qgH
    (K : oz 2 M) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (paths : ℕ → adA K.flow 0 0 τ)
    (hanti : Antitone (fun k => ag4 K.flow 0 0 τ (paths k).curve))
    (hmin : Tendsto (fun k => ag4 K.flow 0 0 τ (paths k).curve)
      atTop (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)))
    (γ : ℝ → M) (hγ : Qn γ) (hγ0 : γ 0 = p)
    (hlim : TendstoUniformlyOn (fun k s => (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ)))
    (E : agB (Icc 0 (Real.sqrt τ)) γ
      (acy (n := 2) γ (Icc 0 (Real.sqrt τ))))
    {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt τ)) :
    aTN K.flow 0 γ (Icc 0 (Real.sqrt τ)) E s := by
  letI : LocallyCompactSpace M :=
    Manifold.locallyCompact_of_finiteDimensional (M := M) (𝓡 2)
  obtain ⟨m, t, x, Q, j, ht, hta, htb, hQ, _, hjs, hsj, _⟩ :=
    f0h
      (fun x : M => (chartAt (Qa ℝ (Fin 2)) x).source)
      (fun x => (chartAt (Qa ℝ (Fin 2)) x).open_source)
      (fun y => ⟨y, mem_chart_source _ y⟩) hs γ hγ
  obtain ⟨w, hw, hsum⟩ := K.j3u p hτ paths
    hanti hmin γ hγ hlim t ht hta htb x Q hQ
  have hsrc (i : Fin m) : MapsTo γ (Icc (t i.castSucc) (t i.succ))
      (chartAt (Qa ℝ (Fin 2)) (x i)).source :=
    fun r hr => (hQ i).2.2 (interior_subset ((hQ i).2.1 (mem_image_of_mem γ hr)))
  have hsum' : (∑ i, a9q K.flow 0 (x i) (t i.castSucc) (t i.succ) γ (w i)) ≤
      2 * Real.sqrt τ * K.aZ9 (γ 0) τ := by
    simpa only [a9q, hγ0] using hsum
  have hlocal : deB K.flow 0 (x j) (t j.castSucc) (t j.succ) γ (w j) := by
    intro ξ hξ hξa hξb bQm v hv
    exact K.gMb hτ t ht hta htb γ hγ.continuousOn x hsrc w hw hsum'
      j ξ hξ hξa hξb bQm v hv
  have htime (r : ℝ) (_hr : r ∈ Icc (t j.castSucc) (t j.succ)) :
      r ∈ interior ((fun q : ℝ => 0 - q ^ 2) ⁻¹' Iic (0 : ℝ)) := by
    have hpre : ((fun q : ℝ => 0 - q ^ 2) ⁻¹' Iic (0 : ℝ)) = univ := by
      ext q
      simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
      nlinarith [sq_nonneg q]
    rw [hpre, interior_univ]
    exact mem_univ r
  have boN := (j1J K.flow 0
    K.fqd (hjs.trans hsj) (x j) γ hγ.continuousOn
    (hsrc j) htime (w j) (hw j) hlocal).2 s ⟨hjs, hsj⟩
  have hreg := K.mlY (hjs.trans hsj) (x j) γ hγ.continuousOn
    (hsrc j) (w j) (hw j) hlocal
  have hIC : Ioo (t j.castSucc) (t j.succ) ⊆ Icc 0 (Real.sqrt τ) := by
    intro r hr
    constructor
    · have h := ht (Fin.zero_le j.castSucc)
      rw [hta] at h
      exact h.trans hr.1.le
    · have h := ht (Fin.le_last j.succ)
      rw [htb] at h
      exact hr.2.le.trans h
  let EI := eXi isOpen_Ioo hIC γ E
  have an1 : 0 - s ^ 2 ∈ interior (Iic (0 : ℝ)) := by
    rw [interior_Iic]
    exact sub_neg.mpr (sq_pos_of_pos hs.1)
  have aCz := zai K.flow 0
    K.fqd isOpen_Ioo γ (hreg.mono Ioo_subset_Icc_self)
    EI ⟨hjs, hsj⟩ (x j) (hsrc j ⟨hjs.le, hsj.le⟩) an1 boN
  intro W
  have h := aCz W
  unfold aUN ajM EI
    eXi at h
  rw [eXh isOpen_Ioo hIC γ ⟨hjs, hsj⟩] at h
  exact h
set_option maxHeartbeats 1600000 in
theorem zah
    (K : oz 2 M) (p : M) {τ : ℝ} (hτ : 0 < τ)
    (paths : ℕ → adA K.flow 0 0 τ)
    (hanti : Antitone (fun k => ag4 K.flow 0 0 τ (paths k).curve))
    (hmin : Tendsto (fun k => ag4 K.flow 0 0 τ (paths k).curve)
      atTop (𝓝 (2 * Real.sqrt τ * K.aZ9 p τ)))
    (γ : ℝ → M) (hγ : Qn γ) (hγ0 : γ 0 = p)
    (hlim : TendstoUniformlyOn (fun k s => (paths k).curve (s ^ 2)) γ atTop
      (Icc 0 (Real.sqrt τ)))
    (q : adA K.flow 0 0 τ)
    (aKC : ∀ r : adA K.flow 0 0 τ, r.curve 0 = q.curve 0 →
      ag4 K.flow 0 0 τ q.curve ≤ ag4 K.flow 0 0 τ r.curve)
    (α : ℝ → M) (U : Set ℝ) (hU : IsOpen U) (hIU : Icc 0 (Real.sqrt τ) ⊆ U)
    (hα : Qc (𝓘(ℝ, ℝ)) (𝓡 2) ∞ α U)
    (hαγ : EqOn α γ (Icc 0 (Real.sqrt τ)))
    (aFy : ∀ s ∈ Icc 0 (Real.sqrt τ), α s = q.curve (s ^ 2)) :
    acy (n := 2) α (Icc 0 (Real.sqrt τ)) (Real.sqrt τ) = 0 := by
  let C := Icc 0 (Real.sqrt τ)
  have hc : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hC : Qt ℝ C := uniqueDiffOn_Icc hc
  let Y : ∀ s, Qf (𝓡 2) (α s) := fun s ↦ s • jV (n := 2) α s
  have hY : Qc (𝓘(ℝ, ℝ)) ((𝓡 2).prod (𝓡 2)) ∞
      (fun s ↦ (⟨α s, Y s⟩ : Qu (𝓡 2) M)) U :=
    zaj α (jV (n := 2) α) hU hα
      (drB hU α hα 1)
  obtain ⟨V, hbase, aaL⟩ := K.gME
    q α Y U hU hIU hα hY aFy (by simp only [Y, zero_smul])
  obtain ⟨D, hd⟩ := K.zak V.toaqx
  have afT : cC2 V.toaqx =
      (fun u => chR K.flow 0 τ (fun s => V.wJ s u)) :=
    funext (qgJ V.toaqx)
  rw [← afT] at hd
  have aX7 := zal aKC V hd
  have hVγ : EqOn V.toaqx.ac1 γ C := by
    rw [hbase]
    exact hαγ
  have aLJ : abF 0 τ = C := by
    simp only [abF, Real.sqrt_zero, C]
  have hres : dVN V.toaqx D = 0 := by
    unfold dVN
    rw [Real.sqrt_zero]
    calc
      _ = ∫ s in (0 : ℝ)..Real.sqrt τ, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hc.le
        intro s hs
        have hsC : s ∈ C := Ioo_subset_Icc_self hs
        let E : agB C V.toaqx.ac1
            (acy (n := 2) V.toaqx.ac1 C) := {
          extension := D.aNZ.extension
          domain := D.aNZ.domain
          acq := D.aNZ.acq
          arY := fun r hr ↦ D.aNZ.arY r (by
            simpa only [aLJ] using hr)
          smooth := D.aNZ.smooth
          agrees := fun r hr ↦ by
            have h := D.aNZ.agrees r (by simpa only [aLJ] using hr)
            simpa only [aLJ] using h }
        let Eγ := dGh hVγ
          (fun r hr ↦ drx hVγ hr) E
        have atM := K.qgH
          p hτ paths hanti hmin γ hγ hγ0 hlim Eγ hs
          (atq V.toaqx s)
        have hVs : Qi (𝓘(ℝ, ℝ)) (𝓡 2) V.toaqx.ac1 s := by
          rw [hbase]
          exact ((hα s (hIU hsC)).contMDiffAt (hU.mem_nhds (hIU hsC))).mdifferentiableAt
            (by simp)
        have hcongr := iEq K.flow 0 hVγ.symm Eγ E hsC
          (hC s hsC) hVs (atq V.toaqx s)
        rw [hcongr] at atM
        have zam : aUN K.flow 0 V.toaqx.ac1
            (abF 0 τ) D.aNZ s
              (atq V.toaqx s) = 0 := by
          simpa only [aUN, ajM, E, aLJ]
            using atM
        dsimp only
        rw [zam, neg_zero]
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  rw [hres, add_zero] at aX7
  have aev (s : ℝ) (hs : s ∈ C) :
      acy (n := 2) α C s = jV (n := 2) α s := by
    unfold acy jV
    rw [mfderivWithin_eq_mfderiv ((hC s hs).uniqueMDiffWithinAt)
      (((hα s (hIU hs)).contMDiffAt (hU.mem_nhds (hIU hs))).mdifferentiableAt (by simp))]
  have hb : dex V.toaqx =
      Real.sqrt τ * (K.flow.metric (0 - (Real.sqrt τ) ^ 2)).inner (α (Real.sqrt τ))
        (jV (n := 2) α (Real.sqrt τ))
        (jV (n := 2) α (Real.sqrt τ)) := by
    unfold dex
    dsimp only
    rw [Real.sqrt_zero, aaL (Real.sqrt τ) ⟨hc.le, le_rfl⟩,
      aaL 0 ⟨le_rfl, hc.le⟩, hbase, aLJ]
    simp only [Y, zero_smul, map_zero, sub_zero, map_smul, smul_eq_mul,
      aev (Real.sqrt τ) ⟨hc.le, le_rfl⟩]
  rw [hb] at aX7
  have hnorm := (mul_eq_zero.mp aX7).resolve_left hc.ne'
  rw [aev (Real.sqrt τ) ⟨hc.le, le_rfl⟩]
  by_contra hv
  exact (ne_of_gt ((K.flow.metric (0 - (Real.sqrt τ) ^ 2)).pos (α (Real.sqrt τ))
    (jV (n := 2) α (Real.sqrt τ)) hv)) hnorm
end PoincareMT.oz
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Frame
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Geometry
section Coordinate
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
local instance afs3 : Qg (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afs4 : Qj ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afs5 : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afs6 : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance afs7 : Qg (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance afs8 : Qj ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
private theorem zbd
    (A : ℝ → E →L[ℝ] E) {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hA : Ql ℝ ∞ A (Ioo a b)) {ι : Type*} (e : ι → E) :
    ∃ v : ι → ℝ → E,
      (∀ i, Ql ℝ ∞ (v i) (Ioo a b)) ∧
      (∀ i, v i s₀ = e i) ∧
      (∀ i s, s ∈ Ioo a b → Qk (v i) (A s (v i s)) s) := by
  let B : ℝ → ℝ → E →L[ℝ] E := fun _ s ↦ A s
  have hB : Ql ℝ ∞ (Function.uncurry B) (univ ×ˢ Ioo a b) :=
    hA.comp contDiffOn_snd (fun _ hz ↦ hz.2)
  let v : ι → ℝ → E := fun i ↦
    Poincare.ODE.aOT.ayJ B a b s₀ (fun _ ↦ e i) 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i
    have h := Poincare.ODE.aOT.kVX
      (A := B) (Z₀ := fun _ ↦ e i) hs₀ isOpen_univ hB contDiffOn_const
    exact h.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun s hs ↦ ⟨mem_univ (0 : ℝ), hs⟩)
  · intro i
    exact Poincare.ODE.aOT.epp _ _ _ _ _ _
  · intro i s hs
    exact Poincare.ODE.aOT.eK0
      (A := B) (Z₀ := fun _ ↦ e i) hs₀ hB.continuousOn (mem_univ (0 : ℝ)) hs
private theorem zbe
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : ℝ → E) (s : ℝ)
    (a u' v' : E) (hG : Qv ℝ G (s, y s))
    (hy : Qk y a s) (hu : Qk u u' s) (hv : Qk v v' s) :
    Qk (fun t ↦ G (t, y t) (u t) (v t))
      (fderiv ℝ G (s, y s) (1, a) (u s) (v s) +
        G (s, y s) u' (v s) + G (s, y s) (u s) v') s := by
  have hc := hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hy)
  have hp := (hc.clm_apply hu).clm_apply hv
  simpa only [Function.comp_def, id_eq, add_apply] using hp
set_option backward.isDefEq.respectTransparency true in
theorem zbf
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set (ℝ × E))
    (hU : IsOpen U) (hG : Ql ℝ ∞ G U)
    (hpos : ∀ z ∈ U, ∀ v : E, v ≠ 0 → 0 < G z v v)
    (hsym : ∀ z ∈ U, ∀ v w, G z v w = G z w v)
    (y : ℝ → E) {a b s₀ : ℝ} (hs₀ : s₀ ∈ Ioo a b)
    (hy : Ql ℝ ∞ y (Ioo a b))
    (r7 : ∀ s ∈ Ioo a b, (s, y s) ∈ U)
    {ι : Type*} (e : ι → E) :
    ∃ v : ι → ℝ → E,
      (∀ i, Ql ℝ ∞ (v i) (Ioo a b)) ∧
      (∀ i, v i s₀ = e i) ∧
      (∀ i s, s ∈ Ioo a b → Qk (v i)
        (dVZ G (s, y s) (deriv y s) (v i s)) s) ∧
      (∀ i j s, s ∈ Ioo a b →
        G (s, y s) (v i s) (v j s) = G (s₀, y s₀) (e i) (e j)) := by
  let A : ℝ → E →L[ℝ] E := fun s ↦ dVZ G (s, y s) (deriv y s)
  have hy' : Ql ℝ ∞ (deriv y) (Ioo a b) :=
    hy.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)
  have hA : Ql ℝ ∞ A (Ioo a b) :=
    (qg1 G U hU hG hpos).comp
      (f := fun s : ℝ ↦ ((s, y s), deriv y s))
      ((contDiffOn_id.prodMk hy).prodMk hy') (fun s hs ↦ ⟨r7 s hs, mem_univ _⟩)
  obtain ⟨v, hv, hv₀, hderiv⟩ := zbd A hs₀ hA e
  refine ⟨v, hv, hv₀, hderiv, ?_⟩
  intro i j s hs
  have hpair (r : ℝ) (hr : r ∈ Ioo a b) :
      Qk (fun t ↦ G (t, y t) (v i t) (v j t)) 0 r := by
    have hGr := ((hG _ (r7 r hr)).contDiffAt
      (hU.mem_nhds (r7 r hr))).differentiableAt (by simp)
    have hyr := ((hy r hr).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt (by simp)
    have hp := zbe G y (v i) (v j) r
      (deriv y r) (A r (v i r)) (A r (v j r)) hGr hyr.hasDerivAt
        (hderiv i r hr) (hderiv j r hr)
    have zbg : ∀ᶠ z in 𝓝 (r, y r), ∀ u w, G z u w = G z w u := by
      filter_upwards [hU.mem_nhds (r7 r hr)] with z hz
      exact hsym z hz
    have hzero := qgZ G (r, y r) hGr zbg
      (hpos _ (r7 r hr)) (deriv y r) (v i r) (v j r)
    apply hp.congr_deriv
    exact hzero
  have heq := isOpen_Ioo.is_const_of_deriv_eq_zero
    (f := fun t ↦ G (t, y t) (v i t) (v j t)) (convex_Ioo a b).isPreconnected
    (fun r hr ↦ (hpair r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hpair r hr).deriv) hs hs₀
  simpa only [hv₀] using heq
end Coordinate
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
end PoincareMT.aaE.Variation.Frame
end
end
section
open Set
open scoped Manifold ContDiff Bundle
noncomputable section
universe u
namespace PoincareMT.aaE.Variation.Geometry
open PoincareMT.aaE.aun
open PoincareMT.aaE.Variation.Frame
end PoincareMT.aaE.Variation.Geometry
end
end
section
open Set Filter Topology
open scoped ContDiff
namespace PoincareMT.aaE.Variation.Frame
variable {E : Type*} [Qg E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
theorem zaB
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (hG : Qv ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v) (v w : E) :
    bly G z v w = bly G z w v := by
  have heq : c3D G z v w = c3D G z w v := by
    ext u
    rw [gMS, gMS,
      c1v G z hG hsym (0, u) v w]
    ring
  simp only [bly, heq]
theorem zaA
    (G : ℝ × E → E →L[ℝ] E →L[ℝ] ℝ) (z : ℝ × E)
    (hG : Qv ℝ G z)
    (hsym : ∀ᶠ q in 𝓝 z, ∀ v w, G q v w = G q w v)
    (hpos : ∀ v : E, v ≠ 0 → 0 < G z v v) (v w u : E) :
    fderiv ℝ G z (0, v) w u =
      G z (bly G z v w) u + G z w (bly G z v u) := by
  rw [hsym.self_of_nhds w (bly G z v u),
    f2c G z hpos, f2c G z hpos,
    c1v G z hG hsym (0, v) u w]
  ring
end PoincareMT.aaE.Variation.Frame
end
section
noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
set_option maxHeartbeats 1500000 in
theorem iEy (V : aqx F T τ₁ τ₂ p)
    (x : M) (W : ℝ × ℝ → Qa ℝ (Fin n))
    (hW : Ql ℝ ∞ W (bUq V x))
    (Y : ∀ s, Qf (𝓡 n) (V.ac1 s))
    (aaL : ∀ s ∈ abF τ₁ τ₂,
      V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source →
      oX x (W (s, 0)) (V.ac1 s) = Y s)
    (E : agB (abF τ₁ τ₂) V.ac1 Y)
    {s : ℝ} (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1 Y
        (abF τ₁ τ₂) E s =
      oX x (aue W (s, 0) +
        Frame.bly (ac9 F T x)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0)) (W (s, 0))) (V.ac1 s) := by
  let C := abF τ₁ τ₂
  let Ω := bUq V x
  let N := (fun r : ℝ ↦ (r, (0 : ℝ))) ⁻¹' Ω
  let c := fun r : ℝ ↦ W (r, 0)
  have hΩ : IsOpen Ω := cn5 V x
  have hN : IsOpen N := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hzero : (0 : ℝ) ∈ V.afZ := ⟨neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hsN : s ∈ N := ⟨V.aA2 ⟨hs, hzero⟩, hx⟩
  have hc : Ql ℝ ∞ c N :=
    hW.comp (contDiffOn_id.prodMk contDiffOn_const) (fun r hr ↦ hr)
  have hsrc : MapsTo V.ac1 (C ∩ N)
      (chartAt (Qa ℝ (Fin n)) x).source := fun r hr ↦ hr.2.2
  have azW (r : ℝ) (hr : r ∈ C ∩ N) :
      oX x (c r) (V.ac1 r) = Y r := aaL r hr.1 (hsrc hr)
  have hpb := eXf F (fun r ↦ T - r ^ 2)
    hN x V.ac1 c hc hsrc Y azW E hs hsN
      (uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered) s hs)
      (eXg V hs)
  have hdc := (bkj W
    (((hW (s, 0) hsN).contDiffAt (hΩ.mem_nhds hsN)).differentiableAt (by simp))).deriv
  have hdq := (bkj (aDu V x)
    ((((cCX V x) (s, 0) hsN).contDiffAt
      (hΩ.mem_nhds hsN)).differentiableAt (by simp))).deriv
  change deriv c s = aue W (s, 0) at hdc
  change deriv ((extChartAt (𝓡 n) x) ∘ V.ac1) s =
    aue (aDu V x) (s, 0) at hdq
  rw [hpb, hdc, hdq, Frame.qgQ F T s x _ hx ht]
  exact ((trivializationAt (Qa ℝ (Fin n))
    (Qf (𝓡 n)) x).symmL ℝ (V.ac1 s)).map_add _ _ |>.symm
theorem mh2 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1
        (atq V) (abF τ₁ τ₂) D.aD9 s =
      oX x (aue (apJ (aDu V x)) (s, 0) +
        Frame.bly (ac9 F T x)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0))
          (apJ (aDu V x) (s, 0))) (V.ac1 s) :=
  iEy V x _
    (b5a (cn5 V x) _ (cCX V x))
    _ (fun r hr hx ↦ gMd V hr hx) D.aD9 hs hx ht
theorem mh4 (V : aqx F T τ₁ τ₂ p)
    (D : aHY V) {x : M} {s : ℝ}
    (hs : s ∈ abF τ₁ τ₂)
    (hx : V.ac1 s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : s ∈ interior ((fun r : ℝ => T - r ^ 2) ⁻¹' J)) :
    ajM F (fun r ↦ T - r ^ 2) V.ac1
        (acy (n := n) V.ac1 (abF τ₁ τ₂))
        (abF τ₁ τ₂) D.aNZ s =
      oX x (aue (aue (aDu V x)) (s, 0) +
        Frame.bly (ac9 F T x)
          (s, aDu V x (s, 0))
          (aue (aDu V x) (s, 0))
          (aue (aDu V x) (s, 0))) (V.ac1 s) :=
  iEy V x _
    (b48 (cn5 V x) _ (cCX V x))
    _ (fun r hr hx ↦ eXe V hr hx) D.aNZ hs hx ht
end PoincareMT.aaE.Variation.Geometry
end
end
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aaE.Variation.Geometry
open aaE.aun aaE.Variation.Frame
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
theorem iiS {J : Set ℝ} (F : bY n M J)
    (T s : ℝ) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (ht : T - s ^ 2 ∈ interior J) (v w : Qa ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun q => ay9 F T x (s, q)))
        (extChartAt (𝓡 n) x y) v w -
      fderiv ℝ (fun q => ay9 F T x (s, q)) (extChartAt (𝓡 n) x y)
        (bly (ac9 F T x) (s, extChartAt (𝓡 n) x y) v w) =
      2 * s ^ 2 * (F.connection (T - s ^ 2)).k8
        (F.connection (T - s ^ 2)).aF y (oX x v y) (oX x w y) := by
  let e := extChartAt (𝓡 n) x
  let D := F.connection (T - s ^ 2)
  let f : M → ℝ := fun z => 2 * s ^ 2 * D.aF z
  have hy' : y ∈ e.source := by simpa only [e, extChartAt_source] using hy
  have hq : e y ∈ e.target := e.map_source hy'
  have hf : Qw (𝓡 n) 𝓘(ℝ, ℝ) ∞ f (e.symm (e y)) := by
    rw [e.left_inv hy']
    exact contMDiffAt_const.mul D.atH.contMDiffAt
  have h := D.gmn x hq hf v w
  dsimp only [e] at h
  rw [← f1x hy v,
    ← f1x hy w, (extChartAt (𝓡 n) x).left_inv hy'] at h
  have aoS : (fun q => ay9 F T x (s, q)) = f ∘ e.symm := rfl
  rw [aoS, qgT F T s x ht hq]
  rw [← abq.cem, ← h]
  exact D.ceg (2 * s ^ 2) D.aF y _ _
end PoincareMT.aaE.Variation.Geometry
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem y7o {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ δ : ℝ → M)
    (I : Set ℝ) (hI : IsOpen I) (htime : I ⊆ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ I)
    (hδ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ δ I)
    (Eγ : agB (n := n) I γ (acy (n := n) γ I))
    (Eδ : agB (n := n) I δ (acy (n := n) δ I))
    (heγ : ∀ s ∈ I, aTN F T γ I Eγ s)
    (heδ : ∀ s ∈ I, aTN F T δ I Eδ s)
    (s0 : ℝ) (hs0 : s0 ∈ I)
    (zW : aQr (n := n) γ s0 = aQr (n := n) δ s0) :
    γ =ᶠ[𝓝 s0] δ := by
  let p := γ s0
  let e := chartAt V p
  have hbase : γ s0 = δ s0 := congrArg Bundle.TotalSpace.proj zW
  have abx : (jV γ s0 : V) = (jV δ s0 : V) :=
    congrArg (fun z : Qu (𝓡 n) M ↦ (z.2 : V)) zW
  let K := (I ∩ γ ⁻¹' e.source) ∩ (I ∩ δ ⁻¹' e.source)
  have hK : IsOpen K := (hγ.continuousOn.isOpen_inter_preimage hI e.open_source).inter
    (hδ.continuousOn.isOpen_inter_preimage hI e.open_source)
  have hsK : s0 ∈ K := by
    refine ⟨⟨hs0, mem_chart_source V p⟩, hs0, ?_⟩
    change δ s0 ∈ e.source
    rw [← hbase]
    exact mem_chart_source V p
  have hKI : K ⊆ I := fun _ ht ↦ ht.1.1
  have hγd : ∀ t ∈ I, Qi (𝓘(ℝ, ℝ)) (𝓡 n) γ t :=
    fun t ht ↦ (hγ.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  have hδd : ∀ t ∈ I, Qi (𝓘(ℝ, ℝ)) (𝓡 n) δ t :=
    fun t ht ↦ (hδ.contMDiffAt (hI.mem_nhds ht)).mdifferentiableAt (by simp)
  let EγK := eXI γ I K hKI hI.uniqueDiffOn hK.uniqueDiffOn hγd Eγ
  let EδK := eXI δ I K hKI hI.uniqueDiffOn hK.uniqueDiffOn hδd Eδ
  let a : ℝ → V := fun t ↦ e (γ t)
  let c : ℝ → V := fun t ↦ e (δ t)
  let f : ℝ → V × V := fun t ↦ (a t, deriv a t)
  let g : ℝ → V × V := fun t ↦ (c t, deriv c t)
  let S : Set (ℝ × (V × V)) :=
    {z | z.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧ z.2.1 ∈ e.target}
  let field := aWu (aqy F T p) (a3n F T p)
  have hS : IsOpen S := (isOpen_Ioo.prod e.open_target).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have aaL : Ql ℝ 1 field S :=
    (euj _ _
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ e.target)
      (isOpen_Ioo.prod e.open_target)
      (bGy F T b hb ko p)
      (dGm F jo T b hb ko p)
      (fun z hz v hv ↦ bUs F T p z hz.2 v hv)).of_le (by simp)
  have hf : ∀ t ∈ K, (t, f t) ∈ S ∧ Qk f (field (t, f t)) t := by
    intro t ht
    refine ⟨⟨htime (hKI ht), e.map_source ht.1.2⟩, ?_⟩
    exact qfN F jo T b hb ko p γ K hK
      (hγ.mono hKI) (fun r hr ↦ hr.1.2) EγK t ht (htime (hKI ht))
      (iFA F T γ I K hKI hI.uniqueDiffOn hK.uniqueDiffOn
        hγd Eγ t ht (heγ t (hKI ht)))
  have hg : ∀ t ∈ K, (t, g t) ∈ S ∧ Qk g (field (t, g t)) t := by
    intro t ht
    refine ⟨⟨htime (hKI ht), e.map_source ht.2.2⟩, ?_⟩
    exact qfN F jo T b hb ko p δ K hK
      (hδ.mono hKI) (fun r hr ↦ hr.2.2) EδK t ht (htime (hKI ht))
      (iFA F T δ I K hKI hI.uniqueDiffOn hK.uniqueDiffOn
        hδd Eδ t ht (heδ t (hKI ht)))
  have h0 : f s0 = g s0 := by
    apply Prod.ext
    · exact congrArg e hbase
    · change deriv a s0 = deriv c s0
      rw [(bWa p γ s0 hsK.1.2 (hγd s0 hs0)).deriv,
        (bWa p δ s0 hsK.2.2 (hδd s0 hs0)).deriv]
      exact congrArg₂ (fun (q : M) (v : V) ↦ (mfderiv (𝓡 n) (𝓡 n) e q) v) hbase abx
  have hfg := jsl S hS field aaL f g s0 (hf s0 hsK).1 h0
    (Filter.Eventually.mono (hK.mem_nhds hsK) (fun t ht ↦ hf t ht))
    (Filter.Eventually.mono (hK.mem_nhds hsK) (fun t ht ↦ hg t ht))
  filter_upwards [hK.mem_nhds hsK, hfg] with t ht he
  exact e.injOn ht.1.2 ht.2.2 (congrArg Prod.fst he)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin n)
def dc2 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ p : M, γ s ∈ (chartAt V p).source ∧
    let a : ℝ → V := fun t ↦ (chartAt V p) (γ t)
    Qk (fun t ↦ (a t, deriv a t))
      (aWu (aqy F T p) (a3n F T p)
        (s, (a s, deriv a s))) s
theorem y7F {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (γ : ℝ → M) (I K : Set ℝ) (hKI : K ⊆ I)
    (hI : Qt ℝ I) (hK : Qt ℝ K)
    (hγ : ∀ s ∈ I, Qi (𝓘(ℝ, ℝ)) (𝓡 n) γ s)
    (E : agB (n := n) I γ (acy (n := n) γ I))
    (s : ℝ) (hs : s ∈ K) :
    aTN F T γ K
      (eXI γ I K hKI hI hK hγ E) s ↔
      aTN F T γ I E s := by
  unfold aTN aUN
  rw [qfP F (fun r ↦ T - r ^ 2) γ I K hKI hI hK hγ E s hs,
    cnv γ K s (hK s hs) (hγ s (hKI hs)),
    cnv γ I s (hI s (hKI hs)) (hγ s (hKI hs))]
theorem iFB {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (p : M) (γ : ℝ → M)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U) (hK : UniqueDiffOn ℝ K)
    (hγ : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (E : agB (n := n) K γ (acy (n := n) γ K))
    (s : ℝ) (hs : s ∈ K) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (hp : γ s ∈ (chartAt V p).source) :
    aTN F T γ K E s ↔
      let a : ℝ → V := fun t ↦ (chartAt V p) (γ t)
      HasDerivAt (fun t ↦ (a t, deriv a t))
        (aWu (aqy F T p) (a3n F T p)
          (s, (a s, deriv a s))) s := by
  let W : Set ℝ := U ∩ γ ⁻¹' (chartAt V p).source
  have hW : IsOpen W :=
    hγ.continuousOn.isOpen_inter_preimage hU (chartAt V p).open_source
  have hsW : s ∈ W := ⟨hKU hs, hp⟩
  let L := K ∩ W
  have hL : UniqueDiffOn ℝ L := hK.inter hW
  have hsL : s ∈ L := ⟨hs, hsW⟩
  have hgd : ∀ t ∈ K, MDifferentiableAt (𝓘(ℝ, ℝ)) (𝓡 n) γ t :=
    fun t ht ↦ (hγ.contMDiffAt (hU.mem_nhds (hKU ht))).mdifferentiableAt (by simp)
  let E' := eXI γ K L Set.inter_subset_left hK hL hgd E
  let a : ℝ → V := fun t ↦ (chartAt V p) (γ t)
  have ha : ContDiffOn ℝ ∞ a W :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun _ ht ↦ ht.2)).contDiffOn
  have hv : ContDiffOn ℝ ∞ (deriv a) W := ha.deriv_of_isOpen hW (by simp)
  have had : ∀ t ∈ L, HasDerivAt a (deriv a t) t :=
    fun t ht ↦ ((ha.contDiffAt (hW.mem_nhds ht.2)).differentiableAt (by simp)).hasDerivAt
  have hvd : HasDerivAt (deriv a) (deriv (deriv a) s) s :=
    ((hv.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)).hasDerivAt
  have hequiv := mlk F jo T b hb ko
    p γ (deriv a) W L hW Set.inter_subset_right hL hv (fun t ht ↦ hgd t ht.1)
    had (fun _ ht ↦ ht.2.2) E' s hsL htime (deriv (deriv a) s) hvd
  rw [← y7F F T γ K L Set.inter_subset_left hK hL hgd E s hsL]
  constructor
  · intro heq
    exact (had s hsL).prodMk (hvd.congr_deriv (hequiv.mp heq))
  · intro hd
    apply hequiv.mpr
    exact hvd.unique hd.snd
theorem f17 {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T b : ℝ) (hb : 0 < b)
    (ko : Set.Icc (T - b) T ⊆ J) (γ : ℝ → M)
    (U K : Set ℝ) (hU : IsOpen U) (hKU : K ⊆ U) (hK : Qt ℝ K)
    (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (E : agB (n := n) K γ (acy (n := n) γ K))
    (s : ℝ) (hs : s ∈ K) (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b)) :
    aTN F T γ K E s ↔ dc2 F T γ s := by
  constructor
  · intro heq
    exact ⟨γ s, mem_chart_source V (γ s),
      (iFB F jo T b hb ko (γ s) γ
        U K hU hKU hK hγ E s hs htime (mem_chart_source V (γ s))).mp heq⟩
  · rintro ⟨p, hp, hd⟩
    exact (iFB F jo T b hb ko p γ
      U K hU hKU hK hγ E s hs htime hp).mpr hd
theorem dc2.congr {J : Set ℝ} {F : bY n M J}
    {T s : ℝ} {γ δ : ℝ → M} (h : dc2 F T γ s)
    (heq : γ =ᶠ[𝓝 s] δ) : dc2 F T δ s := by
  obtain ⟨p, hp, hd⟩ := h
  have ha : (fun t ↦ (chartAt V p) (γ t)) =ᶠ[𝓝 s]
      (fun t ↦ (chartAt V p) (δ t)) := heq.fun_comp (chartAt V p)
  have zW := ha.prodMk ha.deriv
  refine ⟨p, ?_, ?_⟩
  · rwa [← heq.eq_of_nhds]
  · have hd' := hd.congr_of_eventuallyEq zW.symm
    simpa only [ha.eq_of_nhds, ha.deriv_eq] using hd'
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem qhx {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (u v w : E) :
    let q := (chartAt E p).symm y
    let D := F.connection (T - s ^ 2)
    let C : E → E →L[ℝ] E →L[ℝ] E := fun z ↦
      a36 (aqy F T p) (s, z)
    D.connection (fun x ↦ D.connection (aaf p w) x (aaf p v x))
        q (aaf p u q) =
      aaf p (C y u (C y v w) + fderiv ℝ C y u v w) q := by
  dsimp only
  let q := (chartAt E p).symm y
  let D := F.connection (T - s ^ 2)
  let C : E → E →L[ℝ] E →L[ℝ] E := fun z ↦
    a36 (aqy F T p) (s, z)
  let φ : E → E := fun z ↦ C z v w
  let c : M → E := fun x ↦ φ ((chartAt E p) x)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hy
  have hC : ContDiffAt ℝ ∞ C y := by
    have h := dCx (aqy F T p)
      (Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target)
      (isOpen_Ioo.prod (chartAt E p).open_target)
      (bGy F T b hb ko p)
      (fun z hz a ha ↦ bUs F T p z hz.2 a ha)
    exact (h.contDiffAt ((isOpen_Ioo.prod (chartAt E p).open_target).mem_nhds
      ⟨hs, hy⟩)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hφ : DifferentiableAt ℝ φ y :=
    ((hC.clm_apply contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 n) (𝓡 n) c q := by
    have hφ' : MDifferentiableAt (𝓡 n) (𝓡 n) φ ((chartAt E p) q) := by
      simpa only [q, (chartAt E p).right_inv hy] using hφ.mdifferentiableAt
    exact hφ'.comp q ((mdifferentiable_chart (I := 𝓡 n) p).mdifferentiableAt hq)
  have heq : (fun x ↦ D.connection (aaf p w) x (aaf p v x))
      =ᶠ[𝓝 q] (fun x ↦ aaf p (c x) x) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hq] with x hx
    have h := een F T b hb ko p s hs ((chartAt E p) x)
      ((chartAt E p).map_source hx) v w
    rw [(chartAt E p).left_inv hx] at h
    exact h.symm
  have hA (a : E) : D.connection (aaf p a) q (aaf p u q) =
      aaf p (C y u a) q :=
    (een F T b hb ko p s hs y hy u a).symm
  have hconn := qfv D p q hq c hc
    _ heq (aaf p u q) (C y u) hA
  have hcφ : (fun z ↦ c ((chartAt E p).symm z)) =ᶠ[𝓝 y] φ := by
    filter_upwards [(chartAt E p).open_target.mem_nhds hy] with z hz
    exact congrArg φ ((chartAt E p).right_inv hz)
  have hder : mvfderiv (𝓡 n) c q (aaf p u q) = fderiv ℝ C y u v w := by
    rw [y7b p c y u hy hc, hcφ.fderiv_eq]
    have h := ((hC.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const v y)).clm_apply (hasFDerivAt_const w y)
    simpa using congrArg (fun L : E →L[ℝ] E ↦ L u) h.fderiv
  have hcy : c q = C y v w := congrArg φ ((chartAt E p).right_inv hy)
  rw [hder, hcy] at hconn
  exact hconn
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem mkh {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (y : E) (hy : y ∈ (chartAt E p).target) (u v w : E) :
    let q := (chartAt E p).symm y
    let C : E → E →L[ℝ] E →L[ℝ] E := fun z ↦
      a36 (aqy F T p) (s, z)
    (F.connection (T - s ^ 2)).curvature q (aaf p u q)
        (aaf p v q) (aaf p w q) =
      aaf p (ccr C y u v w) q := by
  dsimp only
  let q := (chartAt E p).symm y
  let D := F.connection (T - s ^ 2)
  have hq : q ∈ (chartAt E p).source := (chartAt E p).map_target hy
  have h := (jo.acO n M (F.metric (T - s ^ 2)) D).2.2.2.2
    (chartAt E p).source (chartAt E p).open_source (aaf p u)
    (aaf p v) (aaf p w)
    (biP p u) (biP p v) (biP p w)
    q hq
  rw [← h, aO.abO,
    cZw p u v q hq, map_zero, sub_zero]
  rw [qhx F T b hb ko p s hs y hy u v w,
    qhx F T b hb ko p s hs y hy v u w]
  let L : E →L[ℝ] TangentSpace (𝓡 n) q :=
    (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q).inverse
  change L _ - L _ = L _
  rw [← map_sub]
  congr 1
  dsimp only [ccr]
  abel
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology BigOperators
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem j3z
    {V W : Type*} [Qg V] [Qj ℝ V]
    [Qg W] [Qj ℝ W]
    (B : M → V →L[ℝ] W) (c : M → V) (q : M)
    (hB : Qi (𝓡 n) (𝓘(ℝ, V →L[ℝ] W)) B q)
    (hc : Qi (𝓡 n) (𝓘(ℝ, V)) c q) (X : Qf (𝓡 n) q) :
    mvfderiv (𝓡 n) (fun x ↦ B x (c x)) q X =
      B q (mvfderiv (𝓡 n) c q X) + mvfderiv (𝓡 n) B q X (c q) := by
  let z := (B q, c q)
  have he := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).clm_apply
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hp : HasMFDerivAt (𝓡 n) (𝓘(ℝ, (V →L[ℝ] W) × V))
      (fun x ↦ (B x, c x)) q ((mvfderiv (𝓡 n) B q).prod (mvfderiv (𝓡 n) c q)) := by
    convert! hB.hasMFDerivAt.prodMk hc.hasMFDerivAt using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h := he.hasMFDerivAt.comp q hp
  convert! congrArg (fun L : TangentSpace (𝓡 n) q →L[ℝ] W ↦ L X) h.mfderiv using 1
noncomputable def eXB (T : r6 n M 2)
    (hT : vX T) (p q : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  fpL ((hT.1 q).choose.compLinearMap
    (fun _ ↦ (mfderiv (𝓡 n) (𝓡 n) (chartAt E p) q).inverse.toLinearMap))
set_option backward.isDefEq.respectTransparency false in
theorem iFg (T : r6 n M 2)
    (hT : vX T) (p q : M) (v w : E) :
    eXB T hT p q v w =
      T q ![aaf p v q, aaf p w q] := by
  rw [eXB, iFO, MultilinearMap.compLinearMap_apply,
    ← (hT.1 q).choose_spec]
  congr 1
  funext i
  fin_cases i <;> rfl
theorem qeI (T : r6 n M 2)
    (hT : vX T) (p : M) :
    Qc (𝓡 n) (𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (eXB T hT p)
      (chartAt E p).source := by
  apply gLV.mpr
  intro v w
  have h := hT.2 (chartAt E p).source (chartAt E p).open_source
    (fun i ↦ aaf p (![v, w] i)) (fun i ↦ biP p _)
  apply h.congr
  intro x _
  rw [iFg]
  congr 1
  funext i
  fin_cases i <;> rfl
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem y43 {g : RiemannianMetric n M}
    (D : aO g) (T : r6 n M 2)
    (hT : vX T) (p q : M) (hq : q ∈ (chartAt E p).source)
    (X : Qf (𝓡 n) q) (A : E →L[ℝ] E)
    (hA : ∀ v : E, D.connection (aaf p v) q X = aaf p (A v) q)
    (v w : E) :
    D.j7 T q ![X, aaf p v q, aaf p w q] =
      mvfderiv (𝓡 n) (eXB T hT p) q X v w -
        eXB T hT p q (A v) w - eXB T hT p q v (A w) := by
  classical
  let V := aaf p v q
  let W := aaf p w q
  let c := ey8 p q V
  let d := ey8 p q W
  let B := eXB T hT p
  have hc := (iFv p q hq V).mdifferentiableAt (by simp)
  have hd := (iFv p q hq W).mdifferentiableAt (by simp)
  have hB := ((qeI T hT p).contMDiffAt
    ((chartAt E p).open_source.mem_nhds hq)).mdifferentiableAt (by simp)
  have hcv : c q = v := iFx p q hq v
  have hdw : d q = w := iFx p q hq w
  have heq : (fun x ↦ T x ![FiberBundle.extend E V x, FiberBundle.extend E W x]) =ᶠ[𝓝 q]
      (fun x ↦ B x (c x) (d x)) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hq] with x hx
    rw [iFg, iFw p q x V hx,
      iFw p q x W hx]
  have hder : mvfderiv (𝓡 n)
      (fun x ↦ T x ![FiberBundle.extend E V x, FiberBundle.extend E W x]) q X =
      B q v (mvfderiv (𝓡 n) d q X) + B q (mvfderiv (𝓡 n) c q X) w +
        mvfderiv (𝓡 n) B q X v w := by
    rw [mvfderiv, heq.mfderiv_eq]
    change mvfderiv (𝓡 n) (fun x ↦ B x (c x) (d x)) q X = _
    rw [j3z (fun x ↦ B x (c x)) d q (hB.clm_apply hc) hd X,
      j3z B c q hB hc X, hcv, hdw, ContinuousLinearMap.add_apply]
    ring
  have jMU (a : Qf (𝓡 n) q) : Function.update ![V, W] (0 : Fin 2) a = ![a, W] := by
    funext i
    fin_cases i <;> simp
  have lJy (a : Qf (𝓡 n) q) : Function.update ![V, W] (1 : Fin 2) a = ![V, a] := by
    funext i
    fin_cases i <;> simp
  have htail : (fun i : Fin 2 ↦ ![X, V, W] i.succ) = ![V, W] := rfl
  have aKL : (fun x ↦ T x (fun i : Fin 2 ↦ FiberBundle.extend E (![V, W] i) x)) =
      (fun x ↦ T x ![FiberBundle.extend E V x, FiberBundle.extend E W x]) := by
    funext x
    congr 1
    funext i
    fin_cases i <;> rfl
  unfold aO.j7
  change mvfderiv (𝓡 n)
      (fun x ↦ T x (fun i : Fin 2 ↦ FiberBundle.extend E (![X, V, W] i.succ) x)) q X -
      (∑ i : Fin 2, T q (Function.update (fun j : Fin 2 ↦ ![X, V, W] j.succ) i
        (D.connection (FiberBundle.extend E (![X, V, W] i.succ)) q X))) = _
  simp only [Matrix.cons_val_succ]
  rw [aKL, Fin.sum_univ_two, jMU, lJy]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [j3b D p q hq X A hA v,
    j3b D p q hq X A hA w]
  rw [← iFg T hT p q _ w, ← iFg T hT p q v _, hder]
  simp only [map_add, ContinuousLinearMap.add_apply]
  ring
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem qfX {J : Set ℝ}
    (F : bY n M J) (t0 : ℝ) (γ : ℝ → M) (I : Set ℝ)
    (hI : IsOpen I) (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ I)
    (H : agB (n := n) I γ (acy γ I))
    (s : ℝ) (hs : s ∈ I) (f : M → ℝ) (O : Set M) (hO : IsOpen O)
    (hpO : γ s ∈ O) (hf : Qc (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f O) :
    deriv (deriv (fun r ↦ f (γ r))) s =
      (F.connection t0).k8 f (γ s) (jV γ s) (jV γ s) +
        mvfderiv (𝓡 n) f (γ s)
          (ajM F (fun _ ↦ t0) γ (acy γ I) I H s) := by
  let p := γ s
  let e := chartAt E p
  let W := I ∩ γ ⁻¹' e.source
  have hW : IsOpen W := hγ.continuousOn.isOpen_inter_preimage hI e.open_source
  have hsW : s ∈ W := ⟨hs, mem_chart_source E p⟩
  let y : ℝ → E := fun r ↦ e (γ r)
  have hy : Ql ℝ ∞ y W :=
    (contMDiffOn_chart.comp (hγ.mono Set.inter_subset_left) (fun r hr ↦ hr.2)).contDiffOn
  have hdy : ContDiffOn ℝ ∞ (deriv y) W := hy.deriv_of_isOpen hW (by simp)
  have hγd (r : ℝ) (hr : r ∈ I) : Qi (𝓘(ℝ, ℝ)) (𝓡 n) γ r :=
    (hγ.contMDiffAt (hI.mem_nhds hr)).mdifferentiableAt (by simp)
  have hyd (r : ℝ) (hr : r ∈ W) : Qk y (deriv y r) r :=
    ((hy.contDiffAt (hW.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hrep : ∀ r ∈ I ∩ W,
      aaf p (deriv y r) (γ r) = acy (n := n) γ I r := by
    intro r hr
    exact (bOK p γ r (deriv y r) hr.2.2
      (hγd r hr.1) (hyd r hr.2)).trans
      (cnv γ I r (hI.uniqueDiffOn r hr.1) (hγd r hr.1)).symm
  have hys : deriv y s = jV (n := n) γ s := by
    have h := (bWa p γ s hsW.2 (hγd s hs)).deriv
    change deriv y s = mfderiv (𝓡 n) (𝓡 n) e p (jV γ s) at h
    rw [show e = chartAt E p from rfl, mlm] at h
    exact h
  have abx := cnv γ I s (hI.uniqueDiffOn s hs) (hγd s hs)
  have hpull := mj7 F (fun _ ↦ t0) p γ
    (acy (n := n) γ I) I W H s hs hW hsW (hI.uniqueDiffOn s hs)
    (hγd s hs) (deriv y) hdy (fun r hr ↦ hr.2.2) hrep (deriv (deriv y) s)
    (((hdy.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)).hasDerivAt)
  rw [abx, hys] at hpull
  change ajM F (fun _ ↦ t0) γ (acy γ I) I H s =
    aaf p (deriv (deriv y) s) p +
      (F.connection t0).connection (aaf p (jV γ s)) p
        (jV γ s) at hpull
  rw [ccs] at hpull
  let V := e.target ∩ e.symm ⁻¹' O
  have he : Qc (𝓡 n) (𝓡 n) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hV : IsOpen V := he.continuousOn.isOpen_inter_preimage e.open_target hO
  have hpV : e p ∈ V := ⟨e.map_source (mem_chart_source E p), by
    change e.symm (e p) ∈ O
    rwa [e.left_inv (mem_chart_source E p)]⟩
  let φ : E → ℝ := fun z ↦ f (e.symm z)
  have hφ : Ql ℝ ∞ φ V :=
    (hf.comp (he.mono Set.inter_subset_left) (fun z hz ↦ hz.2)).contDiffOn
  have g9w : ContDiffAt ℝ ∞ φ (e p) := hφ.contDiffAt (hV.mem_nhds hpV)
  have heq : f =ᶠ[𝓝 p] (fun q ↦ φ (e q)) := by
    filter_upwards [e.open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact congrArg f (e.left_inv hq).symm
  have fO (v : E) : mvfderiv (𝓡 n) f p v = fderiv ℝ φ (e p) v :=
    fis p f φ
      (g9w.differentiableAt (by simp)) heq v
  have hDφ : Qv ℝ (fderiv ℝ φ) (e p) :=
    (g9w.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have heval (v : E) : fderiv ℝ (fun z ↦ fderiv ℝ φ z v) (e p) v =
      fderiv ℝ (fderiv ℝ φ) (e p) v v := by
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
      (hDφ.hasFDerivAt.clm_apply (hasFDerivAt_const v (e p))).fderiv
  have hH := gAk (F.connection t0) f p O hO hpO hf
    (jV γ s) (jV γ s)
  change (F.connection t0).k8 f p (jV γ s) (jV γ s) =
    fderiv ℝ (fun z ↦ fderiv ℝ φ z (jV γ s)) (e p) (jV γ s) -
      fderiv ℝ φ (e p) ((F.connection t0).connection
        (aaf p (jV γ s)) p (jV γ s)) at hH
  rw [heval] at hH
  have aak : (fun r ↦ f (γ r)) =ᶠ[𝓝 s] (fun r ↦ φ (y r)) := by
    filter_upwards [hW.mem_nhds hsW] with r hr
    exact congrArg f (e.left_inv hr.2).symm
  rw [aak.deriv.deriv_eq, lv2 φ y s g9w (hy.contDiffAt (hW.mem_nhds hsW)),
    hys, hH, fO, hpull, map_add]
  ring
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
set_option backward.isDefEq.respectTransparency false in
theorem mkj {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (f : M → ℝ) (hf : Qc (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (chartAt E p).source) :
    ∃ H : E →L[ℝ] E →L[ℝ] ℝ,
      ∀ U V : E, (F.connection (T - s ^ 2)).k8 f p U V = H U V := by
  let φ : E → ℝ := fun y ↦ f ((chartAt E p).symm y)
  let y0 := (chartAt E p) p
  let C := a36 (aqy F T p) (s, y0)
  have hφ : Ql ℝ ∞ φ (chartAt E p).target :=
    (hf.comp contMDiffOn_chart_symm (fun y hy ↦ (chartAt E p).map_target hy)).contDiffOn
  have hy : y0 ∈ (chartAt E p).target := (chartAt E p).map_source (mem_chart_source E p)
  have hD : Qv ℝ (fderiv ℝ φ) y0 :=
    (((hφ.contDiffAt ((chartAt E p).open_target.mem_nhds hy)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp))
  let H : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ φ) y0 -
    (ContinuousLinearMap.compL ℝ E E ℝ (fderiv ℝ φ y0)).comp C
  refine ⟨H, ?_⟩
  intro U V
  have hd : fderiv ℝ (fun y ↦ fderiv ℝ φ y V) y0 U =
      fderiv ℝ (fderiv ℝ φ) y0 U V := by
    have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const V y0)
    simpa using congrArg (fun L : E →L[ℝ] ℝ ↦ L U) h.fderiv
  rw [qe7 (F.connection (T - s ^ 2)) f p hf U V]
  change fderiv ℝ (fun y ↦ fderiv ℝ φ y V) y0 U -
    fderiv ℝ φ y0 ((F.connection (T - s ^ 2)).connection (aaf p V) p U) = H U V
  rw [hd, ← eXD F T b hb ko p s hs U V]
  rfl
theorem y5j {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (s : ℝ) (hs : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (f : M → ℝ) (hf : ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ)) ∞ f (chartAt E p).source)
    {ι : Type*} [Fintype ι] :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
      ⟨(F.metric (T - s ^ 2)).toRiemannianMetric⟩
    ∀ e : OrthonormalBasis ι ℝ (TangentSpace (𝓡 n) p),
      (∑ i, (F.connection (T - s ^ 2)).k8 f p (e i) (e i)) =
        (F.connection (T - s ^ 2)).laplacian f p := by
  obtain ⟨H, hH⟩ := mkj F T b hb ko p s hs f hf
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
theorem b1D (jo : kD.{u})
    {g : RiemannianMetric n M} (D : aO g) :
    Qp (𝓡 n) (𝓘(ℝ, ℝ)) ∞ D.aF :=
  jAW g D.v9 (jo.acO n M g D).2.1
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem fpZ (p : M) (γ : ℝ → M)
    (P : ∀ t, Qf (𝓡 n) (γ t)) (U : Set ℝ)
    (hP : Qc (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun t ↦ (⟨γ t, P t⟩ : Qu (𝓡 n) M)) U)
    (hq : ∀ t ∈ U, γ t ∈ (chartAt E p).source) :
    Ql ℝ ∞ (fun t ↦ mfderiv (𝓡 n) (𝓡 n) (chartAt E p) (γ t) (P t)) U := by
  have h := (cP9 p).comp hP (fun t ht ↦ hq t ht)
  exact h.contDiffOn.snd
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem y55 {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (γ : ℝ → M) (P : ∀ t, Qf (𝓡 n) (γ t))
    (K U : Set ℝ) (H : agB (n := n) K γ P)
    (hU : IsOpen U) (hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ γ U)
    (hq : ∀ t ∈ U, γ t ∈ (chartAt E p).source)
    (v : ℝ → E) (hv : Ql ℝ ∞ v U)
    (hrep : ∀ t ∈ K ∩ U, aaf p (v t) (γ t) = P t)
    (s : ℝ) (hs : s ∈ K) (hsU : s ∈ U) (hKd : UniqueDiffWithinAt ℝ K s)
    (htime : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b))
    (heq : ∀ w : Qf (𝓡 n) (γ s),
      (F.metric (T - s ^ 2)).inner (γ s)
        (ajM F (fun r ↦ T - r ^ 2) γ P K H s) w =
        -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) w) :
    Qk v (c3C (aqy F T p)
      (s, (chartAt E p) (γ s)) (deriv (fun r ↦ (chartAt E p) (γ r)) s) (v s)) s := by
  let e := chartAt E p
  let y : ℝ → E := fun t ↦ e (γ t)
  let g := F.metric (T - s ^ 2)
  let L := (mfderiv (𝓡 n) (𝓡 n) e (γ s)).inverse
  let c := a9u (aqy F T p) (s, y s) (deriv y s) (v s)
  let B := c3C (aqy F T p) (s, y s) (deriv y s) (v s)
  have hlinv : (mfderiv (𝓡 n) (𝓡 n) e (γ s)).IsInvertible :=
    ⟨(mdifferentiable_chart (I := 𝓡 n) p).mfderiv (hq s hsU), rfl⟩
  have hpull : ajM F (fun r ↦ T - r ^ 2) γ P K H s =
      L (deriv v s + c) :=
    fp6 F T b hb ko p γ P K U H
      hU hγ hq v hv hrep s hs hsU hKd htime
  have hconn := een F T b hb ko p s htime
    (y s) (e.map_source (hq s hsU)) (deriv y s) (v s)
  dsimp only [y] at hconn
  rw [e.left_inv (hq s hsU)] at hconn
  have href (w : E) : g.inner (γ s) (L (B + c)) (L w) =
      -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) (L w) := by
    have h := mkG F T b hb ko p s htime
      (y s) (e.map_source (hq s hsU)) (deriv y s) (v s) w
    dsimp only [y] at h
    rw [e.left_inv (hq s hsU), ← hconn, hrep s ⟨hs, hsU⟩] at h
    change g.inner (γ s) (L B + L c) (L w) =
      -(2 * s) * (F.connection (T - s ^ 2)).e4 (γ s) (P s) (L w) at h
    simpa only [map_add] using h
  have hpair (w : E) : g.inner (γ s) (L (deriv v s - B)) (L w) = 0 := by
    have h1 := heq (L w)
    rw [hpull] at h1
    have h2 := href w
    change g.inner (γ s) (L (deriv v s + c)) (L w) = _ at h1
    simp only [map_add, add_apply] at h1 h2
    simp only [map_sub, sub_apply]
    linarith
  have hzero : L (deriv v s - B) = 0 := by
    by_contra hne
    exact (ne_of_gt (g.pos (γ s) (L (deriv v s - B)) hne)) (hpair (deriv v s - B))
  have hderiv : deriv v s = B := by
    apply sub_eq_zero.mp
    apply hlinv.inverse.injective
    exact hzero.trans L.map_zero.symm
  exact ((hv.contDiffAt (hU.mem_nhds hsU)).differentiableAt (by simp)).hasDerivAt.congr_deriv hderiv
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.xT
export PoincareMT.aaE.Variation.Geometry
  (j2M)
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T a b : ℝ} {p : adA F T a b}
local notation "Q" => EuclideanSpace ℝ (Fin n)
theorem y4P (V : aqx F T a b p)
    (s : ℝ) (hs : s ∈ abF a b) :
    V.ac1 s = p.curve (s ^ 2) :=
  (V.azL s hs 0 ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩).trans
    (V.at_zero (s ^ 2))
set_option backward.isDefEq.respectTransparency false in
theorem qeA (V : aqx F T a b p)
    (s : ℝ) (hs : s ∈ abF a b) :
    (atq V s : Q) = aTj V (s ^ 2) := by
  have heq : V.wJ s =ᶠ[𝓝 (0 : ℝ)] V.family (s ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Set.Ioo (-V.radius) V.radius from
        ⟨neg_lt_zero.mpr V.radius_pos, V.radius_pos⟩)] with u hu
    exact V.azL s hs u hu
  have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
  have hv := congrArg (fun L : ℝ →L[ℝ] Q ↦ L 1) hd
  have hcast (x y : M) (h : x = y) (v : Qf (𝓡 n) x) :
      (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
    cases h
    rfl
  unfold aTj
  rw [hcast]
  exact hv
theorem qeB (iE : ℝ) (aaJ : 0 < iE)
    (hmax : b < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (R : a1F p) (V : aqx F T a b p)
    (E : agB (abF a b)
      V.ac1 (atq V)) :
    ∃ D : bJJ R (aTj V),
      ∀ s ∈ abF a b,
        (D.cCV s : Q) = ajM F (fun r ↦ T - r ^ 2)
          V.ac1 (atq V) (abF a b) E s := by
  let K := abF a b
  have hbase (s : ℝ) (hs : s ∈ K) : R.curve s = V.ac1 s :=
    (R.agrees s hs).trans (y4P V s hs).symm
  let Y : ∀ s, Qf (𝓡 n) (R.curve s) := fun s ↦ E.extension s (R.curve s)
  let E' : agB K R.curve Y := {
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := by
      intro s hs
      rw [hbase s hs]
      exact E.arY s hs
    smooth := E.smooth
    agrees := fun _ _ ↦ rfl
  }
  have hKd : Qt ℝ K := uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  have htime : K ⊆ Set.Ioo (-Real.sqrt iE) (Real.sqrt iE) := by
    intro s hs
    exact ⟨(neg_lt_zero.mpr (Real.sqrt_pos.mpr aaJ)).trans_le
      ((Real.sqrt_nonneg a).trans hs.1),
      hs.2.trans_lt (Real.sqrt_lt_sqrt (p.nonnegative.trans p.ordered.le) hmax)⟩
  obtain ⟨E2⟩ := mj9 F T iE aaJ ko
    R.curve Y R.domain K R.acq R.adn isCompact_Icc hKd htime R.smooth E'
  let D : bJJ R (aTj V) := {
    field := Y
    agrees := by
      intro s hs
      have hcast (x y : M) (h : x = y) (v : Qf (𝓡 n) x) :
          (h ▸ v : TangentSpace (𝓡 n) y) = (show TangentSpace (𝓡 n) y from v) := by
        cases h
        rfl
      rw [hcast]
      change (E.extension s (R.curve s) : Q) = aTj V (s ^ 2)
      rw [hbase s hs]
      exact (E.agrees s hs).trans (qeA V s hs)
    extension := E'
    bCX := E2
  }
  refine ⟨D, ?_⟩
  intro s hs
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n)
    (fun r hr ↦ hbase r hr) hs
  have abx : (acy (n := n) R.curve K s : Q) =
      acy (n := n) V.ac1 K s :=
    congrArg (fun L : ℝ →L[ℝ] Q ↦ L 1) hd
  change (deriv (fun r ↦ E.extension r (R.curve s)) s +
      (F.connection (T - s ^ 2)).connection (E.extension s) (R.curve s)
        (acy (n := n) R.curve K s) : Q) =
    deriv (fun r ↦ E.extension r (V.ac1 s)) s +
      (F.connection (T - s ^ 2)).connection (E.extension s) (V.ac1 s)
        (acy (n := n) V.ac1 K s)
  rw [abx, hbase s hs]
theorem qeC (V : aqx F T a b p) :
    Nonempty (agB (abF a b)
      V.ac1 (atq V)) := by
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  obtain ⟨hU, hKU, hY⟩ := qez V
  have hf : Qc (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z ↦ V.wJ z.1 z.2) V.awH := by
    convert! V.azM using 1 <;>
      simp only [modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hi : Qp (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ)) ∞ (fun s : ℝ ↦ (s, (0 : ℝ))) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hγ : Qc (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    hf.comp hi.contMDiffOn (fun s hs ↦ hs)
  exact eem V.ac1 (atq V)
    U (abF a b) hU hKU isCompact_Icc hγ hY
theorem y4Q (iE : ℝ) (aaJ : 0 < iE)
    (hmax : b < iE) (ko : Set.Icc (T - iE) T ⊆ J)
    (R : a1F p) (V : aqx F T a b p) :
    Nonempty (bJJ R (aTj V)) := by
  obtain ⟨E⟩ := qeC V
  obtain ⟨D, _⟩ := qeB iE aaJ hmax ko R V E
  exact ⟨D⟩
end PoincareMT.xT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {a b : ℝ}
theorem aRX.identities {F : bY n M (Set.Icc a b)}
    (G : aRX F) : k1U G where
  bdJ := G.charts.b1a
  gsC := G.gsC
  jrz := G.jrz
  jrA := G.jrA
  wA_time_vertical := fun q V => G.qkP q (G.charts.horizontal q V)
  fIP := G.fIP
  jrB := G.jrB
  jrC := G.jrC
  gauss := G.gauss
  jrD := G.jrD
theorem yTO [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) :
    ∃ G : aRX F, k1U G := by
  obtain ⟨C⟩ := zoO (n := n) (M := M) a b
  obtain ⟨G⟩ := zoP F C
  exact ⟨G, G.identities⟩
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology ContinuousMap
universe u
namespace PoincareMT.je
variable {F : kW.{u}} {origin scale c : ℝ}
  {U V : Set (F.slice origin).carrier}
theorem xzA
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (f : rJ F (F.slice origin) origin scale (Icc 0 c) V)
    (hc : 0 < c) (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    (based : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (cJV : ∀ h x, x ∈ V → HEq (f.forward 0 h x) x)
    (y : (F.slice origin).carrier) (hyU : y ∈ U) (hyV : y ∈ V)
    (kO : ∀ i, Disjoint (rH.b6L e hU hT r hr hr' '' U)
      ((F.event (origin + c / scale) hT).vP i).b9.lK) :
    ∀ x ∈ U, ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).acu := by
  let event := F.event (origin + c / scale) hT
  let pre := fun x => (event.abr ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x)
  have hpre : IsPreconnected (pre '' U) :=
    e.pon hconnected hT r hr hr'
  have xzB : ∀ i, Disjoint (pre '' U)
      (event.aaA.inverse '' (event.vP i).b9.lK) :=
    rH.ppY P ab5 e hU hT r hr hr'
      kO r hr hr'
  have heq : e.forward r hr y = f.forward r ⟨hr.1, hr.2.le⟩ y := by
    apply rH.ebb e f hr.1
      (fun _ hs => ⟨hs.1, hs.2.trans_lt hr.2⟩)
      (fun _ hs => ⟨hs.1, hs.2.trans hr.2.le⟩) y hyU hyV
    exact eq_of_heq ((based _ y hyU).trans (cJV _ y hyV).symm)
  have ana : pre y ∈ interior event.acu := by
    dsimp only [pre]
    rw [heq]
    exact f.aVR c ⟨hc.le, le_rfl⟩ hT r ⟨hr.1, hr.2.le⟩ hr' y hyV
  intro x hx
  by_contra hnot
  have hall := event.pqk hpre xzB
    ⟨pre x, mem_image_of_mem pre hx, hnot⟩
  exact (hall (mem_image_of_mem pre hyU)) ana
theorem xzC
    (P : aqZ.{u}) (ab5 : ai7 F)
    {K D k : ℝ} (hK : 0 < K) (hD : 0 < D) (hk : 0 < k)
    (O : adG F)
    {constants : agd} (setup : a76 constants)
    {start nO aKn : ℝ}
    (aSb : cbR setup F O start nO aKn)
    (hdelta : aKn ≤ rH.flv.{u} hK hD hk)
    (e : rJ F (F.slice origin) origin scale (Ico 0 c) U)
    (f : rJ F (F.slice origin) origin scale (Icc 0 c) V)
    (hc : 0 < c) (hU : IsOpen U) (hconnected : IsPreconnected U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (htime : origin + c / scale ∈ abg O ∩ Ici start)
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈
      Ico (F.event (origin + c / scale) hT).kQ (origin + c / scale))
    (based : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (cJV : ∀ h x, x ∈ V → HEq (f.forward 0 h x) x)
    (y : (F.slice origin).carrier) (hyU : y ∈ U) (hyV : y ∈ V)
    (g0 : k5) {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (sphere : C(aZ, g0.metric.ball 0 R))
    (transport : C(g0.metric.ball 0 R, (F.event (origin + c / scale) hT).terminal.carrier))
    (himage : range transport = rH.b6L e hU hT r hr hr' '' U)
    (hscalar : ∀ x, (F.event (origin + c / scale) hT).aZZ.aF
      (transport x) ≤ K / h ^ 2)
    (hdiam : ∀ x z, (F.event (origin + c / scale) hT).ani.edist
      (transport x) (transport z) < ENNReal.ofReal (h * D))
    (hsmooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (transport.comp sphere))
    (ajq : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (transport.comp sphere) z))
    (adH : ∀ z, ∀ u v : TangentSpace (𝓡 2) z,
      let map := transport.comp sphere
      let deriv := mfderiv (𝓡 2) (𝓡 3) map z
      0 < (F.event (origin + c / scale) hT).ani.inner (map z) (deriv u) (deriv u) *
        (F.event (origin + c / scale) hT).ani.inner (map z) (deriv v) (deriv v) -
          ((F.event (origin + c / scale) hT).ani.inner (map z) (deriv u) (deriv v)) ^ 2 →
        k / h ^ 2 < (F.event (origin + c / scale) hT).aZZ.oH
          (map z) (deriv u) (deriv v)) :
    ∀ x ∈ U, ((F.event (origin + c / scale) hT).abr
      ⟨origin + r / scale, hr'⟩).symm (e.forward r hr x) ∈
        interior (F.event (origin + c / scale) hT).acu := by
  have kO := rH.pqb hK hD hk O setup
    aSb hdelta hT htime g0 hR hh sphere transport hscalar hdiam hsmooth ajq adH
  apply xzA P ab5 e f hc hU hconnected
    hT r hr hr' based cJV y hyU hyV
  simpa only [himage] using kO
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.wI
theorem jUk {g0 : k5}
    (P : bTO.{u} g0) {c theta A : ℝ}
    (hc : 0 < c) (lX : theta < 1) (hA : 0 < A)
    (apU : ∀ s ∈ Ico 0 P.agW.flow.base.lifetime, ∀ x : cZ,
      c / (1 - s) ≤ (P.agW.flow.connection s).aF x) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 / 2 ∧
      ∀ (F : kW.{u}) (_hinitial : F.n5 = g0)
        (S : anL F.n5),
      HEq S P.agW.flow →
      ∀ (t : ℝ) (hT : t ∈ F.lG) (_hn : Nonempty (F.slice t).carrier)
        (i : Fin (F.event t hT).w6) (J : Set ℝ) (U : Set (F.slice t).carrier)
        (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J U)
        (initial : asT F t hT i A),
      atT F S A eta e initial.chart →
      0 < F.parameters.h t → ∀ (s : ℝ) (hs : s ∈ J), s ≤ theta →
      ∀ x ∈ F.n5.metric.ball 0 A,
        c / (2 * (1 - s) * (F.parameters.h t) ^ 2) ≤
          (F.connection (t + s / ((F.parameters.h t)⁻¹ ^ 2))).aF
            (e.forward s hs (initial.chart x)) := by
  let K : Set cZ := {x | g0.metric.edist 0 x ≤ ENNReal.ofReal A}
  obtain ⟨eta, jh, a5R, hbound⟩ :=
    yi5 P hc lX apU
      (M36.byJ g0 hA.le)
  refine ⟨eta, jh, a5R, ?_⟩
  intro F z5 S hS t hT hn i J U e initial comparison hh s hs hst x hx
  have htime : s ∈ Icc 0 theta := ⟨(comparison.choose_spec.2.2.1 s hs).1, hst⟩
  have hKx : x ∈ K := by
    dsimp only [K]
    rw [← z5]
    change F.n5.metric.edist 0 x ≤ ENNReal.ofReal A
    change F.n5.metric.edist 0 x < ENNReal.ofReal A at hx
    exact le_of_lt hx
  have nQ : 2 ≤ ⌊eta⁻¹⌋₊ := by
    apply Nat.le_floor
    have := (le_div_iff₀ jh).mpr (show (2 : ℝ) * eta ≤ 1 by linarith)
    simpa only [one_div, Nat.cast_ofNat] using this
  have hU : IsOpen (F.n5.metric.ball 0 A) :=
    (aVT initial).open_source
  have himage : initial.chart '' F.n5.metric.ball 0 A = U :=
    comparison.choose_spec.2.2.2.1
  have hUopen : IsOpen U := himage ▸ (aVT initial).open_target
  have hmap : MapsTo initial.chart (F.n5.metric.ball 0 A) U := by
    intro y hy
    exact himage ▸ mem_image_of_mem initial.chart hy
  have hsmooth := ivP e hUopen hU initial.a4n hmap s hs
  have hscalar : c / (2 * (1 - s)) ≤ rH.aFc
      (aaI.aax (a6Z e initial.chart s hs) x) := by
    have c8J := hbound s htime (F.n5.metric.ball 0 A) hU
      (a6Z e initial.chart s hs) hsmooth x hKx hx
    apply c8J
    intro j hj
    have he := (lZE e initial.chart comparison jh s hs hx
      (hj.trans nQ)).le
    cases z5
    cases hS
    exact he
  rw [pKt e initial comparison hh s hs hx] at hscalar
  have hsq : 0 < (F.parameters.h t) ^ 2 := sq_pos_of_pos hh
  rw [div_mul_eq_div_div]
  exact (div_le_iff₀ hsq).mpr (by simpa only [mul_comm] using hscalar)
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology
universe u
open PoincareMT.adY
namespace PoincareMT.M45
open M36 rH aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance afm2 :
    Qg (aaT 3) :=
  ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance afm3 :
    Qj ℝ (aaT 3) :=
  ContinuousLinearMap.toNormedSpace
variable {epsilon : ℝ} (S : b2x.{u} epsilon)
theorem b2x.yqq (hepsilon : 0 < epsilon)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d)) :
    aSW (fun n p =>
      (S.input n).gKs (S.point n) (S.time n) p -
        apG (S.time n) p) (fun _ => 0) atTop := by
  let T := S.maA hepsilon
  let A := fun n => (S.input n).dVt (S.point n)
    (-(S.input n).aBI)
  let C := fun n => (S.input n).dd9 (S.point n) 0
  let D := fun n => (S.input n).dd9 (S.point n) (S.f0l n)
  let r := fun n => (S.input n).aNh.b9.scale ^ 2
  let s := fun n => -(S.input n).aBI
  have hAs (n : ℕ) : ContDiffAt ℝ ∞ (A n) 0 :=
    ((T n).iBt _).smooth.contDiffAt
      ((T n).c3k.mem_nhds (T n).f0k)
  have hCs (n : ℕ) : ContDiffAt ℝ ∞ (C n) 0 :=
    ((T n).gKr 0).smooth.contDiffAt
      ((T n).dFM.mem_nhds (T n).gKq)
  have hDs (n : ℕ) : ContDiffAt ℝ ∞ (D n) 0 :=
    ((T n).gKr _).smooth.contDiffAt
      ((T n).dFM.mem_nhds (T n).gKq)
  have jw (n : ℕ) : ContDiffAt ℝ ∞ (T n).phi 0 :=
    (T n).smooth.contDiffAt ((T n).c3k.mem_nhds (T n).f0k)
  have hA : a9m A (fun _ => 0) (apG (-d)) 0 atTop :=
    S.maB hepsilon hlim S.point (S.iBw hepsilon)
  have hC : a9m C (fun _ => 0) (apG 0) 0 atTop :=
    S.p0R hepsilon
  have hH := S.jYX hepsilon (fun _ => 0) (fun _ => by norm_num)
  have hr : atTop.IsBoundedUnder (· ≤ ·) (fun n => ‖r n‖) :=
    (S.p0S hepsilon hd.1 hlim).norm.isBoundedUnder_le
  have hts : atTop.IsBoundedUnder (· ≤ ·) (fun n => ‖S.time n - s n‖) := by
    refine ⟨2, ?_⟩
    change ∀ᶠ n in atTop, ‖S.time n - s n‖ ≤ 2
    apply Eventually.of_forall
    intro n
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    dsimp only [s]
    constructor <;> linarith [(S.agF n).1, (S.agF n).2,
      (S.input n).dqI, S.fo2 n]
  have yJ := yqh
    (A := A) (C := C) (D := D) (phi := fun n => (T n).phi)
    (r := r) (s := s) (t := S.time) (tau := S.f0l)
    (by linarith [hd.1] : -d < 1) hAs hCs hDs jw (fun n => (T n).center)
    (fun n => ((T n).iBt _).invertible 0 (T n).f0k)
    (fun n => ((T n).gKr 0).invertible 0 (T n).gKq)
    hA hC (S.p0Q hepsilon) hH
    (S.jYX hepsilon S.f0l S.yqr)
    (S.yqn hepsilon hd hlim) hr hts (fun n => ?_)
    (fun n => eventually_of_mem ((T n).c3k.mem_nhds (T n).f0k)
      (T n).exb) (fun n => (T n).p0E)
  · apply yJ.congr
    intro n
    have he := (T n).p0D (S.f0l n)
    rw [S.p0T n] at he
    filter_upwards [he] with p hp
    exact congrArg (fun B : aaT 3 => B - apG (S.time n) p)
      hp.symm
  · have ht := S.p0T n
    dsimp only [r, s]
    nlinarith only [ht]
theorem b2x.yqs (hepsilon : 0 < epsilon)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun n => (S.input n).aBI) atTop (𝓝 d)) :
    aSW (fun n p => amj
      ((S.input n).chO (S.input n).aG7.coordinate (S.time n))
      (S.point n).1 (S.point n).2 p - apG (S.time n) p)
      (fun _ => 0) atTop := by
  apply (S.yqq hepsilon hd hlim).congr
  intro n
  apply Eventually.of_forall
  intro p
  simp only [a1Y.chO, if_neg (not_le.mpr (S.iBx n)),
    a1Y.gKs]
end PoincareMT.M45
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD.brk
variable {aEB : RiemannianMetric 3 cZ} {aCD : ℕ → Type}
  [∀ k, Qb (aCD k)] [∀ k, Qe cZ (aCD k)]
  [∀ k, Qh (𝓡 3) ∞ (aCD k)] (A : brk aEB aCD)
theorem wZP (aVS : aO aEB)
    (P : kD.{0}) (hcomplete : mC aEB) :
    ∃ H : bY 3 cZ (Ico 0 A.time),
      H.metric 0 = aEB ∧ HEq (H.connection 0) aVS ∧
        (∀ t ∈ Ico 0 A.time, mC (H.metric t)) ∧
        ∀ t ∈ Ico 0 A.time, ∀ x : cZ,
          |(H.connection t).iQ x| ≤ A.apC 0 := by
  obtain ⟨G⟩ := w0Y A P
  refine ⟨G.cB0 aVS P, G.lQi aVS P,
    G.lQj aVS P, ?_, ?_⟩
  · exact fun _ ht => G.lP8 aVS P hcomplete ht
  · exact fun _ ht x => G.jQw aVS P ht x
end PoincareMT.nD.brk
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD.bAX
open aaI
variable {g0 : k5} {A : brj g0}
  (G : bAX A)
theorem lQk (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    ((G.cB0 P).connection t).iQ x ≤ A.apC 0 := by
  classical
  have hex (k : ℕ) :
      ∃ data : Σ g : RiemannianMetric 3 cZ, aO g,
        x ∈ bGe g0 (G.subsequence k) →
          aax data.1.jd x =
              aax (A.coefficients (G.subsequence k) t) x ∧
            data.2.iQ x ≤ A.apC 0 := by
    by_cases hx : x ∈ bGe g0 (G.subsequence k)
    · obtain ⟨g, D, nQ, hnorm⟩ := A.lQl
        (G.subsequence k) ⟨ht.1, ht.2.le⟩ hx
      exact ⟨⟨g, D⟩, fun _ => ⟨nQ, hnorm⟩⟩
    · exact ⟨G.cTc P t, fun h => (hx h).elim⟩
  choose data z4 using hex
  have hsource : ∀ᶠ k : ℕ in atTop, x ∈ bGe g0 (G.subsequence k) := by
    filter_upwards [G.strictMono.tendsto_atTop.eventually
      (eUe g0 (isCompact_singleton (x := x)))] with k hk
    exact hk (mem_singleton x)
  have nQ : Tendsto (fun k => aax (data k).1.jd x) atTop
      (𝓝 (aax (G.adP P t).jd x)) := by
    apply (G.lQm P ht x).congr'
    filter_upwards [hsource] with k hk
    exact (z4 k hk).1.symm
  have hnorm := aO.kIJ
    (fun k => (data k).2) (G.dED P t) x
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    nQ.fst_nhds nQ.snd_nhds.fst_nhds nQ.snd_nhds.snd_nhds
  apply le_of_tendsto hnorm
  filter_upwards [hsource] with k hk
  exact (z4 k hk).2
theorem jQw (P : kD.{0})
    {t : ℝ} (ht : t ∈ Ico 0 A.time) (x : cZ) :
    |((G.cB0 P).connection t).iQ x| ≤ A.apC 0 := by
  have hn : 0 ≤ ((G.cB0 P).connection t).iQ x :=
    Real.sqrt_nonneg _
  rw [abs_of_nonneg hn]
  exact G.lQk P ht x
end PoincareMT.nD.bAX
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT.nD
open aDt
set_option maxHeartbeats 1600000 in
theorem wQG
    {n dH dA dS : ℕ} (U : Set (V n)) (hU : IsOpen U) [Nonempty U]
    (qH : FH n ≃L[ℝ] EuclideanSpace ℝ (Fin dH))
    (qA : FA n ≃L[ℝ] EuclideanSpace ℝ (Fin dA))
    (qS : FS n ≃L[ℝ] EuclideanSpace ℝ (Fin dS))
    {φ : V n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ U) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    letI := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
    letI := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
    letI : MeasurableSpace (V n) := borel _
    letI : BorelSpace (V n) := ⟨rfl⟩
    ∃ C : ℝ, 0 ≤ C ∧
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
            ∀ ε : ℝ, 0 < ε →
              (∑ alpha : Fin dA, ∫ x, 2 * φ x ^ 2 * qA (A (t, x)) alpha *
                fderiv ℝ (fun z => qA (A z) alpha) (t, x) (1, 0)) ≤
                ε * (∑ alpha : Fin dS, ∫ x, φ x ^ 2 *
                  ∑ j : Fin n, (fderiv ℝ (fun y => qS (S (t, y)) alpha) x
                    (EuclideanSpace.single j 1)) ^ 2) +
                  (C / ε + C) * (∫ x, φ x ^ 2 *
                    ((∑ i, qH (H (t, x)) i ^ 2) + (∑ i, qA (A (t, x)) i ^ 2) +
                      (∑ i, qS (S (t, x)) i ^ 2))) := by
  let := hU.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := hU.isOpenEmbedding_subtypeVal.isManifold_singleton (I := 𝓡 n) (n := ∞)
  let : MeasurableSpace (V n) := borel _
  let : BorelSpace (V n) := ⟨rfl⟩
  classical
  obtain ⟨C, hC, hbound⟩ := wQk qH qA qS ha M
  refine ⟨C, hC, ?_⟩
  intro J J' F F' R R' hR hR' p r H A S t ht B0 B1 hj0 hj1 he0 he1 ε hε
  obtain ⟨hsH, hsA, hsS⟩ := fVj U hU
    qH qA qS F F' R R' hR hR' p
  have jU {d : ℕ} (f : ℝ × V n → EuclideanSpace ℝ (Fin d))
      (hf : ContDiffOn ℝ ∞ f ((J ∩ J') ×ˢ U)) (i : Fin d) :
      ContDiffOn ℝ ∞ (fun z => f z i) ((J ∩ J') ×ˢ U) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  have sO : ContDiffOn ℝ ∞ (fun x : V n => (t, x)) U :=
    contDiffOn_const.prodMk contDiffOn_id
  have hmap : MapsTo (fun x : V n => (t, x)) U ((J ∩ J') ×ˢ U) :=
    fun _ hx => ⟨interior_subset ht, hx⟩
  have hhc (i : Fin dH) : ContDiffOn ℝ ∞ (fun x => qH (H (t, x)) i) U :=
    (jU _ hsH i).comp sO hmap
  have hac (i : Fin dA) : ContDiffOn ℝ ∞ (fun x => qA (A (t, x)) i) U :=
    (jU _ hsA i).comp sO hmap
  have hsc (i : Fin dS) : ContDiffOn ℝ ∞ (fun x => qS (S (t, x)) i) U :=
    (jU _ hsS i).comp sO hmap
  let rate := fun i : Fin dA => fun x => fderiv ℝ (fun z => qA (A z) i) (t, x) (1, 0)
  let fVn := fun i : Fin dS => fun x =>
    ∑ j : Fin n, (fderiv ℝ (fun y => qS (S (t, y)) i) x (EuclideanSpace.single j 1)) ^ 2
  let rho := fun x => (∑ i, qH (H (t, x)) i ^ 2) +
    (∑ i, qA (A (t, x)) i ^ 2) + (∑ i, qS (S (t, x)) i ^ 2)
  have apU (i : Fin dA) : ContinuousOn (rate i) U := by
    have hi := (jU _ hsA i).mono (Set.prod_mono interior_subset (Subset.refl U))
    exact ((hi.continuousOn_fderiv_of_isOpen (isOpen_interior.prod hU) (by decide)).clm_apply
      continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨ht, hx⟩)
  have oR (i : Fin dS) : ContinuousOn (fVn i) U :=
    continuousOn_finsetSum _ (fun j _ =>
      (((hsc i).continuousOn_fderiv_of_isOpen hU (by decide)).clm_apply continuousOn_const).pow 2)
  have jD : ContinuousOn rho U :=
    ((continuousOn_finsetSum _ (fun i _ => (hhc i).continuousOn.pow 2)).add
      (continuousOn_finsetSum _ (fun i _ => (hac i).continuousOn.pow 2))).add
      (continuousOn_finsetSum _ (fun i _ => (hsc i).continuousOn.pow 2))
  have hwc : HasCompactSupport (fun x => φ x ^ 2) :=
    hφc.comp_left (g := fun r : ℝ => r ^ 2) (by simp)
  have hwφ : tsupport (fun x => φ x ^ 2) ⊆ tsupport φ := by
    simpa only [pow_two] using tsupport_mul_subset_left (f := φ) (g := φ)
  have hgi (i : Fin dS) : Integrable (fun x => φ x ^ 2 * fVn i x) :=
    ewo hU (hφ.pow 2).continuousOn hwc (hwφ.trans hφU) (oR i)
  have hri : Integrable (fun x => φ x ^ 2 * rho x) :=
    ewo hU (hφ.pow 2).continuousOn hwc (hwφ.trans hφU) jD
  have hint := pta (μ := volume) (w := fun x => φ x ^ 2)
    (Finset.univ : Finset (Fin dA))
    hU (hφ.pow 2).continuousOn hwc (hwφ.trans hφU) (fun x _ => sq_nonneg (φ x))
    (q := fun i x => 2 * qA (A (t, x)) i * rate i x)
    (g := fun x => ε * (∑ i, fVn i x) + (C / ε + C) * rho x)
    (fun i _ => (continuousOn_const.mul (hac i).continuousOn).mul (apU i))
    ((continuousOn_const.mul (continuousOn_finsetSum _ (fun i _ => oR i))).add
      (continuousOn_const.mul jD)) (by
        intro x hx
        have hxφ := hwφ hx
        simpa only [rate, fVn, rho, Fintype.sum_prod_type] using
          hbound U hU inferInstance F F' R R' hR hR' p t ht x (hφU hxφ)
            (hj0 x hxφ) (hj1 x hxφ) (he0 x hxφ) (he1 x hxφ) ε hε)
  have heq : (fun x => φ x ^ 2 * (ε * (∑ i, fVn i x) + (C / ε + C) * rho x)) =
      fun x => ε * (∑ i, φ x ^ 2 * fVn i x) + (C / ε + C) * (φ x ^ 2 * rho x) := by
    funext x
    rw [← Finset.mul_sum]
    ring
  rw [heq, integral_add ((integrable_finsetSum _ (fun i _ => hgi i)).const_mul ε)
    (hri.const_mul (C / ε + C)), integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => hgi i)] at hint
  simpa only [rate, fVn, rho, mul_assoc, mul_left_comm, mul_comm] using hint
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
namespace PoincareMT.Proofs.M09
export PoincareMT.xT (blb)
end PoincareMT.Proofs.M09
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nD
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qe E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qh (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qs L.carrier.carrier := L.carrier.measurableSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qx L.carrier.carrier := L.carrier.borelSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T2Space L.carrier.carrier := L.carrier.t2Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    T3Space L.carrier.carrier := L.carrier.t3Space
private local instance {J : Set ℝ} {L : akC.{u} J} :
    SecondCountableTopology L.carrier.carrier := L.carrier.abd
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qo L.carrier.carrier := L.connectedSpace
theorem wO5 {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (cQ : epsilon ≤ 1 / 200) :
    ∃ aeY : ℝ, 0 < aeY ∧ aeY ≤ epsilon / 4 ∧
      ∀ (C : ℝ), 1 ≤ C →
      ∀ (M : Type u) [Qb M] [Qe E₃ M]
        [Qh (𝓡 3) ∞ M] [T3Space M]
        [Qs M] [Qx M] [SecondCountableTopology M]
        [Qo M] (I : mO) (F : bY 3 M I.domain)
        (R : asF F.metric I),
        (∀ t ∈ I.domain, mC (F.metric t)) →
      ∀ (p : ℕ → (aza (I := I) (F := F) R).point)
        (hp : ∀ k, 0 < (aza (I := I) (F := F) R).scalar (p k))
        (hd : Tendsto (fun k => (aza (I := I) (F := F) R).scalar (p k))
          atTop atTop)
        (Conv : ab9
          (bo4 (aza (I := I) (F := F) R) p hp hd)
          (acV ⊤))
        (N : nJ (Conv.limit.flow.metric 0)),
        N.epsilon < aeY → N.aan ≤ C →
        N.connection = Conv.limit.flow.connection 0 → Conv.limit.base ∈ N.core →
        ∀ᶠ k : ℕ in atTop,
          ∃ H : nJ (M13.ado (F.metric (p (Conv.subsequence k)).1)
              ((aza (I := I) (F := F) R).scalar (p (Conv.subsequence k)))
              (hp (Conv.subsequence k))),
            H.epsilon = epsilon ∧
            H.aan = dEq C (dpZ C) ∧
            bwa R (p (Conv.subsequence k)) ∈ H.core := by
  classical
  have irs : epsilon < 1 / 2 := cQ.trans_lt (by norm_num)
  obtain ⟨tau, kB, eta, jh, aHH⟩ :=
    wO6.{u, u} hepsilon irs
  obtain ⟨aeY, aPB, pst, aHs⟩ :=
    wO7.{u} epsilon tau eta hepsilon kB jh
  refine ⟨aeY, aPB, pst, ?_⟩
  intro C hC1 M _ _ _ _ _ _ _ _ I F R hcomplete p hp hd Conv N hN hC aeS lP
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let : LocallyCompactSpace Conv.limit.carrier.carrier :=
    ChartedSpace.locallyCompactSpace E₃ Conv.limit.carrier.carrier
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  have byk : N.epsilon < epsilon :=
    (hN.trans_le pst).trans (by linarith)
  have hJ : Qt ℝ (acV ⊤) := by
    simpa only [acV, ENNReal.ofReal_lt_top, and_true, Set.Iic] using
      uniqueDiffOn_Iic (0 : ℝ)
  have j6 := aHs Conv.limit.carrier.carrier (Conv.limit.flow.metric 0) N.j9
    (by rwa [N.afa])
  have fq := aHs Conv.limit.carrier.carrier (Conv.limit.flow.metric 0)
    N.tZ (by rwa [N.aA0])
  have psu : ∀ x ∈ closure N.j9.carrier,
      |N.j9.scale ^ 2 * N.connection.aF x - 1| ≤
        min (eta / 2) (1 / 10) := by
    simpa only [N.baK] using j6.2.2
  have jg : N.tZ.scale ≤ (9 / 8 : ℝ) * N.j9.scale := by
    apply N.wNW
    intro x hx
    have arW : x ∈ closure N.j9.carrier :=
      closure_mono (fun _ hy => hy.1) (N.aUy hx)
    exact (psu x arW).trans (min_le_right _ _)
  obtain ⟨psv, lNg, lNh⟩ := psj Conv.limit
  have hnormal : N.connection.aF Conv.limit.base = 1 := by
    simpa only [aeS] using lNh
  have m5 : ∀ x, ∀ v : Qf (𝓡 3) x, 0 ≤ N.connection.e4 x v v := by
    simpa only [aeS] using lNg
  have gFr := N.psw psv
    (N.ebs lP) hnormal
  obtain ⟨O, hO, ebt, hOc⟩ := exists_isOpen_superset_and_isCompact_closure gFr
  have hNO : N.carrier ⊆ O := subset_closure.trans ebt
  have hNK : N.carrier ⊆ closure O := hNO.trans subset_closure
  obtain ⟨nu, hnu, aVy⟩ := N.wO8 hCpos jh
  have d7 := wO9 R p hp hd Conv hOc
  have hscalar := wPa
    R p hp hd Conv hJ hOc nu hnu
  have wPb := psx R p hp hd Conv hJ
    N.j9 (Nat.floor epsilon⁻¹) j6.1 hOc (N.aoh.trans hNK)
      tau kB j6.2.1
  have wPc := psx R p hp hd Conv hJ
    N.tZ (Nat.floor epsilon⁻¹) fq.1 hOc (N.aEz.trans hNK)
      tau kB fq.2.1
  filter_upwards [d7, hscalar, wPb, wPc] with k d26 b2h psy psz
  let e0 := dpY R p hp hd Conv k
  let e := e0.restrOpen O hO
  let h : RiemannianMetric 3 M := M13.ado (F.metric (p (Conv.subsequence k)).1)
    ((aza (I := I) (F := F) R).scalar (p (Conv.subsequence k)))
    (hp (Conv.subsequence k))
  let D : aO h := M13.aol (F.connection (p (Conv.subsequence k)).1)
    ((aza (I := I) (F := F) R).scalar (p (Conv.subsequence k)))
    (hp (Conv.subsequence k))
  have ffk := psr R p hp hd Conv k
  have hf : Qc (𝓡 3) (𝓡 3) ∞ e e.source :=
    ffk.1.mono inter_subset_left
  have hi : Qc (𝓡 3) (𝓡 3) ∞ e.symm e.target :=
    ffk.2.mono inter_subset_left
  have hsource : N.carrier ⊆ e.source := by
    intro x hx
    exact ⟨d26.1 (hNK hx), hNO hx⟩
  have j4 : ∀ x ∈ e.source, ∀ v : Qf (𝓡 3) x,
      h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) ≤
        2 * (Conv.limit.flow.metric 0).cV x v :=
    fun x hx v => (d26.2 x (subset_closure hx.2) v).1
  have jG : ∀ x ∈ e.source, ∀ v : Qf (𝓡 3) x,
      (Conv.limit.flow.metric 0).cV x v ≤
        2 * h.cV (e x) (mfderiv (𝓡 3) (𝓡 3) e x v) :=
    fun x hx v => (d26.2 x (subset_closure hx.2) v).2
  have aWX : ∀ x ∈ N.carrier,
      ‖(D.aF (e x), aje h D (e x),
          D.laplacian D.aF (e x) + 2 * D.z6 (e x)) -
        (N.connection.aF x, aje (Conv.limit.flow.metric 0)
          N.connection x, N.connection.laplacian N.connection.aF x +
            2 * N.connection.z6 x)‖ ≤ nu := by
    intro x hx
    simpa only [aeS, e, e0, h, D, OpenPartialHomeomorph.coe_restrOpen] using
      (b2h.2 x (hNK hx)).le
  obtain ⟨wPd, awQ, ay2, lpQ, wPe, wPf⟩ :=
    aVy h D e psu aWX
  have psA : N.j9.epsilon ≤ epsilon := by
    simpa only [N.afa] using byk.le
  have wPg : N.tZ.epsilon ≤ epsilon := by
    simpa only [N.aA0] using byk.le
  let qe := (N.j9.dD N.j9.center).1
  have hshift : epsilon⁻¹ - N.j9.epsilon⁻¹ ∈
      Ioo (-N.j9.epsilon⁻¹) N.j9.epsilon⁻¹ := by
    have hinv := inv_anti₀ N.j9.epsilon_pos psA
    constructor <;> linarith [inv_pos.mpr hepsilon, inv_pos.mpr N.j9.epsilon_pos]
  obtain ⟨bAV, dp0, lNi, _hcEnd, _hsEnd, wPh, wPi⟩ :=
    (aHH h N.j9 psA D e hf hi (N.aoh.trans hsource)
      psy.2.1 psy.2.2).1 qe
        (lpQ _ (N.j9.a4z hshift))
  have hcenter : N.tZ.center ∈
      N.tZ.cO '' (univ ×ˢ ({0} : Set ℝ)) := by
    rw [← N.tZ.amF]
    exact N.tZ.aay
  obtain ⟨⟨qb, s⟩, ⟨_, hs⟩, hqb⟩ := hcenter
  have hs0 : s = 0 := hs
  subst s
  obtain ⟨bP0, fVb, fVc, _hcBoundary, _hsBoundary,
      wPj, wPk⟩ :=
    (aHH h N.tZ wPg D e hf hi (N.aEz.trans hsource)
      psz.2.1 psz.2.2).2 qb (by simpa only [hqb] using wPe)
  have hb : -N.epsilon⁻¹ < 2 / epsilon - N.epsilon⁻¹ := by
    linarith [div_pos (by norm_num : (0 : ℝ) < 2) hepsilon]
  have hb' : 2 / epsilon - N.epsilon⁻¹ < N.epsilon⁻¹ := by
    have hinv := (inv_lt_inv₀ hepsilon N.epsilon_pos).mpr byk
    rw [div_eq_mul_inv]
    linarith
  have w7 : closure (N.awn (2 / epsilon - N.epsilon⁻¹)) ⊆ e.source :=
    (N.ewe hb hb').2.trans hsource
  have wPl : mC h := wO3
    (F.metric (p (Conv.subsequence k)).1) (hp (Conv.subsequence k))
      (hcomplete _ (bPX R (p (Conv.subsequence k))))
  obtain ⟨H, heH, hCH, _hDH, wPm, _hcarrierH, _hmodelH⟩ :=
    N.wPn hC1 hC psv m5 (N.ebs lP) hnormal
      h D wPl e hf hi hepsilon cQ byk hsource w7 j4 jG
      (fun x hx => wPd x (N.dpX _ hx))
      (fun x hx => awQ x (N.dpX _ hx))
      (fun x hx => ay2 x (N.dpX _ hx))
      wPf jg bAV bP0 dp0 fVb lNi fVc
      (by simpa only [N.afa] using wPh) wPj
      (by simpa only [← N.ar5] using wPk)
      (by simpa only [N.afa] using wPi)
  refine ⟨H, heH, hCH, ?_⟩
  rw [wPm]
  exact ⟨Conv.limit.base, lP, wPo R p hp hd Conv k⟩
end PoincareMT.nD
end
section
set_option maxSynthPendingDepth 8
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.nD
open aDt
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
  {dH dA dS : ℕ} (qH : FH 3 ≃L[ℝ] Qa ℝ (Fin dH))
  (qA : FA 3 ≃L[ℝ] Qa ℝ (Fin dA))
  (qS : FS 3 ≃L[ℝ] Qa ℝ (Fin dS))
noncomputable def fVV {J J' : Set ℝ}
    (F : bY 3 cZ J) (F' : bY 3 cZ J')
    (p : aoG e) : ℕ → ℝ → ℝ :=
  letI := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  letI := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  letI : Qs cZ := borel _
  letI : Qx cZ := ⟨rfl⟩
  fun i t => match i with
  | 0 => ∫ x in tsupport (c2G e),
      b6O qH qA qS (F.connection t) (F'.connection t) x
  | j + 1 => ∫ x in tsupport (aSU e),
      bP1 (aoG e) (aj6 e) qH qA qS
        (bhG e F j (by have := Nat.cast_nonneg (α := ℝ) j; linarith))
        (bhG e F' j (by have := Nat.cast_nonneg (α := ℝ) j; linarith)) p t x
theorem wZf {J J' : Set ℝ}
    (F : bY 3 cZ J) (F' : bY 3 cZ J')
    (p : aoG e) (i : ℕ) (t : ℝ) :
    0 ≤ fVV e qH qA qS F F' p i t := by
  cases i with
  | zero => exact integral_nonneg (fVA qH qA qS _ _)
  | succ j => exact integral_nonneg (flS _ _ qH qA qS _ _ p t)
theorem wZg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J J' : Set ℝ}
      (F : bY 3 cZ J) (F' : bY 3 cZ J')
      (p : aoG e) {t : ℝ}, t ∈ J ∩ J' →
      let E := ebK e qH qA qS F F' p
      let S := fVV e qH qA qS F F' p
      S 0 t ≤ C * (E 0 t + E 1 t + E 2 t) ∧
      S 1 t ≤ C * (E 0 t + E 1 t + E 2 t) ∧
      ∀ j : ℕ, S (j + 2) t ≤ C * (E (j + 1) t + E (j + 2) t + E (j + 3) t) := by
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (isOpen_univ : IsOpen (univ : Set (V 3))).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let := (aj6 e).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let := (aj6 e).isOpenEmbedding_subtypeVal.isManifold_singleton
    (I := 𝓡 3) (n := ∞)
  let : MeasurableSpace cZ := borel _
  let : BorelSpace cZ := ⟨rfl⟩
  obtain ⟨Cb, hCb, hb⟩ := wZh e qH qA qS
  obtain ⟨Cn, _hCn, hn⟩ := wZi e qH qA qS
  refine ⟨max Cb Cn, hCb.trans (le_max_left _ _), ?_⟩
  intro J J' F F' p t ht E S
  have hE (i) : 0 ≤ E i t := pww e qH qA qS F F' p i t
  have fq : S 0 t ≤ Cb * (E 0 t + E 1 t + E 2 t) ∧
      S 1 t ≤ Cb * (E 0 t + E 1 t + E 2 t) := by
    simpa only [S, E, fVV, ebK,
      cJE, lOM] using hb F F' p ht
  have wZj (j : ℕ) : S (j + 2) t ≤ Cn * (E (j + 1) t + E (j + 2) t + E (j + 3) t) := by
    simpa only [S, E, fVV, ebK,
      cJE] using hn F F' p ht j
  have hB : 0 ≤ E 0 t + E 1 t + E 2 t := add_nonneg (add_nonneg (hE 0) (hE 1)) (hE 2)
  exact ⟨fq.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB),
    fq.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB),
    fun j => (wZj j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (add_nonneg (hE (j + 1)) (hE (j + 2))) (hE (j + 3))))⟩
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => EuclideanSpace ℝ (Fin 3)
theorem wKc
    (P : aqZ.{u}) (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : kW.{u}) (C : l5.{u})
      {origin scale B T : ℝ} {U : Set C.carrier}
      (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → ∀ f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → ∀ G : a6X e f, 0 < T → T < B →
      ∀ {q M : ℝ}, 0 < M → q ≤ M →
      (∀ s ∈ Ico (0 : ℝ) T, ∀ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF x →
        ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs x)
            F.parameters.epsilon K ∧
          ¬ ∃ N : aBD (F.metric (origin + s / scale))
            (F.connection (origin + s / scale)) K, a4x e f s hs x ∈ N.carrier) →
      (∀ x, (G.flow.connection 0).aF x ≤ M) →
      8 * L * M * T ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ x, (G.flow.connection s).aF x ≤ 2 * M := by
  obtain ⟨L, hL, hbound⟩ := ppo P K
  refine ⟨L, hL, ?_⟩
  intro F C origin scale B T U e hU f hmap G hT hTB q M hM hq ae8 z5 tO
    s hs x
  let phi (t : ℝ) := (G.flow.connection t).aF x
  let d (t : ℝ) := (G.flow.connection t).laplacian (G.flow.connection t).aF x +
    2 * (G.flow.connection t).z6 x
  have hsub : Icc (0 : ℝ) T ⊆ Ico 0 B := fun _ ht => ⟨ht.1, ht.2.trans_lt hTB⟩
  have hcont : Qm phi (Icc 0 T) := by
    intro t ht
    exact ((P.curvature.ay4 3
      (⟨f.target, f.open_target⟩ : Opens C.carrier) (Ico 0 B) G.flow t (hsub ht) x).mono
        hsub).continuousWithinAt
  have hderiv (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) :
      HasDerivWithinAt phi (d t) (Ici t) t := by
    apply (P.curvature.ay4 3
      (⟨f.target, f.open_target⟩ : Opens C.carrier) (Ico 0 B) G.flow t
        ⟨ht.1, ht.2.trans hTB⟩ x).mono_of_mem_nhdsWithin
    exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
      (fun y hy => ⟨ht.1.trans hy.1, hy.2.trans_lt hTB⟩)
  have apU (t : ℝ) (ht : t ∈ Ico (0 : ℝ) T) (tW : q ≤ phi t) :
      d t ≤ L * phi t ^ 2 := by
    have htI : t ∈ Ico 0 B := ⟨ht.1, ht.2.trans hTB⟩
    obtain ⟨hc, hn⟩ := ae8 t ht x tW htI
    have aar := hbound F (origin + t / scale) (a4x e f t htI x) hc hn
    exact (le_abs_self (d t)).trans (G.pqB P hU hmap t htI x aar)
  have htime : 8 * L * M * (T - 0) ≤ 1 := by simpa only [sub_zero] using tO
  exact iqD hL hM hq hcont hderiv
    (z5 x) apU htime s hs
theorem wKb
    (P : aqZ.{u}) (K : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ (F : kW.{u}) (C : l5.{u})
      {origin scale B T : ℝ} {U : Set C.carrier}
      (e : rJ F C origin scale (Ico 0 B) U),
      IsOpen U → scale⁻¹ ≤ 1 →
      ∀ f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞,
      f.target ⊆ U → IsPreconnected f.target →
      ∀ G : a6X e f, 0 < T → T < B →
      ∀ {q M : ℝ}, 0 < M → q ≤ M →
      (∀ s ∈ Ico (0 : ℝ) T, ∀ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        q ≤ (G.flow.connection s).aF x →
        ∀ hs : s ∈ Ico 0 B,
          ajR F (origin + s / scale) (a4x e f s hs x)
            F.parameters.epsilon K) →
      (∀ x, (G.flow.connection 0).aF x ≤ M) →
      (∀ s ∈ Ico (0 : ℝ) T,
        ∃ x : (⟨f.target, f.open_target⟩ : Opens C.carrier),
        ∃ u v : Qf (𝓡 3) x,
          aO.afl (G.flow.metric s) x u v ∧
          (G.flow.connection s).oH x u v <
            K⁻¹ * (G.flow.connection s).aF x) →
      8 * L * M * T ≤ 1 → ai7 F →
      ∀ s ∈ Icc (0 : ℝ) T, ∀ x,
        (G.flow.connection s).aF x ≤ 2 * M ∧
        (G.flow.connection s).iQ x ≤ 13 * max (2 * M) (Real.exp 4) := by
  obtain ⟨L, hL, hbound⟩ := wKc P K
  refine ⟨L, hL, ?_⟩
  intro F C origin scale B T U e hU cQ f hmap hconnected G hT hTB q M hM hq
    ae8 z5 ad6 tO ab5
  have hscalar := hbound F C e hU f hmap G hT hTB hM hq
    (fun s hs x tW hsI => by
      obtain ⟨p, u, v, horth, aby⟩ := ad6 s hs
      exact ⟨ae8 s hs x tW hsI,
        G.pqC P hU hmap hconnected s hsI p K u v horth aby x⟩)
    z5 tO
  intro s hs x
  have hsI : s ∈ Ico 0 B := ⟨hs.1, hs.2.trans_lt hTB⟩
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
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
local notation "E" => cZ
theorem wJw
    {g₀ : k5} {S : l5.{u}}
    {g : RiemannianMetric 3 S.carrier} {tip : S.carrier} {scale eta : ℝ}
    (jg : 0 < scale) (jh : 0 < eta)
    (C : Qr (𝓡 3) (𝓡 3) E S.carrier ∞)
    (hsource : C.source = g₀.metric.ball 0 eta⁻¹)
    (htarget : C.target = g.ball tip (scale * eta⁻¹)) (htip : C 0 = tip)
    (qO : ∃ bound : ℝ, bound < eta ^ 2 ∧ ∀ x ∈ g₀.metric.ball 0 eta⁻¹,
      aYV g₀.metric g₀.connection
        (fun y v => scale⁻¹ ^ 2 * dcU g C y v) ⌊eta⁻¹⌋₊ x ≤ bound) :
    ∃ Q : azy g₀ S g tip scale eta,
      Q.map = C ∧ Q.inverse = C.symm := by
  have himage : C '' g₀.metric.ball 0 eta⁻¹ = C.target := by
    rw [← hsource]
    exact C.toPartialEquiv.image_source_eq_target
  refine ⟨{
    aIP := jh
    iO := jg
    map := C
    inverse := C.symm
    cuI := htip
    agA := hsource ▸ C.contMDiffOn
    yF := himage ▸ C.symm.contMDiffOn
    gE3 := ?_
    tA := ?_
    z7 := ?_
    eRy := ?_
    aX1 := qO }, rfl, rfl⟩
  · rw [himage, htarget]
  · intro x hx
    exact C.left_inv (hsource.symm ▸ hx)
  · intro x hx
    exact C.right_inv (himage ▸ hx)
  · intro a b x hx
    have hc := g.aii
      (C.contMDiffOn.contMDiffAt (C.open_source.mem_nhds (hsource.symm ▸ hx)))
    exact ((hc.clm_apply contDiffAt_const).clm_apply contDiffAt_const).contDiffWithinAt
variable (g₀ : k5) (S : ℕ → l5.{u})
  (g : (n : ℕ) → RiemannianMetric 3 (S n).carrier)
  (tip : (n : ℕ) → (S n).carrier) (scale eta : ℕ → ℝ) {R : ℝ}
  (Q : (n : ℕ) → azy g₀ (S n) (g n) (tip n) (scale n) (eta n))
  (D : (n : ℕ) → aZ3 (Q n) R)
theorem wJx
    (jh : Tendsto eta atTop (𝓝 0)) (L : E ≃L[ℝ] E)
    (hL : Tendsto (fun n => fderiv ℝ (D n).aMl 0) atTop
      (𝓝 L.toContinuousLinearMap))
    (c1e : ∀ v w, g₀.metric.inner 0 (L v) (L w) = inner ℝ v w)
    {tolerance : ℝ} (bgT : 0 < tolerance) (aSS : tolerance⁻¹ < R / 2) :
    ∀ᶠ n in atTop, ∃ Q' : azy g₀ (S n) (g n) (tip n) (scale n) tolerance,
      Q'.map = (D n).map ∘ bPW g₀ L ∧
      ∀ r : ℝ, 0 < r → r ≤ tolerance⁻¹ →
        Q'.map '' g₀.metric.ball 0 r = (g n).ball (tip n) (scale n * r) := by
  obtain ⟨bound, hb, qO⟩ := wJy
    g₀ S g tip scale eta Q D jh L hL c1e (inv_pos.mpr bgT) aSS
    ⌊tolerance⁻¹⌋₊ (sq_pos_of_pos bgT)
  filter_upwards [qO, wJz g₀ S g tip scale eta Q D
    jh L hL c1e (inv_pos.mpr bgT) aSS] with n hn lC
  obtain ⟨C, hmap, hsource, htarget, htip, ahJ⟩ := lC
  rw [(Q n).lMa] at htarget
  have wJA : ∃ bound : ℝ, bound < tolerance ^ 2 ∧
      ∀ x ∈ g₀.metric.ball 0 tolerance⁻¹,
        aYV g₀.metric g₀.connection
          (fun y v => (scale n)⁻¹ ^ 2 * dcU (g n) C y v)
          ⌊tolerance⁻¹⌋₊ x ≤ bound := by
    refine ⟨bound, hb, ?_⟩
    rw [hmap]
    exact hn
  obtain ⟨Q', b5A, _⟩ := wJw
    (Q n).iO bgT C hsource htarget htip wJA
  refine ⟨Q', b5A.trans hmap, ?_⟩
  intro r hr hrt
  rw [b5A, ahJ r hr hrt, (Q n).lMa]
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH.a6X
local notation "E" => cZ
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale : ℝ} {I : Set ℝ} {U : Set C.carrier}
theorem wIN
    {e : rJ F C origin scale I U}
    {f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f) (hU : IsOpen U) (htarget : f.target = U)
    {s : ℝ} (hs : s ∈ I) {K : ℝ}
    (hbound : ∀ y, (G.flow.connection s).aF y ≤ K)
    {x : C.carrier} (hx : x ∈ U) :
    (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤
      K * scale := by
  let y : (⟨f.target, f.open_target⟩ : Opens C.carrier) := ⟨x, htarget.symm ▸ hx⟩
  have hb := hbound y
  rw [G.scalar_eq hU (fun _ hz => htarget ▸ hz) s hs y] at hb
  change (F.connection (origin + s / scale)).aF (e.forward s hs x) / scale ≤ K
    at hb
  exact (div_le_iff₀ e.iO).mp hb
theorem wIG {h : ℝ}
    {e : rJ F C origin (h⁻¹ ^ 2) I U}
    {f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f) (hU : IsOpen U) (htarget : f.target = U)
    {s : ℝ} (hs : s ∈ I) {K : ℝ}
    (hbound : ∀ y, (G.flow.connection s).aF y ≤ K)
    {x : C.carrier} (hx : x ∈ U) :
    (F.connection (origin + s / (h⁻¹ ^ 2))).aF (e.forward s hs x) ≤
      K / h ^ 2 := by
  simpa only [inv_pow, div_eq_mul_inv] using G.wIN hU htarget hs hbound hx
end PoincareMT.rH.a6X
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 16
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.rH
open aaI
local notation "E" => EuclideanSpace ℝ (Fin 3)
noncomputable local instance ae9z : Qg
    (aaT 3) := ContinuousLinearMap.toNormedAddCommGroup
noncomputable local instance ae9A : Qj ℝ
    (aaT 3) := ContinuousLinearMap.toNormedSpace
noncomputable local instance ae9B : Qg
    (afh 3) := Prod.normedAddCommGroup
noncomputable local instance ae9C : Qj ℝ
    (afh 3) := Prod.normedSpace
theorem jOm (Q : ℝ) (B : E → aaT 3) (x : E) :
    aax (Q • B) x = Q • aax B x := by
  simp only [aax, fderiv_const_smul_field, Pi.smul_apply, Prod.smul_mk]
theorem wIl
    {M : Type*} [Qb M] [Qe E M] [Qh (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {Q : ℝ} (hQ : 0 < Q) (f : E → M) (x : E) :
    aax ((aEY g Q hQ).c7 f) x =
      Q • aax (g.c7 f) x := by
  have heq : (aEY g Q hQ).c7 f =
      Q • g.c7 f := by
    ext y v w
    rfl
  rw [heq, jOm]
variable {F : kW.{u}} {C : l5.{u}}
  {origin scale c : ℝ} {U : Set C.carrier}
theorem a6X.lLU
    {e : rJ F C origin scale (Ico 0 c) U}
    {f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞}
    (G : a6X e f) (hmap : f.target ⊆ U)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (s : ℝ) (hs : s ∈ Ico 0 c) {x : E} (hx : x ∈ f.source) :
    (G.flow.metric s).c7 (atK f p) x =
      scale • dcS e f s hs x := by
  ext v w
  change (G.flow.metric s).c7 (atK f p) x v w =
    scale * dcS e f s hs x v w
  rw [G.ppX hmap p s hs hx, ← mul_assoc,
    mul_inv_cancel₀ e.iO.ne', one_mul]
theorem wIm
    (P : aqZ.{u}) (ab5 : ai7 F)
    (e : rJ F C origin scale (Ico 0 c) U) (hU : IsOpen U)
    (hT : origin + c / scale ∈ F.lG)
    [Nonempty (F.slice (origin + c / scale)).carrier]
    (r : ℝ) (hr : r ∈ Ico 0 c)
    (hr' : origin + r / scale ∈ Ico (F.event (origin + c / scale) hT).kQ
      (origin + c / scale))
    (f : Qr (𝓡 3) (𝓡 3) E C.carrier ∞) (hmap : f.target ⊆ U)
    (G : a6X e f)
    (p : (⟨f.target, f.open_target⟩ : Opens C.carrier))
    (hscalar : ∀ x ∈ U, ∃ K : ℝ, ∀ s (hs : s ∈ Ico (0 : ℝ) c),
      (F.connection (origin + s / scale)).aF (e.forward s hs x) ≤ K)
    {x : E} (hx : x ∈ f.source) (J : afh 3) {d s0 : ℝ} (hs0 : s0 < c)
    (hbound : ∀ s ∈ Ico (0 : ℝ) c, s0 ≤ s →
      ‖aax ((G.flow.metric s).c7 (atK f p)) x - J‖ ≤ d) :
    ‖aax ((aEY (F.event (origin + c / scale) hT).ani
      scale e.iO).c7
        (b6L e hU hT r hr hr' ∘ f)) x - J‖ ≤ d := by
  let event := F.event (origin + c / scale) hT
  let A := (event.abr ⟨origin + r / scale, hr'⟩).symm ∘ e.forward r hr ∘ f
  have hA : Qc (𝓡 3) (𝓡 3) ∞ A f.source :=
    (event.abr ⟨origin + r / scale, hr'⟩).symm.contMDiff.comp_contMDiffOn
      ((e.aa6 r hr).comp f.contMDiffOn (fun _ hz => hmap (f.map_source hz)))
  have hreg : MapsTo A f.source event.aBF := by
    intro y hy
    exact jOn P ab5 e hT r hr hr'
      (hmap (f.map_source hy)) (hscalar _ (hmap (f.map_source hy)))
  change ‖aax
    ((aEY event.ani scale e.iO).c7
      (event.aaA.map ∘ A)) x - J‖ ≤ d
  rw [wIl]
  have hconv := (wIn event f.open_source hA hreg hx).const_smul
    scale
  apply le_of_tendsto (hconv.sub tendsto_const_nhds).norm
  have htail : origin + s0 / scale < origin + c / scale :=
    add_lt_add_right ((div_lt_div_iff_of_pos_right e.iO).mpr hs0) origin
  filter_upwards [Ioo_mem_nhdsLT hr'.2, Ioo_mem_nhdsLT htail] with t ht ht0
  let s := scale * (t - origin)
  have lB : origin + s / scale = t := by
    dsimp [s]
    field_simp [e.iO.ne']
    ring
  have hrs : r < s := by
    have hrt : r / scale < t - origin := by linarith only [ht.1]
    simpa only [s, mul_comm] using (div_lt_iff₀ e.iO).mp hrt
  have hsc : s < c := by
    have htc : t - origin < c / scale := by linarith only [ht.2]
    simpa only [s, mul_comm] using (lt_div_iff₀ e.iO).mp htc
  have hs : s ∈ Ico (0 : ℝ) c := ⟨hr.1.trans hrs.le, hsc⟩
  have wIo : s0 ≤ s := by
    have ht0' : s0 / scale < t - origin := by linarith only [ht0.1]
    simpa only [s, mul_comm] using ((div_lt_iff₀ e.iO).mp ht0').le
  have hs' : origin + s / scale ∈ Ico event.kQ (origin + c / scale) := by
    rw [lB]
    exact ⟨hr'.1.trans ht.1.le, ht.2⟩
  have heq : (G.flow.metric s).c7 (atK f p) =ᶠ[𝓝 x]
      scale • (event.aiO.metric t).c7 A := by
    filter_upwards [f.open_source.mem_nhds hx] with y hy
    rw [G.lLU hmap p s hs hy,
      lLV e f.open_source f.contMDiffOn
        (fun _ hz => hmap (f.map_source hz)) hT
        (fk9 P F ab5 hT) r hr hr' s hs hs' hy]
    rw [lB]
    rfl
  have htwo : aax ((G.flow.metric s).c7 (atK f p)) x =
      scale • aax ((event.aiO.metric t).c7 A) x := by
    rw [← jOm]
    simp only [aax, heq.eq_of_nhds, heq.fderiv_eq,
      (heq.fderiv (𝕜 := ℝ)).fderiv_eq]
  rw [← htwo]
  exact hbound s hs wIo
end PoincareMT.rH
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M] [T3Space M]
  [Qs M] [Qx M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [PreconnectedSpace M]
  {g : RiemannianMetric n M}
theorem n7L
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x),
      -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ q, Poincare.Manifold.auB n (Ω q))
    (amW : Monotone Ω) (hcover : (⋃ q, Ω q) = univ)
    (x y : M) {t : ℝ} (ht : 0 < t) :
    Qk
      (fun r => aDy (fun q => aC1 D (S q)) r x y)
      (D.laplacian (fun z => aDy
        (fun q => aC1 D (S q)) t z y) x) t := by
  have hs := fbQ D hc hk m5 S amW hcover
  have hm : Qc (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓘(ℝ, ℝ).prod (𝓡 n)).prod (𝓡 n)) ∞
      (fun p : ℝ × M => (p, y)) (Ioi 0 ×ˢ univ) :=
    (contMDiff_id.prodMk contMDiff_const).contMDiffOn
  have hF := hs.comp hm (fun p hp => ⟨hp, mem_univ y⟩)
  exact D.kSw hF ht
    (fun φ hφ hφc => n7I
      D hc hk m5 S amW hcover y hφ hφc ht) x
end PoincareMT.aO.Dirichlet
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qs M] [Qx M] [T3Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
def fbP (D : aO g) {Ω : ℕ → Set M}
    (S : ∀ j, Poincare.Manifold.auB n (Ω j)) (f : M → ℝ)
    (p : ℝ × M) : ℝ :=
  if 0 < p.1 then ∫ y, f y * aDy
    (fun j => aC1 D (S j)) p.1 p.2 y ∂g.e6
  else f p.2
@[simp] theorem n7E (D : aO g) {Ω : ℕ → Set M}
    (S : ∀ j, Poincare.Manifold.auB n (Ω j)) (f : M → ℝ) (x : M) :
    fbP D S f (0, x) = f x := by
  simp [fbP]
theorem kSu (D : aO g) {Ω : ℕ → Set M}
    (S : ∀ j, Poincare.Manifold.auB n (Ω j)) (f : M → ℝ)
    {t : ℝ} (ht : 0 < t) (x : M) :
    fbP D S f (t, x) = ∫ y, f y * aDy
      (fun j => aC1 D (S j)) t x y ∂g.e6 := by
  simp [fbP, ht]
variable [PreconnectedSpace M]
theorem n7D
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {f : M → ℝ} (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Qc (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fbP D S f) (Ioi 0 ×ˢ univ) := by
  apply (jmz D hc hk m5 S amW hcover
    hf hfc).congr
  intro p hp
  exact kSu D S f hp.1 p.2
theorem thT
    (D : aO g) (hc : mC g) {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qf (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    {Ω : ℕ → Set M} (S : ∀ j, Poincare.Manifold.auB n (Ω j))
    (amW : Monotone Ω) (hcover : (⋃ j, Ω j) = univ)
    {f : M → ℝ} (hf : Qp (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    Qm (fun p : ℝ × M => g.inner p.2
      (D.gradient (fun y => fbP D S f (p.1, y)) p.2)
      (D.gradient (fun y => fbP D S f (p.1, y)) p.2))
      (Ici 0 ×ˢ univ) := by
  have hF := n7D D hc hk m5 S amW hcover hf hfc
  apply D.tig hF hf
    (n7E D S f)
  apply tih D hc hk m5 S
    amW hcover hf hfc hF
  intro t ht x
  rw [kSu D S f ht]
  simp only [mul_comm]
end PoincareMT.aO.Dirichlet
end
end
section
open Set Filter ContinuousLinearMap
open scoped Topology InnerProductSpace
noncomputable section
namespace PoincareMT.q6
local instance aeYB {E : Type*}
    [Qg E] [Qj ℝ E] :
    Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYC {E : Type*}
    [Qg E] [Qj ℝ E] :
    Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem sTu {n : ℕ}
    (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) (hp : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      ∀ v w, B v w = inner ℝ (L v) (L w) := by
  let E := Qa ℝ (Fin n)
  let Q : QuadraticForm ℝ E := B.toBilinForm.toQuadraticMap
  have hQ : ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ w) := by
    have hdim : Module.finrank ℝ E = n := by simp [E]
    have z8 := Q.equivalent_one_zero_neg_one_weighted_sum_squared
    rw [hdim] at z8
    exact z8
  obtain ⟨w, hw, ⟨e⟩⟩ := hQ
  have hw1 (i : Fin n) : w i = 1 := by
    let v := e.symm (Pi.single i (1 : ℝ))
    have hv : v ≠ 0 := by
      intro hv
      have h := congrArg e hv
      have hi := congrFun h i
      simp [v] at hi
    have hpos := hp v hv
    have he := e.map_app v
    have hdiag : w i = B v v := by
      simp only [QuadraticMap.weightedSumSquares_apply, Q,
        LinearMap.BilinMap.toQuadraticMap_apply, toBilinForm_apply] at he
      simpa [v, Pi.single_apply, Finset.sum_ite_eq'] using he
    rcases hw i with h | h | h
    · rw [← hdiag, h] at hpos
      linarith
    · rw [← hdiag, h] at hpos
      linarith
    · exact h
  let L : E ≃L[ℝ] E :=
    (e.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).toContinuousLinearEquiv
  have hdiag (v : E) : B v v = ‖L v‖ ^ 2 := by
    have he := e.map_app v
    simp only [QuadraticMap.weightedSumSquares_apply, Q,
      LinearMap.BilinMap.toQuadraticMap_apply, toBilinForm_apply, hw1, one_smul] at he
    rw [EuclideanSpace.real_norm_sq_eq]
    have hLv (i : Fin n) : L v i = e v i := rfl
    simpa only [hLv, pow_two] using he.symm
  refine ⟨L, fun v w => ?_⟩
  have hv := hdiag v
  have hw := hdiag w
  have hvw := hdiag (v + w)
  simp only [map_add, add_apply, hs w v, norm_add_sq_real] at hvw
  linarith
theorem nWv {n : ℕ}
    (B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (y : Qa ℝ (Fin n)) (hB : ContinuousAt B y)
    (hs : ∀ v w, B y v w = B y w v) (hp : ∀ v, v ≠ 0 → 0 < B y v v) :
    ∃ L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n),
      (∀ v w, B y v w = inner ℝ (L v) (L w)) ∧
      ∀ᶠ z in 𝓝 y,
        ‖(B z).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap‖ ≤ 2 ∧
        ∀ v, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
          (B z).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap v v := by
  obtain ⟨L, hL⟩ := sTu (B y) hs hp
  let C := fun z => (B z).bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap
  have hC : ContinuousAt C y := by
    apply continuousAt_clm_apply.mpr
    intro v
    apply continuousAt_clm_apply.mpr
    intro w
    exact (hB.clm_apply continuousAt_const).clm_apply continuousAt_const
  let I : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have hCy : C y = I := by
    ext v w
    change B y (L.symm v) (L.symm w) = inner ℝ v w
    rw [hL, L.apply_symm_apply, L.apply_symm_apply]
  refine ⟨L, hL, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hC (1 / 2) (by norm_num)] with z hz
  rw [dist_eq_norm, hCy] at hz
  constructor
  · have hi := norm_innerSL_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
    have hn := norm_le_norm_sub_add (C z) I
    change ‖C z‖ ≤ 2
    linarith
  · intro v
    have he := (C z - I).le_opNorm₂ v v
    have he' : |C z v v - ‖v‖ ^ 2| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      calc
        _ ≤ ‖C z - I‖ * ‖v‖ * ‖v‖ := by
          change |C z v v - inner ℝ v v| ≤ _ at he
          simpa only [real_inner_self_eq_norm_sq] using he
        _ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    change (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ C z v v
    linarith [neg_le_of_abs_le he']
theorem sTv {n : ℕ}
    (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (v : Fin 2 → Qa ℝ (Fin n))
    (H : Fin 2 → Fin 2 → Qa ℝ (Fin n)) (d : ℝ) :
    L (crf B v H d) =
      crf (B.bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap)
        (fun i => L (v i)) (fun i j => L (H i j)) d := by
  simp only [crf, map_smul, map_sum, bilinearComp_apply,
    ContinuousLinearEquiv.coe_apply, L.symm_apply_apply]
theorem nWw {n : ℕ}
    (B : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (v : Fin 2 → Qa ℝ (Fin n))
    (H : Fin 2 → Fin 2 → Qa ℝ (Fin n)) {d : ℝ}
    (hd : 0 < d)
    (hB : ‖B.bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap‖ ≤ 2)
    (hc : ∀ w, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
      B.bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap w w)
    (hden : (∑ i : Fin 2, B (v i) (v i)) ≤ d) :
    ‖L (crf B v H d)‖ ≤
      16 * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖L (H i j)‖ ^ 2) := by
  rw [sTv]
  have h := nUu
    (B.bilinearComp L.symm.toContinuousLinearMap L.symm.toContinuousLinearMap)
    (fun i => L (v i)) (fun i j => L (H i j)) hd (by norm_num : (0 : ℝ) < 1 / 2) hB hc
    (by simpa only [bilinearComp_apply, ContinuousLinearEquiv.coe_apply, L.symm_apply_apply]
      using hden)
  norm_num at h ⊢
  exact h
end PoincareMT.q6
end
end
section
open Set Metric Filter MeasureTheory Real Topology
open scoped Topology Manifold ContDiff
noncomputable section
namespace PoincareMT.q6
variable {n : ℕ} {M : Type*} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
  [CompactSpace M] [T2Space M]
set_option maxHeartbeats 1200000 in
theorem sJ0 (g : RiemannianMetric n M) :
    nTh g := by
  intro s hs c scale jg v hv aag dim e he hei yA hvalue nQ R hR eta jh
  let F : ℕ → aW → M := fun j z => s j ((chartAt aW (c j)).symm (scale j • z))
  have hF (j : ℕ) : Qp (𝓡 2) (𝓡 n) 1 (F j) :=
    (hs j).comp (((aTh (c j)).of_le (by simp)).comp
      ((scale j • ContinuousLinearMap.id ℝ aW).contDiff.contMDiff))
  let f : ℕ → C(aW, M) := fun j => ⟨F j, (hF j).continuous⟩
  let V : C(aW, M) := ⟨v ∘ aeJ,
    hv.continuous.comp bds.continuous⟩
  let a : C(aW, M) := ⟨v ∘ dMP R,
    hv.continuous.comp (jhy R).continuous⟩
  have hV : Qp (𝓡 2) (𝓡 n) 1 V :=
    hv.comp (bds.of_le (by simp))
  have ha : Qp (𝓡 2) (𝓡 n) 1 a :=
    hv.comp ((jhy R).of_le (by simp))
  have hlim : Tendsto f atTop (𝓝 V) :=
    sLb he.continuous hei.isEmbedding f V hvalue
  obtain ⟨L₀, hL₀, aIB⟩ := sLc g he yA F hF hV nQ
    (isCompact_closedBall (0 : aW) (R + 1))
  obtain ⟨L₁, hL₁, sLs⟩ := sLd g he yA ha
    (isCompact_closedBall (0 : aW) (R + 1))
  let L := L₀ + L₁
  have hL : 0 < L := add_pos hL₀ hL₁
  obtain ⟨C, U, B, hU, hdiag, hB, h0, h1, _, hC, oD, cQ⟩ := sLt g
  obtain ⟨H, hH, hdensity⟩ := sLn g
  let K₁ := 4 * π * R * (H / 2 * (B * L))
  let K₂ := 4 * π * R * (B * L) ^ 2
  have hK₁ : 0 ≤ K₁ := by dsimp only [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  let A := eta / (4 * (K₁ + 1))
  have hA : 0 < A := div_pos jh (by positivity)
  obtain ⟨W, hW, kLw, hWU, htime⟩ := cQ A hA
  obtain ⟨bHN, p, sLu⟩ := aag
  let vs : C(aZ, M) := ⟨v, bHN⟩
  have hn : vs.Nullhomotopic := ⟨p, sLu⟩
  obtain ⟨dxH⟩ := sLv vs hn
    ⟨aeJ, bds.continuous⟩
    ⟨dMP R, (jhy R).continuous⟩
    {z : aW | ‖z‖ = R} (fun z hz => (sLf hR hz).symm)
  have sLw (t : unitInterval) (z : aW) (hz : ‖z‖ = R) : dxH (t, z) = V z :=
    dxH.eq_fst t hz
  obtain ⟨epsilon, hepsilon, iJ⟩ := sLe
    ((V.continuous.comp continuous_snd).prodMk dxH.continuous) hW hR
    (fun t z hz => by rw [sLw t z hz]; exact kLw rfl)
  let d := min (R / 4) (min (1 / 4) (min (epsilon / 4) (eta / (4 * (K₂ + 1)))))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by norm_num)
    (lt_min (by positivity) (div_pos jh (by positivity))))
  have hdR : d ≤ R / 4 := min_le_left _ _
  have hd1 : d ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hde : d ≤ epsilon / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have bHO : d ≤ eta / (4 * (K₂ + 1)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hRd : 2 * d < R := by linarith
  have hdlt : d < R := by linarith
  have oT : 2 * d < 1 := by linarith
  let K : Set aW := closedBall 0 (R + 2 * d) ∩ {z | R - 2 * d ≤ ‖z‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : aW) (R + 2 * d)).inter_right
    (isClosed_le continuous_const continuous_norm)
  have sLx : ∀ x ∈ (univ : Set unitInterval) ×ˢ K, (V x.2, dxH x) ∈ W := by
    intro x hx
    apply iJ x.1 x.2
    · have hl : R - 2 * d ≤ ‖x.2‖ := hx.2.2
      linarith
    · have hh := mem_closedBall_zero_iff.mp hx.2.1
      linarith
  have aqI := nTM f V hlim dxH.toContinuousMap
    (isCompact_univ.prod hK) hW sLx
  have fO := nTM f V hlim
    ⟨fun x => V x.2, V.continuous.comp continuous_snd⟩
    (isCompact_univ.prod (isCompact_closedBall (0 : aW) (R + 1))) hU
    (fun _ _ => hdiag rfl)
  have yJ : 4 * π * R * (H * A / 2 * (B * L) + d * (B * L) ^ 2) ≤ eta := by
    have hAa : A * (4 * (K₁ + 1)) = eta := by
      dsimp only [A]
      exact div_mul_cancel₀ _ (by positivity)
    have hdd := (le_div_iff₀ (by positivity : 0 < 4 * (K₂ + 1))).mp bHO
    have h₁ : K₁ * A ≤ eta / 4 := by nlinarith
    have h₂ : K₂ * d ≤ eta / 4 := by nlinarith
    calc
      _ = K₁ * A + K₂ * d := by dsimp only [K₁, K₂]; ring
      _ ≤ eta := by linarith
  filter_upwards [aIB, aqI, fO] with j hj sLy kLx
  have sLz (z : aW) (hz : ‖z‖ < R + 2 * d) : (f j z, V z) ∈ U :=
    kLx (0, z) ⟨mem_univ _, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have acg (x : unitInterval × aW) (hlo : R - 2 * d < ‖x.2‖)
      (hhi : ‖x.2‖ < R + 2 * d) : (f j x.2, dxH x) ∈ W :=
    sLy x ⟨mem_univ _, mem_closedBall_zero_iff.mpr hhi.le, hlo.le⟩
  have nTU (z : aW) (hlo : R - 2 * d < ‖z‖)
      (hhi : ‖z‖ < R + 2 * d) : (F j z, a z) ∈ W := by
    simpa only [dxH.apply_one, ContinuousMap.comp_apply, f, a, vs,
      ContinuousMap.coe_mk, Function.comp_apply] using acg (1, z) hlo hhi
  let D := bVP C (F j) a R d
  have hD : Qp (𝓡 2) (𝓡 n) 1 D := sLA C h0 h1
    (fun t ht q hq => hC (t, q) ⟨ht, hq⟩) (hF j) ha hd hRd
    (fun z hlo hhi => hWU (nTU z hlo hhi))
  let P := fun z : aW => D ((scale j)⁻¹ • z)
  have hP : Qp (𝓡 2) (𝓡 n) 1 P :=
    hD.comp (((scale j)⁻¹ • ContinuousLinearMap.id ℝ aW).contDiff.contMDiff)
  have kLy (z : aW) (hz : scale j * (R + d) < ‖z‖) :
      P z = s j ((chartAt aW (c j)).symm z) := by
    have hr : R + d ≤ ‖(scale j)⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (jg j).le), ← div_eq_inv_mul]
      exact ((lt_div_iff₀ (jg j)).mpr (by nlinarith only [hz])).le
    change bVP C (F j) a R d ((scale j)⁻¹ • z) = _
    rw [gmO C (F j) a hr]
    change s j ((chartAt aW (c j)).symm (scale j • ((scale j)⁻¹ • z))) = _
    rw [smul_inv_smul₀ (jg j).ne']
  let h := dMQ (s j) (c j) P
  have hh : Qp (𝓡 2) (𝓡 n) 1 h :=
    sLB (hs j) (c j) hP kLy
  have u7 (z : aW) : h ((chartAt aW (c j)).symm (scale j • z)) = D z := by
    change dMQ (s j) (c j) P ((chartAt aW (c j)).symm (scale j • z)) = _
    rw [sLC]
    change D ((scale j)⁻¹ • (scale j • z)) = D z
    rw [inv_smul_smul₀ (jg j).ne']
  obtain ⟨d3E, G, cGs, anQ⟩ := sLD C h0 h1
    (fun t ht q hq => (hC (t, q) ⟨ht, hq⟩).continuousAt)
    (f j) V a dxH.toHomotopy hd sLz
    (fun x hlo hhi => hWU (acg x hlo hhi))
  let G' : C(unitInterval × aW, M) :=
    ⟨fun x => G (x.1, (scale j)⁻¹ • x.2),
      G.continuous.comp (f := fun x : unitInterval × aW => (x.1, (scale j)⁻¹ • x.2))
        (continuous_fst.prodMk (continuous_snd.const_smul ((scale j)⁻¹)))⟩
  have sLE (t : unitInterval) (z : aW) (hz : scale j * (R + d) < ‖z‖) :
      G' (t, z) = s j ((chartAt aW (c j)).symm z) := by
    have hr : R + d ≤ ‖(scale j)⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (jg j).le), ← div_eq_inv_mul]
      exact ((lt_div_iff₀ (jg j)).mpr (by nlinarith only [hz])).le
    change G (t, (scale j)⁻¹ • z) = _
    rw [anQ t _ hr]
    change s j ((chartAt aW (c j)).symm (scale j • ((scale j)⁻¹ • z))) = _
    rw [smul_inv_smul₀ (jg j).ne']
  have kLz (z : aW) : G' (0, z) = s j ((chartAt aW (c j)).symm z) := by
    change G (0, (scale j)⁻¹ • z) = _
    rw [G.apply_zero]
    change s j ((chartAt aW (c j)).symm (scale j • ((scale j)⁻¹ • z))) = _
    rw [smul_inv_smul₀ (jg j).ne']
  obtain ⟨h', hh', heq⟩ := sLF
    ⟨s j, (hs j).continuous⟩ (c j) G' sLE kLz
  have j6 : (fun z => G' (1, z)) = P := by
    funext z
    change G (1, (scale j)⁻¹ • z) = _
    rw [G.apply_one, cGs]
    rfl
  have sLG : (⟨h, hh.continuous⟩ : C(aZ, M)) = h' := by
    ext p
    rw [heq, j6]
    rfl
  refine ⟨h, hh, by rw [sLG]; exact hh', ?_⟩
  obtain ⟨hiF, kKg⟩ := nTT g (hs j) (c j) (jg j)
  obtain ⟨hiD, jhA⟩ := nTT g hh (c j) (jg j)
  have fD2 : (fun z => h ((chartAt aW (c j)).symm (scale j • z))) = D := funext u7
  rw [fD2] at hiD jhA
  obtain ⟨hia, _, nTV⟩ := sLh g hv hR
  change (∫ z in ball (0 : aW) R, abV g a z) = _ at nTV
  have ad6 := sLq g hD hd hdlt (fun z hz => by
    have hlo : R - d < ‖z‖ := not_le.mp (by simpa only [mem_closedBall_zero_iff] using hz.2)
    have hhi : ‖z‖ < R + d := mem_ball_zero_iff.mp hz.1
    have hp := nTU z (by linarith) (by linarith)
    have hzK : z ∈ closedBall (0 : aW) (R + 1) :=
      mem_closedBall_zero_iff.mpr (by linarith)
    exact hdensity C W (fun x hx => (hC x ⟨hx.1, hWU hx.2⟩).mdifferentiableAt one_ne_zero)
      A B L hA.le hB hL.le (fun x hx => (htime x hx).le)
      (fun x hx => oD x ⟨hx.1, hWU hx.2⟩) (F j) a (hF j) ha R d hd z
      (norm_pos_iff.mp (by linarith)) hlo hhi hp (fun w => by
        have h₀ := hj z hzK w
        have h₁ := sLs z hzK w
        dsimp only [L]
        nlinarith))
  have nTW := sLr g C (F j) a hd hiF hia hiD
    (ad6.2.trans yJ)
  rw [jhA, kKg, nTV] at nTW
  exact nTW
end PoincareMT.q6
end
end
section
open Set Filter
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeX5 : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeX6 : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeX7 :
    Qg (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeX8 :
    Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeX9 : Qg (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeYa : Qj ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace
def faj (g : RiemannianMetric n M) (p : M)
    (u : aW → E) (lambda : aW → ℝ) (rho c : ℝ) (x : aW) : E :=
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let V := fun i : Fin 2 => fderiv ℝ u x (b i)
  let d := rho ^ 2 * lambda x + ∑ i : Fin 2, G (u x) (V i) (V i)
  dMS (aaZ G (u x)) (G (u x)) (fderiv ℝ G (u x))
    V (lambda x) (fun i => fderiv ℝ lambda x (b i)) d c
set_option maxHeartbeats 1600000 in
theorem sNw
    (g : RiemannianMetric n M) (p : M) {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt (𝓡 n) p).target)
    (u : ℕ → aW → E) (lambda : ℕ → aW → ℝ) (rho c : ℕ → ℝ)
    (center : aW) {R D L N : ℝ}
    (hD : 0 ≤ D) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) (Metric.ball center R))
    (aaY : ∀ j, ContDiffOn ℝ ∞ (lambda j) (Metric.ball center R))
    (hrange : ∀ j, MapsTo (u j) (Metric.ball center R) K)
    (oR : ∀ j x, x ∈ Metric.ball center R → ∀ i : Fin 2,
      ‖fderiv ℝ (u j) x (b i)‖ ≤ D)
    (hl : ∀ j x, x ∈ Metric.ball center R → 0 < lambda j x ∧ (lambda j x)⁻¹ ≤ L)
    (hdl : ∀ j x, x ∈ Metric.ball center R → ∀ i : Fin 2,
      ‖fderiv ℝ (lambda j) x (b i)‖ ≤ N)
    (jD : ∀ j, 0 < rho j) (hc : Tendsto c atTop (𝓝 0))
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∀ j, c j ≤ 1)
    (heq : ∀ j x, x ∈ Metric.ball center R →
      let G := g.c7 (extChartAt (𝓡 n) p).symm
      let Gamma := aaZ G
      let w := fun y => ((rho j) ^ 2 + (∑ i : Fin 2,
        G (u j y) (fderiv ℝ (u j) y (b i)) (fderiv ℝ (u j) y (b i))) /
          lambda j y) ^ (c j)
      ∑ i : Fin 2, aco Gamma (u j)
        (fun y => w y • fderiv ℝ (u j) y (b i)) (b i) x = 0) :
    ∃ A F : ℝ, 0 ≤ A ∧ 0 ≤ F ∧
      (∀ j x, x ∈ Metric.ball center R → ‖u j x‖ ≤ A ∧
        ∀ i : Fin 2, ‖fderiv ℝ (u j) x (b i)‖ ≤ A) ∧
      (∀ j x, x ∈ Metric.ball center R →
        ‖faj g p (u j) (lambda j) (rho j) (c j) x‖ ≤ F) ∧
      ∀ delta : ℝ, 0 < delta → ∀ᶠ j in atTop, ∀ x ∈ Metric.ball center R,
        ‖(∑ i : Fin 2, c7L (u j) x i i) -
          faj g p (u j) (lambda j) (rho j) (c j) x‖ ≤
          delta * Real.sqrt (∑ i : Fin 2, ∑ k : Fin 2,
            ‖c7L (u j) x i k‖ ^ 2) := by
  let G := g.c7 (extChartAt (𝓡 n) p).symm
  let Gamma := aaZ G
  obtain ⟨kappa, B, aaS, hB, -, hGB, bVM⟩ := cOI g p hK hKt
  have hG (y : E) (hy : y ∈ K) : ContDiffAt ℝ ∞ G y :=
    (g.apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (hKt hy))
  have hDG : ContinuousOn (fderiv ℝ G) K := fun y hy =>
    ((hG y hy).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have ahj : ContinuousOn Gamma K := fun y hy =>
    (aOg (hG y hy)
      (g.aDh p (hKt hy))).continuousAt.continuousWithinAt
  obtain ⟨J0, hJ0⟩ := hK.exists_bound_of_continuousOn hDG
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn ahj
  obtain ⟨A0, hA0⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  let J := max J0 0
  let C := max C0 0
  let A := max D (max A0 0)
  let F := 2 * C * D ^ 2 + (2 * J * D ^ 2 / kappa + 2 * L * N * D)
  have hJ : 0 ≤ J := le_max_right _ _
  have hC : 0 ≤ C := le_max_right _ _
  have hJB (y : E) (hy : y ∈ K) : ‖fderiv ℝ G y‖ ≤ J :=
    (hJ0 y hy).trans (le_max_left _ _)
  have hCB (y : E) (hy : y ∈ K) : ‖Gamma y‖ ≤ C :=
    (hC0 y hy).trans (le_max_left _ _)
  let Q := fun j x => ∑ i : Fin 2, G (u j x) (fderiv ℝ (u j) x (b i))
    (fderiv ℝ (u j) x (b i))
  let den := fun j x => (rho j) ^ 2 * lambda j x + Q j x
  have hQ (j x) (hx : x ∈ Metric.ball center R) : 0 ≤ Q j x := by
    apply Finset.sum_nonneg
    intro i _
    exact (mul_nonneg aaS.le (sq_nonneg _)).trans (bVM _ (hrange j hx) _)
  have hd (j x) (hx : x ∈ Metric.ball center R) : 0 < den j x := by
    have := jD j
    have := (hl j x hx).1
    have := hQ j x hx
    dsimp only [den]
    positivity
  have hden (j x) (hx : x ∈ Metric.ball center R) : Q j x ≤ den j x := by
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (hl j x hx).1.le)
  refine ⟨A, F, hD.trans (le_max_left _ _), by dsimp [F]; positivity, ?_, ?_, ?_⟩
  · intro j x hx
    exact ⟨(hA0 _ (hrange j hx)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun i => (oR j x hx i).trans (le_max_left _ _)⟩
  · intro j x hx
    have h := sNp (Gamma (u j x)) (G (u j x))
      (fderiv ℝ G (u j x)) (fun i => fderiv ℝ (u j) x (b i))
      (fun i => fderiv ℝ (lambda j) x (b i)) (hl j x hx).1 (hd j x hx) (hc0 j)
      aaS (hCB _ (hrange j hx)) (hJB _ (hrange j hx)) (bVM _ (hrange j hx))
      (hden j x hx) (oR j x hx) (hl j x hx).2 (hdl j x hx)
    change ‖faj g p (u j) (lambda j) (rho j) (c j) x‖ ≤ _ at h
    apply h.trans
    dsimp only [F]
    have hp : 0 ≤ 2 * J * D ^ 2 / kappa + 2 * L * N * D := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (hc1 j) hp]
  · intro delta hdelta
    have ht : Tendsto (fun j => c j * (4 * B / kappa)) atTop (𝓝 0) := by
      simpa using hc.mul_const (4 * B / kappa)
    filter_upwards [ht.eventually (gt_mem_nhds hdelta)] with j hj
    intro x hx
    have hux := (hu j).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    have hsym (v w : E) : G (u j x) v w = G (u j x) w v := g.symm _ _ _
    have hpos (v : E) : 0 ≤ G (u j x) v v :=
      (mul_nonneg aaS.le (sq_nonneg _)).trans (bVM _ (hrange j hx) _)
    have he := sNs Gamma G (u j) (lambda j) x
      (hux.of_le (WithTop.coe_le_coe.mpr le_top))
      ((hG _ (hrange j hx)).differentiableAt (by simp))
      (((aaY j).contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      (hl j x hx).1 (jD j) hsym hpos (heq j x hx)
    change (∑ i : Fin 2, c7L (u j) x i i) + c j •
      crf (G (u j x)) (fun i => fderiv ℝ (u j) x (b i))
        (c7L (u j) x) (den j x) =
      faj g p (u j) (lambda j) (rho j) (c j) x at he
    have hb := nUu (G (u j x)) (fun i => fderiv ℝ (u j) x (b i))
      (c7L (u j) x) (hd j x hx) aaS (hGB _ (hrange j hx))
      (bVM _ (hrange j hx)) (hden j x hx)
    rw [← he, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hc0 j)]
    calc
      _ ≤ c j * ((4 * B / kappa) * Real.sqrt
          (∑ i : Fin 2, ∑ k : Fin 2, ‖c7L (u j) x i k‖ ^ 2)) := by
        exact mul_le_mul_of_nonneg_left hb (hc0 j)
      _ ≤ delta * Real.sqrt
          (∑ i : Fin 2, ∑ k : Fin 2, ‖c7L (u j) x i k‖ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hj.le (Real.sqrt_nonneg _)
end PoincareMT.q6
end
end
section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
noncomputable section
universe u
namespace PoincareMT.q6
open abq ah8 aRH
  Poincare.Riemannian.aVo
variable {n : ℕ} {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local instance aeXP : Qg (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXQ : Qj ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance aeXR :
    Qg (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance aeXS :
    Qj ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
def enR (g : RiemannianMetric n M) (b : M)
    (u : aW → E) (w : aW → ℝ) (phi : aW → E)
    (z : aW) : ℝ :=
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let V := fun i : Fin 2 => fderiv ℝ u z (e i)
  w z * ((∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i) (V i)) +
    2 * ∑ i : Fin 2, G (u z) (V i) (fderiv ℝ phi z (e i)))
set_option maxHeartbeats 1600000 in
theorem sNb
    (g : RiemannianMetric n M) (b : M)
    {u phi : aW → E} {w : aW → ℝ} {O : Set aW}
    (hO : IsOpen O) (hu : ContDiffOn ℝ ∞ u O) (hw : ContDiffOn ℝ ∞ w O)
    (hrange : MapsTo u O (extChartAt (𝓡 n) b).target)
    (jw : ContDiff ℝ ∞ phi) (bKZ : HasCompactSupport phi)
    (bK0 : tsupport phi ⊆ O)
    (heq : ∀ z ∈ O,
      let Gamma := aaZ
        (g.c7 (extChartAt (𝓡 n) b).symm)
      ∑ i : Fin 2, aco Gamma u
        (fun y => w y • fderiv ℝ u y (e i)) (e i) z = 0) :
    Integrable (enR g b u w phi) ∧
      (∫ z, enR g b u w phi z) = 0 := by
  let G := g.c7 (extChartAt (𝓡 n) b).symm
  let Gamma := aaZ G
  let A := dkg Gamma u
  let B := fun z => G (u z)
  let V := fun i z => fderiv ℝ u z (e i)
  let W := fun i z => w z • V i z
  let P := fun z => ∑ i : Fin 2,
    B z (awb A phi z (e i)) (W i z)
  have hG (z : aW) (hz : z ∈ O) : ContDiffAt ℝ ∞ G (u z) :=
    (g.apf b).contDiffAt
      ((isOpen_extChartAt_target b).mem_nhds (hrange hz))
  have ahj (z : aW) (hz : z ∈ O) : ContDiffAt ℝ ∞ Gamma (u z) :=
    aOg (hG z hz)
      (g.aDh b (hrange hz))
  have lV (z : aW) (hz : z ∈ O) : cOJ G Gamma (u z) :=
    cYl g b (hrange hz)
  have hA : ContDiffOn ℝ ∞ A O := by
    intro z hz
    exact (jhM (ahj z hz)
      (hu.contDiffAt (hO.mem_nhds hz))).contDiffWithinAt
  have hB : ContDiffOn ℝ ∞ B O := by
    intro z hz
    exact ((hG z hz).comp z (hu.contDiffAt (hO.mem_nhds hz))).contDiffWithinAt
  have hW (i : Fin 2) : ContDiffOn ℝ ∞ (W i) O :=
    hw.smul ((hu.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const)
  have fEb (z : aW) (hz : z ∈ O) (d : aW) (a c : E) :
      fderiv ℝ (fun y => B y a c) z d = B z (A z d a) c + B z a (A z d c) := by
    simpa [bp4, B, A, dkg] using
      enK (lV z hz) ((hG z hz).differentiableAt (by simp))
        ((hu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
        (differentiableAt_const a) (differentiableAt_const c) d
  have hi (i : Fin 2) := kLU (μ := volume)
    hO hA hB jw.contDiffOn (hW i) bKZ bK0 (e i)
  have hip : Integrable P := integrable_finsetSum _ (fun i _ => (hi i).1)
  have hPi : (∫ z, P z) = 0 := by
    have hij (i : Fin 2) := nUt (μ := volume)
      hO hA hB jw.contDiffOn (hW i) bKZ bK0 fEb (e i)
    have hz (z : aW) :
        ∑ i : Fin 2, B z (phi z) (awb A (W i) z (e i)) = 0 := by
      rw [← map_sum]
      by_cases hz : z ∈ O
      · have hh := heq z hz
        change (∑ i : Fin 2, awb A (W i) z (e i)) = 0 at hh
        rw [hh, map_zero]
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (bK0 h)), map_zero, zero_apply]
    change (∫ z, ∑ i : Fin 2,
      B z (awb A phi z (e i)) (W i z)) = 0
    rw [integral_finsetSum _ (fun i _ => (hi i).1)]
    simp_rw [hij]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => (hi i).2)]
    simp only [hz, integral_zero, neg_zero]
  have hpoint (z : aW) : enR g b u w phi z = 2 * P z := by
    by_cases hz : z ∈ O
    · have hterm (i : Fin 2) :
          fderiv ℝ G (u z) (phi z) (V i z) (V i z) +
            2 * G (u z) (V i z) (fderiv ℝ phi z (e i)) =
          2 * G (u z) (aco Gamma u phi (e i) z) (V i z) := by
        rw [lV z hz (phi z) (V i z) (V i z)]
        have hsym (a c : E) : G (u z) a c = G (u z) c a := g.symm _ _ _
        have hGs := c7E g b (u z) (phi z) (V i z)
        dsimp only [bp4]
        rw [hGs, hsym (V i z) (Gamma (u z) (V i z) (phi z)),
          hsym (V i z) (fderiv ℝ phi z (e i))]
        simp only [map_add, add_apply]
        dsimp only [Gamma, G, V]
        ring
      have h0 := hterm 0
      have h1 := hterm 1
      change w z * ((∑ i : Fin 2, fderiv ℝ G (u z) (phi z) (V i z) (V i z)) +
        2 * ∑ i : Fin 2, G (u z) (V i z) (fderiv ℝ phi z (e i))) = 2 * P z
      have hs :
          (fderiv ℝ G (u z) (phi z) (V 0 z) (V 0 z) +
            fderiv ℝ G (u z) (phi z) (V 1 z) (V 1 z)) +
          2 * (G (u z) (V 0 z) (fderiv ℝ phi z (e 0)) +
            G (u z) (V 1 z) (fderiv ℝ phi z (e 1))) =
          2 * (G (u z) (aco Gamma u phi (e 0) z) (V 0 z) +
            G (u z) (aco Gamma u phi (e 1) z) (V 1 z)) := by
        linarith only [h0, h1]
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hs]
      simp only [P, B, W, Fin.sum_univ_two, map_smul, smul_eq_mul]
      change _ = 2 * (w z * G (u z) (aco Gamma u phi (e 0) z) (V 0 z) +
        w z * G (u z) (aco Gamma u phi (e 1) z) (V 1 z))
      ring
    · have hpz := image_eq_zero_of_notMem_tsupport (fun h => hz (bK0 h))
      have hpd := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hz (bK0 h))
      simp only [enR, hpz, hpd, zero_apply, map_zero, mul_zero,
        P, awb, add_zero, Finset.sum_const_zero]
  constructor
  · exact (hip.const_mul 2).congr (Filter.Eventually.of_forall fun z => (hpoint z).symm)
  · simp_rw [hpoint]
    rw [integral_const_mul, hPi, mul_zero]
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "D[" i "]" f => fun x : Plane => fderiv ℝ f x (EuclideanSpace.single i 1)
private theorem sL6 {i : Fin 2} {u v p q : Plane → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume)
    (hp : MemLp p 2 volume) (hq : MemLp q 2 volume)
    (hw : aaK i p u univ) (hvq : aaK i q v univ) :
    aaK i (fun x => p x + q x) (fun x => u x + v x) univ := by
  intro φ hφ hc hs
  have hφm := hφ.continuous.memLp_of_hasCompactSupport
    (μ := volume) (p := (2 : ℝ≥0∞)) hc
  have hDm := ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    ).memLp_of_hasCompactSupport (μ := volume) (p := (2 : ℝ≥0∞))
      (hc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  have h1 := hw φ hφ hc hs
  have h2 := hvq φ hφ hc hs
  simp only [Measure.restrict_univ] at h1 h2 ⊢
  simp only [add_mul]
  have hl := integral_add (hu.integrable_mul hDm) (hv.integrable_mul hDm)
  have hr := integral_add (hp.integrable_mul hφm) (hq.integrable_mul hφm)
  simp only [Pi.mul_apply] at hl hr
  rw [hl, hr, h1, h2]
  ring
def fDV {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (i : Fin 2) (x : Plane) : E :=
  χ x • p i x + fderiv ℝ χ x (EuclideanSpace.single i 1) • u x
def eIk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (H : Fin 2 → Fin 2 → Plane → E) (i j : Fin 2) (x : Plane) : E :=
  (χ x • H i j x + fderiv ℝ χ x (EuclideanSpace.single j 1) • p i x) +
    (fderiv ℝ χ x (EuclideanSpace.single i 1) • p j x +
      fderiv ℝ (D[i] χ) x (EuclideanSpace.single j 1) • u x)
theorem sJ6 {m : ℕ} {O : Set Plane}
    {u : Plane → Qa ℝ (Fin m)}
    {p : Fin 2 → Plane → Qa ℝ (Fin m)}
    {H : Fin 2 → Fin 2 → Plane → Qa ℝ (Fin m)}
    (hu : MemLp u 2 (volume.restrict O))
    (hp : ∀ i, MemLp (p i) 2 (volume.restrict O))
    (hw : ∀ i b, aaK i (fun x => p i x b) (fun x => u x b) O)
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict O))
    (hwH : ∀ i j b, aaK j (fun x => H i j x b) (fun x => p i x b) O)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ ⊆ O) :
    MemLp (fun x => χ x • u x) 2 volume ∧
    (∀ i, MemLp (fDV χ u p i) 2 volume) ∧
    (∀ i b, aaK i (fun x => fDV χ u p i x b)
      (fun x => (χ x • u x) b) univ) ∧
    (∀ i j, MemLp (eIk χ u p H i j) 2 volume) ∧
    ∀ i j b, aaK j (fun x => eIk χ u p H i j x b)
      (fun x => fDV χ u p i x b) univ := by
  have hm {v : Plane → Qa ℝ (Fin m)}
      (hv : MemLp v 2 (volume.restrict O)) (b : Fin m)
      (K : Set Plane) (_ : IsCompact K) (hKO : K ⊆ O) :
      MemLp (fun x => v x b) 2 (volume.restrict K) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) b).comp_memLp' hv).mono_measure
      (Measure.restrict_mono hKO le_rfl)
  have hd (i : Fin 2) : ContDiff ℝ ∞ (D[i] χ) :=
    hχ.fderiv_right (by simp) |>.clm_apply contDiff_const
  have hdc (i : Fin 2) : HasCompactSupport (D[i] χ) :=
    hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hds (i : Fin 2) : tsupport (D[i] χ) ⊆ O :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hs
  have h1 (i : Fin 2) (b : Fin m) :=
    Poincare.Analysis.Elliptic.g8X i (hm hu b) (hm (hp i) b) hχ hc hs
  have h2 (i j : Fin 2) (b : Fin m) :=
    Poincare.Analysis.Elliptic.g8X j
      (hm (hp i) b) (hm (hH i j) b) hχ hc hs
  have h3 (i j : Fin 2) (b : Fin m) :=
    Poincare.Analysis.Elliptic.g8X j
      (hm hu b) (hm (hp j) b) (hd i) (hdc i) (hds i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply memLp_piLp_iff.mpr
    intro b
    exact Poincare.Analysis.Elliptic.enO
      (hm hu b) hχ.continuous hc hs
  · intro i
    exact memLp_piLp_iff.mpr fun b => h1 i b
  · intro i b
    exact Poincare.Analysis.Elliptic.g8Y i
      (hm hu b) (hm (hp i) b) (hw i b) hχ hc hs
  · intro i j
    exact memLp_piLp_iff.mpr fun b => (h2 i j b).add (h3 i j b)
  · intro i j b
    have hw1 := Poincare.Analysis.Elliptic.g8Y j
      (hm (hp i) b) (hm (hH i j) b) (hwH i j b) hχ hc hs
    have hw2 := Poincare.Analysis.Elliptic.g8Y j
      (hm hu b) (hm (hp j) b) (hw j b) (hd i) (hdc i) (hds i)
    exact sL6
      (Poincare.Analysis.Elliptic.enO (hm (hp i) b)
        hχ.continuous hc hs)
      (Poincare.Analysis.Elliptic.enO (hm hu b)
        (hd i).continuous (hdc i) (hds i)) (h2 i j b) (h3 i j b) hw1 hw2
theorem nTk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (H : Fin 2 → Fin 2 → Plane → E) (i j : Fin 2) (x : Plane)
    (hx : x ∉ tsupport χ) : eIk χ u p H i j x = 0 := by
  have hd (k : Fin 2) : (D[k] χ) x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := D[k] χ) (fun h =>
      hx (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single k 1) h))
  have hdd : (D[j] (D[i] χ)) x = 0 :=
    image_eq_zero_of_notMem_tsupport (f := D[j] (D[i] χ)) (fun h =>
      hx ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1))
        ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)) h)))
  simp only [eIk, image_eq_zero_of_notMem_tsupport hx, hd, hdd,
    zero_smul, add_zero]
theorem sKb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (χ : Plane → ℝ) (u : Plane → E) (p : Fin 2 → Plane → E)
    (H : Fin 2 → Fin 2 → Plane → E) {S : Set Plane} (hS : IsOpen S)
    (hone : ∀ x ∈ S, χ x = 1) (i j : Fin 2) (x : Plane) (hx : x ∈ S) :
    eIk χ u p H i j x = H i j x := by
  have hd (k : Fin 2) (y : Plane) (hy : y ∈ S) : (D[k] χ) y = 0 := by
    have he : χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
      eventuallyEq_of_mem (hS.mem_nhds hy) (fun z hz => hone z hz)
    dsimp only
    rw [he.fderiv_eq (𝕜 := ℝ)]
    simp
  have hdd : (D[j] (D[i] χ)) x = 0 := by
    have he : (D[i] χ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      eventuallyEq_of_mem (hS.mem_nhds hx) (hd i)
    dsimp only
    rw [he.fderiv_eq (𝕜 := ℝ)]
    simp
  simp only [eIk, hone x hx, hd _ x hx, hdd, one_smul, zero_smul, add_zero]
end PoincareMT.q6
end
end
section
open Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal
noncomputable section
namespace PoincareMT.q6
open Poincare.Analysis.Sobolev.Weak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem sKc {E : Type*} [Qg E]
    {O : Set Plane} {f : Plane → E} (hf : MemLp f 4 (volume.restrict O))
    (a : Plane) {r : ℝ} (hr : 0 < r) (hsub : Metric.ball a r ⊆ O) :
    (∫ x in Metric.ball a r, ‖f x‖ ^ 2) ≤
      Real.sqrt Real.pi * r * Real.sqrt (∫ x in O, ‖f x‖ ^ 4) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball a r)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (Metric.ball a r) < ⊤)⟩
  have hfB := hf.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hs : MemLp (fun x => ‖f x‖ ^ 2) 2 (volume.restrict (Metric.ball a r)) := by
    have hdiv : (4 : ℝ≥0∞) / 2 = 2 := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_div_assoc,
        ENNReal.div_self (by norm_num) (by norm_num), mul_one]
    simpa only [hdiv, ENNReal.toReal_ofNat, Real.rpow_two] using hfB.norm_rpow_div 2
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x : Plane => sq_nonneg ‖f x‖)
    (Eventually.of_forall fun _ : Plane => (zero_le_one : (0 : ℝ) ≤ 1))
    (by simpa using hs) (memLp_const (μ := volume.restrict (Metric.ball a r)) (1 : ℝ))
  have hvol : volume.real (Metric.ball a r) = r ^ 2 * Real.pi := by
    simp only [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
      ENNReal.toReal_ofReal Real.pi_pos.le]
  have aCV : (∫ x in Metric.ball a r, ‖f x‖ ^ 4) ≤ ∫ x in O, ‖f x‖ ^ 4 :=
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Eventually.of_forall fun x => pow_nonneg (norm_nonneg _) _)
      (hf.integrable_norm_pow (by norm_num))
  have nTm : (∫ x in Metric.ball a r, ‖f x‖ ^ 2) ≤
      Real.sqrt (∫ x in Metric.ball a r, ‖f x‖ ^ 4) *
        Real.sqrt (volume.real (Metric.ball a r)) := by
    simpa only [mul_one, Real.rpow_two, ← pow_mul, one_pow, integral_const,
      smul_eq_mul, mul_one, ← Real.sqrt_eq_rpow, Measure.real, Measure.restrict_apply_univ,
      show (2 : ℕ) * 2 = 4 from rfl] using hCS
  rw [hvol, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le] at nTm
  calc
    _ ≤ Real.sqrt (∫ x in Metric.ball a r, ‖f x‖ ^ 4) * (r * Real.sqrt Real.pi) := nTm
    _ ≤ Real.sqrt (∫ x in O, ‖f x‖ ^ 4) * (r * Real.sqrt Real.pi) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt aCV) (by positivity)
    _ = _ := by ring
theorem sKd {E : Type*} [Qg E]
    {O : Set Plane} {H : Fin 2 → Fin 2 → Plane → E} {f : Plane → E}
    (hH : ∀ i j, MemLp (H i j) 2 (volume.restrict O))
    (hf : MemLp f 2 (volume.restrict O)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hres : ∀ᵐ x ∂volume.restrict O,
      ‖(∑ i : Fin 2, H i i x) - f x‖ ≤
        δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) :
    (∫ x in O, ‖∑ i : Fin 2, H i i x‖ ^ 2) ≤
      2 * δ ^ 2 * aJ5 H O + 2 * ∫ x in O, ‖f x‖ ^ 2 := by
  have ht := (memLp_finsetSum Finset.univ (fun i _ => hH i i)).norm.integrable_sq
  have he := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => (hH i j).norm.integrable_sq))
  have hf2 := hf.norm.integrable_sq
  have hle := integral_mono_ae ht ((he.const_mul (2 * δ ^ 2)).add (hf2.const_mul 2))
    (hres.mono fun x hx => by
      have he0 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hn := (norm_le_norm_sub_add (∑ i : Fin 2, H i i x) (f x)).trans
        (add_le_add hx le_rfl)
      have hn2 := (sq_le_sq₀ (norm_nonneg _)
        (add_nonneg (mul_nonneg hδ (Real.sqrt_nonneg _)) (norm_nonneg _))).mpr hn
      have hs := Real.sq_sqrt he0
      have jg : (δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2)) ^ 2 =
          δ ^ 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2) := by rw [mul_pow, hs]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (δ * Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖H i j x‖ ^ 2) -
        ‖f x‖)])
  simpa only [Pi.add_apply, integral_add (he.const_mul (2 * δ ^ 2)) (hf2.const_mul 2),
    integral_const_mul, aJ5] using hle
end PoincareMT.q6
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qo M] [Nonempty M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [NoncompactSpace M]
theorem jf9
    (g : RiemannianMetric 3 M) (D : aO g)
    (hcomplete : mC g)
    (hpos : D.bR0) :
    Nonempty (aHG g) := by
  obtain ⟨p, o, c, oW, hp⟩ :=
    g.nQk D hcomplete hpos
  obtain ⟨e, he⟩ := g.nQl D hcomplete
    (hpos.nonnegative D) oW
  obtain ⟨H⟩ := g.sCZ D hcomplete
    (hpos.nonnegative D) oW
  exact ⟨⟨p, hp, e, he, H⟩⟩
end PoincareMT.RiemannianMetric
end
end
section
open Set Classical
open scoped Manifold ContDiff Bundle Topology Matrix
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
open Poincare.Topology.Plane.Curves
namespace PoincareMT.Topology.Surface.afO.aGE.aPD
universe u
variable {M : Type u} [Qb M]
  [Qe (Qa ℝ (Fin 2)) M] [Qh (𝓡 2) ∞ M]
  {D : afO (M := M)} {e : D.ajr} {R : D.regions}
  {C : Qd (Qa ℝ (Fin 2)) M} {a b : ℝ}
  {S : D.aGE e R C a b}
  {aWZ aVw : Qa ℝ (Fin 2)} (K : S.aPD aWZ aVw)
  {δ r : ℝ}
  (B : ∀ i : Fin S.count, (S.piece i).azF (K.atz i) δ r r)
theorem te7
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    ∃ c : ℝ, 0 < c ∧
      anp ((B j).faces.adI ((B j).faces.agr, true))
          ((B j).faces.aa5 ((B j).faces.agr, true)) 0 1 = c •
        anp ((B i).faces.adI ((B i).faces.agp, false))
          ((B i).faces.aa5 ((B i).faces.agp, false)) 1 2 := by
  have hFi := bH0 C (S.piece i).frame hC aHi
  have hFj := bH0 C (S.piece j).frame hC aHi
  apply s70
    ((B i).faces.adI ((B i).faces.agp, false))
    ((B j).faces.adI ((B j).faces.agr, true))
    ((B i).faces.aa5 ((B i).faces.agp, false))
    ((B j).faces.aa5 ((B j).faces.agr, true))
    ((B i).faces.ce5 hFi.1 _) ((B i).faces.ckO hFi.2 _)
    ((B j).faces.ce5 hFj.1 _) ((B j).faces.ckO hFj.2 _)
    ((B i).faces.bdy _) ((B j).faces.bdy _)
    (by decide) (by decide)
  · rw [funext (B i).faces.jlR,
      funext (B j).faces.jlQ]
    exact K.kRT B i j hij
  · rw [(B i).go1 (S.aAR i).le,
      (B j).go0 (S.aAR j).le, hij]
theorem te8
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    (B i).faces.vertex (Fin.last (B i).faces.interface.count, false) =
        (D.edge e.1 e.2).map (S.cut i.succ) ∧
      (B j).faces.vertex (0, false) = (D.edge e.1 e.2).map (S.cut i.succ) := by
  constructor
  · have h := (B i).go1 (S.aAR i).le
    rw [(B i).faces.b9s] at h
    change (B i).faces.vertex ((B i).faces.agp.succ, false) = _ at h
    have hl : (B i).faces.agp.succ = Fin.last (B i).faces.interface.count := by
      apply Fin.ext
      have hn := (B i).faces.interface.count_pos
      simp only [ajc.agp, Fin.val_succ, Fin.val_last]
      omega
    rwa [hl] at h
  · have h := (B j).go0 (S.aAR j).le
    rw [(B j).faces.b9s] at h
    change (B j).faces.vertex (0, false) = _ at h
    rwa [hij]
theorem s7C
    (hC : Qc (𝓡 2) (𝓡 2) ∞ C C.source)
    (aHi : Qc (𝓡 2) (𝓡 2) ∞ C.symm C.target)
    (g : RiemannianMetric 2 M)
    (lines : ∀ i : Fin S.count, Fin (B i).faces.interface.count × Bool →
      List (Qa ℝ (Fin 2) →ᵃ[ℝ] ℝ))
    (i j : Fin S.count) (hij : i.succ = j.castSucc) :
    (∑ p : Fin (B i).faces.interface.count × Bool,
      afF g ((B i).faces.adI p)
        ((vE.single ((B i).faces.aa5 p)
          ((B i).faces.aa5 p).ind).ac7 (lines i p))
        ((D.edge e.1 e.2).map (S.cut i.succ))) +
      (∑ p : Fin (B j).faces.interface.count × Bool,
      afF g ((B j).faces.adI p)
        ((vE.single ((B j).faces.aa5 p)
          ((B j).faces.aa5 p).ind).ac7 (lines j p))
        ((D.edge e.1 e.2).map (S.cut i.succ))) = Real.pi := by
  have hFi := bH0 C (S.piece i).frame hC aHi
  have hFj := bH0 C (S.piece j).frame hC aHi
  obtain ⟨hqi, hqj⟩ := K.te8 B i j hij
  have n6K := (B i).faces.n23
    g (hFi.1) (hFi.2) (lines i)
  have n6L := (B j).faces.n22
    g (hFj.1) (hFj.2) (lines j)
  rw [hqi] at n6K
  rw [hqj] at n6L
  rw [n6K, n6L]
  obtain ⟨ci, hci, hvi⟩ := (B i).n21
    (S.aAR i) hC
  obtain ⟨cj, hcj, hvj⟩ := (B j).n20
    (S.aAR j) hC
  obtain ⟨c, hc, hup⟩ := K.te7 B hC aHi i j hij
  have hbase := congrArg (fun t : ℝ =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (D.edge e.1 e.2).map t 1 : Qa ℝ (Fin 2)))
    (congrArg S.cut hij.symm)
  have n6M := hvj.trans (congrArg (fun v : Qa ℝ (Fin 2) => cj • v) hbase)
  dsimp only [TangentSpace] at hvi n6M hup ⊢
  rw [hup, hvi, n6M, g.b9u _ _ _ hci,
    g.b9u _ _ _ hcj, g.cPf _ _ _ hc,
    g.cPh]
  ring
end PoincareMT.Topology.Surface.afO.aGE.aPD
end
section
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf Poincare.Topology.Plane.Triangles
namespace PoincareMT.Topology.Surface.afO
variable {S : Type*} [Qb S]
  [T2Space S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {D : afO (M := S)}
  {P : ∀ p : D.vertices, aeO D.radius (p : S)}
  {region : D.vertices → Bool × Bool → D.regions} {chart : D.regions → S}
  {caps : ∀ p, aeO.aqm (P p)
    (fun s => chart (region p s))}
namespace aNz
variable {e : D.ajr} {R₀ R₁ : D.regions} {a₀ b₀ a₁ b₁ trim : ℝ} {terminal : Bool}
  {G₀ : D.aE6 e R₀ (chartAt (Qa ℝ (Fin 2)) (chart R₀)).symm a₀ b₀}
  {G₁ : D.aE6 e R₁ (chartAt (Qa ℝ (Fin 2)) (chart R₁)).symm a₁ b₁}
  (E₀ : D.aNz P region chart caps e R₀ G₀ terminal trim)
  (E₁ : D.aNz P region chart caps e R₁ G₁ terminal trim)
theorem s9p (hR : R₀ ≠ R₁) : E₀.ab0 ≠ E₁.ab0 := by
  intro h
  exact hR (E₀.ab0_region.symm.trans ((congrArg (region _) h).trans E₁.ab0_region))
theorem s9q (he : E₀.aZt = 2) :
    E₁.aZt = 2 ∧ E₁.ab0.1 = E₀.ab0.1 := by
  have hpoint := E₀.n3Q he
  have hmem := E₁.fbw
  rw [hpoint] at hmem
  have hs := ((caps _).cPc E₀.ab0.1 E₁.ab0).mp hmem
  refine ⟨?_, hs⟩
  apply (caps _).jlB E₁.ab0 E₁.eJO (Or.inr rfl)
  have hb : (((caps (D.afi e terminal)).face E₁.ab0).boundary 2).map 1 =
      (caps (D.afi e terminal)).akN E₁.ab0.1 := by
    rw [(caps _).amf]
    simpa [adz, Fin.succAbove, Fin.lt_def] using
      (caps _).dNK E₁.ab0.1 E₁.ab0.2
  exact E₁.eoM.trans (hpoint.trans (by simpa only [hs] using hb.symm))
theorem s9r (he : E₀.aZt = 1) :
    E₁.aZt = 1 ∧ E₁.ab0.2 = E₀.ab0.2 := by
  have hpoint := E₀.n3R he
  have hmem := E₁.fbw
  rw [hpoint] at hmem
  have hs := ((caps _).cPd E₀.ab0.2 E₁.ab0).mp hmem
  refine ⟨?_, hs⟩
  apply (caps _).jlB E₁.ab0 E₁.eJO (Or.inl rfl)
  have hb : (((caps (D.afi e terminal)).face E₁.ab0).boundary 1).map 1 =
      (caps (D.afi e terminal)).akO E₁.ab0.2 := by
    rw [(caps _).amf]
    simpa [adz] using
      (caps _).dNL E₁.ab0.2 E₁.ab0.1
  exact E₁.eoM.trans (hpoint.trans (by simpa only [hs] using hb.symm))
private theorem n3S (f : Bool → ℝ) {i j : Bool} (hij : i ≠ j) :
    (∑ k : Bool, f k) = f i + f j := by
  cases i <;> cases j <;> simp_all [add_comm]
theorem n3T (g : RiemannianMetric 2 S)
    (hR : R₀ ≠ R₁) (lines : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g ((caps (D.afi e terminal)).coordinates (j, k))
        ((vE.single (afS (caps (D.afi e terminal)).iO)
          (afS (caps (D.afi e terminal)).iO).ind).ac7
            (lines (j, k))) (D.ahk e terminal trim)) +
      g.agT (D.ahk e terminal trim) E₀.cGK E₀.cYS +
      g.agT (D.ahk e terminal trim) E₁.cGK E₁.cYS =
        2 * Real.pi := by
  have hne := E₀.s9p E₁ hR
  rcases E₀.eJO with he | he
  · obtain ⟨he₁, hs⟩ := E₀.s9r E₁ he
    have hi : E₀.ab0.1 ≠ E₁.ab0.1 := by
      intro h
      exact hne (Prod.ext h hs.symm)
    have hf := (caps (D.afi e terminal)).kQD g E₀.ab0.2 lines
    rw [n3S (fun j => g.agT
      ((caps (D.afi e terminal)).akO E₀.ab0.2)
      ((caps (D.afi e terminal)).cyT E₀.ab0.2)
      ((caps (D.afi e terminal)).crC E₀.ab0.2 j)) hi,
      ← add_assoc] at hf
    rw [E₀.n3R he,
      E₀.n2U he,
      E₀.n3U he,
      E₁.n2U he₁,
      E₁.n3U he₁, hs]
    exact hf
  · obtain ⟨he₁, hs⟩ := E₀.s9q E₁ he
    have hi : E₀.ab0.2 ≠ E₁.ab0.2 := by
      intro h
      exact hne (Prod.ext hs.symm h)
    have hf := (caps (D.afi e terminal)).kQC g E₀.ab0.1 lines
    rw [n3S (fun j => g.agT
      ((caps (D.afi e terminal)).akN E₀.ab0.1)
      ((caps (D.afi e terminal)).cyS E₀.ab0.1)
      ((caps (D.afi e terminal)).crB E₀.ab0.1 j)) hi,
      ← add_assoc] at hf
    rw [E₀.n3Q he,
      E₀.n2T he,
      E₀.n3V he,
      E₁.n2T he₁,
      E₁.n3V he₁, hs]
    exact hf
end aNz
section s9s
variable {e : D.ajr} {cut : D.ajr → Bool → ℝ}
  (Q : ∀ side : Bool, D.aGE e
    (if side then D.biG e else D.biH e)
    (chartAt (Qa ℝ (Fin 2))
      (chart (if side then D.biG e else D.biH e))).symm
    (cut e false) (1 - cut e true))
  (L : ∀ side : Bool, D.aNz P region chart caps e
    (if side then D.biG e else D.biH e)
    ((Q side).piece (Q side).asn) false (cut e false))
  (T : ∀ side : Bool, D.aNz P region chart caps e
    (if side then D.biG e else D.biH e)
    ((Q side).piece (Q side).asR) true (cut e true))
  (K : ∀ side : Bool, (Q side).aPD (L side).direction (T side).direction)
  {r δ : ℝ}
theorem s9t (g : RiemannianMetric 2 S)
    (B : ∀ side : Bool, ((Q side).piece (Q side).asn).azF
      ((K side).atz (Q side).asn) δ r r)
    (hr : r ≤ 1) (hoP : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ))
    (kQO : ∀ side : Bool, (Fin (B side).faces.interface.count × Bool) →
      List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g ((caps (D.afi e false)).coordinates (j, k))
        ((vE.single (afS (caps (D.afi e false)).iO)
          (afS (caps (D.afi e false)).iO).ind).ac7
            (hoP (j, k))) (D.ahk e false (cut e false))) +
      (∑ side : Bool, ∑ p : Fin (B side).faces.interface.count × Bool,
        afF g ((B side).faces.adI p)
          ((vE.single ((B side).faces.aa5 p)
            ((B side).faces.aa5 p).ind).ac7 (kQO side p))
          (D.ahk e false (cut e false))) = 2 * Real.pi := by
  have ayv := (L true).n3T (L false) g
    (D.eJU e) hoP
  simp_rw [(K _).s7W (L _) (T _) g _ hr]
  have hsum : (∑ side : Bool, g.agT (D.ahk e false (cut e false))
      (L side).cGK (L side).cYS) =
      g.agT (D.ahk e false (cut e false))
          (L true).cGK (L true).cYS +
        g.agT (D.ahk e false (cut e false))
          (L false).cGK (L false).cYS := by simp
  rw [hsum]
  simpa only [add_assoc] using ayv
theorem s9u (g : RiemannianMetric 2 S)
    (B : ∀ side : Bool, ((Q side).piece (Q side).asR).azF
      ((K side).atz (Q side).asR) δ r r)
    (hr : r ≤ 1) (hoP : Bool × Bool → List (Plane →ᵃ[ℝ] ℝ))
    (kQO : ∀ side : Bool, (Fin (B side).faces.interface.count × Bool) →
      List (Plane →ᵃ[ℝ] ℝ)) :
    (∑ j : Bool, ∑ k : Bool,
      afF g ((caps (D.afi e true)).coordinates (j, k))
        ((vE.single (afS (caps (D.afi e true)).iO)
          (afS (caps (D.afi e true)).iO).ind).ac7
            (hoP (j, k))) (D.ahk e true (cut e true))) +
      (∑ side : Bool, ∑ p : Fin (B side).faces.interface.count × Bool,
        afF g ((B side).faces.adI p)
          ((vE.single ((B side).faces.aa5 p)
            ((B side).faces.aa5 p).ind).ac7 (kQO side p))
          (D.ahk e true (cut e true))) = 2 * Real.pi := by
  have ayv := (T true).n3T (T false) g
    (D.eJU e) hoP
  simp_rw [(K _).s7Y (L _) (T _) g _ hr]
  have hsum : (∑ side : Bool, g.agT (D.ahk e true (cut e true))
      (T side).cGK (T side).cYS) =
      g.agT (D.ahk e true (cut e true))
          (T true).cGK (T true).cYS +
        g.agT (D.ahk e true (cut e true))
          (T false).cGK (T false).cYS := by simp
  rw [hsum]
  simpa only [add_assoc] using ayv
end s9s
end PoincareMT.Topology.Surface.afO
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
namespace PoincareMT.Topology.Surface.aeO.aqm
variable {S : Type*} [Qb S] [T2Space S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
  {r : S → ℝ} {p : S} {P : aeO r p}
  {x : Bool × Bool → S} (B : aqm P x)
theorem taF (i : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (⋃ j, (B.face j).carrier) =ᶠ[𝓝 (((B.face i).boundary 0).map t)] (B.face i).carrier := by
  classical
  have kO : ∀ᶠ z in 𝓝 (((B.face i).boundary 0).map t),
      ∀ j, j ≠ i → z ∉ (B.face j).carrier := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Filter.Eventually.of_forall (fun _ hn => False.elim (hn he))
    · have hn := (B.d4o i j ht).not.mpr he
      filter_upwards [(B.face j).aoL.isOpen_compl.mem_nhds hn] with z hz
      exact fun _ => hz
  filter_upwards [kO] with z hz
  apply propext
  constructor
  · intro hu
    obtain ⟨j, hj⟩ := mem_iUnion.mp hu
    by_cases he : j = i
    · exact he ▸ hj
    · exact False.elim (hz j he hj)
  · exact fun hi => mem_iUnion.mpr ⟨i, hi⟩
theorem taG (i : Bool × Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (((B.face i).boundary 0).map t) ∈ frontier (⋃ j, (B.face j).carrier) := by
  have hcap := (B.face i).aPE 0 ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  refine ⟨subset_closure (mem_iUnion.mpr
    ⟨i, (B.d4o i i ht).mpr rfl⟩), ?_⟩
  intro hint
  apply hcap.2
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [mem_interior_iff_mem_nhds.mp hint,
    B.taF i ht] with z hz he
  exact (propext_iff.mp he).mp hz
theorem n4n (i : Bool × Bool) :
    (((B.face i).boundary 0).map '' Icc (0 : ℝ) 1) ⊆
      frontier (⋃ j, (B.face j).carrier) := by
  have hmap : MapsTo (((B.face i).boundary 0).map) (Ioo (0 : ℝ) 1)
      (frontier (⋃ j, (B.face j).carrier)) :=
    fun _ ht => B.taG i ht
  have hc : Qm (((B.face i).boundary 0).map) (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ((B.face i).boundary 0).smooth.continuousOn
  have h := hmap.closure_of_continuousOn hc
  rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1), isClosed_frontier.closure_eq] at h
  exact h.image_subset
theorem n4A : frontier (⋃ i, (B.face i).carrier) =
    ⋃ i, (((B.face i).boundary 0).map '' Icc (0 : ℝ) 1) := by
  apply subset_antisymm B.jlC
  exact iUnion_subset fun i => B.n4n i
end PoincareMT.Topology.Surface.aeO.aqm
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S] [T2Space S]
  [Qe (Qa ℝ (Fin 2)) S] [Qh (𝓡 2) ∞ S]
theorem fFN {I A B : Type*}
    [Fintype I] [Fintype A] [Fintype B]
    (g : RiemannianMetric 2 S) (M : I → vE)
    (F : I → Qd Plane S)
    (face : ((i : I) × (M i).Triangle) → auq S)
    (hsource : ∀ i, (M i).tobzA.support ⊆ (F i).source)
    (o7 : ∀ a, (face a).carrier =
      F a.1 '' convexHull ℝ (range (acE (M a.1) a.2)))
    (cW : ∀ a b, a ≠ b → (face a).carrier ∩ (face b).carrier ⊆ frontier (face a).carrier)
    (left : A → I) (right : B → I) (hl : Function.Injective left)
    (hr : Function.Injective right) (hne : ∀ a b, left a ≠ right b) {q : S}
    (hq : q ∈ interior ((⋃ a, F (left a) '' (M (left a)).tobzA.support) ∪
      ⋃ b, F (right b) '' (M (right b)).tobzA.support)) :
    (∑ i, afF g (F i) (M i) q) =
      (∑ a, afF g (F (left a)) (M (left a)) q) +
      ∑ b, afF g (F (right b)) (M (right b)) q := by
  classical
  let ι : A ⊕ B → I := Sum.elim left right
  have hinj : Function.Injective ι := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (hl h)
      | inr b => exact False.elim (hne a b h)
    | inr a =>
      cases b with
      | inl b => exact False.elim (hne b a h.symm)
      | inr b => exact congrArg Sum.inr (hr h)
  have hint : q ∈ interior (⋃ s, F (ι s) '' (M (ι s)).tobzA.support) := by
    simpa only [iUnion_sum, ι, Sum.elim_inl, Sum.elim_inr] using hq
  have heq : (∑ s, afF g (F (ι s)) (M (ι s)) q) =
      ∑ i, afF g (F i) (M i) q := by
    apply Fintype.sum_of_injective ι hinj
    · intro i hi
      apply d4n
      exact hoh M F face hsource o7 cW
        ι i (fun s h => hi ⟨s, h.symm⟩) hint
    · intro s
      rfl
  rw [← heq, Fintype.sum_sum_type]
  rfl
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
section tc5
variable {X : Type*} [Qb X]
theorem tc6
    {U A C : Set X} (hU : IsOpen U) (hC : IsClosed C)
    (hcover : closure U = A ∪ C) (cW : C ∩ A ⊆ frontier A)
    {q : X} (hq : q ∈ U) : C =ᶠ[𝓝 q] (interior A)ᶜ := by
  have hsub : U ∩ Aᶜ ⊆ C := by
    intro z hz
    have hc : z ∈ A ∪ C := hcover ▸ subset_closure hz.1
    exact hc.resolve_left hz.2
  filter_upwards [hU.mem_nhds hq] with z hz
  apply propext
  constructor
  · intro hc hi
    exact (cW ⟨hc, interior_subset hi⟩).2 hi
  · intro hi
    have hcl : z ∈ closure Aᶜ := by rw [closure_compl]; exact hi
    exact closure_minimal hsub hC (hU.inter_closure ⟨hz, hcl⟩)
theorem dNF {A B : Set X} {q : X}
    (h : A =ᶠ[𝓝 q] B) : interior A =ᶠ[𝓝 q] interior B := by
  obtain ⟨V, hV, hVo, hqV⟩ := mem_nhds_iff.mp h
  filter_upwards [hVo.mem_nhds hqV] with z hz
  apply propext
  apply Filter.EventuallyEq.mem_interior_iff
  exact Filter.mem_of_superset (hVo.mem_nhds hz) hV
end tc5
variable {S : Type*} [Qb S] [T2Space S]
theorem s8S
    (F : Qd Plane S) (M : vE)
    (hsource : M.tobzA.support ⊆ F.source)
    {U A : Set S} (hU : IsOpen U)
    (hcover : closure U = A ∪ F '' M.tobzA.support)
    (cW : (F '' M.tobzA.support) ∩ A ⊆ frontier A)
    {q : Plane} (hq : q ∈ F.source) (hqU : F q ∈ U) :
    M.tobzA.support =ᶠ[𝓝 q] (interior (F ⁻¹' A))ᶜ := by
  have hclosed : IsClosed (F '' M.tobzA.support) :=
    (M.tobzA.fbC.image_of_continuousOn
      (F.continuousOn.mono hsource)).isClosed
  have hg := (tc6 hU hclosed hcover cW hqU).comp_tendsto
    (F.continuousAt hq)
  filter_upwards [hg, F.open_source.mem_nhds hq] with z hz hzs
  apply propext
  have hmem : F z ∈ F '' M.tobzA.support ↔ z ∈ M.tobzA.support := by
    constructor
    · rintro ⟨w, hw, heq⟩
      exact F.injOn (hsource hw) hzs heq ▸ hw
    · exact mem_image_of_mem F
  have hint : F z ∈ interior A ↔ z ∈ interior (F ⁻¹' A) := by
    rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, ← F.map_nhds_eq hzs]
    rfl
  have he : (F z ∈ F '' M.tobzA.support) ↔ F z ∉ interior A :=
    propext_iff.mp hz
  rw [hmem, hint] at he
  exact he
end PoincareMT.Topology.Surface
end
end
section
open Set
open scoped Topology Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface
theorem teo (M : vE) (l : Plane →ᵃ[ℝ] ℝ) :
    (M.amV (fun t => M.azs t ⊆ {z | 0 ≤ l z})).tobzA.support ⊆
      {z | 0 ≤ l z} := by
  intro z hz
  rw [vE.toPlaneComplex_support] at hz
  obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hz
  exact ((M.bOy _).mp ht).2 hzt
theorem kRp
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    {q : Plane} (hq : q ∈ interior M.tobzA.support) (hql : 0 ≤ l q) :
    q ∈ (M.amV (fun t => M.azs t ⊆ {z | 0 ≤ l z})).tobzA.support := by
  let N := M.amV (fun t => M.azs t ⊆ {z | 0 ≤ l z})
  have hpos : interior M.tobzA.support ∩ l ⁻¹' Ioi (0 : ℝ) ⊆
      N.tobzA.support := by
    rintro z ⟨hz, hzl⟩
    have hzM := interior_subset hz
    rw [vE.toPlaneComplex_support] at hzM ⊢
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.mp hzM
    refine mem_iUnion₂.mpr ⟨t, (M.bOy _).mpr ⟨ht, ?_⟩, hzt⟩
    rcases hmono.d4w M ⟨t, ht⟩ with hnonneg | atw
    · exact hnonneg
    · exact False.elim ((not_lt_of_ge (atw z hzt)) hzl)
  have bH5 : q ∈ closure (l ⁻¹' Ioi (0 : ℝ)) := by
    rw [← (l.isOpenMap l.continuous_of_finiteDimensional hl).preimage_closure_eq_closure_preimage
      l.continuous_of_finiteDimensional, closure_Ioi]
    exact hql
  exact (closure_minimal hpos N.tobzA.fbC.isClosed)
    (isOpen_interior.inter_closure ⟨hq, bH5⟩)
theorem tcZ
    (M : vE) (l : Plane →ᵃ[ℝ] ℝ)
    (hl : Function.Surjective l) (hmono : M.aFJ l)
    {q : Plane} (hq : q ∈ interior M.tobzA.support) :
    (M.amV (fun t => M.azs t ⊆ {z | 0 ≤ l z})).tobzA.support
      =ᶠ[𝓝 q] {z | 0 ≤ l z} := by
  filter_upwards [isOpen_interior.mem_nhds hq] with z hz
  exact propext ⟨fun h => teo M l h,
    fun h => kRp M l hl hmono hz h⟩
end PoincareMT.Topology.Surface
end
end
section
set_option maxHeartbeats 800000
open Set
open scoped Manifold ContDiff Bundle
open Poincare.Topology.Plane.anf
noncomputable section
open Classical
namespace PoincareMT.Topology.Surface.awe
variable {S : Type*} [Qb S] [T2Space S]
  [Qe Plane S] [Qh (𝓡 2) ∞ S]
  (T : awe (M := S))
omit [T2Space S] in
theorem fbm (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) :
    (⋃ a : Fin (T.bands p i).faces.interface.count × Bool,
      T.a7z (.inr (.inl ⟨⟨p, i⟩, a⟩)) ''
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).tobzA.support) =
      (T.bands p i).faces.carrier := by
  apply iUnion_congr
  intro a
  rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).support,
    (T.bands p i).faces.aLP a]
  rfl
theorem s7J
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count) {q : S}
    (hq : q ∈ interior (T.bands p i).faces.carrier) :
    avo g T.refinement.coordinates T.refinement.basis q =
      ∑ a : Fin (T.bands p i).faces.interface.count × Bool,
        afF g ((T.bands p i).faces.adI a)
          (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q := by
  rw [T.cYO]
  symm
  apply Fintype.sum_of_injective
    (fun a : Fin (T.bands p i).faces.interface.count × Bool =>
      (.inr (.inl ⟨⟨p, i⟩, a⟩) : T.Parent))
  · intro a b h
    simpa using h
  · intro a ha
    apply d4n
    apply hoh
      T.refinement.mesh T.a7z T.refinement.face
      (T.refinement.dyk T.dyl) T.refinement.aCZ
      T.refinement.bmb
      (fun b : Fin (T.bands p i).faces.interface.count × Bool => .inr (.inl ⟨⟨p, i⟩, b⟩)) a
      (fun b h => ha ⟨b, h.symm⟩)
    rwa [T.fbm]
  · intro a
    rfl
theorem s7K
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ interior (T.bands p i).faces.carrier) :
    (∑ a : Fin (T.bands p i).faces.interface.count × Bool,
      afF g ((T.bands p i).faces.adI a)
        (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))) q.1) = 2 * Real.pi := by
  have heq (a : Fin (T.bands p i).faces.interface.count × Bool) :
      T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩)) =
        (vE.single ((T.bands p i).faces.aa5 a)
          ((T.bands p i).faces.aa5 a).ind).ac7
            (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).a9W :=
    (T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).bxF
  have aTk (a : Fin (T.bands p i).faces.interface.count × Bool)
      (ha : q.1 ∈ ((T.bands p i).faces.face a).carrier) :
      ∃ (t : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).Triangle)
        (v : (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).Vertex),
        v ∈ t.1 ∧ (T.bands p i).faces.adI a
          ((T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).position v) = q.1 := by
    apply T.fFO q (.inr (.inl ⟨⟨p, i⟩, a⟩))
    change q.1 ∈ (T.bands p i).faces.adI a ''
      (T.refinement.mesh (.inr (.inl ⟨⟨p, i⟩, a⟩))).tobzA.support
    rw [(T.refinement.subdivision (.inr (.inl ⟨⟨p, i⟩, a⟩))).support]
    exact (T.bands p i).faces.aLP a ▸ ha
  have jU := bH0
    (chartAt Plane (T.chart p.1.1 : S)).symm ((T.graphs p).piece i).frame
    (contMDiffOn_chart_symm (I := 𝓡 2) (n := ∞))
    (contMDiffOn_chart (I := 𝓡 2) (n := ∞))
  simp_rw [heq]
  apply (T.bands p i).faces.kQw g jU.1 jU.2 _ hq
  intro a ha
  have hw := aTk a ha
  rw [heq a] at hw
  exact hw
theorem s7L
    (g : RiemannianMetric 2 S) (p : T.decomposition.aoB)
    (i : Fin (T.graphs p).count)
    (q : Euler.ali T.refinement.coordinates T.refinement.basis)
    (hq : q.1 ∈ interior (T.bands p i).faces.carrier) :
    avo g T.refinement.coordinates T.refinement.basis q.1 =
      2 * Real.pi := by
  rw [T.s7J g p i hq]
  exact T.s7K g p i q hq
end PoincareMT.Topology.Surface.awe
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Saddle.af4.Closing
open Poincare.Geometry.Euclidean
private abbrev E3 := Qa Real (Fin 3)
theorem qxY
    {v : E3} (hv : ‖v‖ = 1)
    (A : Fin 2 → (Hemisphere.Plane v) ≃ₘ[Real] (Hemisphere.Plane v))
    (b : Real) (w : Fin 2 → Real) (hw : ∀ i, 0 < w i)
    (arx : A 1 '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A 0 '' ball 0 1 ∨
      Disjoint (A 1 '' closedBall (0 : Hemisphere.Plane v) 1) (A 0 '' closedBall 0 1))
    (jg : A 1 '' closedBall (0 : Hemisphere.Plane v) 1 ⊆ A 0 '' ball 0 1 → 2 * w 1 < w 0)
    (E : Fin 2 → Set E3) (hEdis : Disjoint (E 0) (E 1))
    (aRv : ∀ i, ∀ y ∈ E i, inner Real v y ≤ b)
    (a s : Fin 2 → Real) (ha : ∀ i, a i < b) (hs : ∀ i, s i < 0)
    (N : Fin 2 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (Q : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hQ : ∀ y, inner Real v (Q y) = inner Real v y)
    {η : Real} (hη : 0 < η)
    (hN : ∀ i, EqOn (N i) Q {y | b - η ≤ inner Real v y})
    (himage : ∀ i, N i '' E i =
      agE hv (a i) (s i) (hs i).ne (A i) '' ah3 v ∪
        aYk (A i '' sphere (0 : Hemisphere.Plane v) 1) (a i) b) :
    ∃ B : Fin 2 → Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      (∀ i, B i '' sphere (0 : E3) 1 = E i ∪
        Q.symm '' (agE hv b (w i) (hw i).ne' (A i) '' ah3 v)) ∧
      (B 1 '' closedBall (0 : E3) 1 ⊆ B 0 '' ball (0 : E3) 1 ∨
        Disjoint (B 1 '' closedBall (0 : E3) 1) (B 0 '' closedBall (0 : E3) 1)) := by
  classical
  have c26 (i : Fin 2) : EqOn (N i) Q {y | b ≤ inner Real v y} := by
    intro y hy
    exact hN i (by change b - η ≤ inner Real v y; change b ≤ inner Real v y at hy; linarith)
  have hex (i : Fin 2) := mva hv (A i)
    (ha i).le (hs i) (hw i) (N i) Q hQ (c26 i) (himage i)
  choose B hB using hex
  refine ⟨B, hB, ?_⟩
  rcases arx with hn | hd
  · obtain ⟨I, O, hI, hO, hIO⟩ := zPi hv (A 1) (A 0)
      (ha 1).le (ha 0).le (hs 1) (hs 0) (hw 1) (hw 0) hn (jg hn)
      (N 1) (N 0) Q hQ (c26 1) (c26 0) hEdis.symm (aRv 1) (aRv 0)
      (himage 1) (himage 0)
    have hdim : 1 < Module.rank Real E3 := by rw [← Module.finrank_eq_rank]; norm_num
    have hinner : B 1 '' closedBall (0 : E3) 1 = I '' closedBall (0 : E3) 1 :=
      (B 1).toHomeomorph.eX9 I.toHomeomorph hdim
        ((hB 1).trans hI.symm)
    have o9 : B 0 '' ball (0 : E3) 1 = O '' ball (0 : E3) 1 :=
      (B 0).toHomeomorph.f2G O.toHomeomorph hdim
        ((hB 0).trans hO.symm)
    exact Or.inl (by rw [hinner, o9]; exact hIO)
  · apply Or.inr
    have f36 (i : Fin 2) :
        ∀ y ∈ Q.symm '' (agE hv b (w i) (hw i).ne' (A i) ''
          ah3 v), b ≤ inner Real v y := by
      rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      have hQi (z : E3) : inner Real v (Q.symm z) = inner Real v z := by
        rw [← hQ (Q.symm z), Q.apply_symm_apply]
      rw [hQi, bKP]
      exact le_add_of_nonneg_right (mul_nonneg (hw i).le
        (cUy hx))
    have lW (i : Fin 2) := mvJ hv (A i) (ha i) (hw i)
      hη (N i) Q hQ (hN i) (by rw [himage i]; exact subset_union_right)
    have zPG : Disjoint
        (Q.symm '' (agE hv b (w 1) (hw 1).ne' (A 1) '' ah3 v))
        (Q.symm '' (agE hv b (w 0) (hw 0).ne' (A 0) '' ah3 v)) :=
      (disjoint_image_iff Q.symm.injective).mpr
        (qxO hv b (w 1) (w 0) (hw 1) (hw 0)
          (A 1) (A 0) hd)
    have c3Z : Disjoint (B 1 '' sphere (0 : E3) 1) (B 0 '' sphere (0 : E3) 1) := by
      rw [hB 1, hB 0]
      exact qxU hEdis.symm zPG (aRv 1) (aRv 0)
        (f36 1) (f36 0) (fun _ hy hh => lW 1 ⟨hy, hh⟩)
        (fun _ hy hh => lW 0 ⟨hy, hh⟩)
    exact zPq hv b (w 1) (w 0) (hw 1) (hw 0)
      (A 1) (A 0) (B 1) (B 0) (N 1) (N 0) Q hQ (c26 1) (c26 0)
      (by rw [hB 1]; exact subset_union_right) (by rw [hB 0]; exact subset_union_right)
      (mvC hv (A 1) (hs 1) (hw 1)
        (B 1) (N 1) Q hQ (c26 1) (himage 1) (hB 1))
      (mvC hv (A 0) (hs 0) (hw 0)
        (B 0) (N 0) Q hQ (c26 0) (himage 0) (hB 0)) c3Z hd
end Poincare.Manifold.kG.Saddle.af4.Closing
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.adw
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
private abbrev S2 := sphere (0 : E3) 1
local notation "Iprod" => ModelWithCorners.prod (𝓡 1) 𝓘(Real, Real)
variable {v : E3} {g : S2 → E3} {B : Set Real}
theorem zXu (D : adw v g B)
    (hg : _root_.Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g)
    {a : Real} (ha : 0 < a) (ha1 : a < 1) :
    ∃ ε : Real, 0 < ε ∧ ε < a ∧ ε < 1-a ∧
      ∃ (J : Hemisphere.Plane v ≃ₗᵢ[Real] E2)
        (T : Qd (S1 × Real) S2),
        T.source = univ ×ˢ Ioo (-ε) ε ∧
        Qc Iprod (𝓡 2) ∞ T T.source ∧
        Qc (𝓡 2) Iprod ∞ T.symm T.target ∧
        (∀ q t, t ∈ Ioo (-ε) ε →
          g (T (q, t)) = (D.center+D.scale*(a+t)) • v +
            (D.aBK (J.symm (q : E2)) : E3)) ∧
        ∃ d e : Qd E2 S2,
          closedBall 0 1 ⊆ d.source ∧ closedBall 0 1 ⊆ e.source ∧
          Qc (𝓡 2) (𝓡 2) ∞ d d.source ∧
          Qc (𝓡 2) (𝓡 2) ∞ d.symm d.target ∧
          Qc (𝓡 2) (𝓡 2) ∞ e e.source ∧
          Qc (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
          d '' closedBall 0 1 = (D.chart '' closedBall (0 : E2) 1) ∩
            {p : S2 | a ≤ (inner Real v (g p)-D.center)/D.scale} ∧
          d '' ball 0 1 = (D.chart '' closedBall (0 : E2) 1) ∩
            {p : S2 | a < (inner Real v (g p)-D.center)/D.scale} ∧
          e '' closedBall 0 1 = (d '' ball 0 1)ᶜ ∧
          e '' ball 0 1 = (d '' closedBall 0 1)ᶜ ∧
          range (fun q : S1 => T (q, 0)) = d '' sphere (0 : E2) 1 ∧
          range (fun q : S1 => T (q, 0)) = e '' sphere (0 : E2) 1 ∧
          (∀ q t, t ∈ Ioo (-ε) 0 → T (q, t) ∈ e '' ball 0 1) ∧
          (∀ q t, t ∈ Ioo 0 ε → T (q, t) ∈ d '' ball 0 1) := by
  let ε := min a (1-a)/2
  have hε : 0 < ε := half_pos (lt_min ha (by linarith))
  have hεa : ε < a := by dsimp [ε]; linarith [min_le_left a (1-a)]
  have hε1 : ε < 1-a := by dsimp [ε]; linarith [min_le_right a (1-a)]
  obtain ⟨J, T, hTs, hT, hTi, oA, bt2, hcenter⟩ :=
    D.zXo hg hε hεa hε1
  let H : S2 → Real := fun p => (inner Real v (g p)-D.center)/D.scale
  let K : Set S2 := (D.chart '' closedBall (0 : E2) 1) ∩ {p | a ≤ H p}
  have hH : Qn H :=
    (((innerSL Real v).continuous.comp hg.contMDiff.continuous).sub continuous_const).div_const D.scale
  have hD : IsClosed (D.chart '' closedBall (0 : E2) 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (D.chart.continuousOn.mono D.source)).isClosed
  have hK : IsClosed K := hD.inter (isClosed_le continuous_const hH)
  have hstrict (p : S2) (hpD : p ∈ D.chart '' closedBall (0 : E2) 1)
      (hp : a < H p) : p ∈ interior K := by
    have lbk : p ∈ D.chart '' ball (0 : E2) 1 := by
      obtain ⟨x, hx, rfl⟩ := hpD
      refine ⟨x, mem_ball_zero_iff.mpr ?_, rfl⟩
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.mp hx)
      intro heq
      have hh : H (D.chart x) = 0 := by
        dsimp [H]
        rw [D.bGJ x hx,
          D.dWK x (mem_sphere_zero_iff_norm.mpr heq), sub_self, zero_div]
      rw [hh] at hp
      linarith
    have hopen : IsOpen ((D.chart '' ball (0 : E2) 1) ∩ {p | a < H p}) :=
      (D.chart.isOpen_image_of_subset_source isOpen_ball
        (ball_subset_closedBall.trans D.source)).inter (isOpen_lt continuous_const hH)
    have hsub : (D.chart '' ball (0 : E2) 1) ∩ {p | a < H p} ⊆ K :=
      fun q hq => ⟨image_mono ball_subset_closedBall hq.1, le_of_lt (show a < H q from hq.2)⟩
    exact interior_maximal hsub hopen ⟨lbk, hp⟩
  have kZ : K ≠ univ := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr
      (show (0 : Real) ≤ 1 by norm_num)
    intro heq
    have hh : a ≤ H (D.chart x) := (heq.symm ▸ mem_univ (D.chart x)).2
    dsimp [H] at hh
    rw [D.bGJ x (sphere_subset_closedBall hx), D.dWK x hx,
      sub_self, zero_div] at hh
    linarith
  have cW : frontier K ⊆ range (fun q : S1 => T (q, 0)) := by
    intro p hp
    have hpK := hK.frontier_subset hp
    rw [hcenter]
    refine ⟨hpK.1, le_antisymm ?_ hpK.2⟩
    by_contra hh
    exact hp.2 (hstrict p hpK.1 (lt_of_not_ge hh))
  have hHt (q : S1) (t : Real) (ht : t ∈ Ioo (-ε) ε) : H (T (q,t)) = a+t := by
    dsimp [H]
    rw [oA q t ht]
    have hh : inner Real v ((D.center+D.scale*(a+t)) • v +
        (D.aBK (J.symm (q : E2)) : E3)) = D.center+D.scale*(a+t) := by
      simpa only [Poincare.Geometry.Euclidean.glm] using
        Poincare.Geometry.Euclidean.cF8 D.avY
          (D.center+D.scale*(a+t), D.aBK (J.symm (q : E2)))
    rw [hh, add_sub_cancel_left, mul_div_cancel_left₀ (a+t) D.aIq]
  have hne : (interior K \ range (fun q : S1 => T (q,0))).Nonempty := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (E := E2)).mpr
      (show (0 : Real) ≤ 1 by norm_num)
    let q : S1 := ⟨x,hx⟩
    have ht : ε/2 ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
    refine ⟨T (q,ε/2), hstrict _ (image_mono ball_subset_closedBall (bt2 q _ ht)) ?_, ?_⟩
    · rw [hHt q _ ht]
      linarith
    · rw [hcenter]
      intro hh
      have heq : H (T (q,ε/2)) = a := hh.2
      rw [hHt q _ ht] at heq
      linarith
  obtain ⟨hC, hCi, hCd⟩ := qtr hε T hT hTi hTs
  obtain ⟨d, hds, hd, hdi, hdc, hdb⟩ :=
    iHI hC hCi hCd hK kZ cW hne
  have hdo : d '' ball 0 1 = (D.chart '' closedBall (0 : E2) 1) ∩ {p | a < H p} := by
    rw [d.cbD hds hdc]
    apply Subset.antisymm
    · intro p hp
      have hpK := interior_subset hp
      refine ⟨hpK.1, ?_⟩
      change a < H p
      apply lt_of_le_of_ne hpK.2
      intro heq
      have bMe : p ∈ frontier K := by
        rw [← d.bF5 hds hdc, hdb, hcenter]
        exact ⟨hpK.1, heq.symm⟩
      exact bMe.2 hp
    · exact fun p hp => hstrict p hp.1 hp.2
  let Q : Qr (𝓡 2) (𝓡 2) E2 S2 ∞ :=
    { d with contMDiffOn_toFun := hd, contMDiffOn_invFun := hdi }
  obtain ⟨R, E, hR, hEs, hE, hEi, hEc⟩ := j64
    zero_lt_one d (d.injOn.mono hds)
      (fun x hx => Q.isLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (hds hx))
  obtain ⟨e, hes, he, hei, hec, _, _⟩ :=
    bBe.gOs hR E hEs hE hEi
  have cHu : e '' closedBall 0 1 = (d '' ball 0 1)ᶜ := hec.trans hEc
  have e9A : e '' ball 0 1 = (d '' closedBall 0 1)ᶜ := by
    rw [e.cbD hes cHu, interior_compl,
      bBe.cnm zero_lt_one d hds]
  have zXv : e '' sphere (0 : E2) 1 = range (fun q : S1 => T (q,0)) := by
    rw [e.bF5 hes cHu, frontier_compl,
      bBe.dcV zero_lt_one d hds hd hdi, hdb]
  refine ⟨ε, hε, hεa, hε1, J, T, hTs, hT, hTi, oA,
    d, e, hds, hes, hd, hdi, he, hei, hdc, hdo, cHu, e9A,
    hdb.symm, zXv.symm, ?_, ?_⟩
  · intro q t ht
    rw [e9A, hdc]
    intro hp
    have hh : a ≤ H (T (q,t)) := hp.2
    rw [hHt q t ⟨ht.1, ht.2.trans hε⟩] at hh
    linarith [ht.2]
  · intro q t ht
    rw [hdo]
    have ht' : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1], ht.2⟩
    refine ⟨image_mono ball_subset_closedBall (bt2 q t ht'), ?_⟩
    change a < H (T (q,t))
    rw [hHt q t ht']
    linarith [ht.1]
end Poincare.Manifold.kG.adw
end
end
section
noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology
namespace Poincare.Manifold.kG
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S2 := sphere (0 : E3) 1
namespace ama
variable {f : S2 → E3} (M : ama f)
theorem mxc
    {g : S2 → E3} (hg : g ∈ M.tree.leaves)
    (P : amr (M.v : E3) (fun p => M.D (f p)) g)
    (hP : P.aIS ((fun p => inner Real (M.v : E3) (M.D (f p))) ''
      {p | mfderiv (𝓡 2) 𝓘(Real, Real)
        (fun q => inner Real (M.v : E3) (M.D (f q))) p = 0}))
    {B : Set Real} (L : List (adw (M.v : E3) g B))
    (hpair : L.Pairwise (fun D E => Disjoint
      (D.chart '' closedBall 0 1) (E.chart '' closedBall 0 1)))
    (lP : P.core = (⋃ D ∈ L, D.chart '' ball 0 1)ᶜ)
    {p : S2} (hp : p ∈ P.core)
    (hc : mfderiv (𝓡 2) 𝓘(Real, Real)
      (fun q => inner Real (M.v : E3) (g q)) p = 0)
    (a b : Real) (csP : inner Real (M.v : E3) (g p) ∈ Icc a b) :
    ∃ h : S2 → Real,
      Qp (𝓡 2) 𝓘(Real, Real) ∞ h ∧
      (∀ q ∈ P.core, h =ᶠ[𝓝 q] (fun r => inner Real (M.v : E3) (g r))) ∧
      {q | h q ∈ Icc a b ∧ mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0} = {p} ∧
      (∀ D ∈ L, ∀ q ∈ D.chart '' ball 0 1,
        (inner Real (M.v : E3) (g q) - D.center) / D.scale < 1 / 4 →
          h =ᶠ[𝓝 q] (fun r => inner Real (M.v : E3) (g r))) ∧
      ∃ (e : Qd E2 S2) (σ : Fin 2 → Real),
        (∀ i, σ i = -1 ∨ σ i = 1) ∧ 0 ∈ e.source ∧ e 0 = p ∧
        Qc (𝓡 2) (𝓡 2) ∞ e e.source ∧
        Qc (𝓡 2) (𝓡 2) ∞ e.symm e.target ∧
        e.target ⊆ interior P.core ∧
        (∀ x ∈ e.source, inner Real (M.v : E3) (g (e x)) =
          inner Real (M.v : E3) (g p) + ∑ i : Fin 2, σ i * x i ^ 2) ∧
        ∀ x ∈ e.source, h (e x) = h p + ∑ i : Fin 2, σ i * x i ^ 2 := by
  obtain ⟨h, hh, adD, aqb, nW⟩ :=
    adw.qz5
      L hpair (M.tree.bhS hg) lP a b
  have af9 := M.f39 hg P
  have aFj :
      {q | h q ∈ Icc a b ∧ mfderiv (𝓡 2) 𝓘(Real, Real) h q = 0} = {p} := by
    ext q
    constructor
    · rintro ⟨bGH, hqc⟩
      exact af9 ((aqb q bGH).mp hqc) ⟨hp, hc⟩
    · intro hqp
      have hqp' : q = p := hqp
      subst q
      refine ⟨?_, (adD p hp).mfderiv_eq.trans hc⟩
      rwa [(adD p hp).eq_of_nhds]
  obtain ⟨e, σ, hσ, he0, hep, he, hei, het, zF⟩ :=
    M.j8K P hP hp hc
  refine ⟨h, hh, adD, aFj, nW, e, σ, hσ, he0, hep, he, hei, het, zF, ?_⟩
  intro x hx
  rw [(adD (e x) (interior_subset (het (e.map_source hx)))).eq_of_nhds,
    (adD p hp).eq_of_nhds]
  exact zF x hx
end ama
end Poincare.Manifold.kG
end
end
section
noncomputable section
open Set Metric Function
open scoped Manifold ContDiff
namespace Poincare.Manifold.kG.Reverse
private abbrev E2 := Qa Real (Fin 2)
private abbrev E3 := Qa Real (Fin 3)
private abbrev S1 := sphere (0 : E2) 1
open Poincare.Geometry.Euclidean
theorem qzE
    {v : E3} (hv : ‖v‖ = 1) (b s : Real) (hs : s ≠ 0)
    (A : Diffeomorph 𝓘(Real, Hemisphere.Plane v) 𝓘(Real, Hemisphere.Plane v)
      (Hemisphere.Plane v) (Hemisphere.Plane v) ∞)
    (γ : S1 → Hemisphere.Plane v)
    (fq : A '' sphere (0 : Hemisphere.Plane v) 1 = range γ)
    (g : E2 → E3) (hgi : Injective g)
    (lP : g '' closedBall (0 : E2) 1 =
      agE hv b s hs A '' ah3 v)
    {η r : Real} (hr : 1 < r) (hr' : r ≤ 5 / 4) (hrη : r - 1 < η)
    (ad6 : ∀ q : S1, ∀ ρ : Real, |ρ - 1| < η →
      g (ρ • (q : E2)) = (b + s * brB ρ) • v + (γ q : E3)) :
    ∃ (d : Real) (hd : d ≠ 0) (L : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞),
      d = s * brB r ∧ s * d < 0 ∧ |d| < |s| ∧
      L '' sphere (0 : E3) 1 =
        (agE hv b d hd A '' ah3 v) ∪
          (g '' closedBall (0 : E2) 1) ∧
      g '' closedBall (0 : E2) r ⊆ L '' sphere (0 : E3) 1 ∧
      (∀ y ∈ (L '' sphere (0 : E3) 1) \ (g '' closedBall (0 : E2) r),
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' ball 0 1) ∧
      (∀ y ∈ L '' closedBall (0 : E3) 1,
        (Hemisphere.Plane v).orthogonalProjectionOnto y ∈ A '' closedBall 0 1 ∧
        |inner Real v y - b| ≤ 2 * |s|) ∧
      (L '' sphere (0 : E3) 1) \ (g '' ball (0 : E2) 1) =
        agE hv b d hd A '' ah3 v := by
  let d := s * brB r
  have lB := iJv hr
  have hd : d ≠ 0 := mul_ne_zero hs lB.ne
  have atY : s * d < 0 := by
    change s * (s * brB r) < 0
    rw [← mul_assoc]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hs) lB
  have cID : |d| < |s| := by
    have hb := (qzh hr.le hr').1
    have cxY : |brB r| ≤ 1 / 4 := by
      rw [abs_of_neg lB]
      linarith
    dsimp [d]
    rw [abs_mul]
    nlinarith [abs_pos.mpr hs, abs_nonneg s]
  obtain ⟨L, hL⟩ := zUv hv b s d hs hd atY A
  rw [← lP] at hL
  refine ⟨d, hd, L, rfl, atY, cID, hL, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    exact zUw hv b s d hs hd A γ fq g
      hr hrη rfl ad6
  · rintro y ⟨hy, hn⟩
    rw [hL] at hy
    rcases hy with hy | hy
    · obtain ⟨q, hq, heq⟩ := (dWF hv b d hd A hy).2.1
      refine ⟨q, mem_ball_zero_iff.mpr ?_, heq⟩
      have hle := mem_closedBall_zero_iff.mp hq
      apply lt_of_le_of_ne hle
      intro hnq
      apply hn
      exact zUx hv b s d hs hd A γ fq g
        hr hrη rfl ad6 hy ⟨q, mem_sphere_zero_iff_norm.mpr hnq, heq⟩
    · exact False.elim (hn (image_mono (closedBall_subset_closedBall hr.le) hy))
  · apply zUy hv b (2 * |s|) (by positivity) A L
    intro y hy
    rw [hL] at hy
    rcases hy with hy | hy
    · have hb := (dWF hv b d hd A hy).2
      exact ⟨hb.1, hb.2.trans (by linarith [cID])⟩
    · exact (dWF hv b s hs A (lP ▸ hy)).2
  · rw [hL]
    exact zUz hv b s d hs hd atY A γ fq g hgi
      lP (by linarith) ad6
end Poincare.Manifold.kG.Reverse
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
theorem aby8
    {X ι : Type*} [Qb X]
    {e : ι → Qd X V3} {L F anW : Set X} {j : V2 → X}
    (P : uY e L j)
    (hnew : anW = (F \ P.acw) ∪ P.agy)
    {n : ℕ} (S : Fin n → Set X) (hcover : (⋃ i, S i) = anW)
    (aqt : ∀ i, ∀ y ∈ S i, connectedComponentIn anW y = S i)
    (hdisjoint : Pairwise fun i j => Disjoint (S i) (S j)) :
    ∃ labels : Bool → Fin n,
      (∀ b, P.adB b ⊆ S (labels b)) ∧
      (∀ b i, P.adB b ⊆ S i ↔ labels b = i) ∧
      (labels false ≠ labels true →
        ∀ b, Disjoint (S (labels b)) (P.adB (!b))) := by
  have rfV (b : Bool) : P.adB b ⊆ anW := by
    intro y hy
    apply hnew.symm.subset
    apply Or.inr
    rw [P.aZb]
    cases b with
    | false => exact Or.inl hy
    | true => exact Or.inr hy
  have agN (b : Bool) : ∃ i, P.adB b ⊆ S i := by
    obtain ⟨y, hy⟩ := (P.bYy b).nonempty
    obtain ⟨i, hiy⟩ := mem_iUnion.mp (hcover.symm.subset (rfV b hy))
    exact ⟨i, ((P.bYy b).isPreconnected.subset_connectedComponentIn
      hy (rfV b)).trans (aqt i y hiy).subset⟩
  choose labels ae0 using agN
  refine ⟨labels, ae0, ?_, ?_⟩
  · intro b i
    constructor
    · intro hi
      by_contra hne
      obtain ⟨y, hy⟩ := (P.bYy b).nonempty
      exact disjoint_left.mp (hdisjoint hne) (ae0 b hy) (hi hy)
    · intro hi
      exact hi ▸ ae0 b
  · intro hne b
    have hne' : labels b ≠ labels (!b) := by
      cases b with
      | false => exact hne
      | true => exact Ne.symm hne
    exact (hdisjoint hne').mono_right (ae0 (!b))
end PoincareMT.aY.uY
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry
namespace PoincareMT.aY.uY
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Q" => sphere (0 : V2) 1
local notation "J" => Icc (-(1 / 2 : ℝ)) (1 / 2)
theorem abAn
    {E aJl X ι : Type*} [Qg E] [Qj ℝ E]
    [FiniteDimensional ℝ E] [Qg aJl] [Qj ℝ aJl]
    [FiniteDimensional ℝ aJl] [Qb X]
    {e : ι → Qd X V3} {L F : Set X} {j : V2 → X}
    (P : uY e L j) (phi : X → E)
    (aDI : ∀ i, k7 (phi ∘ (e i).symm) (e i).target)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hFK : phi '' F ⊆ K.space) (hBK : phi '' P.wR ⊆ K.space)
    {n : ℕ} (Old : Fin n → SimplicialComplex ℝ aJl) (g : aJl → X)
    (aFd : ∀ i, (Old i).faces.Finite)
    (hg : ∀ i, e5 e g (Old i).space)
    (hF : (⋃ i, g '' (Old i).space) = F) :
    ∃ (R A Block Annulus : SimplicialComplex ℝ E)
      (af4 Rims : Bool → SimplicialComplex ℝ E),
      R.faces.Finite ∧ R.aqi K ∧
      A ≤ R ∧ A.space = phi '' F ∧
      Block ≤ R ∧ Block.space = phi '' P.wR ∧
      Annulus ≤ R ∧ Annulus.space = phi '' (P.map '' (Q ×ˢ J)) ∧
      (∀ b, af4 b ≤ R ∧ (af4 b).space = phi '' P.adB b) ∧
      ∀ b, Rims b ≤ R ∧ (Rims b).space = phi '' P.aw0 b := by
  classical
  have dZR (i : Fin n) : ∃ T : SimplicialComplex ℝ E,
      T.faces.Finite ∧ T.space = phi '' (g '' (Old i).space) := by
    obtain ⟨T, hT, hTs⟩ :=
      ((hg i).aQN (Old i) (aFd i) aDI).a9z
    refine ⟨T, hT, ?_⟩
    rw [hTs, image_image]
    rfl
  choose abAo dZR abAp using dZR
  obtain ⟨rga, afzY, abAq, _⟩ :=
    SimplicialComplex.bcW abAo dZR
  have rgc : rga.space = phi '' F := by
    rw [abAq, ← hF, image_iUnion]
    exact congrArg (fun A : Fin n → Set E => ⋃ i, A i) (funext abAp)
  obtain ⟨Block, Annulus, af4, Rims, rf9, kmM, aq5, gWG, bnx, dJH⟩ :=
    P.abAe phi aDI
  have abAr : Annulus.space ⊆ phi '' P.wR := by
    rw [gWG]
    exact image_mono (image_mono (prod_mono sphere_subset_closedBall subset_rfl))
  have m2y (b : Bool) : (af4 b).space ⊆ phi '' P.wR := by
    rw [(bnx b).2]
    apply image_mono
    rintro y ⟨z, hz, rfl⟩
    refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
    have ht : z.2 = if b then (1 / 2 : ℝ) else -(1 / 2) := hz.2
    rw [ht]
    cases b <;> norm_num
  have rgd (b : Bool) : (Rims b).space ⊆ phi '' P.wR := by
    rw [(dJH b).2]
    exact (image_mono (P.cwi b)).trans
      ((bnx b).2 ▸ m2y b)
  let pieces : Fin 7 → SimplicialComplex ℝ E :=
    ![rga, Block, Annulus, af4 false, af4 true, Rims false, Rims true]
  have aiE (i : Fin 7) : (pieces i).faces.Finite := by
    fin_cases i <;> dsimp [pieces] <;>
      first | assumption | exact (bnx _).1 | exact (dJH _).1
  have abAs (i : Fin 7) : (pieces i).space ⊆ K.space := by
    fin_cases i
    · exact rgc.subset.trans hFK
    · exact kmM.subset.trans hBK
    · exact abAr.trans hBK
    · exact (m2y false).trans hBK
    · exact (m2y true).trans hBK
    · exact (rgd false).trans hBK
    · exact (rgd true).trans hBK
  obtain ⟨R, marks, hR, hRK, hmarks⟩ :=
    K.f6B hK pieces aiE abAs
  refine ⟨R, marks 0, marks 1, marks 2,
    (fun b => if b then marks 4 else marks 3),
    (fun b => if b then marks 6 else marks 5), hR, hRK,
    (hmarks 0).1, (hmarks 0).2.trans rgc,
    (hmarks 1).1, (hmarks 1).2.trans kmM,
    (hmarks 2).1, (hmarks 2).2.trans gWG, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨(hmarks 3).1, (hmarks 3).2.trans (bnx false).2⟩
    · exact ⟨(hmarks 4).1, (hmarks 4).2.trans (bnx true).2⟩
  · intro b
    cases b
    · exact ⟨(hmarks 5).1, (hmarks 5).2.trans (dJH false).2⟩
    · exact ⟨(hmarks 6).1, (hmarks 6).2.trans (dJH true).2⟩
end PoincareMT.aY.uY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace Geometry.SimplicialComplex
theorem mWJ
    {V X Y : Type*} [Qg V] [Qj ℝ V]
    [Qb X] [T2Space X] [Qb Y]
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite)
    {j : V → X} (hji : IsEmbedding (fun x : K.space ↦ j x))
    {p : X → Y} (branch : Qd X Y)
    (ajQ : (branch : X → Y) = p)
    {a : Finset V} (ha : a ∈ K.faces)
    (hmax : ∀ b ∈ K.faces, a ⊆ b → b = a)
    {v : V} (hv : v ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V)))
    (kkd : j v ∈ branch.source) :
    ∃ W : Set Y, IsOpen W ∧ p (j v) ∈ W ∧ W ⊆ branch.target ∧
      ∀ z ∈ W, ∀ q ∈ K.space, j q ∈ branch.source → p (j q) = z →
        q ∈ intrinsicInterior ℝ (convexHull ℝ (a : Set V)) := by
  classical
  let bad : Set V := ⋃ b ∈ K.faces \ {a}, convexHull ℝ (b : Set V)
  have hbad : IsCompact bad :=
    (hK.sdiff : (K.faces \ {a}).Finite).isCompact_biUnion
      fun b _ ↦ b.finite_toSet.isCompact_convexHull ℝ
  have q7r : bad ⊆ K.space := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
    exact K.convexHull_subset_space hb.1 hxb
  have hjc : Qm j K.space := continuousOn_iff_continuous_domRestrict.mpr hji.continuous
  have hclosed : IsClosed (j '' bad) :=
    (hbad.image_of_continuousOn (hjc.mono q7r)).isClosed
  have hvK : v ∈ K.space := K.convexHull_subset_space ha (intrinsicInterior_subset hv)
  have cUE : v ∉ bad := by
    intro abfq
    obtain ⟨b, hb, hvb⟩ := mem_iUnion₂.mp abfq
    have hba := hmax b hb.1 (K.aIr ha hb.1 hv hvb)
    exact hb.2 (mem_singleton_iff.mpr hba)
  let W := branch.target ∩ branch.symm ⁻¹' (j '' bad)ᶜ
  have hW : IsOpen W := branch.isOpen_inter_preimage_symm hclosed.isOpen_compl
  have yQ {q : X} (hq : q ∈ branch.source) : branch.symm (p q) = q := by
    rw [← congrFun ajQ q]
    exact branch.left_inv hq
  refine ⟨W, hW, ?_, inter_subset_left, ?_⟩
  · refine ⟨congrFun ajQ (j v) ▸ branch.map_source kkd, ?_⟩
    change branch.symm (p (j v)) ∉ j '' bad
    rw [yQ kkd]
    rintro ⟨q, hq, hqv⟩
    have heq : q = v := congrArg Subtype.val
      (hji.injective (a₁ := ⟨q, q7r hq⟩) (a₂ := ⟨v, hvK⟩) hqv)
    exact cUE (heq ▸ hq)
  · intro z hz q hq hqb hqz
    have bEZ : q ∉ bad := by
      intro lVz
      apply hz.2
      have bZr : branch.symm z = j q := by
        rw [← hqz]
        exact yQ hqb
      exact ⟨q, lVz, bZr.symm⟩
    obtain ⟨b, hb, hqb⟩ := K.aYl hK hq
    by_cases hba : b = a
    · exact hba ▸ hqb
    · exact False.elim (bEZ (mem_iUnion₂.mpr
        ⟨b, ⟨hb, hba⟩, intrinsicInterior_subset hqb⟩))
end Geometry.SimplicialComplex
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli
local notation "V3" => (Fin 3 → ℝ)
theorem anD.iTb
    {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {S : Set E}
    {e : ι → OpenPartialHomeomorph X V3} {f : E → X} {R : Set X}
    {old : asJ f S} {i : old.Index}
    (D : anD (e := e) (R := R) old i)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : E} (C : arZ e f S R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source) :
    let branch (j : Bool) := if j then C.right else C.left
    let sheet (j : Bool) := L.space ∩
      {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
    ∃ (P : Bool → SimplicialComplex ℝ E) (u : ∀ j, sheet j ≃ₜ (P j).space),
      (∀ j, (P j).faces.Finite) ∧
      (∀ j, (P j).space = (S ∩ (D.graph ∘ f) ⁻¹' L.space) ∩ branch j) ∧
      (∀ j, (u j).f8 ∧ (u j).symm.f8) ∧
      (∀ j (z : sheet j), f (u j z) = (D.inverse z : X) ∧ D.graph (f (u j z)) = z) ∧
      (∀ j (a : (P j).space), ((u j).symm a : D.sample → ℝ × V3) = D.graph (f a)) ∧
      (P false).space ∪ (P true).space = S ∩ (D.graph ∘ f) ⁻¹' L.space := by
  classical
  dsimp only
  let branch (j : Bool) := if j then C.right else C.left
  let sheet (j : Bool) := L.space ∩
    {z | (D.inverse z : X) ∈ R ∧ C.chart (D.inverse z) (if j then 1 else 0) = 0}
  obtain ⟨T, hT, hTs⟩ := q50 D.dY8 L hL
  have bdQ : T.space = S ∩ (D.graph ∘ f) ⁻¹' L.space := by
    rw [hTs, D.ayU]
    apply Subset.antisymm
    · intro a ha
      exact ⟨ha.1.1, ha.2⟩
    intro a ha
    have oq := D.aTX ((D.graph ∘ f) a) (hLK ha.2)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.bgq _ (D.inverse _).property _ oq
    exact ⟨⟨ha.1, show f a ∈ D.core from hfx ▸ (D.inverse _).property⟩, ha.2⟩
  have hTD : T.space ⊆ S := bdQ.subset.trans inter_subset_left
  have hTC : MapsTo f T.space C.chart.source := by
    intro a ha
    have haL := (bdQ.subset ha).2
    have oq := D.aTX ((D.graph ∘ f) a) (hLK haL)
    have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
      D.bgq _ (D.inverse _).property _ oq
    exact hfx ▸ hLC haL
  have iTc := C.mUj T hTD hTC
  let P (j : Bool) := T.ayT (branch j)
  have hP (j : Bool) : (P j).faces.Finite := T.bUR _ hT
  have hPs (j : Bool) : (P j).space = T.space ∩ branch j := by
    cases j
    · exact iTc.1
    · exact iTc.2
  have bam (j : Bool) : (P j).space ⊆ D.source.space :=
    ((hPs j).subset.trans inter_subset_left).trans (hTs.subset.trans inter_subset_left)
  have bpB (j : Bool) : fF (D.graph ∘ f) (P j).space :=
    D.dY8.restrict (P j) (hP j) (bam j)
  have mUp (j : Bool) : InjOn f (branch j) := by
    cases j
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.brY.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
    · intro a ha b hb hab
      exact congrArg Subtype.val (C.brZ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  have h4M (j : Bool) : InjOn (D.graph ∘ f) (P j).space := by
    intro a ha b hb hab
    exact mUp j ((hPs j).subset ha).2 ((hPs j).subset hb).2
      (D.bgq (f a) (D.ayU.subset (bam j ha)).2 (f b) hab)
  have iTd (j : Bool) (z : X) (hz : z ∈ C.chart.source) :
      z ∈ f '' branch j ↔ z ∈ R ∧ C.chart z (if j then 1 else 0) = 0 := by
    cases j
    · exact (C.blR z hz).trans and_comm
    · exact (C.blS z hz).trans and_comm
  have eYu (j : Bool) : branch j ⊆ S := by
    cases j
    · exact C.b7Z
    · exact C.b70
  have aZv (j : Bool) : (D.graph ∘ f) '' (P j).space = sheet j := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      have haT := ((hPs j).subset ha).1
      have haL := (bdQ.subset haT).2
      have hfx : (D.inverse ((D.graph ∘ f) a) : X) = f a :=
        D.bgq _ (D.inverse _).property _ (D.aTX _ (hLK haL))
      refine ⟨haL, (iTd j _ (hLC haL)).mp ?_⟩
      exact ⟨a, ((hPs j).subset ha).2, hfx.symm⟩
    · rintro ⟨hzL, hz⟩
      obtain ⟨a, ha, haf⟩ := (iTd j _ (hLC hzL)).mpr hz
      have r7 : D.graph (f a) = z := (congrArg D.graph haf).trans (D.aTX z (hLK hzL))
      exact ⟨a, (hPs j).symm.subset ⟨bdQ.symm.subset
        ⟨eYu j ha, show D.graph (f a) ∈ L.space from r7.symm ▸ hzL⟩, ha⟩, r7⟩
  have hex (j : Bool) : ∃ q : (P j).space ≃ₜ sheet j,
      q.f8 ∧ ∀ a : (P j).space, (q a : D.sample → ℝ × V3) = D.graph (f a) := by
    obtain ⟨q, hq, abR⟩ := (bpB j).akI (h4M j)
    exact ⟨q.trans (Homeomorph.setCongr (aZv j)),
      hq.setCongr rfl (aZv j), abR⟩
  choose q hq abR using hex
  let u (j : Bool) := (q j).symm
  refine ⟨P, u, hP, fun j => (hPs j).trans (congrArg (fun s => s ∩ branch j) bdQ),
    fun j => ⟨(hq j).symm, hq j⟩, ?_, abR, ?_⟩
  · intro j z
    have r7 : D.graph (f (u j z)) = z := by
      rw [← abR j, Homeomorph.apply_symm_apply]
    refine ⟨?_, r7⟩
    exact (D.bgq (D.inverse z) (D.inverse z).property (f (u j z))
      ((D.aTX z (hLK z.property.1)).trans r7.symm)).symm
  · rw [hPs false, hPs true, ← inter_union_distrib_left]
    apply Subset.antisymm
    · exact fun a ha => bdQ.subset ha.1
    · intro a ha
      have haT := bdQ.symm.subset ha
      exact ⟨haT, C.aS1.subset ⟨hTD haT, hTC haT⟩⟩
end PoincareMT.aY.dO.Annuli
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology Filter
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qg E] [Qj ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq E]
omit [DecidableEq E] in
theorem mST
    (K : SimplicialComplex ℝ E) {n : ℕ} (P : Polygon E (n + 3))
    (hKP : K.space ⊆ P.boundary ℝ) {s : Finset E} (hs : s ∈ K.faces) : s.card ≤ 2 := by
  classical
  have hcover : convexHull ℝ (s : Set E) ⊆
      ⋃ j : Fin (n + 3), (affineSpan ℝ (P.aq4 j : Set E) : Set E) := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hKP (K.convexHull_subset_space hs hx))
    rw [P.brM] at hj
    exact mem_iUnion.mpr ⟨j, convexHull_subset_affineSpan _ hj⟩
  have hne : (convexHull ℝ (s : Set E)).Nonempty :=
    (K.nonempty_of_mem_faces hs).to_set.mono (subset_convexHull ℝ _)
  obtain ⟨j, hj⟩ := (convex_convexHull ℝ (s : Set E)).f6F
    hne (fun j : Fin (n + 3) ↦ affineSpan ℝ (P.aq4 j : Set E)) hcover
  exact ((K.indep hs).card_le_card_of_subset_affineSpan
    ((subset_convexHull ℝ _).trans hj)).trans
      ((Finset.card_insert_le _ _).trans (by simp))
theorem mTB
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space) :
    ∀ v, (K.lJ.pZ.neighborSet v).ncard = 2 := by
  intro v
  obtain ⟨u, w, hu, hw, huw, _, hlocal⟩ := P.fwl hP hPi
    (hPK.symm.subset (K.vertices_subset_space v.property))
  exact K.f7q hK
    (fun s hs ↦ K.mST P hPK.symm.subset hs)
    v.property hu hw huw.subset (by simpa only [hPK] using hlocal)
theorem iMH
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hconn : IsConnected K.space)
    {n : ℕ} (P : Polygon E (n + 3)) (hP : P.vH)
    (hPi : Function.Injective P) (hPK : P.boundary ℝ = K.space) :
    ∃ (m : ℕ) (Q : Polygon E (m + 3)), Function.Injective Q ∧
      Q.vH ∧ range Q = K.vertices ∧ Q.boundary ℝ = K.space ∧
      (∀ s : Finset E, s ∈ K.faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)}) ∧
      ∀ s : Finset E, (s ∈ K.faces ∧ s.card = 2) ↔
        ∃ j : Fin (m + 3), s = {Q j, Q (finRotate (m + 3) j)} := by
  classical
  have : Finite K.vertices := (K.asy hK).to_subtype
  let G := K.lJ.pZ
  obtain ⟨m, e, he⟩ := G.mX1
    (K.bns hK hconn)
    (K.mTB hK P hP hPi hPK)
  let Q : Polygon E (m + 3) := ⟨fun j ↦ (e j : E)⟩
  have hQi : Function.Injective Q := fun j k hjk ↦ e.injective (Subtype.ext hjk)
  have n8 (j : Fin (m + 3)) : {Q j, Q (finRotate (m + 3) j)} ∈ K.faces := by
    have h := ((he (e j) (e (j + 1))).mpr ⟨j, Or.inl ⟨rfl, rfl⟩⟩).2
    change ({e j, e (j + 1)} : Finset K.vertices).map (Function.Embedding.subtype _) ∈ K.faces at h
    simpa only [Q, finRotate_apply, Finset.map_insert, Finset.map_singleton,
      Function.Embedding.coe_subtype] using h
  have hdim (s : Finset E) (hs : s ∈ K.faces) : s.card ≤ 2 :=
    K.mST P hPK.symm.subset hs
  have q7 (s : Finset E) : s ∈ K.faces ↔ s.Nonempty ∧
      ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)} := by
    constructor
    · intro hs
      refine ⟨K.nonempty_of_mem_faces hs, ?_⟩
      have hpos := Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)
      have hle := hdim s hs
      by_cases hs1 : s.card = 1
      · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs1
        have hx : x ∈ K.vertices := hs
        obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
        refine ⟨j, Finset.singleton_subset_iff.mpr ?_⟩
        have hval : Q j = x := congrArg Subtype.val hj
        rw [← hval]
        exact Finset.mem_insert_self _ _
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
        have hx : x ∈ K.vertices := K.down_closed hs
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)
        have hy : y ∈ K.vertices := K.down_closed hs
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          (Finset.singleton_nonempty _)
        have hadj : G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
          refine ⟨fun h ↦ hxy (congrArg Subtype.val h), ?_⟩
          change ({(⟨x, hx⟩ : K.vertices), ⟨y, hy⟩} : Finset K.vertices).map
            (Function.Embedding.subtype _) ∈ K.faces
          simpa only [Finset.map_insert, Finset.map_singleton,
            Function.Embedding.coe_subtype] using hs
        obtain ⟨j, hj⟩ := (he _ _).mp hadj
        refine ⟨j, ?_⟩
        rcases hj with ⟨hj0, hj1⟩ | ⟨hj0, hj1⟩
        · have h0 : Q j = x := congrArg Subtype.val hj0
          have h1 : Q (finRotate _ j) = y := by simpa only [finRotate_apply] using congrArg Subtype.val hj1
          rw [h0, h1]
        · have h0 : Q j = y := congrArg Subtype.val hj0
          have h1 : Q (finRotate _ j) = x := by simpa only [finRotate_apply] using congrArg Subtype.val hj1
          rw [h0, h1, Finset.pair_comm x y]
    · rintro ⟨hne, j, hj⟩
      exact K.down_closed (n8 j) hj hne
  have fq : Q.boundary ℝ = K.space := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      apply K.convexHull_subset_space (n8 j)
      simpa only [Polygon.edgeSet, affineSegment_eq_segment, Finset.coe_pair,
        convexHull_pair, finRotate_apply] using hj
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨j, hj⟩ := ((q7 s).mp hs).2
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [Q.brM]
      simpa only [Polygon.aq4, finRotate_apply, Finset.coe_pair] using
        convexHull_mono hj hxs
  have hQs : Q.vH := by
    intro j k
    simpa only [Q.brM, Polygon.aq4, finRotate_apply, Finset.coe_pair] using
      K.inter_subset_convexHull (n8 j) (n8 k)
  refine ⟨m, Q, hQi, hQs, ?_, fq, q7, ?_⟩
  · ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hx
      obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      exact ⟨j, congrArg Subtype.val hj⟩
  · intro s
    constructor
    · rintro ⟨hs, hcard⟩
      obtain ⟨j, hj⟩ := ((q7 s).mp hs).2
      exact ⟨j, Finset.eq_of_subset_of_card_le hj (by
        rw [hcard]
        exact (Finset.card_insert_le _ _).trans (by simp))⟩
    · rintro ⟨j, rfl⟩
      refine ⟨n8 j, Finset.card_pair ?_⟩
      apply hQi.ne
      intro h
      have h' : (1 : Fin (m + 3)) = 0 := add_left_cancel
        (show j + 1 = j + 0 by simpa only [finRotate_apply, add_zero] using h.symm)
      have hv := congrArg Fin.val h'
      norm_num at hv
end Geometry.SimplicialComplex
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
theorem aT0.abjJ
    {X ι : Type*} [Qb X]
    {e : ι → Qd X V3} {f : V2 → X} {R : Set X}
    {old : anM e f R} {i : old.Index}
    (D : aT0 old i) {n : ℕ} (P : Polygon V2 (n + 3))
    (hP : P.vH) (hPi : Function.Injective P)
    (hPs : P.boundary ℝ = old.pieces i) :
    ∃ (m : ℕ) (Q : Polygon (D.sample → ℝ × V3) (m + 3)), Function.Injective Q ∧
      Q.vH ∧ range Q = (D.marks (.inr 2)).vertices ∧
      Q.boundary ℝ = (D.marks (.inr 2)).space ∧
      (∀ s : Finset (D.sample → ℝ × V3), s ∈ (D.marks (.inr 2)).faces ↔ s.Nonempty ∧
        ∃ j : Fin (m + 3), s ⊆ {Q j, Q (finRotate (m + 3) j)}) ∧
      ∀ s : Finset (D.sample → ℝ × V3),
        (s ∈ (D.marks (.inr 2)).faces ∧ s.card = 2) ↔
          ∃ j : Fin (m + 3), s = {Q j, Q (finRotate (m + 3) j)} := by
  classical
  obtain ⟨k, Q, hQi, hQ, hQs⟩ := D.abjL P hP hPi hPs
  obtain ⟨hPL, _, himage⟩ := D.q9E
  have hconn : IsConnected (D.marks (.inr 2)).space := by
    rw [← himage]
    exact (old.connected i).image (D.graph ∘ f) hPL.continuousOn
  exact (D.marks (.inr 2)).iMH
    (D.bh6 (.inr 2)).2.1 hconn Q hQ hQi hQs
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qd X V3} {f : V2 → X} {R : Set X} {x y : V2}
theorem aU6.f9v
    (C : aU6 e f R x y) {A : Set V2}
    (hA : IsPreconnected A) (hAD : A ⊆ D2) (hAC : MapsTo f A C.chart.source) :
    A ⊆ C.left ∨ A ⊆ C.right := by
  have himage : (Subtype.val : D2 → V2) '' (Subtype.val ⁻¹' A) = A := by
    ext z
    exact ⟨fun ⟨u, hu, heq⟩ => heq ▸ hu, fun hz => ⟨⟨z, hAD hz⟩, hz, rfl⟩⟩
  have hconn : IsPreconnected ((Subtype.val : D2 → V2) ⁻¹' A) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rwa [himage]
  have hcover : (Subtype.val : D2 → V2) ⁻¹' A ⊆
      Subtype.val ⁻¹' C.left ∪ Subtype.val ⁻¹' C.right := by
    intro z hz
    exact C.aS1.subset ⟨z.property, hAC hz⟩
  rcases hconn.subset_or_subset C.bEg C.bEh
      (C.disjoint.preimage Subtype.val) hcover with hL | hR
  · exact Or.inl (fun z hz => hL (a := ⟨z, hAD hz⟩) hz)
  · exact Or.inr (fun z hz => hR (a := ⟨z, hAD hz⟩) hz)
theorem aU6.mUT
    (C : aU6 e f R x y) {A B : Set V2}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAD : A ⊆ D2) (hBD : B ⊆ D2)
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
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
variable {X ι : Type*} [Qb X]
  {e : ι → Qd X V3} {f : V2 → X} {R : Set X}
theorem q6o {a b : ℝ} (j : Fin 2)
    {z : P2 × ℝ} (hz : z ∈ oN ×ˢ Icc a b)
    (hj : z.1 ∈ alP j) :
    ∃ u ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, avw j u = z := by
  have hbound := (bQK z.1).mp hz.1
  have hzero := (bBn z.1 hz.1 j).mp hj
  fin_cases j
  · change z.1.1 = 0 at hzero
    refine ⟨(z.1.2, z.2), ⟨abs_le.mp ?_, hz.2⟩, ?_⟩
    · simpa [hzero] using hbound
    · exact Prod.ext (Prod.ext hzero.symm rfl) rfl
  · change z.1.2 = 0 at hzero
    refine ⟨(z.1.1, z.2), ⟨abs_le.mp ?_, hz.2⟩, ?_⟩
    · simpa [hzero] using hbound
    · exact Prod.ext (Prod.ext rfl hzero.symm) rfl
theorem kjJ
    {Y : Type*} [Qb Y] [T2Space Y] {r : ℝ} (hr : 0 < r)
    {g h : ℝ → Y} (hg : Qm g (Icc (-r) r))
    (hh : Qm h (Icc (-r) r))
    (heq : ∀ u ∈ Icc (-r) r, u ≠ 0 → g u = h u) :
    EqOn g h (Icc (-r) r) := by
  intro u hu
  by_cases h0 : u = 0
  · subst u
    have hclosed : IsClosed {u ∈ Icc (-r) r | g u = h u} :=
      isClosed_Icc.isClosed_eq hg hh
    have hsub : Ioo (0 : ℝ) r ⊆ {u ∈ Icc (-r) r | g u = h u} := by
      intro u hu
      have hui : u ∈ Icc (-r) r := ⟨by linarith [hu.1], hu.2.le⟩
      exact ⟨hui, heq u hui hu.1.ne'⟩
    apply (closure_minimal hsub hclosed _).2
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩
  · exact heq u hu h0
theorem aU6.mVb
    {x y : V2} (C : aU6 e f R x y)
    {a b : V2} (ha : a ∈ D2) (hb : b ∈ D2)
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
    {old : anM e f R} {i : old.Index}
    (D : anD old i) (lP : D.core ⊆ interior R)
    (L : SimplicialComplex ℝ (D.sample → ℝ × V3)) (hL : L.faces.Finite)
    (hLK : L.space ⊆ D.complex.space)
    {x y : V2} (C : aU6 e f R x y)
    (hLC : MapsTo (fun z ↦ (D.inverse z : X)) L.space C.chart.source)
    {a b : ℝ} (hab : a < b)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (oO : fF sigma (oN ×ˢ Icc a b))
    (himage : MapsTo sigma (oN ×ˢ Icc a b) L.space)
    (j k : Fin 2)
    (aer : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      C.chart (D.inverse (sigma (avw j z))) k.castSucc = 0) :
    ∃ phi : P2 → V2,
      fF phi (Icc (-1 : ℝ) 1 ×ˢ Icc a b) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
        phi z ∈ D2 ∧ phi z ∈ (if k = 0 then C.left else C.right) ∧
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
      phi z = (u q ⟨sigma (avw j z), c4u z hz⟩ : V2) :=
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
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry wZ
namespace PoincareMT.aY.dO
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => Metric.closedBall (0 : V2) 1
def a05 (j : Fin 2) (u : ℝ) : P2 := (u, if j = 0 then u else -u)
theorem mU1 (L d a b s u : ℝ) (j : Fin 2) :
    b3z L d a b (a05 j u, s) =
      avw j (dJh L d a b (s, u)) := by
  fin_cases j <;> ext <;>
    simp [mXZ, a05, aVY,
      dhd, gVz, div_eq_inv_mul] <;> ring
theorem abjW {a b : ℝ} (j : Fin 2)
    (z : P2 × ℝ) (hz : z ∈ oN ×ˢ Icc a b)
    (hs : z.1 ∈ alP j) :
    ∃ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b, avw j x = z := by
  have hzero := (bBn z.1 hz.1 j).mp hs
  have hbound := (bQK z.1).mp hz.1
  fin_cases j
  · have h0 : z.1.1 = 0 := hzero
    have hb : |z.1.2| ≤ 1 := by simpa [h0] using hbound
    refine ⟨(z.1.2, z.2), ⟨abs_le.mp hb, hz.2⟩, ?_⟩
    ext <;> simp [aVY, h0]
  · have h0 : z.1.2 = 0 := hzero
    have hb : |z.1.1| ≤ 1 := by simpa [h0] using hbound
    refine ⟨(z.1.1, z.2), ⟨abs_le.mp hb, hz.2⟩, ?_⟩
    ext <;> simp [aVY, h0]
variable {X ι : Type*} [Qb X]
  {e : ι → Qd X V3} {f : V2 → X} {R : Set X}
  {old : anM e f R} {i : old.Index}
theorem aT0.q9K (D : aT0 old i)
    (j : Fin 2) : InjOn (D.graph ∘ f) (D.clips j.castSucc).space := by
  intro x hx y hy hxy
  have hx' := (D.bbw j.castSucc).2.1.subset hx
  have hy' := (D.bbw j.castSucc).2.1.subset hy
  have heq := D.bgq (f x) hx'.2 (f y) hxy
  have hinj : Topology.IsEmbedding (fun z : (D.source j.castSucc).space => f z) := by
    fin_cases j
    · exact D.brY
    · exact D.brZ
  exact congrArg Subtype.val (hinj.injective (a₁ := ⟨x, hx'.1⟩)
    (a₂ := ⟨y, hy'.1⟩) heq)
theorem aT0.abjX
    (D : aT0 old i) {a b : ℝ}
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (hK : MapsTo sigma (oN ×ˢ Icc a b) D.complex.space)
    (aer : ∀ (j : Fin 2) (z : ↥(oN ×ˢ Icc a b)),
      sigma z ∈ (D.marks (.inr j.castSucc)).space ↔ z.1.1 ∈ alP j)
    (phi : Fin 2 → P2 → V2)
    (aKo : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi j x ∈ (D.clips j.castSucc).space)
    (hvalue : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      f (phi j x) = (D.inverse (sigma (avw j x)) : X))
    (r7 : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      D.graph (f (phi j x)) = sigma (avw j x)) :
    D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
      (oN ×ˢ Icc a b)) =
      (phi 0 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) ∪
        (phi 1 '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)) := by
  ext x
  constructor
  · rintro ⟨hxD, z, hz, hzx⟩
    have aj8 : f x ∈ D.core := hzx ▸ (D.inverse (sigma z)).property
    have abjY : x ∈ (D.clips 0).space ∪ (D.clips 1).space :=
      D.q9L.subset ⟨hxD, aj8⟩
    have hex : ∃ j : Fin 2, x ∈ (D.clips j.castSucc).space := by
      rcases abjY with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    obtain ⟨j, hx⟩ := hex
    have hgx : D.graph (f x) = sigma z :=
      (congrArg D.graph hzx.symm).trans (D.aTX _ (hK hz))
    have fMh : sigma z ∈ (D.marks (.inr j.castSucc)).space := by
      exact hgx ▸ (D.bbw j.castSucc).2.2.2.subset ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwz⟩ := abjW j z hz
      ((aer j ⟨z, hz⟩).mp fMh)
    have hwx : phi j w = x := D.q9K j (aKo j w hw) hx
      ((r7 j w hw).trans ((congrArg sigma hwz).trans hgx.symm))
    have aIa : x ∈ phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := ⟨w, hw, hwx⟩
    fin_cases j
    · exact Or.inl aIa
    · exact Or.inr aIa
  · have hmem (j : Fin 2) : phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) ⊆
        D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma z) : X)) ''
          (oN ×ˢ Icc a b)) := by
      rintro _ ⟨w, hw, rfl⟩
      have c0c := ((D.bbw j.castSucc).2.1.subset (aKo j w hw)).1
      exact ⟨D.ayI j.castSucc c0c, avw j w,
        aXB j hw, (hvalue j w hw).symm⟩
    exact fun hx => hx.elim (fun h => hmem 0 h) (fun h => hmem 1 h)
theorem aT0.abjZ
    (D : aT0 old i) {a b : ℝ}
    (sigma : P2 × ℝ → (D.sample → ℝ × V3))
    (bQM : (fun t => sigma ((0, 0), t)) '' Icc a b = (D.marks (.inr 2)).space)
    (phi : Fin 2 → P2 → V2)
    (aKo : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      phi j x ∈ (D.clips j.castSucc).space)
    (r7 : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b,
      D.graph (f (phi j x)) = sigma (avw j x))
    (j : Fin 2) :
    old.pieces (if j = 0 then i else old.mate i) ⊆
      phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b) := by
  intro x hx
  have himage : f '' old.pieces (if j = 0 then i else old.mate i) =
      f '' old.pieces i := by
    fin_cases j
    · rfl
    · exact old.gVr i
  have hsource : x ∈ (D.source j.castSucc).space := by
    fin_cases j
    · exact D.eC7 hx
    · exact D.eC8 hx
  have aIa : f x ∈ f '' old.pieces i := himage.subset (mem_image_of_mem f hx)
  have aj8 : f x ∈ D.core := interior_subset (D.bEi aIa)
  have gad : x ∈ (D.clips j.castSucc).space :=
    (D.bbw j.castSucc).2.1.symm.subset ⟨hsource, aj8⟩
  have hmark : D.graph (f x) ∈ (D.marks (.inr 2)).space := by
    apply (D.cWk 2).symm.subset
    refine ⟨f x, ⟨aj8, ?_⟩, rfl⟩
    rwa [D.dJx]
  obtain ⟨t, ht, htx⟩ := bQM.symm.subset hmark
  have h0t : (0, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc a b := ⟨by norm_num, ht⟩
  have aa9 : avw j (0, t) = ((0, 0), t) := by
    fin_cases j <;> simp [aVY]
  refine ⟨(0, t), h0t, D.q9K j (aKo j _ h0t) gad ?_⟩
  exact (r7 j _ h0t).trans ((congrArg sigma aa9).trans htx)
theorem aT0.abjV
    (D : aT0 old i) {a b L d : ℝ}
    (hab : a < b) (hd : 0 < d) (oT : 4 * d < L)
    (sigma : P2 × ℝ → (D.sample → ℝ × V3)) (closing : Fin 2 → Bool)
    (hPL : fF sigma (oN ×ˢ Icc a b))
    (hK : MapsTo sigma (oN ×ˢ Icc a b) D.complex.space)
    (abD : ∀ x y : ↥(oN ×ˢ Icc a b),
      sigma x = sigma y ↔ x = y ∨
        ((x : P2 × ℝ).2 = a ∧ (y : P2 × ℝ).2 = b ∧
          bcX closing (x : P2 × ℝ).1 = (y : P2 × ℝ).1) ∨
        ((y : P2 × ℝ).2 = a ∧ (x : P2 × ℝ).2 = b ∧
          bcX closing (y : P2 × ℝ).1 = (x : P2 × ℝ).1))
    (n : Fin 2 → ℕ) (P : ∀ j, Polygon V2 (n j + 3))
    (hP : ∀ j, (P j).vH) (amM : ∀ j, Function.Injective (P j))
    (fq : ∀ j, (P j).boundary ℝ = old.pieces (if j = 0 then i else old.mate i))
    (aer : ∀ (j : Fin 2) (x : ↥(oN ×ˢ Icc a b)),
      sigma x ∈ (D.marks (.inr j.castSucc)).space ↔
        (x : P2 × ℝ).1 ∈ alP j)
    (mJ : ∀ x : ↥(oN ×ˢ Icc a b),
      sigma x ∈ (D.marks (.inr 2)).space ↔ (x : P2 × ℝ).1 = (0, 0))
    (bQM : (fun t => sigma ((0, 0), t)) '' Icc a b = (D.marks (.inr 2)).space) :
    ∃ (A : Fin 2 → Set V2) (c : ∀ j, m9 L d ≃ₜ A j),
      (∀ j, closing j = true) ∧
      (∀ j, (c j).f8 ∧ (c j).symm.f8) ∧
      (∀ j, A j ⊆ (D.clips j.castSucc).space) ∧ Disjoint (A 0) (A 1) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        f (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩) =
        (D.inverse (sigma (b3z L d a b
          (a05 j u, s))) : X)) ∧
      (∀ (j : Fin 2) (s : ℝ) (_hs : s ∈ Icc 0 (4 * L)) (u : Icc (-d) d),
        D.graph (f (c j ⟨aen L (by linarith) ((s : AddCircle (4 * L)), u),
          _root_.dO.ax1 hd oT _ u⟩)) =
        sigma (b3z L d a b (a05 j u, s))) ∧
      (∀ j (p : m9 L d), (c j p : V2) ∈ (P j).boundary ℝ ↔ depth L p = 0) ∧
      (∀ j, (fun p : m9 L d => (c j p : V2)) '' {p | depth L p = 0} =
        (P j).boundary ℝ) ∧
      D2 ∩ f ⁻¹' ((fun z => (D.inverse (sigma (b3z L d a b z)) : X)) ''
        _root_.dO.aeU L d) = A 0 ∪ A 1 := by
  classical
  have hL : 0 < L := by linarith
  obtain ⟨phi, bzc, aDI, aKo, hvalue, r7, agG, abj0⟩ :=
    D.kjE hab sigma closing hPL abD n P hP amM
      fq aer mJ
  choose c hc hci dYD using fun j =>
    kjC hd oT hab (phi j) (aDI j) (abj0 j)
  let A : Fin 2 → Set V2 := fun j => phi j '' (Icc (-1 : ℝ) 1 ×ˢ Icc a b)
  have bj6 (j : Fin 2) : A j ⊆ (D.clips j.castSucc).space := by
    rintro _ ⟨x, hx, rfl⟩
    exact aKo j x hx
  have hsource (j : Fin 2) : A j ⊆ (D.source j.castSucc).space :=
    fun _ hx => ((D.bbw j.castSucc).2.1.subset (bj6 j hx)).1
  have hdis : Disjoint (A 0) (A 1) := D.disjoint.mono (hsource 0) (hsource 1)
  have azf (j : Fin 2) (p : m9 L d) (s : ℝ) (hs : s ∈ Icc 0 (4 * L))
      (hp : (p : P2) = aen L hL ((s : AddCircle (4 * L)), depth L p)) :
      (c j p : V2) = phi j (dJh L d a b (s, depth L p)) := by
    have hu : depth L p ∈ Icc (-d) d := arO.mp p.property
    have heq : p = ⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
        _root_.dO.ax1 hd oT _ ⟨depth L p, hu⟩⟩ := Subtype.ext hp
    calc
      (c j p : V2) = c j ⟨aen L hL ((s : AddCircle (4 * L)), depth L p),
          _root_.dO.ax1 hd oT _ ⟨depth L p, hu⟩⟩ :=
        congrArg (fun q => (c j q : V2)) heq
      _ = phi j (depth L p / d, a + ((b - a) / (4 * L)) * s) := dYD j s hs ⟨_, hu⟩
      _ = _ := congrArg (phi j)
        (dhd L d a b (s, depth L p)).symm
  have htrace (j : Fin 2) (p : m9 L d) :
      (c j p : V2) ∈ (P j).boundary ℝ ↔ depth L p = 0 := by
    obtain ⟨s, hs, hp⟩ := a4R hd oT p
    have hu := arO.mp p.property
    rw [azf j p s hs hp, agG j _
      (eh4 hL hd hab ⟨hs, hu⟩),
      dhd]
    simp [div_eq_zero_iff, hd.ne']
  refine ⟨A, c, bzc, fun j => ⟨hc j, hci j⟩, bj6, hdis, ?_, ?_, htrace, ?_, ?_⟩
  · intro j s hs u
    rw [dYD j s hs u, mU1]
    have hx := eh4 hL hd hab (show
      (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
    simpa only [dhd] using hvalue j _ hx
  · intro j s hs u
    rw [dYD j s hs u, mU1]
    have hx := eh4 hL hd hab (show
      (s, (u : ℝ)) ∈ rectangle (4 * L) d from ⟨hs, u.property⟩)
    simpa only [dhd] using r7 j _ hx
  · intro j
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (htrace j p).mpr hp
    · intro hx
      have hxA : x ∈ A j := D.abjZ sigma bQM
        phi aKo r7 j ((fq j).subset hx)
      refine ⟨(c j).symm ⟨x, hxA⟩, ?_, ?_⟩
      · apply (htrace j _).mp
        simpa only [Homeomorph.apply_symm_apply] using hx
      · exact congrArg Subtype.val ((c j).apply_symm_apply _)
  · have himage : (fun z => (D.inverse (sigma (b3z L d a b z)) : X)) ''
        _root_.dO.aeU L d =
        (fun z => (D.inverse (sigma z) : X)) '' (oN ×ˢ Icc a b) := by
      change ((fun z => (D.inverse (sigma z) : X)) ∘ b3z L d a b) '' _ = _
      rw [image_comp, kjF hL hd hab]
    rw [himage]
    exact D.abjX sigma hK aer phi aKo hvalue r7
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
namespace PoincareMT.aY.dO
open aef
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
local notation "Q2" => sphere (0 : V2) 1
local notation "I01" => Icc (0 : ℝ) 1
theorem anM.aa7n
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qd X V3} {f : V2 → X} {R F : Set X}
    (old : anM e f R) (hf : e5 e f D2)
    (he : j3 e R) (hF : F ⊆ frontier R)
    (aRc : IsOpen ((Subtype.val : frontier R → X) ⁻¹' F))
    {base : F} {J : Subgroup (FundamentalGroup F base)} [J.Normal]
    (rim : C(Q2, F)) (fq : ∀ x : Q2, f x = (rim x : X))
    (aFh : Path base (rim ajf))
    (abY : aFh.auX (acZ.map rim.continuous) ∉ J)
    (hin : MapsTo f D2 R) (cW : ∀ x ∈ D2, f x ∈ frontier R ↔ x ∈ Q2)
    (hcount : 0 < aQS f D2 Q2) :
    ∃ (g : V2 → X) (aWJ : C(Q2, F)) (e2A : Path base (aWJ ajf)),
      e5 e g D2 ∧ MapsTo g D2 R ∧
      (∀ x : Q2, g x = (aWJ x : X)) ∧
      (∀ x ∈ D2, g x ∈ F ↔ x ∈ Q2) ∧
      (∀ x ∈ D2, g x ∈ frontier R ↔ x ∈ Q2) ∧
      e2A.auX (acZ.map aWJ.continuous) ∉ J ∧
      aQS g D2 Q2 < aQS f D2 Q2 ∧
      aTY g D2 Q2 ≤ aTY f D2 Q2 ∧
      Nonempty (anM e g R) := by
  classical
  have hmark : MapsTo f Q2 F := by
    intro x hx
    rw [fq ⟨x, hx⟩]
    exact (rim ⟨x, hx⟩).property
  have hfF (x : V2) (hx : x ∈ D2) : f x ∈ F ↔ x ∈ Q2 :=
    ⟨fun h ↦ (cW x hx).mp (hF h), fun h ↦ hmark h⟩
  obtain ⟨O, hO, hfO, hOF⟩ := q0L
    hF aRc hin cW hmark
  obtain ⟨i, hball⟩ := old.mSg hcount
  obtain ⟨D, hD⟩ := old.mSh hf he i hball hin cW
  let _ : ∀ j, Fintype (D.marks j).faces := fun j ↦ (D.bh6 j).2.1.fintype
  obtain ⟨a, b, sigma, τ, ha, hb, atC, d3Q, oO, e2B, _, b3r,
    e2C, e2D, _, f82, _, hτR, _, mSi, _, _, a4U, _, _, _⟩ := hD
  have d6Z (t : I01) : τ ((0, 0), t) ∈ O := by
    rw [mSi]
    exact hfO (old.aDw i (a t).property).1
  obtain ⟨ε, hε, hε1, hεO⟩ := q25
    f82.continuousOn hO d6Z
  let sigma' := sigma ∘ bus ε
  have hc := f83 hε.le hε1
  have fLb : fF sigma' iG :=
    q26 oO hε.le hε1
  have mSj : InjOn sigma' iG := by
    intro x hx y hy hxy
    exact mSk hε.ne' (e2B (hc hx) (hc hy) hxy)
  have mSl : MapsTo sigma' iG D.complex.space := fun z hz ↦ b3r (hc hz)
  have aer (j : Fin 2) (z : (ℝ × ℝ) × ℝ) (hz : z ∈ iG) :
      sigma' z ∈ (D.marks (.inr j.castSucc)).space ↔
        z.1.2 = if j = 0 then z.1.1 else -z.1.1 :=
    (e2D j _ (hc hz)).trans (q27 hε.ne' j z)
  have a5u (z : (ℝ × ℝ) × ℝ) :
      (D.inverse (sigma' z) : X) = (τ ∘ bus ε) z := by
    rw [d3Q]
    rfl
  have mSm : MapsTo (fun z ↦ (D.inverse (sigma' z) : X)) iG R := by
    intro z hz
    change (D.inverse (sigma' z) : X) ∈ R
    rw [a5u]
    exact hτR (hc hz)
  have iR3 (z : (ℝ × ℝ) × ℝ) (hz : z ∈ iG) :
      (D.inverse (sigma' z) : X) ∈ frontier R ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [a5u]
    exact a4U _ (hc hz)
  have aa7r (z : (ℝ × ℝ) × ℝ) (hz : z ∈ iG) :
      (D.inverse (sigma' z) : X) ∈ F ↔ z.2 = 0 ∨ z.2 = 1 := by
    rw [← iR3 z hz, ← hOF]
    exact and_iff_right (by rw [a5u]; exact hεO hz)
  let selected : Fin 2 → old.Index := fun j ↦ Fin.cases i (fun _ ↦ old.mate i) j
  let d := old.ae4.aqz (old.aDw i)
    (old.aDw (old.mate i)) (old.iR4 i)
  let alpha : ∀ j : Fin 2, I01 ≃ₜ old.pieces (selected j) :=
    fun j ↦ Fin.cases a (fun _ ↦ a.trans d) j
  have mJ (j : Fin 2) (t : I01) : sigma' ((0, 0), t) = D.graph (f (alpha j t)) := by
    change sigma (bus ε ((0, 0), t)) = _
    rw [q28, e2C, atC]
    fin_cases j
    · rfl
    · exact congrArg D.graph (old.cMq
        ⟨a t, old.aDw i (a t).property⟩).symm
  have hinj (j : Fin 2) : InjOn f (D.source j.castSucc).space := by
    have hem : IsEmbedding (fun x : (D.source j.castSucc).space ↦ f x) := by
      fin_cases j
      · exact D.brY
      · exact D.brZ
    intro x hx y hy hxy
    exact congrArg Subtype.val (hem.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hAP (j : Fin 2) : old.pieces (selected j) ⊆ (D.source j.castSucc).space := by
    fin_cases j
    · exact D.eC7
    · exact D.eC8
  exact aa7s e he.compatible D.core D.complex
    D.graph D.homeomorph D.inverse D.bnB D.aU4 D.bbs
    D.bgq (fun j : Fin 2 ↦ D.source j.castSucc)
    (fun j : Fin 2 ↦ D.clips j.castSucc) (fun j : Fin 2 ↦ D.marks (.inr j.castSucc)) f
    hinj (fun j ↦ (D.bbw j.castSucc).2.1)
    (fun j ↦ (D.bbw j.castSucc).2.2.1)
    (fun j ↦ (D.bbw j.castSucc).2.2.2)
    (fun j ↦ (D.bh6 (.inr j.castSucc)).1)
    (fun j ↦ D.ayI j.castSucc) D.disjoint
    (fun x hx ↦ D.b3s x hx.1 (D.bem hx.2))
    sigma' fLb mSj mSl aer old selected alpha hAP mJ hf
    rim fq aFh abY hfF aa7r hin mSm cW iR3
end PoincareMT.aY.dO
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open scoped BigOperators
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qd M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 1600000 in
theorem bny.aa07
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
          ∃ (w : a3z (step.projection ∘ step.inclusion))
            (c : V3 ≃L[ℝ] C3) (Q : Qd s.Carrier V3)
            (J P P₀ R₀ K K₀ L : SimplicialComplex ℝ V3)
            (q : V3 → ℝ × ℝ) (ρ δ : ℝ),
            data.initial.map a ∈ w.left.source ∧ data.initial.map b ∈ w.right.source ∧
            step.projection (step.inclusion (data.initial.map a)) ∈ Q.source ∧
            Q (step.projection (step.inclusion (data.initial.map a))) = 0 ∧
            Q.source ⊆ U ∩ interior (s.projection ⁻¹' R) ∧ Q.source ⊆ w.target ∧
            (∀ k, (s.charts k).symm.trans Q ∈ jz V3) ∧
            (∀ k, (t.charts k).symm.trans (w.left.trans Q) ∈ jz V3 ∧
              (t.charts k).symm.trans (w.right.trans Q) ∈ jz V3) ∧
            J.faces.Finite ∧ J.space ⊆ Q.target ∧
            (0 : V3) ∈ interior J.space ∧ 0 < ρ ∧ ball (0 : V3) ρ ⊆ interior J.space ∧
            closedBall (0 : V3) ρ ⊆ interior J.space ∧
            P.space = (w.right.trans Q) ''
              (data.initial.map '' D ∩ (w.right.trans Q).source) ∩ J.space ∧
            P₀.space = P.space \ ball (0 : V3) ρ ∧ K.faces.Finite ∧ K.space = P.space ∧
            R₀.faces.Finite ∧ R₀.aqi J ∧ K ≤ R₀ ∧
            K.n9 q ∧ InjOn q K.space ∧ K₀ ≤ K ∧ K₀.space = P₀.space ∧
            (∀ z ∈ K.space, z ∈ interior J.space → q z ∈ interior (q '' K.space)) ∧
            (step.projection ∘ step.inclusion) ⁻¹' (Q.symm '' J.space) =
              (w.left.trans Q).symm '' J.space ∪ (w.right.trans Q).symm '' J.space ∧
            L.faces.Finite ∧ L.space = J.space ∩ {z | (c z).2 = 0} ∧
            0 < δ ∧ (∀ v ∈ R₀.vertices, (c v).2 ≠ 0 → δ ≤ |(c v).2|) ∧
            (∀ v ∈ P₀.space, v ∈ interior J.space → (c v).2 = 0 →
              ∃ T : Qd V3 C3,
                (0 : V3) ∈ T.source ∧ T 0 = 0 ∧
                k7 T.symm T.target ∧
                (∀ z ∈ T.source, z ∈ (fun x : V3 => -v + x) '' K.space ↔
                  (T z).1.1 = 0) ∧
                ∀ z ∈ T.source, (c z).2 = 0 ↔ (T z).2 = 0) ∧
            (∀ z ∈ P₀.space, z ∈ interior J.space → (c z).2 = 0 →
              z ∈ closure (K.space ∩ {x | 0 < (c x).2}) ∧
              z ∈ closure (K.space ∩ {x | (c x).2 < 0})) ∧
            ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
              K.n9 (H.map 1) ∧
              (∀ v ∈ K.vertices, (c v).2 ≠ 0 → ∀ u,
                (0 < (c (H.map u v)).2 ↔ 0 < (c v).2) ∧
                ((c (H.map u v)).2 < 0 ↔ (c v).2 < 0)) ∧
              (∀ v ∈ K.vertices,
                (c (H.map 1 v)).2 = 0 ↔ v ∈ K₀.vertices ∧ (c v).2 = 0) ∧
              (∀ face ∈ K.faces, (∀ v ∈ face, (c (H.map 1 v)).2 = 0) ↔
                face ∈ K₀.faces ∧ ∀ v ∈ face, (c v).2 = 0) ∧
              (∀ face ∈ K.faces, face ∉ K₀.faces → ∀ other ∈ L.faces,
                affineSpan ℝ (H.map 1 '' (face : Set V3) ∪ (other : Set V3)) = ⊤ ∨
                  Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (face : Set V3))))
                    (convexHull ℝ (other : Set V3))) ∧
              ∃ brX aFk : SimplicialComplex ℝ V3,
                brX.faces.Finite ∧ brX.space = J.space ∧ aFk ≤ brX ∧
                aFk.space = H.map 1 '' P.space ∧ K₀ ≤ aFk ∧
                aFk.n9 (q ∘ (H.map 1).symm) ∧
                InjOn (q ∘ (H.map 1).symm) aFk.space ∧
                (∀ v ∈ K.vertices,
                  (aFk.link (H.map 1 v)).space = H.map 1 '' (K.link v).space ∧
                  (aFk.jZ (H.map 1 v)).space = H.map 1 '' (K.jZ v).space) ∧
                (∀ v ∈ K.vertices, v ∈ interior J.space →
                  ∃ (n : ℕ) (T : Polygon V3 (n + 3)), Function.Injective T ∧
                    T.vH ∧ T.boundary ℝ = (aFk.link (H.map 1 v)).space) ∧
              ∃ (G : I → t.Carrier ≃ₜ t.Carrier)
                (new : aSq t R wS base aEH),
                Qn (fun z : I × t.Carrier => G z.1 z.2) ∧
                Qn (fun z : I × t.Carrier => (G z.1).symm z.2) ∧
                (∀ x, G 0 x = x) ∧
                (∀ u, EqOn (G u)
                  ((w.right.trans Q).symm ∘ H.map u ∘ (w.right.trans Q))
                    (w.right.trans Q).source) ∧
                (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' J.space)ᶜ) ∧
                (∀ u, EqOn (G u) id ((w.right.trans Q).symm '' P₀.space)) ∧
                (∀ u, EqOn (G u) id w.left.source) ∧
                (∀ u, EqOn (G u) id (frontier (t.projection ⁻¹' R))) ∧
                (∀ u, (G u) ⁻¹' (t.projection ⁻¹' R) = t.projection ⁻¹' R) ∧
                (∀ u k l, (t.charts k).symm.trans
                  ((G u).toOpenPartialHomeomorph.trans (t.charts l)) ∈ jz V3) ∧
                (∀ x, new.map x = G 1 (data.initial.map x)) ∧ new.rim = data.initial.rim ∧
                HEq new.aFh data.initial.aFh ∧
                (∀ x : Rim, new.map x = data.initial.map x) ∧
                (w.right.trans Q) '' (new.map '' D ∩ (w.right.trans Q).source) ∩ J.space =
                  H.map 1 '' P.space ∧
                (∀ y ∈ Q.source,
                  y ∈ (step.projection ∘ step.inclusion) ''
                    (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0) ∧
                (∀ v ∈ K₀.vertices, v ∈ interior J.space → (c v).2 = 0 →
                  ∀ W : Set s.Carrier, IsOpen W → Q.symm v ∈ W →
                    ∃ T : Qd s.Carrier V3,
                      Q.symm v ∈ T.source ∧ T (Q.symm v) = 0 ∧
                      T.source ⊆ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) ∧
                      (∀ k, (s.charts k).symm.trans T ∈ jz V3) ∧
                      (step.projection ∘ step.inclusion) ⁻¹' T.source =
                        (w.left.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∪
                          (w.right.source ∩ (step.projection ∘ step.inclusion) ⁻¹' T.source) ∧
                      (∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.left.source) ↔ (c (T y)).1.1 = 0) ∧
                      ∀ y ∈ T.source,
                        y ∈ (step.projection ∘ step.inclusion) ''
                          (new.map '' D ∩ w.right.source) ↔ (c (T y)).2 = 0) ∧
                (∀ edge ∈ K₀.faces, edge.card = 2 → (∀ v ∈ edge, (c v).2 = 0) →
                  ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)),
                    z ∈ interior J.space → ∀ W : Set s.Carrier,
                      IsOpen W → Q.symm z ∈ W → ∃ T : Qd s.Carrier V3,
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
  let initial := data.initial
  have hop := data.aa1s he hF hopen
  intro a b hab aRV hpair U hU haU
  obtain ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, bfn, adH,
    hJ, hJQ, bQY, hρ, hball, hclosed, hPs, a55, hR₀, dtQ, hKR, hKs,
    hqK, hqi, brl, aw5, aEo, oL, mO2, bt7,
    _hsections, _hlinks, hL, hLs, hδ, aby, cpz⟩ :=
    hop a b hab aRV hpair U hU haU
  have hK : K.faces.Finite := hR₀.subset hKR
  have u7 (z : V3) (hz : z ∈ K.space) (hzJ : z ∈ interior J.space) :
      q z ∈ interior (q '' K.space) := by
    rw [hKs]
    exact aEo z (hKs.subset hz) hzJ
  refine ⟨w, c, Q, J, P, P₀, R₀, K, K₀, L, q, ρ, δ,
    ha, hb, haQ, hQzero, hQU, hQw, akn, bfn, hJ, hJQ, bQY,
    hρ, hball, hclosed, hPs, a55, hK, hKs, hR₀, dtQ, hKR, hqK, hqi, brl,
    aw5, u7, oL, hL, hLs, hδ, aby, mO2,
    bt7, ?_⟩
  intro ε hε
  obtain ⟨H, hH, ajv, abm9, q7, arx,
    brX, aFk, eCJ, gTC, hKN, fuL, fn6, cEW, bkF,
    bcq, mYx, G, new, hG, apS, aoQ, oA,
    anQ, dgq, bU0, bpx, bEa, anu, b3n,
    lW, iQD, mOJ, eCG, mOK, relation⟩ := cpz ε hε
  have hHK : K.n9 (H.map 1) := fun face hf => hH face (hKR hf)
  have hHi : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  let N := hHK.afc hHi
  have hNs : N.space = H.map 1 '' K.space := hHK.akX hHi
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  let p := step.projection ∘ step.inclusion
  have hleft (y : s.Carrier) (hy : y ∈ Q.source) :
      y ∈ p '' (new.map '' D ∩ w.left.source) ↔ ell (Q y) = 0 := by
    change y ∈ p '' (new.map '' D ∩ w.left.source) ↔ (c (Q y)).2 = 0
    rw [← adH y hy]
    constructor
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have hfix : G 1 (new.map x) = new.map x := bU0 1 hxl
      have heq : new.map x = initial.map x := (G 1).injective (hfix.trans (b3n x))
      exact ⟨initial.map x, ⟨mem_image_of_mem initial.map hx, heq ▸ hxl⟩, heq ▸ hxy⟩
    · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hxl⟩, hxy⟩
      have heq : new.map x = initial.map x := (b3n x).trans (bU0 1 hxl)
      exact ⟨new.map x, ⟨mem_image_of_mem new.map hx, heq.symm ▸ hxl⟩, heq.symm ▸ hxy⟩
  refine ⟨H, hHK, fun v hv => ajv v (hKR hv), abm9, q7, arx,
    brX, aFk, eCJ, gTC, hKN, fuL, fn6, cEW, bkF,
    bcq, mYx,
    G, new, hG, apS, aoQ, oA, anQ, dgq, bU0, bpx,
    bEa, anu, b3n, lW, iQD, mOJ, eCG,
    hleft, mOK, ?_, relation⟩
  intro edge u6 he2 as4 z brH hzJ W hW hzW
  have heK : edge ∈ K.faces := brl u6
  have hzP₀ : z ∈ P₀.space := aw5.subset
    (K₀.convexHull_subset_space u6 (intrinsicInterior_subset brH))
  have hzK : z ∈ K.space := K.convexHull_subset_space heK (intrinsicInterior_subset brH)
  have dYJ : convexHull ℝ (edge : Set V3) ⊆ {x | ell x = 0} :=
    convexHull_min as4 ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
  have hz0 : ell z = 0 := dYJ (intrinsicInterior_subset brH)
  have hfix (x : V3) (hx : x ∈ convexHull ℝ (edge : Set V3)) : H.map 1 x = x :=
    H.a4Q 1 x (aw5.subset (K₀.convexHull_subset_space u6 hx))
  have rbe : H.map 1 z = z := hfix z (intrinsicInterior_subset brH)
  let Kq := hqK.afc hqi
  have hKq : Kq.faces.Finite := hqK.apx hqi hK
  have heq : edge.image q ∈ Kq.faces :=
    (hqK.aNm hqi (K.subset_space heK)).mpr heK
  have mQu : (edge.image q).card = Module.finrank ℝ (ℝ × ℝ) := by
    rw [Finset.card_image_iff.mpr (hqi.mono (K.subset_space heK)), he2]
    simp [Module.finrank_prod]
  have hzq : q z ∈ convexHull ℝ (edge.image q : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, ← hqK.image_convexHull heK]
    exact mem_image_of_mem q (intrinsicInterior_subset brH)
  have mQv : q z ∈ interior Kq.space := by
    rw [hqK.akX hqi]
    exact u7 z hzK hzJ
  have hcount := Kq.coY hKq heq mQu
    ⟨q z, hzq, mQv⟩
  rw [hqK.bYK hqi heK,
    K.a7d, he2] at hcount
  obtain ⟨a₀, b₀, _hab₀, hset⟩ := ncard_eq_two.mp hcount
  have ha₀ : a₀ ∈ K.faces ∧ a₀.card = 3 ∧ edge ⊆ a₀ := by
    change a₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inl rfl
  have hb₀ : b₀ ∈ K.faces ∧ b₀.card = 3 ∧ edge ⊆ b₀ := by
    change b₀ ∈ {face | face ∈ K.faces ∧ face.card = 3 ∧ edge ⊆ face}
    rw [hset]
    exact Or.inr rfl
  have aJ2 (face : Finset V3) (hf : face ∈ K.faces) (hef : edge ⊆ face) :
      face ⊆ a₀ ∨ face ⊆ b₀ := by
    have hhi : face.card ≤ 3 := by
      simpa [Module.finrank_prod] using hqK.cwR hqi hf
    have hlo := Finset.card_le_card hef
    by_cases htwo : face.card = 2
    · have he : edge = face := Finset.eq_of_subset_of_card_le hef (by omega)
      exact Or.inl (he ▸ ha₀.2.2)
    · have hmem : face ∈ {f | f ∈ K.faces ∧ f.card = 3 ∧ edge ⊆ f} :=
        ⟨hf, by omega, hef⟩
      rw [hset] at hmem
      exact hmem.elim (fun h => Or.inl (h ▸ Finset.Subset.rfl))
        (fun h => Or.inr (h ▸ Finset.Subset.rfl))
  obtain ⟨V, hV, hzV, acP⟩ := K.dXP hK
    heK ha₀.1 hb₀.1 aJ2 brH
  obtain ⟨u₀, _hu₀, hua⟩ := Finset.exists_eq_insert_iff.mpr ⟨ha₀.2.2, by omega⟩
  obtain ⟨v₀, _hv₀, hvb⟩ := Finset.exists_eq_insert_iff.mpr ⟨hb₀.2.2, by omega⟩
  obtain ⟨mo, abH⟩ := bt7 z hzP₀ hzJ hz0
  have signed (L : V3 →L[ℝ] ℝ) (heL : ∀ x ∈ edge, L x = 0)
      (hcl : z ∈ closure (K.space ∩ {x | 0 < L x})) :
      0 < L u₀ ∨ 0 < L v₀ := by
    by_contra hn
    have hu : L u₀ ≤ 0 := not_lt.mp (fun h => hn (Or.inl h))
    have hv : L v₀ ≤ 0 := not_lt.mp (fun h => hn (Or.inr h))
    obtain ⟨x, hxV, hxK, hxpos⟩ := _root_.mem_closure_iff.mp hcl V hV hzV
    have half (u : V3) (hu : L u ≤ 0) :
        convexHull ℝ ((insert u edge : Finset V3) : Set V3) ⊆ {x | L x ≤ 0} := by
      apply convexHull_min ?_ ((convex_Iic (0 : ℝ)).linear_preimage L.toLinearMap)
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · exact (heL x hx).le
    rcases (acP x hxV).mp hxK with hx | hx
    · have hle : L x ≤ 0 := half u₀ hu (hua.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
    · have hle : L x ≤ 0 := half v₀ hv (hvb.symm ▸ hx)
      exact (not_lt_of_ge hle) hxpos
  have hpos := signed ell as4 mo
  have hneg : ell u₀ < 0 ∨ ell v₀ < 0 := by
    have ehu : ∀ x ∈ edge, (-ell) x = 0 := by
      intro x hx
      change -(c x).2 = 0
      rw [as4 x hx, neg_zero]
    have mQw : z ∈ closure (K.space ∩ {x | (-ell) x > 0}) := by
      simpa [ell, neg_pos] using abH
    have h := signed (-ell) ehu mQw
    simpa only [neg_apply, neg_pos] using h
  obtain ⟨a₁, b₁, u, v, ha₁, hb₁, hau, hbv, hu, hv, mve⟩ :
      ∃ (a₁ b₁ : Finset V3) (u v : V3), a₁ ∈ K.faces ∧ b₁ ∈ K.faces ∧
        insert u edge = a₁ ∧ insert v edge = b₁ ∧ ell u < 0 ∧ 0 < ell v ∧
        ∀ x ∈ V, x ∈ K.space ↔
          x ∈ convexHull ℝ (a₁ : Set V3) ∪ convexHull ℝ (b₁ : Set V3) := by
    rcases hneg with hu | hv
    · exact ⟨a₀, b₀, u₀, v₀, ha₀.1, hb₀.1, hua, hvb, hu,
        hpos.resolve_left hu.not_gt, acP⟩
    · refine ⟨b₀, a₀, v₀, u₀, hb₀.1, ha₀.1, hvb, hua, hv,
        hpos.resolve_right hv.not_gt, ?_⟩
      intro x hx
      exact (acP x hx).trans or_comm
  have huK : u ∈ K.vertices := K.ala ha₁
    (hau ▸ Finset.mem_insert_self _ _)
  have hvK : v ∈ K.vertices := K.ala hb₁
    (hbv ▸ Finset.mem_insert_self _ _)
  have klh : ell (H.map 1 u) < 0 := ((ajv u (hKR huK) hu.ne 1).2).mpr hu
  have mYQ : 0 < ell (H.map 1 v) := ((ajv v (hKR hvK) hv.ne' 1).1).mpr hv
  have mQe : u ∉ edge := fun h => hu.ne (as4 u h)
  have ha3 : a₁.card = 3 := by rw [← hau, Finset.card_insert_of_notMem mQe, he2]
  have hNa : a₁.image (H.map 1) ∈ N.faces :=
    (hHK.aNm hHi (K.subset_space ha₁)).mpr ha₁
  have hNa3 : (a₁.image (H.map 1)).card = 3 := by
    rw [Finset.card_image_iff.mpr (H.map 1).injective.injOn, ha3]
  have rbf : edge.image (H.map 1) = edge := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
      exact ((hfix y (subset_convexHull ℝ _ hy)).symm.trans hyx) ▸ hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, hfix x (subset_convexHull ℝ _ hx)⟩
  have abnc : convexHull ℝ (a₁.image (H.map 1) : Set V3) =
      H.map 1 '' convexHull ℝ (a₁ : Set V3) := by
    rw [Finset.coe_image, ← hHK.image_convexHull ha₁]
  have hzNa : z ∈ convexHull ℝ (a₁.image (H.map 1) : Set V3) := by
    rw [abnc]
    exact ⟨z, convexHull_mono (by rw [← hau]; exact Finset.subset_insert _ _)
      (intrinsicInterior_subset brH), rbe⟩
  let plane := affineSpan ℝ (a₁.image (H.map 1) : Set V3)
  have eho : z ∈ plane := convexHull_subset_affineSpan (s :=
    (a₁.image (H.map 1) : Set V3)) hzNa
  have ehp : H.map 1 u ∈ plane := subset_affineSpan ℝ _
    (Finset.mem_image.mpr ⟨u, hau ▸ Finset.mem_insert_self _ _, rfl⟩)
  have hA : ∃ x ∈ plane, ∃ y ∈ plane, ell x ≠ ell y := by
    refine ⟨H.map 1 u, ehp, z, eho, ?_⟩
    intro heq
    apply (ne_of_lt klh)
    exact heq.trans hz0
  obtain ⟨F, avB, f8s, cVo⟩ := plane.eBV
    (by simp) (N.bzb hNa hNa3) ell.toLinearMap.toAffineMap
    hA eho
  have csZ (x : C3) : ell (F x) = x.1.1 := by
    have h := f8s x
    change ell (F x) = ell z + x.1.1 at h
    simpa only [hz0, zero_add] using h
  let swap : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := F.symm.trans swap.toAffineEquiv.toContinuousAffineEquiv
  have a5e : A z = 0 := by
    change swap (F.symm z) = 0
    rw [← avB, F.symm_apply_apply, map_zero]
  have hAz : (A z).2 = 0 := congrArg Prod.snd a5e
  have cEz (x : V3) : (A x).1.1 = ell x := by
    change (F.symm x).1.1 = ell x
    simpa only [F.apply_symm_apply] using (csZ (F.symm x)).symm
  have daE (x : V3) (hx : x ∈ edge) : (A x).1 = 0 := by
    apply Prod.ext
    · exact (cEz x).trans (as4 x hx)
    · change (F.symm x).2 = 0
      apply (cVo _).mp
      rw [F.apply_symm_apply]
      apply subset_affineSpan ℝ _
      rw [← hau, Finset.image_insert, rbf]
      exact Finset.mem_insert_of_mem hx
  obtain ⟨r₀, s₀, hrs, ckZ⟩ := Finset.card_eq_two.mp he2
  have hr₀ : r₀ ∈ edge := ckZ.symm ▸ Finset.mem_insert_self _ _
  have hs₀ : s₀ ∈ edge := ckZ.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hAr : A r₀ = (0, (A r₀).2) := Prod.ext (daE r₀ hr₀) rfl
  have hAs : A s₀ = (0, (A s₀).2) := Prod.ext (daE s₀ hs₀) rfl
  obtain ⟨wt, hwt, hsum, hval⟩ := (K.indep heK).e0Y
    brH
  have hmap := Finset.map_affineCombination (s := edge) id wt hsum A.toAffineEquiv.toAffineMap
  simp only [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    id_eq, Function.comp_apply] at hmap
  rw [hval] at hmap
  change A z = ∑ x ∈ edge, wt x • A x at hmap
  have bqz : wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = 0 := by
    have h := congrArg Prod.snd hmap.symm
    rw [ckZ, Finset.sum_pair hrs] at h
    change wt r₀ * (A r₀).2 + wt s₀ * (A s₀).2 = (A z).2 at h
    exact h.trans hAz
  have hwr := hwt r₀ hr₀
  have hws := hwt s₀ hs₀
  have biy : (A r₀).2 ≠ (A s₀).2 := fun h =>
    hrs (A.injective (hAr.trans ((congrArg (fun d : ℝ => ((0 : ℝ × ℝ), d)) h).trans hAs.symm)))
  have mQf : (A r₀).2 ≠ 0 := by
    intro hr0
    have hs0 : (A s₀).2 = 0 := by
      have hprod : wt s₀ * (A s₀).2 = 0 := by simpa only [hr0, mul_zero, zero_add] using bqz
      exact (mul_eq_zero.mp hprod).resolve_left hws.ne'
    exact biy (hr0.trans hs0.symm)
  obtain ⟨r₁, s₁, hr₁, hs₁, mQg, mQh, mQi⟩ :
      ∃ r₁ s₁ : V3, (A r₁).2 < 0 ∧ 0 < (A s₁).2 ∧
        A r₁ = (0, (A r₁).2) ∧ A s₁ = (0, (A s₁).2) ∧ edge = {r₁, s₁} := by
    rcases lt_or_gt_of_ne mQf with hr | hr
    · have hs : 0 < (A s₀).2 := by
        by_contra hn
        have h₁ := mul_neg_of_pos_of_neg hwr hr
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hws.le (not_lt.mp hn)
        linarith
      exact ⟨r₀, s₀, hr, hs, hAr, hAs, ckZ⟩
    · have hs : (A s₀).2 < 0 := by
        by_contra hn
        have h₁ := mul_pos hwr hr
        have h₂ := mul_nonneg hws.le (not_lt.mp hn)
        linarith
      exact ⟨s₀, r₀, hs, hr, hAs, hAr, ckZ.trans (Finset.pair_comm _ _)⟩
  let u' := (A (H.map 1 u)).1
  let v' := (A (H.map 1 v)).1
  let hgt := ContinuousLinearMap.fst ℝ ℝ ℝ
  have hu' : hgt u' < 0 := by change (A (H.map 1 u)).1.1 < 0; rw [cEz]; exact klh
  have hv' : 0 < hgt v' := by change 0 < (A (H.map 1 v)).1.1; rw [cEz]; exact mYQ
  have mQj : u' ≠ 0 := fun h => hu'.ne (by rw [h, map_zero])
  have f8F : v' ≠ 0 := fun h => hv'.ne' (by rw [h, map_zero])
  obtain ⟨Nu, hNu, mQk, iRf⟩ := dXT mQj hr₁ hs₁
    (A (H.map 1 u)).2
  obtain ⟨Nv, hNv, mQl, f8G⟩ := dXT f8F hr₁ hs₁
    (A (H.map 1 v)).2
  have jU (d : V3) (face : Finset V3) (hf : face ∈ K.faces)
      (n8 : insert d edge = face) :
      A '' (H.map 1 '' convexHull ℝ (face : Set V3)) =
        convexHull ℝ ({(0, (A r₁).2), (0, (A s₁).2), A (H.map 1 d)} : Set C3) := by
    rw [hHK.image_convexHull hf]
    rw [← Finset.coe_image]
    change A.toAffineEquiv.toAffineMap ''
      convexHull ℝ (face.image (H.map 1) : Set V3) = _
    rw [A.toAffineEquiv.toAffineMap.image_convexHull]
    change convexHull ℝ (A '' (face.image (H.map 1) : Set V3)) = _
    rw [← n8, Finset.image_insert, rbf, mQi]
    simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [Set.image_insert_eq, Set.image_pair, mQg, mQh]
    dsimp only
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  obtain ⟨axis, mJ, shear, mQm, mQn, ju, iRh, iRi⟩ :=
    hgt.mQo u' v' hu' hv'
  have mQp (x : ℝ × ℝ) :
      ((∃ t : ℝ, 0 ≤ t ∧ x = t • u') ∨ (∃ t : ℝ, 0 ≤ t ∧ x = t • v')) ↔
        (shear x).2 - axis.2 * (shear x).1 = 0 := by
    have b45 : axis.1 = 1 := mJ
    have w8 (y : ℝ × ℝ) : (∃ t : ℝ, y = t • axis) ↔ y.2 - axis.2 * y.1 = 0 := by
      constructor
      · rintro ⟨t, rfl⟩
        change t * axis.2 - axis.2 * (t * axis.1) = 0
        rw [b45]
        ring
      · intro h
        refine ⟨y.1, Prod.ext ?_ ?_⟩
        · change y.1 = y.1 * axis.1
          rw [b45, mul_one]
        · change y.2 = y.1 * axis.2
          linarith
    rw [← w8]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨t * hgt u', iRh t ht⟩
      · exact ⟨t * hgt v', iRi t ht⟩
    · rintro ⟨t, ht⟩
      by_cases ht0 : 0 ≤ t
      · have hquot := div_nonneg ht0 hv'.le
        refine Or.inr ⟨t / hgt v', hquot, shear.injective ?_⟩
        rw [ht, iRi _ hquot, div_mul_cancel₀ _ hv'.ne']
      · have hquot := div_nonneg_of_nonpos (lt_of_not_ge ht0).le hu'.le
        refine Or.inl ⟨t / hgt u', hquot, shear.injective ?_⟩
        rw [ht, iRh _ hquot, div_mul_cancel₀ _ hu'.ne]
  let product := shear.prodCongr (Homeomorph.refl ℝ)
  have ad7 : product.toOpenPartialHomeomorph ∈ jz C3 := by
    have hs : k7 shear univ ∧
        k7 shear.symm univ := mQm
    have hid : k7 (id : ℝ → ℝ) univ :=
      adV (ContinuousAffineMap.id ℝ ℝ) isOpen_univ
    constructor
    · change k7 (Prod.map shear id) univ
      simpa only [univ_prod_univ] using hs.1.prodMap hid
    · change k7 (Prod.map shear.symm id) univ
      simpa only [univ_prod_univ] using hs.2.prodMap hid
  let normalize : C3 ≃ₗ[ℝ] C3 :=
    { toFun := fun x => ((x.1.2 - axis.2 * x.1.1, x.2), x.1.1)
      invFun := fun x => ((x.2, x.1.1 + axis.2 * x.2), x.1.2)
      left_inv := by intro x; ext <;> dsimp <;> ring
      right_inv := by intro x; ext <;> dsimp <;> ring
      map_add' := by intro x y; ext <;> dsimp <;> ring
      map_smul' := by intro r x; ext <;> dsimp <;> ring }
  let B := normalize.toAffineEquiv.toContinuousAffineEquiv
  let cVT := (A.toHomeomorph.trans product).trans B.toHomeomorph
  have ahv (x : V3) :
      cVT x = (( (shear (A x).1).2 - axis.2 * (shear (A x).1).1,
        (A x).2), (shear (A x).1).1) := rfl
  have mQq : cVT z = 0 := by
    rw [ahv, a5e]
    change (((shear (0 : ℝ × ℝ)).2 - axis.2 * (shear 0).1, 0), (shear 0).1) = 0
    rw [mQn]
    change ((0 - axis.2 * 0, (0 : ℝ)), (0 : ℝ)) = ((0, 0), 0)
    simp
  have mQr (x : V3) : (cVT x).2 = ell x :=
    (ju (A x).1).trans (cEz x)
  have mQs : k7 cVT univ := by
    have h := (adV B.toContinuousAffineMap isOpen_univ).comp
      (ad7.1.comp (adV A.toContinuousAffineMap isOpen_univ))
    change k7 (B ∘ product ∘ A)
      ((univ ∩ A ⁻¹' univ) ∩ (product ∘ A) ⁻¹' univ) at h
    change k7 (B ∘ product ∘ A) univ
    simpa only [preimage_univ, inter_univ] using h
  let O := interior J.space ∩ (Q.target ∩ Q.symm ⁻¹' W)
  have hO : IsOpen O := isOpen_interior.inter (Q.symm.isOpen_inter_preimage hW)
  let eht := O ∩ ((H.map 1) '' V ∩ A ⁻¹' (Nu ∩ Nv))
  have bdQ : IsOpen eht := hO.inter
    (((H.map 1).isOpenMap _ hV).inter ((hNu.inter hNv).preimage A.continuous))
  have mQt : z ∈ eht :=
    ⟨⟨hzJ, hJQ (interior_subset hzJ), hzW⟩,
      ⟨z, hzV, rbe⟩, by change A z ∈ Nu ∩ Nv; rw [a5e]; exact ⟨mQk, mQl⟩⟩
  let a8y := cVT.toOpenPartialHomeomorphOfImageEq eht bdQ
    (cVT '' eht) rfl
  have hlocal (x : V3) (hx : x ∈ eht) :
      x ∈ N.space ↔ (a8y x).1.1 = 0 := by
    have hxn := hx.2.1
    obtain ⟨y, hyV, rfl⟩ := hxn
    have hmem : H.map 1 y ∈ N.space ↔ y ∈ K.space := by
      rw [hNs]
      exact (H.map 1).injective.mem_set_image
    rw [hmem, mve y hyV]
    change _ ↔ (cVT (H.map 1 y)).1.1 = 0
    rw [ahv]
    change y ∈ convexHull ℝ (a₁ : Set V3) ∪ convexHull ℝ (b₁ : Set V3) ↔
      (shear (A (H.map 1 y)).1).2 - axis.2 * (shear (A (H.map 1 y)).1).1 = 0
    have adp (face : Finset V3) :
        A (H.map 1 y) ∈ A '' (H.map 1 '' convexHull ℝ (face : Set V3)) ↔
          y ∈ convexHull ℝ (face : Set V3) := by
      rw [A.injective.mem_set_image, (H.map 1).injective.mem_set_image]
    rw [Set.mem_union, ← adp a₁, ← adp b₁,
      jU u a₁ ha₁ hau, jU v b₁ hb₁ hbv]
    have gAd : A (H.map 1 u) = (u', (A (H.map 1 u)).2) := rfl
    have fhB : A (H.map 1 v) = (v', (A (H.map 1 v)).2) := rfl
    rw [gAd, fhB, iRf _ hx.2.2.1, f8G _ hx.2.2.2]
    exact mQp (A (H.map 1 y)).1
  let T := Q.trans (a8y.trans c.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hzT : Q.symm z ∈ T.source := by
    refine ⟨Q.map_target (hJQ (interior_subset hzJ)), ?_, mem_univ _⟩
    change Q (Q.symm z) ∈ eht
    rw [Q.right_inv (hJQ (interior_subset hzJ))]
    exact mQt
  have hvalue (y : s.Carrier) : c (T y) = a8y (Q y) := c.apply_symm_apply _
  have hsource (y : s.Carrier) (hy : y ∈ T.source) :
      y ∈ W ∩ (Q.source ∩ interior (s.projection ⁻¹' R)) := by
    have lU : Q y ∈ O := hy.2.1.1
    have hyW : y ∈ W := by
      have h := lU.2.2
      change Q.symm (Q y) ∈ W at h
      rwa [Q.left_inv hy.1] at h
    exact ⟨hyW, hy.1, (hQU hy.1).2⟩
  refine ⟨T, hzT, ?_, hsource, ?_, ?_, ?_, ?_⟩
  · change c.symm (cVT (Q (Q.symm z))) = 0
    rw [Q.right_inv (hJQ (interior_subset hzJ)), mQq, map_zero]
  · intro k
    apply (amL _).mpr
    have hf := (adV
      c.symm.toContinuousLinearMap.toContinuousAffineMap isOpen_univ).comp
      (mQs.mono a8y.open_source (subset_univ _))
    exact (hf.comp (akn k).1).mono ((s.charts k).symm.trans T).open_source
      (fun x hx => ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, mem_univ _⟩)
  · ext x
    constructor
    · intro hx
      rcases w.aS1.subset (hQw (hsource _ hx).2.1) with hl | hr
      · exact Or.inl ⟨hl, hx⟩
      · exact Or.inr ⟨hr, hx⟩
    · exact fun h => h.elim And.right And.right
  · intro y hy
    rw [hleft y hy.1, hvalue]
    change ell (Q y) = 0 ↔ (cVT (Q y)).2 = 0
    rw [mQr]
  · intro y hy
    have hyJ : Q y ∈ J.space := interior_subset hy.2.1.1.1
    have hright : y ∈ p '' (new.map '' D ∩ w.right.source) ↔ Q y ∈ N.space := by
      rw [hNs, hKs, ← eCG]
      constructor
      · rintro ⟨x, ⟨hxD, hxw⟩, hxy⟩
        refine ⟨⟨x, ⟨hxD, hxw, ?_⟩, ?_⟩, hyJ⟩
        · change w.right x ∈ Q.source
          rw [congrFun w.arF x]
          change p x ∈ Q.source
          rw [hxy]
          exact hy.1
        · change Q (w.right x) = Q y
          rw [congrFun w.arF x]
          exact congrArg Q hxy
      · rintro ⟨⟨x, ⟨hxD, hxT⟩, hxy⟩, _⟩
        refine ⟨x, ⟨hxD, hxT.1⟩, ?_⟩
        have hxQ : w.right x ∈ Q.source := hxT.2
        rw [congrFun w.arF x] at hxQ
        apply Q.injOn hxQ hy.1
        change Q (w.right x) = Q y at hxy
        rw [congrFun w.arF x] at hxy
        exact hxy
    rw [hright, hvalue]
    exact hlocal (Q y) hy.2.1
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Geometry.SimplicialComplex Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qd M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem bny.aa1L
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qd s.Carrier V3)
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
    (edge : Finset V3) (heK : edge ∈ history.sheet.faces) (he2 : edge.card = 2)
    (as4 : ∀ x ∈ edge, (c x).2 = 0)
    (ca4 : ∀ x ∈ edge, (c (H.map 1 x)).2 = 0)
    (p : V3)
    (hp : p ∈ H.map 1 '' intrinsicInterior ℝ (convexHull ℝ (edge : Set V3)))
    (hpJ : p ∈ interior J.space) (hpR : 0 < (c p).1.1)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qd V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, x ∈ B.space ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, (T x).2 = (c x).2 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ci7.subset history.eCK
  have hHK : K.n9 (H.map 1) :=
    fun face n8 ↦ history.fuP face (history.eCK n8)
  have a8c : B = hHK.afc (H.map 1).injective.injOn := by
    ext1
    exact history.f8k.trans (hHK.aq0 _).symm
  have hB : B.faces.Finite := by
    rw [a8c]
    exact hHK.apx (H.map 1).injective.injOn hK
  obtain ⟨z, brH, rfl⟩ := hp
  have hzJ : z ∈ interior J.space := by
    have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (H.map 1).injective hxeq ▸ hx
  have hzR : 0 < (c z).1.1 := (history.khk 1 z) ▸ hpR
  let ell : V3 →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp c.toContinuousLinearMap
  have dYJ : convexHull ℝ (edge : Set V3) ⊆ {x | ell x = 0} :=
    convexHull_min as4 ((convex_singleton (0 : ℝ)).linear_preimage ell.toLinearMap)
  have cUF : (c z).2 = 0 := dYJ (intrinsicInterior_subset brH)
  have eZn : z ∈ K.space := K.convexHull_subset_space heK (intrinsicInterior_subset brH)
  have mPz : history.parameter z ∈ ball (0 : V2) 1 := by
    have hn : history.parameter z ∉ sphere (0 : V2) 1 :=
      fun h ↦ hzR.ne' ((history.fuO z eZn).mpr h)
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.f8i eZn))
      (fun heq ↦ hn (mem_sphere.mpr heq)))
  have f8n : history.parameter z ∈ interior (history.parameter '' K.space) :=
    (mPA data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.fuM
      history.f8i history.fuN history.f8j z eZn hzJ).2
      mPz
  let coord := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let param := coord ∘ history.parameter
  have u7 : K.n9 param := by
    intro face n8
    obtain ⟨A, hA⟩ := history.bYV face n8
    exact ⟨coord.toContinuousLinearMap.toContinuousAffineMap.comp A,
      fun x hx ↦ congrArg coord (hA hx)⟩
  have dYK : InjOn param K.space :=
    coord.injective.comp_injOn history.c49
  have mPB : param z ∈ interior (param '' K.space) := by
    have h := coord.toHomeomorph.image_interior (history.parameter '' K.space)
    change coord '' interior (history.parameter '' K.space) =
      interior (coord '' (history.parameter '' K.space)) at h
    have hm := mem_image_of_mem coord f8n
    rw [h] at hm
    simpa only [param, image_image, Function.comp_def] using hm
  obtain ⟨mo, abH⟩ :=
    data.q0u step a w c Q J K hJQ akn hQzero
      history.fuM adH hbad z eZn hzJ hzR cUF
  have heB : edge.image (H.map 1) ∈ B.faces := by
    rw [a8c]
    exact (hHK.aNm (H.map 1).injective.injOn
      (K.subset_space heK)).mpr heK
  have cc5 : H.map 1 z ∈ convexHull ℝ (edge.image (H.map 1) : Set V3) := by
    rw [Finset.coe_image, ← hHK.image_convexHull heK]
    exact mem_image_of_mem (H.map 1) (intrinsicInterior_subset brH)
  have f8o : H.map 1 z ∈
      intrinsicInterior ℝ (convexHull ℝ (edge.image (H.map 1) : Set V3)) := by
    obtain ⟨face, n8, a7e⟩ := B.aYl hB
      (B.convexHull_subset_space heB cc5)
    have hsub := B.aIr n8 heB a7e cc5
    obtain ⟨f8p, e2j, rfl⟩ := history.f8k.subset n8
    have a9M : z ∈ convexHull ℝ (f8p : Set V3) := by
      have hm := intrinsicInterior_subset a7e
      rw [Finset.coe_image, ← hHK.image_convexHull e2j] at hm
      exact (H.map 1).injective.mem_set_image.mp hm
    have fCK := K.aIr heK e2j brH a9M
    have heq := Finset.Subset.antisymm hsub (Finset.image_subset_image fCK)
    exact heq ▸ a7e
  exact khr K B hK (H.map 1) hHK (H.map 1).injective
    a8c param u7 dYK edge heK he2 ell as4 ca4 z brH mPB
    mo abH
    (fun x hx hn ↦ history.mPi x (history.eCK hx) hn 1)
    (H.map 1 z) f8o O hO hpO
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology unitInterval
open PoincareMT.aY.dO
namespace Geometry.aaU
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "C3" => ((ℝ × ℝ) × ℝ)
local notation "D" => closedBall (0 : V2) 1
variable {M ι : Type*} [Qb M]
  {e : ι → Qd M V3} {S : SimplicialComplex ℝ V2}
  {f : V2 → M} {r : M → ℝ} {C : Set M}
set_option maxHeartbeats 800000 in
theorem bny.aa1W
    {s t : Stage e S f r C} (step : Step s t) {R wS : Set M}
    {base : wS} {aEH : Subgroup (FundamentalGroup wS base)}
    {old : aSq t R wS base aEH}
    (data : bny step old)
    (a : D) (w : a3z (step.projection ∘ step.inclusion))
    (c : V3 ≃L[ℝ] C3) (Q : Qd s.Carrier V3)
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
    (p : V3) (hpB : p ∈ B.vertices) (hpJ : p ∈ interior J.space)
    (hpR : 0 < (c p).1.1) (hpzero : (c p).2 = 0)
    (O : Set V3) (hO : IsOpen O) (hpO : p ∈ O) :
    ∃ T : Qd V3 C3,
      p ∈ T.source ∧ T.source ⊆ O ∧ T p = 0 ∧
      k7 T T.source ∧
      (∀ x ∈ T.source, (c x).2 = 0 ↔ (T x).1.1 = 0) ∧
      ∀ x ∈ T.source, x ∈ B.space ↔ (T x).2 = 0 := by
  classical
  let K := history.sheet
  have hK : K.faces.Finite := history.ci7.subset history.eCK
  have hHK : K.n9 (H.map 1) :=
    fun face n8 => history.fuP face (history.eCK n8)
  have a8c : B = hHK.afc (H.map 1).injective.injOn := by
    ext1
    exact history.f8k.trans (hHK.aq0 _).symm
  have mPL : B.vertices = H.map 1 '' K.vertices := by
    rw [a8c]
    exact hHK.aTS _
  obtain ⟨v, hvK, rfl⟩ := mPL.subset hpB
  have hvJ : v ∈ interior J.space := by
    have hi := ((H.map 1).image_interior J.space).trans (congrArg interior (H.carrier 1))
    obtain ⟨x, hx, hxeq⟩ := hi.symm.subset hpJ
    exact (H.map 1).injective hxeq ▸ hx
  have hvR : 0 < (c v).1.1 := (history.khk 1 v) ▸ hpR
  have aom : (c v).2 = 0 := by
    have hs : ({v} : Finset V3) ∈ K.faces := hvK
    exact history.ehi {v} hs (by simpa using hpzero) v (by simp)
  have f7r : v ∈ K.space := K.vertices_subset_space hvK
  have mPz : history.parameter v ∈ ball (0 : V2) 1 := by
    have hn : history.parameter v ∉ sphere (0 : V2) 1 :=
      fun h => hvR.ne' ((history.fuO v f7r).mpr h)
    exact mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp (history.f8i f7r))
      (fun heq => hn (mem_sphere.mpr heq)))
  have f8n : history.parameter v ∈ interior (history.parameter '' K.space) :=
    (mPA data.initial.map
      (continuousOn_iff_continuous_domRestrict.mpr data.initial.embedding.continuous)
      (w.right.trans Q) K.space J.space history.parameter history.fuM
      history.f8i history.fuN history.f8j v f7r hvJ).2
      mPz
  obtain ⟨n, P, hPi, hP, hPs⟩ := aa1X K hK
    history.bYV history.c49 hvK f8n
  obtain ⟨aUI, hpos, hneg⟩ := data.aa1e step a w c Q J K
    hJQ akn hQzero history.fuM adH hbad hK v hvK hvJ hvR aom
  let A := history.fuP.afc (H.map 1).injective.injOn
  have hA : A.faces.Finite := history.fuP.apx
    (H.map 1).injective.injOn history.ci7
  have hAs : A.space = J.space := by
    rw [history.fuP.akX, history.q0I.aaN]
    exact H.carrier 1
  have hBA : B ≤ A := by
    intro face n8
    obtain ⟨g, hg, rfl⟩ := history.f8k.subset n8
    exact (history.fuP.aq0 _).symm.subset
      ⟨g, history.eCK hg, rfl⟩
  have ace : (B.link (H.map 1 v)).space = H.map 1 '' (K.link v).space := by
    rw [a8c]
    exact hHK.blI (H.map 1).injective.injOn hvK
  exact khv K B A hK hA hBA (H.map 1) hHK
    (H.map 1).injective v hpB (hAs.symm ▸ hpJ) ace c hpzero P hP hPi hPs
    aUI hpos hneg
    (fun x hx hn => history.mPi x (history.eCK hx) hn 1)
    O hO hpO
end Geometry.aaU
end
section
set_option backward.isDefEq.respectTransparency true
open Set Metric Geometry aoI
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "B" => frontier (aqr 1)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (0 : ℝ) (1/8)
local notation "T" => (norm : V3 → ℝ) ⁻¹' Icc (7/8) 1
theorem iNe
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qd X V3} {U : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X)) :
    IsCompact U ∧
      (∀ z : (B ×ˢ I : Set (P3 × ℝ)),
        σ z ∈ interior U ↔ 0 < (z : P3 × ℝ).2 ∧ (z : P3 × ℝ).2 < 1) ∧
      frontier U = σ '' (B ×ˢ ({0,1} : Set ℝ)) := by
  have hpair : c8 P3 (aqr 1) B := by
    rw [fsS (Or.inl rfl)]
    exact eBN (Or.inl rfl)
  obtain ⟨C,hC,hCb⟩ := hpair.aXz
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod]) : P3 ≃L[ℝ] V3)
  have fQ6 (x : aqr 1) : (x : P3) ∈ B ↔ (C x : V3) ∈ Sphere := by
    simpa only [frontier_closedBall _ one_ne_zero] using hCb x
  obtain ⟨KS,hKS,mNQ⟩ := a2d (ι := Fin 3)
  let Q := C.aqz hpair.1 sphere_subset_closedBall fQ6
  have hQ : Q.f8 := hC.eBy
    hpair.1 sphere_subset_closedBall fQ6 KS hKS mNQ
  have mNR := hQ
  obtain ⟨_,⟨L,hL,hLs,_⟩,_⟩ := mNR
  change L.space = B at hLs
  let qH : Sphere ≃ₜ L.space := Q.symm.trans (Homeomorph.setCongr hLs.symm)
  have hqH : qH.f8 := hQ.symm.setCongr rfl hLs.symm
  have qZM : σ '' (B ×ˢ I) = U := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      rw [aBp ⟨z,hz⟩]
      exact (H.symm ⟨z,hz⟩).property
    · intro x hx
      exact ⟨H ⟨x,hx⟩,(H ⟨x,hx⟩).property,
        (aBp _).trans (congrArg Subtype.val (H.symm_apply_apply _))⟩
  have aaYt : Topology.IsEmbedding (fun z : (B ×ˢ I : Set (P3 × ℝ)) => σ z) := by
    have heq : (fun z : (B ×ˢ I : Set (P3 × ℝ)) => σ z) =
        (fun z => (H.symm z : X)) := funext aBp
    rw [heq]
    exact Topology.IsEmbedding.subtypeVal.comp H.symm.isEmbedding
  obtain ⟨S,hS,_,mNS,_⟩ := f6l
  have hc : e5 e σ (L.space ×ˢ I) := by simpa only [hLs] using hσ
  have hci : Topology.IsEmbedding (fun z : (L.space ×ˢ I : Set (P3 × ℝ)) => σ z) := by
    exact aaYt.comp (Homeomorph.setCongr (congrArg (fun A => A ×ˢ I) hLs)).isEmbedding
  obtain ⟨f,hf,hfi,aNM,aeh⟩ := kc4 L σ hc hci qH hqH S hS
    (show (0 : ℝ) < 1 by norm_num) (le_refl 1)
  have hfU : f '' T = U := by simpa only [hLs,qZM] using aNM
  have hTeq : T = closedBall (0 : V3) 1 ∩ (ball (0 : V3) (7/8))ᶜ := by
    ext x
    simp only [mem_preimage,mem_Icc,mem_inter_iff,mem_compl_iff,
      mem_closedBall,mem_ball,dist_zero_right,not_lt]
    tauto
  have ctR : IsCompact T := by
    rw [hTeq]
    exact (isCompact_closedBall (0 : V3) 1).inter_right isOpen_ball.isClosed_compl
  have hTi (x : V3) : x ∈ interior T ↔ 7/8 < ‖x‖ ∧ ‖x‖ < 1 := by
    rw [hTeq,interior_inter,interior_closedBall _ one_ne_zero,interior_compl,
      closure_ball _ (by norm_num : (7/8 : ℝ) ≠ 0)]
    simp only [mem_inter_iff,mem_compl_iff,mem_closedBall,mem_ball,dist_zero_right,not_le]
    tauto
  let : CompactSpace T := isCompact_iff_compactSpace.mp ctR
  have hfemb : Topology.IsEmbedding (fun x : T => f x) :=
    (hf.continuousOn.domRestrict.isClosedEmbedding
      (fun x y h => Subtype.ext (hfi x.property y.property h))).isEmbedding
  have eVt : IsCompact U := by
    rw [←hfU]
    exact ctR.image_of_continuousOn hf.continuousOn
  have hinterior (z : (B ×ˢ I : Set (P3 × ℝ))) :
      σ z ∈ interior U ↔ 0 < (z : P3 × ℝ).2 ∧ (z : P3 × ℝ).2 < 1 := by
    let base : L.space := ⟨(z : P3 × ℝ).1,hLs.symm.subset z.property.1⟩
    let v : (Sphere ×ˢ J : Set (V3 × ℝ)) :=
      ⟨((qH.symm base : V3),(z : P3 × ℝ).2/8),
        (qH.symm base).property,by linarith [z.property.2.1],by linarith [z.property.2.2]⟩
    have ht : 8 * (1 : ℝ) * ((z : P3 × ℝ).2/8) = (z : P3 × ℝ).2 := by ring
    have hvalue : f (S v) = σ z := by
      rw [aeh]
      change σ ((qH (qH.symm base) : P3),8*1*((z : P3 × ℝ).2/8)) = σ z
      rw [qH.apply_symm_apply,ht]
    have hi := hf.f6y rfl hfemb (S v)
    rw [hfU,hvalue,hTi,mNS] at hi
    change (σ z ∈ interior U ↔ 7/8 < 1-(z : P3 × ℝ).2/8 ∧
      1-(z : P3 × ℝ).2/8 < 1) at hi
    exact hi.trans (by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith)
  refine ⟨eVt,hinterior,?_⟩
  ext x
  constructor
  · intro hx
    have hxU : x ∈ U := eVt.isClosed.frontier_subset hx
    let z := H ⟨x,hxU⟩
    have aB0 : σ z = x := (aBp z).trans
      (congrArg Subtype.val (H.symm_apply_apply ⟨x,hxU⟩))
    have bi6 : ¬ (0 < (z : P3 × ℝ).2 ∧ (z : P3 × ℝ).2 < 1) := by
      intro hz
      exact hx.2 (aB0 ▸ (hinterior z).mpr hz)
    refine ⟨z,⟨z.property.1,?_⟩,aB0⟩
    change (z : P3 × ℝ).2 = 0 ∨ (z : P3 × ℝ).2 = 1
    rcases le_or_gt (z : P3 × ℝ).2 0 with h | h
    · exact Or.inl (le_antisymm h z.property.2.1)
    · exact Or.inr (le_antisymm z.property.2.2 (le_of_not_gt (fun h' => bi6 ⟨h,h'⟩)))
  · rintro ⟨z,⟨hzB,hzt⟩,rfl⟩
    have ht : z.2 = 0 ∨ z.2 = 1 := hzt
    have hz : z ∈ B ×ˢ I := ⟨hzB,by rcases ht with h | h <;> rw [h] <;> norm_num⟩
    rw [frontier,eVt.isClosed.closure_eq]
    refine ⟨qZM.subset ⟨z,hz,rfl⟩,?_⟩
    intro hi
    have h := (hinterior ⟨z,hz⟩).mp hi
    rcases ht with ht | ht <;> dsimp at h <;> linarith [h.1,h.2]
theorem aaYm
    {X ι : Type*} [Qb X] [T2Space X]
    {e : ι → Qd X V3} {U : Set X}
    (H : U ≃ₜ (B ×ˢ I : Set (P3 × ℝ))) (σ : P3 × ℝ → X)
    (hσ : e5 e σ (B ×ˢ I))
    (aBp : ∀ z : (B ×ˢ I : Set (P3 × ℝ)), σ z = (H.symm z : X))
    (S : Bool → Set X) (hSU : ∀ s, S s ⊆ U)
    (hmark : ∀ s (x : U), (x : X) ∈ S s ↔
      (H x : P3 × ℝ).2 = if s then (1 : ℝ) else 0) :
    IsCompact U ∧ frontier U = S false ∪ S true := by
  obtain ⟨hU,_,cW⟩ := iNe H σ hσ aBp
  refine ⟨hU,?_⟩
  rw [cW]
  ext x
  constructor
  · rintro ⟨z,⟨hzB,hzt⟩,rfl⟩
    have ht : z.2 = 0 ∨ z.2 = 1 := hzt
    have hz : z ∈ B ×ˢ I := ⟨hzB,by rcases ht with h | h <;> rw [h] <;> norm_num⟩
    have hσU : σ z ∈ U := (aBp ⟨z,hz⟩).symm ▸ (H.symm ⟨z,hz⟩).property
    have hHσ : H ⟨σ z,hσU⟩ = ⟨z,hz⟩ := by
      have hsub : (⟨σ z,hσU⟩ : U) = H.symm ⟨z,hz⟩ := Subtype.ext (aBp ⟨z,hz⟩)
      rw [hsub,H.apply_symm_apply]
    rcases ht with ht | ht
    · exact Or.inl ((hmark false ⟨σ z,hσU⟩).mpr (by simpa [hHσ] using ht))
    · exact Or.inr ((hmark true ⟨σ z,hσU⟩).mpr (by simpa [hHσ] using ht))
  · intro hx
    have kH (s : Bool) (hxs : x ∈ S s) : x ∈ σ '' (B ×ˢ ({0,1} : Set ℝ)) := by
      let y : U := ⟨x,hSU s hxs⟩
      have ht := (hmark s y).mp hxs
      refine ⟨H y,⟨(H y).property.1,?_⟩,
        (aBp _).trans (congrArg Subtype.val (H.symm_apply_apply y))⟩
      change (H y : P3 × ℝ).2 = 0 ∨ (H y : P3 × ℝ).2 = 1
      rw [ht]
      cases s <;> simp
    exact hx.elim (kH false) (kH true)
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P2" => (ℝ × ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
local notation "Sphere" => sphere (0 : V3) 1
local notation "Annulus" => m9 8 1
local notation "I" => Icc (0 : ℝ) 1
theorem qVW
    {rE : Set V3} (c : Annulus ≃ₜ rE) (hc : c.f8)
    (sW : rE ⊆ Sphere) (p : Sphere) (hp : (p : V3) ∉ rE) :
    ∃ (k q : Bool → Set V3) (C : Bool → Set (V3 × ℝ)),
      (∀ b, q b = (fun z : Annulus => (c z : V3)) ''
        {z | depth 8 z = if b then 1 else -1}) ∧
      (∀ b, c8 P2 (k b) (q b) ∧ k b ⊆ Sphere ∧
        k b ∩ rE = q b) ∧
      Disjoint (k true) (k false) ∧ (k true ∪ k false) ∪ rE = Sphere ∧
      ∀ b,
        let A := Sphere \ (k b \ q b)
        c8 P2 A (q b) ∧ k (!b) ∪ rE = A ∧
        C b = ((q b ×ˢ I) ∪ (A ×ˢ ({0, 1} : Set ℝ))) \
          ((A ×ˢ {(1 : ℝ)}) \ (q b ×ˢ {(1 : ℝ)})) ∧
        c8 P2 (C b) (q b ×ˢ {(1 : ℝ)}) ∧
        c8 P2 (k (!b) ×ˢ {(1 : ℝ)}) (q (!b) ×ˢ {(1 : ℝ)}) ∧
        c8 P3 (A ×ˢ I)
          ((rE ×ˢ {(1 : ℝ)}) ∪ (C b ∪ (k (!b) ×ˢ {(1 : ℝ)}))) ∧
        C b ∩ (rE ×ˢ {(1 : ℝ)}) = q b ×ˢ {(1 : ℝ)} ∧
        (k (!b) ×ˢ {(1 : ℝ)}) ∩ (rE ×ˢ {(1 : ℝ)}) = q (!b) ×ˢ {(1 : ℝ)} ∧
        Disjoint (k (!b) ×ˢ {(1 : ℝ)}) (C b) := by
  classical
  obtain ⟨k,hk,hdis,hcover⟩ := mFj c hc sW p hp
  let q := fun b : Bool => (fun z : Annulus => (c z : V3)) ''
    {z | depth 8 z = if b then 1 else -1}
  have aKY (b : Bool) : Disjoint (k b) (k (!b)) := by
    cases b
    · exact hdis.symm
    · exact hdis
  have bGH (b : Bool) : q b ⊆ rE := by
    dsimp only [q]
    rw [← (hk b).2.2]
    exact inter_subset_right
  have hA (b : Bool) : c8 P2 (Sphere \ (k b \ q b)) (q b) := by
    obtain ⟨K,hK,hKS⟩ := a2d (ι := Fin 3)
    have cW : Sphere = frontier (closedBall (0 : V3) 1) :=
      (frontier_closedBall _ one_ne_zero).symm
    obtain ⟨x,hx,_⟩ := (hk (!b)).1.sdiff_nonempty
    have hout : (frontier (closedBall (0 : V3) 1) \ k b).Nonempty :=
      ⟨x,cW.subset ((hk (!b)).2.1 hx),
        fun h => disjoint_left.mp (aKY b) h hx⟩
    have h := K.gRf hK
      (isCompact_closedBall (0 : V3) 1) (convex_closedBall (0 : V3) 1)
      ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩
      (hKS.trans cW) (by simp) (hk b).1 ((hk b).2.1.trans cW.subset) hout
    rwa [← cW] at h
  have aH8 (b : Bool) : k (!b) ∪ rE = Sphere \ (k b \ q b) := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact ⟨(hk (!b)).2.1 hx,fun h => disjoint_left.mp (aKY b) h.1 hx⟩
      · exact ⟨sW hx,fun h => h.2 ((hk b).2.2.subset ⟨h.1,hx⟩)⟩
    · rintro x ⟨hxS,hx⟩
      have bci := hcover.symm.subset hxS
      by_cases hxb : x ∈ k b
      · exact Or.inr (bGH b (by by_contra hn; exact hx ⟨hxb,hn⟩))
      · cases b <;> simp only [Bool.not_false,Bool.not_true,mem_union] at bci ⊢ <;> tauto
  have bJL (b : Bool) := (hA b).aaZn (hk (!b)).1
    (aH8 b) (hk (!b)).2.2 (bGH b)
    ((aKY b).mono_left (hk b).1.1)
  choose C aLJ hC htop hprod nZ mN6 dXN using bJL
  exact ⟨k,q,C,fun _ => rfl,hk,hdis,hcover,
    fun b => ⟨hA b,aH8 b,aLJ b,hC b,htop b,hprod b,nZ b,mN6 b,dXN b⟩⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Topology
namespace PoincareMT.aY
theorem aaAA
    {X : Type*} [Qb X] (U V : Set X) (hVU : V ⊆ U)
    (F : C(unitInterval × U, U)) (hF0 : ∀x, F (0,x) = x)
    (hF1 : ∀x, (F (1,x) : X) ∈ V) (x : U) :
    ∃ (s : C(connectedComponentIn U x,connectedComponentIn V (F (1,x) : X)))
      (i : C(connectedComponentIn V (F (1,x) : X),connectedComponentIn U x)),
      (∀y,(s y : X) = F (1,⟨y,connectedComponentIn_subset _ _ y.property⟩)) ∧
      (∀y,(i y : X) = y) ∧ (i.comp s).Homotopic (ContinuousMap.id _) := by
  have abf (t : unitInterval) (y : U) :
      (F (t,y) : X) ∈ connectedComponentIn U y := by
    let p : unitInterval → X := fun t => F (t,y)
    have hp : Qn p := continuous_subtype_val.comp
      (F.continuous.comp (continuous_id.prodMk continuous_const))
    exact (isConnected_range hp).isPreconnected.subset_connectedComponentIn
      (show (y : X) ∈ range p from ⟨0,congrArg Subtype.val (hF0 y)⟩)
      (show range p ⊆ U by rintro _ ⟨t,rfl⟩; exact (F (t,y)).property) ⟨t,rfl⟩
  let CU := connectedComponentIn U (x : X)
  let : Qo CU := isConnected_iff_connectedSpace.mp
    (isConnected_connectedComponentIn_iff.mpr x.property)
  let f : C(CU,X) := ⟨fun y => F (1,⟨y,connectedComponentIn_subset _ _ y.property⟩),
    continuous_subtype_val.comp (F.continuous.comp
      (continuous_const.prodMk (continuous_subtype_val.subtype_mk _)))⟩
  have hmap : range f ⊆ connectedComponentIn V (F (1,x) : X) :=
    (isConnected_range f.continuous).isPreconnected.subset_connectedComponentIn
      ⟨⟨x,mem_connectedComponentIn x.property⟩,rfl⟩
      (by rintro _ ⟨y,rfl⟩; exact hF1 _)
  let s : C(CU,connectedComponentIn V (F (1,x) : X)) :=
    ⟨fun y => ⟨f y,hmap (mem_range_self y)⟩,f.continuous.subtype_mk _⟩
  have hsub : connectedComponentIn V (F (1,x) : X) ⊆ CU := by
    have hh := connectedComponentIn_mono (F (1,x) : X) hVU
    rwa [← connectedComponentIn_eq (abf 1 x)] at hh
  let i : C(connectedComponentIn V (F (1,x) : X),CU) :=
    ⟨Set.inclusion hsub,continuous_inclusion _⟩
  have b8U (t : unitInterval) (y : CU) :
      (F (t,⟨y,connectedComponentIn_subset _ _ y.property⟩) : X) ∈ CU := by
    have hh := abf t ⟨y,connectedComponentIn_subset _ _ y.property⟩
    rwa [← connectedComponentIn_eq y.property] at hh
  have H : (ContinuousMap.id CU).Homotopy (i.comp s) :=
    { toFun := fun z => ⟨F (z.1,⟨z.2,connectedComponentIn_subset _ _ z.2.property⟩),b8U z.1 z.2⟩
      continuous_toFun := (continuous_subtype_val.comp (F.continuous.comp
        (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _
      map_zero_left := fun y => Subtype.ext (congrArg (fun z : U => (z : X))
        (hF0 ⟨y,connectedComponentIn_subset _ _ y.property⟩))
      map_one_left := fun _ => rfl }
  exact ⟨s,i,fun _ => rfl,fun _ => rfl,⟨H.symm⟩⟩
end PoincareMT.aY
end
section
set_option backward.isDefEq.respectTransparency true
universe u
namespace PoincareMT.aY.a2b
variable {V I X : Type u} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  [Qb X] [Qo X]
theorem aaBm (ends : I → Bool → V) (q : C(X, carrier ends)) :
    Nonempty V := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rcases (q x).property with ⟨v, _⟩ | hi
  · exact ⟨v⟩
  · obtain ⟨i, _⟩ := Set.mem_iUnion.mp hi
    exact ⟨ends i false⟩
theorem aaAn (ends : I → Bool → V)
    (q : C(X, carrier ends))
    (hq : ∀ v, ∃ x, (q x : Ambient V I) = vertex v) :
    Module.finrank (ZMod 2) (LinearMap.ker (ccY (K := ZMod 2) ends)) +
      Fintype.card V = Fintype.card I + 1 := by
  let := aaBm ends q
  exact aazy ends (aamK ends q hq)
end PoincareMT.aY.a2b
end
section
open Set CategoryTheory Limits HomologicalComplex AlgebraicTopology
universe u
namespace PoincareMT.aY.a2b
open a3x
theorem aaAg
    {X I : Type u} [Qb X] [Fintype I] [DecidableEq I]
    (R Q : Set X) (hQR : Q ⊆ R) [Fintype (ConnectedComponents Q)]
    [DecidableEq (ConnectedComponents Q)]
    (D : ConnectedComponents Q → Set X)
    (adD : ∀ x : Q, D (ConnectedComponents.mk x) = connectedComponentIn Q x)
    (ends : I → Bool → ConnectedComponents Q) (q : C(R, carrier ends))
    (hq : ∀ v (x : R), (x : X) ∈ D v → (q x : Ambient (ConnectedComponents Q) I) = vertex v)
    (n : ℕ) (hn : n ≠ 0) :
    a9A (⟨Set.inclusion hQR, continuous_inclusion _⟩ : C(Q, R)) n ≫
      a9A q n = 0 := by
  let j : C(Q, R) := ⟨Set.inclusion hQR, continuous_inclusion _⟩
  let vmap : ConnectedComponents Q → carrier ends := fun v => ⟨vertex v, fsA ends v⟩
  have hv (x : Q) : vmap (ConnectedComponents.mk x) = q (j x) := by
    apply Subtype.ext
    apply Eq.symm
    apply hq
    rw [adD x]
    exact mem_connectedComponentIn x.property
  have hc : Qn vmap := by
    apply ConnectedComponents.isQuotientMap_coe.continuous_iff.mpr
    have he : vmap ∘ ConnectedComponents.mk = q ∘ j := funext hv
    rw [he]
    exact q.continuous.comp j.continuous
  let v : C(ConnectedComponents Q, carrier ends) := ⟨vmap, hc⟩
  let p : C(Q, ConnectedComponents Q) := ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩
  have hf : q.comp j = v.comp p := ContinuousMap.ext (fun x => (hv x).symm)
  have hz : IsZero (homology (ConnectedComponents Q) n) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} (ZMod 2)) n coefficient (TopCat.of (ConnectedComponents Q)) hn
  have he : a9A j n ≫ a9A q n =
      a9A p n ≫ a9A v n := by
    calc
      _ = a9A (q.comp j) n := by
        unfold a9A f6N
        rw [← homologyMap_comp, ← CategoryTheory.Functor.map_comp]
        rfl
      _ = a9A (v.comp p) n := congrArg (fun f => a9A f n) hf
      _ = _ := by
        unfold a9A f6N
        rw [← homologyMap_comp, ← CategoryTheory.Functor.map_comp]
        rfl
  change a9A j n ≫ a9A q n = 0
  rw [he, hz.eq_of_src (a9A v n) 0, comp_zero]
end PoincareMT.aY.a2b
end
section
set_option backward.isDefEq.respectTransparency true
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "P3" => ((ℝ × ℝ) × ℝ)
theorem qO8
    {X : Type*} [Qb X]
    (Q : Qd X V3) (H : X ≃ₜ X)
    {S t W : Set X} {T : Set V3} (G : SimplicialComplex ℝ V3)
    (hGQ : G.space ⊆ Q.target)
    (aar : Q.symm '' G.space = S ∩ t)
    (hW : IsOpen W) (htW : t ⊆ W) (hfix : EqOn H id W)
    (mD : ∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qd V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0) :
    Q.symm '' G.space = (H '' S) ∩ t ∧
    ∀ w ∈ G.space ∩ intrinsicInterior ℝ T,
      ∀ O : Set V3, IsOpen O → w ∈ O →
        ∃ B : Qd V3 P3,
          w ∈ B.source ∧ B.source ⊆ O ∧ B w = 0 ∧
          k7 B B.source ∧
          k7 B.symm B.target ∧
          (∀ x ∈ B.source, Q.symm x ∈ H '' S ↔ (B x).2 = 0) ∧
          ∀ x ∈ B.source, x ∈ T ↔ (B x).1.1 = 0 := by
  have hmem {x : X} (hx : x ∈ W) : x ∈ H '' S ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := H.injective (hyx.trans (hfix hx).symm)
      exact hyx' ▸ hy
    · exact fun hxS => ⟨x, hxS, hfix hx⟩
  refine ⟨?_, ?_⟩
  · rw [aar]
    ext x
    exact and_congr_left (fun hxt => (hmem (htW hxt)).symm)
  · intro w hw O hO hwO
    let V := Q.target ∩ Q.symm ⁻¹' W
    have hV : IsOpen V := Q.symm.isOpen_inter_preimage hW
    have hwV : w ∈ V := ⟨hGQ hw.1,
      htW (aar.subset ⟨w, hw.1, rfl⟩).2⟩
    obtain ⟨B, hwB, hBO, hBw, hB, aVs, hBS, hBT⟩ :=
      mD w hw (O ∩ V) (hO.inter hV) ⟨hwO, hwV⟩
    exact ⟨B, hwB, hBO.trans inter_subset_left, hBw, hB, aVs,
      fun x hx => (hmem (hBO hx).2.2).trans (hBS x hx), hBT⟩
end PoincareMT.aY
end
