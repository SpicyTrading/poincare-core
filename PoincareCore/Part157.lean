/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import PoincareCore.Part153
import PoincareCore.Part152
import PoincareCore.Part151
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => ChartedSpace
local notation:max "Qd" => TangentSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => IsCompact
local notation:max "Qh" => ContDiffAt
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => HasDerivAt
local notation:max "Qk" => MeasurableSpace
local notation:max "Ql" => ContMDiffAt
local notation:max "Qm" => PreconnectedSpace
local notation:max "Qn" => IsContinuousRiemannianBundle
local notation:max "Qo" => ContDiffOn
local notation:max "Qp" => NormedAddCommGroup
local notation:max "Qq" => ContMDiff
local notation:max "Qr" => BorelSpace
local notation:max "Qs" => MDifferentiableAt
local notation:max "Qt" => ContDiff
local notation:max "Qu" => PartialDiffeomorph
local notation:max "Qv" => OpenPartialHomeomorph
local notation:max "Qw" => EMetricSpace
local notation:max "Qx" => Continuous
local notation:max "Qy" => NormedSpace
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
namespace PoincareMT.je
open nD
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private noncomputable def fni (i l : Fin 3) :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l)).comp
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ i))
theorem pHt {g : RiemannianMetric 3 E}
    (N : d9 g) (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {K : Set E} (hK : Qg K) (hNK : N.carrier ⊆ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : E → E →L[ℝ] E →L[ℝ] ℝ,
      (∀ x ∈ N.carrier, Qh ℝ ∞ T x) →
      ∀ rho : ℝ, 0 ≤ rho →
      (∀ x ∈ N.carrier, ∀ j ≤ m, ‖iteratedFDeriv ℝ j T x‖ ≤ rho) →
      ∀ (q : aZ) (z : ℝ), z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y => vh
          (fun w v v' => T (N.cO w)
            (mfderiv Ic (𝓡 3) N.cO w v)
            (mfderiv Ic (𝓡 3) N.cO w v'))
          (chartAt E₂ q) y i l) (0, z)‖ ≤ C * rho := by
  classical
  obtain ⟨D, hD, bfd⟩ := Proofs.je.ivW
    N m hm (0 : E) hK (by simp)
  have hmap (q : aZ) (z : ℝ)
      (hz : z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (j : ℕ) (hj : j ≤ m + 1) :
      ‖iteratedFDeriv ℝ j (N.bhF q z) 0‖ ≤ D := by
    simpa only [extChartAt_self_eq, modelWithCornersSelf_coe, Function.id_comp] using
      bfd q z hz (by simp)
        (by simpa [extChartAt_self_eq] using hNK (N.a4z hz)) j hj
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs («E» := E) (F := E) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let E0 : ℝ := ∑ il : Fin 3 × Fin 3, ‖fni il.1 il.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  let C0 := E0 * B0 * L0 ^ m
  have hC0 : 0 ≤ C0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  refine ⟨C0 + 1, by positivity, ?_⟩
  intro T hT rho jD nQ q z hz j hj i l
  let f := N.bhF q z
  have hf0 : f 0 = N.cO (q, z) :=
    congrArg N.cO (dT5 q z)
  have hcenter : f 0 ∈ N.carrier := hf0 ▸ N.a4z hz
  have hf : Qh ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (N.cnp q z (by simpa using hz))
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let P := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hP : Qh ℝ ∞ P 0 := hf.ewk (hT _ hcenter)
  have b0y : ‖iteratedFDeriv ℝ j P 0‖ ≤ B j' * rho :=
    hbound j' f T 0 hf (hT _ hcenter) (fun r hr => hmap q z hz r (by omega))
      rho jD (fun r hr => nQ _ hcenter r (hr.trans hj))
  let F0 : n6 → ℝ := fun y => vh
    (fun w v v' => T (N.cO w)
      (mfderiv Ic (𝓡 3) N.cO w v)
      (mfderiv Ic (𝓡 3) N.cO w v')) (chartAt E₂ q) y i l
  have heq : (fun x : E => F0 (a4y x + (0, z)))
      =ᶠ[𝓝 (0 : E)] (fni i l) ∘ P := by
    have hc : ContinuousAt (fun x : E => x 2 + z) 0 :=
      ((EuclideanSpace.proj 2 : E →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
    filter_upwards [hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hz))]
      with x hx
    have h := N.eTS (fun y v w => T y v w) q z hx i l
    simp only [mfderiv_eq_fderiv] at h
    convert h using 1
    simp [fni, P, f, ContinuousLinearMap.bilinearComp_apply]
    rfl
  have hscalar := (fni i l).contDiff.contDiffAt.comp 0 hP
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖fni i l‖ ≤ E0 :=
    Finset.single_le_sum (fun il _ => norm_nonneg (fni il.1 il.2))
      (Finset.mem_univ (i, l))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E => F0 (a4y x + (0, z))) 0‖ ≤ E0 * B0 * rho := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖fni i l‖ * ‖iteratedFDeriv ℝ j P 0‖ :=
        (fni i l).norm_iteratedFDeriv_comp_left hP (by exact_mod_cast le_top)
      _ ≤ E0 * (B j' * rho) := mul_le_mul hE b0y (norm_nonneg _) hE0
      _ ≤ E0 * (B0 * rho) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jD) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E => F0 (a4y x + (0, z))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 z j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * rho) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = C0 * rho := by dsimp only [C0]; ring
    _ ≤ (C0 + 1) * rho := mul_le_mul_of_nonneg_right (by linarith) jD
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qc E₃ M]
  [Qe (𝓡 3) ∞ M]
theorem pHM
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    (g h : RiemannianMetric 3 M) (q : aZ) (z : ℝ) (a : M)
    {x : E₃} (hx : x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (ha : N.bhF q z x ∈ (extChartAt (𝓡 3) a).source)
    (i l : Fin 3) :
    let phi := N.bhF q z
    let f := (extChartAt (𝓡 3) a) ∘ phi
    vh (oP g N.cO)
        (chartAt E₂ q) (a4y x + (0, z)) i l -
      vh (oP h N.cO)
        (chartAt E₂ q) (a4y x + (0, z)) i l =
      ((g.c7 (extChartAt (𝓡 3) a).symm (f x) -
          h.c7 (extChartAt (𝓡 3) a).symm (f x)).bilinearComp
        (fderiv ℝ f x) (fderiv ℝ f x))
          (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (EuclideanSpace.basisFun (Fin 3) ℝ l) := by
  dsimp only
  have jw := (N.cnp q z hx).mdifferentiableAt (by simp)
  have hg := g.lNr a jw ha
  have hh := h.lNr a jw ha
  have hs := N.eTS (fun y v w => g.inner y v w) q z hx i l
  have ht := N.eTS (fun y v w => h.inner y v w) q z hx i l
  have yA := congrArg₂ (fun A B : E₃ →L[ℝ] E₃ →L[ℝ] ℝ =>
    A (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ l) -
      B (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ l)) hg hh
  simp only [ContinuousLinearMap.bilinearComp_apply, sub_apply] at yA ⊢
  exact (congrArg₂ (fun v w : ℝ => v - w) hs ht).trans yA.symm
private noncomputable def dT8 (i l : Fin 3) :
    (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ l)).comp
    (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ i))
theorem xwq [T2Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : d9 (F.metric t.val))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    (p : M) {H : Set E₃} (hH : Qg H)
    (hHt : H ⊆ (extChartAt (𝓡 3) p).target) {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, z) ∈ (extChartAt (𝓡 3) p).source →
      (extChartAt (𝓡 3) p) (N.cO (q, z)) ∈ H →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP (F.metric s.val) N.cO)
              (chartAt E₂ q) y i l -
            vh (oP (F.metric t.val) N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let c := extChartAt (𝓡 3) p
  obtain ⟨D, hD, bfd⟩ := ivW N m hm p hH hHt
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := E₃) (F := E₃) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let E0 : ℝ := ∑ il : Fin 3 × Fin 3, ‖dT8 il.1 il.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  let A0 := E0 * B0 * L0 ^ m
  have hA0 : 0 ≤ A0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  let eta := rho / (A0 + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : A0 * eta < rho := by
    have heq : (A0 + 1) * eta = rho := by dsimp only [eta]; field_simp
    nlinarith
  filter_upwards [xv1 hab F
    (isOpen_extChartAt_target p) (contMDiffOn_extChartAt_symm p) hH hHt t m jh]
    with s hs q z hz hsource hcenter j hj i l
  let phi := N.bhF q z
  let f := c ∘ phi
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    (F.metric s.val).c7 c.symm y -
      (F.metric t.val).c7 c.symm y
  have aW0 : phi 0 = N.cO (q, z) :=
    congrArg N.cO (dT5 q z)
  have hf0 : f 0 = c (N.cO (q, z)) := congrArg c aW0
  have jw : Ql (𝓡 3) (𝓡 3) ∞ phi 0 :=
    N.cnp q z (by simpa using hz)
  have lC : phi 0 ∈ c.source := by rw [aW0]; exact hsource
  have hf : Qh ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := p) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source p).mem_nhds lC)).comp 0 jw)
  have htarget : f 0 ∈ c.target := by rw [hf0]; exact hHt hcenter
  have hT : Qh ℝ ∞ T (f 0) :=
    ((F.metric s.val).apf p).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds htarget) |>.sub
      (((F.metric t.val).apf p).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds htarget))
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f 0)‖ ≤ eta := by
    rw [hf0]
    exact (hs _ hcenter r (hr.trans hj)).le
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let P := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hP : Qh ℝ ∞ P 0 := hf.ewk hT
  have b0y : ‖iteratedFDeriv ℝ j P 0‖ ≤ B j' * eta :=
    hbound j' f T 0 hf hT (fun r hr => bfd q z hz hsource hcenter r (by omega))
      eta jh.le cnu
  let F0 : n6 → ℝ := fun y =>
    vh (oP (F.metric s.val) N.cO)
        (chartAt E₂ q) y i l -
      vh (oP (F.metric t.val) N.cO)
        (chartAt E₂ q) y i l
  have heq : (fun x : E₃ => F0 (a4y x + (0, z)))
      =ᶠ[𝓝 (0 : E₃)] (dT8 i l) ∘ P := by
    have iJ := jw.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p).mem_nhds lC)
    have mJ : ∀ᶠ x : E₃ in 𝓝 0,
        x 2 + z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      have hc : ContinuousAt (fun x : E₃ => x 2 + z) 0 :=
        ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
      exact hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hz))
    filter_upwards [iJ, mJ] with x hx bSi
    exact pHM N (F.metric s.val) (F.metric t.val)
      q z p bSi hx i l
  have hscalar := (dT8 i l).contDiff.contDiffAt.comp 0 hP
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖dT8 i l‖ ≤ E0 :=
    Finset.single_le_sum (fun il _ => norm_nonneg (dT8 il.1 il.2))
      (Finset.mem_univ (i, l))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ ≤ E0 * B0 * eta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖dT8 i l‖ * ‖iteratedFDeriv ℝ j P 0‖ :=
        (dT8 i l).norm_iteratedFDeriv_comp_left hP
          (by exact_mod_cast le_top)
      _ ≤ E0 * (B j' * eta) := mul_le_mul hE b0y (norm_nonneg _) hE0
      _ ≤ E0 * (B0 * eta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh.le) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E₃ => F0 (a4y x + (0, z))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 z j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * eta) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = A0 * eta := by dsimp only [A0]; ring
    _ < rho := cQ
theorem xvG [T3Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    (t : Icc a b) (N : d9 (F.metric t.val))
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    {K : Set M} (hK : Qg K) (hNK : N.carrier ⊆ K)
    {rho : ℝ} (jD : 0 < rho) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∀ (q : aZ) (z : ℝ),
      z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP (F.metric s.val) N.cO)
              (chartAt E₂ q) y i l -
            vh (oP (F.metric t.val) N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  classical
  let : T25Space M := T3Space.t25Space
  let : T2Space M := T25Space.t2Space
  let P (s : Icc a b) (q : aZ) (z : ℝ) : Prop :=
    ∀ j ≤ m, ∀ i l : Fin 3,
      ‖iteratedFDeriv ℝ j (fun y =>
        vh (oP (F.metric s.val) N.cO)
            (chartAt E₂ q) y i l -
          vh (oP (F.metric t.val) N.cO)
            (chartAt E₂ q) y i l) (0, z)‖ < rho
  have hlocal (p : M) : ∃ U : Set M, U ∈ 𝓝 p ∧
      ∀ᶠ s : Icc a b in 𝓝 t, ∀ (q : aZ) (z : ℝ),
        z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → N.cO (q, z) ∈ U → P s q z := by
    let c := extChartAt (𝓡 3) p
    obtain ⟨H, hH, hpH, hHt⟩ := exists_compact_subset
      (isOpen_extChartAt_target (I := 𝓡 3) p) (mem_extChartAt_target (I := 𝓡 3) p)
    let U := c.source ∩ c ⁻¹' H
    have hU : U ∈ 𝓝 p := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) p)
      ((continuousAt_extChartAt (I := 𝓡 3) p).preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hpH))
    refine ⟨U, hU, ?_⟩
    filter_upwards [xwq (M := M) hab F t N m hm p hH hHt jD]
      with s hs q z hz hx
    exact hs q z hz hx.1 hx.2
  choose U hU hbound using hlocal
  obtain ⟨S, _, hcover⟩ := hK.elim_nhds_subcover U (fun p _ => hU p)
  filter_upwards [S.eventually_all.mpr (fun p _ => hbound p)] with s hs q z hz
  obtain ⟨p, hpS, hxp⟩ : ∃ p ∈ S, N.cO (q, z) ∈ U p := by
    simpa only [mem_iUnion, exists_prop] using hcover (hNK (N.a4z hz))
  exact hs p hpS q z hz hxp
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology BigOperators
universe u
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "V" => n6
theorem xxh
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (a : M)
    {E : Type*} [Qp E] [Qy ℝ E]
    {phi : E → M} {x : E}
    (jw : Qs 𝓘(ℝ, E) (𝓡 n) phi x)
    (ha : phi x ∈ (extChartAt (𝓡 n) a).source) (v w : E) :
    ((g.c7 (extChartAt (𝓡 n) a).symm
      ((extChartAt (𝓡 n) a) (phi x))).bilinearComp
        (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ phi) x)
        (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ phi) x)) v w =
      g.inner (phi x) (mfderiv 𝓘(ℝ, E) (𝓡 n) phi x v)
        (mfderiv 𝓘(ℝ, E) (𝓡 n) phi x w) := by
  have hd := gFy a jw ha
  change g.inner _
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm
      ((extChartAt (𝓡 n) a) (phi x))
      (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ phi) x v))
    (mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) a).symm
      ((extChartAt (𝓡 n) a) (phi x))
      (fderiv ℝ ((extChartAt (𝓡 n) a) ∘ phi) x w)) = _
  have hv := congrArg (fun A => A v) hd
  have hw := congrArg (fun A => A w) hd
  exact (congrArg₂ (fun v1 w1 : Qa ℝ (Fin n) =>
    g.inner ((extChartAt (𝓡 n) a).symm ((extChartAt (𝓡 n) a) (phi x))) v1 w1)
      hv hw).trans (congrArg (fun y : M =>
        g.inner y (mfderiv 𝓘(ℝ, E) (𝓡 n) phi x v)
          (mfderiv 𝓘(ℝ, E) (𝓡 n) phi x w))
            ((extChartAt (𝓡 n) a).left_inv ha))
theorem xxi
    {M : Type u} [TopologicalSpace M] [ChartedSpace E₃ M]
    [IsManifold (𝓡 3) ∞ M] (g : RiemannianMetric 3 M)
    (coordinate : e8 → M) (q : aZ) (a : M)
    (p : V)
    (hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate
      ((chartAt E₂ q).symm p.1, p.2))
    (ha : coordinate ((chartAt E₂ q).symm p.1, p.2) ∈
      (extChartAt (𝓡 3) a).source) (i l : Fin 3) :
    let phi := fun y : V => coordinate ((chartAt E₂ q).symm y.1, y.2)
    let f := (extChartAt (𝓡 3) a) ∘ phi
    vh (oP g coordinate)
        (chartAt E₂ q) p i l =
      ((g.c7 (extChartAt (𝓡 3) a).symm (f p)).bilinearComp
        (fderiv ℝ f p) (fderiv ℝ f p))
          (oK i) (oK l) := by
  dsimp only
  have jw := hf.comp p ((byl q p).mdifferentiableAt (by simp))
  have h := xxh g a jw ha
    (oK i) (oK l)
  have hv := jPd q coordinate p hf
    (oK i)
  have hw := jPd q coordinate p hf
    (oK l)
  apply Eq.symm
  refine h.trans ?_
  simp only [vh, oP]
  exact congrArg₂ (fun v1 w1 : E₃ =>
    g.inner (coordinate ((chartAt E₂ q).symm p.1, p.2)) v1 w1) hv hw
theorem xxj
    {n : ℕ} {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    {a b : ℝ} (hab : a < b) (F : bY n M (Icc a b))
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    {e : Qa ℝ (Fin n) → M} (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    {H : Set (Qa ℝ (Fin n))} (hH : Qg H) (hHU : H ⊆ U)
    (m : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t ∈ Icc a b, ∀ x ∈ H, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y => (F.metric t).c7 e y) x‖ ≤ B := by
  classical
  have hc (j : Fin (m + 1)) : Qi
      (fun z : ℝ × Qa ℝ (Fin n) =>
        iteratedFDeriv ℝ j.val (fun y => (F.metric z.1).c7 e y) z.2)
      (Icc a b ×ˢ H) :=
    (rH.lMp hab F hU he j.val).mono
      (fun _ hz => ⟨hz.1, hHU hz.2⟩)
  choose C hC using fun j : Fin (m + 1) =>
    (isCompact_Icc.prod hH).exists_bound_of_continuousOn (hc j)
  let B := 1 + ∑ j : Fin (m + 1), max 0 (C j)
  have hsum : 0 ≤ ∑ j : Fin (m + 1), max 0 (C j) :=
    Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨B, by dsimp only [B]; linarith, ?_⟩
  intro t ht x hx j hj
  let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  calc
    _ ≤ C i := hC i (t, x) ⟨ht, hx⟩
    _ ≤ max 0 (C i) := le_max_right _ _
    _ ≤ ∑ k : Fin (m + 1), max 0 (C k) :=
      Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
    _ ≤ B := by dsimp only [B]; linarith
end PoincareMT.Proofs.je
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.je
theorem xL7
    {n : ℕ} {M : Type*} [Qb M] [T2Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (q y : M) {r : ℝ} (hr : 0 < r)
    (hcompact : Qg (closure (g.ball q r))) (hy : y ∈ g.ball q r) :
    ∃ beta : ℝ → M, Qq (𝓘(ℝ, ℝ)) (𝓡 n) ∞ beta ∧
      beta 0 = q ∧ beta 1 = y ∧ MapsTo beta (Icc (0 : ℝ) 1) (g.ball q r) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        g.cV (beta s) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) beta s 1) < r := by
  obtain ⟨epsilon, hepsilon, gamma, ow, hzero, hone, ahG⟩ :=
    g.cro q y hr hcompact hy
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-epsilon) (1 + epsilon) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  obtain ⟨k, hk⟩ := ow.bxo (by linarith)
  have uj := ow.hF4 hepsilon hzero ahG
  have fkL : ENNReal.ofReal (k : ℝ) = g.edist q y := by
    have h := g.cPA
      (fun s (hs : s ∈ Icc (0 : ℝ) 1) => hk s (hI hs))
    simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h
    exact h.symm.trans uj
  have hkr : (k : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff hr).1 (fkL.trans_lt hy)
  have hmap : MapsTo gamma (Icc (0 : ℝ) 1) (g.ball q r) := by
    have h := g.eKs (ow.contMDiffOn.mono hI)
      (uj.trans_lt hy)
    simpa only [hzero] using h
  obtain ⟨beta, hsmooth, acP⟩ := xL8
    hepsilon gamma (xL9 ow)
  refine ⟨beta, hsmooth,
    ((acP 0 (by simp)).self_of_nhds).trans hzero,
    ((acP 1 (by simp)).self_of_nhds).trans hone, ?_, ?_⟩
  · intro s hs
    simpa only [(acP s hs).self_of_nhds] using hmap hs
  · intro s hs
    rw [(acP s hs).mfderiv_eq, (acP s hs).self_of_nhds, hk s (hI hs)]
    exact hkr
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.aKp
variable {n : ℕ} {M : Type u} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M]
theorem xnl (g : RiemannianMetric n M)
    (hc : mC g) (p x : M) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∃ gamma : ℝ → M,
      g.og gamma (Ioo (-epsilon) (1 + epsilon)) ∧
      gamma 0 = p ∧ gamma 1 = x ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        g.edist (gamma s) (gamma t) = ENNReal.ofReal |s - t| * g.edist p x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1) =
          (g.edist p x).toReal := by
  obtain ⟨epsilon, hepsilon, gamma, ow, hzero, hone, hmin⟩ :=
    g.bzJ hc p x
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-epsilon) (1 + epsilon) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := ow.bxo (by linarith)
  have hv := (ow.aQV h0 p (by
    simpa only [hzero] using mem_extChartAt_source p)).1
  have hC0 : g.cV p (deriv (fun t => extChartAt (𝓡 n) p (gamma t)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (ow.bVJ h0 hzero hv).symm.trans (hC 0 h0)
  have hCd : (C : ℝ) = (g.edist p x).toReal := by
    have h := ow.bxn hepsilon hzero hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using congrArg ENNReal.toReal h
  exact ⟨epsilon, hepsilon, gamma, ow, hzero, hone, hmin,
    fun t ht => (hC t (hI ht)).trans hCd⟩
theorem xnm (g : RiemannianMetric n M)
    (hc : mC g) (p x : M) {rho : ℝ} (jD : 0 < rho)
    (azo : rho ≤ (g.edist p x).toReal) :
    ∃ y : M, (g.edist p y).toReal = rho := by
  let d := (g.edist p x).toReal
  have hd : 0 < d := jD.trans_le azo
  obtain ⟨epsilon, hepsilon, gamma, ow, hzero, hone, hmin⟩ :=
    g.bzJ hc p x
  have apA : rho / d ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg jD.le hd.le, (div_le_one hd).mpr azo⟩
  refine ⟨gamma (rho / d), ?_⟩
  have h := congrArg ENNReal.toReal (hmin 0 (by simp) (rho / d) apA)
  rw [hzero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
    zero_sub, abs_neg, abs_of_nonneg apA.1] at h
  change (g.edist p (gamma (rho / d))).toReal = rho / d * d at h
  rwa [div_mul_cancel₀ _ hd.ne'] at h
theorem xnp (g : RiemannianMetric n M)
    (D : aO g) (hc : mC g) (p x : M) {k : ℝ}
    (m5 : ∀ y : M, (g.edist p y).toReal ≤ (g.edist p x).toReal →
      ∀ v : Qd (𝓡 n) y, k * g.inner y v v ≤ D.e4 y v v) :
    k * (g.edist p x).toReal ^ 2 ≤ 10 * (n : ℝ) := by
  let d := (g.edist p x).toReal
  by_cases hd : 0 < d
  · obtain ⟨epsilon, hepsilon, gamma, ow, hzero, hone, hmin, oM⟩ :=
      xnl g hc p x
    apply cen.oao D hepsilon ow hd oM
    · rw [hzero, hone]
      exact (ENNReal.ofReal_toReal (g.edist_ne_top p x)).symm
    · intro t ht
      have hball : (g.edist p (gamma t)).toReal ≤ (g.edist p x).toReal := by
        have h := congrArg ENNReal.toReal (hmin 0 (by simp) t ht)
        rw [hzero, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
          zero_sub, abs_neg, abs_of_nonneg ht.1] at h
        rw [h]
        exact mul_le_of_le_one_left ENNReal.toReal_nonneg ht.2
      have hnonneg : 0 ≤ g.inner (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1) := by
        by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) gamma t 1 = 0
        · simp [hz]
        · exact (g.pos (gamma t) _ hz).le
      have hsq := congrArg (fun a : ℝ => a ^ 2) (oM t ht)
      rw [RiemannianMetric.cV, Real.sq_sqrt hnonneg] at hsq
      rw [← hsq]
      exact m5 (gamma t) hball _
  · have hz : d = 0 := le_antisymm (le_of_not_gt hd) ENNReal.toReal_nonneg
    change k * d ^ 2 ≤ _
    simp only [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    positivity
end PoincareMT.aKp
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.je
open nD
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} {X : Type v} [Qb M] [Qb X]
  [Qc E M] [Qc E X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
omit [Qe (𝓡 3) ∞ M] in
theorem xpk
    (h : RiemannianMetric 3 X)
    (c : Qu (𝓡 3) (𝓡 3) M E ∞)
    {phi : E → M} {psi : M → X} {x : E}
    (jw : Qs (𝓡 3) (𝓡 3) phi x)
    (aad : Qs (𝓡 3) (𝓡 3) psi (phi x))
    (hx : phi x ∈ c.source) :
    (h.c7 (psi ∘ c.symm) (c (phi x))).bilinearComp
        (fderiv ℝ ((c : M → E) ∘ phi) x)
        (fderiv ℝ ((c : M → E) ∘ phi) x) =
      h.c7 (psi ∘ phi) x := by
  have hd := pFv c jw hx
  have hci := (c.contMDiffOn_invFun.contMDiffAt
    (c.open_target.mem_nhds (c.map_source hx))).mdifferentiableAt (by simp)
  have hinv : c.symm (c (phi x)) = phi x := c.left_inv hx
  have gux : Qs (𝓡 3) (𝓡 3) psi (c.symm (c (phi x))) := by
    rw [hinv]
    exact aad
  ext a b
  change h.inner _
      (mfderiv (𝓡 3) (𝓡 3) (psi ∘ c.symm) (c (phi x))
        (fderiv ℝ ((c : M → E) ∘ phi) x a))
      (mfderiv (𝓡 3) (𝓡 3) (psi ∘ c.symm) (c (phi x))
        (fderiv ℝ ((c : M → E) ∘ phi) x b)) =
    h.inner _ (mfderiv (𝓡 3) (𝓡 3) (psi ∘ phi) x a)
      (mfderiv (𝓡 3) (𝓡 3) (psi ∘ phi) x b)
  rw [mfderiv_comp _ gux hci, mfderiv_comp x aad jw]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  have ha := congrArg (fun A => A a) hd
  have hb := congrArg (fun A => A b) hd
  simp only [ContinuousLinearMap.comp_apply] at ha hb
  exact (congrArg₂ (fun V W : E => h.inner (psi (c.symm (c (phi x))))
    (mfderiv (𝓡 3) (𝓡 3) psi (c.symm (c (phi x))) V)
    (mfderiv (𝓡 3) (𝓡 3) psi (c.symm (c (phi x))) W)) ha hb).trans
      (congrArg (fun y : M => h.inner (psi y)
        (mfderiv (𝓡 3) (𝓡 3) psi y (mfderiv (𝓡 3) (𝓡 3) phi x a))
        (mfderiv (𝓡 3) (𝓡 3) psi y (mfderiv (𝓡 3) (𝓡 3) phi x b))) hinv)
theorem xpl
    {g : RiemannianMetric 3 M} (N : d9 g)
    (h : RiemannianMetric 3 X)
    (psi : Qu (𝓡 3) (𝓡 3) M X ∞)
    (hsource : N.carrier ⊆ psi.source)
    (q : aZ) (s : ℝ) {x : E}
    (hx : x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a b : Fin 3) :
    vh (oP h (psi ∘ N.cO))
        (chartAt E₂ q) (a4y x + (0, s)) a b =
      h.c7 (psi ∘ N.bhF q s) x
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  let T := fun y : M => fun v w : Qd (𝓡 3) y =>
    h.inner (psi y) (mfderiv (𝓡 3) (𝓡 3) psi y v) (mfderiv (𝓡 3) (𝓡 3) psi y w)
  have aeV (y : n6)
      (hy : y.2 ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
      vh (oP h (psi ∘ N.cO))
          (chartAt E₂ q) y a b =
        vh (fun z v w => T (N.cO z)
          (mfderiv Ic (𝓡 3) N.cO z v)
          (mfderiv Ic (𝓡 3) N.cO z w)) (chartAt E₂ q) y a b := by
    let z : e8 := ((chartAt E₂ q).symm y.1, y.2)
    have hN : Qs Ic (𝓡 3) N.cO z :=
      (N.acz.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hy⟩)).mdifferentiableAt (by simp)
    have aad := (psi.contMDiffOn_toFun.contMDiffAt (psi.open_source.mem_nhds
      (hsource (N.a4z (z := z) hy)))).mdifferentiableAt (by simp)
    dsimp only [vh, oP, T]
    rw [mfderiv_comp z aad hN]
    rfl
  rw [aeV _ (by exact hx),
    N.eTS T q s hx a b]
  have hN := (N.cnp q s hx).mdifferentiableAt (by simp)
  have hmem : N.bhF q s x ∈ N.carrier :=
    N.a4z hx
  have aad := (psi.contMDiffOn_toFun.contMDiffAt
    (psi.open_source.mem_nhds (hsource hmem))).mdifferentiableAt (by simp)
  change _ = h.inner _ (mfderiv (𝓡 3) (𝓡 3)
    (psi ∘ N.bhF q s) x _)
      (mfderiv (𝓡 3) (𝓡 3) (psi ∘ N.bhF q s) x _)
  rw [mfderiv_comp x aad hN]
  rfl
theorem xok
    {g : RiemannianMetric 3 M} (N : d9 g)
    (h : RiemannianMetric 3 X)
    (psi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞)
    (hsource : N.carrier ⊆ psi.source)
    (c : PartialDiffeomorph (𝓡 3) (𝓡 3) M E ∞)
    (q : aZ) (s : ℝ)
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hc : N.cO (q, s) ∈ c.source) (a b : Fin 3) :
    let f := (c : M → E) ∘ N.bhF q s
    let B := fun y => N.scale⁻¹ ^ 2 •
      (h.c7 (psi ∘ c.symm) y - g.c7 c.symm y)
    (fun x : E =>
      vh (fun z v w => N.scale⁻¹ ^ 2 *
          oP h (psi ∘ N.cO) z v w)
          (chartAt E₂ q) (a4y x + (0, s)) a b -
        vh (fun z v w => N.scale⁻¹ ^ 2 *
          oP g N.cO z v w)
          (chartAt E₂ q) (a4y x + (0, s)) a b)
      =ᶠ[𝓝 (0 : E)] fun x =>
        ((B (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x))
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) := by
  dsimp only
  let phi := N.bhF q s
  have aW0 : phi 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  have jw : ContinuousAt phi 0 :=
    (N.cnp q s (by simpa using hs)).continuousAt
  have mJ : ContinuousAt (fun x : E => x 2 + s) 0 :=
    ((EuclideanSpace.proj 2 : E →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
  filter_upwards [jw.tendsto.eventually (c.open_source.mem_nhds (aW0 ▸ hc)),
    mJ.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hs))] with x hxc hx
  have hN := (N.cnp q s hx).mdifferentiableAt (by simp)
  have hmem : phi x ∈ N.carrier := N.a4z hx
  have aad := (psi.contMDiffOn_toFun.contMDiffAt
    (psi.open_source.mem_nhds (hsource hmem))).mdifferentiableAt (by simp)
  have ht := xpk h c hN aad hxc
  have ho := pFw g c hN hxc
  have hn := N.eTS (fun y v w => g.inner y v w) q s hx a b
  have hnew := xpl N h psi hsource q s hx a b
  have ht' := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) ht
  have ho' := congrArg (fun L : E →L[ℝ] E →L[ℝ] ℝ =>
    L (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) ho
  simp only [ContinuousLinearMap.bilinearComp_apply] at ht' ho'
  calc
    _ = N.scale⁻¹ ^ 2 * h.c7
          (psi ∘ N.bhF q s) x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) -
        N.scale⁻¹ ^ 2 * g.c7 (N.bhF q s) x
          (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b) :=
      congrArg₂ (fun v w : ℝ => N.scale⁻¹ ^ 2 * v - N.scale⁻¹ ^ 2 * w) hnew hn
    _ = _ := by
      simp only [ContinuousLinearMap.bilinearComp_apply, smul_apply,
        sub_apply, smul_eq_mul, Function.comp_apply]
      rw [ht', ho']
      ring
end PoincareMT.je
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} {W : al9 F}
namespace c3g
variable (A : c3g W)
def slab : az4 F.slice F.metric A.lower A.upper :=
  F.am3 A.lower A.upper A.ordered (A.jXp.trans W.afN)
    (A.dD8.mono_right Ioc_subset_Icc_self)
def flow : bY 3 (F.slice A.lower).carrier A.interval where
  metric := A.slab.flow.metric
  connection := A.slab.flow.connection
  interval := A.aJd
  nontrivial := A.cAw
  smooth := A.slab.flow.smooth.mono (prod_mono A.adn subset_rfl)
  equation t ht x v w :=
    (A.slab.flow.equation t (A.adn ht) x v w).mono A.adn
def identify (t : ℝ) (ht : t ∈ A.interval) :
    Diffeomorph (𝓡 3) (𝓡 3) (F.slice A.lower).carrier (slice W t).carrier ∞ where
  toFun x := ⟨A.slab.identify ⟨t, A.adn ht⟩ x, A.afN ht, by
    rw [eb9 F t (A.regular ht)]
    exact mem_univ _⟩
  invFun x := (A.slab.identify ⟨t, A.adn ht⟩).symm x.val
  left_inv x := (A.slab.identify ⟨t, A.adn ht⟩).symm_apply_apply x
  right_inv x := Subtype.ext ((A.slab.identify ⟨t, A.adn ht⟩).apply_symm_apply x.val)
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (cTJ W t) _).mp
      (A.slab.identify ⟨t, A.adn ht⟩).contMDiff
  contMDiff_invFun :=
    (A.slab.identify ⟨t, A.adn ht⟩).symm.contMDiff.comp (aa6 W t)
@[simp] theorem afll (t : ℝ) (ht : t ∈ A.interval)
    (x : (F.slice A.lower).carrier) :
    forward W t (A.identify t ht x) = A.slab.identify ⟨t, A.adn ht⟩ x := rfl
theorem fZK (t : ℝ) (ht : t ∈ A.interval)
    (x : (F.slice A.lower).carrier) (v w : Qd (𝓡 3) x) :
    (metric W t).inner (A.identify t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x w) = (A.flow.metric t).inner x v w := by
  have hderiv (z : Qd (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (forward W t) (A.identify t ht x)
        (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x z) =
      mfderiv (𝓡 3) (𝓡 3) (A.slab.identify ⟨t, A.adn ht⟩) x z := by
    exact (mfderiv_comp_apply x
      ((aa6 W t).mdifferentiable (by simp) _)
      ((A.identify t ht).contMDiff.mdifferentiable (by simp) x) z).symm
  rw [← amg W t, hderiv v, hderiv w]
  exact A.slab.amg ⟨t, A.adn ht⟩ x v w
def box : c0H (slice W) (metric W) W.interval where
  carrier := F.slice A.lower
  interval := A.interval
  bi9 := ⟨Ioo A.left A.right, isOpen_Ioo, rfl⟩
  flow := A.flow
  forward t ht := A.identify t ht
  inverse t ht := (A.identify t ht).symm
  az5 t ht := (A.identify t ht).toHomeomorph.isOpenEmbedding
  aa6 t ht := (A.identify t ht).contMDiff
  yF t ht := (A.identify t ht).symm.contMDiff.contMDiffOn
  tA t ht := (A.identify t ht).symm_apply_apply
  z7 t ht _ _ := (A.identify t ht).apply_symm_apply _
  amg := A.fZK
theorem pVJ (t : ℝ) (ht : t ∈ A.box.interval) :
    Function.Surjective (A.box.forward t ht) := (A.identify t ht).surjective
theorem aNd (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ A.box.interval) (ht' : t ∈ A.box.interval)
    (x : A.box.carrier.carrier) :
    (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (forward W s (A.box.forward s hs' x)) =
        forward W t (A.box.forward t ht' x) := by
  change (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (A.slab.identify ⟨s, A.adn hs'⟩ x) =
        A.slab.identify ⟨t, A.adn ht'⟩ x
  rw [F.clT a b A.lower A.upper hab hJ hfree
    A.ordered (A.jXp.trans W.afN)
    (A.dD8.mono_right Ioc_subset_Icc_self)
    s t hs ht (A.adn hs') (A.adn ht')]
  exact congrArg (A.slab.identify ⟨t, A.adn ht'⟩)
    ((A.slab.identify ⟨s, A.adn hs'⟩).symm_apply_apply x)
end c3g
end PoincareMT.alE.bnc
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
variable {F : kW.{u}} (W : al9 F)
  {T : ℝ} (hT : T ∈ F.lG) (hTW : T ∈ W.interval)
structure dVg where
  left : ℝ
  right : ℝ
  l7d : (@kW.event F T hT (W.cm9 T hTW)).kQ < left
  iAk : left < T
  dVh : T < right
  gJK : ∀ s ∈ W.interval, left ≤ s → s ≤ right → s ∈ F.lG → s = T
  gJL : right ∈ W.interval ∨ ∀ s ∈ W.interval, s ≤ T
variable {W hT hTW}
namespace dVg
variable (A : dVg W hT hTW)
def interval : Set ℝ := W.interval ∩ Ioo A.left A.right
theorem agF : T ∈ A.interval := ⟨hTW, A.iAk, A.dVh⟩
theorem aJd : A.interval.OrdConnected := W.aJd.inter ordConnected_Ioo
theorem cAw : A.interval.Nontrivial :=
  pVx W.aJd W.cAw hTW A.iAk A.dVh
theorem bi9 : ∃ U : Set ℝ, IsOpen U ∧ A.interval = W.interval ∩ U :=
  ⟨Ioo A.left A.right, isOpen_Ioo, rfl⟩
theorem eV9 : A.interval ∩ Iio T ⊆
    Ico (@kW.event F T hT (W.cm9 T hTW)).kQ T := by
  intro s hs
  exact ⟨(A.l7d.trans hs.1.2.1).le, hs.2⟩
theorem jXl {s : ℝ} (hs : s ∈ A.interval) (hne : s ≠ T) :
    s ∉ F.lG :=
  fun hS => hne (A.gJK s hs.1 hs.2.1.le hs.2.2.le hS)
theorem iAl (hr : A.right ∈ W.interval) : Icc T A.right ⊆ W.interval :=
  W.aJd.out hTW hr
theorem jXm (hr : A.right ∈ W.interval) :
    Disjoint F.lG (Ioc T A.right) := by
  apply disjoint_left.mpr
  intro s hs hsI
  have hsW := A.iAl hr ⟨hsI.1.le, hsI.2⟩
  exact hsI.1.ne' (A.gJK s hsW (A.iAk.trans hsI.1).le hsI.2 hs)
def fZI (hr : A.right ∈ W.interval) :
    az4 F.slice F.metric T A.right :=
  F.am3 T A.right A.dVh ((A.iAl hr).trans W.afN)
    (A.jXm hr)
end dVg
variable (W hT hTW)
theorem yav : Nonempty (dVg W hT hTW) := by
  have hfinite : ((F.lG ∩ W.interval) \ {T}).Finite := W.eTg.sdiff
  have hnot : T ∈ ((F.lG ∩ W.interval) \ {T})ᶜ := by simp
  obtain ⟨l, r, hTr, aZ6⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hfinite.isClosed.isOpen_compl.mem_nhds hnot)
  let E := @kW.event F T hT (W.cm9 T hTW)
  let a := (max l E.kQ + T) / 2
  have ha : max l E.kQ < a ∧ a < T := by
    dsimp [a]
    have hmax : max l E.kQ < T := max_lt hTr.1 E.ag9
    constructor <;> linarith
  have hla : l < a := (le_max_left _ _).trans_lt ha.1
  have hpre : E.kQ < a := (le_max_right _ _).trans_lt ha.1
  have hunique : ∀ s ∈ W.interval, l < s → s < r → s ∈ F.lG → s = T := by
    intro s hs hls hsr hS
    by_contra hne
    exact aZ6 ⟨hls, hsr⟩ ⟨⟨hS, hs⟩, hne⟩
  by_cases cZm : ∃ b ∈ W.interval, T < b
  · obtain ⟨b, hb, hTb⟩ := cZm
    let d := (T + min r b) / 2
    have hd : T < d ∧ d < min r b := by
      dsimp [d]
      have hmin := lt_min hTr.2 hTb
      constructor <;> linarith
    refine ⟨⟨a, d, hpre, ha.2, hd.1, ?_, Or.inl ?_⟩⟩
    · intro s hs has hsd hS
      exact hunique s hs (hla.trans_le has) (hsd.trans_lt (hd.2.trans_le (min_le_left _ _))) hS
    · exact W.aJd.out hTW hb ⟨hd.1.le, hd.2.le.trans (min_le_right _ _)⟩
  · have yP : ∀ s ∈ W.interval, s ≤ T := by
      intro s hs
      exact le_of_not_gt (fun hTs => cZm ⟨s, hs, hTs⟩)
    refine ⟨⟨a, r, hpre, ha.2, hTr.2, ?_, Or.inr yP⟩⟩
    intro s hs has _ hS
    exact hunique s hs (hla.trans_le has) ((yP s hs).trans_lt hTr.2) hS
end PoincareMT.alE.bnc
end
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
theorem a6T.yaU
    {S : l5.{u}} {a b c : ℝ}
    {F : bY 3 S.carrier (Ico a b)} {G : bY 3 S.carrier (Ico b c)}
    (h : a6T S S F.metric (G.metric b) id univ b)
    (hab : a < b) (hbc : b < c) :
    ∃ H : bY 3 S.carrier (Ico a c),
      EqOn F.metric H.metric (Ico a b) ∧ EqOn G.metric H.metric (Ico b c) := by
  let F₀ : bY 3 S.carrier (Ico 0 (b - a)) :=
    F.translate a
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Ico
      ⟨0, ⟨le_rfl, by linarith⟩, (b - a) / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
  let G₀ : bY 3 S.carrier (Ico (b - a) ((b - a) + (c - b))) :=
    G.translate a
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Ico
      ⟨b - a, ⟨le_rfl, by linarith⟩, (b - a) + (c - b) / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
  have h₀ : a6T S S F₀.metric (G₀.metric (b - a)) id univ (b - a) := by
    change a6T S S (fun t => F.metric (t + a))
      (G.metric ((b - a) + a)) id univ (b - a)
    rw [sub_add_cancel]
    exact h.yaV a
  obtain ⟨H₀, hF, hG⟩ := h₀.yaW (sub_pos.mpr hab) (sub_pos.mpr hbc)
  let H : bY 3 S.carrier (Ico a c) :=
    H₀.translate (-a)
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ordConnected_Ico
      ⟨a, ⟨le_rfl, hab.trans hbc⟩, (a + c) / 2,
        ⟨by linarith, by linarith⟩, by linarith⟩
  refine ⟨H, ?_, ?_⟩
  · intro t ht
    have he := hF (show t + -a ∈ Ico 0 (b - a) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    change F.metric ((t + -a) + a) = H₀.metric (t + -a) at he
    change F.metric t = H₀.metric (t + -a)
    simpa only [neg_add_cancel_right] using he
  · intro t ht
    have he := hG (show t + -a ∈ Ico (b - a) ((b - a) + (c - b)) from
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    change G.metric ((t + -a) + a) = H₀.metric (t + -a) at he
    change G.metric t = H₀.metric (t + -a)
    simpa only [neg_add_cancel_right] using he
namespace amG
variable {g₀ : k5} {K : agd} {P : aEX}
  {S : ℝ → l5.{u}}
  {g : ∀ t, RiemannianMetric 3 (S t).carrier} {T : ℝ}
  (E : amG g₀ K P S g T)
theorem pVw {b : ℝ} (hb : T < b)
    (F : bY 3 (S T).carrier (Ico T b)) (hF : F.metric T = g T) :
    ∃ H : bY 3
      ((S E.kQ).bUd (ak4.c3f (U := E.acu))).carrier
      (Ico E.kQ b),
      EqOn E.gJI.metric H.metric (Ico E.kQ T) ∧
      EqOn (E.iAi F).metric H.metric (Ico T b) := by
  exact (E.yaS F hF).yaU E.ag9 hb
end amG
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qr M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem jXw
    (Q : arM H)
    (K : aRs Q.extension) (e : av6 K) (q : ℝ)
    (nW : ∃ x ∈ K.component, Q.arD x < q) :
    ∃ (n : ℕ) (X : Set (Q.extension.extended.slice T).carrier),
      IsClosed X ∧ IsConnected X ∧ X ⊆ K.component ∧
      Subtype.val '' e.tail n ⊆ X ∧ ¬ Qg X ∧
      (∀ x ∈ X, q ≤ Q.arD x) ∧
      (∃ x ∈ X, Q.arD x = q) ∧
      Qg (frontier X) ∧
      ∀ x ∈ frontier X, Q.arD x = q := by
  let : LocallyConnectedSpace (Q.extension.extended.slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  have aB9 : IsClosed K.component := K.arX ▸ isClosed_connectedComponent
  have hKopen : IsOpen K.component := K.arX ▸ isOpen_connectedComponent
  have a89 : IsConnected K.component := K.arX ▸ isConnected_connectedComponent
  let : LocallyConnectedSpace K.component := hKopen.locallyConnectedSpace
  let : Qm K.component := Subtype.preconnectedSpace a89.isPreconnected
  let f : K.component → ℝ := fun x => Q.arD x.val
  have hf : Qx f := by
    dsimp only [f]
    rw [Q.bcI]
    exact (Q.extension.extended.connection T).ayr.comp continuous_subtype_val
  obtain ⟨n, hn⟩ := Q.ybJ K e q
  obtain ⟨p, hp⟩ := (e.bJe n).nonempty
  let O : Set K.component := f ⁻¹' Ioi q
  let D := connectedComponentIn O p
  have hO : IsOpen O := isOpen_Ioi.preimage hf
  have hpO : p ∈ O := hn p hp
  have hD : IsConnected D := isConnected_connectedComponentIn_iff.mpr hpO
  have pWj : e.tail n ⊆ D := (e.bJe n).isPreconnected.subset_connectedComponentIn
    hp (fun x hx => hn x hx)
  have yb8 : D ≠ univ := by
    obtain ⟨x, hxK, hxq⟩ := nW
    intro heq
    have hxD : (⟨x, hxK⟩ : K.component) ∈ D := heq ▸ mem_univ _
    exact (not_lt_of_ge hxq.le) (connectedComponentIn_subset O p hxD)
  have bhB : ∀ z ∈ frontier D, f z = q := by
    intro z hz
    have cW := hf.frontier_preimage_subset (Ioi q)
      (Poincare.Topology.gI1 hO p hz)
    simpa only [frontier_Ioi, mem_preimage, mem_singleton_iff] using cW
  obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨hD.nonempty, yb8⟩
  let X : Set (Q.extension.extended.slice T).carrier := Subtype.val '' closure D
  have hclosed : IsClosed X :=
    aB9.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hsub : X ⊆ K.component := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hbound : closure D ⊆ {x | q ≤ f x} :=
    closure_minimal (fun x hx => le_of_lt (show q < f x from connectedComponentIn_subset O p hx))
      (isClosed_le continuous_const hf)
  have hpre : (Subtype.val ⁻¹' X : Set K.component) = closure D :=
    Subtype.coe_injective.preimage_image _
  have gJQ : (Subtype.val ⁻¹' frontier X : Set K.component) = frontier (closure D) := by
    rw [hKopen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, hpre]
  have pWk : ∀ x ∈ frontier X, Q.arD x = q := by
    intro x hx
    have hxK := hsub (hclosed.frontier_subset hx)
    have hxD : (⟨x, hxK⟩ : K.component) ∈ frontier (closure D) := by
      rw [← gJQ]
      exact hx
    exact bhB ⟨x, hxK⟩ (frontier_closure_subset hxD)
  refine ⟨n, X, hclosed, hD.closure.image _ continuous_subtype_val.continuousOn,
    hsub, image_mono (pWj.trans subset_closure), ?_, ?_,
    ⟨z.val, ⟨z, hz.1, rfl⟩, bhB z hz⟩, ?_, pWk⟩
  · intro hX
    exact e.chb n (Subtype.val ⁻¹' X)
      (aB9.isClosedEmbedding_subtypeVal.isCompact_preimage hX)
      (fun x hx => ⟨x, subset_closure (pWj hx), rfl⟩)
  · rintro x ⟨y, hy, rfl⟩
    exact hbound hy
  · exact (Q.fYN {q} isCompact_singleton).of_isClosed_subset isClosed_frontier
      (fun x hx => pWk x hx)
end PoincareMT.arM
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.arM
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qk M] [Qr M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ}
  {H : zX G T M}
theorem jXv (Q : arM H)
    (K : aRs Q.extension) (e : av6 K)
    {x : (Q.extension.extended.slice T).carrier} (hx : x ∈ K.component)
    (hscalar : H.r₀⁻¹ ^ 2 < Q.arD x) :
    (∃ N : aIR Q.extension (anJ * H.epsilon), N.center = x) ∨
      ∃ cap : nJ (Q.extension.extended.metric T),
        cap.epsilon = anJ * H.epsilon ∧ cap.aan ≤ 2 * H.constant ∧
        cap.connection = Q.extension.extended.connection T ∧ x ∈ cap.core := by
  have amp := e.l7l
  have hK : connectedComponent x = K.component := by
    rw [K.arX] at hx ⊢
    exact (connectedComponent_eq hx).symm
  cases Q.iyr x hscalar with
  | b9 N hcenter => exact Or.inl ⟨N, hcenter⟩
  | cap N hepsilon hconstant aeS lP =>
      exact Or.inr ⟨N, hepsilon, hconstant, aeS, lP⟩
  | component N an4 =>
      have hN : connectedComponent x = N.carrier := by
        rw [N.arX] at an4 ⊢
        exact (connectedComponent_eq an4).symm
      exact (amp (hN.symm.trans hK ▸ N.compact)).elim
  | round N an4 =>
      have hN : connectedComponent x = N.carrier := by
        rw [N.arX] at an4 ⊢
        exact (connectedComponent_eq an4).symm
      exact (amp (hN.symm.trans hK ▸ N.compact)).elim
def pV7 (Q : arM H)
    (A : aKf.{u}) (aHs : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier) (hX : IsConnected X)
    (xO : X ⊆ K.component)
    (hscalar : ∀ x ∈ X, H.r₀⁻¹ ^ 2 < Q.arD x) :
    avV (Q.extension.extended.metric T) := by
  have hepsilon : anJ * H.epsilon < 1 / 2 := by
    linarith [A.b2j]
  refine {
    epsilon := anJ * H.epsilon
    epsilon_pos := mul_pos cf6 H.epsilon_pos
    bIU := A.l8
    cgC := A.dn2
    ca8 := A.b2j
    aBZ := aHs
    aan := 2 * H.constant
    axN := mul_pos (by norm_num) H.an2
    X := X
    bho := hX
    vP := {N | ∃ S : aIR Q.extension (anJ * H.epsilon),
      N = S.atU hepsilon ∧ S.center ∈ X}
    caps := {cap | cap.epsilon = anJ * H.epsilon ∧
      cap.aan ≤ 2 * H.constant ∧
      cap.connection = Q.extension.extended.connection T ∧ (cap.core ∩ X).Nonempty}
    cAT := ?_
    aR8 := ?_
    aPS := ?_
    bFU := ?_ }
  · intro x hx
    rcases Q.jXv K e (xO hx) (hscalar x hx) with
      ⟨N, hcenter⟩ | ⟨cap, oQ, hconst, hconn, lP⟩
    · exact Or.inl ⟨N.atU hepsilon, ⟨N, rfl, hcenter ▸ hx⟩, hcenter⟩
    · exact Or.inr ⟨cap, ⟨oQ, hconst, hconn, x, lP, hx⟩, lP⟩
  · rintro N ⟨S, rfl, hS⟩
    rfl
  · exact fun cap hcap => hcap.1
  · exact fun cap hcap => hcap.2.1
@[simp] theorem aflq (Q : arM H)
    (A : aKf.{u}) (aHs : anJ * H.epsilon ≤ A.l8)
    (K : aRs Q.extension) (e : av6 K)
    (X : Set (Q.extension.extended.slice T).carrier) (hX : IsConnected X)
    (xO : X ⊆ K.component)
    (hscalar : ∀ x ∈ X, H.r₀⁻¹ ^ 2 < Q.arD x) :
    (Q.pV7 A aHs K e X hX xO hscalar).X = X := rfl
end PoincareMT.arM
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qr M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
theorem ygX (σ t : Ico H.reference.kQ T)
    (q : (F.slice σ.1).carrier) (a b : Fin 3) {z : Qa ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) q).target) :
    bd6 (H.reference.flow.metric t.1)
      (B.aL3 σ ∘ (extChartAt (𝓡 3) q).symm) a b z =
      bmZ ((I.akS.brr (B.brs σ)).metric t.1)
        q a b z := by
  have hc := ((contMDiffOn_extChartAt_symm (n := ∞) q).contMDiffAt
    ((isOpen_extChartAt_target q).mem_nhds hz)).mdifferentiableAt (by simp)
  change (H.reference.flow.metric t.1).inner
    (B.aL3 σ ((extChartAt (𝓡 3) q).symm z))
    (mfderiv (𝓡 3) (𝓡 3) (B.aL3 σ ∘ (extChartAt (𝓡 3) q).symm) z _)
    (mfderiv (𝓡 3) (𝓡 3) (B.aL3 σ ∘ (extChartAt (𝓡 3) q).symm) z _) = _
  rw [mfderiv_comp z ((B.aL3 σ).contMDiff.mdifferentiable (by simp) _) hc]
  exact B.ygY σ t ((extChartAt (𝓡 3) q).symm z) _ _
theorem ygT (Q : arM H)
    [Nonempty (Q.extension.extended.slice T).carrier] (σ : Ico H.reference.kQ T) :
    a6T (F.slice σ.1) (Q.extension.extended.slice T)
      (I.akS.brr (B.brs σ)).metric Q.eVA
      (B.edo Q σ).map
      (B.aL3 σ ⁻¹' H.reference.anV) T := by
  intro q _ K hK hKt hKU k a b ε hε
  let c := extChartAt (𝓡 3) q
  let p := B.aL3 σ ∘ c.symm
  have hp : Qf (𝓡 3) (𝓡 3) ∞ p c.target :=
    (B.aL3 σ).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (n := ∞) q)
  let V := c.target ∩ p ⁻¹' H.reference.anV
  have hV : IsOpen V := hp.continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target q) Q.jVA
  have hKV : K ⊆ V := fun x hx => ⟨hKt hx, hKU ⟨x, hx, rfl⟩⟩
  have hconv := Q.ygI hV
    (hp.mono inter_subset_left) (fun _ hx => hx.2) k a b K hK hKV
  have c68 : TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ k
        (bmZ ((I.akS.brr (B.brs σ)).metric t)
          q a b))
      (iteratedFDeriv ℝ k
        (bd6 Q.eVA (Q.dFH ∘ p) a b)) (𝓝[<] T) K := by
    apply hconv.congr
    filter_upwards [Ico_mem_nhdsLT H.reference.ag9] with t ht
    intro z hz
    have heq : bd6 (H.reference.flow.metric t) p a b =ᶠ[𝓝 z]
        bmZ ((I.akS.brr (B.brs σ)).metric t)
          q a b := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds (hKt hz)] with y hy
      exact B.ygX σ ⟨t, ht⟩ q a b hy
    exact (heq.iteratedFDeriv ℝ k).self_of_nhds
  obtain ⟨t₀, ht₀, hbound⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (Metric.tendstoUniformlyOn_iff.mp c68 ε hε)
  refine ⟨T - t₀, sub_pos.mpr ht₀, fun t ht htT x hx => ?_⟩
  have h := hbound ⟨by linarith, htT⟩ x hx
  simpa only [dist_eq_norm, norm_sub_rev, p, c, edo, Function.comp_def] using h
end PoincareMT.aGO
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGo
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
def l8U (a : ℝ) (ha : a < T) : Ico a T := by
  let s := (max a (T - F.parameters.h T ^ 2) + T) / 2
  have hh : 0 < F.parameters.h T ^ 2 := sq_pos_of_pos (F.parameters.h_pos T I.a6V.le)
  have hm : max a (T - F.parameters.h T ^ 2) < T := max_lt ha (by linarith)
  exact ⟨s, by dsimp [s]; linarith [le_max_left a (T - F.parameters.h T ^ 2)],
    by dsimp [s]; linarith⟩
theorem ygV (a : ℝ) (ha : a < T) :
    T - F.parameters.h T ^ 2 < (I.l8U a ha).1 := by
  have hh : 0 < F.parameters.h T ^ 2 := sq_pos_of_pos (F.parameters.h_pos T I.a6V.le)
  have hm : max a (T - F.parameters.h T ^ 2) < T := max_lt ha (by linarith)
  dsimp [l8U]
  linarith [le_max_right a (T - F.parameters.h T ^ 2)]
end PoincareMT.aGo
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qr M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
theorem ygO :
    I.bjz ⊆ B.bhE ⁻¹' H.reference.anV := by
  intro x hx
  exact (B.fUx.subset (mem_image_of_mem _ hx)).1
theorem ygQ
    [Nonempty (N.limit.extension.extended.slice T).carrier]
    {x : (F.slice I.akS.start).carrier} (hx : x ∈ I.bjz) :
    (N.limit.extension.extended.connection T).aF
      (N.limit.dFH (B.bhE x)) ≤ I.rho⁻¹ ^ 2 := by
  obtain ⟨_, z, hz, hscalar⟩ := B.fUx.subset (mem_image_of_mem _ hx)
  rw [← hz, N.limit.jYi, ← N.limit.bcI]
  exact hscalar
end PoincareMT.aGO
end
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aG8
variable {F : kW.{u}} {G : uO.{u}}
  (h : aG8 G F) (W : al9 F)
  (dq8 : G.interval = W.interval)
  {C : l5.{u}} {a q : ℝ} {J : Set ℝ} {U : Set C.carrier}
  (d : abI G C a q J U) (hJ : J.OrdConnected) (hJo : IsOpen J)
  (htime : ∀ s ∈ J, a + s / q ∈ G.interval)
include hJo in
theorem yht (s : ℝ) (hs : s ∈ J)
    (hT : a + s / q ∈ F.lG) [Nonempty (F.slice (a + s / q)).carrier]
    (x : C.carrier) (hx : x ∈ U) :
    h.forward (a + s / q) (htime s hs) (d.forward s hs x) ∈
      interior (F.event (a + s / q) hT).at5 := by
  obtain ⟨b, y, r, hr, bMD⟩ := d.aAZ s hs x hx
  obtain ⟨hb, hby⟩ := bMD s hs (by simpa using hr)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJo s hs
  obtain ⟨t, nW, hts⟩ := exists_between (show s - min r ε < s by linarith [lt_min hr hε])
  have hdist : |t - s| < min r ε := by
    rw [abs_of_neg (sub_neg.mpr hts)]
    linarith
  have ht : t ∈ J := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq] using hdist.trans_le (min_le_right _ _))
  obtain ⟨htb, _⟩ := bMD t ht (hdist.trans_le (min_le_left _ _))
  rw [hby]
  apply h.bcA b (a + s / q) hb hT
  exact ⟨a + t / q, htb, by linarith [(div_lt_div_iff_of_pos_right d.iO).mpr hts]⟩
def toSurgeryOpenCylinder : rJ F C a q J U where
  iO := d.iO
  aJd := hJ
  afN := by
    rintro _ ⟨s, hs, rfl⟩
    exact h.afN (htime s hs)
  forward s hs := h.forward (a + s / q) (htime s hs) ∘ d.forward s hs
  inverse s hs := d.inverse s hs ∘ h.inverse (a + s / q) (htime s hs)
  aa6 s hs := (h.aa6 _ _).comp_contMDiffOn (d.aa6 s hs)
  yF s hs := by
    apply (d.yF s hs).comp ((h.yF _ _).mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨x, hx, rfl⟩
      change h.inverse (a + s / q) (htime s hs)
        (h.forward (a + s / q) (htime s hs) (d.forward s hs x)) ∈ d.forward s hs '' U
      rw [h.tA]
      exact mem_image_of_mem _ hx
  tA s hs x hx := by
    dsimp only [Function.comp_apply]
    rw [h.tA, d.tA s hs hx]
  z7 s hs y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    dsimp only [Function.comp_apply]
    rw [h.tA, d.tA s hs hx]
  aNd s t hst aI4 hfree r hr z hz hr' hz' x hx :=
    h.iAp d hJ htime s t hst aI4 hfree r hr z hz hr' hz' x hx
  bcA s hs hT _ _ := by
    rintro _ ⟨x, hx, rfl⟩
    exact h.yht d hJo htime s hs hT x hx
  aVR s hs hT _ t ht ht' x hx :=
    (h.jXq W dq8 d hJ htime s hs hT t ht ht' x hx).1
  aY5 s hs hT _ t ht ht' x hx :=
    (h.jXq W dq8 d hJ htime s hs hT t ht ht' x hx).2
theorem toSurgeryOpenCylinder_pullbackInner (hU : IsOpen U)
    (s : ℝ) (hs : s ∈ J) (x : C.carrier) (hx : x ∈ U)
    (v w : Qd (𝓡 3) x) :
    (h.toSurgeryOpenCylinder W dq8 d hJ hJo htime).abL s hs x v w =
      d.abL s hs x v w := by
  have hd := ((d.aa6 s hs).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hh := (h.aa6 (a + s / q) (htime s hs)).mdifferentiable (by simp) (d.forward s hs x)
  change q * (F.metric (a + s / q)).inner _
    (mfderiv (𝓡 3) (𝓡 3) (h.forward _ _ ∘ d.forward s hs) x v)
    (mfderiv (𝓡 3) (𝓡 3) (h.forward _ _ ∘ d.forward s hs) x w) = _
  rw [mfderiv_comp x hh hd]
  exact congrArg (q * ·) (h.amg (a + s / q) (htime s hs)
    (d.forward s hs x) (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x v)
      (mfderiv (𝓡 3) (𝓡 3) (d.forward s hs) x w))
end PoincareMT.aG8
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
def event (U : ℝ) (hU : U ∈ ajG.bUf F T)
    [Nonempty (slice F T U).carrier] :
    amG F.n5 F.aj5 F.parameters
      (slice F T) (metric F T) U := by
  have hold := jXR U hU
  let := I.b2v U (F.aiI hold)
  exact ajG.cnZ F T (ba5 (F.slice 0)) (bcB (F.metric 0) T)
    U hold (I.azJ ▸ F.aiI hold).2
def bTM (V : aTG F.parameters F.slice F.metric T)
    (U : ℝ) (hU : U ∈ ajG.bUf F T) [IsEmpty (slice F T U).carrier] :
    aTG F.parameters (slice F T) (metric F T) U := by
  have heq := l8k I U hU
  subst U
  exact ajG.bTM F T (ba5 (F.slice 0)) (bcB (F.metric 0) T) V
def flow (V : aTG F.parameters F.slice F.metric T)
    (hV : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
      ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
        (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
          (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x) :
    kW.{u} where
  n5 := F.n5
  aj5 := F.aj5
  parameters := F.parameters
  vO := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < ⊤}
  aJc := ⟨fun _ ha _ _ _ hx =>
    ⟨ha.1.trans hx.1, ENNReal.ofReal_lt_top⟩⟩
  ao7 := fun _ h => h.1
  zero_mem := ⟨le_rfl, ENNReal.ofReal_lt_top⟩
  slice := slice F T
  metric := metric F T
  connection := connection (F := F) (T := T)
  aLV := fun t ht => aLV I t ht.1
  cJs := fun t ht => cJs I t ht.1
  daV := daV I
  cJt := cJt I
  lG := ajG.bUf F T
  aiI := by
    intro t ht
    rcases mem_insert_iff.mp ht with hEq | hold
    · exact ⟨hEq ▸ I.a6V.le, ENNReal.ofReal_lt_top⟩
    · exact ⟨F.ao7 (F.aiI hold), ENNReal.ofReal_lt_top⟩
  cAv := by
    simp only [ajG.bUf, mem_insert_iff, not_or]
    exact ⟨I.a6V.ne, F.cAv⟩
  eTc := fun t _ =>
    ⟨1, by norm_num, ((pXl I).insert T).subset inter_subset_left⟩
  am3 := fun _ _ hab hJ hfree =>
    ajG.bAT F T (ba5 (F.slice 0)) (bcB (F.metric 0) T)
      I.azJ hab hJ hfree
  clT := ajG.pVO F T
    (ba5 (F.slice 0)) (bcB (F.metric 0) T) I.azJ
  event := event I
  aPe := bTM I V
  cH5 := by
    intro U hU hne a b hab hJ hfree s t hs ht hs' ht' x
    have hold := jXR U hU
    let := I.b2v U (F.aiI hold)
    exact ajG.pXm F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) I.azJ U hold
      (I.azJ ▸ F.aiI hold).2
      a b hab hJ hfree s t hs ht hs' ht' x
  eTd := by
    intro U hU he a b hab hJ hfree s t hs ht hs' ht' x
    have heq := l8k I U hU
    subst U
    exact ajG.iAJ F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) I.azJ V hV
      a b hab hJ hfree s t hs ht hs' ht' x
  cSO := by
    intro a b ha hstart hab _hJ hfree _hne j6
    have hb : b ∈ F.lG ∨ b = T := by
      rcases j6 with ae3 | hout
      · exact (mem_insert_iff.mp ae3).symm
      · exact (hout ⟨ha.1.trans hab.le, ENNReal.ofReal_lt_top⟩).elim
    exact ajG.pXk F T (ba5 (F.slice 0))
      (bcB (F.metric 0) T) I a b ha.1 hstart hab hfree hb
  bMs := fun s t hs _ht hst he =>
    bMs F T I s t hs.1 hst he
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qr M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
def l8B : Qv M R.output.carrier where
  toFun := R.collapse
  invFun := R.bm5
  source := I.aAn
  target := R.collapse '' (I.aAn : Set M)
  map_source' _ hx := mem_image_of_mem _ hx
  map_target' y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [R.b6U (I.cvn hx)] using hx
  left_inv' x hx := R.b6U (I.cvn hx)
  right_inv' y hy := R.eUC (image_subset_range _ _ hy)
  open_source := I.aAn.isOpen
  open_target := R.jX3 I.aAn I.cvn
  continuousOn_toFun :=
    (R.cCe.mono I.cvn).continuousOn
  continuousOn_invFun := (R.eb3.mono
    (image_mono I.cvn)).continuousOn
def cn0 (U : Opens M) (hU : Nonempty U) :
    Qv U R.output.carrier := R.l8B.subtypeRestr hU
@[simp] theorem yfn (U : Opens M) (hU : Nonempty U) (x : U) :
    R.cn0 U hU x = R.collapse x.val := rfl
theorem fZ3 (U : Opens M) (hU : Nonempty U) :
    (R.cn0 U hU).source = {x : U | x.val ∈ I.aAn} := by
  exact OpenPartialHomeomorph.subtypeRestr_source _ _
theorem pXD (U : Opens M) (hU : Nonempty U) :
    Qf (𝓡 3) (𝓡 3) ∞ (R.cn0 U hU)
      (R.cn0 U hU).source := by
  intro x hx
  rw [R.fZ3] at hx
  have hxc := I.cvn hx
  exact (((R.cCe x.val hxc).contMDiffAt
    (I.bMM.isOpen.mem_nhds hxc)).comp x
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt
theorem pXE (U : Opens M) (hU : Nonempty U) :
    Qf (𝓡 3) (𝓡 3) ∞ (R.cn0 U hU).symm
      (R.cn0 U hU).target := by
  have ht : (R.cn0 U hU).target ⊆
      R.collapse '' (I.bMM : Set M) :=
    (R.l8B.subtypeRestr_target_subset hU).trans
      (image_mono I.cvn)
  have hs : Qf (𝓡 3) (𝓡 3) ∞
      (Subtype.val ∘ (R.cn0 U hU).symm) (R.cn0 U hU).target :=
    (R.eb3.mono ht).congr (fun y hy =>
      R.l8B.subtypeRestr_symm_apply hU hy)
  intro y hy
  exact (ContMDiffWithinAt.subtypeVal_comp_iff U _ _ _).mp (hs y hy)
theorem yfg (U : Opens M) (hU : Nonempty U)
    (agO : Disjoint (U : Set M) I.b9.lK) :
    IsClosed {p : U × R.output.carrier |
      p.1 ∈ (R.cn0 U hU).source ∧ R.cn0 U hU p.1 = p.2} := by
  simpa only [R.fZ3, mem_ofPred_eq, R.yfn] using
    R.yfk U agO
theorem yfi (U : Opens M) (hU : Nonempty U)
    (x : U) (hx : x ∈ (R.cn0 U hU).source)
    (v w : Qd (𝓡 3) x) :
    R.metric.inner (R.cn0 U hU x)
      (mfderiv (𝓡 3) (𝓡 3) (R.cn0 U hU) x v)
      (mfderiv (𝓡 3) (𝓡 3) (R.cn0 U hU) x w) =
        (I.pXG.cKh U g).inner x v w := by
  rw [R.fZ3] at hx
  have hd (z : Qd (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (R.cn0 U hU) x z =
        mfderiv (𝓡 3) (𝓡 3) R.collapse x.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → M) x z) :=
    mfderiv_comp_apply x
      (((R.cCe x (I.cvn hx)).contMDiffAt
        (I.bMM.isOpen.mem_nhds
          (I.cvn hx))).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) x) z
  rw [hd v, hd w]
  exact R.bTJ x (Or.inl hx) _ _
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
private theorem jX9 :
    IsOpen (g₀.metric.ball 0 (g₀.s9.radius + 5)) := by
  rw [adY.bf2 g₀
    (by linarith [g₀.s9.radius_pos])]
  exact Metric.isOpen_ball
theorem yfG {x : cZ}
    (hx : x ∈ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) R.at6 x) := by
  have hf := ((R.c2I x hx).contMDiffAt
    (jX9.mem_nhds hx)).mdifferentiableAt (by simp)
  have hg := (R.cHO _ (mem_image_of_mem _ hx)).mdifferentiableWithinAt
    (by simp)
  have hc := (hg.hasMFDerivWithinAt.comp x (hf.hasMFDerivAt.hasMFDerivWithinAt
    (s := g₀.metric.ball 0 (g₀.s9.radius + 5)))
    (mapsTo_image _ _)).hasMFDerivAt (jX9.mem_nhds hx)
  have heq : R.ddi ∘ R.at6 =ᶠ[𝓝 x] id := by
    filter_upwards [jX9.mem_nhds hx] with y hy
    exact R.dqo hy
  have hd := hc.mfderiv
  rw [heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3), mfderiv_id] at hd
  have hinj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) R.at6 x) := by
    intro v w hvw
    have hv := congrArg (fun L => L v) hd
    have hw := congrArg (fun L => L w) hd
    exact hv.trans ((congrArg _ hvw).trans hw.symm)
  let : FiniteDimensional ℝ (Qd (𝓡 3) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : cZ → Type _) _
  let : FiniteDimensional ℝ (Qd (𝓡 3) (R.at6 x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin 3))
      (Qd (𝓡 3) : R.output.carrier → Type _) _
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv (𝓡 3) (𝓡 3) R.at6 x).toLinearMap) rfl).mp hinj⟩
theorem l8F {V : Set cZ} (hV : IsOpen V)
    (hsub : V ⊆ g₀.metric.ball 0 (g₀.s9.radius + 5)) :
    IsOpen (R.at6 '' V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hs := (R.c2I x (hsub hx)).contMDiffAt
    (jX9.mem_nhds (hsub hx))
  rw [← Poincare.bVy hs
    (R.yfG (hsub hx))]
  exact Filter.image_mem_map (hV.mem_nhds hx)
def cKk (_R : aCQ g₀ I) : ℝ :=
  adY.auy g₀ (g₀.s9.radius + 4)
theorem jX5 : 0 < R.cKk :=
  (adY.bPU g₀ _).mpr
    (by linarith [g₀.s9.radius_pos])
theorem cvo :
    Metric.closedBall (0 : cZ) R.cKk ⊆
      g₀.metric.ball 0 (g₀.s9.radius + 5) := by
  change Metric.closedBall 0 (adY.auy g₀
    (g₀.s9.radius + 4)) ⊆ _
  rw [← adY.iuL g₀
    (by linarith [g₀.s9.radius_pos])]
  intro x hx
  exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
    (by linarith [g₀.s9.radius_pos])).mpr (by linarith))
theorem foI :
    R.at6 '' Metric.closedBall 0 R.cKk =
      closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
  rw [← R.jRY]
  congr 1
  exact (adY.iuL g₀
    (by linarith [g₀.s9.radius_pos])).symm
theorem l8G :
    R.at6 '' Metric.sphere 0 R.cKk =
      R.collapse '' I.b9.lK := by
  have hball : g₀.metric.ball 0 (g₀.s9.radius + 4) =
      Metric.ball 0 R.cKk :=
    adY.bf2 g₀
      (by linarith [g₀.s9.radius_pos])
  have hopen : IsOpen (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
    rw [hball]
    exact R.l8F Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans R.cvo)
  rw [R.bTK, frontier, hopen.interior_eq, ← R.foI, hball]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ (Metric.sphere_subset_closedBall hx), ?_⟩
    rintro ⟨z, hz, hzx⟩
    have bcz : z = x := R.dqo.injOn
      (R.cvo (Metric.ball_subset_closedBall hz))
      (R.cvo (Metric.sphere_subset_closedBall hx)) hzx
    subst z
    exact (not_lt_of_ge (Metric.mem_sphere.mp hx).ge) (Metric.mem_ball.mp hz)
  · rintro ⟨⟨x, hx, rfl⟩, hout⟩
    refine ⟨x, ?_, rfl⟩
    apply Metric.mem_sphere.mpr
    exact le_antisymm (Metric.mem_closedBall.mp hx)
      (le_of_not_gt (fun hlt => hout (mem_image_of_mem _ (Metric.mem_ball.mpr hlt))))
def l8D :
    Metric.closedBall (0 : cZ) R.cKk ≃ₜ
      closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) where
  toFun x := ⟨R.at6 x.val, R.foI ▸ mem_image_of_mem _ x.property⟩
  invFun y := ⟨R.ddi y.val, by
    obtain ⟨x, hx, hxy⟩ := R.foI.superset y.property
    rw [← hxy, R.dqo (R.cvo hx)]
    exact hx⟩
  left_inv x := Subtype.ext (R.dqo (R.cvo x.property))
  right_inv y := by
    apply Subtype.ext
    apply R.lTL
    exact image_mono R.cvo
      (R.foI.superset y.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (R.c2I.continuousOn.mono R.cvo).domRestrict
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply (R.cHO.continuousOn.mono ?_).domRestrict
    rw [← R.foI]
    exact image_mono R.cvo
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
include I
theorem b2v [Nonempty C.carrier] (t : ℝ) (ht : 0 ≤ t) :
    Nonempty (ajG.slice F T C R t).carrier := by
  by_cases h : t < T
  · obtain ⟨x⟩ := I.b2v t (I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht, h⟩))
    exact ⟨ajG.bel F T C R t h x⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty C.carrier)
    exact ⟨ajG.dFD F T C R t (le_of_not_gt h) x⟩
theorem aLV (hC : Qg (univ : Set C.carrier))
    (t : ℝ) (ht : 0 ≤ t) : Qg (univ : Set (ajG.slice F T C R t).carrier) := by
  by_cases h : t < T
  · exact a11.relabel
      (C := fun p => Qg (univ : Set p.1.carrier))
      (ajG.bA9 F T C R h).symm
      (F.aLV t (I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht, h⟩)))
  · exact a11.relabel
      (C := fun p => Qg (univ : Set p.1.carrier))
      (ajG.cnY F T C R (le_of_not_gt h)).symm hC
theorem cJs (hC : chd C)
    (t : ℝ) (ht : 0 ≤ t) : chd (ajG.slice F T C R t) := by
  by_cases h : t < T
  · simpa only [ajG.slice, ajG.family, if_pos h] using
      F.cJs t
        (I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht, h⟩))
  · simpa only [ajG.slice, ajG.family, if_neg h] using hC
theorem cJt : ∀ x : (ajG.slice F T C R 0).carrier,
    (ajG.connection F T C R 0).iQ x ≤ 1 ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
          m7 (ajG.metric F T C R 0)
            ((ajG.metric F T C R 0).ball x r) := by
  have hcopy (p q : a11.bln.{u}) (h : p = q)
      (D : aO p.2)
      (hD : ∀ x : p.1.carrier, D.iQ x ≤ 1 ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 →
          ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
            m7 p.2 (p.2.ball x r)) :
      ∀ x : q.1.carrier,
        (a11.relabel (C := fun z => aO z.2) h D).iQ x ≤ 1 ∧
          ∀ r : ℝ, 0 < r → r ≤ 1 →
            ENNReal.ofReal (a3R.toReal * r ^ 3 / 2) ≤
              m7 q.2 (q.2.ball x r) := by
    subst q
    exact hD
  unfold ajG.connection
  rw [dif_pos I.a6V]
  exact hcopy ⟨F.slice 0, F.metric 0⟩ _
    (ajG.bA9 F T C R I.a6V).symm (F.connection 0) F.cJt
theorem bhC (hB : ENNReal.ofReal T < B) :
    F.vO ⊆ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B} := by
  intro t ht
  have h := I.azJ ▸ ht
  exact ⟨h.1, (ENNReal.ofReal_le_ofReal h.2.le).trans_lt hB⟩
theorem l8Z (t : ℝ) (ht : T < t) : t ∉ ajG.bUf F T := by
  rintro (h | h)
  · exact ht.ne' h
  · exact (ht.trans (I.azJ ▸ F.aiI h).2).false
end PoincareMT.alE.bpd
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
private theorem yte {G : uO.{u}}
    {F : kW.{u}} (H : aG8 G F) {s t : ℝ}
    (hs : s ∈ G.interval) (ht : t ∈ G.interval) {x : (G.slice s).carrier}
    {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
namespace apc
variable {F : kW.{u}} {W : al9 F}
  (H : apc W) {t epsilon : ℝ} (ht : t ∈ H.generalized.interval)
  (N : bfY F t epsilon)
include ht
theorem ytf (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) :
    t + s / N.b9.scale⁻¹ ^ 2 ∈ H.generalized.interval := by
  have hn := F.ao7 (N.cylinder.afN ⟨s, hs, rfl⟩)
  have hle : t + s / N.b9.scale⁻¹ ^ 2 ≤ t :=
    add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 N.cylinder.iO.le)
  rw [H.aPg] at ht ⊢
  exact W.aJd.out W.zero_mem ht ⟨hn, hle⟩
theorem dS7 (l7 : t ∉ F.lG) :
    ∃ Q : zS H.generalized t epsilon,
      H.history.forward t ht Q.center = N.b9.center ∧ Q.scale = N.b9.scale := by
  classical
  rcases N with ⟨b9, hepsilon, aeS, cylinder, yP, lZ⟩
  subst epsilon
  let N : bfY F t b9.epsilon :=
    ⟨b9, rfl, aeS, cylinder, yP, lZ⟩
  let f := H.jY6 t ht l7
  let U := f ⁻¹' N.b9.carrier
  let coordinate : e8 → (H.generalized.slice t).carrier :=
    f.symm ∘ N.b9.cO
  let inverse := N.b9.dD ∘ f
  let fU : U ≃ₜ N.b9.carrier := f.toHomeomorph.sets rfl
  have jU (z : e8) (hz : z.2 ∈ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹) :
      N.b9.cO z ∈ N.b9.carrier := by
    have heq := N.b9.cO_eq (z.1, ⟨z.2, hz⟩)
    exact heq ▸ (N.b9.coordinate (z.1, ⟨z.2, hz⟩)).property
  have bVx : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ coordinate
      (univ ×ˢ Ioo (-N.b9.epsilon⁻¹) N.b9.epsilon⁻¹) :=
    f.symm.contMDiff.comp_contMDiffOn N.b9.acz
  have htime := H.ytf ht N
  obtain ⟨d, hd, d7⟩ := H.cJP (F.slice t) t
    (N.b9.scale⁻¹ ^ 2) (Ioc (-1 : ℝ) 0) N.b9.carrier N.b9.rO htime
    N.cylinder (fun _ hs => N.cylinder.lVs hs)
  let c := d.dU8 f
  have hscalar : (H.generalized.connection t).aF (f.symm N.b9.center) =
      N.b9.connection.aF N.b9.center := by
    rw [← H.aBH t ht]
    change (F.connection t).aF (f (f.symm N.b9.center)) = _
    rw [f.apply_symm_apply, N.a9U]
  have hzero : ∀ h x, x ∈ U → c.aaF 0 h x = (⟨t, x⟩ : H.generalized.point) := by
    intro h x hx
    apply Sigma.ext (by simp [abI.aaF])
    apply yte H.history (htime 0 h) ht (by simp)
    exact (heq_of_eq (hd 0 h (f x) hx)).trans (N.dpx h (f x) hx)
  have mK : aiP N.b9.epsilon (Ioc (-1 : ℝ) 0)
      (avJ c coordinate) := by
    apply aiP.congr (B' := azP N.cylinder
      N.b9.cO) ?_ N.aj0
    intro s hs z hz v w
    have hmem : f (coordinate z) ∈ N.b9.carrier := by
      simpa only [coordinate, Function.comp_apply, f.apply_symm_apply] using jU z hz
    have hdiff := (bVx.contMDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
    have hcomp : (f ∘ coordinate) = N.b9.cO := by
      funext y
      exact f.apply_symm_apply _
    have hderiv : (mfderiv (𝓡 3) (𝓡 3) f (coordinate z)).comp
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z := by
      rw [← mfderiv_comp z (f.contMDiff.mdifferentiable (by simp) _) hdiff, hcomp]
    have hv (v : aiK z) :
        mfderiv (𝓡 3) (𝓡 3) f (coordinate z)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) coordinate z v) =
        mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) N.b9.cO z v :=
      congrArg (fun A => A v) hderiv
    simp only [avJ, azP, dif_pos hs]
    rw [d.iy5 f N.b9.rO s hs (coordinate z) hmem,
      hv v, hv w]
    change d.abL s hs (f (f.symm (N.b9.cO z))) _ _ = _
    rw [f.apply_symm_apply]
    exact d7 s hs (N.b9.cO z) (jU z hz) _ _
  let Q : zS H.generalized t N.b9.epsilon := {
    epsilon_pos := N.b9.epsilon_pos
    center := f.symm N.b9.center
    aiy := hscalar.symm ▸ N.b9.aiy
    scale := N.b9.scale
    iO := N.b9.iO
    bII := by rw [hscalar]; exact N.b9.aye
    carrier := U
    rO := N.b9.rO.preimage f.continuous
    coordinate := N.b9.coordinate.trans fU.symm
    cO := coordinate
    cO_eq := by
      intro z
      change f.symm (N.b9.coordinate z) = f.symm (N.b9.cO (z.1, z.2))
      rw [N.b9.cO_eq]
    acz := bVx
    dD := inverse
    aa3 := fun x hx => (N.b9.aa3 (f x) hx).2
    dD_left := by
      intro z
      change N.b9.dD (f (f.symm (N.b9.coordinate z))) = _
      rw [f.apply_symm_apply]
      exact N.b9.dD_left z
    dD_right := by
      intro x hx
      have h := congrArg Subtype.val (N.b9.dD_right (f x) hx)
      rw [N.b9.cO_eq] at h
      change f.symm (N.b9.cO (N.b9.dD (f x))) = x
      rw [h, f.symm_apply_apply]
    afX := N.b9.afX.comp
      f.contMDiff.contMDiffOn (fun _ hx => hx)
    lK := f ⁻¹' N.b9.lK
    amF := by
      ext x
      change (f x ∈ N.b9.lK) ↔ x ∈ coordinate '' (univ ×ˢ {0})
      rw [N.b9.amF]
      constructor
      · rintro ⟨z, hz, hzx⟩
        exact ⟨z, hz, by dsimp only [coordinate, Function.comp_apply]; rw [hzx, f.symm_apply_apply]⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (f.apply_symm_apply _).symm⟩
    aay := by
      change f (f.symm N.b9.center) ∈ N.b9.lK
      rw [f.apply_symm_apply]
      exact N.b9.aay
    abQ := fun _ hx => N.b9.abQ hx
    alC := c
    bWY := hzero
    aj0 := mK }
  exact ⟨Q, f.apply_symm_apply _, rfl⟩
theorem ytg (l7 : t ∉ F.lG) (C : ℝ)
    (x : (H.generalized.slice t).carrier)
    (hcenter : N.b9.center = H.history.forward t ht x) :
    aRg t x epsilon C := by
  obtain ⟨Q, hQ, _⟩ := H.dS7 ht N l7
  exact .b9 Q ((H.history.az5 t ht).injective (hQ.trans hcenter))
end apc
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aRq
variable {F : kW.{u}} {T : ℝ} (L : aRq F T)
  {a : ℝ} (ha : L.start < a) (haT : a < T)
include ha in
theorem dVu : Ico a T ⊆ Ico L.start T :=
  fun _ ht => ⟨ha.le.trans ht.1, ht.2⟩
include ha in
theorem gKx (t : ℝ) (ht : t ∈ Ico a T) : t ∉ F.lG :=
  fun ae3 => disjoint_left.mp L.dD8 ae3 ⟨ha.trans_le ht.1, ht.2⟩
def ysu : bY 3 (F.slice L.start).carrier (Ico a T) where
  metric := L.flow.metric
  connection := L.flow.connection
  interval := ordConnected_Ico
  nontrivial := by
    obtain ⟨b, hab, hbT⟩ := exists_between haT
    exact ⟨a, ⟨le_rfl, haT⟩, b, ⟨hab.le, hbT⟩, hab.ne⟩
  smooth := L.flow.smooth.mono (prod_mono (L.dVu ha) Subset.rfl)
  equation t ht x v w :=
    (L.flow.equation t (L.dVu ha ht) x v w).mono
      (L.dVu ha)
noncomputable def p1s :
    rJ F (F.slice L.start) 0 1 (Ico a T) univ where
  iO := zero_lt_one
  aJd := ordConnected_Ico
  afN := by simpa using (L.afN.trans' (L.dVu ha))
  forward s hs := L.identify
    ⟨0 + s / 1, by simpa only [div_one, zero_add] using L.dVu ha hs⟩
  inverse s hs := (L.identify
    ⟨0 + s / 1, by simpa only [div_one, zero_add] using L.dVu ha hs⟩).symm
  aa6 _ _ := Diffeomorph.contMDiff _ |>.contMDiffOn
  yF _ _ := Diffeomorph.contMDiff _ |>.contMDiffOn
  tA s hs x _ := (L.identify ⟨0 + s / 1, _⟩).left_inv x
  z7 s hs x _ := (L.identify ⟨0 + s / 1, _⟩).right_inv x
  aNd b c hbc hJ hS s hs t ht hs' ht' x _ :=
    L.ea3 b c hbc hJ hS _ _ hs' ht' _ _ x
  bcA s hs hS := by
    exact (L.gKx ha s hs (by simpa only [div_one, zero_add] using hS)).elim
  aVR s hs hS := by
    exact (L.gKx ha s hs (by simpa only [div_one, zero_add] using hS)).elim
  aY5 s hs hS := by
    exact (L.gKx ha s hs (by simpa only [div_one, zero_add] using hS)).elim
end PoincareMT.aRq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem btn.ysb (P : btn.{u})
    {F : kW.{u}} {T : ℝ} {L : aRq F T}
    (R : dFO L) (b : R.history.generalized.alS)
    (t : ℝ) (ht : t ∈ (R.history.generalized.box b).interval)
    (x : (R.history.generalized.box b).carrier.carrier) :
    ((R.history.generalized.box b).flow.connection t).aF x =
      (F.connection t).aF
        (R.history.history.forward t (ba0 _ b ht)
          ((R.history.generalized.box b).forward t ht x)) := by
  let G := R.history.generalized
  let V := R.geometry.realization
  let gauges := P.m12.gauges G.point Sigma.fst (aDq.l9.dBz G)
    V.e9 V.slices V.oZ V.jN R.geometry.wC
  let calculus := gauges.fge (G.box b).carrier.carrier
    (aDq.l9.bdP G b)
    (aDq.l9.cKo G V b).toaFv
    (aDq.l9.p1p G V b).toaX3
    (G.box b).flow.connection
  exact (calculus.scalar_eq ⟨t, ht⟩ x).trans
    (P.ysl R t (ba0 G b ht) ((G.box b).forward t ht x))
namespace bfZ
variable {S : afB.{u}} (A : bfZ S)
  {p : afC S.constants} {F : kW.{u}}
  {O : adG F} (hp : S.avL p)
  (old : apF p F O)
  {Q : cbO.{u} p} {N : bMu p Q}
  (controls : dcK p F O Q N)
  {L : aRq F O.H} (R : dFO L)
include hp old controls in
theorem ysm (t : ℝ) (ht : t ∈ R.history.generalized.interval)
    (x : (R.history.generalized.slice t).carrier)
    (hQ : (A.ch5 N.nO)⁻¹ ^ 2 ≤
      (R.history.generalized.connection t).aF x)
    (v : Qd (𝓡 3) x) (hv : (R.history.generalized.metric t).inner x v v = 1) :
    |mvfderiv (𝓡 3) (R.history.generalized.connection t).aF x v| ≤
      S.aiz.awW *
        (R.history.generalized.connection t).aF x ^ (3 / 2 : ℝ) := by
  apply R.history.lM6 _ (A.continuation hp old controls) t ht x
    ((A.p1n N.r_pos).le.trans hQ) v hv
  intro s hs
  exact (show s ∈ L.cvl.interval from R.history.aPg ▸ hs)
include old in
theorem p1q (t : ℝ) (ht : t ∈ R.history.generalized.interval) :
    aUJ (R.history.generalized.connection t) t := by
  have htO : t ∈ abg O :=
    (show t ∈ L.cvl.interval from R.history.aPg ▸ ht)
  exact R.history.p1r t ht (old.amQ t htO (O.adn htO))
include old in
theorem ysn (t : ℝ) (ht : t ∈ R.history.generalized.interval)
    (x : (R.history.generalized.slice t).carrier) :
    -6 ≤ (R.history.generalized.connection t).aF x := by
  have htO : t ∈ abg O :=
    (show t ∈ L.cvl.interval from R.history.aPg ▸ ht)
  exact R.history.clO t ht (old.amQ t htO (O.adn htO)) x
include hp old controls in
theorem yso
    (hstart : wO p.i ≤ O.H)
    (j6 : O.H < wO (p.i + 1)) :
    F.parameters.r O.H = N.nO ∧
      F.parameters.h O.H = S.setup.selector.h
        (F.parameters.delta O.H * N.nO) (F.parameters.delta O.H) ∧
      F.parameters.delta O.H * N.nO < A.ch5 N.nO := by
  have h := A.ysp hp old controls hstart j6
  refine ⟨h.1, h.2.1, A.ysq old hp N.r_pos ?_ O.H O.bMv.le⟩
  exact N.evT.trans ((p.bd5 _).trans_eq
    (congrArg a76.epsilon hp.ayk))
end bfZ
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aDq.l9
variable {F : uO.{u}}
  (R : bDt (bT8 F))
def dFR (t : ℝ) : (F.slice t).carrier → R.e9.Point :=
  fun x => ⟨t, x⟩
theorem ytu (t : ℝ)
    (S : fo5 R.e9 t (R.slices t) (edy F t)) :
    Qq (𝓡 3) (gI 3) ∞ (dFR R t) := by
  let := (R.slices t).chartedSpace
  let := (R.slices t).isManifold
  have h := (R.slices t).aBh.comp S.identification.contMDiff
  exact h.congr (fun x => (S.b5T x).symm)
noncomputable def dre (p : R.e9.Point)
    (v w : ahC 3) : ℝ :=
  R.e9.q8.inner p (R.e9.aou p v)
    (R.e9.aou p w)
theorem ytv (t : ℝ)
    (S : fo5 R.e9 t (R.slices t) (edy F t))
    (x : (F.slice t).carrier) (v w : Qd (𝓡 3) x) :
    dre R (dFR R t x)
      (mfderiv (𝓡 3) (gI 3) (dFR R t) x v)
      (mfderiv (𝓡 3) (gI 3) (dFR R t) x w) =
      (F.metric t).inner x v w := by
  have hv := S.iBO x v
  have hw := S.iBO x w
  change ((R.slices t).aoE (S.identification x)
      (mfderiv (𝓡 3) (𝓡 3) S.identification x v)).val =
    mfderiv (𝓡 3) (gI 3) (dFR R t) x v at hv
  change ((R.slices t).aoE (S.identification x)
      (mfderiv (𝓡 3) (𝓡 3) S.identification x w)).val =
    mfderiv (𝓡 3) (gI 3) (dFR R t) x w at hw
  calc
    _ = dre R (S.identification x).val
        ((R.slices t).aoE (S.identification x)
          (mfderiv (𝓡 3) (𝓡 3) S.identification x v)).val
        ((R.slices t).aoE (S.identification x)
          (mfderiv (𝓡 3) (𝓡 3) S.identification x w)).val := by
      rw [hv, hw]
      exact congrArg (fun p => dre R p
        (mfderiv (𝓡 3) (gI 3) (dFR R t) x v)
        (mfderiv (𝓡 3) (gI 3) (dFR R t) x w))
        (S.b5T x).symm
    _ = (R.slices t).abN.inner (S.identification x)
        (mfderiv (𝓡 3) (𝓡 3) S.identification x v)
        (mfderiv (𝓡 3) (𝓡 3) S.identification x w) := by
      simp only [dre, R.e9.bIL]
      exact ((R.slices t).ahN _ _ _).symm
    _ = _ := S.ahN x v w
variable {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
  (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
noncomputable def eO3 : aPa (clZ R e hI) :=
  Classical.choice (R.compatible.d7P U _ (clZ R e hI))
theorem eO4
    (M : aPa (clZ R e hI)) (s : J.domain)
    (S : fo5 R.e9 (a + s.val / q) (R.slices (a + s.val / q))
      (edy F (a + s.val / q)))
    (x : U) (v w : Qd (𝓡 3) x) :
    (M.metric (a + s.val / q)).inner x v w =
      e.abL s.val s.property x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) / q := by
  let t : (R.oZ.interval (ap5 a q e.iO J)).Point :=
    (bCH a q e.iO J).symm s
  let f := f0b e s
  have hfun : (fun y : U => (clZ R e hI).tol9 (t, y)) =
      dFR R (a + s.val / q) ∘ f :=
    funext (dUR R e s)
  have hd (z : Qd (𝓡 3) x) :
      (M.abS t x z).val =
        mfderiv (𝓡 3) (gI 3) (dFR R (a + s.val / q)) (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x z) := by
    rw [M.abS_eq]
    have heq := congrArg
      (fun l : U → R.e9.Point =>
        (mfderiv (𝓡 3) (gI 3) l x z : ahC 3)) hfun
    exact heq.trans (mfderiv_comp_apply x
      ((ytu R _ S (f x)).mdifferentiableAt (by simp))
      ((jYy e s x).mdifferentiableAt (by simp)) z)
  calc
    _ = dre R ((clZ R e hI).tol9 (t, x))
        (M.abS t x v).val (M.abS t x w).val := by
      simp only [dre, R.e9.bIL]
      exact M.ahN t x v w
    _ = dre R (dFR R (a + s.val / q) (f x))
        (mfderiv (𝓡 3) (gI 3) (dFR R (a + s.val / q)) (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x v))
        (mfderiv (𝓡 3) (gI 3) (dFR R (a + s.val / q)) (f x)
          (mfderiv (𝓡 3) (𝓡 3) f x w)) := by
      rw [hd, hd]
      exact congrArg (fun p => dre R p _ _) (congrFun hfun x)
    _ = (F.metric (a + s.val / q)).inner (f x)
        (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) :=
      ytv R _ S (f x) _ _
    _ = _ := by
      have hf := (e.aa6 s.val s.property x.val x.property).contMDiffAt
        (U.isOpen.mem_nhds x.property)
      have hder := mfderiv_comp x (hf.mdifferentiableAt (by simp))
        (contMDiff_subtype_val (n := ∞) x |>.mdifferentiableAt (by simp))
      change mfderiv (𝓡 3) (𝓡 3) f x = _ at hder
      rw [hder]
      dsimp only [abI.abL, ContinuousLinearMap.comp_apply]
      field_simp [e.iO.ne']
      rfl
end PoincareMT.aDq.l9
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}}
  (R : GeneralizedFlowCarrierConclusion (bT8 F))
  {C : l5.{u}} {a q : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C a q J.domain U)
theorem yjm
    (hI : (ap5 a q e.iO J).domain ⊆ F.interval)
    (hopen : IsOpen (ap5 a q e.iO J).domain) :
    Topology.IsOpenEmbedding (ato R e) := by
  have hnhds (p :
      (R.oZ.interval (ap5 a q e.iO J)).Point × U) :
      map (ato R e) (𝓝 p) = 𝓝 (ato R e p) := by
    obtain ⟨D⟩ := iA3 R e hI p
    let pL : (R.oZ.interval D.interval).Point × U :=
      (⟨p.1.val, D.aCc⟩, p.2)
    let pB : (R.oZ.interval (bdP F D.box)).Point ×
        (F.box D.box).carrier.carrier :=
      (⟨p.1.val, D.b0J D.aCc⟩, D.wA p.2)
    let inc := aGP (R.oZ.interval D.interval)
      (R.oZ.interval (ap5 a q e.iO J)) D.subset
    let buR := aGP (R.oZ.interval D.interval)
      (R.oZ.interval (bdP F D.box)) D.b0J
    have iA4 : IsOpen D.interval.domain := by
      have h := hopen.isOpenEmbedding_subtypeVal.isOpenMap _ D.bi9
      have heq : (Subtype.val :
          (ap5 a q e.iO J).domain → ℝ) ''
          {t | t.val ∈ D.interval.domain} = D.interval.domain := by
        ext t
        constructor
        · rintro ⟨s, hs, rfl⟩
          exact hs
        · intro ht
          exact ⟨⟨t, D.subset ht⟩, ht, rfl⟩
      rwa [heq] at h
    have hinc : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ inc :=
      R.foR _ _ D.subset D.bi9
    have jYv : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ buR :=
      R.foR _ _ D.b0J (iA4.preimage continuous_subtype_val)
    have hmap : map (Prod.map inc (id : U → U)) (𝓝 pL) = 𝓝 p :=
      (hinc.isOpenMap.prodMap IsOpenMap.id).map_nhds_eq
        (hinc.contMDiff.continuous.prodMap continuous_id).continuousAt
    have oD : map D.wA (𝓝 p.2) = 𝓝 (D.wA p.2) := by
      apply Poincare.bVy D.wA_smooth
      let L : Qa ℝ (Fin 3) ≃ₗ[ℝ] Qa ℝ (Fin 3) :=
        LinearEquiv.ofInjectiveEndo
          (mfderiv (𝓡 3) (𝓡 3) D.wA p.2).toLinearMap D.wA_injective
      exact L.bijective
    have htime : map buR (𝓝 pL.1) = 𝓝 pB.1 :=
      jYv.isOpenMap.map_nhds_eq jYv.contMDiff.continuous.continuousAt
    have agg : map (Prod.map buR D.wA) (𝓝 pL) = 𝓝 pB := by
      rw [nhds_prod_eq, ← Filter.prod_map_map_eq', htime, oD, ← nhds_prod_eq]
    have hbase : ato R e p = blp F R D.box pB :=
      D.eWg.eq_of_nhds
    calc
      _ = map (ato R e ∘ Prod.map inc id) (𝓝 pL) := by
        rw [← map_map, hmap]
      _ = map (blp F R D.box ∘ Prod.map buR D.wA) (𝓝 pL) :=
        Filter.map_congr D.eWg
      _ = map (blp F R D.box) (𝓝 pB) := by rw [← map_map, agg]
      _ = 𝓝 (blp F R D.box pB) := (F.ctu D.box).map_nhds_eq pB
      _ = _ := congrArg nhds hbase.symm
  have hop : IsOpenMap (ato R e) := by
    intro V hV
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨p, hp, rfl⟩
    rw [← hnhds p]
    exact image_mem_map (hV.mem_nhds hp)
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (eVm R e).continuous (eVm R e).injective hop
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
variable {F : uO.{u}}
  (R : GeneralizedFlowCarrierConclusion (bT8 F))
  {C : l5.{u}} {origin scale : ℝ} {J : mO}
  {U : TopologicalSpace.Opens C.carrier}
  (e : abI F C origin scale J.domain U)
theorem pYB
    {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    {gamma : ℝ → R.e9.Point} {xi : ℝ → C.carrier}
    (kN : Qi gamma (Icc a b)) (hxi : Qi xi (Icc a b))
    (beta : ℝ → (R.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (heq : EqOn (ato R e ∘ beta) gamma (Ioo a b))
    (apV : EqOn (fun t => (beta t).2.val) xi (Ioo a b))
    (p : (R.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (hp : gamma r = ato R e p) : xi r = p.2.val := by
  let : NeBot (𝓝[Ioo a b] r) := mem_closure_iff_nhdsWithin_neBot.mp
    (by simpa only [closure_Ioo hab.ne] using hr)
  have hg := (kN r hr).mono Ioo_subset_Icc_self
  have hx := (hxi r hr).mono Ioo_subset_Icc_self
  have z8 : Tendsto (ato R e ∘ beta) (𝓝[Ioo a b] r)
      (𝓝 (ato R e p)) := by
    rw [← hp]
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq ht).symm
  have aam : Tendsto beta (𝓝[Ioo a b] r) (𝓝 p) :=
    (eVm R e).isInducing.tendsto_nhds_iff.mpr z8
  have ag1 : Tendsto (fun t => (beta t).2.val) (𝓝[Ioo a b] r) (𝓝 p.2.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp aam
  have hfinal : Tendsto xi (𝓝[Ioo a b] r) (𝓝 p.2.val) := by
    apply ag1.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact apV ht
  exact tendsto_nhds_unique hx hfinal
theorem pYC
    {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    {gamma : ℝ → R.e9.Point} {xi : ℝ → C.carrier}
    (kN : Qi gamma (Icc a b)) (hxi : Qi xi (Icc a b))
    (beta : ℝ → (R.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (heq : EqOn (ato R e ∘ beta) gamma (Ioo a b))
    (apV : EqOn (fun t => (beta t).2.val) xi (Ioo a b))
    (lB : ∀ t ∈ Ioo a b, (beta t).1.val = R.e9.rW (gamma t))
    (gJ7 : R.e9.rW (gamma r) ∈
      (ap5 origin scale e.iO J).domain)
    (cKl : xi r ∈ U) :
    gamma r = ato R e
      (⟨R.e9.rW (gamma r), gJ7⟩, ⟨xi r, cKl⟩) := by
  let : Qc (ModelProd (EuclideanHalfSpace 1) (Qa ℝ (Fin 3)))
      F.point := R.e9.chartedSpace
  let : NeBot (𝓝[Ioo a b] r) := mem_closure_iff_nhdsWithin_neBot.mp
    (by simpa only [closure_Ioo hab.ne] using hr)
  have hg := (kN r hr).mono Ioo_subset_Icc_self
  have hx := (hxi r hr).mono Ioo_subset_Icc_self
  have htime : Tendsto (fun t => (beta t).1) (𝓝[Ioo a b] r)
      (𝓝 (⟨R.e9.rW (gamma r), gJ7⟩ :
        (R.oZ.interval
          (ap5 origin scale e.iO J)).Point)) := by
    apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply (R.e9.bdJ.continuous.continuousAt.tendsto.comp hg).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (lB t ht).symm
  have oD : Tendsto (fun t => (beta t).2) (𝓝[Ioo a b] r)
      (𝓝 (⟨xi r, cKl⟩ : U)) := by
    apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    apply hx.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (apV ht).symm
  have z8 := (eVm R e).continuous.continuousAt.tendsto.comp
    (htime.prodMk_nhds oD)
  have hfinal : Tendsto gamma (𝓝[Ioo a b] r)
      (𝓝 (ato R e
        (⟨R.e9.rW (gamma r), gJ7⟩, ⟨xi r, cKl⟩))) := by
    apply z8.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact heq ht
  exact tendsto_nhds_unique hg hfinal
theorem yjp
    {a b : ℝ} (hab : a < b)
    {gamma : ℝ → R.e9.Point} {xi : ℝ → C.carrier}
    (kN : Qi gamma (Icc a b)) (hxi : Qi xi (Icc a b))
    (beta : ℝ → (R.oZ.interval
      (ap5 origin scale e.iO J)).Point × U)
    (heq : EqOn (ato R e ∘ beta) gamma (Ioo a b))
    (apV : EqOn (fun t => (beta t).2.val) xi (Ioo a b))
    (lB : ∀ t ∈ Ioo a b, (beta t).1.val = R.e9.rW (gamma t))
    (l9j : R.e9.rW (gamma a) ∈
      (ap5 origin scale e.iO J).domain)
    (hout : gamma a ∉ range (ato R e)) : xi a ∈ frontier (U : Set C.carrier) := by
  have hnot : xi a ∉ U := by
    intro hU
    exact hout ⟨_, (pYC R e hab ⟨le_rfl, hab.le⟩
      kN hxi beta heq apV lB l9j hU).symm⟩
  have hmaps : MapsTo xi (Ioo a b) U := by
    intro t ht
    rw [← apV ht]
    exact (beta t).2.property
  have hcl := hmaps.closure_of_continuousOn (by
    simpa only [closure_Ioo hab.ne] using hxi)
  have ha : a ∈ closure (Ioo a b) := by
    simp only [closure_Ioo hab.ne, mem_Icc]
    exact ⟨le_rfl, hab.le⟩
  rw [frontier, U.isOpen.interior_eq]
  exact ⟨hcl ha, hnot⟩
end PoincareMT.Proofs.wI
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M45
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem iBG {g h : RiemannianMetric n M}
    (D : aO g) (E : aO h) (hgh : g = h) (x : M) :
    D.iQ x = E.iQ x := by
  subst h
  exact D.dyg E x
theorem yrT {g : RiemannianMetric n M}
    (D E : aO g) (x : M) (v w : Qd (𝓡 n) x) :
    D.e4 x v w = E.e4 x v w := by
  simp only [aO.e4, D.bHY E]
theorem yrU [CompactSpace M]
    {T : ℝ} (hT : 0 < T) (ios : T ≤ 1 / 16)
    (F : bY n M (Ico 0 T))
    (oC : ∀ x : M, (F.connection 0).iQ x ≤ 1) :
    ∀ t ∈ Ico 0 T, ∀ x : M, (F.connection t).iQ x ≤ 2 := by
  intro t ht x
  let b := (t + T) / 2
  have hb : 0 < b := by dsimp [b]; linarith [ht.1]
  have hbT : b < T := by dsimp [b]; linarith [ht.2]
  have hsub : Icc 0 b ⊆ Ico 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt hbT⟩
  let G := Poincare.Geometry.bY.ad8.asr F hsub
    ordConnected_Icc ⟨0, ⟨le_rfl, hb.le⟩, b, ⟨hb.le, le_rfl⟩, hb.ne⟩
  exact gxv hb G oC t
    ⟨ht.1, le_min (by dsimp [b]; linarith [ht.2]) (ht.2.le.trans ios)⟩ x
noncomputable def p1j {J : Set ℝ} (F : bY n M J)
    (D₀ : aO (F.metric 0)) : bY n M J := by
  classical
  let D (t : ℝ) : aO (F.metric t) :=
    if ht : t = 0 then ht.symm ▸ D₀ else F.connection t
  exact
    { metric := F.metric
      connection := D
      interval := F.interval
      nontrivial := F.nontrivial
      smooth := F.smooth
      equation := by
        intro t ht x v w
        rw [yrT (D t) (F.connection t)]
        exact F.equation t ht x v w }
theorem yrS [CompactSpace M]
    (hlocal : a6O n M)
    (g₀ : RiemannianMetric n M) (D₀ : aO g₀)
    (oC : ∀ x : M, D₀.iQ x ≤ 1) :
    ∃ F : bY n M (Icc 0 (1 / 16 : ℝ)),
      F.metric 0 = g₀ ∧ HEq (F.connection 0) D₀ ∧
      ∀ t ∈ Icc 0 (1 / 16 : ℝ), ∀ x : M,
        (F.connection t).iQ x ≤ 2 := by
  classical
  obtain ⟨T, hTB, _hT, F, hF⟩ := yrN
    hlocal g₀ (B := 1 / 16) (C := 2) (by
      intro T hT ios F hF
      apply yrU hT ios F
      intro x
      rw [iBG (F.connection 0) D₀ hF]
      exact oC x)
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc 0 (1 / 16 : ℝ) ⊆ Ico 0 T from
      fun _ ht => ⟨ht.1, ht.2.trans_lt hTB⟩)
    ordConnected_Icc ⟨0, by norm_num, 1 / 16, by norm_num, by norm_num⟩
  let D : aO (G.metric 0) := hF.symm ▸ D₀
  let H := p1j G D
  have hH0 : HEq (H.connection 0) D₀ := by
    simp only [H, p1j]
    exact eqRec_heq _ _
  refine ⟨H, hF, hH0, ?_⟩
  have kYi (x : M) : (H.connection 0).iQ x ≤ 1 := by
    rw [iBG (H.connection 0) D₀ hF]
    exact oC x
  intro t ht x
  exact gxv (by norm_num) H kYi t
    (by simpa only [min_self] using ht) x
end PoincareMT.M45
end
section
set_option maxSynthPendingDepth 12
open scoped ContDiff Topology
namespace PoincareMT.adY
theorem xkr (g₀ : k5)
    {K : Set cZ} (hK : Qg K) (m : ℕ) {eta : ℝ} (jh : 0 < eta) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ ∀ k : ℕ, k ≤ m → ∀ x ∈ K,
      ‖iteratedFDeriv ℝ k (eUJ g₀ a) x‖ < eta := by
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp
    (xkF g₀ hK m jh)
  let b := min d 1 / 2
  have hb : 0 < b := div_pos (lt_min hd zero_lt_one) (by norm_num)
  have hbd : b < d := by
    have h := min_le_left d 1
    dsimp [b]
    linarith only [h, hd]
  have hb1 : b < 1 := by
    have h := min_le_right d 1
    dsimp [b]
    linarith only [h]
  refine ⟨1 + b, by linarith only [hb], by linarith only [hb1], hbound ?_⟩
  simpa only [Real.dist_eq, add_sub_cancel_left, abs_of_pos hb] using hbd
theorem xku (g₀ : k5)
    {a R : ℝ} (ha : 1 < a) (hR : 0 < R) :
    R < acJ g₀ (a * auy g₀ R) := by
  have jD := (bPU g₀ R).mpr hR
  calc
    R = acJ g₀ (auy g₀ R) :=
      (cS0 g₀ R).symm
    _ < acJ g₀ (a * auy g₀ R) :=
      (aRr g₀) (by nlinarith only [ha, jD])
theorem xkt (C : ℝ)
    {R S : ℝ} (hRS : R < S) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon ≤ delta →
      0 < 1 - 6 * epsilon ∧
        R < Real.sqrt ((1 - 6 * epsilon) * Real.exp (-2 * C * epsilon)) * S := by
  let f : ℝ → ℝ := fun e => Real.sqrt ((1 - 6 * e) * Real.exp (-2 * C * e)) * S
  have hf : Qx f :=
    (Real.continuous_sqrt.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).mul continuous_const
  have hbase : R < f 0 := by simpa [f] using hRS
  have ae3 : ∀ᶠ e in nhds (0 : ℝ), R < f e ∧ e < 1 / 6 :=
    (hf.continuousAt.eventually (lt_mem_nhds hbase)).and
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 6))
  obtain ⟨d, hd, hbound⟩ := Metric.eventually_nhds_iff.mp ae3
  refine ⟨d / 2, by positivity, ?_⟩
  intro epsilon hepsilon he
  have hdist : dist epsilon 0 < d := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hepsilon]
    linarith only [he, hd]
  have h := hbound hdist
  exact ⟨by linarith only [h.2], h.1⟩
end PoincareMT.adY
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
section General
variable {M : Type u} [Qb M] [Qc E₃ M]
  [Qe (𝓡 3) ∞ M]
theorem eO6 (g : RiemannianMetric 3 M)
    {f : E₃ → M} {k : E₃ → E₃} {p : E₃}
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f (k p)) (hk : Qh ℝ ∞ k p) :
    g.c7 (f ∘ k) p =
      ContinuousLinearMap.bilinearComp (g.c7 f (k p))
        (fderiv ℝ k p) (fderiv ℝ k p) := by
  have hcomp := mfderiv_comp p (hf.mdifferentiableAt (by simp))
    (hk.contMDiffAt.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (f (k p)) (mfderiv (𝓡 3) (𝓡 3) (f ∘ k) p v)
    (mfderiv (𝓡 3) (𝓡 3) (f ∘ k) p w) = _
  rw [hcomp]
  rfl
theorem xkc (g : RiemannianMetric 3 M)
    {f : E₃ → M} (a : ℝ) (p : E₃)
    (hf : Ql (𝓡 3) (𝓡 3) ∞ f (a • p)) :
    g.c7 (fun x => f (a • x)) p =
      a ^ 2 • g.c7 f (a • p) := by
  have hd : Ql (𝓡 3) (𝓡 3) ∞ (fun x : E₃ => a • x) p :=
    (contDiff_id.const_smul a).contMDiff.contMDiffAt
  have hder : mfderiv (𝓡 3) (𝓡 3) (fun x : E₃ => a • x) p =
      a • ContinuousLinearMap.id ℝ E₃ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id p).const_smul a).fderiv
  have hcomp : mfderiv (𝓡 3) (𝓡 3) (fun x => f (a • x)) p =
      (mfderiv (𝓡 3) (𝓡 3) f (a • p)).comp (a • ContinuousLinearMap.id ℝ E₃) := by
    rw [← hder]
    exact mfderiv_comp p (hf.mdifferentiableAt (by simp))
      (hd.mdifferentiableAt (by simp))
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change g.inner (f (a • p))
    (mfderiv (𝓡 3) (𝓡 3) (fun x => f (a • x)) p v)
    (mfderiv (𝓡 3) (𝓡 3) (fun x => f (a • x)) p w) = _
  rw [hcomp]
  change g.inner (f (a • p))
    (mfderiv (𝓡 3) (𝓡 3) f (a • p) (a • v))
    (mfderiv (𝓡 3) (𝓡 3) f (a • p) (a • w)) =
      a ^ 2 * g.inner (f (a • p))
        (mfderiv (𝓡 3) (𝓡 3) f (a • p) v)
        (mfderiv (𝓡 3) (𝓡 3) f (a • p) w)
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
end General
theorem xkd (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)]
    (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    (h : RiemannianMetric 3 (azR.{u} g₀ L))
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 R) :
    h.c7 (ddq g₀ L a) p =
      a ^ 2 • h.c7 (bcF g₀ L) (a • p) := by
  apply xkc
  have hmem := lVc g₀ ha hR aSS hp
  exact (dEP g₀ L _ hmem).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hmem)
theorem xke (g₀ : k5)
    {L a R : ℝ} [Nonempty (azR.{u} g₀ L)]
    (ha : 0 < a) (hR : 0 < R)
    (aSS : a * auy g₀ R ≤ auy g₀ L)
    (h : RiemannianMetric 3 (azR.{u} g₀ L)) (lambda : ℝ)
    {p : cZ} (hp : p ∈ g₀.metric.ball 0 R) :
    lambda • h.c7 (ddq g₀ L a) p -
        g₀.metric.jd p =
      a ^ 2 • (lambda • h.c7 (bcF g₀ L) (a • p) -
        g₀.metric.jd (a • p)) + eUJ g₀ a p := by
  rw [xkd g₀ ha hR aSS h hp]
  unfold eUJ
  module
end PoincareMT.adY
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M32
private theorem xYQ
    {M : Type u} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    [Qk M] [Qr M] [T2Space M] [T3Space M]
    {g : RiemannianMetric 3 M} (N : d9 g) (hN : N.IsSeparating)
    {P : Set M} (hP : IsPreconnected P) (kO : Disjoint N.carrier P) :
    ∃ v ∈ N.carrier, v ∉ N.lK ∧
      Disjoint (connectedComponentIn N.lKᶜ v) P := by
  classical
  have aMf : (1 : ℝ) < N.epsilon⁻¹ :=
    (one_lt_inv₀ N.epsilon_pos).mpr (N.aiJ.trans (by norm_num))
  let q := (N.dD N.center).1
  have hpoint (a : ℝ) (ha : |a| = 1) :
      N.cO (q, a) ∈ N.carrier ∧
        (N.dD (N.cO (q, a))).2 = a := by
    have aHQ := abs_le.mp ha.le
    have hdom : (q, a) ∈ univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ :=
      ⟨mem_univ _, by constructor <;> linarith [aHQ.1, aHQ.2]⟩
    let w : axX N.epsilon := (q, ⟨a, hdom.2⟩)
    have hw := (N.coordinate w).property
    rw [N.cO_eq] at hw
    have hi := N.dD_left w
    rw [N.cO_eq] at hi
    exact ⟨hw, congrArg Prod.snd hi⟩
  let fY6 := N.cO (q, (-1 : ℝ))
  let fY7 := N.cO (q, (1 : ℝ))
  have hm := hpoint (-1) (by norm_num)
  have hp := hpoint 1 (by norm_num)
  have iyA : fY6 ∈ N.region (-N.epsilon⁻¹) 0 := by
    refine ⟨hm.1, ?_⟩
    rw [hm.2]
    constructor <;> linarith
  have ecU : fY7 ∈ N.region 0 N.epsilon⁻¹ := by
    refine ⟨hp.1, ?_⟩
    rw [hp.2]
    exact ⟨zero_lt_one, aMf⟩
  have hmS : fY6 ∉ N.lK := fun h => disjoint_left.mp
    (N.ca3 (-N.epsilon⁻¹) 0 (Or.inl le_rfl)) h iyA
  have hpS : fY7 ∉ N.lK := fun h => disjoint_left.mp
    (N.ca3 0 N.epsilon⁻¹ (Or.inr le_rfl)) h ecU
  let ec0 := connectedComponentIn N.lKᶜ fY6
  let eVK := connectedComponentIn N.lKᶜ fY7
  have hnot : ¬ ((ec0 ∩ P).Nonempty ∧ (eVK ∩ P).Nonempty) := by
    rintro ⟨hmP, hpP⟩
    let W := (ec0 ∪ P) ∪ eVK
    have hW : IsPreconnected W := by
      have hleft : IsPreconnected (ec0 ∪ P) :=
        isPreconnected_connectedComponentIn.union' hmP hP
      apply hleft.union' ?_ isPreconnected_connectedComponentIn
      obtain ⟨x, hxB, hxP⟩ := hpP
      exact ⟨x, Or.inr hxP, hxB⟩
    have iyB : fY6 ∈ W := Or.inl (Or.inl (mem_connectedComponentIn hmS))
    have l29 : fY7 ∈ W := Or.inr (mem_connectedComponentIn hpS)
    have xO : W ⊆ connectedComponent N.center := by
      rw [connectedComponent_eq (N.bhJ hm.1)]
      exact hW.subset_connectedComponent iyB
    have hWS : Disjoint W N.lK := by
      apply disjoint_left.mpr
      rintro x ((hx | hx) | hx) hxS
      · exact connectedComponentIn_subset N.lKᶜ fY6 hx hxS
      · exact disjoint_left.mp kO (N.abQ hxS) hx
      · exact connectedComponentIn_subset N.lKᶜ fY7 hx hxS
    exact N.fnR hN hW xO hWS
      ⟨⟨fY6, iyB, iyA⟩, ⟨fY7, l29, ecU⟩⟩
  by_cases hmP : Disjoint ec0 P
  · exact ⟨fY6, hm.1, hmS, hmP⟩
  · refine ⟨fY7, hp.1, hpS, ?_⟩
    by_contra hpP
    exact hnot ⟨not_disjoint_iff_nonempty_inter.mp hmP,
      not_disjoint_iff_nonempty_inter.mp hpP⟩
theorem xYP
    {F : uO.{u}} {T epsilon delta : ℝ}
    {E : awo F T} (horn : apt E epsilon)
    (N : aIR E delta) (kF : delta < 1 / 2) (rho : ℝ)
    (hsep : (atU N kF).IsSeparating)
    {P : Set (E.extended.slice T).carrier} (hP : IsPreconnected P)
    (fq : horn.aa4 ⊆ P)
    (nW : horn.carrier ∩ {x | (E.extended.connection T).aF x ≤
      rho⁻¹ ^ 2} ⊆ P)
    (hN : N.carrier ⊆ horn.carrier) (kO : Disjoint N.carrier P)
    (aAc : ∀ K₀ : Set (E.extended.slice T).carrier, K₀ ⊆ horn.carrier →
      (interior K₀).Nonempty → frontier K₀ ⊆ N.lK → ¬ Qg K₀) :
    ∃ cut : bcK horn N rho, Disjoint cut.carrier P := by
  let : LocallyConnectedSpace (E.extended.slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  let V := atU N kF
  obtain ⟨v, hvN, hvS, hvP⟩ := xYQ V hsep hP kO
  let B := connectedComponentIn N.lKᶜ v
  have hvB : v ∈ B := mem_connectedComponentIn hvS
  have l4h : B ⊆ horn.carrier := by
    apply jV7 horn isPreconnected_connectedComponentIn
      ⟨v, hvB, hN hvN⟩
    exact disjoint_left.mpr (fun x hx hxb => disjoint_left.mp hvP hx (fq hxb))
  have hrel : B = connectedComponentIn (horn.carrier \ N.lK) v := by
    apply Subset.antisymm
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hvB
        (fun x hx => ⟨l4h hx, connectedComponentIn_subset N.lKᶜ v hx⟩)
    · exact connectedComponentIn_mono v (fun _ hx => hx.2)
  have alQ (K : Set (E.extended.slice T).carrier) (hK : Qg K) : ¬ B ⊆ K := by
    have hcompact : Qg (K ∩ horn.carrier) :=
      hK.inter_right (l4f horn)
    obtain ⟨y, hy, aoF⟩ := pPq
      V.cl2 aAc hcompact inter_subset_right hvS
    intro aor
    exact aoF ⟨aor hy, l4h hy⟩
  obtain ⟨x, _hx, b, hb0, hb1, htail, _hescape, hunique⟩ :=
    xYN horn N.lK V.ctY
  have aUp : B = connectedComponentIn (horn.carrier \ N.lK) x := by
    apply hrel.trans
    apply hunique v
    intro K hK
    rw [← hrel]
    exact alQ K hK
  let cut : bcK horn N rho := {
    point := v
    bTh := ⟨hN hvN, hvS⟩
    carrier := B
    arX := hrel
    cTz := b
    ecR := hb0
    dU3 := hb1
    dU4 := by rw [aUp]; exact htail
    chb := alQ
    ddK := disjoint_left.mpr (fun y hy hR =>
      disjoint_left.mp hvP hy (nW ⟨l4h hy, hR⟩)) }
  exact ⟨cut, hvP⟩
end PoincareMT.M32
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.M32
variable {n : ℕ} {C : Type u} {L : Type v}
  [Qb C] [Qb L]
  [Qc (Qa ℝ (Fin n)) C] [Qe (𝓡 n) ∞ C]
  [Qc (Qa ℝ (Fin (n + 1))) L] [Qe (𝓡 (n + 1)) ∞ L]
  (gC : RiemannianMetric n C) (gL : RiemannianMetric (n + 1) L)
  (DL : aO gL)
  (dQ : (C × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ L)
  (ad7 : ∀ (z : C × ℝ) (v w : Qd ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
    gL.inner (dQ z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z v)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z w) =
      gC.inner z.1 v.1 w.1 + v.2 * w.2)
omit [Qe (𝓡 n) ∞ C] [Qe (𝓡 (n + 1)) ∞ L] in
private theorem pPC (z : C × ℝ)
    (v : Qd ((𝓡 n).prod 𝓘(ℝ, ℝ)) z) :
    mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) dQ.symm (dQ z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z v) = v := by
  have hh := mfderiv_comp z (dQ.symm.contMDiff.mdifferentiable (by simp) _)
    (dQ.contMDiff.mdifferentiable (by simp) _)
  have hid : (dQ.symm : L → C × ℝ) ∘ dQ = id := funext dQ.symm_apply_apply
  rw [hid, mfderiv_id] at hh
  exact (congrArg (fun A => A v) hh).symm
omit [Qe (𝓡 n) ∞ C] [Qe (𝓡 (n + 1)) ∞ L] in
private theorem pPD (z : C × ℝ) :
    Function.Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z) := by
  intro w
  refine ⟨mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) dQ.symm (dQ z) w, ?_⟩
  have hh := mfderiv_comp (dQ z) (dQ.contMDiff.mdifferentiable (by simp) _)
    (dQ.symm.contMDiff.mdifferentiable (by simp) _)
  have hid : (dQ : C × ℝ → L) ∘ dQ.symm = id := funext dQ.apply_symm_apply
  rw [hid, mfderiv_id, dQ.symm_apply_apply] at hh
  exact (congrArg (fun A => A w) hh).symm
include ad7 in
private theorem xS1 (z : C × ℝ) :
    DL.gradient (Prod.snd ∘ dQ.symm) (dQ z) =
      mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z (0, 1) := by
  apply (gL.akx (dQ z)).injective
  ext w
  obtain ⟨v, rfl⟩ := pPD dQ z w
  rw [DL.aha, ad7]
  change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (Prod.snd ∘ dQ.symm) (dQ z)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z v) = _
  rw [mfderiv_comp_apply _ mdifferentiableAt_snd
    (dQ.symm.contMDiff.mdifferentiable (by simp) _),
    pPC dQ z v, mfderiv_snd]
  simp
  rfl
include ad7 in
theorem xS2
    (x : L) (v : Qd (𝓡 (n + 1)) x)
    (aIm : (mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) dQ.symm x v).1 = 0) :
    DL.e4 x v v = 0 := by
  obtain ⟨z, rfl⟩ := dQ.surjective x
  obtain ⟨w, rfl⟩ := pPD dQ z v
  erw [pPC dQ z w] at aIm
  let H : L → ℝ := Prod.snd ∘ dQ.symm
  have hH : Qq (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ H :=
    contMDiff_snd.comp dQ.symm.contMDiff
  have hzero : RiemannianMetric.aIC DL H :=
    (RiemannianMetric.jji
      gC gL DL dQ ad7).2
  have hw : w = w.2 • ((0, 1) : Qd ((𝓡 n).prod 𝓘(ℝ, ℝ)) z) := by
    apply Prod.ext <;> simp [aIm]
  have hv : mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z w =
      w.2 • DL.gradient H (dQ z) := by
    calc
      _ = mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z
          (w.2 • ((0, 1) : Qd ((𝓡 n).prod 𝓘(ℝ, ℝ)) z)) :=
        congrArg _ hw
      _ = w.2 • mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z (0, 1) :=
        map_smul _ _ _
      _ = _ := congrArg (fun u => w.2 • u)
        (xS1 gC gL DL dQ ad7 z).symm
  change DL.e4 (dQ z)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z w)
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) dQ z w) = 0
  rw [hv]
  simp only [aO.e4, DL.bnX,
    RiemannianMetric.g99 hH hzero,
    mul_zero, Finset.sum_const_zero]
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.apt
variable {F : uO.{u}} {T epsilon : ℝ}
  {E : awo F T}
noncomputable def xRM (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qg K) :
    (E.extended.slice T).carrier :=
  Classical.choose (horn.l2S K hK)
noncomputable def fYO (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qg K) :
    Set (E.extended.slice T).carrier :=
  connectedComponentIn (horn.carrier \ K) (horn.xRM K hK)
theorem xRN (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qg K) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ horn.fnQ b ⊆ horn.fYO K hK := by
  obtain ⟨b, hb0, hb1, htail, _, _⟩ :=
    (Classical.choose_spec (horn.l2S K hK)).2
  exact ⟨b, hb0, hb1, htail⟩
theorem xRO (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qg K)
    (x : (E.extended.slice T).carrier)
    (hx : ∀ L : Set (E.extended.slice T).carrier, Qg L →
      ¬ connectedComponentIn (horn.carrier \ K) x ⊆ L) :
    connectedComponentIn (horn.carrier \ K) x = horn.fYO K hK := by
  obtain ⟨_, _, _, _, _, huniq⟩ :=
    (Classical.choose_spec (horn.l2S K hK)).2
  exact huniq x hx
theorem xRP (horn : apt E epsilon)
    (K : Set (E.extended.slice T).carrier) (hK : Qg K)
    (x : (E.extended.slice T).carrier)
    (hx : connectedComponentIn (horn.carrier \ K) x ≠ horn.fYO K hK) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧
      connectedComponentIn (horn.carrier \ K) x ⊆ horn.jVE b := by
  obtain ⟨b, hb0, hb1, htail⟩ := horn.xRN K hK
  refine ⟨b, hb0, hb1, ?_⟩
  intro y hy
  rcases horn.l2R b
    (connectedComponentIn_subset _ _ hy).1 with hp | ht
  · exact hp
  · exact False.elim (hx ((connectedComponentIn_eq hy).trans
      (connectedComponentIn_eq (htail ht)).symm))
end PoincareMT.apt
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
local notation "Cyl" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qr M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x4C (N : d9 g)
    (hε : N.epsilon ≤ 1 / 200)
    (J : Diffeomorph Cyl Cyl e8 e8 ∞)
    (a : ℝ) {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (hJ : ∀ p : e8,
      J p = (p.1, p.2 + d * Real.smoothTransition ((p.2 - a) / δ)))
    {x : M} (hx : x ∈ N.carrier)
    (hdom : J.symm (N.dD x) ∈ N.acG)
    (v : Qd (𝓡 3) x) :
    g.cV ((N.cO ∘ J.symm ∘ N.dD) x)
        (mfderiv (𝓡 3) (𝓡 3)
          (N.cO ∘ J.symm ∘ N.dD) x v) ≤
      (11 / 10 : ℝ) * g.cV x v := by
  let z := N.dD x
  let w := mfderiv (𝓡 3) Cyl N.dD x v
  have hz := N.aa3 x hx
  have hi := (N.afX.contMDiffAt
    (N.rO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hm := (N.acz.contMDiffAt
    (N.aJf.mem_nhds hdom)).mdifferentiableAt (by simp)
  have hJd := J.symm.contMDiff.mdifferentiable (by simp) z
  have bzH := mfderiv_comp x hm (hJd.comp x hi)
  rw [mfderiv_comp x hJd hi] at bzH
  have wL : mfderiv Cyl (𝓡 3) N.cO z w = v := by
    have hcomp := mfderiv_comp x
      ((N.acz.contMDiffAt
        (N.aJf.mem_nhds hz)).mdifferentiableAt (by simp)) hi
    have heq : N.cO ∘ N.dD =ᶠ[𝓝 x] id := by
      filter_upwards [N.rO.mem_nhds hx] with y hy
      exact N.aif hy
    rw [heq.mfderiv_eq, mfderiv_id] at hcomp
    exact (congrArg (fun L => L v) hcomp).symm
  have jG := (N.bAA hz.2 w).1
  change (1 - N.epsilon) * N.scale ^ 2 * ada 0 z w w ≤
    g.inner (N.cO z)
      (mfderiv Cyl (𝓡 3) N.cO z w)
      (mfderiv Cyl (𝓡 3) N.cO z w) at jG
  rw [wL, N.aif hx] at jG
  have j4 := (N.bAA hdom.2
    (mfderiv Cyl Cyl J.symm z w)).2
  have ate := aOB.x4G
    J a hδ hd hJ z w
  have oq : 0 ≤ ada 0 z w w := by
    dsimp [ada]
    exact add_nonneg (mul_nonneg (by norm_num) (real_inner_self_nonneg)) (mul_self_nonneg _)
  have xg : 0 ≤ (1 + N.epsilon) * N.scale ^ 2 := by
    have he := N.epsilon_pos
    positivity
  have hcoef : (1 + N.epsilon) ≤ (11 / 10 : ℝ) ^ 2 * (1 - N.epsilon) := by
    nlinarith
  have afR :
      g.inner ((N.cO ∘ J.symm ∘ N.dD) x)
        (mfderiv (𝓡 3) (𝓡 3) (N.cO ∘ J.symm ∘ N.dD) x v)
        (mfderiv (𝓡 3) (𝓡 3) (N.cO ∘ J.symm ∘ N.dD) x v) ≤
      (11 / 10 : ℝ) ^ 2 * g.inner x v v := by
    rw [bzH]
    change oP g N.cO (J.symm z)
        (mfderiv Cyl Cyl J.symm z w) (mfderiv Cyl Cyl J.symm z w) ≤ _
    calc
      _ ≤ (1 + N.epsilon) * N.scale ^ 2 * ada 0 z w w :=
        j4.trans (mul_le_mul_of_nonneg_left ate xg)
      _ ≤ (11 / 10 : ℝ) ^ 2 *
          ((1 - N.epsilon) * N.scale ^ 2 * ada 0 z w w) := by
        have hh := mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg (sq_nonneg N.scale) oq)
        nlinarith
      _ ≤ (11 / 10 : ℝ) ^ 2 * g.inner x v v :=
        mul_le_mul_of_nonneg_left jG (sq_nonneg _)
  have hnorm := Real.sqrt_le_sqrt afR
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)] at hnorm
  exact hnorm
end PoincareMT.d9
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators InnerProductSpace
noncomputable section
namespace PoincareMT.aho
theorem jWH {u : ℝ} (hu : u < 1)
    (p : n6) (i : Fin 3) : 0 < cvh u p i := by
  have hs := gJl p
  have h : 0 < (2 * (1 - u) * bUa p)⁻¹ := by positivity
  fin_cases i
  · exact h
  · exact h
  · exact zero_lt_one
theorem l5v {u : ℝ} (hu : u ≠ 1) (q : aZ)
    (p : n6) {r : ℕ} (A : (Fin r → Fin 3) → ℝ) (c : ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun a => c * A a) =
      c ^ 2 * akP u (chartAt (Qa ℝ (Fin 2)) q) p A := by
  rw [ddU hu, ddU hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring
theorem x5x {u : ℝ} (hu : u < 1) (q : aZ)
    (p : n6) {r : ℕ} (A B : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun a => A a + B a) ≤
      2 * akP u (chartAt (Qa ℝ (Fin 2)) q) p A +
        2 * akP u (chartAt (Qa ℝ (Fin 2)) q) p B := by
  rw [ddU hu.ne, ddU hu.ne,
    ddU hu.ne, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  have hw : 0 ≤ ∏ i, cvh u p (a i) :=
    Finset.prod_nonneg (fun i _ => (jWH hu p (a i)).le)
  calc
    _ ≤ (∏ i, cvh u p (a i)) * (2 * (A a) ^ 2 + 2 * (B a) ^ 2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A a - B a)]) hw
    _ = _ := by ring
theorem x5y {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (p : n6) (A B : ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun a : Fin 2 → Fin 3 => dFz A B p (a 0) (a 1)) =
      2 * (A / (2 * (1 - u))) ^ 2 + B ^ 2 := by
  have hu' : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  have hp : bUa p ≠ 0 := (gJl p).ne'
  rw [ddU hu]
  have heq := Fintype.sum_equiv (finTwoArrowEquiv (Fin 3))
    (fun a : Fin 2 → Fin 3 => (∏ i, cvh u p (a i)) *
      (dFz A B p (a 0) (a 1)) ^ 2)
    (fun a : Fin 3 × Fin 3 => cvh u p a.1 * cvh u p a.2 *
      (dFz A B p a.1 a.2) ^ 2)
    (fun _ => by simp [Fin.prod_univ_two])
  rw [heq, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three, cvh, dFz,
    oK, EuclideanSpace.inner_single_left]
  field_simp
  ring
theorem pTa {u : ℝ} (hu : u ≠ 1)
    (v c : ℝ) (order : ℕ) (z : e8) :
    ah1 u
        (fun z x y => c * ada v z x y) order z =
      2 * ((c * (1 - v) - (1 - u)) / (1 - u)) ^ 2 + (c - 1) ^ 2 := by
  have hu' : 1 - u ≠ 0 := sub_ne_zero.mpr hu.symm
  unfold ah1
  rw [Finset.sum_eq_single 0]
  · have heq := funext (pTB u v c z.1
      ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2))
    rw [heq, x5y hu]
    field_simp
  · intro k _ hk
    rcases k with _ | k
    · exact (hk rfl).elim
    · have heq := funext (x5z hu v c z.1 k
        ((chartAt (Qa ℝ (Fin 2)) z.1) z.1, z.2))
      rw [heq]
      simp [akP]
  · simp
theorem pTC {ε u : ℝ} (hu : u < 1)
    {B : abl} (hB : akJ ε B)
    (q : aZ) (k : ℕ) (p : n6)
    (hp : p.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (a : Fin (2 + k) → Fin 3) :
    Qh ℝ ∞ (fun r => abt u
      (chartAt (Qa ℝ (Fin 2)) q) B k r a) p := by
  induction k with
  | zero =>
      have hb := hB q (a 0) (a 1)
      rw [bfL] at hb
      exact (hb.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, hp⟩)).sub (a22 u q (a 0) (a 1)).contDiffAt
  | succ k ih =>
      simp only [abt, awk]
      apply ContDiffAt.sub
      · exact ((ih _).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
      · apply ContDiffAt.sum
        intro i _
        apply ContDiffAt.sum
        intro j _
        exact (bqS hu q j (a 0) (a i.succ)).contDiffAt.mul (ih _)
theorem x5A (ε v c : ℝ) :
    akJ ε (fun z x y => c * ada v z x y) := by
  intro q i j
  exact (contDiff_const.mul (a22 v q i j)).contDiffOn
theorem x5B {ε u v : ℝ} (hu : u < 1) (hv : v < 1)
    {B : abl} (hB : akJ ε B)
    (c : ℝ) (q : aZ) (k : ℕ) (p : n6)
    (hp : p.2 ∈ Ioo (-ε⁻¹) ε⁻¹) (a : Fin (2 + k) → Fin 3) :
    abt u (chartAt (Qa ℝ (Fin 2)) q)
        (fun z x y => c * B z x y) k p a =
      c * abt v (chartAt (Qa ℝ (Fin 2)) q) B k p a +
        abt u (chartAt (Qa ℝ (Fin 2)) q)
          (fun z x y => c * ada v z x y) k p a := by
  induction k generalizing p with
  | zero =>
      simp only [abt, vh,
        ab6]
      ring
  | succ k ih =>
      have hΓ : akc u (chartAt (Qa ℝ (Fin 2)) q) =
          akc v (chartAt (Qa ℝ (Fin 2)) q) :=
        (jWL hu.ne q).trans
          (jWL hv.ne q).symm
      have heq : (fun r => abt u
          (chartAt (Qa ℝ (Fin 2)) q) (fun z x y => c * B z x y) k r
            (fun i => a i.succ)) =ᶠ[𝓝 p]
          (fun r => c * abt v
            (chartAt (Qa ℝ (Fin 2)) q) B k r (fun i => a i.succ) +
            abt u (chartAt (Qa ℝ (Fin 2)) q)
              (fun z x y => c * ada v z x y) k r (fun i => a i.succ)) := by
        filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
          (show p ∈ (univ ×ˢ Ioo (-ε⁻¹) ε⁻¹ : Set n6) from
            ⟨mem_univ _, hp⟩)] with r hr
        exact ih r hr.2 _
      have h₁ := (pTC hv hB q k p hp
        (fun i => a i.succ)).differentiableAt (by simp)
      have h₂ := (pTC hu
        (x5A ε v c) q k p hp
        (fun i => a i.succ)).differentiableAt (by simp)
      simp only [abt, awk]
      erw [heq.fderiv_eq (𝕜 := ℝ)]
      erw [fderiv_add (h₁.const_mul c) h₂, fderiv_const_mul h₁ c]
      simp only [add_apply, smul_apply, smul_eq_mul]
      simp_rw [ih p hp, hΓ]
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
      ring_nf
      simp only [Finset.mul_sum, mul_assoc]
      ring!
theorem x5C {ε u v : ℝ} (huv : u ≤ v) (hv : v < 1)
    {B : abl} (hB : akJ ε B)
    (c : ℝ) (order : ℕ) (z : e8)
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    ah1 u (fun z x y => c * B z x y) order z ≤
      2 * c ^ 2 * ah1 v B order z +
        2 * ah1 u
          (fun z x y => c * ada v z x y) order z := by
  have hu : u < 1 := huv.trans_lt hv
  unfold ah1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  let q := chartAt (Qa ℝ (Fin 2)) z.1
  let p : n6 := (q z.1, z.2)
  have heq : abt u q (fun z x y => c * B z x y) k p =
      fun a => c * abt v q B k p a +
        abt u q
          (fun z x y => c * ada v z x y) k p a := by
    funext a
    exact x5B hu hv hB c z.1 k p hz a
  change akP u q p _ ≤ _
  rw [heq]
  apply (x5x hu z.1 p _ _).trans
  rw [l5v hu.ne]
  apply add_le_add _ le_rfl
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
    (x5E huv hv z.1 p
      (abt v q B k p))
    (show 0 ≤ 2 * c ^ 2 by positivity)
theorem l5t {ε u v : ℝ} (huv : u ≤ v) (hv : v < 1)
    {B : abl} (hB : akJ ε B)
    (c : ℝ) (order : ℕ) (z : e8)
    (hz : z.2 ∈ Ioo (-ε⁻¹) ε⁻¹) :
    ah1 u (fun z x y => c * B z x y) order z ≤
      2 * c ^ 2 * ah1 v B order z +
        4 * ((c * (1 - v) - (1 - u)) / (1 - u)) ^ 2 + 2 * (c - 1) ^ 2 := by
  have h := x5C huv hv hB c order z hz
  rw [pTa (huv.trans_lt hv).ne] at h
  convert h using 1
  ring
theorem x5F {ε c d : ℝ}
    (hε : 0 < ε) (hc : 1 ≤ c) (aNQ : c ≤ 6 / 5)
    (hcε : c - 1 ≤ ε / 4) (hd : 0 ≤ d) (hdε : d ≤ ε / 4)
    {B : ℝ → abl}
    (hB : aiP ε (Ioc (-1 : ℝ) 0) B) :
    aiP (2 * ε) (Ioc (-1 : ℝ) 0 ∩ Iic (-d))
      (fun s z x y => c * B ((d + s) / c) z x y) := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have aaj : ε ≤ 2 * ε := by linarith
  have lB (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0 ∩ Iic (-d)) :
      (d + s) / c ∈ Ioc (-1 : ℝ) 0 ∧ s ≤ (d + s) / c := by
    have j8 : s ≤ -d := hs.2
    refine ⟨⟨(lt_div_iff₀ hcpos).2 (by nlinarith [hs.1.1]),
      (div_le_iff₀ hcpos).2 (by nlinarith)⟩,
      (le_div_iff₀ hcpos).2 ?_⟩
    have hprod : s * (c - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.1.2 (by linarith)
    nlinarith
  obtain ⟨hsmooth, bound, hbound, nQ⟩ := hB
  refine ⟨?_, (7 / 2 : ℝ) * ε ^ 2, by nlinarith [sq_pos_of_pos hε], ?_⟩
  · intro s hs q i j
    exact (contDiffOn_const.mul (hsmooth _ (lB s hs).1 q i j)).mono
      (Set.prod_mono subset_rfl (aEd.bC8 hε aaj))
  · intro s hs z hz
    let v := (d + s) / c
    have hv : v ∈ Ioc (-1 : ℝ) 0 := (lB s hs).1
    have hsv : s ≤ v := (lB s hs).2
    have hz' := aEd.bC8 hε aaj hz
    have horder : ⌊(2 * ε)⁻¹⌋₊ ≤ ⌊ε⁻¹⌋₊ :=
      Nat.floor_mono ((inv_le_inv₀ (by positivity) hε).2 aaj)
    have hold : ah1 v (B v) ⌊(2 * ε)⁻¹⌋₊ z ≤ ε ^ 2 :=
      (aEd.dDj (hv.2.trans_lt (by norm_num))
        (B v) z horder).trans ((nQ v hv z hz').trans hbound.le)
    have aWf := l5t hsv
      (hv.2.trans_lt (by norm_num)) (hsmooth v hv) c ⌊(2 * ε)⁻¹⌋₊ z hz'
    have hden : 0 < 1 - s := by linarith [hs.1.2]
    have hnum : c * (1 - v) - (1 - s) = c - 1 - d := by
      dsimp [v]
      field_simp
      ring
    have x5G : |c - 1 - d| ≤ ε / 4 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hratio : |(c * (1 - v) - (1 - s)) / (1 - s)| ≤ ε / 4 := by
      rw [hnum, abs_div, abs_of_pos hden]
      apply (div_le_iff₀ hden).2
      nlinarith [hs.1.2]
    have x5H : ((c * (1 - v) - (1 - s)) / (1 - s)) ^ 2 ≤ (ε / 4) ^ 2 := by
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ ε / 4 by positivity)).2 hratio
    have hc2 : c ^ 2 ≤ (36 / 25 : ℝ) := by nlinarith
    have jg := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ε)
    have cQ : (c - 1) ^ 2 ≤ (ε / 4) ^ 2 := by nlinarith
    have hold' := mul_le_mul_of_nonneg_left hold (show 0 ≤ 2 * c ^ 2 by positivity)
    nlinarith
end PoincareMT.aho
end
end
section
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem fn7 (h : aZ → ℝ)
    (hh : Qq (𝓡 2) 𝓘(ℝ, ℝ) ∞ h)
    (hdom : ∀ q, h q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :
    ∃ (D : Diffeomorph (𝓡 3) (𝓡 3) M M ∞) (K : Set M),
      Qg K ∧ K ⊆ N.carrier ∧
      (∀ x : M, x ∉ K → D x = x) ∧
      (∀ q : aZ,
        D (N.cO (q, 0)) = N.cO (q, h q)) ∧
      D '' N.lK = range (fun q => N.cO (q, h q)) := by
  obtain ⟨r₀, hr₀, hr₀N, hbound⟩ := N.bPw h hh.continuous hdom
  let r := (r₀ + N.epsilon⁻¹) / 2
  have hr₀r : r₀ < r := by dsimp [r]; linarith
  have hrN : r < N.epsilon⁻¹ := by dsimp [r]; linarith
  have hr : 0 < r := hr₀.trans hr₀r
  obtain ⟨D₀, _, x0D, x0E⟩ := aOB.pSo
    (l := -r) (b := -r₀) (r := r) (neg_lt_neg hr₀r)
    (fun _ : aZ => (0 : ℝ)) contMDiff_const
    (fun _ => neg_neg_of_pos hr₀) (fun _ => hr)
  obtain ⟨Dh, _, x0F, x0G⟩ := aOB.pSo
    (l := -r) (b := -r₀) (r := r) (neg_lt_neg hr₀r) h hh
    (fun q => (abs_lt.mp (hbound q)).1)
    (fun q => ((abs_lt.mp (hbound q)).2).trans hr₀r)
  let J := D₀.symm.trans Dh
  have fn9 (p : e8) (hp : p.2 ≤ -r ∨ r ≤ p.2) : J p = p := by
    have l4U : D₀.symm p = p := by
      apply D₀.injective
      change D₀ (D₀.symm p) = D₀ p
      rw [D₀.apply_symm_apply, x0D p hp]
    change Dh (D₀.symm p) = p
    rw [l4U, x0F p hp]
  have x0H (q : aZ) : J (q, 0) = (q, h q) := by
    have l4U : D₀.symm (q, 0) = (q, -r₀) := by
      apply D₀.injective
      change D₀ (D₀.symm (q, 0)) = D₀ (q, -r₀)
      rw [D₀.apply_symm_apply, x0E]
    change Dh (D₀.symm (q, 0)) = _
    rw [l4U, x0G]
  have gI9 (p : e8) (hp : p ∉ N.acG) : J p = p := by
    apply fn9
    by_cases nW : p.2 ≤ -r
    · exact Or.inl nW
    · right
      apply le_of_not_gt
      intro tW
      exact hp ⟨mem_univ _, by constructor <;> linarith⟩
  let J₀ := J.izi N.dVa subset_rfl gI9
  let F := (N.exW.symm.trans J₀).trans N.exW
  let K := N.bTF r
  have hK : Qg K := N.dDv hrN
  have hKN : K ⊆ N.carrier := N.bAR hrN
  have hF (x : N.aeb) : (F x : M) = N.cO (J (N.dD x)) := rfl
  have izl (x : N.aeb) (hx : (x : M) ∉ K) : F x = x := by
    apply Subtype.ext
    rw [hF]
    have hout : (N.dD x).2 ≤ -r ∨ r ≤ (N.dD x).2 := by
      by_cases nW : (N.dD x).2 ≤ -r
      · exact Or.inl nW
      · right
        apply le_of_not_gt
        intro tW
        exact hx ⟨N.dD x,
          ⟨mem_univ _, (lt_of_not_ge nW).le, tW.le⟩,
          N.aif x.property⟩
    rw [fn9 _ hout]
    exact N.aif x.property
  obtain ⟨D, hD, b2u⟩ := Diffeomorph.fZg
    N.aeb F hK hKN izl
  have jtv (q : aZ) :
      D (N.cO (q, 0)) = N.cO (q, h q) := by
    have hz : (q, (0 : ℝ)) ∈ N.acG :=
      ⟨mem_univ _, neg_neg_of_pos (inv_pos.mpr N.epsilon_pos), inv_pos.mpr N.epsilon_pos⟩
    rw [hD (⟨N.cO (q, 0), N.acj hz⟩ : N.aeb), hF,
      N.aib hz, x0H]
  refine ⟨D, K, hK, hKN, b2u, jtv, ?_⟩
  rw [← N.bkT, ← range_comp]
  congr 1
  funext q
  exact jtv q
end PoincareMT.d9
end
section
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wVE {T : ℝ} (hT : T < 1)
    {J : Set ℝ} (hJ : Qg J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ (B : abl) (z : e8), z.2 ∈ J →
      ∀ A : ℝ, 0 ≤ A →
      (∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
        vh B (chartAt E₂ z.1) y a b -
          ab6 u (chartAt E₂ z.1) y a b) (0, z.2)) →
      (∀ j ≤ m, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ z.1) y a b -
          ab6 u (chartAt E₂ z.1) y a b) (0, z.2)‖ ≤ A) →
      ah1 u B m z ≤ C * A ^ 2 := by
  obtain ⟨D, hD, hb⟩ := wVr hT
    ((isCompact_singleton (x := (0 : E₂))).prod hJ) m
  let M : ℝ := max 1 ((2 * (1 - T))⁻¹)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  let W : ℝ := ∑ k ∈ Finset.range (m + 1), ((3 : ℝ) ^ (2 + k)) ^ 2 * M ^ (2 + k)
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (pow_nonneg hM _)
  refine ⟨W * D ^ 2, mul_nonneg hW (sq_nonneg _), ?_⟩
  intro u hu B z hz A hA hs nQ
  have h := psF (B := B) (order := m) (z := z)
    (δ := D * A) hM
    (psE hT hu z.1 z.2)
    (fun k hk a => ?_)
  · exact h.trans_eq (by dsimp [W]; rw [← Finset.sum_mul]; ring)
  · simpa only [aVm] using
      hb u hu z.1 B (0, z.2) ⟨rfl, hz⟩ A hA hs nQ k hk a
private noncomputable def isr (a b : Fin 3) :
    (n6 →L[ℝ] n6 →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (oK b)).comp
    (ContinuousLinearMap.apply ℝ (n6 →L[ℝ] ℝ)
      (oK a))
private theorem wVF (i : Fin 3) :
    ‖oK i‖ = 1 := by
  fin_cases i <;> simp [oK, Prod.norm_def]
private theorem wVG (a b : Fin 3) :
    ‖isr a b‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro B
  simpa only [isr, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, wVF,
    mul_one, one_mul] using
    B.le_opNorm₂ (oK a) (oK b)
private theorem wVH
    {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {f : e8 → M}
    {U : Set e8} (hU : IsOpen U)
    (hf : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U)
    (u : ℝ) (q : aZ) {x : n6}
    (hx : ((chartAt E₂ q).symm x.1, x.2) ∈ U) (a b : Fin 3) :
    (fun y => vh (oP g f)
      (chartAt E₂ q) y a b - ab6 u (chartAt E₂ q) y a b) =ᶠ[𝓝 x]
    (isr a b) ∘ (fun y => g.aiY
      (fun p => f ((chartAt E₂ q).symm p.1, p.2)) y -
        ewu u y) := by
  have iJ := (byl q).continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds hx)
  filter_upwards [iJ] with y hy
  have heq := dRk g q f y
    ((hf.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) a b
  rw [heq, bS4]
  simp only [isr, Function.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sub_apply, RiemannianMetric.cGz,
    lPd]
private theorem wVI (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      ∀ {M : Type*} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) {f : e8 → M}
        {U : Set e8}, IsOpen U →
        Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U →
        ∀ (z : e8), z ∈ U →
        ∀ A : ℝ, 0 ≤ A →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => g.aiY
          (fun p => f ((chartAt E₂ z.1).symm p.1, p.2)) y -
            ewu u y) (0, z.2)‖ ≤ A) →
        (∀ a b : Fin 3, Qh ℝ ∞ (fun y =>
          vh (oP g f) (chartAt E₂ z.1) y a b -
            ab6 u (chartAt E₂ z.1) y a b) (0, z.2)) ∧
        (∀ j ≤ m, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP g f) (chartAt E₂ z.1) y a b -
            ab6 u (chartAt E₂ z.1) y a b) (0, z.2)‖ ≤ C * A) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro u M _ _ _ g f U hU hf z hz A hA nQ
  let x : n6 := (0, z.2)
  have hx : ((chartAt E₂ z.1).symm x.1, x.2) ∈ U := by
    simpa only [x, a9O] using hz
  let D : n6 → n6 →L[ℝ]
      n6 →L[ℝ] ℝ := fun y => g.aiY
    (fun p => f ((chartAt E₂ z.1).symm p.1, p.2)) y -
      ewu u y
  have hmap := (hf.contMDiffAt (hU.mem_nhds hx)).comp x (byl z.1 x)
  have hDs : Qh ℝ ∞ D x :=
    (g.b4O hmap).sub
      (wVJ u).contDiffAt
  have pvl (a b : Fin 3) := Poincare.Analysis.Calculus.wVK
    (isr a b) hDs
    (wVH g hU hf u z.1 hx a b)
    m zero_le_one (wVG a b) nQ
  exact ⟨fun a b => (pvl a b).1, fun j hj a b => (pvl a b).2 j hj⟩
theorem wVL
    {T : ℝ} (hT : T < 1) {J : Set ℝ} (hJ : Qg J) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (0 : ℝ) T,
      ∀ {M : Type*} [Qb M]
        [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
        (g : RiemannianMetric 3 M) {f : e8 → M}
        {U : Set e8}, IsOpen U →
        Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f U →
        ∀ (z : e8), z ∈ U → z.2 ∈ J →
        ∀ A : ℝ, 0 ≤ A →
        (∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => g.aiY
          (fun p => f ((chartAt E₂ z.1).symm p.1, p.2)) y -
            ewu u y) (0, z.2)‖ ≤ A) →
        ah1 u (oP g f) m z ≤ C * A ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := wVE hT hJ m
  obtain ⟨D, hD, u7⟩ := wVI m
  refine ⟨C * D ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro u hu M _ _ _ g f U hU hf z hz hzJ A hA nQ
  have qO := u7 u g hU hf z hz A hA nQ
  have hb := hbound u hu (oP g f) z hzJ (D * A)
    (mul_nonneg hD hA) qO.1 qO.2
  exact hb.trans_eq (by ring)
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
noncomputable def eT4 : n6 →L[ℝ] E₃ :=
  ((EuclideanSpace.proj 0).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)).smulRight
      (EuclideanSpace.single 0 1) +
    ((EuclideanSpace.proj 1).comp (ContinuousLinearMap.fst ℝ E₂ ℝ)).smulRight
      (EuclideanSpace.single 1 1) +
    (ContinuousLinearMap.snd ℝ E₂ ℝ).smulRight (EuclideanSpace.single 2 1)
theorem lPg (p : n6) :
    eT4 p = WithLp.toLp 2 ![p.1 0, p.1 1, p.2] := by
  ext i
  fin_cases i <;> simp [eT4]
theorem wVT {g : RiemannianMetric 3 cZ}
    (e : ahQ g) (q : aZ) :
    btS e q = bJu e q ∘ eT4 := by
  funext p
  have hh : bwb (eT4 p) = p.1 := by
    ext i
    fin_cases i <;> simp [gFx, lPg]
  simp only [Function.comp_apply, bJu, b6N,
    hh, btS]
  congr 2
  simp [lPg]
theorem wVU {r : ℝ}
    (hr : r ∈ Icc (17 / 5 : ℝ) (23 / 5)) :
    eT4 (0, r) ∈ gFV := by
  have heq : eT4 (0, r) = EuclideanSpace.single 2 r := by
    ext i
    fin_cases i <;> simp [lPg]
  rw [heq]
  constructor
  · rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  · simpa using (show r ∈ Ioo (3 : ℝ) 5 by constructor <;> linarith [hr.1, hr.2])
theorem wVh
    {g : RiemannianMetric 3 cZ} (e : ahQ g) (m : ℕ) :
    ∃ C : ℝ, ∀ (q : aZ) r, r ∈ Icc (17 / 5 : ℝ) (23 / 5) →
      ‖iteratedFDeriv ℝ m (btS e q) (0, r)‖ ≤ C := by
  obtain ⟨C, hC⟩ := wUZ e m
  refine ⟨C * ‖eT4‖ ^ m, ?_⟩
  intro q r hr
  have hx := wVU hr
  have hs : Qh ℝ ∞ (bJu e q)
      (eT4 (0, r)) :=
    contMDiffAt_iff_contDiffAt.mp (lO6 e q
      (by have := hx.2.1; linarith))
  rw [wVT]
  exact (eT4.fVg
    (hs.of_le (by exact_mod_cast le_top))).trans
      (mul_le_mul_of_nonneg_right (hC q _ hx) (pow_nonneg (norm_nonneg _) _))
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
open Set
namespace PoincareMT.nD
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {J : Set ℝ}
theorem lQs (F : bY n M J) :
    Qi (fun p : ℝ × M => (F.connection p.1).iQ p.2)
      (J ×ˢ univ) := by
  have h := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0).continuousOn.sqrt
  apply h.congr
  intro p _hp
  dsimp only
  rw [aO.aXU]
  exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
theorem w0t (F : bY n M J)
    {t : ℝ} (ht : t ∈ J) (x : M) :
    HasDerivWithinAt (fun s => (F.connection s).iQ x ^ 2)
      (derivWithin (fun s => (F.connection s).iQ x ^ 2) J t) J t := by
  have sO : Qq 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun s : ℝ => (s, x)) := contMDiff_id.prodMk contMDiff_const
  have h := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0).comp
    sO.contMDiffOn (fun _ hs => ⟨hs, mem_univ x⟩)
  have hdiff := h.contDiffOn.differentiableOn (by simp) t ht
  simpa only [Function.comp_def, aO.aXU]
    using hdiff.hasDerivWithinAt
theorem w0u (F : bY n M J)
    {t : ℝ} (ht : t ∈ J) (x : M)
    (hmax : ∀ y : M, (F.connection t).iQ y ^ 2 ≤
      (F.connection t).iQ x ^ 2) :
    derivWithin (fun s => (F.connection s).iQ x ^ 2) J t ≤
      16 * (n : ℝ) ^ 6 * (F.connection t).iQ x ^ 3 := by
  have sO : Qq (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
      (fun y : M => (t, y)) := contMDiff_const.prodMk contMDiff_id
  have h := (M04.contMDiffOn_flow_curvatureDerivativeEnergy F 0).comp
    sO.contMDiffOn (s := univ) (fun y _ => ⟨ht, mem_univ y⟩)
  have hsmooth : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞
      (fun y => (F.connection t).iQ y ^ 2) := by
    simpa only [Function.comp_def, aO.aXU,
      contMDiffOn_univ] using h
  have ab7 := M04.laplacian_nonpos_of_isLocalMax (F.connection t)
    (hsmooth x) (Filter.Eventually.of_forall hmax)
  have alz := M04.idq F ht x
  nlinarith [sq_nonneg ((F.connection t).aah 1 x)]
theorem w0v [CompactSpace M]
    {T B : ℝ} (F : bY n M (Icc 0 T)) (hT : 0 < T) (hB : 0 < B)
    (hden : 16 * (n : ℝ) ^ 6 * B * T < 1)
    (oC : ∀ x : M, (F.connection 0).iQ x ≤ B) :
    ∀ t ∈ Icc 0 T, ∀ x : M, (F.connection t).iQ x ≤
      Real.eT9 (16 * (n : ℝ) ^ 6) B t := by
  apply wX1 hT hB
    (by positivity) hden
    (fun t x => (F.connection t).iQ x)
    (fun t x => derivWithin
      (fun s => (F.connection s).iQ x ^ 2) (Icc 0 T) t)
    (lQs F)
    (fun _ _ _ => Real.sqrt_nonneg _) (fun _ ht x =>
      w0t F ht x) _ oC
  intro t ht x hmax
  exact w0u F ⟨ht.1.le, ht.2⟩ x hmax
theorem pwK [CompactSpace M]
    {T B : ℝ} (F : bY n M (Ico 0 T)) (hB : 0 < B)
    (oC : ∀ x : M, (F.connection 0).iQ x ≤ B)
    {t : ℝ} (ht : t ∈ Ico 0 T) (cQ : 16 * (n : ℝ) ^ 6 * B * t ≤ 1 / 2) :
    ∀ x : M, (F.connection t).iQ x ≤ 2 * B := by
  by_cases ht0 : t = 0
  · subst t
    exact fun x => (oC x).trans (by linarith)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hsub : Icc 0 t ⊆ Ico 0 T := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hne : (Icc 0 t).Nontrivial :=
    ⟨0, ⟨le_rfl, htpos.le⟩, t, ⟨htpos.le, le_rfl⟩, ne_of_lt htpos⟩
  let G := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Icc hne
  have hbound := w0v G htpos hB
    (by linarith) oC t ⟨htpos.le, le_rfl⟩
  exact fun x => (hbound x).trans (Real.wX0 hB.le cQ)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
variable {M X : Type u} [Qb M] [Qb X]
  [Qc (Qa ℝ (Fin 3)) M]
  [Qc (Qa ℝ (Fin 3)) X]
  [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
  [Qk M] [Qk X] [Qr M] [Qr X]
  [T3Space M] [T3Space X]
  {g : RiemannianMetric 3 M} {h : RiemannianMetric 3 X}
theorem gFo (N : nJ g)
    (f : Diffeomorph (𝓡 3) (𝓡 3) M X ∞) (hf : ame g h f 1)
    (D : aO h) :
    ∃ H : nJ h, H.epsilon = N.epsilon ∧ H.aan = N.aan ∧
      H.connection = D ∧ H.core = f '' N.core ∧ H.carrier = f '' N.carrier := by
  let : T25Space X := T3Space.t25Space
  let : T2Space X := T25Space.t2Space
  obtain ⟨bAV, he, _, _, hD, o7, _, wD⟩ :=
    N.j9.puK f hf D
  obtain ⟨bP0, he', _, _, hD', dTq, aaW, _⟩ :=
    N.tZ.puK f hf D
  apply N.wTs f hf D bAV bP0
    (he.trans N.afa) (he'.trans N.aA0)
    hD hD' o7 dTq
  · rwa [← N.ar5] at aaW
  · exact wD _ _ (by rw [N.afa]) (by
      rw [N.afa]
      have hi := inv_pos.mpr N.epsilon_pos
      linarith)
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nJ
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qk M] [Qr M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
noncomputable def cJC (N : nJ g) (Q : ℝ) (hQ : 0 < Q) :
    nJ (M13.ado g Q hQ) where
  epsilon := N.epsilon
  epsilon_pos := N.epsilon_pos
  aBZ := N.aBZ
  aan := N.aan
  axN := N.axN
  carrier := N.carrier
  rO := N.rO
  vQ := N.vQ
  aCB := N.aCB
  core := N.core
  aA1 := N.aA1
  ar6 := N.ar6
  puncture := N.puncture
  aqJ := N.aqJ
  aIN := N.aIN
  connection := M13.aol N.connection Q hQ
  j9 := N.j9.cJC Q hQ
  afa := N.afa
  aoh := N.aoh
  baK := congrArg (fun D => M13.aol D Q hQ)
    N.baK
  al8 := N.al8
  aa4 := N.aa4
  tZ := N.tZ.cJC Q hQ
  aA0 := N.aA0
  aEz := N.aEz
  bq1 := congrArg (fun D => M13.aol D Q hQ)
    N.bq1
  ar5 := N.ar5
  a87 := N.a87
  aUy := N.aUy
  aoY := N.aoY
  aFw := N.aFw
  bdR := N.bdR
  ahx x hx := by
    rw [M13.dEp]
    exact div_pos (N.ahx x hx) hQ
  aPT := N.wTB Q hQ
  aKj := by
    obtain ⟨b, hb, hratio⟩ := N.aKj
    refine ⟨b, hb, ?_⟩
    intro x hx y hy
    simp only [M13.dEp]
    calc
      _ ≤ (b * N.connection.aF x) / Q :=
        div_le_div_of_nonneg_right (hratio x hx y hy) hQ.le
      _ = _ := by ring
  aUB := N.wTC Q hQ
  ajj y := Real.sqrt Q * N.ajj y
  aOC y hy := mul_pos (Real.sqrt_pos.mpr hQ) (N.aOC y hy)
  a28 y hy := N.wTD Q hQ hy
  aZP y hy := by
    rw [M13.flW]
    exact N.aZP y hy
  boL y hy := by
    rw [M13.flW]
    exact N.boL y hy
  bkV := N.wTE Q hQ
  aND := N.wTF Q hQ
  aUC := N.wTG Q hQ
end PoincareMT.nJ
end
section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.nD
open aaI aaI.Bootstrap
variable {E V : Type*} [Qp E] [Qy ℝ E]
  [Qp V] [Qy ℝ V]
noncomputable def ebw (n : ℕ) (Q : Jet E V n → V)
    (f : ℝ × E → V) (j : ℕ) (p : ℝ × E) :
    ℝ × E →L[ℝ] E [×j]→L[ℝ] V :=
  ebx (E := E) (operator n Q j (ah6 (n + j) f p)) +
    eby ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V)
      (iteratedFDeriv ℝ (j + 1) (fun x => f (p.1, x)) p.2))
theorem jPx
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qo ℝ ∞ Q Ω)
    {f : ℝ × E → V} {S : Set (ℝ × E)} {r : ℕ∞ω} (hr : r ≤ ∞)
    (qO : ∀ j, Qo ℝ r
      (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2) S)
    (hrange : ∀ p ∈ S, ah6 n f p ∈ Ω) (j : ℕ) :
    Qo ℝ r (ebw n Q f j) S := by
  have hfinite : Qo ℝ r (ah6 (n + j) f) S :=
    contDiffOn_pi.mpr (fun k => qO k)
  have htime : Qo ℝ r
      (fun p => operator n Q j (ah6 (n + j) f p)) S := by
    apply ((eTB hΩ hQ j).of_le hr).comp hfinite
    intro p hp
    simpa only [mem_preimage, dAb] using hrange p hp
  have wUn : Qt ℝ r
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) V) := by
    fun_prop
  exact ((ebx (E := E) (V := E [×j]→L[ℝ] V)).contDiff.comp_contDiffOn htime).add
    ((eby (E := E) (V := E [×j]→L[ℝ] V)).contDiff.comp_contDiffOn
      (wUn.comp_contDiffOn (qO (j + 1))))
theorem wUo
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qo ℝ ∞ Q Ω)
    {f : ℝ × E → V} {T : ℝ}
    (hf : Qo ℝ ∞ f (Ioo 0 T ×ˢ univ))
    (hrange : ∀ p ∈ Ioo 0 T ×ˢ univ, ah6 n f p ∈ Ω)
    (aoC : ∀ p ∈ Ioo 0 T ×ˢ univ,
      deriv (fun t => f (t, p.2)) p.1 = Q (ah6 n f p))
    (j : ℕ) {p : ℝ × E} (hp : p ∈ Ioo 0 T ×ˢ univ) :
    HasFDerivAt (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2)
      (ebw n Q f j p) p := by
  have hd := ((aaI.cl0 hf isOpen_Ioo isOpen_univ j).contDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt (by simp)
  have heq : fderiv ℝ
      (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2) p =
      ebw n Q f j p := by
    rw [lN2 hd]
    rw [gFG hΩ hQ hf isOpen_Ioo isOpen_univ
      hrange aoC j hp]
    rfl
  simpa only [heq] using hd.hasFDerivAt
theorem ptq
    {n : ℕ} {Q : Jet E V n → V} {Ω : Set (Jet E V n)}
    (hΩ : IsOpen Ω) (hQ : Qo ℝ ∞ Q Ω)
    {f : ℝ × E → V} {T : ℝ}
    (hf : Qo ℝ ∞ f (Ioo 0 T ×ˢ univ))
    (hc : ∀ j, Qi
      (fun p : ℝ × E => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2)
      (Ico 0 T ×ˢ univ))
    (hrange : ∀ p ∈ Ico 0 T ×ˢ univ, ah6 n f p ∈ Ω)
    (aoC : ∀ p ∈ Ioo 0 T ×ˢ univ,
      deriv (fun t => f (t, p.2)) p.1 = Q (ah6 n f p))
    (j : ℕ) {p : ℝ × E} (hp : p ∈ Ico 0 T ×ˢ univ) :
    HasFDerivWithinAt
      (fun z : ℝ × E => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2)
      (ebw n Q f j p) (Ico 0 T ×ˢ univ) p := by
  apply wUp (hc j) _ _ hp
  · exact (jPx hΩ hQ (r := 0) (by simp)
      (fun k => contDiffOn_zero.mpr (hc k)) hrange j).continuousOn
  · intro z hz
    exact wUo hΩ hQ hf
      (fun w hw => hrange w ⟨Ioo_subset_Ico_self hw.1, hw.2⟩) aoC j hz
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter Metric
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
open M04
theorem wRC
    {J : Set ℝ} {a b : ℝ} (F : bY 3 (Qa ℝ (Fin 3)) J)
    (hJ : Icc a b ⊆ J)
    (hnonneg : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (p : Qa ℝ (Fin 3)) :
    ∃ U : Set (Qa ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      ∀ s t : ℝ, a ≤ s → s < t → t ≤ b → ∀ y ∈ U, ∀ z ∈ U,
        0 < cuQ (F.connection s) y →
          0 < cuQ (F.connection t) z := by
  let E := Qa ℝ (Fin 3)
  let f := fun t => cuQ (F.connection t)
  have hf0 (t : ℝ) (ht : t ∈ Icc a b) (x : E) : 0 ≤ f t x := by
    apply lMP
    intro q hq
    exact div_nonneg (hnonneg t ht x q.1 q.2)
      (cAr _ _ _ _
        (gFj hq)).le
  refine ⟨ball p (1 / 4), isOpen_ball, mem_ball_self (by norm_num), ?_⟩
  intro s t has hst htb y hy z hz mo
  have hzy : ‖z - y‖ < (1 / 2 : ℝ) := by
    have h := dist_triangle z p y
    rw [dist_comm p y] at h
    have hy' : dist y p < 1 / 4 := hy
    have hz' : dist z p < 1 / 4 := hz
    rw [← dist_eq_norm]
    linarith
  let K : Set E := closedBall y 1
  have hzK : z ∈ K := mem_closedBall_iff_norm.mpr (by linarith)
  have d7B : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hs : s ∈ Icc a b := d7B ⟨le_rfl, hst.le⟩
  let epsilon : ℝ := f s y / 2
  have hepsilon : 0 < epsilon := by dsimp only [epsilon, f]; positivity
  have hcont : ContinuousAt (f s) y :=
    (ptR F (hJ hs)).continuousAt
  have aqD : {x : E | epsilon < f s x} ∈ 𝓝 y := by
    apply hcont.preimage_mem_nhds
    apply Ioi_mem_nhds
    dsimp only [epsilon, f]
    linarith
  obtain ⟨delta, hdelta, ljC⟩ := Metric.mem_nhds_iff.mp aqD
  let r : ℝ := min (1 / 4) (delta / 2)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hrR : r < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have jzr : r < delta := (min_le_right _ _).trans_lt (by linarith)
  have bOk : r ^ 2 < (1 / 2 : ℝ) ^ 2 := (sq_lt_sq₀ hr.le (by norm_num)).2 hrR
  let q := fun x : E => r ^ 2 - ‖x - y‖ ^ 2
  let speed := ((1 / 2 : ℝ) ^ 2 - r ^ 2) / (t - s)
  have oM : 0 < speed := div_pos (sub_pos.mpr bOk) (sub_pos.mpr hst)
  have uZh : speed * (t - s) = (1 / 2 : ℝ) ^ 2 - r ^ 2 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hst.ne')
  have hq : Qq (𝓡 3) 𝓘(ℝ, ℝ) ∞ q :=
    (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).contMDiff
  have aFj : ∀ tau ∈ Icc s t, ∀ x ∈ K,
      q x + speed * (tau - s) = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x ≠ 0 := by
    intro tau kB x _hx hzero
    have aF3 : x ≠ y := by
      intro hxy
      have hqx : q x = r ^ 2 := by simp [q, hxy]
      rw [hqx] at hzero
      have hmul := mul_nonneg oM.le (sub_nonneg.mpr kB.1)
      nlinarith [sq_pos_of_pos hr]
    have hxS : x ∈ (extChartAt (𝓡 3) (0 : E)).source := by
      rw [extChartAt_model_space_eq_id]
      exact mem_univ x
    have he (w : E) : extChartAt (𝓡 3) (0 : E) w = w := by
      rw [extChartAt_model_space_eq_id]
      rfl
    have h := ljA (0 : E) y r hxS (by
      simpa only [he] using aF3)
    have heq : (fun w : E => r ^ 2 - ‖extChartAt (𝓡 3) (0 : E) w - y‖ ^ 2) = q := by
      funext w
      rw [he]
    rw [heq] at h
    exact h
  have fq : ∀ tau ∈ Icc s t, ∀ x ∈ K \ interior K,
      q x + speed * (tau - s) ≤ 0 := by
    intro tau kB x hx
    have hnorm : ‖x - y‖ = 1 := le_antisymm (mem_closedBall_iff_norm.mp hx.1)
      (le_of_not_gt fun hlt => hx.2 (mem_interior.mpr
        ⟨ball y 1, ball_subset_closedBall, isOpen_ball, mem_ball_iff_norm.mpr hlt⟩))
    have hmul := mul_le_mul_of_nonneg_left (show tau - s ≤ t - s by linarith [kB.2])
      oM.le
    dsimp only [q]
    rw [hnorm]
    nlinarith
  have oC : ∀ x ∈ K, epsilon * expNegInvGlue (q x) ≤ f s x := by
    intro x _hx
    by_cases hqx : q x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hqx, mul_zero]
      exact hf0 s hs x
    · have hpos : 0 < q x := lt_of_not_ge hqx
      have hsq : ‖x - y‖ ^ 2 < r ^ 2 := by dsimp only [q] at hpos; linarith
      have hnorm : ‖x - y‖ < r := (sq_lt_sq₀ (norm_nonneg _) hr.le).mp hsq
      have ljD : epsilon ≤ f s x :=
        (ljC (mem_ball_iff_norm.mpr (hnorm.trans jzr))).le
      have aDT : expNegInvGlue (q x) ≤ 1 := by
        rw [expNegInvGlue, if_neg hqx]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hpos.le))
      exact (mul_le_mul_of_nonneg_left aDT hepsilon.le).trans
        (by simpa only [mul_one] using ljD)
  obtain ⟨A, _hA, hbar⟩ := wRD hst F (d7B.trans hJ)
    (isCompact_closedBall y 1) hq aFj (fun tau kB => hnonneg tau (d7B kB))
    fq
  have mK := hbar epsilon hepsilon.le oC t ⟨hst.le, le_rfl⟩ z hzK
  have ljE : 0 < q z + speed * (t - s) := by
    have hsq := (sq_lt_sq₀ (norm_nonneg (z - y)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hzy
    dsimp only [q]
    linarith
  exact (mul_pos (mul_pos hepsilon (Real.exp_pos _))
    (expNegInvGlue.pos_of_pos ljE)).trans_le mK
theorem wNA
    {J : Set ℝ} {a b : ℝ} (hab : a < b)
    (F : bY 3 (Qa ℝ (Fin 3)) J) (hJ : Icc a b ⊆ J)
    (hnonneg : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (p : Qa ℝ (Fin 3)) (hp : 0 < cuQ (F.connection a) p) :
    ∀ x, 0 < cuQ (F.connection b) x :=
  ljB hab (fun t => cuQ (F.connection t))
    (fun _t ht => ptR F (hJ ht))
    (wRC F hJ hnonneg) p hp
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
theorem wOB
    {I : Set ℝ} (hI : Qg I) (hI1 : I ⊆ Iio (1 : ℝ))
    {K : Set n6} (hK : Qg K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I, ∀ q : aZ,
      ∀ x ∈ K, ∀ a b d : Fin 3,
        ‖iteratedFDeriv ℝ m (fun y =>
          akc u (chartAt E₂ q) y a b d) x‖ ≤ C := by
  classical
  let q₀ : aZ := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hbounds (a : Fin 3 × Fin 3 × Fin 3) : ∃ C : ℝ,
      ∀ u ∈ I, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ m (fun y =>
          akc u (chartAt E₂ q₀) y a.1 a.2.1 a.2.2) x‖ ≤ C := by
    have hs := psd q₀ a.1 a.2.1 a.2.2
    have hc := (hs.c2C isOpen_univ m).continuousOn
    obtain ⟨C, hC⟩ := (hI.prod hK).exists_bound_of_continuousOn
      (hc.mono (fun z hz => ⟨hI1 hz.1, mem_univ _⟩))
    exact ⟨C, fun u hu x hx => hC (u, x) ⟨hu, hx⟩⟩
  choose C hC using hbounds
  let D : ℝ := ∑ a : Fin 3 × Fin 3 × Fin 3, max (C a) 0
  refine ⟨D, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
  intro u hu q x hx a b d
  rw [fgO u q₀ q]
  exact (hC (a, b, d) u hu x hx).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun _ _ => le_max_right _ _) (Finset.mem_univ (a, b, d))))
theorem flJ
    {I : Set ℝ} (hI : Qg I) (hI1 : I ⊆ Iio (1 : ℝ))
    {K : Set n6} (hK : Qg K) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ I, ∀ (q : aZ)
      (B D : abl) (epsilon : ℝ),
      akJ epsilon B → akJ epsilon D →
      ∀ x ∈ K, x ∈ (chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹ →
      ∀ A : ℝ, 0 ≤ A →
      (∀ j ≤ N, ∀ a b : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ q) y a b -
          vh D (chartAt E₂ q) y a b) x‖ ≤ A) →
      ∀ k ≤ N, ∀ a : Fin (2 + k) → Fin 3,
        |abt u (chartAt E₂ q) B k x a -
          abt u (chartAt E₂ q) D k x a| ≤ C * A := by
  classical
  choose G hG hGb using fun j : Fin (N + 1) =>
    wOB hI hI1 hK j
  let G₀ : ℝ := ∑ j : Fin (N + 1), G j
  have hG₀ : 0 ≤ G₀ := Finset.sum_nonneg fun j _ => hG j
  let L : ℝ := max 1 ((∑ i : Fin 3,
    ‖ContinuousLinearMap.apply ℝ ℝ (oK i)‖) +
      (2 + N : ℕ) * 3 * (2 : ℝ) ^ N * G₀)
  have hL₁ : 1 ≤ L := le_max_left _ _
  refine ⟨L ^ N, pow_nonneg (zero_le_one.trans hL₁) _, ?_⟩
  intro u hu q B D epsilon hB hD x hx eJ5 A hA hb k hk a
  let Ω := (chartAt E₂ q).target ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹
  have hΩ : IsOpen Ω := (chartAt E₂ q).open_target.prod isOpen_Ioo
  have hu1 : u < 1 := hI1 hu
  have hg (i j : Fin 3) : Qt ℝ ∞
      (fun y => ab6 u (chartAt E₂ q) y i j) :=
    (lNb q i j).comp (contDiff_const.prodMk contDiff_id)
  have hBs (y : n6) (hy : y ∈ Ω) (l : ℕ) (b : Fin (2 + l) → Fin 3) :
      Qh ℝ ∞ (fun z => abt u (chartAt E₂ q) B l z b) y :=
    irp hu1 q
      (fun i j => ((hB q i j).contDiffAt (hΩ.mem_nhds hy)).sub (hg i j).contDiffAt) l b
  have hDs (y : n6) (hy : y ∈ Ω) (l : ℕ) (b : Fin (2 + l) → Fin 3) :
      Qh ℝ ∞ (fun z => abt u (chartAt E₂ q) D l z b) y :=
    irp hu1 q
      (fun i j => ((hD q i j).contDiffAt (hΩ.mem_nhds hy)).sub (hg i j).contDiffAt) l b
  let T := fun (l : ℕ) (y : n6) (b : Fin (2 + l) → Fin 3) =>
    abt u (chartAt E₂ q) B l y b -
      abt u (chartAt E₂ q) D l y b
  have hTs (l : ℕ) (b : Fin (2 + l) → Fin 3) : Qh ℝ ∞ (fun y => T l y b) x :=
    (hBs x eJ5 l b).sub (hDs x eJ5 l b)
  have hΓ (j : ℕ) (hj : j ≤ N) (i b d : Fin 3) :
      ‖iteratedFDeriv ℝ j (fun y =>
        akc u (chartAt E₂ q) y i b d) x‖ ≤ G₀ := by
    let l : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (hGb l u hu q x hx i b d).trans
      (Finset.single_le_sum (fun j _ => hG j) (Finset.mem_univ l))
  have h := pse
    oK 2 N x
    (akc u (chartAt E₂ q)) T
    (fun i b d => (bqS hu1 q i b d).contDiffAt)
    (fun l _ b => hTs l b) ?_ hG₀ hL₁ hA
    (by norm_num only [Fintype.card_fin]; exact le_max_right _ _) hΓ ?_ k 0
      (by simpa using hk) a
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hk) hA)
  · intro l _ b
    filter_upwards [hΩ.mem_nhds eJ5] with y hy
    dsimp only [T, abt, awk]
    have hfd : fderiv ℝ (fun z =>
        abt u (chartAt E₂ q) B l z (fun i => b i.succ) -
          abt u (chartAt E₂ q) D l z (fun i => b i.succ)) y =
        fderiv ℝ (fun z => abt u (chartAt E₂ q) B l z
          (fun i => b i.succ)) y -
        fderiv ℝ (fun z => abt u (chartAt E₂ q) D l z
          (fun i => b i.succ)) y :=
      fderiv_sub ((hBs y hy l (fun i => b i.succ)).differentiableAt (by simp))
        ((hDs y hy l (fun i => b i.succ)).differentiableAt (by simp))
    rw [hfd]
    have hzero : (⟨0, by omega⟩ : Fin (2 + (l + 1))) = 0 := by
      apply Fin.ext
      simp
    simp only [hzero, sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hswap (v w z t : ℝ) : (v - w) - (z - t) = (v - z) - (w - t) := by ring
    exact hswap _ _ _ _
  · intro j hj b
    have heq : (fun y => T 0 y b) = (fun y =>
        vh B (chartAt E₂ q) y (b 0) (b 1) -
          vh D (chartAt E₂ q) y (b 0) (b 1)) := by
      funext y
      dsimp only [T, abt]
      ring
    rw [heq]
    exact hb j hj (b 0) (b 1)
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option maxSynthPendingDepth 12
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Analysis.Calculus
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
private noncomputable def fVh (a b : Fin 3) :
    (E₃ →L[ℝ] E₃ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ b)).comp
    (ContinuousLinearMap.apply ℝ (E₃ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 3) ℝ a))
variable {M : Type u} [Qb M]
  [Qc E₃ M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qk M] [Qr M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "OrdinaryFlow" => aza (I := I) (F := F) R
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qc E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {J : Set ℝ} {L : akC.{u} J} :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wQa
    (p : ℕ → (OrdinaryFlow).point) (hp : ∀ k, 0 < (OrdinaryFlow).scalar (p k))
    (hd : Tendsto (fun k => (OrdinaryFlow).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9 (bo4 (OrdinaryFlow) p hp hd) J)
    (hJ : UniqueDiffOn ℝ J) (N : d9 (C.limit.flow.metric 0))
    (m : ℕ) (hm : m + 1 ≤ Nat.floor N.epsilon⁻¹)
    (a : C.limit.rS.carrier) {H : Set E₃} (hH : Qg H)
    (hHt : H ⊆ (extChartAt (𝓡 3) a).target) (rho : ℝ) (jD : 0 < rho) :
    ∀ᶠ k : ℕ in atTop, ∀ (q : aZ) (s : ℝ),
      s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
      N.cO (q, s) ∈ (extChartAt (𝓡 3) a).source →
      (extChartAt (𝓡 3) a) (N.cO (q, s)) ∈ H →
      ∀ j ≤ m, ∀ i l : Fin 3,
        ‖iteratedFDeriv ℝ j (fun y =>
          vh
            (avJ (C.embedding k) N.cO 0)
            (chartAt E₂ q) y i l -
          vh
            (oP (C.limit.flow.metric 0) N.cO)
            (chartAt E₂ q) y i l) (0, s)‖ < rho := by
  classical
  let : T2Space C.limit.carrier.carrier := C.limit.carrier.t2Space
  let c := extChartAt (𝓡 3) a
  obtain ⟨D, hD, bfd⟩ := N.lNq m hm a hH hHt
  choose B hB hbound using fun j : Fin (m + 1) =>
    dEs (E := E₃) (F := E₃) (G := ℝ) j hD
  let B0 : ℝ := ∑ j : Fin (m + 1), B j
  let E0 : ℝ := ∑ ij : Fin 3 × Fin 3, ‖fVh ij.1 ij.2‖
  let L0 : ℝ := max 1 ‖bTT‖
  have hB0 : 0 ≤ B0 := Finset.sum_nonneg fun j _ => hB j
  have hE0 : 0 ≤ E0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL0 : 1 ≤ L0 := le_max_left _ _
  let A0 := E0 * B0 * L0 ^ m
  have hA0 : 0 ≤ A0 := mul_nonneg (mul_nonneg hE0 hB0)
    (pow_nonneg (zero_le_one.trans hL0) _)
  let eta := rho / (A0 + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : A0 * eta < rho := by
    have hh : (A0 + 1) * eta = rho := by dsimp [eta]; field_simp
    nlinarith
  have hcompact : Qg (c.symm '' H) :=
    hH.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hHt)
  obtain ⟨j0, hj0⟩ := C.aoZ hcompact
  have hdom : ({0} ×ˢ H) ⊆ {z | z ∈ aXr C.limit a ∧
      c.symm z.2 ∈ C.exhaustion.space j0} := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rcases mem_singleton_iff.mp ht with rfl
    exact ⟨⟨C.limit.zero_mem, hHt hy⟩, hj0 ⟨y, hy, rfl⟩⟩
  obtain ⟨k0, wQe, hk0⟩ := lMT
    R p hp hd C hJ a j0 m ({0} ×ˢ H) (isCompact_singleton.prod hH) hdom eta jh
  filter_upwards [eventually_ge_atTop k0] with k hk q s hs hsource hcenter j hj i l
  let φ := N.bhF q s
  let f := c ∘ φ
  let T : E₃ → E₃ →L[ℝ] E₃ →L[ℝ] ℝ := fun y =>
    bJp (C.embedding k) a 0 y - bJq C.limit a 0 y
  have hφ0 : φ 0 = N.cO (q, s) :=
    congrArg N.cO (dT5 q s)
  have hf0 : f 0 = c (N.cO (q, s)) := congrArg c hφ0
  have hc := (hk0 k hk).1
    (show (0, c (N.cO (q, s))) ∈ ({0} : Set ℝ) ×ˢ H from ⟨rfl, hcenter⟩)
  have w7 : c.symm (f 0) ∈ C.exhaustion.space k := by
    rw [hf0]
    exact C.exhaustion.avu (wQe.trans hk) (hj0 ⟨_, hcenter, rfl⟩)
  have hφ : Ql (𝓡 3) (𝓡 3) ∞ φ 0 :=
    N.cnp q s (by simpa using hs)
  have lC : φ 0 ∈ c.source := by rw [hφ0]; exact hsource
  have hf : Qh ℝ ∞ f 0 := contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_extChartAt (I := 𝓡 3) (x := a) (n := ∞)).contMDiffAt
      (by simpa only [extChartAt_source] using
        (isOpen_extChartAt_source a).mem_nhds lC)).comp 0 hφ)
  have hT : Qh ℝ ∞ T (f 0) :=
    (lMU R (C.embedding k)
      (C.exhaustion.ak0 k) (convex_Icc _ _).isPreconnected hc.1 a
        ⟨by rw [hf0]; exact hc.2, w7⟩).sub
      (jO2 C.limit a C.limit.zero_mem
        (by rw [hf0]; exact hHt hcenter))
  have cnu (r : ℕ) (hr : r ≤ j) : ‖iteratedFDeriv ℝ r T (f 0)‖ ≤ eta := by
    rw [hf0]
    exact ((hk0 k hk).2 (0, c (N.cO (q, s))) ⟨rfl, hcenter⟩ r
      (hr.trans hj)).le
  let j' : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let P := fun x => (T (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)
  have hP : Qh ℝ ∞ P 0 := hf.ewk hT
  have b0y : ‖iteratedFDeriv ℝ j P 0‖ ≤ B j' * eta :=
    hbound j' f T 0 hf hT (fun r hr => bfd q s hs hsource hcenter r (by omega))
      eta jh.le cnu
  let F0 : n6 → ℝ := fun y =>
    vh
      (avJ (C.embedding k) N.cO 0) (chartAt E₂ q) y i l -
    vh
      (oP (C.limit.flow.metric 0) N.cO) (chartAt E₂ q) y i l
  have heq : (fun x : E₃ => F0 (a4y x + (0, s)))
      =ᶠ[𝓝 (0 : E₃)] (fVh i l) ∘ P := by
    have iJ := hφ.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds lC)
    have mJ : ∀ᶠ x : E₃ in 𝓝 0,
        x 2 + s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := by
      have hcont : ContinuousAt (fun x : E₃ => x 2 + s) 0 :=
        ((EuclideanSpace.proj 2 : E₃ →L[ℝ] ℝ).continuous.add continuous_const).continuousAt
      exact hcont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by simpa using hs))
    filter_upwards [iJ, mJ] with x hx bSi
    exact prO
      (C.embedding k) N q s a hc.1 bSi hx i l
  have hscalar := (fVh i l).contDiff.contDiffAt.comp 0 hP
  have hFE := hscalar.congr_of_eventuallyEq heq
  have hE : ‖fVh i l‖ ≤ E0 :=
    Finset.single_le_sum (fun ij _ => norm_nonneg (fVh ij.1 ij.2))
      (Finset.mem_univ (i, l))
  have cBT : ‖iteratedFDeriv ℝ j
      (fun x : E₃ => F0 (a4y x + (0, s))) 0‖ ≤
        E0 * B0 * eta := by
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    calc
      _ ≤ ‖fVh i l‖ * ‖iteratedFDeriv ℝ j P 0‖ :=
        (fVh i l).norm_iteratedFDeriv_comp_left hP
          (by exact_mod_cast le_top)
      _ ≤ E0 * (B j' * eta) := mul_le_mul hE b0y (norm_nonneg _) hE0
      _ ≤ E0 * (B0 * eta) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun r _ => hB r) (Finset.mem_univ j')) jh.le) hE0
      _ = _ := by ring
  have hlin : ‖bTT‖ ^ j ≤ L0 ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ hL0 hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ j
        (fun x : E₃ => F0 (a4y x + (0, s))) 0‖ *
          ‖bTT‖ ^ j :=
      fVf F0 s j
        (hFE.of_le (by exact_mod_cast le_top))
    _ ≤ (E0 * B0 * eta) * L0 ^ m :=
      mul_le_mul cBT hlin (pow_nonneg (norm_nonneg _) _) (by positivity)
    _ = A0 * eta := by dsimp [A0]; ring
    _ < rho := cQ
end PoincareMT.nD
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology ENNReal
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oaw
    {e : Qa ℝ (Fin n) → M} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    (hbij : ∀ x ∈ U, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e x))
    (hinj : InjOn e U) :
    ∃ Φ : Qu (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
      (Φ : Qa ℝ (Fin n) → M) = e ∧ Φ.source = U ∧ Φ.target = e '' U := by
  let q := hinj.toPartialEquiv e U
  let H := OpenPartialHomeomorph.ofContinuousOpenRestrict q he.continuousOn
    (fca hU he hbij).isOpenMap hU
  have yQ : Qf (𝓡 n) (𝓡 n) ∞ H.symm H.target := by
    intro y hy
    have hx := H.map_target hy
    have hleft : ∀ᶠ z in 𝓝 (H.symm y), H.symm (e z) = z := by
      filter_upwards [H.open_source.mem_nhds hx] with z hz
      exact H.left_inv hz
    have h := Poincare.cxZ
      (he.contMDiffAt (hU.mem_nhds hx)) (hbij _ hx) hleft
    have hright : e (H.symm y) = y := H.right_inv hy
    rw [hright] at h
    exact h.contMDiffWithinAt
  let Φ : Qu (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞ :=
    { H.toPartialEquiv with
      open_source := H.open_source
      open_target := H.open_target
      contMDiffOn_toFun := he
      contMDiffOn_invFun := yQ }
  exact ⟨Φ, rfl, rfl, rfl⟩
namespace RiemannianMetric
theorem jnx
    (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hcover : e '' Poincare.aCt.aC2
      (fun v => g.edist p (e v)) R = g.ball p R)
    (j4 : ∀ v ∈ Metric.ball 0 ρ, g.edist p (e v) ≤ ENNReal.ofReal ‖v‖)
    (hinj : InjOn e (Metric.ball 0 ρ)) :
    e '' Metric.ball 0 ρ = g.ball p ρ ∧
      ∀ v ∈ Metric.ball 0 ρ, g.edist p (e v) = ENNReal.ofReal ‖v‖ := by
  have oax := Poincare.aCt.jny
    g p hcover hρ hρR
  have hmaps : MapsTo e (Metric.ball 0 ρ) (g.ball p ρ) := by
    intro v hv
    apply (j4 v hv).trans_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by simpa using hv)
  refine ⟨?_, ?_⟩
  · apply Set.Subset.antisymm hmaps.image_subset
    rw [← oax]
    exact image_mono inter_subset_right
  · intro v hv
    have hq := hmaps hv
    rw [← oax] at hq
    obtain ⟨w, ⟨hw, hwρ⟩, heq⟩ := hq
    have hwv : w = v := hinj hwρ hv heq
    simpa only [hwv, mem_ofPred_eq] using hw.2
theorem trK [T2Space M]
    (g : RiemannianMetric n M) (p : M) {R ρ : ℝ} (hR : 0 < R)
    (hcompact : Qg (closure (g.ball p R)))
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (j4 : ∀ v ∈ Metric.ball 0 R, g.edist p (e v) ≤ ENNReal.ofReal ‖v‖)
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hbij : ∀ v ∈ Metric.ball 0 ρ, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hinj : InjOn e (Metric.closedBall 0 ρ)) :
    ∃ Φ : Qu (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞,
      (Φ : Qa ℝ (Fin n) → M) = e ∧
      Φ.source = Metric.ball 0 ρ ∧ Φ.target = g.ball p ρ ∧
      ∀ v ∈ Metric.ball 0 ρ, g.edist p (e v) = ENNReal.ofReal ‖v‖ := by
  have hcover := Poincare.aCt.fb8
    g p hR hcompact L e hL he0 hed ow
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) ρ ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball hρR.le
  have hinj' := hinj.mono Metric.ball_subset_closedBall
  obtain ⟨himage, hmin⟩ := g.jnx p hρ hρR.le hcover
    (fun v hv => j4 v (hsub hv)) hinj'
  obtain ⟨Φ, hΦ, hsource, htarget⟩ := oaw
    Metric.isOpen_ball (he.mono hsub) hbij hinj'
  exact ⟨Φ, hΦ, hsource, htarget.trans himage, hmin⟩
end RiemannianMetric
end PoincareMT
end
end
section
noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsG
    (g : RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R r : ℝ}
    (hr : 0 < r) (hrR : r ≤ R)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e x))
    (jG : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    (hcover : e '' Poincare.aCt.aC2
      (fun v => g.edist p (e v)) R = g.ball p R)
    {k : ℕ} (y : Fin k → Qa ℝ (Fin n)) (hy : Injective y)
    (hyp : ∀ i, e (y i) = p) (tO : ∀ i, ‖y i‖ + 2 * r < R) :
    ∀ q ∈ g.ball p r, ∃ z : Fin k → Qa ℝ (Fin n),
      Injective z ∧ ∀ i, z i ∈ Metric.ball 0 R ∧ e (z i) = q := by
  intro q hq
  rw [← Poincare.aCt.jny
    g p hcover hr hrR] at hq
  obtain ⟨v, ⟨hv, hvr⟩, hvq⟩ := hq
  have htmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans_lt
      (by simpa using hv.1)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ (fun u : ℝ => e (u • v)) t :=
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htmem t ht))).comp t
      (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  obtain ⟨z, hz, hzp⟩ := tsH g he hbij jG
    hc (norm_nonneg v) (fun t ht => (oM v hv.1 t ht).le) y hy
    (fun i => by simpa only [zero_smul, he0] using hyp i) (fun i => by
      have kUA : ‖v‖ < r := by simpa using hvr
      linarith [tO i])
  exact ⟨z, hz, fun i => ⟨(hzp i).1, by simpa only [one_smul, hvq] using (hzp i).2.1⟩⟩
theorem tr4
    [Qk M] [Qr M] [T3Space M]
    (g : RiemannianMetric n M) (p : M) {R r : ℝ}
    (hR : 0 < R) (hcompact : Qg (closure (g.ball p R)))
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) p).symm
      (extChartAt (𝓡 n) p p) (L v) (L w) = inner ℝ v w)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    (hb : ∀ x ∈ Metric.ball 0 R, ∀ w : Qa ℝ (Fin n),
      ‖w‖ / 2 ≤ g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) ∧
      g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x w) ≤ 3 * ‖w‖ / 2)
    (hr : 0 < r) (hrR : r ≤ R)
    {k : ℕ} (y : Fin k → Qa ℝ (Fin n)) (hy : Injective y)
    (hyp : ∀ i, e (y i) = p) (tO : ∀ i, ‖y i‖ + 2 * r < R) :
    (k : ℝ≥0∞) * g.e6 (g.ball p r) ≤
      ENNReal.ofReal ((n.factorial : ℝ) * (3 / 2 : ℝ) ^ n) *
        volume (Metric.ball (0 : Qa ℝ (Fin n)) R) := by
  have hbij (x) (hx : x ∈ Metric.ball 0 R) :=
    g.jnB x (fun w => (hb x hx w).1)
  have hcover := Poincare.aCt.fb8
    g p hR hcompact L e hL he0 hed ow
  have abD := g.tsG p hr hrR he he0 hbij
    (fun x hx w => (hb x hx w).1) oM hcover y hy hyp tO
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qw M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hmeas : MeasurableSet (g.ball p r) := by
    change MeasurableSet {q : M | EDist.edist p q < ENNReal.ofReal r}
    simp_rw [edist_comm p]
    exact Metric.isOpen_eball.measurableSet
  apply g.trC
    Metric.isOpen_ball hmeas he hbij _ abD
  intro x hx w
  convert (hb x hx w).2 using 1
  ring
end PoincareMT.RiemannianMetric
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Function
namespace PoincareMT
variable {E : Type*} [Qp E] [Qy ℝ E]
  [FiniteDimensional ℝ E]
theorem tsP
    {m : ℕ} (hm : 0 < m) {r δ : ℝ} (hr : 0 ≤ r)
    (A : Fin m → E → E)
    (hA : ∀ i, Qi (A i) (Metric.closedBall 0 r))
    (hA0 : ∀ z ∈ Metric.closedBall 0 r, A ⟨0, hm⟩ z = z)
    (hcenter : ∀ i, ‖A i 0‖ ≤ δ) :
    ∃ y ∈ Metric.closedBall (0 : E) r,
      IsMinOn (fun z => ∑ i, ‖A i z‖ ^ 2) (Metric.closedBall 0 r) y ∧
      ‖y‖ ^ 2 ≤ (m : ℝ) * δ ^ 2 := by
  classical
  have hzero : (0 : E) ∈ Metric.closedBall 0 r := by simpa using hr
  have hcont : Qi (fun z => ∑ i, ‖A i z‖ ^ 2)
      (Metric.closedBall 0 r) := continuousOn_finsetSum _ (fun i _ => (hA i).norm.pow 2)
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall (0 : E) r).exists_isMinOn ⟨0, hzero⟩ hcont
  refine ⟨y, hy, hmin, ?_⟩
  have hterm : ‖y‖ ^ 2 ≤ ∑ i, ‖A i y‖ ^ 2 := by
    calc
      ‖y‖ ^ 2 = ‖A ⟨0, hm⟩ y‖ ^ 2 := by rw [hA0 y hy]
      _ ≤ ∑ i, ‖A i y‖ ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg (‖A i y‖))
          (Finset.mem_univ (⟨0, hm⟩ : Fin m))
  have hsum : (∑ i, ‖A i 0‖ ^ 2) ≤ (m : ℝ) * δ ^ 2 := by
    calc
      (∑ i, ‖A i 0‖ ^ 2) ≤ ∑ _i : Fin m, δ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (hcenter i) 2
      _ = (m : ℝ) * δ ^ 2 := by simp
  exact hterm.trans ((hmin hzero).trans hsum)
theorem tst
    {X : Type*} {K : Set X} {F : X → ℝ} {x y : X}
    (hx : IsMinOn F K x) (hy : IsMinOn F K y)
    (c : ℝ → X) (hc : MapsTo c (Icc (0 : ℝ) 1) K)
    (hc0 : c 0 = x) (hc1 : c 1 = y)
    (hstrict : x ≠ y → StrictConvexOn ℝ (Icc (0 : ℝ) 1) (F ∘ c)) : x = y := by
  by_contra hne
  have g9E : IsMinOn (F ∘ c) (Icc (0 : ℝ) 1) 0 := by
    intro t ht
    change F (c 0) ≤ F (c t)
    rw [hc0]
    exact hx (hc ht)
  have kUB : IsMinOn (F ∘ c) (Icc (0 : ℝ) 1) 1 := by
    intro t ht
    change F (c 1) ≤ F (c t)
    rw [hc1]
    exact hy (hc ht)
  have h := (hstrict hne).eq_of_isMinOn g9E kUB (by simp) (by simp)
  norm_num at h
theorem tsQ
    {X : Type*} (d : X → X) (F : X → ℝ) {m : ℕ} {y : X}
    (p8 : d^[m] y = y) :
    (∑ i : Fin m, F (d^[i.val] (d y))) = ∑ i : Fin m, F (d^[i.val] y) := by
  have bH9 (k : ℕ) :
      (∑ i : Fin k, F (d^[i.val] (d y))) + F y =
        (∑ i : Fin k, F (d^[i.val] y)) + F (d^[k] y) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← Function.iterate_succ_apply]
      linarith
  have h := bH9 m
  rw [p8] at h
  linarith
theorem tsr
    {m : ℕ} (hm : 0 < m) {r δ : ℝ} (hr : 0 < r)
    (hδ : δ < r / 16) (zQ : (m : ℝ) * δ ^ 2 < (r / 16) ^ 2)
    (d : E → E)
    (hcont : ∀ i : Fin m, Qi (d^[i.val]) (Metric.closedBall 0 r))
    (hcenter : ∀ i : Fin m, ‖d^[i.val] 0‖ ≤ δ)
    (p8 : EqOn (d^[m]) id (Metric.closedBall 0 r))
    (kUw : ∀ x ∈ Metric.closedBall (0 : E) r, ‖d x‖ ≤ δ + 2 * ‖x‖)
    (hfree : ∀ x ∈ Metric.closedBall (0 : E) r, d x ≠ x) :
    ∃ y : E, y ≠ d y ∧ ‖y‖ < r / 16 ∧ ‖d y‖ < 3 * r / 16 ∧
      IsMinOn (fun z => ∑ i : Fin m, ‖d^[i.val] z‖ ^ 2)
        (Metric.closedBall 0 r) y ∧
      IsMinOn (fun z => ∑ i : Fin m, ‖d^[i.val] z‖ ^ 2)
        (Metric.closedBall 0 r) (d y) := by
  obtain ⟨y, hy, hmin, tsR⟩ := tsP hm hr.le
    (fun i : Fin m => d^[i.val]) hcont (by simp) hcenter
  have bgC : ‖y‖ < r / 16 := by
    have aek := tsR.trans_lt zQ
    nlinarith [norm_nonneg y]
  have tsS : ‖d y‖ < 3 * r / 16 := by
    have hd := kUw y hy
    linarith
  refine ⟨y, (hfree y hy).symm, bgC, tsS, hmin, ?_⟩
  intro z hz
  change (∑ i : Fin m, ‖d^[i.val] (d y)‖ ^ 2) ≤ _
  rw [tsQ d (fun z => ‖z‖ ^ 2) (p8 hy)]
  exact hmin hz
end PoincareMT
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tsW
    {f : Qa ℝ (Fin n) → M} {R : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {U : Set (Qa ℝ (Fin n))}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hd : Qi d U) (hdmem : MapsTo d U (Metric.ball 0 R))
    (czb : EqOn (f ∘ d) f U)
    {l k : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R}
    (hl : Qi l (Icc (0 : ℝ) 1)) (hk : Qi k (Icc (0 : ℝ) 1))
    (c8P : ∀ t ∈ Icc (0 : ℝ) 1, (l t : Qa ℝ (Fin n)) ∈ U)
    (r8 : EqOn (fun t => f (l t)) (fun t => f (k t)) (Icc (0 : ℝ) 1))
    (hzero : d (l 0) = k 0) :
    EqOn (fun t => d (l t)) (fun t => (k t : Qa ℝ (Fin n))) (Icc (0 : ℝ) 1) := by
  let B := Metric.ball (0 : Qa ℝ (Fin n)) R
  let F := B.domRestrict f
  let a : C(unitInterval, B) :=
    ⟨fun t => ⟨d (l t), hdmem (c8P t t.property)⟩,
      (hd.comp_continuous
        (continuous_subtype_val.comp (hl.comp_continuous continuous_subtype_val
          (fun t => t.property))) (fun t => c8P t t.property)).subtype_mk _⟩
  let b : C(unitInterval, B) :=
    ⟨fun t => k t, hk.comp_continuous continuous_subtype_val (fun t => t.property)⟩
  have heq := (T2Space.isSeparatedMap F).eq_of_comp_eq
    (fca Metric.isOpen_ball hf hbij).isLocallyInjective
    a.continuous b.continuous (funext fun t =>
      (czb (c8P t t.property)).trans (r8 t.property)) 0 (Subtype.ext hzero)
  intro t ht
  exact congrArg Subtype.val (congrFun heq ⟨t, ht⟩)
theorem oaQ
    {f : Qa ℝ (Fin n) → M} {R : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {v : Qa ℝ (Fin n)} {N : ℕ} (hN : 0 < N)
    (aby : ‖v‖ + 4 * (N : ℝ) * ‖v‖ < R)
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hd : Qi d {x | ‖v‖ + 2 * ‖x‖ < R})
    (hdmem : MapsTo d {x | ‖v‖ + 2 * ‖x‖ < R} (Metric.ball 0 R))
    (czb : EqOn (f ∘ d) f {x | ‖v‖ + 2 * ‖x‖ < R}) (bV4 : d 0 = v)
    (y : Fin (N + 1) → Metric.ball (0 : Qa ℝ (Fin n)) R)
    (hyzero : (y 0 : Qa ℝ (Fin n)) = 0)
    (hJ6 : (y ⟨1, by omega⟩ : EuclideanSpace ℝ (Fin n)) = v)
    (bgC : ∀ i, ‖(y i : Qa ℝ (Fin n))‖ ≤ 2 * (i : ℝ) * ‖v‖)
    (aDQ : ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
      Qi l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
      EqOn (fun t => f (l t)) (fun t : ℝ => f (t • v)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖(l t : Qa ℝ (Fin n)) - y i.castSucc‖ ≤ 2 * ‖v‖ * t) :
    ∀ i : Fin N, d (y i.castSucc) = y i.succ := by
  have hstep (j : ℕ) (hj : j < N) :
      d (y ⟨j, by omega⟩) = y ⟨j + 1, by omega⟩ := by
    induction j with
    | zero => simpa only [Fin.mk_zero, hyzero, bV4] using hJ6.symm
    | succ j ih =>
      let i : Fin N := ⟨j, by omega⟩
      let i' : Fin N := ⟨j + 1, hj⟩
      obtain ⟨l, hl, hlzero, hJ7, fcb, dko⟩ := aDQ i
      obtain ⟨k, hk, bIa, djw, hJ8, _⟩ := aDQ i'
      have c8P (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
          (l t : Qa ℝ (Fin n)) ∈ {x | ‖v‖ + 2 * ‖x‖ < R} := by
        have hb := dko t ht
        have hyb := bgC i.castSucc
        have htri := norm_add_le
          ((l t : Qa ℝ (Fin n)) - y i.castSucc)
          (y i.castSucc : Qa ℝ (Fin n))
        rw [sub_add_cancel] at htri
        have hij : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt i.is_lt
        have hmul := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2 * ‖v‖ by positivity)
        have hmul' := mul_le_mul_of_nonneg_right hij (norm_nonneg v)
        simp only [i, Fin.val_castSucc] at hyb
        change ‖v‖ + 2 * ‖(l t : EuclideanSpace ℝ (Fin n))‖ < R
        nlinarith
      have hzero : d (l 0) = k 0 := by
        rw [hlzero, bIa]
        exact ih (by omega)
      have heq := tsW hf hbij hd hdmem czb hl hk c8P
        (fcb.trans hJ8.symm) hzero
      have j6 := heq (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      change d (l 1) = (k 1 : EuclideanSpace ℝ (Fin n)) at j6
      rw [hJ7, djw] at j6
      exact j6
  intro i
  exact hstep i i.is_lt
omit [Qb M] [Qc (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] in
theorem kUx
    {f : Qa ℝ (Fin n) → M} {R a : ℝ}
    {v : Qa ℝ (Fin n)}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hd : Qo ℝ ∞ d {x | ‖v‖ + 2 * ‖x‖ < R})
    (czb : EqOn (f ∘ d) f {x | ‖v‖ + 2 * ‖x‖ < R})
    (crV : ∀ x ∈ {x | ‖v‖ + 2 * ‖x‖ < R}, ‖d x - v‖ ≤ 2 * ‖x‖)
    (N : ℕ) (aby : ‖v‖ + 2 * ((2 : ℝ) ^ N * (a + ‖v‖)) < R) :
    ∀ i ≤ N,
      Qo ℝ ∞ (d^[i]) (Metric.ball 0 a) ∧
      MapsTo (d^[i]) (Metric.ball 0 a) {x | ‖v‖ + 2 * ‖x‖ < R} ∧
      EqOn (f ∘ d^[i]) f (Metric.ball 0 a) ∧
      ∀ x ∈ Metric.ball (0 : Qa ℝ (Fin n)) a,
        ‖d^[i] x‖ + ‖v‖ ≤ (2 : ℝ) ^ i * (‖x‖ + ‖v‖) := by
  have hmem (i : ℕ) (hi : i ≤ N) (x : Qa ℝ (Fin n))
      (hx : x ∈ Metric.ball 0 a)
      (hb : ‖d^[i] x‖ + ‖v‖ ≤ (2 : ℝ) ^ i * (‖x‖ + ‖v‖)) :
      d^[i] x ∈ {x | ‖v‖ + 2 * ‖x‖ < R} := by
    have hx' : ‖x‖ < a := by simpa using hx
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
    have hmul := mul_le_mul_of_nonneg_right hpow (add_nonneg (norm_nonneg x) (norm_nonneg v))
    have hmul' := mul_le_mul_of_nonneg_left (le_of_lt hx') (by positivity : 0 ≤ (2 : ℝ) ^ N)
    change ‖v‖ + 2 * ‖d^[i] x‖ < R
    nlinarith [norm_nonneg v]
  intro i hi
  induction i with
  | zero =>
      refine ⟨contDiffOn_id, ?_, ?_, ?_⟩
      · intro x hx
        exact hmem 0 hi x hx (by simp)
      · intro x hx
        rfl
      · intro x hx
        simp
  | succ i ih =>
      obtain ⟨his, himem, kUE, hibound⟩ := ih (by omega)
      have hb (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 a) :
          ‖d^[i + 1] x‖ + ‖v‖ ≤ (2 : ℝ) ^ (i + 1) * (‖x‖ + ‖v‖) := by
        have h := crV (d^[i] x) (himem hx)
        have htri := norm_add_le (d (d^[i] x) - v) v
        rw [sub_add_cancel] at htri
        rw [Function.iterate_succ_apply', pow_succ]
        nlinarith [hibound x hx]
      refine ⟨?_, fun x hx => hmem (i + 1) hi x hx (hb x hx), ?_, hb⟩
      · simpa only [Function.iterate_succ'] using hd.comp his himem
      · intro x hx
        change f (d^[i + 1] x) = f x
        rw [Function.iterate_succ_apply']
        exact (czb (himem hx)).trans (kUE hx)
theorem tsX
    {f : Qa ℝ (Fin n) → M} {R a : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {v : Qa ℝ (Fin n)}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    (hd : Qo ℝ ∞ d {x | ‖v‖ + 2 * ‖x‖ < R})
    (czb : EqOn (f ∘ d) f {x | ‖v‖ + 2 * ‖x‖ < R})
    (crV : ∀ x ∈ {x | ‖v‖ + 2 * ‖x‖ < R}, ‖d x - v‖ ≤ 2 * ‖x‖)
    (N : ℕ) (ha : 0 < a) (aby : ‖v‖ + 2 * ((2 : ℝ) ^ N * (a + ‖v‖)) < R)
    (i : ℕ) (hi : i ≤ N) (aqe : d^[i] 0 = 0) :
    EqOn (d^[i]) id (Metric.ball 0 a) := by
  obtain ⟨his, himem, kUE, _⟩ :=
    kUx hd czb crV N aby i hi
  have hUsub : {x : Qa ℝ (Fin n) | ‖v‖ + 2 * ‖x‖ < R} ⊆
      Metric.ball 0 R := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right]
    change ‖v‖ + 2 * ‖x‖ < R at hx
    linarith [norm_nonneg v, norm_nonneg x]
  have cQ : Metric.ball (0 : Qa ℝ (Fin n)) a ⊆ Metric.ball 0 R := by
    intro x hx
    exact hUsub ((kUx hd czb crV N aby 0
      (Nat.zero_le N)).2.1 hx)
  let A := Metric.ball (0 : Qa ℝ (Fin n)) a
  let B := Metric.ball (0 : Qa ℝ (Fin n)) R
  let F := B.domRestrict f
  let s : C(A, B) := ⟨fun x => ⟨d^[i] x, hUsub (himem x.property)⟩,
    (his.continuousOn.comp_continuous continuous_subtype_val
      (fun x => x.property)).subtype_mk _⟩
  let t : C(A, B) := ⟨fun x => ⟨x, cQ x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have : Qm A := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball (0 : Qa ℝ (Fin n)) a).isPreconnected
  have heq := (T2Space.isSeparatedMap F).eq_of_comp_eq
    (fca Metric.isOpen_ball hf hbij).isLocallyInjective
    s.continuous t.continuous (funext fun x => kUE x.property)
    ⟨0, by simpa [A] using ha⟩ (Subtype.ext aqe)
  intro x hx
  exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)
theorem oaR
    {E : Type*} [Zero E] {N : ℕ} (d : E → E) (y : Fin (N + 1) → E)
    (hzero : y 0 = 0) (hstep : ∀ i : Fin N, d (y i.castSucc) = y i.succ) :
    ∀ i : Fin (N + 1), d^[i.val] 0 = y i := by
  have h (i : ℕ) (hi : i ≤ N) : d^[i] 0 = y ⟨i, by omega⟩ := by
    induction i with
    | zero => simpa using hzero.symm
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      exact hstep ⟨i, by omega⟩
  intro i
  exact h i (by omega)
theorem tsY
    {f : Qa ℝ (Fin n) → M} {R : ℝ}
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 R))
    (hbij : ∀ x ∈ Metric.ball 0 R, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x))
    {N : ℕ} {c : ℝ → M}
    (y : Fin (N + 1) → Metric.ball (0 : Qa ℝ (Fin n)) R)
    (aDQ : ∀ i : Fin N, ∃ l : ℝ → Metric.ball (0 : Qa ℝ (Fin n)) R,
      Qi l (Icc 0 1) ∧ l 0 = y i.castSucc ∧ l 1 = y i.succ ∧
      EqOn (fun t => f (l t)) c (Icc 0 1))
    (i j : Fin (N + 1)) (hij : i < j) (heq : y i = y j) :
    ∃ k : Fin (N + 1), 0 < k.val ∧ y k = y 0 := by
  have hpred (p q : Fin N) (hpq : y p.succ = y q.succ) :
      y p.castSucc = y q.castSucc := by
    obtain ⟨l, hl, hlzero, hJ7, fcb⟩ := aDQ p
    obtain ⟨k, hk, bIa, djw, hJ8⟩ := aDQ q
    have heq := (T2Space.isSeparatedMap
      ((Metric.ball (0 : Qa ℝ (Fin n)) R).domRestrict f)).eqOn_of_comp_eqOn
      (fca Metric.isOpen_ball hf hbij).isLocallyInjective
      isPreconnected_Icc hl hk (fcb.trans hJ8.symm)
      (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      (by simpa only [hJ7, djw] using hpq)
    simpa only [hlzero, bIa] using heq (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hcancel (p q : ℕ) (hp : p ≤ N) (hq : q ≤ N) (hpq : p < q)
      (heq : y ⟨p, by omega⟩ = y ⟨q, by omega⟩) :
      y ⟨q - p, by omega⟩ = y 0 := by
    induction p generalizing q with
    | zero => simpa using heq.symm
    | succ p ih =>
      have hqpos : 0 < q := by omega
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
      have h := hpred ⟨p, by omega⟩ ⟨q, by omega⟩ heq
      simpa using ih q (by omega) (by omega) (by omega) h
  exact ⟨⟨j.val - i.val, by omega⟩, Nat.sub_pos_of_lt hij,
    hcancel i j (by omega) (by omega) hij heq⟩
end PoincareMT
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ}
theorem og.trQ
    {g h : RiemannianMetric n (Qa ℝ (Fin n))}
    {f : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (d7 : ∀ y ∈ U, ∀ a b : Qa ℝ (Fin n),
      g.inner y a b = h.inner (f y)
        (mfderiv (𝓡 n) (𝓡 n) f y a) (mfderiv (𝓡 n) (𝓡 n) f y b))
    {γ : ℝ → Qa ℝ (Fin n)} {I : Set ℝ}
    (hγ : g.og γ I) (hI : IsOpen I) (hγU : MapsTo γ I U) :
    h.og (f ∘ γ) I := by
  have hcoeff (k : RiemannianMetric n (Qa ℝ (Fin n))) :
      k.c7 id = k.jd := by
    ext x a b
    simp only [c7, mfderiv_id, jd]
    rfl
  have azn (t : ℝ) (ht : t ∈ I) :
      Qj γ (deriv γ t) t ∧ Qj (deriv γ)
        (-ajp g.jd (γ t) (deriv γ t) (deriv γ t)) t := by
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, hcoeff, id_eq] using
      hγ.c73 hI (γ t) (by simp) t ht
  intro t ht
  refine ⟨0, f ∘ γ, (fun s => fderiv ℝ f (γ s) (deriv γ s)), ?_⟩
  filter_upwards [hI.mem_nhds ht] with s hs
  have hfs := (hf _ (hγU hs)).contMDiffAt (hU.mem_nhds (hγU hs))
  have hm : ∀ᶠ y in 𝓝 (γ s), ∀ a b,
      g.jd y a b = h.jd (f y)
        (fderiv ℝ f y a) (fderiv ℝ f y b) := by
    filter_upwards [hU.mem_nhds (hγU hs)] with y hy a b
    have hh := d7 y hy a b
    rw [mfderiv_eq_fderiv] at hh
    convert! hh using 1
  have hsurj : Function.Surjective (fderiv ℝ f (γ s)) := by
    have hb := g.aXJ h (γ s)
      (fun a b => (d7 _ (hγU hs) a b).symm)
    rw [mfderiv_eq_fderiv] at hb
    convert! hb.2 using 1
  have adx := jfM
    ((g.afL (γ s)).differentiableAt (by simp))
    ((h.afL (f (γ s))).differentiableAt (by simp))
    (g.akx _) (h.akx _) (h.symm _)
    (contMDiffAt_iff_contDiffAt.mp hfs) hsurj hm (azn s hs).1 (azn s hs).2
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_target, mem_univ, id_eq,
    hcoeff, Function.comp_apply, true_and]
  exact adx
variable {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem trR
    (G : RiemannianMetric n (Qa ℝ (Fin n))) (g : RiemannianMetric n M)
    {e : Qa ℝ (Fin n) → M}
    {d : Qa ℝ (Fin n) → Qa ℝ (Fin n)}
    {x : Qa ℝ (Fin n)}
    (he : Qs (𝓡 n) (𝓡 n) e (d x))
    (hd : DifferentiableAt ℝ d x) (r8 : (e ∘ d) =ᶠ[𝓝 x] e)
    (hGx : G.jd x = g.c7 e x)
    (trS : G.jd (d x) = g.c7 e (d x))
    (a b : Qa ℝ (Fin n)) :
    G.inner x a b = G.inner (d x)
      (mfderiv (𝓡 n) (𝓡 n) d x a) (mfderiv (𝓡 n) (𝓡 n) d x b) := by
  have hm := trT g he hd r8 a b
  rw [← hGx, ← trS] at hm
  rw [mfderiv_eq_fderiv]
  convert! hm.symm using 1
end PoincareMT.RiemannianMetric
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oaz
    {G : RiemannianMetric n (Qa ℝ (Fin n))}
    {g : RiemannianMetric n M} (DG : aO G) (D : aO g)
    {e : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (he : Ql (𝓡 n) (𝓡 n) ∞ e x)
    (hcoeff : G.jd =ᶠ[𝓝 x] g.c7 e) :
    DG.iQ x = D.iQ (e x) := by
  have d7 : ∀ᶠ y in 𝓝 x, ∀ a b : Qa ℝ (Fin n),
      G.inner y a b = g.inner (e y)
        (mfderiv (𝓡 n) (𝓡 n) e y a) (mfderiv (𝓡 n) (𝓡 n) e y b) := by
    filter_upwards [hcoeff] with y hy a b
    exact congrArg (fun B => B a b) hy
  have hinv : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible := by
    filter_upwards [d7] with y hy
    have hb := G.aXJ g y (fun a b => (hy a b).symm)
    let : FiniteDimensional ℝ (Qd (𝓡 n) y) := by
      unfold TangentSpace
      infer_instance
    let : FiniteDimensional ℝ (Qd (𝓡 n) (e y)) := by
      unfold TangentSpace
      infer_instance
    exact ⟨(LinearEquiv.ofBijective
      (mfderiv (𝓡 n) (𝓡 n) e y).toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  exact DG.em8 D he hinv d7
end PoincareMT.aO
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oa1 (g : RiemannianMetric n M)
    (hc : mC g) (p : M) :
    (fun v => g.gqr hc p (extChartAt (𝓡 n) p p, v)) =
      g.a91 hc p := by
  funext v
  let c := extChartAt (𝓡 n) p
  have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := p)
  simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
  have hvec : mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v = v :=
    congrArg (fun A => A v) hd
  change g.a91 hc (c.symm (c p))
    (mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v) = g.a91 hc p v
  rw [hvec]
  exact congrArg (fun q => g.a91 hc q v) (c.left_inv (mem_extChartAt_source p))
theorem ttC
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {K C r : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (hC : 0 < C) (hCK : C ≤ Poincare.ODE.Jacobi.a5b K)
    (p : M) (hr : 0 < r) (hrρ : r < g.aVj hc C p) :
    ∀ᶠ q in 𝓝 p, r ≤ g.aVj hc C q := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  obtain ⟨s, hrs, hsρ⟩ := exists_between hrρ
  have hs : 0 < s := hr.trans hrs
  have hsC : s < C := hsρ.trans_le (g.oa8 hc hC.le p)
  obtain ⟨L, hL⟩ := g.eJf p
  let A : Set E := L '' Metric.closedBall 0 s
  have hA : Qg A := (isCompact_closedBall (0 : E) s).image L.continuous
  have hcenter : (fun v => g.gqr hc p (c p, v)) =
      g.a91 hc p := g.oa1 hc p
  have hnorm (v : E) : g.cV p v = ‖L.symm v‖ := by
    simpa only [L.apply_symm_apply] using g.d4S p L hL (L.symm v)
  have bBT (v : E) (hv : v ∈ A) : g.cV p v ≤ s := by
    obtain ⟨w, hw, rfl⟩ := hv
    rw [g.d4S p L hL]
    simpa using hw
  have hinj : InjOn (fun v => g.gqr hc p (c p, v)) A := by
    rw [hcenter]
    exact (g.kUJ hc hC.le p).mono
      (fun v hv => (bBT v hv).trans_lt hsρ)
  have aBd : ∀ᶠ x in 𝓝 (c p),
      InjOn (fun v => g.gqr hc p (x, v)) A := by
    apply Poincare.ttD hA hinj
    · intro v _
      exact (g.kUH hc p (z := (c p, v))
        (mem_extChartAt_target p)).continuousAt
    · intro v hv
      apply Poincare.oa3
        (g.kUH hc p (z := (c p, v))
          (mem_extChartAt_target p))
      rw [hcenter]
      exact g.ttE D hc hK kq p
        ((bBT v hv).trans_lt (hsC.trans_le hCK))
  have hK6 : Ql (𝓡 n) (𝓡 n) ∞ c.symm (c p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (mem_extChartAt_target p))
  have hframe (v : E) : ‖L.symm v‖ =
      g.cV (c.symm (c p)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v) := by
    have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := p)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
    have hvec : mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v = v :=
      congrArg (fun B => B v) hd
    rw [hvec]
    have hp : c.symm (c p) = p := c.left_inv (mem_extChartAt_source p)
    rw [hp]
    exact (hnorm v).symm
  let k : ℝ≥0 := ⟨s / r, (div_pos hs hr).le⟩
  have hk : 1 < k := (lt_div_iff₀ hr).mpr (by simpa using hrs)
  have mK := g.eKt hK6 L.symm hframe hk
  have iJ : ∀ᶠ x in 𝓝 (c p), r ≤ g.aVj hc C (c.symm x) := by
    filter_upwards [aBd, mK,
      (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (mem_extChartAt_target p)]
      with x ttF hxnorm hx
    apply g.jnE hc (c.symm x) hr.le (hrs.le.trans hsC.le)
    let V : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) c (c.symm x)
    have yQ (v : E) : mfderiv (𝓡 n) (𝓡 n) c.symm x (V v) = v := by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hx
      simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      exact congrArg (fun B => B v) h
    have hmem (v : E) (hv : g.cV (c.symm x) v < r) : V v ∈ A := by
      refine ⟨L.symm (V v), ?_, L.apply_symm_apply _⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h := (hxnorm (V v)).1
      rw [yQ] at h
      have hlt := mul_lt_mul_of_pos_left hv (show 0 < (k : ℝ) from zero_lt_one.trans hk)
      have hkr : (k : ℝ) * r = s := div_mul_cancel₀ s hr.ne'
      exact (h.trans_lt (by simpa only [hkr] using hlt)).le
    intro v hv w hw heq
    have hco : V v = V w := ttF (hmem v hv) (hmem w hw) (by
      change g.a91 hc (c.symm x)
        (mfderiv (𝓡 n) (𝓡 n) c.symm x (V v)) =
        g.a91 hc (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x (V w))
      rwa [yQ, yQ])
    have h := congrArg (fun u => mfderiv (𝓡 n) (𝓡 n) c.symm x u) hco
    simpa only [yQ] using h
  filter_upwards [(continuousAt_extChartAt p).preimage_mem_nhds iJ,
    (isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds (mem_extChartAt_source p)]
    with q hq hqc
  change r ≤ g.aVj hc C (c.symm (c q)) at hq
  simpa only [c.left_inv hqc] using hq
theorem nQu
    (g : RiemannianMetric n M) (D : aO g) (hc : mC g)
    {K C : ℝ} (hK : 0 ≤ K) (kq : ∀ x : M, D.iQ x ≤ K)
    (hC : 0 < C) (hCK : C ≤ Poincare.ODE.Jacobi.a5b K) :
    LowerSemicontinuous (g.aVj hc C) := by
  intro p a ha
  obtain ⟨r, hr, hrρ⟩ := exists_between
    (max_lt ha (g.jnF hc hC p))
  have hrpos : 0 < r := (le_max_right a 0).trans_lt hr
  filter_upwards [g.ttC D hc hK kq hC hCK p hrpos hrρ]
    with q hq
  exact ((le_max_left a 0).trans_lt hr).trans_le hq
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oab
    (g : RiemannianMetric n M) {p x : M} {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → M} (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = x)
    (hmin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p x)
    {R : ℝ} (hR : (g.edist p x).toReal < R)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n))
    (e : Qa ℝ (Fin n) → M)
    (hL : ∀ v w, g.c7 (extChartAt (𝓡 n) (γ (1 / 4))).symm
      (extChartAt (𝓡 n) (γ (1 / 4)) (γ (1 / 4))) (L v) (L w) = inner ℝ v w)
    (he0 : e 0 = γ (1 / 4))
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) (γ (1 / 4)) (e v))
      L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R}) :
    ∃ v : Qa ℝ (Fin n),
      v ∈ Metric.ball 0 R ∧ ‖v‖ = (3 / 4) * (g.edist p x).toReal ∧ e v = x ∧
      (g.edist p (γ (1 / 4))).toReal + ‖v‖ = (g.edist p x).toReal ∧
      (∀ t ∈ Icc (-1 / 3 : ℝ) 1,
        (fun s : ℝ => e (s • v)) =ᶠ[𝓝 t] (fun s => γ ((3 / 4) * s + 1 / 4))) := by
  let q := γ (1 / 4)
  let η := fun t : ℝ => γ ((3 / 4) * t + 1 / 4)
  have hη : g.og η (Ioo (-ε) (1 + ε)) := by
    intro t ht
    exact hγ.bip (3 / 4) (1 / 4) t ⟨by dsimp; linarith [ht.1],
      by dsimp; linarith [ht.2]⟩
  have hη0 : η 0 = q := by dsimp [η, q]; congr 1; ring
  have hη1 : η 1 = x := by simpa only [η, mul_one, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring]
    using hγ1
  have hunit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      (3 / 4) * t + 1 / 4 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hqx : g.edist q x = ENNReal.ofReal (3 / 4) * g.edist p x := by
    have h := hmin (1 / 4) (by norm_num) 1 (by norm_num)
    norm_num only [hγ1, show (1 / 4 : ℝ) - 1 = -(3 / 4) by ring, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at h
    exact h
  have bRU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (η s) (η t) = ENNReal.ofReal |s - t| * g.edist q x := by
    intro s hs t ht
    dsimp only [η]
    rw [hmin _ (hunit hs) _ (hunit ht), hqx,
      show (3 / 4) * s + 1 / 4 - ((3 / 4) * t + 1 / 4) =
        (3 / 4) * (s - t) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    ring
  let w := deriv (fun t => extChartAt (𝓡 n) q (η t)) 0
  let v := L.symm w
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hw : Qj (fun t => extChartAt (𝓡 n) q (η t)) w 0 :=
    (hη.aQV h0 q
      (by simpa only [hη0] using mem_extChartAt_source q)).1
  have hLv : L v = w := L.apply_symm_apply w
  have hnorm : g.cV q w = ‖v‖ := by
    rw [← hLv]
    unfold cV
    rw [← g.bHH q (L v) (L v), hL,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM := hη.bxn hε hη0 hw bRU
  rw [hnorm, hqx] at oM
  have aB7 : ‖v‖ = (3 / 4) * (g.edist p x).toReal := by
    have h := congrArg ENNReal.toReal oM
    simpa only [ENNReal.toReal_ofReal (norm_nonneg v), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)] using h
  have hv : v ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, aB7]
    have hn := ENNReal.toReal_nonneg (a := g.edist p x)
    linarith
  have oL : g.og η (Icc (-1 / 3 : ℝ) 1) := by
    intro t ht
    exact hγ.bip (3 / 4) (1 / 4) t
      ⟨by dsimp; linarith [ht.1], by dsimp; linarith [ht.2]⟩
  have hrad : g.og (fun t : ℝ => e (t • v)) (Icc (-1 / 3 : ℝ) 1) := by
    intro t ht
    apply ow v hv t
    change t • v ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have ht' : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    exact (mul_le_mul_of_nonneg_right ht' (norm_nonneg v)).trans_lt
      (by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hv)
  have kUm : Qj (fun t : ℝ => extChartAt (𝓡 n) q (e (t • v))) w 0 := by
    have dyS : Qj (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hcomp := hed.comp_hasDerivAt_of_eq 0 dyS (by simp)
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, hLv] using hcomp
  have heq := hrad.b4f oL (convex_Icc _ _).isPreconnected
    (t₀ := 0) (by norm_num) q
    (by simpa only [zero_smul, he0] using mem_extChartAt_source q)
    (by simpa only [zero_smul, he0] using hη0.symm)
    (kUm.deriv.trans hw.deriv.symm)
  refine ⟨v, hv, aB7, ?_, ?_, heq⟩
  · simpa only [one_smul, hη1] using (heq 1 (by norm_num)).self_of_nhds
  · have hpq : g.edist p q = ENNReal.ofReal (1 / 4) * g.edist p x := by
      have h := hmin 0 (by norm_num) (1 / 4) (by norm_num)
      simpa only [hγ0, zero_sub, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using h
    rw [hpq, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 4), aB7]
    ring
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M]
theorem oaq (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {k : ℝ}
    (m5 : ∀ x (v : Qd (𝓡 n) x), k * g.inner x v v ≤ D.e4 x v v)
    (p x : M) : k * (g.edist p x).toReal ^ 2 ≤ 10 * (n : ℝ) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let L := (g.edist p x).toReal
  by_cases hL : 0 < L
  · obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
      g.bzJ hc p x
    have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2]
    have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
    obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
    have hv := (hγ.aQV h0 p (by
      simpa only [hγ0] using mem_extChartAt_source p)).1
    have hC0 : g.cV p (deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0) = C := by
      simpa only [bHH, cV] using
        (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
    have hCL : (C : ℝ) = L := by
      have h := hγ.bxn hε hγ0 hv hmin
      rw [hC0] at h
      simpa only [ENNReal.toReal_ofReal (show 0 ≤ (C : ℝ) from C.2)] using
        congrArg ENNReal.toReal h
    have oM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = L := by
      rw [← hCL]
      exact hC t (hI ht)
    apply cen.oao D hε hγ hL oM
    · rw [hγ0, hγ1]
      exact (ENNReal.ofReal_toReal (g.edist_ne_top p x)).symm
    · intro t ht
      have hsq := congrArg (fun r : ℝ => r ^ 2) (oM t ht)
      have hnonneg : 0 ≤ g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
        change 0 ≤ inner ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
        exact real_inner_self_nonneg
      rw [cV, Real.sq_sqrt hnonneg] at hsq
      rw [← hsq]
      exact m5 _ _
  · have hz : L = 0 := le_antisymm (le_of_not_gt hL) ENNReal.toReal_nonneg
    change k * L ^ 2 ≤ _
    simp only [hz, zero_pow (by norm_num : 2 ≠ 0), mul_zero]
    positivity
theorem jnu (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 < k)
    (m5 : ∀ x (v : Qd (𝓡 n) x), k * g.inner x v v ≤ D.e4 x v v)
    (p x : M) : g.edist p x ≤ ENNReal.ofReal (Real.sqrt (10 * (n : ℝ) / k)) := by
  have hsq : (g.edist p x).toReal ^ 2 ≤ 10 * (n : ℝ) / k := by
    apply (le_div_iff₀ hk).mpr
    simpa only [mul_comm] using g.oaq D hc m5 p x
  rw [← ENNReal.ofReal_toReal (g.edist_ne_top p x)]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.le_sqrt ENNReal.toReal_nonneg (by positivity)).mpr hsq
theorem jnv (g : RiemannianMetric n M) (D : aO g)
    (hc : mC g) {k : ℝ} (hk : 0 < k)
    (m5 : ∀ x (v : Qd (𝓡 n) x), k * g.inner x v v ≤ D.e4 x v v) :
    CompactSpace M := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨by simp⟩
  | inr h =>
    obtain ⟨p⟩ := h
    have heq : {x | g.edist p x ≤ ENNReal.ofReal (Real.sqrt (10 * (n : ℝ) / k))} =
        (univ : Set M) := by
      exact Set.eq_univ_of_forall fun x => g.jnu D hc hk m5 p x
    constructor
    rw [← heq]
    exact g.aEl hc p _
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qm M]
theorem tua (g : RiemannianMetric n M)
    {F : M → M} (hF : Qx F) :
    Qx (fun x => (g.edist x (F x)).toReal) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qw M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : ContinuousAt (fun y => g.edist y (F y)) x :=
    (continuous_id.edist hF).continuousAt
  exact ContinuousAt.comp (f := fun y => g.edist y (F y))
    (ENNReal.continuousAt_toReal (g.edist_ne_top x (F x))) hc
theorem tub [CompactSpace M] [Nonempty M]
    (g : RiemannianMetric n M) {F : M → M} (hF : Qx F)
    (hfree : ∀ x, F x ≠ x) :
    ∃ p : M, 0 < (g.edist p (F p)).toReal ∧
      ∀ x : M, (g.edist p (F p)).toReal ≤ (g.edist x (F x)).toReal := by
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (show (univ : Set M).Nonempty from ⟨Classical.choice inferInstance, mem_univ _⟩)
    (g.tua hF).continuousOn
  refine ⟨p, ?_, fun x => hmin (mem_univ x)⟩
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qw M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  exact ENNReal.toReal_pos (ne_of_gt (edist_pos.mpr (hfree p).symm))
    (g.edist_ne_top p (F p))
theorem tt7 [CompactSpace M] [Nonempty M]
    (g : RiemannianMetric n M) {F : M → M} (hF : Qx F)
    (hfree : ∀ x, F x ≠ x) :
    ∃ p : M, 0 < (g.edist p (F p)).toReal ∧
      (∀ x : M, (g.edist p (F p)).toReal ≤ (g.edist x (F x)).toReal) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
        g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = p ∧ γ 1 = F p ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p (F p) := by
  obtain ⟨p, hp, hmin⟩ := g.tub hF hfree
  have hc : mC g := by
    unfold mC
    infer_instance
  exact ⟨p, hp, hmin, g.bzJ hc p (F p)⟩
omit [Qm M] in
private theorem obh
    (g : RiemannianMetric n M) {γ : ℝ → M} {ε C : ℝ} (hε : 0 < ε)
    (hγ : g.og γ (Ioo (-ε) (1 + ε))) {p : M} (hγ0 : γ 0 = p)
    {v : Qa ℝ (Fin n)}
    (hv : Qj (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    (hC : 0 ≤ C)
    (hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * C)) :
    g.cV p v = C := by
  have h01 : g.edist p (γ 1) = ENNReal.ofReal C := by
    simpa only [hγ0, zero_sub, abs_neg, abs_one, one_mul] using
      hdist 0 (by simp) 1 (by simp)
  have oM := hγ.bxn hε hγ0 hv
    (q := γ 1) (fun s hs t ht => by
      rw [hdist s hs t ht, h01, ENNReal.ofReal_mul (abs_nonneg _)])
  rw [h01] at oM
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ g.cV p v from Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal hC] using congrArg ENNReal.toReal oM
theorem tuc
    (g : RiemannianMetric n M) {F : M → M}
    (hF : ∀ x y, g.edist (F x) (F y) = g.edist x y)
    {p : M} {γ : ℝ → M} (hγ0 : γ 0 = p) (hγ1 : γ 1 = F p)
    (hmin : ∀ x : M, (g.edist p (F p)).toReal ≤ (g.edist x (F x)).toReal)
    (acW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p (F p)) :
    g.edist (γ (1 / 2)) (F (γ (1 / 2))) = g.edist p (F p) := by
  have tud : (g.edist (γ (1 / 2)) (F p)).toReal =
      (g.edist p (F p)).toReal / 2 := by
    have hh := acW (1 / 2) (by norm_num) 1 (by simp)
    rw [hγ1] at hh
    rw [hh, ENNReal.toReal_mul]
    norm_num
    ring
  have tue : (g.edist (F p) (F (γ (1 / 2)))).toReal =
      (g.edist p (F p)).toReal / 2 := by
    rw [hF]
    have hh := acW 0 (by simp) (1 / 2) (by norm_num)
    rw [hγ0] at hh
    rw [hh, ENNReal.toReal_mul]
    norm_num
    ring
  have hreal : (g.edist (γ (1 / 2)) (F (γ (1 / 2)))).toReal =
      (g.edist p (F p)).toReal := by
    apply le_antisymm
    · have hh := g.toReal_edist_triangle (γ (1 / 2)) (F p) (F (γ (1 / 2)))
      rw [tud, tue] at hh
      linarith
    · exact hmin _
  rw [← ENNReal.ofReal_toReal (g.edist_ne_top (γ (1 / 2)) (F (γ (1 / 2)))),
    ← ENNReal.ofReal_toReal (g.edist_ne_top p (F p)), hreal]
theorem tuf
    (g : RiemannianMetric n M) (F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    (hinner : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {p : M} {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = F p)
    (hpos : 0 < (g.edist p (F p)).toReal)
    (hmin : ∀ x : M, (g.edist p (F p)).toReal ≤ (g.edist x (F x)).toReal)
    (acW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p (F p)) :
    deriv (fun t => extChartAt (𝓡 n) (F p) (F (γ t))) 0 =
      deriv (fun t => extChartAt (𝓡 n) (F p) (γ t)) 1 := by
  let L := (g.edist p (F p)).toReal
  have hL : 0 < L := hpos
  have hdist : g.edist p (F p) = ENNReal.ofReal L :=
    (ENNReal.ofReal_toReal (g.edist_ne_top _ _)).symm
  have hFi (x y : M) : g.edist (F x) (F y) = g.edist x y :=
    (g.cN0 g F hinner x y).symm
  have hFγ : g.og (F ∘ γ) (Ioo (-ε) (1 + ε)) :=
    hγ.gly isOpen_univ F.contMDiff.contMDiffOn
      (fun x _ v w => hinner x v w) (fun _ _ => mem_univ _)
  let α := fun t : ℝ => γ ((-1 / 2) * t + 1)
  let β := fun t : ℝ => F (γ ((1 / 2) * t))
  have hα : g.og α (Ioo (-ε) (1 + ε)) := by
    intro t ht
    apply hγ.bip (-1 / 2) 1
    constructor <;> linarith [ht.1, ht.2]
  have hβ : g.og β (Ioo (-ε) (1 + ε)) := by
    intro t ht
    apply hFγ.comp_mul (1 / 2)
    constructor <;> linarith [ht.1, ht.2]
  have hα0 : α 0 = F p := by simp [α, hγ1]
  have hβ0 : β 0 = F p := by simp [β, hγ0]
  have wL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (-1 / 2) * t + 1 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hfwd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 2) * t ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have hK9 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (α s) (α t) = ENNReal.ofReal (|s - t| * (L / 2)) := by
    intro s hs t ht
    rw [acW _ (wL s hs) _ (wL t ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [show (-1 / 2) * s + 1 - ((-1 / 2) * t + 1) =
      (-1 / 2) * (s - t) by ring, abs_mul]
    norm_num
    ring
  have hLX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (β s) (β t) = ENNReal.ofReal (|s - t| * (L / 2)) := by
    intro s hs t ht
    change g.edist (F (γ ((1 / 2) * s))) (F (γ ((1 / 2) * t))) = _
    rw [hFi, acW _ (hfwd s hs) _ (hfwd t ht), hdist,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    rw [← mul_sub, abs_mul]
    norm_num
    ring
  let u := deriv (fun t => extChartAt (𝓡 n) (F p) (γ t)) 1
  let v := deriv (fun t => extChartAt (𝓡 n) (F p) (F (γ t))) 0
  have hu := (hγ.aQV (show (1 : ℝ) ∈ Ioo (-ε) (1 + ε) by
    constructor <;> linarith) (F p) (by simp [hγ1])).1
  have hv := (hFγ.aQV (show (0 : ℝ) ∈ Ioo (-ε) (1 + ε) by
    constructor <;> linarith) (F p) (by
      simp [hγ0])).1
  have hαv : Qj (fun t => extChartAt (𝓡 n) (F p) (α t))
      ((-1 / 2 : ℝ) • u) 0 := by
    have hu' : Qj (fun t => extChartAt (𝓡 n) (F p) (γ t)) u
        ((-1 / 2) * 0 + 1) := by simpa only [mul_zero, zero_add] using hu
    simpa! only [α, Function.comp_def, mul_one, id_eq] using
      hu'.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul (-1 / 2)).add_const 1)
  have hβv : Qj (fun t => extChartAt (𝓡 n) (F p) (β t))
      ((1 / 2 : ℝ) • v) 0 := by
    have hv' : Qj (fun t => extChartAt (𝓡 n) (F p) (F (γ t))) v
        ((1 / 2) * 0) := by simpa only [mul_zero, v, Function.comp_def] using hv
    simpa! only [β, Function.comp_def, mul_one, id_eq] using
      hv'.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 2))
  have bBT := obh g hε hα hα0 hαv
    (by positivity : 0 ≤ L / 2) hK9
  have bHU := obh g hε hβ hβ0 hβv
    (by positivity : 0 ≤ L / 2) hLX
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have aij := g.fb2 (F p)
    (fun t ht => hα t (hI ht)) (fun t ht => hβ t (hI ht)) hα0 hβ0 hαv hβv
    (by rw [bBT]; positivity) (by rw [bHU]; positivity)
    (fun s hs t ht => (hK9 s hs t ht).trans_le (by rw [bBT]))
    (fun s hs t ht => (hLX s hs t ht).trans_le (by rw [bHU])) (by
      rw [show α 1 = γ (1 / 2) by dsimp [α]; congr 1; norm_num,
        show β 1 = F (γ (1 / 2)) by simp only [β, mul_one],
        g.tuc hFi hγ0 hγ1 hmin acW,
        bBT, bHU, hdist]
      congr 1
      ring)
  rw [bBT, bHU, smul_smul, smul_smul, ← neg_smul] at aij
  have hscalar : -((L / 2)⁻¹ * (-1 / 2)) = (L / 2)⁻¹ * (1 / 2) := by ring
  rw [hscalar] at aij
  exact (smul_right_injective _ (mul_ne_zero (inv_ne_zero (ne_of_gt (by positivity :
    0 < L / 2))) (by norm_num : (1 / 2 : ℝ) ≠ 0))) aij
omit [T3Space M] [Qm M] in
private theorem gqs {γ : ℝ → M} {t : ℝ} {p : M}
    (hγ : Qs 𝓘(ℝ, ℝ) (𝓡 n) γ t) (hp : γ t = p) :
    deriv (fun s => extChartAt (𝓡 n) p (γ s)) t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1 := by
  have hc : Qs (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) := by
    rw [hp]
    exact mdifferentiableAt_extChartAt (mem_chart_source _ p)
  have hchain := mfderiv_comp t hc hγ
  rw [mfderiv_eq_fderiv] at hchain
  have hv := congrArg (fun L => L (1 : ℝ)) hchain
  change (fderiv ℝ (fun s => extChartAt (𝓡 n) p (γ s)) t) 1 =
    mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) at hv
  rw [fderiv_eq_smul_deriv, one_smul] at hv
  have hid : ∀ v : Qd (𝓡 n) (γ t),
      mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) (γ t) v = v := by
    rw [hp]
    intro v
    rw [mfderiv_extChartAt_self]
    rfl
  rw [hid] at hv
  exact hv
theorem ttW
    (g : RiemannianMetric n M) (F : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M)
    (hinner : ∀ (x : M) (v w : Qd (𝓡 n) x),
      g.inner x v w = g.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    {p : M} {γ : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hγ : g.og γ (Ioo (-ε) (1 + ε)))
    (hγ0 : γ 0 = p) (hγ1 : γ 1 = F p)
    (hpos : 0 < (g.edist p (F p)).toReal)
    (hmin : ∀ x : M, (g.edist p (F p)).toReal ≤ (g.edist x (F x)).toReal)
    (acW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| * g.edist p (F p)) :
    mfderiv (𝓡 n) (𝓡 n) F p (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have h1 : (1 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have hd0 := (hγ.contMDiffAt h0).mdifferentiableAt (by simp)
  have hd1 := (hγ.contMDiffAt h1).mdifferentiableAt (by simp)
  have hdF := F.mdifferentiable (by simp) (γ 0)
  have hpush := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp 0 hdF hd0)
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ γ) 0 1 =
    mfderiv (𝓡 n) (𝓡 n) F (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 0 1) at hpush
  rw [hγ0] at hpush
  calc
    _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (F ∘ γ) 0 1 := hpush.symm
    _ = deriv (fun t => extChartAt (𝓡 n) (F p) (F (γ t))) 0 :=
      (gqs (hdF.comp 0 hd0) (by simp [hγ0])).symm
    _ = deriv (fun t => extChartAt (𝓡 n) (F p) (γ t)) 1 :=
      g.tuf F hinner hε hγ
        hγ0 hγ1 hpos hmin acW
    _ = mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ 1 1 := gqs hd1 hγ1
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.abq
private theorem txU
    {E : Type*} [Qp E] [Qy ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {v : E}
    (hB : DifferentiableAt ℝ B v) (hi : (B v).IsInvertible)
    (hsymm : ∀ᶠ x in 𝓝 v, ∀ a b, B x a b = B x b a) (w : E) :
    Qj (fun r : ℝ => B (r • v) (r • w) (r • w))
      (2 * B v (w + ajp B v v w) w) 1 := by
  let : Qp (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let : Qy ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  have w8 (u : E) : Qj (fun r : ℝ => r • u) u 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const u
  have hcoeff : Qj (fun r : ℝ => B (r • v)) (fderiv ℝ B v v) 1 :=
    hB.hasFDerivAt.comp_hasDerivAt_of_eq 1 (w8 v) (one_smul ℝ v).symm
  have hd := (hcoeff.clm_apply (w8 w)).clm_apply (w8 w)
  apply hd.congr_deriv
  simp only [one_smul, add_apply]
  rw [djO hB hi hsymm w w v]
  rw [hsymm.self_of_nhds w (ajp B v v w)]
  simp only [map_add, add_apply]
  ring
end PoincareMT.abq
namespace PoincareMT.RiemannianMetric.g7r
open ah8 aOe abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jfA
    (g : RiemannianMetric n M)
    {e : EuclideanSpace ℝ (Fin n) → M} {R : ℝ}
    (he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (w : EuclideanSpace ℝ (Fin n)) :
    let q : ℝ → M := fun r => e (r • v)
    let J : (r : ℝ) → TangentSpace (𝓡 n) (q r) := fun r =>
      mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
    g.inner (q 1) (afs g q J 1 1) (J 1) =
      g.c7 e v
        (w + ajp (g.c7 e) v v w) w := by
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → TangentSpace (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have hev := he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)
  have hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 n) ∞ q 1 := by
    have d3q : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e ((1 : ℝ) • v) := by
      simpa only [one_smul] using hev
    exact d3q.comp 1 (contMDiffAt_iff_contDiffAt.mpr (by fun_prop))
  have hJ : ContDiffAt ℝ ∞ (af5 q (q 1) J) 1 :=
    fC9 he v w (by simpa only [one_smul] using hv)
  have d7 := glU g hq hJ hJ
  have jU := txU
    ((g.aii hev).differentiableAt (by simp))
    (g.aVi hi.1)
    (Eventually.of_forall fun _ a b => g.symm _ _ _) w
  have heq : (fun r => g.inner (q r) (J r) (J r)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => g.c7 e (r • v) (r • w) (r • w)) := by
    have iJ : ∀ᶠ r in 𝓝 (1 : ℝ), r • v ∈ Metric.ball 0 R :=
      (show ContinuousAt (fun r : ℝ => r • v) 1 by fun_prop).preimage_mem_nhds
        (by simpa only [one_smul] using Metric.isOpen_ball.mem_nhds hv)
    filter_upwards [iJ] with r hr
    have aaL := em4 v w r
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hr)).mdifferentiableAt (by simp))
    change g.inner (e (r • v)) (J r) (J r) = _
    rw [show J r = mfderiv (𝓡 n) (𝓡 n) e (r • v) (r • w) from aaL]
    rfl
  have hderiv := d7.unique (jU.congr_of_eventuallyEq heq)
  rw [g.symm (q 1) (J 1) (afs g q J 1 1)] at hderiv
  change g.inner (q 1) (afs g q J 1 1) (J 1) = _
  linarith
set_option maxHeartbeats 1200000 in
theorem txV [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e v))
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : Qa ℝ (Fin n)) :
    g.c7 e v
        (w + ajp (g.c7 e) v v w) w ≤
      g.c7 e v w w := by
  obtain ⟨S, a, _, h0, ha, _, hdom⟩ := glr hv w
  let q : ℝ → M := fun r => e (r • v)
  let J : (r : ℝ) → Qd (𝓡 n) (q r) := fun r =>
    mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (r • (v + s • w))) 0 1
  have htime (r : ℝ) (hr : r ∈ Ioo (-a) a) : r • v ∈ Metric.ball 0 R := by
    simpa only [zero_smul, add_zero] using hdom 0 h0 r hr
  have bzO : g.og q (Ioo (-a) a) :=
    fun r hr => ads v hv r (htime r hr)
  have hJ : ∀ r ∈ Ioo (-a) a, Qh ℝ ∞ (af5 q (q r) J) r :=
    fun r hr => fC9 he v w (htime r hr)
  have hzero : (0 : ℝ) ∈ Ioo (-a) a := by constructor <;> linarith
  have bHF :
      g.cV (q 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖ := by
    have abx := eHD v
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (htime 0 hzero))).mdifferentiableAt
        (by simp))
    change g.cV (e ((0 : ℝ) • v))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q 0 1) = ‖v‖
    rw [abx]
    change Real.sqrt (g.c7 e ((0 : ℝ) • v) v v) = ‖v‖
    rw [zero_smul, hnorm, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]
  have oM : ∀ r ∈ Icc (0 : ℝ) 1,
      g.cV (q r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) = ‖v‖ := by
    intro r hr
    have ht : r ∈ Ioo (-a) a := by constructor <;> linarith [hr.1, hr.2]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-a) a).isPreconnected
      (fun s hs => (bzO.b8X hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (bzO.b8X hs).deriv) ht hzero
    exact hconst.trans bHF
  have hjac : ∀ r ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 r =
        -D.curvature (q r) (J r) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q r 1) := by
    intro r hr
    exact eq_neg_of_add_eq_zero_left (g.g7q D he ads hv w hr)
  have hsub : Icc (-a / 2) ((a + 1) / 2) ⊆ Ioo (-a) a := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hbound := Conjugate.txN D
    (by linarith : -a / 2 < 0) (by linarith : 1 < (a + 1) / 2)
    isOpen_Ioo bzO hsub hJ hjac
    (dMn e v w) (norm_pos_iff.mpr hv0) oM
    (by simpa only [q, zero_smul, one_smul] using hmin) hsec
  change g.inner (q 1) (afs g q J 1 1) (J 1) ≤
    g.inner (q 1) (J 1) (J 1) at hbound
  rw [jfA g he hv hi w] at hbound
  have aaL := d2X v w
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))
  change J 1 = mfderiv (𝓡 n) (𝓡 n) e v w at aaL
  rw [aaL] at hbound
  have hpair := congrArg (fun z : Qa ℝ (Fin n) => g.inner (e z)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w)
    (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) e v w))
      (one_smul ℝ v)
  exact hbound.trans_eq hpair
theorem txW [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    (hsec : D.ahW)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    {u : ℝ → Qa ℝ (Fin n)} {t : ℝ}
    (hut : u t ∈ Metric.ball 0 R) (g7s : u t ≠ 0)
    (hi : Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e (u t)))
    (hmin : g.edist (e 0) (e (u t)) = ENNReal.ofReal ‖u t‖)
    (hu : Qh ℝ 2 u t)
    (ow : deriv (deriv u) t =
      -ajp (g.c7 e) (u t) (deriv u t) (deriv u t)) :
    (deriv^[2] (fun s => ‖u s‖ ^ 2)) t ≤
      2 * g.c7 e (u t) (deriv u t) (deriv u t) := by
  rw [g.nPp D he hnorm ads hut hi hu ow]
  exact mul_le_mul_of_nonneg_left
    (txV g D hsec he hnorm ads hut g7s hi
      hmin (deriv u t)) (by norm_num)
end PoincareMT.RiemannianMetric.g7r
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.Conjugate
open aOe ah8
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kUh
    (g : RiemannianMetric n M) (D : aO g) {γ : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qd (𝓡 n) (γ t)} {a b c C : ℝ}
    (ha : a < 0) (hb : 1 < b) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hI : IsOpen I) (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (ow : g.og γ I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 γ (γ t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1))
    (hJ0 : J 0 = 0) (hMh : afs g γ J 1 0 ≠ 0)
    (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = C)
    (hmin : g.edist (γ 0) (γ 1) = ENNReal.ofReal C) : J c ≠ 0 := by
  intro hJc
  obtain ⟨V₀, V₁, hV₀, hV₁, hleft, hright, hmatch, hneg⟩ :=
    cen.twd D ha hb hc hI hγ hsub hJ hjac hJ0 hJc hMh
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hn := Realization.fDa g D hc.1 hc.2 isOpen_Ioo h01
    (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht))) hV₀ hV₁ hmatch hleft hright
    hC oM (by simpa using hmin)
  exact (not_lt_of_ge hn) hneg
end PoincareMT.Conjugate
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Manifold ContDiff Topology
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M]
  [Qk M] [Qr M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tvI
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {e : Qa ℝ (Fin n) → M} {R r : ℝ}
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (aag : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hr : 0 < r) (hrR : r ≤ R) :
    g.e6 (g.ball p r) =
      g.e6 (e '' ((aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R) ∩
          Metric.ball 0 r)) := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have himage := jny g p hcover hr hrR
  change e '' (S ∩ Metric.ball 0 r) = g.ball p r at himage
  change g.e6 (g.ball p r) =
    g.e6 (e '' ((S \ T) ∩ Metric.ball 0 r))
  rw [← himage]
  apply le_antisymm
  · calc
      g.e6 (e '' (S ∩ Metric.ball 0 r)) ≤
          g.e6 ((e '' ((S \ T) ∩ Metric.ball 0 r)) ∪ e '' T) := by
        apply measure_mono
        rintro x ⟨v, ⟨hvS, hvr⟩, rfl⟩
        by_cases hvT : v ∈ T
        · exact Or.inr ⟨v, hvT, rfl⟩
        · exact Or.inl ⟨v, ⟨⟨hvS, hvT⟩, hvr⟩, rfl⟩
      _ ≤ g.e6 (e '' ((S \ T) ∩ Metric.ball 0 r)) +
          g.e6 (e '' T) := measure_union_le _ _
      _ = g.e6 (e '' ((S \ T) ∩ Metric.ball 0 r)) := by
        rw [show g.e6 (e '' T) = 0 from aag, add_zero]
  · apply measure_mono
    exact Set.image_mono fun _ hv => ⟨hv.1.1, hv.2⟩
end Poincare.aCt
end
end
section
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem txB
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b t : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (ht : t ∈ Ioo 0 b)
    (hi : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ))) :
    deriv (deriv (fun s : ℝ =>
      s * g.zR e (s • θ) ^ (1 / (m : ℝ)))) t ≤
      (-D.e4 (e (t • θ)) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ) θ)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ) θ) / (m : ℝ)) *
        (t * g.zR e (t • θ) ^ (1 / (m : ℝ))) := by
  obtain ⟨basis, tvh⟩ := jnQ θ hθ
  subst θ
  obtain ⟨P, hP0, hPi, hpair, hrad, hJ0, hJ, hV⟩ :=
    g.kUV D hU h0 he ow d7 (basis 0) hb hsub
  let J : ℝ → Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1)) :=
    fun s => (P s).inverse.comp (s • mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • basis 0))
  let K : ℝ → Qa ℝ (Fin (m + 1)) →L[ℝ] Qa ℝ (Fin (m + 1)) :=
    fun s => (P s).inverse.comp
      ((g.ckV (e (s • basis 0)) (P s (basis 0))).comp (P s))
  have hK (s : ℝ) (hs : s ∈ Icc 0 b) : LinearMap.IsSymmetric (K s).toLinearMap := by
    intro u v
    change inner ℝ ((P s).inverse (g.ckV (e (s • basis 0))
      (P s (basis 0)) (P s u))) v =
        inner ℝ u ((P s).inverse (g.ckV (e (s • basis 0))
          (P s (basis 0)) (P s v)))
    rw [← hpair s hs, ← hpair s hs, (hPi s hs).self_apply_inverse,
      (hPi s hs).self_apply_inverse, g.eKL D,
      g.eKL D]
    exact D.kUW _ _ _ _
  have hKr (s : ℝ) (_hs : s ∈ Icc 0 b) : K s (basis 0) = 0 := by
    change (P s).inverse (g.ckV (e (s • basis 0))
      (P s (basis 0)) (P s (basis 0))) = 0
    rw [g.obG D, map_zero]
  have hdet (s : ℝ) (hs : s ∈ Icc 0 b) (hs0 : 0 < s) :
      |((LinearMap.toMatrix basis.toBasis basis.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det| = s ^ m * g.zR e (s • basis 0) :=
    g.kUX e basis hs0
      (P s) (hPi s hs) (hpair s hs) (hrad s hs).symm
  have ht' : t ∈ Icc 0 b := ⟨ht.1.le, ht.2.le⟩
  have hρ := (g.aFq
    (he.contMDiffAt (hU.mem_nhds (hsub t ht'))) hi).2
  have hne : ((LinearMap.toMatrix basis.toBasis basis.toBasis (J t).toLinearMap).submatrix
      Fin.succ Fin.succ).det ≠ 0 := by
    apply abs_pos.mp
    rw [hdet t ht' ht.1]
    exact mul_pos (pow_pos ht.1 _) hρ
  let κ := -D.e4 (e (t • basis 0)) (P t (basis 0)) (P t (basis 0)) / (m : ℝ)
  have htrace : -(m : ℝ) * κ ≤
      ((LinearMap.toMatrix basis.toBasis basis.toBasis (K t).toLinearMap).submatrix
        Fin.succ Fin.succ).trace := by
    have htr : ((LinearMap.toMatrix basis.toBasis basis.toBasis
        (K t).toLinearMap).submatrix Fin.succ Fin.succ).trace =
        D.e4 (e (t • basis 0)) (P t (basis 0)) (P t (basis 0)) :=
      g.obH
        D (e (t • basis 0)) basis (P t) (hPi t ht') (hpair t ht')
    rw [htr]
    dsimp [κ]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    exact le_rfl
  have hcomp := obE basis
    (J := J) (V := deriv J) (K := K) hm
    (fun s hs => ((hJ s hs).differentiableAt (by simp)).hasDerivAt)
    hV hK hKr hJ0 ht hne htrace
  have heq : (fun s =>
      |((LinearMap.toMatrix basis.toBasis basis.toBasis (J s).toLinearMap).submatrix
        Fin.succ Fin.succ).det| ^ (1 / (m : ℝ))) =ᶠ[𝓝 t]
      (fun s => s * g.zR e (s • basis 0) ^ (1 / (m : ℝ))) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hρ0 : 0 ≤ g.zR e (s • basis 0) := Real.sqrt_nonneg _
    rw [hdet s ⟨hs.1.le, hs.2.le⟩ hs.1,
      Real.mul_rpow (pow_nonneg hs.1.le _) hρ0, one_div,
      Real.pow_rpow_inv_natCast hs.1.le hm.ne']
  rw [heq.deriv.deriv_eq] at hcomp
  have hval := heq.self_of_nhds
  dsimp only at hval
  rw [hval] at hcomp
  simpa only [κ, hrad t ht'] using hcomp
theorem txC
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b t : ℝ} (hb : 0 < b) (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (ht : t ∈ Ioo 0 b)
    (hi : Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ)))
    (hρ : ∀ s ∈ Ioo 0 b, g.zR e (s • θ) = 1) :
    D.e4 (e (t • θ)) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ) θ)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (t • θ) θ) ≤ 0 := by
  have hcomp := g.txB D hm hU h0 he ow d7
    θ hθ hb hsub ht hi
  have heq : (fun s : ℝ =>
      s * g.zR e (s • θ) ^ (1 / (m : ℝ))) =ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [hρ s hs, Real.one_rpow, mul_one, id_eq]
  rw [heq.deriv.deriv_eq] at hcomp
  change deriv (deriv (fun s : ℝ => s)) t ≤ _ at hcomp
  simp only [deriv_id'', deriv_const, hρ t ht, Real.one_rpow, mul_one] at hcomp
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoef := (mul_nonneg_iff_of_pos_right ht.1).mp hcomp
  exact neg_nonneg.mp (by simpa only [zero_mul] using (le_div_iff₀ hmR).mp hcoef)
private theorem txD
    {n : ℕ} {N : Type*} [Qb N]
    [Qc (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    {g : RiemannianMetric n N} (D : aO g)
    {q : ℝ → N} {V : (s : ℝ) → Qd (𝓡 n) (q s)} {t : ℝ}
    (hq : Ql 𝓘(ℝ, ℝ) (𝓡 n) ∞ q t)
    (hV : Qh ℝ ∞ (aOe.af5 q (q t) V) t) :
    ContinuousAt (fun s => D.e4 (q s) (V s) (V s)) t := by
  let c := extChartAt (𝓡 n) (q t)
  let S := fun s => aO.c75
    D.c7i (q t) (c.symm (c (q s)))
  have jU := aOe.crr hq (mem_extChartAt_source _)
  have hS : Qh ℝ ∞ S t := by
    have hSt := aO.dx8
      D.c7i (q t) (c.map_source (mem_extChartAt_source _))
    have hSc := hSt.comp t jU
    exact hSc
  have hVs : Qh ℝ ∞ (fun s => fun _ : Fin 2 =>
      aOe.af5 q (q t) V s) t := contDiffAt_pi.mpr (fun _ => hV)
  have heval := (aei.eJm
    (E := Qa ℝ (Fin n)) (k := 2)).analyticOnNhd_uncurry_of_multilinear
    (s := Set.univ) |>.contDiff (n := ∞)
  have hc := (heval.contDiffAt.comp t (hS.prodMk hVs)).continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [hq.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡 n) (q t)).mem_nhds
      (mem_extChartAt_source (I := 𝓡 n) _))] with s hs
  have hrec : aO.aOj (q t)
      (aOe.af5 q (q t) V s) (q s) = V s := by
    unfold aO.aOj aOe.af5
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [Set.mem_preimage, extChartAt_source] using hs)]
    exact Bundle.Trivialization.symmL_continuousLinearMapAt _
      (by simpa only [Set.mem_preimage, TangentBundle.trivializationAt_baseSet,
        extChartAt_source] using hs) _
  simp only [Function.comp_apply, aei.fE9, S,
    c.left_inv hs, aO.cYG,
    aO.bSb, aO.v9, hrec]
theorem txE
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (hi : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin (m + 1))),
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v))
    (hρ : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin (m + 1))),
      g.zR e v = 1)
    (m5 : ∀ v : Qd (𝓡 (m + 1)) (e 0), 0 ≤ D.e4 (e 0) v v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1) :
    D.e4 (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 θ)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 θ) = 0 := by
  have iJ : ∀ᶠ v in 𝓝 (0 : Qa ℝ (Fin (m + 1))),
      v ∈ U ∧ Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e v) ∧
        g.zR e v = 1 := by
    filter_upwards [hU.mem_nhds h0, hi, hρ] with v hv hvi hvρ
    exact ⟨hv, hvi, hvρ⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp iJ
  have hb : 0 < r / 2 := half_pos hr
  have hrad (s : ℝ) (hs : s ∈ Icc 0 (r / 2)) : s • θ ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, hθ, mul_one]
    linarith [hs.2]
  have hsub (s : ℝ) (hs : s ∈ Icc 0 (r / 2)) : s • θ ∈ U := (hball (hrad s hs)).1
  let q : ℝ → M := fun s => e (s • θ)
  let I : Set ℝ := {s | s • θ ∈ U}
  have hI : IsOpen I := hU.preimage (by fun_prop)
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 (m + 1)) ∞ q I := by
    intro t ht
    exact ((he.contMDiffAt (hU.mem_nhds ht)).comp t
      (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 (m + 1)) ∞ (fun s : ℝ => s • θ) t from
        contMDiffAt_iff_contDiffAt.mpr (by fun_prop))).contMDiffWithinAt
  have hI0 : (0 : ℝ) ∈ I := by simpa [I] using h0
  have hcont := txD D (hq.contMDiffAt (hI.mem_nhds hI0))
    (g7x hI hq hI0 (mem_extChartAt_source _))
  have heq : (fun s => D.e4 (q s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) q s 1)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) q s 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => D.e4 (e (s • θ))
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ) θ)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ) θ)) := by
    filter_upwards [hI.mem_nhds hI0] with s hs
    rw [show mfderiv 𝓘(ℝ, ℝ) (𝓡 (m + 1)) q s 1 =
      mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ) θ from
      eHD θ ((he.contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt
        (by simp))]
  have hc := hcont.congr_of_eventuallyEq heq.symm
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), D.e4 (e (s • θ))
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ) θ)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ) θ) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hb] with s hs
    exact g.txC D hm hU h0 he ow
      d7 θ hθ hb hsub hs (hball (hrad s ⟨hs.1.le, hs.2.le⟩)).2.1
      (fun u hu => (hball (hrad u ⟨hu.1.le, hu.2.le⟩)).2.2)
  apply le_antisymm _ (m5 _)
  have hlim := le_of_tendsto hc.continuousWithinAt hle
  change D.e4 (e ((0 : ℝ) • θ)) _ _ ≤ 0 at hlim
  erw [zero_smul] at hlim
  exact hlim
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {m : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin (m + 1))) M] [Qe (𝓡 (m + 1)) ∞ M]
theorem kUc
    (g : RiemannianMetric (m + 1) M) (D : aO g) (hm : 0 < m)
    {e : Qa ℝ (Fin (m + 1)) → M}
    {U : Set (Qa ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (h0 : (0 : Qa ℝ (Fin (m + 1))) ∈ U)
    (he : Qf (𝓡 (m + 1)) (𝓡 (m + 1)) ∞ e U)
    (ow : ∀ v ∈ U, g.og (fun s : ℝ => e (s • v)) {s | s • v ∈ U})
    (d7 : ∀ u v : Qa ℝ (Fin (m + 1)),
      g.inner (e 0) (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 u)
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e 0 v) = inner ℝ u v)
    (θ : Qa ℝ (Fin (m + 1))) (hθ : ‖θ‖ = 1)
    {b κ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (hsub : ∀ s ∈ Icc 0 b, s • θ ∈ U)
    (hi : ∀ s ∈ Icc 0 b,
      Function.Injective (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) e (s • θ)))
    (m5 : ∀ s ∈ Ioo 0 b, ∀ v : Qd (𝓡 (m + 1)) (e (s • θ)),
      -(m : ℝ) * κ * g.inner (e (s • θ)) v v ≤ D.e4 (e (s • θ)) v v)
    {t s : ℝ} (ht : t ∈ Ioo 0 b) (hs : s ∈ Ioo 0 b) (hts : t ≤ s) :
    (s ^ m * g.zR e (s • θ)) * aI6 κ t ^ m ≤
      (t ^ m * g.zR e (t • θ)) * aI6 κ s ^ m := by
  let y : ℝ → ℝ := fun r => r * g.zR e (r • θ) ^ (1 / (m : ℝ))
  have hy (r : ℝ) (hr : r ∈ Icc 0 b) : Qh ℝ ∞ y r :=
    g.obA θ m
      (he.contMDiffAt (hU.mem_nhds (hsub r hr))) (hi r hr)
  have hyd (r : ℝ) (hr : r ∈ Icc 0 b) : Qh ℝ ∞ (deriv y) r :=
    (hy r hr).derivWithin (by simp)
  have ha := tuV hκ hb
    (y := y) (y' := deriv y) (y'' := deriv (deriv y))
    (fun r hr => ((hy r hr).differentiableAt (by simp)).hasDerivAt)
    (fun r hr => (hyd r hr).continuousAt.continuousWithinAt)
    (fun r hr => ((hyd r ⟨hr.1.le, hr.2.le⟩).differentiableAt (by simp)).hasDerivAt)
    (by simp [y])
    (fun r hr => g.tu5 D hm hU h0 he ow d7
      θ hθ hb hsub hr (hi r ⟨hr.1.le, hr.2.le⟩) (m5 r hr))
  have mD := (div_le_div_iff₀ (d4P hκ hs.1) (d4P hκ ht.1)).mp
    (ha ht hs hts)
  have hynonneg : 0 ≤ y s := mul_nonneg hs.1.le (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hpow := pow_le_pow_left₀ (mul_nonneg hynonneg (d2E hκ ht.1.le)) mD m
  simpa only [mul_pow, y, g.tu6 e θ hm] using hpow
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace PoincareMT.abq
theorem sYu
    {E : Type*} [Qp E] [InnerProductSpace ℝ E]
    {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : DifferentiableAt ℝ B 0)
    (afr : ∀ᶠ x in 𝓝 0, ∀ w, B x x w = inner ℝ x w) :
    B 0 = innerSL ℝ := by
  ext v w
  change B 0 v w = inner ℝ v w
  have hd := ((hB.hasFDerivAt.clm_apply (hasFDerivAt_id 0)).clm_apply
    (hasFDerivAt_const w 0)).fderiv
  have heq : (fun x => B x x w) =ᶠ[𝓝 0] (innerSL ℝ).flip w :=
    afr.mono fun x hx => hx w
  simp only [id_eq] at hd
  rw [heq.fderiv_eq, ContinuousLinearMap.fderiv] at hd
  have hh := congrArg (fun L => L v) hd
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_zero, zero_add,
    innerSL_apply_apply, map_zero, zero_apply, add_zero] using hh.symm
theorem sYv
    {n : ℕ} {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (hzero : (0 : Qa ℝ (Fin n)) ∈ U)
    (B : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hB : Qo ℝ ∞ B U)
    (hsymm : ∀ x ∈ U, ∀ v w, B x v w = B x w v)
    (hpos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < B x v v)
    (afr : ∀ x ∈ U, ∀ w, B x x w = inner ℝ x w) :
    aaZ B 0 = 0 := by
  let E := Qa ℝ (Fin n)
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  obtain ⟨g, _D, heq, hG⟩ := fa2
    (by linarith : 0 < R / 4) (by linarith : R / 4 < R / 2)
    (by linarith : R / 2 < R) B (hB.mono hRU)
    (fun x hx => hsymm x (hRU hx)) (fun x hx => hpos x (hRU hx))
    (fun x hx => afr x (hRU hx))
  have acP : g.jd =ᶠ[𝓝 (0 : E)] B := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (by linarith : 0 < R / 4)] with x hx
    exact heq x (Metric.ball_subset_closedBall hx)
  have hΓ : aaZ B 0 = aaZ g.jd 0 := by
    unfold aaZ
    rw [acP.self_of_nhds, acP.fderiv_eq]
  rw [hΓ]
  have hgs : Qt ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have hdiag (v : E) : aaZ g.jd 0 v v = 0 := by
    simpa only [zero_smul] using fE8
      hgs g.akx g.symm hG v 0
  have hsym (v w : E) : aaZ g.jd 0 v w =
      aaZ g.jd 0 w v :=
    cqW (hgs.differentiable (by simp) 0)
      (Eventually.of_forall g.symm) v w
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have aA8 := hdiag (v + w)
  simp only [map_add, add_apply, hdiag v, hdiag w, zero_add, add_zero,
    ← hsym v w] at aA8
  have ckE : (2 : ℝ) • aaZ g.jd 0 v w = 0 := by
    simpa only [two_smul] using aA8
  simpa only [smul_eq_zero, OfNat.ofNat_ne_zero, false_or, zero_apply] using ckE
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxHeartbeats 800000
open Set Metric
open scoped ContDiff Topology BigOperators
namespace PoincareMT.abq
variable {E : Type} [Qp E] [Qy ℝ E]
theorem sY1
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (m : ℕ) {x : E} {r : ℝ}
    (hx : ‖x‖ ≤ r) : ‖iteratedFDeriv ℝ m L x‖ ≤ max 1 r := by
  cases m with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg x)).trans
      (by simpa only [one_mul] using hx.trans (le_max_right 1 r)))
  | succ m =>
    rw [← norm_iteratedFDeriv_fderiv]
    have he : fderiv ℝ L = fun _ => L := funext fun y => L.fderiv
    rw [he]
    cases m with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL.trans (le_max_left 1 r)
    | succ m => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity
theorem kOz
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {f : E → ℝ} (hf : Qt ℝ ∞ f) (m : ℕ) (A : ℕ → ℝ)
    {x : E} {r s : ℝ} (hx : ‖x‖ ≤ r) (hs : 0 ≤ s)
    (hA : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ A j * s) :
    ‖iteratedFDeriv ℝ m (fun y => L y * f y) x‖ ≤
      bB8 m A (fun _ => max 1 r) * s := by
  have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  simpa only [mul_comm] using gok isOpen_univ
    (hf.of_le hm).contDiffOn (L.contDiff.of_le hm).contDiffOn (mem_univ x)
    A (fun _ => max 1 r) hs hA (fun j _ => sY1 L hL j hx)
def hhK (n m : ℕ) (r : ℝ) (A C : ℕ → ℝ) : ℝ :=
  n * n * bB8 m
    (fun j => bB8 j A C) (fun _ => max 1 r) / (m + 1)
theorem nY1 (n m : ℕ) (r : ℝ) (A C : ℕ → ℝ) :
    0 ≤ hhK n m r A C := by
  exact div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (eJp ..)) (by positivity)
variable [FiniteDimensional ℝ E]
theorem sY2
    {n : ℕ} (L : Fin n → E →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    {a : Fin n → E → ℝ} {c : Fin n → Fin n → E → ℝ}
    (ha : ∀ i, Qt ℝ ∞ (a i)) (hc : ∀ i j, Qt ℝ ∞ (c i j))
    (m : ℕ) (A C : ℕ → ℝ) {r s : ℝ} (hs : 0 ≤ s)
    (hA : ∀ j ≤ m, ∀ i, ∀ x ∈ ball (0 : E) r,
      ‖iteratedFDeriv ℝ j (a i) x‖ ≤ A j * s)
    (hC : ∀ j ≤ m, ∀ i k, ∀ x ∈ ball (0 : E) r,
      ‖iteratedFDeriv ℝ j (c i k) x‖ ≤ C j)
    {x : E} (hx : x ∈ ball (0 : E) r) :
    ‖iteratedFDeriv ℝ m
      (cYH 0 (fun y => ∑ i, ∑ k, L i y * (a k y * c i k y))) x‖ ≤
      hhK n m r A C * s := by
  classical
  have hr : 0 ≤ r := (norm_nonneg x).trans (by simpa using (mem_ball.mp hx).le)
  let B := fun j => bB8 j A C
  let K := bB8 m B (fun _ => max 1 r)
  have hK : 0 ≤ K := eJp ..
  have hsum : Qt ℝ ∞ (fun y => ∑ i, ∑ k, L i y * (a k y * c i k y)) :=
    ContDiff.sum (fun i _ => ContDiff.sum (fun k _ => (L i).contDiff.mul ((ha k).mul (hc i k))))
  have hb (y : E) (hy : y ∈ ball (0 : E) r) :
      ‖iteratedFDeriv ℝ m (fun y => ∑ i, ∑ k, L i y * (a k y * c i k y)) y‖ ≤
        n * n * K * s := by
    have hm : (m : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    have hprod (i k) (j : ℕ) (hj : j ≤ m) :
        ‖iteratedFDeriv ℝ j (fun y => a k y * c i k y) y‖ ≤ B j * s :=
      gok isOpen_univ
        ((ha k).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffOn
        ((hc i k).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).contDiffOn
        (mem_univ y) A C hs
        (fun q hq => hA q (hq.trans hj) k y hy)
        (fun q hq => hC q (hq.trans hj) i k y hy)
    have hterm (i k) : ‖iteratedFDeriv ℝ m (fun y => L i y * (a k y * c i k y)) y‖ ≤ K * s :=
      kOz (L i) (hL i)
        ((ha k).mul (hc i k)) m B (by simpa using (mem_ball.mp hy).le) hs (hprod i k)
    have hinner (i) := cyM
      (fun k => (((L i).contDiff.mul ((ha k).mul (hc i k))).of_le hm).contDiffAt) (hterm i)
    have o9 := cyM
      (fun i => ContDiffAt.sum (fun k _ =>
        (((L i).contDiff.mul ((ha k).mul (hc i k))).of_le hm).contDiffAt)) hinner
    simpa only [Fintype.card_fin, mul_assoc] using o9
  have h := sYR m 0 hsum.contDiffOn hx
    (show 0 ≤ (n : ℝ) * n * K * s by positivity) (fun t ht => hb (t • x) ?_)
  · simpa only [hhK, K, B, Nat.cast_zero, zero_add,
      div_mul_eq_mul_div] using h
  · have htx : ‖t • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans_eq (one_mul _)
    simpa only [mem_ball, dist_zero_right] using htx.trans_lt (by simpa using hx)
section Metric
open Poincare.Riemannian.aVo
open scoped Manifold
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem sY3
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
      aaZ g.jd (t • x) x x = 0)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qt ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (j a : Fin n) (x u : Qa ℝ (Fin n)) :
    dNn b (aaZ g.jd) T j a x u =
      cYH 0 (fun y => ∑ i, ∑ k, b.repr y i *
        (ceS b T k y u *
          bu7 D 0 ![b i, b k, b a, b j] y)) x := by
  classical
  let Γ := aaZ g.jd
  have hΓ : Qt ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => aOg (g.afL y)
      (g.akx y)
  have hInv : Qt ℝ ∞ (fun y => (T y).inverse) := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => (hTi y).contDiffAt_map_inverse.comp y hT.contDiffAt
  let F : ℝ → Qa ℝ (Fin n) := fun t =>
    fFa Γ T (t • x) x ((T (t • x)).inverse (t • u)) (b j)
  have hF : Qx F := by
    have hq : Qt ℝ ∞ (fun t : ℝ => t • x) := contDiff_id.smul contDiff_const
    exact (((sYB hΓ hT hTi).comp
      (hq.prodMk (contDiff_const.prodMk
        ((hInv.comp hq).clm_apply (contDiff_id.smul contDiff_const))))).clm_apply
          contDiff_const).continuous
  rw [dNn, sYC hΓ ow hT hTi hTv]
  change b.repr (∫ t : ℝ in 0..1, F t) a = _
  rw [OrthonormalBasis.repr_apply_apply]
  change (innerSL ℝ (b a)) (∫ t : ℝ in 0..1, F t) = _
  rw [← (innerSL ℝ (b a)).intervalIntegral_comp_comm (hF.intervalIntegrable 0 1)]
  unfold cYH
  apply intervalIntegral.integral_congr
  intro t _
  simp only [pow_zero, one_smul, innerSL_apply_apply]
  rw [real_inner_comm]
  change inner ℝ (fFa Γ T (t • x) x
    ((T (t • x)).inverse (t • u)) (b j)) (b a) = _
  rw [nYR D h0 hTi hTv,
    sYU D b hTv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ceS, map_smul, PiLp.smul_apply, smul_eq_mul]
  ring
theorem sY4
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
      aaZ g.jd (t • x) x x = 0)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qt ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (A C : ℕ → ℝ) {r : ℝ}
    (hA : ∀ q ≤ m, ∀ a u, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ q (fun y => ceS b T a y u) x‖ ≤ A q * ‖u‖)
    (hC : ∀ q ≤ m, ∀ J : Fin 4 → Fin n, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ q (bu7 D 0 (fun i => b (J i))) x‖ ≤ C q)
    (j a : Fin n) (u : Qa ℝ (Fin n))
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 r) :
    ‖iteratedFDeriv ℝ m (fun y => dNn b
      (aaZ g.jd) T j a y u) x‖ ≤
      hhK n m r A C * ‖u‖ := by
  classical
  have he := funext (fun y => sY3
    D b h0 ow hT hTi hTv j a y u)
  rw [he]
  let L : Fin n → Qa ℝ (Fin n) →L[ℝ] ℝ := fun i => innerSL ℝ (b i)
  have hL (i) : ‖L i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [L, innerSL_apply_apply, b.norm_eq_one, one_mul] using
      norm_inner_le_norm (b i) v
  have h := sY2 L hL
    (fun i => kOA b hT hTi i u)
    (fun i k => hg9 D 0 ![b i, b k, b a, b j])
    m A C (norm_nonneg u) (fun q hq i y hy => hA q hq i u y hy)
    (fun q hq i k y hy => ?_) hx
  · simpa only [L, innerSL_apply_apply, OrthonormalBasis.repr_apply_apply] using h
  · have hv : (fun l => b (![i, k, a, j] l)) = ![b i, b k, b a, b j] := by
      ext l
      fin_cases l <;> rfl
    simpa only [hv] using hC q hq ![i, k, a, j] y hy
end Metric
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
universe u
variable {n : ℕ}
theorem s0l {K : ℝ} (hK : 0 ≤ K) :
    ∃ R : ℝ, 0 < R ∧
      ∀ {M : Type u} [Qb M]
        [Qc (Qa ℝ (Fin n)) M]
        [Qe (𝓡 n) ∞ M] [T3Space M]
        (g : RiemannianMetric n M) (D : aO g),
        mC g →
        (∀ x (v w : Qd (𝓡 n) x), |D.oH x v w| ≤ K) →
        ∀ p : M, ∃ (e : Qa ℝ (Fin n) → M)
          (h : RiemannianMetric n (Qa ℝ (Fin n))) (D' : aO h),
          Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 (2 * R)) ∧ e 0 = p ∧
          (∀ x ∈ Metric.ball 0 (2 * R), (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible) ∧
          (∀ x ∈ Metric.ball 0 R, h.jd x = g.c7 e x) ∧
          (∀ x ∈ Metric.ball 0 R, ∀ v,
            (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ h.jd x v v ∧
              h.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) ∧
          (∀ x w, h.jd x x w = inner ℝ x w) ∧
          (∀ x ∈ Metric.ball 0 R, D'.iQ x ≤ 4 * (n : ℝ) ^ 2 * K) ∧
          ∀ x ∈ Metric.ball 0 R, g.edist p (e x) ≤ ENNReal.ofReal ‖x‖ := by
  obtain ⟨R, hR, hR1, cQ⟩ :=
    fa7 (by norm_num : (0 : ℝ) < 1)
      (4 * (n : ℝ) ^ 2 * K)
  refine ⟨R, hR, ?_⟩
  intro M _ _ _ _ g D hcomplete hsec p
  have hcompact := g.aEl hcomplete p 1
  have hclosure : Qg (closure (g.ball p 1)) :=
    hcompact.of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx => show g.edist p x ≤ ENNReal.ofReal 1 from hx.le)
        hcompact.isClosed)
  obtain ⟨L, e, hL, he, he0, hed, ow⟩ :=
    g.dMs p
      (by norm_num : (0 : ℝ) < 1) hclosure
  have hnorm := g.hhm
    (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simp))) he0 hed hL
  have kq (x : M) : D.iQ x ≤ 4 * (n : ℝ) ^ 2 * K :=
    D.kO2 x hK (hsec x)
  have hb := g.goi D hR1 cQ he hnorm ow
    (fun x _ => kq x)
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) (2 * R) ⊆
      Metric.ball 0 1 := Metric.ball_subset_ball hR1.le
  have hinner : Metric.ball (0 : Qa ℝ (Fin n)) R ⊆
      Metric.ball 0 (2 * R) := Metric.ball_subset_ball (by linarith)
  have he' := he.mono hsub
  have hinv (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (2 * R)) :
      (mfderiv (𝓡 n) (𝓡 n) e x).IsInvertible :=
    (hb x (Metric.ball_subset_closedBall hx)).1
  have hbound (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (2 * R))
      (v : Qa ℝ (Fin n)) :
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 e x v v ∧
        g.c7 e x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 :=
    ((hb x (Metric.ball_subset_closedBall hx)).2 v).2
  have afr (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 (2 * R))
      (w : Qa ℝ (Fin n)) : g.c7 e x x w = inner ℝ x w :=
    abq.eon g he (fun v hv => (ow v hv).1)
      (fun v hv t ht => ((ow v hv).2 t ht).1) x (hsub hx) w
  obtain ⟨h, D', heq, kO3⟩ := abq.fa2
    hR (by linarith : R < 3 * R / 2) (by linarith : 3 * R / 2 < 2 * R)
    (g.c7 e)
    (fun x hx => (g.aii
      (he'.contMDiffAt (Metric.isOpen_ball.mem_nhds hx))).contDiffWithinAt)
    (fun _ _ v w => g.symm _ _ _)
    (fun x hx v hv => (mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hbound x hx v).1)
    afr
  have d7 (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R) :
      h.jd x = g.c7 e x :=
    heq x (Metric.ball_subset_closedBall hx)
  refine ⟨e, h, D', he', he0, hinv, d7, ?_, kO3, ?_, ?_⟩
  · intro x hx v
    rw [d7 x hx]
    exact hbound x (hinner hx) v
  · intro x hx
    have iJ : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball 0 R := Metric.isOpen_ball.mem_nhds hx
    have hi : ∀ᶠ y in 𝓝 x, (mfderiv (𝓡 n) (𝓡 n) e y).IsInvertible :=
      iJ.mono fun y hy => hinv y (hinner hy)
    have hm : ∀ᶠ y in 𝓝 x, ∀ u v : Qa ℝ (Fin n),
        h.inner y u v = g.inner (e y) (mfderiv (𝓡 n) (𝓡 n) e y u)
          (mfderiv (𝓡 n) (𝓡 n) e y v) := by
      filter_upwards [iJ] with y hy u v
      exact congrArg (fun B => B u v) (d7 y hy)
    rw [D'.em8 D
      (he'.contMDiffAt (Metric.isOpen_ball.mem_nhds (hinner hx))) hi hm]
    exact kq (e x)
  · intro x hx
    simpa only [one_smul, ENNReal.ofReal_one, mul_one] using
      ((ow x (hsub (hinner hx))).2 1 ⟨by norm_num, le_rfl⟩).2
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
namespace PoincareMT.atf
variable {n : ℕ}
theorem sZ6 {R K ε : ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hε : 0 < ε) :
    let c : ℝ := (9 / 4) * K
    let S : ℝ := 1 + 9 * ((n : ℝ) + 1) * K
    ∃ r : ℝ, 0 < r ∧ 2 * r ≤ R ∧ r ≤ 1 ∧
      let δ := c * r ^ 2
      let s := S * r ^ 2
      0 ≤ δ ∧ δ ≤ 1 ∧ δ ≤ ε ∧ δ * (2 + δ) ≤ ε ∧ 2 * δ ≤ ε ∧
        0 < s ∧ s ≤ ε ∧ r ^ 2 * (n : ℝ) * K ≤ s ∧
        (81 / 4 : ℝ) * n * K ^ 2 * r ^ 2 ≤ (s / r) ^ 2 ∧
        ∀ (g : RiemannianMetric n (EuclideanSpace ℝ (Fin n))) (D : aO g),
          (∀ x w, g.jd x x w = inner ℝ x w) →
          (∀ x ∈ Metric.ball 0 R, ∀ v : EuclideanSpace ℝ (Fin n),
            (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.jd x v v ∧
              g.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) →
          (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
          ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
              EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ T ∧ T 0 = ContinuousLinearMap.id ℝ _ ∧
            (∀ x, (T x).IsInvertible) ∧
            (∀ x v w, g.inner x (T x v) (T x w) = inner ℝ v w) ∧
            (∀ x ∈ Metric.closedBall 0 r, ∀ v,
              ‖(T x).inverse v - v‖ ≤ δ * ‖v‖) ∧
            (∀ x ∈ Metric.closedBall 0 r, ∀ v : EuclideanSpace ℝ (Fin n),
              |g.inner x v v - ‖v‖ ^ 2| ≤ δ * (2 + δ) * ‖v‖ ^ 2) ∧
            (∀ x ∈ Metric.closedBall 0 r, ∀ i : Fin n,
              g.cV x ((show EuclideanSpace ℝ (Fin n) from
                D.gradient (fun y => y i) x) - T x (EuclideanSpace.basisFun (Fin n) ℝ i)) ≤
                2 * δ) ∧
            (∀ x, ∀ i : Fin n,
              g.cV x (T x (EuclideanSpace.basisFun (Fin n) ℝ i)) = 1) ∧
            (∀ x ∈ Metric.closedBall 0 r, ∀ i : Fin n,
              (∑ j, g.inner x
                (D.connection (fun y => T y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
                  (g.orthonormalBasis x j))
                (D.connection (fun y => T y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
                  (g.orthonormalBasis x j))) ≤ (81 / 4 : ℝ) * n * K ^ 2 * r ^ 2) := by
  let c : ℝ := (9 / 4) * K
  let S : ℝ := 1 + 9 * ((n : ℝ) + 1) * K
  let τ : ℝ := min 1 (ε / 3)
  let r : ℝ := min (R / 2) (min 1 (τ / (1 + S + c)))
  let δ : ℝ := c * r ^ 2
  let s : ℝ := S * r ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hden : 0 < 1 + S + c := by positivity
  have hr : 0 < r := lt_min (by positivity) (lt_min (by norm_num) (div_pos hτ hden))
  have hrR : r ≤ R / 2 := min_le_left _ _
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hratio : r ≤ τ / (1 + S + c) := (min_le_right _ _).trans (min_le_right _ _)
  have azm : (1 + S + c) * r ≤ τ := by
    have h := (le_div_iff₀ hden).mp hratio
    nlinarith
  have bOk : r ^ 2 ≤ r := by nlinarith
  have hδ0 : 0 ≤ δ := mul_nonneg hc (sq_nonneg r)
  have hδτ : δ ≤ τ := by
    calc
      _ ≤ c * r := mul_le_mul_of_nonneg_left bOk hc
      _ ≤ (1 + S + c) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ τ := azm
  have hsτ : s ≤ τ := by
    calc
      _ ≤ S * r := mul_le_mul_of_nonneg_left bOk hS.le
      _ ≤ (1 + S + c) * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ ≤ τ := azm
  have hδ1 : δ ≤ 1 := hδτ.trans (min_le_left _ _)
  have hδ3 : 3 * δ ≤ ε := by
    have h := hδτ.trans (min_le_right _ _)
    linarith
  have sZ7 : δ * (2 + δ) ≤ ε := by nlinarith
  have hs : 0 < s := mul_pos hS (sq_pos_of_pos hr)
  have hsε : s ≤ ε := by
    have h := hsτ.trans (min_le_right _ _)
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hSK : (n : ℝ) * K ≤ S := by
    dsimp [S]
    nlinarith [mul_nonneg hn hK]
  have nZO : (81 / 4 : ℝ) * n * K ^ 2 ≤ S ^ 2 := by
    have hp : 0 ≤ 9 * ((n : ℝ) + 1) * K := by positivity
    have hle : 9 * ((n : ℝ) + 1) * K ≤ S := by dsimp [S]; linarith
    have hsq := (sq_le_sq₀ hp hS.le).mpr hle
    nlinarith [sq_nonneg ((n : ℝ) * K), mul_nonneg hn (sq_nonneg K), sq_nonneg K]
  have jg : r ^ 2 * (n : ℝ) * K ≤ s := by
    have h := mul_le_mul_of_nonneg_right hSK (sq_nonneg r)
    dsimp only [s]
    nlinarith
  have sZ8 : (81 / 4 : ℝ) * n * K ^ 2 * r ^ 2 ≤ (s / r) ^ 2 := by
    have heq : s / r = S * r := by dsimp [s]; field_simp
    rw [heq, mul_pow]
    exact mul_le_mul_of_nonneg_right nZO (sq_nonneg r)
  refine ⟨r, hr, by linarith, hr1, hδ0, hδ1, by change δ ≤ ε; linarith, sZ7,
    by change 2 * δ ≤ ε; linarith, hs, hsε, jg, sZ8,
    fun g D afr hell kq => ?_⟩
  have d7 : ∀ x ∈ Metric.ball 0 R, ∀ v : EuclideanSpace ℝ (Fin n),
      g.cV x v ≤ (3 / 2 : ℝ) * ‖v‖ := by
    intro x hx v
    have h := Real.sqrt_le_sqrt (hell x hx v).2
    have heq : (9 / 4 : ℝ) * ‖v‖ ^ 2 = ((3 / 2 : ℝ) * ‖v‖) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)] at h
    exact h
  obtain ⟨T, hT, hT0, hTi, hiso, aeS, kOS⟩ :=
    nZJ D afr hK (by norm_num : (0 : ℝ) ≤ 3 / 2) kq d7
  have hnorm {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 r) : ‖x‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hball {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall 0 r) :
      x ∈ Metric.ball 0 R := by
    simp only [Metric.mem_ball, dist_zero_right]
    have h := hnorm hx
    linarith
  have lZ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.closedBall 0 r)
      (v : EuclideanSpace ℝ (Fin n)) : ‖(T x).inverse v - v‖ ≤ δ * ‖v‖ := by
    calc
      _ ≤ K * (3 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 * ‖v‖ := kOS x (hball hx) v
      _ ≤ K * (3 / 2 : ℝ) ^ 2 * r ^ 2 * ‖v‖ := by gcongr; exact hnorm hx
      _ = _ := by dsimp [δ, c]; ring
  refine ⟨T, hT, hT0, hTi, hiso, lZ, ?_, ?_, ?_, ?_⟩
  · intro x hx v
    exact nZP x (hTi x) (hiso x) hδ0 (lZ x hx) v
  · intro x hx i
    have h := nZQ D x (hTi x) (hiso x)
      (by norm_num : (0 : ℝ) < 1 / 4) hδ0
      (fun v => (hell x (hball hx) v).1) (lZ x hx) i
    have hratio : δ / Real.sqrt (1 / 4 : ℝ) = 2 * δ := by
      norm_num [Real.sqrt_div]
      ring
    rw [hratio] at h
    exact h
  · intro x i
    change Real.sqrt (g.inner x (T x (EuclideanSpace.basisFun (Fin n) ℝ i))
      (T x (EuclideanSpace.basisFun (Fin n) ℝ i))) = 1
    rw [hiso, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    norm_num
  · intro x hx i
    have hdir (w : EuclideanSpace ℝ (Fin n)) :
        g.cV x (D.connection (fun y => T y (EuclideanSpace.basisFun (Fin n) ℝ i)) x w) ≤
          (c * r) * ‖w‖ := by
      have h := aeS x (hball hx) (EuclideanSpace.basisFun (Fin n) ℝ i) w
      rw [OrthonormalBasis.norm_eq_one, mul_one] at h
      calc
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * ‖x‖ * ‖w‖ := h
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * r * ‖w‖ := by gcongr; exact hnorm hx
        _ = _ := by dsimp [c]; ring
    have h := D.nZR
      (fun y => T y (EuclideanSpace.basisFun (Fin n) ℝ i)) x
      (by norm_num : (0 : ℝ) < 1 / 4) (fun v => (hell x (hball hx) v).1) hdir
    calc
      _ ≤ (n : ℝ) * (c * r) ^ 2 / (1 / 4) := h
      _ = _ := by dsimp [c]; ring
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.atf
open Poincare.acI.Interior
theorem s36 {n : ℕ} (hn : 2 ≤ n) :
    let V := EuclideanSpace ℝ (Fin n)
    let B₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧ ∀ R a b K : ℝ,
      0 < R → R ≤ 1 → 0 < a → 0 ≤ b → 0 ≤ K →
      ∀ U M B : ℝ≥0, ∃ H : ℝ≥0, 0 < H ∧
      ∀ (g : RiemannianMetric n V) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : V,
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        (∀ x ∈ Metric.ball 0 R, ∀ i : Fin n,
          D.laplacian (fun y : V => y i) x = 0) →
        (∀ x ∈ Metric.ball 0 R, ‖g.jd x - B₀‖ < δ) →
        ∀ u : V → ℝ, ContDiff ℝ ∞ u →
          (∀ x ∈ Metric.ball 0 (R / 32), ‖u x‖ ≤ U) →
          (∀ x ∈ Metric.ball 0 (R / 32), ‖fderiv ℝ u x‖ ≤ M) →
          (∀ x ∈ Metric.ball 0 (R / 32),
            |g.zR id x * D.laplacian u x| ≤ B) →
          ∀ x ∈ Metric.ball 0 (R / 128), ∀ y ∈ Metric.ball 0 (R / 128),
            ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨ε, hε, b9n⟩ := s37 hn
  have hεr : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨δ₁, hδ₁, hext⟩ := s38 hn hεr
  obtain ⟨δ₂, hδ₂, hcoeff⟩ := n1u hn hεr
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    fun R a b K hR hR1 ha hb hK U M B => ?_⟩
  obtain ⟨L₁, hL₁, hext⟩ := hext R a b K hR hR1 ha hb hK
  obtain ⟨L₂, hL₂, hcoeff⟩ := hcoeff R a b K hR hR1 ha hb hK
  let ρ := R / 64
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let χ := ceU (be7 (E := EuclideanSpace ℝ (Fin n))) 0 ρ
  have hχ : ContDiff ℝ ∞ χ := gow be7.contDiff 0 ρ
  have hχc : HasCompactSupport χ := kPd hρ 0
  obtain ⟨C₁, C₂, hC₁, hC₂, hc₁, hc₂⟩ :=
    jj5 (E := EuclideanSpace ℝ (Fin n))
  let c₁ : ℝ≥0 := ⟨C₁ / ρ, by positivity⟩
  let c₂ : ℝ≥0 := ⟨C₂ / ρ ^ 2, by positivity⟩
  let l₁ : ℝ≥0 := ⟨L₁, hL₁.le⟩
  let l₂ : ℝ≥0 := ⟨L₂, hL₂.le⟩
  let A : ℝ≥0 := ε + 1
  let F : ℝ≥0 := B + U * n * (l₂ * c₁ + A * c₂) + 2 * A * c₁ * M
  obtain ⟨H, hH, aWf⟩ := b9n (max (2 * ε) l₁) U (M + c₁ * U) F
  refine ⟨H, hH, fun g D hell kq ai3 iJ u hu cOh n1v s39 => ?_⟩
  obtain ⟨E, hE, -, cO9, b4C, hlG⟩ := hext g D hell kq ai3
    (fun x hx => (iJ x hx).trans_le (min_le_left _ _))
  obtain ⟨jkt, hlQ, -⟩ := hcoeff g D hell kq ai3
    (fun x hx => (iJ x hx).trans_le (min_le_right _ _))
  have hχS : tsupport χ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 32) :=
    (hjg hρ 0).trans
      (Metric.closedBall_subset_ball (by dsimp [ρ]; linarith))
  have kPG (x) : ‖χ x‖ ≤ 1 := by
    have hx := gox (E := EuclideanSpace ℝ (Fin n)) 0 ρ x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have n1w (x) : ‖fderiv ℝ χ x‖ ≤ c₁ :=
    jj6 be7.contDiff hρ hc₁ 0 x
  have s4a (x) : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ c₂ :=
    n1x be7.contDiff hC₂ hρ hc₂ 0 x
  let v := fun x => χ x * u x
  have hv : ContDiff ℝ ∞ v := hχ.mul hu
  have hvc : HasCompactSupport v := hχc.mul_right
  have hvS : tsupport v ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 32) :=
    tsupport_mul_subset_left.trans hχS
  have ckJ (x) : ‖v x‖ ≤ U := by
    by_cases hx : x ∈ tsupport χ
    · exact (norm_mul _ _).trans_le ((mul_le_mul (kPG x) (cOh x (hχS hx))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    · simp only [v, image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero]
      exact U.coe_nonneg
  have dNx (x) : ‖fderiv ℝ v x‖ ≤ (M + c₁ * U : ℝ≥0) := by
    by_cases hx : x ∈ tsupport χ
    · rw [fderiv_fun_mul (hχ.differentiable (by simp) x) (hu.differentiable (by simp) x)]
      calc
        _ ≤ ‖χ x • fderiv ℝ u x‖ + ‖u x • fderiv ℝ χ x‖ := norm_add_le _ _
        _ = ‖χ x‖ * ‖fderiv ℝ u x‖ + ‖u x‖ * ‖fderiv ℝ χ x‖ := by simp only [norm_smul]
        _ ≤ 1 * (M : ℝ) + (U : ℝ) * c₁ := add_le_add
          (mul_le_mul (kPG x) (n1v x (hχS hx)) (norm_nonneg _) zero_le_one)
          (mul_le_mul (cOh x (hχS hx)) (n1w x) (norm_nonneg _) U.coe_nonneg)
        _ = _ := by simp only [NNReal.coe_add, NNReal.coe_mul]; ring
    · have hxv : x ∉ tsupport v := fun h => hx (tsupport_mul_subset_left h)
      rw [fderiv_of_notMem_tsupport ℝ hxv, norm_zero]
      positivity
  have s4b (x) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 32)) :
      ‖g.a7y x‖ ≤ A := by
    have hxR := (Metric.ball_subset_ball (by linarith : R / 32 ≤ R)) hx
    calc
      _ ≤ ‖g.a7y x - ContinuousLinearMap.id ℝ _‖ +
          ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ := norm_le_norm_sub_add _ _
      _ ≤ (ε : ℝ) + 1 := add_le_add (jkt x hxR).le ContinuousLinearMap.norm_id_le
      _ = _ := by rfl
  have boc (x) (hx : x ∈ tsupport v) :
      |g.zR id x * D.laplacian v x| ≤ F := by
    have hx' := hvS hx
    have hx8 := (Metric.ball_subset_ball (by linarith : R / 32 ≤ R / 8)) hx'
    have h := D.s4d hχ hu x
    change |g.zR id x * D.laplacian v x| ≤ _ at h
    apply h.trans
    change _ ≤ (B : ℝ) + (U : ℝ) * n * (L₂ * (c₁ : ℝ) + (A : ℝ) * c₂) +
      2 * (A : ℝ) * c₁ * M
    have s4e : |χ x| ≤ 1 := by simpa only [Real.norm_eq_abs] using kPG x
    have eJz : |u x| ≤ U := by simpa only [Real.norm_eq_abs] using cOh x hx'
    calc
      _ ≤ 1 * (B : ℝ) + (U : ℝ) * n * (L₂ * (c₁ : ℝ) + (A : ℝ) * c₂) +
          2 * (A : ℝ) * c₁ * M := by
        gcongr <;> first | exact s4e | exact s39 x hx' | exact eJz |
          exact hlQ x hx8 | exact n1w x | exact s4b x hx' |
             exact s4a x | exact n1v x hx'
      _ = _ := by ring
  have aru := aWf E v hE hv hvc b4C
    (s4f (hE.differentiable (by simp)) b4C hlG)
    ckJ dNx
    (D.s35 hv hvS
      (fun x hx => cO9 x (Metric.ball_subset_closedBall hx)) F.coe_nonneg boc)
  have heq (x) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 128)) :
      fderiv ℝ v x = fderiv ℝ u x := by
    have hxρ : ‖x - 0‖ < ρ / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right, sub_zero,
        show ρ / 2 = R / 128 by dsimp [ρ]; ring] using hx
    have awy := jkv hρ 0 hxρ
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [awy] with y hy
    simp only [v, χ, hy, one_mul]
  intro x hx y hy
  have h := aru.dist_le x y
  rw [dist_eq_norm, heq x hx, heq y hy, dist_eq_norm] at h
  exact h
theorem s0Y {n : ℕ} (hn : 2 ≤ n) :
    let V := EuclideanSpace ℝ (Fin n)
    let B₀ : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
    ∃ δ : ℝ, 0 < δ ∧ ∀ R a b K : ℝ,
      0 < R → R ≤ 1 → 0 < a → a ≤ 1 → 1 ≤ b → 0 ≤ K →
      ∃ H : ℝ, 0 < H ∧
      ∀ (g : RiemannianMetric n V) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : V,
          a * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ b * ‖v‖ ^ 2) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        (∀ x ∈ Metric.ball 0 R, ∀ i : Fin n,
          D.laplacian (fun y : V => y i) x = 0) →
        (∀ x ∈ Metric.ball 0 R, ‖g.jd x - B₀‖ < δ) →
        (∀ x ∈ Metric.ball 0 (R / 128), ‖fderiv ℝ g.jd x‖ ≤ H) ∧
        ∀ x ∈ Metric.ball 0 (R / 128), ∀ y ∈ Metric.ball 0 (R / 128),
          ‖fderiv ℝ g.jd x - fderiv ℝ g.jd y‖ ≤
            H * ‖x - y‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨δ, hδ, hscalar⟩ := s36 hn
  refine ⟨δ, hδ, fun R a b K hR hR1 ha ha1 hb hK => ?_⟩
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨L, hL, hder⟩ := n1q hn hR hR1 ha hb0 hK
  let U : ℝ≥0 := ⟨δ + 1, by positivity⟩
  let M : ℝ≥0 := ⟨L, hL.le⟩
  let F : ℝ≥0 := ⟨Real.sqrt (b ^ n) *
    (2 * (n : ℝ) * K * b + (32 * (n : ℝ) ^ 2 * b / a ^ 3) * L ^ 2), by positivity⟩
  obtain ⟨H, hH, hscalar⟩ := hscalar R a b K hR hR1 ha hb0 hK U M F
  refine ⟨max L ((n : ℝ) ^ 2 * H) + 1, by positivity,
    fun g D hell kq ai3 iJ => ?_⟩
  have goL : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 32) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have n1y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 32) ⊆ Metric.ball 0 (R / 8) :=
    Metric.ball_subset_ball (by linarith)
  have s4g : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (R / 128) ⊆ Metric.ball 0 (R / 8) :=
    Metric.ball_subset_ball (by linarith)
  have hbound := hder g D hell kq ai3
  have hcoeff : ContDiff ℝ ∞ g.jd :=
    contDiff_iff_contDiffAt.mpr g.afL
  have hentry (i j : Fin n) := hscalar g D hell kq ai3 iJ
    (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j))
    ((hcoeff.clm_apply contDiff_const).clm_apply contDiff_const)
  have s4h (i j : Fin n) : ∀ x ∈ Metric.ball 0 (R / 128),
      ∀ y ∈ Metric.ball 0 (R / 128),
        ‖fderiv ℝ (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j)) x -
          fderiv ℝ (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j)) y‖ ≤ (H : ℝ) * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    apply hentry i j
    · intro x hx
      rw [Real.norm_eq_abs]
      apply (n1z (g.jd x) i j).trans
      let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
      calc
        _ ≤ ‖g.jd x - B₀‖ + ‖B₀‖ := norm_le_norm_sub_add _ _
        _ ≤ δ + 1 := add_le_add (iJ x (goL hx)).le (norm_innerSL_le ℝ)
        _ = _ := rfl
    · intro x hx
      exact (s4i
        (hcoeff.differentiable (by simp) x) i j).trans (hbound x (n1y hx))
    · intro x hx
      have hh : ∀ᶠ y in 𝓝 x, ∀ i : Fin n,
          D.laplacian (fun z : EuclideanSpace ℝ (Fin n) => z i) y = 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (goL hx)] with y hy
        exact ai3 y hy
      have ayH := D.sZ1 hh ha ha1 hb
        (fun v => (hell x (goL hx) v).1) (fun v => (hell x (goL hx) v).2)
        (kq x (goL hx)) (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j)
      simp only [OrthonormalBasis.norm_eq_one, mul_one] at ayH
      have hlV : |D.laplacian
          (fun z => g.jd z (EuclideanSpace.basisFun (Fin n) ℝ i)
            (EuclideanSpace.basisFun (Fin n) ℝ j)) x| ≤
          2 * (n : ℝ) * K * b + (32 * (n : ℝ) ^ 2 * b / a ^ 3) * L ^ 2 := by
        apply ayH.trans
        gcongr
        exact hbound x (n1y hx)
      rw [abs_mul]
      have hdensity : |g.zR id x| ≤ Real.sqrt (b ^ n) := by
        rw [abs_of_nonneg (show 0 ≤ g.zR id x from Real.sqrt_nonneg _)]
        exact (g.fDX x ha (hell x (goL hx))).2
      exact mul_le_mul hdensity hlV (abs_nonneg _) (Real.sqrt_nonneg _)
  constructor
  · intro x hx
    exact (hbound x (s4g hx)).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  · intro x hx y hy
    exact (g.s4j H.coe_nonneg s4h hx hy).trans
      (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg (norm_nonneg _) _))
end PoincareMT.atf
end
end
section
noncomputable section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1200000
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology Bundle BigOperators
namespace PoincareMT.atf
open aO.Dirichlet
private theorem n0y {n : ℕ}
    (g : RiemannianMetric n (Qa ℝ (Fin n)))
    (x v : Qa ℝ (Fin n)) : 0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (g.pos x v hv).le
private theorem s2j {n : ℕ}
    {g : RiemannianMetric n (Qa ℝ (Fin n))} (D : aO g)
    {f : Qa ℝ (Fin n) → ℝ} {x : Qa ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) (ℓ : Qa ℝ (Fin n) →L[ℝ] ℝ)
    (X : Qa ℝ (Fin n)) {b δ : ℝ} (hb : 0 ≤ b)
    (j4 : ∀ v : Qa ℝ (Fin n), g.inner x v v ≤ b * ‖v‖ ^ 2)
    (aZq : g.cV x
      ((show EuclideanSpace ℝ (Fin n) from D.gradient ℓ x) - X) ≤ δ) :
    ‖fderiv ℝ f x - ℓ‖ ^ 2 ≤ 2 * b *
      (g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X) + δ ^ 2) := by
  let u : EuclideanSpace ℝ (Fin n) := (show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X
  let v : EuclideanSpace ℝ (Fin n) := (show EuclideanSpace ℝ (Fin n) from D.gradient ℓ x) - X
  have oR : D.gradient (fun y => f y - ℓ y) x =
      D.gradient f x - D.gradient ℓ x := by
    apply (g.akx x).injective
    ext w
    rw [D.aha, mvfderiv_fun_sub hf.mdifferentiableAt ℓ.mdifferentiableAt]
    simp only [map_sub, sub_apply, D.aha]
  have hv : g.inner x v v ≤ δ ^ 2 := by
    have hnn : 0 ≤ g.cV x v := Real.sqrt_nonneg _
    have h := (sq_le_sq₀ hnn (hnn.trans aZq)).mpr aZq
    simpa only [RiemannianMetric.cV,
      Real.sq_sqrt (n0y g x v)] using h
  have hsub : g.inner x (u - v) (u - v) ≤
      2 * g.inner x u u + 2 * g.inner x v v := by
    have h := n0y g x (u + v)
    simp only [map_add, add_apply] at h
    simp only [map_sub, sub_apply]
    rw [g.symm x v u] at h ⊢
    linarith
  have h := jjW D (fun y => f y - ℓ y) x hb j4
  have hdf : fderiv ℝ (fun y => f y - ℓ y) x = fderiv ℝ f x - ℓ :=
    (hf.hasFDerivAt.sub ℓ.hasFDerivAt).fderiv
  rw [hdf, oR] at h
  have heq : D.gradient f x - D.gradient ℓ x =
      (show TangentSpace (𝓡 n) x from u - v) := by
    change (show EuclideanSpace ℝ (Fin n) from D.gradient f x) -
        (show EuclideanSpace ℝ (Fin n) from D.gradient ℓ x) =
      ((show EuclideanSpace ℝ (Fin n) from D.gradient f x) - X) -
        ((show EuclideanSpace ℝ (Fin n) from D.gradient ℓ x) - X)
    abel
  rw [heq] at h
  change ‖fderiv ℝ f x - ℓ‖ ^ 2 ≤ 2 * b * (g.inner x u u + δ ^ 2)
  exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsub hb,
    mul_le_mul_of_nonneg_left hv hb])
theorem s2k
    {n : ℕ} (hn : 2 ≤ n) {R K τ : ℝ} (hR : 0 < R) (hK : 0 ≤ K) (hτ : 0 < τ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 4 * r < R ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v : Qa ℝ (Fin n),
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) →
        (∀ x w, g.jd x x w = inner ℝ x w) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        ∀ i : Fin n, ∃ w : aeI D (Metric.ball 0 (2 * r)),
          (∀ φ : aep D (Metric.ball 0 (2 * r)),
            (∫ x, (x i + (toL2 D (Metric.ball 0 (2 * r)) w) x) *
              D.laplacian φ x ∂g.e6) = 0) ∧
          ∀ U : Qa ℝ (Fin n) → ℝ,
            Qo ℝ ∞ U (Metric.ball 0 (2 * r)) →
            (U =ᵐ[g.e6.restrict (Metric.ball 0 (2 * r))]
              fun x => x i + (toL2 D (Metric.ball 0 (2 * r)) w) x) →
            ∀ z ∈ Metric.ball 0 (r / 2),
              ‖fderiv ℝ U z - EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ τ := by
  let : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  let a : ℝ := 1 / 4
  let b : ℝ := 9 / 4
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by norm_num [b]
  obtain ⟨C, hC, aJx⟩ := s13 hn ha hb.le hK
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  let V₀ := (2 : ℝ) ^ n * volume.real (Metric.ball (0 : Qa ℝ (Fin n)) 1)
  let d := b / Real.sqrt (a ^ n)
  let P₀ := Real.sqrt (b ^ n) * d
  let W₀ := (P₀ + 1) * d * V₀
  let t := 5 * (K + 1)
  let σ := 10 * ((n : ℝ) + 1) * (K + 1)
  let A := 2 * b * C * 8 * (n : ℝ) * d * W₀
  let B := 2 * b * (C * V₀ * (2 * t ^ 2 + σ ^ 2) + t ^ 2)
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hV₀ : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  have hW₀ : 0 ≤ W₀ := by dsimp only [W₀]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have s2l : ∀ᶠ e : ℝ in 𝓝 0, A * e ^ 2 < τ ^ 2 / 4 := by
    have hc : Continuous (fun e : ℝ => A * e ^ 2) := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp; positivity)
  obtain ⟨e₀, he₀, eJu⟩ := Metric.eventually_nhds_iff.mp s2l
  let ε := e₀ / 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have au7 : A * ε ^ 2 ≤ τ ^ 2 / 4 := (eJu (y := ε) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hε] using
      (show ε < e₀ by dsimp only [ε]; linarith))).le
  obtain ⟨δ, hδ, a2B⟩ :=
    s1f (n := n) hε
  let θ := min 1 (δ / 3)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have bBK : θ ≤ 1 := min_le_left _ _
  have hθδ : θ * (2 + θ) ≤ δ := by
    have s2m := min_le_right (1 : ℝ) (δ / 3)
    change θ ≤ δ / 3 at s2m
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr bBK)]
  have iJ : ∀ᶠ u : ℝ in 𝓝 0,
      36 * K * u ^ 2 < θ ∧ B * u ^ 4 < τ ^ 2 / 4 := by
    have hc : Continuous (fun u : ℝ => 36 * K * u ^ 2) := by fun_prop
    have hd' : Continuous (fun u : ℝ => B * u ^ 4) := by fun_prop
    exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hθ)).and
      (hd'.continuousAt.eventually_lt continuousAt_const (by simp; positivity))
  obtain ⟨r₀, hr₀, s2n⟩ := Metric.eventually_nhds_iff.mp iJ
  let r := min (R / 8) (min (1 / 4) (r₀ / 2))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrR : r ≤ R / 8 := min_le_left _ _
  have n0z : r ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have cru : r < r₀ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  obtain ⟨hrθ, azm⟩ := s2n (y := r) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hr] using cru)
  have n0A : 4 * r < R := by linarith
  have hr1 : r ≤ 1 := by linarith
  refine ⟨r, hr, n0z, n0A, fun g D hell afr kq i => ?_⟩
  have hsub : Metric.ball (0 : Qa ℝ (Fin n)) (4 * r) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball n0A.le
  have eot : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have d7 (x) (hx : x ∈ Metric.ball 0 R) (v : Qa ℝ (Fin n)) :
      g.cV x v ≤ (3 / 2 : ℝ) * ‖v‖ := by
    have h := Real.sqrt_le_sqrt (hell x hx v).2
    change Real.sqrt (g.inner x v v) ≤ Real.sqrt ((9 / 4 : ℝ) * ‖v‖ ^ 2) at h
    simpa only [RiemannianMetric.cV, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9 / 4),
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 9), Real.sqrt_sq (norm_nonneg v),
      show Real.sqrt (9 : ℝ) = 3 by norm_num,
      show Real.sqrt (4 : ℝ) = 2 by norm_num] using h
  obtain ⟨T, hT, -, fFr, kPp, cYL, n0B⟩ :=
    nZJ D afr hK (by norm_num : (0 : ℝ) ≤ 3 / 2)
      kq d7
  have kOS (x) (hx : x ∈ Metric.ball 0 (4 * r))
      (v : Qa ℝ (Fin n)) : ‖(T x).inverse v - v‖ ≤ θ * ‖v‖ := by
    have hxnorm : ‖x‖ ≤ 4 * r := le_of_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)
    calc
      _ ≤ K * (3 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 * ‖v‖ := n0B x (hsub hx) v
      _ ≤ K * (3 / 2 : ℝ) ^ 2 * (4 * r) ^ 2 * ‖v‖ := by gcongr
      _ = (36 * K * r ^ 2) * ‖v‖ := by ring
      _ ≤ θ * ‖v‖ := mul_le_mul_of_nonneg_right hrθ.le (norm_nonneg v)
  have lZ (x) (hx : x ∈ Metric.ball 0 (4 * r)) :
      ‖a7y g x - ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))‖ ≤ ε := by
    apply (a2B g x ?_).le
    intro v
    exact (nZP x (fFr x) (kPp x)
      hθ.le (kOS x hx) v).trans
      (mul_le_mul_of_nonneg_right hθδ (sq_nonneg _))
  have d3t := s0U D
    (show 0 < 4 * r by positivity) ha hb hε.le (fun x hx => hell x (hsub hx)) lZ i
  rw [show 4 * r / 2 = 2 * r by ring] at d3t
  obtain ⟨w, aaj, -, dMr⟩ := d3t
  have hvol : volume.real (Metric.ball (0 : Qa ℝ (Fin n)) (2 * r)) = V₀ * r ^ n := by
    rw [Measure.real_def, Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 2 * r),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace_fin, mul_pow, V₀, Measure.real_def]
    ring
  have hw : ‖w‖ ^ 2 ≤ W₀ * ε ^ 2 * r ^ n := by
    calc
      _ ≤ (Real.sqrt (b ^ n) * (4 * r) ^ 2 * b / Real.sqrt (a ^ n) + 1) *
          ((b / Real.sqrt (a ^ n)) * ε ^ 2 *
            volume.real (Metric.ball (0 : Qa ℝ (Fin n)) (2 * r))) := dMr
      _ ≤ (P₀ + 1) * (d * ε ^ 2 *
          volume.real (Metric.ball (0 : Qa ℝ (Fin n)) (2 * r))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hrad : (4 * r) ^ 2 ≤ 1 := by nlinarith only [hr, n0z]
        have h := mul_le_mul_of_nonneg_left hrad hP₀
        convert add_le_add_right h 1 using 1 <;> dsimp only [P₀, d] <;> ring
      _ = W₀ * ε ^ 2 * r ^ n := by rw [hvol]; dsimp only [W₀]; ring
  refine ⟨w, aaj, fun U hUs hU z hz => ?_⟩
  have hΩR : Metric.ball (0 : Qa ℝ (Fin n)) (2 * r) ⊆ Metric.ball 0 R :=
    Metric.ball_subset_ball (by linarith)
  have ai3 : ∀ x ∈ Metric.ball 0 (2 * r), D.laplacian U x = 0 := by
    apply ji7 Metric.isOpen_ball
      (contMDiffOn_iff_contDiffOn.mpr hUs)
    intro φ
    have heq := e9R Metric.isOpen_ball hU
      ((D.cyq φ).trans φ.support_subset)
    calc
      _ = ∫ x, (x i + (toL2 D (Metric.ball 0 (2 * r)) w) x) *
          D.laplacian φ x ∂g.e6 := by simpa only [mul_comm] using heq
      _ = 0 := aaj φ
  let S := Metric.closedBall z (r / 2)
  have hS : Qg S := isCompact_closedBall _ _
  have hSr : S ⊆ Metric.ball (0 : Qa ℝ (Fin n)) r := by
    intro x hx
    have hdist := dist_triangle x z 0
    have hx' := Metric.mem_closedBall.mp hx
    have hz' := Metric.mem_ball.mp hz
    apply Metric.mem_ball.mpr
    linarith
  have hrΩ : Metric.ball (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.ball_subset_ball (by linarith)
  have hSΩ := hSr.trans hrΩ
  have hclosed : Metric.closedBall (0 : Qa ℝ (Fin n)) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have n0C : volume.real S ≤ V₀ * r ^ n := by
    rw [← hvol]
    exact measureReal_mono hSΩ measure_ball_lt_top.ne
  let q := EuclideanSpace.proj (𝕜 := ℝ) i
  have bn1 : (fun x => U x - q x) =ᵐ[g.e6.restrict (Metric.ball 0 (2 * r))]
      (toL2 D (Metric.ball 0 (2 * r)) w : Qa ℝ (Fin n) → ℝ) := by
    filter_upwards [hU] with x hx
    simp only [q, EuclideanSpace.coe_proj, hx, add_sub_cancel_left]
  have zQ := s1K ha hb.le D hell
    Metric.isOpen_ball hΩR (isCompact_closedBall (0 : Qa ℝ (Fin n)) (2 * r))
    Metric.ball_subset_closedBall hS hSΩ w (hUs.sub q.contDiff.contDiffOn) bn1
  have cOK : (∫ x in S, ‖fderiv ℝ (fun y => U y - q y) x‖ ^ 2) ≤
      (n : ℝ) * d * W₀ * ε ^ 2 * r ^ n := by
    exact zQ.trans (by
      change (n : ℝ) * d * ‖w‖ ^ 2 ≤ _
      calc
        _ ≤ (n : ℝ) * d * (W₀ * ε ^ 2 * r ^ n) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
        _ = _ := by ring)
  let X : Qa ℝ (Fin n) → Qa ℝ (Fin n) :=
    fun x => T x (EuclideanSpace.basisFun (Fin n) ℝ i)
  have hX : Qt ℝ ∞ X := hT.clm_apply contDiff_const
  have hXB (x) (_hx : x ∈ Metric.ball 0 r) : g.cV x (X x) ≤ 1 := by
    dsimp only [RiemannianMetric.cV, X]
    rw [kPp, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    norm_num
  have aZq (x) (hx : x ∈ Metric.ball 0 r) :
      g.cV x ((show EuclideanSpace ℝ (Fin n) from D.gradient q x) - X x) ≤ t * r ^ 2 := by
    have hxnorm : ‖x‖ ≤ r := le_of_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hc (v : Qa ℝ (Fin n)) :
        ‖(T x).inverse v - v‖ ≤ ((9 / 4 : ℝ) * K * r ^ 2) * ‖v‖ := by
      calc
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * ‖x‖ ^ 2 * ‖v‖ := n0B x (eot hx) v
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * r ^ 2 * ‖v‖ := by gcongr
        _ = _ := by ring
    have h := nZQ D x (fFr x) (kPp x) ha
      (by positivity : 0 ≤ (9 / 4 : ℝ) * K * r ^ 2)
      (fun v => (hell x (eot hx) v).1) hc i
    change g.cV x ((show EuclideanSpace ℝ (Fin n) from D.gradient q x) - X x) ≤ _ at h
    apply h.trans
    norm_num [a, Real.sqrt_div] at ⊢
    dsimp only [t]
    nlinarith only [hK, sq_nonneg r, mul_nonneg hK (sq_nonneg r)]
  let s := σ * r ^ 2
  have hs : 0 < s := by dsimp only [s]; positivity
  have jg : r ^ 2 * (n : ℝ) * K * 1 ≤ s := by
    have hnk : (n : ℝ) * K ≤ σ := by
      dsimp only [σ]
      nlinarith only [hn0, hK, mul_nonneg hn0 hK]
    simpa only [s, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_right hnk (sq_nonneg r)
  have hXE (x) (hx : x ∈ Metric.ball 0 r) :
      (∑ j, g.inner x (D.connection X x (g.orthonormalBasis x j))
        (D.connection X x (g.orthonormalBasis x j))) ≤ (s / r) ^ 2 := by
    have hxnorm : ‖x‖ ≤ r := le_of_lt (by
      simpa only [Metric.mem_ball, dist_zero_right] using hx)
    have hdir (v : Qa ℝ (Fin n)) :
        g.cV x (D.connection X x v) ≤ (3 * (K + 1) * r) * ‖v‖ := by
      have h := cYL x (eot hx) (EuclideanSpace.basisFun (Fin n) ℝ i) v
      simp only [OrthonormalBasis.norm_eq_one, mul_one] at h
      calc
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * ‖x‖ * ‖v‖ := h
        _ ≤ K * (3 / 2 : ℝ) ^ 2 * r * ‖v‖ := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by nlinarith only [hr, hK, mul_nonneg hK hr.le]) (norm_nonneg v)
    have h := D.nZR X x ha
      (fun v => (hell x (eot hx) v).1) hdir
    apply h.trans
    have hdim : 36 * (n : ℝ) ≤ 100 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [hn0, sq_nonneg (n : ℝ)]
    have hratio : s / r = 10 * ((n : ℝ) + 1) * (K + 1) * r := by
      dsimp only [s, σ]
      field_simp
    rw [hratio]
    dsimp only [a]
    convert mul_le_mul_of_nonneg_right hdim (sq_nonneg ((K + 1) * r)) using 1 <;>
      ring
  obtain ⟨F, hF, -, hFf⟩ := Poincare.acI.Interior.cYK
    (isCompact_closedBall (0 : Qa ℝ (Fin n)) r) Metric.isOpen_ball hclosed hUs
  have oR (x) (hx : x ∈ Metric.closedBall 0 r) : D.gradient F x = D.gradient U x := by
    simp only [aO.gradient, Poincare.aMc (hFf x hx)]
  have hFq (x) (hx : x ∈ S) :
      fderiv ℝ (fun y => F y - q y) x = fderiv ℝ (fun y => U y - q y) x :=
    ((hFf x (Metric.ball_subset_closedBall (hSr hx))).sub Filter.EventuallyEq.rfl).fderiv_eq
  have hI := D.s2q hF q.contDiff hX hS ha
    (fun x hx v => (hell x (eot (hSr hx)) v).1)
    (fun x hx => aZq x (hSr hx))
  have hIF : (∫ x in S, g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient F x) - X x)
      ((show EuclideanSpace ℝ (Fin n) from D.gradient F x) - X x)) =
      ∫ x in S, g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x)
        ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x) := by
    apply setIntegral_congr_fun hS.measurableSet
    intro x hx
    dsimp only
    rw [oR x (Metric.ball_subset_closedBall (hSr hx))]
  have hDF : (∫ x in S, ‖fderiv ℝ (fun y => F y - q y) x‖ ^ 2) =
      ∫ x in S, ‖fderiv ℝ (fun y => U y - q y) x‖ ^ 2 := by
    apply setIntegral_congr_fun hS.measurableSet
    intro x hx
    dsimp only
    rw [hFq x hx]
  rw [hIF, hDF] at hI
  have hI' : (∫ x in S, g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x)
      ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x)) ≤
      8 * ((n : ℝ) * d * W₀ * ε ^ 2 * r ^ n) +
        2 * (t * r ^ 2) ^ 2 * (V₀ * r ^ n) := by
    have h := hI.trans (add_le_add
      (mul_le_mul_of_nonneg_left cOK (by positivity))
      (mul_le_mul_of_nonneg_left n0C (by positivity)))
    simpa only [a, show (2 : ℝ) / (1 / 4) = 8 by norm_num, Measure.real_def] using h
  have hm := aJx (2 * r) r hr hr1 hclosed g D
    (fun x hx => hell x (eot hx)) (fun x hx => kq x (eot hx)) z hSr
    U X hUs hX ai3 1 s hs jg hXB hXE
  dsimp only at hm
  let Z := 8 * (n : ℝ) * d * W₀ * ε ^ 2 + V₀ * (2 * t ^ 2 + σ ^ 2) * r ^ 4
  have ajC : (∫ x in S, g.inner x ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x)
      ((show EuclideanSpace ℝ (Fin n) from D.gradient U x) - X x)) + volume.real S * s ^ 2 ≤
      Z * r ^ n := by
    calc
      _ ≤ 8 * ((n : ℝ) * d * W₀ * ε ^ 2 * r ^ n) +
          2 * (t * r ^ 2) ^ 2 * (V₀ * r ^ n) + (V₀ * r ^ n) * s ^ 2 :=
        add_le_add hI' (mul_le_mul_of_nonneg_right n0C (sq_nonneg s))
      _ = _ := by dsimp only [Z, s]; ring
  have hQ : g.inner z ((show EuclideanSpace ℝ (Fin n) from D.gradient U z) - X z)
      ((show EuclideanSpace ℝ (Fin n) from D.gradient U z) - X z) ≤ C * Z := by
    have h := hm.trans (mul_le_mul_of_nonneg_left ajC (by positivity))
    rw [Real.rpow_neg hr.le, Real.rpow_natCast] at h
    have hcancel : C * (r ^ n)⁻¹ * (Z * r ^ n) = C * Z := by
      field_simp
    rw [hcancel] at h
    nlinarith only [h, sq_nonneg s]
  have hzS : z ∈ S := Metric.mem_closedBall_self (by positivity)
  have hzΩ := hSΩ hzS
  have hdiff := s2j D
    ((hUs.contDiffAt (Metric.isOpen_ball.mem_nhds hzΩ)).differentiableAt (by simp)) q
    (X z) hb.le (fun v => (hell z (eot (hSr hzS)) v).2) (aZq z (hSr hzS))
  have hsq : ‖fderiv ℝ U z - q‖ ^ 2 ≤ τ ^ 2 := by
    calc
      _ ≤ 2 * b * (g.inner z ((show EuclideanSpace ℝ (Fin n) from D.gradient U z) - X z)
          ((show EuclideanSpace ℝ (Fin n) from D.gradient U z) - X z) + (t * r ^ 2) ^ 2) := hdiff
      _ ≤ 2 * b * (C * Z + (t * r ^ 2) ^ 2) := by gcongr
      _ = A * ε ^ 2 + B * r ^ 4 := by dsimp only [A, B, Z]; ring
      _ ≤ τ ^ 2 := by nlinarith only [au7, azm.le, sq_nonneg τ]
  exact (sq_le_sq₀ (norm_nonneg _) hτ.le).mp hsq
end PoincareMT.atf
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tow (g : RiemannianMetric n M) (hc : mC g)
    (p q : M) {r : ℝ} (hr : 0 < r) (hq : q ∈ g.ball p r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ (Ioo (-ε) (1 + ε)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ g.ball p r) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = (g.edist p q).toReal ^ 2) := by
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.cro p q hr
      (g.aLd hc p r) hq
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 p (by
    simpa only [hγ0] using mem_extChartAt_source p)).1
  have hC0 : g.cV p (deriv (fun s ↦ extChartAt (𝓡 n) p (γ s)) 0) = C := by
    simpa only [bHH, cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCL : (C : ℝ) = (g.edist p q).toReal := by
    have h := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ (C : ℝ) from C.2)] using
      congrArg ENNReal.toReal h
  refine ⟨ε, hε, γ, (fun s hs ↦
    (Conjugate.Realization.aVh hγ hs).contMDiffWithinAt),
      hγ0, hγ1, ?_, ?_⟩
  · intro s hs
    have hd := hmin 0 (by simp) s hs
    rw [hγ0, zero_sub, abs_neg, abs_of_nonneg hs.1] at hd
    change g.edist p (γ s) < ENNReal.ofReal r
    rw [hd]
    apply lt_of_le_of_lt _ hq
    exact mul_le_of_le_one_left' (by simpa using ENNReal.ofReal_le_ofReal hs.2)
  · intro s hs
    have hnonneg : 0 ≤ g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) := by
      by_cases hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1 = 0
      · simp [hz]
      · exact (g.pos (γ s) _ hz).le
    have hsq := congrArg (fun a : ℝ ↦ a ^ 2) (hC s (hI hs))
    rw [cV, Real.sq_sqrt hnonneg, hCL] at hsq
    exact hsq
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qk M] [Qr M] [T3Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
omit [NeZero n] in
theorem kTA (hΩ : IsOpen Ω) {F G : M →ᵇ ℝ}
    (hae : (F : M → ℝ) =ᵐ[g.e6.restrict Ω] G)
    (hF : ∀ x ∉ Ω, F x = 0) (hG : ∀ x ∉ Ω, G x = 0) : F = G := by
  let : g.e6.IsOpenPosMeasure := b9a
  have h := Measure.eqOn_open_of_ae_eq hae hΩ F.continuous.continuousOn
    G.continuous.continuousOn
  ext x
  by_cases hx : x ∈ Ω
  · exact h hx
  · rw [hF x hx, hG x hx]
omit [NeZero n] in
private theorem kTB
    [IsFiniteMeasure (g.e6.restrict Ω)] (hΩ : IsOpen Ω)
    {F G : M →ᵇ ℝ}
    (h : BoundedContinuousFunction.toLp 2 (g.e6.restrict Ω) ℝ F =
      BoundedContinuousFunction.toLp 2 (g.e6.restrict Ω) ℝ G)
    (hF : ∀ x ∉ Ω, F x = 0) (hG : ∀ x ∉ Ω, G x = 0) : F = G := by
  apply kTA (g := g) hΩ _ hF hG
  exact (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ F).symm.trans
    ((Filter.EventuallyEq.of_eq (congrArg (fun v : Lp ℝ 2
      (g.e6.restrict Ω) => (v : M → ℝ)) h)).trans
      (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ G))
theorem jnb (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ T : Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ),
      ∀ f : Lp ℝ 2 (g.e6.restrict Ω),
        (T f : M → ℝ) =ᵐ[g.e6.restrict Ω]
          (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
            S.isOpen S.isCompact_closure k t f : M → ℝ) ∧
        (∀ x : M, x ∉ Ω → T f x = 0) ∧
        Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (T f : M → ℝ) Ω := by
  classical
  let : IsFiniteMeasure (g.e6.restrict Ω) :=
    isFiniteMeasure_restrict.mpr ((measure_mono subset_closure).trans_lt
      (g.cy3 S.isCompact_closure)).ne
  let P := a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure k t
  have hex (f : Lp ℝ 2 (g.e6.restrict Ω)) :
      ∃ F : M →ᵇ ℝ, (F : M → ℝ) =ᵐ[g.e6.restrict Ω] (P f : M → ℝ) ∧
        (∀ x ∉ Ω, F x = 0) ∧ Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F : M → ℝ) Ω := by
    obtain ⟨F, hFc, hFs, fb1, -, bBY, avB⟩ :=
      tnV D S k t ht f
    obtain ⟨C, hC⟩ := fb1.exists_bound_of_continuous hFc
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup F hFc C hC, ?_, avB, hFs⟩
    have h := toDomainL2_ae (crS D Ω
      (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure k t f)
    rw [toDomainL2_energyHeatSpectralPower D Ω
      (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure k ht] at h
    exact bBY.trans h.symm
  choose F hF using hex
  let J := BoundedContinuousFunction.toLp (E := ℝ) 2 (g.e6.restrict Ω) ℝ
  have hJ (f : Lp ℝ 2 (g.e6.restrict Ω)) : J (F f) = P f := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 2 _ ℝ (F f)).trans (hF f).1
  let T : Lp ℝ 2 (g.e6.restrict Ω) →ₗ[ℝ] (M →ᵇ ℝ) :=
    { toFun := F
      map_add' := by
        intro f h
        apply kTB (g := g) S.isOpen
        · change J (F (f + h)) = J (F f + F h)
          simp only [map_add, hJ]
        · exact (hF (f + h)).2.1
        · intro x hx
          simp [(hF f).2.1 x hx, (hF h).2.1 x hx]
      map_smul' := by
        intro c f
        apply kTB (g := g) S.isOpen
        · change J (F (c • f)) = J (c • F f)
          simp only [map_smul, hJ]
        · exact (hF (c • f)).2.1
        · intro x hx
          simp [(hF f).2.1 x hx] }
  have hTc : Qx T := by
    apply T.continuous_of_seq_closed_graph
    intro u f G hu hG
    have dli : Tendsto (fun i => J (T (u i))) atTop (𝓝 (J G)) :=
      (J.continuous.tendsto G).comp hG
    have kTC : Tendsto (fun i => J (T (u i))) atTop (𝓝 (P f)) := by
      have heq : (fun i => J (T (u i))) = P ∘ u := funext fun i => hJ (u i)
      rw [heq]
      exact (P.continuous.tendsto f).comp hu
    apply kTB (g := g) S.isOpen
    · change J G = J (T f)
      rw [show J (T f) = P f from hJ f]
      exact tendsto_nhds_unique dli kTC
    · intro x hx
      have heval : Tendsto (fun i => T (u i) x) atTop (𝓝 (G x)) :=
        ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto G).comp hG
      have gp9 : (fun i => T (u i) x) = fun _ => (0 : ℝ) :=
        funext fun i => (hF (u i)).2.1 x hx
      rw [gp9] at heval
      exact tendsto_nhds_unique heval tendsto_const_nhds
    · exact (hF f).2.1
  exact ⟨⟨T, hTc⟩, hF⟩
variable (D : aO g) (S : Poincare.Manifold.auB n Ω)
def av1 (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ) :=
  (jnb D S k t ht).choose
theorem eo1 (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (av1 D S k t ht f : M → ℝ) =ᵐ[g.e6.restrict Ω]
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t f : M → ℝ) :=
  ((jnb D S k t ht).choose_spec f).1
theorem eKj (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (x : M) (hx : x ∉ Ω) :
    av1 D S k t ht f x = 0 :=
  ((jnb D S k t ht).choose_spec f).2.1 x hx
theorem fbT (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    Qf (𝓡 n) 𝓘(ℝ, ℝ) ∞ (av1 D S k t ht f : M → ℝ) Ω :=
  ((jnb D S k t ht).choose_spec f).2.2
theorem kTx (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) (F : M →ᵇ ℝ)
    (hae : (F : M → ℝ) =ᵐ[g.e6.restrict Ω]
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k t f : M → ℝ))
    (hzero : ∀ x ∉ Ω, F x = 0) : F = av1 D S k t ht f :=
  kTA S.isOpen (hae.trans (eo1 D S k t ht f).symm)
    hzero (eKj D S k t ht f)
private theorem tnX (k : ℕ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k (s + t) =
    (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k s).comp
      (a2F D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure 0 t) := by
  ext f : 1
  apply (aWc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure).repr.injective
  ext i
  simp only [ContinuousLinearMap.comp_apply,
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k (add_pos hs ht),
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure k hs,
    eKc D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure 0 ht, pow_zero, one_mul, mul_add, Real.exp_add]
  ring
theorem fGF (k : ℕ) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    av1 D S k (s + t) (add_pos hs ht) =
      (av1 D S k s hs).comp
        (bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
          S.isOpen S.isCompact_closure t.toNNReal) := by
  ext f : 1
  symm
  apply kTx D S k (s + t) (add_pos hs ht) f
  · rw [tnX D S k s t hs ht,
      d4K D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure ht]
    exact eo1 D S k s hs _
  · exact eKj D S k s hs _
theorem kTc (k : ℕ) (t : ℝ) (ht : 0 < t) :
    IsCompactOperator (av1 D S k t ht) := by
  have kF : 0 < t / 2 := half_pos ht
  have hfac := fGF D S k (t / 2) (t / 2) kF kF
  simp only [add_halves] at hfac
  rw [hfac]
  exact (tmW D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure (Real.toNNReal_pos.mpr kF)).clm_comp
      (av1 D S k (t / 2) kF)
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
set_option backward.isDefEq.respectTransparency false in
theorem n8w
    {n : ℕ} {M : Type u} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qm M] {g : RiemannianMetric n M}
    (D : aO g) (hn : 0 < n) (hcomplete : mC g)
    {k : ℝ} (hk : 0 ≤ k)
    (m5 : ∀ x (v : Qd (𝓡 n) x), -k * g.inner x v v ≤ D.e4 x v v)
    (O : M) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ω : Set M, IsOpen Ω →
      {z | (g.edist O z).toReal ≤ 15 * R} ⊆ Ω →
      ∀ u : ℝ × M → ℝ,
        Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (Ioi 0 ×ˢ Ω) →
        (∀ t, 0 < t → ∀ x ∈ Ω, 0 < u (t, x)) →
        (∀ t, 0 < t → ∀ x ∈ Ω, Qj (fun s => u (s, x))
          (D.laplacian (fun y => u (t, y)) x) t) →
        ∀ a b : ℝ, 0 < a → a < b → ∀ x y : M,
          (g.edist O x).toReal ≤ R → (g.edist O y).toReal ≤ R →
          u (a, x) ≤ u (b, y) * Real.exp (2 * (n : ℝ) * Real.log (b / a) +
            C * (b - a) + (g.edist x y).toReal ^ 2 / (2 * (b - a))) := by
  obtain ⟨B, hB, hbound⟩ :=
    D.tk9 hn hcomplete hk m5 O
      (show 1 ≤ 3 * R by linarith)
  refine ⟨B / 2, by positivity, ?_⟩
  intro Ω hΩ jmU u hu hpos alz a b ha hab x y hx hy
  have tla : {z | (g.edist O z).toReal ≤ 5 * (3 * R)} ⊆ Ω := by
    intro z hz
    apply jmU
    change (g.edist O z).toReal ≤ 15 * R
    change (g.edist O z).toReal ≤ 5 * (3 * R) at hz
    linarith
  have hxΩ : x ∈ Ω := jmU (show (g.edist O x).toReal ≤ 15 * R by linarith)
  have hyΩ : y ∈ Ω := jmU (show (g.edist O y).toReal ≤ 15 * R by linarith)
  obtain ⟨γ, hγ, hγ0, hγ1, hball, oM⟩ :=
    g.jmT hcomplete O x y hx hy
  have hγΩ : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ Ω := by
    intro s hs
    apply jmU
    change (g.edist O (γ s)).toReal ≤ 15 * R
    linarith [hball s hs]
  let f := fun p : ℝ × M => Real.log (u p)
  have hf : Qf (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ f (Ioi 0 ×ˢ Ω) := by
    intro p hp
    exact (gpY
      (hu.contMDiffAt ((isOpen_Ioi.prod hΩ).mem_nhds hp))
      (hpos p.1 hp.1 p.2 hp.2)).contMDiffWithinAt
  have hlog := D.n8x hΩ hf hγ hγΩ
    (c := 2 * (n : ℝ)) (B := B / 2) (L := (g.edist x y).toReal)
    (fun t ht s hs => ?_) (fun s hs => (oM s (Ioo_subset_Icc_self hs)).le) ha hab
  · rw [hγ0, hγ1] at hlog
    have hh : Real.log (u (a, x)) ≤ Real.log (u (b, y)) +
        (2 * (n : ℝ) * Real.log (b / a) + B / 2 * (b - a) +
          (g.edist x y).toReal ^ 2 / (2 * (b - a))) := by
      dsimp [f] at hlog
      linarith
    have he := Real.exp_le_exp.mpr hh
    rwa [Real.exp_add, Real.exp_log (hpos a ha x hxΩ),
      Real.exp_log (hpos b (ha.trans hab) y hyΩ)] at he
  · have hh := hbound Ω hΩ tla u hu hpos alz t ht (γ s) (hball s hs)
    convert hh using 1
    ring
end PoincareMT.aO
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
namespace PoincareMT.RiemannianMetric
variable {M : Type*} [Qb M] [T3Space M]
  [Qc (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
omit [T3Space M] in
theorem g58 (g : RiemannianMetric 1 M)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)}
    (hv : Qj (fun t => extChartAt (𝓡 1) p (γ t)) v 0) (t : ℝ) :
    g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) γ t 1) = g.cV p v := by
  have hconst := isOpen_univ.is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected
    (fun u hu => (hγ.b8X hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hγ.b8X hu).deriv)
    (mem_univ t) (mem_univ 0)
  exact hconst.trans (by
    simpa only [bHH, cV] using
      hγ.bVJ (mem_univ 0) hp hv)
omit [T3Space M] in
theorem jd5 (g : RiemannianMetric 1 M)
    {γ : ℝ → M} (hγ : g.og γ univ) {t : ℝ}
    {v : Qa ℝ (Fin 1)}
    (hv : Qj (fun u => extChartAt (𝓡 1) (γ t) (γ u)) v t) :
    g.cV (γ t) v =
      g.cV (γ t) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) γ t 1) := by
  have hc := (contMDiffAt_extChartAt' (I := 𝓡 1) (n := ∞)
    (mem_chart_source _ (γ t))).mdifferentiableAt (by simp)
  have heq := congrArg (fun L => L 1)
    (mfderiv_comp t hc ((hγ.contMDiffAt (mem_univ t)).mdifferentiableAt one_ne_zero))
  rw [mfderiv_eq_fderiv] at heq
  change deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t = _ at heq
  rw [hv.deriv] at heq
  change v = (mfderiv (𝓡 1) (𝓡 1) (extChartAt (𝓡 1) (γ t)) (γ t))
    (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) γ t 1) at heq
  have lC := congrArg (fun L => L (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) γ t 1))
    (mfderiv_extChartAt_self (I := 𝓡 1) (x := γ t))
  exact congrArg (g.cV (γ t)) (heq.trans lC)
theorem tjC [Qm M] [NoncompactSpace M]
    (g : RiemannianMetric 1 M) (hc : mC g)
    {γ : ℝ → M} (hγ : g.og γ univ) {p : M} (hp : γ 0 = p)
    {v : Qa ℝ (Fin 1)} (hv0 : v ≠ 0)
    (hv : Qj (fun t => extChartAt (𝓡 1) p (γ t)) v 0) :
    Function.Injective γ := by
  have oM : 0 < g.cV p v := Real.sqrt_pos.mpr (g.pos p v hv0)
  have hnorm (t : ℝ) :
      g.cV (γ t) (deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t) =
        g.cV p v :=
    (jd5 g hγ
      (hγ.aQV (mem_univ t) (γ t) (mem_extChartAt_source _)).1).trans
      (g58 g hγ hp hv t)
  have hne (t : ℝ) : deriv (fun u => extChartAt (𝓡 1) (γ t) (γ u)) t ≠ 0 := by
    intro hz
    have hh := hnorm t
    simp only [hz, cV, map_zero, Real.sqrt_zero] at hh
    exact oM.ne' hh.symm
  intro a b hab
  by_contra dN4
  let va := deriv (fun t => extChartAt (𝓡 1) (γ a) (γ t)) a
  let vb := deriv (fun t => extChartAt (𝓡 1) (γ a) (γ t)) b
  have hva := (hγ.aQV (mem_univ a) (γ a) (mem_extChartAt_source _)).1
  have hvb := (hγ.aQV (mem_univ b) (γ a)
    (by rw [hab]; exact mem_extChartAt_source _)).1
  obtain ⟨c, hcv⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin : Module.finrank ℝ (Qa ℝ (Fin 1)) = 1)
    (hne a) vb
  have cxY : |c| = 1 := by
    have hna : g.cV (γ a) va = g.cV p v := hnorm a
    have hnb : g.cV (γ a) vb = g.cV p v := by
      change Real.sqrt (g.inner (γ a) vb vb) = _
      dsimp only [vb]
      rw [hab]
      exact hnorm b
    rw [← hcv] at hnb
    have hsmul : g.cV (γ a) (c • va) = |c| * g.cV (γ a) va := by
      simp only [cV, map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    rw [hsmul, hna] at hnb
    exact mul_right_cancel₀ oM.ne' (hnb.trans (one_mul _).symm)
  have hleft : g.og (fun t => γ (c * t + a)) univ :=
    fun t _ => hγ.bip c a t (mem_univ _)
  have hright : g.og (fun t => γ (t + b)) univ :=
    fun t _ => hγ.comp_add b t (mem_univ _)
  have cNY : Qj (fun t => extChartAt (𝓡 1) (γ a) (γ (c * t + a)))
      (c • va) 0 := by
    have hd : Qj (fun t => extChartAt (𝓡 1) (γ a) (γ t)) va (c * 0 + a) := by
      simpa only [mul_zero, zero_add] using hva
    simpa only [Function.comp_def, id_eq, mul_one] using!
      hd.scomp 0 (((hasDerivAt_id (0 : ℝ)).const_mul c).add_const a)
  have cqI : Qj (fun t => extChartAt (𝓡 1) (γ a) (γ (t + b))) vb 0 := by
    have hd : Qj (fun t => extChartAt (𝓡 1) (γ a) (γ t)) vb (0 + b) := by
      simpa only [zero_add] using hvb
    simpa only [Function.comp_def, id_eq, one_smul] using!
      hd.scomp 0 ((hasDerivAt_id (0 : ℝ)).add_const b)
  have hall (t : ℝ) : γ (c * t + a) = γ (t + b) :=
    (hleft.b4f hright
      (convex_univ : Convex ℝ (univ : Set ℝ)).isPreconnected (mem_univ 0) (γ a)
      (by simpa only [mul_zero, zero_add] using mem_extChartAt_source (I := 𝓡 1) (γ a))
      (by simpa only [mul_zero, zero_add] using hab)
      (cNY.deriv.trans (hcv.trans cqI.deriv.symm)) t (mem_univ t)).self_of_nhds
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp cxY with hc1 | hcm
  · have aDY : Function.Periodic γ (b - a) := by
      intro t
      have hh := hall (t - a)
      rw [hc1, one_mul] at hh
      convert hh.symm using 1 <;> congr 1 <;> ring
    have hcompact := aDY.compact_of_continuous (sub_ne_zero.mpr (Ne.symm dN4))
      (contMDiffOn_univ.mp hγ.contMDiffOn).continuous
    rw [Set.range_eq_univ.mpr (g.jd6 hc hγ hp hv0 hv)] at hcompact
    exact noncompact_univ M hcompact
  · let t := (a - b) / 2
    let s := (a + b) / 2
    have hts : c * t + a = s := by dsimp [t, s]; rw [hcm]; ring
    have hts' : t + b = s := by dsimp [t, s]; ring
    let w := deriv (fun u => extChartAt (𝓡 1) (γ s) (γ u)) s
    have hd := (hγ.aQV (mem_univ s) (γ s) (mem_extChartAt_source _)).1
    have hdL : Qj (fun u => extChartAt (𝓡 1) (γ s) (γ (c * u + a)))
        (c • w) t := by
      have hd' : Qj (fun u => extChartAt (𝓡 1) (γ s) (γ u)) w (c * t + a) := by
        simpa only [hts] using hd
      simpa only [Function.comp_def, id_eq, mul_one] using!
        hd'.scomp t (((hasDerivAt_id t).const_mul c).add_const a)
    have hdR : Qj (fun u => extChartAt (𝓡 1) (γ s) (γ (u + b))) w t := by
      have hd' : Qj (fun u => extChartAt (𝓡 1) (γ s) (γ u)) w (t + b) := by
        simpa only [hts'] using hd
      simpa only [Function.comp_def, id_eq, one_smul] using!
        hd'.scomp t ((hasDerivAt_id t).add_const b)
    have hzero : c • w = w := hdL.unique
      (hdR.congr_of_eventuallyEq (Eventually.of_forall (fun u => congrArg _ (hall u))))
    rw [hcm, neg_one_smul] at hzero
    have hzero' : w + w = 0 := by
      calc
        w + w = (-w) + w := by rw [hzero]
        _ = 0 := neg_add_cancel w
    have htwo : (2 : ℝ) • w = 0 := by simpa only [two_smul] using hzero'
    exact hne s ((smul_eq_zero.mp htwo).resolve_left (by norm_num))
theorem tjD [Qm M] [NoncompactSpace M]
    (g : RiemannianMetric 1 M) (hc : mC g)
    (p : M) (v : Qa ℝ (Fin 1)) (hv : v ≠ 0) :
    ∃ γ : ℝ → M, Qq 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ ∧
      Function.Bijective γ ∧ g.og γ univ ∧ γ 0 = p ∧
      Qj (fun t => extChartAt (𝓡 1) p (γ t)) v 0 := by
  obtain ⟨γ, hγ, hp, hd⟩ := g.nL5 hc p v
  exact ⟨γ, jd7 hγ,
    ⟨g.tjC hc hγ hp hv hd,
      g.jd6 hc hγ hp hv hd⟩, hγ, hp, hd⟩
end PoincareMT.RiemannianMetric
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Topology NNReal
namespace PoincareMT
noncomputable def eH2 {E : Type*} (beta : ℝ → E) (a b : ℝ → ℝ)
    (z : aW) : E :=
  beta (q6.cko a b (2 * ‖z‖ - 1, cez z))
theorem kJ9 {E : Type*} {beta : ℝ → E} {a b : ℝ → ℝ}
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic
      (fun t => beta (q6.cko a b (u, t))) acA)
    {z : aW} (hz : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1) {t : ℝ}
    (ht : ‖z‖ • Proofs.lT.lO t = z) :
    eH2 beta a b z =
      beta (q6.cko a b (2 * ‖z‖ - 1, t)) := by
  have hn : ‖z‖ ≠ 0 := ne_of_gt (by linarith [hz.1])
  have heq : Proofs.lT.lO (cez z) = Proofs.lT.lO t := by
    have h := congrArg (fun w : aW => ‖z‖⁻¹ • w)
      ((fDG z).trans ht.symm)
    simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using h
  exact kKa
    (hp (2 * ‖z‖ - 1) ⟨by linarith [hz.1], by linarith [hz.2]⟩) heq
theorem nRF {E : Type*} {beta : ℝ → E} {a b : ℝ → ℝ}
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic
      (fun t => beta (q6.cko a b (u, t))) acA) (t : ℝ) :
    eH2 beta a b ((1 / 2 : ℝ) • Proofs.lT.lO t) = beta (a t) ∧
      eH2 beta a b (Proofs.lT.lO t) = beta (b t) := by
  have hn : ‖(1 / 2 : ℝ) • Proofs.lT.lO t‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Proofs.lT.amC, mul_one]
  constructor
  · have h := kJ9 hp (z := (1 / 2 : ℝ) • Proofs.lT.lO t)
      (by rw [hn]; norm_num) (by rw [hn])
    norm_num [hn, q6.cko] at h
    exact h
  · have h := kJ9 hp (z := Proofs.lT.lO t)
      (by rw [Proofs.lT.amC]; norm_num)
      (by rw [Proofs.lT.amC, one_smul])
    norm_num [Proofs.lT.amC, q6.cko] at h
    exact h
theorem nRT {E : Type*} {beta : ℝ → E} {a b : ℝ → ℝ}
    {A B : ℝ≥0} (ha : LipschitzWith A a) (hb : LipschitzWith B b)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic
      (fun t => beta (q6.cko a b (u, t))) acA)
    {z : aW} (hz : z ≠ 0) :
    ∃ (theta : aW → ℝ) (K : ℝ≥0) (U : Set aW), U ∈ 𝓝 z ∧
      LipschitzOnWith K (fun w =>
        q6.cko a b (2 * ‖w‖ - 1, theta w)) U ∧
      ∀ w : aW, 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 →
        eH2 beta a b w =
          beta (q6.cko a b (2 * ‖w‖ - 1, theta w)) := by
  obtain ⟨theta, lX, aA8⟩ := g8p hz
  let p : aW → ℝ × ℝ := fun w => (2 * ‖w‖ - 1, theta w)
  have hnorm : Qh ℝ 1 (norm : aW → ℝ) z := contDiffAt_norm ℝ hz
  have hpair : Qh ℝ 1 p z :=
    ((contDiffAt_const.mul hnorm).sub contDiffAt_const).prodMk lX
  obtain ⟨C, V, hV, hCV⟩ := hpair.exists_lipschitzOnWith
  obtain ⟨D, W, hW, hDW⟩ := q6.sG9 ha hb (p z)
  refine ⟨theta, D * C, V ∩ p ⁻¹' W,
    inter_mem hV (hpair.continuousAt hW), ?_, ?_⟩
  · exact hDW.comp (hCV.mono inter_subset_left) (fun _ hx => hx.2)
  · intro w hw
    exact kJ9 hp hw (aA8 w)
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT
theorem nRm
    {M : Type u} [Qb M] [T2Space M]
    [Qc lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (hcompact : Qg (univ : Set M)) :
    ∃ (C : ℝ × (M × M) → M) (U : Set (M × M)) (B : ℝ),
      IsOpen U ∧ diagonal M ⊆ U ∧ 0 ≤ B ∧
      (∀ p q, C (0, p, q) = q) ∧
      (∀ v ∈ U, C (1, v) = v.1) ∧
      (∀ t p, C (t, p, p) = p) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U,
        Ql (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v : Qd (𝓡 3) x.2.1,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, v, 0)) ≤
            B * g.cV x.2.1 v) ∧
      (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ U, ∀ v : Qd (𝓡 3) x.2.2,
        g.cV (C x)
          (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, 0, v)) ≤
            B * g.cV x.2.2 v) ∧
      ∀ epsilon : ℝ, 0 < epsilon → ∃ delta : ℝ, 0 < delta ∧
        ∀ p q, g.edist p q < ENNReal.ofReal delta → (p, q) ∈ U ∧
          ∀ t ∈ Icc (0 : ℝ) 1, g.cV (C (t, p, q))
            (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C (t, p, q)
              (1, 0, 0)) < epsilon := by
  let : CompactSpace M := isCompact_univ_iff.mp hcompact
  obtain ⟨C, U, hU, hdiag, h0, h1, hfix, hC⟩ :=
    Proofs.lT.eHW (𝓡 3) hcompact 1
  obtain ⟨L, hL, fDE, hLU⟩ := exists_compact_between isCompact_diagonal hU hdiag
  have hCL : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ L,
      Ql (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x :=
    fun x hx => hC x ⟨hx.1, hLU hx.2⟩
  obtain ⟨B, hB, hp, hq⟩ := sGP g hcompact C hL hCL
  have hCV : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ interior L,
      Ql (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C x :=
    fun x hx => hCL x ⟨hx.1, interior_subset hx.2⟩
  refine ⟨C, interior L, B, isOpen_interior, fDE, hB, h0,
    (fun v hv => h1 v (hLU (interior_subset hv))), hfix, hCV,
    (fun x hx => hp x ⟨hx.1, interior_subset hx.2⟩),
    (fun x hx => hq x ⟨hx.1, interior_subset hx.2⟩), ?_⟩
  intro epsilon hepsilon
  obtain ⟨V, hV, sGQ, hVL, htime⟩ := sGR g hcompact C
    isOpen_interior fDE hfix hCV hepsilon
  obtain ⟨delta, hdelta, aqI⟩ := Proofs.lT.g8k g hcompact
    hV (fun p => sGQ (show (p, p) ∈ diagonal M from rfl))
  refine ⟨delta, hdelta, ?_⟩
  intro p q hpq
  have nRN := aqI p q hpq
  exact ⟨hVL nRN, fun t ht => htime (t, p, q) ⟨ht, nRN⟩⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qc lQ M] [Qe (𝓡 3) ∞ M]
noncomputable def b4u (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M)) (z : aW) : M :=
  C (1 - ay0 ‖z‖, γ₁.extension (aCW z),
    γ₀.extension (aCW z))
theorem sF8 (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M)) (h0 : ∀ p q, C (0, p, q) = q)
    {z : aW} (hz : ‖z‖ ≤ 1 / 2) :
    b4u C γ₀ γ₁ z = γ₀.extension (aCW z) := by
  rw [b4u, jgz (norm_nonneg z) hz, sub_self, h0]
theorem nRq (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M))
    (h1 : ∀ z : q9, C (1, γ₁ z, γ₀ z) = γ₁ z) (z : q9) :
    b4u C γ₀ γ₁ z = γ₁ z := by
  rw [b4u, z.property, jgA, sub_zero,
    cYc z.property, γ₀.boundary, γ₁.boundary, h1]
theorem nRr (C : ℝ × (M × M) → M)
    (γ₀ γ₁ : yW (M := M))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : q9,
      Ql (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) 1 C (t, γ₁ z, γ₀ z))
    {z : aW} (hz : z ≠ 0) : Ql (𝓡 2) (𝓡 3) 1 (b4u C γ₀ γ₁) z := by
  let q : q9 := ⟨aCW z, dj2 hz⟩
  have ht : 1 - ay0 ‖z‖ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h0, h1⟩ := d3l ‖z‖
    exact ⟨sub_nonneg.mpr h1, by linarith⟩
  have htime : Ql (𝓡 2) 𝓘(ℝ, ℝ) 1
      (fun w : aW => 1 - ay0 ‖w‖) z :=
    ((contDiffAt_const.sub (eHX.contDiffAt.comp z
      (contDiffAt_norm ℝ hz))).of_le (by simp)).contMDiffAt
  have anc := htime.prodMk
    ((gl7 γ₁ hz).prodMk (gl7 γ₀ hz))
  exact (hC _ ht q).comp_of_eq anc (by
    change (1 - ay0 ‖z‖, γ₁.extension q.val, γ₀.extension q.val) = _
    rw [γ₀.boundary, γ₁.boundary])
theorem nRs (g : RiemannianMetric 3 M)
    {γ₀ γ₁ : yW (M := M)} (D : aok g γ₀)
    (hD : ∀ z : q9, D.map z = γ₀ z)
    (C : ℝ × (M × M) → M) (h0 : ∀ p q, C (0, p, q) = q)
    {rho : ℝ} (jD : 0 < rho) (eHY : rho ≤ 1 / 2)
    {z : aW} (hz : ‖z‖ = rho) :
    D.map (rho⁻¹ • z) = b4u C γ₀ γ₁ z := by
  have hz0 : z ≠ 0 := fun h => by simpa [h] using hz.trans_gt jD
  let q : q9 := ⟨aCW z, dj2 hz0⟩
  rw [sF8 C γ₀ γ₁ h0 (hz.trans_le eHY)]
  have hrad : aCW z = rho⁻¹ • z := by rw [aCW, hz]
  rw [← hrad]
  exact (hD q).trans (γ₀.boundary q).symm
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nRG (g : RiemannianMetric n M)
    (f : aW → M) (z : aW) :
    abV g (fun w => f (aPu w)) z =
      abV g f (aPu z) := by
  have hd := q6.sGD
    (I := 𝓡 n) f aPu.toContinuousLinearEquiv z
  have h0 : mfderiv (𝓡 2) (𝓡 n) (fun w => f (aPu w)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      mfderiv (𝓡 2) (𝓡 n) f (aPu z) (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
    erw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (aPu z)
      (aPu (EuclideanSpace.basisFun (Fin 2) ℝ 0)) = _
    rw [nRH]
  have h1 : mfderiv (𝓡 2) (𝓡 n) (fun w => f (aPu w)) z
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      -mfderiv (𝓡 2) (𝓡 n) f (aPu z) (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
    erw [hd]
    change mfderiv (𝓡 2) (𝓡 n) f (aPu z)
      (aPu (EuclideanSpace.basisFun (Fin 2) ℝ 1)) = _
    rw [nRI, map_neg]
  simp only [abV, Matrix.det_fin_two, xZ, h0, h1, map_neg,
    neg_apply, neg_neg, neg_mul_neg]
theorem sGE (g : RiemannianMetric n M)
    (f : aW → M) (hf : IntegrableOn (abV g f) n7 volume) :
    IntegrableOn (abV g (fun w => f (aPu w))) n7 volume := by
  have hi := (aPu.measurePreserving.integrableOn_comp_preimage
    aPu.toMeasurableEquiv.measurableEmbedding).mpr hf
  rw [jgG] at hi
  change IntegrableOn (fun z => abV g (fun w => f (aPu w)) z)
    n7 volume
  simp_rw [nRG]
  exact hi
theorem nRJ (g : RiemannianMetric n M) (f : aW → M) :
    (∫ z in n7, abV g (fun w => f (aPu w)) z) =
      ∫ z in n7, abV g f z := by
  simp_rw [nRG]
  have h := aPu.measurePreserving.setIntegral_preimage_emb
    aPu.toMeasurableEquiv.measurableEmbedding (abV g f) n7
  rwa [jgG] at h
end PoincareMT
end
section
noncomputable section
open MeasureTheory
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
private theorem tx6 {X : Type*} [Qk X]
    (m m' : Qw X)
    (hb : @BorelSpace X m.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance)
    (hb' : @BorelSpace X m'.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      inferInstance)
    (h : m = m') (n : ℕ) :
    @Measure.euclideanHausdorffMeasure X m inferInstance hb n =
      @Measure.euclideanHausdorffMeasure X m' inferInstance hb' n := by
  subst m'
  rfl
@[simp] theorem d3F (n : ℕ) :
    (aFI n).e6 =
      (volume : Measure (Qa ℝ (Fin n))) := by
  let E := Qa ℝ (Fin n)
  let m₀ : Qw E := inferInstance
  let g := aFI n
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn E (Qd (𝓡 n) : E → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  have hm : EMetricSpace.ofRiemannianMetric (𝓡 n) E = m₀ := by
    apply EMetricSpace.ext
    ext x y
    exact epf x y
  exact (tx6 _ _ inferInstance inferInstance hm n).trans
    (EuclideanSpace.euclideanHausdorffMeasure_eq_volume n)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle NNReal Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [ConnectedSpace M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sWP
    (g : RiemannianMetric n M) (hcomplete : mC g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (x : M) {c t : ℝ} (hc : 0 < c) (ht : f x < t) :
    letI := g.toMetricSpace
    (∀ y ∈ Metric.ball x ((t - f x) / c), f y < t →
      c < g.cV y (g.gradient f y)) →
    (f ⁻¹' {t}).Nonempty ∧ Metric.infDist x (f ⁻¹' {t}) ≤ (t - f x) / c := by
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  intro oR
  apply Poincare.sWQ hc hf.continuous ht
  intro y hy hyt s hs
  obtain ⟨z, hz, hinc⟩ := g.sWN
    (hf.mdifferentiable (by simp) y) hc.le (oR y hy hyt) s hs
  exact ⟨z, ENNReal.toReal_lt_of_lt_ofReal hz, hinc⟩
theorem e8V
    (g : RiemannianMetric n M) (hcomplete : mC g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (x y : M) {L : ℝ≥0} :
    letI := g.toMetricSpace
    (∀ z ∈ Metric.closedBall x (g.edist x y).toReal,
      g.cV z (g.gradient f z) ≤ L) →
    |f y - f x| ≤ L * (g.edist x y).toReal := by
  let := g.toMetricSpace
  intro oR
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hcomplete x y
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-ε) (1 + ε) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  have h0 := hI (show (0 : ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C, hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [bHH, cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCd : (C : ℝ) = (g.edist x y).toReal := by
    have h := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at h
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using congrArg ENNReal.toReal h
  have oM (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) = (g.edist x y).toReal :=
    (hC s (hI hs)).trans hCd
  have hball (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      γ s ∈ Metric.closedBall x (g.edist x y).toReal := by
    have hxs := congrArg ENNReal.toReal (hmin 0 (by simp) s hs)
    rw [hγ0, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      zero_sub, abs_neg, abs_of_nonneg hs.1] at hxs
    rw [Metric.mem_closedBall, dist_comm]
    change (g.edist x (γ s)).toReal ≤ (g.edist x y).toReal
    rw [hxs]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hs.2
  have hderiv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (γ t))
        (mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)) s := by
    have hγd := (hγ.contMDiffAt (hI hs)).mdifferentiableAt (by norm_num : (1 : ℕ∞ω) ≠ 0)
    exact ((hf.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp s
      hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hbound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)‖ ≤
        L * (g.edist x y).toReal := by
    have hcs : |mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)| ≤
        g.cV (γ s) (g.gradient f (γ s)) *
          g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) := by
      let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      rw [← g.aha]
      exact abs_real_inner_le_norm (g.gradient f (γ s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ g.cV (γ s) (g.gradient f (γ s)) *
          g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) := hcs
      _ ≤ L * g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) :=
        mul_le_mul_of_nonneg_right (oR (γ s) (hball s hs)) (Real.sqrt_nonneg _)
      _ = L * (g.edist x y).toReal := by rw [oM s hs]
  have hvalue := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hderiv s hs).hasDerivWithinAt) hbound
    (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
  simpa only [Real.norm_eq_abs, hγ0, hγ1, sub_zero, abs_one, mul_one] using hvalue
theorem sWR
    (g : RiemannianMetric n M) (hcomplete : mC g)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {t : ℝ} (hne : (f ⁻¹' {t}).Nonempty) (x : M) {L : ℝ≥0} :
    letI := g.toMetricSpace
    (∀ y ∈ Metric.closedBall x (Metric.infDist x (f ⁻¹' {t})),
      g.cV y (g.gradient f y) ≤ L) →
    t - f x ≤ L * Metric.infDist x (f ⁻¹' {t}) := by
  let := g.toMetricSpace
  let : ProperSpace M := g.a0j hcomplete
  intro oR
  have hclosed : IsClosed (f ⁻¹' {t}) := isClosed_singleton.preimage hf.continuous
  obtain ⟨p, hp, gnV⟩ := hclosed.exists_infDist_eq_dist hne x
  have hpt : f p = t := hp
  have hdist : (g.edist x p).toReal = Metric.infDist x (f ⁻¹' {t}) := gnV.symm
  have hvalue := g.e8V hcomplete hf x p
    (by simpa only [hdist] using oR)
  rw [hpt, hdist] at hvalue
  exact (le_abs_self (t - f x)).trans hvalue
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter Function
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.aO
private theorem hc5
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M)
    (p : M) {r : ℝ} (hr : 0 < r)
    (hcompact : Qg {y | g.edist p y ≤ ENNReal.ofReal (40*r)}) (x y : M)
    (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-ε) (1 + ε)) ∧ γ 0 = x ∧ γ 1 = y ∧
      (g.edist x y).toReal ≤ 2 * r ∧ g.edist x y ≠ ⊤ ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        g.edist p (γ s) ≤ ENNReal.ofReal (3 * r) ∧
        g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) =
          (g.edist x y).toReal := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qw M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hxy : g.edist x y ≤ ENNReal.ofReal (2*r) := by
    calc
      _ ≤ g.edist x p + g.edist p y := edist_triangle x p y
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
        exact add_le_add (by rw [show g.edist x p = g.edist p x from edist_comm x p]; exact hx.le) hy.le
      _ = ENNReal.ofReal (2*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
  have hfin : g.edist x y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxy
  have hlen : (g.edist x y).toReal ≤ 2*r :=
    (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hxy |>.trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have cQ : Qg (closure (g.ball x (4*r))) := by
    apply hcompact.of_isClosed_subset isClosed_closure
    apply closure_minimal
    · intro z hz
      calc
        g.edist p z ≤ g.edist p x + g.edist x z := edist_triangle p x z
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal (4*r) := add_le_add hx.le hz.le
        _ = ENNReal.ofReal (r+4*r) := (ENNReal.ofReal_add hr.le (by positivity)).symm
        _ ≤ ENNReal.ofReal (40*r) := ENNReal.ofReal_le_ofReal (by linarith)
    · exact isClosed_le (continuous_const.edist continuous_id) continuous_const
  obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,hmin⟩ :=
    g.cro x y (by positivity : 0 < 4*r)
      cQ (hxy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr
        (by linarith)))
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have h0 := hI (show (0:ℝ) ∈ Icc 0 1 by simp)
  obtain ⟨C,hC⟩ := hγ.bxo (by linarith)
  have hv := (hγ.aQV h0 x (by
    simpa only [hγ0] using mem_extChartAt_source x)).1
  have hC0 : g.cV x (deriv (fun s => extChartAt (𝓡 n) x (γ s)) 0) = C := by
    simpa only [RiemannianMetric.bHH, RiemannianMetric.cV] using
      (hγ.bVJ h0 hγ0 hv).symm.trans (hC 0 h0)
  have hCd : (C:ℝ) = (g.edist x y).toReal := by
    have he := hγ.bxn hε hγ0 hv hmin
    rw [hC0] at he
    simpa only [ENNReal.toReal_ofReal C.coe_nonneg] using congrArg ENNReal.toReal he
  refine ⟨ε,hε,γ,hγ,hγ0,hγ1,hlen,hfin,fun s hs => ⟨?_,(hC s (hI hs)).trans hCd⟩⟩
  have hxs : g.edist x (γ s) ≤ g.edist x y := by
    have he := hmin 0 (by simp) s hs
    rw [hγ0,zero_sub,abs_neg,abs_of_nonneg hs.1] at he
    rw [he]
    exact mul_le_of_le_one_left' (by exact_mod_cast hs.2)
  calc
    _ ≤ g.edist p x + g.edist x (γ s) := edist_triangle p x (γ s)
    _ ≤ ENNReal.ofReal r + ENNReal.ofReal (2*r) := add_le_add hx.le (hxs.trans hxy)
    _ = ENNReal.ofReal (3*r) := by rw [← ENNReal.ofReal_add hr.le (by positivity)]; congr 1; ring
private theorem kN2
    {n : ℕ} {M : Type*} [Qb M]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : Qq (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M} {I : Set ℝ}
    (hI : IsOpen I) (hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I)
    (hsub : Icc (0:ℝ) 1 ⊆ I) {d : ℝ} (hd : 0 ≤ d)
    (oM : ∀ s ∈ Icc (0:ℝ) 1,
      g.cV (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s 1) ≤ d)
    (oR : ∀ s ∈ Icc (0:ℝ) 1, g.cV (γ s) (g.gradient f (γ s)) ≤ 1) :
    ∀ s ∈ Icc (0:ℝ) 1, |f (γ s) - f (γ 0)| ≤ d := by
  have hderiv (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      Qj (fun t => f (γ t))
        (mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)) s := by
    have hγd := (hγ.contMDiffAt (hI.mem_nhds (hsub hs))).mdifferentiableAt
      (by simp)
    exact ((hf.mdifferentiable (by simp) (γ s)).hasMFDerivAt.comp s
      hγd.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      ‖mvfderiv (𝓡 n) f (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)‖ ≤ d := by
    let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    rw [Real.norm_eq_abs, ← g.aha]
    calc
      _ ≤ g.cV (γ s) (g.gradient f (γ s)) *
          g.cV (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1) :=
        abs_real_inner_le_norm (g.gradient f (γ s))
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1)
      _ ≤ 1 * g.cV (γ s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) γ s 1) :=
        mul_le_mul_of_nonneg_right (oR s hs) (Real.sqrt_nonneg _)
      _ ≤ d := by simpa only [one_mul] using oM s hs
  intro s hs
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hderiv z hz).hasDerivWithinAt) hbound
    (by simp : (0:ℝ) ∈ Icc 0 1) hs
  have he' : |f (γ s) - f (γ 0)| ≤ d * s := by
    simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] using he
  exact he'.trans (mul_le_of_le_one_right hd hs.2)
private theorem hc7
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M] [IsManifold (𝓡 (n+1)) ∞ M]
    (g : RiemannianMetric (n+1) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡 (n+1)) 𝓘(ℝ,ℝ) ∞ f) (U : TopologicalSpace.Opens M)
    (hreg : ∀ y ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f y ≠ 0)
    (t : ℝ) (x : akZ f U t)
    {γ : ℝ → M} {I : Set ℝ} (hI : IsOpen I)
    (hγ : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞ γ I)
    {Q : M → M} {V : Set M} (hV : IsOpen V)
    (hQ : ContMDiffOn (𝓡 (n+1)) (𝓡 (n+1)) ∞ Q V)
    (oW : ∀ z ∈ V, Q z ∈ U ∧ f (Q z) = t) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf U hreg n t
    letI := alx hf U hreg n t
    let J := I ∩ γ ⁻¹' V
    ∃ Γ : ℝ → akZ f U t,
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 n) ∞ Γ J ∧
      ∀ s ∈ J, aai f U t (Γ s) = Q (γ s) ∧
        (g.arI hf U hreg t).cV (Γ s)
            (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) Γ s 1) =
          g.cV (Q (γ s))
            (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) Q (γ s)
              (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)) := by
  classical
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  let J := I ∩ γ ⁻¹' V
  have hJo : IsOpen J := hγ.continuousOn.isOpen_inter_preimage hI hV
  let Γ : ℝ → akZ f U t := fun s =>
    if hs : s ∈ J then ⟨⟨Q (γ s),(oW _ hs.2).1⟩,(oW _ hs.2).2⟩ else x
  have heq (s : ℝ) (hs : s ∈ J) : aai f U t (Γ s) = Q (γ s) := by
    simp only [Γ,dif_pos hs,aai]
  have aEL : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞
      (aai f U t ∘ Γ) J :=
    (hQ.comp (hγ.mono inter_subset_left) (fun _ hs => hs.2)).congr heq
  refine ⟨Γ,(kN3 hf n U hreg t Γ hJo).mpr aEL,?_⟩
  intro s hs
  refine ⟨heq s hs,?_⟩
  rw [g.kN4 hf U hreg t Γ
    (aEL.contMDiffAt (hJo.mem_nhds hs)) 1]
  have ae3 : aai f U t ∘ Γ =ᶠ[𝓝 s] Q ∘ γ :=
    eventually_nhds_iff.mpr ⟨J,heq,hJo,hs⟩
  rw [heq s hs,ae3.mfderiv_eq,mfderiv_comp s
    ((hQ.contMDiffAt (hV.mem_nhds hs.2)).mdifferentiableAt (by simp))
    ((hγ.contMDiffAt (hI.mem_nhds hs.1)).mdifferentiableAt (by simp))]
  rfl
private theorem kN5
    {n : ℕ} {M : Type*} [Qb M] [T3Space M]
    [Qc (Qa ℝ (Fin (n + 1))) M]
    [Qe (𝓡 (n + 1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    (D : PoincareMT.aO g) {f h : M → ℝ}
    (hf : Qq (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qq (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r)
    (cqS : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1)
    (d2P : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient h y) ∧
      g.cV y (D.gradient h y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (D.gradient f y) (D.gradient h y) ≤ -(1 / 8 : ℝ))
    (eHu : ∀ y ∈ U, ∀ v : Qd (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) f y v = 0 →
        D.k8 f y v v ≤ H * g.inner y v v)
    (eHv : ∀ y ∈ U, ∀ v : Qd (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) h y v = 0 →
        D.k8 h y v v ≤ H * g.inner y v v)
    (p : M)
    (hcompact : Qg {y | g.edist p y ≤ ENNReal.ofReal (40*r)})
    (hball : {y | g.edist p y ≤ ENNReal.ofReal (40 * r)} ⊆ U) (t : ℝ) :
    ∃ (cO0 cyH : Set M) (cyI cyJ : M → M),
      IsOpen cO0 ∧ IsOpen cyH ∧
      {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc (t-2*r) t} ⊆ cO0 ∧
      {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc t (t+2*r)} ⊆ cyH ∧
      Qf (𝓡 (n+1)) (𝓡 (n+1)) ∞ cyI cO0 ∧
      Qf (𝓡 (n+1)) (𝓡 (n+1)) ∞ cyJ cyH ∧
      (∀ z ∈ cO0, cyI z ∈ U ∧ f (cyI z) = t ∧ (f z = t → cyI z = z)) ∧
      (∀ z ∈ cyH, cyJ z ∈ U ∧ f (cyJ z) = t ∧ (f z = t → cyJ z = z)) ∧
      (∀ z, g.edist p z ≤ ENNReal.ofReal (3*r) → f z ∈ Icc (t-2*r) t →
        ∀ v, g.cV (cyI z) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) cyI z v) ≤
          (9 * Real.exp (64*H*r)) * g.cV z v) ∧
      (∀ z, g.edist p z ≤ ENNReal.ofReal (3*r) → f z ∈ Icc t (t+2*r) →
        ∀ v, g.cV (cyJ z) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) cyJ z v) ≤
          (9 * Real.exp (64*H*r)) * g.cV z v) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 (n+1)) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Qn (Qa ℝ (Fin (n+1)))
      (Qd (𝓡 (n+1)) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : Qw M := EMetricSpace.ofRiemannianMetric (𝓡 (n+1)) M
  have cQ : Qg {y | g.edist p y ≤ ENNReal.ofReal (3*r)} :=
    hcompact.of_isClosed_subset
      (isClosed_le (continuous_const.edist continuous_id) continuous_const)
      (fun y hy => hy.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hsub : {y | g.edist p y ≤ ENNReal.ofReal (3*r)} ⊆
      {y | g.edist p y ≤ ENNReal.ofReal (40*r)} :=
    fun y hy => hy.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have adr (T : ℝ) (hT : 0 ≤ T) (hTr : T ≤ 16*r)
      (x : M) (hx : g.edist p x ≤ ENNReal.ofReal (3*r))
      (y : M) (hy : g.edist x y ≤ ENNReal.ofReal (T/(1/2))) :
      g.edist p y ≤ ENNReal.ofReal (40*r) := by
    calc
      _ ≤ g.edist p x + g.edist x y := edist_triangle p x y
      _ ≤ ENNReal.ofReal (3*r) + ENNReal.ofReal (T/(1/2)) := add_le_add hx hy
      _ = ENNReal.ofReal (3*r+T/(1/2)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (40*r) := ENNReal.ofReal_le_ofReal (by norm_num; linarith)
  obtain ⟨cO0,cyI,cYE,dx0,sW3,bog,hneg,bl4⟩ :=
    D.sIc
      U.isOpen hf.contMDiffOn (by norm_num : (0:ℝ)<1/2) hH
      (fun z hz => (cqS z hz).1) eHu cQ hcompact hsub hball
      (by positivity : 0≤2*r) (adr (2*r) (by positivity) (by linarith)) t
  obtain ⟨cyH,δ,Φ,σ,bB7,hKpos,sW4,hδ,hΦ,hzero,amZ,hσ,a3W,bbG,hbpos⟩ :=
    D.sId
      U.isOpen hf.contMDiffOn hh.contMDiffOn (by norm_num : (0:ℝ)<1/2) hH
      (by norm_num : (0:ℝ)<1/8) (fun z hz => (d2P z hz).1)
      (fun z hz => (d2P z hz).2) (fun z hz => (cqS z hz).2)
      eHv hpair cQ hcompact hsub hball (by positivity : 0≤16*r)
      (adr (16*r) (by positivity) le_rfl) t
  let cyJ : M → M := fun z => Φ (σ z,z)
  have kN6 : {z | g.edist p z ≤ ENNReal.ofReal (3*r) ∧ f z ∈ Icc t (t+2*r)} ⊆ cyH := by
    rintro z ⟨hzd,hzf⟩
    exact hKpos ⟨hzd,hzf.1,by norm_num; linarith [hzf.2]⟩
  refine ⟨cO0,cyH,cyI,cyJ,cYE,bB7,dx0,kN6,bog,a3W,hneg,?_,?_,?_⟩
  · intro z hz
    exact ⟨(amZ z hz).1 _ (bbG z hz).1,(bbG z hz).2.1,(bbG z hz).2.2.2.2⟩
  · intro z hzd hzf v
    apply ((bl4 z hzd hzf).2 v).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.exp (64*H*r) := by
        apply Real.exp_le_exp.mpr
        norm_num
        nlinarith [mul_le_mul_of_nonneg_left (show t-f z≤2*r by linarith [hzf.1]) hH,
          mul_nonneg hH hr.le]
      _ ≤ 9 * Real.exp (64*H*r) := by nlinarith [Real.exp_pos (64*H*r)]
  · intro z hzd hzf v
    have hzK : g.edist p z ≤ ENNReal.ofReal (3*r) ∧ t ≤ f z ∧ f z ≤ t+(1/8)*(16*r) :=
      ⟨hzd,hzf.1,by norm_num; linarith [hzf.2]⟩
    apply ((hbpos z hzK).2.2 v).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show f z-t≤2*r by linarith [hzf.2]) hH]
end PoincareMT.aO
theorem PoincareMT.aO.sxn
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
    [IsManifold (𝓡 (n + 1)) ∞ M]
    {g : PoincareMT.RiemannianMetric (n + 1) M}
    (D : PoincareMT.aO g) {f h : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ h)
    (U : TopologicalSpace.Opens M) {H r : ℝ}
    (hH : 0 ≤ H) (hr : 0 < r)
    (cqS : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient f y) ∧
      g.cV y (D.gradient f y) ≤ 1)
    (d2P : ∀ y ∈ U, (1 / 2 : ℝ) ≤ g.cV y (D.gradient h y) ∧
      g.cV y (D.gradient h y) ≤ 1)
    (hpair : ∀ y ∈ U,
      g.inner y (D.gradient f y) (D.gradient h y) ≤ -(1 / 8 : ℝ))
    (eHu : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) f y v = 0 →
        D.k8 f y v v ≤ H * g.inner y v v)
    (eHv : ∀ y ∈ U, ∀ v : TangentSpace (𝓡 (n + 1)) y,
      mvfderiv (𝓡 (n + 1)) h y v = 0 →
        D.k8 h y v v ≤ H * g.inner y v v)
    (p : M)
    (hcompact : IsCompact {y | g.edist p y ≤ ENNReal.ofReal (40 * r)})
    (hball : {y | g.edist p y ≤ ENNReal.ofReal (40 * r)} ⊆ U) :
    ∃ hreg : ∀ y ∈ U, mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f y ≠ 0,
      ∀ t : ℝ,
        letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        letI := Poincare.Geometry.Manifold.ahV.ahu hf U hreg n t
        letI := Poincare.Geometry.Manifold.ahV.alx hf U hreg n t
        let L := Poincare.Geometry.Manifold.ahV.akZ f U t
        let incl := Poincare.Geometry.Manifold.ahV.aai f U t
        let gL := g.arI hf U hreg t
        ∀ x y : L, incl x ∈ g.ball p r → incl y ∈ g.ball p r →
          gL.edist x y ≤ ENNReal.ofReal (9 * Real.exp (64 * H * r)) *
            g.edist (incl x) (incl y) ∧ Joined x y := by
  classical
  have hreg : ∀ y ∈ U, mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f y ≠ 0 := by
    intro y hy
    apply (g.b8S f y).mp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (cqS y hy).1
  refine ⟨hreg,fun t => ?_⟩
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let := ahu hf U hreg n t
  let := alx hf U hreg n t
  let L := akZ f U t
  let incl := aai f U t
  let gL := g.arI hf U hreg t
  dsimp only
  intro x y hx hy
  have hxt : f (incl x) = t := x.2
  have hyt : f (incl y) = t := y.2
  obtain ⟨ε,hε,γ,hγ,hγ0,hγ1,hlen,hfin,hbounds⟩ :=
    PoincareMT.aO.hc5 g p hr hcompact (incl x) (incl y) hx hy
  have hI : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2]
  have aFm : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 (n+1)) ∞ γ (Ioo (-ε) (1+ε)) :=
    fun s hs => (PoincareMT.Conjugate.Realization.aVh hγ hs).contMDiffWithinAt
  have kN7 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : γ s ∈ U :=
    hball ((hbounds s hs).1.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  have hvalue : ∀ s ∈ Icc (0:ℝ) 1, |f (γ s)-t| ≤ 2*r := by
    intro s hs
    have he := PoincareMT.aO.kN2 g hf isOpen_Ioo
      aFm hI ENNReal.toReal_nonneg (fun z hz => (hbounds z hz).2.le)
      (fun z hz => (cqS _ (kN7 z hz)).2) s hs
    simpa only [hγ0,hxt] using he.trans hlen
  obtain ⟨cO0,cyH,cyI,cyJ,cYE,bB7,dx0,hKpos,bog,a3W,hneg,hpos,bl4,hbpos⟩ :=
    PoincareMT.aO.kN5 D hf hh U hH hr cqS d2P hpair
      eHu eHv p hcompact hball t
  let eI6 := Ioo (-ε) (1+ε) ∩ γ ⁻¹' cO0
  let eI7 := Ioo (-ε) (1+ε) ∩ γ ⁻¹' cyH
  have gnX : IsOpen eI6 := aFm.continuousOn.isOpen_inter_preimage isOpen_Ioo cYE
  have dkz : IsOpen eI7 := aFm.continuousOn.isOpen_inter_preimage isOpen_Ioo bB7
  obtain ⟨dx1,kN8,eI8⟩ :=
    PoincareMT.aO.hc7 g hf U hreg t x isOpen_Ioo
      aFm cYE bog (fun z hz => ⟨(hneg z hz).1,(hneg z hz).2.1⟩)
  obtain ⟨eI9,kN9,hc8⟩ :=
    PoincareMT.aO.hc7 g hf U hreg t x isOpen_Ioo
      aFm bB7 a3W (fun z hz => ⟨(hpos z hz).1,(hpos z hz).2.1⟩)
  let q : ℝ → ℝ := fun s => f (γ s)-t
  let C : ℝ := 9*Real.exp (64*H*r)
  let d : ℝ := (g.edist (incl x) (incl y)).toReal
  have hq : ContinuousOn q (Icc (0:ℝ) 1) :=
    (hf.continuous.comp_continuousOn (aFm.continuousOn.mono hI)).sub continuousOn_const
  have hd9 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) :
      f (γ s) ∈ Icc (t-2*r) t := by
    have he := (abs_le.mp (hvalue s hs)).1
    dsimp only [q] at hqs
    exact ⟨by linarith,by linarith⟩
  have he4 (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) :
      f (γ s) ∈ Icc t (t+2*r) := by
    have he := (abs_le.mp (hvalue s hs)).2
    dsimp only [q] at hqs
    exact ⟨by linarith,by linarith⟩
  have crp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) : s ∈ eI6 :=
    ⟨hI hs,dx0 ⟨(hbounds s hs).1,hd9 s hs hqs⟩⟩
  have dNe (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) : s ∈ eI7 :=
    ⟨hI hs,hKpos ⟨(hbounds s hs).1,he4 s hs hqs⟩⟩
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have heq (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s = 0) : dx1 s = eI9 s := by
    apply (bHy f U t).injective
    rw [(eI8 s (crp s hs hqs.le)).1,(hc8 s (dNe s hs hqs.ge)).1]
    have hft : f (γ s) = t := sub_eq_zero.mp hqs
    rw [(hneg _ (crp s hs hqs.le).2).2.2 hft,
      (hpos _ (dNe s hs hqs.ge).2).2.2 hft]
  have gnY (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : q s ≤ 0) :
      gL.cV (dx1 s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) dx1 s 1) ≤ C*d := by
    rw [(eI8 s (crp s hs hqs)).2]
    simpa only [(hbounds s hs).2] using
      bl4 (γ s) (hbounds s hs).1 (hd9 s hs hqs)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)
  have gnZ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (hqs : 0 ≤ q s) :
      gL.cV (eI9 s) (mfderiv 𝓘(ℝ,ℝ) (𝓡 n) eI9 s 1) ≤ C*d := by
    rw [(hc8 s (dNe s hs hqs)).2]
    simpa only [(hbounds s hs).2] using
      hbpos (γ s) (hbounds s hs).1 (he4 s hs hqs)
        (mfderiv 𝓘(ℝ,ℝ) (𝓡 (n+1)) γ s 1)
  have hq0 : q 0 = 0 := by simp only [q,hγ0,hxt,sub_self]
  have hq1 : q 1 = 0 := by simp only [q,hγ1,hyt,sub_self]
  have hΓ0 : dx1 0 = x := by
    apply (bHy f U t).injective
    rw [(eI8 0 (crp 0 (by simp) hq0.le)).1,
      (hneg _ (crp 0 (by simp) hq0.le).2).2.2 (by simpa only [hγ0] using hxt)]
    exact hγ0
  have hΓ1 : dx1 1 = y := by
    apply (bHy f U t).injective
    rw [(eI8 1 (crp 1 (by simp) hq1.le)).1,
      (hneg _ (crp 1 (by simp) hq1.le).2).2.2 (by simpa only [hγ1] using hyt)]
    exact hγ1
  have hdist := gL.nX9 zero_le_one (mul_nonneg hC hd)
    q hq dx1 eI9 gnX dkz kN8 kN9 crp dNe heq gnY gnZ
  dsimp only at hdist
  simp only [hq0,hq1,le_refl,ite_true,hΓ0,hΓ1,sub_zero,mul_one] at hdist
  have hbound : gL.edist x y ≤ ENNReal.ofReal C * g.edist (incl x) (incl y) := by
    simpa only [ENNReal.ofReal_mul hC,d,ENNReal.ofReal_toReal hfin] using hdist
  refine ⟨hbound,?_⟩
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : L → Type _) :=
    ⟨gL.toRiemannianMetric⟩
  have hfinite : gL.edist x y < ⊤ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
  obtain ⟨η,hη0,hη1,hη,_⟩ := Manifold.exists_lt_of_riemannianEDist_lt hfinite
  exact ⟨Path.ofLine hη.continuousOn hη0 hη1⟩
end
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
noncomputable def aPv (g : RiemannianMetric n M)
    (f : aZ → M) (p : aZ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, g.inner (f p)
    (mfderiv (𝓡 2) (𝓡 n) f p (auC.orthonormalBasis p i))
    (mfderiv (𝓡 2) (𝓡 n) f p (auC.orthonormalBasis p i))
theorem nSU (g : RiemannianMetric n M)
    (v : ℝ × aZ → M) (q : ℝ × aZ)
    (hv : Ql ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v q) :
    Ql ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun r => aPv g (fun p => v (r.1, p)) r.2) q := by
  let : Bundle.RiemannianBundle (Qd (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Qa ℝ (Fin n))
      (Qd (𝓡 n) : M → Type _) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let F := fun (r : ℝ × aZ) (p : aZ) => v (r.1, p)
  let A := fun r : ℝ × aZ =>
    (q6.aGB (n := 2) g (F r) r.2).toBilinForm
  have hF : Ql (((𝓘(ℝ, ℝ)).prod (𝓡 2)).prod (𝓡 2)) (𝓡 n) ∞
      (Function.uncurry F) (q, q.2) :=
    hv.comp (q, q.2) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
  apply contMDiffAt_const.mul
  apply q6.sIX auC
    (fun r : ℝ × aZ => r.2) contMDiffAt_snd A
  intro V W hV hW
  exact (q6.nSY F Prod.snd hF contMDiffAt_snd V hV).inner_bundle
    (q6.nSY F Prod.snd hF contMDiffAt_snd W hW)
theorem e9X (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qq (𝓡 2) (𝓡 n) ∞ f) :
    Qq (𝓡 2) 𝓘(ℝ, ℝ) ∞ (aPv g f) := by
  intro p
  have h := nSU g (fun q => f q.2) (0, p)
    ((hf p).comp (0, p) contMDiffAt_snd)
  exact h.comp p (contMDiffAt_const.prodMk contMDiffAt_id)
theorem nSZ (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qq (𝓡 2) (𝓡 n) 1 f) (z : aW) :
    bBX g f z =
      aPv g f (aeJ z) *
        (16 / (‖z‖ ^ 2 + 4) ^ 2) := by
  let : Bundle.RiemannianBundle (Qd (𝓡 2) : aZ → Type _) :=
    ⟨auC.toRiemannianMetric⟩
  let p := aeJ z
  let w := fun i : Fin 2 => mfderiv (𝓡 2) (𝓡 2) aeJ z
    (EuclideanSpace.basisFun (Fin 2) ℝ i)
  let B := (q6.aGB (n := 2) g f p).toBilinForm
  let : FiniteDimensional ℝ (Qd (𝓡 2) p) := by
    unfold TangentSpace
    infer_instance
  have hw (i j : Fin 2) : inner ℝ (w i) (w j) =
      (16 / (‖z‖ ^ 2 + 4) ^ 2) * (if i = j then 1 else 0) := by
    change cys p (w i) (w j) = _
    rw [d3w, (EuclideanSpace.basisFun (Fin 2) ℝ).inner_eq_ite]
  have htrace := q6.e9Y B
    (auC.orthonormalBasis p) w
    (by change 2 = Module.finrank ℝ aW; simp) (by positivity) hw
  have hleft : bBX g f z = (1 / 2 : ℝ) * ∑ i, B (w i) (w i) := by
    unfold bBX agl
    rw [Matrix.trace_fin_two]
    unfold xZ
    rw [mfderiv_comp z (hf.mdifferentiable (by simp) _)
      (bds.mdifferentiable (by simp) _)]
    simp only [B, ContinuousLinearMap.toBilinForm_apply, q6.bEG,
      w, p, Fin.sum_univ_two]
    rfl
  rw [hleft, htrace]
  simp only [B, ContinuousLinearMap.toBilinForm_apply, q6.bEG,
    aPv, p]
  ring
theorem nSV (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Qq (𝓡 2) (𝓡 n) ∞ f) :
    aOV g f =
      ∫ p, aPv g f p ∂auC.e6 := by
  rw [g8I _ (e9X g f hf).continuous]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    nSZ g f (hf.of_le (by simp)) z
end PoincareMT
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Bundle
namespace PoincareMT.Conjugate
open aOe ah8 abq cen
open aRH Poincare.ODE.Jacobi
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1000000 in
theorem sEf
    (D : aO g) {q : ℝ → M} {I : Set ℝ}
    {J : (t : ℝ) → Qd (𝓡 n) (q t)} {a b C : ℝ}
    (ha : a < 0) (hb : 1 < b)
    (hI : IsOpen I) (ow : g.og q I) (hsub : Icc a b ⊆ I)
    (hJ : ∀ t ∈ I, Qh ℝ ∞ (af5 q (q t) J) t)
    (hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g q (afs g q J 1) 1 t =
        -D.curvature (q t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1))
    (hJ0 : J 0 = 0) (hC : 0 < C)
    (oM : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (q t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) = C)
    (hmin : g.edist (q 0) (q 1) = ENNReal.ofReal C) :
    ∃ Z : (t : ℝ) → Qd (𝓡 n) (q t),
      (∀ t ∈ Icc a b, Qh ℝ ∞ (af5 q (q t) Z) t) ∧
      (∀ t ∈ Icc a b, afs g q Z 1 t = 0) ∧
      Z 1 = J 1 ∧
      (∀ t ∈ Icc a b, g.cV (q t) (Z t) = g.cV (q 1) (J 1)) ∧
      Qi (fun t => D.jW (q t) (t • Z t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) (Icc 0 1) ∧
      g.inner (q 1) (afs g q J 1 1) (J 1) ≤
        g.inner (q 1) (J 1) (J 1) -
          ∫ t in (0 : ℝ)..1, D.jW (q t) (t • Z t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
  classical
  have hab : a < b := ha.trans (zero_lt_one.trans hb)
  have h01 : Icc (0 : ℝ) 1 ⊆ Ioo a b :=
    fun t ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have avn : Icc (0 : ℝ) 1 ⊆ Icc a b := h01.trans Ioo_subset_Icc_self
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I :=
    fun t ht => (Conjugate.Realization.aVh ow ht).contMDiffWithinAt
  have hqt := fun t ht => hq.contMDiffAt (hI.mem_nhds (show t ∈ I from ht))
  obtain ⟨P, hi, hP, hp⟩ := d2Y g hab hI hq hsub
  let A := coefficient g q P
  let R := fun t => if t ∈ Ioo a b then A t else 0
  let y := fun t => (P t).inverse (J t)
  let v := fun t => (P t).inverse (afs g q J 1 t)
  have hRt (t : ℝ) (ht : t ∈ Ioo a b) : R t = A t := if_pos ht
  have hAt (t : ℝ) (ht : t ∈ Icc a b) (u : Qa ℝ (Fin n)) :
      A t u = (P t).inverse (D.curvature (q t) (P t u)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) :=
    djQ D P (mem_extChartAt_source _) (hqt t (hsub ht)) u
  have hRc : Qi R (Icc 0 1) := by
    intro t ht
    have hs := cGb D hI hq (hsub (avn ht))
      (hi t (avn ht)) (fun u => (hP t (avn ht) u).1)
    have heq : R =ᶠ[𝓝 t] A := by
      filter_upwards [isOpen_Ioo.mem_nhds (h01 ht)] with s hs
      exact hRt s hs
    exact (hs.congr_of_eventuallyEq heq).continuousAt.continuousWithinAt
  have hRs : ∀ t, ∀ u w : Qa ℝ (Fin n),
      inner ℝ (R t u) w = inner ℝ u (R t w) := by
    intro t u w
    by_cases ht : t ∈ Ioo a b
    · have ht' := Ioo_subset_Icc_self ht
      rw [hRt t ht, ← hp t ht', ← hp t ht', hAt t ht', hAt t ht',
        (hi t ht').self_apply_inverse, (hi t ht').self_apply_inverse]
      exact g7t D _ _ _ _
    · simp only [R, if_neg ht, zero_apply, inner_zero_left, inner_zero_right]
  have hyd (t : ℝ) (ht : t ∈ Icc a b) : Qj y (v t) t :=
    bZL g hab ht hi (hqt t (hsub ht))
      (hP t ht) ((hJ t (hsub ht)).differentiableAt (by simp))
  have hys : Qo ℝ ∞ y (Ioo a b) := by
    intro t ht
    exact (emX (hi t (Ioo_subset_Icc_self ht))
      (hqt t (hsub (Ioo_subset_Icc_self ht)))
      (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hJ t (hsub (Ioo_subset_Icc_self ht)))).contDiffWithinAt
  have adR : aWV R 0 1 y v := by
    constructor
    · exact fun t ht => (hyd t (avn ht)).hasDerivWithinAt
    · intro t ht
      have hDJ := djR g hI hq hJ
        (hsub (avn ht)) (mem_extChartAt_source _)
      have hd := bZL g hab (avn ht) hi
        (hqt t (hsub (avn ht))) (hP t (avn ht))
        (hDJ.differentiableAt (by simp))
      rw [hjac t ht, map_neg] at hd
      have heq := hAt t (avn ht) ((P t).inverse (J t))
      rw [(hi t (avn ht)).self_apply_inverse] at heq
      rw [← heq, ← hRt t (h01 ht)] at hd
      exact hd.hasDerivWithinAt
  have hy0 : y 0 = 0 := by simp [y, hJ0]
  let W : ℝ → Qa ℝ (Fin n) := y - fun t => t • y 1
  let W' : ℝ → Qa ℝ (Fin n) := v - fun _ => y 1
  let V : ℝ → Qa ℝ (Fin n) := fun t => P t (W t)
  have hWs : Qo ℝ ∞ W (Ioo a b) :=
    hys.sub ((contDiff_id.smul contDiff_const).contDiffOn)
  have hWd (t : ℝ) (ht : t ∈ Icc a b) : deriv W t = W' t := by
    simpa only [W, W', Pi.sub_apply, id_eq, one_smul] using
      ((hyd t ht).sub ((hasDerivAt_id t).smul_const (y 1))).deriv
  have hVs : ∀ t ∈ Ioo a b, Qh ℝ ∞ (af5 q (q t) V) t := by
    intro t ht
    exact d2Z (fun u => (hP t (Ioo_subset_Icc_self ht) u).1)
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hindex := Realization.fDa g D
    (a := 0) (c := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    isOpen_Ioo h01 (fun t ht => ow t (hsub (Ioo_subset_Icc_self ht)))
    hVs hVs rfl (by simp [V, W, hy0]) (by simp [V, W]) hC oM
    (by simpa only [sub_zero, one_mul] using hmin)
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) :
      a7s g D q V t = a0m R W W' W W' t := by
    rw [e9b D (h01 ht) hi (hqt t (hsub (avn ht)))
      (hP t (avn ht)) (hp t (avn ht))
      (hWs.contDiffAt (isOpen_Ioo.mem_nhds (h01 ht)))]
    simp only [a0m, hWd t (avn ht), hRt t (h01 ht), A]
  have hWc : Qi W (Icc 0 1) := hWs.continuousOn.mono h01
  have d20 : Qi W' (Icc 0 1) := adR.continuousOn_snd.sub continuousOn_const
  have hIc : Qi (a7s g D q V) (Icc 0 1) :=
    (g7u hRc hWc d20 hWc d20).congr
      (fun t ht => heq t ht)
  have hIi : IntervalIntegrable (a7s g D q V) volume 0 1 :=
    hIc.intervalIntegrable_of_Icc zero_le_one
  have bRV : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have bHG : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals
    (hIi.mono_set (by
      simpa only [uIcc_of_le bRV, uIcc_of_le zero_le_one] using
        Icc_subset_Icc le_rfl bHG))
    (hIi.mono_set (by
      simpa only [uIcc_of_le bHG, uIcc_of_le zero_le_one] using
        Icc_subset_Icc bRV le_rfl))] at hindex
  have hidx : 0 ≤ aXM R 0 1 W W' W W' := by
    convert hindex using 1
    exact intervalIntegral.integral_congr fun t ht =>
      (heq t (by simpa only [uIcc_of_le zero_le_one] using ht)).symm
  have ht1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hvP : P 1 (v 1) = afs g q J 1 1 := by
    simp only [v]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  have hyP : P 1 (y 1) = J 1 := by
    simp only [y]
    exact (hi 1 (avn ht1)).self_apply_inverse _
  let Z : (t : ℝ) → Qd (𝓡 n) (q t) := fun t => P t (y 1)
  have acn (t : ℝ) (ht : t ∈ Icc 0 1) :
      D.jW (q t) (t • Z t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
        (t • Z t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) =
      inner ℝ (R t (t • y 1)) (t • y 1) := by
    rw [hRt t (h01 ht), ← hp t (avn ht), hAt t (avn ht),
      (hi t (avn ht)).self_apply_inverse]
    simp only [aO.jW, Z, map_smul]
  have hz : Qi (fun t : ℝ => t • y 1) (Icc 0 1) :=
    (continuous_id.smul continuous_const).continuousOn
  have afe : Qi (fun t => D.jW (q t) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) (Icc 0 1) :=
    ((hRc.clm_apply hz).inner hz).congr acn
  have bED : (∫ t in (0 : ℝ)..1, D.jW (q t) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)) =
      ∫ t in (0 : ℝ)..1, inner ℝ (R t (t • y 1)) (t • y 1) :=
    intervalIntegral.integral_congr fun t ht =>
      acn t (by simpa only [uIcc_of_le zero_le_one] using ht)
  refine ⟨Z, fun t ht => (hP t ht (y 1)).1,
    fun t ht => (hP t ht (y 1)).2, hyP, ?_, afe, ?_⟩
  · intro t ht
    change Real.sqrt (g.inner (q t) (P t (y 1)) (P t (y 1))) =
      Real.sqrt (g.inner (q 1) (J 1) (J 1))
    rw [hp t ht, ← hyP, hp 1 (avn ht1)]
  · have hbound := adR.sEg hRc hRs hy0 hidx
    calc
      g.inner (q 1) (afs g q J 1 1) (J 1) =
          inner ℝ (v 1) (y 1) := by rw [← hvP, ← hyP, hp 1 (avn ht1)]
      _ ≤ inner ℝ (y 1) (y 1) -
          ∫ t in (0 : ℝ)..1, inner ℝ (R t (t • y 1)) (t • y 1) := hbound
      _ = g.inner (q 1) (J 1) (J 1) -
          ∫ t in (0 : ℝ)..1, D.jW (q t) (t • Z t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) (t • Z t)
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
        rw [bED, ← hyP, hp 1 (avn ht1)]
end PoincareMT.Conjugate
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nPU
    (g : RiemannianMetric n M) {e : Qa ℝ (Fin n) → M}
    (hzero : ∀ u v, g.c7 e 0 u v = inner ℝ u v)
    (aA8 : ∀ (θ w z : Qa ℝ (Fin n)), inner ℝ θ θ = 1 →
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        t ^ 2 * g.c7 e (t • θ) w z =
          Real.sin t ^ 2 * inner ℝ w z +
            (t ^ 2 - Real.sin t ^ 2) * inner ℝ w θ * inner ℝ z θ)
    {x : Qa ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) e x) := by
  let A : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) :=
    mfderiv (𝓡 n) (𝓡 n) e x
  have hinj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hz : g.c7 e x w w = 0 := by
      change mfderiv (𝓡 n) (𝓡 n) e x w = 0 at hw
      change g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x w)
        (mfderiv (𝓡 n) (𝓡 n) e x w) = 0
      rw [hw]
      simp
    by_cases hx0 : x = 0
    · rw [hx0, hzero] at hz
      exact inner_self_eq_zero.mp hz
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr1 : ‖x‖ < 1 := by simpa using hx
    let θ : Qa ℝ (Fin n) := ‖x‖⁻¹ • x
    have hθ : inner ℝ θ θ = 1 := by
      simp [θ, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), ne_of_gt hr]
    have hθx : ‖x‖ • θ = x := by simp [θ, smul_smul, ne_of_gt hr]
    have hs : 0 < Real.sin ‖x‖ :=
      Real.sin_pos_of_pos_of_lt_pi hr (hr1.trans (by linarith [Real.pi_gt_three]))
    have hsle := Real.sin_le hr.le
    have hcoeff : 0 ≤ ‖x‖ ^ 2 - Real.sin ‖x‖ ^ 2 := by nlinarith
    have hnonneg : 0 ≤ (‖x‖ ^ 2 - Real.sin ‖x‖ ^ 2) * inner ℝ w θ ^ 2 :=
      mul_nonneg hcoeff (sq_nonneg _)
    have h := aA8 θ w w hθ ‖x‖ hr.le hr1
    rw [hθx, hz, mul_zero] at h
    have hi : inner ℝ w w = 0 := by
      have hipos : 0 ≤ inner ℝ w w := real_inner_self_nonneg
      have aeWZ : 0 < Real.sin ‖x‖ ^ 2 := sq_pos_of_pos hs
      nlinarith
    exact inner_self_eq_zero.mp hi
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hinj⟩
theorem sBT
    {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [T2Space M] [T2Space N]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qc (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    {p : M} {q : N} {e : Qa ℝ (Fin n) → M}
    {f : Qa ℝ (Fin n) → N}
    (he0 : e 0 = p) (hf0 : f 0 = q)
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 1))
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f (Metric.ball 0 1))
    (cOm : ∀ u v, g.c7 e 0 u v = inner ℝ u v)
    (cOe : ∀ u v, h.c7 f 0 u v = inner ℝ u v)
    (jfQ : ∀ (θ w z : Qa ℝ (Fin n)), inner ℝ θ θ = 1 →
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        t ^ 2 * g.c7 e (t • θ) w z =
          Real.sin t ^ 2 * inner ℝ w z +
            (t ^ 2 - Real.sin t ^ 2) * inner ℝ w θ * inner ℝ z θ)
    (glz : ∀ (θ w z : Qa ℝ (Fin n)), inner ℝ θ θ = 1 →
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        t ^ 2 * h.c7 f (t • θ) w z =
          Real.sin t ^ 2 * inner ℝ w z +
            (t ^ 2 - Real.sin t ^ 2) * inner ℝ w θ * inner ℝ z θ) :
    ∃ F : Qv M N,
      p ∈ F.source ∧ F p = q ∧
      Qf (𝓡 n) (𝓡 n) ∞ F F.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target ∧
      (∀ x ∈ F.source, ∀ v w : Qd (𝓡 n) x,
        g.inner x v w = h.inner (F x)
          (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w)) ∧
      (mfderiv (𝓡 n) (𝓡 n) F p).comp (mfderiv (𝓡 n) (𝓡 n) e 0) =
        mfderiv (𝓡 n) (𝓡 n) f 0 := by
  have hcoeff (x : Qa ℝ (Fin n)) (hx : x ∈ Metric.ball 0 1)
      (v w : Qa ℝ (Fin n)) :
      g.c7 e x v w = h.c7 f x v w := by
    by_cases hx0 : x = 0
    · subst x
      exact (cOm v w).trans (cOe v w).symm
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hr1 : ‖x‖ < 1 := by simpa using hx
    let θ : Qa ℝ (Fin n) := ‖x‖⁻¹ • x
    have hθ : inner ℝ θ θ = 1 := by
      simp [θ, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), ne_of_gt hr]
    have hθx : ‖x‖ • θ = x := by simp [θ, smul_smul, ne_of_gt hr]
    have zF := (jfQ θ v w hθ ‖x‖ hr.le hr1).trans
      (glz θ v w hθ ‖x‖ hr.le hr1).symm
    rw [hθx] at zF
    exact mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hr)) zF
  obtain ⟨A, hA0, bj6, hAe, hA, hAi⟩ := cOn
    Metric.isOpen_ball he (fun x hx =>
      nPU g cOm jfQ hx) (x := 0) (by simp)
  obtain ⟨B, hB0, hBsub, hBf, hB, hBi⟩ := cOn
    Metric.isOpen_ball hf (fun x hx =>
      nPU h cOe glz hx) (x := 0) (by simp)
  have hAp : A 0 = p := (hAe hA0).trans he0
  have hBq : B 0 = q := (hBf hB0).trans hf0
  have hpA : p ∈ A.target := hAp ▸ A.map_source hA0
  have jfR : A.symm p = 0 := by rw [← hAp, A.left_inv hA0]
  let F := A.symm.trans B
  have hF : Qf (𝓡 n) (𝓡 n) ∞ F F.source :=
    hB.comp (hAi.mono inter_subset_left) (fun x hx => hx.2)
  have hFi : Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target :=
    hA.comp (hBi.mono inter_subset_left) (fun y hy => hy.2)
  have hcenter : (mfderiv (𝓡 n) (𝓡 n) F p).comp
      (mfderiv (𝓡 n) (𝓡 n) e 0) = mfderiv (𝓡 n) (𝓡 n) f 0 := by
    have jfS : (A : Qa ℝ (Fin n) → M) =ᶠ[𝓝 0] e :=
      eventuallyEq_of_mem (A.open_source.mem_nhds hA0) hAe
    have jfT : (B : Qa ℝ (Fin n) → N) =ᶠ[𝓝 0] f :=
      eventuallyEq_of_mem (B.open_source.mem_nhds hB0) hBf
    have hAd : A.MDifferentiable (𝓡 n) (𝓡 n) :=
      ⟨hA.mdifferentiableOn (by simp), hAi.mdifferentiableOn (by simp)⟩
    have hinv := hAd.symm_comp_deriv hA0
    have hchain := mfderiv_comp p
      ((hB.contMDiffAt (B.open_source.mem_nhds
        (show A.symm p ∈ B.source by simpa only [jfR] using hB0))).mdifferentiableAt
          (by simp))
      ((hAi.contMDiffAt (A.open_target.mem_nhds hpA)).mdifferentiableAt (by simp))
    change ((mfderiv (𝓡 n) (𝓡 n) (B ∘ A.symm) p).comp
      (mfderiv (𝓡 n) (𝓡 n) e 0)) = mfderiv (𝓡 n) (𝓡 n) f 0
    rw [hchain, jfR, ← jfS.mfderiv_eq, ← jfT.mfderiv_eq,
      ContinuousLinearMap.comp_assoc]
    rw [hAp] at hinv
    rw [hinv, ContinuousLinearMap.comp_id]
  refine ⟨F, ⟨hpA, ?_⟩, ?_, hF, hFi, ?_, hcenter⟩
  · change A.symm p ∈ B.source
    simpa only [jfR] using hB0
  · change B (A.symm p) = q
    rw [jfR, hBq]
  intro x hx v w
  have hyA : A.symm x ∈ A.source := A.map_target hx.1
  have hyB : A.symm x ∈ B.source := hx.2
  have jfS : (A : Qa ℝ (Fin n) → M) =ᶠ[𝓝 (A.symm x)] e :=
    eventuallyEq_of_mem (A.open_source.mem_nhds hyA) hAe
  have jfT : (B : Qa ℝ (Fin n) → N) =ᶠ[𝓝 (A.symm x)] f :=
    eventuallyEq_of_mem (B.open_source.mem_nhds hyB) hBf
  have hpull (u z : Qa ℝ (Fin n)) :
      g.c7 A (A.symm x) u z =
        h.c7 B (A.symm x) u z := by
    unfold RiemannianMetric.c7
    rw [jfS.mfderiv_eq, jfT.mfderiv_eq, jfS.self_of_nhds, jfT.self_of_nhds]
    exact hcoeff _ (bj6 hyA) u z
  have hAd : A.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hA.mdifferentiableOn (by simp), hAi.mdifferentiableOn (by simp)⟩
  have hleft (u : Qd (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) A (A.symm x) (mfderiv (𝓡 n) (𝓡 n) A.symm x u) = u :=
    congrArg (fun L => L u) (hAd.comp_symm_deriv hx.1)
  have hchain := mfderiv_comp x
    ((hB.contMDiffAt (B.open_source.mem_nhds hyB)).mdifferentiableAt (by simp))
    ((hAi.contMDiffAt (A.open_target.mem_nhds hx.1)).mdifferentiableAt (by simp))
  change g.inner x v w = h.inner (B (A.symm x))
    (mfderiv (𝓡 n) (𝓡 n) (B ∘ A.symm) x v)
    (mfderiv (𝓡 n) (𝓡 n) (B ∘ A.symm) x w)
  rw [hchain]
  have hm := hpull (mfderiv (𝓡 n) (𝓡 n) A.symm x v)
    (mfderiv (𝓡 n) (𝓡 n) A.symm x w)
  change g.inner (A (A.symm x))
      (mfderiv (𝓡 n) (𝓡 n) A (A.symm x) (mfderiv (𝓡 n) (𝓡 n) A.symm x v))
      (mfderiv (𝓡 n) (𝓡 n) A (A.symm x) (mfderiv (𝓡 n) (𝓡 n) A.symm x w)) =
    h.inner (B (A.symm x))
      (mfderiv (𝓡 n) (𝓡 n) B (A.symm x) (mfderiv (𝓡 n) (𝓡 n) A.symm x v))
      (mfderiv (𝓡 n) (𝓡 n) B (A.symm x) (mfderiv (𝓡 n) (𝓡 n) A.symm x w)) at hm
  rw [hleft v, hleft w] at hm
  erw [A.right_inv hx.1] at hm
  exact hm
theorem jfU
    {n : ℕ} {M N : Type*} [Qb M] [Qb N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [Qc (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
    [Qc (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (D : aO g) (D' : aO h)
    (hsec : ∀ (x : M) (u v : Qd (𝓡 n) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        D.oH x u v = 1)
    (hsec' : ∀ (x : N) (u v : Qd (𝓡 n) x),
      h.inner x u u * h.inner x v v - (h.inner x u v) ^ 2 ≠ 0 →
        D'.oH x u v = 1)
    (p : M) (q : N) :
    ∃ F : Qv M N,
      p ∈ F.source ∧ F p = q ∧
      Qf (𝓡 n) (𝓡 n) ∞ F F.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target ∧
      ∀ x ∈ F.source, ∀ v w : Qd (𝓡 n) x,
        g.inner x v w = h.inner (F x)
          (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  obtain ⟨e, he0, he, cOm, _, jfQ⟩ := nPK g D hsec p
  obtain ⟨f, hf0, hf, cOe, _, glz⟩ := nPK h D' hsec' q
  obtain ⟨F, hp, hq, hF, hFi, d7, _⟩ :=
    sBT g h he0 hf0 he hf
      cOm cOe jfQ glz
  exact ⟨F, hp, hq, hF, hFi, d7⟩
end PoincareMT.akh
end
end
section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qc (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
theorem eI1
    {D : aO g} {f : M → ℝ}
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    let Dh := h.abj
    ∀ y : aty f,
      let L := mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) y
      dxY.nXN g h (aFs f) y ∧
      (∀ u v w z, Dh.jW y u v w z =
        D.jW (aFs f y) (L u) (L v) (L w) (L z)) ∧
      (∀ u v, Dh.e4 y u v = D.e4 (aFs f y) (L u) (L v)) ∧
      Dh.aF y = D.aF (aFs f y) ∧
      Dh.iQ y = D.iQ (aFs f y) ∧
      (D.aaO (aFs f y) →
        Dh.aaO y) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  let Dh := h.abj
  have hi := aTb hf (⊤ : Opens M) hreg n 0
  have hm := d2y hf (⊤ : Opens M) hreg 0 g
  have horth (y : aty f) (u : TangentSpace (𝓡 n) y) :
      g.inner (aFs f y) (D.gradient f (aFs f y))
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) y u) = 0 := by
    rw [D.aha]
    have oW : (fun z : aty f => f (aFs f z)) = fun _ => 0 :=
      funext fun z => z.2
    have he := mfderiv_comp y (hf.mdifferentiable (by simp) _)
      (hi.mdifferentiable (by simp) _)
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun z : aty f => f (aFs f z)) y =
      (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f (aFs f y)).comp
        (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) y) at he
    rw [oW, mfderiv_const] at he
    exact (congrArg (fun A => A u) he).symm
  dsimp only
  intro y
  obtain ⟨ow, hR⟩ := dxY.nXO
    D Dh hi hm hf hu hz horth y
  obtain ⟨m5, hscalar, hnorm⟩ := dxY.nXM D Dh
    (aFs f y) y (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) y).toLinearMap
    (fun u v => (hm y u v).symm) (D.gradient f (aFs f y))
    (hu _) (horth y) hR (nXQ hf hz _)
  exact ⟨ow, hR, m5, hscalar, hnorm,
    dxY.sWs D Dh _ _
      (mfderiv (𝓡 n) (𝓡 (n + 1)) (aFs f) y).toLinearMap hR⟩
end PoincareMT.RiemannianMetric
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {S : Type*} [Qb S]
  [Qc (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
theorem taI
    (g : RiemannianMetric 2 S) (x : S) {e₁ e₂ Y : TangentSpace (𝓡 2) x}
    (he₁ : g.inner x e₁ e₁ = 1) (he₂ : g.inner x e₂ e₂ = 1)
    (horth : g.inner x e₁ e₂ = 0) {r : ℝ} (hr : 0 < r)
    (hY : 0 < g.inner x Y e₂) :
    let T := (Real.sqrt (g.inner x Y Y))⁻¹ • Y
    let V := Y - r • e₁
    let W := (Real.sqrt (g.inner x V V))⁻¹ • V
    let α := Real.arccos (g.inner x T e₁)
    let β := Real.arccos (g.inner x W e₁)
    0 < α ∧ α < β ∧ β < Real.pi ∧
      T = Real.cos α • e₁ + Real.sin α • e₂ ∧
      W = Real.cos β • e₁ + Real.sin β • e₂ ∧
      Real.arccos (g.inner x e₁ W) = β ∧
      Real.arccos (g.inner x W (-T)) = Real.pi + α - β ∧
      Real.arccos (g.inner x (-T) e₁) = Real.pi - α := by
  dsimp only
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 2) : S → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let V := Y - r • e₁
  have hV₂ : g.inner x V e₂ = g.inner x Y e₂ := by
    simp [V, horth]
  have fGu : Y ≠ 0 := by intro hz; simp [hz] at hY
  have hVne : V ≠ 0 := by intro hz; simp [hz] at hV₂; linarith
  have hqY : 0 < g.inner x Y Y := real_inner_self_pos.mpr fGu
  have hqV : 0 < g.inner x V V := real_inner_self_pos.mpr hVne
  let a := (Real.sqrt (g.inner x Y Y))⁻¹
  let b := (Real.sqrt (g.inner x V V))⁻¹
  let T := a • Y
  let W := b • V
  let α := Real.arccos (g.inner x T e₁)
  let β := Real.arccos (g.inner x W e₁)
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hqY)
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr hqV)
  have huT : g.inner x T T = 1 := g.fFL x Y hqY
  have huW : g.inner x W W = 1 := g.fFL x V hqV
  have hT₂ : g.inner x T e₂ = a * g.inner x Y e₂ := by simp [T]
  have hW₂ : g.inner x W e₂ = b * g.inner x Y e₂ := by simp [W, hV₂]
  have hpT : 0 < g.inner x T e₂ := by rw [hT₂]; exact mul_pos ha hY
  have hpW : 0 < g.inner x W e₂ := by rw [hW₂]; exact mul_pos hb hY
  obtain ⟨hα, hT⟩ := g.kQg x he₁ he₂ horth huT hpT
  obtain ⟨hβ, hW⟩ := g.kQg x he₁ he₂ horth huW hpW
  have hdet : 0 < g.inner x T e₁ * g.inner x W e₂ -
      g.inner x T e₂ * g.inner x W e₁ := by
    have heq : g.inner x T e₁ * g.inner x W e₂ -
        g.inner x T e₂ * g.inner x W e₁ = a * b * r * g.inner x Y e₂ := by
      simp only [T, W, V, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul,
        he₁, horth]
      ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos ha hb) hr) hY
  have hlt : α < β := Surface.s62
    ((g.goV x he₁ he₂ horth T).symm.trans huT)
    ((g.goV x he₁ he₂ horth W).symm.trans huW)
    hpT hpW hdet
  have hnT : -T = Real.cos (Real.pi + α) • e₁ + Real.sin (Real.pi + α) • e₂ := by
    rw [hT]
    change -(Real.cos α • e₁ + Real.sin α • e₂) = _
    simp only [Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi, zero_mul,
      zero_add, sub_zero, neg_one_mul, neg_smul, neg_add_rev]
    exact add_comm _ _
  refine ⟨hα.1, hlt, hβ.2, hT, hW, ?_, ?_, ?_⟩
  · have h := g.kQi x he₁ he₂ horth
      (show e₁ = Real.cos 0 • e₁ + Real.sin 0 • e₂ by simp) hW
      (show β - 0 ∈ Icc 0 Real.pi by constructor <;> linarith [hβ.1, hβ.2])
    simpa only [sub_zero] using h
  · exact g.kQi x he₁ he₂ horth hW hnT
      (by constructor <;> linarith [hα.1, hβ.2])
  · have h := g.kQi x he₁ he₂ horth hnT
      (show e₁ = Real.cos (2 * Real.pi) • e₁ + Real.sin (2 * Real.pi) • e₂ by simp)
      (show 2 * Real.pi - (Real.pi + α) ∈ Icc 0 Real.pi by
        constructor <;> linarith [hα.1, hα.2])
    convert h using 1
    ring
end PoincareMT.RiemannianMetric
end
